#!/usr/bin/perl

# backuppcfs - a fuse module to access backuppc backups through the filesystem.
# Copyright (C) 2009  Pieter Wuille
# Based on the backuppc-fuse script by Stephen Day
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <http://www.gnu.org/licenses/>.

# Changelog:
# - 2026 Mar 03: ACL synthesis memoized; bpc_getxattr skips synthesis for non-ACL attrs;
#                MAXCACHE default raised to 16384
# - 2026 Mar 03: LRU counter: O(1) size tracking; cache_purge only on new entries
# - 2026 Mar 02: fix getxattr/listxattr error handling (ENOENT/ENODATA);
#                synthesize system.posix_acl_access/default from gtar text ACLs
#                and from rsync binary ACLs (user.rsync.%aacl / user.rsync.%dacl)
# - 2017 Jun 17: updated for 4.x; added mtimes to backup directories;
#                added support for getxattr and listxattr (Craig Barratt)
# - 2009 Nov 10: default_permissions on by default
# - 2009 Jun 10: LRU cache to limit number of cached nodes
# - 2009 Jun 09: Correction of absolute symlinks
# - 2009 Jun 05: Errors propagate forced re-reads upwards
# - 2009 Jun 05: Support for type!=mode, hardlinks, empty files
# - 2009 Jun 03: Full directory merging (for share-directories)
# - 2009 Jun 02: Initial version

# Changes w.r.t. Stephen Day's version:
# - cached tree - huge speedup
# - support for character/blockdevices
# - correct linkcounts for directories
# - support for /'s in sharenames
# - daemonization
# - stateful open()'s to prevent seeking for every read
# - correct merged view for incremental backups
# - latest/oldest link in hosts to latest/oldest archive
# - getopt for somewhat more configurability
# - support for empty files
# - support for xfermethods that don't set filetype bits in mode, like tar
# - support for hardlinks (linkcount=1, however)

# TODO:
# - testing!
# - error output/logging
# - escaping of dangerous characters in host/sharenames
# - fsstats
# - mtime of root/hosts/links
# - forced uid/perms/umask of virtual dirs/all dirs
# - uid mapping
# - common getattr generation - a lot seems shared
# - mtime for virtual dirs (eg. most recent backup)
# - some way of finding the last/first backup before/after a given date/time?

use strict;

use Fuse;
use Fcntl ':mode';
use POSIX qw/EROFS EOPNOTSUPP ENOENT EINVAL setsid strftime/;

# ENODATA (no data / attribute not found) is Linux-specific and not always
# exported by POSIX.pm; fall back to the Linux numeric value (61).
use constant ENODATA => eval { POSIX::ENODATA() } || 61;

# Kernel POSIX ACL xattr constants (linux/posix_acl.h, linux/posix_acl_xattr.h)
use constant {
    ACL_EA_VERSION    => 0x0002,
    ACL_USER_OBJ      => 0x0001,
    ACL_USER          => 0x0002,
    ACL_GROUP_OBJ     => 0x0004,
    ACL_GROUP         => 0x0008,
    ACL_MASK          => 0x0010,
    ACL_OTHER         => 0x0020,
    ACL_UNDEFINED_ID  => 0xFFFFFFFF,
};
use Getopt::Long qw(:config permute bundling);
require Carp;

use lib "/usr/share/BackupPC/lib";
use BackupPC::Lib;
use BackupPC::XS qw( :all );
use BackupPC::DirOps;
use BackupPC::View;

my $TTL_ROOT    = 80000; # don't expect new hosts within a day
my $TTL_HOST    = 40000; # don't expect new archives within half a day
my $TTL_ARCHIVE = 1000000; # +- infinite timeout for archives/shares
my $TTL_SHARE   = 1000000; # as as long as they exist, their content
my $TTL_REST    = 1000000; # does not change

my $BLKSIZE     = 512;     # reasonable number - is it used for anything?
my $DEFDEV      = 0;
my $DEFINODE    = 1;
my $DEFUID      = $<;            # your uid
my ($DEFGID)    = split(/ /,$(); # your gid
my $DEFPERM     = 0755;          # u=rwx,g=rx,o=rx (for directories)
my $CORLINKS    = 0;        # modify absolute symlinks to point to the archive root
my $MOUNTPOINT  = undef;
my $MAXCACHE    = 16384;

#my $CONF_REALINODES = 1;

#################################
########### LRU lib #############
#################################

# an LRU (least recently used) datastructure:
# a circular double-linked list, with one
# marker node (which initially refers to itself)
# the data of the marker node is a hash reference
# that maps data elements to the lru nodes containing them
# each node is [$prevRef,$data,$nextRef], while the
# marker node is [$lastRef,$hash,$firstRef]

# create a new lru data structure
sub lru_create {
  my $x=[undef,{},undef,0];  # [prev, hash, next, count]
  $x->[0]=$x;
  $x->[2]=$x;
  return $x;
}

# delete an entry from an lru
sub lru_delete {
  my ($lru,$data) = @_;
  my $x = $lru->[1];
  if (exists $x->{$data}) {
    my $n = $x->{$data};
    my $prev = $n->[0];
    my $next = $n->[2];
    $prev->[2] = $next;
    $next->[0] = $prev;
    @{$n} = ();
    delete $x->{$data};
    $lru->[3]--;
  }
}

# move an entry to the end of the structure, creating it if necessary
sub lru_access {
  my ($lru,$data) = @_;
  my $x = $lru->[1];
  my $n;
  my $last;
  if (defined $x->{$data}) {
    $n = $x->{$data}; # find existing node
    my $prev = $n->[0]; # find its predecessor/successor
    my $next = $n->[2];
    $prev->[2] = $next; # make them point to eachother
    $next->[0] = $prev;
    $last = $lru->[0];
    $n->[0] = $last; # make the reused node know its new predecessor/successor
    $n->[2] = $lru;
  } else {
    cache_purge() if $lru->[3] >= $MAXCACHE; # trim before adding a new entry
    $last = $lru->[0];
    $n = [$last,$data,$lru]; # create new node
    $x->{$data} = $n; # add it to the hashtable
    $lru->[3]++;
  }
  $last->[2] = $n; # insert the entry itself
  $lru->[0] = $n;
}

# destroy a complete lru structure
sub lru_destroy {
  my ($lru) = @_;
  my $x = $lru;
  while (defined $x->[2]) {
    my $nx = $x->[2];
    undef @{$x};
    $x = $nx;
  }
}

# retrieve the element least recently lru_access'ed
sub lru_lru {
  my ($lru) = @_;
  my $x = $lru->[2];
  return undef if ($x == $lru);
  return $x->[1];
}

# calculate the size of the lru
sub lru_size {
  my ($lru) = @_;
  return $lru->[3];
}

#################################
########## cache lib ############
#################################

# a cached array is represented as an array reference containing:
# - a function reference to call when the data has expired
# - a scalar to pass to the function
# - a ttl value (in seconds)
# - an expiration time (seconds sinds epoch when current value expires, -1 if certainly/already expired)
# - ref to the cached array

# if a cache has subentries, these must be the values of a hash, referenced by the first value returned

my $cachelru = lru_create();
my %cachefn;

# create a cached value (function ref,data,ttl)
sub cache_create {
  my ($fn,$data,$ttl) = @_;
  my @ret = ($fn,$data,$ttl,-1,undef);
  return \@ret;
}

sub cache_evict {
  my ($cache) = @_;
  if (defined $cache->[2] && defined $cache->[4]) {
    lru_delete($cachelru,$cache);
  }
  if (defined $cache->[4]) {
    my $d = $cache->[4];
    if (defined $d->[0]) {
      foreach my $x (values %{$d->[0]}) {
        cache_evict($x);
      }
    }
  }
}

sub cache_purge {
  while (lru_size($cachelru) > $MAXCACHE) {
    my $old = lru_lru($cachelru);
    cache_evict($old);
    $old->[3] = -1;
    $old->[4] = undef;
  }
}

# read data from cache (refreshing it if necessary)
sub cache_read {
  my ($cache,$force) = @_;
  if (defined($cache->[2])) {
    my $nt = time;
    if (defined($force) || ($cache->[3] < $nt)) {
      cache_evict($cache);
      my @ret;
      @ret = $cachefn{$cache->[0]}->($cache->[1]);
      $cache->[4] = \@ret;
      $cache->[3] = $nt+$cache->[2];
    }
    lru_access($cachelru,$cache);
  }
  return (@{$cache->[4]});
}

# create a cached object that returns a constant array
sub cache_const {
  my @val = @_;
  my @ret = (undef,undef,undef,undef,\@val);
  return \@ret;
}

#################################
######## tree functions #########
#################################

# the filesystem is internally represented by a (cached, see above) tree
# each node is a cached array containing these elements:
# - ref to hash containing [filename -> cached array] mappings
# - attributes (corresponding to getinfo)
# - backuppc attributes object
# - actual data (currently: link data for symlinks)

# reuse the same backuppc Lib object
my $bpc;
sub bpc {
  if (!defined $bpc) {
    $bpc = BackupPC::Lib->new(undef,undef,"",1);
  }
  return $bpc;
}

# a cache refresher that builds on top of another (directory) node, and adds some static subentries to it
sub fs_dirmerge {
  my ($data) = @_;
  my ($type,$sdata,$ndir,$ent) = @{$data}; # nodetype name, data for node, number of added subentries that are dirs, hashref of subentries
  my ($sub,$attr,$a) = $cachefn{$type}->($sdata);
  return undef if (!defined $attr);
  if (S_ISDIR($attr->[2])) {
    my %nsub = %{$sub};
    my @nattr = @{$attr};
    foreach my $k (keys %{$ent}) {
      if (exists $nsub{$k}) { # a collision occurred
        my ($s1sub,$s1attr,$s1a) = cache_read($ent->{$k}); # check whether entry to add is a directory
        if (S_ISDIR($s1attr->[2])) {
          my ($s2sub,$s2attr,$s2a) = cache_read($nsub{$k}); # check whether entry in original dir is a directory
          if (S_ISDIR($s2attr->[2])) { # if so, substitute it with a new merge node
            $nsub{$k} = cache_create('dirmerge',[$nsub{$k}->[0],$nsub{$k}->[1],$s1attr->[3]-2,$s1sub],$nsub{$k}->[2]);
            next;
          }
        }
        if (!exists $nsub{$k.'_'}) { # try adding '_' otherwise
          $nsub{$k.'_'} = $ent->{$k};
          next;
        }
        my $i=1;
        $i++ while (exists $nsub{$k.'_'.$i}); # try adding subsequent '_<num>' otherwise
        $nsub{$k.'_'.$i} = $ent->{$k};
      } else {
        $nsub{$k} = $ent->{$k};
      }
    }
    $nattr[3] += $ndir;
    return (\%nsub,\@nattr,$a);
  } else {
    Carp::croak "Unable to add subentries to a non-directory"
  }
}

# the root cache refresher, no arguments
sub fs_root {
  my $bpc=bpc();
  return undef if (!defined $bpc);
  my $hosts = $bpc->HostInfoRead();
  return undef if (!defined $hosts);
  my %hlist = map { ($_,cache_create('host',$_,$TTL_HOST)) } (keys %{$hosts});
  return (\%hlist,[$DEFDEV,$DEFINODE,S_IFDIR | $DEFPERM,2 + keys %hlist,$DEFUID,$DEFGID,0,1024,0,0,0,$BLKSIZE,2],undef);
}

sub fmtTime {
  my ($ut) = @_;
  return (strftime "%Y-%m-%d %H:%M:%S", localtime $ut);
}

# the host cache refresher, arguments (host)
sub fs_host {
  my ($host) = @_;
  my @archives = (bpc()->BackupInfoRead($host));
  return undef if ($#archives<0);
  my $lnum = undef;
  my $onum = undef;
  my $lnumMtime = time;
  my $onumMtime = time;
  my $view = BackupPC::View->new(bpc(), $host, \@archives);
  return undef if (!defined $view);
  my %alist = map { 
    if (!defined($lnum) || $_->{num}>$lnum) {
	$lnum = $_->{num};
	$lnumMtime = $_->{startTime};
    }
    if (!defined($onum) || $_->{num}<$onum) {
	$onum = $_->{num};
	$onumMtime = $_->{startTime};
    }
    (
      $_->{num},cache_create('archive',[$_,$view],$TTL_ARCHIVE),
      fmtTime($_->{startTime}),cache_const(undef,[$DEFDEV,$DEFINODE,S_IFLNK | $DEFPERM,1,$DEFUID,$DEFGID,0,length($_->{num}),$_->{startTime},$_->{startTime},$_->{startTime},$BLKSIZE,0],undef,$_->{num})
    )
  } (@archives);
  $alist{latest} = cache_const(undef,[$DEFDEV,$DEFINODE,S_IFLNK | $DEFPERM,1,$DEFUID,$DEFGID,0,length($lnum),$lnumMtime,$lnumMtime,$lnumMtime,$BLKSIZE,0],undef,"$lnum") if (defined($lnum));
  $alist{oldest} = cache_const(undef,[$DEFDEV,$DEFINODE,S_IFLNK | $DEFPERM,1,$DEFUID,$DEFGID,0,length($onum),$onumMtime,$onumMtime,$onumMtime,$BLKSIZE,0],undef,"$onum") if (defined($onum));
  return (\%alist,[$DEFDEV,$DEFINODE,S_IFDIR | $DEFPERM,2 + @archives,$DEFUID,$DEFGID,0,1024,0,0,0,$BLKSIZE,2],undef);
}

# recursive helper function to build a tree containing all shares
sub buildtree {
  my ($node,$view,$archive) = @_;
  my %sub; # hash for all subdirectories
  foreach my $se (keys %{$node}) {
    $sub{$se} = buildtree($node->{$se},$view,$archive) if ($se ne '');
  }
  if (exists $node->{''}) {
    my $se = [$view,$archive,$node->{''},undef,''];
    return cache_create('dirmerge',['share',$se,0+(keys %sub),\%sub],$TTL_SHARE) if ((keys %sub)>0); # both a share and virtual sharename-dirs
    return cache_create('share',$se,$TTL_SHARE); # only a real share
  } else { # only a virtual sharename dir
    my $archivetime = $archive->{startTime};
    return cache_const(\%sub,[$DEFDEV,$DEFINODE,S_IFDIR | $DEFPERM,2 + keys %sub,$DEFUID,$DEFGID,0,1024,$archivetime,$archivetime,$archivetime,$BLKSIZE,2],undef);
  }
}

# the archive cache refresher, arguments [archiveref,view]
sub fs_archive {
  my ($data) = @_;
  my ($archive,$view) = @{$data};
  my $archivenum = $archive->{num};
  my @shares = $view->shareList($archivenum);
  return undef if ($#shares<0);
  my %tree; # abstract tree - each node can have some name->subnode mappings for subdirs, and/or a '' entry referring to a share
  foreach my $share (@shares) { # loop over all shares
    my @path = grep { $_ ne '' && $_ ne '.' && $_ ne '..' } (split(/[\\\/]+/,$share)); # split them in pieces (both / and \ seen as separators)
    my $node = \%tree; # start at the root - node is a hashref to the current treenode
    while ($#path >= 0) { # while there are path components left
      my $ent = shift @path; # get a component
      $node->{$ent}={} if (!exists $node->{$ent}); # create empty subnode if it doesn't exist yet
      $node = $node->{$ent}; # travel down
    }
    $node->{''} = $share; # finally make the reached leaf node point to the share (full, original share name)
  }
  return cache_read(buildtree(\%tree,$view,$archive)); # now call helper funtion to turn it into a tree of cached arrays and evaluate it
}

# mapping from backuppc file types to stat() file type modes
my %iftype = (
  BPC_FTYPE_FILE,     S_IFREG,
  BPC_FTYPE_HARDLINK, S_IFLNK,
  BPC_FTYPE_SYMLINK,  S_IFLNK,
  BPC_FTYPE_CHARDEV,  S_IFCHR,
  BPC_FTYPE_BLOCKDEV, S_IFBLK,
  BPC_FTYPE_DIR,      S_IFDIR,
  BPC_FTYPE_FIFO,     S_IFIFO,
  BPC_FTYPE_SOCKET,   S_IFSOCK,
  BPC_FTYPE_UNKNOWN,  0,
  BPC_FTYPE_DELETED,  0
);

# the share/backupdata cache refresher, arguments [view,archive,share,fileattr,path]
sub fs_share {
  my ($data) = @_;
  my ($view,$archive,$share,$a,$path) = @{$data};
  my $archivenum = $archive->{num};
  my $ino = $DEFINODE;
  my $dev = $DEFDEV;
#  if (defined($a) && $CONF_REALINODES) {
#    ($dev,$ino) = stat($a->{fullPath});
#  }
  if (!defined($a) || $a->{type}==BPC_FTYPE_DIR) { # directory (root dir which has no $a, or subdir which does)
    my $nattr = $view->dirAttrib($archivenum,$share,$path); # get attributes/list of directory entries
    return undef if (!defined $nattr);
    my $sdirs = 0; # number of subdirectories
    my %sub = map {
      my $key=$_;
      my $val = $nattr->{$key};
      $sdirs++ if ($val->{type}==BPC_FTYPE_DIR); # count subdirs
      ($key,cache_create('share',[$view,$archive,$share,$val,$path.'/'.$key],$TTL_REST))
    } (keys %{$nattr});
    if (!defined($a)) { # root of share
      my $archivetime = $archive->{startTime};
      return (\%sub,[$dev,$ino,S_IFDIR | $DEFPERM,2 + $sdirs,$DEFUID,$DEFGID,0,1024,$archivetime,$archivetime,$archivetime,$BLKSIZE,2],undef);
    } else { # subdir in share
      my $mtime = $a->{mtime};
      my $size = $a->{size};
      $ino = $a->{inode};
      my $blocks = int ( $size / 512 );
      if ($size==0) { # some xfermethods don't store a meaningful size for directories
        $size = 1024;
        $blocks = 2;
      }
      return (\%sub,[$dev,$ino,S_IFDIR | ($a->{mode} & ~S_IFMT),2 + $sdirs,$a->{uid},$a->{gid},0,$size,$mtime,$mtime,$mtime,$BLKSIZE,$blocks],$a);
    }
  } else { # non-directory
    my $mtime = $a->{mtime};
    my $size =  $a->{size};
    my $blocks = int ( $size / 512 );
    my $rdev = 0;
    my $nlinks = $a->{nlinks} > 0 ? $a->{nlinks} : 1;
    my $fdata;
    my $mode = ($a->{mode} & (~S_IFMT)) | $iftype{$a->{type}};
    $ino = $a->{inode};
    if (S_ISLNK($mode) || S_ISCHR($mode) || S_ISBLK($mode)) { # link, character or block device: read real backup data
      my $f = BackupPC::XS::FileZIO::open($a->{fullPath}, 0, $a->{compress});
      return undef if (!defined $f);
      $f->read(\$fdata,65536);
      $f->close;
    }
    if ((S_ISCHR($mode) || S_ISBLK($mode)) && $fdata =~ /(\d+),(\d+)/) {
      $rdev = $1*256 + $2;
    }
    if ($a->{type} == BPC_FTYPE_HARDLINK) {
      my $sa = $view->fileAttrib($archivenum,$share,'/'.$fdata);
      return undef if (!defined $sa);
      return fs_share([$view,$archive,$share,$sa,$fdata]);
    }
    if ($a->{type} == BPC_FTYPE_SYMLINK) {
      if ($CORLINKS && ((substr $fdata,0,1) eq '/')) {
        $fdata = $MOUNTPOINT . '/' . $view->{host} . '/' . $archivenum . '/' . $fdata;
      }
    }
    return (undef,[$dev,$ino,$mode,$nlinks,$a->{uid},$a->{gid},$rdev,$size,$mtime,$mtime,$mtime,$BLKSIZE,$blocks],$a,$fdata);
  }
}

my $root = cache_create('root',undef,$TTL_ROOT);

%cachefn = (
  root => \&fs_root,
  host => \&fs_host,
  archive => \&fs_archive,
  share => \&fs_share,
  dirmerge => \&fs_dirmerge,
);

# lookup a node in the tree
sub get_data {
  my ($path) = @_;
  my @path = grep { $_ ne '' && $_ ne '.' && $_ ne '..' } (split(/\/+/,$path));
  my $done="";
  my $node = $root;
  foreach my $ent (@path) {
    my ($sub,$attr) = (cache_read($node));
    if (!defined $attr) { # entry itself doesn't seem te exist - cache tree is wrong
      prop_failure($done);
      return undef;
    }
    ($sub)=(cache_read($node,1)) if (!defined $sub || !defined $sub->{$ent}); # requested subnode does not seem te exist - force re-read
    return undef if (!defined $sub || !defined $sub->{$ent}); # it really doesn't exist
    $done .= '/'.$ent;
    $node = $sub->{$ent};
  }
  return cache_read($node);
}

# called when a particular path doesn't seem to exist anymore - forces re-evaluations until
# it finds what caused the failure
sub prop_failure {
  my ($path) = @_;
  my @path = grep { $_ ne '' && $_ ne '.' && $_ ne '..' } (split(/\/+/,$path)); # path components
  my @node = ($root); # subsequent nodes in the (currently cached) tree
  my @ent = (); # entries we'd like to exist
  while (@path) {
    my $ent = shift @path;
    push @ent,$ent;
    my ($sub,$attr) = (cache_read($node[$#node]));
    last if (!defined $attr);
    return if (!defined $sub);
    return if (!exists $sub->{$ent});
    last if (!@path);
    push @node,$sub->{$ent};
  }
  while (@node) {
    my $node = pop @node;
    my $ent = pop @ent;
    my ($sub,$attr) = (cache_read($node,1));
    last if (!defined $ent || (defined $attr && (!defined $sub || !exists $sub->{$ent})));
  }
}

#################################
######## Fuse functions #########
#################################

sub bpc_getattr {
  my ($path) = @_;
  my ($sub,$attr) = get_data($path);
  return -ENOENT() if (!defined $attr);
  return (@{$attr});
}

sub bpc_readlink {
  my ($path) = @_;
  my ($sub,$attr,$a,$fd) = get_data($path);
  return -ENOENT() if (!defined $attr);
  return -EINVAL() if (!defined $fd);
  return $fd;
}

sub bpc_getdir {
  my ($path) = @_;
  my ($sub) = get_data($path);
  return -ENOENT() if (!defined $sub);
  my @list = keys %{$sub};
  return ( '.', '..', @list, 0 );
}

sub bpc_rwop {
  return -EROFS();
}

sub bpc_unsupp {
  return -EOPNOTSUPP();
}

my %files; # pathname -> [(zio,pos)] # zio==undef means file is empty

sub bpc_open {
  my ($path,$mode) = @_;
  my ($sub,$attr,$a) = get_data($path);
  return -ENOENT() if (!defined $attr);
  my $zio;
  if ($attr->[7]!=0) { # non-empty file
    $zio = BackupPC::XS::FileZIO::open($a->{fullPath}, 0, $a->{compress}); # create zio object
    if (!defined $zio) {
      my $err = 0-$!;
      prop_failure($path);
      return $err;
    }
  }
  push @{$files{$path}},[$zio,0]; # add the zio (which now has position 0) to the list of zio's for the requested file
  return 0;
}

sub bpc_release {
  my ($path,$mode) = @_;
  my $lastpos=-1;
  my $lasti=undef;
  my $lst = $files{$path};
  # find zio with highest pos
  foreach my $i (0..$#{$lst}) {
    my $ent = $lst->[$i];
    my ($zio,$pos) = @{$ent};
    if ($pos>$lastpos) {
      $lastpos = $pos;
      $lasti = $i;
    }
  }
  if (!defined $lasti) { # fail miserably when nothing found - this means a fuse 'release' call happened without corresponding 'open' call
    Carp::croak "Closing unopened file '$path'";
  }
  my ($zio) = @{$lst->[$lasti]}; # retrieve that 'best' zio
  $zio->close() if (defined $zio); # close it
  if ($#{$lst}==0) { # remove it from the hash
    delete $files{$path};
  } else {
    splice @{$files{$path}},$lasti,1;
  }
}

sub bpc_read {
  my ($path,$size,$offset) = @_;
  my $bestpos=-1;
  my $besti=undef;
  my $lst = $files{$path};
  # find zio with highest pos - if possible highest pos <= offset, otherwise highest pos whatsoever
  foreach my $i (0..$#{$lst}) {
    my $ent = $lst->[$i];
    my ($zio,$pos) = @{$ent};
    if (($pos<=$offset && ($pos>$bestpos || $bestpos>$offset)) || ($pos>$offset && $pos>$bestpos && ($bestpos>$offset || $bestpos<0))) {
      $bestpos = $pos;
      $besti = $i;
    }
  }
  if (!defined $besti) { # fail miserable when nothing was found - it means fuse requested a read from an unopened file
    Carp::croak "Reading from unopened file '$path'";
  }
  my ($zio,$pos) = @{$lst->[$besti]}; # retrieve zio object and its file position
  return '' if (!defined $zio);
  if ($pos>$offset) {
    $zio->rewind; # rewind the zio object if it already passed the requested start position for the read
    $pos=0;
  }
  my $data;
  while ($pos<$offset) { # as long a there is unrequested data left, seek
    my $do = $offset-$pos;
    $do=65536 if ($do>65536);
    my $ret = $zio->read(\$data,$do);
    if ($ret<=0) { # upon eof, return nothing; upon error, return failure
      $lst->[$besti]->[1]=$pos;
      if ($ret<0) {
        my $err = 0 - $!;
        prop_failure($path);
        return $ret;
      }
      return '';
    }
    $pos += $ret;
  }
  my $ret = $zio->read(\$data,$size); # do the actual read request
  if ($ret<=0) { # upon eof, return nothing, upon error, return failure
    $lst->[$besti]->[1]=$pos;
    if ($ret<0) {
      my $err = 0 - $!;
      prop_failure($path);
      return $ret;
    }
    return '';
  }
  $pos += $ret; # update position
  $lst->[$besti]->[1]=$pos; # update position in hash
  return $data; # return data
}

sub bpc_statfs {
  return 0;
}

sub bpc_flush {
  return 0;
}

sub bpc_fsync {
  return 0;
}

# Memoization cache for acl_text_to_binary and acl_rsync_to_binary.
# Keyed on the raw source bytes; populated on first conversion of each unique value.
my %acl_binary_cache;

# Convert a POSIX ACL text string (GNU tar / SCHILY format) to the kernel
# binary xattr format used by system.posix_acl_access and
# system.posix_acl_default.  Returns undef if the text cannot be decoded.
#
# The text format has one ACE per line: type:qualifier:perms
#   user::rwx          -> ACL_USER_OBJ
#   user:name:r-x      -> ACL_USER  (qualifier looked up via getpwnam)
#   group::r-x         -> ACL_GROUP_OBJ
#   group:name:rwx     -> ACL_GROUP (qualifier looked up via getgrnam)
#   mask::r-x          -> ACL_MASK
#   other::r-x         -> ACL_OTHER
#
# The kernel binary format (little-endian):
#   4-byte header: ACL_EA_VERSION (0x0002)
#   For each ACE: 2-byte tag | 2-byte perms | 4-byte id (0xFFFFFFFF if none)
sub acl_text_to_binary {
  my ($text) = @_;
  return $acl_binary_cache{$text} if exists $acl_binary_cache{$text};
  my @entries;
  for my $line (split /\n/, $text) {
    $line =~ s/#.*$//;     # strip inline comments
    $line =~ s/\s+$//;     # strip trailing whitespace
    next if $line eq '';
    my ($type, $qual, $perms) = split /:/, $line, 3;
    next unless defined $perms;
    my $perm = 0;
    $perm |= 4 if index($perms, 'r') >= 0;
    $perm |= 2 if index($perms, 'w') >= 0;
    $perm |= 1 if index($perms, 'x') >= 0;
    my ($tag, $id);
    if ($type eq 'user' && $qual eq '') {
      $tag = ACL_USER_OBJ; $id = ACL_UNDEFINED_ID;
    } elsif ($type eq 'user') {
      $tag = ACL_USER;
      my @pw = getpwnam($qual);
      $id = @pw ? $pw[2] : ACL_UNDEFINED_ID;
    } elsif ($type eq 'group' && $qual eq '') {
      $tag = ACL_GROUP_OBJ; $id = ACL_UNDEFINED_ID;
    } elsif ($type eq 'group') {
      $tag = ACL_GROUP;
      my @gr = getgrnam($qual);
      $id = @gr ? $gr[2] : ACL_UNDEFINED_ID;
    } elsif ($type eq 'mask') {
      $tag = ACL_MASK;  $id = ACL_UNDEFINED_ID;
    } elsif ($type eq 'other') {
      $tag = ACL_OTHER; $id = ACL_UNDEFINED_ID;
    } else {
      next;
    }
    push @entries, [$tag, $perm, $id];
  }
  return undef unless @entries;
  # 4-byte little-endian version header + 8 bytes per entry (v=16-bit LE, V=32-bit LE)
  my $bin = pack('V', ACL_EA_VERSION);
  $bin .= pack('vvV', @$_) for @entries;
  return $acl_binary_cache{$text} = $bin;
}

# Decode the rsync binary ACL format stored in user.rsync.%aacl / user.rsync.%dacl
# and convert to the kernel posix_acl_xattr binary format.
#
# rsync stores ACLs as a 16-byte header + 8 bytes per named entry (all LE uint32).
# See set_rsync_acl() / get_rsync_acl() in rsync-bpc's acls.c for the layout:
#   [0]  user_obj  - owner-user perms (0-7), or NO_ENTRY (0x80) if stripped
#   [4]  group_obj - owner-group perms (0-7), or NO_ENTRY if stripped
#   [8]  mask_obj  - mask perms (0-7), or NO_ENTRY if absent/stripped
#   [12] other_obj - other perms (0-7), or NO_ENTRY if stripped
#   per named entry (8 bytes each):
#     [+0] id     (uint32 LE) - uid or gid
#     [+4] access (uint32 LE) - perms (bits 0-2) | NAME_IS_USER (bit 31) for users
#
# rsync strips user_obj and other_obj unconditionally, group_obj when it equals
# the mode's group bits (or when the mask is absent), and mask_obj when it equals
# the mode's group bits and named entries exist (rsync_acl_strip_perms in acls.c).
# The $mode argument is used to reconstruct all NO_ENTRY values.
sub acl_rsync_to_binary {
  my ($buf, $mode) = @_;
  my $key = $buf . pack('V', $mode);
  return $acl_binary_cache{$key} if exists $acl_binary_cache{$key};
  my $len = length($buf);
  return undef if $len < 16;
  my $cnt = int(($len - 16) / 8);
  return undef if $len != 16 + $cnt * 8;

  my ($user_obj, $group_obj, $mask_obj, $other_obj) = unpack('V4', $buf);

  # Reconstruct NO_ENTRY (0x80) values from file mode, exactly as rsync does
  # in get_rsync_acl() in acls.c.
  $user_obj  = ($mode >> 6) & 7  if $user_obj  == 0x80;
  $group_obj = ($mode >> 3) & 7  if $group_obj == 0x80;
  $other_obj = $mode & 7         if $other_obj == 0x80;

  # Parse named user/group entries; NAME_IS_USER is bit 31 of the access field.
  my (@named_users, @named_groups);
  for my $i (0 .. $cnt - 1) {
    my ($id, $access) = unpack('V2', substr($buf, 16 + $i * 8, 8));
    if ($access & 0x80000000) {
      push @named_users,  [$id, $access & 7];
    } else {
      push @named_groups, [$id, $access & 7];
    }
  }

  # Assemble kernel-format entries in POSIX order:
  #   USER_OBJ, USER..., GROUP_OBJ, GROUP..., MASK (if needed), OTHER
  my @entries;
  push @entries, [ACL_USER_OBJ,  $user_obj & 7,  ACL_UNDEFINED_ID];
  push @entries, [ACL_USER,      $_->[1],          $_->[0]] for @named_users;
  push @entries, [ACL_GROUP_OBJ, $group_obj & 7, ACL_UNDEFINED_ID];
  push @entries, [ACL_GROUP,     $_->[1],          $_->[0]] for @named_groups;
  # Include MASK when named entries exist or mask was explicitly stored.
  # When mask_obj was stripped (NO_ENTRY) but named entries exist, rsync
  # reconstructs it as group_obj (see pack_smb_acl in rsync-bpc's acls.c).
  if ($cnt > 0 || $mask_obj != 0x80) {
    my $mask = ($mask_obj != 0x80) ? ($mask_obj & 7) : ($group_obj & 7);
    push @entries, [ACL_MASK, $mask, ACL_UNDEFINED_ID];
  }
  push @entries, [ACL_OTHER, $other_obj & 7, ACL_UNDEFINED_ID];

  my $bin = pack('V', ACL_EA_VERSION);
  $bin .= pack('vvV', @$_) for @entries;
  return $acl_binary_cache{$key} = $bin;
}

# Return a hash of synthesized xattr name => binary value pairs for ACL xattrs
# that BackupPC stores under non-standard names.
#
#   user.gtar.%aacl / user.gtar.%dacl  (tar xfer, POSIX text format)
#     -> synthesized as system.posix_acl_access / system.posix_acl_default
#
#   user.rsync.%aacl / user.rsync.%dacl (rsync xfer, rsync binary format)
#     -> synthesized as system.posix_acl_access / system.posix_acl_default
#     -> only used when gtar format did not already provide the same key
sub get_synthesized_acl_xattrs {
  my ($a) = @_;
  my %synth;
  return %synth unless defined($a) && defined($a->{xattr});

  # GNU tar format ACLs (POSIX text, tar xfer method)
  for my $pair (['user.gtar.%aacl', 'system.posix_acl_access'],
                ['user.gtar.%dacl', 'system.posix_acl_default']) {
    my ($src, $dst) = @$pair;
    if (exists $a->{xattr}{$src}) {
      my $bin = acl_text_to_binary($a->{xattr}{$src});
      $synth{$dst} = $bin if defined $bin;
    }
  }

  # rsync format ACLs (binary, rsync xfer method)
  my $mode = $a->{mode} // 0;
  for my $pair (['user.rsync.%aacl', 'system.posix_acl_access'],
                ['user.rsync.%dacl', 'system.posix_acl_default']) {
    my ($src, $dst) = @$pair;
    if (exists $a->{xattr}{$src} && !exists $synth{$dst}) {
      my $bin = acl_rsync_to_binary($a->{xattr}{$src}, $mode);
      $synth{$dst} = $bin if defined $bin;
    }
  }

  return %synth;
}

sub bpc_listxattr {
  my ($path) = @_;
  my ($sub,$attr, $a) = get_data($path);
  return -ENOENT() if (!defined $attr);         # path does not exist
  return (0) if (!defined $a);                  # virtual node (root/host/archive dir)
  return (0) if (!defined($a->{xattr}));        # no xattrs on this file
  my %synth = get_synthesized_acl_xattrs($a);
  my %all = (%{$a->{xattr}}, %synth);
  return (sort(keys(%all)), 0);
}

sub bpc_getxattr {
  my ($path,$param) = @_;
  my ($sub,$attr, $a) = get_data($path);
  return -ENOENT() if (!defined $attr);         # path does not exist
  return -ENODATA() if (!defined $a || !defined($a->{xattr}));
  return $a->{xattr}{$param} if (exists($a->{xattr}{$param}));
  return -ENODATA() unless $param =~ /^system\.posix_acl_/;
  my %synth = get_synthesized_acl_xattrs($a);
  return exists($synth{$param}) ? $synth{$param} : -ENODATA();
}

#################################
############# Main ##############
#################################

my $showhelp = 0;
my $foreground = 0;
my %fuseopts = ('default_permissions');

my $ok = GetOptions(
  'foreground|f!' => \$foreground,
  'uid|u=i' => sub { $DEFUID = $_[1]; die "uid out of range: $_[1]" if ($DEFUID<0 || $DEFUID>65535) },
  'gid|g=i' => sub { $DEFGID = $_[1]; die "gid out of range: $_[1]" if ($DEFGID<0 || $DEFGID>65535) },
  'user|U=s' => sub { $DEFUID = getpwnam($_[1]); die "unknown user '$_[1]'" if (!defined $DEFUID) },
  'group|G=s' => sub { $DEFGID = getgrnam($_[1]); die "unknown group '$_[1]'" if (!defined $DEFGID) },
  'mode|m=o' => sub { $DEFPERM = $_[1]; die "mode out of range: $_[1]" if ($DEFPERM<0 || $DEFPERM>32767) },
  'cache|c=i' => sub { $MAXCACHE = $_[1]; die "cache out of range: $_[1]" if ($MAXCACHE<32 || $MAXCACHE>1048576) },
  'correct-links|l!' => \$CORLINKS,
  'help|h|?' => \$showhelp,
  'o=s' => sub { foreach my $opt (split /,+/,$_[1]) { if (substr($opt,0,3) eq 'no_') { delete $fuseopts{lc $opt} } else { $fuseopts{lc $opt}=1; } } },
);
if ($ok && !$showhelp) {
  if ($#ARGV>=0) {
    $MOUNTPOINT = shift(@ARGV) if ($#ARGV>=0);
  }
  $ok = 0 if (!defined $MOUNTPOINT);
}
if ($ok && !$showhelp) {
  die "mountpoint '$MOUNTPOINT' if not valid" if (! -d $MOUNTPOINT);
}

if (!$ok || $showhelp) {
  print "Usage: $0 [options] mountpoint\n";
  print "Example: $0 /mnt/fuse\n";
  print "         -> all backups will be read-only below /mnt/fuse\n";
  print "\n";
  print "Options:\n";
  print "  -u,--uid UID         Use UID as owner of the mounted filesystem\n";
  print "  -U,--user USER       Use USER as owner of the mounted filesystem\n";
  print "  -g,--gid GID         Use GID as owner of the mounted filesystem\n";
  print "  -G,--group GROUP     Use GROUP as owner of the mounted filesystem\n";
  print "  -m,--mode MODE       Use MODE as permissions of the filesystem\n";
  print "  -h,--help            Show this help text\n";
  print "  -f,--foreground      Do not daemonize\n";
  print "  -l,--correct-links   Correct absolute symlinks - mountpoint must be absolute\n";
  print "  -c,--cache SIZE      Keep directory cache smaller than SIZE nodes\n";
  print "  -o OPT1[,OPT2[,...]] Fuse options\n";
  print "\n";
  print "FUSE options (may or may not work, depending on fuse version):\n";
  print "  -o allow_other            allow access to other users\n";
  print "  -o nonempty               allow mounts over non-empty file/dir\n";
  print "  -o no_default_permissions disable permission checking by kernel\n";
  print "  -o fsname=NAME            set filesystem name\n";
  print "\n";
  print "By default you/your primary group are owners of the filesystem\n";
  print "directories, using mode 0755 (owner rwx, others rx).\n";
  print "Use 'fusermount -u mountpoint' to unmount.\n";
  print "By daemonizing (default), no errors will be shown.\n";
  exit (!$ok);
}

# daemonize
sub daemonize {
  umask 0;
  open STDIN,  '</dev/null' or die "Can't read /dev/null: $!";
  open STDOUT, '>/dev/null' or die "Can't write to /dev/null: $!";
  open STDERR, '>/dev/null' or die "Can't write to /dev/null: $!";
  defined(my $pid = fork)   or die "Can't fork: $!";
  exit if $pid;
  setsid                    or die "Can't start a new session: $!";
}

daemonize if (!$foreground);

# run fuse
Fuse::main(
  mountopts  => join(',',keys %fuseopts), 
  mountpoint => $MOUNTPOINT, 
  threaded   => 0,
  debug      => 0,

  # supported operations
  open=>        \&bpc_open,
  release=>     \&bpc_release,
  getattr=>     \&bpc_getattr, 
  readlink=>    \&bpc_readlink, 
  getdir=>      \&bpc_getdir,
  read=>        \&bpc_read,
  flush=>       \&bpc_flush,
  statfs=>	\&bpc_statfs,

  # not meaningful for read-only view
  write=>       \&bpc_rwop,
  mknod=>       \&bpc_rwop, 
  mkdir=>       \&bpc_rwop, 
  unlink=>      \&bpc_rwop,
  rmdir=>       \&bpc_rwop, 
  symlink=>     \&bpc_rwop,
  rename=>      \&bpc_rwop,
  link=>        \&bpc_rwop,
  chmod=>       \&bpc_rwop,
  chown=>       \&bpc_rwop,
  truncate=>    \&bpc_rwop,
  utime=>       \&bpc_rwop,
  fsync=>	\&bpc_fsync,

  # not supported
  setxattr=>    \&bpc_unsupp,
  getxattr=>    \&bpc_getxattr,
  listxattr=>   \&bpc_listxattr,
  removexattr=> \&bpc_unsupp

);

lru_destroy($cachelru);
