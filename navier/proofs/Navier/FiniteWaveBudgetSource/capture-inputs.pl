use strict;
use warnings;
use Fcntl qw(O_RDONLY O_NONBLOCK O_NOCTTY O_WRONLY O_CREAT O_EXCL S_ISREG);
use Digest::SHA qw(sha256_hex);

my $text_limit = 64 * 1024;

sub open_regular {
    my ($file, $limit, $exact) = @_;
    sysopen my $input, $file, O_RDONLY | O_NONBLOCK | O_NOCTTY
        or die "Cannot open $file: $!\n";
    binmode $input or die "Cannot set binary mode on $file: $!\n";
    my @info = stat $input;
    die "Cannot stat opened file $file: $!\n" unless @info;
    die "Expected a regular file at $file\n" unless S_ISREG($info[2]);
    my $size = $info[7];
    if ($exact) {
        die "Expected $limit bytes at $file (found $size)\n" unless $size == $limit;
    } else {
        die "Expected at most $limit bytes at $file (found $size)\n" if $size > $limit;
    }
    return ($input, $size);
}

# The size and all reads belong to one descriptor. Read at most the admitted
# bytes plus one growth-detection byte, even if the underlying file changes.
sub consume {
    my ($input, $file, $remaining, $sink) = @_;
    while ($remaining > 0) {
        my $step = $remaining < 65536 ? $remaining : 65536;
        my $count = sysread($input, my $chunk, $step);
        die "Cannot read $file: $!\n" unless defined $count;
        die "File shrank while reading $file\n" unless $count;
        $sink->($chunk);
        $remaining -= $count;
    }
    my $extra = sysread($input, my $sentinel, 1);
    die "Cannot check end of $file: $!\n" unless defined $extra;
    die "File grew while reading $file\n" if $extra;
    close $input or die "Cannot close $file: $!\n";
}

sub read_all {
    my ($file, $limit) = @_;
    my ($input, $size) = open_regular($file, $limit, 0);
    my $data = '';
    consume($input, $file, $size, sub { $data .= $_[0] });
    return $data;
}

sub check_digest {
    my ($file, $expected, $actual) = @_;
    if ($actual ne $expected) {
        print "$file: FAILED\n";
        die "SHA-256 mismatch for $file\n";
    }
    print "$file: OK\n" or die "Cannot report checksum for $file: $!\n";
}

sub verify_file {
    my ($file, $digest, $limit, $exact) = @_;
    my ($input, $size) = open_regular($file, $limit, $exact);
    my $hash = Digest::SHA->new(256);
    consume($input, $file, $size, sub { $hash->add($_[0]) });
    check_digest($file, $digest, $hash->hexdigest);
}

sub copy_file {
    my ($source, $destination, $limit, $exact, $mode) = @_;
    my ($input, $size) = open_regular($source, $limit, $exact);
    sysopen my $output, $destination, O_WRONLY | O_CREAT | O_EXCL, $mode
        or die "Cannot create $destination: $!\n";
    binmode $output or die "Cannot set binary mode on $destination: $!\n";
    consume($input, $source, $size, sub {
        print {$output} $_[0] or die "Cannot write $destination: $!\n";
    });
    close $output or die "Cannot close $destination: $!\n";
}

sub manifest_digests {
    my ($manifest, @paths) = @_;
    my $records = read_all($manifest, 4096);
    my %digests = map { $_ => undef } @paths;
    my $line = 0;
    for my $record (split /(?<=\n)/, $records) {
        ++$line;
        my ($digest, $path) = $record =~ /\A([0-9a-f]{64})  ([^\n]+)\n\z/
            or die "Malformed checksum record in $manifest at line $line\n";
        die "Unexpected checksum path in $manifest at line $line\n" unless exists $digests{$path};
        die "Duplicate checksum for $path in $manifest\n" if defined $digests{$path};
        $digests{$path} = $digest;
    }
    for my $path (@paths) {
        die "Missing checksum record for $path in $manifest\n" unless defined $digests{$path};
    }
    print join(' ', @digests{@paths}), "\n";
}

my ($mode, @args) = @ARGV;
if ($mode eq 'manifest') {
    manifest_digests(@args);
} elsif ($mode eq 'check') {
    verify_file(@args, $text_limit, 0);
} elsif ($mode eq 'stage-tool') {
    my ($source, $destination, $size, $digest, $permissions) = @args;
    copy_file($source, $destination, $size, 1, oct($permissions));
    verify_file($destination, $digest, $size, 1);
} elsif ($mode eq 'stage-source') {
    copy_file(@args, $text_limit, 0, 0400);
} elsif ($mode eq 'llbc') {
    # Publish no bytes to the JSON checker until the read has settled.
    print read_all($args[0], 4 * 1024 * 1024) or die "Cannot send LLBC to checker: $!\n";
} elsif ($mode eq 'compare-lean') {
    my ($fresh, $checked_in, $digest) = @args;
    my $bytes = read_all($fresh, $text_limit);
    check_digest($fresh, $digest, sha256_hex($bytes));
    die "$fresh differs from $checked_in\n" unless $bytes eq read_all($checked_in, $text_limit);
} else {
    die "Unknown capture input operation $mode\n";
}
