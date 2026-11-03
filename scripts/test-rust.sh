#!/bin/sh
# Run the Rust unit tests of the port.
#
# The main crate is a binary which links the legacy C++ 'main' through
# 'build.rs', so 'cargo test' would execute the C++ command line interface
# instead of the Rust test harness.  This script creates a temporary library
# crate from the sources (without the C++ build script) and runs the tests
# there.
set -e

ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${TMPDIR:-/tmp}/cadical-rust-tests

rm -rf "$WORK"
mkdir -p "$WORK"
cp -r "$ROOT/src" "$WORK/src"
cp "$ROOT/Cargo.toml" "$WORK/Cargo.toml"

# Turn the binary crate into a library crate so that the Rust test harness
# is used instead of the linked C++ 'main'.
python3 - "$WORK" <<'EOF'
import os
import sys

work = sys.argv[1]
main = os.path.join(work, 'src', 'main.rs')
lib = os.path.join(work, 'src', 'lib.rs')

with open(main) as f:
    source = f.read()

source = source.replace('#![no_main]\n', '')
with open(lib, 'w') as f:
    f.write(source)

os.remove(main)
EOF

cat > "$WORK/Cargo.toml" <<'EOF'
[package]
name = "cadical"
version = "3.0.1"
edition = "2021"

[lib]
name = "cadical"
path = "src/lib.rs"
EOF

cd "$WORK"
cargo test --lib "$@"
