#!/bin/sh
# Run the Rust unit tests of the port.
#
# The crate is a binary crate (with a Rust 'main'), and 'cargo test' on a
# binary crate works, but converting it to a library crate in a temporary
# directory keeps the test harness independent of the binary entry point
# (and of the working directory layout).  The 'citten' sub-solver is now
# ported to Rust (src/kitten.rs), so no C/C++ compilation is needed here.
set -e

ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=${TMPDIR:-/tmp}/cadical-rust-tests

rm -rf "$WORK"
mkdir -p "$WORK"
cp -r "$ROOT/src" "$WORK/src"

# Turn the binary crate into a library crate so that the Rust test harness
# is used instead of the binary 'main'.
python3 - "$WORK" <<'EOF'
import os
import sys

work = sys.argv[1]
main = os.path.join(work, 'src', 'main.rs')
lib = os.path.join(work, 'src', 'lib.rs')

with open(main) as f:
    source = f.read()

with open(lib, 'w') as f:
    f.write(source)

os.remove(main)
EOF

cat > "$WORK/Cargo.toml" <<'EOF'
[package]
name = "cadical"
version = "3.1.0"
edition = "2021"

[lib]
name = "cadical"
path = "src/lib.rs"
EOF

cd "$WORK"
CADICAL_ROOT="$ROOT" cargo test --lib "$@"
