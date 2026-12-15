#!/bin/sh
# Run the Rust unit tests of the port.
#
# The main crate is a binary which links the legacy C++ 'main' through
# 'build.rs', so 'cargo test' would execute the C++ command line interface
# instead of the Rust test harness.  This script creates a temporary library
# crate from the sources (without the C++ build script) and runs the tests
# there.
#
# The 'citten' sub-solver (used by the sweeping phase; 'kitten' before the
# upstream post-3.1.0 rename) is a C library which is compiled by the main
# 'build.rs'.  Since the temporary crate has no build script we compile
# 'legacy/src/citten.c' here as well, so that the tests can exercise the
# sweeping code paths.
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

# Build the 'citten' C library used by the sweeping phase.
cat > "$WORK/build.rs" <<'EOF'
use std::process::Command;

fn main () {
    let root = std::env::var ("CADICAL_ROOT").expect ("CADICAL_ROOT not set");
    let out = std::env::var ("OUT_DIR").unwrap ();
    let obj = format!("{}/citten.o", out);
    // 'citten.c' references the external 'citten_error' handler, which
    // upstream provides in 'citterr.cpp' (the old 'kitten.c' was
    // self-contained), so compile that too and link the C++ runtime.
    let errobj = format!("{}/citterr.o", out);
    let lib = format!("{}/libcitten.a", out);
    let source = format!("{}/legacy/src/citten.c", root);
    let errsource = format!("{}/legacy/src/citterr.cpp", root);
    println!("cargo:rerun-if-changed={}", source);
    println!("cargo:rerun-if-changed={}", errsource);
    let status = Command::new ("cc")
        .args (["-c", "-O2", "-DNDEBUG", "-I"])
        .arg (format!("{}/legacy/src", root))
        .arg (&source)
        .arg ("-o")
        .arg (&obj)
        .status ()
        .expect ("failed to run the C compiler");
    assert! (status.success ());
    let status = Command::new ("c++")
        .args (["-c", "-O2", "-DNDEBUG", "-I"])
        .arg (format!("{}/legacy/src", root))
        .arg (&errsource)
        .arg ("-o")
        .arg (&errobj)
        .status ()
        .expect ("failed to run the C++ compiler");
    assert! (status.success ());
    let status = Command::new ("ar")
        .args (["rcs"])
        .arg (&lib)
        .arg (&obj)
        .arg (&errobj)
        .status ()
        .expect ("failed to run 'ar'");
    assert! (status.success ());
    println!("cargo:rustc-link-search=native={}", out);
    println!("cargo:rustc-link-lib=static=citten");
    println!("cargo:rustc-link-lib=stdc++");
}
EOF

cat > "$WORK/Cargo.toml" <<'EOF'
[package]
name = "cadical"
version = "3.0.1"
edition = "2021"
build = "build.rs"

[lib]
name = "cadical"
path = "src/lib.rs"
EOF

cd "$WORK"
CADICAL_ROOT="$ROOT" cargo test --lib "$@"
