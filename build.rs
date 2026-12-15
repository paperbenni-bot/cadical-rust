use std::path::PathBuf;
fn main() {
    let src = PathBuf::from("legacy/src");

    // The Rust port is self-contained except for the 'citten' sub-solver
    // (the successor of 'kitten'), which the sweeping and definition
    // extraction phases call through the FFI in src/kitten.rs.  Only
    // citten.c and its error-reporting companion citterr.cpp are still
    // compiled from the legacy C++ sources; everything else (including
    // the solver itself and the program entry points) is Rust.
    let mut cbuild = cc::Build::new();
    cbuild.opt_level(3);
    cbuild.define("NDEBUG", None);
    cbuild.include(&src);
    cbuild.file(src.join("citten.c"));
    cbuild.compile("kitten");

    let mut cpbuild = cc::Build::new();
    cpbuild.cpp(true);
    cpbuild.std("c++11");
    cpbuild.opt_level(3);
    cpbuild.define("NDEBUG", None);
    cpbuild.include(&src);
    cpbuild.file(src.join("citterr.cpp"));
    cpbuild.compile("citterr");

    println!("cargo:rustc-link-lib=stdc++");
}
