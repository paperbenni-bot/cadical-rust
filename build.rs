use std::path::PathBuf;
fn main() {
    let src = PathBuf::from("legacy/src");
    let mut build = cc::Build::new();
    build.cpp(true);
    build.std("c++11");
    build.opt_level(3);
    build.define("NDEBUG", None);
    build.define("NBUILD", None);
    build.include(&src);
    // collect cpp
    for entry in std::fs::read_dir(&src).unwrap() {
        let p = entry.unwrap().path();
        if let Some(ext) = p.extension() {
            if ext == "cpp" {
                let name = p.file_name().unwrap().to_str().unwrap();
                // The Rust binary provides its own 'main' (see src/main.rs,
                // dispatching to the cadical/mobical apps by program name),
                // so the C++ application entry points are not compiled.
                if name == "mobical.cpp" || name == "cadical.cpp" { continue; }
                build.file(&p);
            }
        }
    }
    build.compile("cadicalcpp");
    // compile citten.c as C (the 'kitten' sub-solver, renamed in 3.1.0)
    let mut cbuild = cc::Build::new();
    cbuild.opt_level(3);
    cbuild.define("NDEBUG", None);
    cbuild.include(&src);
    cbuild.file(src.join("citten.c"));
    cbuild.compile("kitten");
    println!("cargo:rustc-link-lib=stdc++");
}
