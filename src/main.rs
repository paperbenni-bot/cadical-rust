#![forbid(unsafe_code)]

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let prog = args
        .first()
        .map(|a| {
            std::path::Path::new(a)
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default()
        })
        .unwrap_or_default();
    let code = if prog == "mobical" {
        cadical::mobical::mobical_main(args)
    } else {
        cadical::cadical::App::new().main(args)
    };
    std::process::exit(code);
}
