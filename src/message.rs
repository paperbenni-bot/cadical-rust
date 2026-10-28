// Ported from legacy/src/message.hpp and message.cpp

#[macro_export]
macro_rules! LINE {
    () => {};
}

#[macro_export]
macro_rules! MSG {
    ($($t:tt)*) => {};
}

#[macro_export]
macro_rules! PHASE {
    ($($t:tt)*) => {};
}

#[macro_export]
macro_rules! SECTION {
    ($($t:tt)*) => {};
}

#[macro_export]
macro_rules! VERBOSE {
    ($($t:tt)*) => {};
}

pub fn print_prefix(prefix: &str) {
    print!("{}", prefix);
}

pub fn fatal_message_start() {
    print!("cadical: fatal error: ");
}

pub fn fatal_message_end() {
    println!();
}

pub fn fatal(msg: &str) -> ! {
    fatal_message_start();
    print!("{}", msg);
    fatal_message_end();
    std::process::abort();
}

pub fn warning(msg: &str) {
    eprintln!("cadical: warning: {}", msg);
}

pub fn error_message_start() {
    eprint!("cadical: error: ");
}

pub fn error_message_end() -> ! {
    eprintln!();
    std::process::exit(1);
}

pub fn error(msg: &str) -> ! {
    error_message_start();
    eprint!("{}", msg);
    error_message_end()
}
