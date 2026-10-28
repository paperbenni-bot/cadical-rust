// Stub port of legacy/src/cadical.cpp (App::main)
// NOTE: the real CLI is still provided by the C++ main linked in via build.rs.

#[allow(dead_code)]
pub struct App;

impl App {
    #[allow(dead_code)]
    pub fn new() -> App { App }
    #[allow(dead_code)]
    pub fn main(&mut self, _args: Vec<String>) -> i32 { unimplemented!() }
}
