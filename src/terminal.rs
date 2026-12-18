// Ported from legacy/src/terminal.hpp and terminal.cpp

use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};

/// Whether `fd` refers to a terminal.
///
/// Under Miri the `isatty` foreign call is not supported, so output is
/// treated as a plain non-terminal pipe, disabling colours.
#[cfg(not(miri))]
fn is_tty(fd: i32) -> bool {
    unsafe { isatty(fd) != 0 }
}

#[cfg(miri)]
fn is_tty(_fd: i32) -> bool {
    false
}

pub struct Terminal {
    pub file: i32,
    pub connected: bool,
    pub use_colors: bool,
    pub reset_on_exit: bool,
}

impl Terminal {
    pub fn new(fd: i32) -> Self {
        let connected = is_tty(fd);
        Terminal {
            file: fd,
            connected,
            use_colors: connected,
            reset_on_exit: false,
        }
    }

    pub fn disable(&mut self) {
        self.reset();
        self.connected = false;
        self.use_colors = false;
    }

    pub fn force_colors(&mut self) {
        self.use_colors = true;
        self.connected = true;
    }

    pub fn force_no_colors(&mut self) {
        self.use_colors = false;
    }

    pub fn force_reset_on_exit(&mut self) {
        self.reset_on_exit = true;
    }

    pub fn colors(&self) -> bool {
        self.use_colors
    }

    fn write_str(&self, s: &str) {
        match self.file {
            2 => {
                let _ = write!(std::io::stderr(), "{}", s);
            }
            _ => {
                let _ = write!(std::io::stdout(), "{}", s);
            }
        }
    }

    fn escape(&self) {
        if self.connected {
            self.write_str("\x1b[");
        }
    }

    fn color(&self, color: i32, bright: bool) {
        if !self.use_colors {
            return;
        }
        debug_assert!(self.connected);
        self.escape();
        let b = if bright { '1' } else { '0' };
        match self.file {
            2 => {
                let _ = write!(std::io::stderr(), "{};{}m", b, color);
            }
            _ => {
                let _ = write!(std::io::stdout(), "{};{}m", b, color);
            }
        }
        self.flush();
    }

    fn code(&self, s: &str) {
        if !self.connected {
            return;
        }
        self.escape();
        self.write_str(s);
        self.flush();
    }

    pub fn red(&self, bright: bool) {
        self.color(31, bright);
    }
    pub fn green(&self, bright: bool) {
        self.color(32, bright);
    }
    pub fn yellow(&self, bright: bool) {
        self.color(33, bright);
    }
    pub fn blue(&self, bright: bool) {
        self.color(34, bright);
    }
    pub fn magenta(&self, bright: bool) {
        self.color(35, bright);
    }
    pub fn black(&self, bright: bool) {
        self.color(90, bright);
    }
    pub fn cyan(&self, bright: bool) {
        self.color(96, bright);
    }

    pub fn bold(&self) {
        self.code("1m");
    }
    pub fn normal(&self) {
        self.code("0m");
    }
    pub fn inverse(&self) {
        self.code("7m");
    }
    pub fn underline(&self) {
        self.code("4m");
    }

    pub fn cursor(&self, on: bool) {
        self.code(if on { "?25h" } else { "?25l" });
    }

    pub fn erase_until_end_of_line(&self) {
        self.code("K");
    }

    pub fn erase_line_if_connected_otherwise_new_line(&self) {
        if self.connected {
            self.code("1G");
        } else {
            self.write_str("\n");
            self.flush();
        }
    }

    pub fn reset(&self) {
        if !self.connected {
            return;
        }
        self.erase_until_end_of_line();
        self.cursor(true);
        self.normal();
        self.flush();
    }

    pub fn flush(&self) {
        match self.file {
            2 => {
                let _ = std::io::stderr().flush();
            }
            _ => {
                let _ = std::io::stdout().flush();
            }
        }
    }

    pub fn bright_magenta_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[1;35m"
        } else {
            ""
        }
    }
    pub fn magenta_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;35m"
        } else {
            ""
        }
    }
    pub fn blue_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;34m"
        } else {
            ""
        }
    }
    pub fn bright_blue_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[1;34m"
        } else {
            ""
        }
    }
    pub fn yellow_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;33m"
        } else {
            ""
        }
    }
    pub fn bright_yellow_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[1;33m"
        } else {
            ""
        }
    }
    pub fn green_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;32m"
        } else {
            ""
        }
    }
    pub fn red_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;31m"
        } else {
            ""
        }
    }
    pub fn cyan_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0;96m"
        } else {
            ""
        }
    }
    pub fn bright_red_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[1;31m"
        } else {
            ""
        }
    }
    pub fn normal_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[0m"
        } else {
            ""
        }
    }
    pub fn bold_code(&self) -> &'static str {
        if self.use_colors {
            "\x1b[1m"
        } else {
            ""
        }
    }
}

impl Drop for Terminal {
    fn drop(&mut self) {
        if self.reset_on_exit {
            self.reset();
        }
    }
}

#[cfg(not(miri))]
extern "C" {
    fn isatty(fd: i32) -> i32;
}

/// Globally shared terminal state (`TOUT` / `TERR`).
///
/// These used to be `static mut Terminal`, which made every access a
/// shared reference to a mutable static (UB) and every write a data
/// race.  A `static` must be `Sync`, and `Cell` is not, so the mutable
/// flags live in `AtomicBool`s.  Formatting is shared with `Terminal` by
/// formatting through a short-lived snapshot (`reset_on_exit` is false,
/// so the snapshot's `Drop` is a no-op).
pub struct GlobalTerminal {
    pub file: i32,
    connected: AtomicBool,
    use_colors: AtomicBool,
    reset_on_exit: AtomicBool,
}

impl GlobalTerminal {
    pub const fn new(file: i32) -> Self {
        GlobalTerminal {
            file,
            connected: AtomicBool::new(false),
            use_colors: AtomicBool::new(false),
            reset_on_exit: AtomicBool::new(false),
        }
    }

    /// Re-initialize from `file`, like the old
    /// `TOUT = Terminal::new(1)` assignment in `App::init`.
    pub fn init(&self) {
        let connected = is_tty(self.file);
        self.connected.store(connected, Ordering::Relaxed);
        self.use_colors.store(connected, Ordering::Relaxed);
        self.reset_on_exit.store(false, Ordering::Relaxed);
    }

    fn with_state<R>(&self, f: impl FnOnce(&Terminal) -> R) -> R {
        let terminal = Terminal {
            file: self.file,
            connected: self.connected.load(Ordering::Relaxed),
            use_colors: self.use_colors.load(Ordering::Relaxed),
            reset_on_exit: false,
        };
        f(&terminal)
    }

    pub fn disable(&self) {
        self.reset();
        self.connected.store(false, Ordering::Relaxed);
        self.use_colors.store(false, Ordering::Relaxed);
    }

    pub fn force_colors(&self) {
        self.use_colors.store(true, Ordering::Relaxed);
        self.connected.store(true, Ordering::Relaxed);
    }

    pub fn force_no_colors(&self) {
        self.use_colors.store(false, Ordering::Relaxed);
    }



    pub fn reset(&self) {
        if !self.connected.load(Ordering::Relaxed) {
            return;
        }
        self.erase_until_end_of_line();
        self.cursor(true);
        self.normal();
        self.flush();
    }

    pub fn flush(&self) {
        self.with_state(|t| t.flush());
    }

    pub fn red(&self, bright: bool) {
        self.with_state(|t| t.red(bright));
    }
    pub fn green(&self, bright: bool) {
        self.with_state(|t| t.green(bright));
    }
    pub fn yellow(&self, bright: bool) {
        self.with_state(|t| t.yellow(bright));
    }
    pub fn blue(&self, bright: bool) {
        self.with_state(|t| t.blue(bright));
    }
    pub fn magenta(&self, bright: bool) {
        self.with_state(|t| t.magenta(bright));
    }
    pub fn cyan(&self, bright: bool) {
        self.with_state(|t| t.cyan(bright));
    }

    pub fn bold(&self) {
        self.with_state(|t| t.bold());
    }
    pub fn normal(&self) {
        self.with_state(|t| t.normal());
    }
    pub fn underline(&self) {
        self.with_state(|t| t.underline());
    }

    pub fn cursor(&self, on: bool) {
        self.with_state(|t| t.cursor(on));
    }

    pub fn erase_until_end_of_line(&self) {
        self.with_state(|t| t.erase_until_end_of_line());
    }


    pub fn bright_magenta_code(&self) -> &'static str {
        self.with_state(|t| t.bright_magenta_code())
    }
    pub fn magenta_code(&self) -> &'static str {
        self.with_state(|t| t.magenta_code())
    }
    pub fn green_code(&self) -> &'static str {
        self.with_state(|t| t.green_code())
    }
    pub fn cyan_code(&self) -> &'static str {
        self.with_state(|t| t.cyan_code())
    }
    pub fn normal_code(&self) -> &'static str {
        self.with_state(|t| t.normal_code())
    }
}

pub static TOUT: GlobalTerminal = GlobalTerminal::new(1);

pub static TERR: GlobalTerminal = GlobalTerminal::new(2);
