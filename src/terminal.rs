// Ported from legacy/src/terminal.hpp and terminal.cpp

use std::io::Write;

pub struct Terminal {
    pub file: i32,
    pub connected: bool,
    pub use_colors: bool,
    pub reset_on_exit: bool,
}

impl Terminal {
    pub fn new(fd: i32) -> Self {
        let connected = unsafe { isatty(fd) != 0 };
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
        assert!(self.connected);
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

    pub fn reset(&mut self) {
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

    pub fn bright_magenta_code(&self) -> &str {
        if self.use_colors {
            "\x1b[1;35m"
        } else {
            ""
        }
    }
    pub fn magenta_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;35m"
        } else {
            ""
        }
    }
    pub fn blue_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;34m"
        } else {
            ""
        }
    }
    pub fn bright_blue_code(&self) -> &str {
        if self.use_colors {
            "\x1b[1;34m"
        } else {
            ""
        }
    }
    pub fn yellow_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;33m"
        } else {
            ""
        }
    }
    pub fn bright_yellow_code(&self) -> &str {
        if self.use_colors {
            "\x1b[1;33m"
        } else {
            ""
        }
    }
    pub fn green_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;32m"
        } else {
            ""
        }
    }
    pub fn red_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;31m"
        } else {
            ""
        }
    }
    pub fn cyan_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0;96m"
        } else {
            ""
        }
    }
    pub fn bright_red_code(&self) -> &str {
        if self.use_colors {
            "\x1b[1;31m"
        } else {
            ""
        }
    }
    pub fn normal_code(&self) -> &str {
        if self.use_colors {
            "\x1b[0m"
        } else {
            ""
        }
    }
    pub fn bold_code(&self) -> &str {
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

extern "C" {
    fn isatty(fd: i32) -> i32;
}

pub static mut TOUT: Terminal = Terminal {
    file: 1,
    connected: false,
    use_colors: false,
    reset_on_exit: false,
};

pub static mut TERR: Terminal = Terminal {
    file: 2,
    connected: false,
    use_colors: false,
    reset_on_exit: false,
};
