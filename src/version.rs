// Ported from legacy/src/version.cpp and legacy/src/version.hpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

pub fn version() -> &'static str {
    "3.0.1"
}

pub fn copyright() -> &'static str {
    "Copyright (c) 2016-2026"
}

pub fn authors() -> &'static str {
    "A. Biere, M. Fleury, N. Froleyks, K. Fazekas, F. Pollitt, T. Faller"
}

pub fn affiliations() -> &'static str {
    "JKU Linz, University of Freiburg, TU Wien"
}

pub fn signature() -> &'static str {
    "cadical-3.0.1"
}

pub fn identifier() -> &'static str {
    "0"
}

pub fn compiler() -> &'static str {
    "rustc"
}

pub fn date() -> &'static str {
    "0"
}

pub fn flags() -> &'static str {
    "0"
}

impl Internal {}
