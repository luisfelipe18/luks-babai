// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, p. 2 & §B, Ex. B.3]` Graph representations, I/O, and reductions to String Isomorphism.

#![forbid(unsafe_code)]

use lb_canon as _;
use serde as _;
use thiserror as _;
use tracing as _;

pub use lb_core::Symbol;
pub use lb_perm::Point;

/// Returns the crate version string.
#[must_use]
pub const fn crate_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use proptest as _;

    use super::*;

    #[test]
    fn version_and_canon_link() {
        assert_eq!(crate_version(), lb_canon::crate_version());
    }
}
