// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[Bab19 §§4–17]`, `[SW19 §9]` Quasipolynomial-time string canonization.
//!
//! Implements Canonical Placement Cosets (`CP`), the Chain Rule, Left and
//! Right Descent, Large Window canonization, and Babai's strongly canonical
//! $(2t)$-ary relation $\widetilde{R}(\mathbf{x})$ via Jordan–Liebeck Sandwich
//! subsets on asymmetric test sets.

#![forbid(unsafe_code)]
#![deny(clippy::disallowed_types)]

use rayon as _;
use serde as _;
use thiserror as _;
use tracing as _;

pub use lb_comb::Color;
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
    fn version_and_core_link() {
        assert_eq!(crate_version(), lb_core::crate_version());
    }
}
