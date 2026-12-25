// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3–§2.8, §5.1–§5.2]` Combinatorial structures and partitioning algorithms.
//!
//! Implements $k$-ary relational structures, canonical refinement functors
//! $F_1, F_2, F_3$ ($k$-ary Weisfeiler–Leman), coherent configurations,
//! constructive Johnson scheme identification, the Design Lemma, and the
//! three-part Split-or-Johnson theorem.

#![forbid(unsafe_code)]
#![deny(clippy::disallowed_types)]

use rayon as _;
use serde as _;
use thiserror as _;
use tracing as _;

pub use lb_perm::Point;

/// `[HBD §2.3]` Canonical color identifier (`0..r` ordered lexicographically per `Ex. B.9`).
pub type Color = u32;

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
    fn version_and_perm_link() {
        assert_eq!(crate_version(), lb_perm::crate_version());
    }
}
