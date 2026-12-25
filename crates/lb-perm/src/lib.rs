// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1, §2.8, §3.1, §A.1]` Permutation group algorithms for `luks-babai`.
//!
//! Built from scratch following Helfgott, Bajpai, and Dona (`arXiv:1710.04574`),
//! Schweitzer and Wiebking (`arXiv:1806.07466`, §9 canonical generating sets),
//! and Seress (*Permutation Group Algorithms*, 2003).

#![forbid(unsafe_code)]

use num_bigint as _;
use num_integer as _;
use num_traits as _;
use serde as _;
use thiserror as _;
use tracing as _;

/// `[HBD §2, p. 3]` Domain element type (`0..n`).
pub type Point = u32;

/// Returns the crate version string (`[HBD]` workspace scaffolding sanity check).
#[must_use]
pub const fn crate_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use proptest as _;

    use super::*;

    #[test]
    fn version_matches_workspace() {
        assert_eq!(crate_version(), "0.0.1");
    }
}
