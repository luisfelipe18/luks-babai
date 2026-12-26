// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1, §2.8, §3.1, §A.1]` Permutation group algorithms for `luks-babai`.
//!
//! Built from scratch following Helfgott, Bajpai, and Dona (`arXiv:1710.04574`),
//! Schweitzer and Wiebking (`arXiv:1806.07466`, §9 canonical generating sets),
//! and Seress (*Permutation Group Algorithms*, 2003).

#![forbid(unsafe_code)]

use tracing as _;

pub mod bsgs;
pub mod group;
pub mod orbits;
pub mod perm;
pub mod point;

pub use bsgs::{schreier_sims, schreier_sims_with_base, Bsgs, BsgsLevel};
pub use group::PermGroup;
pub use orbits::{orbit_of, orbits, SchreierTree};
pub use perm::Perm;
pub use point::{PermError, Point};

/// Returns the crate version string (`[HBD]` workspace scaffolding sanity check).
#[must_use]
pub const fn crate_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
