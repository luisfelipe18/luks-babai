// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1, §2.8, §3.1, §A.1]` Permutation group algorithms for `luks-babai`.
//!
//! Built from scratch following Helfgott, Bajpai, and Dona (`arXiv:1710.04574`),
//! Schweitzer and Wiebking (`arXiv:1806.07466`, §9 canonical generating sets),
//! and Seress (*Permutation Group Algorithms*, 2003).

#![forbid(unsafe_code)]

use tracing as _;

pub mod blocks;
pub mod bsgs;
pub mod canonical;
pub mod cartesian;
pub mod coset;
pub mod giant;
pub mod group;
pub mod hom;
pub mod johnson_group;
pub mod orbits;
pub mod perm;
pub mod point;
pub mod subgroups;

pub use blocks::{
    all_minimal_coarsenings, all_minimal_coarsenings_on_window, minimal_block_system,
    minimal_block_system_on_window, BlockSystem, BlockTower,
};
pub use bsgs::{schreier_sims, schreier_sims_with_base, Bsgs, BsgsLevel};
pub use canonical::{canonical_generators, lex_min_in_left_coset, lex_min_in_right_coset};
pub use cartesian::{cartesian_power_decomposition, CartesianDecomposition};
pub use coset::{LeftCoset, RightCoset};
pub use giant::{
    alt_generators_on_subset, contains_alt_on_subset, is_giant, is_symmetric,
    sym_generators_on_subset,
};
pub use group::PermGroup;
pub use hom::HomBsgs;
pub use johnson_group::{
    alt_k_subsets, identify_giant_k1, induce_k_subset_perm, k_subset_list, sym_k_subsets,
    verify_and_build_johnson_hom, wreath_product_action, JohnsonAction,
};
pub use orbits::{orbit_of, orbits, SchreierTree};
pub use perm::Perm;
pub use point::{PermError, Point};
pub use subgroups::{left_transversal, normal_closure, right_transversal, subgroup_by_predicate};

/// Returns the crate version string (`[HBD]` workspace scaffolding sanity check).
#[must_use]
pub const fn crate_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
