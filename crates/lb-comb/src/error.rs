// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3–§2.8, §5.1–§5.2]` Error types for combinatorial structures in `lb-comb`.

use lb_perm::PermError;
use thiserror::Error;

/// Errors raised by relational structures, configurations, $k$-WL, and partitioning routines.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CombError {
    /// Underlying permutation group error.
    #[error(transparent)]
    Perm(#[from] PermError),

    /// Table size $m^k$ or monoid size $k^k$ exceeds safe bounds.
    #[error("combinatorial resource limit exceeded: {reason}")]
    ResourceLimit {
        /// Description of the exceeded limit.
        reason: String,
    },

    /// Arity $k$ is invalid for the requested operation (e.g., $k = 0$ or $k \ne 2$).
    #[error("invalid arity: expected {expected}, got {actual}")]
    InvalidArity {
        /// Description of expected arity.
        expected: &'static str,
        /// Actual arity provided.
        actual: usize,
    },

    /// Domain size or slice length does not match expected structure dimensions.
    #[error("domain mismatch: expected {expected}, got {actual}")]
    DomainMismatch {
        /// Expected size.
        expected: usize,
        /// Actual size.
        actual: usize,
    },

    /// Element index is out of bounds for domain `0..domain_size`.
    #[error("element {element} out of bounds for domain size {domain_size}")]
    ElementOutOfBounds {
        /// Offending element index.
        element: u32,
        /// Size of domain $\Gamma$.
        domain_size: usize,
    },

    /// Partition structure does not satisfy Configuration axioms (`[HBD Def. 2.5]`).
    #[error("structure is not a valid configuration: {reason}")]
    NotConfiguration {
        /// Explanation of which axiom failed.
        reason: &'static str,
    },

    /// Configuration does not satisfy Coherent Configuration axioms (`[HBD Def. 2.8]`).
    #[error("configuration is not coherent")]
    NotCoherent,

    /// Operation requires a homogeneous coherent configuration (`[HBD Def. 2.14]`).
    #[error("coherent configuration is not homogeneous")]
    NotHomogeneous,

    /// Colored partition or subset violates partition invariants.
    #[error("invalid partition: {reason}")]
    InvalidPartition {
        /// Explanation of violated partition invariant.
        reason: &'static str,
    },
}
