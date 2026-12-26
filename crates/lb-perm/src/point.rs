// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2, p. 3]` Domain points and permutation error types.

use thiserror::Error;

/// `[HBD §2, p. 3]` An element of a finite permutation domain $\Omega = \{0, \dots, n - 1\}$.
pub type Point = u32;

/// Errors raised when constructing or combining permutations and permutation groups.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum PermError {
    /// Image value is out of range `0..degree`.
    #[error("point {point} out of bounds for degree {degree}")]
    PointOutOfBounds {
        /// The offending point value.
        point: Point,
        /// The permutation domain degree.
        degree: usize,
    },

    /// Image array is not a bijection because `point` appears more than once.
    #[error("duplicate image {point} in permutation of degree {degree}")]
    DuplicateImage {
        /// The duplicated point value.
        point: Point,
        /// The permutation domain degree.
        degree: usize,
    },

    /// A cycle specification repeated a point across or within cycles.
    #[error("duplicate point {point} in cycle notation")]
    DuplicateCyclePoint {
        /// The repeated point value.
        point: Point,
    },

    /// Two permutations or a permutation and a group have incompatible degrees.
    #[error("degree mismatch: expected {expected}, got {actual}")]
    DegreeMismatch {
        /// Expected domain degree.
        expected: usize,
        /// Actual domain degree provided.
        actual: usize,
    },

    /// The domain degree exceeds `Point::MAX as usize`.
    #[error("degree {degree} exceeds maximum representable Point index")]
    DegreeOverflow {
        /// Requested degree.
        degree: usize,
    },

    /// Generator pairs do not induce a well-defined group homomorphism.
    #[error("generator pairs do not define a well-defined homomorphism")]
    InvalidHomomorphism,

    /// Operation requires a transitive action on the domain or window.
    #[error("group action is not transitive on the specified domain")]
    NotTransitive,

    /// Operation requires a giant group ($G \ge \Alt(\Gamma)$).
    #[error("group is not a giant (does not contain Alt(Gamma))")]
    NotGiant,

    /// Subset is invalid (contains duplicates or is not invariant under the group action).
    #[error("invalid subset: {reason}")]
    InvalidSubset {
        /// Explanation of why the subset is invalid.
        reason: &'static str,
    },

    /// Block system or tower violates partition, invariance, or refinement invariants.
    #[error("invalid block system: {reason}")]
    InvalidBlockSystem {
        /// Explanation of the violated invariant.
        reason: &'static str,
    },
}
