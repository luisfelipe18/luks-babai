// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1–§6]` Error types for the String Isomorphism core (`lb-core`).

use lb_comb::CombError;
use lb_perm::PermError;
use thiserror::Error;

/// Errors returned by String Isomorphism routines in `lb-core`.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CoreError {
    /// Underlying permutation group error.
    #[error(transparent)]
    Perm(#[from] PermError),

    /// Underlying combinatorial structure error (`lb-comb`).
    #[error(transparent)]
    Comb(#[from] CombError),

    /// Domain lengths of strings, coset, window, or block tower do not match.
    #[error("domain length mismatch: expected {expected}, got {actual}")]
    DomainMismatch {
        /// Expected domain length.
        expected: usize,
        /// Actual domain length provided.
        actual: usize,
    },

    /// Window is invalid (points out of bounds, duplicates, or not invariant under the group).
    #[error("invalid window: {reason}")]
    InvalidWindow {
        /// Explanation of the violated precondition.
        reason: &'static str,
    },

    /// Execution aborted cleanly via external cancellation flag.
    #[error("computation cancelled")]
    Cancelled,

    /// Configured maximum recursive step budget was exceeded.
    #[error("maximum step budget ({max_steps}) exceeded")]
    StepLimitExceeded {
        /// The configured maximum step limit.
        max_steps: u64,
    },

    /// Resource limit guard triggered (e.g. combinatorial table overflow).
    #[error("resource limit exceeded: {reason}")]
    ResourceLimit {
        /// Description of the exceeded resource limit.
        reason: String,
    },
}
