// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §A.2]` Tunable algorithmic thresholds and execution parameters for `lb-core`.

use serde::{Deserialize, Serialize};

/// `[HBD §2.2, §A.2]` Algorithm configuration parameters for String Isomorphism.
///
/// Defaults preserve faithful deterministic execution matching `[HBD]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Params {
    /// Groups of order $\le$ `brute_force_order` are solved directly by deterministic
    /// BSGS traversal without further structural recursion.
    pub brute_force_order: u64,
    /// Optional hard limit on total recursive frames before returning [`crate::CoreError::StepLimitExceeded`].
    pub max_steps: Option<u64>,
    /// Whether to record detailed branch-span names into [`crate::Stats`].
    pub record_branches: bool,
}

impl Default for Params {
    fn default() -> Self {
        Self {
            brute_force_order: 24,
            max_steps: None,
            record_branches: true,
        }
    }
}
