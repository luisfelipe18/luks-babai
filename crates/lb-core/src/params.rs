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
    /// Optional explicit threshold $m \ge \text{giant\_threshold}$ above which a Cameron–Maróti
    /// giant quotient $\Alt(\Gamma)$ enters the Babai giant branch (`[HBD §3.1, l. 1045]`).
    ///
    /// When `None`, uses the faithful logarithmic threshold $m \ge \max(7, \lfloor \log_2 n \rfloor + 1)$.
    pub giant_threshold: Option<usize>,
    /// When `true`, runs constructive Cameron–Maróti detection even when $|H| < r^{1 + \log_2 r}$
    /// (useful for exercising giant branches on moderate-sized test groups $\Alt_m^{(k)}$).
    pub force_cameron_test: bool,
    /// Optional hard limit on total recursive frames before returning [`crate::CoreError::StepLimitExceeded`].
    pub max_steps: Option<u64>,
    /// Whether to record detailed branch-span names into [`crate::Stats`].
    pub record_branches: bool,
}

impl Default for Params {
    fn default() -> Self {
        Self {
            brute_force_order: 24,
            giant_threshold: None,
            force_cameron_test: false,
            max_steps: None,
            record_branches: true,
        }
    }
}

impl Params {
    /// `[HBD §3.1, l. 1045]` Effective giant threshold $m_{\min}(n)$ for window size `window_len`.
    #[must_use]
    pub fn effective_giant_threshold(&self, window_len: usize) -> usize {
        self.giant_threshold
            .unwrap_or_else(|| (window_len.max(2).ilog2() as usize + 1).max(7))
    }
}
