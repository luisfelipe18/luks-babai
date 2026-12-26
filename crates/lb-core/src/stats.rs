// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §A.2]` Deterministic telemetry and algorithmic branch-coverage statistics.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

/// `[HBD §A.2]` Deterministic execution statistics collected during a String Isomorphism call.
///
/// Uses `BTreeMap` / `BTreeSet` exclusively (zero hash randomization) so identical inputs
/// produce byte-identical telemetry.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stats {
    /// Total number of recursive SI frames entered.
    pub total_steps: u64,
    /// Maximum recursion depth reached.
    pub max_depth: usize,
    /// Maximum block-tower potential $\rho$ observed.
    pub max_rho: u32,
    /// Hit count for each algorithmic branch label (e.g. `"luks.intransitive"`).
    pub branch_counts: BTreeMap<String, u64>,
    /// Distinct static branch labels hit during execution (used by `WO-12` branch-coverage gate).
    #[serde(skip)]
    pub hit_branches: BTreeSet<&'static str>,
}

impl Stats {
    /// Records one hit on algorithmic branch `label`.
    pub fn record_branch(&mut self, label: &'static str) {
        self.hit_branches.insert(label);
        *self.branch_counts.entry(label.to_owned()).or_insert(0) += 1;
    }

    /// Updates max recursion depth and max tower potential $\rho$.
    pub fn observe_frame(&mut self, depth: usize, rho: u32) {
        self.total_steps += 1;
        if depth > self.max_depth {
            self.max_depth = depth;
        }
        if rho > self.max_rho {
            self.max_rho = rho;
        }
    }
}
