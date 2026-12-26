// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §A.2]` Execution context (`Ctx`) holding parameters, deterministic telemetry,
//! recursion depth, and optional cancellation flag.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

use crate::error::CoreError;
use crate::params::Params;
use crate::stats::Stats;

/// `[HBD §A.2]` Mutable execution context threaded through all String Isomorphism routines.
#[derive(Debug, Clone)]
pub struct Ctx {
    /// Algorithmic parameters.
    pub params: Params,
    /// Collected deterministic execution statistics.
    pub stats: Stats,
    /// Current recursion depth.
    pub depth: usize,
    /// Optional external cancellation token (e.g. from Python signal handling).
    pub cancel_flag: Option<Arc<AtomicBool>>,
}

impl Default for Ctx {
    fn default() -> Self {
        Self::new(Params::default())
    }
}

impl Ctx {
    /// Creates a fresh context with the given parameters.
    #[must_use]
    pub fn new(params: Params) -> Self {
        Self {
            params,
            stats: Stats::default(),
            depth: 0,
            cancel_flag: None,
        }
    }

    /// Attaches an external atomic cancellation flag.
    #[must_use]
    pub fn with_cancel_flag(mut self, flag: Arc<AtomicBool>) -> Self {
        self.cancel_flag = Some(flag);
        self
    }

    /// Records a recursive frame entry, checking cancellation and step-limit guards.
    pub fn enter_frame(&mut self, rho: u32) -> Result<(), CoreError> {
        if let Some(flag) = &self.cancel_flag {
            if flag.load(Ordering::Relaxed) {
                return Err(CoreError::Cancelled);
            }
        }
        self.depth += 1;
        self.stats.observe_frame(self.depth, rho);
        if let Some(limit) = self.params.max_steps {
            if self.stats.total_steps > limit {
                return Err(CoreError::StepLimitExceeded { max_steps: limit });
            }
        }
        Ok(())
    }

    /// Marks exit from a recursive frame.
    pub fn exit_frame(&mut self) {
        debug_assert!(self.depth > 0);
        self.depth = self.depth.saturating_sub(1);
    }

    /// Records an algorithmic branch span label if branch recording is enabled.
    pub fn record_branch(&mut self, label: &'static str) {
        if self.params.record_branches {
            self.stats.record_branch(label);
        }
    }
}
