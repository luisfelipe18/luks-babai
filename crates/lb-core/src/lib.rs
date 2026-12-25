// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, §2.2, §§3–6, §A]` Quasipolynomial-time String Isomorphism engine.
//!
//! Implements Luks's group-theoretic recursion, Cameron–Maróti giant
//! homomorphisms, primitive giant symmetry breaking, local certificates
//! (Unaffected Stabilizers Lemma), certificate comparison, and aggregation.

#![forbid(unsafe_code)]
#![deny(clippy::disallowed_types)]

use num_bigint as _;
use rayon as _;
use serde as _;
use serde_json as _;
use thiserror as _;
use tracing as _;

pub use lb_comb::Color;
pub use lb_perm::Point;

/// `[HBD §1, p. 2]` Alphabet symbol identifier for strings $\mathbf{x} : \Omega \to \Sigma$.
pub type Symbol = u32;

/// Returns the crate version string.
#[must_use]
pub const fn crate_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use proptest as _;

    use super::*;

    #[test]
    fn version_and_comb_link() {
        assert_eq!(crate_version(), lb_comb::crate_version());
    }
}
