// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, p. 2 & §B, Ex. B.3]` Graph representations, I/O, GI → SI reductions, and
//! bounded-degree polynomial-time Graph Isomorphism.

#![forbid(unsafe_code)]
#![deny(clippy::disallowed_types)]

use lb_canon as _;
use tracing as _;

pub mod bounded_degree;
pub mod graph;
pub mod io;
pub mod reduction;

pub use graph::{Graph, GraphError};
pub use io::{from_digraph6, from_dimacs, from_edge_list, from_graph6, to_digraph6, to_graph6};
pub use lb_core::Symbol;
pub use lb_perm::Point;
pub use reduction::{
    graph_automorphisms_luks, graph_isomorphism_luks, graph_to_si, lift_perm_to_vertices,
    verify_graph_isomorphism, PairEncoding,
};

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
    fn version_and_canon_link() {
        assert_eq!(crate_version(), lb_canon::crate_version());
    }
}
