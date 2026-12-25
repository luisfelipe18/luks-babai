// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1]` PyO3 native extension module (`luks_babai._native`).

#![deny(unsafe_op_in_unsafe_fn)]

use lb_canon as _;
use lb_comb as _;
use lb_core as _;
use lb_perm as _;
use pyo3::prelude::*;

/// Returns the package version of the compiled Rust core (`[HBD]` workspace bridge).
#[pyfunction]
#[must_use]
pub fn version() -> &'static str {
    lb_graph::crate_version()
}

/// Native Python extension module `luks_babai._native`.
#[pymodule]
pub fn _native(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", version())?;
    m.add_function(wrap_pyfunction!(version, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_version_matches_graph_crate() {
        assert_eq!(version(), "0.0.1");
    }
}
