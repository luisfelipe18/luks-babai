# SPDX-License-Identifier: MIT OR Apache-2.0
"""Smoke tests for ``luks_babai`` workspace scaffolding (WO-00)."""

from __future__ import annotations

import luks_babai as lb


def test_package_version() -> None:
    """Verify compiled PyO3 extension exposes workspace version 0.0.1."""
    assert lb.__version__ == "0.0.1"
    assert lb.version() == "0.0.1"
