# Changelog

All notable changes to `luks-babai` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.0.1] - 2026-12-25

### Added
- Paper-grounded architectural specification (`PLAN.md`) and master engineering
  work orders (`WORKORDER.md`, `WO-00`–`WO-12`).
- Cargo workspace scaffolding (`lb-perm`, `lb-comb`, `lb-core`, `lb-canon`,
  `lb-graph`, `lb-py`) with `#![forbid(unsafe_code)]` and `clippy.toml`
  canonicity lint rules (`WO-00`).
- Maturin + PyO3 (`abi3-py39`) Python package skeleton `luks_babai` with strict
  type stubs and cross-platform GitHub Actions CI (`WO-00`).
