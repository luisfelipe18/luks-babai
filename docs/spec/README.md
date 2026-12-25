# Module Specifications Index (`docs/spec/`)

Each specification file in this directory maps a section of Helfgott, Bajpai,
and Dona (`[HBD]`, `arXiv:1710.04574`) or Babai (`[Bab19]`, `STOC 2019`) to its
implementing Rust modules and Work Orders (`WORKORDER.md`).

| Spec ID | Paper Section(s) | Crate & Module | Work Order |
|---|---|---|---|
| `01-perm-and-schreier-sims` | `[HBD §2.1.1–§2.1.2, Alg. 1, Ex. 2.1, §A.1]`, `[SW19 §9]` | `lb_perm::{perm, orbits, bsgs, group, subgroups, hom, blocks, canonical}` | `WO-01`, `WO-02` |
| `02-luks-and-graphs` | `[HBD §1, §2.2, Thm. 2.4, Ex. B.3]` | `lb_core::luks`, `lb_graph::{graph, reduction, bounded_degree}` | `WO-03` |
| `03-configurations-and-kwl` | `[HBD §2.3–§2.5, Alg. 2, Alg. 3, Ex. B.8–B.13]` | `lb_comb::{indexer, rel, kconfig, wl, coherent, partition}` | `WO-04` |
| `04-johnson-design-and-soj` | `[HBD §2.6–§2.8, §5.1–§5.2, Prop. 5.1, Thm. 5.3, Prop. 5.7, Prop. 5.8, Ex. B.15]` | `lb_comb::{twins, johnson, design, bipartite, soj}` | `WO-05` |
| `05-cameron-and-giant-hom` | `[HBD §2.8, §3.1, Thm. 3.1]` | `lb_perm::{johnson_group, cartesian}`, `lb_comb::cameron` | `WO-06` |
| `06-giant-primitive-and-reductions` | `[HBD §4.2, §5.3, §A.1–§A.2]` | `lb_core::{dispatch, align, giant_primitive, reduction}` | `WO-07` |
| `07-local-certificates-and-aggregation` | `[HBD §4.1, Prop. 4.4, §6.1–§6.2]` | `lb_core::{affected, certificates, aggregate}` | `WO-08` |
| `08-canonical-placement-and-babai19` | `[Bab19 §§4–17, Thm. 12.1]`, `[SW19 §9]` | `lb_perm::jordan_liebeck`, `lb_canon::*`, `lb_graph::canon` | `WO-09`, `WO-10` |
