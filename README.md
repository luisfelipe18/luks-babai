# luks-babai

A faithful reference implementation, in **Rust** with **Python** bindings, of
László Babai's quasipolynomial-time Graph Isomorphism algorithm, built on
Eugene Luks' group-theoretic framework and following Harald Helfgott's
exposition and corrected analysis (`exp(O((log n)^3))`), plus
quasipolynomial-time canonical labeling.

> **Status:** planning. See [PLAN.md](PLAN.md) for the full implementation plan.

## Planned features

- String Isomorphism under permutation groups (Luks + Babai).
- Graph isomorphism, automorphism groups, and canonical forms.
- A from-scratch permutation group toolkit (Schreier–Sims, block systems,
  action homomorphisms, giant recognition, Cameron structure detection).
- Weisfeiler–Leman refinement, coherent configurations, Design Lemma,
  Split-or-Johnson.
- Deterministic by default; tracing mode showing which branch of the
  algorithm is taken.
- Python package `luks-babai` on PyPI, interoperable with networkx and numpy.

This is a research/educational implementation: it is **not** intended to
compete with practical solvers such as nauty, Traces, or bliss.

## Main references

- H. A. Helfgott, *Isomorphismes de graphes en temps quasi-polynomial (d'après
  Babai et Luks, Weisfeiler–Leman, …)*, Séminaire Bourbaki, arXiv:1701.04372;
  English translation with J. Bajpai and D. Dona, arXiv:1710.04574.
- L. Babai, *Graph Isomorphism in Quasipolynomial Time*, arXiv:1512.03547.
- L. Babai, *Canonical form for graphs in quasipolynomial time*, STOC 2019.
- E. M. Luks, *Isomorphism of graphs of bounded valence can be tested in
  polynomial time*, JCSS 1982.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option. Unless you explicitly state otherwise, any contribution
intentionally submitted for inclusion in this work shall be dual licensed as
above, without any additional terms or conditions.
