# Implementation Plan — `luks-babai`

> A faithful reference implementation, in Rust with Python bindings, of the
> quasipolynomial-time Graph Isomorphism algorithm of **László Babai**, built on
> the group-theoretic framework of **Eugene Luks**, following the exposition and
> corrected `exp(O((log n)^3))` analysis of **Harald Helfgott** (with Appendix B
> by **Jitendra Bajpai** and **Daniele Dona**, `arXiv:1710.04574`), plus
> quasipolynomial-time **canonical labeling** (**Babai 2019**,
> **Schweitzer–Wiebking 2019**).

| | |
|---|---|
| Status | Detailed Architecture & Work Orders Ready (see [`WORKORDER.md`](WORKORDER.md)) |
| Languages | Rust (core workspace), Python ≥ 3.9 (PyO3/maturin bindings) |
| Build | Cargo workspace + [maturin](https://www.maturin.rs/) + [PyO3](https://pyo3.rs/) |
| License | Dual MIT / Apache-2.0 |
| Distribution | crates.io (core crates) and PyPI (`luks-babai`) |
| Language of code & docs | English |

---

## Table of contents

1. [Goals and non-goals](#1-goals-and-non-goals)
2. [References](#2-references)
3. [Mathematical specification (from `[HBD]`, `[Bab19]`, `[SW19]`)](#3-mathematical-specification-from-hbd-bab19-sw19)
4. [Design principles and algebraic conventions](#4-design-principles-and-algebraic-conventions)
5. [Repository layout](#5-repository-layout)
6. [Crate `lb-perm`: permutation group algorithms](#6-crate-lb-perm-permutation-group-algorithms)
7. [Crate `lb-comb`: configurations, Weisfeiler–Leman, Design Lemma, Split-or-Johnson](#7-crate-lb-comb-configurations-weisfeilerleman-design-lemma-split-or-johnson)
8. [Crate `lb-core`: String Isomorphism (Luks + Babai–Helfgott)](#8-crate-lb-core-string-isomorphism-luks--babaihelfgott)
9. [Crate `lb-canon`: quasipolynomial canonical labeling](#9-crate-lb-canon-quasipolynomial-canonical-labeling)
10. [Crates `lb-graph` and `lb-py` (Python package)](#10-crates-lb-graph-and-lb-py-python-package)
11. [Verification strategy and paper-derived golden tests](#11-verification-strategy-and-paper-derived-golden-tests)
12. [Tooling, CI and release](#12-tooling-ci-and-release)
13. [Milestones and execution DAG](#13-milestones-and-execution-dag)
14. [Risks and mitigations](#14-risks-and-mitigations)
15. [Complete traceability matrix (`[HBD]` & `[Bab19]` → code)](#15-complete-traceability-matrix-hbd--bab19--code)
16. [Glossary](#16-glossary)

---

## 1. Goals and non-goals

### Goals

- **G1 — Faithfulness.** Implement the algorithm strictly following Helfgott,
  Bajpai, and Dona (`arXiv:1710.04574`, `[HBD]`, the English translation of
  Helfgott's Bourbaki Exposé 1125 `arXiv:1701.04372` together with Appendix B).
  Every non-trivial type and function cites the exact section, algorithm,
  theorem, proposition, lemma, or exercise of `[HBD]` (or `[Bab19]` / `[SW19]`
  in `lb-canon`). Any implementation choice left open by the text is recorded in
  an *Implementation Note* (`docs/notes/NNNN-*.md`).
- **G2 — Correctness.** Every returned isomorphism is verified edge-by-edge /
  position-by-position; every returned automorphism group has its generators
  verified; debug builds assert lemma preconditions (e.g. `k > max(8, 2 + log₂ n₀)`,
  block-tower potential decrease); outputs are cross-checked against independent
  oracles (nauty, GAP, SymPy, networkx) and Appendix B's worked problems.
- **G3 — Determinism.** The default build is 100% deterministic (same input ⇒
  same output, same canonical form, same trace, independent of thread count).
  An optional Las Vegas `randomized` Cargo feature accelerates selected group
  subroutines, always paired with deterministic verification.
- **G4 — Canonical labeling.** Compute canonical forms and canonical placement
  cosets for strings and graphs in quasipolynomial time following Babai (`[Bab19]`)
  and Schweitzer–Wiebking (`[SW19]`).
- **G5 — Usability.** Clean Python API interoperable with `networkx`, `numpy`,
  `scipy.sparse`, and plain edge lists; typed (`.pyi` stubs); prebuilt wheels
  for Linux, macOS, and Windows on PyPI.
- **G6 — Pedagogy.** Structured tracing (`tracing` spans exportable to JSON)
  recording every recursion branch, window growth step, individualization cost,
  and block-tower potential `(n, ρ)`.

### Non-goals

- Competing with practical solvers (nauty, Traces, bliss, saucy, dejavu) in
  wall-clock speed. **No practical heuristic shortcuts** (nauty-style search
  trees or ad-hoc invariant pruning) are introduced into the algorithm. Base
  cases use brute force or Luks coset enumeration only where authorized by
  `[HBD]` (`§3.1`, `§A.2`).
- General group isomorphism or hypergraph isomorphism beyond reductions directly
  supported by String Isomorphism and string canonization.

---

## 2. References

| Key | Reference | Role |
|---|---|---|
| **[HBD]** | H. A. Helfgott (with Appendix B and English translation by J. Bajpai and D. Dona), *Graph Isomorphisms in quasi-polynomial time*, `arXiv:1710.04574v1` (Oct 2017) | **Primary specification** (all `§`, `Alg.`, `Thm.`, `Prop.`, `Lemma`, `Def.`, `Ex.` numbers refer to this text) |
| [Hel17] | H. A. Helfgott, *Isomorphismes de graphes en temps quasi-polynomial (d'après Babai et Luks, Weisfeiler–Leman…)*, Séminaire Bourbaki, 69e année, 2016–2017, exp. 1125, *Astérisque* 407 (2019), 135–182 (`arXiv:1701.04372`) | French original of `[HBD]` (main body + Appendix A) |
| [Bab15] | L. Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547` (v2+, Jan 2017 correction); Extended Abstract in *STOC 2016*, 684–697 | Original quasipolynomial GI algorithm |
| **[Bab19]** | L. Babai, *Canonical Form for Graphs in Quasipolynomial Time: Preliminary Report*, *Proc. 51st ACM STOC* (2019), 1237–1246 (`doi:10.1145/3313276.3316356`) | **Primary canonization specification** (Canonical Placement Cosets + Theorem 12.1 `(2t)`-ary relation) |
| **[SW19]** | P. Schweitzer, D. Wiebking, *A unifying method for the design of algorithms canonizing combinatorial objects*, *STOC 2019* (`arXiv:1806.07466`) | Canonical generating sets (`§9`) and labeling-coset plumbing |
| [Luk82] | E. M. Luks, *Isomorphism of graphs of bounded valence can be tested in polynomial time*, *JCSS* 25 (1982), 42–65 | Luks's SI framework, Schreier–Sims (`Alg. 1`), minimal block systems |
| [BL83] | L. Babai, E. M. Luks, *Canonical labeling of graphs*, *Proc. 15th ACM STOC* (1983), 171–183 | Chain Rule and Descent for canonical placement cosets |
| [FHL80] | M. Furst, J. Hopcroft, E. Luks, *Polynomial-time algorithms for permutation groups*, *21st IEEE FOCS* (1980), 36–41 | Bounded-index subgroup construction (`[HBD Ex. 2.1(b)]`) |
| [BLS87] | L. Babai, E. M. Luks, Á. Seress, *Permutation groups in NC*, *Proc. 19th ACM STOC* (1987), 409–420 | Constructive identification of `Alt_m^(k)` (`[HBD §2.8]`) and Cameron reductions |
| [Cam81] | P. J. Cameron, *Finite permutation groups and finite simple groups*, *Bull. LMS* 13 (1981), 1–22 | Classification of large primitive permutation groups |
| [Mar02] | A. Maróti, *On the orders of primitive groups*, *J. Algebra* 258 (2002), 631–640 | Explicit bound `|H| < r^{1 + log₂ r}` (`[HBD Thm. 3.1]`) |
| [Pyb93] | L. Pyber, *On the orders of doubly transitive permutation groups, elementary estimates*, *J. Combin. Theory Ser. A* 62 (1993), 361–366 | CFSG-free 2-transitive bound (`[HBD §3.1]`) |
| [Pyb16] | L. Pyber, *A CFSG-free analysis of Babai's quasipolynomial GI algorithm*, `arXiv:1605.08266` | CFSG-free Unaffected Stabilizers threshold (`[HBD §4.1]`) |
| [RCW75] | D. K. Ray-Chaudhuri, R. M. Wilson, *On t-designs*, *Osaka J. Math.* 12 (1975), 737–744 | Generalized Fisher inequality `b ≥ C(v, s)` (`[HBD Prop. 2.20, Ex. B.14]`) |
| [WL68] | B. Weisfeiler, A. Leman, *The reduction of a graph to canonical form and the algebra which appears therein*, *NTI Ser. 2* 9 (1968), 12–16 | Coherent closure |
| [Ser03] | Á. Seress, *Permutation Group Algorithms*, Cambridge Univ. Press, 2003 | Standard CGT algorithms |
| [CFI92] | J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph identification*, *Combinatorica* 12 (1992), 389–410 | Hard `k`-WL test instances |

---

## 3. Mathematical specification (from `[HBD]`, `[Bab19]`, `[SW19]`)

### 3.1 String Isomorphism and Graph Reduction (`[HBD §1, §2.2]`)

- **Domain and strings:** Let `Ω = {0, …, n−1}` (`n = |Ω|`) and `Σ` be a finite
  ordered alphabet. A string is a map `x : Ω → Σ`.
- **Right group action (`[HBD §2, p. 3]`):** A permutation `g ∈ Sym(Ω)` acts on
  points on the right (`r ↦ r^g`, with `(r^g)^h = r^{gh}`) and on strings via
  `x^g(r) = x(r^{g⁻¹})`, so `x^g = y ⟺ ∀ r ∈ Ω, x(r) = y(r^g)`.
- **Tuples (`[HBD §2, p. 3]`):** For `x⃗ = (x₁, …, x_k) ∈ Γ^k`:
  - `g ∈ Sym(Γ)` acts componentwise: `x⃗^g = (x₁^g, …, x_k^g)`;
  - any map `φ ∈ 𝔐({1, …, k})` (not necessarily injective) acts on indices on
    the left: `(φ(x⃗))_r = x_{φ(r)}`.
- **Windowed / partial isomorphisms (`[HBD Def. 2.2]`):** For `K ⊆ Sym(Ω)` and
  window `Δ ⊆ Ω`,
  `Iso_K^Δ(x, y) = { τ ∈ K : x(r) = y(r^τ) ∀ r ∈ Δ }`, and
  `Aut_K^Δ(x) = Iso_K^Δ(x, x)`.
  When `G ≤ Sym(Ω)` leaves `Δ` setwise invariant and `σ ∈ Sym(Ω)`,
  `Iso_{Gσ}^Δ(x, y)` is either `∅` or a right coset `Hτ` where
  `H = Aut_G^Δ(x) ≤ G`.
- **Fundamental identities (`[HBD §2.2, Eqs. (1)–(3)]`):**
  1. *Coset shift (`Eq. 1`):* `Iso_{Kσ}^Δ(x, y) = Iso_K^Δ(x, y^{σ⁻¹}) · σ`.
  2. *Union (`Eq. 2`):* `Iso_{K₁ ∪ K₂}^Δ(x, y) = Iso_{K₁}^Δ(x, y) ∪ Iso_{K₂}^Δ(x, y)`.
  3. *Chain Rule (`Eq. 3`):* For `G`-invariant `Δ₁`, if
     `Iso_{Gσ}^{Δ₁}(x, y) = G'τ` (with `G' = Aut_G^{Δ₁}(x)`), then
     `Iso_{Gσ}^{Δ₁ ∪ Δ₂}(x, y) = Iso_{G'}^{Δ₂}(x, y^{τ⁻¹}) · τ`.
  4. *Coset union into a single coset (`[HBD Thm. 2.4 proof, p. 7]`):* Given
     `G = ⋃_{i=1}^ℓ N σ_i` and non-empty `Iso_N(x, y^{σ_{i_j}⁻¹}) = H τ_{i_j}`
     (`j = 1, …, s`, where `H = Aut_N(x) = ⟨A⟩`), their union is the single
     right coset
     `⟨ A ∪ { (τ_{i_j} σ_{i_j})(τ_{i_1} σ_{i_1})⁻¹ : 2 ≤ j ≤ s } ⟩ · (τ_{i_1} σ_{i_1})`.
- **Graph Isomorphism → String Isomorphism (`[HBD §1, p. 2]`):**
  - Undirected simple graphs on `V` (`|V| = v`): `Ω = C(V, 2)` (unordered pairs,
    `n = v(v−1)/2`), `G = ι(Sym(V))`.
  - Directed or vertex/edge-colored graphs on `V`: `Ω = V × V` (ordered pairs,
    `n = v²`), diagonal `(u, u)` carries vertex color of `u`, off-diagonal
    `(u, w)` carries edge color / non-edge, `G = ι(Sym(V))` acting diagonally.

### 3.2 Tower of Block Systems, Luks Step, and Cameron Reduction (`[HBD §3.1, §A.1–A.2]`)

At every transitive call on `(G, Ω)`, the algorithm maintains a **tower of block
systems** (`[HBD §A.1]`)
`𝓑₁ ≺ 𝓑₂ ≺ … ≺ 𝓑_t = 𝓑` (`𝓑₁` = singletons, `r_i = |𝓑_i| / |𝓑_{i+1}| > 1`),
with complexity potential (`[HBD §A.2]`)
`ρ(𝓑₁, …, 𝓑_t) = ∑_{i=1}^{t-1} (2 ⌊log₂ r_i⌋ − 1) ≤ 2 log₂ n`.

1. **Intransitive `G` (`[HBD Thm. 2.4 Case 1, §3.1]`):** Split `Ω` into `G`-orbits
   `Ω₁, …, Ω_q` and fold with the Chain Rule (`Eq. 3`), restricting to each
   orbit and computing the pointwise stabilizer `G_{(Ω_i)}` via Schreier–Sims.
2. **Imprimitive `G` on `𝓑` (`[HBD §2.1.2, §A.1]`):** Refine the tower by
   appending a minimal block system `𝓑_{t+1}` of the `G`-action on `𝓑_t` and set
   `𝓑 ← 𝓑_{t+1}`, `N ← ker(G → Sym(𝓑))`, so `H = G/N` acts primitively on `𝓑`
   (`b = |𝓑| ≥ 2`).
3. **Small primitive quotient (`[HBD Thm. 3.1(a), §3.1]`):** Compute `|H|` via
   Schreier–Sims. If `|H| < b^{1 + log₂ b}` (or `b ≤ 24` and `H` is one of the
   small-degree Maróti exceptions `M₁₁, M₁₂, M₂₃, M₂₄`, handled by
   `|H| ≤ b^{2 log₂ b}` as in `[Bab19 §6]`), enumerate all `|H|` cosets of `N` in
   `G` (`Eq. 4`); each `N`-orbit lies inside a block of `𝓑` of size `n/b ≤ n/2`
   and inherits the intersected block tower (`[HBD §A.1]`).
4. **Large primitive quotient — Cameron–Maróti & Orbital Identification (`[HBD Thm. 3.1(b), §2.8, §3.1]`):**
   When `|H| ≥ b^{1 + log₂ b}` (with `b` above the small-degree threshold, or
   `Alt_b ≤ H` for any `b`):
   - **Direct giant (`k = 1, s = 1`):** If `Alt(𝓑) ≤ H` (`|H| ≥ b!/2`), let
     `G' = ψ_𝓑⁻¹(Alt(𝓑))` (index 1 or 2 in `G`), giving an explicit giant
     epimorphism `φ : G' → Alt(Γ)` with `Γ = 𝓑`, `m = b`.
   - **Cameron product-of-Johnson group (`[HBD Thm. 3.1(b)]`):** `H` has a normal
     subgroup `M ◁ H` of index `[H : M] ≤ 2^s s! ≤ b` and a system `𝓑'` of
     `m' = C(m, k)` blocks (`b = (m')^s`, `m ≥ 5`, `1 ≤ k < m/2`, `s ≥ 1`) on
     which `M` acts as `Alt_m^{(k)}`.
     - For `s > 1`, the distance-1 Johnson-in-one-coordinate orbital `ϒ` of `H`
       is the Cartesian power `J(m, k)^{□ s}`; incident edges `(x, y), (x, z) ∈ ϒ`
       lie in *different* Cartesian factors iff `(y, z) ∉ ϒ` and
       `|N_ϒ(y) ∩ N_ϒ(z)| = 2` (since in `J(m, k)` itself adjacent edges either
       close a triangle or have 4 common neighbors when `k ≥ 2`). Factoring `ϒ`
       into its `s` prime Cartesian coordinates yields the `s` block systems of
       size `m' = C(m, k)` and the normal subgroup `M` fixing the coordinates and
       acting evenly on the first factor (`[H : M] ≤ b`). Append `𝓑'` to the
       tower (`[HBD §A.1]`).
     - For `s = 1` (or on `𝓑'` after factoring `s > 1`), **§2.8 (`[HBD pp. 13–14]`
       & `Ex. B.15`)** constructs `Λ` (`|Λ| = m`), `ι : 𝓑' → 𝒮_k(Λ)`, and
       `φ : G' → Alt(Λ)` explicitly from the relations `R₁` (`|S₁ ∩ S₂| = k−1`)
       and `R_k` (`S₁ ∩ S₂ = ∅`), forming `B(x, y) = {z : (x, z) ∉ R_k, (y, z) ∈ R_k}`
       and `C(x, y) = 𝓑' ∖ ⋃_{z ∈ B(x, y)} {r : (z, r) ∈ R_k}` for `(x, y) ∈ R₁`
       (matching intersection numbers of `𝒥(m, k)` when `m ≤ (k+1)² − 2`, per
       `Ex. B.15`!).
   - **CFSG-free verification / fallback (`[HBD §3.1, pp. 18–19]`):** Whenever
     `H` is primitive, not 2-transitive, and not caught above, its Schurian
     orbital configuration `𝔖(H)` on `𝓑` is uniprimitive and can be passed
     directly to `Split-or-Johnson` (`§5.2`), eliminating any reliance on CFSG.
5. **Small giant threshold (`[HBD §3.1, p. 18]`):** Once `φ : G → Alt(Γ)` is
   built with `m = |Γ|`, if `m ≤ C_giant · log₂ n` (specifically whenever
   `m < max(10 · k_test, …)` so local certificates are not needed), enumerate
   `Alt(Γ)` via Luks (`m!/2 = n^{O(log n)}` cosets on blocks of size `≤ n/m`).

### 3.3 Combinatorial Pipeline: `F₁`, `F₂`, `F₃`, Design Lemma, Split-or-Johnson (`[HBD §2.3–2.7, §5]`)

1. **Canonical refinement functors (`[HBD §2.3–2.5, Ex. B.9]`):**
   - `F₁` (`[HBD Alg. 2]`): `k`-ary relational structure `→` `k`-ary partition
     structure, indexing subset bitvectors `a ⊆ 𝒞` **in lexicographic order**
     (`Ex. B.9` `canonord`) so color IDs are canonically ordered across inputs.
   - `F₂` (`[HBD §2.3, Def. 2.5]`): `k`-ary partition structure `→` `k`-ary
     configuration, refining each `x⃗ ∈ Γ^k` by
     `(ρ(x⃗), (c(τ(x⃗)))_{τ ∈ 𝔐({1,…,k})})` ordered lexicographically.
   - `F₃` (`[HBD Alg. 3]`): `k`-ary Weisfeiler–Leman refinement `→` coarsest
     `k`-ary coherent configuration (`Ex. B.8`), iterating sparse count vectors
     of `z ∈ Γ` (`≤ |Γ|` nonzero entries) in `O(k² |Γ|^{2k+1} log |Γ|)` time
     with lexicographic color indexing (`Ex. B.9`).
2. **Design Lemma (`[HBD §5.1, Prop. 5.1 & Lemma 5.2]`):**
   Given a `k`-ary coherent configuration `𝔛 = (Γ, c)` (`2 ≤ k ≤ |Γ|/2`,
   `1/2 ≤ α < 1`) with no twin class of size `> α|Γ|`, brute-force search over
   tuples `x⃗ ∈ Γ^ℓ` (`0 ≤ ℓ < k`) finds in `O(|Γ|^k)` time either:
   - *(a)* `0 ≤ ℓ < k` such that the 1-skeleton `𝔛_{x⃗}^{(1)}` has **no
     `α`-dominant color** (an `α`-coloring of `Γ`), or
   - *(b)* `0 ≤ ℓ < k − 1` such that `𝔛_{x⃗}^{(1)}` has an `α`-dominant color
     class `C` (`|C| ≥ α|Γ|`) and `𝔛_{x⃗}^{(2)}[C]` is a **non-clique**
     homogeneous classical coherent configuration.
3. **Three-part Split-or-Johnson (`[HBD §5.2]`):**
   Given a non-trivial homogeneous classical (`2`-ary) coherent configuration
   `𝔛'' = (Γ, c)` and `2/3 ≤ α < 1`:
   - **Imprimitive check (`[HBD §5.2, p. 25]`):** If some non-diagonal relation
     graph `𝒢_r` is disconnected, pick the first ("reddest") such `r`; its
     connected components have equal size `2 ≤ s ≤ |Γ|/2` (`Ex. 2.16(b)`),
     yielding a canonical equipartition of `Γ` with **zero** individualizations.
   - **Uniprimitive `Split-or-Johnson` (`[HBD Thm. 5.3]`):** Individualize one
     point `x ∈ Γ` and color `y ↦ c(x, y)`. If no color class has size `> α|Γ|`,
     return that `α`-coloring. Otherwise unique dominant `C_aqua` (`> α|Γ|`) is
     symmetric and `𝒢_aqua`'s complement has diameter 2 (`Ex. B.7`); pick
     `z ∈ C_aqua` and `y` with `c(x, y) = beige ≠ aqua`, `c(z, y) = cyan ≠ aqua`,
     forming the non-trivial semiregular bipartite graph
     `(C_aqua, C_beige; R_cyan ∩ (C_aqua × C_beige))` (max twin class in `V₁`
     `≤ |V₁|/2`, `Ex. 5.4`), and invoke `Bipartite Split-or-Johnson` with
     `β = α|Γ| / |V₁|`.
   - **`Bipartite Split-or-Johnson` ("Una partita a poker", `[HBD Prop. 5.7]`):**
     On `(V₁, V₂; A)` with `|V₂| < β|V₁|` (`2/3 ≤ β < 1`) and max `V₁`-twin class
     `≤ (2/3)|V₁|`:
     1. Base cases `|V₁| ≤ c₀` or `|V₂| ≤ (6 ln |V₁|)^{3/2}`: individualize all
        of `V₁` (resp. `V₂`), returning a `β`-coloring with index
        `≤ |V₁|^{O(log |V₁|)}`.
     2. Partition `V₁` by `(twin_class_size, degree)`. Unless a twin-free class
        `V₁'` of uniform degree `d₁` satisfies `|V₁'| > β|V₁|`, return the
        resulting colored `β`-partition. Complement `A` if `d₁ > |V₂|/2`.
     3. Neighborhood hypergraph `ℋ = (V₂, 𝒜)` (`d₁`-uniform, `|𝒜| = |V₁'|`): if
        `|𝒜| = C(|V₂|, d₁)`, return **Johnson scheme `𝒮_{d₁}(V₂)`** on `V₁'`.
     4. Otherwise set `l = ln|V₁'| / ln|V₂|`, `d = min(d₁, 6⌈l⌉)`, color
        distinct `d`-tuples in `V₂^d` by `|{H ∈ 𝒜 : {v₁,…,v_d} ⊆ H}|` (`Eq. 5`,
        non-constant by Ray-Chaudhuri–Wilson `Prop. 2.20`).
     5. If `V₂` has a twin class `S` of size `> |V₂|/2`, pick `V₂' ∈ {S, V₂ ∖ S}`
        preserving the `V₁'` twin bound (`Ex. 5.5`) and recurse at zero index cost.
     6. Run `F₁, F₂, F₃` on `V₂^d` and `Design Lemma` (`α = 2/3`),
        individualizing `ℓ < d` points in `V₂`:
        - Case (a) (no `2/3`-dominant color on `V₂`): split `V₂` into `V₂'` with
          `|V₂'| ≤ (2/3)|V₂|` via `Ex. 5.5` and recurse.
        - Case (b) (`2/3`-dominant `C ⊆ V₂` with non-clique `𝔜` on `C`): build
          combined graph on `V₁' ∪ V₂`, run classical 2-WL (`F₁, F₂, F₃`) to get
          `𝔛`, check dominant `C₂ ⊆ V₂` and `C₁ ⊆ V₁'`, check `c|_{C₁×C₂}`
          non-constant, and call `Coherent Split-or-Johnson` on `𝔛[C₁ ∪ C₂]`,
          recursing on the returned `(W₁, W₂; A')` with `|W₂| ≤ |V₂|/2`.
   - **`Coherent Split-or-Johnson` (`[HBD Prop. 5.8]` — Babai's Jan 2017 fix):**
     On `𝔛 = (C₁ ∪ C₂, c)` with `|C₁| > |C₂|`, `c|_{C₁×C₂}` and `c|_{C₂×C₂}`
     non-constant:
     - `𝔛[C₁]` cannot be a clique (Fisher's inequality `Prop. 2.19`); if
       `𝔛[C₁]` is imprimitive, return its reddest disconnected components
       (`(1/2)`-partition of `C₁`).
     - If `𝔛[C₂]` is imprimitive (components `B₁, …, B_m`, `m ≤ |C₂|/2`): either
       all bipartite color degrees `d_k ≤ |C₁|/2` (individualize `w ∈ C₂` for a
       `(1/2)`-coloring), or unique `violet` has `d_violet > |C₁|/2` — either
       some `B_i` has no `> |C₁|/2` violet-twin class in `C₁` (individualize
       `y ∈ B_i`, return `(C₁, B_i; 𝒢_violet)`), or contract `B₁, …, B_m` with a
       `green ≠ violet` color (`Ex. 2.18`) to get `(C₁, {1,…,m}; D)` at zero
       individualization cost.
     - If both `𝔛[C₁]` and `𝔛[C₂]` are primitive: individualize **one** `y ∈ C₂`;
       take `V₁ = L_violet(y) ⊆ C₁` (`|V₁| > |C₁|/2`) and `V₂ = L_blue(y) ⊆ C₂`
       for the first non-diagonal color `blue` in `𝔛[C₂]` with
       `0 < d_blue < |C₂|/2`, returning `(V₁, V₂; 𝒢_violet ∩ (V₁ × V₂))`
       (non-forking reduction!).

### 3.4 Giant Action: Primitive (§4.2) and Imprimitive Local Certificates (§6)

Given surjective `φ : G → Alt(Γ)` (`|Γ| = m > C_giant · log₂ n`, factoring via
`G → G/N ≅ Alt(Γ)`):

- **Note (`[HBD §5.3 end, p. 31]`):** The primitive case `N = {e}` (`G ≅ Alt_m^{(k)}`,
  `[HBD §4.2, §5]`) has fast direct shortcuts (`k = 1` trivial letter-multiplicity
  / parity check; `k ≥ 2` direct twin classes on `Γ` and `k`-ary relation from
  `x`), while `N ≠ {e}` uses Local Certificates (`[HBD §6]`) which in fact
  subsumes `N = {e}` as well. Both are implemented (`§4.2` for `N = {e}` and
  `§6` for `N ≠ {e}`, cross-checked against each other in tests!).
- **Local Certificates (`[HBD §6.1.1]`):** Fix test-set size
  `k = max(9, 3 + ⌊log₂ n⌋)` (`k > max(8, 2 + log₂ n₀)` for Lemma 4.3 and
  Prop. 4.4(a), with `m ≥ 10k`). For each `T ∈ C(Γ, k)`:
  1. Compute `G_T = { g ∈ G : T^{φ(g)} = T }` via modified Schreier–Sims
     (`Ex. 2.1(b)/(c)`). Set `W ← ∅`, `A ← G_T`.
  2. While `φ(A)|_T ≥ Alt(T)`:
     - Find `aff = { ω ∈ Ω : φ(A_ω)|_T ≱ Alt(T) }`.
     - If `aff ⊆ W`, break and return `Full(K(T))` with
       `K(T) = A_{(Ω ∖ W)} ≤ Aut_{G_T}(x)` (`φ(K(T))|_T = Alt(T)` by the
       **Unaffected Stabilizers Lemma**, `Prop. 4.4(a)`).
     - Set `W_new ← W ∪ aff` and update `A ← Aut_A^{W_new}(x)` via `Eq. (8)`:
       descend to `N_A = ker(A → Sym(T))` (`k!/2` or `k!` cosets); by the
       **Affected Orbit Lemma** (`Prop. 4.4(b)`), every `N_A`-orbit in `W_new`
       has length `≤ |W_new|/k ≤ n/k`, so recursive windowed SI runs on domains
       `≤ n/k`.
  3. Return `NotFull(W, M(T))` where `M(T) = φ(A)|_T < Sym(T)` (`Alt(T) ≰ M(T)`).
- **Comparing Certificates (`[HBD §6.1.2, Eqs. (9)–(11)]`):**
  For non-full ordered `k`-tuples `(T), (T')` and strings `x, x' ∈ {x₁, x₂}`,
  compute `I(x, x', (T), (T')) = Iso_{G_{(T) ↦ (T')}}(x^W, (x')^{W'})` (where
  `x^W` masks `Ω ∖ W` with sentinel symbol `glaucous ∉ Σ`) by tracking the
  partial-isomorphism coset `A(W)τ` in lockstep with window growth (`Eq. 10`,
  rejecting cosets with `W^σ ≠ W'`) and filtering for ordered-tuple mapping
  `(T) ↦ (T')`.
- **Aggregation (`[HBD §6.2]`):** Let `F = ⟨ K(T) : T full ⟩ ≤ Aut_G(x)` and
  `S = supp(φ(F)) ⊆ Γ`. Compare `(x₁, x₂)` branch signatures:
  - **Case 1 (`|S| ≥ m/2`, max `φ(F)`-orbit `≤ m/2`):** Color `γ ∈ Γ` by its
    `φ(F)`-orbit length ⇒ canonical `(1/2)`-coloring or colored `(1/2)`-partition.
  - **Case 2a (`|S| ≥ m/2`, orbit `Φ` of size `> m/2`, `Alt(Φ) ≤ φ(F)|_Φ`):**
    Align `Φ_x` and `Φ_y`; let `H = φ⁻¹(Alt(Γ)_Φ)` and `K = φ⁻¹(Alt(Γ)_{(Φ)})`
    (all `K`-orbits have size `≤ n/2`); lift two generators `σ₁, σ₂` of `Alt(Φ)`,
    compute `Aut_{Kσ_i}(x)` (`i = 1, 2`) to generate `Aut_H(x)`, compute
    `Iso_K(x, y)`, and return `Aut_H(x) · Iso_K(x, y)` (plus check the index-2
    even-parity coset in `Alt(Γ)_Φ / (Alt(Φ) × Alt(Γ ∖ Φ))` when `|Γ ∖ Φ| ≥ 2`,
    as in `§4.2`).
  - **Case 2b (`|S| ≥ m/2`, orbit `Φ` of size `> m/2`, `Alt(Φ) ≰ φ(F)|_Φ`):**
    Align `Φ`; compute exact transitivity degree `d ≥ 1` of `φ(F)|_Φ` (`d ≤ 5`
    by CFSG, `d = O(log m)` elementarily); individualize `d − 1` points of `Φ`
    so `φ(F)_{(x₁,…,x_{d-1})}` on `Φ'` induces a non-clique Schurian coherent
    configuration; run `Split-or-Johnson`.
  - **Case 3 (`|S| < m/2`):** Align `S` and restrict `φ` to `Γ' = Γ ∖ S`.
    Partition `({x₁} × (Γ')^{(k)}) ⊔ ({x₂} × (Γ')^{(k)})` into equivalence
    classes under `I(x, x', (T), (T')) ≠ ∅` (any `σ ∈ Iso_G(x₁, x₂)` fixes every
    equivalence class individually!). Assign class IDs to distinct `k`-tuples and
    `gray` to tuples with repeated entries; max twin class is `< k`
    (`[HBD §6.2, p. 35]`). Apply `F₂`, `F₃` (`k`-ary WL), `Design Lemma`
    (`α = 1/2`), `Split-or-Johnson` (`α = 2/3`), and reduce (`§5.3.1–5.3.3`).

### 3.5 Quasipolynomial Canonical Labeling (`[Bab19 §§5–17]`, `[SW19 §9]`)

1. **Canonical Placement Coset (`[Bab19 §5, Def. 5.1, Prop. 5.3, Obs. 5.4]`):**
   For ordered domain `Ω = {0, …, n−1}`, group `G ≤ Sym(Ω)`, left subcoset
   `C = σH ≤_c G` (`H = C⁻¹C`), `H`-invariant window `W ⊆ Ω`, and string
   `x ∈ Σ^Ω`, `CP_C^W(x) ≤_c C` satisfies:
   - *(i) Left equivariance:* `CP_{πC}^W(x) = π · CP_C^W(x^π)` for all `π ∈ G`
     (and right shift `CP_{Cπ}^W(x) = π · CP_{C^π}^W(x^π)` when `W` is
     `G`-invariant, `Obs. 5.4`);
   - *(ii) Right automorphism group:* `CP_C^W(x) = τ · Aut_H^W(x^τ)` for every
     `τ ∈ CP_C^W(x)`.
   Then `(x^{CP_C^W(x)})|_W` is a singleton `{F_C^W(x)}`, the canonical form!
2. **Chain Rule, Left/Right Descent, and Canonical Generating Sets (`[Bab19 §5.2–5.5]`, `[SW19 §9]`):**
   - *Chain Rule:* On ordered subwindows `(W₁, …, W_q)` (`W_i` invariant under
     `H_{i-1} = C_{i-1}⁻¹ C_{i-1}`), `C_i = CP_{C_{i-1}}^{W_i}(x)`.
   - *Descent:* Decompose `C = ⊔_{σ ∈ R} σD`; evaluate `D_σ = CP_{σD}^W(x)` and
     `y(σ) = (x^{D_σ})|_W`; keep `𝒟 = { D_σ : y(σ) = min_lex y }` and return
     the subcoset generated by `⋃ 𝒟`.
   - *Generator independence (`[SW19 Lemma 9.1 & Thm. 9.4]`):* Before calling
     any group-structural decomposition (`minimal_block_system`,
     `cameron_reduction`) on `H ≤ Sym(Ω)`, normalize `H` to its **canonical
     generating set** (unique lexicographically minimal BSGS transversal on the
     ordered domain `[n]`), guaranteeing that subgroup/block choices depend only
     on `H` as a set of permutations, never on generator order.
3. **Strongly Canonical `(2t)`-ary Relation (`[Bab19 §§10–16, Thm. 12.1]`):**
   In `§6.2` Case 3, pairwise equivalence `I(x, y, T, T')` depends on `{x, y}`
   and cannot be used directly for single-input `CF(x)`. Following `[Bab19]`:
   - Set `t = max(9, 2⌈log₂ n⌉)` (with `m > 2t`).
   - Run `LocalCertificates` on `x` for all `T ∈ C(Γ, t)`. Handle full
     certificates (`|supp(F)| ≥ m/10`, `[Bab19 §9.1]`) and **Large Windows**
     (`∃ T` with `|W(T, x)| ≥ n/10`: right-descend `G = ⊔ G_T σ` and apply Chain
     Rule to `(W(T, x), Ω ∖ W(T, x))`, `[Bab19 §11]`).
   - Otherwise no `T` is full and `∀ T, |W(T, x)| < n/10` (`Δ(T) = W₁(T) ≠ Ω`).
     Build the `(2t)`-ary relation `R(x) ⊆ Γ^{2t}` encoding `M(T, x) ≤ Sym(T)`:
     `(x₁, …, x_{2t}) ∈ R(x)` iff `T = {x₁, …, x_t}` has size `t` and
     `∃ τ ∈ M(T, x)` with `x_{i+t} = x_i^τ` (`∀ i ≤ t`).
   - By `[Bab19 Prop. 12.2 & Cor. 12.3]`, `R(x)|_T` is trivial (giant
     automorphism group `N_{Sym(T)}(M(T, x))`) **iff** `|M(T, x)| = 1`
     (*asymmetric* test set, `T ∈ ℱ(x)`).
   - For each `T ∈ ℱ(x)`: using penultimate `(W⁻, A⁻)` from `LocalCertificates`,
     compute for each `x₀ ∈ W⁻` its **Jordan–Liebeck Sandwich set**
     `S(x₀) ⊂ T` (`1 ≤ |S(x₀)| < t/4`, `Cor. 13.3`), set
     `Ω(T, u) = { x₀ ∈ W⁻ : u ∈ S(x₀) }` for `u ∈ T`, form the superposed
     string `x(T, u) = x^{W(T, x)} * χ_{Δ(T)} * χ_{Ω(T, u)}`, and compute its
     `G`-canonical form `z(T, u)` via Chain Rule along `W₁ ⊂ … ⊂ W_k` under
     `G_T` followed by **right descent** `G = ⊔ G_T σ` (`[Bab19 §15–16]`).
     By `Prop. 14.2` and `Prop. 15.3`, `{z(T, u) : u ∈ T}` are pairwise
     distinct; pick `u(T) = argmin_{u ∈ T} z(T, u)` and replace `R(x)|_T` with
     `R_{u(T)}(T)` (tuples in `T^{2t}` containing `u(T)`).
   - The resulting `(2t)`-ary relation `R̃(x)` depends **only on `x`** and has
     symmetricity `≤ t − 1` (`Claim 12.6`), feeding directly into `F₁, F₂, F₃`,
     `Design Lemma`, and `Split-or-Johnson`!

---

## 4. Design principles and algebraic conventions

1. **Single right-action convention everywhere.**
   - `p.apply(r)` computes `r^p`.
   - `(p * q).apply(r) == q.apply(p.apply(r))` (`r^{pq} = (r^p)^q`).
   - `s.apply(p)` computes `s^p` where `s^p[p.apply(r)] = s[r]`, so
     `(s^p)^q == s^{pq}` and `x^p == y ⟺ ∀ r, x[r] == y[p.apply(r)]`.
   - *Important sifting convention note (`Note 0001`):* In `[HBD Alg. 1, l. 222]`,
     writing `γ ← h⁻¹γ` corresponds to left composition; under our right-action
     product `(pq)(r) = q(p(r))`, a right transversal `C_i` of `G_{i+1}` in
     `G_i` eliminates `x_{i+1}^γ = x_{i+1}^h` via **`γ ← γ * h.inverse()`** (so
     `x_{i+1}^{γ h⁻¹} = (x_{i+1}^h)^{h⁻¹} = x_{i+1}`). Both `RightCoset` (`Hσ`,
     natural for `[HBD]` SI) and `LeftCoset` (`σH`, natural for `[Bab19]` CP)
     are distinct newtypes in `lb-perm` with lossless `O(|gen|·n)` conversion
     (`σH = (σHσ⁻¹)σ`) so neither crate ever mixes left and right shifts.
2. **Canonicity enforced at the type & lint level.**
   - `std::collections::{HashMap, HashSet}` are banned via `clippy.toml`
     `disallowed-types` in `lb-comb`, `lb-core`, and `lb-canon` (use `BTreeMap`,
     `BTreeSet`, or sorted `Vec`s).
   - Every `F₁`, `F₂`, `F₃` step produces both the recolored array and the
     sorted semantic descriptor table `ℐ_i` (`[HBD Ex. B.9]`).
3. **Block-tower invariant assertions.**
   - Every recursive SI/CP call carries `(window_len, tower)` and asserts in
     debug mode that either `child.window_len < parent.window_len` or
     `(child.window_len == parent.window_len && child.rho() < parent.rho())`
     (except for bounded zero-cost steps explicitly marked in `[HBD §A.1–A.2]`).
4. **Explicit cost & trace accounting.**
   - `Ctx` carries `Params`, `Stats` (per-branch call counts, max recursion
     depth, individualization index product, max `(n, m, ρ)`), cancellation
     flag, resource limits, and structured `tracing` spans.
5. **No `unsafe` code.** `#![forbid(unsafe_code)]` across `lb-perm`, `lb-comb`,
   `lb-core`, `lb-canon`, `lb-graph`.
6. **Deterministic parallelism.** `rayon` parallelizes independent coset / test
   set evaluations while collecting results in deterministic index order.

---

## 5. Repository layout

```text
luks-babai/
├── Cargo.toml                 # workspace + shared dependencies & lints
├── clippy.toml                # disallowed-types (HashMap/HashSet in canonical paths)
├── pyproject.toml             # maturin build for luks-babai (Python >= 3.9, abi3)
├── rust-toolchain.toml        # pinned stable Rust toolchain
├── LICENSE-MIT
├── LICENSE-APACHE
├── README.md
├── PLAN.md                    # architectural & mathematical specification (this file)
├── WORKORDER.md               # step-by-step engineering work orders (WO-00 .. WO-12)
├── CHANGELOG.md
├── crates/
│   ├── lb-perm/               # permutations, BSGS, HomBsgs, blocks, Cameron, canonical gens
│   ├── lb-comb/               # F1/F2/F3 (k-WL), coherent configs, Johnson §2.8, Design, SoJ
│   ├── lb-core/               # String Isomorphism: tower, Luks, Giant §4.2, Certs & Agg §6
│   ├── lb-canon/              # Canonical Placement Cosets & Babai 2019 (2t)-ary canonization
│   ├── lb-graph/              # Graph/DiGraph/colored graphs, GI<->SI, graph6/DIMACS I/O
│   └── lb-py/                 # PyO3 bindings (cdylib -> luks_babai._native)
├── python/
│   └── luks_babai/
│       ├── __init__.py
│       ├── _native.pyi
│       ├── interop.py         # networkx / numpy / scipy.sparse / edge-list adapters
│       ├── trace.py           # JSON trace summary & visualization helpers
│       └── py.typed
├── tests/
│   ├── data/                  # deterministic fixtures (SRGs, CFI, Johnson, GAP groups, App. B)
│   └── python/                # pytest + hypothesis + oracle cross-checks
├── benches/                   # criterion + empirical (n, rho) complexity recorder
├── tools/
│   ├── gen_fixtures/          # offline GAP / nauty fixture generators
│   └── branch_coverage.py     # verifies every algorithm branch span is exercised in CI
└── docs/
    ├── spec/                  # per-module specs paraphrasing [HBD] & [Bab19]
    ├── notes/                 # Implementation Notes 0001..0010
    ├── references.bib
    └── book/                  # mdBook theory-to-code guide
```

---

## 6. Crate `lb-perm`: permutation group algorithms

Built from scratch following `[HBD §2.1, §2.8, §3.1]` and `[Ser03]`.

### 6.1 Core types

- `Point = u32`
- `Perm`: dense image slice `Box<[Point]>`, right action, `compose`, `inverse`,
  `pow`, `cycles`, `sign` / `is_even`, `order`, `support`, induced actions on
  subsets/tuples/blocks.
- `Bsgs`: base `β₀..β_{L-1}`, strong generating set, right transversals `C_i`
  stored as `SchreierTree` (parent + generator label for `O(depth)` sifting, or
  explicit flattened transversal table for `O(n)` sifting as in `[HBD Alg. 1]`).
- `PermGroup`: degree + generators + `OnceLock<Bsgs>`, `order() -> BigUint`,
  `contains(&Perm)`, `pointwise_stabilizer(&[Point])`, `orbits()`, `is_transitive()`,
  `transitivity_degree()`.
- `RightCoset` (`Hσ`) and `LeftCoset` (`σH`), plus `coset_union` (`[HBD Thm. 2.4]`).
- `HomBsgs` (`[HBD Ex. 2.1(c)]`): two-stage stabilizer chain for a homomorphism
  `φ : G → Sym(Ω')` defined on generators of `G`, supporting `image()`,
  `kernel()`, `lift_element(&Perm) -> Option<Perm>`, and
  `preimage_subgroup(&PermGroup) -> PermGroup`.
- `BlockSystem` and `BlockTower` (`[HBD §2.1.2, §A.1]`): tower
  `𝓑₁ ≺ … ≺ 𝓑_t`, refinement check, orbit restriction, potential `rho()`.

### 6.2 Key algorithms

| ID | Algorithm | Primary Ref. |
|---|---|---|
| P1 | Orbits, connected components, Schreier vectors | `[HBD §2.1.2, Ex. B.2]` |
| P2 | Deterministic Schreier–Sims (`Alg. 1`) & `Filter` sifting | `[HBD §2.1.1, Alg. 1, Ex. 2.1(a)]` |
| P3 | Predicate subgroup chain (`[G:H]` polynomial, membership oracle) | `[HBD Ex. 2.1(b)]`, `[FHL80]` |
| P4 | Homomorphism BSGS (`ker φ`, `φ⁻¹(h)`, `φ⁻¹(H)`) & setwise `G_T` in giant action | `[HBD Ex. 2.1(c), §6.1.1]` |
| P5 | Minimal block systems via orbital-graph components + `BlockTower` | `[HBD §2.1.2, §A.1]` |
| P6 | Giant test (`G ≥ Alt(Δ)` via 2-generator / order check) & `Alt(Δ)` constructors | `[HBD §4.2, §6.1.1]` |
| P7 | Explicit `Alt_m^{(k)}` isomorphism `(ι, φ)` via `B(x,y)` and `C(x,y)` | `[HBD §2.8, Ex. B.15]` |
| P8 | Cameron–Maróti detection (`|H| < r^{1+log₂ r}` vs Cartesian `J(m,k)^{□ s}` + `§2.8`) | `[HBD Thm. 3.1, §2.8, §3.1]` |
| P9 | Jordan–Liebeck Sandwich subset `JL(H) ⊂ T` (`|S| < t/4`) | `[Bab19 Thm. 13.2, Cor. 13.3]` |
| P10 | Canonical generating sets (`canonical_generators(&PermGroup)`) | `[SW19 §9, Lemma 9.1]` |
| P11 | Optional Las Vegas Schreier–Sims with deterministic verification (`randomized`) | `[Ser03 Ch. 4]` |

---

## 7. Crate `lb-comb`: configurations, Weisfeiler–Leman, Design Lemma, Split-or-Johnson

| ID | Component | Primary Ref. |
|---|---|---|
| C1 | `RelStructure`, `PartitionStructure`, `KConfig` (`k` dynamic, fast paths for `k = 1, 2`) | `[HBD §2.3, Def. 2.5, Def. 2.6]` |
| C2 | Lexicographic `Indexer` and functors `F₁` (`Alg. 2`) & `F₂` with semantic table `ℐ` | `[HBD §2.3, Alg. 2, Ex. B.9]` |
| C3 | `F₃`: `k`-ary Weisfeiler–Leman (`Alg. 3`) with sparse `z`-vectors + fast `2`-WL specialization | `[HBD §2.5, Alg. 3, Ex. B.8–B.10]` |
| C4 | Coherent configuration queries: skeletons `𝔛^{(l)}`, pointed `𝔛_{x⃗}`, induced `𝔛[C]`, intersection numbers `γ(k⃗, j)`, `is_homogeneous`, `is_clique`, `is_primitive`, `is_uniprimitive`, Schurian `𝔖(H)` | `[HBD §2.4, Def. 2.8–2.14, Ex. 2.11–2.16]` |
| C5 | `ColoredPartition` (`α`-coloring, admissible colored `α`-partition) & twin-class finder | `[HBD §2.3 p. 10, §4.2, Ex. 5.4–5.6]` |
| C6 | Johnson scheme recognition & explicit bijection `ι : Γ₀ → 𝒮_s(Λ)` (handling both `r > (s+1)²−2` and `r ≤ (s+1)²−2`) | `[HBD §2.7, §2.8, Ex. B.15]` |
| C7 | **Design Lemma** (`design_lemma(&KConfig, alpha)` returning individualization tuple `x⃗` + `α`-coloring or dominant non-clique `2`-ary config) | `[HBD §5.1, Prop. 5.1, Lemma 5.2]` |
| C8 | **Uniprimitive & Imprimitive Split-or-Johnson** (`split_or_johnson`) | `[HBD §5.2, p. 25 & Thm. 5.3]` |
| C9 | **Bipartite Split-or-Johnson** ("Una partita a poker": base cases, degree/twin split, complete-hypergraph Johnson exit, Eq. (5) `d`-ary hyperedge counts, recursion) | `[HBD §5.2, Prop. 5.7, Prop. 2.20]` |
| C10 | **Coherent Split-or-Johnson** (imprimitive `C₁`, imprimitive `C₂` block contraction `Ex. 2.18`, primitive `C₂` 1-point non-forking reduction) | `[HBD §5.2, Prop. 5.8]` |

---

## 8. Crate `lb-core`: String Isomorphism (Luks + Babai–Helfgott)

### 8.1 Core types and entry points

```rust
pub struct Str { pub symbols: Vec<Symbol> } // x : Ω → Σ (0-indexed sorted alphabet)

pub fn string_isomorphism(coset: &RightCoset, x: &Str, y: &Str, ctx: &mut Ctx) -> Option<RightCoset>;
pub fn string_automorphisms(group: &PermGroup, x: &Str, ctx: &mut Ctx) -> PermGroup;
pub fn windowed_isomorphism(
    coset: &RightCoset,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Option<RightCoset>;
```

### 8.2 Full control flow (matching `[HBD §3, Fig. p. 15, §§4–6, §A.1]`)

1. **Coset normalization (`[HBD Eq. 1]`):** Reduce `Iso_{Gσ}^W(x, y)` to
   `Iso_G^W(x, y^{σ⁻¹}) · σ`. If `|W| ≤ 1` or `|G| ≤ params.brute_force_order`,
   evaluate directly.
2. **Intransitive `G` on `W` (`[HBD Thm. 2.4 Case 1]`):** Partition `W` into
   `G`-orbits `(W₁, …, W_q)` (ordered deterministically) and apply the Chain
   Rule (`Eq. 3`), restricting the block tower to each orbit.
3. **Transitive `G` on `W` — Primitivity on tower top `𝓑` (`[HBD §3.1, §A.1]`):**
   Ensure `G` acts primitively on the coarsest block system `𝓑` of `tower` (pushing
   minimal block systems until `G^𝓑` is primitive). Let `N = ker(G → Sym(𝓑))`,
   `H = G/N`, `b = |𝓑|`.
4. **Cameron / small-quotient dispatch (`[HBD §3.1, Thm. 3.1]`):**
   - If `H` is small (`|H| < b^{1 + log₂ b}`, or small-degree non-giant `b ≤ 24`
     below `b^{2 log₂ b}`): Luks descent to `N` over cosets of `G/N` (`Eq. 4`).
   - Otherwise pass to `M ◁ G` (`[G : M] ≤ b`) and coarser/refined block system
     `𝓑'` (`|𝓑'| = C(m, k)`) with explicit isomorphism `φ : M/N' → Alt(Γ)`
     (`|Γ| = m`).
   - If `m ≤ params.giant_threshold(n)`: Luks descent to `N'` over the `m!/2`
     cosets of `M/N'`.
5. **Giant case `φ : G → Alt(Γ)`, `m > params.giant_threshold(n)`:**
   - **If `N' = {e}` (primitive `G ≅ Alt_m^{(k)}`, `[HBD §4.2, §5]`):**
     - `k = 1`: direct color-multiplicity alignment and `Alt_m` parity check
       (`[HBD §4.2, p. 21]`).
     - `k ≥ 2`: compute twin classes on `Γ`; if a twin class `|C| > m/2` exists,
       align `C_x, C_y` in `Alt(Γ)` and pull back to `H' = φ⁻¹(Alt(C) × Alt(Γ∖C))`
       (plus parity coset `h₅ = (γ₁ γ₂)(γ₃ γ₄)`), whose non-trivial orbits on
       `Ω ∖ Ω₀` have size `< n/2` (`[HBD §4.2]`). Otherwise build `k`-ary
       relation on `Γ` from `x, y`, run `F₁, F₂, F₃`, `Design Lemma` (`α = 1/2`),
       `Split-or-Johnson` (`α = 2/3`), and reduce (`§5.3`).
   - **If `N' ≠ {e}` (imprimitive giant quotient, `[HBD §6]`):**
     - Set `k_test = params.test_set_size(n)` (`max(9, 3 + ⌊log₂ n⌋)`).
     - Compute `LocalCertificate` for all `T ∈ C(Γ, k_test)` on `x` and `y`
       (`§6.1.1`).
     - Let `F_x, F_y` be generated by fullness witnesses `K(T)`, with supports
       `S_x, S_y ⊆ Γ`. Dispatch `§6.2` **Case 1**, **Case 2a** (pullback),
       **Case 2b** (`d`-transitivity Schurian reduction), or **Case 3**
       (`CompareCertificates` equivalence classes `Eq. 11` → `F₂, F₃` →
       `Design Lemma` → `Split-or-Johnson`).
6. **Reductions from canonical structures on `Γ` (`[HBD §5.3, §A.1]`):**
   - *No dominant color (`§5.3.1`):* Enumerate cosets of `G_{(x₁,…,x_ℓ)}`
     (`≤ m^ℓ` cosets), align colorings in `Alt(Γ)`, lift via `φ`, and descend:
     induced blocks/orbits on `Ω` have size `≤ α n`, decreasing `n` (or pushing
     an intransitive split).
   - *Colored `α`-partition with dominant class `C` partitioned into `ℓ ≥ 2`
     blocks of size `s ≥ 2` (`§5.3.2`, `§A.1`):* Align partitions; restrict to
     the stabilizer `Alt_s ≀ Alt_ℓ` (modulo even-parity adjustment), push the
     `ℓ`-block system onto `tower` (reducing `Alt_m` to `Alt_ℓ` with
     `ℓ ≤ m/2`, strictly decreasing `ρ`), and handle `Γ ∖ C` via Chain Rule.
   - *Johnson scheme `𝒥(m', t')` on `Γ₀ ⊆ Γ`, `|Γ₀| ≥ α m` (`§5.3.3`):* Split
     off `Γ ∖ Γ₀` if non-empty; apply `§2.8` identification `Γ₀ ↔ C(Λ', t')`
     (`|Λ'| = m' ≤ √(2m)`), align `Λ'_x` and `Λ'_y`, and recurse with giant
     degree reduced from `m` to `m' ≪ √m` (strictly decreasing `ρ`).

### 8.3 Production parameters vs test-override parameters (`lb_core::params`)

| Parameter | Production formula (`[HBD]` / `[Bab19]`) | Test-override purpose |
|---|---|---|
| `brute_force_order` | `32` | Set to `1` to exercise group reductions on tiny domains |
| `maroti_bound(b)` | `b^{1 + log₂ b}` for `b > 24`; `b^{2 log₂ b}` for `b ≤ 24` (`H ≱ Alt_b`) | Lower to force Cameron/Schurian path on small degrees |
| `test_set_size(n)` | `max(9, 3 + ⌊log₂ n⌋)` (`SI`); `max(9, 2⌈log₂ n⌉)` (`Canon`, `[Bab19 Cor. 13.3]`) | Lower (with USL debug-assert toggle) to unit-test `§6.1–6.2` on small synthetic `Ω` |
| `giant_threshold(n)` | `10 * test_set_size(n)` (`[HBD §6.2 p. 34, Bab19 §9.1]`) | Lower to `2 * test_set_size + 1` in synthetic giant tests |
| `design_alpha` | `1/2` (top-level `§5.1`), `2/3` (inside `Prop. 5.7`) | Fixed by proofs |
| `soj_alpha` | `2/3` (`[HBD Thm. 5.3]`, `3/4` also valid) | Fixed by proofs |

---

## 9. Crate `lb-canon`: quasipolynomial canonical labeling

### 9.1 Public API

```rust
pub fn canonical_placement(
    group: &PermGroup,
    coset: &LeftCoset,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    ctx: &mut Ctx,
) -> LeftCoset;

pub fn string_canonical_form(group: &PermGroup, x: &Str, ctx: &mut Ctx) -> (Str, LeftCoset);
pub fn graph_canonical_form(g: &Graph, ctx: &mut Ctx) -> CanonicalGraph;
```

### 9.2 Architecture (`[Bab19]` + `[SW19]`)

1. **`cp_chain_rule` (`[Bab19 §5.2]`):** Sequential window refinement
   `C_i = CP_{C_{i-1}}^{W_i}(x)` on canonically ordered windows (`§5.3`: by
   descending size, ties broken lexicographically on `Ω`).
2. **`cp_left_descent` (`[Bab19 §5.4]`) & `cp_right_descent` (`[Bab19 Obs. 5.4, §16]`):**
   Evaluates `CP` across coset representatives, selects all representatives
   achieving the lexicographically minimal placed window string `y_min`, and
   merges those subcosets into a single `LeftCoset`.
3. **Canonical subgroup & block choice (`[SW19 §9]`):** Uses
   `lb_perm::canonical_generators` on the ordered right subgroup `H = C⁻¹C` so
   every structural choice (minimal block system, Cameron decomposition, giant
   epimorphism `φ`) is strictly isomorphism-invariant.
4. **Giant canonization (`[Bab19 §§9–16]`):**
   - Fullness ≥ 10% (`§9.1` / `[HBD §6.2 Cases 1, 2a, 2b]` adapted via `CP`
     Chain Rule and Descent).
   - Large Window `∃ T : |W(T, x)| ≥ n/10` (`[Bab19 §11]`): right descent to
     `G_T` + Chain Rule on `(W(T, x), Ω ∖ W(T, x))`.
   - Asymmetric test-set resolution (`[Bab19 §§12–16, Thm. 12.1]`): builds the
     `(2t)`-ary relation `R(x)`, computes `JL` Sandwich subsets `S(x₀) ⊂ T` on
     `W⁻(T, x)` for asymmetric `T` (`|M(T, x)| = 1`), canonizes superposed
     strings `x(T, u)` via iterated window Chain Rule + right descent, picks the
     unique `u(T) ∈ T` minimizing `z(T, u)`, forms `R̃(x)`, and descends via
     `F₁, F₂, F₃`, `Design Lemma`, and `Split-or-Johnson` (using `cp_left_descent`
     over all individualization tuples).

---

## 10. Crates `lb-graph` and `lb-py` (Python package)

- **`lb-graph`:**
  - `Graph` supporting undirected/directed edges, optional vertex colors, and
    optional edge colors; deterministic vertex validation; reductions to `(PermGroup, Str)`
    on unordered pairs (`n = C(v, 2)`, simple undirected uncolored) or ordered
    pairs (`n = v²`, general colored/directed), plus lifting of `Perm` on `Ω`
    back to vertex bijections `V → V`.
  - Parsers/serializers: `graph6`, `sparse6`, `digraph6`, DIMACS, edge lists.
  - Also includes Luks's bounded-degree reduction (`[HBD Ex. B.3]`) as a
    standalone pedagogical/test module `lb_graph::bounded_degree`.
- **`lb-py` & `python/luks_babai`:**
  - `is_isomorphic`, `find_isomorphism`, `automorphism_group`, `canonical_form`,
    `canonical_labeling`, `string_isomorphism`, `string_canonical_form`,
    `Perm`, `PermGroup`, `Coset`, `trace()`.
  - Zero-copy / fast adapters in `interop.py` for `networkx.Graph` / `DiGraph`,
    `numpy.ndarray`, `scipy.sparse`, and dictionaries/edge lists.
  - `py.allow_threads` GIL release + periodic `PyErr::check_signals` hook inside
    `Ctx` for responsive `Ctrl-C` (`KeyboardInterrupt`).

---

## 11. Verification strategy and paper-derived golden tests

### 11.1 Golden unit tests taken directly from `[HBD Appendix B]`

1. **`Ex. B.3` (`hidden1b`):** Bounded-degree edge-stabilizer tower `Aut_e(Γ_r)`
   agreed against general SI on cubic/quartic graphs.
2. **`Ex. B.4` (`hidden1d`):** `ℤ/3ℤ` difference configuration (`c(x,y) = x−y`)
   is coherent, while induced substructure on `{0, 1}` is a configuration but
   *not* coherent.
3. **`Ex. B.9` (`canonord`):** Relabeling `Γ` by arbitrary `π ∈ Sym(Γ)` produces
   the **exact same** ordered semantic descriptor tables `ℐ` under `F₁`, `F₂`,
   and `F₃`.
4. **`Ex. B.11` (`graphconfig`):** `P_n` (`n ≥ 3`) and `C_6` are *not* coherent
   before `F₃`; `C_4` *is* coherent.
5. **`Ex. B.12` (`stronglyreg`):** Graph 2-configuration is coherent iff the
   graph is strongly regular (tested on Petersen, Paley(9), Paley(13), Rook `3×3`,
   Shrikhande — note Rook(4,4) vs Shrikhande are non-isomorphic SRG(16,6,2,2)!).
6. **`Ex. B.13` (`symmBIBD`):** Point–block configuration of Fano plane
   `2-(7,3,1)` (symmetric BIBD) is coherent without distinguishing points from
   blocks, whereas a non-symmetric BIBD (`2-(6,3,2)` or `2-(9,3,1)`) is refined
   by `F₃`.
7. **`Ex. B.15` (`johnson`):** Verbatim `15 × 15` table of `𝒥(6, 2)` reconstructs
   the 6 base elements `λ₁..λ₆` and all 15 2-subsets under the `m ≤ (k+1)² − 2`
   regime!

### 11.2 Oracles, hard graph families, certification, and branch coverage

- **Always-on runtime certification:** Every returned `τ` is checked to satisfy
  `x^τ == y`; every generator `g` of `Aut_G(x)` is checked to satisfy
  `x^g == x` and `g ∈ G`; every canonical form `(cf, coset)` is checked to
  satisfy `x^{coset.rep()} == cf`.
- **Hard graph families:** Cospectral non-isomorphic SRGs (Chang graphs,
  4×4 Rook vs Shrikhande, Paulus SRG(25,12,5,6) family), Johnson `J(m, t)`,
  Kneser `K(m, t)`, Hamming `H(d, q)`, Cai–Fürer–Immerman (`CFI`) pairs over
  `K_4`/`K_5`/cubic expanders, projective plane incidence graphs (Desarguesian
  vs Hughes/Hall small designs), Miyazaki graphs.
- **Property tests (`proptest` & `hypothesis`):** Random relabeling invariance
  `CF(G) == CF(π(G))`, `|Aut(G)| == |Aut(π(G))|`, `SI` ↔ `CF` agreement, and
  multi-thread vs single-thread bit-for-bit determinism.
- **100% algorithmic branch-span gate:** `tools/branch_coverage.py` verifies
  that CI tests exercise every `tracing` branch span (`luks.intransitive`,
  `luks.imprimitive`, `luks.small_primitive`, `cameron.direct_giant`,
  `cameron.product_johnson`, `cameron.schurian_soj`, `giant.prim_k1`,
  `giant.prim_twins_pullback`, `giant.prim_rel_descent`, `cert.full`,
  `cert.not_full`, `agg.case1`, `agg.case2a`, `agg.case2b`, `agg.case3`,
  `design.no_dominant`, `design.non_clique`, `soj.imprimitive`,
  `soj.bipartite.small`, `soj.bipartite.johnson`, `soj.bipartite.twin_reduce`,
  `soj.coherent.c1_imprim`, `soj.coherent.c2_imprim`, `soj.coherent.both_prim`,
  `canon.large_window`, `canon.asymmetric_point`).

---

## 12. Tooling, CI and release

- **Rust:** Pinned stable toolchain (`rust-toolchain.toml`), `cargo fmt --check`,
  `cargo clippy --all-targets -- -D warnings`, `cargo nextest`, `cargo llvm-cov`.
- **Python:** `maturin`, `ruff`, `mypy --strict`, `pytest`, `hypothesis`.
- **CI (GitHub Actions):** Linux / macOS / Windows matrix, wheel building via
  `PyO3/maturin-action` (`abi3-py39`), branch-span coverage gate, nightly
  extended fixture + `cargo-fuzz` suite.
- **Licensing & release:** Dual `MIT OR Apache-2.0`, SPDX headers in all files,
  tag-driven OIDC publishing to crates.io and PyPI.

---

## 13. Milestones and execution DAG

Each milestone maps directly to Work Orders in [`WORKORDER.md`](WORKORDER.md):

| Milestone | Work Orders | Version | Deliverable |
|---|---|---|---|
| **M0 — Workspace & Tooling** | `WO-00` | `v0.0.1` | Cargo workspace, maturin/PyO3 skeleton, CI, `Ctx`/`Stats`/tracing, lint gates |
| **M1 — Permutation Groups** | `WO-01`, `WO-02` | `v0.1.0` | `Perm`, `Bsgs` (`Alg. 1`), `HomBsgs` (`Ex. 2.1`), `BlockTower`, `coset_union`, canonical gens |
| **M2 — Graphs & Luks SI** | `WO-03` | `v0.2.0` | `lb-graph` + complete Luks SI (`Thm. 2.4`, bounded-valence & small-primitive solver) |
| **M3 — Combinatorics & SoJ** | `WO-04`, `WO-05` | `v0.3.0` | `F₁, F₂, F₃` (`k`-WL), coherent configs, `§2.8` Johnson ID, `Design Lemma`, 3-part `Split-or-Johnson` |
| **M4 — Cameron & Giant Hom** | `WO-06` | `v0.4.0` | Cameron–Maróti (`Thm. 3.1`), Cartesian `J(m,k)^{□ s}` decomposition, `§2.8` `Alt_m^{(k)}` hom, Schurian fallback |
| **M5 — Babai–Helfgott SI** | `WO-07`, `WO-08` | `v0.5.0` | Primitive giant (`§4.2, §5`), Local Certificates (`§6.1`), Aggregation (`§6.2`), reductions (`§5.3`) |
| **M6 — Canonical Labeling** | `WO-09`, `WO-10` | `v0.6.0` | `CP` Chain Rule/Descent (`[Bab19 §5]`) + `(2t)`-ary asymmetric test-set canonization (`[Bab19 §§10–16]`) |
| **M7 — Python Package & Docs** | `WO-11` | `v0.9.0` | Full `luks_babai` Python API, networkx/numpy interop, `.pyi` stubs, trace viewer, mdBook guide |
| **M8 — Hardening & Release** | `WO-12` | `v1.0.0` | Branch-coverage gate, fuzzing, `randomized` feature, empirical `(n, ρ)` report, PyPI/crates.io release |

```mermaid
flowchart LR
    WO00["WO-00 Workspace & Ctx"] --> WO01["WO-01 Perm & Schreier-Sims"]
    WO01 --> WO02["WO-02 HomBsgs, Blocks & CanonGens"]
    WO02 --> WO03["WO-03 Graphs & Luks SI"]
    WO00 --> WO04["WO-04 F1/F2/F3 (k-WL) & Coherent"]
    WO04 --> WO05["WO-05 Johnson ID, Design & SoJ"]
    WO02 --> WO06["WO-06 Cameron & Giant Hom"]
    WO05 --> WO06
    WO03 --> WO07["WO-07 Primitive Giant & Reductions"]
    WO05 --> WO07
    WO06 --> WO07
    WO07 --> WO08["WO-08 Local Certs & Aggregation"]
    WO02 --> WO09["WO-09 Luks Canonical Placement"]
    WO03 --> WO09
    WO08 --> WO10["WO-10 Babai 2019 Canonization"]
    WO09 --> WO10
    WO10 --> WO11["WO-11 Python API, Interop & Docs"]
    WO11 --> WO12["WO-12 Fuzzing, Complexity & v1.0"]
```

---

## 14. Risks and mitigations

| Risk | Impact | Mitigation |
|---|---|---|
| Composition / left-vs-right coset sign errors | Subtle wrong cosets | Fixed right-action algebra (§4.1), separate `RightCoset` and `LeftCoset` types, exhaustive small-group set-equality proptests |
| `m ≤ (k+1)² − 2` orbital swap in Johnson / `Alt_m^{(k)}` ID (`Ex. B.15`) | Wrong `R₁`/`R_k` selection for small `m` | Identify `(R₁, R_k)` via exact `𝒥(m, k)` intersection numbers rather than orbital cardinality alone; verified on `Ex. B.15` (`𝒥(6, 2)`) |
| Non-canonical color numbering across `x` and `y` | False non-isomorphism or `m!` blowup | Lexicographic `Indexer` (`[HBD Ex. B.9]`) storing explicit semantic tables `ℐ_i`; relabeling-invariance proptests |
| Giant/Babai branches unexercised at small `n` | Dead/buggy code in `§6` and `Thm. 12.1` | Configurable `Params` in `Ctx` for tests + synthetic giant actions + CI `branch_coverage.py` gate |
| Memory growth in `k`-ary WL (`|Γ|^k`) | OOM for larger `k` | Specialized `2`-WL array layout for `k = 2`; flat base-`|Γ|` indexing + resource-limit check in `Ctx` for general `k` |
| Asymmetric test sets in single-input canonization | Pairwise `§6.2` Case 3 fails for `CF(x)` | Exact implementation of `[Bab19 §§11–16]` (`JL` Sandwich sets + superposed strings `x(T, u)` + right descent) |

---

## 15. Complete traceability matrix (`[HBD]` & `[Bab19]` → code)

| Paper citation | Mathematical item | Target Rust module / symbol | Work Order |
|---|---|---|---|
| `[HBD §1, Thm. 1.1, Cor. 1.2]` | SI & GI problem definitions, pair encoding | `lb_graph::reduction::graph_to_si` | `WO-03` |
| `[HBD §2, p. 3]` | Right action on `Ω`, strings `x^g`, tuples `φ(x⃗)` | `lb_perm::Perm`, `lb_core::Str` | `WO-01`, `WO-03` |
| `[HBD §2.1.1, Alg. 1, Ex. 2.1(a)]` | Deterministic Schreier–Sims & `Filter` | `lb_perm::bsgs::{Bsgs, schreier_sims}` | `WO-01` |
| `[HBD §2.1.1, Ex. 2.1(b)]` | Bounded-index subgroup via predicate filter | `lb_perm::subgroups::subgroup_by_predicate` | `WO-02` |
| `[HBD §2.1.1, Ex. 2.1(c)]` | Homomorphism chain (`ker φ`, `φ⁻¹(H)`, lifting) | `lb_perm::hom::HomBsgs` | `WO-02` |
| `[HBD §2.1.2, Ex. B.2]` | Orbits and minimal block systems | `lb_perm::blocks::minimal_block_system` | `WO-02` |
| `[HBD §2.2, Def. 2.2, Eqs. (1)–(4), Thm. 2.4]` | Windowed `Iso_K^Δ`, Chain Rule, coset union, Luks SI | `lb_core::luks::*`, `lb_perm::coset::coset_union` | `WO-02`, `WO-03` |
| `[HBD §2.3, Alg. 2, Def. 2.5–2.6, Ex. B.9]` | `k`-ary structures, `F₁`, `F₂`, skeletons, colored `α`-partitions, canonical color order | `lb_comb::config::*`, `lb_comb::partition::*` | `WO-04` |
| `[HBD §2.4, Def. 2.8–2.14, Ex. 2.11–2.16]` | Coherent configs, intersection numbers, homogeneous/primitive/uniprimitive, Schurian `𝔖(H)` | `lb_comb::coherent::*` | `WO-04` |
| `[HBD §2.5, Alg. 3, Ex. B.8–B.10]` | `F₃`: `k`-ary Weisfeiler–Leman refinement | `lb_comb::wl::{weisfeiler_leman_k, wl_2}` | `WO-04` |
| `[HBD §2.6, Ex. 2.17–2.18, Prop. 2.19–2.20]` | Semiregular bipartite graphs, component contraction, Fisher & Ray-Chaudhuri–Wilson bounds | `lb_comb::bipartite::*` | `WO-05` |
| `[HBD §2.7, §2.8, Ex. B.15]` | Johnson schemes `𝒥(r, s)` & explicit `Alt_m^{(k)}` / `𝒥(m, k)` identification (`B(x,y)`, `C(x,y)`) | `lb_comb::johnson::identify_johnson`, `lb_perm::johnson_group::identify_alt_k_subsets` | `WO-05`, `WO-06` |
| `[HBD §3.1, Thm. 3.1]` | Cameron–Maróti threshold, Cartesian `J(m,k)^{□ s}` decomposition, CFSG-free Schurian path | `lb_perm::cameron::*`, `lb_core::dispatch::*` | `WO-06`, `WO-07` |
| `[HBD §4.1, Lemma 4.1, Def. 4.2, Lemma 4.3, Prop. 4.4]` | Affected elements, Unaffected Stabilizers Lemma, Affected Orbit Lemma | `lb_core::affected::*` | `WO-08` |
| `[HBD §4.2]` | Primitive `Alt_m^{(k)}`: `k = 1` trivial case & `k ≥ 2` large twin class pullback | `lb_core::giant_primitive::*` | `WO-07` |
| `[HBD §5.1, Prop. 5.1, Lemma 5.2]` | Design Lemma & Large Clique Lemma | `lb_comb::design::design_lemma` | `WO-05` |
| `[HBD §5.2, Thm. 5.3, Ex. 5.4–5.6]` | Imprimitive & Uniprimitive Split-or-Johnson | `lb_comb::soj::split_or_johnson` | `WO-05` |
| `[HBD §5.2, Prop. 5.7]` | Bipartite Split-or-Johnson ("Una partita a poker") | `lb_comb::soj::bipartite_soj` | `WO-05` |
| `[HBD §5.2, Prop. 5.8]` | Coherent Split-or-Johnson (Babai Jan 2017 fix) | `lb_comb::soj::coherent_soj` | `WO-05` |
| `[HBD §5.3.1–5.3.3]` | Alignment & descent from `α`-coloring, colored `α`-partition, or Johnson scheme | `lb_core::reduction::*` | `WO-07` |
| `[HBD §6.1.1, Eq. (8)]` | `LocalCertificate` (`Full(K(T))` / `NotFull(W, M(T))`) | `lb_core::certificates::local_certificate` | `WO-08` |
| `[HBD §6.1.2, Eqs. (9)–(11)]` | `CompareCertificates` & `I(x, x', (T), (T'))` | `lb_core::certificates::compare_certificates` | `WO-08` |
| `[HBD §6.2, Cases 1, 2a, 2b, 3]` | Aggregation of local certificates | `lb_core::aggregate::*` | `WO-08` |
| `[HBD §A.1–A.2]` | `BlockTower`, potential `ρ`, execution-time counters | `lb_perm::blocks::BlockTower`, `lb_core::stats::Stats` | `WO-02`, `WO-07` |
| `[HBD §B, Ex. B.3]` | Luks bounded-degree GI → SI reduction | `lb_graph::bounded_degree::*` | `WO-03` |
| `[SW19 §9, Lemma 9.1, Thm. 9.4]` | Canonical generating sets for ordered groups | `lb_perm::canonical::canonical_generators` | `WO-02` |
| `[Bab19 §5, Def. 5.1, Prop. 5.3–5.7, Obs. 5.4]` | Canonical Placement Cosets, Chain Rule, Left & Right Descent | `lb_canon::cp::*` | `WO-09` |
| `[Bab19 §11]` | Large Window canonization (`|W(T, x)| ≥ n/10`) | `lb_canon::giant::large_window` | `WO-10` |
| `[Bab19 §§12–16, Thm. 12.1, Cor. 13.3, Prop. 14.2, Prop. 15.3]` | Jordan–Liebeck Sandwich sets `S(x)`, asymmetric test-set point `u(T)`, `(2t)`-ary relation `R̃(x)` | `lb_canon::asymmetric::*`, `lb_canon::relation_2t::*` | `WO-10` |

---

## 16. Glossary

| Term | Definition |
|---|---|
| **Giant** | `Alt(Δ)` or `Sym(Δ)` acting on `Δ` (`G ≥ Alt(Δ)`) |
| **Block tower (`𝓑₁ ≺ … ≺ 𝓑_t`)** | Chain of progressively coarser `G`-invariant partitions of `Ω` (`[HBD §A.1]`), with potential `ρ = ∑ (2⌊log₂ r_i⌋ − 1)` |
| **Colored `α`-partition** | Vertex coloring of `Γ` plus a partition of each color class into equal-sized blocks of size `b` with `2 ≤ b ≤ α|Γ|` (or `1` when already an `α`-coloring; `[HBD §2.3]`) |
| **`k`-ary configuration** | Partition `c : Γ^k → 𝒞` knowing equality patterns `ρ(x⃗)` and commuting with all index maps `τ ∈ 𝔐({1,…,k})` (`[HBD Def. 2.5]`) |
| **`k`-ary coherent configuration** | `k`-ary configuration with constant intersection numbers `γ(k⃗, j)` (`[HBD Def. 2.8]`) |
| **Uniprimitive** | Homogeneous classical (`2`-ary) coherent configuration that is non-clique and whose non-diagonal color graphs are all connected (`[HBD Def. 2.14]`) |
| **Affected point** | `ω ∈ Ω` such that `φ(G_ω)` does not contain `Alt(T)` (`[HBD Def. 4.2]`) |
| **Test set / Fullness** | `T ⊆ Γ` of size `k = Θ(log n)`; *full* if `φ(Aut_{G_T}(x))|_T ≥ Alt(T)` (`[HBD §6.1.1]`) |
| **Asymmetric test set** | Non-full test set `T` with `|M(T, x)| = 1`, requiring canonical point selection `u(T) ∈ T` in single-input canonization (`[Bab19 §12, §15]`) |
| **Canonical Placement Coset (`CP_C^W(x)`)** | Subcoset `τ · Aut_H^W(x^τ) ⊆ C` mapping `x` on `W` to its unique canonical form `F_C^W(x)` (`[Bab19 Def. 5.1]`) |
