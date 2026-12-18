# Implementation Plan — `luks-babai`

> A faithful reference implementation, in Rust with Python bindings, of the
> quasipolynomial-time Graph Isomorphism algorithm of **László Babai**, built on
> the group-theoretic framework of **Eugene Luks**, following the exposition and
> corrected analysis of **Harald Helfgott**, plus quasipolynomial-time
> **canonical labeling**.

| | |
|---|---|
| Status | Planning |
| Languages | Rust (core), Python ≥ 3.9 (bindings) |
| Build | Cargo workspace + [maturin](https://www.maturin.rs/) + [PyO3](https://pyo3.rs/) |
| License | Dual MIT / Apache-2.0 |
| Distribution | crates.io (core crates) and PyPI (`luks-babai`) |
| Language of code & docs | English |

---

## Table of contents

1. [Goals and non-goals](#1-goals-and-non-goals)
2. [References](#2-references)
3. [Mathematical overview](#3-mathematical-overview)
4. [Design principles](#4-design-principles)
5. [Repository layout](#5-repository-layout)
6. [Crate `lb-perm`: permutation group algorithms](#6-crate-lb-perm-permutation-group-algorithms)
7. [Crate `lb-comb`: combinatorial machinery](#7-crate-lb-comb-combinatorial-machinery)
8. [Crate `lb-core`: String Isomorphism (Luks + Babai)](#8-crate-lb-core-string-isomorphism-luks--babai)
9. [Crate `lb-canon`: canonical labeling](#9-crate-lb-canon-canonical-labeling)
10. [Crate `lb-py` and the Python package](#10-crate-lb-py-and-the-python-package)
11. [Verification strategy](#11-verification-strategy)
12. [Tooling, CI and release](#12-tooling-ci-and-release)
13. [Milestones](#13-milestones)
14. [Risks and mitigations](#14-risks-and-mitigations)
15. [Traceability matrix](#15-traceability-matrix)
16. [Glossary](#16-glossary)

---

## 1. Goals and non-goals

### Goals

- **G1 — Faithfulness.** Implement the algorithm exactly as described by
  Helfgott (arXiv:1701.04372 / 1710.04574). Every non-trivial function cites
  the section / lemma / proposition it implements. When the text leaves an
  implementation choice open (e.g. which CGT subroutine to use), the choice is
  documented in an *Implementation Note* (`docs/notes/NNNN-*.md`).
- **G2 — Correctness.** Every isomorphism returned is verified; every
  automorphism group returned is validated; results are cross-checked against
  independent oracles (nauty, GAP, networkx).
- **G3 — Determinism.** The default build is fully deterministic (same input ⇒
  same output, same trace). A randomized Las Vegas variant of selected
  group-theoretic subroutines is available behind the `randomized` feature,
  always with deterministic verification of its results.
- **G4 — Canonical labeling.** Provide canonical forms for graphs and strings
  under permutation groups in quasipolynomial time (Babai 2019; Schweitzer–Wiebking 2019).
- **G5 — Usability.** A clean Python API interoperable with `networkx`,
  `numpy`, and plain edge lists; typed (`.pyi` stubs); wheels on PyPI for
  Linux, macOS, Windows.
- **G6 — Pedagogy.** A tracing mode that records which branch of the
  recursion is taken and why, so the library can be used to study the algorithm.

### Non-goals

- Competing with nauty / Traces / bliss / saucy in raw speed. **No practical
  shortcuts** (individualization–refinement search trees, invariant-based
  pruning, etc.) are added to the main algorithm. Fast paths are only allowed
  where the cited text itself permits them (e.g. Luks' brute force for small
  groups) and must not change the algorithm's structure.
- Group isomorphism, hypergraph isomorphism, or code equivalence beyond what
  falls out naturally from String Isomorphism.

---

## 2. References

| Key | Reference | Role |
|---|---|---|
| **[Hel]** | H. A. Helfgott, *Isomorphismes de graphes en temps quasi-polynomial (d'après Babai et Luks, Weisfeiler–Leman, …)*, Séminaire Bourbaki, exp. 1125, 2017. arXiv:1701.04372 | **Primary specification** |
| **[HBD]** | H. A. Helfgott, J. Bajpai, D. Dona, *Graph isomorphisms in quasi-polynomial time*, arXiv:1710.04574 | English translation of [Hel]; section numbers in code refer to this version |
| [Bab15] | L. Babai, *Graph Isomorphism in Quasipolynomial Time*, arXiv:1512.03547 (v2, Jan 2017 fix) | Original algorithm |
| [Bab19] | L. Babai, *Canonical form for graphs in quasipolynomial time: preliminary report*, STOC 2019 | Canonical labeling |
| [SW19] | P. Schweitzer, D. Wiebking, *A unifying method for the design of algorithms canonizing combinatorial objects*, STOC 2019 | Canonization framework (labeling cosets) |
| [Luk82] | E. M. Luks, *Isomorphism of graphs of bounded valence can be tested in polynomial time*, JCSS 25 (1982) | Luks framework |
| [BL83] | L. Babai, E. M. Luks, *Canonical labeling of graphs*, STOC 1983 | Canonical forms under cosets |
| [Cam81] | P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. LMS 13 (1981) | Large primitive groups |
| [Mar02] | A. Maróti, *On the orders of primitive groups*, J. Algebra 258 (2002) | Explicit bound used in [Hel] |
| [Ser03] | Á. Seress, *Permutation Group Algorithms*, Cambridge, 2003 | CGT subroutines |
| [HEO05] | D. Holt, B. Eick, E. O'Brien, *Handbook of Computational Group Theory*, 2005 | CGT subroutines |
| [WL68] | B. Weisfeiler, A. Leman, *The reduction of a graph to canonical form …*, 1968 | Color refinement / coherent configurations |
| [CFI92] | J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph identification*, Combinatorica 12 (1992) | Hard test instances |

A machine-readable copy (`docs/references.bib`) will be maintained.

---

## 3. Mathematical overview

### 3.1 The problem the core solves

Everything reduces to **String Isomorphism** (SI) [Hel §2]:

- **Input:** a permutation group `G ≤ Sym(Ω)` given by generators, and two
  strings `x, y : Ω → Σ`.
- **Output:** `Iso_G(x, y) = { g ∈ G : x^g = y }`, which is either empty or a
  coset `Aut_G(x) · τ`. It is returned as (strong generating set of
  `Aut_G(x)`, representative `τ`).

Graph Isomorphism for graphs `X, Y` on `[n]` reduces to SI with
`Ω = [n]²` (ordered pairs), `G = Sym(n)` acting diagonally, and `x, y` the
adjacency matrices (with vertex/edge colors encoded in `Σ`).

Notation used in code:

- `Iso_{Hσ}(x, y)` for a coset `Hσ` satisfies
  `Iso_{Hσ}(x, y) = Iso_H(x, y^{σ⁻¹}) · σ`.
- For a `G`-invariant subset `Δ ⊆ Ω` ("window"), `Iso^Δ_G(x, y)` only requires
  agreement on `Δ`.

### 3.2 Luks' framework [Hel §2], [Luk82]

1. **Intransitive `G`.** Let `Δ₁` be an orbit. Compute
   `Iso^{Δ₁}_G(x, y) = Hτ`, then `Iso_G(x, y) = Iso^{Ω∖Δ₁}_{Hτ}(x, y)`
   (chain rule on orbits).
2. **Transitive but imprimitive `G`.** Take a minimal block system `𝓑`; let
   `N = ker(G → Sym(𝓑))`. Decompose `G = ⋃ N σᵢ` over coset representatives
   of `N` and recurse: `Iso_G = ⋃ Iso_{Nσᵢ}`. `N` is intransitive, so case 1
   applies.
3. **Primitive action with small image.** If `G` acts primitively on `𝓑` and
   the image is small (`|G^𝓑| ≤ |𝓑|^{O(log |𝓑|)}`), enumerate cosets of the
   kernel. The cost is bounded by the size of the image.

Luks alone gives polynomial time for groups with bounded composition factors
(e.g. bounded valence graphs); the obstacle is **large primitive groups**.

### 3.3 Large primitive groups [Hel §3], [Cam81], [Mar02]

Cameron's theorem (with Maróti's explicit bound): a primitive group `H` of
degree `m` with `|H| > m^{1 + log₂ m}` (for `m` above a small constant) has a
normal subgroup `N` of small index whose structure is Alt(k) acting on
`t`-subsets, inside a product action of a wreath product `Sym(k) ≀ Sym(r)`.
Operationally, this yields a homomorphism

`φ : G' → Sym(Γ)`, with `φ(G') ≥ Alt(Γ)` ("giant"), `|Γ| = k` large,

defined on a subgroup `G' ≤ G` of small index (enumerated à la Luks).
**The rest of Babai's algorithm handles this giant case.**

### 3.4 Babai's giant case [Hel §§4–6], [Bab15]

Given `φ : G → Sym(Γ)` onto a giant, `|Γ| = m`, with `m` larger than a
threshold `≈ C log n`:

**(a) Local certificates [Hel §5].** Fix `k = Θ(log n)`. For every *test set*
`T ⊆ Γ` of size `k`, compute a certificate deciding whether `T` is **full**:
whether `φ(Aut_{G_T}(x))` restricted to `T` contains `Alt(T)`. The
computation iterates "affected/unaffected" points of `Ω`, alternating between
computing automorphisms on a window and enlarging the window. The
**Unaffected Stabilizers Lemma** [Hel, Lemma 5.x] guarantees each step either
stabilizes or reduces through a group with no large alternating sections, so
each certificate costs a *recursive call on strictly smaller instances* plus
Luks-type enumeration. Each certificate is either:

- *full*: a group `W_T ≤ Aut_G(x)` with `φ(W_T)|_T ≥ Alt(T)`, or
- *non-full*: a canonical (with respect to `(G, x, T)`) proof of
  non-fullness — a subgroup `φ(W_T)|_T` that is not a giant on `T`.

**(b) Aggregation [Hel §5].**
- If "many" test sets are full, the group generated by their `W_T` maps onto
  a giant on a large canonical subset of `Γ`; this yields a large part of
  `Aut_G(x)` and reduces the problem to cosets of a subgroup of small index.
- Otherwise, comparing certificates for `x` and `y` across pairs of test sets
  yields a **canonical `k`-ary relational structure** on `Γ` (color each
  `k`-tuple by the isomorphism type of its certificate), with "symmetry
  defect" bounded away from total.

**(c) Design Lemma + Weisfeiler–Leman [Hel §6].** From the `k`-ary structure,
after individualizing `O(k)` points (multiplicative cost `m^{O(k)}`), obtain a
**non-trivial coherent configuration** on `Γ` (classical WL refinement).

**(d) Split-or-Johnson [Hel §6].** A non-trivial coherent configuration on
`Γ` yields, after individualizing a polylogarithmic number of points, either:
- a canonical coloring of `Γ` where no color class has more than `(3/4)|Γ|`
  points, or a canonical equipartition with block size ≥ 2 — **Split**, or
- a canonical subset `Γ' ⊆ Γ`, `|Γ'| ≥ (3/4)|Γ|`, carrying a **Johnson
  scheme** `J(m', t)`, `t ≥ 2`, identifying `Γ'` with `t`-subsets of an
  `m'`-set, `m' ≈ |Γ'|^{1/t}` — **Johnson**.

In both cases, replacing `G` by the stabilizer of the canonical structure
(found à la Luks) reduces the giant degree `m` by a constant factor (Split) or
to roughly `√m` (Johnson), and the recursion continues.

**(e) Complexity [Hel §7].** Helfgott's analysis gives running time
`exp(O((log n)³))`; Babai's stated bound is `exp(O((log n)^c))`. The
implementation exposes counters so the recursion depth and branching factors
can be measured empirically (see §11.6).

### 3.5 Canonical labeling [Bab19], [SW19], [BL83]

A **canonical labeling** for strings under cosets is a map `CL` such that for
a coset `Gσ ≤ Sym(Ω)` and a string `x`:

1. `CL(Gσ, x) ⊆ Gσ` is a non-empty sub-coset of the form `Aut·λ`, where
   `Aut` is the group of automorphisms of `x` inside the relevant group and
   `λ` is a single canonical labeling;
2. `CF(Gσ, x) := x^{CL(Gσ, x)}` depends only on the orbit of `(Gσ, x)` under
   relabeling: `CF(Gστ, x^τ) = CF(Gσ, x)` for all `τ ∈ Sym(Ω)`.

Then `X ≅ Y ⟺ CF(Sym(n), X) = CF(Sym(n), Y)`, and a graph's canonical form
can be hashed/stored. The canonization version replaces every "compare `x`
with `y`" step of SI by "compute a canonical object from `x` alone", which
requires every intermediate construction (block systems, giant homomorphisms,
certificates, relational structures, coherent configurations, Split/Johnson
outputs) to be **canonical with respect to the input coset**, and requires
ordering choices (e.g. lexicographic minima over coset representatives in
Luks' steps, à la [BL83]). [Bab19] and [SW19] show this can be done within
the same quasipolynomial bound; [SW19] gives a clean general framework
("labeling cosets") that we follow for the plumbing.

---

## 4. Design principles

1. **Spec-driven.** Each module starts from a written spec in
   `docs/spec/` that paraphrases the corresponding section of [HBD] with
   precise inputs/outputs, invariants, and the cited lemma. Code follows spec.
2. **Canonicity as a type-level concern.** Functions that must be canonical
   (isomorphism-invariant) take only canonical inputs (`&Coset`, `&Str`,
   already-canonical structures) and never depend on memory addresses, hash
   iteration order, or thread scheduling. `HashMap` is banned in canonical code
   paths (use `BTreeMap` / sorted vectors); lint enforced with `clippy`
   `disallowed_types` per crate.
3. **Two-sided API.** SI routines are written as functions computing a
   canonical object from one side, applied to `x` and to `y`, then compared.
   This both mirrors [Hel] and makes the canonization port (§9) mechanical.
4. **Explicit cost accounting.** A `Budget`/`Stats` context threads through
   recursion recording: depth, number of recursive calls per branch type,
   individualized points, group orders encountered.
5. **Tracing.** `tracing` spans at every branch (`luks.intransitive`,
   `luks.imprimitive`, `cameron`, `babai.local_cert`, `babai.aggregate`,
   `design_lemma`, `split_or_johnson.split`, `…johnson`), exportable to JSON.
6. **No `unsafe`** in algorithmic crates (`#![forbid(unsafe_code)]`), except
   possibly a small, audited permutation kernel if benchmarks justify it.
7. **Parallelism without nondeterminism.** `rayon` is used for embarrassingly
   parallel loops (test sets, coset enumeration) whose results are collected
   in a deterministic order.

---

## 5. Repository layout

```
luks-babai/
├── Cargo.toml                 # workspace
├── pyproject.toml             # maturin build for the Python package
├── rust-toolchain.toml        # pinned stable toolchain
├── LICENSE-MIT
├── LICENSE-APACHE
├── README.md
├── PLAN.md                    # this document
├── CHANGELOG.md
├── crates/
│   ├── lb-perm/               # permutations & permutation groups (no graph deps)
│   ├── lb-comb/               # color refinement, k-WL, coherent configs, Johnson, design lemma
│   ├── lb-core/               # String Isomorphism: Luks + Cameron + Babai
│   ├── lb-canon/              # canonical labeling (labeling cosets)
│   ├── lb-graph/              # graph types, reductions Graph → SI, I/O (DIMACS, graph6, edge lists)
│   └── lb-py/                 # PyO3 bindings (cdylib → luks_babai._native)
├── python/
│   └── luks_babai/
│       ├── __init__.py
│       ├── _native.pyi
│       ├── interop.py         # networkx / igraph / numpy / scipy.sparse
│       ├── trace.py           # trace viewer helpers
│       └── py.typed
├── tests/
│   ├── data/                  # fixture graphs & groups (+ oracle outputs)
│   └── python/                # pytest + hypothesis
├── benches/                   # criterion + pytest-benchmark
├── tools/
│   ├── gen_fixtures/          # scripts generating oracle data with nauty / GAP
│   └── trace_viz/             # notebook / HTML trace visualizer
└── docs/
    ├── spec/                  # module specs derived from [HBD]
    ├── notes/                 # implementation notes (decisions not fixed by the text)
    ├── references.bib
    └── book/                  # mdBook user & theory guide
```

---

## 6. Crate `lb-perm`: permutation group algorithms

No mature computational-group-theory crate exists in Rust; this crate is built
from scratch following [Ser03] and [HEO05].

### 6.1 Data types

| Type | Description |
|---|---|
| `Point = u32` | Domain point |
| `Perm` | Image array `Box<[Point]>`; ops: `compose`, `inverse`, `pow`, `apply`, `cycles`, `support`, `order`, action on sets/tuples |
| `PermGroup` | Degree + generators + lazily computed `Bsgs` |
| `Bsgs` | Base `β₁..β_k`, strong generators, Schreier trees per level (`SchreierVector`) |
| `Coset` | `(PermGroup, Perm)` representing `Gσ`; empty coset as `Option<Coset>` |
| `BlockSystem` | Partition of the domain into blocks, block-of-point map |
| `ActionHom` | Homomorphism `G → Sym(Δ)` given by an action (on blocks, orbits, subsets, Γ) with image/kernel/preimage |

### 6.2 Algorithms (with acceptance criteria)

| # | Algorithm | Notes | Done when |
|---|---|---|---|
| P1 | Orbits, Schreier vectors, transversals | BFS on generators | Orbits match GAP on fixture set |
| P2 | **Deterministic Schreier–Sims** | Classic version with Sims' filter; incremental base extension | `order()` matches GAP for Sym, Alt, PSL(d,q), M₁₁–M₂₄, wreath products, n ≤ 10⁴ |
| P3 | Sifting / membership test | Standard | Property tests: random products are members, random perms of known small groups are not |
| P4 | Pointwise stabilizers, base change | Base change by conjugation / transposition of base points | Stabilizer orders equal `|G| / |orbit|` chains |
| P5 | Normal closure, derived subgroup | Needed for giant / socle detection | Matches GAP |
| P6 | Primitivity test & minimal block systems | Atkinson's algorithm | All block systems of fixture groups found |
| P7 | Action homomorphisms | On blocks / orbits / t-subsets; kernel via BSGS of a direct-product embedding or via stabilizer chain | `|G| = |image|·|kernel|` |
| P8 | **Giant recognition** | Deterministic: `G ≥ Alt(Δ)` iff `|G| ≥ |Δ|!/2` via BSGS (and `G ≤ Sym(Δ)`); Bochert-bound shortcut | Correct on all primitive groups of degree ≤ 30 (fixtures from GAP's primitive group library) |
| P9 | Coset enumeration / transversal of a subgroup of small index | Uses BSGS of `G` and membership in `H` | Index equals `|G|/|H|` |
| P10 | Coset intersection in Luks' special cases | Only the cases needed by §8 | Matches brute force on small groups |
| P11 | **Cameron structure detection** | For primitive `H` of degree `m` with `|H| > m^{1+log₂ m}`: compute socle, identify `Alt(k)^r` acting in product action on `t`-subsets, build `φ: H' → Sym(Γ)` with `|Γ| = k` | Correct on `Sym(k)` on `t`-subsets and `Sym(k) ≀ Sym(r)` product actions, k ≤ 20 |
| P12 | Randomized Schreier–Sims (`randomized` feature) | Las Vegas: verified by deterministic order check / Schreier–Todd–Coxeter–Sims verification | Same results as P2 |

Implementation Notes to write: *0001 Schreier–Sims variant*, *0002 kernel
computation*, *0003 socle computation for large primitive groups*,
*0004 giant recognition*.

---

## 7. Crate `lb-comb`: combinatorial machinery

### 7.1 Structures

| Type | Description |
|---|---|
| `Coloring` | Ordered partition of a vertex set (canonical color order) |
| `RelStructure<K>` | `k`-ary relational structure: color function on `Γ^k` (sparse/dense backends) |
| `CoherentConfig` | Partition of `Γ²` into relations with intersection numbers `p^k_{ij}` |
| `JohnsonScheme` | Identification `Γ' ↔ ([m'] choose t)` |

### 7.2 Algorithms

| # | Algorithm | Reference | Done when |
|---|---|---|---|
| C1 | Color refinement (1-WL), `O((n+m) log n)` Hopcroft-style | [WL68] | Stable colorings equal to reference on fixtures; canonical color names |
| C2 | Classical 2-WL (coherent closure) | [WL68], [Hel §6] | Produces coherent configurations; verified by checking intersection numbers |
| C3 | `k`-WL for relational structures (small `k`) | [Hel §6] | Distinguishes known pairs (e.g. CFI with appropriate k) |
| C4 | Individualization + refinement with explicit multiplicative cost | [Hel §6] | Cost accounted in `Stats` |
| C5 | Coherent configuration predicates: homogeneous, primitive, uniprimitive, clique | [Hel §6] | Unit tests on association schemes from fixtures |
| C6 | Johnson scheme recognition `J(m', t)` (and reconstruction of the `m'`-set) | [Hel §6] | Recognizes `J(m,t)` and rejects other SRGs with same parameters |
| C7 | **Design Lemma** | [Hel §6, Design Lemma] | From any `k`-ary structure with bounded symmetry defect, returns `O(k)` points to individualize and a non-trivial coherent configuration |
| C8 | **Split-or-Johnson** | [Hel §6, Thm "Split-or-Johnson"] | Returns Split (coloring / equipartition) or Johnson (`Γ'`, `J(m',t)`) satisfying the size bounds; canonical w.r.t. input |
| C9 | Bipartite/“Babai's” lemma on uniprimitive configurations (coherent config ⇒ small pinning set breaks symmetry, with bound used in C8) | [Hel §6] | Unit tests on uniprimitive schemes |

Implementation Notes: *0005 canonical color naming*, *0006 2-WL data
layout*, *0007 Johnson recognition*.

---

## 8. Crate `lb-core`: String Isomorphism (Luks + Babai)

### 8.1 Public API (Rust)

```rust
pub struct Str { pub colors: Vec<Color> }        // x : Ω → Σ

pub fn string_isomorphism(g: &Coset, x: &Str, y: &Str, ctx: &mut Ctx) -> Option<Coset>;
pub fn string_automorphisms(g: &PermGroup, x: &Str, ctx: &mut Ctx) -> PermGroup;
pub fn windowed_isomorphism(g: &Coset, window: &[Point], x: &Str, y: &Str, ctx: &mut Ctx) -> Option<Coset>;
```

`Ctx` holds configuration (thresholds, constants from [Hel]), `Stats`, and the
tracing span stack.

### 8.2 Recursion (top level)

```text
SI(Gσ, x, y):
  if |Ω| ≤ SMALL or |G| ≤ BRUTE:           brute force over G       [Hel §2]
  if G intransitive:                        chain over orbits        [Hel §2, Luks]
  B := minimal block system of G
  if B non-trivial (imprimitive):           recurse on kernel cosets [Hel §2, Luks]
  -- now G acts primitively on B (possibly B = Ω)
  if |G^B| small (Maróti bound):            enumerate kernel cosets  [Hel §3]
  (G', φ) := cameron_reduction(G)           giant hom φ: G' → Sym(Γ) [Hel §3]
  for each coset G'τ of G' in G:            (small index)
      collect Babai(G'τ, φ, x, y)                                   [Hel §§4–6]
  return union of results
```

### 8.3 Babai's procedure for a giant homomorphism

```text
Babai(Gσ, φ: G → Sym(Γ) giant, x, y):
  m := |Γ|
  if m ≤ THRESHOLD(n):  treat via Luks enumeration of φ(G)           [Hel §4]
  k := TEST_SET_SIZE(n)  # Θ(log n), per [Hel]
  -- (a) local certificates, computed for x and for y
  for T in (Γ choose k):  cert_x[T] := LocalCertificate(G, φ, x, T)  [Hel §5]
                          cert_y[T] := LocalCertificate(G, φ, y, T)
  -- (b) aggregation
  if many full certificates:
       F := ⟨W_T : T full⟩;  reduce via giant on canonical Γ₀ ⊆ Γ    [Hel §5]
  else:
       R_x, R_y := canonical k-ary relational structures on Γ         [Hel §5]
       -- (c) design lemma, (d) split-or-Johnson (for all choices of the
       --     O(log n) individualized points on the y-side, one fixed choice on x)
       for each individualization choice:
           S_x, S_y := SplitOrJohnson(DesignLemma(R_x), DesignLemma(R_y))  [Hel §6]
           if types differ: continue
           H := stabilizer in G of the canonical structure (via Luks)
           recurse SI on H-cosets with reduced giant degree
  return union of resulting cosets
```

### 8.4 Local certificates (detailed)

```text
LocalCertificate(G, φ, x, T):                                      [Hel §5]
  G_T := φ⁻¹(Sym(Γ)_{T})        # setwise stabilizer of T, via preimage
  A   := φ⁻¹(Alt(T)) ∩ G_T  restricted appropriately
  W := G_T ; Δ := ∅              # Δ = affected points so far
  loop:
     Δ' := points of Ω affected by W (orbits on which φ(W)|_T acts non-trivially)
     if Δ' = Δ: break
     Δ := Δ'
     W := Aut^Δ_W(x)            # recursive windowed SI on smaller instance
     if φ(W)|_T is not a giant on T: return NonFull(φ(W)|_T)
  return Full(W)
```

Correctness and cost of this loop rest on the **Unaffected Stabilizers Lemma**;
the implementation asserts (in debug builds) the hypotheses of the lemma
(`m > max(8, 2 + log₂ n)` and related conditions as stated in [Hel]).

### 8.5 Constants and thresholds

All constants (`SMALL`, `BRUTE`, `THRESHOLD(n)`, `TEST_SET_SIZE(n)`, the
"many full certificates" fraction, Split/Johnson ratios) are defined in one
module `lb_core::params` with doc-comments citing [Hel]. They are
configurable via `Ctx` **only** for testing (to force branches on small
inputs); production defaults equal the text's values.

### 8.6 Graph reductions (`lb-graph`)

- `Graph` (undirected/directed, vertex colors, edge colors), CSR adjacency.
- `graph_to_si(X) -> (Coset, Str)`: `Ω = [n]²`, `G = Sym(n)` acting on pairs
  (generators: induced action of a transposition and an n-cycle), `x(i,j)` =
  encoded (vertex color of i if i=j, edge color / non-edge otherwise).
- I/O: edge lists, DIMACS, graph6/sparse6/digraph6.

---

## 9. Crate `lb-canon`: canonical labeling

### 9.1 API

```rust
pub fn canonical_labeling(g: &Coset, x: &Str, ctx: &mut Ctx) -> Coset;   // CL(Gσ, x)
pub fn canonical_form(g: &Coset, x: &Str, ctx: &mut Ctx) -> Str;         // CF(Gσ, x)
pub fn graph_canonical_form(x: &Graph, ctx: &mut Ctx) -> (Graph, Perm, PermGroup);
```

### 9.2 Approach

1. **Labeling cosets** [SW19]: work with objects `(Λ, x)` where `Λ` is a
   coset of labelings `Ω → [|Ω|]`; canonization functions map such pairs to a
   sub-coset, compatible with relabeling.
2. **Luks steps canonically** [BL83]: orbits ordered canonically (by
   canonical form of the restricted string); block systems chosen canonically
   (minimal block systems are canonical as a set; choose among them by
   canonical comparison); coset enumeration replaced by "compute the canonical
   form for every coset representative, keep the lexicographically minimal
   ones, union their labeling cosets".
3. **Babai steps canonically** [Bab19]: local certificates, aggregation,
   design lemma and Split-or-Johnson are already canonical w.r.t. `(G, x)` by
   design (§4.2–4.3); individualization over all choices becomes "canonize
   for each choice and keep minima".
4. **Self-check:** `SI` is re-implemented on top of `CF` (`X ≅ Y ⟺ CF(X) =
   CF(Y)`) and cross-validated against `lb-core`'s direct SI.

Implementation Notes: *0008 labeling-coset representation*,
*0009 lexicographic order on strings and structures*.

---

## 10. Crate `lb-py` and the Python package

### 10.1 Python API

```python
import luks_babai as lb

# Graphs: accepts networkx.Graph/DiGraph, edge lists, numpy/scipy adjacency
lb.is_isomorphic(G1, G2, *, node_color=None, edge_color=None) -> bool
lb.find_isomorphism(G1, G2, ...) -> dict | None
lb.automorphism_group(G, ...) -> lb.PermGroup
lb.canonical_form(G, ...) -> lb.CanonicalForm   # .graph, .labeling, .certificate (bytes, hashable)
lb.canonical_labeling(G, ...) -> dict

# Strings under permutation groups
lb.string_isomorphism(group: lb.PermGroup, x: Sequence[Hashable], y: Sequence[Hashable]) -> lb.Coset | None
lb.string_canonical_form(group, x) -> tuple

# Permutation groups
g = lb.PermGroup([[1, 0, 2], [1, 2, 0]])
g.order(); g.orbits(); g.is_transitive(); g.is_primitive(); g.block_systems()
g.contains(p); g.stabilizer(point); g.random_element(seed=0); g.generators

# Introspection
with lb.trace() as t:
    lb.is_isomorphic(G1, G2)
t.to_json(); t.summary()     # branch counts, recursion depth, individualizations
```

### 10.2 Binding details

- PyO3 (abi3, Python ≥ 3.9) + `numpy` crate; GIL released (`allow_threads`)
  during computation; `KeyboardInterrupt` checked periodically via a
  cancellation flag in `Ctx`.
- Errors mapped to `lb.LuksBabaiError` subclasses (`InvalidInput`,
  `Cancelled`, `ResourceLimit`).
- Optional dependency extras: `luks-babai[networkx]`, `[numpy]`, `[dev]`.
- Full `.pyi` stubs; `mypy --strict` clean.

---

## 11. Verification strategy

### 11.1 Oracles (offline-generated fixtures in `tests/data/`)

| Oracle | Used for |
|---|---|
| nauty / Traces (`dreadnaut`, `pynauty`) | `|Aut(X)|`, isomorphism, canonical-form equivalence classes |
| GAP (+ `PrimGrp`, `TransGrp` libraries) | Group orders, block systems, primitivity, socles, giant recognition |
| networkx VF2 | Small-instance isomorphism sanity checks |
| SymPy combinatorics | Independent check for small groups in CI (no GAP needed at test time) |

### 11.2 Instance families

- Random `G(n,p)`, random regular graphs, random trees.
- **Strongly regular graphs** (Paley, Latin square, Brouwer's tables;
  Spence's SRG collections), including non-isomorphic cospectral pairs.
- **Johnson / Kneser / Hamming graphs**, `t`-subset actions (exercise
  Cameron + Johnson branches).
- **CFI graphs** over various base graphs (defeat `k`-WL).
- Projective planes, incidence graphs, Hadamard-matrix graphs.
- Synthetic SI instances designed to force each branch (with lowered
  thresholds via `Ctx`).

### 11.3 Property-based tests

- `proptest` (Rust) / `hypothesis` (Python): for random `X` and random
  `π ∈ Sym(n)`, `find_isomorphism(X, π(X))` returns a verified isomorphism;
  `CF(X) = CF(π(X))`; `|Aut(X)| = |Aut(π(X))|`.
- Group invariants: `|G| = |orbit| · |stabilizer|`, `|G| = |im φ|·|ker φ|`.

### 11.4 Output certification (always on)

- Returned isomorphisms are checked edge-by-edge before returning.
- Returned automorphism groups: every generator checked; in test builds the
  order is compared to nauty.
- Canonical forms: in test builds, `CF(X)` is checked to be isomorphic to `X`
  via the returned labeling.

### 11.5 Branch coverage

Each branch label of the tracing scheme (§4, principle 5) must be hit by at least one test; CI fails
otherwise (`tools/branch_coverage.py` parses traces of the test run).

### 11.6 Empirical complexity study

Benchmarks record `Stats` (recursion depth, number of calls per branch,
individualized points, maximal giant degree) on scaling families to compare
with the `exp(O((log n)³))` analysis. Results are reported in the docs —
not as speed claims but as structural validation.

### 11.7 Fuzzing

`cargo-fuzz` targets for graph6 parsing, `Perm` construction, and
`string_isomorphism` on tiny random inputs vs brute force.

---

## 12. Tooling, CI and release

| Area | Choice |
|---|---|
| Rust | Stable, pinned in `rust-toolchain.toml`; MSRV documented |
| Lint/format | `rustfmt`, `clippy -D warnings` (+ `disallowed_types` in canonical paths), `ruff`, `mypy --strict` |
| Tests | `cargo nextest`, `pytest`, `hypothesis`, `proptest`, `cargo-fuzz` (nightly job) |
| Coverage | `cargo llvm-cov`, `coverage.py`; branch-label coverage (§11.5) |
| Benchmarks | `criterion`, `pytest-benchmark`; tracked in CI artifacts |
| Docs | rustdoc (docs.rs), mdBook theory/user guide, Sphinx/mkdocs for Python API (GitHub Pages) |
| CI | GitHub Actions: Linux/macOS/Windows × Python 3.9–3.13; nightly long-running fixture suite |
| Wheels | `PyO3/maturin-action`: manylinux (x86_64, aarch64), musllinux, macOS (x86_64, arm64), Windows (x86_64); abi3 |
| Release | Tag `vX.Y.Z` ⇒ publish crates to crates.io and wheels+sdist to PyPI via trusted publishing (OIDC); `CHANGELOG.md` (Keep a Changelog), SemVer |
| Licensing | Dual MIT OR Apache-2.0, SPDX headers in every source file |

---

## 13. Milestones

Each milestone ends with a tagged pre-release and a short report in
`docs/reports/`.

### M0 — Scaffolding (`v0.0.1`)
- [ ] Cargo workspace with empty crates, `pyproject.toml`, maturin build.
- [ ] `import luks_babai; luks_babai.__version__` works from a wheel.
- [ ] CI matrix, lint, format, license headers, issue/PR templates.
- [ ] `docs/spec/` skeleton with one spec file per section of [HBD].
- **Exit:** green CI on all platforms; wheels build.

### M1 — Permutation groups (`v0.1.0`)
- [ ] P1–P10 (§6.2) implemented with specs and notes 0001–0004.
- [ ] GAP fixture generator and fixtures committed.
- [ ] Python `PermGroup` bindings.
- **Exit:** all group fixtures pass; property tests pass; benchmarks baseline.

### M2 — Graph layer and Luks' algorithm (`v0.2.0`)
- [ ] `lb-graph`: graph types, I/O, reduction to SI.
- [ ] `lb-core`: brute force, intransitive, imprimitive, small-primitive cases.
- [ ] Python `is_isomorphic`, `find_isomorphism`, `automorphism_group`
      (complete but exponential on large primitive groups).
- **Exit:** agrees with nauty on bounded-valence graphs and random graphs up to
  the size where Luks alone is feasible; output certification on.

### M3 — Combinatorial machinery (`v0.3.0`)
- [ ] C1–C9 (§7.2), notes 0005–0007.
- **Exit:** coherent configurations verified; Johnson recognition correct;
  Design Lemma and Split-or-Johnson satisfy their stated bounds on fixtures
  (bounds asserted in tests).

### M4 — Cameron reduction (`v0.4.0`)
- [ ] P11 socle/structure detection, giant homomorphism construction.
- [ ] Integration into the SI recursion (§8.2).
- **Exit:** correct on all primitive groups in GAP's library up to a chosen
  degree; giant homomorphisms verified (`φ` is a homomorphism, image giant).

### M5 — Babai's algorithm (`v0.5.0`)
- [ ] Local certificates with Unaffected Stabilizers Lemma checks (§8.4).
- [ ] Aggregation (full / non-full), relational structures.
- [ ] Design Lemma + Split-or-Johnson integration and recursion (§8.3).
- [ ] Parameters module citing [Hel] (§8.5).
- **Exit:** full test suite passes with production parameters; all branch
  labels covered (with lowered thresholds where needed); agreement with nauty
  on all fixture families.

### M6 — Canonical labeling (`v0.6.0`)
- [ ] Labeling cosets, canonical Luks steps, canonical Babai steps (§9).
- [ ] `canonical_form`, `canonical_labeling` in Rust and Python.
- **Exit:** `CF(X) = CF(π(X))` for all fixtures and random relabelings;
  canonical-form classes coincide with nauty's isomorphism classes;
  SI-via-CF agrees with direct SI.

### M7 — Python API, docs, pedagogy (`v0.9.0`)
- [ ] Final Python API (§10), interop, stubs, error types, cancellation.
- [ ] Trace export + visualizer notebook.
- [ ] mdBook: theory guide mapping [HBD] sections to code; user guide; tutorials.
- **Exit:** docs published; all examples executed in CI.

### M8 — Hardening and 1.0 (`v1.0.0`)
- [ ] Fuzzing campaign, performance profiling (no algorithmic shortcuts),
      memory limits, optional `randomized` feature (P12).
- [ ] Empirical complexity report (§11.6).
- [ ] API freeze, SemVer guarantees, PyPI + crates.io release.

```mermaid
flowchart LR
    M0["M0 Scaffolding"] --> M1["M1 Perm groups"]
    M1 --> M2["M2 Graphs + Luks"]
    M1 --> M3["M3 Combinatorics"]
    M1 --> M4["M4 Cameron"]
    M2 --> M5["M5 Babai"]
    M3 --> M5
    M4 --> M5
    M5 --> M6["M6 Canonical labeling"]
    M6 --> M7["M7 Python API + docs"]
    M7 --> M8["M8 Hardening, v1.0"]
```

M2, M3 and M4 can proceed in parallel after M1.

---

## 14. Risks and mitigations

| Risk | Impact | Mitigation |
|---|---|---|
| Subtle mathematical errors (the original analysis itself had one, found by Helfgott) | Wrong results | Follow [Hel] strictly; specs reviewed against the text; debug assertions for lemma hypotheses; output certification; oracle cross-checks |
| Steps underspecified in the literature (e.g. explicit socle/giant-hom construction, canonical choices) | Implementation stalls | Implementation Notes with justification; prefer standard algorithms from [Ser03]/[HEO05] |
| Babai branches never triggered at testable sizes (huge constants) | Untested code | Threshold overrides in `Ctx` for tests only; synthetic instances; branch-coverage gate |
| Exponential memory in `k`-ary structures / test-set enumeration | OOM | Sparse representations; streaming over test sets; resource limits in `Ctx` raising `ResourceLimit` |
| Non-determinism from parallelism or hashing | Non-canonical output | Banned `HashMap` in canonical paths; deterministic `rayon` collection; determinism test running each instance twice with different thread counts |
| Canonization details in [Bab19] are a preliminary report | Gaps | Use [SW19] framework for plumbing; document deviations; extensive CF invariance testing |
| Scope creep toward practical solver | Loss of faithfulness | Non-goals in §1; PR checklist item "does this change the algorithm's structure?" |

---

## 15. Traceability matrix

Maintained as `docs/traceability.md`, generated from `#[doc = "[HBD §x.y, Lemma z]"]`
attributes by `tools/traceability.py`. Initial skeleton:

| Text ([HBD]) | Concept | Module / function |
|---|---|---|
| §2 | String Isomorphism, chain rule, Luks' reductions | `lb_core::luks::{intransitive, imprimitive, small_primitive}` |
| §3 | Cameron–Maróti, giant homomorphism | `lb_perm::cameron`, `lb_core::cameron_reduction` |
| §4 | Giant case setup, thresholds | `lb_core::babai::entry`, `lb_core::params` |
| §5 | Local certificates, Unaffected Stabilizers Lemma, aggregation | `lb_core::babai::{local_certificate, aggregate}` |
| §6 | Weisfeiler–Leman, coherent configurations, Design Lemma, Split-or-Johnson | `lb_comb::{wl, coherent, design_lemma, split_or_johnson}` |
| §7 | Complexity analysis | `lb_core::stats`, `benches/complexity` |
| [Bab19], [SW19] | Canonical labeling | `lb_canon::*` |

(Exact subsection and lemma numbers are filled in during M0 when specs are written.)

---

## 16. Glossary

| Term | Meaning |
|---|---|
| **Giant** | A permutation group on `Δ` containing `Alt(Δ)` |
| **Test set** | A subset `T ⊆ Γ` of size `Θ(log n)` used for local certificates |
| **Full** (test set) | `φ(Aut_{G_T}(x))|_T ≥ Alt(T)` |
| **Affected point** | A point of `Ω` on whose orbit the relevant stabilizer acts non-trivially via `φ` |
| **Coherent configuration** | A partition of `Γ²` closed under transposition with constant intersection numbers (stable under 2-WL) |
| **Johnson scheme `J(m,t)`** | Association scheme on `t`-subsets of `[m]`, relation = size of intersection |
| **Split** | Canonical coloring/equipartition reducing the giant degree by a constant factor |
| **Individualization (pinning)** | Giving a point a unique color; multiplies cost by the number of choices |
| **Window** | `G`-invariant subset of `Ω` on which agreement of strings is required |
| **Labeling coset** | Coset of bijections `Ω → [|Ω|]`, the basic object of canonization [SW19] |
