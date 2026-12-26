# Master Engineering Work Order — `luks-babai`

> Step-by-step execution specification to build, verify, and ship `luks-babai`
> (Rust workspace + Python `PyO3`/`maturin` package) implementing the
> Luks–Babai–Helfgott quasipolynomial-time String & Graph Isomorphism algorithm
> (`[HBD]`, `arXiv:1710.04574`) and quasipolynomial Canonical Labeling
> (`[Bab19]`, `STOC 2019`; `[SW19]`, `arXiv:1806.07466`).

Companion architectural reference: [`PLAN.md`](PLAN.md).

---

## 0. Execution Protocol & Global Rules

Every contributor or coding agent executing a Work Order (`WO-XX`) **must**
adhere to the following rules before marking any Work Order complete:

1. **Citation Doc-Header Rule:** Every public struct, enum, trait, and
   algorithmic function must carry a doc-comment header with an explicit
   bracketed paper citation, e.g.
   `/// [HBD §2.1.1, Algorithm 1] Deterministic Schreier–Sims.`
2. **Right-Action Algebraic Law (Global Invariant):**
   - Point action: `p.apply(r)` computes $r^p$.
   - Composition: `(p * q).apply(r) == q.apply(p.apply(r))` ($r^{pq} = (r^p)^q$).
   - String action: `s.apply(p)` computes $\mathbf{s}^p$ where
     `s_p[p.apply(r)] = s[r]`, so $\mathbf{x}^p = \mathbf{y} \iff \forall r, \mathbf{x}(r) = \mathbf{y}(r^p)$.
   - Right cosets (`RightCoset = Hσ`, used throughout `lb-core` per `[HBD]`) and
     left cosets (`LeftCoset = σH`, used throughout `lb-canon` per `[Bab19]`)
     are distinct Rust types; never represent a coset as an untyped `(PermGroup, Perm)` tuple.
3. **Determinism & Canonicity Lint Gate:**
   - `#![forbid(unsafe_code)]` in `lb-perm`, `lb-comb`, `lb-core`, `lb-canon`, `lb-graph`.
   - `std::collections::{HashMap, HashSet}` are forbidden in `lb-comb`,
     `lb-core`, and `lb-canon` via `clippy.toml` `disallowed-types`. Use
     `BTreeMap`, `BTreeSet`, or sorted `Vec`s.
4. **Always-On Output Certification:**
   - Every top-level isomorphism / automorphism / canonical-form entry point
     verifies its own output before returning (`debug_assert!` internally on
     every recursive frame, `assert!` at public crate boundaries).
5. **Gate Commands per Work Order:**
   A Work Order is **Done** only when:
   - `cargo fmt --all -- --check` passes;
   - `cargo clippy --workspace --all-targets -- -D warnings` passes;
   - `cargo test --workspace` (plus any Python `pytest` gate listed in the WO)
     passes with zero warnings;
   - Any Implementation Note required by the WO is committed under `docs/notes/`.

---

## 1. Crate Dependency Graph & Execution Waves

### 1.1 Crate DAG (strictly acyclic)

```text
lb-perm
  └──▶ lb-comb
         └──▶ lb-core
                └──▶ lb-canon
                       └──▶ lb-graph
                              └──▶ lb-py  ──▶  python/luks_babai
```

### 1.2 Wave Schedule (parallelizable tracks)

| Wave | Work Orders (can run in parallel within a wave) | Milestone |
|---|---|---|
| **Wave 0** | `WO-00` (Workspace, PyO3/maturin skeleton, lint/CI gates, `docs/spec` templates) | **M0** (`v0.0.1`) |
| **Wave 1** | `WO-01` (`Perm` & Schreier–Sims `Alg. 1`) | **M1a** |
| **Wave 2** | `WO-02` (`HomBsgs`, `BlockTower`, `coset_union`, Canonical Gens) **∥** `WO-04` (`F₁, F₂, F₃` `k`-WL & Coherent Configs) | **M1b / M3a** |
| **Wave 3** | `WO-03` (`lb-graph` & Complete Luks SI) **∥** `WO-05` (`§2.8` Johnson ID, `Design Lemma`, 3-part `Split-or-Johnson`) | **M2 / M3b** |
| **Wave 4** | `WO-06` (Cameron–Maróti, Cartesian `J(m,k)^{□ s}`, Giant Homomorphism) **∥** `WO-09` (Luks Canonical Placement `CP` Engine) | **M4 / M6a** |
| **Wave 5** | `WO-07` (Primitive Giant `§4.2`, Block-Tower Dispatch, Structure Reductions `§5.3`) | **M5a** |
| **Wave 6** | `WO-08` (Imprimitive Giant: `LocalCertificate`, `CompareCertificates`, `Aggregation §6.2`) | **M5b** (`v0.5.0`) |
| **Wave 7** | `WO-10` (Babai 2019 Giant Canonization: Large Window & `(2t)`-ary Asymmetric Test Sets) | **M6b** (`v0.6.0`) |
| **Wave 8** | `WO-11` (Full Python API, `networkx`/`numpy` Interop, `.pyi` Stubs, Trace Viewer, mdBook) | **M7** (`v0.9.0`) |
| **Wave 9** | `WO-12` (Branch-Span Coverage Gate, Fuzzing, `randomized` Feature, Complexity Report, `v1.0.0`) | **M8** (`v1.0.0`) |

---

## 2. Detailed Work Orders (`WO-00` – `WO-12`)

---

### `WO-00` — Workspace Scaffolding, Build Pipeline, and Lint/CI Gates

- **Milestone:** M0 (`v0.0.1`)
- **Depends on:** None
- **Unblocks:** `WO-01`, `WO-04`
- **Target files:**
  - `Cargo.toml`, `rust-toolchain.toml`, `clippy.toml`, `pyproject.toml`, `.gitignore`
  - `crates/{lb-perm,lb-comb,lb-core,lb-canon,lb-graph,lb-py}/{Cargo.toml,src/lib.rs}`
  - `python/luks_babai/{__init__.py,_native.pyi,py.typed}`
  - `.github/workflows/ci.yml`
  - `docs/references.bib`, `docs/notes/0000-template.md`

#### Tasks
1. **`WO-00.1` Cargo Workspace:** Configure workspace edition `2021` (or `2024`
   with pinned `rust-toolchain.toml` stable), shared dependencies (`num-bigint`,
   `num-traits`, `num-integer`, `thiserror`, `tracing`, `serde`, `serde_json`,
   `rayon`, `proptest`, `criterion`), and workspace lints (`unsafe_code = "forbid"`
   on algorithmic crates; `clippy::disallowed_types` configured via `clippy.toml`
   banning `std::collections::HashMap` and `std::collections::HashSet` in
   `lb-comb`, `lb-core`, `lb-canon`). Note: `lb-py` uses standard `#![deny(unsafe_op_in_unsafe_fn)]` as required by `PyO3` macros.
2. **`WO-00.2` Maturin + PyO3 Bridge:** Configure `pyproject.toml` with
   `build-backend = "maturin"`, `module-name = "luks_babai._native"`,
   `features = ["pyo3/extension-module", "pyo3/abi3-py39"]`. Expose
   `__version__` from `lb-py` and re-export in `python/luks_babai/__init__.py`.
3. **`WO-00.3` CI Workflow:** Add `.github/workflows/ci.yml` running `cargo fmt`,
   `cargo clippy`, `cargo test`, `maturin develop`, `ruff check`, `mypy --strict`,
   and `pytest` across Linux, macOS, and Windows.

#### Verification & Definition of Done
- `cargo clippy --workspace --all-targets -- -D warnings` succeeds.
- `cargo test --workspace` succeeds.
- `maturin develop && python3 -c "import luks_babai as lb; assert lb.__version__ == '0.0.1'"` succeeds.

---

### `WO-01` — Permutation Kernel & Deterministic Schreier–Sims

- **Milestone:** M1a
- **Depends on:** `WO-00`
- **Unblocks:** `WO-02`
- **Paper references:**
  - `[HBD §2, p. 3]` (right action on points, strings, tuples)
  - `[HBD §2.1.1, Algorithm 1]` (`SchreierSims` and `Filter`, $O(n^5 + n^3|A|)$)
  - `[HBD §2.1.1, Exercise 2.1(a)]` & `[HBD §B, p. 38, Solution to Ex. 2.1(a)]`
  - `[HBD §2.1.2]` & `[HBD §B, Ex. B.2]` (orbits in $O(|A|n + n)$)
- **Target files:**
  - `crates/lb-perm/src/{lib.rs,point.rs,perm.rs,orbits.rs,bsgs.rs,group.rs}`
  - `docs/notes/0001-right-action-and-schreier-sims.md`

#### Exact API & Algorithmic Specification
1. **`WO-01.1` `Perm` (`perm.rs`):**
   - `pub type Point = u32;`
   - `pub struct Perm { images: Box<[Point]> }` with validation constructor
     `Perm::try_from_images(Vec<Point>) -> Result<Self, PermError>`,
     `Perm::identity(n)`, `Perm::from_cycles(n, &[Vec<Point>])`.
   - Operations:
     - `degree(&self) -> usize`
     - `apply(&self, x: Point) -> Point` ($x^g$)
     - `compose(&self, other: &Perm) -> Perm` where
       `res.apply(x) = other.apply(self.apply(x))` ($x^{gh} = (x^g)^h$); also `Mul`
     - `inverse(&self) -> Perm` (`inv[images[x]] = x`)
     - `conjugate_by(&self, s: &Perm) -> Perm` ($g^s = s^{-1} g s$)
     - `pow(&self, exp: i64) -> Perm` (binary exponentiation)
     - `cycles(&self) -> Vec<Vec<Point>>` (non-trivial cycles, canonically sorted
       by smallest point per cycle)
     - `is_even(&self) -> bool`, `sign(&self) -> i8` (parity of $\sum (|c| - 1)$)
     - `support(&self) -> Vec<Point>`, `is_identity(&self) -> bool`
     - `apply_subset(&self, set: &[Point]) -> Vec<Point>` (sorted output)
     - `apply_tuple(&self, tup: &[Point]) -> Vec<Point>`
2. **`WO-01.2` Orbits & Schreier Trees (`orbits.rs`):**
   - `[HBD §2.1.2, Ex. B.2]` Deterministic BFS orbit decomposition
     `orbits(degree: usize, gens: &[Perm]) -> Vec<Vec<Point>>` (each orbit sorted,
     orbits ordered by smallest element).
   - `SchreierTree`: for root $\beta$, stores `orbit: Vec<Point>`, witness
     `transversal: BTreeMap<Point, Perm>` (or dense `Vec<Option<Perm>>` of length
     `degree`) mapping each $y \in \beta^G$ to $u_y \in G$ with $\beta^{u_y} = y$
     ($u_\beta = e$).
3. **`WO-01.3` Deterministic Schreier–Sims (`bsgs.rs` — `[HBD Alg. 1]`):**
   - Given base $\vec{\beta} = (\beta_0, \dots, \beta_{n-1})$ (default
     $(0, 1, \dots, n-1)$, skipping redundant levels where $|C_i| = 1$ internally
     while remaining semantically identical to `[HBD Alg. 1]`):
   - Maintain right transversals $C_i \subset G_i = G_{(\beta_0, \dots, \beta_{i-1})}$
     indexed by image $\beta_i^h$ ($h \in C_i$, with $e \in C_i$).
   - **`sift(g, &C, &base) -> Option<(usize, Perm)>` (`Filter` in `Alg. 1`):**
     Start $\gamma \gets g$. For $i = 0 \dots L-1$: let $y = \beta_i^\gamma$.
     If $\exists h \in C_i$ with $\beta_i^h = y$, update
     **$\gamma \gets \gamma \cdot h^{-1}$** (right-action sifting! Notice
     $\beta_i^{\gamma h^{-1}} = y^{h^{-1}} = \beta_i$, so $\gamma \in G_{i+1}$).
     Else return `Some((i, \gamma))`. After loop: return `None` if $\gamma = e$
     (meaning $g \in G$), else extend base with smallest moved point of $\gamma$
     and return `Some((new_level, \gamma))`.
   - **`schreier_sims(degree, gens, initial_base) -> Bsgs`:**
     Work queue `B` (deterministic `VecDeque` + deduplication `BTreeSet` so
     duplicate queue insertions don't blow up work): pop $g$, call `sift(g)`; if
     `Some((i, gamma))` with $\gamma \ne e$, insert $\gamma$ into $C_i$ (at key
     $\beta_i^\gamma$) and push $c \cdot \gamma$ for all $c \in C_j$ ($j \le i$)
     and $\gamma \cdot c$ for all $c \in C_j$ ($j \ge i$), matching `[HBD Alg. 1, ll. 203–205]`.
   - Write `docs/notes/0001-right-action-and-schreier-sims.md` documenting the
     right-action `γ ← γ * h⁻¹` equation vs `[HBD Alg. 1, l. 222]`.
4. **`WO-01.4` `PermGroup` (`group.rs`):**
   - `order(&self) -> BigUint` ($\prod_i |C_i|$), `contains(&self, g: &Perm) -> bool`,
     `pointwise_stabilizer(&self, fixed: &[Point]) -> PermGroup` (recomputing
     `Bsgs` with `fixed` as base prefix!), `strong_generators(&self) -> Vec<Perm>`,
     `is_transitive(&self) -> bool`, `transitivity_degree(&self) -> usize`.

#### Verification & Definition of Done
- **Exact group-order golden tests:**
  - `Sym(n)` ($n!$, $1 \le n \le 10$), `Alt(n)` ($n!/2$, $3 \le n \le 10$),
    dihedral $D_{2n}$, cyclic $C_n$, Klein $V_4$.
  - Mathieu groups $M_{11}$ ($|M_{11}| = 7\,920$), $M_{12}$ ($95\,040$),
    $M_{24}$ ($244\,823\,040$) from standard 2-generator presentations.
  - Projective group $\text{PSL}(2, 7)$ ($168$ on 8 points) and wreath product
    $\Sym(4) \wr \Sym(3)$ in both imprimitive ($12$ points, order $24^3 \cdot 6 = 82\,944$)
    and product action ($4^3 = 64$ points, order $82\,944$).
- **Property tests (`proptest`):**
  - Associativity `(a * b) * c == a * (b * c)`, `a * a.inverse() == e`.
  - Orbit-stabilizer theorem $|G| = |x^G| \cdot |G_x|$ on random generator sets.
  - Every random word in generators sifts to `true`; for $G \subsetneq \Sym(n)$
    ($n \le 6$), count of `g ∈ Sym(n)` with `G.contains(&g)` equals `G.order()`.

---

### `WO-02` — Homomorphism Chains, Cosets, Block Towers, and Canonical Generators

- **Milestone:** M1b (`v0.1.0`)
- **Depends on:** `WO-01`
- **Unblocks:** `WO-03`, `WO-06`, `WO-09`
- **Paper references:**
  - `[HBD §2.1.1, Ex. 2.1(b,c)]` & `[HBD §B, pp. 38–39, Solutions to Ex. 2.1(b,c)]`
  - `[HBD §2.1.2, p. 6]` (minimal block systems via orbital graph components)
  - `[HBD §2.2, Thm. 2.4, p. 7]` (coset union generator formula)
  - `[HBD §A.1–A.2, pp. 36–37]` (tower of block systems $\mathscr{B}_1 \prec \dots \prec \mathscr{B}_t$ and potential $\rho$)
  - `[SW19 §9, Lemma 9.1 & Thm. 9.4]` (canonical generating sets)
- **Target files:**
  - `crates/lb-perm/src/{coset.rs,subgroups.rs,hom.rs,blocks.rs,canonical.rs,giant.rs}`
  - `docs/notes/0002-homomorphism-bsgs-and-canonical-generators.md`

#### Exact API & Algorithmic Specification
1. **`WO-02.1` `RightCoset` & `LeftCoset` (`coset.rs`):**
   - `pub struct RightCoset { group: PermGroup, rep: Perm }` ($H\sigma$)
   - `pub struct LeftCoset { rep: Perm, right_group: PermGroup }` ($\sigma H$)
   - Conversion: `LeftCoset(σ, H).to_right_coset() -> RightCoset(σ H σ⁻¹, σ)` and
     `RightCoset(H, σ).to_left_coset() -> LeftCoset(σ, σ⁻¹ H σ)`.
   - `RightCoset::union_same_left_group(h: &PermGroup, reps: &[Perm]) -> Option<RightCoset>`
     implementing `[HBD Thm. 2.4, p. 7]`: for non-empty `reps = [ρ₁, …, ρ_s]`
     where each item represents $H \rho_j$, returns
     `RightCoset { group: ⟨ H.gens ∪ { ρ_j * ρ₁⁻¹ : j ≥ 2 } ⟩, rep: ρ₁ }`.
   - `LeftCoset::union_subcosets(subcosets: &[LeftCoset]) -> Option<LeftCoset>`
     implementing `[Bab19 §4, p. 1239]`: if `subcosets = [c₁ H₁, …, c_s H_s]`,
     returns $c_1 \cdot \langle \bigcup_j H_j \cup \{ c_1^{-1} c_j : j \ge 2 \} \rangle$.
2. **`WO-02.2` Predicate Subgroup Chain & Transversals (`subgroups.rs` — `[HBD Ex. 2.1(b)]`):**
   - `subgroup_by_predicate<F>(g: &PermGroup, in_h: F) -> (PermGroup, Vec<Perm>)`
     where `in_h(&Perm) -> bool` tests membership in $H \le G$ of polynomial index:
     runs modified Algorithm 1 on $G > H > H_1 > \dots > H_{n-1} = \{e\}$, where
     level `-1` stores right coset representatives $C_{-1}$ of $H$ in $G$ tested via
     `in_h(&(gamma * h.inverse()))`! Returns `(H, C_{-1})` (`|C_{-1}| = [G : H]`).
   - `right_transversal(g: &PermGroup, h: &PermGroup) -> Vec<Perm>`: calls
     `subgroup_by_predicate` with `|x| h.contains(x)` (fast when $[G:H]$ is small/moderate).
   - `normal_closure(g: &PermGroup, seed: &[Perm]) -> PermGroup`: closes `seed`
     under conjugation by `g.generators()`, compressing generators via BSGS at each step.
3. **`WO-02.3` `HomBsgs` (`hom.rs` — `[HBD Ex. 2.1(c)]`):**
   - Represents $\phi : G \to \Sym(\Omega')$ specified by generator pairs
     `[(g_1, \phi(g_1)), ..., (g_r, \phi(g_r))]` ($|\Omega| = n, |\Omega'| = n'$).
   - Internally runs Schreier–Sims on pairs $(g, \bar{g}) \in \Sym(\Omega) \times \Sym(\Omega')$
     (encoded as permutations of degree $n + n'$ acting on $[0..n)$ via $g$ and
     $[n..n+n')$ via $\bar{g}$, with base $[n, n+1, \dots, n+n'-1, 0, 1, \dots, n-1]$!).
     Notice that Levels $0..n'$ sift the image $\phi(G)$ while Levels $n'..n+n'$
     sift $\ker(\phi)$ — **zero custom sifting code needed**, directly reusing
     `Bsgs` from `WO-01`!
   - Methods:
     - `image(&self) -> PermGroup` (projection of levels $0..n'$ to $\Omega'$)
     - `kernel(&self) -> PermGroup` (projection of levels $n'..n+n'$ to $\Omega$)
     - `apply(&self, g: &Perm) -> Option<Perm>` (sifts $g$ on $\Omega$-base or
       factors $g$ through strong generators to evaluate $\phi(g)$!)
       *Wait:* to evaluate $\phi(g)$ for arbitrary $g \in G$, record alongside
       a standard $\Omega$-base BSGS of $G$ the $\phi$-image $\bar{\gamma}$ of
       each transversal element $\gamma \in C_i$; sifting $g = h_{L-1} \dots h_0$
       immediately yields $\phi(g) = \bar{h}_{L-1} \dots \bar{h}_0$ in $O(n^2 + n n')$!
     - `lift(&self, target_in_image: &Perm) -> Option<Perm>` (sifts `target`
       through image levels $0..n'$ of the $(n+n')$-degree BSGS, accumulating the
       $\Omega$-part!).
     - `preimage_subgroup(&self, sub_in_image: &PermGroup) -> PermGroup`
       (generated by `kernel().generators()` $\cup$ `{ lift(h) : h in sub.gens }`
       when `sub <= image()`, or intersected with `image()` first via
       `subgroup_by_predicate` when $[ \text{im}\,\phi : \text{im}\,\phi \cap H ]$
       is bounded!).
     - `setwise_stabilizer_via_giant(&self, t_set: &[Point]) -> PermGroup`
       (`[HBD §6.1.1]`, `[Bab19 §10]`): when $\phi(G) \ge \Alt(\Gamma)$ and
       $T \subseteq \Gamma$, constructs explicit generators of
       $\Sym(\Gamma)_T \cap \phi(G)$ (namely $\Alt(T)$, $\Alt(\Gamma \setminus T)$,
       an even double transposition $(a_1 a_2)(b_1 b_2)$ if $|T| \ge 2$ and
       $|\Gamma \setminus T| \ge 2$, plus an odd transposition if $\phi(G) = \Sym(\Gamma)$!)
       in $O(|\Gamma|)$ time and calls `preimage_subgroup` — **avoiding the
       $\binom{m}{k}$ index cost when computing $G_T$ for a giant action**!
       (Cross-checked in tests against `Ex. 2.1(b)` predicate search on small $m, k$!).
4. **`WO-02.4` Minimal Block Systems & `BlockTower` (`blocks.rs` — `[HBD §2.1.2, §A.1–A.2]`):**
   - `BlockSystem`: partition of an active transitive domain into $b$ equal-sized
     blocks `blocks: Vec<Vec<Point>>` (each block sorted, blocks sorted by minimal
     element) + `block_of: Vec<usize>` + induced `action_hom(&PermGroup) -> HomBsgs`.
   - `minimal_block_system(g: &PermGroup) -> BlockSystem` (`[HBD §2.1.2, p. 6]`):
     for transitive `g` on `[0..n)`, fix $a = 0$; for each $b \in 1..n$, build the
     undirected orbital graph with edges $\{\{a, b\}^h : h \in G\}$ via BFS under
     `g.generators()`. If disconnected, the connected component containing $0$ is
     a non-trivial block $B$; project $G$ onto the block system $\{B^h : h \in G\}$
     and iterate until the quotient action is primitive! Return the resulting
     coarsest non-trivial block system (or the discrete $n$-singleton system if $G$
     is already primitive).
   - `all_minimal_coarsenings(g: &PermGroup) -> Vec<BlockSystem>`: enumerates all
     distinct minimal block systems (where $G/\ker$ is primitive) for canonical
     selection.
   - `BlockTower` (`[HBD §A.1–A.2]`): stores `levels: Vec<BlockSystem>` with
     $\mathscr{B}_1$ = singletons and $\mathscr{B}_i \prec \mathscr{B}_{i+1}$ strict
     refinements ($r_i = |\mathscr{B}_i|/|\mathscr{B}_{i+1}| \ge 2$).
     - `rho(&self) -> u32` computing $\sum_{i=1}^{t-1} (2\lfloor \log_2 r_i \rfloor - 1)$.
     - `refine_to_primitive_top(&mut self, g: &PermGroup) -> HomBsgs`
     - `restrict_to_orbit(&self, orbit: &[Point]) -> BlockTower` (intersects each
       level with `orbit`, deduplicating adjacent identical levels as required by
       `[HBD §A.2, l. 2019]`).
     - `insert_intermediate_or_top(&mut self, new_blocks: BlockSystem)` (for
       Cameron $\mathscr{B}'$ and wreath $\Alt_{s_1} \wr \Alt_{s_2}$ reductions,
       `[HBD §A.1, ll. 1979–1984]`).
5. **`WO-02.5` Giant Test & Canonical Generating Sets (`giant.rs`, `canonical.rs`):**
   - `is_giant(g: &PermGroup) -> bool`: for degree $m$, checks $m \le 1$ or
     `g.order() >= factorial(m) / 2` (with fast early check: transitive + contains
     known 2-generators of $\Alt_m$ when testing $\phi(A)|_T = \Alt(T)$,
     `[HBD §6.1.1, l. 1836]`).
   - `alt_generators(points: &[Point]) -> Vec<Perm>`: standard 2-generator set for
     $\Alt(\text{points})$ ($|S| \ge 3$: 3-cycle $(p_0 p_1 p_2)$ and either
     $(p_0 p_1 \dots p_{m-1})$ for odd $m$ or $(p_1 p_2 \dots p_{m-1})$ for even $m$).
   - `canonical_generators(g: &PermGroup) -> Vec<Perm>` (`[SW19 §9, Lemma 9.1]`):
     computes `Bsgs` with fixed natural base $(0, 1, \dots, n-1)$; from bottom
     level $i = n-2$ down to $0$, normalizes each non-trivial transversal element
     $h \in C_i$ (`h != e`) by sifting its tail against the already-canonicalized
     transversals $C_{i+1}, \dots, C_{n-2}$ so $h$ becomes the **lexicographically
     smallest element** (as an image vector `[0^h, 1^h, ..., (n-1)^h]`) in the
     coset $h G_{i+1}$! Output the non-identity normalized transversal elements
     ordered by `(level i, target point y)`.
     *Key theorem (`[SW19 Lemma 9.1]`):* Two generating sets $S_1, S_2$ generate
     the same subgroup $G \le \Sym([n])$ **if and only if**
     `canonical_generators(⟨S₁⟩) == canonical_generators(⟨S₂⟩)`!

#### Verification & Definition of Done
- **Invariance proptest for `canonical_generators`:** For random $G = \langle S \rangle$,
  build a wildly scrambled generating set $S'$ (random Nielsen moves + random
  redundant words), assert `canonical_generators(⟨S⟩) == canonical_generators(⟨S'⟩)`.
- **`HomBsgs` tests:** Verify `|G| == |im φ| * |ker φ|`, `φ(lift(y)) == y`,
  `preimage_subgroup(H).contains(g) ⟺ H.contains(φ(g))`, and
  `setwise_stabilizer_via_giant` matches `subgroup_by_predicate` on $\Sym(7)$ and
  $\Alt(8)$ for $k = 3$.
- **`BlockTower` tests:** On $\Sym(3) \wr \Sym(4) \wr \Sym(2)$ ($24$ points),
  verify tower levels have sizes $24 \to 8 \to 2$ (or $24 \to 12 \to 2$),
  quotients are primitive, and `rho()` strictly decreases on orbit restriction to
  the kernel.

---

### `WO-03` — Graph Layer (`lb-graph`) & Complete Luks String Isomorphism

- **Milestone:** M2 (`v0.2.0`)
- **Depends on:** `WO-02`
- **Unblocks:** `WO-07`, `WO-09`
- **Paper references:**
  - `[HBD §1, p. 2]` (GI → SI reduction on unordered/ordered pairs)
  - `[HBD §2.2, Def. 2.2, Eqs. (1)–(4), Theorem 2.4]` (Luks's algorithm)
  - `[HBD §B, Ex. B.3 (`hidden1b`)]` (Luks's bounded-valence edge-stabilizer reduction)
- **Target files:**
  - `crates/lb-core/src/{lib.rs,str_type.rs,ctx.rs,params.rs,stats.rs,luks.rs}`
  - `crates/lb-graph/src/{lib.rs,graph.rs,io.rs,reduction.rs,bounded_degree.rs}`

#### Exact API & Algorithmic Specification
1. **`WO-03.1` `Str`, `Ctx`, `Params`, `Stats` (`crates/lb-core/src/`):**
   - `pub type Symbol = u32;`
   - `pub struct Str { symbols: Vec<Symbol> }` with `apply(&Perm) -> Str`,
     `agrees_on(&Str, window: &[Point]) -> bool`, `mask_outside(&[Point], sentinel: Symbol) -> Str` (`[HBD §6.1.2]`).
   - `Ctx`: holds `Params`, `Stats` (per-branch counters, max depth, max `rho`,
     recorded branch labels `BTreeSet<&'static str>`), `cancel_flag: Option<Arc<AtomicBool>>`,
     and `max_steps: Option<u64>`.
2. **`WO-03.2` Luks String Isomorphism (`crates/lb-core/src/luks.rs` — `[HBD Thm. 2.4]`):**
   - Implement `luks_windowed_iso(coset: &RightCoset, window: &[Point], tower: &BlockTower, x: &Str, y: &Str, ctx: &mut Ctx) -> Option<RightCoset>`:
     1. Shift right coset $G\sigma$: set $y' = y^{\sigma^{-1}}$, compute
        `res = luks_group_iso(G, window, tower, x, &y', ctx)`, return `res.map(|c| c.mul_right(σ))` (`[HBD Eq. 1]`).
     2. Base cases:
        - `window.is_empty()` $\implies$ `Some(RightCoset::from_group(G))`.
        - `window.len() == 1` (`w = window[0]`): find one $g \in G$ with
          $x(w) = y'(w^g)$ via orbit transversal of $w$ in $G$; if none return
          `None`, else return `RightCoset::new(G.pointwise_stabilizer(&[w]), g)`!
          (Exact $O(n)$ single-point base case, zero brute force needed!)
        - `G.order() <= ctx.params.brute_force_order` $\implies$ enumerate
          elements of $G$ via BSGS cartesian product of transversals.
     3. **Case 1 (`G` intransitive on `window`, `[HBD Thm. 2.4 Case 1]`):**
        Record span `"luks.intransitive"`. Decompose `window` into $G$-orbits
        $\Delta_1, \dots, \Delta_q$ ($q \ge 2$, ordered by `(len, min_point)`).
        Fold with Chain Rule (`[HBD Eq. 3]`): start `acc = RightCoset(G, id)`;
        for each $\Delta_i$, restrict `tower` to $\Delta_i$, compute
        `acc = luks_windowed_iso(&acc, &Δ_i, &sub_tower, x, &y', ctx)?`.
        Return `Some(acc)`.
     4. **Case 2 (`G` transitive on `window`, `|window| >= 2`, `[HBD Thm. 2.4 Case 2]`):**
        Record span `"luks.imprimitive"` (if $|𝓑| < |W|$) or `"luks.small_primitive"`.
        Project $G$ to `window` (using `HomBsgs` restriction if `window.len() < Ω.len()`),
        refine `tower` to primitive top $\mathscr{B}$ ($b = |\mathscr{B}| \ge 2$),
        let $N = \ker(G \to \Sym(\mathscr{B}))$, and obtain right coset
        representatives $\sigma_1, \dots, \sigma_\ell$ of $N$ in $G$ ($\ell = |G/N|$).
        - Compute $H = \Aut_N^W(x)$ once by calling
          `luks_windowed_iso(&RightCoset(N, id), window, &tower, x, x, ctx).unwrap().group`!
          *Important efficiency observation from `[HBD Thm. 2.4, ll. 348–357]`*:
          Every non-empty $\Iso_N^W(x, y'^{\sigma_i^{-1}})$ is a right coset
          $H \tau_i$ of the **same** left group $H = \Aut_N^W(x)$! And once we
          have $H$, for subsequent $\sigma_i$ we only need a single representative
          $\tau_i$ (or the recursive call returns $H \tau_i$ directly), then
          combine all non-empty $\tau_i \sigma_i$ via
          `RightCoset::union_same_left_group(&H, &valid_reps)`!
3. **`WO-03.3` `lb-graph` (`graph.rs`, `io.rs`, `reduction.rs`, `bounded_degree.rs`):**
   - `Graph`: supports `directed: bool`, `num_vertices: usize`,
     `vertex_colors: Vec<u32>`, `edges: Vec<(u32, u32, u32)>` + fast adjacency
     matrix/list lookup.
   - `io.rs`: `from_graph6` / `to_graph6`, `from_digraph6`, `from_dimacs`,
     `from_edge_list`.
   - `reduction.rs`: `graph_to_si(&Graph) -> (PermGroup, Str, PairEncoding)` and
     `lift_perm_to_vertices(&Perm, &PairEncoding) -> Perm`; plus output verifier
     `verify_graph_isomorphism(g1, g2, perm) -> bool`.
   - `bounded_degree.rs`: faithful implementation of `[HBD Ex. B.3 (`hidden1b`)]`
     (edge-bridge gadget $V(\Gamma_1) \sqcup V(\Gamma_2) \sqcup \{p, q\}$ + BFS
     ball tower $\Aut_e(\Gamma_r) \to \Aut_e(\Gamma_{r+1})$ via $\ker \pi_r$ and
     subset string $\mathbf{x}$ on $K = \{S \subseteq V(\Gamma_r) : |S| \le k\}$),
     giving guaranteed polynomial-time GI on bounded-degree graphs even using
     Luks SI alone!

#### Verification & Definition of Done
- All pairs of non-isomorphic and isomorphic graphs on $v \le 7$ vertices (e.g.
  all 11 graphs on 4 vertices, all 34 on 5 vertices, Petersen graph
  $|\Aut| = 120$, cube $Q_3$ $|\Aut| = 48$, Heawood graph $|\Aut| = 336$ via
  `bounded_degree`, Frucht's 12-vertex cubic asymmetric graph $|\Aut| = 1$).
- Directed & vertex/edge-colored graph isomorphism property tests under random
  vertex permutations $\pi \in \Sym(v)$.
- Agreement between `bounded_degree::isomorphism` (`Ex. B.3`) and general
  `luks_windowed_iso` on 100 random connected cubic graphs ($v \le 14$).

---

### `WO-04` — Configurations, Functors $F_1, F_2, F_3$ ($k$-WL), and Coherent Configurations

- **Milestone:** M3a
- **Depends on:** `WO-01` (runs in parallel with `WO-02`)
- **Unblocks:** `WO-05`
- **Paper references:**
  - `[HBD §2.3, Alg. 2, Def. 2.5, Def. 2.6, Ex. 2.7]` ($k$-ary structures, $F_1$, $F_2$, skeletons, colored $\alpha$-partitions)
  - `[HBD §2.4, Def. 2.8–2.14, Ex. 2.11–2.16]` ($k$-ary & classical coherent configurations, intersection numbers, homogeneous/primitive/uniprimitive, Schurian configurations)
  - `[HBD §2.5, Alg. 3]` ($F_3$: $k$-ary Weisfeiler–Leman)
  - `[HBD §B, Ex. B.4, Ex. B.8–B.13]` (canonical lexicographic color ordering & golden coherent-configuration tests)
- **Target files:**
  - `crates/lb-comb/src/{lib.rs,indexer.rs,rel.rs,kconfig.rs,wl.rs,coherent.rs,partition.rs}`
  - `docs/notes/0003-canonical-color-ordering-and-kwl.md`

#### Exact API & Algorithmic Specification
1. **`WO-04.1` Canonical Lexicographic `Indexer` (`indexer.rs` — `[HBD Alg. 2 & Ex. B.9]`):**
   - Given a vector of keys `keys: Vec<K>` (one per tuple $\vec{x} \in \Gamma^k$,
     where `K: Ord + Clone`), collect the sorted deduplicated table
     `palette: Vec<K>` (via sort + dedup — **never** first-seen encounter order!)
     and map each `keys[idx]` to its binary-search index `Color = u32` in `palette`.
   - Store `palette` alongside the new coloring so two structures $\mathfrak{X}$
     and $\mathfrak{Y}$ can compare `palette_x == palette_y` (or compute a joint
     palette if needed, though when $\mathfrak{X} \cong \mathfrak{Y}$ their
     sorted palettes are **identical**, `[HBD Ex. B.9, p. 43]`!).
2. **`WO-04.2` Relational Structures, $F_1$, $F_2$, Skeletons, Pointed Restrictions (`rel.rs`, `kconfig.rs`):**
   - Flat base-$m$ indexing for $\Gamma^k$ ($m = |\Gamma|$, total $m^k$ entries
     with checked overflow guard returning `ResourceLimit`).
   - `f1_to_partition_structure(&RelStructure) -> (KPartition, Vec<BitSet>)`
     (`[HBD Alg. 2]` with lexicographic `Indexer`).
   - `f2_to_configuration(&KPartition) -> (KConfig, Vec<F2Descriptor>)`
     (`[HBD Def. 2.5]`): precompute all $k^k$ self-maps
     $\tau : \{0,\dots,k-1\} \to \{0,\dots,k-1\}$ in lexicographic order; for
     each $\vec{x} \in \Gamma^k$, compute equality restricted-growth string
     $\rho(\vec{x}) \in [0..k)^k$ and $(c(\tau(\vec{x})))_\tau$, and re-index
     lexicographically.
   - `skeleton(&KConfig, l: usize) -> KConfig` (`[HBD Def. 2.6]`:
     $c^{(l)}(x_1,\dots,x_l) = c(x_1,\dots,x_l, x_l, \dots, x_l)$).
   - `point_prefix(&KConfig, prefix: &[ u32 ]) -> KConfig` (`[HBD §2.4, l. 552]`:
     $c_{\vec{x}}(\vec{y}) = c(\vec{x}\vec{y})$).
   - `induce_subset(&KConfig, subset: &[u32]) -> KConfig` (`[HBD §2.3, l. 475]`).
   - Verification helper `is_valid_configuration(&KConfig) -> bool` checking
     Conditions (a) and (b) of `Def. 2.5`.
3. **`WO-04.3` $F_3$: $k$-ary Weisfeiler–Leman & Fast 2-WL (`wl.rs` — `[HBD Alg. 3]`):**
   - General `weisfeiler_leman_k(cfg: &KConfig) -> (KConfig, Vec<Vec<WlSignature>>)`:
     At each round, for each $\vec{x} \in \Gamma^k$, iterate $z \in 0..m$, form
     the $k$-tuple of colors $\vec{r}(z) = (c(\vec{x}^1(z)), \dots, c(\vec{x}^k(z)))$,
     accumulate counts in a local length-$m$ buffer sorted and run-length
     compressed into `Vec<(SmallVec<[Color; 8]>, u32)>` (sparse vector of $\le m$
     entries, matching `[HBD §2.5, l. 648]`), pair with `c(x⃗)`, and run
     lexicographic `Indexer`. Terminate as soon as the number of colors does not
     increase (and color classes stabilize).
   - Dedicated `wl_2(cfg2: &ClassicalConfig) -> ClassicalConfig` for $k = 2$:
     uses contiguous $m \times m$ matrix layout (`c[u * m + v]`) and flat pair
     counting for cache-friendly $O(m^3 \log m)$ per round (used heavily inside
     `Bipartite Split-or-Johnson`!).
4. **`WO-04.4` Classical Coherent Configurations & Colored $\alpha$-Partitions (`coherent.rs`, `partition.rs`):**
   - `ClassicalCoherentConfig` ($k = 2$):
     - `verify_coherence(&self) -> bool` + intersection-number tensor
       `gamma(r1: Color, r2: Color, j: Color) -> u32` (`[HBD Def. 2.8]`).
     - `vertex_color_classes(&self) -> Vec<(Color, Vec<u32>)>` (ordered by color ID).
     - `is_homogeneous(&self) -> bool`, `is_clique(&self) -> bool` (`Def. 2.10`),
       `is_primitive(&self) -> bool`, `is_uniprimitive(&self) -> bool` (`Def. 2.14`).
     - `reddest_disconnected_relation(&self) -> Option<(Color, Vec<Vec<u32>>)>`
       (`[HBD §5.2, l. 1421]`: lowest-ID off-diagonal color $r$ whose graph
       $\mathscr{G}_r$ has $\ge 2$ connected components; asserts all components
       have equal size $\ge 2$ per `Ex. 2.16(b)`).
     - `schurian_from_group(g: &PermGroup) -> ClassicalCoherentConfig`
       (`[HBD Rem. 2.9]`): partitions $\Gamma^2$ into orbitals of $G$, ordered
       canonically (diagonal colors first by orbit order, off-diagonal orbitals by
       `(size, min_pair)` or after `F_2, F_3` stabilization).
   - `ColoredPartition` (`[HBD §2.3, ll. 484–500]`):
     - `vertex_classes: Vec<ColorClassPartition>` where each color class is
       partitioned into `parts: Vec<Vec<u32>>` of **equal size** $s$
       (either $s = 1$ when used as an $\alpha$-coloring with every class size
       $\le \alpha |\Gamma|$, or $2 \le s \le \alpha |\Gamma|$ for an admissible
       colored $\alpha$-partition).
     - `is_valid_alpha_partition(&self, alpha_num: usize, alpha_den: usize) -> bool`.

#### Verification & Definition of Done
- **All 5 Appendix B coherent-configuration golden tests MUST pass:**
  1. `Ex. B.4`: $\mathbb{Z}/3\mathbb{Z}$ with $c(x, y) = (x - y) \bmod 3$ passes
     `verify_coherence()`; induced on $\{0, 1\}$ passes `is_valid_configuration()`
     and fails `verify_coherence()`.
  2. `Ex. B.9`: Random relabeling $\pi \in \Sym(\Gamma)$ of a 3-ary relational
     structure produces identical semantic palettes at $F_1$, $F_2$, and every
     iteration of $F_3$.
  3. `Ex. B.11`: $P_3, P_5, C_6$ fail `verify_coherence()` pre-$F_3$ and pass
     post-$F_3$; $C_4$ passes `verify_coherence()` immediately.
  4. `Ex. B.12`: Petersen, Paley(9), Rook($4,4$), and Shrikhande pass
     `verify_coherence()` directly from their 3-color `{vertex, edge, non-edge}`
     configuration; moreover `wl_2` yields the **identical** intersection numbers
     on non-isomorphic Rook($4,4$) and Shrikhande (`SRG(16, 6, 2, 2)`).
  5. `Ex. B.13`: Fano plane $2$-$(7, 3, 1)$ 4-color point–block configuration on
     14 vertices is coherent and homogeneous (`wl_2` makes 0 splits), whereas
     non-symmetric BIBD $2$-$(6, 3, 2)$ (10 blocks on 6 points) splits points
     from blocks and refines block pairs!

---

### `WO-05` — Johnson Scheme Identification, Design Lemma, and 3-Part Split-or-Johnson

- **Milestone:** M3b (`v0.3.0`)
- **Depends on:** `WO-04`
- **Unblocks:** `WO-06`, `WO-07`
- **Paper references:**
  - `[HBD §2.7, §2.8, pp. 13–14]` & `[HBD §B, Ex. B.15 (`johnson`)]` (explicit $\mathscr{J}(m, k)$ identification)
  - `[HBD §5.1, Prop. 5.1 & Lemma 5.2]` (Design Lemma & Large Clique Lemma)
  - `[HBD §5.2, Theorem 5.3, Ex. 5.4–5.6, Prop. 5.7, Prop. 5.8]` (Split-or-Johnson, Bipartite "Una partita a poker", Coherent Split-or-Johnson with Jan 2017 fix)
- **Target files:**
  - `crates/lb-comb/src/{twins.rs,johnson.rs,design.rs,bipartite.rs,soj.rs}`
  - `docs/notes/0004-johnson-identification-small-m.md`
  - `docs/notes/0005-split-or-johnson-upcc-fix.md`

#### Exact API & Algorithmic Specification
1. **`WO-05.1` Twin Detection (`twins.rs`):**
   - For a `KConfig` on $\Gamma$: `twin_classes_kconfig(&KConfig) -> Vec<Vec<u32>>`
     testing whether transposition $(\gamma_1\,\gamma_2)$ preserves $c$ on all
     $\Gamma^k$ (`[HBD §5.1, l. 1352]`).
   - For a bipartite graph $(V_1, V_2; A)$:
     `bipartite_v1_twins(&BipartiteGraph) -> Vec<Vec<u32>>` grouping $v \in V_1$
     by sorted neighborhood in $V_2$ in $O(|V_1| |V_2|)$ time (`[HBD Ex. 5.4, 5.5]`).
2. **`WO-05.2` Constructive Johnson Scheme Identification (`johnson.rs` — `[HBD §2.7, §2.8, Ex. B.15]`):**
   - `identify_johnson_scheme(cfg: &ClassicalCoherentConfig) -> Option<JohnsonEmbedding>`:
     1. Check `cfg` is a symmetric association scheme ($c(x,y) = c(y,x)$ for all
        $x, y$), homogeneous, with $k + 1$ total colors ($k \ge 2$).
     2. Find unique integer $m \ge 2k + 1$ such that $\binom{m}{k} == |\Gamma|$
        (if none, return `None`).
     3. Match the $k$ off-diagonal colors against the theoretical Johnson
        relations $R_1, \dots, R_k$ ($R_j = \{(S_1, S_2) : |S_1 \setminus S_2| = j\}$):
        - Valency of $R_j$ is $\binom{k}{j}\binom{m-k}{j}$.
        - *Critical edge case (`Ex. B.15`):* When $m \le (k+1)^2 - 2$ (e.g.
          $(m, k) = (6, 2)$ where $|R_1| = 8, |R_2| = 6$, or when two valencies
          coincide), identify $R_1$ and $R_k$ by verifying exact Johnson
          intersection numbers: in $\mathscr{J}(m, k)$, for $(x, y) \in R_1$,
          $\gamma(R_1, R_1, R_1) = (k - 1) + (m - k - 1) = m - 2$, whereas for
          $j \ge 2$, adjacent-$R_1$ step graph induces distance $j$ from $R_1$!
          Specifically, $R_1$ is the unique off-diagonal color whose distance-$j$
          spheres ($1 \le j \le k$) are single color classes matching all
          $\mathscr{J}(m, k)$ valencies and intersection numbers!
     4. Execute `[HBD §2.8, ll. 852–883]`: for each $(x, y) \in R_1$, compute
        $B(x, y) = \{ z \in \Gamma : (x, z) \notin R_k \land (y, z) \in R_k \}$
        and $C(x, y) = \Gamma \setminus \bigcup_{z \in B(x, y)} \{ r \in \Gamma : (z, r) \in R_k \}$.
     5. Collect sorted deduplicated family $\Lambda = \{ C(x, y) : (x, y) \in R_1 \}$
        (canonically ordered as sorted subsets of $\Gamma$), verify $|\Lambda| == m$,
        define $\iota(\omega) = \{ \lambda \in 0..m : \omega \in \Lambda[\lambda] \}$,
        and verify every $|\iota(\omega)| == k$, $\iota$ is a bijection onto
        $\binom{[m]}{k}$, and $| \iota(\omega_1) \setminus \iota(\omega_2) |$
        maps bijectively to `cfg.color(ω₁, ω₂)`!
3. **`WO-05.3` Design Lemma (`design.rs` — `[HBD §5.1, Prop. 5.1]`):**
   - `pub enum DesignOutcome { AlphaColoring { pinned: Vec<u32>, coloring: Vec<Color> }, NonCliqueDominant { pinned: Vec<u32>, vertex_coloring: Vec<Color>, dominant_color: Color, dominant_set: Vec<u32>, induced_2config: ClassicalCoherentConfig } }`
   - `design_lemma(cfg: &KConfig, alpha: Rational) -> DesignOutcome`:
     - Debug-assert $2 \le k \le |\Gamma|/2$, $1/2 \le \alpha < 1$, and max twin
       class of `cfg` has size $\le \alpha |\Gamma|$.
     - Enumerate $\ell = 0, 1, \dots, k - 1$ and tuples $\vec{x} \in \Gamma^\ell$
       in lexicographic order:
       - Compute $\mathfrak{X}_{\vec{x}}^{(1)}$ (coloring $u \mapsto c(x_1,\dots,x_\ell, u,\dots,u)$
         re-indexed canonically via `Indexer`!).
       - Check if an $\alpha$-dominant color class $C$ ($|C| \ge \alpha |\Gamma|$)
         exists. If **no**, return `AlphaColoring { pinned: x⃗, coloring }`!
       - If **yes** and $\ell < k - 1$: form $\mathfrak{X}_{\vec{x}}^{(2)}[C]$
         (coherent by `Ex. 2.11, 2.12, 2.13`!). If `!induced.is_clique()`, return
         `NonCliqueDominant { pinned: x⃗, ... }`!
     - Unreachable fallthrough panics with a clear invariant message (impossible
       by `Prop. 5.1` when twin hypothesis holds).
   - *Important for `SI` & `Canon` alignment:* Because $\vec{x}$ is non-canonical,
     also expose `design_lemma_at(cfg: &KConfig, pinned: &[u32], alpha: Rational)`
     so once $\ell$ and outcome kind are found on $\mathfrak{X}$ at one fixed
     $\vec{x}$, the caller evaluates the **exact same evaluation map** across all
     $\vec{y} \in \Gamma_{\mathbf{y}}^\ell$ (for SI) or across all
     $\vec{x} \in \Gamma^\ell$ (for Canon descent)!
4. **`WO-05.4` Three-Part Split-or-Johnson (`soj.rs` — `[HBD §5.2, Thm. 5.3, Prop. 5.7, Prop. 5.8]`):**
   - Design `SojStep` / `SojResult` as an explicit **deterministic transcript /
     decision tree** of pinned points (`pinned_in_gamma: Vec<u32>`) so that:
     - On input $\mathfrak{X}$, `split_or_johnson_search(cfg, alpha)` finds one
       valid sequence of pinned choices (at most $O(\log^2 |\Gamma|)$ points total,
       since `Prop. 5.7` recurses $O(\log |V_2|)$ times and pins $\ell < d = O(\log |V_1| / \log |V_2|)$
       points per Design-Lemma step plus 1 point in `Prop. 5.8`, total index
       $\prod \le |\Gamma|^{O(\log |\Gamma|)}$!) and records the exact sequence
       of branch tags;
     - Given any candidate tuple of pinned points on $\mathfrak{Y}$ (in SI) or
       enumerating all valid pinned branches (in Canon), `split_or_johnson_replay`
       produces the corresponding `ColoredPartition` or `JohnsonEmbedding` on
       $\Gamma_0 \subseteq \Gamma$ ($|\Gamma_0| \ge \alpha |\Gamma|$) **purely
       canonically w.r.t. the stabilizer of the pinned points**!
   - Implement all three routines verbatim from `[HBD §5.2]`:
     - `split_or_johnson` (`p. 25` imprimitive check + `Thm. 5.3` uniprimitive
       `(aqua, beige, cyan)` bipartite construction);
     - `bipartite_soj` (`Prop. 5.7`: small-$|V_1|$ / small-$|V_2|$ base cases,
       `(twin_size, degree)` partition, complete $d_1$-hypergraph Johnson return,
       $d = \min(d_1, 6\lceil \ln|V_1'|/\ln|V_2| \rceil)$ tuple-count coloring
       `Eq. 5`, `Ex. 5.5` zero-cost twin reduction on $V_2$, Design Lemma with
       $\alpha = 2/3$, combined $V_1' \cup V_2$ 2-WL refinement, recursion);
     - `coherent_soj` (`Prop. 5.8`: imprimitive $C_1$, imprimitive $C_2$ with
       `violet` check & `Ex. 2.18` `green` block-contraction, primitive $C_1$ &
       $C_2$ 1-point `(L_violet(y), L_blue(y))` non-forking reduction).

#### Verification & Definition of Done
- **Golden test `Ex. B.15`:** Verbatim $15 \times 15$ matrix from `[HBD §B, p. 45]`
  returns `Some(JohnsonEmbedding)` with $m = 6, k = 2$ and exact subsets matching
  `[HBD §B, p. 51]`.
- **SRG vs Johnson discrimination:** `identify_johnson_scheme` succeeds on
  $J(m, 2)$ ($5 \le m \le 10$) and $J(7, 3)$ ($35$ vertices), and returns `None`
  on Paley(9), Paley(13), Petersen ($J(5,2)$ complement has same colors! Wait:
  Petersen IS the Kneser graph $K(5, 2)$, whose association scheme **is** the
  exact same 2-class association scheme as $J(5, 2)$ on $\binom{5}{2} = 10$
  points! Whereas Shrikhande `SRG(16,6,2,2)` has $16 \ne \binom{m}{k}$, and
  Chang graphs `SRG(28, 12, 6, 4)` have $28 = \binom{8}{2}$ points with the
  **same SRG parameters** as $J(8, 2)$ ($T(8)$) yet are **NOT** isomorphic to
  $\mathscr{J}(8, 2)$ — `identify_johnson_scheme` MUST return `Some` on $T(8)$
  and `None` on all three Chang graphs!! Include the 3 Chang graphs in
  `tests/data/chang_srg28.g6` as a killer test!).
- **`Split-or-Johnson` tests:**
  - On $T(8) = J(8, 2)$ (28 vertices, uniprimitive): returns `Johnson` on
    $\Gamma_0$ or valid colored $(2/3)$-partition, canonical under relabeling.
  - On Chang graphs (28 vertices, uniprimitive non-Johnson!), Paley(13),
    Paley(17), Rook($4,4$), Shrikhande: returns a valid colored $(2/3)$-partition
    with all output size bounds and canonicity invariants asserted!

---

### `WO-06` — Cameron–Maróti Detection, Cartesian Factoring, and Giant Homomorphisms

- **Milestone:** M4 (`v0.4.0`)
- **Depends on:** `WO-02`, `WO-05`
- **Unblocks:** `WO-07`
- **Paper references:**
  - `[HBD §2.8, pp. 13–14]` (explicit isomorphism $G \xrightarrow{\sim} \Alt(\Lambda)$ for $\Alt_m^{(k)}$)
  - `[HBD §3.1, Theorem 3.1, pp. 16–19]` (Cameron–Maróti dichotomy, product action $(\Alt_m^{(k)})^s$, CFSG-free Pyber/Schurian remark)
- **Target files:**
  - `crates/lb-perm/src/{johnson_group.rs,cartesian.rs}`
  - `crates/lb-comb/src/cameron.rs` (or `crates/lb-core/src/cameron.rs` bridging `lb-perm` and `lb-comb`)
  - `docs/notes/0006-cameron-cartesian-and-schurian-fallback.md`

#### Exact API & Algorithmic Specification
1. **`WO-06.1` Cartesian Power Decomposition (`cartesian.rs`):**
   - Given an undirected regular connected graph $\Upsilon$ on $R$ ($|R| = b$):
     partition incident edge pairs $(x, y), (x, z) \in \Upsilon$ ($y \ne z$) by
      placing them in **different** factors iff $(y, z) \notin \Upsilon$ and
     $|N_\Upsilon(y) \cap N_\Upsilon(z)| == 2$, and **same** factor otherwise
     (transitive closure on edges of $\Upsilon$).
   - Verify whether the edge classes $E_1, \dots, E_s$ ($s \ge 1$) induce a valid
     Cartesian product bijection $R \xrightarrow{\sim} \Gamma_0^s$ ($|\Gamma_0| = m'$,
     $b = (m')^s$, where each coordinate projection $\pi_r : R \to \Gamma_0$ maps
     connected components of $\Upsilon \setminus E_r$ to points of $\Gamma_0$).
2. **`WO-06.2` Explicit $\Alt_m^{(k)}$ Group Identification (`johnson_group.rs` — `[HBD §2.8]`):**
   - Given $M_0 \le \Sym(\Gamma_0)$ ($|\Gamma_0| = m'$):
     - Case $k = 1$: check $M_0 \ge \Alt(\Gamma_0)$ (`is_giant`), returning
       identity bijection $\Gamma_0 \leftrightarrow [m']$.
     - Case $k \ge 2$: build Schurian configuration $\mathfrak{S}(M_0)$ (symmetrizing
       oriented orbitals if needed, though $\Alt_m^{(k)}$ for $m \ge 2k+1$ has
       real/symmetric orbitals!), run `identify_johnson_scheme(&S)` (`WO-05.2`) to
       obtain $\Lambda$ ($|\Lambda| = m$) and $\iota : \Gamma_0 \xrightarrow{\sim} \binom{\Lambda}{k}$.
       For each generator $g$ of $M_0$, compute its induced permutation
       $\bar{g} \in \Sym(\Lambda)$ from action on $\Lambda = \{C(x,y)\}$ (`[HBD §2.8, l. 868]`),
       verify $\iota(\omega^g) == \iota(\omega)^{\bar{g}}$ for all $\omega \in \Gamma_0$,
       build `HomBsgs`, and verify image contains $\Alt(\Lambda)$!
3. **`WO-06.3` Full Primitive Quotient Classifier (`cameron.rs` — `[HBD §3.1, Thm. 3.1]`):**
   - Given primitive $H \le \Sym(R)$ ($|R| = r \ge 2$):
     1. If `is_giant(&H)` ($H = \Alt(R)$ or $\Sym(R)$): return
        `PrimitiveClass::Giant { subgroup_m: H ∩ Alt(R), blocks: singletons(R), gamma_degree: r, hom_to_alt }`
        (`index [H:M] <= 2`).
     2. Compute $|H|$. Check Maróti bound: if $(r > 24 \land |H| < r^{1 + \log_2 r})$
        or $(r \le 24 \land |H| \le r^{2 \log_2 r} \text{ and not } \Alt_m^{(k)} \text{ above giant threshold})$:
        Wait — even cleaner: **always try Step 3 (constructive Cameron detection
        $s \ge 1$) first when $|H| \ge r^{1 + \log_2 r}$ (or for any $r$ if
        `force_cameron_test` is enabled in tests)!**
     3. Constructive Cameron detection ($s = 1$ and $s \ge 2$):
        - Try $s = 1$ via `identify_alt_k_subsets(&H)` (`k >= 2`).
        - Try $s \ge 2$: iterate over candidate orbitals $\Upsilon$ of $H$ (ordered
          by degree), run `cartesian_power_decomposition(&ϒ)`; if $R \cong \Gamma_0^s$
          ($s \ge 2$), compute the normal kernel $K_{\text{coord}} \triangleleft H$
          fixing all $s$ edge-factor classes (`[H : K_coord] <= s!`), project
          $K_{\text{coord}}$ onto factor $0$ ($\mathscr{B}' = \pi_0$-fibers, a
          block system of $m' = |\Gamma_0|$ blocks!), identify its image as
          $\Alt_m^{(k)}$ or $\Sym_m^{(k)}$ ($k \ge 1$), and take $M$ as the
          preimage of $\Alt(\Lambda)$ (`[H : M] <= 2 · s! <= r`)!
     4. If neither small nor Cameron (only reachable if $r \le 24$ with $M_{11}, M_{12}, M_{23}, M_{24}$
        when threshold is lowered, or hypothetically without CFSG):
        - If $H$ is 2-transitive (`transitivity_degree >= 2`): return
          `PrimitiveClass::Small` (`|H| <= r^{O(log^2 r)}` by Pyber `[Pyb93]`).
        - Else return `PrimitiveClass::SchurianUniprimitive(schurian_from_group(&H))`
          (`[HBD §3.1, ll. 1087–1091]`).

#### Verification & Definition of Done
- Unit tests on:
  - $\Alt_m$ and $\Sym_m$ ($k = 1, s = 1$);
  - $\Alt_m^{(2)}$ and $\Sym_m^{(2)}$ ($m = 5, 6, 7, 8, 9$ — note $m = 6, k = 2$
    tests $m \le (k+1)^2 - 2$!), and $\Alt_7^{(3)}$ ($35$ points);
  - Wreath product actions $\Sym_5 \wr \Sym_2$ on $5^2 = 25$ points ($k = 1, s = 2$),
    $\Sym_5 \wr \Sym_3$ on $5^3 = 125$ points ($k = 1, s = 3$), and
    $\Sym_6^{(2)} \wr \Sym_2$ on $15^2 = 225$ points ($k = 2, s = 2$)!
  - Small primitive non-Cameron groups: $\text{PSL}(2, 7)$ (deg 8), $\text{AGL}(1, 7)$
    (deg 7), $M_{11}$ (deg 11), $M_{12}$ (deg 12), $M_{24}$ (deg 24).
- Every returned `(M, B', φ)` is verified: $M \le H$, $[H : M] \le r$, $\phi$ is a
  group homomorphism on all generators of $M$, and $\phi(M) == \Alt(\Lambda)$.

---

### `WO-07` — Primitive Giant Action (`§4.2`), Structure Reductions (`§5.3`), and Main Dispatcher

- **Milestone:** M5a
- **Depends on:** `WO-03`, `WO-05`, `WO-06`
- **Unblocks:** `WO-08`
- **Paper references:**
  - `[HBD §3, Flowchart p. 15 & §3.1]`
  - `[HBD §4.2, pp. 21–23]` ($G \cong \Alt_m^{(k)}$: $k = 1$ trivial case; $k \ge 2$ large twin class $> m/2$ alignment & pullback)
  - `[HBD §5, p. 23 & §5.3.1–5.3.3, pp. 29–31]` ($k$-ary relational descent, alignment & lifting for $\alpha$-colorings, colored $\alpha$-partitions, and Johnson schemes)
  - `[HBD §A.1–A.2, pp. 36–37]` (updating `BlockTower` and asserting decrease of $(n, \rho)$)
- **Target files:**
  - `crates/lb-core/src/{dispatch.rs,align.rs,giant_primitive.rs,reduction.rs}`

#### Exact API & Algorithmic Specification
1. **`WO-07.1` Alignment & Lifting Utilities (`align.rs` — `[HBD §4.2, §5.3]`):**
   - Given surjective `φ : G → Alt(Γ)` (`HomBsgs`):
     - `align_subsets_in_alt(m, c_x: &[u32], c_y: &[u32]) -> Option<Perm>`:
       when $|C_x| == |C_y|$ and $m \ge 3$ (so either $|C_x| \ge 2$ or
       $|\Gamma \setminus C_x| \ge 2$), constructs $\sigma \in \Alt(\Gamma)$ with
       $C_y^\sigma = C_x$ (adjusting parity by swapping two elements inside $C_x$
       or inside $\Gamma \setminus C_x$!). Also handles $m \le 2$ edge cases.
     - `align_colorings_in_alt(m, col_x: &[Color], col_y: &[Color], fixed: &[u32]) -> Option<(Perm, Vec<Perm>)>`:
       checks per-color multiplicities match (and fixed points match); builds a
       bijection $\tau_0 \in \Sym(\Gamma)_{(\text{fixed})}$ mapping `col_y` to
       `col_x`. If $\tau_0$ is odd, looks for ANY color class with $\ge 2$
       unfixed elements to flip parity so $\tau \in \Alt(\Gamma)_{(\text{fixed})}$;
       if every unfixed color class has size $\le 1$ and $\tau_0$ is odd, returns
       `None` (`[HBD §4.2, ll. 1232–1235]`)! Also returns generators of
       $\Aut_{\Alt(\Gamma)_{(\text{fixed})}}(\text{col}_x)$!
     - `align_colored_partitions_in_alt(...)` (`[HBD §5.3.2]`): checks color
       signatures `(class_size, block_size, num_blocks)` match, builds $\tau \in \Alt(\Gamma)$
       aligning blocks (checking parity when all blocks and classes are rigid),
       and builds generators of the partition stabilizer inside $\Alt(\Gamma)$.
     - `align_johnson_schemes_in_alt(...)` (`[HBD §5.3.3]`): checks
       $(|\Gamma_0|, m', k')$ match, aligns $\Gamma_0$, transfers base bijection
       $\Lambda_y \to \Lambda_x$ to $\Gamma_0$, checks/adjusts parity in
       $\Alt(\Gamma)$ (possible whenever $|\Gamma \setminus \Gamma_0| \ge 2$, or
       by odd permutation on $\Lambda$ when $\binom{m'-2}{k'-1}$ is even; if
       $\Gamma_0 = \Gamma$ and transposition on $\Lambda$ induces an odd
       permutation on $\binom{\Lambda}{k'}$, tests whether an even alignment in
       $\Alt(\Lambda)$ is needed or lifts the subgroup of $\Alt(\Lambda)$ whose
       $k'$-subset action is even — i.e., all of $\Alt(\Lambda)$ for $m' \ge 3$!).
2. **`WO-07.2` Primitive Giant Solver (`giant_primitive.rs` — `[HBD §4.2, §5]`):**
   - When $N = \ker(G \to \Alt(\Gamma)) = \{e\}$, so $G \cong \Alt_m^{(k)}$ on
     $\Omega \leftrightarrow \binom{\Gamma}{k}$ ($m = |\Gamma|$):
     - **`k == 1` (`[HBD §4.2, ll. 1226–1235]`):** Span `"giant.prim_k1"`.
       Directly call `align_colorings_in_alt(m, &x.symbols, &y.symbols, &[])` and
       lift via $\phi^{-1}$! $O(n \log n)$ time!
     - **`k >= 2` Twin Check (`[HBD §4.2, ll. 1239–1310]`):** Compute twin classes
       of $\mathbf{x}$ and $\mathbf{y}$ on $\Gamma$ (for each pair
       $\gamma_1 < \gamma_2 \in \Gamma$, lift $(\gamma_1\,\gamma_2)$ — paired with
       an auxiliary transposition or tested directly on $k$-subsets via $\iota$! Note:
       testing whether swapping $\gamma_1 \leftrightarrow \gamma_2$ in $\iota(\omega)$
       preserves $\mathbf{x}(\omega)$ for all $\omega \in \Omega$ directly checks
       $(\gamma_1\,\gamma_2)$ in $O(n)$ without needing $(\gamma_1\,\gamma_2) \in \Alt(\Gamma)$!).
       If a twin class $|C_x| > m/2$ exists:
       - Span `"giant.prim_twins_pullback"`. Check $|C_y| == |C_x|$, align
         $C_x = C_y$ via $\sigma \in \Alt(\Gamma)$, check $\mathbf{x}|_{\Omega_0} == \mathbf{y}'|_{\Omega_0}$,
         form $H' = \phi^{-1}(\Alt(C) \times \Alt(\Gamma \setminus C))$ and optional
         index-2 coset $h_5 = (\gamma_1 \gamma_2)(\gamma_3 \gamma_4)$ (when
         $|\Gamma \setminus C| \ge 2$), and recurse on $\Omega \setminus \Omega_0$
         (every orbit $|\Omega_j| < n/2$!). Note $\phi^{-1}(\Alt(C)) \le \Aut_G(\mathbf{x})$
         is unioned directly into the automorphism generators!
     - **`k >= 2` Relational Descent (`[HBD §5, ll. 1333–1347]`):**
       Span `"giant.prim_rel_descent"`. Build $k$-ary structures $\mathfrak{X}, \mathfrak{Y}$
       on $\Gamma$ from $\mathbf{x}, \mathbf{y}$, apply $F_1, F_2, F_3$, check
       semantic palettes match, run `design_lemma` ($\alpha = 1/2$) on $\mathfrak{X}$
       to fix one $\vec{x} \in \Gamma^\ell$, loop over all $\vec{y} \in \Gamma^\ell$
       (shifting $\mathbf{y}$ by $\sigma \in \Alt(\Gamma)$ sending $\vec{y} \mapsto \vec{x}$),
       and reduce via `WO-07.3`!
3. **`WO-07.3` General Reduction from Canonical Structure on $\Gamma$ (`reduction.rs` — `[HBD §5.3, §A.1]`):**
   - Works uniformly for **both** primitive (`§5`) and imprimitive (`§6`) giant
     homomorphisms $\phi : G \to \Alt(\Gamma)$!
   - **Subcase A — $\alpha$-coloring (no dominant color, `§5.3.1`):**
     Align colorings on $\Gamma$, lift alignment $\tau$ and stabilizer
     $H_\Gamma = \Aut_{\Alt(\Gamma)_{(\vec{x})}}(c_{\mathfrak{X}})$ via
     `phi.preimage_subgroup(&H_Gamma)`. Because every color class on $\Gamma$ has
     size $\le \alpha m$, `H_Gamma` is intransitive on $\Gamma$ with all orbits
     $\le \alpha m$ (or pushes a partition splitting $\mathscr{B}$ into orbits of
     total block-fraction $\le \alpha$, so on $\Omega$ every orbit has size
     $\le \alpha n$!). Recurse!
   - **Subcase B — Colored $\alpha$-partition with dominant class $C$ partitioned
     into $\ell \ge 2$ blocks of size $s \ge 2$ (`§5.3.2`, `§A.1`):**
     Align colored partitions; lift stabilizer $H \le G$. Update `BlockTower`:
     on the preimage of $C$, push the $\ell$-block coarsening onto `tower`
     (reducing giant degree from $m$ to $\ell = |C|/s \le m/2$ and strictly
     decreasing $\rho$!), and apply Chain Rule across the preimage of $C$ and
     $\Gamma \setminus C$!
   - **Subcase C — Johnson scheme $\mathscr{J}(m', k')$ on $\Gamma_0 \subseteq \Gamma$,
     $|\Gamma_0| \ge \alpha m$ (`§5.3.3`):**
     Align $\Gamma_0$ and reconstructed base sets $\Lambda_x, \Lambda_y$
     ($|\Lambda| = m' \le \sqrt{2m}$); lift stabilizer $H \le G$ whose action on
     $\Gamma_0$ factors through $\Alt(\Lambda)$ ($m' \ll \sqrt{m}$, strictly
     decreasing $\rho$!), and recurse via Chain Rule on preimage of $\Gamma_0$ and
     $\Gamma \setminus \Gamma_0$.
4. **`WO-07.4` Main Top-Level Dispatcher (`dispatch.rs`):**
   - Connects Luks (`WO-03`), Cameron (`WO-06`), Primitive Giant (`WO-07.2`), and
     a hook for Imprimitive Giant (`WO-08`, initially falling back to Luks coset
     enumeration until `WO-08` lands so `WO-07` is 100% testable end-to-end!).

#### Verification & Definition of Done
- End-to-end SI tests on `G = Alt_m^{(k)}` ($m = 7..12, k = 1, 2, 3$) with lowered
  `giant_threshold` forcing:
  1. `giant.prim_k1` (both even and odd unique bijections — verifying odd
     bijection under $\Alt_n$ correctly returns `None`!);
  2. `giant.prim_twins_pullback` (strings constant on large $k$-subset intersections);
  3. `giant.prim_rel_descent` → `design.no_dominant`;
  4. `giant.prim_rel_descent` → `soj` → `ColoredPartition` reduction;
  5. `giant.prim_rel_descent` → `soj` → `Johnson` reduction (e.g., encoding a
     nested Johnson graph on $\Gamma$!).
- All results cross-checked against brute-force / Luks SI on the exact same inputs!

---

### `WO-08` — Imprimitive Giant Case: Local Certificates, Comparison, and Aggregation (`§6`)

- **Milestone:** M5b (`v0.5.0` — Complete Babai–Helfgott SI Algorithm!)
- **Depends on:** `WO-07`
- **Unblocks:** `WO-10`, `WO-11`
- **Paper references:**
  - `[HBD §4.1, Lemma 4.1, Def. 4.2, Lemma 4.3, Prop. 4.4(a,b)]` (Affected points, Unaffected Stabilizers Lemma, Affected Orbit Lemma)
  - `[HBD §6.1.1, Eq. (8)]` (`LocalCertificate`)
  - `[HBD §6.1.2, Eqs. (9)–(11)]` (`CompareCertificates` and $I(\mathbf{x}, \mathbf{x}', (T), (T'))$)
  - `[HBD §6.2, Cases 1, 2a, 2b, 3]` (Aggregation of certificates)
- **Target files:**
  - `crates/lb-core/src/{affected.rs,certificates.rs,aggregate.rs}`
  - `docs/notes/0007-local-certificates-and-pairwise-equivalence.md`

#### Exact API & Algorithmic Specification
1. **`WO-08.1` Affected Elements & Orbit Verification (`affected.rs` — `[HBD §4.1, Prop. 4.4]`):**
   - Given group $A \le \Sym(\Omega)$ and epimorphism $\psi_T : A \to \Sym(T)$
     with $\psi_T(A) \ge \Alt(T)$ ($|T| = k \ge 5$):
     - `is_full_on_t(a_hom: &HomBsgs, t_len: usize) -> bool`: tests whether the
       2 standard generators of $\Alt(T)$ belong to `a_hom.image()` (`[HBD §6.1.1, l. 1836]`).
     - `affected_points(a: &PermGroup, psi_t: &HomBsgs) -> Vec<Point>`:
       *Optimization preserving exact determinism:* Being affected is constant on
       each $A$-orbit (`[HBD Prop. 4.4 proof, l. 1185]`)! So test **one**
       representative $\omega$ per $A$-orbit $\Delta$: compute $A_\omega$, evaluate
       $\psi_T(A_\omega)$, and check if it contains $\Alt(T)$. If not, insert all
       of $\Delta$ into `aff`! (Reduces Schreier–Sims calls from $|\Omega|$ to
       `#orbits(A)`!).
     - Debug assertions verifying `Prop. 4.4`:
       - When $k \ge \max(8, 2 + \lceil \log_2 n_0 \rceil)$ (enabled when
         `params.enforce_usl_bound`), assert `aff` is non-empty on any transitive
         non-trivial domain and $\psi_T(A_{(\Omega \setminus W)}) \ge \Alt(T)$;
       - Assert every orbit of $\ker(\psi_T)$ inside `aff` has length
         $\le |\Delta| / k$ (`Prop. 4.4(b)`).
2. **`WO-08.2` `LocalCertificate` (`certificates.rs` — `[HBD §6.1.1]`):**
   - `pub struct CertStep { pub window: Vec<Point>, pub group: PermGroup, pub hom_t: HomBsgs }`
   - `pub enum LocalCert { Full { window: Vec<Point>, witness_k: PermGroup, steps: Vec<CertStep> }, NotFull { window: Vec<Point>, image_m: PermGroup, aut_w: PermGroup, steps: Vec<CertStep> } }`
     *(Storing `steps` — the strictly increasing window chain $\emptyset = W_0 \subset W_1 \subset \dots \subset W_r = W(T)$ and groups $H_i = \Aut_{G_T}^{W_i}(\mathbf{x})$ — costs almost nothing because $r \le \log_2 n$ or $|\text{orbits}|$, and is reused directly by `CompareCertificates` AND by Babai 2019 `WO-10` `§15–16`!!)*
   - Algorithm:
     1. Compute $G_T = \phi^{-1}(\Sym(\Gamma)_T)$ via `phi.setwise_stabilizer_via_giant(T)` (`WO-02.3`).
     2. Build $\psi_T : G_T \to \Sym(T)$ (`t_len = |T|`). Set $W = \emptyset$, $A = G_T$.
     3. Loop:
        - Record `(W, A, ψ_T)` in `steps`.
        - If `!is_full_on_t(&ψ_T, k)`: return `NotFull { window: W, image_m: ψ_T.image(), aut_w: A, steps }`.
        - Compute `aff = affected_points(&A, &ψ_T)`.
        - Let `w_new` = sorted union `W ∪ aff`.
        - If `w_new.len() == W.len()`: compute $K(T) = A_{(\Omega \setminus W)}$,
          debug-assert $\psi_T(K(T)) \ge \Alt(T)$ (when $k$ satisfies USL bound)
          and $K(T) \le \Aut_G(\mathbf{x})$, return `Full { window: W, witness_k: K(T), steps }`!
        - Recompute $A_{\text{new}} = \Aut_A^{W_{\text{new}}}(\mathbf{x})$ via `[HBD Eq. (8)]` / `[Bab19 §17 Recompute H(W)]`:
          let $N_A = \psi_T.\text{kernel}()$; iterate over all $\bar{\sigma} \in \psi_T.\text{image}()$
          ($k!/2$ or $k!$ elements), lift $\sigma = \psi_T.\text{lift}(\bar{\sigma})$,
          compute $\Iso_{N_A \sigma}^{W_{\text{new}} \setminus W}(\mathbf{x}, \mathbf{x})$
          via recursive `windowed_isomorphism` (each $N_A$-orbit in $W_{\text{new}}$
          has size $\le |W_{\text{new}}|/k \le n/k$!), and union the resulting cosets!
          Set $W \gets W_{\text{new}}$, $A \gets A_{\text{new}}$, rebuild $\psi_T$.
3. **`WO-08.3` `CompareCertificates` (`certificates.rs` — `[HBD §6.1.2, Eqs. (9)–(11)]`):**
   - Given `(x, T, cert_x)` and `(x', T', cert_x')` (both `NotFull`):
     - Quick invariant rejection: if `cert_x.steps.len() != cert_x'.steps.len()`,
       or at any step `|W_i| != |W'_i|`, or `|M(T)| != |M(T')|`, return `Empty`!
     - Pick one $\tau_0 \in G$ mapping set $T \mapsto T'$ (via `phi.lift` of an
       even permutation on $\Gamma$ sending $T \mapsto T'$). Start with right
       coset $A_0 \tau_0 = G_T \tau_0$.
     - For step $i = 1 \dots r$ (`W_i = steps_x[i].window`, `W'_i = steps_x'[i].window`):
       Let $N_{i-1} = \ker(\psi_T|_{A_{i-1}})$. Enumerate the $k!/2$ (or $k!$)
       cosets $N_{i-1} \sigma$ inside $A_{i-1} \tau_{i-1}$; skip any coset where
       $W_i^\sigma \ne W'_i$ (`[HBD §6.1.2, l. 1867]`)! For remaining cosets, run
       recursive `windowed_isomorphism` on $W_i$ between $\mathbf{x}^{W_i}$ and
       $(\mathbf{x}')^{W'_i}$ (`glaucous` sentinel outside $W_i, W'_i$), and union
       into $A_i \tau_i$ (if empty, return `Empty`!).
     - At the end, we have $H_{T, T'} = \Iso_{G_T \tau_0}(\mathbf{x}^W, (\mathbf{x}')^{W'}) = A_r \tau_r$ (`Eq. 9`)!
       Wait — look how efficient that is: **computing `Eq. (9)` ONCE for the
       unordered pair of $k$-subsets $(T, T')$ immediately answers Eq. (11)
       $I(\mathbf{x}, \mathbf{x}', (T)_\pi, (T')_{\pi'}) \ne \emptyset$ for ALL
       $(k!)^2$ orderings of $T$ and $T'$ simultaneously!!**
       Why? Because $\tau \in A_r \tau_r$ maps ordered tuple $(T)_\pi$ to
       $(T')_{\pi'}$ iff the permutation induced by $\phi(\tau)$ from $T$ to $T'$
       equals the bijection $(T)_\pi \mapsto (T')_{\pi'}$, which is a single
       membership check in the tiny subgroup $\phi(A_r)|_T \cdot \bar{\tau}_r \subseteq \text{Bij}(T, T')$
       of degree $k$!
       Document this huge polynomial speedup (avoiding a $(k!)^2$ factor while
       computing the exact set Eq. 11!) in `docs/notes/0007-local-certificates-and-pairwise-equivalence.md`!
4. **`WO-08.4` Aggregation of Certificates (`aggregate.rs` — `[HBD §6.2]`):**
   - Enumerate all $T \in \binom{\Gamma}{k}$ (parallelizable via `rayon` using
     read-only sub-contexts, merged deterministically by lexicographic $T$ index).
   - Form $F_{\mathbf{x}} = \langle K(T) : T \text{ full for } \mathbf{x} \rangle$,
     $F_{\mathbf{y}} = \langle K(T) : T \text{ full for } \mathbf{y} \rangle$,
     and supports $S_{\mathbf{x}}, S_{\mathbf{y}} \subseteq \Gamma$.
   - If $|S_{\mathbf{x}}| \ne |S_{\mathbf{y}}|$ or orbit-length multisets of
     $\phi(F_{\mathbf{x}})$ and $\phi(F_{\mathbf{y}})$ differ, return `None`.
   - Implement all 4 branches of `[HBD §6.2]`:
     - **Case 1 (`|S| >= m/2`, max orbit `<= m/2`):** Span `"agg.case1"`. Color
       $\gamma \in \Gamma$ by orbit size of $\gamma^{\phi(F)}$; pass to `WO-07.3`!
     - **Case 2a (`|S| >= m/2`, orbit `Φ` of size `> m/2`, `Alt(Φ) <= φ(F)|_Φ`):**
       Span `"agg.case2a"`. Align $\Phi_{\mathbf{x}}, \Phi_{\mathbf{y}}$ via
       $\sigma \in \Alt(\Gamma)$; form $H = \phi^{-1}(\Alt(\Gamma)_\Phi)$,
       $K = \phi^{-1}(\Alt(\Gamma)_{(\Phi)})$, and $H_0 = \phi^{-1}(\Alt(\Phi) \times \Alt(\Gamma \setminus \Phi))$
       (index 1 or 2 in $H$). Lift 2 generators $\sigma_1, \sigma_2 \in H_0$ of
       $\Alt(\Phi)$ (even better: we ALREADY HAVE $\Alt(\Phi) \le \phi(F_{\mathbf{x}})|_\Phi$
       inside $F_{\mathbf{x}} \le \Aut_G(\mathbf{x})$! Still, follow `[HBD §6.2 Case 2a, ll. 1923–1927]`
       computing $\Aut_{K\sigma_i}(\mathbf{x})$ for $i = 1, 2$ and $\Iso_K(\mathbf{x}, \mathbf{y})$
       — plus the parity coset $h_5$ if $|\Gamma \setminus \Phi| \ge 2$ — on
       orbits $\le n/2$, verifying $F_{\mathbf{x}} \cap H \le \Aut_H(\mathbf{x})$!).
     - **Case 2b (`|S| >= m/2`, orbit `Φ` of size `> m/2`, `Alt(Φ) ≰ φ(F)|_Φ`):**
       Span `"agg.case2b"`. Align $\Phi$, compute transitivity degree $d \ge 1$ of
       $\phi(F_{\mathbf{x}})|_\Phi$ (`d == transitivity_degree` of $\phi(F_{\mathbf{y}})|_\Phi$,
       else `None`), fix $(x_1, \dots, x_{d-1}) \in \Phi_{\mathbf{x}}$, loop over
       all $(y_1, \dots, y_{d-1}) \in \Phi_{\mathbf{y}}$ of distinct elements,
       build Schurian coherent configs of the pointwise stabilizers on
       $\Phi \setminus \{\dots\}$, run `Split-or-Johnson`, and reduce via `WO-07.3`!
     - **Case 3 (`|S| < m/2`):** Span `"agg.case3"`. Align $S_{\mathbf{x}}, S_{\mathbf{y}}$
       and restrict $\phi$ to $\Gamma' = \Gamma \setminus S$ ($|\Gamma'| > m/2 \ge 2k$).
       Partition all ordered $k$-tuples of distinct elements in
       $(\{\mathbf{x}\} \times (\Gamma')^{(k)}) \sqcup (\{\mathbf{y}\} \times (\Gamma')^{(k)})$
       into equivalence classes under $I(\cdot) \ne \emptyset$ using the unordered
       $T$-set cache from `WO-08.3`! Check every equivalence class has equal count
       on $\mathbf{x}$ and $\mathbf{y}$ (else `None`). Assign class IDs `1..=r`
       (and `0` = `gray` for tuples with repeated entries), apply $F_2$, $F_3$
       ($k$-ary WL), debug-assert max twin class $< k \le |\Gamma'|/2$, run
       `Design Lemma` ($\alpha = 1/2$) + `Split-or-Johnson` ($\alpha = 2/3$),
       and reduce via `WO-07.3`!

#### Verification & Definition of Done
- **Targeted branch tests (with lowered `test_set_size = 3` or `4` and
  `enforce_usl_bound = false` on synthetic imprimitive actions $G = N \rtimes \Alt_m$
  on $m$ blocks of size $b$, e.g. $G = \Sym(2) \wr \Alt(8)$ on 16 points and
  $G = C_3 \wr \Alt(9)$ on 27 points, PLUS real-parameter tests with $k = 9$ on
  small block actions where $m \ge 19$):**
  1. Synthetic string invariant under all of $\Alt(\Gamma)$ $\implies$ hits `cert.full` + `agg.case2a`.
  2. Synthetic string invariant under $\Alt(\Gamma_1) \times \Alt(\Gamma_2)$ ($|\Gamma_1| = |\Gamma_2| = m/2$) $\implies$ hits `agg.case1`.
  3. Synthetic string invariant under $\text{PGL}(2, 7)$ / $\text{PSL}(2, 8)$ / $M_{11}$ lifted to blocks $\implies$ hits `agg.case2b`!
  4. Synthetic asymmetric/low-symmetry block strings $\implies$ hits `cert.not_full` + `agg.case3`!
- **Full graph suite:** Cross-check `lb-graph` (`is_isomorphic`, `find_isomorphism`,
  `automorphism_group`) against exact oracle results on SRGs (Petersen, Paley(9),
  Paley(13), Rook(4,4) vs Shrikhande, Chang graphs vs $T(8)$), CFI pairs over
  $K_4$, Johnson/Kneser graphs, and 500 random graphs/digraphs/colored graphs!

---

### `WO-09` — Canonical Placement Cosets & Luks Canonization (`[Bab19 §5]`, `[BL83]`, `[SW19 §9]`)

- **Milestone:** M6a
- **Depends on:** `WO-02`, `WO-03` (can run in parallel with `WO-06`–`WO-08`)
- **Unblocks:** `WO-10`
- **Paper references:**
  - `[Bab19 §§4–5, Def. 5.1, Prop. 5.3, Obs. 5.4, Prop. 5.6, Prop. 5.7]`
  - `[SW19 §9, Lemma 9.1 & Thm. 9.4]`
  - `[BL83]`
- **Target files:**
  - `crates/lb-canon/src/{lib.rs,cp.rs,luks_canon.rs}`
  - `docs/notes/0008-canonical-placement-cosets-left-vs-right.md`

#### Exact API & Algorithmic Specification
1. **`WO-09.1` Canonical Placement Primitives (`cp.rs` — `[Bab19 §§4–5]`):**
   - `placed_window_string(coset: &LeftCoset, window: &[Point], x: &Str) -> Vec<Symbol>`:
     For $C = \sigma H$, evaluates $\mathbf{x}^\sigma$ at the sorted points of
     `window` (in debug builds, asserts all generators of $H$ preserve `window`
     setwise and fix $\mathbf{x}^\sigma$ on `window`, verifying `[Bab19 Prop. 5.3]`!).
   - **`cp_chain_rule` (`[Bab19 §5.2, Eq. 12 & Rem. 5.5]`):**
     Given ordered list of subwindows `(W_1, ..., W_q)` (or dynamic next-window
     closure where $W_i$ is invariant under $H_{i-1} = C_{i-1}^{-1} C_{i-1}$),
     sets `c = initial_coset`, loops `c = cp_fn(&c, &W_i, x)`, returns `c`.
   - **Canonical window ordering (`[Bab19 §5.3]`):**
     `order_windows_canonically(windows: &mut [Vec<Point>])`: sort each $W_i$
     ascending; sort `windows` by `(Reverse(W_i.len()), &W_i)` (descending
     magnitude, ties broken lexicographically on $\Omega$).
   - **`cp_left_descent` (`[Bab19 §5.4, Eq. 14]`):**
     Given $C = \sigma_0 H$ and subgroup $K \le H$ with left coset decomposition
     $H = \bigsqcup_{r \in R} r K$ (so $C = \bigsqcup_{r \in R} (\sigma_0 r) K$):
     for each $r \in R$, evaluate $D_r = \text{CP}^W_{(\sigma_0 r) K}(\mathbf{x})$
     and $y(r) = \text{placed\_window\_string}(&D_r, W, \mathbf{x})$. Find
     $y_{\min} = \min_{r \in R} y(r)$, collect $\mathcal{D} = \{ D_r : y(r) == y_{\min} \}$,
     and return `LeftCoset::union_subcosets(&D).unwrap()`.
   - **`cp_right_descent` (`[Bab19 Obs. 5.4 & §16, p. 1246]`):**
     Given group $G$ ($W$ is $G$-invariant) and subgroup $M \le G$ with right
     coset decomposition $G = \bigsqcup_{\sigma \in R} M \sigma$: using `Obs. 5.4`,
     $\text{CP}^W_{M\sigma}(\mathbf{x}) = \sigma \cdot \text{CP}^W_{M^\sigma}(\mathbf{x}^\sigma)$!
     Evaluate each $D_\sigma$, keep minimal placed strings on $W$, and merge via
     `LeftCoset::union_subcosets`.
2. **`WO-09.2` Luks Canonical Placement (`luks_canon.rs` — `[Bab19 §5.5]`):**
   - Normalize $H = C^{-1} C$ via `canonical_generators(&H)` (`WO-02.5`) before
     any structural choice!
   - Base case $|W| == 0$: return `C`.
   - Base case $|W| == 1$ (`w = W[0]`): Notice $x^{\sigma h}(w) = x((w^{h^{-1}})^{\sigma^{-1}})$!
     Under right action, `(x^{σh})[w] = x[ (σh)⁻¹(w) ] = x[ σ⁻¹(h⁻¹(w)) ]`!
     Wait — check `[Bab19]`'s action `x^σ(u) = x(u^{σ⁻¹})` on `W`!
     Let's verify `[Bab19 Def. 5.1]` carefully (`Note 0008`!):
     In `[Bab19 Def. 5.1(i, ii)]`:
     - `CP_G(x) = Iso_G(x, F(x))` (`Eq. 10`), so $\tau \in \text{CP}_G(\mathbf{x}) \iff \mathbf{x}^\tau = F(\mathbf{x})$!
     - If $\tau \in \text{CP}_C^W(\mathbf{x})$ and $\alpha \in \Aut_H^W(\mathbf{x}^\tau)$,
       then $(\mathbf{x}^\tau)^\alpha = \mathbf{x}^{\tau\alpha}$ agrees with
       $\mathbf{x}^\tau$ on $W$ (provided $W$ is $H$-invariant!), so
       $\text{CP}_C^W(\mathbf{x}) = \tau \cdot \Aut_H^W(\mathbf{x}^\tau)$ (`Def. 5.1(ii)`)!
     - Now check $|W| == 1$, $W = \{w\}$, where $W$ is $H$-invariant (so $w^h = w$
       for ALL $h \in H$!!):
       Because $W = \{w\}$ is $H$-invariant, EVERY $h \in H$ ALREADY FIXES $w$!
       So for ALL $\tau = \sigma h \in \sigma H = C$,
       $\mathbf{x}^{\sigma h}(w) = \mathbf{x}(w^{h^{-1}\sigma^{-1}}) = \mathbf{x}(w^{\sigma^{-1}}) = \mathbf{x}^\sigma(w)$
       is ALREADY CONSTANT across the entire coset $C$, and $\text{CP}_C^{\{w\}}(\mathbf{x}) == C$!!
       *(Look at `[Bab19 §5.5, l. 1]`: "If $|W| = 1$, we set $\text{CP}_C^W(\mathbf{x}) = C$." That holds literally because $W$ is $H$-invariant, so $H$ fixes the single element of $W$!)*
   - Intransitive $H$ on $W$: split $W$ into $H$-orbits, order via
     `order_windows_canonically`, apply `cp_chain_rule`.
   - Transitive $H$ on $W$ ($|W| \ge 2$): compute `minimal_block_system` on the
     canonically-generated restriction $H|_W$ (`[SW19 Thm. 9.4]`), let
     $K = \ker(H \to \Sym(\mathscr{B}))$, and run `cp_left_descent` from $H$ to
     $K$ (followed by `cp_chain_rule` on the $K$-invariant blocks $\mathscr{B}$).

#### Verification & Definition of Done
- **Axiom proptests for `Def. 5.1(i, ii)` & `Prop. 5.3`:**
  For random groups $G \le \Sym(n)$ ($n \le 10$), random strings $\mathbf{x}$,
  and random $\pi \in G$:
  1. `F(G, x) == F(G, x^π)` (canonical form is strictly $G$-orbit invariant!);
  2. `CP_G(x^π) == π⁻¹ * CP_G(x)` (`Def. 5.1(i)`);
  3. As sets of permutations, `CP_G(x) == Iso_G(x, F(G, x))` (`Eq. 10`);
  4. For arbitrary $\rho \in \Sym(n)$ (conjugating the group $G^\rho = \rho^{-1} G \rho$?
     Note: `F(G, x)` is a $G$-canonical form for fixed $G$; for Graph Canonization
     $G = \iota(\Sym(V))$ is symmetric under ALL vertex relabelings $\rho \in \Sym(V)$,
     so `graph_canonical_form(X) == graph_canonical_form(X^ρ)` for ALL $\rho \in \Sym(V)$!).
- Verify `luks_graph_canonical_form` produces identical canonical graphs across
  all $v!$ relabelings for $v \le 6$ and matches `WO-03` isomorphism classes on
  all 34 5-vertex and 156 6-vertex graphs!

---

### `WO-10` — Quasipolynomial Giant Canonization (`[Bab19 §§6–17, Theorem 12.1]`)

- **Milestone:** M6b (`v0.6.0` — Complete Quasipolynomial Canonization!)
- **Depends on:** `WO-08`, `WO-09`
- **Unblocks:** `WO-11`
- **Paper references:**
  - `[Bab19 §§6–11]` (Giant setup, Strongly Canonical Assignments, Fullness $\ge 10\%$, Large Window $|W(T, \mathbf{x})| \ge n/10$)
  - `[Bab19 §§12–16, Theorem 12.1, Prop. 12.2, Cor. 12.3, Cor. 13.3, Prop. 14.2, Lemma 15.1, Prop. 15.3]` (Jordan–Liebeck Sandwich sets, asymmetric test-set point selection $u(T)$, $(2t)$-ary relation $\widetilde{R}(\mathbf{x})$)
- **Target files:**
  - `crates/lb-perm/src/jordan_liebeck.rs`
  - `crates/lb-canon/src/{giant_canon.rs,large_window.rs,asymmetric.rs,relation_2t.rs}`
  - `crates/lb-graph/src/canon.rs`
  - `docs/notes/0009-babai2019-asymmetric-test-sets.md`

#### Exact API & Algorithmic Specification
1. **`WO-10.1` Jordan–Liebeck Sandwich Subset (`jordan_liebeck.rs` — `[Bab19 Thm. 13.2, Cor. 13.3]`):**
   - `jordan_liebeck_subset(h_on_t: &PermGroup, t_len: usize) -> Vec<u32>`:
     Given $H \le \Sym(T)$ ($|T| = t \ge 9$) satisfying $[ \Alt(T) : H \cap \Alt(T) ] < \binom{t}{\lfloor t/4 \rfloor}$:
     find the unique orbit $O_{\text{big}}$ of $H$ on $T$ of size $> 3t/4$ (verify
     $H|_{O_{\text{big}}} \ge \Alt(O_{\text{big}})$), and return
     $S = T \setminus O_{\text{big}}$!
     Debug-assert $|S| < t/4$ and $\Alt(T)_{(S)} \le H \le \Sym(T)_S$ (`[Bab19 Eq. 18]`)!
2. **`WO-10.2` Asymmetric Test-Set Point Selection (`asymmetric.rs` — `[Bab19 §§14–16]`):**
   - Given transitive $G \le \Sym(\Omega)$ (on active window), giant action
     $\phi : G \to \Sym(\Gamma)$ ($m = |\Gamma| > 2t$, $t = \max(9, 2\lceil \log_2 n \rceil)$),
     and all non-full `LocalCert`s on $T \in \binom{\Gamma}{t}$ with $|W(T, \mathbf{x})| < n/10$:
   - Identify asymmetric test sets $\mathcal{F}(\mathbf{x}) = \{ T : |M(T, \mathbf{x})| == 1 \}$.
   - For each $T \in \mathcal{F}(\mathbf{x})$:
     1. Extract $W_1 = \Delta(T)$, penultimate step $(W^-, A^-, \psi_T^-)$ (note
        $k_{\text{steps}} \ge 1$ because $G_T$ maps onto a giant while $M(T) = \{1\}$!),
        and final window $W(T) = W_k$.
     2. For every $x_0 \in W^-$, compute $S(x_0) = \text{jordan\_liebeck\_subset}(\psi_T^-(A^-_{x_0}), t)$
        (`1 <= |S(x_0)| < t/4`).
     3. For each $u \in T$, form $\Omega(T, u) = \{ x_0 \in W^- : u \in S(x_0) \} \subseteq W^-$
        and superposed string $\mathbf{x}(T, u) = \mathbf{x}^{W(T)} * \chi_{\Delta(T)} * \chi_{\Omega(T, u)}$
        (sentinel $\beta$ outside $W(T)$, `[Bab19 §15]`).
     4. Compute $G_T$-canonical placement $\text{CP}_{G_T}(\mathbf{x}(T, u))$
        along the ordered window slices $W_1, W_2 \setminus W_1, \dots, W_k \setminus W_{k-1}$
        using `cp_chain_rule` + `cp_left_descent` to $K_i(u)$ on $K_i$-orbit
        partitions $\Pi_i$ (each block of $\Pi_i$ has size $\le n/t$, `[Bab19 §16, p. 1245]`)!
   - Now perform **right descent** $G = \bigsqcup_{\sigma \in R} G_T \sigma$ across
     each $G$-orbit of $\mathcal{F}(\mathbf{x})$ (`[Bab19 §16, p. 1246]`):
     since $(G_T)^\sigma = G_{T^\sigma}$ and $(\mathbf{x}(T, u))^\sigma = \mathbf{x}^\sigma(T^\sigma, u^{\phi(\sigma)})$...
     WAIT: read `[Bab19 §16, p. 1246]` carefully!!
     In $\text{CP}_G(\mathbf{x}(T, u))$, right descent decomposes
     $G = \bigsqcup_{\sigma \in R} G_T \sigma$; by `Obs. 5.4`,
     $\text{CP}_{G_T \sigma}(\mathbf{x}(T, u)) = \sigma \cdot \text{CP}_{G_{T^\sigma}}((\mathbf{x}(T, u))^\sigma)$!
     Notice $(\mathbf{x}(T, u))^\sigma$ is supported on $W(T)^\sigma = W(T^\sigma, \mathbf{x}^\sigma)$
     whose window tower under $G_{T^\sigma}$ is simply the $\sigma$-conjugate of
     $T$'s window tower $(W_i^\sigma, K_i^\sigma)$, so each coset $\sigma \in R$
     canonizes $(\mathbf{x}(T, u))^\sigma$ under $G_{T^\sigma}$ along $W_1^\sigma \subset \dots \subset W_k^\sigma$,
     and taking the lexicographic minimum over $\sigma \in R$ yields the true
     $G$-canonical form $z(T, u) = F^*_G(\mathbf{x}(T, u))$!
   - Assert $\{ z(T, u) : u \in T \}$ has $t$ pairwise distinct strings (`[Bab19 Prop. 15.3]`),
     and return $u(T) = \arg\min_{u \in T} z(T, u)$!
   - Verify strong canonicity in tests: for every $\pi \in G$, $u(T^{\phi(\pi)}, \mathbf{x}^\pi) == u(T, \mathbf{x})^{\phi(\pi)}$!
3. **`WO-10.3` $(2t)$-ary Strongly Canonical Relation $\widetilde{R}(\mathbf{x})$ (`relation_2t.rs` — `[Bab19 §12, Thm. 12.1]`):**
   - Build $\widetilde{R}(\mathbf{x}) \subseteq \Gamma^{2t}$:
     - For non-asymmetric $T$ ($|M(T, \mathbf{x})| > 1$): include
       $(x_1, \dots, x_t, x_1^\tau, \dots, x_t^\tau)$ for distinct $x_1,\dots,x_t$
       with $\{x_1,\dots,x_t\} = T$ and $\tau \in M(T, \mathbf{x})$.
     - For asymmetric $T$ ($|M(T, \mathbf{x})| == 1$): include $R_{u(T)}(T)$
       (tuples in $T^{2t}$ containing $u(T)$).
   - *Memory-safe implicit representation:* Notice $2t \ge 18$, so $|\Gamma|^{2t}$
     must NOT be materialized when $|\Gamma|$ is large if $t$ is production size,
     OR wait: in `[Bab19 Thm. 12.1]`, $F_1, F_2, F_3$ + Design Lemma run on the
     $(2t)$-ary structure in $m^{O(t)} = n^{O(\log n)}$ time; in practice, store
     $\widetilde{R}(\mathbf{x})$ sparsely as `{ T -> (M(T) or u(T)) }` and only
     materialize `KConfig` when $m^{2t}$ fits within `ctx.max_memory_cells` (raising
     `ResourceLimit` cleanly if exceeded, and exercisable in tests with lowered
     $t$ Override, e.g. $t = 3$ so $2t = 6$ or $t = 2$ so $2t = 4$!).
4. **`WO-10.4` Full Giant Canonization & `graph_canonical_form` (`giant_canon.rs`, `crates/lb-graph/src/canon.rs`):**
   - Integrate Cameron reduction (`WO-06` on canonical generators), small-giant
     `cp_left_descent`, primitive giant canonization, fullness $\ge 10\%$
     aggregation (`[Bab19 §9.1]`), Large Window (`|W(T, x)| >= n/10`, `[Bab19 §11]`),
     and `Theorem 12.1` + `Design Lemma` + `Split-or-Johnson` (using `cp_left_descent`
     over all individualization choices!).
   - Expose `graph_canonical_form(&Graph, &mut Ctx) -> CanonicalGraph` (returning
     canonical `Graph`, canonical vertex labeling `Perm`, automorphism `PermGroup`,
     and canonical byte digest).

#### Verification & Definition of Done
- **End-to-end canonization invariance:**
  - `graph_canonical_form(G) == graph_canonical_form(π(G))` across random
    relabelings on all fixture families (SRGs including Rook(4,4) vs Shrikhande,
    CFI pairs, Johnson/Kneser, colored/directed graphs).
  - `SI-via-CF` (`CF(X) == CF(Y)`) agrees 100% with `lb-core` direct `SI(X, Y)`!
- **Targeted `Babai 2019` branch tests (with lowered $t$ override in `Params`):**
  - Hit `canon.large_window` (`|W(T, x)| >= n/10`);
  - Hit `canon.asymmetric_point` (`|M(T, x)| == 1`) and verify `u(T^σ, x^σ) == u(T, x)^σ`
    for all $\sigma \in G$!

---

### `WO-11` — Python Package (`lb-py` + `luks_babai`), Interop, Tracing, and Documentation

- **Milestone:** M7 (`v0.9.0`)
- **Depends on:** `WO-08`, `WO-10`
- **Unblocks:** `WO-12`
- **Target files:**
  - `crates/lb-py/src/{lib.rs,perm_py.rs,graph_py.rs,si_py.rs,trace_py.rs,errors.rs}`
  - `python/luks_babai/{__init__.py,_native.pyi,interop.py,trace.py}`
  - `tests/python/{test_perm.py,test_graphs.py,test_canon.py,test_interop.py,test_trace.py}`
  - `docs/book/` (mdBook chapters + `tools/traceability.py`)

#### Tasks
1. **`WO-11.1` PyO3 Bindings (`crates/lb-py`):**
   - Classes: `Perm`, `PermGroup`, `Coset`, `CanonicalForm`, `Stats`, `Params`
     (read-only defaults + `Params._for_testing(...)`).
   - Functions: `is_isomorphic`, `find_isomorphism`, `automorphism_group`,
     `canonical_form`, `canonical_labeling`, `string_isomorphism`,
     `string_canonical_form`.
   - Release GIL via `py.allow_threads(...)`; hook `Ctx` cancellation check to
     periodic signal polling so `Ctrl-C` cleanly raises `KeyboardInterrupt`; map
     errors to `LuksBabaiError`, `InvalidInputError`, `ResourceLimitError`.
2. **`WO-11.2` Ecosystem Interop & Type Stubs (`python/luks_babai/`):**
   - Accept arbitrary hashable vertex labels in `networkx.Graph` / `DiGraph` (with
     `node_color` / `edge_color` attribute keys or callables), `numpy.ndarray`
     2D adjacency matrices, `scipy.sparse` matrices, and `(num_vertices, edges)`
     tuples; translate returned vertex `Perm` back to `{u_in_G1: v_in_G2}` `dict`!
   - `with lb.trace() as t:` context manager capturing structured JSON spans and
     `Stats` summary table.
   - Complete `_native.pyi` and `py.typed`, verified with `mypy --strict`.
3. **`WO-11.3` Documentation & Traceability Generator (`docs/` & `tools/`):**
   - `tools/traceability.py`: scans `crates/*/src/**/*.rs` for `[HBD ...]` and
     `[Bab19 ...]` doc tags and generates `docs/traceability.md`, failing CI if
     any row of `PLAN.md §15` lacks a matching symbol.
   - `docs/book/`: mdBook explaining the mathematics of `[HBD]` alongside links
     to the implementing Rust modules and interactive Python trace examples.

#### Verification & Definition of Done
- `pytest` + `hypothesis` suite green (including `networkx.is_isomorphic` cross-check
  on random graphs/digraphs/colored graphs).
- `ruff check python tests/python` and `mypy --strict python` green.
- `python3 tools/traceability.py --check` green.

---

### `WO-12` — Branch-Coverage Gate, Fuzzing, `randomized` Feature, Complexity Study & `v1.0.0`

- **Milestone:** M8 (`v1.0.0`)
- **Depends on:** `WO-11`
- **Paper references:**
  - `[HBD §A.2]` ($F(n, r) \le \exp(O(r + \log n)^3)$ empirical validation)
  - `[Ser03 Ch. 4]` (Las Vegas Schreier–Sims with deterministic order/STCS verification)
- **Target files:**
  - `crates/lb-perm/src/bsgs_rand.rs` (behind `#[cfg(feature = "randomized")]`)
  - `tools/branch_coverage.py`
  - `benches/{perm_bench.rs,wl_bench.rs,si_complexity.rs}`
  - `fuzz/` (`cargo-fuzz` targets)
  - `.github/workflows/release.yml`, `CHANGELOG.md`

#### Tasks
1. **`WO-12.1` 100% Algorithmic Branch-Span Gate (`tools/branch_coverage.py`):**
   - Collects all recorded branch labels from the test suite and asserts every
     single span listed in `PLAN.md §11.2` (26 distinct algorithmic branches across
     Luks, Cameron, Primitive Giant, Local Certificates, Aggregation Cases 1/2a/2b/3,
     Design Lemma, 3-part Split-or-Johnson, and Babai 2019 Canonization) is hit
     $\ge 1$ time in CI!
2. **`WO-12.2` Multi-Thread Determinism & Fuzzing:**
   - Determinism test running every fixture family with `RAYON_NUM_THREADS=1` and
     `RAYON_NUM_THREADS=4`, asserting identical canonical bytes, identical
     generator lists, and identical `Stats`.
   - `cargo-fuzz` targets for `Perm::try_from_images`, `from_graph6`, and tiny-domain
     `string_isomorphism` vs brute force.
3. **`WO-12.3` Optional `randomized` Feature (`bsgs_rand.rs`):**
   - Random subproduct Schreier–Sims acceleration verified deterministically
     before returning (`#![cfg(feature = "randomized")]`), tested for exact parity
     with default deterministic `Bsgs`.
4. **`WO-12.4` Empirical Complexity Report & Release Pipeline:**
   - `benches/si_complexity.rs` recording `(n, m, rho, recursive_calls, pinned_index_product)`
     across scaling families, summarized in `docs/reports/complexity.md`.
   - `.github/workflows/release.yml` building manylinux / musllinux / macOS /
     Windows wheels via `PyO3/maturin-action` and publishing to PyPI & crates.io
     on `v*` tags.

#### Verification & Definition of Done
- `python3 tools/branch_coverage.py --verify` exits `0` (26/26 branches covered).
- `cargo test --workspace` and `cargo test --workspace --features randomized` pass.
- `maturin build --release` produces a valid wheel installable in a clean venv
  passing the full `pytest` suite.

---

## 3. Master Checklist

- [x] `WO-00` — Workspace Scaffolding, Build Pipeline, and Lint/CI Gates (`v0.0.1`)
- [x] `WO-01` — Permutation Kernel & Deterministic Schreier–Sims
- [x] `WO-02` — Homomorphism Chains, Cosets, Block Towers, and Canonical Generators (`v0.1.0`)
- [x] `WO-03` — Graph Layer (`lb-graph`) & Complete Luks String Isomorphism (`v0.2.0`)
- [ ] `WO-04` — Configurations, Functors $F_1, F_2, F_3$ ($k$-WL), and Coherent Configurations
- [ ] `WO-05` — Johnson Scheme Identification, Design Lemma, and 3-Part Split-or-Johnson (`v0.3.0`)
- [ ] `WO-06` — Cameron–Maróti Detection, Cartesian Factoring, and Giant Homomorphisms (`v0.4.0`)
- [ ] `WO-07` — Primitive Giant Action (`§4.2`), Structure Reductions (`§5.3`), and Main Dispatcher
- [ ] `WO-08` — Imprimitive Giant Case: Local Certificates, Comparison, and Aggregation (`§6`) (`v0.5.0`)
- [ ] `WO-09` — Canonical Placement Cosets & Luks Canonization
- [ ] `WO-10` — Quasipolynomial Giant Canonization (`[Bab19 Theorem 12.1]`) (`v0.6.0`)
- [ ] `WO-11` — Python Package (`lb-py` + `luks_babai`), Interop, Tracing, and Documentation (`v0.9.0`)
- [ ] `WO-12` — Branch-Coverage Gate, Fuzzing, `randomized` Feature, Complexity Study & `v1.0.0`
