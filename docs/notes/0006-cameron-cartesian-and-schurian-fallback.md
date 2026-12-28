# Implementation Note 0006 — Cameron–Maróti Detection, Cartesian Factoring, and CFSG-Free Schurian Fallback

- **Work Order:** `WO-06`
- **Paper References:** `[HBD §2.8, pp. 13–14]`, `[HBD §3.1, Theorem 3.1, pp. 16–19]`
- **Modules:** `crates/lb-perm/src/{cartesian.rs,johnson_group.rs}`, `crates/lb-comb/src/cameron.rs`

## 1. Crate Layering Across `lb-perm` and `lb-comb`

Because the workspace crate DAG is strictly acyclic (`lb-perm -> lb-comb -> lb-core`), the
`WO-06` machinery is split cleanly across the boundary:

1. `lb-perm::cartesian` implements pure graph-theoretic Cartesian power factoring
   (`cartesian_power_decomposition`), producing coordinate hyperplane `BlockSystem`s and an
   explicitly certified coordinate bijection $R \xrightarrow{\sim} \{0, \dots, m'-1\}^s$.
2. `lb-perm::johnson_group` implements the $k = 1$ giant check (`identify_giant_k1`),
   explicit star-action homomorphism lifting and equivariance verification
   (`verify_and_build_johnson_hom`), and canonical constructors (`alt_k_subsets`, `sym_k_subsets`,
   `wreath_product_action`).
3. `lb-comb::cameron` combines `lb-perm` with `schurian_from_group` and
   `identify_johnson_scheme` (`WO-05`) to implement `identify_alt_k_subsets`,
   `classify_primitive_group`, and `classify_primitive_group_cfsg_free`.

## 2. Square-Parallelism Rule in Cartesian Power Factoring

For a connected regular undirected graph $\Upsilon$ on $R$:

- If $\Upsilon \cong H^{\square s}$ where $H \in \{K_m, J(m, k)\}$ ($k \ge 2, m \ge 2k+1$),
  every pair of incident edges $\{x, y\}, \{x, z\}$ satisfies:
  - **Different factors** $\iff (y, z) \notin \Upsilon$ and $|N_\Upsilon(y) \cap N_\Upsilon(z)| = 2$
    (yielding a unique 4-cycle $(x, y, w, z)$).
  - **Same factor** otherwise: in $K_m$, $(y, z)$ is always a triangle; in $J(m, k)$,
    non-adjacent neighbors of $x$ differ in two elements and share **exactly 4** common neighbors
    in $J(m, k)$ (never 2).
- **Critical subtlety:** Merging same-factor incident edges alone disconnects parallel copies of a
  factor across different fibers (e.g. $K_5 \times \{0\}$ vs $K_5 \times \{1\}$ in $K_5 \square K_5$).
  We therefore also union **opposite edges** $\{x, y\} \sim \{z, w\}$ and $\{x, z\} \sim \{y, w\}$
  of every unique Cartesian square $(x, y, w, z)$ (Sabidussi's product relation).
- **Exact certification:** For each factor $r \in \{0, \dots, s-1\}$, the connected components of
  $(V, E \setminus E_r)$ give the coordinate-$r$ hyperplane `BlockSystem`. We verify that
  $v \mapsto (\pi_0(v), \dots, \pi_{s-1}(v))$ is a bijection onto $\{0, \dots, m'-1\}^s$ and that
  $|E_r| = (m')^{s-1} |H_r|$ for every factor $r$, certifying an exact Cartesian product.

## 3. Subgroup $M \le H$ Choice and Index Bound

For $s \ge 2$ product-action groups $H \le \Sym_m^{(k)} \wr \Sym_s$:

- We extract the factor-permutation homomorphism $\psi : H \to \Sym(s)$ and its kernel
  $K_{\text{coord}} = \ker(\psi)$ ($[H : K_{\text{coord}}] \le s!$).
- Projecting $K_{\text{coord}}$ onto coordinate $0$ gives $M_0 \le \Sym(\Gamma_0)$, which is
  identified as $\Alt_m^{(k)}$ or $\Sym_m^{(k)}$, giving $\phi_K : K_{\text{coord}} \to \Sym(\Lambda)$.
- Taking $M = \phi_K^{-1}(\Alt(\Lambda))$ ensures $\phi(M) = \Alt(\Lambda)$ with
  $[H : M] \le 2 \cdot s! \le r$ (strictly tighter than $2^s s!$), matching `[HBD §3.1, l. 1039]`
  where Luks coset union $\Iso_H = \bigcup_{\sigma} \Iso_M \sigma$ requires only $M \le H$.

## 4. Maróti Threshold, Mathieu Exceptions, and CFSG-Free Fallback

- For $r \le 24$, the 5-transitive Mathieu groups $M_{12}$ ($|M_{12}| = 95{,}040 > 12^{1+\log_2 12}$)
  and $M_{24}$ ($|M_{24}| = 244{,}823{,}040 > 24^{1+\log_2 24}$) exceed $r^{1+\log_2 r}$ without
  being Cameron groups. Because both are 2-transitive, Step 4 cleanly classifies them as
  `PrimitiveClass::Small` via Pyber's CFSG-free 2-transitive bound $|H| \le r^{O(\log^2 r)}$.
- `classify_primitive_group_cfsg_free` exposes Babai's CFSG-free remark (`[HBD §3.1, ll. 1067–1091]`)
  directly, returning `PrimitiveClass::SchurianUniprimitive` (tagged `"cameron.schurian_soj"`)
  for any non-2-transitive primitive group.
