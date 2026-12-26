# Implementation Note 0001 — Right Action and Deterministic Schreier–Sims

- **Status:** Accepted
- **Work Order:** `WO-01`
- **Crates / Modules:** `lb_perm::{perm, bsgs, group}`
- **Paper Reference(s):** `[HBD §2, p. 3]`, `[HBD §2.1.1, Algorithm 1, Ex. 2.1(a)]`, `[Bab19 §3, p. 1238]`

## Context

`[HBD §2, p. 3]` adopts the standard permutation-group right-action notation
$r^g$ for the image of $r \in \Omega$ under $g \in \Sym(\Omega)$ and
$\mathbf{x}^g(r) = \mathbf{x}(r^{g^{-1}})$ for the action on strings, which
requires right-action composition $(r^g)^h = r^{gh}$ and conjugation
$g^s = s^{-1} g s$.

In `[HBD §2.1.1, Algorithm 1]`, line 222 of `Filter` writes
$\gamma \gets h^{-1}\gamma$ (matching left-action composition $(hg)(r) = h(g(r))$
and factorization $g \in C_0 C_1 \cdots C_{i-1}\gamma$), whereas line 204 of
`SchreierSims` closes the queue by adding
$C_j \gamma$ ($j \le i$) and $\gamma C_j$ ($j \ge i$). Mixing left and right
sifting formulas silently corrupts stabilizer chains.

## Decision

`luks-babai` enforces **right action uniformly across all crates**:

1. `p.apply(r)` computes $r^p$, and `(p * q).apply(r) == q.apply(p.apply(r))`.
2. Each BSGS level $i$ stores a **right transversal** $C_i \subset G_i$ of
   $G_{i+1}$ in $G_i$ ($G_i = \bigsqcup_{h \in C_i} G_{i+1} h$), keyed by
   $y = \beta_i^h$ and caching both $(h, h^{-1})$.
3. `Filter` (`sift`) reduces $\gamma \in G_i$ via **$\gamma \gets \gamma \cdot h^{-1}$**
   whenever $h \in C_i$ satisfies $\beta_i^h = \beta_i^\gamma$. Indeed,
   $\beta_i^{\gamma h^{-1}} = (\beta_i^\gamma)^{h^{-1}} = (\beta_i^h)^{h^{-1}} = \beta_i$,
   while every earlier base point $\beta_j$ ($j < i$) remains fixed because both
   $\gamma, h \in G_i$. Thus every $g \in G$ factors uniquely as
   $g = h_{L-1} \cdots h_1 h_0$ ($h_i \in C_i$).
4. Upon inserting a new representative $\gamma$ into $C_i$, `schreier_sims`
   enqueues $c \cdot \gamma$ for all non-identity $c \in C_j$ ($j \le i$) and
   $\gamma \cdot c$ for all non-identity $c \in C_j$ ($j \ge i$), matching
   `[HBD Alg. 1, l. 204]`.

## Justification & Complexity Impact

**Proof of closure under right-sifting and dynamic base extension.** Let
$S_i = C_{L-1} \cdots C_i$ at termination. By reverse induction on $i$:

- For $i = L - 1$, $S_{L-1} = C_{L-1}$ is a finite nonempty subset of $G_{L-1}$;
  for every $a, b \in C_{L-1}$, whichever was inserted later enqueued $ab$ (since
  $j = i$ satisfies both $j \le i$ and $j \ge i$), so $ab$ sifted into $C_{L-1}$.
  Hence $S_{L-1} \cdot S_{L-1} \subseteq S_{L-1}$, making $S_{L-1}$ a subgroup.
- Assuming $S_{i+1} \le G_{i+1}$ is a subgroup, $S_i = S_{i+1} C_i$ is a
  subgroup iff $C_i C_i \subseteq S_{i+1} C_i$ and $C_i S_{i+1} \subseteq S_{i+1} C_i$.
  Every pair $(a, b) \in C_i \times C_i$ was enqueued when the later element was
  inserted, giving $C_i C_i \subseteq S_{i+1} C_i$. Similarly, for $c \in C_i$
  and $h_k \in C_k$ with $k > i$, whichever of $c, h_k$ was inserted later
  enqueued $c \cdot h_k$ (via $\gamma C_k$ if $c$ was later, or $C_i \gamma$ if
  $h_k$ was later), so $c h_k \in S_{i+1} C_i$. Applying this inductively across
  $s = h_{L-1} \cdots h_{i+1} \in S_{i+1}$ yields $C_i S_{i+1} \subseteq S_{i+1} C_i$.

Since all input generators were sifted into $S_0$, $G = \langle A \rangle \le S_0 \le G$,
so $S_i = G_i$ for every $i$. Dynamically extending the base at a new index $L$
preserves the induction verbatim.

Precomputing $h^{-1}$ on insertion and sifting into two reusable `Vec<Point>`
buffers avoids inner-loop allocations while preserving the deterministic
$O(n^5 + n^3 |A|)$ worst-case bound.

## Verification

Validated in `crates/lb-perm/tests/wo01_perm_and_bsgs.rs`:

- Exact group orders and transitivity degrees for $\Sym(n)$, $\Alt(n)$,
  $D_{2n}$, $C_n$, $V_4$, $\text{PSL}(2, 7)$ (deg 8, order 168),
  $M_{11}$ (order 7,920, 4-transitive), $M_{12}$ (order 95,040, 5-transitive),
  $M_{24}$ (order 244,823,040, 5-transitive), and $\Sym(4) \wr \Sym(3)$ in both
  imprimitive (deg 12) and product (deg 64) actions (order 82,944).
- `proptest` suites checking associativity, inverse, conjugation,
  orbit-stabilizer $|G| = |x^G| \cdot |G_x|$, generator-word membership, and
  exhaustive membership counting over $\Sym(n)$ for $n \le 6$.
