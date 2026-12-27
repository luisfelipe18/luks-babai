# Note 0005 — Design Lemma Strict Dominance and Three-Part Split-or-Johnson (UPCC Fix)

- **Status:** Accepted (`WO-05`)
- **Paper references:**
  - `[HBD §5.1, Prop. 5.1 & Lemma 5.2, ll. 1348–1413]` (Design Lemma & Large Clique Lemma)
  - `[HBD §5.2, Thm. 5.3, Ex. 5.4–5.6, Prop. 5.7, Prop. 5.8, ll. 1414–1736]` (Split-or-Johnson & Babai's Jan 2017 non-forking UPCC fix)

---

## 1. Strict Dominance ($|C| > \alpha |\Gamma|$) in the Design Lemma

In `[HBD §5.1]`, the proofs of the Large Clique Lemma (`l. 1391`) and Design Lemma (`ll. 1402, 1407`) require **strict** dominance $|C| > \alpha |\Gamma|$ (checked via exact `u128` cross-multiplication `|C| * den > |Gamma| * num`). At $\alpha = 1/2$, strict dominance ensures that:
1. At most one dominant color class can exist,
2. $|B| \le |\Gamma| - |C| < |C|$ contradicts Fisher's inequality $|B| \ge |C|$ in Lemma 5.2, and
3. Any coloring without a strictly dominant class satisfies $|C_i| \le \alpha |\Gamma|$ for every color class.

---

## 2. Minimal-$d$ Incidence Coloring in Bipartite Split-or-Johnson (`Prop. 5.7`)

In `Prop. 5.7` (`l. 1532`), the asymptotic bound $|V_2| \le (6 \ln |V_1|)^{3/2}$ exceeds $|V_1|$ for practical sizes ($|V_1| < 1000$). To remain faithful to the theorem while keeping index bounds genuinely quasipolynomial at all sizes:
1. We **always** run the zero-cost `(twin_size, degree)` partition and complete $d_1$-uniform hypergraph Johnson check first.
2. When $\mathscr{H}$ is incomplete, we search canonically for the **smallest** $d \in [2, \min(d_1, \lfloor |V_2|/2 \rfloor)]$ such that the $d$-ary incidence-count coloring (`[HBD Eq. 5]`) is non-constant on distinct $d$-tuples (guaranteed to exist below the Ray-Chaudhuri–Wilson threshold `Prop. 2.20`).
3. Only if $|V_2| \le 4$ or no $d \le |V_2|/2$ breaks constancy (which forces $|V_2| = O(\log |V_1|)$) do we invoke the small-$|V_2|$ pinning base case (`l. 1532`).

---

## 3. Babai's Jan 2017 Non-Forking Fix in Coherent Split-or-Johnson (`Prop. 5.8`)

When $\mathfrak{X}[C_1]$ and $\mathfrak{X}[C_2]$ are both uniprimitive (`[HBD Prop. 5.8, ll. 1707–1736]`):
- Pin a **single** vertex $y \in C_2$ (index cost $|C_2|$, no forking!).
- If no cross-color in $C_1 \times C_2$ has degree $> |C_1|/2$, coloring $x \in C_1$ by $c(x, y)$ immediately yields a $(1/2)$-coloring of $C_1$.
- Otherwise let `violet` be the unique cross-color with $d_{\text{violet}} > |C_1|/2$, set $W_1 = L_{\text{violet}}(y) \subset C_1$ ($|W_1| > |C_1|/2$), pick the lowest-ID off-diagonal color `blue` in $\mathfrak{X}[C_2]$ with $1 \le d_{\text{blue}} < |C_2|/2$, and set $W_2 = L_{\text{blue}}(y) \subset C_2$.
- The induced bipartite graph $(W_1, W_2; \mathscr{G}_{\text{violet}})$ is semiregular, non-empty, non-complete (by `Ex. 5.6` + primitivity of $\mathfrak{X}[C_2]$), has $|W_2| < |C_2|/2$, and by `Ex. 5.4` has max $W_1$-twin class $\le |W_1|/2$.

---

## 4. Witness-Transcript Replay & Canonicity

Every non-canonical choice made by `split_or_johnson_search` is recorded as a `SojPinRecord` carrying the ambient $\Gamma$-vertex witnesses (including merged block witnesses across `Ex. 2.18` contractions). Mapping those witnesses through any permutation $\pi \in \Sym(\Gamma)$ and calling `split_or_johnson_replay` on $\mathfrak{X}^\pi$ produces the exact $\pi$-relabeled `ColoredPartition` or `JohnsonEmbedding`, certifying canonicity with respect to the pointwise stabilizer of the pinned witnesses.
