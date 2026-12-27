# Note 0004 — Constructive Johnson Scheme Identification Across All $m \ge 2k + 1$

- **Status:** Accepted (`WO-05`)
- **Paper references:**
  - `[HBD §2.7–§2.8, pp. 13–14]` (Johnson schemes $\mathscr{J}(m, k)$ and Babai–Luks–Seress reconstruction)
  - `[HBD §B, Ex. B.15 (johnson), pp. 45, 51]` (small-$m$ valency inversion $(m, k) = (6, 2)$)

---

## 1. Two Subtleties Below $m \le (k+1)^2 - 2$

In `[HBD §2.8, l. 839]`, identifying $R_1$ as the smallest off-diagonal orbital and $R_k$ as the largest off-diagonal orbital assumes $m > (k+1)^2 - 2$. Below that threshold, two distinct failure modes occur:

1. **Valency inversions and ties ($m \le (k+1)^2 - 2$):**
   - $(m, k) = (6, 2)$ (`Ex. B.15`): $v_1 = 8 > v_2 = 6$.
   - $(m, k) = (7, 2)$: $v_1 = v_2 = 10$ (exact valency tie!).
   - $(m, k) = (7, 3)$: $v_3 = 4 < v_1 = 12 < v_2 = 18$.
   We eliminate all reliance on orbital size ordering by identifying $R_1$ via **BFS distance spheres** from vertex $0$: a candidate off-diagonal color $r_1$ matches $R_1$ iff $\gamma(r_1, r_1, c_{\text{diag}}) = k(m - k)$, $\gamma(r_1, r_1, r_1) = m - 2$, and the BFS distance spheres $d_{r_1}(0, \cdot) = j$ ($0 \le j \le k$) are exact single color classes with Johnson valencies $\binom{k}{j}\binom{m-k}{j}$.

2. **Threshold for $B(x, y) / C(x, y)$ reconstruction ($m \ge 3k$ vs $2k + 1 \le m < 3k$):**
   Recall `[HBD §2.8, ll. 852–863]`: for $(x, y) \in R_1$ with $S_x = A \cup \{i\}, S_y = A \cup \{j\}$,
   $$B(x, y) = \{ S' : i \in S',\, S' \cap S_y = \emptyset \}, \qquad C(x, y) = \{ S : S \cap S' \ne \emptyset\ \forall S' \in B(x, y) \}.$$
   An unwanted $k$-subset $S$ with $i \notin S$ is excluded from $C(x, y)$ iff there exists $S' \in B(x, y)$ disjoint from $S$, which requires $|[m] \setminus (S_y \cup \{i\} \cup S)| \ge k - 1$ for every such $S$, i.e.:
   $$m - (2k + 1) \ge k - 1 \iff m \ge 3k.$$
   - For $m \ge 3k$ (including `Ex. B.15` $(6, 2)$ and $T(8) = (8, 2)$): `[HBD §2.8]`'s $B(x, y) / C(x, y)$ recovers the exact ground-element stars $\Lambda$ directly.
   - For $2k + 1 \le m < 3k$ (such as $J(5, 2)$ and $J(7, 3)$): for every edge $(x, y) \in R_1$, the common $R_1$-neighborhood $N_1(x) \cap N_1(y)$ is the disjoint union of two cliques of strictly different sizes: Type A (size $m - k - 1$, forming the $(k-1)$-star $K_A$) and Type B (size $k - 1 < m - k - 1$).
     - When $k = 2$, the distinct Type-A stars ARE the $m$ ground-element stars $\Lambda$.
     - When $k \ge 3$, two Type-A stars intersect in 1 vertex iff their $(k-1)$-sets share $k - 2$ elements, forming $\mathscr{J}(m, k - 1)$; recursively identifying $\mathscr{J}(m, k - 1)$ recovers $\iota(\omega) = \bigcup \{ \iota_{k-1}(A) : \omega \in K_A \}$.

---

## 2. Always-On Bijection Certification

Before returning `Some(JohnsonEmbedding)`, `identify_johnson_scheme` checks that:
1. $|\Lambda| = m$,
2. Every $\iota(\omega)$ has size $k$ and all $\binom{m}{k}$ subsets are distinct, and
3. For all $u, v \in \Gamma$, `distance_to_color[|ι(u) \ ι(v)|] == cfg.color(u, v)`.

Thus non-Johnson association schemes with identical SRG parameters (such as the three Chang graphs `SRG(28, 12, 6, 4)` vs $T(8) = \mathscr{J}(8, 2)$) are always rejected with zero false positives.
