# Padrol–Philippe (Combinatorica 2024) Question 7.21 Answered No in Every Rank r >= 4: Window Sweep Acycloids W(n, m)

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sweep-acycloids-not-oriented-matroids
- **Repository:** https://github.com/mathdiscoveries/sweep-acycloids-not-oriented-matroids
- **License:** Apache-2.0 (`LICENSE`)

## Mathematical Scope

This package proves **14 of 14 main results of the companion paper (100%) · 14 of 14 abstract claims (100%) · 2 supporting lemmas (16 of 16 numbered claims compared in `Challenge.lean`, covering 72 of 72 verified declarations in `SweepAcycloid/Verify.lean`) in pure core Lean 4** (Lean `v4.35.0`, zero Mathlib imports, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

For integers $m \ge 1$ and $2m \le n$, the window set $W(n, m)$ consists of all permutations of $[n]$ in which letter $n$ has at least $m - 1$ letters on each side. Together, the 16 compared theorems establish:

1. **Theorem 1 (`claim_q721_direct_all_ranks_ge_4`):** For every rank $r \ge 4$, $W(r + 2, 3)$ is a simple allowable graph of permutations, $T_{W(r + 2, 3)}$ is a simple acycloid and a sweep acycloid of VC dimension $r$, and no oriented matroid has $T_{W(r + 2, 3)}$ as its tope set, answering Question 7.21 of Padrol and Philippe (*Combinatorica* 44, 2024, arXiv:2102.06134v3; Philippe 2024, Question 3.7.21) in the negative in every rank $r \ge 4$.
2. **Structure & Counting (`claim1_reversal_and_bijection`, `claim_window_cardinality`, `claim2_isometric_simple_sweep_acycloid`, `claim_simple_allowable_graph_and_sweep_acycloid`):** Reversal closure, explicit bijection with $\operatorname{Fin}(n - 2m + 2) \times S_{n - 1}$, exact cardinality $(n - 2m + 2)(n - 1)!$, geodesic adjacent-swap walks matching inversion distance, isolated flips on every pair, simple allowable graph, and simple sweep acycloid properties.
3. **VC Dimension & Shattered Complex (`claim_shattered_characterization`, `claim3_vc_dimension_eq`, `claim_vc_m1`, `claim_shattered_not_matroid`):** Exact characterization of shattered pair families (forests whose component of letter $n$ has size $\le n - m + 1$), $\operatorname{VC}(T_{W(n, m)}) = n - 2$ for $2 \le m \le n/2$, $\operatorname{VC}(T_{W(n, 1)}) = n - 1$, and failure of matroid augmentation `(I3)` for $3 \le m \le n/2$.
4. **Non-Matroidality & Minor Obstructions (`claim4_restriction_and_repaired_contraction`, `claim_exists_tope_fin`, `claim5_not_oriented_matroid`, `claim6_dasilva_potential_not_sweep`, `claim_knauer_marc_minor`, `claim7_tamura_c0_band63`):** Oriented-matroid restriction and repaired contraction tope rules (plus the 2-element parallel counterexample), finite-ground-set tope existence, non-matroidality of $T_{W(n, m)}$ for $3 \le m \le n/2$, da Silva potential sweep witness, explicit Knauer–Marc excluded partial-cube minor $Q_{n - 2m + 4}^{--}(n - 2m + 4)$, and identification of the $W(6, 3)$ star restriction with Tamura's 5-element acycloid $C_0$ (Handa 1993, Proposition 7.7) up to reorienting coordinate 3 (1-based; `reorientAt2` in Lean, 0-based coordinate 2).
5. **Realizability (`claim8_realizable_m1_m2`):** Exact realizability of $W(n, 1)$ in $R^{n - 1}$ (the $m = 1$ case is Padrol and Philippe 2024, Section 2.2.1) and $W(n, 2)$ in $R^{n - 2}$ over every linearly ordered commutative ring $R$ with $0 < 1$ ($n \ge 4$).

**Honest scope notes:** `IsSweepAcycloid` formalizes the tope reading of Padrol–Philippe Definition 7.13(i) (the reading used in Padrol–Philippe's proof of Theorem 7.15), while extension of clause (i) from topes to all covectors (faces) is cited from Padrol–Philippe Section 7.4 and Lemma 7.17 rather than formalized. The standard oriented-matroid closure, finite tope existence, and $m = 1$ braid-arrangement facts inside Lemmas 15–16 and Proposition 12 are independently proved from `(V0)–(V3)` as folklore background. The rank-3 case of Question 7.21 remains open.

## Build and Check

Packaging note relative to the companion paper's `trust-boundary.json`: to satisfy Palomar's `Challenge.lean` / `Solution.lean` Comparator layout without changing any mathematical statement, the 16 compared theorem declarations inside `SweepAcycloid/*.lean` are suffixed `_impl` and re-exported under their exact paper names in `Solution.lean`, `SweepAcycloid/Sanity.lean` and `SweepAcycloid/Verify.lean` import `Solution`, and the `else` branch of `unorderedPair` in `SweepAcycloid/Draft2Upgrades.lean` uses an explicit kernel term (`Nat.lt_of_le_of_ne`) instead of `by omega` so `Challenge.lean` and `Solution.lean` share identical kernel terms.

```bash
lake build
```

Verify axioms across all 72 public declarations and run non-vacuity / definition sanity tests:

```bash
lake env lean SweepAcycloid/Verify.lean
lake env lean SweepAcycloid/Sanity.lean
```

Run Lean 4.35 Comparator (`Challenge.lean` vs. `Solution.lean` on all 16 compared theorems):

```bash
lake comparator --config comparator.json
```

## Prior Work and Antecedents

- **Arnau Padrol, Eva Philippe**, *"Sweeps, polytopes, oriented matroids, and allowable graphs of permutations"* ([arXiv:2102.06134](https://arxiv.org/abs/2102.06134), [doi:10.1007/s00493-023-00062-3](https://doi.org/10.1007/s00493-023-00062-3)) — Combinatorica 44 (2024), 63-123 (arXiv:2102.06134v3). Asks Question 7.21 and defines simple allowable graphs (Def. 7.5), acycloids (Def. 7.10), and sweep acycloids (Def. 7.13); proves Theorem 7.15, Lemma 7.17, Theorem 7.19, and Corollary 7.20. Theorem 22(a) (claim8_realizable_m1_m2, m = 1) independently re-proves the printed example of Section 2.2.1 (the vertices of a standard simplex, or any affinely independent points, have all of S_n as sweep permutations). Theorem 9 (claim_simple_allowable_graph_and_sweep_acycloid) and Theorem 1(b) (claim_q721_direct_all_ranks_ge_4) independently prove, for Pi = W(n, m), the conclusion of Theorem 7.15 (first claim), under the tope reading of Definition 7.13(i). Read in full from arXiv v3.
- **Folklore**, *"Standard oriented-matroid minor closure, finite tope existence, and braid-arrangement rank"* — Lemma 15(a)-(b) (claim4_restriction_and_repaired_contraction, closure of the covector axioms (V0)-(V3) under restriction and contraction), Lemma 16 (claim_exists_tope_fin, existence of a tope on a finite ground set), and Proposition 12 (claim_vc_m1, VC dimension n - 1 of T_{S_n}, the tope set of the braid / graphic K_n oriented matroid) independently prove standard textbook facts of oriented-matroid theory. The standard monograph reference (Björner et al., 1999) has not yet been read in full [to check] and is therefore not listed as a formalizes or independently-proves source.
- **Eva Philippe**, *"Geometric realizations using regular subdivisions: construction of many polytopes, sweep polytopes, s-permutahedra"* ([http://hdl.handle.net/2445/217199](http://hdl.handle.net/2445/217199)) — PhD thesis, Universitat de Barcelona and Sorbonne Université (2024). Records the same open problem as Question 3.7.21 (Section 3.7.4, pp. 125-127). Read in full from Universitat de Barcelona CC-BY-4.0 PDF.
- **Keiichi Handa**, *"Topes of oriented matroids and related structures"* ([doi:10.2977/prims/1195167272](https://doi.org/10.2977/prims/1195167272)) — Publ. Res. Inst. Math. Sci. 29 (1993), 235-266 (zbMATH 0777.05039). Records acycloid axioms (Section 3), Proposition 7.4 (|E| >= 5), Tamura's 5-element non-matroidal acycloid C_0 and its five circuits in Proposition 7.7 (p. 262), and Reference [48] (p. 265: A. Tamura, private communication, 1985). Read in full from the 32-page EMS Press PDF.
- **Kolja Knauer, Tilen Marc**, *"On tope graphs of complexes of oriented matroids"* ([arXiv:1701.05525](https://arxiv.org/abs/1701.05525), [doi:10.1007/s00454-019-00111-z](https://doi.org/10.1007/s00454-019-00111-z)) — Discrete Comput. Geom. 63 (2020), 377-417 (arXiv:1701.05525v3). Defines the minimal excluded partial-cube minor family Q^- = {Q_n^{-*}, Q_n^{--}(m)} in Section 5 (p. 21), matching the explicit minor Q_N^{--}(N) proved inside T_{W(n, m)}. Read in full from arXiv v3.
- **Ilda P. F. da Silva**, *"Axioms for maximal vectors of an oriented matroid: a combinatorial characterization of the regions determined by an arrangement of pseudohyperplanes"* ([doi:10.1016/0195-6698(95](https://doi.org/10.1016/0195-6698(95)) — European J. Combin. 16 (1995), 125-145 (zbMATH 0824.52018). Background reference for the potential-sweep characterization of oriented-matroid tope sets motivating claim6_dasilva_potential_not_sweep, used only as collected in Padrol and Philippe (2024, Corollary 7.20) [unread; to check].

## Provenance and Review Status

Generated and checked by AI systems built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
