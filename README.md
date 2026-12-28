# Padrol–Philippe (Combinatorica 2024) Question 7.21 Answered No in Every Rank r >= 4: Window Sweep Acycloids W(n, m)

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sweep-acycloids-not-oriented-matroids
- **Repository:** https://github.com/mathdiscoveries/sweep-acycloids-not-oriented-matroids
- **License:** Apache-2.0 (`LICENSE`)

## Mathematical Scope

This package proves **14 of 14 main results of the companion paper (100%) · 14 of 14 abstract claims (100%) · 2 supporting lemmas (16 of 16 numbered claims compared in `Challenge.lean` / `comparator.json`)**, with **72 named implementation theorems, lemmas, and examples** explicitly axiom-queried in `SweepAcycloid/Verify.lean`, in pure core Lean 4 (Lean `v4.35.0`, zero Mathlib imports; zero `sorry`, zero `native_decide`, and standard axioms `propext`, `Classical.choice`, `Quot.sound` only in `Solution.lean` and the audited implementation library, while `Challenge.lean` intentionally holds 16 Palomar Comparator `sorry` placeholders).

For integers $m \ge 1$ and $2m \le n$, the window set $W(n, m)$ consists of all permutations of $[n]$ in which letter $n$ has at least $m - 1$ letters on each side. Together, the 16 compared theorems establish:

1. **Theorem 1 (`claim_q721_direct_all_ranks_ge_4`):** For every rank $r \ge 4$, $W(r + 2, 3)$ is a simple allowable graph of permutations, $T_{W(r + 2, 3)}$ is a simple acycloid and a sweep acycloid of VC dimension $r$, and no oriented matroid has $T_{W(r + 2, 3)}$ as its tope set, answering Question 7.21 of Padrol and Philippe (*Combinatorica* 44, 2024, arXiv:2102.06134v3; Philippe 2024, Question 3.7.21) in the negative in every rank $r \ge 4$.
2. **Structure & Counting (`claim1_reversal_and_bijection`, `claim_window_cardinality`, `claim2_isometric_simple_sweep_acycloid`, `claim_simple_allowable_graph_and_sweep_acycloid`):** Reversal closure, explicit bijection with $\operatorname{Fin}(n - 2m + 2) \times S_{n - 1}$, exact cardinality $(n - 2m + 2)(n - 1)!$, geodesic adjacent-swap walks matching inversion distance, isolated flips on every pair, simple allowable graph, and simple sweep acycloid properties.
3. **VC Dimension & Shattered Complex (`claim_shattered_characterization`, `claim3_vc_dimension_eq`, `claim_vc_m1`, `claim_shattered_not_matroid`):** Exact characterization of shattered pair families (forests whose component of letter $n$ has size $\le n - m + 1$), $\operatorname{VC}(T_{W(n, m)}) = n - 2$ for $2 \le m \le n/2$, $\operatorname{VC}(T_{W(n, 1)}) = n - 1$, and failure of matroid augmentation `(I3)` for $3 \le m \le n/2$.
4. **Non-Matroidality & Minor Obstructions (`claim4_restriction_and_repaired_contraction`, `claim_exists_tope_fin`, `claim5_not_oriented_matroid`, `claim6_dasilva_potential_not_sweep`, `claim_knauer_marc_minor`, `claim7_tamura_c0_band63`):** Unconditional covector minor closure of oriented matroids under restriction and contraction, together with the restriction and repaired contraction tope equivalences (each assuming every original tope has full support, plus tope existence for restriction and a common vector with both signed extensions as topes for contraction) and the 2-element parallel counterexample, finite-ground-set tope existence, non-matroidality of $T_{W(n, m)}$ for $3 \le m \le n/2$, da Silva potential sweep witness, explicit Knauer–Marc excluded partial-cube minor $Q_{n - 2m + 4}^{--}(n - 2m + 4)$, and identification of the $W(6, 3)$ star restriction with Tamura's 5-element acycloid $C_0$ (Handa 1993, Proposition 7.7) up to reorienting coordinate 3 (1-based; `reorientAt2` in Lean, 0-based coordinate 2).
5. **Realizability (`claim8_realizable_m1_m2`):** Exact realizability of $W(n, 1)$ in $R^{n - 1}$ (the $m = 1$ case is Padrol and Philippe 2024, Section 2.2.1) and $W(n, 2)$ in $R^{n - 2}$ over every linearly ordered commutative ring $R$ with $0 < 1$ ($n \ge 4$).

**Honest scope notes:** `IsSweepAcycloid` formalizes the tope reading of Padrol–Philippe Definition 7.13(i) (the reading used in Padrol–Philippe's proof of Theorem 7.15), while extension of clause (i) from topes to all covectors (faces) is cited from Padrol–Philippe Section 7.4 and Lemma 7.17 rather than formalized. The standard oriented-matroid minor-closure and finite tope-existence facts in Lemmas 15–16 are proved directly from the covector axioms `(V0)–(V3)` as folklore background, whereas Proposition 12 (`claim_vc_m1`, the $m = 1$ VC dimension $n - 1$ of $T_{W(n, 1)} = T_{S_n}$, known in the literature as the braid-arrangement / graphic $K_n$ oriented-matroid tope set) is proved via the shattered-forest characterization and an edge-count bound on $n$-vertex forests. The rank-3 case of Question 7.21 remains open.

## Build and Check

Packaging note: to satisfy Palomar's `Challenge.lean` / `Solution.lean` Comparator layout without changing any mathematical statement, `SweepAcycloid/*.lean` declare all 16 compared theorems directly, `Solution.lean` re-exports `SweepAcycloid`, `SweepAcycloid/Verify.lean` imports `SweepAcycloid`, and `unorderedPair` and `claim_knauer_marc_minor` in `SweepAcycloid/Draft2Upgrades.lean` use explicit pure term-mode kernel proofs matching `Challenge.lean`.

```bash
lake build
```

Verify axioms across all 72 public theorems and lemmas explicitly listed in `SweepAcycloid/Verify.lean` and run hypothesis-satisfiability / definition sanity tests:

```bash
lake env lean SweepAcycloid/Verify.lean
lake env lean SweepAcycloid/Sanity.lean
```

When the external Palomar Comparator tool (not declared in `lakefile.toml`; invoked automatically by the Palomar submission pipeline) is installed in the Lean environment, compare `Challenge.lean` against `Solution.lean` on all 16 compared theorems:

```bash
lake comparator --config comparator.json
```

## Prior Work and Antecedents

- **Arnau Padrol and Eva Philippe**, *"Sweeps, polytopes, oriented matroids, and allowable graphs of permutations"* (`doi:10.1007/s00493-023-00062-3`) — Combinatorica 44 (2024), 63-123 (arXiv:2102.06134v3). Asks Question 7.21 and defines simple allowable graphs (Def. 7.5), acycloids (Def. 7.10), and sweep acycloids (Def. 7.13); proves Theorem 7.15, Lemma 7.17, Theorem 7.19, and Corollary 7.20. Theorem 22(a) (claim8_realizable_m1_m2, m = 1) proves realizability of T_{S_n} by constructing the standard-simplex configuration in its proof (matching the standard-simplex instance of the broader Section 2.2.1 example for arbitrary affinely independent points, without quantifying over arbitrary affinely independent configurations in its compared statement). Theorem 9 (claim_simple_allowable_graph_and_sweep_acycloid) independently proves, for the full admissible family Pi = W(n, m), the conclusion of Theorem 7.15 (first claim) under the tope reading of Definition 7.13(i); Theorem 1(b) (claim_q721_direct_all_ranks_ge_4) establishes that sweep-acycloid conclusion specifically for W(r + 2, 3). Read in full from arXiv v3.
- **Folklore**, *"Standard oriented-matroid minor closure, finite tope existence, and braid-arrangement rank"* — Lemma 15(a)-(b) (claim4_restriction_and_repaired_contraction, closure of the covector axioms (V0)-(V3) under restriction and contraction), Lemma 16 (claim_exists_tope_fin, existence of a tope on a finite ground set), and Proposition 12 (claim_vc_m1, VC dimension n - 1 of T_{S_n}, the tope set of the braid / graphic K_n oriented matroid) independently prove standard textbook facts of oriented-matroid theory.
- **Eva Philippe**, *"Geometric realizations using regular subdivisions: construction of many polytopes, sweep polytopes, s-permutahedra"* (`http://hdl.handle.net/2445/217199`) — PhD thesis, Universitat de Barcelona and Sorbonne Université (2024). Records the same open problem as Question 3.7.21 (Section 3.7.4, pp. 125-127). Read in full from Universitat de Barcelona CC-BY-4.0 PDF.
- **Keiichi Handa**, *"Topes of oriented matroids and related structures"* (`doi:10.2977/prims/1195167272`) — Publ. Res. Inst. Math. Sci. 29 (1993), 235-266 (zbMATH 0777.05039). Records acycloid axioms (Section 3), Proposition 7.4 (|E| >= 5), Tamura's 5-element non-matroidal acycloid C_0 and its five circuits in Proposition 7.7 (p. 262), and Reference [48] (p. 265: A. Tamura, private communication, 1985). Read in full from the 32-page EMS Press PDF.
- **Kolja Knauer and Tilen Marc**, *"On tope graphs of complexes of oriented matroids"* (`doi:10.1007/s00454-019-00111-z`) — Discrete Comput. Geom. 63 (2020), 377-417 (arXiv:1701.05525v3). Defines the minimal excluded partial-cube minor family Q^- = {Q_n^{-*}, Q_n^{--}(m)} in Section 5 (p. 21), matching the explicit minor Q_N^{--}(N) proved inside T_{W(n, m)}. Read in full from arXiv v3.
- **Matthew Dyer and Weijia Wang**, *"A characterization of simplicial oriented geometries as groupoids with root systems"* (`https://arxiv.org/abs/1910.06665`, 2019) — Abstract read only; full text not read. Translates Handa's characterization of oriented matroids among acycloids into groupoids with root systems; does not treat sweep acycloids.
- **Jan Kynčl and Jan Soukup**, *"Sweeping and shelling sequences of point sets"* (`https://arxiv.org/abs/2612.07909`, 2026) — Full text searched in prior-work log. Studies sweeping and shelling sequences of planar point sets; does not treat acycloids or Padrol–Philippe Question 7.21.
- **I. P. F. da Silva**, *"Axioms for maximal vectors of an oriented matroid: a combinatorial characterization of the regions determined by an arrangement of pseudohyperplanes"* (`https://doi.org/10.1016/0195-6698(95)90052-7`, *European J. Combin.* 16, 1995, 125–145) — Full text not read (zbMATH Zbl 0824.52018). Source of the potential-sweep characterization of oriented-matroid tope sets used via Padrol and Philippe (2024), Corollary 7.20.
- **K. Fukuda and K. Handa**, *"Antipodal graphs and oriented matroids"* (`https://doi.org/10.1016/0012-365X(93)90159-Q`, *Discrete Math.* 111, 1993, 245–256) — Full text not read (zbMATH Zbl 0782.05069). Characterizes rank-$\le 3$ oriented-matroid tope graphs as antipodal planar partial cubes; cited as attributed in Handa (1993, Theorem 3.7, p. 245) for context on the open rank-3 case.
- **A. Björner, M. Las Vergnas, B. Sturmfels, N. White, and G. M. Ziegler**, *"Oriented Matroids"* (`https://doi.org/10.1017/CBO9780511586507`, 2nd ed., Cambridge University Press, 1999) — Full text not read (print monograph; bibliographic record checked only). Standard reference monograph for oriented-matroid theory; the standard oriented-matroid facts in Lemmas 15–16 and Proposition 12 are proved self-contained in pure core Lean 4.
- Tilen Marc, "Fibers of oriented matroids, gated amalgams, and Coxeter groups" ([arXiv:2612.26393](https://arxiv.org/abs/2612.26393)).
- **Eva Philippe**, *"Geometric realizations using regular subdivisions: construction of many polytopes, sweep polytopes, s-permutahedra"* ([doi:10.70675/a351859az0723z49a4zab6az34bdcb3accc9](https://doi.org/10.70675/a351859az0723z49a4zab6az34bdcb3accc9))

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review are pending submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
