# Padrol–Philippe Question 7.21 Answered No in Every Rank r >= 4: Window Sweep Acycloids W(n, m)

Pure core Lean 4 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sweep-acycloids-not-oriented-matroids
- **Repository:** https://github.com/mathdiscoveries/sweep-acycloids-not-oriented-matroids
- **License:** Apache-2.0

## Mathematical Scope

This package proves **8 of 11 main results of the companion paper (73%) plus Lemma 6 (9 compared Lean theorems covering 58 of 58 public declarations in `Verify.lean`) in pure core Lean 4** (zero Mathlib imports, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only), while 3 main results rely on written literature transfers from Padrol and Philippe (*Combinatorica* 44, 2024, Theorem 7.15, Theorem 7.19, and Corollary 7.20). Together these answer Question 7.21 of Padrol and Philippe (*Combinatorica* 44, 2024, arXiv:2102.06134v3) in the negative in every VC-dimension rank $r \ge 4$ via the window sweep acycloids $W(n, m)$ ($n \ge 6$, $3 \le m \le n/2$). For $m \le 2$ ($n \ge 4$), $W(n, m)$ is proved realizable over every linearly ordered commutative ring with $0 < 1$. The rank-3 case remains open.

## Build and Check

```bash
lake build
```

Verify axioms across all 58 public declarations:

```bash
lake env lean SweepAcycloid/Verify.lean
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
