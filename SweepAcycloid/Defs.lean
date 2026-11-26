/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

/-!
# Core Definitions for `SweepAcycloid`

Byte-for-byte identical definitions to `SweepAcycloid.Spec` so the Lean 4 kernel `Expr`
Comparator verifies exact definitional identity across every transitive constant.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Core Permutations, Pairs, Sign Vectors, and Window Sets -/

/-- A permutation of `Fin n` viewed as a word `[σ(0), ..., σ(n - 1)]`, carrying its
explicit inverse `inv` (`inv a` is the 0-based position of letter `a`). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ i : Fin n, inv (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (inv i) = i

/-- An ordered pair `(i, j)` with `0 ≤ i < j < n`, forming the ground set `E_n`. -/
structure Pair (n : Nat) where
  fst : Fin n
  snd : Fin n
  lt : fst.val < snd.val

/-- An explicit bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  inv : β → α
  left_inv : ∀ a : α, inv (toFun a) = a
  right_inv : ∀ b : β, toFun (inv b) = b

/-- Signs `-, 0, +` of covectors and topes. -/
inductive Sign where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Sign negation `-s`. -/
def Sign.negate : Sign → Sign
  | Sign.neg => Sign.pos
  | Sign.zero => Sign.zero
  | Sign.pos => Sign.neg

/-- Conformal sign composition `a ∘ b`: keeps `a` if nonzero, otherwise `b`. -/
def Sign.comp : Sign → Sign → Sign
  | Sign.zero, b => b
  | a, _ => a

/-- Map (5) of Padrol–Philippe: `signVec σ (i, j) = +` iff `i` precedes `j` in word `σ`. -/
def signVec {n : Nat} (σ : Perm n) (e : Pair n) : Sign :=
  if σ.inv e.fst < σ.inv e.snd then Sign.pos else Sign.neg

/-- The window set `W(n, m)` in 0-based indexing: the distinguished letter `x`
with `x.val + 1 = n` (letter `n` in 1-based indexing) stands at 0-based position `p`
satisfying `m ≤ p + 1` and `p + m ≤ n` (equivalently `m ≤ p + 1 ≤ n + 1 - m`). -/
def InWindow (n m : Nat) (σ : Perm n) : Prop :=
  ∀ x : Fin n, x.val + 1 = n → m ≤ (σ.inv x).val + 1 ∧ (σ.inv x).val + m ≤ n

/-- `τ` is the word reversal of `σ`: `τ(i) = σ(j)` whenever `i + j + 1 = n`. -/
def IsReverse {n : Nat} (σ τ : Perm n) : Prop :=
  ∀ i j : Fin n, i.val + j.val + 1 = n → τ.toFun i = σ.toFun j

/-! ### Adjacent Transpositions, Walks, Inversion Distance, and Shattering -/

/-- `τ` is obtained from `σ` by swapping two adjacent positions `k` and `k + 1`. -/
def IsAdjSwap {n : Nat} (σ τ : Perm n) : Prop :=
  ∃ k : Nat, ∃ hk : k + 1 < n,
    τ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ = σ.toFun ⟨k + 1, hk⟩ ∧
    τ.toFun ⟨k + 1, hk⟩ = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ∧
    ∀ i : Fin n, i.val ≠ k → i.val ≠ k + 1 → τ.toFun i = σ.toFun i

/-- An adjacent-transposition walk of length `L` from `σ` to `τ` staying inside `S`. -/
inductive WalkIn {n : Nat} (S : Perm n → Prop) : Nat → Perm n → Perm n → Prop where
  | nil {σ : Perm n} : S σ → WalkIn S 0 σ σ
  | cons {L : Nat} {σ μ τ : Perm n} :
      S σ → IsAdjSwap σ μ → WalkIn S L μ τ → WalkIn S (L + 1) σ τ

/-- Finite sum of `f : Fin k → Nat` (defined recursively without `Nat.sub`). -/
def sumFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
      f ⟨k, Nat.lt_succ_self k⟩ +
        sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- Inversion (Hamming) distance between `σ` and `τ`: number of pairs `i < j`
on which `signVec σ` and `signVec τ` disagree. -/
def invDist {n : Nat} (σ τ : Perm n) : Nat :=
  sumFin n (fun i =>
    sumFin n (fun j =>
      if h : i.val < j.val then
        if signVec σ ⟨i, j, h⟩ ≠ signVec τ ⟨i, j, h⟩ then 1 else 0
      else 0))

/-- A family `P : Fin k → Pair n` of pairs is shattered by `S` if every `Bool` sign pattern
on `Fin k` is realized by `signVec σ` for some `σ ∈ S`. -/
def IsShattered {n k : Nat} (S : Perm n → Prop) (P : Fin k → Pair n) : Prop :=
  ∀ pattern : Fin k → Bool, ∃ σ : Perm n, S σ ∧
    ∀ r : Fin k, (signVec σ (P r) = Sign.pos) ↔ pattern r = true

/-! ### Oriented Matroids, Topes, Restriction, and Contraction -/

/-- Conformal partial order `X ≤ Y`: every nonzero entry of `X` equals that of `Y`. -/
def Conforms {E : Type} (X Y : E → Sign) : Prop :=
  ∀ e : E, X e = Sign.zero ∨ X e = Y e

/-- Full support: no zero entries. -/
def IsFullSupport {E : Type} (X : E → Sign) : Prop :=
  ∀ e : E, X e ≠ Sign.zero

/-- Oriented matroid covector axioms `(V0)–(V3)` (Padrol–Philippe Definition 3.1). -/
def IsOrientedMatroid {E : Type} (L : (E → Sign) → Prop) : Prop :=
  L (fun _ => Sign.zero) ∧
  (∀ X : E → Sign, L X → L (fun e => (X e).negate)) ∧
  (∀ X Y : E → Sign, L X → L Y → L (fun e => (X e).comp (Y e))) ∧
  (∀ X Y : E → Sign, L X → L Y → ∀ e : E, X e = Sign.pos → Y e = Sign.neg →
    ∃ Z : E → Sign, L Z ∧ Z e = Sign.zero ∧
      ∀ f : E, ¬ (X f = Sign.pos ∧ Y f = Sign.neg) →
        ¬ (X f = Sign.neg ∧ Y f = Sign.pos) → Z f = (X f).comp (Y f))

/-- A tope of `L` is a maximal covector under the conformal partial order. -/
def IsTope {E : Type} (L : (E → Sign) → Prop) (T : E → Sign) : Prop :=
  L T ∧ ∀ U : E → Sign, L U → Conforms T U → U = T

/-- Restriction `L|_ι = {X ∘ ι : X ∈ L}` along a map `ι : F → E`. -/
def RestrictOM {E F : Type} (L : (E → Sign) → Prop) (ι : F → E) (Y : F → Sign) : Prop :=
  ∃ X : E → Sign, L X ∧ ∀ f : F, Y f = X (ι f)

/-- Contraction `L / e = {X|_{E \ {e}} : X ∈ L, X(e) = 0}`. -/
def ContractOM {E : Type} (L : (E → Sign) → Prop) (e : E)
    (Y : {f : E // f ≠ e} → Sign) : Prop :=
  ∃ X : E → Sign, L X ∧ X e = Sign.zero ∧ ∀ f : {f : E // f ≠ e}, Y f = X f.val

/-- Extending a vector on `{f // f ≠ e}` by assigning sign `s` at `e`. -/
def extendAt {E : Type} [DecidableEq E] (e : E) (s : Sign)
    (Y : {f : E // f ≠ e} → Sign) (f : E) : Sign :=
  if h : f = e then s else Y ⟨f, h⟩

/-- The sign-vector set `T_S = {signVec σ : σ ∈ S}` on `Pair n`. -/
def TopeSet {n : Nat} (S : Perm n → Prop) (T : Pair n → Sign) : Prop :=
  ∃ σ : Perm n, S σ ∧ T = signVec σ

/-- Two-element parallel oriented matroid `{00, ++, --}` on `Fin 2`. -/
def parallelOM2 (X : Fin 2 → Sign) : Prop :=
  (X ⟨0, Nat.zero_lt_succ 1⟩ = Sign.zero ∧ X ⟨1, Nat.lt_succ_self 1⟩ = Sign.zero) ∨
  (X ⟨0, Nat.zero_lt_succ 1⟩ = Sign.pos ∧ X ⟨1, Nat.lt_succ_self 1⟩ = Sign.pos) ∨
  (X ⟨0, Nat.zero_lt_succ 1⟩ = Sign.neg ∧ X ⟨1, Nat.lt_succ_self 1⟩ = Sign.neg)

/-! ### Sweeps, Potential Sweeps (da Silva), and Tamura's `C_0` -/

/-- `σ` refines the ordered partition given by block-rank function `blk : Fin n → Nat`. -/
def RefinesPartition {n : Nat} (σ : Perm n) (blk : Fin n → Nat) : Prop :=
  ∀ i j : Fin n, blk i < blk j → σ.inv i < σ.inv j

/-- `τ` equals the partition composition `I ∘ σ` (blocks ordered by `blk`, ties broken by `σ`). -/
def IsPartitionComp {n : Nat} (blk : Fin n → Nat) (σ τ : Perm n) : Prop :=
  ∀ i j : Fin n, τ.inv i < τ.inv j ↔
    (blk i < blk j ∨ (blk i = blk j ∧ σ.inv i < σ.inv j))

/-- `blk` is a sweep of `S`: `I ∘ σ ∈ S` for every `σ ∈ S`. -/
def IsSweep {n : Nat} (S : Perm n → Prop) (blk : Fin n → Nat) : Prop :=
  ∀ σ : Perm n, S σ → ∃ τ : Perm n, IsPartitionComp blk σ τ ∧ S τ

/-- `blk` is a potential sweep of `S`: refined by some `σ ∈ S`, and `I ∘ rev(σ) ∈ S`
for every `σ ∈ S` refining `blk`. -/
def IsPotentialSweep {n : Nat} (S : Perm n → Prop) (blk : Fin n → Nat) : Prop :=
  (∃ σ : Perm n, S σ ∧ RefinesPartition σ blk) ∧
  (∀ σ ρ : Perm n, S σ → RefinesPartition σ blk → IsReverse σ ρ →
    ∃ τ : Perm n, IsPartitionComp blk ρ τ ∧ S τ)

/-- The da Silva ordered partition `I_0 = ({0}, {2, ..., n - 1}, {1})`. -/
def daSilvaBlock {n : Nat} (i : Fin n) : Nat :=
  if i.val = 0 then 0 else if i.val = 1 then 2 else 1

/-- The five circuits of Tamura's non-matroidal acycloid `C_0` (Handa 1993, Prop. 7.7 [to check]):
`0+-++`, `+0-++`, `++0++`, `++-0+`, `++-+0`. -/
def tamuraC0Circuit (c i : Fin 5) : Sign :=
  if i = c then Sign.zero else if i.val = 2 then Sign.neg else Sign.pos

/-- Full-support sign vectors `v` to which none of the signed circuits of Tamura's `C_0` conforms. -/
def IsTamuraC0Tope (v : Fin 5 → Sign) : Prop :=
  IsFullSupport v ∧
  ∀ c : Fin 5, ¬ Conforms (tamuraC0Circuit c) v ∧
    ¬ Conforms (fun i => (tamuraC0Circuit c i).negate) v

/-- Reorienting a 5-element sign vector on coordinate `2` (1-based element `3`). -/
def reorientAt2 (v : Fin 5 → Sign) (i : Fin 5) : Sign :=
  if i.val = 2 then (v i).negate else v i

/-- The five star pairs `(i, 5)` (`i < 5`) in `Pair 6`. -/
def starPair6 (i : Fin 5) : Pair 6 :=
  ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 5)⟩, ⟨5, Nat.lt_succ_self 5⟩, i.isLt⟩

/-! ### Linearly Ordered Commutative Rings and Point-Configuration Realizability -/

/-- A linearly ordered commutative ring with `0 < 1` (encompassing `ℤ`, `ℚ`, and `ℝ`). -/
structure LinearOrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ a b c : R, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ a b c : R, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)

/-- Finite sum in a linearly ordered commutative ring `R`. -/
def sumFinR {R : Type} (ord : LinearOrderedCommRing R) : (d : Nat) → (Fin d → R) → R
  | 0, _ => ord.zero
  | d + 1, f =>
      ord.add (f ⟨d, Nat.lt_succ_self d⟩)
        (sumFinR ord d (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self d)⟩))

/-- Inner product `⟨u, v⟩` in `R^d`. -/
def dotProd {R : Type} (ord : LinearOrderedCommRing R) {d : Nat}
    (u v : Fin d → R) : R :=
  sumFinR ord d (fun r => ord.mul (u r) (v r))

/-- `σ` is the sweep permutation of point configuration `P : Fin n → Fin d → R`
in direction `u : Fin d → R` (strict ordering of inner products, hence automatically generic). -/
def IsSweepOrder {R : Type} (ord : LinearOrderedCommRing R) {n d : Nat}
    (P : Fin n → Fin d → R) (u : Fin d → R) (σ : Perm n) : Prop :=
  ∀ i j : Fin n, σ.inv i < σ.inv j ↔ ord.lt (dotProd ord u (P i)) (dotProd ord u (P j))

end SweepAcycloid
