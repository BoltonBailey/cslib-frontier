/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Grothendieck.FactorNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Gates over Rank-1 Boolean Indicators (`THR_W ∘ Rank-1`)

Defines real- and integer-weight threshold gates over rank-1 Boolean indicators
(`Cslib.Communication.RealThrOfRankOneGate`, `Cslib.Communication.IntThrOfRankOneGate`) and
proves discrepancy, mod-2 inner product `IP_n`, and `GF(2)` quadratic-form cut-rank lower bounds on
their `ℓ₁` weights via `Cslib.Communication.HasFactorNorm`.

## Main definitions

- `Cslib.Communication.RealThrOfRankOneGate`: real-weight `THR_W ∘ (Rank-1)` gate with margin.
- `Cslib.Communication.IntThrOfRankOneGate`: integer-weight `THR_W ∘ (Rank-1)` gate.

## Main results

- `Cslib.Communication.IntThrOfRankOneGate.two_pow_le_weightL1_sq_dotProduct`
- `Cslib.Communication.IntThrOfRankOneGate.two_pow_cutRank_le_weightL1_sq_quadForm`
-/

namespace Cslib.Communication

open scoped BigOperators Matrix
open Cslib
open Cslib.ForMathlib.Matrix (krivineConstant)

public section

/-! ### Unbounded-Fanin `THR_W ∘ (Rank-1)` Gates and Lower Bounds -/

/-- Any weighted sum of rank-1 Boolean indicator matrices
`(x, y) ↦ ∑ k, if a k x && b k y then c k else 0`
admits a factorization with norm at most `∑ k, |c k|`. -/
theorem hasFactorNorm_sum_rankOne {X Y : Type*} {m : ℕ}
    (c : Fin m → ℝ) (a : Fin m → X → Bool) (b : Fin m → Y → Bool) :
    HasFactorNorm (∑ k : Fin m, |c k|)
      (Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0) := by
  have hterm : ∀ k : Fin m,
      HasFactorNorm |c k| (Matrix.of fun x y => if a k x && b k y then c k else 0) := by
    intro k
    have h := HasFactorNorm.rankOne zero_le_one (abs_nonneg (c k))
      (fun x : X => if a k x then (1 : ℝ) else 0)
      (fun y : Y => if b k y then c k else 0)
      (fun x => by cases a k x <;> norm_num)
      (fun y => by cases b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_zero,
        abs_nonneg, le_rfl])
    have heq : Matrix.of (fun x y => (if a k x then (1 : ℝ) else 0) * (if b k y then c k else 0)) =
        Matrix.of (fun x y => if a k x && b k y then c k else 0) := by
      ext x y
      simp only [Matrix.of_apply]
      cases a k x <;> cases b k y <;> simp
    simpa only [one_mul, heq] using h
  have hsum := HasFactorNorm.finset_sum Finset.univ (fun k => |c k|)
    (fun k => Matrix.of fun x y => if a k x && b k y then c k else 0) (fun k _ => hterm k)
  have hM : (∑ k : Fin m, Matrix.of fun x y => if a k x && b k y then c k else 0) =
      Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply]
  rwa [hM] at hsum

/-- Any affine combination of rank-1 Boolean indicator matrices
`(x, y) ↦ c₀ + ∑ k, if a k x && b k y then c k else 0`
admits a factorization with norm at most `|c₀| + ∑ k, |c k|`. -/
theorem hasFactorNorm_rankOneLinearComb {X Y : Type*} {m : ℕ}
    (c₀ : ℝ) (c : Fin m → ℝ) (a : Fin m → X → Bool) (b : Fin m → Y → Bool) :
    HasFactorNorm (|c₀| + ∑ k : Fin m, |c k|)
      (Matrix.of fun x y =>
        c₀ + ∑ k : Fin m, if a k x && b k y then c k else 0) := by
  have h := (HasFactorNorm.const (X := X) (Y := Y) c₀).add (hasFactorNorm_sum_rankOne c a b)
  have hM : (Matrix.of fun (_ : X) (_ : Y) => c₀) +
      (Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0) =
      Matrix.of fun x y => c₀ + ∑ k : Fin m, if a k x && b k y then c k else 0 := by
    ext x y
    rfl
  rwa [hM] at h

/-- An unbounded-fanin real-weight threshold gate over rank-1 Boolean functions
`(x, y) ↦ a k x && b k y`. -/
structure RealThrOfRankOneGate (X Y : Type*) where
  /-- Number of rank-1 terms feeding into the threshold gate. -/
  fanin : ℕ
  /-- Real weights on the rank-1 terms. -/
  w : Fin fanin → ℝ
  /-- Real threshold. -/
  θ : ℝ
  /-- Alice-side Boolean indicators of the rank-1 terms. -/
  a : Fin fanin → X → Bool
  /-- Bob-side Boolean indicators of the rank-1 terms. -/
  b : Fin fanin → Y → Bool

namespace RealThrOfRankOneGate

/-- Raw real weighted sum evaluated by `g` on `(x, y)`. -/
@[expose] def weightedSum {X Y : Type*} (g : RealThrOfRankOneGate X Y) (x : X) (y : Y) : ℝ :=
  ∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0

open scoped Classical in
/-- Boolean function computed by `g`: `true` iff `θ ≤ weightedSum x y`. -/
@[expose] noncomputable def eval {X Y : Type*} (g : RealThrOfRankOneGate X Y)
    (x : X) (y : Y) : Bool :=
  decide (g.θ ≤ g.weightedSum x y)

/-- Total `ℓ₁` weight `|θ| + ∑_k |w_k|` governing the factorization norm of `g`. -/
@[expose] def weightL1 {X Y : Type*} (g : RealThrOfRankOneGate X Y) : ℝ :=
  |g.θ| + ∑ k : Fin g.fanin, |g.w k|

/-- Explicit margin matrix `(x, y) ↦ θ - weightedSum x y`. -/
@[expose] def marginMatrix {X Y : Type*} (g : RealThrOfRankOneGate X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => g.θ - g.weightedSum x y

/-- `g` has margin `α` if `α ≤ (θ - weightedSum x y) * signMatrix ℝ g.eval x y` everywhere. -/
@[expose] def HasMargin {X Y : Type*} (g : RealThrOfRankOneGate X Y) (α : ℝ) : Prop :=
  ∀ (x : X) (y : Y), α ≤ g.marginMatrix x y * signMatrix ℝ g.eval x y

/-- Margin `α` is equivalent to `weightedSum x y - θ ≥ α` on `true` inputs and
`θ - weightedSum x y ≥ α` on `false` inputs. -/
theorem hasMargin_iff {X Y : Type*} (g : RealThrOfRankOneGate X Y) (α : ℝ) :
    g.HasMargin α ↔
      ∀ (x : X) (y : Y),
        (g.θ ≤ g.weightedSum x y → α ≤ g.weightedSum x y - g.θ) ∧
        (g.weightedSum x y < g.θ → α ≤ g.θ - g.weightedSum x y) := by
  classical
  have hprod : ∀ x y, g.marginMatrix x y * signMatrix ℝ g.eval x y =
      if g.θ ≤ g.weightedSum x y then g.weightedSum x y - g.θ else g.θ - g.weightedSum x y := by
    intro x y
    rw [marginMatrix, Matrix.of_apply, signMatrix_apply]
    dsimp only [eval]
    by_cases h : g.θ ≤ g.weightedSum x y
    · simp only [h, decide_true, ↓reduceIte]
      ring
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one]
  constructor
  · intro h x y
    have hxy := h x y
    rw [hprod] at hxy
    exact ⟨fun hge => by simpa only [hge, ↓reduceIte] using hxy,
      fun hlt => by simpa only [not_le.mpr hlt, ↓reduceIte] using hxy⟩
  · intro h x y
    rw [hprod]
    split_ifs with hge
    · exact (h x y).1 hge
    · exact (h x y).2 (lt_of_not_ge hge)

/-- Explicit factorization norm bound `γ₂(g.marginMatrix) ≤ g.weightL1`. -/
theorem hasFactorNorm_marginMatrix {X Y : Type*} (g : RealThrOfRankOneGate X Y) :
    HasFactorNorm g.weightL1 g.marginMatrix := by
  have hbase := hasFactorNorm_rankOneLinearComb g.θ (fun k => -g.w k) g.a g.b
  have hB : |g.θ| + ∑ k : Fin g.fanin, |-g.w k| = g.weightL1 := by
    dsimp only [weightL1]
    congr 1
    exact Finset.sum_congr rfl fun k _ => abs_neg (g.w k)
  have hM :
      Matrix.of (fun x y => g.θ + ∑ k : Fin g.fanin, if g.a k x && g.b k y then -g.w k else 0) =
        g.marginMatrix := by
    ext x y
    simp only [Matrix.of_apply, marginMatrix, weightedSum]
    have hsum :
        (∑ k : Fin g.fanin, if g.a k x && g.b k y then -g.w k else 0) =
          -(∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_zero]
    rw [hsum]
    ring
  rwa [hB, hM] at hbase

/-- Unconditional discrepancy lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α`: `α ≤ 4 * K_G * g.weightL1 * discrepancy ν g.eval`. -/
theorem margin_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (g : RealThrOfRankOneGate X Y) {α : ℝ} (hα : g.HasMargin α) :
    α ≤ 4 * krivineConstant * g.weightL1 * discrepancy ν g.eval :=
  margin_le_four_mul_krivineConstant_mul_discrepancy ν g.eval g.marginMatrix g.weightL1 α
    g.hasFactorNorm_marginMatrix hα

/-- Unconditional one-sided `IP_n` lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α`: `α * √(2 ^ |ι|) ≤ g.weightL1`. -/
theorem margin_mul_sqrt_two_pow_le_weightL1_dotProduct
    {ι : Type*} [Fintype ι] (g : RealThrOfRankOneGate (ι → Bool) (ι → Bool))
    {α : ℝ} (hα : g.HasMargin α)
    (hcomp : ∀ (x y : ι → Bool), g.eval x y = (x ⬝ᵥ y)) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ g.weightL1 :=
  g.hasFactorNorm_marginMatrix.mul_sqrt_two_pow_le_of_dotProduct fun x y => by
    simpa only [signMatrix_apply, hcomp x y] using hα x y

open scoped Classical in
/-- Unconditional one-sided cut-rank lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α` computing `BitString.quadForm Q` across a cut `(X, Xᶜ)`. -/
theorem margin_mul_sqrt_two_pow_cutRank_le_weightL1_quadForm
    {ι : Type*} [Fintype ι] (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (g : RealThrOfRankOneGate (↥X → Bool) (↥Xᶜ → Bool))
    {α : ℝ} (hα : g.HasMargin α)
    (hcomp : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      g.eval a b =
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) :
    α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ g.weightL1 :=
  g.hasFactorNorm_marginMatrix.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X fun a b => by
    simpa only [signMatrix_apply, hcomp a b] using hα a b

end RealThrOfRankOneGate

/-- An unbounded-fanin integer-weight threshold gate over rank-1 Boolean functions
`(x, y) ↦ a k x && b k y`. -/
structure IntThrOfRankOneGate (X Y : Type*) where
  /-- Number of rank-1 terms feeding into the threshold gate. -/
  fanin : ℕ
  /-- Integer weights on the rank-1 terms. -/
  w : Fin fanin → ℤ
  /-- Integer threshold. -/
  θ : ℤ
  /-- Alice-side Boolean indicators of the rank-1 terms. -/
  a : Fin fanin → X → Bool
  /-- Bob-side Boolean indicators of the rank-1 terms. -/
  b : Fin fanin → Y → Bool

namespace IntThrOfRankOneGate

/-- Raw integer weighted sum evaluated by `g` on `(x, y)`. -/
@[expose] def weightedSum {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) : ℤ :=
  ∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0

/-- Boolean function computed by `g`: `true` iff `θ ≤ weightedSum x y`. -/
@[expose] def eval {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) : Bool :=
  decide (g.θ ≤ g.weightedSum x y)

/-- Total `ℓ₁` weight `|2θ - 1| + 2 ∑_k |w_k|` governing the margin-1 factorization norm of `g`. -/
@[expose] def weightL1 {X Y : Type*} (g : IntThrOfRankOneGate X Y) : ℕ :=
  (2 * g.θ - 1).natAbs + 2 * ∑ k : Fin g.fanin, (g.w k).natAbs

/-- Explicit real matrix achieving uniform margin `≥ 1` against `signMatrix ℝ g.eval`. -/
@[expose] def marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y =>
    ((2 * g.θ - 1 : ℤ) : ℝ) -
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0

/-- Embed an integer-weight gate into a real-weight gate via `w ↦ 2 * w`, `θ ↦ 2 * θ - 1`. -/
private def toReal {X Y : Type*} (g : IntThrOfRankOneGate X Y) : RealThrOfRankOneGate X Y where
  fanin := g.fanin
  w := fun k => 2 * (g.w k : ℝ)
  θ := ((2 * g.θ - 1 : ℤ) : ℝ)
  a := g.a
  b := g.b

private theorem toReal_weightedSum {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) :
    g.toReal.weightedSum x y = ((2 * g.weightedSum x y : ℤ) : ℝ) := by
  dsimp only [RealThrOfRankOneGate.weightedSum, weightedSum, toReal]
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]

private theorem toReal_eval {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) :
    g.toReal.eval x y = g.eval x y := by
  classical
  dsimp only [RealThrOfRankOneGate.eval, eval]
  rw [g.toReal_weightedSum x y]
  change decide (((2 * g.θ - 1 : ℤ) : ℝ) ≤ ((2 * g.weightedSum x y : ℤ) : ℝ)) =
    decide (g.θ ≤ g.weightedSum x y)
  have hiff : (((2 * g.θ - 1 : ℤ) : ℝ) ≤ ((2 * g.weightedSum x y : ℤ) : ℝ)) ↔
      g.θ ≤ g.weightedSum x y := by
    rw [Int.cast_le]
    omega
  simp only [hiff]

private theorem toReal_weightL1 {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.weightL1 = (g.weightL1 : ℝ) := by
  dsimp only [RealThrOfRankOneGate.weightL1, weightL1, toReal]
  have h0 : |((2 * g.θ - 1 : ℤ) : ℝ)| = ((2 * g.θ - 1).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsum : (∑ k : Fin g.fanin, |2 * (g.w k : ℝ)|) =
      2 * ∑ k : Fin g.fanin, ((g.w k).natAbs : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h0, hsum]
  push_cast
  rfl

private theorem toReal_marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.marginMatrix = g.marginMatrix := by
  ext x y
  change ((2 * g.θ - 1 : ℤ) : ℝ) -
      (∑ k : Fin g.fanin, if g.a k x && g.b k y then 2 * (g.w k : ℝ) else 0) =
    ((2 * g.θ - 1 : ℤ) : ℝ) -
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0
  have hsum : (∑ k : Fin g.fanin, if g.a k x && g.b k y then 2 * (g.w k : ℝ) else 0) =
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  rw [hsum]


private theorem toReal_eval' {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.eval = g.eval :=
  funext fun x => funext fun y => g.toReal_eval x y

private theorem toReal_hasMargin_one {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.HasMargin 1 :=
  (g.toReal.hasMargin_iff 1).mpr fun x y => by
    rw [g.toReal_weightedSum]
    dsimp only [toReal]
    constructor <;> intro h
    · have hi : 2 * g.θ - 1 ≤ 2 * g.weightedSum x y := by exact_mod_cast h
      have h1 : (1 : ℤ) ≤ 2 * g.weightedSum x y - (2 * g.θ - 1) := by omega
      exact_mod_cast h1
    · have hi : 2 * g.weightedSum x y < 2 * g.θ - 1 := by exact_mod_cast h
      have h1 : (1 : ℤ) ≤ (2 * g.θ - 1) - 2 * g.weightedSum x y := by omega
      exact_mod_cast h1

/-- `g.marginMatrix` achieves uniform margin at least `1` on `signMatrix ℝ g.eval`. -/
theorem one_le_marginMatrix_mul_signMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y)
    (x : X) (y : Y) :
    1 ≤ g.marginMatrix x y * signMatrix ℝ g.eval x y := by
  simpa only [g.toReal_marginMatrix, g.toReal_eval'] using g.toReal_hasMargin_one x y

/-- Explicit factorization norm bound `γ₂(g.marginMatrix) ≤ g.weightL1`. -/
theorem hasFactorNorm_marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    HasFactorNorm (g.weightL1 : ℝ) g.marginMatrix := by
  rw [← g.toReal_weightL1, ← g.toReal_marginMatrix]
  exact g.toReal.hasFactorNorm_marginMatrix

/-- Unconditional discrepancy lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate:
`1 ≤ 4 * K_G * g.weightL1 * discrepancy ν g.eval`. -/
theorem one_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (g : IntThrOfRankOneGate X Y) :
    1 ≤ 4 * krivineConstant * (g.weightL1 : ℝ) * discrepancy ν g.eval := by
  rw [← g.toReal_weightL1, ← g.toReal_eval']
  exact g.toReal.margin_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy ν
    g.toReal_hasMargin_one

/-- Unconditional one-sided `IP_n` lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate
computing `x ⬝ᵥ y` on `ι → Bool`: `2 ^ |ι| ≤ g.weightL1 ^ 2`. -/
theorem two_pow_le_weightL1_sq_dotProduct
    {ι : Type*} [Fintype ι] (g : IntThrOfRankOneGate (ι → Bool) (ι → Bool))
    (hcomp : ∀ (x y : ι → Bool), g.eval x y = (x ⬝ᵥ y)) :
    2 ^ Fintype.card ι ≤ g.weightL1 ^ 2 := by
  have hreal := g.toReal.margin_mul_sqrt_two_pow_le_weightL1_dotProduct g.toReal_hasMargin_one
    (fun x y => (g.toReal_eval x y).trans (hcomp x y))
  rw [one_mul, g.toReal_weightL1] at hreal
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
  rw [Real.sq_sqrt (by positivity)] at h2
  exact_mod_cast h2

open scoped Classical in
/-- Unconditional one-sided cut-rank lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate
computing `BitString.quadForm Q` across a cut `(X, Xᶜ)`. -/
theorem two_pow_cutRank_le_weightL1_sq_quadForm
    {ι : Type*} [Fintype ι] (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (g : IntThrOfRankOneGate (↥X → Bool) (↥Xᶜ → Bool))
    (hcomp : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      g.eval a b =
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) :
    2 ^ (Q + Qᵀ).cutRank X ≤ g.weightL1 ^ 2 := by
  have hreal := g.toReal.margin_mul_sqrt_two_pow_cutRank_le_weightL1_quadForm Q X
    g.toReal_hasMargin_one (fun a b => (g.toReal_eval a b).trans (hcomp a b))
  rw [one_mul, g.toReal_weightL1] at hreal
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
  rw [Real.sq_sqrt (by positivity)] at h2
  exact_mod_cast h2

end IntThrOfRankOneGate

end

end Cslib.Communication
