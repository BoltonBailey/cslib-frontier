/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.BeigelOmb
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.GoldmannHastadRazborov
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.WeaklyUnbounded
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pattern-Matrix `MAJ ∘ THR_∞` Lower Bounds, `PP^{cc} ⊂ UPP^{cc}`, and `tribes ∘ PM`

Establishes the universal generalized-discrepancy lower bound for `MajOfGtGate` / `MajOfThrGate`
on `patternFun n k f`, derives `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` and `Ω(n^{1/3})` `PP^{cc}` lower
bounds on `OMB ∘ PM` and `tribes ∘ PM`, and proves the strict separations
`MajOfThrClass ⊂ ThrOfPolyThrClass` and `PPCC ⊂ UPPCC` [BabaiFranklSimon1986],
[BuhrmanVereshchaginDeWolf2007], [Sherstov2007], [Sherstov2011PatternMatrix].
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Cslib.Communication
open scoped BigOperators

/-! ### Universal Pattern-Matrix Discrepancy Bound for `MAJ ∘ GT` -/

private theorem sum_patternMatrix_eq_zero_of_isDualPoly {n k d : ℕ} {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ) :
    ∑ x, ∑ y, patternMatrix n k ψ x y = 0 := by
  have hψ0 : ∑ z : Fin n → Bool, ψ z = 0 := by
    have horth := hdual.orth ∅ (Nat.zero_le d)
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at horth
    simp only [chi_empty, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at horth
    exact (div_eq_zero_iff.mp horth).resolve_right (by positivity)
  simpa only [patternMatrix, Matrix.of_apply, hψ0, mul_zero] using
    sum_patternProj (n := n) (k := k) ψ

private theorem abs_sum_patternMatrix_mul_signVal_gt_le {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (u : (Fin n → Fin k → Bool) → ℝ)
    (v : ((Fin n → Fin k) × (Fin n → Bool)) → ℝ) :
    |∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))| ≤
      (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum0 := sum_patternMatrix_eq_zero_of_isDualPoly (k := k) hdual
  have hpt (b : Bool) : signVal b = 1 - 2 * (b.toNat : ℝ) := by cases b <;> norm_num
  rw [show (∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))) =
      -2 * ∑ x, ∑ y, patternMatrix n k ψ x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) by
    have hlin : (∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))) =
        (∑ x, ∑ y, patternMatrix n k ψ x y) -
          2 * ∑ x, ∑ y, patternMatrix n k ψ x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) := by
      simp_rw [hpt]
      sum_ring
    linarith, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set lam : ℝ :=
    √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)))
  have hhalf := abs_sum_mul_halfspace_le (patternMatrix n k ψ) (lam := lam)
    (abs_sum_rect_patternMatrix_le hk (fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS))
      hdual.l1_eq_one) u v
  have hcardX : Fintype.card (Fin n → Fin k → Bool) = 2 ^ (n * k) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm k n]
  have hcardY : (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ) = (2 * (k : ℝ)) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (k : ℝ) 2, ← mul_pow]
  rw [hcardX, Nat.clog_pow 2 (n * k) one_lt_two, hcardY] at hhalf
  push_cast at hhalf
  refine (mul_le_mul_of_nonneg_left hhalf (by norm_num)).trans_eq ?_
  dsimp only [lam]
  rw [mul_assoc ((n : ℝ) * (k : ℝ) + 1), mul_right_comm (√_),
    Real.mul_self_sqrt (by positivity), mul_pow]
  field_simp

private theorem pointwise_weighted_disc {m s σ W : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h1 : 1 ≤ σ * s) (hs : |s| ≤ 2 * W + 1) :
    |m| - (W + 1) * (|m| - σ * m) ≤ m * s := by
  have habs := abs_le.mp hs
  rcases hσ with rfl | rfl <;> rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith

/-- Signed-margin representation of an integer LTF: setting `c = 2 θ - 1 - ∑ w`, the affine form
`c + ∑ w_j * signVal (b j)` has unit margin `1 ≤ signVal (intLtfEval w θ b) * S`. -/
private theorem intLtfEval_signed_margin {g : ℕ} (w : Fin g → ℤ) (θ : ℤ) (b : Fin g → Bool) :
    1 ≤ signVal (intLtfEval w θ b) *
      ((2 * (θ : ℝ) - 1 - ∑ j : Fin g, (w j : ℝ)) +
        ∑ j : Fin g, (w j : ℝ) * signVal (b j)) := by
  have hpt (j : Fin g) :
      (w j : ℝ) * signVal (b j) = (w j : ℝ) - 2 * ((w j : ℝ) * ((b j).toNat : ℝ)) := by
    cases b j <;>
      simp only [signVal_false, signVal_true, Bool.toNat_false, Bool.toNat_true,
        Nat.cast_zero, Nat.cast_one] <;> ring
  rw [show (2 * (θ : ℝ) - 1 - ∑ j : Fin g, (w j : ℝ)) + ∑ j : Fin g, (w j : ℝ) * signVal (b j) =
      2 * ((θ : ℝ) - ((∑ j : Fin g, w j * ((b j).toNat : ℤ) : ℤ) : ℝ)) - 1 by
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    ring, intLtfEval]
  set T : ℤ := ∑ j : Fin g, w j * ((b j).toNat : ℤ)
  by_cases hle : θ ≤ T
  · simp only [hle, decide_true, signVal_true]
    linarith [Int.cast_le (R := ℝ).mpr hle]
  · simp only [hle, decide_false, signVal_false]
    have hlt : (T : ℝ) + 1 ≤ (θ : ℝ) := by
      simpa only [Int.cast_add, Int.cast_one] using Int.cast_le (R := ℝ).mpr (by omega : T + 1 ≤ θ)
    linarith

/-- If a zero-sum matrix `M` has positive correlation with `signVal ∘ F` and
`1 ≤ signVal (F x y) * (c + sumF x y)` with `|sumF x y| ≤ W`, then `|c| ≤ W + 1`. -/
private theorem abs_bias_le_of_dual_margin {X Y : Type*} [Fintype X] [Fintype Y]
    {M : X → Y → ℝ} {F : X → Y → Bool} {sumF : X → Y → ℝ} {c W : ℝ}
    (hsum0 : ∑ x : X, ∑ y : Y, M x y = 0)
    (hcorr_pos : 0 < ∑ x : X, ∑ y : Y, M x y * signVal (F x y))
    (hmargin : ∀ x y, 1 ≤ signVal (F x y) * (c + sumF x y))
    (hsumF : ∀ x y, |sumF x y| ≤ W) :
    |c| ≤ W + 1 := by
  by_contra hgt
  have hconst (b : Bool) (hS : ∀ x y, 0 < signVal b * (c + sumF x y)) : False := by
    have hEq (x : X) (y : Y) : F x y = b := by
      by_contra hne
      have hneg : signVal (F x y) = -signVal b := by rw [Bool.eq_not_iff.mpr hne, signVal_not]
      linarith [hmargin x y, hS x y,
        show signVal (F x y) * (c + sumF x y) = -(signVal b * (c + sumF x y)) by rw [hneg, neg_mul]]
    have : ∑ x : X, ∑ y : Y, M x y * signVal (F x y) = 0 := by
      simp only [hEq, ← Finset.sum_mul, hsum0, zero_mul]
    linarith
  rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hconst false fun x y => by
      rw [signVal_false, one_mul]
      linarith [(abs_le.mp (hsumF x y)).1, not_le.mp hgt]
  · exact hconst true fun x y => by
      rw [signVal_true, neg_one_mul]
      linarith [(abs_le.mp (hsumF x y)).2, not_le.mp hgt]

/-- A two-party communication `MAJ ∘ GT` circuit on `X × Y`: a signed integer-weight top threshold
gate over arbitrary two-party comparison gates `decide (0 ≤ u_j x + v_j y)`. -/
structure MajOfGtGate (X Y : Type*) where
  /-- Number of bottom comparison gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Left player's real score for each comparison gate. -/
  leftScore : Fin gateCount → X → ℝ
  /-- Right player's real score for each comparison gate. -/
  rightScore : Fin gateCount → Y → ℝ

/-- Evaluate a `MajOfGtGate` on `(x, y)`. -/
@[expose]
noncomputable def MajOfGtGate.eval {X Y : Type*} (C : MajOfGtGate X Y) (x : X) (y : Y) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j => decide (0 ≤ C.leftScore j x + C.rightScore j y)

/-- Signed `ℓ₁`-weight `∑ j, |c_j|` of the top threshold gate. -/
@[expose]
def MajOfGtGate.topWeightL1 {X Y : Type*} (C : MajOfGtGate X Y) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- **Universal Pattern-Matrix Generalized Discrepancy Lower Bound for `MAJ ∘ GT` (and
`MAJ ∘ THR_∞`)**: if `f : (Fin n → Bool) → Bool` admits a dual polynomial `ψ` with
`IsDualPoly d γ f ψ` (`1 ≤ k`), then every `MajOfGtGate` computing `patternFun n k f`
satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - γ) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - γ) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  classical
  by_cases hγ : γ ≤ 0
  · nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1,
      show 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) by positivity]
  push Not at hγ
  let M := patternMatrix n k ψ
  set Z : ℝ := (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n
  have hZ_pos : 0 < Z := mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (by omega)) n)
  have hnorm : ∑ x, ∑ y, |M x y| = Z := by
    simpa only [M, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one, Z] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hcorr : γ * Z ≤ ∑ x, ∑ y, M x y * signVal (patternFun n k f x y) := by
    rw [show ∑ x, ∑ y, M x y * signVal (patternFun n k f x y) =
        Z * ∑ z : Fin n → Bool, ψ z * signVal (f z) by
      simpa only [M, patternMatrix, patternFun, Matrix.of_apply, Z] using
        sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))]
    nlinarith [hdual.corr_ge]
  have hsum0 : ∑ x, ∑ y, M x y = 0 := sum_patternMatrix_eq_zero_of_isDualPoly hdual
  set W : ℕ := C.topWeightL1
  let g j x y : Bool := decide (0 ≤ C.leftScore j x + C.rightScore j y)
  let c : ℝ := 2 * (C.topThreshold : ℝ) - 1 - ∑ j : Fin C.gateCount, (C.topWeight j : ℝ)
  let sumF x y : ℝ := ∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * signVal (g j x y)
  have hS_margin x y : 1 ≤ signVal (patternFun n k f x y) * (c + sumF x y) :=
    hC x y ▸ intLtfEval_signed_margin C.topWeight C.topThreshold (fun j => g j x y)
  have hW_sum : (∑ j : Fin C.gateCount, |(C.topWeight j : ℝ)|) = (W : ℝ) := by
    simp only [W, MajOfGtGate.topWeightL1, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  have hsumF_abs x y : |sumF x y| ≤ (W : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_mul, abs_signVal, mul_one, hW_sum, le_refl]
  have hc_abs : |c| ≤ (W : ℝ) + 1 :=
    abs_bias_le_of_dual_margin hsum0 (lt_of_lt_of_le (mul_pos hγ hZ_pos) hcorr) hS_margin hsumF_abs
  have hlo : (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤ ∑ x, ∑ y, M x y * (c + sumF x y) := by
    have hsum := sum_le_sum fun (x : Fin n → Fin k → Bool) (_ : x ∈ univ) =>
      sum_le_sum fun (y : (Fin n → Fin k) × (Fin n → Bool)) (_ : y ∈ univ) =>
        pointwise_weighted_disc (m := M x y) (W := (W : ℝ)) (by cases patternFun n k f x y <;> simp)
          (hS_margin x y) (by linarith [abs_add_le c (sumF x y), hsumF_abs x y])
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp_rw [mul_comm (signVal _) (M _ _)] at hsum
    rw [hnorm] at hsum
    nlinarith [show (0 : ℝ) ≤ (W : ℝ) + 1 by positivity]
  have hhi : ∑ x, ∑ y, M x y * (c + sumF x y) ≤
      (W : ℝ) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
    rw [show (∑ x, ∑ y, M x y * (c + sumF x y)) = c * (∑ x, ∑ y, M x y) +
        ∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * ∑ x, ∑ y, M x y * signVal (g j x y) by
      dsimp only [sumF]
      sum_ring, hsum0, mul_zero, zero_add]
    exact (sum_le_sum (g := fun j => |(C.topWeight j : ℝ)| *
        ((2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z)) fun j _ =>
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_sum_patternMatrix_mul_signVal_gt_le hk hdual (C.leftScore j) (C.rightScore j))
          (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul, hW_sum, mul_assoc])
  have hcancel := le_of_mul_le_mul_right (show (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤
      ((W : ℝ) + 1) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z by
    nlinarith [show 0 ≤ (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z by positivity]) hZ_pos
  nlinarith [mul_add ((W : ℝ) + 1) (1 - γ) (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)))]

/-- Corollary from approximate-degree inapproximability: if `f` cannot be `ε₀`-approximated in
degree `d`, then every `MajOfGtGate` computing `patternFun n k f` (`1 ≤ k`) satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - ε₀) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {ε₀ : ℝ} {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  by_cases hε₀ : 0 ≤ ε₀
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
    exact majOfGt_patternFun_lower_bound hk hdual C hC
  · nlinarith [not_le.mp hε₀, Nat.cast_nonneg (α := ℝ) C.topWeightL1,
      show 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) by positivity]

/-! ### Bit Encoding for `(m, 4)`-Pattern Matrices and `OMB ∘ PM` / `Tribes ∘ PM` -/

/-- Total bit length `7 * m` for an `(m, 4)`-pattern matrix. -/
@[expose] def pmTotalLen (m : ℕ) : ℕ := 7 * m

@[local grind =]
private theorem pmTotalLen_eq (m : ℕ) : pmTotalLen m = 4 * m + 3 * m := by
  unfold pmTotalLen
  omega

private def pmEncodeAlice (m : ℕ) (x : Fin m → Fin 4 → Bool) : BitString (4 * m) :=
  fun t => x ⟨t.val / 4, by omega⟩ ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩

private def pmDecodeAlice (m : ℕ) (u : BitString (4 * m)) : Fin m → Fin 4 → Bool :=
  fun i a => u ⟨4 * i.val + a.val, by omega⟩

private theorem pmDecodeAlice_encode (m : ℕ) (x : Fin m → Fin 4 → Bool) :
    pmDecodeAlice m (pmEncodeAlice m x) = x := by
  funext i a
  simp only [pmDecodeAlice, pmEncodeAlice]
  congr 1 <;> exact Fin.ext (by
    dsimp only
    omega)

private def pmEncodeBob (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    BitString (3 * m) :=
  fun t =>
    let i : Fin m := ⟨t.val / 3, by omega⟩
    if t.val % 3 = 0 then (y.1 i).val.testBit 0
    else if t.val % 3 = 1 then (y.1 i).val.testBit 1
    else y.2 i

private def pmDecodeBob (m : ℕ) (v : BitString (3 * m)) :
    (Fin m → Fin 4) × (Fin m → Bool) :=
  (fun i => ⟨(v ⟨3 * i.val, by omega⟩).toNat + 2 * (v ⟨3 * i.val + 1, by omega⟩).toNat, by
      have := Bool.toNat_le (v ⟨3 * i.val, by omega⟩)
      have := Bool.toNat_le (v ⟨3 * i.val + 1, by omega⟩)
      omega⟩,
   fun i => v ⟨3 * i.val + 2, by omega⟩)

private theorem pmDecodeBob_encode (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    pmDecodeBob m (pmEncodeBob m y) = y := by
  rcases y with ⟨V, w⟩
  have hdiv (i : Fin m) (k : ℕ) (hk : k < 3) : (⟨(3 * i.val + k) / 3, by omega⟩ : Fin m) = i :=
    Fin.ext (by
      dsimp only
      omega)
  refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
  · simp only [pmDecodeBob, pmEncodeBob, show (3 * i.val) % 3 = 0 by omega,
      show (3 * i.val + 1) % 3 = 1 by omega, ↓reduceIte,
      show (⟨(3 * i.val) / 3, by omega⟩ : Fin m) = i from Fin.ext (Nat.mul_div_right _ (by decide)),
      hdiv i 1 (by decide)]
    rcases V i with ⟨a, ha⟩
    dsimp only
    interval_cases a <;> decide
  · simp only [pmDecodeBob, pmEncodeBob, show (3 * i.val + 2) % 3 = 2 by omega,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hdiv i 2 (by decide)]

/-- Explicit `OMB` parameter length `26 * r ^ 3` balancing degree `r` and error `2 ^ (-(r - 2))`. -/
@[expose] def ombParamLen (r : ℕ) : ℕ := 26 * r ^ 3

private theorem ombParamLen_injective : Function.Injective ombParamLen := fun _ _ h =>
  Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 26) h)

/-- The explicit `(26 * r ^ 3, 4)`-pattern matrix of `ODD-MAX-BIT` separating `MAJ ∘ THR_∞` from
`THR_∞ ∘ MAJ` and `PP^{cc}` from `UPP^{cc}` [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
@[expose] def ombPatternMatrix (r : ℕ) :
    (Fin (ombParamLen r) → Fin 4 → Bool) →
      ((Fin (ombParamLen r) → Fin 4) × (Fin (ombParamLen r) → Bool)) → Bool :=
  patternFun (ombParamLen r) 4 (omb (ombParamLen r))

/-- Evaluation of `patternFun m 4 f` on a flat `BitString (pmTotalLen m)`: the first `4 * m` bits
encode Alice's table `x : Fin m → Fin 4 → Bool` at `4 * i + a`, and the remaining `3 * m` bits
encode Bob's `(V, w)` at `4 * m + 3 * i + {0, 1, 2}` (with `V i` in little-endian 2-bit binary). -/
@[expose] def pmFlatEval (m : ℕ) (f : (Fin m → Bool) → Bool)
    (z : BitString (pmTotalLen m)) : Bool :=
  patternFun m 4 f
    (fun i a => z ⟨4 * i.val + a.val, show 4 * i.val + a.val < 7 * m by omega⟩)
    (fun i => ⟨(z ⟨4 * m + 3 * i.val, show 4 * m + 3 * i.val < 7 * m by omega⟩).toNat +
        2 * (z ⟨4 * m + (3 * i.val + 1), show 4 * m + (3 * i.val + 1) < 7 * m by omega⟩).toNat, by
        have := Bool.toNat_le (z ⟨4 * m + 3 * i.val, show 4 * m + 3 * i.val < 7 * m by omega⟩)
        have := Bool.toNat_le
          (z ⟨4 * m + (3 * i.val + 1), show 4 * m + (3 * i.val + 1) < 7 * m by omega⟩)
        omega⟩,
     fun i => z ⟨4 * m + (3 * i.val + 2), show 4 * m + (3 * i.val + 2) < 7 * m by omega⟩)

private theorem sqrt_four_pow_succ (d : ℕ) :
    √(((4 : ℕ) : ℝ) ^ (d + 1)) = (2 : ℝ) ^ (d + 1) := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (d + 1),
    pow_mul, Real.sqrt_sq (by positivity)]

private theorem ombParamLen_div_ge {r : ℕ} (hr : 2 ≤ r) :
    r ≤ ombParamLen r / (24 * r ^ 2 + 2) := by
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 24 * r ^ 2 + 2), ombParamLen]
  have : 2 ≤ 2 * r ^ 2 := by nlinarith
  nlinarith

/-- Lifting a one-sided approximate-degree lower bound `¬ IsApproxByDegree d ε₀ f` on `f` through
the flat `(m, 4)`-pattern matrix `pmFlatEval m f` gives a top-weight lower bound on any
`MajOfThrGate (pmTotalLen m)` computing `pmFlatEval m f`. -/
theorem majOfThr_patternFlat_lower_bound {m d : ℕ} {ε₀ : ℝ}
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((m * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (d + 1)) := by
  let G : MajOfGtGate (Fin m → Fin 4 → Bool) ((Fin m → Fin 4) × (Fin m → Bool)) :=
    ⟨C.gateCount, C.topWeight, C.topThreshold,
      fun j x => ∑ a : Fin (4 * m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.castAdd (3 * m) a)) *
          ((pmEncodeAlice m x a).toNat : ℝ),
      fun j y => (∑ b : Fin (3 * m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.natAdd (4 * m) b)) *
          ((pmEncodeBob m y b).toNat : ℝ)) - C.bottomThreshold j⟩
  have hgt_eval x y : G.eval x y = patternFun m 4 f x y := by
    have hCG : G.eval x y = C.eval (fun i =>
        Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.cast (pmTotalLen_eq m) i)) := by
      unfold MajOfGtGate.eval MajOfThrGate.eval
      dsimp only [G]
      congr 1
      funext j
      rw [ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
        ← (finCongr (pmTotalLen_eq m).symm).sum_comp, Fin.sum_univ_add]
      simp_rw [finCongr_apply,
        show ∀ k, Fin.cast (pmTotalLen_eq m) (Fin.cast (pmTotalLen_eq m).symm k) = k from
          fun _ => Fin.ext rfl, Fin.append_left, Fin.append_right]
      constructor <;> intro h <;> linarith
    rw [hCG, hC]
    change patternFun m 4 f
      (pmDecodeAlice m fun a => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.castAdd _ a))
      (pmDecodeBob m fun b => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.natAdd _ b)) = _
    simp only [Fin.append_left, Fin.append_right, pmDecodeAlice_encode, pmDecodeBob_encode]
  have hlb := majOfGt_patternFun_lower_bound_of_not_isApproxByDegree (k := 4) (by omega)
    hnot G hgt_eval
  rwa [sqrt_four_pow_succ] at hlb

/-- Algebraic rearrangement of `majOfThr_patternFlat_lower_bound` for one-sided error `1 - 2^{-e}`
(`e ≤ d`): `2 ^ d ≤ (C.topWeightL1 + 1) * (4 * m + 1 + 2 ^ (d - e))`. -/
private theorem two_pow_le_majOfThr_of_not_isApproxByDegree {m d e : ℕ} (hed : e ≤ d)
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d (1 - 1 / (2 : ℝ) ^ e) f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    (2 : ℝ) ^ d ≤ ((C.topWeightL1 : ℝ) + 1) * (4 * (m : ℝ) + 1 + (2 : ℝ) ^ (d - e)) := by
  have hlb := majOfThr_patternFlat_lower_bound hnot C hC
  have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ e * (2 : ℝ) ^ (d - e) := by
    rw [← pow_add, Nat.add_sub_of_le hed]
  have hsimp : 1 - (1 - 1 / (2 : ℝ) ^ e) + 2 * ((m * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (d + 1) =
      (4 * (m : ℝ) + 1 + (2 : ℝ) ^ (d - e)) / (2 : ℝ) ^ d := by
    rw [pow_succ', hpow]
    push_cast
    field_simp
    ring
  rwa [hsimp, ← mul_div_assoc, one_le_div (by positivity)] at hlb

/-- **Exponential `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `OMB ∘ PM`**
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]: for every `r : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (ombParamLen r) (omb (ombParamLen r))` on `182 * r ^ 3` bits satisfies
`2 ^ r ≤ (C.topWeightL1 + 1) * (104 * r ^ 3 + 5)`. -/
theorem two_pow_le_majOfThr_ombPattern {r : ℕ}
    (C : MajOfThrGate (pmTotalLen (ombParamLen r)))
    (hC : ∀ z : BitString (pmTotalLen (ombParamLen r)),
      C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z) :
    (2 : ℝ) ^ r ≤ ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) := by
  by_cases hr : 3 ≤ r
  · have hnot : ¬ IsApproxByDegree r (1 - 1 / (2 : ℝ) ^ (r - 2)) (omb (ombParamLen r)) := by
      refine not_isApproxByDegree_omb (by positivity) ?_
      rw [one_div, div_inv_eq_mul, mul_comm, ← pow_succ]
      exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) (ombParamLen_div_ge (by omega)))
    refine (two_pow_le_majOfThr_of_not_isApproxByDegree (by omega) hnot C hC).trans_eq ?_
    rw [show r - (r - 2) = 2 by omega]
    unfold ombParamLen
    push_cast
    ring
  · have h2le : (2 : ℝ) ^ r ≤ 4 :=
      (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 2)).trans (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

private def pmWireEquiv (m : ℕ) : Fin (8 * m) ≃ Fin m × Fin 4 × Bool :=
  (finCongr (show 8 * m = m * (4 * 2) by omega)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))))

private theorem ombPattern_eq_ltfEval (m : ℕ) (x : Fin m → Fin 4 → Bool)
    (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    patternFun m 4 (omb m) x y =
      ltfEval (fun idx : Fin (8 * m) =>
        (-1 : ℝ) ^ (pmWireEquiv m idx).1.val * (2 : ℝ) ^ (pmWireEquiv m idx).1.val) 1
        (fun idx => let ⟨i, a, b⟩ := pmWireEquiv m idx
          decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)) := by
  rw [patternFun, omb, ← ltfEval_intCast, ltfEval, ltfEval, Int.cast_one]
  congr 2
  let f3 : Fin m × Fin 4 × Bool → ℝ := fun ⟨i, a, b⟩ =>
    ((-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val) *
      ((decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)).toNat : ℝ)
  change _ = ∑ idx : Fin (8 * m), f3 (pmWireEquiv m idx)
  rw [(pmWireEquiv m).sum_comp f3, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f3]
  rw [← Finset.mul_sum, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat]
  congr 1
  rw [Finset.sum_eq_single_of_mem (y.1 i, y.2 i) (mem_univ _) fun ⟨a, b⟩ _ hne => by
    simp [show ¬ (x i a = !b ∧ y.1 i = a ∧ y.2 i = b) from fun ⟨_, ha, hb⟩ =>
      hne (Prod.ext ha.symm hb.symm)]]
  simp only [and_true, patternProj]
  cases x i (y.1 i) <;> cases y.2 i <;> norm_num

/-- Realizing a `k`-literal conjunction `∀ j, z (p j) = b j` by an integer LTF of `ℓ₁`-weight `≤ k`.
-/
private theorem intLtfEval_conj {N k : ℕ} (p : Fin k → Fin N) (b : Fin k → Bool) :
    let w (t : Fin N) : ℤ := ∑ j : Fin k, if t = p j then (if b j then 1 else -1) else 0
    let θ : ℤ := ∑ j : Fin k, if b j then 1 else 0
    (∑ t : Fin N, (w t).natAbs) ≤ k ∧
      ∀ z : BitString N, intLtfEval w θ z = decide (∀ j : Fin k, z (p j) = b j) := by
  intro w θ
  refine ⟨(sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq ?_, fun z => ?_⟩
  · rw [Finset.sum_comm]
    simp [apply_ite Int.natAbs]
  · rw [intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hsum : (∑ t : Fin N, w t * ((z t).toNat : ℤ)) =
        ∑ j : Fin k, (if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) := by
      simp_rw [w, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    rw [hsum]
    have hle j : (if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) ≤
        if b j then (1 : ℤ) else 0 := by cases b j <;> cases z (p j) <;> decide
    have heq j : ((if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) =
        if b j then (1 : ℤ) else 0) ↔ z (p j) = b j := by cases b j <;> cases z (p j) <;> decide
    constructor
    · intro h j
      exact (heq j).mp (((Finset.sum_eq_sum_iff_of_le fun j' _ => hle j').mp
        (le_antisymm (sum_le_sum fun j' _ => hle j') h)) j (mem_univ j))
    · exact fun h => (sum_congr rfl fun j _ => (heq j).mpr (h j)).ge

/-- **Linear-size `THR_∞ ∘ MAJ_4` upper bound on `OMB ∘ PM`**: for every `m`,
`pmFlatEval m (omb m)` is computed identically by an `8 * m`-gate `ThrOfPolyThrGate (pmTotalLen m)`
with `maxBottomWeightL1 ≤ 4`. -/
theorem exists_thrOfPolyThrGate_ombPattern (m : ℕ) :
    ∃ C : ThrOfPolyThrGate (pmTotalLen m),
      C.gateCount = 8 * m ∧
      C.maxBottomWeightL1 ≤ 4 ∧
      ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m (omb m) z := by
  let pos (i : Fin m) (a : Fin 4) : Fin 4 → Fin (pmTotalLen m) :=
    ![⟨4 * i.val + a.val, by grind⟩, ⟨4 * m + 3 * i.val, by grind⟩,
      ⟨4 * m + (3 * i.val + 1), by grind⟩, ⟨4 * m + (3 * i.val + 2), by grind⟩]
  let req (a : Fin 4) (b : Bool) : Fin 4 → Bool :=
    ![!b, a.val.testBit 0, a.val.testBit 1, b]
  let bw (idx : Fin (8 * m)) (t : Fin (pmTotalLen m)) : ℤ :=
    let ⟨i, a, b⟩ := pmWireEquiv m idx
    ∑ j : Fin 4, if t = pos i a j then (if req a b j then 1 else -1) else 0
  let bθ (idx : Fin (8 * m)) : ℤ :=
    let ⟨_, a, b⟩ := pmWireEquiv m idx
    ∑ j : Fin 4, if req a b j then 1 else 0
  refine ⟨⟨8 * m, fun idx => (-1 : ℝ) ^ (pmWireEquiv m idx).1.val *
      (2 : ℝ) ^ (pmWireEquiv m idx).1.val, 1, bw, bθ⟩, rfl,
    Finset.sup_le fun idx _ => (intLtfEval_conj (pos (pmWireEquiv m idx).1 (pmWireEquiv m idx).2.1)
      (req (pmWireEquiv m idx).2.1 (pmWireEquiv m idx).2.2)).1, fun z => ?_⟩
  rw [pmFlatEval, ombPattern_eq_ltfEval, ThrOfPolyThrGate.eval]
  dsimp only
  congr 1
  funext idx
  rw [(intLtfEval_conj (pos (pmWireEquiv m idx).1 (pmWireEquiv m idx).2.1)
    (req (pmWireEquiv m idx).2.1 (pmWireEquiv m idx).2.2)).2 z,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, pos, req,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hsel (b0 b1 : Bool) (a' : Fin 4) :
      (b0 = a'.val.testBit 0 ∧ b1 = a'.val.testBit 1) ↔
        (⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ : Fin 4) = a' := by
    cases b0 <;> cases b1 <;> fin_cases a' <;> decide
  exact and_congr_right fun _ => by rw [← and_assoc, hsel]

private noncomputable def ombPatternSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n then
    pmFlatEval (ombParamLen (Nat.find h)) (omb (ombParamLen (Nat.find h)))
      (fun i => z (Fin.cast (Nat.find_spec h).2 i))
  else false

/-- The padded `OMB ∘ PM` language on `List Bool`. -/
noncomputable def ombPatternLang : Language Bool :=
  Language.ofSlices ombPatternSlice

private theorem ombPatternSlice_at {r : ℕ} (hr : 2 ≤ r)
    (z : BitString (pmTotalLen (ombParamLen r))) :
    ombPatternSlice (pmTotalLen (ombParamLen r)) z =
      pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ pmTotalLen (ombParamLen r') = pmTotalLen (ombParamLen r) :=
    ⟨r, hr, rfl⟩
  simp only [ombPatternSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = r :=
    ombParamLen_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (Nat.find_spec hex).2)
  generalize_proofs hspec
  revert hspec
  rw [heq]
  exact fun _ => rfl

/-- **`ombPatternLang ∈ ThrOfPolyThrClass`**: computed by linear-size `THR_∞ ∘ MAJ_4` circuits. -/
theorem ombPatternLang_mem_thrOfPolyThrClass :
    (ombPatternLang : Set (List Bool)) ∈ ThrOfPolyThrClass := by
  classical
  refine ⟨fun n => 2 * n + 4, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n
  · set r := Nat.find h
    have hspec : 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n := Nat.find_spec h
    obtain ⟨C, hcnt, hbot, heval⟩ := exists_thrOfPolyThrGate_ombPattern (ombParamLen r)
    let C' : ThrOfPolyThrGate n := ⟨C.gateCount, C.topWeight, C.topThreshold,
      fun j a => C.bottomWeight j (Fin.cast hspec.2.symm a), C.bottomThreshold⟩
    refine ⟨C', by grind, ?_, fun x => ?_⟩
    · have hbot_eq : C'.maxBottomWeightL1 = C.maxBottomWeightL1 :=
        Finset.sup_congr rfl fun j _ =>
          (finCongr hspec.2.symm).sum_comp (fun a => (C.bottomWeight j a).natAbs)
      dsimp only
      omega
    · change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
      rw [Language.ofFn_mem_ofSlices]
      simp only [ombPatternSlice, h, ↓reduceDIte]
      suffices C'.eval x = C.eval (fun i => x (Fin.cast hspec.2 i)) by rw [this, heval]
      simp only [ThrOfPolyThrGate.eval, C']
      congr 1
      funext j
      simp only [intLtfEval]
      congr 2
      rw [← (finCongr hspec.2).sum_comp]
      rfl
  · refine ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, Nat.zero_le _,
      by simp [ThrOfPolyThrGate.maxBottomWeightL1], fun x => ?_⟩
    change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
    rw [Language.ofFn_mem_ofSlices]
    simp only [ombPatternSlice, h, ↓reduceDIte, ThrOfPolyThrGate.eval, ltfEval, univ_eq_empty,
      sum_empty]
    norm_num

/-- **`ombPatternLang ∉ MajOfThrClass`** [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
theorem ombPatternLang_notMem_majOfThrClass :
    (ombPatternLang : Set (List Bool)) ∉ MajOfThrClass := by
  rintro ⟨s, hs, hL⟩
  have hs_comp : PolynomiallyBounded (fun r : ℕ => s (pmTotalLen (ombParamLen r))) :=
    hs.comp (by
      unfold pmTotalLen ombParamLen
      fun_prop)
  have hpoly : PolynomiallyBounded
      (fun r : ℕ => (s (pmTotalLen (ombParamLen r)) + 1) * (104 * r ^ 3 + 5)) :=
    (hs_comp.add (PolynomiallyBounded.const 1)).mul (by fun_prop)
  obtain ⟨r, hlt, hr⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 3)).exists
  obtain ⟨C, hW, heval⟩ := hL (pmTotalLen (ombParamLen r))
  have hcomp z : C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
    rw [Bool.eq_iff_iff, ← heval z, ← ombPatternSlice_at (by omega) z]
    exact Language.ofFn_mem_ofSlices
  have hub : ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) < (2 : ℝ) ^ r := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hW 1)) hlt
  linarith [two_pow_le_majOfThr_ombPattern C hcomp]

/-- **Strict inclusion `MajOfThrClass ⊂ ThrOfPolyThrClass`** (`MAJ ∘ THR_∞ ⊊ THR_∞ ∘ MAJ`)
[Beigel1994], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem majOfThrClass_ssubset_thrOfPolyThrClass : MajOfThrClass ⊂ ThrOfPolyThrClass :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨majOfThrClass_eq_majOfMajClass.symm ▸ majOfMajClass_subset_thrOfPolyThrClass,
     fun h => ombPatternLang_notMem_majOfThrClass (h ▸ ombPatternLang_mem_thrOfPolyThrClass)⟩

/-- **Sherstov's `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `tribes ∘ PM`**
[Sherstov2011PatternMatrix] (sharpening [Sherstov2007]): for every `m : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m)` on `28 * m ^ 3` bits satisfies
`2 ^ (m - 1) ≤ (C.topWeightL1 + 1) * (16 * m ^ 3 + 2)`. -/
theorem two_pow_le_majOfThr_tribesPattern {m : ℕ}
    (C : MajOfThrGate (pmTotalLen (m * (4 * m ^ 2))))
    (hC : ∀ z : BitString (pmTotalLen (m * (4 * m ^ 2))),
      C.eval z = pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m) z) :
    (2 : ℝ) ^ (m - 1) ≤ ((C.topWeightL1 : ℝ) + 1) * (16 * (m : ℝ) ^ 3 + 2) := by
  by_cases hm : 2 ≤ m
  · have hnot : ¬ IsApproxByDegree (m - 1) (1 - 1 / (2 : ℝ) ^ (m - 1)) (tribes (4 * m ^ 2) m) :=
      not_isApproxByDegree_of_not_isPTF
        (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (m - 1) by positivity])
        (not_isPTF_minskyPapert_of_lt (by omega))
    refine (two_pow_le_majOfThr_of_not_isApproxByDegree le_rfl hnot C hC).trans_eq ?_
    rw [Nat.sub_self, pow_zero]
    push_cast
    ring
  · rw [show m - 1 = 0 by omega, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

/-! ### Exponential Separation `PP^{cc} ⊂ UPP^{cc}` via `OMB ∘ PM` and `tribes ∘ PM` -/

end Cslib.Circuits.Boolean.WeightedThreshold

namespace Cslib.Communication

open Finset BitString Probability Cslib.Circuits.Boolean.WeightedThreshold
open scoped ENNReal

private theorem le_ppComplexityFun_patternFun_of_not_isApproxByDegree {m d b : ℕ}
    (hb : b ≤ d) {f : (Fin m → Bool) → Bool}
    (hnot : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 2 → Real.logb 2 (1 / (2 * γ)) < b →
      ¬ IsApproxByDegree d (1 - γ) f) :
    (b : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (patternFun m 4 f) := by
  rw [PublicCoin.le_ppComplexityFun_iff]
  intro c γ μ hγ hγ1 hc hsol
  by_contra hlt
  have hlog_nn := ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
  have hlb := PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree (k := 4)
    (by omega) (by linarith : (0 : ℝ) ≤ 1 - γ)
    (hnot γ hγ hγ1 (by linarith [Nat.cast_nonneg (α := ℝ) c])) hsol hc
  rw [sqrt_four_pow_succ] at hlb
  have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ c * (1 / (2 * γ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))
    have hlhs : (1 - γ - 2 * (1 / 2 - γ)) * (2 : ℝ) ^ (d + 1) * (1 / (2 * γ)) = (2 : ℝ) ^ d := by
      rw [pow_succ]
      field_simp
      ring
    linarith
  have hlog_ge := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at hlog_ge
  linarith [Nat.cast_le (α := ℝ).mpr hb]

/-- **`PP` lower bound on `OMB ∘ PM`**: for every `r : ℕ`,
`r - 2 ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r)` (`Ω(n^{1/3})`)
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem le_ppComplexityFun_ombPattern (r : ℕ) :
    ((r - 2 : ℕ) : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r) := by
  by_cases hr : 2 ≤ r
  · refine le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := r) (by omega)
      fun γ hγ _ hlog => not_isApproxByDegree_omb hγ ?_
    have hinv_lt : 1 / (2 * γ) < (2 : ℝ) ^ (r - 2) := by
      have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
      rwa [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
    exact lt_of_lt_of_le (show 2 / γ < (2 : ℝ) ^ r by
      rw [show (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (r - 2) = r by omega],
          show (2 : ℝ) / γ = 4 * (1 / (2 * γ)) by
            field_simp
            ring]
      linarith) (pow_le_pow_right₀ (by norm_num) (ombParamLen_div_ge hr))
  · simp [show r - 2 = 0 by omega]

/-- **Sign-rank linear upper bound on `OMB ∘ PM`**: for every `m`,
`signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1`. -/
theorem signRank_ombPattern_le (m : ℕ) :
    signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1 := by
  let g (idx : Fin (8 * m)) (x : Fin m → Fin 4 → Bool)
      (y : (Fin m → Fin 4) × (Fin m → Bool)) : Bool :=
    let ⟨i, a, b⟩ := pmWireEquiv m idx
    decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)
  let wt idx : ℝ := (-1 : ℝ) ^ (pmWireEquiv m idx).1.val * (2 : ℝ) ^ (pmWireEquiv m idx).1.val
  rw [show patternFun m 4 (omb m) = fun x y => ltfEval wt 1 (fun idx => g idx x y) from
    funext fun x => funext fun y => ombPattern_eq_ltfEval m x y]
  refine (signRank_le_of_realThreshold wt 1 g).trans ?_
  have hr1 (idx : Fin (8 * m)) : (communicationMatrix ℝ (g idx)).rank ≤ 1 := by
    let p := pmWireEquiv m idx
    let uA (x : Fin m → Fin 4 → Bool) : ℝ := if x p.1 p.2.1 = !p.2.2 then 1 else 0
    let uB (y : (Fin m → Fin 4) × (Fin m → Bool)) : ℝ :=
      if y.1 p.1 = p.2.1 ∧ y.2 p.1 = p.2.2 then 1 else 0
    have hmat : communicationMatrix ℝ (g idx) = Matrix.vecMulVec uA uB := by
      ext x y
      simp only [communicationMatrix_apply, Matrix.vecMulVec_apply, g, uA, uB, p, decide_eq_true_eq]
      split_ifs <;> simp_all
    exact hmat ▸ Matrix.rank_vecMulVec_le uA uB
  have hsum := (sum_le_sum fun idx _ => hr1 idx).trans_eq (by simp : (∑ _ : Fin (8 * m), 1) = 8 * m)
  omega

/-- **`UPP` logarithmic upper bound on `OMB ∘ PM`**:
`PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ Nat.log 2 (8 * m + 1) + 2`. -/
theorem uppComplexityFun_ombPattern_le (m : ℕ) :
    PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ (Nat.log 2 (8 * m + 1) + 2 : ℕ) :=
  (PrivateCoin.uppComplexityFun_le_log_signRank_add_two _).trans <|
    Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (signRank_ombPattern_le m)) 2)

/-- Padded two-party communication family separating `PP^{cc}` from `UPP^{cc}` on
`BitString n × BitString n`. -/
noncomputable def ombPatternCommFamily (n : ℕ) (x y : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ 4 * ombParamLen r = n then
    let r := Nat.find h
    have hA : 4 * ombParamLen r = n := (Nat.find_spec h).2
    have hB : 3 * ombParamLen r ≤ n := by omega
    ombPatternMatrix r
      (pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a))
      (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩)
  else false

/-- **`ombPatternCommFamily ∈ UPPCC`** (with `O(log n)` unbounded-error communication cost). -/
theorem ombPatternCommFamily_mem_UPPCC : ombPatternCommFamily ∈ UPPCC := by
  classical
  refine ⟨fun l => l + 5, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ 4 * ombParamLen r = n
  · set r := Nat.find h
    have hA : 4 * ombParamLen r = n := (Nat.find_spec h).2
    have hB : 3 * ombParamLen r ≤ n := by omega
    let fA (x : BitString n) := pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a)
    let fB (y : BitString n) :=
      pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
    rw [show ombPatternCommFamily n = fun x y => ombPatternMatrix r (fA x) (fB y) from
      funext fun x => funext fun y => by
        simp only [ombPatternCommFamily, h, ↓reduceDIte, r, fA, fB]]
    refine (PrivateCoin.uppComplexityFun_comap_le (ombPatternMatrix r) fA fB).trans
      ((uppComplexityFun_ombPattern_le (ombParamLen r)).trans ?_)
    have hpos : 1 ≤ ombParamLen r := by
      have hr2 : 2 ≤ r := (Nat.find_spec h).1
      exact Nat.mul_pos (by decide) (pow_pos (by omega) 3)
    have hpow : 8 * ombParamLen r + 1 < 2 ^ (Nat.clog 2 n + 3) := by
      have := Nat.le_pow_clog one_lt_two n
      have := Nat.two_pow_pos (Nat.clog 2 n)
      rw [Nat.add_comm, pow_add, show 2 ^ 3 = 8 by decide]
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hpow
    exact_mod_cast (by omega : Nat.log 2 (8 * ombParamLen r + 1) + 2 ≤ (Nat.clog 2 n + 1) + 5)
  · rw [show ombPatternCommFamily n = fun _ _ => false from
      funext fun _ => funext fun _ => by simp only [ombPatternCommFamily, h, ↓reduceDIte]]
    exact PrivateCoin.uppComplexityFun_le_protocol.trans
      ((Protocol.ecomplexity_le_depth (p := .output false) (fun _ _ _ _ => rfl)).trans
        (by exact_mod_cast Nat.zero_le _))

private theorem ombPatternCommFamily_at {r : ℕ} (hr : 2 ≤ r)
    (x y : BitString (4 * ombParamLen r)) :
    ombPatternCommFamily (4 * ombParamLen r) x y =
      ombPatternMatrix r (pmDecodeAlice (ombParamLen r) x)
        (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, by omega⟩) := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ 4 * ombParamLen r' = 4 * ombParamLen r := ⟨r, hr, rfl⟩
  simp only [ombPatternCommFamily, hex, ↓reduceDIte]
  have hfind : Nat.find hex = r :=
    ombParamLen_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.find_spec hex).2)
  generalize_proofs hA hB
  revert hA hB
  rw [hfind]
  exact fun _ _ => rfl

/-- **`ombPatternCommFamily ∉ PPCC`** (`PP` complexity is `Ω(n^{1/3})`). -/
theorem ombPatternCommFamily_notMem_PPCC : ombPatternCommFamily ∉ PPCC := by
  classical
  rintro ⟨p, hp, hbound⟩
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.1 hp
  have hpoly : PolynomiallyBounded (fun k : ℕ => C * (3 * k + 9) ^ d + 2) := by fun_prop
  obtain ⟨k, hk_lt, hk1⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 1)).exists
  set r := 2 ^ k
  have hr2 : 2 ≤ r := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk1
  set n := 4 * ombParamLen r
  have hn_le : n ≤ 2 ^ (3 * k + 7) := by
    have hn_eq : n = 104 * (2 ^ k) ^ 3 := by
      dsimp only [n, ombParamLen, r]
      ring
    rw [hn_eq, ← pow_mul, mul_comm k 3, pow_add, mul_comm (2 ^ (3 * k))]
    exact Nat.mul_le_mul_right _ (by decide : 104 ≤ 2 ^ 7)
  have hclog_le : Nat.clog 2 n + 1 ≤ 3 * k + 8 :=
    Nat.add_le_add_right (Nat.clog_le_of_le_pow hn_le) 1
  have hpp_lb : ((r - 2 : ℕ) : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (ombPatternCommFamily n) := by
    refine (le_ppComplexityFun_ombPattern r).trans ?_
    let embB y : BitString n := fun j =>
      if hj : j.val < 3 * ombParamLen r then pmEncodeBob (ombParamLen r) y ⟨j.val, hj⟩ else false
    have hcomap :=
      PublicCoin.ppComplexityFun_comap_le (ombPatternCommFamily n) (pmEncodeAlice _) embB
    have heq : (fun x y => ombPatternCommFamily n (pmEncodeAlice _ x) (embB y)) =
        ombPatternMatrix r := funext fun x => funext fun y => by
      rw [ombPatternCommFamily_at hr2, show (fun b : Fin (3 * ombParamLen r) =>
          embB y ⟨b.val, by omega⟩) = pmEncodeBob (ombParamLen r) y from
        funext fun b => by simp only [embB, b.isLt, ↓reduceDIte, Fin.eta],
        pmDecodeAlice_encode, pmDecodeBob_encode]
    rwa [heq] at hcomap
  have hpp_ub : PublicCoin.ppComplexityFun (ombPatternCommFamily n) ≤
      ((C * (3 * k + 9) ^ d : ℕ) : ℝ≥0∞) :=
    (hbound n).trans <| Nat.cast_le.mpr <| (hC _).trans <|
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  have hle_nat : r - 2 ≤ C * (3 * k + 9) ^ d := by exact_mod_cast hpp_lb.trans hpp_ub
  omega

/-- **Unconditional exponential communication separation `PP^{cc} ⊂ UPP^{cc}`**
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem PPCC_ssubset_UPPCC : PPCC ⊂ UPPCC :=
  Set.ssubset_iff_subset_ne.mpr ⟨PPCC_subset_UPPCC, fun h =>
    ombPatternCommFamily_notMem_PPCC (h ▸ ombPatternCommFamily_mem_UPPCC)⟩

/-- **`PP` lower bound on `tribes ∘ PM`** [Sherstov2011PatternMatrix] (sharpening
[Sherstov2007]): for every `m : ℕ`,
`m - 2 ≤ PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m))`
(`Ω(n^{1/3})`). -/
theorem le_ppComplexityFun_tribesPattern (m : ℕ) :
    ((m - 2 : ℕ) : ℝ≥0∞) ≤
      PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m)) := by
  by_cases hm : 2 ≤ m
  · exact le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := m - 1) (by omega)
      fun _ hγ _ _ =>
        not_isApproxByDegree_of_not_isPTF (by linarith) (not_isPTF_minskyPapert_of_lt (by omega))
  · simp [show m - 2 = 0 by omega]

end Cslib.Communication
