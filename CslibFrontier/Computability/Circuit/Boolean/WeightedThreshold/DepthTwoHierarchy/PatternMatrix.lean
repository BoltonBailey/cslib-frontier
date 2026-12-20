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
  have hψ0 : ∑ z : Fin n → Bool, ψ z = 0 :=
    (div_eq_zero_iff.mp (by simpa only [fourierCoeff, Fintype.expect_eq_sum_div_card, chi_empty,
      mul_one] using hdual.orth ∅ (Nat.zero_le d))).resolve_right (by positivity)
  simpa only [patternMatrix, Matrix.of_apply, hψ0, mul_zero] using
    sum_patternProj (n := n) (k := k) ψ

private theorem signVal_eq_one_sub_two_toNat (b : Bool) :
    signVal b = 1 - 2 * (b.toNat : ℝ) := by
  cases b <;> norm_num

private theorem abs_sum_patternMatrix_mul_signVal_gt_le {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (u : (Fin n → Fin k → Bool) → ℝ)
    (v : ((Fin n → Fin k) × (Fin n → Bool)) → ℝ) :
    |∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))| ≤
      (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  simp_rw [signVal_eq_one_sub_two_toNat, mul_sub, mul_one, sum_sub_distrib,
    sum_patternMatrix_eq_zero_of_isDualPoly (k := k) hdual, zero_sub, mul_left_comm _ (2 : ℝ),
    ← mul_sum, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhalf := abs_sum_mul_halfspace_le (patternMatrix n k ψ)
    (abs_sum_rect_patternMatrix_le hk (fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS))
      hdual.l1_eq_one) u v
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, ← pow_mul,
    mul_comm k n, Nat.clog_pow 2 (n * k) one_lt_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_pow] at hhalf
  refine (mul_le_mul_of_nonneg_left hhalf (by norm_num)).trans_eq <| by
    rw [mul_assoc ((n : ℝ) * (k : ℝ) + 1), mul_right_comm (√_),
      mul_comm ((k : ℝ) ^ n) ((2 : ℝ) ^ n), Real.mul_self_sqrt (by positivity),
      show (2 : ℝ) ^ (n * k) * ((2 : ℝ) ^ n * (k : ℝ) ^ n) *
          ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1))) =
        ((2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n)) *
          ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n / √((k : ℝ) ^ (d + 1))) by ring,
      mul_one_div_cancel (by positivity)]
    ring

private theorem pointwise_weighted_disc {m s σ W : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h1 : 1 ≤ σ * s) (hs : |s| ≤ 2 * W + 1) :
    |m| - (W + 1) * (|m| - m * σ) ≤ m * s := by
  rcases hσ with rfl | rfl <;> rcases le_total 0 m with hm | hm
  · simp only [abs_of_nonneg hm, mul_one]
    linarith [le_mul_of_one_le_right hm (by linarith : 1 ≤ s)]
  · simp only [abs_of_nonpos hm, mul_one]; linarith [mul_le_mul_of_nonpos_left (abs_le.mp hs).2 hm]
  · simp only [abs_of_nonneg hm, mul_neg_one]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hm]
  · simp only [abs_of_nonpos hm, mul_neg_one]
    linarith [mul_le_mul_of_nonpos_left (by linarith : s ≤ -1) hm]

/-- Signed-margin representation of an integer LTF: setting `c = 2 θ - 1 - ∑ w`, the affine form
`c + ∑ w_j * signVal (b j)` has unit margin `1 ≤ signVal (intLtfEval w θ b) * S`. -/
private theorem intLtfEval_signed_margin {g : ℕ} (w : Fin g → ℤ) (θ : ℤ) (b : Fin g → Bool) :
    1 ≤ signVal (intLtfEval w θ b) *
      ((2 * (θ : ℝ) - 1 - ∑ j : Fin g, (w j : ℝ)) +
        ∑ j : Fin g, (w j : ℝ) * signVal (b j)) := by
  rw [show (2 * (θ : ℝ) - 1 - ∑ j : Fin g, (w j : ℝ)) + ∑ j : Fin g, (w j : ℝ) * signVal (b j) =
      2 * ((θ : ℝ) - ((∑ j : Fin g, w j * ((b j).toNat : ℤ) : ℤ) : ℝ)) - 1 by
    simp only [signVal_eq_one_sub_two_toNat, mul_sub, mul_one, mul_left_comm _ (2 : ℝ),
      sum_sub_distrib, ← mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; ring, intLtfEval]
  set T : ℤ := ∑ j : Fin g, w j * ((b j).toNat : ℤ)
  by_cases hle : θ ≤ T <;> simp only [hle, decide_true, decide_false, signVal_true, signVal_false]
  · linarith [Int.cast_le (R := ℝ).mpr hle]
  · linarith [show (T : ℝ) + 1 ≤ (θ : ℝ) by exact_mod_cast (by omega : T + 1 ≤ θ)]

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
    have hEq x y : F x y = b := by_contra fun hne => by
      linarith [hmargin x y, hS x y,
        show signVal (F x y) * (c + sumF x y) = -(signVal b * (c + sumF x y)) by
          rw [Bool.eq_not_iff.mpr hne, signVal_not, neg_mul]]
    simp only [hEq, ← sum_mul, hsum0, zero_mul, lt_irrefl] at hcorr_pos
  rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hconst false fun x y => by
      simp only [signVal_false, one_mul]; linarith [(abs_le.mp (hsumF x y)).1, not_le.mp hgt]
  · exact hconst true fun x y => by
      simp only [signVal_true, neg_one_mul]; linarith [(abs_le.mp (hsumF x y)).2, not_le.mp hgt]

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
  set E : ℝ := 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))
  rcases le_or_gt γ 0 with hγ | hγ
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [show 0 ≤ E by positivity])
  let M := patternMatrix n k ψ
  set Z : ℝ := (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n
  have hZ_pos : 0 < Z := mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (by omega)) n)
  have hcorr : γ * Z ≤ ∑ x, ∑ y, M x y * signVal (patternFun n k f x y) :=
    (mul_le_mul_of_nonneg_right hdual.corr_ge hZ_pos.le).trans_eq <| by
      simpa only [M, patternMatrix, patternFun, Matrix.of_apply, Z, mul_comm _ Z] using
        (sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))).symm
  have hsum0 : ∑ x, ∑ y, M x y = 0 := sum_patternMatrix_eq_zero_of_isDualPoly hdual
  set W : ℝ := (C.topWeightL1 : ℝ)
  let g j x y : Bool := decide (0 ≤ C.leftScore j x + C.rightScore j y)
  let c : ℝ := 2 * (C.topThreshold : ℝ) - 1 - ∑ j : Fin C.gateCount, (C.topWeight j : ℝ)
  let sumF x y : ℝ := ∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * signVal (g j x y)
  have hS_margin x y : 1 ≤ signVal (patternFun n k f x y) * (c + sumF x y) :=
    hC x y ▸ intLtfEval_signed_margin C.topWeight C.topThreshold (fun j => g j x y)
  have hW_sum : (∑ j : Fin C.gateCount, |(C.topWeight j : ℝ)|) = W := by
    simp only [W, MajOfGtGate.topWeightL1, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  have hsumF_abs x y : |sumF x y| ≤ W :=
    (abs_sum_le_sum_abs _ _).trans <| by simp only [abs_mul, abs_signVal, mul_one, hW_sum, le_refl]
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) =>
    pointwise_weighted_disc (m := M x y) (W := W) (by cases patternFun n k f x y <;> simp)
      (hS_margin x y) (by
        linarith [abs_add_le c (sumF x y), hsumF_abs x y,
          abs_bias_le_of_dual_margin hsum0
            (lt_of_lt_of_le (mul_pos hγ hZ_pos) hcorr) hS_margin hsumF_abs])
  simp only [sum_sub_distrib, ← mul_sum, show ∑ x, ∑ y, |M x y| = Z by
    simpa only [M, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one, Z] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)] at hsum
  have hhi : ∑ x, ∑ y, M x y * (c + sumF x y) ≤ W * E * Z := by
    simp_rw [mul_add, sum_add_distrib, mul_comm (M _ _) c, ← mul_sum, hsum0, mul_zero, zero_add,
      sumF, mul_sum, mul_left_comm (M _ _)]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum fun j _ => (le_abs_self _).trans <| (abs_mul ..).trans_le <|
        mul_le_mul_of_nonneg_left (abs_sum_patternMatrix_mul_signVal_gt_le hk hdual _ _)
          (abs_nonneg _)).trans_eq (by rw [← sum_mul, hW_sum, mul_assoc])
  have hWZ : (1 - (W + 1) * (1 - γ)) * Z ≤ (W + 1) * E * Z := by
    linarith [mul_le_mul_of_nonneg_left hcorr (by positivity : (0 : ℝ) ≤ W + 1),
      show 0 ≤ E * Z by positivity]
  linarith [le_of_mul_le_mul_right hWZ hZ_pos, mul_add (W + 1) (1 - γ) E]

/-- Corollary from approximate-degree inapproximability: if `f` cannot be `ε₀`-approximated in
degree `d`, then every `MajOfGtGate` computing `patternFun n k f` (`1 ≤ k`) satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - ε₀) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {ε₀ : ℝ} {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  rcases le_or_gt 0 ε₀ with hε₀ | hε₀
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
    exact majOfGt_patternFun_lower_bound hk hdual C hC
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [show 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) by positivity])

/-! ### Bit Encoding for `(m, 4)`-Pattern Matrices and `OMB ∘ PM` / `Tribes ∘ PM` -/

/-- Total bit length `7 * m` for an `(m, 4)`-pattern matrix. -/
@[expose] def pmTotalLen (m : ℕ) : ℕ := 7 * m

private theorem pmTotalLen_eq (m : ℕ) : pmTotalLen m = 4 * m + 3 * m := by
  dsimp only [pmTotalLen]; omega

private def pmEncodeAlice (m : ℕ) (x : Fin m → Fin 4 → Bool) : BitString (4 * m) :=
  fun t => x ⟨t.val / 4, by omega⟩ ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩

private def pmDecodeAlice (m : ℕ) (u : BitString (4 * m)) : Fin m → Fin 4 → Bool :=
  fun i a => u ⟨4 * i.val + a.val, by omega⟩

private theorem pmDecodeAlice_encode (m : ℕ) (x : Fin m → Fin 4 → Bool) :
    pmDecodeAlice m (pmEncodeAlice m x) = x :=
  funext fun i => funext fun a => by
    simp [pmDecodeAlice, pmEncodeAlice, Nat.mul_add_div (by decide : 0 < 4),
      Nat.div_eq_of_lt a.isLt, Nat.mod_eq_of_lt a.isLt]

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
    pmDecodeBob m (pmEncodeBob m y) = y :=
  Prod.ext (funext fun i => Fin.ext <| by
      simpa [pmDecodeBob, pmEncodeBob, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 3)] using
        (show ∀ a : Fin 4,
          (a.val.testBit 0).toNat + 2 * (a.val.testBit 1).toNat = a.val by decide) (y.1 i))
    (funext fun i => by simp [pmDecodeBob, pmEncodeBob, Nat.mul_add_div (by decide : 0 < 3)])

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

private theorem ombParamLen_div_ge (r : ℕ) :
    r ≤ ombParamLen r / (24 * r ^ 2 + 2) :=
  (Nat.le_div_iff_mul_le (by positivity)).mpr <| by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) r
    rw [ombParamLen, show r * (24 * r ^ 2 + 2) = 24 * r ^ 3 + 2 * r by ring]
    omega

/-- Lifting a one-sided approximate-degree lower bound `¬ IsApproxByDegree d ε₀ f` on `f` through
the flat `(m, 4)`-pattern matrix `pmFlatEval m f` gives a top-weight lower bound on any
`MajOfThrGate (pmTotalLen m)` computing `pmFlatEval m f`. -/
theorem majOfThr_patternFlat_lower_bound {m d : ℕ} {ε₀ : ℝ}
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((m * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (d + 1)) := by
  refine sqrt_four_pow_succ d ▸ majOfGt_patternFun_lower_bound_of_not_isApproxByDegree (k := 4)
    (by decide) hnot ⟨C.gateCount, C.topWeight, C.topThreshold,
      fun j x => ∑ a : Fin (4 * m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.castAdd (3 * m) a)) *
          ((pmEncodeAlice m x a).toNat : ℝ),
      fun j y => (∑ b : Fin (3 * m),
        C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.natAdd (4 * m) b)) *
          ((pmEncodeBob m y b).toNat : ℝ)) - C.bottomThreshold j⟩ fun x y => ?_
  refine (congrArg (intLtfEval C.topWeight C.topThreshold) (funext fun j => by
      rw [ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
        ← (finCongr (pmTotalLen_eq m).symm).sum_comp, Fin.sum_univ_add]
      simp only [finCongr_apply,
        show ∀ k, Fin.cast (pmTotalLen_eq m) (Fin.cast (pmTotalLen_eq m).symm k) = k from
          fun _ => Fin.ext rfl, Fin.append_left, Fin.append_right]
      rw [← add_sub_assoc, sub_nonneg])).trans
    ((hC fun i => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
      (Fin.cast (pmTotalLen_eq m) i)).trans ?_)
  change patternFun m 4 f
    (pmDecodeAlice m fun a => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.castAdd _ a))
    (pmDecodeBob m fun b => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.natAdd _ b)) = _
  simp only [Fin.append_left, Fin.append_right, pmDecodeAlice_encode, pmDecodeBob_encode]

/-- Algebraic rearrangement of `majOfThr_patternFlat_lower_bound` for one-sided error `1 - 2^{-e}`
(`e ≤ d`): `2 ^ d ≤ (C.topWeightL1 + 1) * (4 * m + 1 + 2 ^ (d - e))`. -/
private theorem two_pow_le_majOfThr_of_not_isApproxByDegree {m d e : ℕ} (hed : e ≤ d)
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d (1 - 1 / (2 : ℝ) ^ e) f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    (2 : ℝ) ^ d ≤ ((C.topWeightL1 : ℝ) + 1) * (4 * (m : ℝ) + 1 + (2 : ℝ) ^ (d - e)) := by
  have hlb := majOfThr_patternFlat_lower_bound hnot C hC
  rw [sub_sub_cancel, pow_succ', mul_div_mul_left _ _ two_ne_zero,
    show 1 / (2 : ℝ) ^ e = (2 : ℝ) ^ (d - e) / (2 : ℝ) ^ d by
      rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (d - e) * (2 : ℝ) ^ e by
          rw [← pow_add, Nat.sub_add_cancel hed],
        ← div_div, div_self (by positivity)],
    ← add_div, ← mul_div_assoc, one_le_div (by positivity)] at hlb
  simpa only [Nat.cast_ofNat, mul_comm (m : ℝ) 4, add_comm ((2 : ℝ) ^ (d - e))] using hlb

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
  · refine (two_pow_le_majOfThr_of_not_isApproxByDegree (e := r - 2) (by omega)
      (not_isApproxByDegree_omb (by positivity) <| by
        rw [one_div, div_inv_eq_mul, mul_comm, ← pow_succ]
        exact (pow_lt_pow_right₀ (by norm_num) (by omega)).trans_le
          (pow_le_pow_right₀ (by norm_num) (ombParamLen_div_ge r))) C hC).trans_eq ?_
    simp only [ombParamLen, show r - (r - 2) = 2 by omega, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]; ring
  · exact ((pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 2)).trans
      (by norm_num : (2 : ℝ) ^ 2 ≤ 1 * 5)).trans <|
      mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (le_add_of_nonneg_left (by positivity)) (by norm_num) (by positivity)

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
  rw [(pmWireEquiv m).sum_comp fun p : Fin m × Fin 4 × Bool =>
      ((-1 : ℝ) ^ p.1.val * (2 : ℝ) ^ p.1.val) *
        ((decide (x p.1 p.2.1 = !p.2.2 ∧ y.1 p.1 = p.2.1 ∧ y.2 p.1 = p.2.2)).toNat : ℝ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← mul_sum, sum_eq_single_of_mem (y.1 i, y.2 i) (mem_univ _) fun ⟨a, b⟩ _ hne => by
    simp [show ¬ (x i a = !b ∧ y.1 i = a ∧ y.2 i = b) from fun ⟨_, ha, hb⟩ =>
      hne (Prod.ext ha.symm hb.symm)]]
  cases hx : x i (y.1 i) <;> cases hy : y.2 i <;> simp [patternProj, hx, hy]

/-- Realizing a `k`-literal conjunction `∀ j, z (p j) = b j` by an integer LTF of `ℓ₁`-weight `≤ k`.
-/
private theorem intLtfEval_conj {N k : ℕ} (p : Fin k → Fin N) (b : Fin k → Bool) :
    let w (t : Fin N) : ℤ := ∑ j : Fin k, if t = p j then (if b j then 1 else -1) else 0
    let θ : ℤ := ∑ j : Fin k, if b j then 1 else 0
    (∑ t : Fin N, (w t).natAbs) ≤ k ∧
      ∀ z : BitString N, intLtfEval w θ z = decide (∀ j : Fin k, z (p j) = b j) := by
  intro w θ
  refine ⟨(sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq <|
    sum_comm.trans (by simp [apply_ite Int.natAbs]), fun z => ?_⟩
  rw [intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    show (∑ t : Fin N, w t * ((z t).toNat : ℤ)) =
      ∑ j : Fin k, (if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) by
      simp_rw [w, sum_mul, ite_mul, zero_mul]
      exact sum_comm.trans (by simp)]
  have hle j : (if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) ≤
      if b j then (1 : ℤ) else 0 := by cases b j <;> cases z (p j) <;> decide
  have heq j : ((if b j then (1 : ℤ) else -1) * ((z (p j)).toNat : ℤ) =
      if b j then (1 : ℤ) else 0) ↔ z (p j) = b j := by cases b j <;> cases z (p j) <;> decide
  exact ⟨fun h j => (heq j).mp (((sum_eq_sum_iff_of_le fun j' _ => hle j').mp
      (le_antisymm (sum_le_sum fun j' _ => hle j') h)) j (mem_univ j)),
    fun h => (sum_congr rfl fun j _ => (heq j).mpr (h j)).ge⟩

/-- **Linear-size `THR_∞ ∘ MAJ_4` upper bound on `OMB ∘ PM`**: for every `m`,
`pmFlatEval m (omb m)` is computed identically by an `8 * m`-gate `ThrOfPolyThrGate (pmTotalLen m)`
with `maxBottomWeightL1 ≤ 4`. -/
theorem exists_thrOfPolyThrGate_ombPattern (m : ℕ) :
    ∃ C : ThrOfPolyThrGate (pmTotalLen m),
      C.gateCount = 8 * m ∧
      C.maxBottomWeightL1 ≤ 4 ∧
      ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m (omb m) z := by
  let pos (idx : Fin (8 * m)) : Fin 4 → Fin (pmTotalLen m) :=
    let ⟨i, a, _⟩ := pmWireEquiv m idx
    ![⟨4 * i.val + a.val, by dsimp only [pmTotalLen]; omega⟩,
      ⟨4 * m + 3 * i.val, by dsimp only [pmTotalLen]; omega⟩,
      ⟨4 * m + (3 * i.val + 1), by dsimp only [pmTotalLen]; omega⟩,
      ⟨4 * m + (3 * i.val + 2), by dsimp only [pmTotalLen]; omega⟩]
  let req (idx : Fin (8 * m)) : Fin 4 → Bool :=
    let ⟨_, a, b⟩ := pmWireEquiv m idx
    ![!b, a.val.testBit 0, a.val.testBit 1, b]
  refine ⟨⟨8 * m, fun idx => (-1 : ℝ) ^ (pmWireEquiv m idx).1.val *
      (2 : ℝ) ^ (pmWireEquiv m idx).1.val, 1,
    fun idx t => ∑ j : Fin 4, if t = pos idx j then (if req idx j then 1 else -1) else 0,
    fun idx => ∑ j : Fin 4, if req idx j then 1 else 0⟩,
    rfl, Finset.sup_le fun idx _ => (intLtfEval_conj (pos idx) (req idx)).1, fun z => ?_⟩
  rw [pmFlatEval, ombPattern_eq_ltfEval, ThrOfPolyThrGate.eval]
  refine congrArg (ltfEval _ 1) (funext fun idx => ?_)
  rw [(intLtfEval_conj (pos idx) (req idx)).2 z, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, pos, req,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact and_congr_right fun _ => and_assoc.symm.trans <| and_congr_left fun _ =>
    (show ∀ (b0 b1 : Bool) (a' : Fin 4), (b0 = a'.val.testBit 0 ∧ b1 = a'.val.testBit 1) ↔
      (⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ : Fin 4) = a' by decide) _ _ _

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
  generalize_proofs hspec
  revert hspec
  rw [ombParamLen_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (Nat.find_spec hex).2)]
  exact fun _ => rfl

/-- **`ombPatternLang ∈ ThrOfPolyThrClass`**: computed by linear-size `THR_∞ ∘ MAJ_4` circuits. -/
theorem ombPatternLang_mem_thrOfPolyThrClass :
    (ombPatternLang : Set (List Bool)) ∈ ThrOfPolyThrClass := by
  classical
  refine ⟨fun n => 2 * n + 4, by fun_prop, fun n => ?_⟩
  have hiff (C : ThrOfPolyThrGate n) (hC : ∀ x, C.eval x = ombPatternSlice n x) x :
      List.ofFn x ∈ (ombPatternLang : Set (List Bool)) ↔ C.eval x = true :=
    Language.ofFn_mem_ofSlices.trans (by rw [hC x])
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n
  · obtain ⟨C, hcnt, hbot, heval⟩ := exists_thrOfPolyThrGate_ombPattern (ombParamLen (Nat.find h))
    have hspec : pmTotalLen (ombParamLen (Nat.find h)) = n := (Nat.find_spec h).2
    refine ⟨⟨C.gateCount, C.topWeight, C.topThreshold,
        fun j a => C.bottomWeight j (Fin.cast hspec.symm a), C.bottomThreshold⟩,
      by simp only [hcnt, pmTotalLen] at hspec ⊢; omega,
      (sup_congr rfl fun j _ =>
        (finCongr hspec.symm).sum_comp fun a => (C.bottomWeight j a).natAbs).trans_le
        (hbot.trans (Nat.le_add_left 4 _)),
      hiff _ fun x => by
        simp only [ombPatternSlice, h, ↓reduceDIte, ← heval, ThrOfPolyThrGate.eval]
        exact congrArg (ltfEval C.topWeight C.topThreshold) (funext fun j =>
          congrArg (fun s => decide (C.bottomThreshold j ≤ s)) ((finCongr hspec).sum_comp _).symm)⟩
  · exact ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, Nat.zero_le _,
      by simp [ThrOfPolyThrGate.maxBottomWeightL1],
      hiff _ fun x => by simp [ombPatternSlice, h, ThrOfPolyThrGate.eval, ltfEval]⟩

/-- **`ombPatternLang ∉ MajOfThrClass`** [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
theorem ombPatternLang_notMem_majOfThrClass :
    (ombPatternLang : Set (List Bool)) ∉ MajOfThrClass := by
  rintro ⟨s, hs, hL⟩
  obtain ⟨r, hlt, hr⟩ :=
    ((((hs.comp (by fun_prop : PolynomiallyBounded fun r => 7 * (26 * r ^ 3))).add
      (PolynomiallyBounded.const 1)).mul
      (by fun_prop : PolynomiallyBounded fun r => 104 * r ^ 3 + 5)).eventually_lt_two_pow.and
        (Filter.eventually_ge_atTop 3)).exists
  obtain ⟨C, hW, heval⟩ := hL (pmTotalLen (ombParamLen r))
  linarith [show ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) < (2 : ℝ) ^ r by
      exact_mod_cast (Nat.mul_le_mul_right _ (Nat.add_le_add_right hW 1)).trans_lt hlt,
    two_pow_le_majOfThr_ombPattern C fun z => Bool.eq_iff_iff.mpr <| (heval z).symm.trans
      (Language.ofFn_mem_ofSlices.trans (by rw [ombPatternSlice_at (by omega)]))]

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
  · refine (two_pow_le_majOfThr_of_not_isApproxByDegree le_rfl (not_isApproxByDegree_of_not_isPTF
      (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (m - 1) by positivity])
      (not_isPTF_minskyPapert_of_lt (by omega))) C hC).trans_eq ?_
    simp only [Nat.sub_self, pow_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  · exact (by rw [show m - 1 = 0 by omega, pow_zero] : (2 : ℝ) ^ (m - 1) = 1).trans_le <|
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3])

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
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (add_nonneg (Nat.cast_nonneg _)
    (ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1))] at hlt
  have hlb := sqrt_four_pow_succ d ▸
    PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree
      (k := 4) (by decide) (by linarith : (0 : ℝ) ≤ 1 - γ)
      (hnot γ hγ hγ1 (by linarith [Nat.cast_nonneg (α := ℝ) c])) hsol hc
  have hlog_ge := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
    (show (2 : ℝ) ^ d ≤ (2 : ℝ) ^ c * (1 / (2 * γ)) by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact (show (2 : ℝ) ^ d * (2 * γ) = (1 - γ - 2 * (1 / 2 - γ)) * (2 : ℝ) ^ (d + 1) by
        simp only [pow_succ]; ring).trans_le hlb)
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
      fun γ hγ _ hlog => not_isApproxByDegree_omb hγ <| lt_of_lt_of_le ((div_lt_iff₀ hγ).mpr ?_)
        (pow_le_pow_right₀ (by norm_num) (ombParamLen_div_ge r))
    have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast,
      div_lt_iff₀ (by positivity)] at hpow
    rw [show (2 : ℝ) ^ r * γ = 2 * ((2 : ℝ) ^ (r - 2) * (2 * γ)) by
      simp only [show (2 : ℝ) ^ r = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (r - 2) by
        rw [← pow_add, show 2 + (r - 2) = r by omega]]; ring]
    linarith
  · simp [show r - 2 = 0 by omega]

/-- **Sign-rank linear upper bound on `OMB ∘ PM`**: for every `m`,
`signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1`. -/
theorem signRank_ombPattern_le (m : ℕ) :
    signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1 := by
  let g (idx : Fin (8 * m)) (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :=
    let ⟨i, a, b⟩ := pmWireEquiv m idx
    decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)
  rw [show patternFun m 4 (omb m) = fun x y =>
      ltfEval (fun idx => (-1 : ℝ) ^ (pmWireEquiv m idx).1.val *
        (2 : ℝ) ^ (pmWireEquiv m idx).1.val) 1
        (fun idx => g idx x y) from funext fun x => funext fun y => ombPattern_eq_ltfEval m x y]
  refine (signRank_le_of_realThreshold _ 1 g).trans <| Nat.add_comm 1 (8 * m) ▸
    Nat.add_le_add_left ((sum_le_sum (g := fun _ => 1) fun idx _ => ?_).trans_eq (by simp)) 1
  let p := pmWireEquiv m idx
  exact (Matrix.ext fun x y => by
    simp only [communicationMatrix_apply, Matrix.vecMulVec_apply, g, p, decide_eq_true_eq]
    split_ifs <;> simp_all : communicationMatrix ℝ (g idx) = Matrix.vecMulVec
      (fun x => if x p.1 p.2.1 = !p.2.2 then (1 : ℝ) else 0)
      (fun y => if y.1 p.1 = p.2.1 ∧ y.2 p.1 = p.2.2 then 1 else 0)) ▸ Matrix.rank_vecMulVec_le _ _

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
    rw [show ombPatternCommFamily n = fun x y => ombPatternMatrix r
        (pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a))
        (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt (by omega)⟩) from
      funext fun x => funext fun y => by simp only [ombPatternCommFamily, h, ↓reduceDIte, r]]
    exact (PrivateCoin.uppComplexityFun_comap_le (ombPatternMatrix r) _ _).trans <|
      (uppComplexityFun_ombPattern_le (ombParamLen r)).trans <| Nat.cast_le.mpr <| by
        have : Nat.log 2 (8 * ombParamLen r + 1) < Nat.clog 2 n + 3 :=
          Nat.log_lt_of_lt_pow (by omega)
            (by linarith [pow_add 2 (Nat.clog 2 n) 3, Nat.le_pow_clog one_lt_two n,
              Nat.two_pow_pos (Nat.clog 2 n)])
        dsimp only; omega
  · exact (show ombPatternCommFamily n = fun _ _ => false from funext fun _ => funext fun _ => by
        simp [ombPatternCommFamily, h]) ▸ PrivateCoin.uppComplexityFun_le_protocol.trans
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
  generalize_proofs hA hB
  revert hA hB
  rw [ombParamLen_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.find_spec hex).2)]
  exact fun _ _ => rfl

/-- **`ombPatternCommFamily ∉ PPCC`** (`PP` complexity is `Ω(n^{1/3})`). -/
theorem ombPatternCommFamily_notMem_PPCC : ombPatternCommFamily ∉ PPCC := by
  classical
  rintro ⟨p, hp, hbound⟩
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.1 hp
  obtain ⟨k, hk_lt, hk1⟩ := ((by fun_prop : PolynomiallyBounded
    fun k : ℕ => C * (3 * k + 9) ^ d + 2).eventually_lt_two_pow.and
      (Filter.eventually_ge_atTop 1)).exists
  set n := 4 * ombParamLen (2 ^ k)
  have hclog_le : Nat.clog 2 n ≤ 3 * k + 7 := Nat.clog_le_of_le_pow
    ((show n = (2 ^ k) ^ 3 * 104 by dsimp only [n, ombParamLen]; ring).trans_le <|
      (pow_add 2 (3 * k) 7).symm ▸ mul_comm k 3 ▸ pow_mul 2 k 3 ▸
        Nat.mul_le_mul_left _ (by decide : 104 ≤ 2 ^ 7))
  let embB y : BitString n := fun j =>
    if hj : j.val < 3 * ombParamLen (2 ^ k) then
      pmEncodeBob (ombParamLen (2 ^ k)) y ⟨j.val, hj⟩ else false
  have hcomap := PublicCoin.ppComplexityFun_comap_le (ombPatternCommFamily n) (pmEncodeAlice _) embB
  rw [show (fun x y => ombPatternCommFamily n (pmEncodeAlice _ x) (embB y)) =
      ombPatternMatrix (2 ^ k) from funext fun x => funext fun y => by
      rw [ombPatternCommFamily_at ((by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk1),
        pmDecodeAlice_encode,
        show (fun b : Fin (3 * ombParamLen (2 ^ k)) => embB y ⟨b.val, by omega⟩) =
          pmEncodeBob (ombParamLen (2 ^ k)) y from funext fun b => by simp [embB, b.isLt],
        pmDecodeBob_encode]] at hcomap
  have hle_nat : 2 ^ k - 2 ≤ C * (3 * k + 9) ^ d := by exact_mod_cast
    ((le_ppComplexityFun_ombPattern (2 ^ k)).trans hcomap).trans <| (hbound n).trans <|
      Nat.cast_le.mpr <| (hC _).trans <| Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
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
