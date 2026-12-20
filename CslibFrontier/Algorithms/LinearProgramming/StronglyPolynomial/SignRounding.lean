/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign-Preserving Lattice Rounding and LLL Short-Prefix Bridges

This module formalizes Appendix A of [OpenAI2026StronglyPolynomialLP]: simultaneous Dirichlet
approximation, signed-radix packing of bounded integer directions, projection-descent existence
of dimension-bounded integer sign representatives (`exists_bounded_sign_representative`), and
the LLL short-prefix span lemma unified directly onto
`Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)` from
`CslibFrontier.Algorithms.LatticeReduction.Reduced`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.radixDigits`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.leadingSign`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.radixVector`: big-endian signed radix
  packing of short integer directions.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.realCoordinates`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundingResidual`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundingDirection`: normalized orthogonal
  residual for dimension descent.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.directionBound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.comparisonRadix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.precisionExponent`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.searchDenominator`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.searchPrecision`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.radixWidth`: explicit polynomial
  precision and radix bounds.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.simultaneous_dirichlet`: simultaneous
  Dirichlet approximation with denominator `≤ Q ^ p`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.sign_dotProduct_radixVector`: sign of an
  integer linear form against a packed radix vector equals its `leadingSign`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_bounded_sign_representative`:
  existence of a bounded integer vector preserving the exact sign (including `0`) of every
  integer linear form with `ℓ₁` norm at most `M`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.lll_short_prefix_support`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.lll_short_prefix_of_coefficients`:
  short-prefix spanning property for any `Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)`
  basis.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Appendix A
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Lattice.{Dirichlet,Radix,Projection,Induction}` and
  `OAI.Optimization.LinearProgramming.Lattice.{Rounding,Precision,LLL}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset InnerProductSpace SignType Submodule WithLp
open Cslib.Algorithms.LatticeReduction
open scoped BigOperators RealInnerProductSpace

section DirichletApproximation

/-- Simultaneous Dirichlet approximation via pigeonholing `Q ^ p + 1` multiples into `Q ^ p`
fractional-part cells. -/
theorem simultaneous_dirichlet {p Q : ℕ} (hQ : 0 < Q) (u : Fin p → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ p ∧ ∃ z : Fin p → ℤ,
      ∀ i, |(q : ℝ) * u i - z i| ≤ 1 / (Q : ℝ) := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let pos (k : ℕ) (i : Fin p) := (Q : ℝ) * Int.fract ((k : ℝ) * u i)
  have hpos k i : 0 ≤ pos k i := mul_nonneg hQ'.le (Int.fract_nonneg _)
  let cell (k : Fin (Q ^ p + 1)) (i : Fin p) : Fin Q :=
    ⟨⌊pos k i⌋₊, (Nat.floor_lt (hpos _ _)).2 (mul_lt_of_lt_one_right hQ' (Int.fract_lt_one _))⟩
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  obtain ⟨x, y, hlt, heq⟩ : ∃ x y : Fin (Q ^ p + 1), x < y ∧ cell x = cell y :=
    hne.lt_or_gt.elim (fun h => ⟨x, y, h, hxy⟩) (fun h => ⟨y, x, h, hxy.symm⟩)
  refine ⟨y.val - x.val, Nat.sub_pos_of_lt hlt,
    (Nat.sub_le ..).trans (Nat.le_of_lt_succ y.isLt),
    fun i => ⌊(y.val : ℝ) * u i⌋ - ⌊(x.val : ℝ) * u i⌋, fun i => ?_⟩
  have hc : ⌊pos y.val i⌋₊ = ⌊pos x.val i⌋₊ := congrArg Fin.val (congrFun heq.symm i)
  have diff : |pos y.val i - pos x.val i| ≤ 1 := abs_le.mpr
    ⟨by linarith [Nat.floor_le (hpos x.val i), hc ▸ Nat.floor_le (hpos y.val i),
        Nat.lt_floor_add_one (pos x.val i), hc ▸ Nat.lt_floor_add_one (pos y.val i)],
     by linarith [Nat.floor_le (hpos x.val i), hc ▸ Nat.floor_le (hpos y.val i),
        Nat.lt_floor_add_one (pos x.val i), hc ▸ Nat.lt_floor_add_one (pos y.val i)]⟩
  rw [le_div_iff₀ hQ', ← abs_of_pos hQ', ← abs_mul]
  convert diff using 2
  simp only [pos, Int.fract, Nat.cast_sub hlt.le, Int.cast_sub]
  ring

/-- Stability of simultaneous approximation under coordinatewise input perturbation. -/
theorem simultaneous_approximation_stable {p : ℕ} (u u' : Fin p → ℝ)
    (z : Fin p → ℤ) (q : ℕ) (α ε : ℝ)
    (hα : ∀ i, |u i - u' i| ≤ α) (hq : (q : ℝ) * α ≤ ε / 2)
    (hz : ∀ i, |(q : ℝ) * u' i - z i| ≤ ε / 2) :
    ∀ i, |(q : ℝ) * u i - z i| ≤ ε := fun i => by
  rw [show (q : ℝ) * u i - z i = q * (u i - u' i) + (q * u' i - z i) by ring]
  have h1 := (mul_le_mul_of_nonneg_left (hα i) (Nat.cast_nonneg q)).trans hq
  have h2 := (abs_add_le ((q : ℝ) * (u i - u' i)) ((q : ℝ) * u' i - z i)).trans_eq
    (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)])
  linarith [hz i]

end DirichletApproximation

section RadixPacking

variable {ι : Type*}

/-- Signed-digit base-`B` expansion, most significant digit first. -/
@[expose] def radixDigits (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => B ^ ds.length * d + radixDigits B ds

/-- Sign of the first nonzero digit in a list (zero if all digits vanish). -/
@[expose] def leadingSign : List ℤ → SignType
  | [] => 0
  | d :: ds => if d = 0 then leadingSign ds else sign d

/-- Magnitude bound `|radixDigits B ds| < B ^ ds.length` for digits strictly below `B`. -/
theorem abs_radixDigits_lt {B : ℤ} (hB : 0 < B) {ds : List ℤ}
    (hd : ∀ d ∈ ds, |d| < B) : |radixDigits B ds| < B ^ ds.length := by
  induction ds with
  | nil => simp [radixDigits]
  | cons d ds ih =>
    have hhead : |d| ≤ B - 1 := Int.le_sub_one_of_lt (hd d List.mem_cons_self)
    have htail := ih fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have hp : 0 ≤ B ^ ds.length := pow_nonneg hB.le _
    have hstep : |radixDigits B (d :: ds)| < B ^ ds.length * (B - 1) + B ^ ds.length := by
      rw [radixDigits]
      refine (abs_add_le (B ^ ds.length * d) (radixDigits B ds)).trans_lt ?_
      rw [abs_mul, abs_of_nonneg hp]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hhead hp) htail
    exact hstep.trans_eq (by simp [pow_succ]; ring)

/-- The sign of a bounded signed-digit expansion equals its `leadingSign`. -/
theorem sign_radixDigits {B : ℤ} (hB : 0 < B) {ds : List ℤ}
    (hd : ∀ d ∈ ds, |d| < B) : sign (radixDigits B ds) = leadingSign ds := by
  induction ds with
  | nil => simp [radixDigits, leadingSign]
  | cons d ds ih =>
    have ht : ∀ x ∈ ds, |x| < B := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have hr := abs_lt.mp (abs_radixDigits_lt hB ht)
    have hp := pow_pos hB ds.length
    rw [radixDigits, leadingSign]
    split_ifs with h
    · simpa [h] using ih ht
    · rcases lt_or_gt_of_ne h with hn | hn
      · rw [sign_neg hn, sign_neg (by nlinarith [Int.le_sub_one_of_lt hn, hr.2])]
      · rw [sign_pos hn, sign_pos (by nlinarith [Int.add_one_le_of_lt hn, hr.1])]

/-- Pack a list of integer vectors in base `B`, most significant direction first. -/
@[expose] def radixVector (B : ℤ) : List (ι → ℤ) → (ι → ℤ)
  | [] => 0
  | z :: zs => B ^ zs.length • z + radixVector B zs

/-- Coordinatewise evaluation of `radixVector` agrees with `radixDigits`. -/
theorem radixVector_apply (B : ℤ) (zs : List (ι → ℤ)) (i : ι) :
    radixVector B zs i = radixDigits B (zs.map (fun z => z i)) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [radixVector, radixDigits, ih, zsmul_eq_mul]

/-- Dot products commute with `radixVector`. -/
theorem dotProduct_radixVector [Fintype ι] (a : ι → ℤ) (B : ℤ) (zs : List (ι → ℤ)) :
    dotProduct a (radixVector B zs) = radixDigits B (zs.map (dotProduct a)) := by
  induction zs with
  | nil => simp [radixVector, radixDigits]
  | cons z zs ih =>
    simp only [radixVector, dotProduct_add, ih, List.map_cons, radixDigits, List.length_map]
    rw [dotProduct_smul]
    rfl

/-- `ℓ₁`–`ℓ_∞` Hölder bound for integer dot products. -/
theorem abs_dotProduct_le [Fintype ι] (a z : ι → ℤ) {D : ℤ}
    (hz : ∀ i, |z i| ≤ D) : |dotProduct a z| ≤ (∑ i, |a i|) * D := by
  rw [dotProduct, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _))

/-- For any integer form of `ℓ₁` norm at most `M` with `M * D < B`, the sign against
`radixVector B zs` equals the `leadingSign` of the individual dot products. -/
theorem sign_dotProduct_radixVector [Fintype ι] {B M D : ℤ}
    (hB : 0 < B) (hD : 0 ≤ D) (hMD : M * D < B)
    (zs : List (ι → ℤ)) (hz : ∀ z ∈ zs, ∀ i, |z i| ≤ D)
    (a : ι → ℤ) (ha : ∑ i, |a i| ≤ M) :
    sign (dotProduct a (radixVector B zs)) = leadingSign (zs.map (dotProduct a)) := by
  rw [dotProduct_radixVector]
  apply sign_radixDigits hB
  intro n hn
  obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hn
  exact ((abs_dotProduct_le a z (hz z hmem)).trans
    (mul_le_mul_of_nonneg_right ha hD)).trans_lt hMD

/-- Entrywise bound `|radixVector B zs i| < B ^ zs.length`. -/
theorem abs_radixVector_lt {B : ℤ} (hB : 0 < B) (zs : List (ι → ℤ))
    (hz : ∀ z ∈ zs, ∀ i, |z i| < B) (i : ι) : |radixVector B zs i| < B ^ zs.length := by
  rw [radixVector_apply, ← List.length_map (f := fun z : ι → ℤ => z i) (as := zs)]
  apply abs_radixDigits_lt hB
  intro d hd
  obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hd
  exact hz z hmem i

end RadixPacking

section ProjectionDescent

variable {p : ℕ}

/-- Real coordinate embedding of an integer vector. -/
@[expose] def realCoordinates (a : Fin p → ℤ) : Fin p → ℝ := fun i => a i

/-- Component of `v` orthogonal to the accumulated subspace `S`. -/
@[expose] noncomputable def roundingResidual (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 v - S.starProjection (toLp 2 v)

/-- `ℓ_∞`-normalized orthogonal residual direction. -/
@[expose] noncomputable def roundingDirection (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => roundingResidual S v i / ‖(roundingResidual S v).ofLp‖

/-- `roundingResidual S v = 0` iff `toLp 2 v ∈ S`. -/
theorem roundingResidual_eq_zero_iff (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) : roundingResidual S v = 0 ↔ toLp 2 v ∈ S := by
  rw [roundingResidual, sub_eq_zero, eq_comm, S.starProjection_eq_self_iff]

private theorem infNorm_residual_pos (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) : 0 < ‖(roundingResidual S v).ofLp‖ :=
  norm_pos_iff.mpr fun he =>
    hv ((roundingResidual_eq_zero_iff S v).mp (by ext i; exact congrFun he i))

private theorem real_dotProduct_cast (a z : Fin p → ℤ) :
    realCoordinates a ⬝ᵥ realCoordinates z = (a ⬝ᵥ z : ℤ) := by
  simp [dotProduct, realCoordinates]

private theorem real_dotProduct_error (a : Fin p → ℤ) (x y : Fin p → ℝ) (ε : ℝ)
    (h : ∀ i, |x i - y i| ≤ ε) :
    |realCoordinates a ⬝ᵥ x - realCoordinates a ⬝ᵥ y| ≤ (∑ i, |(a i : ℝ)|) * ε := by
  rw [show realCoordinates a ⬝ᵥ x - realCoordinates a ⬝ᵥ y = ∑ i, (a i : ℝ) * (x i - y i) by
    simp [dotProduct, realCoordinates, mul_sub, Finset.sum_sub_distrib], Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private theorem small_error_sign {r c : ℝ} {k : ℤ} (hc : 0 < c) (hk : k ≠ 0)
    (he : |c * r - k| < 1) : sign k = sign r := by
  rcases hk.lt_or_gt with hneg | hpos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    rw [sign_neg hneg, sign_neg (by nlinarith [(abs_lt.mp he).2])]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
    rw [sign_pos hpos, sign_pos (by nlinarith [(abs_lt.mp he).1])]

/-- Nonvanishing integer dot products against a tight approximation of `roundingDirection`
preserve the sign of `realCoordinates a ⬝ᵥ v`. -/
theorem roundingDirection_sign (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) (q : ℕ) (hq : 0 < q) (z a : Fin p → ℤ)
    (ε : ℝ) (he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ ε)
    (hsmall : (∑ i, |(a i : ℝ)|) * ε < 1)
    (hvanish : ∀ x ∈ S, realCoordinates a ⬝ᵥ x.ofLp = 0) (hdot : a ⬝ᵥ z ≠ 0) :
    sign (a ⬝ᵥ z) = sign (realCoordinates a ⬝ᵥ v) := by
  have hres : realCoordinates a ⬝ᵥ (roundingResidual S v).ofLp = realCoordinates a ⬝ᵥ v := by
    change realCoordinates a ⬝ᵥ (v - (S.starProjection (toLp 2 v)).ofLp) = _
    rw [dotProduct_sub, hvanish _ (S.starProjection_apply_mem _), sub_zero]
  have hscale : realCoordinates a ⬝ᵥ (fun i => (q : ℝ) * roundingDirection S v i) =
      ((q : ℝ) / ‖(roundingResidual S v).ofLp‖) * (realCoordinates a ⬝ᵥ v) := by
    rw [← hres, dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [roundingDirection]; ring
  have h := (real_dotProduct_error a _ (realCoordinates z) ε he).trans_lt hsmall
  rw [hscale, real_dotProduct_cast] at h
  exact small_error_sign (div_pos (Nat.cast_pos.mpr hq) (infNorm_residual_pos S v hv)) hdot h

/-- Every coordinate of `roundingDirection S v` has absolute value at most `1`. -/
theorem abs_roundingDirection_le_one (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (i : Fin p) : |roundingDirection S v i| ≤ 1 := by
  by_cases h : (roundingResidual S v).ofLp = 0
  · simp [roundingDirection, h]
  · rw [roundingDirection, abs_div, abs_of_nonneg (norm_nonneg _),
      div_le_one (norm_pos_iff.mpr h)]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (roundingResidual S v).ofLp i)

/-- Tight integer approximation to `roundingDirection S v` lies strictly outside `S`. -/
theorem roundingDirection_not_mem (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) (q : ℕ) (hq : 0 < q) (z : Fin p → ℤ)
    (ε : ℝ) (he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ ε)
    (hsmall : (p : ℝ) * ε ^ 2 < 1) : toLp 2 (realCoordinates z) ∉ S := by
  let w := roundingResidual S v
  let c : ℝ := (q : ℝ) / ‖w.ofLp‖
  let x := c • w
  let y := toLp 2 (realCoordinates z)
  have hn : 0 < ‖w.ofLp‖ := infNorm_residual_pos S v hv
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr hq) hn
  have hx : 1 ≤ ‖x‖ := by
    have hnorm : ‖w.ofLp‖ ≤ ‖w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr (PiLp.norm_apply_le w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (by exact_mod_cast hq : (1 : ℝ) ≤ q).trans
      ((div_mul_cancel₀ _ hn.ne').symm.trans_le (mul_le_mul_of_nonneg_left hnorm hc.le))
  have hdist : ‖x - y‖ ^ 2 < 1 := by
    calc
      ‖x - y‖ ^ 2 = ∑ i, ‖(x - y) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _i : Fin p, ε ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by
        rw [Real.norm_eq_abs]
        convert he i using 2
        change c * w i - z i = (q : ℝ) * (w i / ‖w.ofLp‖) - z i
        dsimp only [c]
        ring) 2
      _ < 1 := by simpa using hsmall
  intro hy
  have hxy : inner ℝ x y = 0 := by
    have hperp : inner ℝ w y = 0 := Submodule.starProjection_inner_eq_zero _ _ hy
    simp [x, inner_smul_left, hperp]
  nlinarith [norm_sub_sq_eq_norm_sq_add_norm_sq_real hxy, sq_nonneg ‖y‖, sq_nonneg (‖x‖ - 1)]

/-- Combined independence and sign-preservation step at Dirichlet precision `1 / (4 p M)`. -/
theorem roundingProjectionStep (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) {M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (q : ℕ) (hq : 0 < q) (z : Fin p → ℤ)
    (he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ 1 / (4 * (p : ℝ) * M)) :
    toLp 2 (realCoordinates z) ∉ S ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
        (∀ x ∈ S, realCoordinates a ⬝ᵥ x.ofLp = 0) → a ⬝ᵥ z ≠ 0 →
        sign (a ⬝ᵥ z) = sign (realCoordinates a ⬝ᵥ v) := by
  let ε : ℝ := 1 / (4 * (p : ℝ) * M)
  have hεp : (p : ℝ) * ε ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    linarith [mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 4 * p)]
  have hεM : (M : ℝ) * ε ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
    linarith [mul_le_mul_of_nonneg_left hp' (by positivity : (0 : ℝ) ≤ 4 * M)]
  refine ⟨roundingDirection_not_mem S v hv q hq z ε he ?_, fun a ha hvanish hdot =>
    roundingDirection_sign S v hv q hq z a ε he ?_ hvanish hdot⟩
  · have hε1 : ε ≤ 1 := (div_le_one (by positivity)).mpr <| by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hM
    calc (p : ℝ) * ε ^ 2 = (p : ℝ) * ε * ε := by ring
      _ ≤ (1 / 4) * 1 := mul_le_mul hεp hε1 (by positivity) (by norm_num)
      _ < 1 := by norm_num
  · have ha' : (∑ i, |(a i : ℝ)|) ≤ (M : ℝ) := by exact_mod_cast ha
    exact ((mul_le_mul_of_nonneg_right ha' (by positivity)).trans hεM).trans_lt (by norm_num)

private def formMap (a : Fin p → ℤ) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ where
  toFun x := dotProduct (fun i => (a i : ℝ)) x.ofLp
  map_add' x y := dotProduct_add _ x.ofLp y.ofLp
  map_smul' r x := dotProduct_smul r _ x.ofLp

/-- A form vanishing on `S` and on `z` vanishes on `S ⊔ span ℝ {z}`. -/
theorem annihilates_span_extension (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (a z : Fin p → ℤ) (hS : ∀ y ∈ S, dotProduct (fun i => (a i : ℝ)) y.ofLp = 0)
    (hz : dotProduct a z = 0) :
    ∀ y ∈ S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))},
      dotProduct (fun i => (a i : ℝ)) y.ofLp = 0 := by
  have hKer : S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))} ≤ LinearMap.ker (formMap a) :=
    sup_le hS (Submodule.span_le.mpr <| by
      rintro y rfl
      change (∑ i, (a i : ℝ) * (z i : ℝ)) = 0
      exact_mod_cast hz)
  exact fun y hy => hKer hy

/-- Dimension-descent construction of at most `p` bounded integer comparison directions. -/
theorem exists_comparison_directions (v : Fin p → ℝ) (M D : ℤ)
    (step : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin p)), toLp 2 v ∉ S →
      ∃ z : Fin p → ℤ, (∀ i, |z i| ≤ D) ∧ (toLp 2 (fun i => (z i : ℝ)) ∉ S) ∧
        ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
          (∀ y ∈ S, dotProduct (fun i => (a i : ℝ)) y.ofLp = 0) →
          dotProduct a z ≠ 0 →
            sign (dotProduct a z) = sign (dotProduct (fun i => (a i : ℝ)) v)) :
    ∃ zs : List (Fin p → ℤ), zs.length ≤ p ∧ (∀ z ∈ zs, ∀ i, |z i| ≤ D) ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
        leadingSign (zs.map (dotProduct a)) = sign (dotProduct (fun i => (a i : ℝ)) v) := by
  classical
  have go (k : ℕ) (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
      (hk : p ≤ Module.finrank ℝ S + k) :
      ∃ zs : List (Fin p → ℤ), zs.length ≤ k ∧ (∀ z ∈ zs, ∀ i, |z i| ≤ D) ∧
        ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
          (∀ y ∈ S, dotProduct (fun i => (a i : ℝ)) y.ofLp = 0) →
          leadingSign (zs.map (dotProduct a)) = sign (dotProduct (fun i => (a i : ℝ)) v) := by
    induction k generalizing S with
    | zero =>
      have ht := Submodule.eq_top_of_finrank_eq (le_antisymm S.finrank_le (by
        rw [finrank_euclideanSpace_fin]; omega))
      exact ⟨[], by simp, by simp, fun a _ ha => by
        simp only [List.map_nil, leadingSign, ha (toLp 2 v) (ht ▸ Submodule.mem_top), sign_zero]⟩
    | succ k ih =>
      by_cases hv : toLp 2 v ∈ S
      · exact ⟨[], by simp, by simp, fun a _ ha => by
          simp only [List.map_nil, leadingSign, ha (toLp 2 v) hv, sign_zero]⟩
      obtain ⟨z, hz, hnew, htest⟩ := step S hv
      let T := S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))}
      have hdim : Module.finrank ℝ S < Module.finrank ℝ T :=
        Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne (le_sup_left : S ≤ T) fun h =>
          hnew (h.symm ▸ (le_sup_right : _ ≤ T) (Submodule.subset_span (Set.mem_singleton _)))
      obtain ⟨zs, hlen, hbound, hall⟩ := ih T (by omega)
      refine ⟨z :: zs, by simpa using hlen, fun z' hz' =>
        (List.mem_cons.mp hz').elim (· ▸ hz) (hbound z'), fun a ha hS => ?_⟩
      simp only [List.map_cons, leadingSign]
      split_ifs with hzero
      · exact hall a ha (annihilates_span_extension S a z hS hzero)
      · exact htest a ha hS hzero
  obtain ⟨zs, hlen, hb, hall⟩ := go p ⊥ (by simp)
  exact ⟨zs, hlen, hb, fun a ha => hall a ha fun y hy => by
    rw [(Submodule.mem_bot ℝ).mp hy, WithLp.ofLp_zero, dotProduct_zero]⟩

end ProjectionDescent

section SignRepresentatives

/-- Uniform bound for one Dirichlet comparison direction at precision `1 / (4 p M)`. -/
@[expose] def directionBound (p M : ℕ) : ℕ := (4 * p * M) ^ p + 1

/-- Radix base used to pack at most `p` bounded integer comparison directions. -/
@[expose] def comparisonRadix (p M : ℕ) : ℕ := 2 * M * directionBound p M + 2

/-- Every real vector `v : Fin p → ℝ` has a bounded integer vector `z` preserving the exact sign
(including `0`) of every integer linear form of `ℓ₁` norm at most `M`. -/
theorem exists_bounded_sign_representative {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (v : Fin p → ℝ) :
    ∃ z : Fin p → ℤ, (∀ i, |z i| < (comparisonRadix p M : ℤ) ^ p) ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
        sign (dotProduct a z) = sign (dotProduct (realCoordinates a) v) := by
  classical
  have hQ : 0 < 4 * p * M := by positivity
  obtain ⟨zs, hlen, hz, hsign⟩ := exists_comparison_directions v M (directionBound p M)
    fun S hv => by
      obtain ⟨q, hq, hqle, z, happrox⟩ := simultaneous_dirichlet hQ (roundingDirection S v)
      have he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ 1 / (4 * (p : ℝ) * M) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using happrox
      refine ⟨z, fun i => ?_, roundingProjectionStep S v hv hp hM q hq z he⟩
      have hunit : 1 / ((4 * p * M : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hQ)
      have hsmall : |(z i : ℝ)| ≤ (q : ℝ) + 1 := by
        have h := abs_sub_abs_le_abs_sub (z i : ℝ) ((q : ℝ) * roundingDirection S v i)
        rw [abs_sub_comm, abs_mul, Nat.abs_cast] at h
        linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q)
          (abs_roundingDirection_le_one S v i), (happrox i).trans hunit]
      exact (by exact_mod_cast hsmall : |z i| ≤ (q : ℤ) + 1).trans
        (by exact_mod_cast Nat.add_le_add_right hqle 1)
  let B : ℤ := comparisonRadix p M
  have hBC : B = 2 * M * directionBound p M + 2 := by simp [B, comparisonRadix]
  have hD : 0 ≤ (directionBound p M : ℤ) := by positivity
  have hprod : (directionBound p M : ℤ) ≤ M * directionBound p M :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hD)
  refine ⟨radixVector B zs, fun i => (abs_radixVector_lt (by nlinarith) zs
    (fun z hm j => (hz z hm j).trans_lt (by nlinarith)) i).trans_le
    (pow_le_pow_right₀ (by nlinarith) hlen), fun a ha => ?_⟩
  rw [sign_dotProduct_radixVector (by nlinarith) hD (by nlinarith) zs hz a ha]
  exact hsign a ha

/-- Logarithmic scale of the rational simultaneous-approximation call. -/
@[expose] def precisionExponent (p M : ℕ) : ℕ := 4 * (p + 1) + M.size + 6

/-- Power-of-two denominator `2 ^ precisionExponent p M`. -/
@[expose] def searchDenominator (p M : ℕ) : ℕ := 2 ^ precisionExponent p M

/-- Dyadic queries per normalized coordinate. -/
@[expose] def searchPrecision (p M : ℕ) : ℕ := precisionExponent p M * (p + 2)

/-- Bit width per radix digit in the polynomial-size sign representation. -/
@[expose] def radixWidth (p M : ℕ) : ℕ := M.size + precisionExponent p M * (p + 1) + 3

/-- `searchDenominator p M` is strictly positive. -/
theorem searchDenominator_pos (p M : ℕ) : 0 < searchDenominator p M :=
  pow_pos (by decide : 0 < 2) _

/-- `8 * p * M ≤ searchDenominator p M`. -/
theorem searchDenominator_ge (p M : ℕ) : 8 * p * M ≤ searchDenominator p M := by
  calc
    8 * p * M ≤ 2 ^ 3 * 2 ^ p * 2 ^ M.size :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le) (Nat.lt_size_self M).le
    _ = 2 ^ (3 + p + M.size) := by rw [pow_add, pow_add]
    _ ≤ searchDenominator p M :=
      Nat.pow_le_pow_right (by decide) (by unfold precisionExponent; omega)

/-- `2 ^ searchPrecision p M = searchDenominator p M ^ (p + 2)`. -/
theorem two_pow_searchPrecision (p M : ℕ) :
    2 ^ searchPrecision p M = searchDenominator p M ^ (p + 2) :=
  pow_mul _ _ _

/-- Digit-capacity bounds for `radixWidth p M`. -/
theorem digit_bounds (p M : ℕ) :
    searchDenominator p M ^ (p + 1) + 1 < 2 ^ radixWidth p M ∧
      M * (searchDenominator p M ^ (p + 1) + 1) < 2 ^ radixWidth p M := by
  let e := precisionExponent p M
  have hD : searchDenominator p M ^ (p + 1) + 1 ≤ 2 ^ (e * (p + 1) + 1) := by
    rw [searchDenominator, ← pow_mul, pow_succ]
    have := Nat.one_le_two_pow (n := precisionExponent p M * (p + 1))
    dsimp only [e]
    omega
  have h : M * (searchDenominator p M ^ (p + 1) + 1) ≤ 2 ^ (M.size + (e * (p + 1) + 1)) :=
    (Nat.mul_le_mul (Nat.lt_size_self M).le hD).trans_eq (pow_add ..).symm
  exact ⟨hD.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [radixWidth, e]; omega)),
    h.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [radixWidth, e]; omega))⟩

end SignRepresentatives

section LLLShortPrefix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ}

private theorem gs_adjacent_of_isReduced {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b)
    (i : Fin p) : ‖gramSchmidt ℝ b i.castSucc‖ ≤ 2 * ‖gramSchmidt ℝ b i.succ‖ := by
  have hsq := norm_sq_gramSchmidt_le_of_exchangeCondAt (δ := (3 / 4 : ℝ)) (by norm_num)
    Fin.castSucc_lt_succ (h.sizeReduced i.succ i.castSucc Fin.castSucc_lt_succ)
    (h.exchange i.castSucc i.succ (by simp))
  rw [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hsq
  nlinarith [norm_nonneg (gramSchmidt ℝ b i.castSucc), norm_nonneg (gramSchmidt ℝ b i.succ),
    sq_nonneg ‖gramSchmidt ℝ b i.succ‖]

private theorem gs_weight_mono_of_isReduced {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b) :
    Monotone (fun i : Fin (p + 1) => (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖) :=
  Fin.monotone_iff_le_succ.mpr fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    nlinarith [gs_adjacent_of_isReduced h i, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i.val]

private theorem gs_prefix_bound_of_isReduced {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b)
    (i : Fin (p + 1)) :
    ‖gramSchmidt ℝ b i‖ + (∑ j ∈ Iio i, ‖gramSchmidt ℝ b j‖) / 2 ≤
      (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖ := by
  induction i using Fin.induction with
  | zero => simp [show Iio (0 : Fin (p + 1)) = ∅ by ext k; simp]
  | succ i ih =>
    have hI : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
      ext j
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    rw [hI, sum_insert (by simp), Fin.val_succ, pow_succ]
    simp only [Fin.val_castSucc] at ih
    nlinarith [gs_adjacent_of_isReduced h i, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i.val)]

/-- Every basis vector in a `(3/4)`-LLL-reduced family satisfies
`‖b i‖ ≤ 2 ^ i * ‖gramSchmidt ℝ b i‖`. -/
theorem lll_row_norm_le {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b) (i : Fin (p + 1)) :
    ‖b i‖ ≤ (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖ := by
  have ht : ‖b i‖ ≤ ‖gramSchmidt ℝ b i‖ +
      ∑ j ∈ Iio i, ‖gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j‖ := by
    rw [gramSchmidt_def'' ℝ b i]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  refine ht.trans ((add_le_add_right ?_ _).trans (gs_prefix_bound_of_isReduced h i))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right
    (h.sizeReduced i j (mem_Iio.mp hj)) (norm_nonneg (gramSchmidt ℝ b j))

private theorem gs_inner_row (b : Fin (p + 1) → E) (j : Fin (p + 1)) :
    ⟪gramSchmidt ℝ b j, b j⟫_ℝ = ‖gramSchmidt ℝ b j‖ ^ 2 := by
  rw [gramSchmidt_def'' ℝ b j, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  exact add_eq_left.mpr <| Finset.sum_eq_zero fun k hk => by
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (mem_Iio.mp hk).ne', mul_zero]

/-- All vectors of a `(3/4)`-LLL-reduced family up through the last nonzero integer coefficient
of a nonzero lattice vector `x` have norm at most `2 ^ (p + 1) * ‖x‖`. -/
theorem lll_short_prefix_support {b : Fin (p + 1) → E}
    (hr : IsReduced (3 / 4) b) (a : Fin (p + 1) → ℤ) {x : E}
    (hx : x = ∑ i, (a i : ℝ) • b i) (hx0 : x ≠ 0) :
    ∃ j : Fin (p + 1), (∀ i, j < i → a i = 0) ∧
      ∀ i ≤ j, ‖b i‖ ≤ (2 : ℝ) ^ (p + 1) * ‖x‖ := by
  classical
  let s := univ.filter fun i => a i ≠ 0
  have hs : s.Nonempty := by_contra fun he => hx0 <| hx.trans <| Finset.sum_eq_zero fun i _ => by
    have : a i = 0 := by
      simpa [s] using (Finset.not_nonempty_iff_eq_empty.mp he ▸ notMem_empty i : i ∉ s)
    simp [this]
  let j := s.max' hs
  have hj : a j ≠ 0 := by simpa [s] using s.max'_mem hs
  have ha i (hi : j < i) : a i = 0 := by_contra fun hn =>
    hi.not_ge (s.le_max' i (by simpa [s] using hn))
  refine ⟨j, ha, fun i hi => ?_⟩
  have hinner : ⟪gramSchmidt ℝ b j, x⟫_ℝ = (a j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [hx, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, gs_inner_row]
    · exact fun k _ hkj => hkj.lt_or_gt.elim
        (fun hk => by rw [real_inner_smul_right, gramSchmidt_inv_triangular ℝ b hk, mul_zero])
        fun hk => by simp [ha k hk]
    · simp
  have habs : (1 : ℝ) ≤ |(a j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have hcs := abs_real_inner_le_norm (gramSchmidt ℝ b j) x
  rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ b j‖)] at hcs
  have hnorm : ‖gramSchmidt ℝ b j‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg (gramSchmidt ℝ b j), norm_nonneg x,
      mul_le_mul_of_nonneg_right habs (sq_nonneg ‖gramSchmidt ℝ b j‖)]
  exact (lll_row_norm_le hr i).trans ((gs_weight_mono_of_isReduced hr hi).trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) j.isLt.le) hnorm
      (norm_nonneg _) (by positivity)))

/-- Prefix spanning guarantee for every nonzero integer combination of a `(3/4)`-LLL-reduced
basis (`Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)`). -/
theorem lll_short_prefix_of_coefficients {b : Fin (p + 1) → E}
    (hr : IsReduced (3 / 4) b) (a : Fin (p + 1) → ℤ) {x : E}
    (hx : x = ∑ i, (a i : ℝ) • b i) (hx0 : x ≠ 0) :
    ∃ j : Fin (p + 1), x ∈ Submodule.span ℝ (b '' Set.Iic j) ∧
      ∀ i ≤ j, ‖b i‖ ≤ (2 : ℝ) ^ (p + 1) * ‖x‖ := by
  obtain ⟨j, ha, hbound⟩ := lll_short_prefix_support hr a hx hx0
  refine ⟨j, ?_, hbound⟩
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ≤ j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · simp [ha i (lt_of_not_ge hi)]

end LLLShortPrefix

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
