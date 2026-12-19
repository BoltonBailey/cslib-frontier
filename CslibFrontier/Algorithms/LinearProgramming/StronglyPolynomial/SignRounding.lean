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
  have hpos (k : ℕ) (i : Fin p) : 0 ≤ pos k i :=
    mul_nonneg hQ'.le (Int.fract_nonneg _)
  let cell (k : Fin (Q ^ p + 1)) (i : Fin p) : Fin Q :=
    ⟨⌊pos k i⌋₊, (Nat.floor_lt (hpos _ _)).2 (mul_lt_of_lt_one_right hQ' (Int.fract_lt_one _))⟩
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  obtain ⟨x, y, hlt, heq⟩ : ∃ x y : Fin (Q ^ p + 1), x < y ∧ cell x = cell y := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, hxy⟩
    · exact ⟨y, x, h, hxy.symm⟩
  have hle : x.val ≤ y.val := hlt.le
  refine ⟨y.val - x.val, Nat.sub_pos_of_lt hlt,
    (Nat.sub_le ..).trans (Nat.le_of_lt_succ y.isLt),
    fun i => ⌊(y.val : ℝ) * u i⌋ - ⌊(x.val : ℝ) * u i⌋, ?_⟩
  intro i
  have hc : ⌊pos y.val i⌋₊ = ⌊pos x.val i⌋₊ := congrArg Fin.val (congrFun heq.symm i)
  have h1 := Nat.floor_le (hpos x.val i)
  have h2 := Nat.floor_le (hpos y.val i)
  have h3 := Nat.lt_floor_add_one (pos x.val i)
  have h4 := Nat.lt_floor_add_one (pos y.val i)
  rw [hc] at h2 h4
  have diff : |pos y.val i - pos x.val i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ hQ', ← abs_of_pos hQ', ← abs_mul]
  convert diff using 2
  simp only [pos, Int.fract, Nat.cast_sub hle, Int.cast_sub]
  ring

/-- Stability of simultaneous approximation under coordinatewise input perturbation. -/
theorem simultaneous_approximation_stable {p : ℕ} (u u' : Fin p → ℝ)
    (z : Fin p → ℤ) (q : ℕ) (α ε : ℝ)
    (hα : ∀ i, |u i - u' i| ≤ α) (hq : (q : ℝ) * α ≤ ε / 2)
    (hz : ∀ i, |(q : ℝ) * u' i - z i| ≤ ε / 2) :
    ∀ i, |(q : ℝ) * u i - z i| ≤ ε := by
  intro i
  calc
    |(q : ℝ) * u i - z i| = |q * (u i - u' i) + (q * u' i - z i)| := by congr 1; ring
    _ ≤ |(q : ℝ) * (u i - u' i)| + |q * u' i - z i| := abs_add_le ..
    _ = q * |u i - u' i| + |q * u' i - z i| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    _ ≤ ε / 2 + ε / 2 :=
      add_le_add ((mul_le_mul_of_nonneg_left (hα i) (Nat.cast_nonneg q)).trans hq) (hz i)
    _ = ε := by ring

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
    have hhead : |d| ≤ B - 1 := by have := hd d (by simp); omega
    have htail : |radixDigits B ds| < B ^ ds.length :=
      ih fun x hx => hd x (by simp [hx])
    have hp : 0 ≤ B ^ ds.length := pow_nonneg hB.le _
    calc
      |radixDigits B (d :: ds)| ≤ |B ^ ds.length * d| + |radixDigits B ds| := abs_add_le _ _
      _ < B ^ ds.length * (B - 1) + B ^ ds.length := by
        rw [abs_mul, abs_of_nonneg hp]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hhead hp) htail
      _ = B ^ (d :: ds).length := by simp [pow_succ]; ring

/-- The sign of a bounded signed-digit expansion equals its `leadingSign`. -/
theorem sign_radixDigits {B : ℤ} (hB : 0 < B) {ds : List ℤ}
    (hd : ∀ d ∈ ds, |d| < B) : sign (radixDigits B ds) = leadingSign ds := by
  induction ds with
  | nil => simp [radixDigits, leadingSign]
  | cons d ds ih =>
    have ht : ∀ x ∈ ds, |x| < B := fun x hx => hd x (by simp [hx])
    have hr := abs_lt.mp (abs_radixDigits_lt hB ht)
    have hp := pow_pos hB ds.length
    rw [radixDigits, leadingSign]
    split_ifs with h
    · simpa [h] using ih ht
    · rcases lt_or_gt_of_ne h with hn | hn
      · have he : d ≤ -1 := by omega
        have hm := mul_le_mul_of_nonneg_left he hp.le
        rw [sign_neg hn,
          sign_neg (by linarith [hr.2] : B ^ ds.length * d + radixDigits B ds < 0)]
      · have he : 1 ≤ d := by omega
        have hm := mul_le_mul_of_nonneg_left he hp.le
        rw [sign_pos hn,
          sign_pos (by linarith [hr.1] : 0 < B ^ ds.length * d + radixDigits B ds)]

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
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) : 0 < ‖(roundingResidual S v).ofLp‖ := by
  apply norm_pos_iff.mpr
  intro he
  apply hv
  apply (roundingResidual_eq_zero_iff S v).mp
  ext i
  exact congrFun he i

private theorem real_dotProduct_cast (a z : Fin p → ℤ) :
    realCoordinates a ⬝ᵥ realCoordinates z = (a ⬝ᵥ z : ℤ) := by
  simp [dotProduct, realCoordinates]

private theorem real_dotProduct_error (a : Fin p → ℤ) (x y : Fin p → ℝ) (ε : ℝ)
    (h : ∀ i, |x i - y i| ≤ ε) :
    |realCoordinates a ⬝ᵥ x - realCoordinates a ⬝ᵥ y| ≤ (∑ i, |(a i : ℝ)|) * ε := by
  calc
    _ = |∑ i, (a i : ℝ) * (x i - y i)| := by
      simp [dotProduct, realCoordinates, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |(a i : ℝ) * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(a i : ℝ)| * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

private theorem small_error_sign {r c : ℝ} {k : ℤ} (hc : 0 < c) (hk : k ≠ 0)
    (he : |c * r - k| < 1) : sign k = sign r := by
  rcases hk.lt_or_gt with hneg | hpos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h' := (abs_lt.mp he).2
    have hcr : c * r < 0 := by linarith
    have hr : r < 0 := by
      by_contra! hr
      linarith [mul_nonneg hc.le hr]
    rw [sign_neg hneg, sign_neg hr]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h' := (abs_lt.mp he).1
    have hcr : 0 < c * r := by linarith
    have hr : 0 < r := (mul_pos_iff_of_pos_left hc).mp hcr
    rw [sign_pos hpos, sign_pos hr]

/-- Nonvanishing integer dot products against a tight approximation of `roundingDirection`
preserve the sign of `realCoordinates a ⬝ᵥ v`. -/
theorem roundingDirection_sign (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (v : Fin p → ℝ) (hv : toLp 2 v ∉ S) (q : ℕ) (hq : 0 < q) (z a : Fin p → ℤ)
    (ε : ℝ) (he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ ε)
    (hsmall : (∑ i, |(a i : ℝ)|) * ε < 1)
    (hvanish : ∀ x ∈ S, realCoordinates a ⬝ᵥ x.ofLp = 0) (hdot : a ⬝ᵥ z ≠ 0) :
    sign (a ⬝ᵥ z) = sign (realCoordinates a ⬝ᵥ v) := by
  have hnorm := infNorm_residual_pos S v hv
  have hres : realCoordinates a ⬝ᵥ (roundingResidual S v).ofLp = realCoordinates a ⬝ᵥ v := by
    change realCoordinates a ⬝ᵥ (v - (S.starProjection (toLp 2 v)).ofLp) = _
    rw [dotProduct_sub, hvanish _ (S.starProjection_apply_mem _), sub_zero]
  have hscale : realCoordinates a ⬝ᵥ (fun i => (q : ℝ) * roundingDirection S v i) =
      ((q : ℝ) / ‖(roundingResidual S v).ofLp‖) * (realCoordinates a ⬝ᵥ v) := by
    rw [← hres, dotProduct, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [roundingDirection]
    ring
  have h := (real_dotProduct_error a _ (realCoordinates z) ε he).trans_lt hsmall
  rw [hscale, real_dotProduct_cast] at h
  exact small_error_sign (div_pos (Nat.cast_pos.mpr hq) hnorm) hdot h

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
  have hnorm : ‖w.ofLp‖ ≤ ‖w‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr (PiLp.norm_apply_le w)
  have hx : 1 ≤ ‖x‖ := calc
    (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    _ = c * ‖w.ofLp‖ := (div_mul_cancel₀ _ hn.ne').symm
    _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_left hnorm hc.le
    _ = ‖x‖ := by rw [show ‖x‖ = ‖c‖ * ‖w‖ from norm_smul c w, Real.norm_eq_abs, abs_of_pos hc]
  have herror (i : Fin p) : ‖(x - y) i‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    convert he i using 2
    change c * w i - z i = (q : ℝ) * (w i / ‖w.ofLp‖) - z i
    dsimp [c]
    ring
  have hdist : ‖x - y‖ ^ 2 < 1 := calc
    _ = ∑ i, ‖(x - y) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ _i : Fin p, ε ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (herror i) 2
    _ = (p : ℝ) * ε ^ 2 := by simp
    _ < 1 := hsmall
  intro hy
  have hperp : inner ℝ w y = 0 := Submodule.starProjection_inner_eq_zero _ _ hy
  have hxy : inner ℝ x y = 0 := by simp [x, inner_smul_left, hperp]
  have hpyth := norm_sub_sq_eq_norm_sq_add_norm_sq_real hxy
  nlinarith [sq_nonneg ‖y‖, sq_nonneg (‖x‖ - 1)]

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
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεp : (p : ℝ) * ε ≤ 1 / 4 := by
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity) (sub_nonneg.mpr hM')]
  have hεM : (M : ℝ) * ε ≤ 1 / 4 := by
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) (sub_nonneg.mpr hp')]
  have hεle : ε ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') hε.le]
  constructor
  · apply roundingDirection_not_mem S v hv q hq z ε he
    calc (p : ℝ) * ε ^ 2 = ((p : ℝ) * ε) * ε := by ring
      _ ≤ (1 / 4) * 1 := mul_le_mul hεp hεle hε.le (by norm_num)
      _ < 1 := by norm_num
  · intro a ha hvanish hdot
    apply roundingDirection_sign S v hv q hq z a ε he _ hvanish hdot
    have ha' : (∑ i, |(a i : ℝ)|) ≤ (M : ℝ) := by exact_mod_cast ha
    exact ((mul_le_mul_of_nonneg_right ha' hε.le).trans hεM).trans_lt (by norm_num)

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
  have hKer : S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))} ≤ LinearMap.ker (formMap a) := by
    apply sup_le (fun y hy => hS y hy)
    apply Submodule.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    change (∑ i, (a i : ℝ) * (z i : ℝ)) = 0
    exact_mod_cast hz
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
      have hle := S.finrank_le
      have heq : Module.finrank ℝ S = Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
        rw [finrank_euclideanSpace_fin] at hle ⊢
        omega
      have ht := Submodule.eq_top_of_finrank_eq heq
      refine ⟨[], by simp, by simp, fun a _ ha => ?_⟩
      have he := ha (toLp 2 v) (ht ▸ Submodule.mem_top)
      simp only [List.map_nil, leadingSign, he, sign_zero]
    | succ k ih =>
      by_cases hv : toLp 2 v ∈ S
      · refine ⟨[], by simp, by simp, fun a _ ha => ?_⟩
        simp only [List.map_nil, leadingSign, ha (toLp 2 v) hv, sign_zero]
      obtain ⟨z, hz, hnew, htest⟩ := step S hv
      let w : EuclideanSpace ℝ (Fin p) := toLp 2 (fun i => (z i : ℝ))
      let T := S ⊔ Submodule.span ℝ {w}
      have hw : w ∈ T := (show Submodule.span ℝ {w} ≤ T from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton w))
      have hlt : S < T := lt_of_le_of_ne le_sup_left (fun h => hnew (h ▸ hw))
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨zs, hlen, hbound, hall⟩ := ih T (by omega)
      refine ⟨z :: zs, by simpa using hlen, ?_, ?_⟩
      · intro z' hz'
        rcases List.mem_cons.mp hz' with rfl | hz'
        · exact hz
        · exact hbound z' hz'
      · intro a ha hS
        simp only [List.map_cons, leadingSign]
        split_ifs with hzero
        · exact hall a ha (annihilates_span_extension S a z hS hzero)
        · exact htest a ha hS hzero
  obtain ⟨zs, hlen, hb, hall⟩ := go p ⊥ (by simp)
  refine ⟨zs, hlen, hb, fun a ha => hall a ha ?_⟩
  intro y hy
  simp only [Submodule.mem_bot] at hy
  simp [hy]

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
  let Q := 4 * p * M
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have step (S : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (hv : toLp 2 v ∉ S) :
      ∃ z : Fin p → ℤ, (∀ i, |z i| ≤ (directionBound p M : ℤ)) ∧
        toLp 2 (fun i => (z i : ℝ)) ∉ S ∧
        ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
          (∀ y ∈ S, dotProduct (fun i => (a i : ℝ)) y.ofLp = 0) →
          dotProduct a z ≠ 0 →
            sign (dotProduct a z) = sign (dotProduct (fun i => (a i : ℝ)) v) := by
    obtain ⟨q, hq, hqle, z, happrox⟩ := simultaneous_dirichlet hQ (roundingDirection S v)
    have he : ∀ i, |(q : ℝ) * roundingDirection S v i - z i| ≤ 1 / (4 * (p : ℝ) * M) := by
      simpa [Q] using happrox
    refine ⟨z, ?_, roundingProjectionStep S v hv hp hM q hq z he⟩
    intro i
    have hunit : 1 / (Q : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < Q), one_mul]
      exact_mod_cast hQ
    have hsmall : |(z i : ℝ)| ≤ (q : ℝ) + 1 := by
      calc
        |(z i : ℝ)| =
            |(q : ℝ) * roundingDirection S v i - ((q : ℝ) * roundingDirection S v i - z i)| := by
          ring_nf
        _ ≤ |(q : ℝ) * roundingDirection S v i| +
            |(q : ℝ) * roundingDirection S v i - z i| := abs_sub ..
        _ ≤ (q : ℝ) + 1 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
          exact add_le_add
            (mul_le_of_le_one_right (by positivity) (abs_roundingDirection_le_one S v i))
            ((happrox i).trans hunit)
    have hzq : |z i| ≤ (q : ℤ) + 1 := by exact_mod_cast hsmall
    exact hzq.trans (by exact_mod_cast Nat.add_le_add_right hqle 1)
  obtain ⟨zs, hlen, hz, hsign⟩ := exists_comparison_directions v M (directionBound p M) step
  let B : ℤ := comparisonRadix p M
  have hD : 0 ≤ (directionBound p M : ℤ) := by positivity
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hprod : (directionBound p M : ℤ) ≤ M * directionBound p M := by
    simpa using mul_le_mul_of_nonneg_right hM' hD
  have hBC : B = 2 * M * directionBound p M + 2 := by simp [B, comparisonRadix]
  have hB : 1 ≤ B := by nlinarith
  refine ⟨radixVector B zs, ?_, ?_⟩
  · intro i
    have hb : ∀ z ∈ zs, ∀ j, |z j| < B := fun z hm j => (hz z hm j).trans_lt (by nlinarith)
    exact (abs_radixVector_lt (by omega) zs hb i).trans_le (pow_le_pow_right₀ hB hlen)
  · intro a ha
    rw [sign_dotProduct_radixVector (by omega) hD (by nlinarith) zs hz a ha]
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
  have hq : searchDenominator p M ^ (p + 1) = 2 ^ (e * (p + 1)) := (pow_mul ..).symm
  have hD : searchDenominator p M ^ (p + 1) + 1 ≤ 2 ^ (e * (p + 1) + 1) := by
    rw [hq, pow_succ]
    have := Nat.one_le_two_pow (n := e * (p + 1))
    omega
  have h : M * (searchDenominator p M ^ (p + 1) + 1) ≤ 2 ^ (M.size + (e * (p + 1) + 1)) := by
    calc
      _ ≤ 2 ^ M.size * 2 ^ (e * (p + 1) + 1) := Nat.mul_le_mul (Nat.lt_size_self M).le hD
      _ = _ := (pow_add ..).symm
  constructor
  · exact hD.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [radixWidth, e]; omega))
  · exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [radixWidth, e]; omega))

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
    Monotone (fun i : Fin (p + 1) => (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  calc
    (2 : ℝ) ^ i.val * _ ≤ 2 ^ i.val * (2 * _) :=
      mul_le_mul_of_nonneg_left (gs_adjacent_of_isReduced h i) (by positivity)
    _ = _ := by ring

private theorem gs_prefix_bound_of_isReduced {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b)
    (i : Fin (p + 1)) :
    ‖gramSchmidt ℝ b i‖ + (∑ j ∈ Iio i, ‖gramSchmidt ℝ b j‖) / 2 ≤
      (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖ := by
  induction i using Fin.induction with
  | zero =>
    have h0 : Iio (0 : Fin (p + 1)) = ∅ := by ext k; simp
    simp [h0]
  | succ i ih =>
    have hI : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
      ext j
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    rw [hI, sum_insert (by simp), Fin.val_succ, pow_succ]
    have hq : 0 ≤ (2 : ℝ) ^ i.val - 1 / 2 := by
      have hp : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
      linarith
    have ht := mul_le_mul_of_nonneg_left (gs_adjacent_of_isReduced h i) hq
    simp only [Fin.val_castSucc] at ih
    linarith

/-- Every basis vector in a `(3/4)`-LLL-reduced family satisfies
`‖b i‖ ≤ 2 ^ i * ‖gramSchmidt ℝ b i‖`. -/
theorem lll_row_norm_le {b : Fin (p + 1) → E} (h : IsReduced (3 / 4) b) (i : Fin (p + 1)) :
    ‖b i‖ ≤ (2 : ℝ) ^ i.val * ‖gramSchmidt ℝ b i‖ := by
  have hd := gramSchmidt_def'' ℝ b i
  have ht : ‖b i‖ ≤ ‖gramSchmidt ℝ b i‖ +
      ∑ j ∈ Iio i, ‖gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j‖ := by
    calc
      ‖b i‖ = ‖gramSchmidt ℝ b i + ∑ j ∈ Iio i,
          gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j‖ := congrArg norm hd
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  refine ht.trans (le_trans (add_le_add_right ?_ _) (gs_prefix_bound_of_isReduced h i))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right
    (h.sizeReduced i j (mem_Iio.mp hj)) (norm_nonneg (gramSchmidt ℝ b j))

private theorem gs_inner_row (b : Fin (p + 1) → E) (j : Fin (p + 1)) :
    ⟪gramSchmidt ℝ b j, b j⟫_ℝ = ‖gramSchmidt ℝ b j‖ ^ 2 := by
  calc
    ⟪gramSchmidt ℝ b j, b j⟫_ℝ =
        ⟪gramSchmidt ℝ b j, gramSchmidt ℝ b j + ∑ k ∈ Iio j,
          gramSchmidtCoeff ℝ b j k • gramSchmidt ℝ b k⟫_ℝ :=
      congrArg (inner ℝ (gramSchmidt ℝ b j)) (gramSchmidt_def'' ℝ b j)
    _ = _ := by
      rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun k hk => ?_)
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
  have hs : s.Nonempty := by
    by_contra! he
    apply hx0
    rw [hx]
    apply Finset.sum_eq_zero
    intro i _
    have hai : a i = 0 := by
      have hni : i ∉ s := by simp [he]
      simpa [s] using hni
    simp [hai]
  let j := s.max' hs
  have hj : a j ≠ 0 := by simpa [s] using s.max'_mem hs
  have ha (i) (hi : j < i) : a i = 0 := by
    by_contra hn
    exact (not_le_of_gt hi) (s.le_max' i (by simpa [s] using hn))
  refine ⟨j, ha, ?_⟩
  have hinner : ⟪gramSchmidt ℝ b j, x⟫_ℝ = (a j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [hx, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, gs_inner_row]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hi | hi
      · rw [real_inner_smul_right, gramSchmidt_inv_triangular ℝ b hi, mul_zero]
      · simp [ha i hi]
    · simp
  have habs : (1 : ℝ) ≤ |(a j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (Int.one_le_abs hj)
  have hcs := abs_real_inner_le_norm (gramSchmidt ℝ b j) x
  rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ b j‖)] at hcs
  have hnorm : ‖gramSchmidt ℝ b j‖ ≤ ‖x‖ := by
    rcases (norm_nonneg (gramSchmidt ℝ b j)).eq_or_lt with hg | hg
    · rw [← hg]; exact norm_nonneg _
    · have hbnd := mul_le_mul_of_nonneg_right habs (sq_nonneg ‖gramSchmidt ℝ b j‖)
      nlinarith
  intro i hi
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
