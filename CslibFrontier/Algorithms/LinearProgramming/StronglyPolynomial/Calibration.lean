/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Circuits
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.FrankWolfe
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Projection
public import CslibFrontier.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Calibration and Extremal-Price Label Oracle

This module combines the compressed circuit envelope (`Circuits.lean`), rational Frank–Wolfe
search (`FrankWolfe.lean`), and complementary-frame Gram projector bounds (`Projection.lean`) to
prove the complete soundness theorem for the geometric label oracle of
[OpenAI2026StronglyPolynomialLP] (Sections 2–3):

Given two orthogonal subspaces `W, V ≤ ℝ^n` with `r + s = n`, a global clipped 4-term
logarithmic assignment (`FourLogAccuracy (geoCutoff n) ell f`), and rounded unit-diagonal
triangular pivot frames `D ∈ ℚ^{r × n}` and `E ∈ ℚ^{s × n}`, evaluating the executable rational
Frank–Wolfe predicate `fwLabel (1 - rowGramProjector D) i` (using ONLY the primal rounded frame
`D`) returns:

* `true` whenever coordinate `i` is within `2` of the minimum primal priced circuit cost, and
* `false` whenever coordinate `i` is within `2` of the minimum dual priced circuit cost
  (`label_of_registered_frames`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.priceNormalize`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projectorLabel`:
  priced normalization and projector-based Boolean label predicate (reusing `fwRounds` and
  `fwTolerance` from `CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.FrankWolfe`).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.IsPivotFrame`:
  unit-diagonal, lower-zero, entrywise-bounded triangular pivot frame invariant.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geoCutoff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geoDelta`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RegisteredVector`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.FourLogAccuracy`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RoundedRegistered`:
  logarithmic clipping cutoff and registered/rounded frame specifications.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.priceNormalize_in_labelBox`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.priceNormalize_normalizedMinorRow`:
  near-extremal priced circuits enter `InLabelBox i` and cancel zero-price scaling.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projectorLabel_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rational_projectorLabel_spec`:
  separation soundness of `projectorLabel` and rational `fwLabel (1 - P) i`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.IsPivotFrame.independent`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.IsPivotFrame.coeff_bound`:
  row independence and `2^n` coefficient conditioning of triangular pivot frames.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.registered_dot_bound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundedRegistered_dot_bound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.label_from_rounded_row_bounds`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.label_of_registered_frames`:
  full soundness of the rational Frank–Wolfe extremal-price label oracle under clipped 4-term
  logarithm compression.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 2–3 (Theorem 3 / Lemma 3.1)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.{Oracle,FrameControl,LabelBasis,Admissible}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Submodule SignType
open scoped BigOperators Matrix

section ProjectorLabel

variable {n : ℕ}

/-- Canonical `ℓ_∞`-normalized priced circuit vector `2 ^ (-t) ⊙ c / ‖2 ^ (-t) ⊙ c‖_∞`. -/
@[expose] noncomputable def priceNormalize (t c : Fin n → ℝ) (i : Fin n) : ℝ :=
  pricedVector t c i / ‖pricedVector t c‖

/-- Every coordinate of `priceNormalize t c` has absolute value at most `1`. -/
theorem abs_priceNormalize_le_one (t c : Fin n → ℝ) (i : Fin n) :
    |priceNormalize t c i| ≤ 1 := by
  let x := pricedVector t c
  change |x i / ‖x‖| ≤ 1
  rw [abs_div, abs_of_nonneg (norm_nonneg x)]
  by_cases hz : ‖x‖ = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hz))).mpr (norm_le_pi_norm x i)

/-- A near-extremal active coordinate yields a priced normalized member of `C` inside
`InLabelBox i`. -/
theorem priceNormalize_in_labelBox {C : Finset (Fin n → ℝ)}
    (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j) (t : Fin n → ℝ) (i : Fin n)
    (hi : 0 < circuitEnvelope C i)
    (hnear : ∀ j, 0 < circuitEnvelope C j →
      circuitCost C i + t i ≤ circuitCost C j + t j + 2) :
    ∃ c ∈ C, InLabelBox i (priceNormalize t c) := by
  obtain ⟨c, hc, k, hk, hb, hi'⟩ := exists_priced_circuit_witness hC t i hi hnear
  have hn j : 0 ≤ pricedVector t c j :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hC c hc j)
  have hnorm : ‖pricedVector t c‖ = pricedVector t c k := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg hk.le).mpr
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (hn j)]
      exact (div_le_one hk).mp (hb j).2
    · simpa [Real.norm_eq_abs, abs_of_nonneg (hn k)] using norm_le_pi_norm (pricedVector t c) k
  refine ⟨c, hc, ?_⟩
  intro j
  simp only [priceNormalize, hnorm]
  constructor
  · by_cases hj : j = i
    · simpa [fwLower, hj] using hi'
    · simpa [fwLower, hj] using (hb j).1
  · exact (hb j).2

/-- Re-pricing a zero-price normalized minor row cancels the original scale factor identically. -/
theorem priceNormalize_normalizedMinorRow (v f t : Fin n → ℝ) :
    priceNormalize t (normalizedMinorRow v f 0) = normalizedMinorRow v f t := by
  let v₀ := pricedMinorRow v f 0
  let vt := pricedMinorRow v f t
  by_cases hz : ‖v₀‖ = 0
  · have h₀ : v₀ = 0 := norm_eq_zero.mp hz
    have hvt : vt = 0 := by
      ext j
      have h := congrFun h₀ j
      change ((sign (v j) : SignType) : ℝ) * (2 : ℝ) ^ (f j - 0) = 0 at h
      rw [mul_eq_zero] at h
      rcases h with h | h
      · simp [vt, pricedMinorRow, h]
      · exact ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' h).elim
    have hbase : normalizedMinorRow v f 0 = 0 := by
      ext j
      change ‖v₀‖⁻¹ * v₀ j = 0
      rw [hz, _root_.inv_zero, zero_mul]
    rw [hbase]
    ext j
    change _ = ‖vt‖⁻¹ * vt j
    rw [hvt]
    simp [priceNormalize, pricedVector]
  · have hp : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hscaled : pricedVector t (normalizedMinorRow v f 0) = ‖v₀‖⁻¹ • vt := by
      ext j
      change (2 : ℝ) ^ (-t j) * (‖v₀‖⁻¹ * pricedMinorRow v f 0 j) =
        ‖v₀‖⁻¹ * pricedMinorRow v f t j
      simp only [pricedMinorRow, Pi.zero_apply, sub_zero]
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    ext j
    change pricedVector t (normalizedMinorRow v f 0) j /
      ‖pricedVector t (normalizedMinorRow v f 0)‖ = ‖vt‖⁻¹ * vt j
    rw [hscaled, norm_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hp.le,
      div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    field_simp [hz]

/-- Computable projector-based Boolean label test over any linearly ordered field `K`. -/
@[expose] def projectorLabel {K : Type*} [Field K] [LinearOrder K]
    (P : Matrix (Fin n) (Fin n) K) (i : Fin n) : Bool :=
  let Q := 1 - P
  decide (fwEnergy Q (fwIterate Q i (fwRounds n)) ≤ (fwTolerance n : K) ^ 2)

/-- `squareLength x = x ⬝ᵥ x`. -/
theorem squareLength_eq_dot (x : Fin n → ℝ) : squareLength x = x ⬝ᵥ x := by
  simp only [squareLength, dotProduct, pow_two]

/-- Separation soundness of `projectorLabel` for any symmetric idempotent `P` satisfying primal
and dual residual bounds `(fwTolerance n)² / 4`. -/
theorem projectorLabel_spec {C D : Finset (Fin n → ℝ)}
    (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j) (hD : ∀ d ∈ D, ∀ j, 0 ≤ d j)
    (t : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : P.IsSymm) (he : P * P = P)
    (hp : ∀ c ∈ C, squareLength (priceNormalize t c - P *ᵥ priceNormalize t c) ≤
      (fwTolerance n : ℝ) ^ 2 / 4)
    (hd : ∀ d ∈ D, squareLength (P *ᵥ priceNormalize (-t) d) ≤ (fwTolerance n : ℝ) ^ 2 / 4)
    (i : Fin n) :
    ((0 < circuitEnvelope C i ∧ ∀ j, 0 < circuitEnvelope C j →
       circuitCost C i + t i ≤ circuitCost C j + t j + 2) → projectorLabel P i = true) ∧
    ((0 < circuitEnvelope D i ∧ ∀ j, 0 < circuitEnvelope D j →
       circuitCost D i - t i ≤ circuitCost D j - t j + 2) → projectorLabel P i = false) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hτ : 0 < (fwTolerance n : ℝ) := by unfold fwTolerance; positivity
  have hsmall : 2 * (Fintype.card (Fin n) : ℝ) * fwTolerance n < 1 / 16 := by
    simp only [Fintype.card_fin, fwTolerance]
    field_simp
    linarith
  have hiter : 8 * (n : ℝ) ≤ fwRounds n * (fwTolerance n : ℝ) ^ 2 := by
    simp only [fwRounds, fwTolerance, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring_nf
    exact le_rfl
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
  have hqs : Qᵀ = Q := by simp [Q, hs.eq]
  have hqe : Q * Q = Q := by simp [Q, sub_mul, mul_sub, he]
  have henergy (x : Fin n → ℝ) : fwEnergy Q x = squareLength (x - P *ᵥ x) := by
    simp [fwEnergy, Q, sub_mulVec, squareLength_eq_dot]
  constructor
  · rintro ⟨hi, hnear⟩
    obtain ⟨c, hc, hw⟩ := priceNormalize_in_labelBox hC t i hi hnear
    apply decide_eq_true
    exact fwIterate_accept Q hqs hqe i _ hw _ ((henergy _).symm ▸ hp c hc) _ hiter
  · rintro ⟨hi, hnear⟩
    have hnear' : ∀ j, 0 < circuitEnvelope D j →
        circuitCost D i + (-t) i ≤ circuitCost D j + (-t) j + 2 := by
      simpa only [Pi.neg_apply, sub_eq_add_neg] using hnear
    obtain ⟨d, hd', hw⟩ := priceNormalize_in_labelBox hD (-t) i hi hnear'
    obtain ⟨hy, hyi⟩ := (inLabelBox_iff i _).mp hw
    obtain ⟨hz, hzi⟩ := (inLabelBox_iff i _).mp (fwIterate_mem Q i (fwRounds n))
    have hpy : squareLength (P *ᵥ priceNormalize (-t) d) ≤ (fwTolerance n : ℝ) ^ 2 := by
      nlinarith [hd d hd', sq_nonneg (fwTolerance n : ℝ)]
    apply decide_eq_false
    rw [henergy]
    exact dual_witness_excludes_small_residual P hs i _ hτ.le hsmall hy hz hyi hzi hpy

/-- Executable rational `fwLabel (1 - P) i` agrees with real `projectorLabel (P.map cast) i`. -/
theorem fwLabel_one_sub_eq_projectorLabel (P : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    fwLabel (1 - P) i = projectorLabel (P.map (Rat.castHom ℝ)) i := by
  rw [fwLabel_cast_eq]
  have hQ : (1 - P).map (Rat.castHom ℝ) = 1 - P.map (Rat.castHom ℝ) := by
    simp [Matrix.map_sub]
  rw [hQ]
  rfl

/-- Rational separation theorem: executable `fwLabel (1 - P) i` certifies extremal primal and
dual circuit coordinates. -/
theorem rational_projectorLabel_spec {C D : Finset (Fin n → ℝ)}
    (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j) (hD : ∀ d ∈ D, ∀ j, 0 ≤ d j)
    (t : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℚ)
    (hs : (P.map (Rat.castHom ℝ)).IsSymm)
    (he : P.map (Rat.castHom ℝ) * P.map (Rat.castHom ℝ) = P.map (Rat.castHom ℝ))
    (hp : ∀ c ∈ C, squareLength (priceNormalize t c -
       P.map (Rat.castHom ℝ) *ᵥ priceNormalize t c) ≤ (fwTolerance n : ℝ) ^ 2 / 4)
    (hd : ∀ d ∈ D, squareLength (P.map (Rat.castHom ℝ) *ᵥ priceNormalize (-t) d) ≤
      (fwTolerance n : ℝ) ^ 2 / 4)
    (i : Fin n) :
    ((0 < circuitEnvelope C i ∧ ∀ j, 0 < circuitEnvelope C j →
       circuitCost C i + t i ≤ circuitCost C j + t j + 2) → fwLabel (1 - P) i = true) ∧
    ((0 < circuitEnvelope D i ∧ ∀ j, 0 < circuitEnvelope D j →
       circuitCost D i - t i ≤ circuitCost D j - t j + 2) → fwLabel (1 - P) i = false) := by
  rw [fwLabel_one_sub_eq_projectorLabel]
  exact projectorLabel_spec hC hD t _ hs he hp hd i

end ProjectorLabel

section RegisteredCalibration

variable {κ : Type*} {r s n : ℕ}

/-- Three invariants preserved by adaptive pivot selection and dyadic rounding: unit pivot
diagonal, vanishing on earlier pivots, and uniform `[-1, 1]` entry bounds. -/
structure IsPivotFrame (D : Matrix (Fin r) (Fin n) ℝ) (p : Fin r → Fin n) : Prop where
  /-- Each row equals `1` at its chosen pivot column. -/
  diagonal (i) : D i (p i) = 1
  /-- Later rows vanish on all earlier pivot columns. -/
  vanishes (i j : Fin r) : i < j → D j (p i) = 0
  /-- All matrix entries lie in `[-1, 1]`. -/
  bounded (i j) : |D i j| ≤ 1

/-- Any pivot frame has linearly independent rows. -/
theorem IsPivotFrame.independent {D : Matrix (Fin r) (Fin n) ℝ} {p : Fin r → Fin n}
    (h : IsPivotFrame D p) : LinearIndependent ℝ D.row := by
  let R := D.submatrix id p
  have hupper : R.IsUpperTriangular := fun i j hij => h.vanishes j i hij
  have hdet : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [R, h.diagonal]
  let restrictCols : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun j => LinearMap.proj (p j)
  apply LinearIndependent.of_comp restrictCols
  exact Matrix.linearIndependent_rows_of_det_ne_zero (hdet ▸ one_ne_zero)

/-- Every Euclidean unit vector in the row span of a pivot frame has coefficient `ℓ_1` norm at
most `2 ^ n`. -/
theorem IsPivotFrame.coeff_bound {D : Matrix (Fin r) (Fin n) ℝ} {p : Fin r → Fin n}
    (h : IsPivotFrame D p) (c : Fin r → ℝ)
    (hu : coordinateNorm (Dᵀ *ᵥ c) = 1) : ∑ i, |c i| ≤ 2 ^ n := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr : r ≤ n := by
      simpa only [Fintype.card_fin, Module.finrank_fin_fun] using
        h.independent.fintype_card_le_finrank
    let c' (j : ℕ) : ℝ := if hj : j < r then c ⟨j, hj⟩ else 0
    let D' (j : ℕ) (l : Fin n) : ℝ := if hj : j < r then D ⟨j, hj⟩ l else 0
    let p' (j : ℕ) : Fin n := if hj : j < r then p ⟨j, hj⟩ else p ⟨0, hrpos⟩
    let x := Dᵀ *ᵥ c
    have hcoord j : |x j| ≤ 1 := by
      apply abs_coordinate_le_of_squareLength_le zero_le_one
      change (∑ i, x i ^ 2) ≤ 1 ^ 2
      rw [← coordinateNorm_sq, show coordinateNorm x = 1 from hu]
    have rep (j : Fin n) : x j = ∑ i ∈ range r, c' i * D' i j := by
      change (∑ i : Fin r, D i j * c i) = _
      rw [sum_fin_eq_sum_range]
      apply sum_congr rfl
      intro a ha
      simp only [c', D', dite_eq_left (mem_range.mp ha), mul_comm]
    have hbound := triangular_l1_bound r D' p' c' x
        (fun i hi => by simp only [D', p', dite_eq_left hi, h.diagonal])
        (fun i hi j hj hij => by
          simpa only [D', p', dite_eq_left hi, dite_eq_left hj] using
            h.vanishes ⟨i, hi⟩ ⟨j, hj⟩ hij)
        (fun i hi j => by simpa only [D', dite_eq_left hi] using h.bounded ⟨i, hi⟩ j)
        hcoord rep
    have hsum : ∑ i : Fin r, |c i| = ∑ i ∈ range r, |c' i| := by
      rw [sum_fin_eq_sum_range]
      apply sum_congr rfl
      intro a ha
      simp only [c', dite_eq_left (mem_range.mp ha)]
    rw [hsum]
    exact hbound.trans ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) hr))

/-- Logarithmic clipping cutoff `100 * (n + 1)^3` for an `n`-coordinate system. -/
@[expose] def geoCutoff (n : ℕ) : ℕ := 100 * (n + 1) ^ 3

/-- Additive error budget `2 ^ (-geoCutoff n)` on compressed magnitudes. -/
@[expose] noncomputable def geoDelta (n : ℕ) : ℝ := (2 : ℝ) ^ (-(geoCutoff n : ℝ))

/-- `geoDelta n` is nonnegative. -/
theorem geoDelta_nonneg (n : ℕ) : 0 ≤ geoDelta n := Real.rpow_nonneg (by norm_num) _

private theorem squareLength_le_of_coordinateNorm {x : Fin n → ℝ}
    (hx : coordinateNorm x ≤ 1 / (2000 * n)) :
    squareLength x ≤ (fwTolerance n : ℝ) ^ 2 / 4 := by
  have hτ : (1 : ℝ) / (2000 * n) = fwTolerance n / 2 := by
    unfold fwTolerance
    ring
  rw [hτ] at hx
  have h := pow_le_pow_left₀ (show 0 ≤ coordinateNorm x from norm_nonneg _) hx 2
  rw [coordinateNorm_sq] at h
  exact (show squareLength x ≤ (fwTolerance n / 2 : ℝ) ^ 2 from h).trans (by linarith)

/-- Soundness of the rational Frank–Wolfe label test `fwLabel (1 - rowGramProjector D) i`
from pairwise rounded-row correlation bounds and `2^n` representation conditioning. -/
theorem label_from_rounded_row_bounds
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℝ)
    (hD : LinearIndependent ℝ (D.map (Rat.castHom ℝ)).row) (hE : LinearIndependent ℝ E.row)
    (hrank : r + s = n) (t : Fin n → ℝ) (C C' : Finset (Fin n → ℝ))
    (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j) (hC' : ∀ c ∈ C', ∀ j, 0 ≤ c j)
    (hrows : ∀ i j, |(D.map (Rat.castHom ℝ)).row i ⬝ᵥ E.row j| ≤ 10 * n * geoDelta n)
    (hcx : ∀ c ∈ C, ∀ j, |E.row j ⬝ᵥ priceNormalize t c| ≤ 10 * n * geoDelta n)
    (hcy : ∀ c ∈ C', ∀ j,
        |(D.map (Rat.castHom ℝ)).row j ⬝ᵥ priceNormalize (-t) c| ≤ 10 * n * geoDelta n)
    (hrepD : ∀ a : Fin r → ℝ, coordinateNorm ((D.map (Rat.castHom ℝ))ᵀ *ᵥ a) = 1 →
      ∑ j, |a j| ≤ 2 ^ n)
    (hrepE : ∀ a : Fin s → ℝ, coordinateNorm (Eᵀ *ᵥ a) = 1 → ∑ j, |a j| ≤ 2 ^ n)
    (i : Fin n) :
    let answer := fwLabel (1 - rowGramProjector D) i
    ((0 < circuitEnvelope C i ∧ ∀ j, 0 < circuitEnvelope C j →
       circuitCost C i + t i ≤ circuitCost C j + t j + 2) → answer = true) ∧
    ((0 < circuitEnvelope C' i ∧ ∀ j, 0 < circuitEnvelope C' j →
       circuitCost C' i - t i ≤ circuitCost C' j - t j + 2) → answer = false) := by
  let D' := D.map (Rat.castHom ℝ)
  have herr : 0 ≤ 10 * (n : ℝ) * geoDelta n := by have := geoDelta_nonneg n; positivity
  have hbudget : 30 * (n : ℝ) ^ 3 * 4 ^ n * geoDelta n ≤ 1 / (2000 * n) :=
    projection_precision n i.pos
  have hbound := rounded_projector_estimates D' E hD hE hrank i.pos (geoDelta n) hbudget
  apply rational_projectorLabel_spec hC hC' t (rowGramProjector D)
  · rw [rowGramProjector_map]
    exact rowGramProjector_transpose D'
  · rw [rowGramProjector_map]
    exact rowGramProjector_idempotent D' (gram_det_isUnit_of_independent_rows _ hD)
  · intro c hc
    rw [rowGramProjector_map]
    apply squareLength_le_of_coordinateNorm
    have h := (hbound (priceNormalize t c) 0 (abs_priceNormalize_le_one t c) hrows
      (fun j => by simpa only [dotProduct_zero, abs_zero] using herr) (hcx c hc) hrepD hrepE).1
    simpa only [sub_mulVec, one_mulVec] using h
  · intro c hc
    rw [rowGramProjector_map]
    apply squareLength_le_of_coordinateNorm
    exact (hbound 0 (priceNormalize (-t) c) (fun j => by simp) hrows (hcy c hc)
      (fun j => by simpa only [dotProduct_zero, abs_zero] using herr) hrepD hrepE).2

/-- A normalized priced row tagged with its underlying vector in `W` and logarithm-table entries
for all nonzero coordinates. -/
@[expose] def RegisteredVector (W : Submodule ℝ (Fin n → ℝ)) (ell f : κ → ℝ)
    (price x : Fin n → ℝ) : Prop :=
  ∃ (raw logs : Fin n → ℝ) (orientation : ℝ), raw ∈ W ∧ |orientation| ≤ 1 ∧
    (∀ i, raw i ≠ 0 → ∃ u, f u = logs i ∧ ell u = Real.logb 2 |raw i|) ∧
    x = fun j => orientation * normalizedMinorRow raw logs price j

/-- Global 4-term clipped logarithm accuracy at cutoff `B`. -/
@[expose] def FourLogAccuracy [Fintype κ] (B : ℝ) (ell f : κ → ℝ) : Prop :=
  ∀ z : κ → ℤ, (∑ u, |(z u : ℝ)|) ≤ 4 →
    |clip B (intForm z f) - clip B (intForm z ell)| ≤ (2 : ℝ) ^ (-B)

/-- Every coordinate of a `RegisteredVector` lies in `[-1, 1]`. -/
theorem RegisteredVector.abs_le_one {W : Submodule ℝ (Fin n → ℝ)} {ell f : κ → ℝ}
    {price x : Fin n → ℝ} (h : RegisteredVector W ell f price x) (i : Fin n) : |x i| ≤ 1 := by
  obtain ⟨a, g, σ, _, hσ, _, rfl⟩ := h
  rw [abs_mul]
  exact (mul_le_mul hσ (abs_normalizedMinorRow_le_one ..) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- Registered vectors from orthogonal subspaces at opposite prices `t, -t` have dot product
bounded by `8 * n * 2 ^ (-B)`. -/
theorem registered_dot_bound [Fintype κ] {W V : Submodule ℝ (Fin n → ℝ)} {ell f : κ → ℝ}
    {t x y : Fin n → ℝ} (horth : ∀ a ∈ W, ∀ b ∈ V, a ⬝ᵥ b = 0)
    (hx : RegisteredVector W ell f t x) (hy : RegisteredVector V ell f (-t) y)
    (B : ℝ) (hB : 2 ≤ B) (hc : FourLogAccuracy B ell f) :
    |x ⬝ᵥ y| ≤ 8 * n * (2 : ℝ) ^ (-B) := by
  obtain ⟨a, g, u, ha, hu, hgu, rfl⟩ := hx
  obtain ⟨b, h, v, hb, hv, hhv, rfl⟩ := hy
  have hclose := almostOrthogonal_normalizedMinorRows a b g h t B hB (horth _ ha _ hb) (by
    intro i j hi hj
    obtain ⟨ai, hfi, hei⟩ := hgu i (mul_ne_zero_iff.mp hi).1
    obtain ⟨bi, hgi, hdi⟩ := hhv i (mul_ne_zero_iff.mp hi).2
    obtain ⟨aj, hfj, hej⟩ := hgu j (mul_ne_zero_iff.mp hj).1
    obtain ⟨bj, hgj, hdj⟩ := hhv j (mul_ne_zero_iff.mp hj).2
    simpa only [hfi, hgi, hfj, hgj, hei, hdi, hej, hdj] using
      fourTermClip_of_intForm ell f B _ hc ai bi aj bj)
  rw [Fintype.card_fin] at hclose
  have hfac : |u * v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg v) zero_le_one).trans_eq (one_mul _)
  have hsum :
      ((fun j => u * normalizedMinorRow a g t j) ⬝ᵥ
        (fun j => v * normalizedMinorRow b h (-t) j)) =
      (u * v) * (∑ i, normalizedMinorRow a g t i * normalizedMinorRow b h (-t) i) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, abs_mul]
  exact (mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans (by simpa using hclose)

/-- Coordinatewise `δ`-approximation to a `RegisteredVector`. -/
@[expose] def RoundedRegistered (W : Submodule ℝ (Fin n → ℝ)) (ell f : κ → ℝ)
    (price : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ u, RegisteredVector W ell f price u ∧ ∀ i, |x i - u i| ≤ δ

/-- Any `RegisteredVector` is trivially `RoundedRegistered` for every `δ ≥ 0`. -/
theorem RegisteredVector.rounded {W : Submodule ℝ (Fin n → ℝ)} {ell f : κ → ℝ}
    {t x : Fin n → ℝ} (h : RegisteredVector W ell f t x) {δ : ℝ} (hδ : 0 ≤ δ) :
    RoundedRegistered W ell f t δ x := ⟨x, h, fun _ => by simpa using hδ⟩

/-- Rounded registered rows from orthogonal subspaces satisfy `|x ⬝ᵥ y| ≤ 10 * n * geoDelta n`. -/
theorem roundedRegistered_dot_bound [Fintype κ] {W V : Submodule ℝ (Fin n → ℝ)} {ell f : κ → ℝ}
    {t x y : Fin n → ℝ} (horth : ∀ a ∈ W, ∀ b ∈ V, a ⬝ᵥ b = 0)
    (hx₁ : ∀ i, |x i| ≤ 1)
    (hx : RoundedRegistered W ell f t (geoDelta n) x)
    (hy : RoundedRegistered V ell f (-t) (geoDelta n) y)
    (hc : FourLogAccuracy (geoCutoff n : ℝ) ell f) :
    |x ⬝ᵥ y| ≤ 10 * n * geoDelta n := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  have hB : (2 : ℝ) ≤ (geoCutoff n : ℝ) := by
    exact_mod_cast (show 2 ≤ geoCutoff n by
      unfold geoCutoff; nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)])
  have h₁ := registered_dot_bound horth hu hv _ hB hc
  change |u ⬝ᵥ v| ≤ 8 * n * geoDelta n at h₁
  have h₂ := dotProduct_rounding_error u v x y (geoDelta n) (geoDelta n) hx₁ hv.abs_le_one hxu hyv
  rw [Fintype.card_fin] at h₂
  change |x ⬝ᵥ y - u ⬝ᵥ v| ≤ (n : ℝ) * (geoDelta n + geoDelta n) at h₂
  calc
    |x ⬝ᵥ y| = |(x ⬝ᵥ y - u ⬝ᵥ v) + u ⬝ᵥ v| := by rw [sub_add_cancel]
    _ ≤ |x ⬝ᵥ y - u ⬝ᵥ v| + |u ⬝ᵥ v| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Main geometric calibration theorem** ([OpenAI2026StronglyPolynomialLP],
Theorem 3 / Section 2): using only the rounded rational primal pivot frame `D`, the executable
Frank–Wolfe label test `fwLabel (1 - rowGramProjector D) i` returns `true` on every near-extremal
primal circuit coordinate and `false` on every near-extremal dual circuit coordinate. -/
theorem label_of_registered_frames [Fintype κ] {W V : Submodule ℝ (Fin n → ℝ)}
    (ell f : κ → ℝ) (hc : FourLogAccuracy (geoCutoff n) ell f)
    (horth : ∀ a ∈ W, ∀ b ∈ V, a ⬝ᵥ b = 0)
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (d : Fin r → Fin n) (e : Fin s → Fin n)
    (hD : IsPivotFrame (D.map (Rat.castHom ℝ)) d) (hE : IsPivotFrame (E.map (Rat.castHom ℝ)) e)
    (hrank : r + s = n) (t : Fin n → ℝ)
    (hd : ∀ j, RoundedRegistered W ell f t (geoDelta n) ((D.map (Rat.castHom ℝ)).row j))
    (he : ∀ j, RoundedRegistered V ell f (-t) (geoDelta n) ((E.map (Rat.castHom ℝ)).row j))
    (C C' : Finset (Fin n → ℝ)) (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j) (hC' : ∀ c ∈ C', ∀ j, 0 ≤ c j)
    (hcx : ∀ c ∈ C, RegisteredVector W ell f t (priceNormalize t c))
    (hcy : ∀ c ∈ C', RegisteredVector V ell f (-t) (priceNormalize (-t) c))
    (i : Fin n) :
    let answer := fwLabel (1 - rowGramProjector D) i
    ((0 < circuitEnvelope C i ∧ ∀ j, 0 < circuitEnvelope C j →
      circuitCost C i + t i ≤ circuitCost C j + t j + 2) → answer = true) ∧
    ((0 < circuitEnvelope C' i ∧ ∀ j, 0 < circuitEnvelope C' j →
      circuitCost C' i - t i ≤ circuitCost C' j - t j + 2) → answer = false) := by
  apply label_from_rounded_row_bounds D (E.map (Rat.castHom ℝ)) hD.independent hE.independent
      hrank t C C' hC hC'
  · intro j k
    exact roundedRegistered_dot_bound horth (hD.bounded j) (hd j) (he k) hc
  · intro c h k
    rw [dotProduct_comm]
    exact roundedRegistered_dot_bound horth (abs_priceNormalize_le_one _ _)
      ((hcx c h).rounded (geoDelta_nonneg n)) (he k) hc
  · intro c h j
    exact roundedRegistered_dot_bound horth (hD.bounded j) (hd j)
      ((hcy c h).rounded (geoDelta_nonneg n)) hc
  · exact hD.coeff_bound
  · exact hE.coeff_bound

end RegisteredCalibration

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
