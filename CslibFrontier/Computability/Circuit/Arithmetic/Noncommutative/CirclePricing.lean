/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Hubs
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle placement, auxiliary-hub geometry, and Euclidean pricing steps toward #18364

This module provides geometric and tensor-pricing steps toward Ran Raz's exponential lower-bound
argument for non-commutative arithmetic circuits ([Raz2026NonCommutative], §§5.1 and 5.3–5.4, pp.
12–17; issue #18364), unified directly with the canonical `noncommWordTensor`, `BalancedInterval`,
`doubled`, `PartyTensor.push_le_prod_wire_hubs`, and `PartyTensor.SpectralSpace` APIs:

1. **Circle placement (`circleSite`) and balanced-interval auxiliary hubs (`intervalCentroidSum`,
   `auxSiteLeft`, `auxSiteRight`)** ([Raz2026NonCommutative], §§5.1 and 5.3, pp. 12 and 15–16):
   `circleSite d j` places position `j : Fin d` at `(cos (2π j / d), sin (2π j / d)) ∈ ℝ²`.
   For even `d = 2k`, antipodal slots `firstSlot r` and `secondSlot r` sit at distance `2`
   (`dist_circleSite_antipodal`), and consecutive sites lie at chord distance `2 sin(π / d)`
   (`dist_circleSite_step`). For every `I : BalancedInterval d` (which forces `d ≥ 2`), the
   centroid sum `A = ∑_{j ∈ I} circleSite d j` satisfies `‖A‖ = sin(π |I| / d) / sin(π / d) ≥ d / 4`
   (`norm_intervalCentroidSum`, `quarter_mul_le_norm_intervalCentroidSum`), so placing
   `u = A / (3 ‖A‖)` and `v = -u` yields hub distance `2 / 3` (`dist_auxSiteLeft_auxSiteRight`) and
   total star-wire length at most `8 d / 9` (`sum_dist_circleSite_aux_le`).
2. **Circle diagonal-rate bound (`delta_circleSite_le_two_pi`)**:
   applying `SpectralSpace.delta_image_le_sum_path_dist` along the `(d - 1)`-chord arc around the
   unit circle (and `SpectralSpace.delta_empty` at `d = 0`) gives
   `S.delta (Finset.univ.image (circleSite d)) ≤ 2 * π` for every `d : ℕ` in every
   `SpectralSpace K (EuclideanSpace ℝ (Fin 2))` over any field `K` (finite or infinite). Unlike
   [Raz2026NonCommutative], §5.1, which uses normalized Gaussian mean width to obtain `δ < π`, this
   path bound is an original step requiring only a supplied `SpectralSpace` and no mean-width patch
   formula.
3. **Steps toward #18364: exact price of `doubled`, strict-length factored summand price bound, and
   balanced-cover rank lower bounds**:
   in any supplied `S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))`:
   * `price_noncommWordTensor_doubled` and `priceBits_noncommWordTensor_doubled` (step toward
     [Raz2026NonCommutative], eq. (7), p. 12): the `2k`-party word tensor of
     `doubled K (Fin n) k` has exact price `2k · log n` (`2k · log₂ n` bits).
   * `price_le_of_balancedInterval_rank` (strict-length, factored step toward
     [Raz2026NonCommutative], Lemma 5.2, p. 13): every nonzero `d`-party tensor with leg sizes
     `≤ q` and an explicit rank-`r` factorization across `I : BalancedInterval d` (covering all
     `d ≥ 2`, including `d = 2`) has price at most `(8 d / 9) log q + (2 / 3) log r`. Note the
     interval convention: Raz v2 (pp. 12–17) allows `d / 3 ≤ |I| ≤ 2 d / 3` (which permits a
     length-`2` interval at `d = 6`), whereas `BalancedInterval.lt_len` requires strict
     `d / 3 < stop - start ≤ 2 * d / 3` (matching `exists_interval_decomposition_of_circuit`).
   * `log_lower_bound_of_balancedCover`, `rank_lower_bound_of_balancedCover_of_delta_le`, and
     `rank_lower_bound_of_balancedCover` (original cover steps feeding Theorem 3 in #18364): given
     `K`, `n ≥ 1`, a supplied `SpectralSpace` `S`, and an admitted balanced-interval rank-`r` cover
     `T` of `noncommWordTensor K (doubled K (Fin n) k) (2 * k)`, `log_lower_bound_of_balancedCover`
     holds for all `k : ℕ`, and for `k ≥ 2` any rate bound `δ` yields
     `n ^ (k / 3) / k ^ (3 * δ) ≤ r`, specializing to `n ^ (k / 3) / k ^ (6 * π) ≤ r` from
     `delta_circleSite_le_two_pi` (and `n ^ (k / 3) / k ^ (3 * π) ≤ r` when `δ = π`). Constructing
     the cover from a circuit and supplying a 2D Euclidean `SpectralSpace` are proof obligations
     for Theorem 3 (handled in the follow-up Layer B PR and #8623).

## Main definitions

* `Cslib.Circuits.Arithmetic.circleSite`: unit-circle placement `Fin d → EuclideanSpace ℝ (Fin 2)`.
* `Cslib.Circuits.Arithmetic.intervalCentroidSum`: sum of circle sites over a balanced interval.
* `Cslib.Circuits.Arithmetic.auxSiteLeft`, `Cslib.Circuits.Arithmetic.auxSiteRight`: auxiliary hub
  sites `±A / (3 ‖A‖)`.

## Main results

* `Cslib.Circuits.Arithmetic.norm_circleSite`,
  `Cslib.Circuits.Arithmetic.dist_circleSite_antipodal`,
  `Cslib.Circuits.Arithmetic.dist_circleSite_step`,
  `Cslib.Circuits.Arithmetic.sum_circleSite`.
* `Cslib.Circuits.Arithmetic.norm_intervalCentroidSum`,
  `Cslib.Circuits.Arithmetic.quarter_mul_le_norm_intervalCentroidSum`,
  `Cslib.Circuits.Arithmetic.dist_auxSiteLeft_auxSiteRight`,
  `Cslib.Circuits.Arithmetic.sum_dist_circleSite_aux_le`.
* `Cslib.Circuits.Arithmetic.delta_circleSite_le_two_pi`.
* `Cslib.Circuits.Arithmetic.price_noncommWordTensor_doubled`,
  `Cslib.Circuits.Arithmetic.priceBits_noncommWordTensor_doubled`,
  `Cslib.Circuits.Arithmetic.price_le_of_balancedInterval_rank`,
  `Cslib.Circuits.Arithmetic.log_lower_bound_of_balancedCover`,
  `Cslib.Circuits.Arithmetic.rank_lower_bound_of_balancedCover_of_delta_le`,
  `Cslib.Circuits.Arithmetic.rank_lower_bound_of_balancedCover`.

## References

* [R. Raz, *Exponential Lower Bounds for Non-Commutative Circuits*][Raz2026NonCommutative],
  arXiv:2612.06725v2 (Dec 2026) / ECCC TR26-359, §§5.1 and 5.3–5.4, pp. 12–17.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset Cslib.PartyTensor
open scoped RealInnerProductSpace

/-! ### Unit-circle placement and balanced-interval auxiliary hubs -/

section CircleGeometry

/-- Equally spaced points on the unit circle in `ℝ²`:
`circleSite d j = (cos (2π j / d), sin (2π j / d))` ([Raz2026NonCommutative], §5.1, p. 12). -/
noncomputable def circleSite (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (j.val : ℝ) / d),
    Real.sin (2 * Real.pi * (j.val : ℝ) / d)]

/-- First coordinate of `circleSite d j`. -/
@[simp, scoped grind =]
theorem circleSite_apply_zero (d : ℕ) (j : Fin d) :
    circleSite d j 0 = Real.cos (2 * Real.pi * (j.val : ℝ) / d) := by
  rw [circleSite]
  rfl

/-- Second coordinate of `circleSite d j`. -/
@[simp, scoped grind =]
theorem circleSite_apply_one (d : ℕ) (j : Fin d) :
    circleSite d j 1 = Real.sin (2 * Real.pi * (j.val : ℝ) / d) := by
  rw [circleSite]
  rfl

/-- Every circle site lies on the unit circle. -/
@[simp, scoped grind =]
theorem norm_circleSite (d : ℕ) (j : Fin d) : ‖circleSite d j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleSite_apply_zero, circleSite_apply_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Antipodal slots `firstSlot r` and `secondSlot r` sit at opposite points of the unit circle. -/
@[scoped grind =]
theorem circleSite_antipodal {k : ℕ} (r : Fin k) :
    circleSite (2 * k) (secondSlot r) = -circleSite (2 * k) (firstSlot r) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Fin.pos r).ne').ne'
  have hang :
      2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
        2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp [hk]
  ext i
  fin_cases i
  · change Real.cos (2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
      -Real.cos (2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [hang, Real.cos_add_pi]
  · change Real.sin (2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
      -Real.sin (2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [hang, Real.sin_add_pi]

/-- Antipodal circle sites are at distance `2` ([Raz2026NonCommutative], §5.1, p. 12). -/
@[simp, scoped grind =]
theorem dist_circleSite_antipodal {k : ℕ} (r : Fin k) :
    dist (circleSite (2 * k) (firstSlot r)) (circleSite (2 * k) (secondSlot r)) = 2 := by
  rw [circleSite_antipodal, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_ofNat, norm_circleSite, mul_one]

private theorem repr_symm_circleSite (d : ℕ) (j : Fin d) :
    Complex.orthonormalBasisOneI.repr.symm (circleSite d j) =
      Complex.exp (Complex.I * ((2 * Real.pi * (j.val : ℝ) / d : ℝ) : ℂ)) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, mul_comm Complex.I, Complex.exp_mul_I]
  simp [circleSite_apply_zero, circleSite_apply_one]

private theorem norm_exp_I_mul_two_sub_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ‖Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) - 1‖ = 2 * Real.sin θ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ))]

private theorem exp_I_mul_two_pi_div_pow (d n : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi / d : ℝ) : ℂ)) ^ n =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / d : ℝ) : ℂ)) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem exp_I_mul_two_pi_div_ne_one {d : ℕ} (hd : 2 ≤ d) :
    Complex.exp (Complex.I * ((2 * Real.pi / d : ℝ) : ℂ)) ≠ 1 := by
  intro h
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlt : Real.pi / d < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < d))
  have hnorm := norm_exp_I_mul_two_sub_one (θ := Real.pi / d) (by positivity) hlt.le
  rw [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring, h, sub_self, norm_zero] at hnorm
  have hsin : 0 < Real.sin (Real.pi / d) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  linarith

/-- Consecutive circle sites lie at chord distance `2 sin(π / d)`
([Raz2026NonCommutative], §5.1, p. 12). -/
theorem dist_circleSite_step {d : ℕ} (j j' : Fin d) (hstep : j'.val = j.val + 1) :
    dist (circleSite d j) (circleSite d j') = 2 * Real.sin (Real.pi / d) := by
  have hd : 0 < d := Fin.pos j'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [dist_comm, dist_eq_norm, ← Complex.orthonormalBasisOneI.repr.symm.norm_map, map_sub,
    repr_symm_circleSite, repr_symm_circleSite, ← exp_I_mul_two_pi_div_pow,
    ← exp_I_mul_two_pi_div_pow, hstep, pow_succ,
    show ∀ a b : ℂ, a * b - a = a * (b - 1) from fun a b => by ring, norm_mul,
    exp_I_mul_two_pi_div_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hle : Real.pi / (d : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast hd)
  simpa only [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring] using
    norm_exp_I_mul_two_sub_one (θ := Real.pi / d) (by positivity) hle

/-- The `d` equally spaced points on the unit circle sum to `0` for `d ≥ 2`
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem sum_circleSite {d : ℕ} (hd : 2 ≤ d) : ∑ j : Fin d, circleSite d j = 0 := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [map_sum, map_zero]
  set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / d : ℝ) : ℂ))
  have hsum :
      (∑ j : Fin d, Complex.orthonormalBasisOneI.repr.symm (circleSite d j)) =
        ∑ j ∈ range d, ω ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ω ^ j)]
    refine sum_congr rfl fun j _ => ?_
    rw [repr_symm_circleSite, exp_I_mul_two_pi_div_pow]
  rw [hsum, geom_sum_eq (exp_I_mul_two_pi_div_ne_one hd), exp_I_mul_two_pi_div_pow]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 2 * Real.pi * (d : ℝ) / (d : ℝ) = 2 * Real.pi := by field_simp [hdne]
  rw [hmul, mul_comm Complex.I]
  simp [Complex.exp_two_pi_mul_I]

/-- Sum `A = ∑_{j ∈ I} circleSite d j` of the circle sites in a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
noncomputable def intervalCentroidSum {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ j : Fin d with I.mem j, circleSite d j

/-- Defining sum equation for `intervalCentroidSum`. -/
theorem intervalCentroidSum_eq {d : ℕ} (I : BalancedInterval d) :
    intervalCentroidSum I = ∑ j : Fin d with I.mem j, circleSite d j := by
  rw [intervalCentroidSum]

private theorem two_le_of_balancedInterval {d : ℕ} (I : BalancedInterval d) : 2 ≤ d := by
  have h1 := I.lt_len
  have h2 := I.len_le
  match d with
  | 0 | 1 => omega
  | _ + 2 => omega

/-- Exact Euclidean norm of `intervalCentroidSum I`:
`‖A‖ = sin(π |I| / d) / sin(π / d)` ([Raz2026NonCommutative], §5.3, p. 15). -/
theorem norm_intervalCentroidSum {d : ℕ} (I : BalancedInterval d) :
    ‖intervalCentroidSum I‖ =
      Real.sin (Real.pi * ((I.stop - I.start : ℕ) : ℝ) / d) / Real.sin (Real.pi / d) := by
  have hd2 : 2 ≤ d := two_le_of_balancedInterval I
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set h : ℕ := I.stop - I.start
  set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / d : ℝ) : ℂ))
  have hstart_le : I.start ≤ I.stop := by have := I.lt_len; omega
  have hstop_le : I.stop ≤ d := I.stop_le
  let e : Fin h ↪ Fin d :=
    ⟨fun ℓ => ⟨I.start + ℓ.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp only at this; omega)⟩
  have hfilter : (univ.filter fun j : Fin d => I.mem j) = univ.map e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j.val - I.start, by omega⟩,
        Fin.ext (by change I.start + (j.val - I.start) = j.val; omega)⟩
    · rintro ⟨ℓ, rfl⟩
      exact ⟨Nat.le_add_right _ _, by change I.start + ℓ.val < I.stop; omega⟩
  have hC :
      Complex.orthonormalBasisOneI.repr.symm (intervalCentroidSum I) =
        ω ^ I.start * ∑ ℓ ∈ range h, ω ^ ℓ := by
    rw [intervalCentroidSum_eq, hfilter, map_sum, sum_map, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [repr_symm_circleSite, ← exp_I_mul_two_pi_div_pow, ← pow_add]
    rfl
  rw [← Complex.orthonormalBasisOneI.repr.symm.norm_map, hC, norm_mul, exp_I_mul_two_pi_div_pow,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    geom_sum_eq (exp_I_mul_two_pi_div_ne_one hd2), norm_div, exp_I_mul_two_pi_div_pow]
  have hh_le : (h : ℝ) ≤ d := by exact_mod_cast (by omega : h ≤ d)
  have hnum_le : Real.pi * (h : ℝ) / (d : ℝ) ≤ Real.pi := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hd0).mpr hh_le)
  have hden_le : Real.pi / (d : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ d))
  have hnum := norm_exp_I_mul_two_sub_one (θ := Real.pi * (h : ℝ) / d) (by positivity) hnum_le
  have hden := norm_exp_I_mul_two_sub_one (θ := Real.pi / d) (by positivity) hden_le
  rw [show 2 * (Real.pi * (h : ℝ) / (d : ℝ)) = 2 * Real.pi * (h : ℝ) / d by ring] at hnum
  rw [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring] at hden
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

private theorem sqrt_three_div_two_le_sin {x : ℝ}
    (hx1 : Real.pi / 3 ≤ x) (hx2 : x ≤ 2 * Real.pi / 3) :
    √3 / 2 ≤ Real.sin x := by
  by_cases hmid : x ≤ Real.pi / 2
  · rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hx1
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- Lower bound `‖A‖ ≥ √3 · d / (2π) ≥ d / 4` for every strict-length balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem quarter_mul_le_norm_intervalCentroidSum {d : ℕ} (I : BalancedInterval d) :
    (d : ℝ) / 4 ≤ ‖intervalCentroidSum I‖ := by
  rw [norm_intervalCentroidSum I]
  have hlt := I.lt_len
  have hle := I.len_le
  have hd2 : 2 ≤ d := two_le_of_balancedInterval I
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set h : ℕ := I.stop - I.start
  have hlo : (d : ℝ) / 3 ≤ (h : ℝ) := by
    have : d ≤ 3 * h := by omega
    cast_linarith
  have hhi : (h : ℝ) ≤ 2 * (d : ℝ) / 3 := by
    have : 3 * h ≤ 2 * d := by omega
    cast_linarith
  have hx1 : Real.pi / 3 ≤ Real.pi * (h : ℝ) / d := by
    rw [div_le_div_iff₀ (by norm_num) hd0]
    nlinarith [Real.pi_pos]
  have hx2 : Real.pi * (h : ℝ) / d ≤ 2 * Real.pi / 3 := by
    rw [div_le_div_iff₀ hd0 (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_num : √3 / 2 ≤ Real.sin (Real.pi * (h : ℝ) / d) := sqrt_three_div_two_le_sin hx1 hx2
  have hsin_den_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < d)))
  have hsin_den_le : Real.sin (Real.pi / d) ≤ Real.pi / d := Real.sin_le (by positivity)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hratio : (1 : ℝ) / 4 ≤ √3 / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hsq : (2 * Real.pi) ^ 2 ≤ (4 * √3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg 3, Real.pi_pos]
  calc (d : ℝ) / 4 = (1 / 4) * d := by ring
    _ ≤ (√3 / (2 * Real.pi)) * d := mul_le_mul_of_nonneg_right hratio hd0.le
    _ = (√3 / 2) / (Real.pi / d) := by field_simp [hd0.ne', Real.pi_pos.ne']
    _ ≤ Real.sin (Real.pi * (h : ℝ) / d) / Real.sin (Real.pi / d) :=
        div_le_div₀ ((by positivity : (0 : ℝ) ≤ √3 / 2).trans hsin_num) hsin_num hsin_den_pos
          hsin_den_le

/-- Left auxiliary hub `u = A / (3 ‖A‖)` inside the unit disk for a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
noncomputable def auxSiteLeft {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  (3 * ‖intervalCentroidSum I‖)⁻¹ • intervalCentroidSum I

/-- Defining equation for `auxSiteLeft`. -/
theorem auxSiteLeft_eq {d : ℕ} (I : BalancedInterval d) :
    auxSiteLeft I = (3 * ‖intervalCentroidSum I‖)⁻¹ • intervalCentroidSum I := by
  rw [auxSiteLeft]

/-- Right auxiliary hub `v = -u` inside the unit disk for a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
noncomputable def auxSiteRight {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  -auxSiteLeft I

/-- Defining equation `auxSiteRight I = -auxSiteLeft I`. -/
@[scoped grind =]
theorem auxSiteRight_eq {d : ℕ} (I : BalancedInterval d) :
    auxSiteRight I = -auxSiteLeft I := by
  rw [auxSiteRight]

/-- The left auxiliary hub sits at distance `1 / 3` from the origin. -/
theorem norm_auxSiteLeft {d : ℕ} (I : BalancedInterval d) :
    ‖auxSiteLeft I‖ = 1 / 3 := by
  have hd2 : 2 ≤ d := two_le_of_balancedInterval I
  have hpos : 0 < ‖intervalCentroidSum I‖ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 4)
      (quarter_mul_le_norm_intervalCentroidSum I)
  rw [auxSiteLeft_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp [hpos.ne']

/-- The right auxiliary hub sits at distance `1 / 3` from the origin. -/
theorem norm_auxSiteRight {d : ℕ} (I : BalancedInterval d) :
    ‖auxSiteRight I‖ = 1 / 3 := by
  rw [auxSiteRight_eq, norm_neg, norm_auxSiteLeft I]

/-- The wire between the two auxiliary hubs `u` and `v = -u` has exact length `2 / 3`
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem dist_auxSiteLeft_auxSiteRight {d : ℕ} (I : BalancedInterval d) :
    dist (auxSiteLeft I) (auxSiteRight I) = 2 / 3 := by
  rw [auxSiteRight_eq, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat,
    norm_auxSiteLeft I]
  norm_num

private theorem dist_le_one_sub_inner_add_half_norm_sq {y z : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ = 1) : dist y z ≤ 1 - ⟪y, z⟫ + ‖z‖ ^ 2 / 2 := by
  have hsq : dist y z ^ 2 = 1 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hy, one_pow]
  have hlin : dist y z ≤ (1 + dist y z ^ 2) / 2 := by nlinarith [sq_nonneg (dist y z - 1)]
  linarith

/-- Total wire length from the `d` circle sites to their assigned auxiliary hubs is at most
`8 d / 9` ([Raz2026NonCommutative], §5.3, p. 16). -/
theorem sum_dist_circleSite_aux_le {d : ℕ} (I : BalancedInterval d) :
    ∑ j : Fin d, dist (circleSite d j) (if I.mem j then auxSiteLeft I else auxSiteRight I) ≤
      8 * (d : ℝ) / 9 := by
  have hd2 : 2 ≤ d := two_le_of_balancedInterval I
  set u := auxSiteLeft I
  have hu : ‖u‖ = 1 / 3 := norm_auxSiteLeft I
  have hbound : ∀ j : Fin d,
      dist (circleSite d j) (if I.mem j then u else -u) ≤
        (1 + (1 / 3 : ℝ) ^ 2 / 2) -
          (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫) := by
    intro j
    split_ifs
    · have h := dist_le_one_sub_inner_add_half_norm_sq (z := u) (norm_circleSite d j)
      rw [hu] at h
      linarith
    · have h := dist_le_one_sub_inner_add_half_norm_sq (z := -u) (norm_circleSite d j)
      rw [norm_neg, hu, inner_neg_right] at h
      linarith
  have hcomp :
      (∑ j : Fin d with ¬ I.mem j, circleSite d j) = -intervalCentroidSum I := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin d)))
      (p := fun j => I.mem j) (f := circleSite d)
    rw [sum_circleSite hd2] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hinner_sum :
      ∑ j : Fin d, (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫) =
        2 * ⟪intervalCentroidSum I, u⟫ := by
    rw [sum_ite, sum_neg_distrib, ← sum_inner, ← sum_inner, hcomp, inner_neg_left]
    change ⟪intervalCentroidSum I, u⟫ + - -⟪intervalCentroidSum I, u⟫ = _
    ring
  have hinner_val : ⟪intervalCentroidSum I, u⟫ = ‖intervalCentroidSum I‖ / 3 := by
    have hpos : 0 < ‖intervalCentroidSum I‖ :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 4)
        (quarter_mul_le_norm_intervalCentroidSum I)
    simp only [u, auxSiteLeft_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']
  have hA := quarter_mul_le_norm_intervalCentroidSum I
  calc ∑ j : Fin d, dist (circleSite d j) (if I.mem j then u else -u)
      ≤ ∑ j : Fin d, ((1 + (1 / 3 : ℝ) ^ 2 / 2) -
          (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫)) :=
        sum_le_sum fun j _ => hbound j
    _ = (d : ℝ) * (1 + (1 / 3 : ℝ) ^ 2 / 2) - 2 * (‖intervalCentroidSum I‖ / 3) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hinner_sum,
          hinner_val]
    _ ≤ 8 * (d : ℝ) / 9 := by linarith

end CircleGeometry

/-! ### Circle diagonal-rate bound -/

section CircleRateBound

/-- **Circle diagonal-rate bound (original step toward #18364)**: in any spectral space on `ℝ²`,
applying `SpectralSpace.delta_image_le_sum_path_dist` along the `(d - 1)`-chord arc around the unit
circle (and `SpectralSpace.delta_empty` at `d = 0`) bounds the diagonal rate of the `d` unit-circle
sites by `2π` for every `d : ℕ`. Unlike [Raz2026NonCommutative], §5.1 (which uses normalized
Gaussian mean width to obtain `δ < π`), this bound holds for every supplied `SpectralSpace` over
any field without a mean-width formula. -/
theorem delta_circleSite_le_two_pi {K : Type*} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    S.delta (univ.image (circleSite d)) ≤ 2 * Real.pi := by
  rcases d with _ | m
  · rw [univ_eq_empty, image_empty, S.delta_empty]
    positivity
  · have hd0 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    calc S.delta (univ.image (circleSite (m + 1)))
        ≤ ∑ j : Fin m, dist (circleSite (m + 1) j.castSucc) (circleSite (m + 1) j.succ) :=
          S.delta_image_le_sum_path_dist (circleSite (m + 1))
      _ = (m : ℝ) * (2 * Real.sin (Real.pi / (m + 1 : ℕ))) := by
          rw [sum_congr rfl fun j _ => dist_circleSite_step j.castSucc j.succ rfl,
            sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * (Real.pi / (m + 1 : ℕ))) := by
          have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          have hsin : Real.sin (Real.pi / (m + 1 : ℕ)) ≤ Real.pi / (m + 1 : ℕ) :=
            Real.sin_le (by positivity)
          have hsin0 : 0 ≤ Real.sin (Real.pi / (m + 1 : ℕ)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m + 1)))
          nlinarith
      _ = 2 * Real.pi := by field_simp [hd0.ne']

end CircleRateBound

/-! ### Exact price of `doubled`, summand price step, and balanced-cover lower bounds -/

section TensorPricing

/-- **Strict-length, factored summand price bound (step toward #18364;
[Raz2026NonCommutative], Lemma 5.2, p. 13)**: in any spectral space on `ℝ²`, every nonzero
`d`-party tensor with leg cardinalities `≤ q` and an explicit rank-`r` factorization across a
strict-length balanced interval `I : BalancedInterval d` (`d / 3 < |I| ≤ 2 d / 3`, covering all
`d ≥ 2`, including `d = 2`) satisfies `H(t; circleSite d) ≤ (8 d / 9) log q + (2 / 3) log r`.
(Raz v2, Lemma 5.2 allows non-strict `d / 3 ≤ |I| ≤ 2 d / 3`; positivity of `q` and `r` is derived
from `y` and `hy`.) -/
theorem price_le_of_balancedInterval_rank {K : Type*} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {d q r : ℕ}
    (I : BalancedInterval d) (t : PartyTensor K (Fin d))
    (hcard : ∀ j, Fintype.card (t.Index j) ≤ q)
    (α β : Fin r → (∀ j, t.Index j) → K)
    (hα : ∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x')
    (hβ : ∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x')
    (ht : ∀ x, t.entry x = ∑ c, α c x * β c x)
    {y : ∀ j, t.Index j} (hy : t.entry y ≠ 0) :
    S.toPricedSpace.price (circleSite d) t ≤
      (8 * (d : ℝ) / 9) * Real.log q + (2 / 3 : ℝ) * Real.log r := by
  have hd2 : 2 ≤ d := two_le_of_balancedInterval I
  have hpos (j : Fin d) : 0 < Fintype.card (t.Index j) := Fintype.card_pos_iff.mpr ⟨y j⟩
  have hq : 0 < q := (hpos ⟨0, by omega⟩).trans_le (hcard ⟨0, by omega⟩)
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => hy (by subst hr0; simp [ht y])
  let z : Fin d ⊕ Bool → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (circleSite d) fun b => if b then auxSiteLeft I else auxSiteRight I
  have hpush_le := push_le_prod_wire_hubs (Sum.inl : Fin d → Fin d ⊕ Bool) t I.mem α β hα hβ ht
    (Sum.inr true) (Sum.inr false)
  have hne_wire (j : Fin d) :
      ∃ x, (wire K (Fintype.card (t.Index j)) (Sum.inl j)
        (if I.mem j then Sum.inr true else Sum.inr false)).entry x ≠ 0 :=
    ⟨fun _ _ => ⟨0, hpos j⟩, by simp [wire, push, unit_entry]⟩
  have hne_prod : ∃ x, (PartyTensor.prod fun j : Fin d =>
      wire K (Fintype.card (t.Index j)) (Sum.inl j)
        (if I.mem j then Sum.inr true else Sum.inr false)).entry x ≠ 0 := by
    choose x hx using hne_wire
    refine ⟨fun p j => x j p, ?_⟩
    change (∏ j : Fin d, (wire K (Fintype.card (t.Index j)) (Sum.inl j)
      (if I.mem j then Sum.inr true else Sum.inr false)).entry (x j)) ≠ 0
    exact prod_ne_zero_iff.mpr fun j _ => hx j
  have hne_hub : ∃ x, (wire K r (Sum.inr true : Fin d ⊕ Bool) (Sum.inr false)).entry x ≠ 0 :=
    ⟨fun _ _ => ⟨0, hr⟩, by simp [wire, push, unit_entry]⟩
  obtain ⟨x₁, hx₁⟩ := hne_prod
  obtain ⟨x₂, hx₂⟩ := hne_hub
  have hle := S.toPricedSpace.price_le_of_le z hpush_le (push_entry_ne_zero Sum.inl hy)
  rw [S.toPricedSpace.price_push z Sum.inl t, S.toPricedSpace.price_mul z hx₁ hx₂,
    S.toPricedSpace.price_prod z _ hne_wire] at hle
  have hstep :
      (∑ j : Fin d, S.toPricedSpace.price z
        (wire K (Fintype.card (t.Index j)) (Sum.inl j)
          (if I.mem j then Sum.inr true else Sum.inr false))) ≤
      (∑ j : Fin d, dist (circleSite d j) (if I.mem j then auxSiteLeft I else auxSiteRight I)) *
        Real.log q := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ (hpos j)]
    have hdist : dist (z (Sum.inl j)) (z (if I.mem j then Sum.inr true else Sum.inr false)) =
        dist (circleSite d j) (if I.mem j then auxSiteLeft I else auxSiteRight I) := by
      split_ifs <;> rfl
    rw [hdist]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hpos j) (by exact_mod_cast hcard j)) dist_nonneg
  have hhub :
      S.toPricedSpace.price z (wire K r (Sum.inr true) (Sum.inr false)) =
        (2 / 3 : ℝ) * Real.log r := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ hr]
    simpa [z] using congrArg (· * Real.log r) (dist_auxSiteLeft_auxSiteRight I)
  rw [hhub] at hle
  change S.toPricedSpace.price (circleSite d) t ≤ _ at hle
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hmul := mul_le_mul_of_nonneg_right (sum_dist_circleSite_aux_le I) hlogq
  linarith

variable {K : Type} [Field K]

/-- **Exact Euclidean price of `doubled` (step toward #18364; [Raz2026NonCommutative], §5.1, eq.
(7), p. 12)**: in any spectral space on `ℝ²`, placing
`noncommWordTensor K (doubled K (Fin n) k) (2 * k)` at `circleSite (2 * k)` yields exact price
`2k · log n`. -/
theorem price_noncommWordTensor_doubled
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    S.toPricedSpace.price (circleSite (2 * k))
      (noncommWordTensor K (doubled K (Fin n) k) (2 * k)) = (2 * k : ℝ) * Real.log n := by
  have hne (r : Fin k) : ∃ y, (wire K n (firstSlot r) (secondSlot r)).entry y ≠ 0 :=
    ⟨fun _ _ => ⟨0, hn⟩, by simp [wire, push, unit_entry]⟩
  rw [S.toPricedSpace.price_congr _ (antisymmRel_noncommWordTensor_doubled K k n),
    S.toPricedSpace.price_prod _ _ hne]
  simp_rw [S.toPricedSpace_hasExactWirePrices.price_wire _ _ _ hn, dist_circleSite_antipodal]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem doubled_entry_zero_ne_zero (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).entry (fun _ => ⟨0, hn⟩) ≠ 0 := by
  rw [noncommWordTensor_doubled_entry]
  simp

/-- Base-2 bit-price step toward [Raz2026NonCommutative], eq. (7), p. 12 (for #18364):
`H_2(T; y) = 2k · log₂ n`. -/
theorem priceBits_noncommWordTensor_doubled
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    S.toPricedSpace.priceBits (circleSite (2 * k))
      (noncommWordTensor K (doubled K (Fin n) k) (2 * k)) =
        ↑((2 * k : ℝ) * Real.logb 2 n) := by
  classical
  rw [PricedSpace.priceBits, ite_eq_left ⟨_, doubled_entry_zero_ne_zero k hn⟩,
    price_noncommWordTensor_doubled S k hn, Real.logb, mul_div_assoc]

section BalancedCover

variable (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {k n r : ℕ}
  (hn : 0 < n)
  (T : BalancedInterval (2 * k) → PartyTensor K (Fin (2 * k)))
  (hcard : ∀ I j, Fintype.card ((T I).Index j) = n)
  (hcov : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy T)
  (hrank : ∀ I : BalancedInterval (2 * k),
    ∃ α β : Fin r → (∀ j, (T I).Index j) → K,
      (∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x') ∧
      (∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x') ∧
      ∀ x, (T I).entry x = ∑ c, α c x * β c x)

include hn hcard hcov hrank in
/-- **Logarithmic cover inequality for `doubled` (original cover step toward #18364)**:
given a supplied `SpectralSpace` `S` on `ℝ²` and an admitted balanced-interval rank-`r` cover `T`
of `noncommWordTensor K (doubled K (Fin n) k) (2 * k)` (`n ≥ 1`),
`2k · log n ≤ (16k / 9) · log n + (2 / 3) · log r + δ(circleSite (2k)) · log L`. -/
theorem log_lower_bound_of_balancedCover :
    (2 * k : ℝ) * Real.log n ≤
      (8 * (2 * k : ℝ) / 9) * Real.log n + (2 / 3 : ℝ) * Real.log r +
        S.delta (univ.image (circleSite (2 * k))) *
          Real.log (Fintype.card (BalancedInterval (2 * k))) := by
  classical
  let e : Fin (Fintype.card (BalancedInterval (2 * k))) ≃ BalancedInterval (2 * k) :=
    (Fintype.equivFin (BalancedInterval (2 * k))).symm
  have hcov' : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy (T ∘ e) :=
    hcov.reindex e
  have hbound := S.toPricedSpace.price_le_of_coveredBy (circleSite (2 * k)) hcov'
    (doubled_entry_zero_ne_zero k hn)
    (c := (8 * (2 * k : ℝ) / 9) * Real.log n + (2 / 3 : ℝ) * Real.log r) fun idx => by
      dsimp only [Function.comp_apply]
      by_cases hzero : ∀ x, (T (e idx)).entry x = 0
      · exact Or.inl hzero
      · push Not at hzero
        obtain ⟨x, hx⟩ := hzero
        obtain ⟨α, β, hα, hβ, ht⟩ := hrank (e idx)
        exact Or.inr <|
          by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
            price_le_of_balancedInterval_rank S (e idx) (T (e idx))
              (fun j => (hcard (e idx) j).le) α β hα hβ ht hx
  rwa [price_noncommWordTensor_doubled S k hn] at hbound

include hn hcard hcov hrank in
/-- **Parameterized balanced-cover rank lower bound (original cover step toward #18364)**:
for any upper bound `δ` on `S.delta (univ.image (circleSite (2 * k)))`, every admitted
strict-length balanced-interval rank-`r` cover of
`noncommWordTensor K (doubled K (Fin n) k) (2 * k)` (`k ≥ 2`, `n ≥ 1`) satisfies
`n ^ (k / 3) / k ^ (3 * δ) ≤ r`. -/
theorem rank_lower_bound_of_balancedCover_of_delta_le (hk : 2 ≤ k) {δ : ℝ}
    (hdelta : S.delta (univ.image (circleSite (2 * k))) ≤ δ) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (3 * δ) ≤ (r : ℝ) := by
  have hδ : 0 ≤ δ := (S.delta_nonneg _).trans hdelta
  obtain ⟨I₀, y₀, hy₀⟩ := hcov.exists_entry_ne_zero (doubled_entry_zero_ne_zero k hn)
  obtain ⟨α₀, β₀, -, -, ht₀⟩ := hrank I₀
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => hy₀ (by subst hr0; simp [ht₀ y₀])
  have hineq := log_lower_bound_of_balancedCover S hn T hcard hcov hrank
  have hcard_pos : 1 ≤ Fintype.card (BalancedInterval (2 * k)) :=
    Fintype.card_pos_iff.mpr (BalancedInterval.nonempty_of_three_le (by omega))
  have hcard_le : Fintype.card (BalancedInterval (2 * k)) ≤ k ^ 2 := by
    have h4 : 2 * k = 4 ∨ 6 ≤ 2 * k := by omega
    have hdiv : (2 * k) ^ 2 / 4 = k ^ 2 := by
      rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    exact (BalancedInterval.card_balancedInterval_le h4).trans_eq hdiv
  have hlog_le :
      S.delta (univ.image (circleSite (2 * k))) *
          Real.log (Fintype.card (BalancedInterval (2 * k))) ≤
        δ * (2 * Real.log (k : ℝ)) := by
    have hpow : Real.log ((k : ℝ) ^ 2) = 2 * Real.log (k : ℝ) := by
      rw [Real.log_pow]
      push_cast
      rfl
    rw [← hpow]
    exact mul_le_mul hdelta
      (Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le))
      (Real.log_nonneg (by exact_mod_cast hcard_pos)) hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog :
      ((k : ℝ) / 3) * Real.log n - (3 * δ) * Real.log (k : ℝ) ≤ Real.log r := by
    linarith
  have hexp : Real.exp (((k : ℝ) / 3) * Real.log n - (3 * δ) * Real.log (k : ℝ)) ≤ r :=
    (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hr0)
  rwa [Real.exp_sub, mul_comm ((k : ℝ) / 3), mul_comm (3 * δ),
    ← Real.rpow_def_of_pos hn0, ← Real.rpow_def_of_pos hk0] at hexp

include S hn hcard hcov hrank in
/-- **Universal-rate balanced-cover rank lower bound (original cover step toward #18364)**:
combining `rank_lower_bound_of_balancedCover_of_delta_le` with `delta_circleSite_le_two_pi`
(`δ ≤ 2π`) yields `n ^ (k / 3) / k ^ (6 * π) ≤ r` in every supplied `SpectralSpace` on `ℝ²`. -/
theorem rank_lower_bound_of_balancedCover (hk : 2 ≤ k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (6 * Real.pi) ≤ (r : ℝ) := by
  simpa only [show 3 * (2 * Real.pi) = 6 * Real.pi by ring] using
    rank_lower_bound_of_balancedCover_of_delta_le S hn T hcard hcov hrank hk
      (delta_circleSite_le_two_pi S (2 * k))

end BalancedCover

end TensorPricing

end Cslib.Circuits.Arithmetic
