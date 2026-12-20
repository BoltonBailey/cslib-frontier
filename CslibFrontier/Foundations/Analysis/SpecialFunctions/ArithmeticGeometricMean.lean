/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Tactic.LinearCombination

/-!
# Monotonicity of the arithmetic-geometric mean and the Landen equations of an AGM ratio

Mathlib's `NNReal.agm` comes with its basic bounds, the shift `agm_eq_agm_gm_am` and homogeneity
`agm_mul_distrib`. This file adds monotonicity in both arguments and applies it, with two scaled
forms of the AGM step, to the ratio

  `agmModulus κ = 2 * agm 1 κ / agm 1 κ'`, where `κ' = sqrt (1 - κ ^ 2)`.

The results are equations between AGM ratios. They are motivated by Landen's transformations of
the complete elliptic integral `K`, but no elliptic integral is defined or used here. The ratio
involves both the modulus `κ` and the complementary modulus `κ'`, and each equation transforms
both. On the shared interior domain `0 < κ < 1`, Gauss's formula `K(κ) = pi / (2 agm(1, κ'))`
[DLMF, eq. 19.8.5][DLMF] identifies `agmModulus κ` with `2 K(κ) / K'(κ)`, where
`K'(κ) = K(κ')`; this identification is not formalized here. Under it, the descending Landen
transformation `κ₁ = (1 - κ') / (1 + κ')`, `K(κ) = (1 + κ₁) K(κ₁)` [DLMF, eqs. 19.8.11 and
19.8.12][DLMF] corresponds to `agmModulus κ₁ = agmModulus κ / 2`, and the ascending modulus
`κ₂ = 2 sqrt κ / (1 + κ)` [DLMF, eq. 19.8.16][DLMF] to `agmModulus κ₂ = 2 * agmModulus κ`.

The equations are stated for `κ ≤ 1`. At the endpoint `κ = 1` both transforms fix `1`, and both
sides of each equation are `0` because `agmModulus 1 = 2 / agm 1 0 = 0` by the convention
`a / 0 = 0`; at `κ = 0` both transforms fix `0` and `agmModulus 0 = 0`.

The intended client is the sharp form of the minimum-order bound for filters (#10482,
milestone 6): `2 K(κ) / K'(κ)` is the capacity of the two-slit ring with plates `[0, κ ^ 2]` and
`[1, ∞]`, and the ascending equation is the equality case of the degree-2 Landen step for that
ring. Identifying the capacity with `agmModulus` also needs the asymptotics
`agm 1 y * log (4 / y) → pi / 2` as `y → 0`, which are not part of this file.

## Main definitions

* `Cslib.ForMathlib.NNReal.agmModulus κ`: `2 * agm 1 κ / agm 1 (sqrt (1 - κ ^ 2))`.

## Main results

* `Cslib.ForMathlib.NNReal.agm_le_agm`, `Cslib.ForMathlib.NNReal.agm_lt_agm_right`: monotonicity of
  `agm`.
* `Cslib.ForMathlib.NNReal.agmModulus_landen_up`: `agmModulus (2 sqrt t / (1 + t)) = 2 agmModulus t`
  for `t ≤ 1`.
* `Cslib.ForMathlib.NNReal.agmModulus_landen_down`:
  `agmModulus ((1 - κ') / (1 + κ')) = agmModulus κ / 2` for `κ ≤ 1`.
* `Cslib.ForMathlib.NNReal.agmModulus_pos`, `Cslib.ForMathlib.NNReal.agmModulus_strictMonoOn`.

## References

* [DLMF, section 19.8][DLMF]
-/

@[expose] public section

open NNReal

namespace Cslib.ForMathlib.NNReal

variable {x y x' y' : ℝ≥0}

/-- The AGM step `(x, y) ↦ (sqrt (x y), (x + y) / 2)`, whose iterates are `agmSequences`, is
monotone in the product order. -/
private lemma agm_step_monotone :
    Monotone fun p : ℝ≥0 × ℝ≥0 => (sqrt (p.1 * p.2), (p.1 + p.2) / 2) := by
  rintro p q ⟨h1, h2⟩
  exact Prod.mk_le_mk.mpr ⟨by gcongr, by gcongr⟩

/-- The AGM is monotone in both arguments. -/
theorem agm_le_agm (hx : x ≤ x') (hy : y ≤ y') : agm x y ≤ agm x' y' :=
  ciInf_mono (OrderBot.bddBelow _) fun n =>
    (agm_step_monotone.iterate (n + 1) (Prod.mk_le_mk.mpr ⟨hx, hy⟩)).2

/-- The AGM is strictly monotone in its second argument when the first is positive. -/
theorem agm_lt_agm_right (hx : 0 < x) (hy : y < y') : agm x y < agm x y' := by
  have hp : sqrt (x * y) < sqrt (x * y') := sqrt_lt_sqrt.mpr (mul_lt_mul_of_pos_left hy hx)
  have hq : (x + y) / 2 < (x + y') / 2 := by gcongr
  rw [agm_eq_agm_gm_am, agm_eq_agm_gm_am (y := y')]
  set p := sqrt (x * y)
  set q := (x + y) / 2
  set p' := sqrt (x * y')
  set q' := (x + y') / 2
  have hp' : 0 < p' := zero_le.trans_lt hp
  have hq' : 0 < q' := zero_le.trans_lt hq
  set c := max (p / p') (q / q')
  have hc : c < 1 := max_lt ((div_lt_one hp').mpr hp) ((div_lt_one hq').mpr hq)
  calc agm p q ≤ agm (c * p') (c * q') := by
        apply agm_le_agm
        · calc p = p / p' * p' := (div_mul_cancel₀ _ hp'.ne').symm
            _ ≤ c * p' := by gcongr; exact le_max_left ..
        · calc q = q / q' * q' := (div_mul_cancel₀ _ hq'.ne').symm
            _ ≤ c * q' := by gcongr; exact le_max_right ..
    _ = c * agm p' q' := agm_mul_distrib
    _ < agm p' q' := mul_lt_of_lt_one_left (agm_pos hp' hq') hc

/-- One AGM step read backwards: `agm (x + y) (2 sqrt (x y)) = 2 agm x y`. -/
private theorem agm_add_two_mul_sqrt : agm (x + y) (2 * sqrt (x * y)) = 2 * agm x y := by
  have h : x + y = 2 * ((x + y) / 2) := (mul_div_cancel₀ _ two_ne_zero).symm
  rw [h, agm_mul_distrib, agm_comm, ← agm_eq_agm_gm_am]

/-- One AGM step from `(x + y, x - y)`: `agm (x + y) (x - y) = agm x (sqrt (x ^ 2 - y ^ 2))`. -/
private theorem agm_add_sub (h : y ≤ x) :
    agm (x + y) (x - y) = agm x (sqrt (x ^ 2 - y ^ 2)) := by
  have e1 : (x + y) * (x - y) = x ^ 2 - y ^ 2 := (sq_tsub_sq x y).symm
  have e2 : (x + y + (x - y)) / 2 = x := by
    rw [add_assoc, add_tsub_cancel_of_le h, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  rw [agm_eq_agm_gm_am, e1, e2, agm_comm]

/-- The ratio `2 agm(1, κ) / agm(1, κ')` with `κ' = sqrt (1 - κ ^ 2)`. For `0 < κ < 1` it equals
`2 K(κ) / K'(κ)` by Gauss's formula [DLMF, eq. 19.8.5][DLMF] (not formalized here), which is the
capacity of the two-slit ring with plates `[0, κ ^ 2]` and `[1, ∞]` (#10482, milestone 6). It is
`0` at `κ = 0` and, by the convention `a / 0 = 0`, for `κ ≥ 1`. -/
noncomputable def agmModulus (κ : ℝ≥0) : ℝ≥0 :=
  2 * agm 1 κ / agm 1 (sqrt (1 - κ ^ 2))

/-- **AGM ratio equation for the ascending Landen modulus.** For `t ≤ 1`, the modulus
`κ = 2 sqrt t / (1 + t)` [DLMF, eq. 19.8.16][DLMF] has `κ' = (1 - t) / (1 + t)`, and
`agmModulus κ = 2 * agmModulus t`. At the endpoint `t = 1` we have `κ = 1` and both sides are `0`
(`agmModulus 1 = 0` by the convention `a / 0 = 0`). -/
theorem agmModulus_landen_up {t : ℝ≥0} (ht : t ≤ 1) :
    agmModulus (2 * sqrt t / (1 + t)) = 2 * agmModulus t := by
  have h1t : (1 + t : ℝ≥0) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
  have hk' : sqrt (1 - (2 * sqrt t / (1 + t)) ^ 2) = (1 - t) / (1 + t) := by
    rw [← sqrt_sq ((1 - t) / (1 + t))]
    congr 1
    apply tsub_eq_of_eq_add
    apply NNReal.eq
    have h1t' : (1 + t : ℝ) ≠ 0 := by positivity
    rw [div_pow, div_pow, mul_pow, sq_sqrt]
    push_cast [NNReal.coe_sub ht]
    field_simp
    ring
  have hinv : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ h1t
  have hA : agm 1 (2 * sqrt t / (1 + t)) = (1 + t)⁻¹ * (2 * agm 1 t) := by
    rw [← agm_add_two_mul_sqrt, one_mul, ← agm_mul_distrib, hinv, div_eq_inv_mul]
  have hB : agm 1 ((1 - t) / (1 + t)) = (1 + t)⁻¹ * agm 1 (sqrt (1 - t ^ 2)) := by
    have h := agm_add_sub (x := 1) ht
    rw [one_pow] at h
    rw [← h, ← agm_mul_distrib, hinv, div_eq_inv_mul]
  rw [agmModulus, agmModulus, hk', hA, hB, mul_left_comm, mul_div_mul_left _ _ (inv_ne_zero h1t),
    mul_div_assoc, mul_div_assoc]

/-- **AGM ratio equation for the descending Landen modulus.** For `κ ≤ 1` and
`κ' = sqrt (1 - κ ^ 2)`, the modulus `κ₁ = (1 - κ') / (1 + κ')` [DLMF, eq. 19.8.11][DLMF]
satisfies `agmModulus κ₁ = agmModulus κ / 2`. At the endpoint `κ = 1` we have `κ' = 0` and
`κ₁ = 1`, and both sides are `0` (`agmModulus 1 = 0` by the convention `a / 0 = 0`). -/
theorem agmModulus_landen_down {κ : ℝ≥0} (hκ : κ ≤ 1) :
    agmModulus ((1 - sqrt (1 - κ ^ 2)) / (1 + sqrt (1 - κ ^ 2))) = agmModulus κ / 2 := by
  set k' := sqrt (1 - κ ^ 2)
  have hk'1 : k' ≤ 1 := sqrt_le_one.mpr tsub_le_self
  have hsq : (k' : ℝ) ^ 2 = 1 - (κ : ℝ) ^ 2 := by
    rw [← NNReal.coe_pow, sq_sqrt, NNReal.coe_sub (pow_le_one₀ zero_le hκ)]
    push_cast
    ring
  have h1k : (1 + (k' : ℝ)) ≠ 0 := by positivity
  set t := (1 - k') / (1 + k')
  have ht : t ≤ 1 := div_le_one_of_le₀ (tsub_le_self.trans le_self_add) zero_le
  have hst : sqrt t = κ / (1 + k') := by
    rw [← sqrt_sq (κ / (1 + k'))]
    congr 1
    apply NNReal.eq
    simp only [t, NNReal.coe_div, NNReal.coe_sub hk'1, NNReal.coe_pow, NNReal.coe_add,
      NNReal.coe_one]
    field_simp
    linear_combination -hsq
  have hup : 2 * sqrt t / (1 + t) = κ := by
    rw [hst]
    apply NNReal.eq
    simp only [t, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hk'1, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
    ring
  have := agmModulus_landen_up ht
  rw [hup] at this
  rw [this, mul_div_cancel_left₀ _ two_ne_zero]

/-- `agmModulus` is positive on `(0, 1)`. -/
theorem agmModulus_pos {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) : 0 < agmModulus κ := by
  have hk' : 0 < sqrt (1 - κ ^ 2) := sqrt_pos.mpr (tsub_pos_of_lt (pow_lt_one₀ zero_le h1
    two_ne_zero))
  exact div_pos (mul_pos two_pos (agm_pos one_pos h0)) (agm_pos one_pos hk')

/-- `agmModulus` is strictly increasing on `[0, 1)`. -/
theorem agmModulus_strictMonoOn : StrictMonoOn agmModulus (Set.Iio 1) := by
  intro a _ b hb hab
  have hb' : 0 < sqrt (1 - b ^ 2) :=
    sqrt_pos.mpr (tsub_pos_of_lt (pow_lt_one₀ zero_le (Set.mem_Iio.mp hb) two_ne_zero))
  have hB : agm 1 (sqrt (1 - b ^ 2)) ≤ agm 1 (sqrt (1 - a ^ 2)) :=
    agm_le_agm le_rfl (by gcongr)
  have hBpos : 0 < agm 1 (sqrt (1 - b ^ 2)) := agm_pos one_pos hb'
  calc agmModulus a = 2 * agm 1 a / agm 1 (sqrt (1 - a ^ 2)) := rfl
    _ < 2 * agm 1 b / agm 1 (sqrt (1 - a ^ 2)) := by
        gcongr
        · exact hBpos.trans_le hB
        · exact agm_lt_agm_right one_pos hab
    _ ≤ 2 * agm 1 b / agm 1 (sqrt (1 - b ^ 2)) := by gcongr

end Cslib.ForMathlib.NNReal
