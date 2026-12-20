/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination

/-!
# Expansion in a regular parameter

Successively reducing a ring element modulo a parameter and dividing its remainder
by that parameter gives power-series coefficients. A section of the reduction map
makes this expansion multiplicative. Separatedness makes the resulting map injective.
-/

section

namespace Cslib.ForMathlib.PowerSeries

open _root_.PowerSeries
open scoped PowerSeries
variable {A k : Type*} [CommRing A] [CommRing k]

private structure ParameterData (A k : Type*) [CommRing A] [CommRing k] where
  π : A
  regular : IsLeftRegular π
  res : A →+* k
  lift : k →+* A
  section_apply : ∀ c, res (lift c) = c
  ker_iff : ∀ a, res a = 0 ↔ π ∣ a

namespace ParameterData

variable (d : ParameterData A k)

private theorem remainder_dvd (a : A) : d.π ∣ a - d.lift (d.res a) :=
  (d.ker_iff _).mp (by rw [map_sub, d.section_apply, sub_self])

private noncomputable def tail (a : A) : A := (d.remainder_dvd a).choose

private theorem tail_spec (a : A) : a - d.lift (d.res a) = d.π * d.tail a :=
  (d.remainder_dvd a).choose_spec

private theorem tail_add (a b : A) : d.tail (a + b) = d.tail a + d.tail b := by
  apply d.regular
  simp only [mul_add, ← d.tail_spec, map_add]
  ring

private theorem tail_lift (c : k) : d.tail (d.lift c) = 0 := by
  apply d.regular
  dsimp only
  rw [← d.tail_spec, d.section_apply, sub_self, mul_zero]

private theorem tail_smul (c : k) (a : A) : d.tail (d.lift c * a) = d.lift c * d.tail a := by
  apply d.regular
  dsimp only
  rw [mul_left_comm, ← d.tail_spec, ← d.tail_spec, map_mul, d.section_apply, map_mul]
  ring

private theorem tail_mul (a b : A) :
    d.tail (a * b) = d.lift (d.res a) * d.tail b + d.tail a * b := by
  apply d.regular
  dsimp only
  rw [← d.tail_spec, map_mul, map_mul]
  linear_combination d.lift (d.res a) * d.tail_spec b + b * d.tail_spec a

private noncomputable def digit (n : ℕ) (a : A) : k :=
  match n with
  | 0 => d.res a
  | n + 1 => digit n (d.tail a)

private theorem digit_add (n : ℕ) (a b : A) :
    d.digit n (a + b) = d.digit n a + d.digit n b := by
  induction n generalizing a b with
  | zero => exact d.res.map_add a b
  | succ n ih => simp only [digit, tail_add, ih]

private theorem digit_smul (n : ℕ) (c : k) (a : A) :
    d.digit n (d.lift c * a) = c * d.digit n a := by
  induction n generalizing a with
  | zero => simp [digit, d.section_apply]
  | succ n ih => simp only [digit, tail_smul, ih]

private noncomputable def series (a : A) : k⟦X⟧ := PowerSeries.mk fun n => d.digit n a

private theorem unroll (a : A) : d.series a = C (d.res a) + X * d.series (d.tail a) := by
  ext n
  cases n with
  | zero => simp [series, digit, coeff_zero_eq_constantCoeff]
  | succ n => simp [series, digit, coeff_succ_X_mul]

private theorem coeff_product (n : ℕ) (a b : A) :
    d.digit n (a * b) = coeff n (d.series a * d.series b) := by
  induction n generalizing a b with
  | zero => simp [series, digit, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    calc
      d.digit (n + 1) (a * b) = d.res a * d.digit n (d.tail b) +
          coeff n (d.series (d.tail a) * d.series b) := by
        rw [digit, tail_mul, digit_add, digit_smul, ih]
      _ = coeff (n + 1) ((C (d.res a) + X * d.series (d.tail a)) * d.series b) := by
        rw [add_mul, map_add, coeff_C_mul, mul_assoc, coeff_succ_X_mul]
        simp [series, digit]
      _ = _ := by rw [← d.unroll]

private theorem digit_zero (n : ℕ) : d.digit n 0 = 0 := by
  simpa using d.digit_add n 0 0

private theorem series_lift (c : k) : d.series (d.lift c) = C c := by
  ext n
  cases n with
  | zero => simp [series, digit, d.section_apply]
  | succ n => simp [series, digit, tail_lift, digit_zero]

private noncomputable def toSeries : A →+* k⟦X⟧ where
  toFun := d.series
  map_one' := by simpa using d.series_lift 1
  map_zero' := by simpa using d.series_lift 0
  map_add' a b := by ext n; simp [series, digit_add]
  map_mul' a b := by ext n; exact (coeff_mk ..).trans (d.coeff_product n a b)

private theorem series_parameter : d.series d.π = X := by
  have hr := (d.ker_iff d.π).mpr dvd_rfl
  have ht : d.tail d.π = 1 := d.regular (by
    dsimp only; rw [← d.tail_spec, hr, map_zero, sub_zero, mul_one])
  rw [d.unroll, hr, ht, map_zero, zero_add, show d.series 1 = 1 from d.toSeries.map_one, mul_one]

private theorem dvd_pow_of_series_zero (a : A) (ha : d.series a = 0) (n : ℕ) : d.π ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hr : d.res a = 0 := by simpa [series, digit] using congrArg (coeff 0) ha
    have ht : d.series (d.tail a) = 0 := by
      ext j
      simpa only [series, coeff_mk, digit, map_zero] using congrArg (coeff (j + 1)) ha
    obtain ⟨b, hb⟩ := ih _ ht
    refine ⟨b, ?_⟩
    have he := d.tail_spec a
    rw [hr, map_zero, sub_zero, hb, ← mul_assoc, ← pow_succ'] at he
    exact he

end ParameterData

/-- A split reduction with regular principal kernel gives a parameter expansion.
If the parameter-adic topology is separated, the expansion embeds the ring. -/
public theorem exists_parameterExpansion (π : A) (hπ : IsLeftRegular π) (res : A →+* k)
    (lift : k →+* A) (hs : ∀ c, res (lift c) = c) (hk : ∀ a, res a = 0 ↔ π ∣ a)
    (hsep : ∀ a : A, (∀ n : ℕ, π ^ n ∣ a) → a = 0) :
    ∃ f : A →+* k⟦X⟧, Function.Injective f ∧ f π = X ∧
      (∀ a, constantCoeff (f a) = res a) ∧ ∀ c, f (lift c) = C c := by
  let d : ParameterData A k := ⟨π, hπ, res, lift, hs, hk⟩
  refine ⟨d.toSeries, (RingHom.injective_iff_ker_eq_bot _).mpr ?_, d.series_parameter, ?_,
    d.series_lift⟩
  · apply le_antisymm _ bot_le
    intro a ha
    exact hsep a (d.dvd_pow_of_series_zero a ha)
  · intro a
    change constantCoeff (PowerSeries.mk (fun n => d.digit n a)) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    rfl

end Cslib.ForMathlib.PowerSeries

end
