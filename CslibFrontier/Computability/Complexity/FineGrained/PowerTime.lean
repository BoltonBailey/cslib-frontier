/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Time bounds with a power in the exponent

The reduction rule charges both the reduction itself and the polynomial dependence on the
length of its output.

## Main definitions

* `Cslib.Complexity.ComputableInPowerExpTime` and `Cslib.Complexity.DecidableInPowerExpTime`:
  time exponential in a power of a parameter,
  times a polynomial in the encoded input length.

## Main results

* `Cslib.Complexity.ComputableInPowerExpTime.comp` and
  `Cslib.Complexity.ComputableInPowerExpTime.comp_polyTime`: composition with parameter blowup.
* `Cslib.Complexity.ComputableInPowerExpTime.of_polyBounded_time`: absorb a polynomial
  clock overhead into the same exponent power.
* `Cslib.Complexity.ComputableInPowerExpTime.prod`: pair two outputs at a common power.
* `Cslib.Complexity.DecidableInPowerExpTime.mono_measure`: enlarge the instance parameter.
* `Cslib.Complexity.DecidableInPowerExpTime.of_reduction`: transfer along a reduction with an
  exponential time bound and a power bound on the target parameter.
* `Cslib.Complexity.DecidableInPowerExpTime.of_polyTime_reduction`: the polynomial-time
  reduction specialization.
* `Cslib.Complexity.DecidableInPowerExpTime.of_polyTime_linear_reduction`: polynomial-time
  many-one reduction transfer with linear parameter blowup.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool}
  {A : Set α} {B : Set β} {μA : α → ℕ} {μB : β → ℕ}

/-- A function is computable in time `2 ^ (C * (μ a + 1) ^ p) * (L + 1) ^ e` up to constant
factors, for some constants `C` and `e`, where `L` is the length of the encoded input. -/
@[expose] def ComputableInPowerExpTime (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (μ : α → ℕ) (p : ℝ) : Prop :=
  ∃ C e : ℕ, ComputableInTimeO f encIn encOut
    fun a => (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((encIn a).length + 1) ^ e

/-- Decidability in time `2 ^ (C * (μ a + 1) ^ p) * (L + 1) ^ e` up to constant factors, for some
constants `C` and `e`, with `L` the length of the encoded input. -/
@[expose] def DecidableInPowerExpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) (p : ℝ) :
    Prop :=
  ∃ C e : ℕ, DecidableInTimeO A enc
    fun a => (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e

private theorem ComputableInPowerExpTime.of_computableInO {f : α → β} {t s : α → ℕ}
    (hF : ComputableInOWithOutput f encA encB t s) {p : ℝ} (C e c : ℕ)
    (ht : ∀ a, (t a : ℝ) ≤
      c * ((2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ e) + c) :
    ComputableInPowerExpTime f encA encB μA p :=
  ⟨C, e, (ComputableInTimeO.of_computableInO hF ht).mono c (fun _ => le_rfl) fun _ => by positivity⟩

/-- A machine clock that is polynomial in a rounded power-exponential budget yields the
same power in the exponent. The overhead changes the exponential coefficient and polynomial
degree. -/
theorem ComputableInPowerExpTime.of_polyBounded_time {f : α → β} {t s : α → ℕ}
    {C e : ℕ} {p : ℝ} (hF : ComputableInOWithOutput f encA encB t s)
    (ht : PolyBounded
      (fun a => ⌈(2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1 : ℝ) ^ e⌉₊) t) :
    ComputableInPowerExpTime f encA encB μA p := by
  obtain ⟨M, j, hM⟩ := ht.exists_le
  refine .of_computableInO hF (C * j) (e * j) (M * 3 ^ j) fun a =>
    le_trans ?_ (le_add_of_nonneg_right (by positivity))
  let L : ℝ := (encA a).length + 1
  let X : ℝ := 2 ^ (C * (μA a + 1 : ℝ) ^ p)
  have hY : 1 ≤ X * L ^ e := one_le_two_rpow_mul_pow (by positivity)
  calc (t a : ℝ) ≤ M * ((⌈X * L ^ e⌉₊ : ℝ) + 1) ^ j := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
          Nat.cast_le (α := ℝ).mpr (hM a)
    _ ≤ M * (3 * (X * L ^ e)) ^ j := by
        gcongr
        linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
    _ = ((M * 3 ^ j : ℕ) : ℝ) * (2 ^ (((C * j : ℕ) : ℝ) * (μA a + 1 : ℝ) ^ p) * L ^ (e * j)) := by
      rcases Nat.eq_zero_or_pos M with rfl | hM0
      · simp
      · real_log [X]

/-- At a nonnegative power, enlarging the instance parameter only relaxes the time bound. -/
theorem DecidableInPowerExpTime.mono_measure {ν : α → ℕ} {p : ℝ}
    (h : DecidableInPowerExpTime A encA μA p) (hμ : ∀ a, μA a ≤ ν a) (hp : 0 ≤ p) :
    DecidableInPowerExpTime A encA ν p :=
  let ⟨C, e, h⟩ := h
  ⟨C, e, h.mono 1 (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (y := (ν a + 1 : ℝ)) (by positivity) (by cast_linarith [hμ a]) hp)
      (Nat.cast_nonneg C)) le_rfl).trans (by simp)) (fun _ => by positivity)⟩

/-- Computing two functions on the same input and pairing their outputs preserves their
common power in the exponent. -/
theorem ComputableInPowerExpTime.prod {f : α → β} {g : α → γ} {p : ℝ}
    (hf : ComputableInPowerExpTime f encA encB μA p)
    (hg : ComputableInPowerExpTime g encA encC μA p) :
    ComputableInPowerExpTime (fun a => (f a, g a)) encA (encProd encB encC) μA p := by
  obtain ⟨C, e, hf⟩ := hf
  obtain ⟨D, d, hg⟩ := hg
  obtain ⟨t, c, hf, ht⟩ := hf.exists_computableInO
  obtain ⟨u, k, hg, hu⟩ := hg.exists_computableInO
  refine .of_computableInO (hf.prod hg) (max C D) (max e d) (c + k) fun a => ?_
  have hle {A B : ℕ} (hA : A ≤ max C D) (hB : B ≤ max e d) :
      (2 : ℝ) ^ (A * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ B ≤
        (2 : ℝ) ^ (max C D * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ max e d :=
    two_rpow_mul_pow_le_two_rpow_mul_pow
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)) hB
  cast_nlinarith [ht a, hu a, hle (le_max_left _ _) (le_max_left _ _),
    hle (le_max_right _ _) (le_max_right _ _)]

/-- Composing a map of power `q` and parameter blowup `O((μA + 1) ^ b)` with a function
of power `p ≥ 0` gives power `max q (b * p)`. The time to compute the first map also bounds
the length of the encoded argument supplied to the second. -/
theorem ComputableInPowerExpTime.comp {f : α → β} {g : β → γ} {q b p : ℝ}
    (hg : ComputableInPowerExpTime g encB encC μB p)
    (hf : ComputableInPowerExpTime f encA encB μA q) {K : ℕ}
    (hsize : ∀ a, (μB (f a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p) : ComputableInPowerExpTime (g ∘ f) encA encC μA (max q (b * p)) := by
  obtain ⟨C, d, hf⟩ := hf
  obtain ⟨t, c, hf, ht⟩ := hf.exists_computableInO
  obtain ⟨l, hl⟩ := hf.length_le_time
  obtain ⟨D, e, hg⟩ := hg
  obtain ⟨u, k, hg, hu⟩ := hg.exists_computableInO
  let R : ℝ := D * (K + 1 : ℝ) ^ p
  let S : ℕ := ⌈R⌉₊ + C * (e + 1)
  let M : ℝ := (1 + k * (2 * l + 1 : ℝ) ^ e + k) * (2 * c + 1 : ℝ) ^ (e + 1)
  refine .of_computableInO (hg.comp hf) S (d * (e + 1)) ⌈M⌉₊ fun a => ?_
  let P : ℝ := (2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ q) * ((encA a).length + 1) ^ d
  let X : ℝ := (2 : ℝ) ^ (R * (μA a + 1 : ℝ) ^ (b * p))
  let P' : ℝ := (2 * c + 1 : ℝ) * P
  have hP : 1 ≤ P := one_le_two_rpow_mul_pow (by positivity)
  have ht' : (t a : ℝ) ≤ P' := by cast_nlinarith [ht a, hP]
  have hsum := reduction_add_time_le
    (one_le_mul_of_one_le_of_one_le (by cast_linarith) hP : 1 ≤ P')
    (Real.one_le_rpow one_le_two (by positivity) : 1 ≤ X) zero_le_one
    (by cast_nlinarith [hl a, ht'] : ((encB (f a)).length : ℝ) ≤ l * (P' + 1))
    ((one_mul X).symm ▸ two_rpow_mul_rpow_le_of_le_mul_rpow (by positivity) (by positivity)
      (by positivity) (hsize a) hp) (hu (f a))
  push_cast
  refine (add_le_add ht' le_rfl).trans <| (hsum.trans_eq (show _ = M * (X * P ^ (e + 1)) by
    simp only [M, mul_pow]
    ring)).trans <| le_add_of_le_of_nonneg (mul_le_mul (Nat.le_ceil M)
      (power_reduction_envelope_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity)

/-- Precomposing with a polynomial-time map with parameter blowup `O((μA + 1) ^ b)`
multiplies the power by `b`. -/
theorem ComputableInPowerExpTime.comp_polyTime {f : α → β} {g : β → γ} {b p : ℝ}
    (hg : ComputableInPowerExpTime g encB encC μB p)
    (hf : ComputableInPolyTime f encA encB) {K : ℕ}
    (hsize : ∀ a, (μB (f a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) :
    ComputableInPowerExpTime (g ∘ f) encA encC μA (b * p) := by
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hf
  rw [← max_eq_right (mul_nonneg hb hp)]
  exact hg.comp ⟨0, e, by simpa [ComputableInExpTime] using he⟩ hsize hp

/-- If a many-one reduction takes time exponential in the `q`th power of its source parameter,
times a polynomial in input length, and has parameter blowup `O((μA + 1) ^ b)`, then a target
solver with power `p ≥ 0` gives a source solver with power `max q (b * p)`. -/
theorem DecidableInPowerExpTime.of_reduction {f : α → β} {q b p : ℝ}
    (hf : ∃ C d : ℕ, ComputableInTimeO f encA encB
      fun a => (2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ q) * ((encA a).length + 1) ^ d)
    (hmem : ∀ a, a ∈ A ↔ f a ∈ B) {K : ℕ}
    (hsize : ∀ a, (μB (f a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p) (h : DecidableInPowerExpTime B encB μB p) :
    DecidableInPowerExpTime A encA μA (max q (b * p)) :=
  let ⟨D, e, h⟩ := h
  let ⟨g, hgB, hg⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp h
  let ⟨C, d, hout⟩ := ComputableInPowerExpTime.comp ⟨D, e, hg⟩ hf hsize hp
  ⟨C, d, decidableInTimeO_iff_exists_computableInTimeO.mpr
    ⟨g ∘ f, fun a => (hmem a).trans (hgB (f a)), hout⟩⟩

/-- Along a polynomial-time many-one reduction with parameter blowup `O((μA+1)^b)`, a target
solver with power `p` gives a source solver with power `b*p`. -/
theorem DecidableInPowerExpTime.of_polyTime_reduction {f : α → β} {b p : ℝ}
    (hf : ComputableInPolyTime f encA encB) (hmem : ∀ a, a ∈ A ↔ f a ∈ B) {K : ℕ}
    (hsize : ∀ a, (μB (f a) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (h : DecidableInPowerExpTime B encB μB p) :
    DecidableInPowerExpTime A encA μA (b * p) := by
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hf
  rw [← max_eq_right (mul_nonneg hb hp)]
  exact h.of_reduction ⟨0, e, by simpa [ComputableInExpTime] using he⟩ hmem hsize hp

/-- Along a polynomial-time many-one reduction with linear parameter bound
`μB (f a) ≤ K * μA a + K`, a target solver at power `p ≥ 0` gives a source solver at the same
power `p`. -/
theorem DecidableInPowerExpTime.of_polyTime_linear_reduction {f : α → β} {p : ℝ}
    (hf : ComputableInPolyTime f encA encB) (hmem : ∀ a, a ∈ A ↔ f a ∈ B) {K : ℕ}
    (hsize : ∀ a, μB (f a) ≤ K * μA a + K) (hp : 0 ≤ p)
    (h : DecidableInPowerExpTime B encB μB p) :
    DecidableInPowerExpTime A encA μA p := by
  simpa only [one_mul] using h.of_polyTime_reduction hf hmem (K := K) (b := 1)
    (fun a => (Real.rpow_one _).symm ▸ by cast_nlinarith [hsize a]) zero_le_one hp

end Cslib.Complexity
