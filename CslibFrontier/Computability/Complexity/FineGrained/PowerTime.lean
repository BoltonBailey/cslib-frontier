/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- A machine clock that is polynomial in a rounded power-exponential budget yields the
same power in the exponent. The overhead changes the exponential coefficient and polynomial
degree. -/
theorem ComputableInPowerExpTime.of_polyBounded_time {f : α → β} {t s : α → ℕ}
    {C e : ℕ} {p : ℝ} (hF : ComputableInO f encA encB t s)
    (ht : PolyBounded
      (fun a => ⌈(2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1 : ℝ) ^ e⌉₊) t) :
    ComputableInPowerExpTime f encA encB μA p := by
  obtain ⟨M, j, hM⟩ := ht.exists_le
  refine ⟨C * j, e * j,
    (ComputableInTimeO.of_computableInO hF (T := fun a =>
      ((M * 3 ^ j : ℕ) : ℝ) *
        ((2 : ℝ) ^ (((C * j : ℕ) : ℝ) * (μA a + 1 : ℝ) ^ p) *
          ((encA a).length + 1 : ℝ) ^ (e * j))) ?_).mono
      (M * 3 ^ j) (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun _ => by positivity)⟩
  intro a
  let L : ℝ := (encA a).length + 1
  let X : ℝ := 2 ^ (C * (μA a + 1 : ℝ) ^ p)
  let Y := X * L ^ e
  have hY : 1 ≤ Y :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hcap : (⌈Y⌉₊ : ℝ) + 1 ≤ 3 * Y := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ Y from zero_le_one.trans hY)).le
    linarith
  have hclock : (t a : ℝ) ≤ M * ((⌈Y⌉₊ : ℝ) + 1) ^ j := by
    have hnat : t a ≤ M * (⌈Y⌉₊ + 1) ^ j := hM a
    exact_mod_cast hnat
  refine hclock.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hcap j) (Nat.cast_nonneg M)).trans_eq ?_)
  change (M : ℝ) * (3 * (X * L ^ e)) ^ j =
    ((M * 3 ^ j : ℕ) : ℝ) *
      (2 ^ (((C * j : ℕ) : ℝ) * (μA a + 1 : ℝ) ^ p) * L ^ (e * j))
  rw [mul_pow, mul_pow, ← pow_mul]
  have hX : X ^ j = (2 : ℝ) ^ (((C * j : ℕ) : ℝ) * (μA a + 1 : ℝ) ^ p) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_mul]
    congr 1
    ring
  rw [hX]
  push_cast
  ring

/-- At a nonnegative power, enlarging the instance parameter only relaxes the time bound. -/
theorem DecidableInPowerExpTime.mono_measure {ν : α → ℕ} {p : ℝ}
    (h : DecidableInPowerExpTime A encA μA p) (hμ : ∀ a, μA a ≤ ν a) (hp : 0 ≤ p) :
    DecidableInPowerExpTime A encA ν p := by
  obtain ⟨C, e, h⟩ := h
  refine ⟨C, e, h.mono 1 (fun a => ?_) (fun _ => by positivity)⟩
  have hbase : (μA a + 1 : ℝ) ≤ (ν a + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right (hμ a) 1
  have hparam := Real.rpow_le_rpow (by positivity : 0 ≤ (μA a + 1 : ℝ)) hbase hp
  exact (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_left hparam (Nat.cast_nonneg C)) le_rfl).trans (by simp)

/-- Computing two functions on the same input and pairing their outputs preserves their
common power in the exponent. -/
theorem ComputableInPowerExpTime.prod {f : α → β} {g : α → γ} {p : ℝ}
    (hf : ComputableInPowerExpTime f encA encB μA p)
    (hg : ComputableInPowerExpTime g encA encC μA p) :
    ComputableInPowerExpTime (fun a => (f a, g a)) encA (encPair encB encC) μA p := by
  obtain ⟨C, e, hf⟩ := hf
  obtain ⟨D, d, hg⟩ := hg
  obtain ⟨t, c, hf, ht⟩ := hf.exists_computableInO
  obtain ⟨u, k, hg, hu⟩ := hg.exists_computableInO
  let R (a : α) : ℝ := (2 : ℝ) ^ (max C D * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ max e d
  have hbound (a : α) : ((t a + u a : ℕ) : ℝ) ≤ (c + k : ℕ) * R a + (c + k : ℕ) := by
    have hf' : (2 : ℝ) ^ (C * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ e ≤ R a :=
      two_rpow_mul_pow_le_two_rpow_mul_pow (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left C D) (by positivity)) (le_max_left e d)
    have hg' : (2 : ℝ) ^ (D * (μA a + 1 : ℝ) ^ p) * ((encA a).length + 1) ^ d ≤ R a :=
      two_rpow_mul_pow_le_two_rpow_mul_pow (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right C D) (by positivity)) (le_max_right e d)
    push_cast
    linarith [ht a, hu a, mul_le_mul_of_nonneg_left hf' c.cast_nonneg,
      mul_le_mul_of_nonneg_left hg' k.cast_nonneg]
  exact ⟨max C D, max e d, (ComputableInTimeO.of_computableInO (hf.prod hg) hbound).mono
    (c + k) (fun _ => le_rfl) (fun _ => by positivity)⟩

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
  refine ⟨S, d * (e + 1),
    (ComputableInTimeO.of_computableInO (hg.comp hf) (T := fun a =>
        M * ((2 : ℝ) ^ (S * (μA a + 1 : ℝ) ^ max q (b * p)) *
          ((encA a).length + 1) ^ (d * (e + 1)))) fun a => ?_).mono
      ⌈M⌉₊ (fun a => ?_) (fun _ => by positivity)⟩
  · let x : ℝ := μA a + 1
    let y : ℝ := (encA a).length + 1
    let P : ℝ := (2 : ℝ) ^ (C * x ^ q) * y ^ d
    let X : ℝ := (2 : ℝ) ^ (R * x ^ (b * p))
    let P' : ℝ := (2 * c + 1 : ℝ) * P
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hP : 1 ≤ P :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have hP' : 1 ≤ P' := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hP
    have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
    have ht' : (t a : ℝ) ≤ P' :=
      (le_two_mul_mul_of_le_mul_add (ht a) le_rfl hP).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hlen : ((encB (f a)).length : ℝ) ≤ l * (P' + 1) :=
      (by exact_mod_cast hl a : ((encB (f a)).length : ℝ) ≤ l * (t a + 1)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hy : (2 : ℝ) ^ (D * (μB (f a) + 1 : ℝ) ^ p) ≤ 1 * X := by
      rw [one_mul]
      exact two_rpow_mul_rpow_le_of_le_mul_rpow (by positivity) (by positivity)
        (by positivity) (hsize a) hp
    have hsum := reduction_add_time_le hP' hX (C := 1) (by norm_num) hlen hy (hu (f a))
    have hrate : X * P ^ (e + 1) ≤ (2 : ℝ) ^ (S * x ^ max q (b * p)) *
        y ^ (d * (e + 1)) :=
      power_reduction_envelope_le hx (by positivity) (by positivity)
    have hsum' : (t a : ℝ) + u (f a) ≤ M * (X * P ^ (e + 1)) := by
      refine (add_le_add ht' le_rfl).trans (hsum.trans_eq ?_)
      simp only [P', M, mul_pow]; ring
    push_cast
    exact hsum'.trans (mul_le_mul_of_nonneg_left hrate (by positivity))
  · exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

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
    DecidableInPowerExpTime A encA μA (max q (b * p)) := by
  obtain ⟨D, e, h⟩ := h
  obtain ⟨g, hgB, hg⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp h
  obtain ⟨C, d, hout⟩ := ComputableInPowerExpTime.comp ⟨D, e, hg⟩ hf hsize hp
  exact ⟨C, d, decidableInTimeO_iff_exists_computableInTimeO.mpr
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

end Cslib.Complexity
