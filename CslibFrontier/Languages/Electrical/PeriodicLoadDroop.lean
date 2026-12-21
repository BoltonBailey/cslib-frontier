/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
import CslibFrontier.Languages.Electrical.ImmittanceLadder
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The ripple of a supply node under a periodic pulse-train load

A converter's reference pin, or a regulator feeding it, draws its current in pulses, once per
conversion. The current's waveform is rarely given; its datasheet gives at most a peak current
`M` and the charge per period, or an average current. This file bounds the ripple that such a
load causes at the node that feeds it, from those two numbers alone, by the node's impedance at
the harmonics of the period.

## The current's harmonics

Let `i` be the current over one period `(a, b]`, `T = b - a`, with `0 ≤ i ≤ M`, and let
`Ī = T⁻¹ ∫ i` be its average (the charge per period over `T`). Its Fourier coefficients
`c n = T⁻¹ ∫ e^{-2πi n x / T} i x dx` (`fourierCoeffOn`) satisfy, whatever the shape of the pulse,

* `‖c n‖ ≤ Ī` for every `n` (`norm_fourierCoeffOn_le`), since `i ≥ 0`;
* `c 0 = Ī` (`fourierCoeffOn_zero_eq`);
* `∑ n ∈ s, ‖c n‖² ≤ M Ī - Ī²` for a finite set `s` of harmonics that omits `0`
  (`sum_sq_fourierCoeffOn_le`), by Parseval's identity
  (`hasSum_sq_fourierCoeffOn`) and `i² ≤ M i`. The left side is the power of the current's
  alternating part.

## The ripple

The modelling step, stated as a hypothesis and not derived here: in the periodic steady state of a
linear network, the node's voltage is periodic with harmonics `v n`, and `v n` is the network's
phasor response at the angular frequency `2 π n / T` to the current phasor `c n`. If the network
is a ladder from a held rail to the node (`CslibFrontier.Languages.Electrical.ImmittanceLadder`),
its band check gives `‖v n‖ ≤ ζ n ‖c n‖` with the rail's phasor zero, where `ζ n` bounds the
node's impedance at that harmonic (`norm_le_of_ladderBandCheck`); a rail ripple adds `γ` times
its phasor, separately. For a finite set `s` of harmonics that omits `0`:

* each harmonic: `‖v n‖ ≤ ζ n Ī` (`norm_harmonic_le_avg`);
* the power: `∑ n ∈ s, ‖v n‖² ≤ ζ² (M Ī - Ī²)` when every `ζ n ≤ ζ` (`sum_sq_harmonic_le`);
* the peak of the waveform made of these harmonics, by Cauchy–Schwarz:
  `(∑ n ∈ s, ‖v n‖)² ≤ (∑ n ∈ s, ζ n²) (M Ī - Ī²)` (`sq_sum_norm_harmonic_le`), and the
  waveform `∑ n ∈ s, e^{2πi n x / T} v n` is at most `∑ n ∈ s, ‖v n‖` at every `x`
  (`norm_harmonicSum_le`).

The bounds need only `M` and `Ī` (or `ζ` on the harmonics), not the pulse's shape. They are
for a finite set of harmonics: a lumped model with a series inductance has `ζ n → ∞`, and the
waveform of a shape-free current through it has no peak bound. The harmonics above a stated
frequency are then outside the model, as in the ladder's own band checks.

## Main results

* `Cslib.Electrical.norm_fourierCoeffOn_le`, `Cslib.Electrical.fourierCoeffOn_zero_eq`,
  `Cslib.Electrical.sum_sq_fourierCoeffOn_le`: the current's harmonics.
* `Cslib.Electrical.norm_harmonic_le_avg`, `Cslib.Electrical.sum_sq_harmonic_le`,
  `Cslib.Electrical.sq_sum_norm_harmonic_le`, `Cslib.Electrical.norm_harmonicSum_le`: the
  ripple.

The proofs do not follow a source.
-/

public section

open Complex Set MeasureTheory

namespace Cslib.Electrical

section Harmonics

variable {a b : ℝ} (hab : a < b) {i : ℝ → ℝ}

/-! ### The current's harmonics -/

/-- **A harmonic of a nonnegative current is at most its average**: for `0 ≤ i` on `(a, b]`,
`‖c n‖ ≤ (b - a)⁻¹ ∫ i`, whatever the waveform. -/
theorem norm_fourierCoeffOn_le (hi0 : ∀ x ∈ Ioc a b, 0 ≤ i x)
    (hint : IntervalIntegrable i volume a b) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖ ≤ (b - a)⁻¹ * ∫ x in a..b, i x := by
  have hT : 0 < b - a := sub_pos.2 hab
  rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, one_div, norm_inv, Real.norm_of_nonneg hT.le]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le hab.le (ae_of_all _ fun x hx => ?_) hint)
    (inv_nonneg.2 hT.le)
  rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (hi0 x hx)]

/-- **The zeroth harmonic is the average current.** -/
theorem fourierCoeffOn_zero_eq :
    AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) 0 =
      (((b - a)⁻¹ * ∫ x in a..b, i x : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, intervalIntegral.integral_ofReal, one_div,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]

/-- **The power of the alternating part of a bounded nonnegative current**: for `0 ≤ i ≤ M` on
`(a, b]` and a finite set `s` of harmonics without `0`,
`∑ n ∈ s, ‖c n‖² ≤ M Ī - Ī²` with `Ī = (b - a)⁻¹ ∫ i`. -/
theorem sum_sq_fourierCoeffOn_le {M : ℝ} (hi0 : ∀ x ∈ Ioc a b, 0 ≤ i x)
    (hiM : ∀ x ∈ Ioc a b, i x ≤ M) (hmeas : AEStronglyMeasurable i (volume.restrict (Ioc a b)))
    {s : Finset ℤ} (hs : 0 ∉ s) :
    ∑ n ∈ s, ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖ ^ 2 ≤
      M * ((b - a)⁻¹ * ∫ x in a..b, i x) - ((b - a)⁻¹ * ∫ x in a..b, i x) ^ 2 := by
  have hT : 0 < b - a := sub_pos.2 hab
  set f : ℝ → ℂ := fun x => (i x : ℂ)
  have hbd : ∀ᵐ x ∂volume.restrict (Ioc a b), ‖f x‖ ≤ M := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    simp only [f, Complex.norm_real, Real.norm_of_nonneg (hi0 x hx)]
    exact hiM x hx
  have hf : MemLp f 2 (volume.restrict (Ioc a b)) :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas) M hbd
  have hP := AddCircle.hasSum_sq_fourierCoeffOn hab hf
  have hint : IntegrableOn i (Ioc a b) volume :=
    Integrable.of_bound hmeas M ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _
      fun x hx => by rw [Real.norm_of_nonneg (hi0 x hx)]; exact hiM x hx))
  -- `∫ ‖f‖² = ∫ i² ≤ M ∫ i`
  have hsq : (∫ x in a..b, ‖f x‖ ^ 2) ≤ M * ∫ x in a..b, i x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint.const_mul M) measurableSet_Ioc fun x hx => ?_
    · simpa [f, IntegrableOn] using hf.integrable_norm_pow'
    · simp only [f, Complex.norm_real, Real.norm_of_nonneg (hi0 x hx)]
      nlinarith [hi0 x hx, hiM x hx]
  have h0 := fourierCoeffOn_zero_eq hab (i := i)
  have hsum := sum_le_hasSum (insert 0 s) (fun n _ => by positivity) hP
  rw [Finset.sum_insert hs] at hsum
  change ‖AddCircle.fourierCoeffOn hab f 0‖ ^ 2 + _ ≤ _ at hsum
  rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsum
  have : (b - a)⁻¹ * (∫ x in a..b, ‖f x‖ ^ 2) ≤ (b - a)⁻¹ * (M * ∫ x in a..b, i x) :=
    mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hT.le)
  linarith

/-! ### The ripple -/

/-- **One harmonic of the ripple**: if `‖v n‖ ≤ ζ ‖c n‖` (the node's impedance at that
harmonic is at most `ζ`, `0 ≤ ζ`) and `0 ≤ i`, then `‖v n‖ ≤ ζ Ī`. -/
theorem norm_harmonic_le_avg (hi0 : ∀ x ∈ Ioc a b, 0 ≤ i x)
    (hint : IntervalIntegrable i volume a b) {n : ℤ} {v : ℂ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hv : ‖v‖ ≤ ζ * ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖) :
    ‖v‖ ≤ ζ * ((b - a)⁻¹ * ∫ x in a..b, i x) :=
  hv.trans (mul_le_mul_of_nonneg_left (norm_fourierCoeffOn_le hab hi0 hint n) hζ)

/-- **The power of the ripple on a set of harmonics**: for `0 ≤ i ≤ M`, a finite set `s` of
harmonics without `0`, and `‖v n‖ ≤ ζ ‖c n‖` on `s`, `∑ n ∈ s, ‖v n‖² ≤ ζ² (M Ī - Ī²)`. -/
theorem sum_sq_harmonic_le {M : ℝ} (hi0 : ∀ x ∈ Ioc a b, 0 ≤ i x)
    (hiM : ∀ x ∈ Ioc a b, i x ≤ M) (hmeas : AEStronglyMeasurable i (volume.restrict (Ioc a b)))
    {s : Finset ℤ} (hs : 0 ∉ s) {v : ℤ → ℂ} {ζ : ℝ}
    (hv : ∀ n ∈ s, ‖v n‖ ≤ ζ * ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖) :
    ∑ n ∈ s, ‖v n‖ ^ 2 ≤
      ζ ^ 2 * (M * ((b - a)⁻¹ * ∫ x in a..b, i x) - ((b - a)⁻¹ * ∫ x in a..b, i x) ^ 2) := by
  calc ∑ n ∈ s, ‖v n‖ ^ 2
      ≤ ∑ n ∈ s, ζ ^ 2 * ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hv n hn) 2
    _ = ζ ^ 2 * ∑ n ∈ s, ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_fourierCoeffOn_le hab hi0 hiM hmeas hs)
        (sq_nonneg ζ)

/-- **The peak of the ripple on a set of harmonics**, by Cauchy–Schwarz: for `0 ≤ i ≤ M`, a
finite set `s` of harmonics without `0`, and `‖v n‖ ≤ ζ n ‖c n‖` on `s`,
`(∑ n ∈ s, ‖v n‖)² ≤ (∑ n ∈ s, ζ n²) (M Ī - Ī²)`. -/
theorem sq_sum_norm_harmonic_le {M : ℝ} (hi0 : ∀ x ∈ Ioc a b, 0 ≤ i x)
    (hiM : ∀ x ∈ Ioc a b, i x ≤ M) (hmeas : AEStronglyMeasurable i (volume.restrict (Ioc a b)))
    {s : Finset ℤ} (hs : 0 ∉ s) {v : ℤ → ℂ} {ζ : ℤ → ℝ}
    (hv : ∀ n ∈ s, ‖v n‖ ≤ ζ n * ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖) :
    (∑ n ∈ s, ‖v n‖) ^ 2 ≤ (∑ n ∈ s, ζ n ^ 2) *
      (M * ((b - a)⁻¹ * ∫ x in a..b, i x) - ((b - a)⁻¹ * ∫ x in a..b, i x) ^ 2) := by
  set c : ℤ → ℝ := fun n => ‖AddCircle.fourierCoeffOn hab (fun x => (i x : ℂ)) n‖
  calc (∑ n ∈ s, ‖v n‖) ^ 2 ≤ (∑ n ∈ s, ζ n * c n) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.sum_le_sum hv) 2
    _ ≤ (∑ n ∈ s, ζ n ^ 2) * ∑ n ∈ s, c n ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq s ζ c
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_fourierCoeffOn_le hab hi0 hiM hmeas hs)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **The waveform of a set of harmonics is at most the sum of their moduli**, at every point of
the circle. -/
theorem norm_harmonicSum_le {T : ℝ} (s : Finset ℤ) (v : ℤ → ℂ) (x : AddCircle T) :
    ‖∑ n ∈ s, AddCircle.fourier n x • v n‖ ≤ ∑ n ∈ s, ‖v n‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul])

end Harmonics

/-! ### Example: a choke and a capacitor under a `1 MHz` pulse train -/

section Example

open Cslib.LinearAlgebra

/-- A synthetic choke: `0.1–0.3 Ω` in series with `0.8–1.2 µH`. -/
private def demoChoke : RLBox := ⟨1 / 10, 3 / 10, 8 / 10000000, 12 / 10000000⟩

/-- A synthetic capacitor: ESR `5–20 mΩ`, ESL `0.5–1 nH`, `0.8–1.2 µF`. -/
private def demoCap : RLCBox :=
  ⟨⟨1 / 200, 1 / 50, 5 / 10000000000, 1 / 1000000000⟩, 8 / 10000000, 12 / 10000000⟩

/-- The bounds of the choke and the capacitor's admittance on a band. -/
private def demoBounds (B : FreqBand) : List (Rung ImmittanceBounds) :=
  [.series (demoChoke.impedanceBounds B), .shunt (demoCap.impedanceBounds B).invReactive]

/-- The rungs at `ω`. -/
private noncomputable def demoRungs (Rs L R Lc C ω : ℝ) : List (Rung ℂ) :=
  [.series (seriesRLImpedance Rs L (ω * I)), .shunt (seriesRLCImpedance R Lc C (ω * I))⁻¹]

/-- Thirteen pieces of width `10⁶ rad/s` from `6 · 10⁶ rad/s`. -/
private def demoPieces : List LadderPiece :=
  (List.range 13).map fun k => ⟨6000000 + 1000000 * k, 7000000 + 1000000 * k⟩

/-- The harmonics `1, 2, 3`. -/
private def demoHarmonics : Finset ℤ := {1, 2, 3}

/-- A current of at most `600 µA` drawn in any pattern repeating every `1 µs` from a rail held
through the choke and the capacitor, with every part anywhere in its box: the node's harmonics
`1, 2, 3` (angular frequencies `2 π n · 10⁶`) have `∑ ‖v n‖² ≤ (0.4 Ω)² · M² / 4`, whatever the
pulse shape. The phasor relation is stated at the positive frequencies only. For a real current
and real element values, the harmonics `-1, -2, -3` are the complex conjugates of these, so the
ripple on harmonics `1` to `3` is at most `√2 · 120 µV ≈ 170 µV` RMS. -/
private example {i : ℝ → ℝ} (hi0 : ∀ x ∈ Ioc 0 (1 / 10 ^ 6), 0 ≤ i x)
    (hiM : ∀ x ∈ Ioc 0 (1 / 10 ^ 6), i x ≤ 6 / 10000)
    (hmeas : AEStronglyMeasurable i (volume.restrict (Ioc 0 (1 / 10 ^ 6))))
    {Rs L R Lc C : ℝ} (hs : demoChoke.Mem Rs L) (hc : demoCap.Mem R Lc C) {v : ℤ → ℂ}
    (hL : ∀ n ∈ demoHarmonics, ∃ i₀,
      LadderRel (demoRungs Rs L R Lc C (2 * Real.pi * (n : ℝ) * 10 ^ 6)) 0 i₀ (v n)
        (AddCircle.fourierCoeffOn (by norm_num : (0 : ℝ) < 1 / 10 ^ 6) (fun x => (i x : ℂ)) n)) :
    ∑ n ∈ demoHarmonics, ‖v n‖ ^ 2 ≤ (2 / 5) ^ 2 * ((6 / 10000) ^ 2 / 4) := by
  have hv : ∀ n ∈ demoHarmonics, ‖v n‖ ≤ 2 / 5 * ‖AddCircle.fourierCoeffOn
      (by norm_num : (0 : ℝ) < 1 / 10 ^ 6) (fun x => (i x : ℂ)) n‖ := by
    intro n hn
    obtain ⟨i₀, hLn⟩ := hL n hn
    have hn' : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ 3 := by
      simp only [demoHarmonics, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
    have hlo : ((6000000 : ℚ) : ℝ) ≤ 2 * Real.pi * (n : ℝ) * 10 ^ 6 := by
      push_cast; nlinarith [Real.pi_gt_three]
    have hhi : 2 * Real.pi * (n : ℝ) * 10 ^ 6 ≤ ((19000000 : ℚ) : ℝ) := by
      push_cast; nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h := norm_le_of_ladderBandCheck (p := 30) (bounds := demoBounds) (γ := 1) (ζ := 2 / 5)
      (lo := 6000000) (hi := 19000000) (ps := demoPieces) (by decide +kernel)
      (rungs := fun ω => demoRungs Rs L R Lc C ω) (fun _ _ hq0 ω h0 hω => by
        have hω0 : 0 < ω :=
          (by exact_mod_cast hq0 : (0 : ℝ) < _).trans_le (abs_of_nonneg h0 ▸ hω.1)
        simp only [demoBounds, demoRungs, List.forall₂_cons, List.Forall₂.nil, and_true,
          Rung.Holds]
        exact ⟨RLBox.impedance_holds (by decide +kernel) hq0.le hs h0 hω,
          (RLCBox.impedance_holds (by decide +kernel) hc hω0 hω).invReactive⟩) hlo hhi hLn
    simpa using h
  have hT := sum_sq_harmonic_le (by norm_num : (0 : ℝ) < 1 / 10 ^ 6) hi0 hiM hmeas
    (by decide) hv
  set m := (1 / 10 ^ 6 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1 / 10 ^ 6, i x
  nlinarith [sq_nonneg (m - 6 / 10000 / 2)]

end Example

end Cslib.Electrical
