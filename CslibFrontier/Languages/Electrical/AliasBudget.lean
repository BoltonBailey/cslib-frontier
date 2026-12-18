/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ParamGainCertificate
public import CslibFrontier.Foundations.Algebra.Order.Round

/-!
# Aliasing budget: the attenuation a certified filter gives on the bands that fold onto a target

Sampled at the rate `fs`, a zero-phase cosine at the frequency `f` cannot be told from the
zero-phase cosine at its **alias** `Cslib.distMul f fs`, the distance from `f` to the nearest
multiple of `fs`, which lies in `[0, fs / 2]`: the samples `cos (2 π f n / fs)` and
`cos (2 π (distMul f fs) n / fs)` agree at every integer `n`
(`Cslib.Electrical.cos_sample_distMul`). For other phases the folded tone can change phase
(a sine at `f = 3/4`, `fs = 1` has sample `-1` at `n = 1`, the sine at `1/4` has `1`), but its
frequency is still `distMul f fs`. An anti-alias filter `H` before the
sampler must therefore attenuate every frequency that folds onto the band of interest. This module
states those frequencies as bands and checks the filter's gain on them with
`Cslib.LinearAlgebra.ParamTF.gainLeBox`.

## Conventions

Frequencies are in hertz and bands (`Cslib.LinearAlgebra.FreqBand`) constrain `|f|`, as in
`CslibFrontier.Languages.Electrical.NoiseBudget`; the gain checks run on the band widened to
angular frequency, `FreqBand.ofHertz`. The target is a band `[lo, hi]` with `2 hi ≤ fs`, for
instance an IF bin `IF ± IFBW / 2`.

## The images of a target

A frequency `f` with `hi < |f|` folds onto `[lo, hi]` exactly when `|f| = k fs ± a` for an
integer `k ≥ 1` and `a ∈ [lo, hi]`, that is when `|f|` lies in the **lower image**
`[k fs - hi, k fs - lo]` (`Cslib.Electrical.lowerImage`) or the **upper image**
`[k fs + lo, k fs + hi]` (`Cslib.Electrical.upperImage`) of order `k`. Below `(K + 1/2) fs`
only the orders `k ≤ K` occur (`Cslib.Electrical.mem_image_of_distMul`). Beyond that frequency
the input must be band-limited by something else; that is the client's hypothesis.

## The certificate

A `Cslib.Electrical.AliasCert` carries the rate, the target, a lower gain bound on the target and,
for each order `k = 1, …, K`, an upper gain bound on each of the two images
(`Cslib.Electrical.ImagePair`), with the subdivisions of the box checks (untrusted).
`Cslib.Electrical.AliasCert.check` runs the checks over a parameter interval `[k₁, k₂]`.
When it accepts:

* every frequency `f` folding onto the target from outside it, below `(K + 1/2) fs`, has
  `‖H_κ (2 π i f)‖² ≤ worst` for every `κ ∈ [k₁, k₂]`, where `H_κ` is the filter at the
  parameter `κ` and `worst` is the largest image bound
  (`Cslib.Electrical.AliasCert.sq_norm_le_worst`);
* for such `f` and any frequency `f₀` of the target,
  `pass · ‖H_κ (2 π i f)‖² ≤ worst · ‖H_κ (2 π i f₀)‖²`
  (`Cslib.Electrical.AliasCert.rejection`). This cross-multiplied inequality reads as an alias
  rejection `pass / worst` in power only when `0 < pass` and `0 < worst`, which the check does
  not establish (`worst []` is `0`); the checked example below has positive bounds.

A tone of amplitude `A` at an image frequency therefore reaches the sampled target band with
amplitude at most `A √worst`; summing such bounds over tones is the client's.

## Scope

This is the deterministic, tone-by-tone part of an aliasing budget. Brown's bound for the aliasing
error of a band-limited random process and folded noise integrals (the noise above `fs / 2`
through `CslibFrontier.Languages.Electrical.IntegratedNoise`) are not covered.

## Main definitions

* `Cslib.Electrical.lowerImage`, `Cslib.Electrical.upperImage`: the images of order `k`.
* `Cslib.Electrical.AliasCert`, `Cslib.Electrical.AliasCert.check`, `Cslib.Electrical.worst`.

## Main results

* `Cslib.Electrical.cos_sample_distMul`: a sampled zero-phase cosine equals the zero-phase cosine
  at its alias at every sample.
* `Cslib.Electrical.mem_image_of_distMul`: a frequency that folds onto the target lies in an image.
* `Cslib.Electrical.AliasCert.sq_norm_le_worst`, `Cslib.Electrical.AliasCert.rejection`.
-/

public section

open Complex Set Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

/-! ### Folding -/

/-- **A sampled cosine equals its alias.** At the rate `fs ≠ 0`, the samples of `cos (2 π f t)` at
`t = n / fs` are those of `cos (2 π (distMul f fs) t)`. -/
theorem cos_sample_distMul {fs : ℝ} (hfs : fs ≠ 0) (f : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * distMul f fs * n / fs) = Real.cos (2 * Real.pi * f * n / fs) := by
  set k := round (f / fs)
  have key : 2 * Real.pi * f * n / fs =
      2 * Real.pi * (f - fs * k) * n / fs + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [key, Real.cos_add_int_mul_two_pi, distMul]
  rcases abs_cases (f - fs * k) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, ← Real.cos_neg]
    congr 1
    ring

/-- The **lower image of order `k`** of the target `[lo, hi]` at the rate `fs`:
`[k fs - hi, k fs - lo]`, in hertz. -/
@[expose] def lowerImage (fs lo hi : ℚ) (k : ℕ) : FreqBand := ⟨k * fs - hi, some (k * fs - lo)⟩

/-- The **upper image of order `k`** of the target `[lo, hi]` at the rate `fs`:
`[k fs + lo, k fs + hi]`, in hertz. -/
@[expose] def upperImage (fs lo hi : ℚ) (k : ℕ) : FreqBand := ⟨k * fs + lo, some (k * fs + hi)⟩

/-- **A frequency that folds onto the target lies in an image.** If the alias of `f` at the rate
`fs` is in `[lo, hi]`, `f` is not itself in the target (`hi < |f|`), `2 hi ≤ fs` and
`|f| < (K + 1/2) fs`, then `f` lies in the lower or the upper image of some order `1 ≤ k ≤ K`. -/
theorem mem_image_of_distMul {fs lo hi : ℚ} (hfs : 0 < fs) (hhi : 2 * hi ≤ fs) (K : ℕ) {f : ℝ}
    (hlo : (lo : ℝ) ≤ distMul f (fs : ℝ)) (hle : distMul f (fs : ℝ) ≤ hi) (hout : (hi : ℝ) < |f|)
    (hK : 2 * |f| < (2 * K + 1) * fs) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ ((lowerImage fs lo hi k).Mem f ∨ (upperImage fs lo hi k).Mem f) := by
  have habs : distMul |f| (fs : ℝ) = distMul f fs := by
    rcases abs_cases f with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, distMul_neg]
  rw [← habs, distMul] at hlo hle
  have hfs' : (0 : ℝ) < fs := by exact_mod_cast hfs
  have hhi' : 2 * (hi : ℝ) ≤ fs := by exact_mod_cast hhi
  set m := round (|f| / (fs : ℝ))
  set d := |f| - fs * m with hd
  have hdle := le_abs_self d
  have hnd := neg_abs_le d
  have hm1 : (0 : ℝ) < m := by
    by_contra hm
    nlinarith
  have hm2 : (m : ℝ) ≤ K := by
    by_contra hm
    have hmK : (K : ℝ) + 1 ≤ m := by
      have : (K : ℤ) < m := by exact_mod_cast lt_of_not_ge hm
      exact_mod_cast this
    nlinarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.cast_pos.1 hm1).le
  have hkR : (m : ℝ) = k := by rw [hk]; push_cast; rfl
  refine ⟨k, by exact_mod_cast (show (1 : ℝ) ≤ k by
    rw [← hkR]; exact_mod_cast (Int.cast_pos.1 hm1)), by exact_mod_cast (hkR ▸ hm2), ?_⟩
  rw [hkR] at hd
  rcases abs_cases d with ⟨h, h0⟩ | ⟨h, h0⟩
  · right
    refine ⟨?_, fun b hb => ?_⟩
    · simp only [upperImage]; push_cast; linarith
    · simp only [upperImage, Option.mem_def, Option.some.injEq] at hb
      subst hb; push_cast; linarith
  · left
    refine ⟨?_, fun b hb => ?_⟩
    · simp only [lowerImage]; push_cast; linarith
    · simp only [lowerImage, Option.mem_def, Option.some.injEq] at hb
      subst hb; push_cast; linarith

/-! ### The certificate -/

/-- A **gain bound on one band**: the claimed bound `γ²` on `‖H (2 π i f)‖²` and the subdivisions
of the box check (untrusted). -/
structure ImageBound where
  /-- The bound `γ²` on the squared gain. -/
  gainSq : ℚ
  /-- The subdivision on which the denominator is checked positive. -/
  tD : BoxTree
  /-- The subdivision on which the bound is checked. -/
  tP : BoxTree

/-- The bounds on the lower and the upper image of one order. -/
structure ImagePair where
  /-- The bound on the lower image. -/
  lower : ImageBound
  /-- The bound on the upper image. -/
  upper : ImageBound

/-- An **aliasing certificate**: the sampling rate, the target band `[lo, hi]`, a lower gain bound
on the target, and the bounds on the images of orders `1, 2, …, K` in order. -/
structure AliasCert where
  /-- The sampling rate, in hertz. -/
  fs : ℚ
  /-- The lower edge of the target. -/
  lo : ℚ
  /-- The upper edge of the target. -/
  hi : ℚ
  /-- A lower bound on the squared gain over the target, checked by `gainGeBox`. -/
  pass : ImageBound
  /-- The bounds on the images of orders `1, …, K`. -/
  images : List ImagePair

/-- Whether `gainLeBox` accepts the bounds of `ps` on the images of orders `k, k + 1, …`. -/
@[expose] def imagesOk (tf : ParamTF) (k₁ k₂ fs lo hi : ℚ) : ℕ → List ImagePair → Bool
  | _, [] => true
  | k, p :: ps =>
    tf.gainLeBox (lowerImage fs lo hi k).ofHertz k₁ k₂ p.lower.gainSq p.lower.tD p.lower.tP &&
      tf.gainLeBox (upperImage fs lo hi k).ofHertz k₁ k₂ p.upper.gainSq p.upper.tD p.upper.tP &&
      imagesOk tf k₁ k₂ fs lo hi (k + 1) ps

/-- The **worst image bound**: the largest of the bounds, or `0` for no image. -/
@[expose] def worst : List ImagePair → ℚ
  | [] => 0
  | p :: ps => max (max p.lower.gainSq p.upper.gainSq) (worst ps)

/-- **The aliasing check** for the transfer function `tf` over the parameter interval
`[k₁, k₂]`: `0 < fs`, `2 hi ≤ fs`, the lower bound on the target, and the upper bounds on the
images of orders `1, …, K`. -/
@[expose] def AliasCert.check (C : AliasCert) (tf : ParamTF) (k₁ k₂ : ℚ) : Bool :=
  decide (0 < C.fs) && decide (2 * C.hi ≤ C.fs) &&
    tf.gainGeBox (⟨C.lo, some C.hi⟩ : FreqBand).ofHertz k₁ k₂ C.pass.gainSq C.pass.tD C.pass.tP &&
    imagesOk tf k₁ k₂ C.fs C.lo C.hi 1 C.images

private theorem imagesOk_spec {tf : ParamTF} {k₁ k₂ fs lo hi : ℚ} {j : ℕ} {ps : List ImagePair}
    (h : imagesOk tf k₁ k₂ fs lo hi j ps = true) {k : ℕ} (hj : j ≤ k) (hk : k < j + ps.length) :
    ∃ p ∈ ps,
      tf.gainLeBox (lowerImage fs lo hi k).ofHertz k₁ k₂ p.lower.gainSq p.lower.tD p.lower.tP ∧
      tf.gainLeBox (upperImage fs lo hi k).ofHertz k₁ k₂ p.upper.gainSq p.upper.tD p.upper.tP := by
  induction ps generalizing j with
  | nil => simp at hk; omega
  | cons p ps ih =>
    simp only [imagesOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact ⟨p, List.mem_cons_self, h1, h2⟩
    · obtain ⟨q, hq, hq1, hq2⟩ := ih h3 hlt (by simp at hk; omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

private theorem le_worst {ps : List ImagePair} {p : ImagePair} (hp : p ∈ ps) :
    p.lower.gainSq ≤ worst ps ∧ p.upper.gainSq ≤ worst ps := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [worst]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := ih hp
      exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩

private theorem worst_nonneg (ps : List ImagePair) : 0 ≤ worst ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact ih.trans (le_max_right _ _)

/-- **Soundness of the aliasing check.** Every frequency `f` that folds onto the target from
outside it, with `|f| < (K + 1/2) fs` for the number `K` of image orders, has
`‖H_κ (2 π i f)‖² ≤ worst` for every `κ ∈ [k₁, k₂]`. -/
theorem AliasCert.sq_norm_le_worst {C : AliasCert} {tf : ParamTF} {k₁ k₂ : ℚ}
    (h : C.check tf k₁ k₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {f : ℝ}
    (hlo : (C.lo : ℝ) ≤ distMul f (C.fs : ℝ)) (hle : distMul f (C.fs : ℝ) ≤ C.hi)
    (hout : (C.hi : ℝ) < |f|) (hK : 2 * |f| < (2 * C.images.length + 1) * C.fs) :
    ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 ≤ worst C.images := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfs, hhi⟩, -⟩, him⟩ := h
  obtain ⟨k, hk1, hkK, hmem⟩ := mem_image_of_distMul hfs hhi _ hlo hle hout hK
  obtain ⟨p, hp, hl, hu⟩ := imagesOk_spec him hk1 (by omega)
  have hw := le_worst hp
  rcases hmem with hm | hm
  · exact (ParamTF.sq_norm_le_of_gainLeBox hl hκ (FreqBand.mem_ofHertz hm)).trans
      (by exact_mod_cast hw.1)
  · exact (ParamTF.sq_norm_le_of_gainLeBox hu hκ (FreqBand.mem_ofHertz hm)).trans
      (by exact_mod_cast hw.2)

/-- **Alias rejection.** Under the hypotheses of `AliasCert.sq_norm_le_worst`, for every
frequency `f₀` of the target, `pass · ‖H_κ (2 π i f)‖² ≤ worst · ‖H_κ (2 π i f₀)‖²`. -/
theorem AliasCert.rejection {C : AliasCert} {tf : ParamTF} {k₁ k₂ : ℚ}
    (h : C.check tf k₁ k₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {f f₀ : ℝ}
    (hlo : (C.lo : ℝ) ≤ distMul f (C.fs : ℝ)) (hle : distMul f (C.fs : ℝ) ≤ C.hi)
    (hout : (C.hi : ℝ) < |f|) (hK : 2 * |f| < (2 * C.images.length + 1) * C.fs)
    (hf₀ : (C.lo : ℝ) ≤ |f₀| ∧ |f₀| ≤ C.hi) :
    C.pass.gainSq * ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 ≤
      worst C.images * ‖tf.eval κ (((2 * Real.pi * f₀ : ℝ) : ℂ) * I)‖ ^ 2 := by
  have himg := C.sq_norm_le_worst h hκ hlo hle hout hK
  simp only [check, Bool.and_eq_true] at h
  have hpass := ParamTF.le_sq_norm_of_gainGeBox h.1.2 hκ
    (FreqBand.mem_ofHertz (B := ⟨C.lo, some C.hi⟩) ⟨hf₀.1, fun b hb => by
      simp only [Option.mem_def, Option.some.injEq] at hb; exact hb ▸ hf₀.2⟩)
  have hw : (0 : ℝ) ≤ worst C.images := by exact_mod_cast worst_nonneg _
  calc (C.pass.gainSq : ℝ) * ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2
      ≤ ‖tf.eval κ (((2 * Real.pi * f₀ : ℝ) : ℂ) * I)‖ ^ 2 *
          ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpass (sq_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right himg (sq_nonneg _)

/-! ### Examples -/

/-- The alias of `1.05` at the rate `0.8` is `0.25`: the second image of a `0.25` target. -/
private example : distMul (105 / 100 : ℚ) (8 / 10) = 1 / 4 := by decide +kernel

/-- A first-order low-pass `1 / (1 + s / 20)` (pole at `20` rad per unit time, about `3.2` Hz),
sampled at `10` Hz, with the target `[2, 3]` Hz: the images `[7, 8]`, `[12, 13]`, `[17, 18]`,
`[22, 23]` have squared gain at most `1/5`, `1/15`, `1/29`, `1/48`, and the target at least
`1/2`. The transfer function has no parameter; the checks run over the dummy interval `[0, 1]`. -/
private def lowPass : ParamTF := ⟨[[1]], [[1, 1 / 20]]⟩

private def bound (g : ℚ) : ImageBound := ⟨g, .leaf, .leaf⟩

private def lowPassCert (g : ℚ) : AliasCert :=
  ⟨10, 2, 3, bound (1 / 2), [⟨bound g, bound (1 / 15)⟩, ⟨bound (1 / 29), bound (1 / 48)⟩]⟩

private example : (lowPassCert (1 / 5)).check lowPass 0 1 = true := by decide +kernel

/-- The first image has squared gain about `0.171`, so the bound `1/6` is rejected. -/
private example : (lowPassCert (1 / 6)).check lowPass 0 1 = false := by decide +kernel

/-- Every frequency below `25` Hz that folds onto `[2, 3]` from outside it is at least `5/2`
times (about `4` dB) weaker in power, relative to the target, than any target frequency. -/
private example {f f₀ : ℝ} (hlo : 2 ≤ distMul f 10) (hle : distMul f 10 ≤ 3) (hout : 3 < |f|)
    (hK : |f| < 25) (hf₀ : 2 ≤ |f₀| ∧ |f₀| ≤ 3) :
    (1 / 2 : ℝ) * ‖lowPass.eval 0 (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 ≤
      1 / 5 * ‖lowPass.eval 0 (((2 * Real.pi * f₀ : ℝ) : ℂ) * I)‖ ^ 2 := by
  have hc : (lowPassCert (1 / 5)).check lowPass 0 1 = true := by decide +kernel
  have h := AliasCert.rejection hc (κ := 0) (by simp) (f := f) (f₀ := f₀)
    (by norm_num [lowPassCert]; exact hlo)
    (by norm_num [lowPassCert]; exact hle) (by norm_num [lowPassCert]; exact hout)
    (by norm_num [lowPassCert]; linarith) (by norm_num [lowPassCert]; exact hf₀)
  norm_num [lowPassCert, bound, worst] at h ⊢
  exact h

end Cslib.Electrical
