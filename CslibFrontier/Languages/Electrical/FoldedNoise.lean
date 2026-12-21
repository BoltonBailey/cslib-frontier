/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.IntegratedNoise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Noise at a sampler: the whole band, its tail, and the noise that folds onto a band

A sampler at the rate `fs` folds the noise of every frequency onto `[0, fs / 2]`, so the noise
in a band of the sampled signal comes from the whole spectrum, not only from the band. This
module bounds the one-sided integral of an output noise density over `(0, ∞)` by exact rationals
(the bands of `CslibFrontier.Languages.Electrical.IntegratedNoise` up to a frequency `F`, and a
certified tail beyond `F`), and proves that the noise folded onto any band below `fs / 2` is at
most that integral. The conventions are those of `NoiseBudget`: one-sided densities, frequencies
in hertz, and the port density `portPSD H S = Σ_k S_k (f) ‖H_k (2 π i f)‖²` of independent
sources (that it is the density of the output noise is a modelling hypothesis of the clients).

## The tail beyond `F`

A constant gain bound on `[F, ∞)` does not make a flat density integrable. Instead the tail
check bounds `‖(i ω)^r H (i ω)‖² ≤ G` for `ω ≥ 2 π F` with `ParamTF.gainLeBox` on the transfer
function `s^r H (s)` (`Cslib.LinearAlgebra.ParamTF.mulSPow`; its numerator is that of `H`
shifted by `r` powers of `s`, its denominator that of `H`). For `r ≥ 1` this gives
`‖H (2 π i f)‖² ≤ G / (2 π f)^{2 r} ≤ G / (c f)^{2 r}` with `c = 2 · 3.141592 < 2 π`
(`Cslib.Electrical.twoPiLo`), so a source with the envelope `Σ_j c_j f^{-j}` contributes at
most `G / c^{2 r} Σ_j c_j ∫_F^∞ f^{-(2 r + j)} df`, and `∫_F^∞ f^{-n} df = 1 / ((n - 1) F^{n-1})`
for `n ≥ 2` (`Cslib.Electrical.tailPow`, `Cslib.Electrical.tailEnvInt`), a rational. A strictly
proper `H` admits `r = 1` with a finite `G`; the check fails for a direct feedthrough, whose
noise integral diverges.

`Cslib.Electrical.TailIntegral` carries `F` and, per source, the piece of its envelope that
covers `[F, ∞)`, `r` and `G` with the subdivisions of the box check.
`Cslib.Electrical.integral_Ioi_portPSD_le` proves that the port density is integrable on
`(F, ∞)` with `∫_F^∞ portPSD H S ≤ TailIntegral.bound`.

## The whole band

`Cslib.Electrical.FullBandCert` adds a low band `[0, a]`, bounded pointwise by a requirement row
of `NoiseBudget` (the envelopes there must be constant, as `envOk` requires at `0`), the bands
of `IntegratedNoise` from `a` to `F`, and the tail. `Cslib.Electrical.integral_Ioi_zero_portPSD_le`
proves `∫_0^∞ portPSD H S ≤ a · limit + Σ bands + tail`. A `1 / f` envelope is integrable at
neither end, so a client with flicker noise starts its bands at a positive frequency and has no
full-band statement from this module.

## Folding

A frequency `f ≥ 0` sampled at `fs` lands on `a ∈ [0, fs / 2]` exactly when `f = k fs + a` or
`f = (k + 1) fs - a` for some `k ∈ ℕ` (`CslibFrontier.Languages.Electrical.AliasBudget`). The
one-sided density of the sampled noise at `a` is then `Σ_k S (k fs + a) + S ((k + 1) fs - a)`,
the periodization of `S` (stated from memory for wide-sense stationary noise, not proved here),
and its power in a band `[lo, hi]` with `0 ≤ lo` and `hi ≤ fs / 2` is
`Σ_k ∫_lo^hi S (k fs + a) + S ((k + 1) fs - a) da`. The images `[k fs + lo, k fs + hi]` and
`[(k + 1) fs - hi, (k + 1) fs - lo]` of the band lie in the two halves of `[k fs, (k + 1) fs]`,
so they overlap at most at endpoints, and the folded power is at most `∫_0^∞ S`
(`Cslib.Electrical.lintegral_folded_le`, in `ℝ≥0∞` and with no measurability hypothesis;
`Cslib.Electrical.folded_le_integral` for an integrable real density). With a full-band
certificate this bounds the noise folded onto any band below `fs / 2` by a rational
(`Cslib.Electrical.FullBandCert.folded_le`, through the lower-integral bound
`Cslib.Electrical.FullBandCert.lintegral_le`, so with no measurability hypothesis), whatever the
band. The bound is the whole noise
power, which is what folds onto `[0, fs / 2]`; a band narrower than that receives less, by an
amount this module does not bound.

## Example

The checked example at the end is a synthetic ADC driver: an inverting op-amp stage with noise
gain `11` and a `295 kHz` RC low-pass, sampled at `1 MHz`, with five independent flat sources
(op-amp voltage and current noise, and the thermal noise of the three resistors). Its output
noise is at most `13.1 µV` RMS over `[200 kHz, 250 kHz]` and at most `52 µV` RMS over the whole
band, which also bounds the noise folded onto any band below `500 kHz`. A floating-point
integration of the same model gives `13.0 µV` and `48.8 µV` (untrusted).

## Main definitions

* `Cslib.LinearAlgebra.ParamTF.mulSPow`, `Cslib.Electrical.twoPiLo`, `Cslib.Electrical.tailPow`,
  `Cslib.Electrical.tailEnvInt`.
* `Cslib.Electrical.TailTerm`, `Cslib.Electrical.ShapedSource.tailOk`,
  `Cslib.Electrical.TailIntegral`, `TailIntegral.ok`, `TailIntegral.bound`.
* `Cslib.Electrical.FullBandCert`, `FullBandCert.ok`, `FullBandCert.bound`.

## Main results

* `Cslib.LinearAlgebra.ParamTF.eval_mulSPow`: `s^r H (s)`.
* `Cslib.Electrical.integral_Ioi_portPSD_le`: the tail beyond `F`.
* `Cslib.Electrical.integral_Ioi_zero_portPSD_le`: the whole band, and
  `Cslib.Electrical.FullBandCert.lintegral_le`, its lower-integral form with no measurability.
* `Cslib.Electrical.lintegral_folded_le`, `Cslib.Electrical.folded_le_integral`: folding.
* `Cslib.Electrical.FullBandCert.folded_le`: the certified bound of the folded noise.
-/

public section

open Set Polynomial MeasureTheory Cslib.LinearAlgebra Cslib.ForMathlib.MeasureTheory
open scoped ENNReal

namespace Cslib.LinearAlgebra

/-- `P (s, κ) ↦ s^r P (s, κ)` on the coefficient lists of `sEval`. -/
private theorem sEval_map_replicate (P : List (List ℚ)) (r : ℕ) (κ : ℝ) (s : ℂ) :
    sEval (P.map (List.replicate r 0 ++ ·)) κ s = s ^ r * sEval P κ s := by
  induction P with
  | nil => simp [sEval]
  | cons c P ih =>
    simp only [List.map_cons, sEval, List.foldr_cons] at ih ⊢
    rw [ih, ofCoeffList_replicate_append, map_mul, map_pow, aeval_X]
    ring

namespace ParamTF

/-- The transfer function `s^r H (s)`: the numerator shifted by `r` powers of `s`. -/
@[expose] def mulSPow (H : ParamTF) (r : ℕ) : ParamTF :=
  ⟨H.num.map (List.replicate r 0 ++ ·), H.den⟩

/-- **`mulSPow` multiplies by `s^r`.** -/
theorem eval_mulSPow (H : ParamTF) (r : ℕ) (κ : ℝ) (s : ℂ) :
    (H.mulSPow r).eval κ s = s ^ r * H.eval κ s := by
  simp only [eval, mulSPow, sEval_map_replicate, mul_div_assoc]

end ParamTF

end Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Tail integrals -/

/-- `2 · 3.141592`, a rational below `2 π`; the lower edges of `FreqBand.ofHertz` use it. -/
@[expose] def twoPiLo : ℚ := 2 * (3141592 / 1000000)

/-- `∫_F^∞ x^{-n} dx = 1 / ((n - 1) F^{n-1})`, for `n ≥ 2` and `0 < F`. -/
@[expose] def tailPow (F : ℚ) (n : ℕ) : ℚ := 1 / ((n - 1 : ℚ) * F ^ (n - 1))

/-- `Σ_j c_j ∫_F^∞ x^{-(n + j)} dx` for the coefficients `c = [c₀, c₁, …]`. -/
@[expose] def tailEnvInt (F : ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: c, n => a * tailPow F n + tailEnvInt F c (n + 1)

variable {F : ℚ}

/-- `x^{-n}` on `(F, ∞)`, for `n ≥ 2` and `0 < F`: integrable, with integral `tailPow F n`. -/
private theorem integral_Ioi_inv_pow (hF : 0 < F) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => (x ^ n)⁻¹) (Ioi (F : ℝ)) ∧
      ∫ x in Ioi (F : ℝ), (x ^ n)⁻¹ = tailPow F n := by
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have he : EqOn (fun x : ℝ => (x ^ n)⁻¹) (fun x => x ^ (-(n : ℝ))) (Ioi (F : ℝ)) :=
    fun x hx => by
      simp only
      rw [Real.rpow_neg (hF'.trans hx).le, Real.rpow_natCast]
  have ha : -(n : ℝ) < -1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(integrableOn_Ioi_rpow_of_lt ha hF').congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt ha hF']
  have e : -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  rw [e, Real.rpow_neg hF'.le, Real.rpow_natCast, tailPow]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  have : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

/-- **The tail integral of an envelope**: for `n ≥ 2` and `0 < F`, `x^{-n} Σ_j c_j x^{-j}` is
integrable on `(F, ∞)` with integral `tailEnvInt F c n`. -/
theorem integral_Ioi_envVal (hF : 0 < F) (c : List ℚ) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => (x ^ n)⁻¹ * envVal c x) (Ioi (F : ℝ)) ∧
      ∫ x in Ioi (F : ℝ), (x ^ n)⁻¹ * envVal c x = tailEnvInt F c n := by
  induction c generalizing n with
  | nil => simp [envVal, tailEnvInt]
  | cons a c ih =>
    have e : (fun x : ℝ => (x ^ n)⁻¹ * envVal (a :: c) x) =
        fun x => (a : ℝ) * (x ^ n)⁻¹ + (x ^ (n + 1))⁻¹ * envVal c x := by
      funext x
      simp only [envVal, ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast,
        pow_succ, mul_inv]
      ring
    obtain ⟨hi₁, he₁⟩ := integral_Ioi_inv_pow hF hn
    obtain ⟨hi₂, he₂⟩ := ih (n := n + 1) (by omega)
    rw [e]
    refine ⟨(hi₁.const_mul _).add hi₂, ?_⟩
    rw [integral_add (hi₁.const_mul _) hi₂, integral_const_mul, he₁, he₂, tailEnvInt]
    push_cast
    ring

/-! ### The tail check -/

/-- The data of one source on the tail `[F, ∞)`: the index of a piece of its envelope, the power
`r` of `s`, a bound `G` of `‖(i ω)^r H (i ω)‖²` for `ω ≥ 2 π F`, and the subdivisions of
`ParamTF.gainLeBox` (untrusted). -/
structure TailTerm extends BudgetTerm where
  /-- The power of `s` multiplying the transfer function. -/
  r : ℕ

/-- The half-line `|f| ≥ F`, in hertz. -/
@[expose] def tailBand (F : ℚ) : FreqBand := ⟨F, none⟩

/-- The tail check of one source on `[F, ∞)`: the piece `t.idx` of its envelope exists and
contains the half-line, `1 ≤ r`, and `gainLeBox` accepts `G` for `s^r H` on the half-line widened
to angular frequency and on `[k₁, k₂]`. -/
@[expose] def ShapedSource.tailOk (src : ShapedSource) (F k₁ k₂ : ℚ) (t : TailTerm) : Bool :=
  (src.upper.pieces[t.idx]?).any (fun p => (tailBand F).within p.band) && decide (1 ≤ t.r) &&
    (src.tf.mulSPow t.r).gainLeBox (tailBand F).ofHertz k₁ k₂ t.gainSq t.tD t.tP

/-- **A tail of integration** `[F, ∞)` (in hertz) for `m` sources. -/
structure TailIntegral (m : ℕ) where
  /-- The lower edge, in hertz. -/
  F : ℚ
  /-- The tail data of each source. -/
  upper : Fin m → TailTerm

namespace TailIntegral

variable {m : ℕ} (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (b : TailIntegral m)

/-- The checks of a tail: `0 < F` and every source passes `ShapedSource.tailOk`. -/
@[expose] def ok : Bool :=
  decide (0 < b.F) && (List.finRange m).all fun k => (src k).tailOk b.F k₁ k₂ (b.upper k)

/-- **The tail bound** `Σ_k G_k / c^{2 r_k} Σ_j c_{k,j} ∫_F^∞ f^{-(2 r_k + j)} df`. -/
@[expose] def bound : ℚ :=
  (List.ofFn fun k => (b.upper k).gainSq / twoPiLo ^ (2 * (b.upper k).r) *
    tailEnvInt b.F ((src k).coeffs (b.upper k).toBudgetTerm) (2 * (b.upper k).r)).sum

end TailIntegral

/-- The squared gain on the tail: from the check of `s^r H`,
`‖H (2 π i f)‖² ≤ G / c^{2 r} · f^{-2 r}` for `f ≥ F > 0`, with the denominator nonzero. -/
private theorem sq_norm_le_tail {tf : ParamTF} (hF : 0 < F) {r : ℕ} {k₁ k₂ G : ℚ}
    {tD tP : Cslib.RealRoot.BoxTree}
    (hg : (tf.mulSPow r).gainLeBox (tailBand F).ofHertz k₁ k₂ G tD tP = true) {κ : ℝ}
    (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {f : ℝ} (hf : (F : ℝ) ≤ f) :
    sEval tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
      ‖tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        ((G / twoPiLo ^ (2 * r) : ℚ) : ℝ) * (f ^ (2 * r))⁻¹ := by
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hf0 : 0 < f := hF'.trans_le hf
  have hmem : (tailBand F).Mem f :=
    FreqBand.mem_of_nonneg hf0.le (by simpa [tailBand] using hf) (by simp [tailBand])
  have hω := FreqBand.mem_ofHertz hmem
  refine ⟨ParamTF.den_ne_zero_of_gainLeBox hg hκ hω, ?_⟩
  have h := ParamTF.sq_norm_le_of_gainLeBox hg hκ hω
  set ω : ℝ := 2 * Real.pi * f
  set e := tf.eval κ ((ω : ℂ) * Complex.I)
  have hω0 : 0 < ω := by positivity
  rw [ParamTF.eval_mulSPow, norm_mul, norm_pow, Complex.norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hω0.le, mul_pow, ← pow_mul] at h
  have hG : (0 : ℝ) ≤ G := (by positivity : (0 : ℝ) ≤ ω ^ (r * 2) * ‖e‖ ^ 2).trans h
  have hc : (twoPiLo : ℝ) * f ≤ ω := by
    have := Real.pi_gt_d6
    simp only [ω, twoPiLo]
    push_cast
    nlinarith
  have hc0 : (0 : ℝ) < twoPiLo * f := by simp only [twoPiLo]; positivity
  have hpow : ((twoPiLo : ℝ) * f) ^ (2 * r) ≤ ω ^ (2 * r) := pow_le_pow_left₀ hc0.le hc _
  have hpos : (0 : ℝ) < ω ^ (2 * r) := by positivity
  rw [mul_comm r 2] at h
  calc ‖e‖ ^ 2 = ω ^ (2 * r) * ‖e‖ ^ 2 / ω ^ (2 * r) := by field_simp
    _ ≤ G / ω ^ (2 * r) := div_le_div_of_nonneg_right h hpos.le
    _ ≤ G / ((twoPiLo : ℝ) * f) ^ (2 * r) := div_le_div_of_nonneg_left hG (by positivity) hpow
    _ = ((G / twoPiLo ^ (2 * r) : ℚ) : ℝ) * (f ^ (2 * r))⁻¹ := by
      push_cast
      rw [mul_pow]
      field_simp

variable {m : ℕ} {src : Fin m → ShapedSource} {k₁ k₂ : ℚ}

/-- The certified envelope of a tail: if the checks of the tail `[F, ∞)` accept, the port density
is below an integrable function on `(F, ∞)` whose integral is `TailIntegral.bound`. -/
private theorem tail_envelope {b : TailIntegral m} (h : b.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioi (b.F : ℝ) →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Ioi (b.F : ℝ)) ∧
      (∀ x ∈ Ioi (b.F : ℝ), portPSD H S x ≤ E x) ∧ ∫ x in Ioi (b.F : ℝ), E x = b.bound src := by
  simp only [TailIntegral.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq] at h
  obtain ⟨hF, hk⟩ := h
  have hF' : (0 : ℝ) < b.F := by exact_mod_cast hF
  -- the facts of each source's check
  have hspec : ∀ k, ∃ p ∈ (src k).upper.pieces, (src k).coeffs (b.upper k).toBudgetTerm =
      p.coeffs ∧ (tailBand b.F).within p.band = true ∧ 2 ≤ 2 * (b.upper k).r ∧
      ((src k).tf.mulSPow (b.upper k).r).gainLeBox (tailBand b.F).ofHertz k₁ k₂
        (b.upper k).gainSq (b.upper k).tD (b.upper k).tP = true := by
    intro k
    have := hk k
    simp only [ShapedSource.tailOk, Bool.and_eq_true, Option.any_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨⟨⟨p, hp, hB⟩, hr⟩, hg⟩ := this
    exact ⟨p, List.mem_of_getElem? hp, by simp [ShapedSource.coeffs, hp], hB, by omega, hg⟩
  -- the certified envelope on the tail
  let E : ℝ → ℝ := fun x => ∑ k, (((b.upper k).gainSq / twoPiLo ^ (2 * (b.upper k).r) : ℚ) : ℝ) *
    ((x ^ (2 * (b.upper k).r))⁻¹ * envVal ((src k).coeffs (b.upper k).toBudgetTerm) x)
  have hti : ∀ k, IntegrableOn (fun x : ℝ =>
      (((b.upper k).gainSq / twoPiLo ^ (2 * (b.upper k).r) : ℚ) : ℝ) *
        ((x ^ (2 * (b.upper k).r))⁻¹ * envVal ((src k).coeffs (b.upper k).toBudgetTerm) x))
      (Ioi (b.F : ℝ)) := fun k => by
    obtain ⟨-, -, -, -, hr, -⟩ := hspec k
    exact (integral_Ioi_envVal hF _ hr).1.const_mul _
  have hEi : IntegrableOn E (Ioi (b.F : ℝ)) := integrable_finsetSum _ fun k _ => hti k
  have hPE : ∀ x ∈ Ioi (b.F : ℝ), portPSD H S x ≤ E x := by
    intro x hx
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨p, hp, hc, hB, -, hg⟩ := hspec k
    obtain ⟨hS0, hSup, -⟩ := hS k
    have hx0 : 0 < x := hF'.trans hx
    obtain ⟨hden, hgain⟩ := sq_norm_le_tail hF hg hκ (le_of_lt hx)
    rw [hH k x hx hden, hc]
    have hmem : (tailBand b.F).Mem x :=
      FreqBand.mem_of_nonneg hx0.le (by simpa [tailBand] using hx.le) (by simp [tailBand])
    have hSx : S k x ≤ envVal p.coeffs x := by
      simpa [abs_of_pos hx0] using hSup p hp x (hmem.of_within hB) (Or.inr hx0.ne')
    calc S k x * ‖(src k).tf.eval κ (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ ^ 2
        ≤ envVal p.coeffs x * ((((b.upper k).gainSq / twoPiLo ^ (2 * (b.upper k).r) : ℚ) : ℝ) *
            (x ^ (2 * (b.upper k).r))⁻¹) :=
          mul_le_mul hSx hgain (sq_nonneg _) ((hS0 x).trans hSx)
      _ = _ := by ring
  refine ⟨E, hEi, hPE, ?_⟩
  rw [integral_finsetSum _ fun k _ => hti k, TailIntegral.bound, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, -, -, -, hr, -⟩ := hspec k
  rw [integral_const_mul, (integral_Ioi_envVal hF _ hr).2, Rat.cast_mul]

/-- **The integrated noise of a tail.** If the checks of the tail `[F, ∞)` accept, then for every
parameter value `κ ∈ [k₁, k₂]`, every family of densities admitted by the sources and every
family of transfer functions that agree with the sources' `ParamTF`s at `κ` on `(F, ∞)` wherever
their denominators do not vanish, a port density that is a.e.-strongly measurable on `(F, ∞)` is
integrable there and `∫_F^∞ portPSD H S ≤ bound`. -/
theorem integral_Ioi_portPSD_le {b : TailIntegral m} (h : b.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioi (b.F : ℝ) →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    (hm : AEStronglyMeasurable (portPSD H S) (volume.restrict (Ioi (b.F : ℝ)))) :
    IntegrableOn (portPSD H S) (Ioi (b.F : ℝ)) ∧
      ∫ f in Ioi (b.F : ℝ), portPSD H S f ≤ b.bound src := by
  obtain ⟨E, hEi, hPE, hEB⟩ := tail_envelope h hS hκ hH
  have hPi : IntegrableOn (portPSD H S) (Ioi (b.F : ℝ)) :=
    hEi.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      simpa [Real.norm_of_nonneg (portPSD_nonneg H fun k => (hS k).1 x)] using hPE x hx)
  exact ⟨hPi, (setIntegral_mono_on hPi hEi measurableSet_Ioi hPE).trans hEB.le⟩

/-! ### The whole band -/

/-- **A full-band certificate** for `m` sources: a low band `[0, a]` with a pointwise limit and
the upper data of a requirement row, the bands of integration from `a` to `F`, and the tail
beyond `F = tail.F`. -/
structure FullBandCert (m : ℕ) where
  /-- The upper edge `a` of the low band, in hertz. -/
  lowHi : ℚ
  /-- The limit of the port density on the low band. -/
  lowLimit : ℚ
  /-- The upper data of each source on the low band. -/
  lowUpper : Fin m → BudgetTerm
  /-- The bands of integration from `a` to `F`. -/
  bands : List (BandIntegral m)
  /-- The tail beyond `F`. -/
  tail : TailIntegral m

namespace FullBandCert

variable (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (c : FullBandCert m)

/-- The requirement row of the low band. -/
@[expose] def lowRow : BudgetRow m := ⟨⟨0, some c.lowHi⟩, c.lowLimit, c.lowUpper, none⟩

/-- The checks: `0 ≤ a`, the low row is `proved`, the bands go from `a` to `F` (`bandsOk`), and
the tail is accepted. -/
@[expose] def ok : Bool :=
  decide (0 ≤ c.lowHi) && budgetCheck src k₁ k₂ [c.lowRow] &&
    bandsOk src k₁ k₂ c.lowHi c.bands c.tail.F && c.tail.ok src k₁ k₂

/-- **The full-band bound** `a · limit + Σ bands + tail`. -/
@[expose] def bound : ℚ :=
  c.lowHi * c.lowLimit + (c.bands.map (BandIntegral.bound src)).sum + c.tail.bound src

end FullBandCert

/-- The low band, pointwise: the transfer functions are replaced by the sources' own away from
the point, so that agreement is needed only on `(0, a]`. -/
private theorem portPSD_le_lowLimit {c : FullBandCert m}
    (hlow : budgetCheck src k₁ k₂ [c.lowRow] = true) {S : Fin m → ℝ → ℝ}
    (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, 0 < f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)) :
    ∀ x ∈ Ioc (0 : ℝ) c.lowHi, portPSD H S x ≤ c.lowLimit := by
  intro x hx
  let H' : Fin m → ℂ → ℂ := fun k z =>
    if z = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I then H k z else (src k).tf.eval κ z
  have hH' : ∀ r ∈ [c.lowRow], ∀ k f, r.band.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H' k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) := by
    intro r _ k f _ hden
    dsimp only [H']
    split_ifs with heq
    · have hfx : f = x := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (Complex.ofReal_inj.1 (mul_right_cancel₀ Complex.I_ne_zero heq))
      subst hfx
      exact hH k f hx.1 hden
    · rfl
  have hmem : (c.lowRow).band.Mem x :=
    FreqBand.mem_of_nonneg hx.1.le (by simpa [FullBandCert.lowRow] using hx.1.le)
      (by simpa [FullBandCert.lowRow] using hx.2)
  simpa [portPSD, H', FullBandCert.lowRow] using
    portPSD_le_of_budgetCheck hlow hS hκ hH' _ List.mem_cons_self x hmem

/-- The partition `(0, ∞) = (0, a] ∪ (a, F] ∪ (F, ∞)` of the whole band, into disjoint parts. -/
private theorem Ioi_zero_partition {a F : ℝ} (ha : 0 ≤ a) (haF : a ≤ F) :
    Ioi (0 : ℝ) = (Ioc 0 a ∪ Ioc a F) ∪ Ioi F ∧ Disjoint (Ioc 0 a) (Ioc a F) ∧
      Disjoint (Ioc 0 a ∪ Ioc a F) (Ioi F) := by
  rw [Ioc_union_Ioc_eq_Ioc ha haF, Ioc_union_Ioi_eq_Ioi (ha.trans haF)]
  exact ⟨rfl, Ioc_disjoint_Ioc_of_le le_rfl, Ioc_disjoint_Ioi_same⟩

/-- **The integrated noise over the whole band.** If the full-band checks accept, then for every
parameter value `κ ∈ [k₁, k₂]`, every family of densities admitted by the sources and every
family of transfer functions that agree with the sources' `ParamTF`s at `κ` on `(0, ∞)` wherever
their denominators do not vanish, a port density that is a.e.-strongly measurable on `(0, ∞)` is
integrable there and `∫_0^∞ portPSD H S ≤ FullBandCert.bound`. -/
theorem integral_Ioi_zero_portPSD_le {c : FullBandCert m} (h : c.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, 0 < f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    (hm : AEStronglyMeasurable (portPSD H S) (volume.restrict (Ioi 0))) :
    IntegrableOn (portPSD H S) (Ioi 0) ∧ ∫ f in Ioi 0, portPSD H S f ≤ c.bound src := by
  simp only [FullBandCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hlow⟩, hbands⟩, htail⟩ := h
  have ha' : (0 : ℝ) ≤ c.lowHi := by exact_mod_cast ha
  have haF : (c.lowHi : ℝ) ≤ c.tail.F := by exact_mod_cast bandsOk_le hbands
  have hlowPt := portPSD_le_lowLimit hlow hS hκ hH
  have hconst : IntegrableOn (fun _ : ℝ => ((c.lowLimit : ℚ) : ℝ)) (Ioc 0 (c.lowHi : ℝ)) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlowI : IntegrableOn (portPSD H S) (Ioc 0 (c.lowHi : ℝ)) :=
    hconst.mono' (hm.mono_set Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        simpa [Real.norm_of_nonneg (portPSD_nonneg H fun k => (hS k).1 x)] using hlowPt x hx)
  have hlowB : ∫ f in Ioc 0 (c.lowHi : ℝ), portPSD H S f ≤ c.lowHi * c.lowLimit := by
    refine (setIntegral_mono_on hlowI hconst measurableSet_Ioc hlowPt).trans (le_of_eq ?_)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ha', sub_zero, smul_eq_mul]
  -- the bands from `a` to `F`
  have hsubB : Ioc (c.lowHi : ℝ) c.tail.F ⊆ Ioi 0 := fun x hx => ha'.trans_lt hx.1
  obtain ⟨hbI, hbB⟩ := integral_portPSD_le_sum hbands hS hκ
    (fun k f hf hden => hH k f (hsubB hf) hden)
    (hm.mono_set (by rw [uIoc_of_le haF]; exact hsubB))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haF] at hbI
  rw [intervalIntegral.integral_of_le haF] at hbB
  -- the tail
  have hsubT : Ioi (c.tail.F : ℝ) ⊆ Ioi 0 := fun x hx => (ha'.trans haF).trans_lt hx
  obtain ⟨htI, htB⟩ := integral_Ioi_portPSD_le htail hS hκ
    (fun k f hf hden => hH k f (hsubT hf) hden) (hm.mono_set hsubT)
  -- assemble `(0, ∞) = (0, a] ∪ (a, F] ∪ (F, ∞)`
  obtain ⟨e₁, hd₁, hd₂⟩ := Ioi_zero_partition ha' haF
  have hI : IntegrableOn (portPSD H S) (Ioi 0) := by
    rw [e₁]
    exact (hlowI.union hbI).union htI
  refine ⟨hI, ?_⟩
  rw [e₁, setIntegral_union hd₂ measurableSet_Ioi (hlowI.union hbI) htI,
    setIntegral_union hd₁ measurableSet_Ioc hlowI hbI, FullBandCert.bound, Rat.cast_add,
    Rat.cast_add, Rat.cast_mul]
  exact add_le_add (add_le_add hlowB hbB) htB

/-- **The integrated noise over the whole band, with no measurability.** Under the other
hypotheses of `integral_Ioi_zero_portPSD_le`, the lower integral `∫⁻_0^∞ portPSD H S` is at most
`FullBandCert.bound`. -/
theorem FullBandCert.lintegral_le {c : FullBandCert m} (h : c.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, 0 < f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)) :
    ∫⁻ f in Ioi 0, ENNReal.ofReal (portPSD H S f) ≤ ENNReal.ofReal (c.bound src) := by
  simp only [FullBandCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hlow⟩, hbands⟩, htail⟩ := h
  have ha' : (0 : ℝ) ≤ c.lowHi := by exact_mod_cast ha
  have haF : (c.lowHi : ℝ) ≤ c.tail.F := by exact_mod_cast bandsOk_le hbands
  -- the low band, below the constant `limit`
  have hlowPt := portPSD_le_lowLimit hlow hS hκ hH
  obtain ⟨h0₁, hl₁⟩ := lintegral_ofReal_le_of_forall_le measurableSet_Ioc
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self :
      IntegrableOn (fun _ : ℝ => ((c.lowLimit : ℚ) : ℝ)) (Ioc 0 (c.lowHi : ℝ)))
    (fun x hx => (portPSD_nonneg H fun k => (hS k).1 x).trans (hlowPt x hx)) hlowPt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le ha', sub_zero, smul_eq_mul] at h0₁ hl₁
  -- the bands from `a` to `F`, and the tail
  obtain ⟨h0₂, hl₂⟩ := lintegral_portPSD_le_sum hbands hS hκ
    fun k f hf hden => hH k f (ha'.trans_lt hf.1) hden
  obtain ⟨E, hEi, hPE, hEB⟩ := tail_envelope htail hS hκ
    fun k f hf hden => hH k f ((ha'.trans haF).trans_lt hf) hden
  obtain ⟨h0₃, hl₃⟩ := lintegral_ofReal_le_of_forall_le measurableSet_Ioi hEi
    (fun x hx => (portPSD_nonneg H fun k => (hS k).1 x).trans (hPE x hx)) hPE
  rw [hEB] at h0₃ hl₃
  obtain ⟨e₁, hd₁, hd₂⟩ := Ioi_zero_partition ha' haF
  rw [e₁, lintegral_union measurableSet_Ioi hd₂, lintegral_union measurableSet_Ioc hd₁,
    FullBandCert.bound, Rat.cast_add, Rat.cast_add, Rat.cast_mul,
    ENNReal.ofReal_add (add_nonneg h0₁ h0₂) h0₃, ENNReal.ofReal_add h0₁ h0₂]
  exact add_le_add (add_le_add hl₁ hl₂) hl₃

/-! ### Folding onto a band -/

/-- A translate of a band integral: `∫_{[lo, hi]} S (c + a) da = ∫_{[c + lo, c + hi]} S`. -/
private theorem lintegral_Icc_add (S : ℝ → ℝ≥0∞) (c lo hi : ℝ) :
    ∫⁻ a in Icc lo hi, S (c + a) = ∫⁻ f in Icc (c + lo) (c + hi), S f := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_left_eq_self (indicator _ S) c]
  congr 1
  funext a
  have : c + a ∈ Icc (c + lo) (c + hi) ↔ a ∈ Icc lo hi := by simp [mem_Icc]
  simp only [indicator_apply, this]

/-- A reflection of a band integral: `∫_{[lo, hi]} S (c - a) da = ∫_{[c - hi, c - lo]} S`. -/
private theorem lintegral_Icc_sub (S : ℝ → ℝ≥0∞) (c lo hi : ℝ) :
    ∫⁻ a in Icc lo hi, S (c - a) = ∫⁻ f in Icc (c - hi) (c - lo), S f := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self (indicator _ S) c]
  congr 1
  funext a
  have : c - a ∈ Icc (c - hi) (c - lo) ↔ a ∈ Icc lo hi := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [indicator_apply, this]

/-- **The noise folded onto a band is at most the whole noise.** For a density `S ≥ 0` (in
`ℝ≥0∞`, with no measurability hypothesis), a rate `fs` and a band `[lo, hi]` with `0 ≤ lo` and
`hi ≤ fs / 2`, the integrals over `[lo, hi]` of the images `S (k fs + a)` and `S ((k + 1) fs - a)`,
summed over `k ∈ ℕ`, are at most `∫_0^∞ S`. -/
theorem lintegral_folded_le (S : ℝ → ℝ≥0∞) {fs lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ fs / 2) :
    ∑' k : ℕ, ((∫⁻ a in Icc lo hi, S (k * fs + a)) + ∫⁻ a in Icc lo hi, S ((k + 1) * fs - a)) ≤
      ∫⁻ f in Ioi 0, S f := by
  rcases le_or_gt fs 0 with hfs | hfs
  · -- then `hi ≤ 0 ≤ lo`, and the band is null
    have h0 : volume (Icc lo hi) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    simp [Measure.restrict_eq_zero.2 h0]
  let P : ℕ → Set ℝ := fun k => Ico (k * fs) ((k + 1) * fs)
  have hP : ∀ k : ℕ, (∫⁻ a in Icc lo hi, S (k * fs + a)) +
      ∫⁻ a in Icc lo hi, S ((k + 1) * fs - a) ≤ ∫⁻ f in P k, S f := by
    intro k
    rw [lintegral_Icc_add S (k * fs) lo hi, lintegral_Icc_sub S ((k + 1) * fs) lo hi,
      setLIntegral_congr Ioo_ae_eq_Icc.symm,
      setLIntegral_congr (Ioo_ae_eq_Icc (a := (k + 1) * fs - hi)).symm,
      ← lintegral_union measurableSet_Ioo]
    · refine lintegral_mono_set ?_
      rintro x (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> nlinarith
    · exact Set.disjoint_left.2 fun x h₁ h₂ => by nlinarith [h₁.2, h₂.1]
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => hij ?_
    simp only [P, mem_Ico] at hi hj
    have h₁ : (i : ℝ) * fs < (j + 1) * fs := hi.1.trans_lt hj.2
    have h₂ : (j : ℝ) * fs < (i + 1) * fs := hj.1.trans_lt hi.2
    have h₁' : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h₁ hfs.le
    have h₂' : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right h₂ hfs.le
    have : i < j + 1 := by exact_mod_cast h₁'
    have : j < i + 1 := by exact_mod_cast h₂'
    omega
  calc _ ≤ ∑' k, ∫⁻ f in P k, S f := tsum_le_tsum hP
    _ = ∫⁻ f in ⋃ k, P k, S f := (lintegral_iUnion (fun _ => measurableSet_Ico) hd S).symm
    _ ≤ ∫⁻ f in Ici 0, S f := lintegral_mono_set (iUnion_subset fun k x hx =>
        mem_Ici.2 (le_trans (by positivity) hx.1))
    _ = ∫⁻ f in Ioi 0, S f := setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- **Folding for a real density**: for `S` nonnegative and integrable on `(0, ∞)`, the folded
noise of `lintegral_folded_le` is at most `∫_0^∞ S`. -/
theorem folded_le_integral {S : ℝ → ℝ} (hS0 : ∀ f ∈ Ioi (0 : ℝ), 0 ≤ S f)
    (hS : IntegrableOn S (Ioi 0)) {fs lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ fs / 2) :
    ∑' k : ℕ, ((∫⁻ a in Icc lo hi, ENNReal.ofReal (S (k * fs + a))) +
        ∫⁻ a in Icc lo hi, ENNReal.ofReal (S ((k + 1) * fs - a))) ≤
      ENNReal.ofReal (∫ f in Ioi 0, S f) := by
  rw [ofReal_integral_eq_lintegral_ofReal hS (ae_restrict_of_forall_mem measurableSet_Ioi hS0)]
  exact lintegral_folded_le (fun x => ENNReal.ofReal (S x)) hlo hhi

/-- **The certified bound of the folded noise.** Under the hypotheses of
`FullBandCert.lintegral_le` (no measurability is needed), the noise of the port density folded
onto any band `[lo, hi]` with `0 ≤ lo` and `hi ≤ fs / 2` is at most `FullBandCert.bound`. -/
theorem FullBandCert.folded_le {c : FullBandCert m} (h : c.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, 0 < f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    {fs lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ fs / 2) :
    ∑' k : ℕ, ((∫⁻ a in Icc lo hi, ENNReal.ofReal (portPSD H S (k * fs + a))) +
        ∫⁻ a in Icc lo hi, ENNReal.ofReal (portPSD H S ((k + 1) * fs - a))) ≤
      ENNReal.ofReal (c.bound src) :=
  (lintegral_folded_le _ hlo hhi).trans (FullBandCert.lintegral_le h hS hκ hH)

/-! ### A synthetic client: an ADC driver and its anti-alias low-pass

An inverting stage with `R_g = 1 kΩ` and `R_f = 10 kΩ` (noise gain `11`) on an op-amp with the
single-pole model `A (s) = ω_t / s`, `ω_t = 6.2832 · 10⁸ rad/s` (a `100 MHz` gain-bandwidth
product), drives an RC low-pass of `200 Ω` and `2.7 nF` (`τ = 0.54 µs`, about `295 kHz`) whose
output is sampled at `fs = 1 MHz`. With the closed-loop pole `a = 11 / ω_t`, the transfer
functions to the output are `11 / ((1 + a s) (1 + τ s))` from the op-amp voltage noise,
`R_f / ((1 + a s) (1 + τ s))` from a current into the summing node (the op-amp current noise and
the Norton currents `4 k_B T / R` of `R_f` and `R_g`), and `1 / (1 + τ s)` from the voltage
`4 k_B T R` of the RC resistor. The densities are declared flat: `e_n = 5 nV/√Hz`,
`i_n = 1 pA/√Hz`, and thermal noise at `T = 360 K`. The values are assumptions of this example,
of the size of a 16-bit ADC driver, not a datasheet's. -/

/-- The RC time constant `200 Ω · 2.7 nF`. -/
private def drvTau : ℚ := 27 / 50000000

/-- The closed-loop pole `11 / ω_t`. -/
private def drvPole : ℚ := 11 / 628320000

/-- From the op-amp voltage noise to the output. -/
private def drvAmp : ParamTF := ⟨[[11]], [[1, drvPole + drvTau, drvPole * drvTau]]⟩

/-- From a current into the summing node to the output, in ohms. -/
private def drvNode : ParamTF := ⟨[[10000]], [[1, drvPole + drvTau, drvPole * drvTau]]⟩

/-- From the voltage noise of the RC resistor to the output. -/
private def drvRC : ParamTF := ⟨[[1]], [[1, drvTau]]⟩

/-- A source with a flat envelope `c` at every frequency. -/
private def flatSource (tf : ParamTF) (c : ℚ) : ShapedSource := ⟨tf, ⟨[⟨⟨0, none⟩, [c]⟩]⟩, []⟩

/-- The five sources: `e_n²`, `i_n²`, `4 k_B T / R_f`, `4 k_B T / R_g`, `4 k_B T R`. -/
private def drvSrc : Fin 5 → ShapedSource :=
  ![flatSource drvAmp (25 / 10 ^ 18), flatSource drvNode (1 / 10 ^ 24),
    flatSource drvNode (4 * boltzmann * 360 / 10000),
    flatSource drvNode (4 * boltzmann * 360 / 1000), flatSource drvRC (4 * boltzmann * 360 * 200)]

/-- A band `[lo, hi]` with squared gain bounds of the three transfer functions. -/
private structure DrvCell where
  lo : ℚ
  hi : ℚ
  gA : ℚ
  gN : ℚ
  gR : ℚ

/-- The upper data of a cell. -/
private def DrvCell.upper (c : DrvCell) : Fin 5 → BudgetTerm :=
  ![⟨0, c.gA, .leaf, .leaf⟩, ⟨0, c.gN, .leaf, .leaf⟩, ⟨0, c.gN, .leaf, .leaf⟩,
    ⟨0, c.gN, .leaf, .leaf⟩, ⟨0, c.gR, .leaf, .leaf⟩]

/-- The band of integration of a cell. -/
private def DrvCell.band (c : DrvCell) : BandIntegral 5 := ⟨c.lo, c.hi, c.upper, [c.hi]⟩

/-- Bands from `10 kHz` to `10 MHz`, and the IF band `[200 kHz, 250 kHz]`. -/
private def drvBands : List DrvCell := [
  ⟨10000, 13000, 1209 / 10, 99890000, 9989 / 10000⟩,
  ⟨13000, 17000, 604 / 5, 99810000, 9981 / 10000⟩,
  ⟨17000, 22000, 603 / 5, 99670000, 9967 / 10000⟩,
  ⟨22000, 28000, 602 / 5, 99450000, 1989 / 2000⟩,
  ⟨28000, 36000, 120, 99110000, 9911 / 10000⟩,
  ⟨36000, 46000, 1193 / 10, 98530000, 9853 / 10000⟩,
  ⟨46000, 58000, 591 / 5, 97620000, 9763 / 10000⟩,
  ⟨58000, 73000, 233 / 2, 96270000, 2407 / 2500⟩,
  ⟨73000, 92000, 114, 94220000, 4711 / 5000⟩,
  ⟨92000, 120000, 1103 / 10, 91120000, 9113 / 10000⟩,
  ⟨120000, 160000, 519 / 5, 85770000, 8579 / 10000⟩,
  ⟨160000, 210000, 9343 / 100, 77220000, 1931 / 2500⟩,
  ⟨210000, 270000, 4011 / 50, 66300000, 6633 / 10000⟩,
  ⟨270000, 340000, 3287 / 50, 54330000, 2719 / 5000⟩,
  ⟨340000, 430000, 1037 / 20, 42850000, 4291 / 10000⟩,
  ⟨430000, 540000, 3859 / 100, 31900000, 3197 / 10000⟩,
  ⟨540000, 680000, 692 / 25, 22880000, 287 / 1250⟩,
  ⟨680000, 860000, 1903 / 100, 15730000, 791 / 5000⟩,
  ⟨860000, 1100000, 1261 / 100, 10420000, 263 / 2500⟩,
  ⟨1100000, 1400000, 1997 / 250, 6602000, 6699 / 100000⟩,
  ⟨1400000, 1800000, 5017 / 1000, 4146000, 1061 / 25000⟩,
  ⟨1800000, 2300000, 3041 / 1000, 2513000, 653 / 25000⟩,
  ⟨2300000, 2900000, 919 / 500, 1519000, 101 / 6250⟩,
  ⟨2900000, 3700000, 1123 / 1000, 928000, 1023 / 100000⟩,
  ⟨3700000, 4700000, 3273 / 5000, 541000, 3153 / 500000⟩,
  ⟨4700000, 5900000, 187 / 500, 309100, 3917 / 1000000⟩,
  ⟨5900000, 7400000, 53 / 250, 175200, 249 / 100000⟩,
  ⟨7400000, 9300000, 1153 / 10000, 95270, 99 / 62500⟩,
  ⟨9300000, 10000000, 5933 / 100000, 49030, 251 / 250000⟩]

private def drvInBand : List DrvCell := [
  ⟨200000, 210000, 8281 / 100, 68440000, 428 / 625⟩,
  ⟨210000, 220000, 4011 / 50, 66300000, 6633 / 10000⟩,
  ⟨220000, 230000, 3883 / 50, 64190000, 3211 / 5000⟩,
  ⟨230000, 240000, 1879 / 25, 62120000, 777 / 1250⟩,
  ⟨240000, 250000, 7271 / 100, 60090000, 6013 / 10000⟩]

/-- The tail beyond `10 MHz`, with `r = 1`. -/
private def drvTail : TailIntegral 5 :=
  ⟨10 ^ 7, ![⟨⟨0, 187800000000000, .leaf, .leaf⟩, 1⟩, ⟨⟨0, 155200000000000000000, .leaf, .leaf⟩, 1⟩,
    ⟨⟨0, 155200000000000000000, .leaf, .leaf⟩, 1⟩, ⟨⟨0, 155200000000000000000, .leaf, .leaf⟩, 1⟩,
    ⟨⟨0, 3433000000000, .leaf, .leaf⟩, 1⟩]⟩

/-- The full-band certificate: `[0, 10 kHz]` at `5.4 · 10⁻¹⁵ V²/Hz`, the bands, the tail. -/
private def drvCert : FullBandCert 5 :=
  ⟨10000, 54 / 10 ^ 16, DrvCell.upper ⟨0, 10000, 1211 / 10, 100100000, 1001 / 1000⟩,
    drvBands.map DrvCell.band, drvTail⟩

private theorem drv_check :
    drvCert.ok drvSrc 0 1 = true ∧ drvCert.bound drvSrc ≤ (52 / 10 ^ 6) ^ 2 ∧
      bandsOk drvSrc 0 1 200000 (drvInBand.map DrvCell.band) 250000 = true ∧
      ((drvInBand.map DrvCell.band).map (BandIntegral.bound drvSrc)).sum ≤ (131 / 10 ^ 7) ^ 2 := by
  decide +kernel

/-- The in-band RMS noise of the ADC driver over `[200 kHz, 250 kHz]` is at most `13.1 µV`. -/
private example {S : Fin 5 → ℝ → ℝ} (hS : ∀ k, (drvSrc k).Admits (S k))
    (hm : AEStronglyMeasurable (portPSD (fun k => (drvSrc k).tf.eval 0) S)
      (volume.restrict (uIoc (200000 : ℝ) 250000))) :
    √(∫ f in (200000 : ℝ)..250000, portPSD (fun k => (drvSrc k).tf.eval 0) S f) ≤
      131 / 10 ^ 7 := by
  obtain ⟨-, hb⟩ := integral_portPSD_le_sum drv_check.2.2.1 hS (κ := 0) (by norm_num)
    (fun _ _ _ _ => rfl) (by simpa using hm)
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 drv_check.2.2.2
  push_cast at hb this
  linarith

/-- The full-band RMS noise of the ADC driver is at most `52 µV`, and so is the RMS of the noise
folded onto any band below `fs / 2 = 500 kHz` at `fs = 1 MHz`. -/
private example {S : Fin 5 → ℝ → ℝ} (hS : ∀ k, (drvSrc k).Admits (S k))
    (hm : AEStronglyMeasurable (portPSD (fun k => (drvSrc k).tf.eval 0) S)
      (volume.restrict (Ioi 0))) :
    √(∫ f in Ioi 0, portPSD (fun k => (drvSrc k).tf.eval 0) S f) ≤ 52 / 10 ^ 6 ∧
      ∀ lo hi : ℝ, 0 ≤ lo → hi ≤ 500000 →
        ∑' k : ℕ, ((∫⁻ a in Icc lo hi,
            ENNReal.ofReal (portPSD (fun k => (drvSrc k).tf.eval 0) S (k * 1000000 + a))) +
          ∫⁻ a in Icc lo hi,
            ENNReal.ofReal (portPSD (fun k => (drvSrc k).tf.eval 0) S ((k + 1) * 1000000 - a))) ≤
          ENNReal.ofReal ((52 / 10 ^ 6) ^ 2) := by
  have hc : ((drvCert.bound drvSrc : ℚ) : ℝ) ≤ (52 / 10 ^ 6) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 drv_check.2.1
    push_cast at this
    exact this
  refine ⟨Real.sqrt_le_iff.2 ⟨by norm_num, ((integral_Ioi_zero_portPSD_le drv_check.1 hS
    (κ := 0) (by norm_num) (fun _ _ _ _ => rfl) hm).2.trans hc)⟩, fun lo hi hlo hhi => ?_⟩
  exact (drvCert.folded_le drv_check.1 hS (κ := 0) (by norm_num) (fun _ _ _ _ => rfl) hlo
    (by linarith)).trans (ENNReal.ofReal_le_ofReal hc)

end Cslib.Electrical
