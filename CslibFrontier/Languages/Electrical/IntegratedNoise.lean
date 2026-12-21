/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.MeasureTheory.Integral.LIntegralOfReal
public import CslibFrontier.Languages.Electrical.NoiseBudget
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Integrated coloured noise over a band

The integral of an output noise density over a band, `∫_a^b portPSD H S`, is the noise power in
that band: its square root is the RMS noise, and for a single-sideband phase noise `L` the RMS
phase error is `σ_φ = √(2 ∫_a^b L)` radians. This module bounds the integral by exact rational
integrals of the certified envelopes of `CslibFrontier.Languages.Electrical.NoiseBudget`. The
conventions are those of that module (one-sided densities, frequency in hertz).

## Integrals of envelope terms

On `[lo, hi]` with `0 < lo ≤ hi` the terms of an envelope `Σ_k c_k f^{-k}` have the integrals
`c₀ (hi - lo)`, `c₁ log (hi / lo)`, and `c_k (lo^{1-k} - hi^{1-k}) / (k - 1)` for `k ≥ 2`, all
rational except the logarithm (`Cslib.Electrical.powInt`, `Cslib.Electrical.envInt`). The
logarithm is bounded along a chain `lo = r₀ ≤ r₁ ≤ … ≤ r_n = hi` of rationals (untrusted, checked
by `Cslib.Electrical.chainOk`): `log (hi / lo) = Σ_i log t_i` with `t_i = r_{i+1} / r_i ≥ 1`, and
`log t ≤ (t - t⁻¹) / 2` for `t ≥ 1` (that is, `u ≤ sinh u` for `u = log t ≥ 0`), so
`log (hi / lo) ≤ Σ_i (t_i - t_i⁻¹) / 2` (`Cslib.Electrical.logUpper`,
`Cslib.Electrical.log_div_le_logUpper`). The slack of one step is
`(t - t⁻¹) / 2 - log t = sinh u - u ≈ u³ / 6` for `u = log t`; a chain of `24` points in geometric
progression per decade (`t ≈ 1.1`) leaves a relative slack of about `0.15 %`.

## Integrals over a band

`Cslib.Electrical.BandIntegral` is a band `[lo, hi]` in hertz with the upper data of each source
(as in a `BudgetRow`) and a chain for the logarithm. `Cslib.Electrical.BandIntegral.bound` is the
rational `Σ_k γ_k² ∫_{lo}^{hi} E_k`, and `Cslib.Electrical.integral_portPSD_le` proves
`∫_{lo}^{hi} portPSD H S ≤ bound` (and that the port density is integrable there) when the gain
checks accept, for a port density that is a.e.-strongly measurable.
`Cslib.Electrical.integral_portPSD_le_sum` adds up consecutive bands.

The upper edge `hi = ∞` is not covered: a constant gain bound on `[lo, ∞)` makes the integral of
a flat or `1/f` envelope diverge, so the bands that matter are bounded.

## Relation to impulse energies (#9016)

For a white source of one-sided density `s` through a stable rational transfer function `H` with
impulse response `h`, Parseval's identity `∫_{-∞}^{∞} |H (2 π i f)|² df = ∫_0^∞ |h (t)|² dt`
(stated from memory, not checked against a source) makes the one-sided integral
`∫_0^∞ s |H (2 π i f)|² df` equal to `(s / 2) ‖h‖₂²`, the impulse-energy form of #9016's
milestone 2 with the two-sided intensity `s / 2`. The bounds of this module, summed over bands
covering `[0, ∞)`, are therefore upper bounds of that impulse energy, and conversely. This holds
only for a **strictly proper** `H`: a direct feedthrough `D ≠ 0` makes `|H|²` tend to `|D|²`, the
frequency integral diverges, and the impulse response has the atom `D δ₀`
(`Cslib.ForMathlib.LTISystem.impulseResponse`), of infinite energy; only `H - D` has finite
energy. The identity
is not proved here: Mathlib has Plancherel's theorem on `L²` through Schwartz functions
(`MeasureTheory.Lp.fourierTransformₗᵢ`), but not its agreement with the Fourier integral of an
`L¹ ∩ L²` function such as `t ↦ C exp (t A) B` on `[0, ∞)`, nor the imaginary-axis value of the
Laplace transform of `LTISystem` kernels; together they would prove it.

## Main definitions

* `Cslib.Electrical.logUpper`, `Cslib.Electrical.chainOk`, `Cslib.Electrical.powInt`,
  `Cslib.Electrical.envInt`, `Cslib.Electrical.BandIntegral`, `BandIntegral.band`,
  `BandIntegral.ok`, `BandIntegral.bound`, `Cslib.Electrical.bandsOk`.

## Main results

* `Cslib.Electrical.log_div_le_logUpper`: the rational bound of the logarithm.
* `Cslib.Electrical.integral_envVal_le`: the integral of an envelope.
* `Cslib.Electrical.integral_portPSD_le`, `Cslib.Electrical.integral_portPSD_le_sum`, and their
  lower-integral forms `Cslib.Electrical.lintegral_portPSD_le`,
  `Cslib.Electrical.lintegral_portPSD_le_sum`, which need no measurability of the port density.
-/

public section

open Set Polynomial MeasureTheory Cslib.LinearAlgebra

namespace Cslib.Electrical

open Cslib.ForMathlib.MeasureTheory

/-! ### The logarithm along a chain -/

/-- `Σ_i (t_i - t_i⁻¹) / 2` for `t_i = r_{i+1} / r_i` along the chain `a = r₀, r₁, …`. -/
@[expose] def logUpper : ℚ → List ℚ → ℚ
  | _, [] => 0
  | a, b :: rest => (b / a - a / b) / 2 + logUpper b rest

/-- The chain `a, r₁, …, r_n` is positive, nondecreasing, and ends at `hi`. -/
@[expose] def chainOk : ℚ → List ℚ → ℚ → Bool
  | a, [], hi => decide (0 < a) && decide (a = hi)
  | a, b :: rest, hi => decide (0 < a) && decide (a ≤ b) && chainOk b rest hi

/-- An accepted chain starts at a positive point no larger than its end. -/
theorem chainOk_bounds : ∀ {a : ℚ} {chain : List ℚ} {hi : ℚ}, chainOk a chain hi = true →
    0 < a ∧ a ≤ hi
  | a, [], hi, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.le⟩
  | a, b :: rest, hi, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2.trans (chainOk_bounds h.2).2⟩

/-- `log t ≤ (t - t⁻¹) / 2` for `t ≥ 1`: `u ≤ sinh u` at `u = log t`. -/
private theorem log_le_half_sub_inv {t : ℝ} (ht : 1 ≤ t) : Real.log t ≤ (t - t⁻¹) / 2 := by
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg ht)
  rwa [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)] at h

/-- **The rational bound of the logarithm**: along an accepted chain from `a` to `hi`,
`log (hi / a) ≤ logUpper a chain`. -/
theorem log_div_le_logUpper : ∀ {a : ℚ} {chain : List ℚ} {hi : ℚ}, chainOk a chain hi = true →
    Real.log ((hi : ℝ) / a) ≤ logUpper a chain
  | a, [], hi, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, rfl⟩ := h
    simp [logUpper, div_self (by exact_mod_cast ha.ne' : (a : ℝ) ≠ 0)]
  | a, b :: rest, hi, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hab⟩, h⟩ := h
    obtain ⟨hb0, hbhi⟩ := chainOk_bounds h
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    have hhi : (0 : ℝ) < hi := by exact_mod_cast hb0.trans_le hbhi
    have e : (hi : ℝ) / a = (b / a) * (hi / b) := by field_simp
    have h1 := log_le_half_sub_inv (t := (b : ℝ) / a) (by
      rw [one_le_div ha']; exact_mod_cast hab)
    rw [e, Real.log_mul (by positivity) (by positivity), logUpper, inv_div] at *
    cast_linarith [log_div_le_logUpper h]

/-! ### Integrals of envelope terms -/

/-- `∫_lo^hi x^{-j} dx` for `0 < lo ≤ hi`, with `L` in place of `log (hi / lo)` for `j = 1`. -/
@[expose] def powInt (lo hi L : ℚ) : ℕ → ℚ
  | 0 => hi - lo
  | 1 => L
  | j + 2 => (1 / lo ^ (j + 1) - 1 / hi ^ (j + 1)) / (j + 1)

/-- `Σ_k c_k ∫_lo^hi x^{-(j + k)} dx` for the coefficients `c = [c₀, c₁, …]`, with `L` in place
of `log (hi / lo)`. -/
@[expose] def envInt (lo hi L : ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: c, j => a * powInt lo hi L j + envInt lo hi L c (j + 1)

variable {lo hi : ℚ}

/-- The terms `x^{-j} p (x⁻¹)` are continuous on `[lo, hi]` for `0 < lo ≤ hi`, hence integrable. -/
private theorem intervalIntegrable_term (hlo : 0 < lo) (hle : lo ≤ hi) (j : ℕ) (p : ℚ[X]) :
    IntervalIntegrable (fun x : ℝ => (x ^ j)⁻¹ * aeval x⁻¹ p) volume lo hi := by
  have hx : ∀ x ∈ uIcc (lo : ℝ) hi, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le (by exact_mod_cast hle)] at hx
    exact (lt_of_lt_of_le (by exact_mod_cast hlo) hx.1).ne'
  exact ContinuousOn.intervalIntegrable
    (((continuousOn_pow j).inv₀ fun x h => pow_ne_zero _ (hx x h)).mul
      ((Polynomial.continuous_aeval p).comp_continuousOn (continuousOn_inv₀.mono hx)))

/-- `∫_lo^hi x^{-j} dx ≤ powInt lo hi L j` (an equality unless `j = 1`). -/
private theorem integral_inv_pow_le (hlo : 0 < lo) (hle : lo ≤ hi) {L : ℚ}
    (hL : Real.log ((hi : ℝ) / lo) ≤ L) (j : ℕ) :
    ∫ x in (lo : ℝ)..hi, (x ^ j)⁻¹ ≤ powInt lo hi L j := by
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) < hi := hlo'.trans_le (by exact_mod_cast hle)
  match j with
  | 0 => simp [powInt]
  | 1 => simpa [powInt, integral_inv_of_pos hlo' hhi'] using hL
  | j + 2 =>
    have h0 : (0 : ℝ) ∉ uIcc (lo : ℝ) hi := notMem_uIcc_of_lt hlo' hhi'
    have e : (fun x : ℝ => (x ^ (j + 2))⁻¹) = fun x => x ^ (-((j + 2 : ℕ) : ℤ)) := by
      funext x; rw [zpow_neg, zpow_natCast]
    rw [e, integral_zpow (Or.inr ⟨by omega, h0⟩)]
    apply le_of_eq
    simp only [powInt]
    push_cast
    have e1 : -((j : ℤ) + 2) + 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h1 : ((j : ℝ) + 1) * (-1 - (j : ℝ))⁻¹ = -1 := by
      rw [show (-1 - (j : ℝ)) = -((j : ℝ) + 1) by ring, inv_neg, mul_neg,
        mul_inv_cancel₀ (by positivity)]
    field_simp
    linear_combination ((lo : ℝ) * lo ^ j - hi * hi ^ j) * h1

/-- **The integral of an envelope**: for `0 < lo ≤ hi`, nonnegative coefficients `c` and
`log (hi / lo) ≤ L`, `∫_lo^hi x^{-j} Σ_k c_k x^{-k} dx ≤ envInt lo hi L c j`. -/
theorem integral_envVal_le (hlo : 0 < lo) (hle : lo ≤ hi) {L : ℚ}
    (hL : Real.log ((hi : ℝ) / lo) ≤ L) {c : List ℚ} (hc : ∀ a ∈ c, 0 ≤ a) (j : ℕ) :
    ∫ x in (lo : ℝ)..hi, (x ^ j)⁻¹ * envVal c x ≤ envInt lo hi L c j := by
  induction c generalizing j with
  | nil => simp [envVal, envInt]
  | cons a c ih =>
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hc a List.mem_cons_self
    have e : (fun x : ℝ => (x ^ j)⁻¹ * envVal (a :: c) x) =
        fun x => (a : ℝ) * (x ^ j)⁻¹ + (x ^ (j + 1))⁻¹ * aeval x⁻¹ (ofCoeffList c) := by
      funext x
      simp only [envVal, ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, eq_ratCast,
        pow_succ, mul_inv]
      ring
    rw [e, intervalIntegral.integral_add
      ((by simpa using intervalIntegrable_term hlo hle j 1 :
        IntervalIntegrable (fun x : ℝ => (x ^ j)⁻¹) volume lo hi).const_mul _)
      (intervalIntegrable_term hlo hle (j + 1) _), intervalIntegral.integral_const_mul, envInt]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left (integral_inv_pow_le hlo hle hL j) ha)
      (ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)) (j + 1))

/-! ### Integrals over bands -/

/-- **A band of integration** `[lo, hi]` (in hertz) for `m` sources: the upper data of each
source on the band (as in `BudgetRow`) and a chain from `lo` to `hi` for the logarithm. -/
structure BandIntegral (m : ℕ) where
  /-- The lower edge, in hertz. -/
  lo : ℚ
  /-- The upper edge, in hertz. -/
  hi : ℚ
  /-- The upper data of each source. -/
  upper : Fin m → BudgetTerm
  /-- The points of the chain after `lo`, ending at `hi`. -/
  chain : List ℚ

namespace BandIntegral

variable {m : ℕ} (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) (b : BandIntegral m)

/-- The band `lo ≤ |f| ≤ hi`. -/
@[expose] def band : FreqBand := ⟨b.lo, some b.hi⟩

/-- The checks of a band of integration: the chain is accepted (so `0 < lo ≤ hi`) and every
source passes `ShapedSource.upperOk` on the band. -/
@[expose] def ok : Bool :=
  chainOk b.lo b.chain b.hi &&
    (List.finRange m).all fun k => (src k).upperOk b.band k₁ k₂ (b.upper k)

/-- **The integrated bound** `Σ_k γ_k² ∫_lo^hi E_k`, with the logarithm bounded along the chain. -/
@[expose] def bound : ℚ :=
  (List.ofFn fun k => (b.upper k).gainSq *
    envInt b.lo b.hi (logUpper b.lo b.chain) ((src k).coeffs (b.upper k)) 0).sum

end BandIntegral

variable {m : ℕ} {src : Fin m → ShapedSource} {k₁ k₂ : ℚ}

/-- Pointwise bound on `(b.lo, b.hi]` from transfer-function agreement on that interval alone. -/
private theorem portPSD_le_shapedEnvelope_on {b : BandIntegral m} (hlo : (0 : ℝ) < b.lo)
    (hup : ∀ k, (src k).upperOk b.band k₁ k₂ (b.upper k) = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioc (b.lo : ℝ) b.hi →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    {x : ℝ} (hx : x ∈ Ioc (b.lo : ℝ) b.hi) :
    portPSD H S x ≤ shapedEnvelope src b.upper x := by
  have hxm : b.band.Mem x :=
    FreqBand.mem_of_nonneg (hlo.trans hx.1).le hx.1.le (by simpa [BandIntegral.band] using hx.2)
  let H' : Fin m → ℂ → ℂ := fun k z =>
    if z = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I then H k z else (src k).tf.eval κ z
  have hH' : ∀ k f, b.band.Mem f →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H' k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) := fun k f _ hden => by
    dsimp only [H']
    split_ifs with heq
    · have hfx : f = x := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (Complex.ofReal_inj.1 (mul_right_cancel₀ Complex.I_ne_zero heq))
      exact hH k f (hfx ▸ hx) hden
    · rfl
  simpa [portPSD, H'] using portPSD_le_shapedEnvelope hup hS hκ hH' hxm

/-- A port density of nonnegative densities is nonnegative. -/
theorem portPSD_nonneg {S : Fin m → ℝ → ℝ} (H : Fin m → ℂ → ℂ) {x : ℝ} (hS : ∀ k, 0 ≤ S k x) :
    0 ≤ portPSD H S x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hS k) (sq_nonneg _)

/-- **The certified envelope of a band** is integrable on `[lo, hi]`, and its integral is at most
`BandIntegral.bound`. -/
private theorem BandIntegral.integral_shapedEnvelope_le {b : BandIntegral m}
    (h : b.ok src k₁ k₂ = true) :
    IntervalIntegrable (shapedEnvelope src b.upper) volume b.lo b.hi ∧
      ∫ f in (b.lo : ℝ)..b.hi, shapedEnvelope src b.upper f ≤ b.bound src := by
  simp only [BandIntegral.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨hch, hup⟩ := h
  obtain ⟨hlo, hle⟩ := chainOk_bounds hch
  have hlo' : (0 : ℝ) < b.lo := by exact_mod_cast hlo
  have hle' : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast hle
  -- the certified envelope, as a sum of terms `γ_k² x⁰ E_k (x)` on the band
  have hE : ∀ x ∈ uIcc (b.lo : ℝ) b.hi, shapedEnvelope src b.upper x =
      ∑ k, ((b.upper k).gainSq : ℝ) * ((x ^ 0)⁻¹ * envVal ((src k).coeffs (b.upper k)) x) := by
    intro x hx
    rw [uIcc_of_le hle'] at hx
    simp only [shapedEnvelope, abs_of_pos (hlo'.trans_le hx.1), pow_zero, inv_one, one_mul]
  have hti : ∀ k, IntervalIntegrable (fun x : ℝ => ((b.upper k).gainSq : ℝ) *
      ((x ^ 0)⁻¹ * envVal ((src k).coeffs (b.upper k)) x)) volume b.lo b.hi := fun k =>
    (intervalIntegrable_term hlo hle 0 _).const_mul _
  have hEi : IntervalIntegrable (shapedEnvelope src b.upper) volume b.lo b.hi := by
    have := IntervalIntegrable.sum Finset.univ fun k (_ : k ∈ Finset.univ) => hti k
    rw [Finset.sum_fn] at this
    exact this.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
      fun x hx => (hE x (uIoc_subset_uIcc hx)).symm)
  refine ⟨hEi, ?_⟩
  rw [intervalIntegral.integral_congr hE, intervalIntegral.integral_finsetSum fun k _ => hti k,
    BandIntegral.bound, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨h0, p, -, hc, -, he, -⟩ := ShapedSource.upperOk_spec (hup k)
  simp only [envOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  rw [intervalIntegral.integral_const_mul, Rat.cast_mul, hc]
  exact mul_le_mul_of_nonneg_left (integral_envVal_le hlo hle (log_div_le_logUpper hch)
    he.1 0) h0

/-- **The integrated noise of a band.** If the checks of the band `[lo, hi]` accept, then for
every parameter value `κ ∈ [k₁, k₂]`, every family of densities admitted by the sources and every
family of transfer functions that agree with the sources' `ParamTF`s at `κ` on `(lo, hi]` wherever
their denominators do not vanish, a port density that is a.e.-strongly measurable on `(lo, hi]` is
integrable on `[lo, hi]` and `∫_lo^hi portPSD H S ≤ bound`. -/
theorem integral_portPSD_le {b : BandIntegral m} (h : b.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioc (b.lo : ℝ) b.hi →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    (hm : AEStronglyMeasurable (portPSD H S) (volume.restrict (uIoc (b.lo : ℝ) b.hi))) :
    IntervalIntegrable (portPSD H S) volume b.lo b.hi ∧
      ∫ f in (b.lo : ℝ)..b.hi, portPSD H S f ≤ b.bound src := by
  obtain ⟨hEi, hEB⟩ := BandIntegral.integral_shapedEnvelope_le h
  simp only [BandIntegral.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨hch, hup⟩ := h
  obtain ⟨hlo, hle⟩ := chainOk_bounds hch
  have hlo' : (0 : ℝ) < b.lo := by exact_mod_cast hlo
  have hle' : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast hle
  have hPE : ∀ x ∈ Ioc (b.lo : ℝ) b.hi, portPSD H S x ≤ shapedEnvelope src b.upper x :=
    fun _ hx => portPSD_le_shapedEnvelope_on hlo' hup hS hκ hH hx
  have hPi : IntervalIntegrable (portPSD H S) volume b.lo b.hi :=
    hEi.mono_fun' hm (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
      rw [uIoc_of_le hle'] at hx
      simpa [Real.norm_of_nonneg (portPSD_nonneg H fun k => (hS k).1 x)] using hPE x hx)
  have hmono : ∫ f in (b.lo : ℝ)..b.hi, portPSD H S f ≤
      ∫ f in (b.lo : ℝ)..b.hi, shapedEnvelope src b.upper f :=
    intervalIntegral.integral_mono_ae_restrict hle' hPi hEi
      (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact ae_restrict_of_forall_mem measurableSet_Ioc hPE)
  exact ⟨hPi, hmono.trans hEB⟩

/-- **The integrated noise of a band, with no measurability.** Under the other hypotheses of
`integral_portPSD_le`, the lower integral of the port density over `(lo, hi]` is at most `bound`,
and `bound` is nonnegative. -/
theorem lintegral_portPSD_le {b : BandIntegral m} (h : b.ok src k₁ k₂ = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioc (b.lo : ℝ) b.hi →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)) :
    0 ≤ (b.bound src : ℝ) ∧
      ∫⁻ f in Ioc (b.lo : ℝ) b.hi, ENNReal.ofReal (portPSD H S f) ≤
        ENNReal.ofReal (b.bound src) := by
  obtain ⟨hEi, hEB⟩ := BandIntegral.integral_shapedEnvelope_le h
  simp only [BandIntegral.ok, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨hch, hup⟩ := h
  obtain ⟨hlo, hle⟩ := chainOk_bounds hch
  have hlo' : (0 : ℝ) < b.lo := by exact_mod_cast hlo
  have hle' : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast hle
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle'] at hEi
  rw [intervalIntegral.integral_of_le hle'] at hEB
  have hPE : ∀ x ∈ Ioc (b.lo : ℝ) b.hi, portPSD H S x ≤ shapedEnvelope src b.upper x :=
    fun _ hx => portPSD_le_shapedEnvelope_on hlo' hup hS hκ hH hx
  obtain ⟨h0, hl⟩ := lintegral_ofReal_le_of_forall_le measurableSet_Ioc hEi
    (fun x hx => (portPSD_nonneg H fun k => (hS k).1 x).trans (hPE x hx)) hPE
  exact ⟨h0.trans hEB, hl.trans (ENNReal.ofReal_le_ofReal hEB)⟩

/-- Consecutive bands from `a` to `c`: the first starts at `a`, each starts where the previous
ends, the last ends at `c`, and each band passes `BandIntegral.ok`. -/
@[expose] def bandsOk (src : Fin m → ShapedSource) (k₁ k₂ : ℚ) :
    ℚ → List (BandIntegral m) → ℚ → Bool
  | a, [], c => decide (a = c)
  | a, b :: bs, c => decide (b.lo = a) && b.ok src k₁ k₂ && bandsOk src k₁ k₂ b.hi bs c

/-- An accepted list of consecutive bands from `a` to `c` satisfies `a ≤ c`. -/
theorem bandsOk_le : ∀ {a : ℚ} {bs : List (BandIntegral m)} {c : ℚ},
    bandsOk src k₁ k₂ a bs c = true → a ≤ c
  | a, [], c, h => by
    simp only [bandsOk, decide_eq_true_eq] at h
    exact h.le
  | a, b :: bs, c, h => by
    simp only [bandsOk, BandIntegral.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hch, -⟩, htl⟩ := h
    exact (chainOk_bounds hch).2.trans (bandsOk_le htl)

/-- **The integrated noise over consecutive bands.** If `bandsOk` accepts the bands from `a` to
`c`, then (with the hypotheses of `integral_portPSD_le` scoped to `(a, c]`) the port density is
integrable on `[a, c]` and `∫_a^c portPSD H S` is at most the sum of the bands' bounds. -/
theorem integral_portPSD_le_sum {a : ℚ} {bs : List (BandIntegral m)} {c : ℚ}
    (h : bandsOk src k₁ k₂ a bs c = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioc (a : ℝ) c →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I))
    (hm : AEStronglyMeasurable (portPSD H S) (volume.restrict (uIoc (a : ℝ) c))) :
    IntervalIntegrable (portPSD H S) volume a c ∧
      ∫ f in (a : ℝ)..c, portPSD H S f ≤ (bs.map (BandIntegral.bound src)).sum := by
  induction bs generalizing a with
  | nil =>
    simp only [bandsOk, decide_eq_true_eq] at h
    subst h
    simp
  | cons b bs ih =>
    simp only [bandsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hb⟩, htl⟩ := h
    have hch : chainOk b.lo b.chain b.hi = true := by
      simp only [BandIntegral.ok, Bool.and_eq_true] at hb
      exact hb.1
    have hlo_le : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast (chainOk_bounds hch).2
    have hhi_le : (b.hi : ℝ) ≤ c := by exact_mod_cast bandsOk_le htl
    have hsub₁ : Ioc (b.lo : ℝ) b.hi ⊆ Ioc (b.lo : ℝ) c := Ioc_subset_Ioc_right hhi_le
    have hsub₂ : Ioc (b.hi : ℝ) c ⊆ Ioc (b.lo : ℝ) c := Ioc_subset_Ioc_left hlo_le
    have hu₁ : uIoc (b.lo : ℝ) b.hi ⊆ uIoc (b.lo : ℝ) c := by
      rw [uIoc_of_le hlo_le, uIoc_of_le (hlo_le.trans hhi_le)]
      exact hsub₁
    have hu₂ : uIoc (b.hi : ℝ) c ⊆ uIoc (b.lo : ℝ) c := by
      rw [uIoc_of_le hhi_le, uIoc_of_le (hlo_le.trans hhi_le)]
      exact hsub₂
    obtain ⟨hi₁, hb₁⟩ := integral_portPSD_le hb hS hκ (fun k f hf => hH k f (hsub₁ hf))
      (hm.mono_set hu₁)
    obtain ⟨hi₂, hb₂⟩ := ih htl (fun k f hf => hH k f (hsub₂ hf)) (hm.mono_set hu₂)
    refine ⟨hi₁.trans hi₂, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, List.map_cons,
      List.sum_cons, Rat.cast_add]
    exact add_le_add hb₁ hb₂

/-- **The integrated noise over consecutive bands, with no measurability.** If `bandsOk` accepts
the bands from `a` to `c`, then (with the other hypotheses of `integral_portPSD_le_sum`) the lower
integral of the port density over `(a, c]` is at most the sum of the bands' bounds, and that sum
is nonnegative. -/
theorem lintegral_portPSD_le_sum {a : ℚ} {bs : List (BandIntegral m)} {c : ℚ}
    (h : bandsOk src k₁ k₂ a bs c = true)
    {S : Fin m → ℝ → ℝ} (hS : ∀ k, (src k).Admits (S k)) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ}
    (hH : ∀ k f, f ∈ Ioc (a : ℝ) c →
      sEval (src k).tf.den κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) ≠ 0 →
      H k (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I) =
        (src k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * Complex.I)) :
    0 ≤ (((bs.map (BandIntegral.bound src)).sum : ℚ) : ℝ) ∧
      ∫⁻ f in Ioc (a : ℝ) c, ENNReal.ofReal (portPSD H S f) ≤
        ENNReal.ofReal (bs.map (BandIntegral.bound src)).sum := by
  induction bs generalizing a with
  | nil =>
    simp only [bandsOk, decide_eq_true_eq] at h
    subst h
    simp
  | cons b bs ih =>
    simp only [bandsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hb⟩, htl⟩ := h
    have hch : chainOk b.lo b.chain b.hi = true := by
      simp only [BandIntegral.ok, Bool.and_eq_true] at hb
      exact hb.1
    have hlo_le : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast (chainOk_bounds hch).2
    have hhi_le : (b.hi : ℝ) ≤ c := by exact_mod_cast bandsOk_le htl
    obtain ⟨h0₁, hb₁⟩ := lintegral_portPSD_le hb hS hκ
      (fun k f hf => hH k f (Ioc_subset_Ioc_right hhi_le hf))
    obtain ⟨h0₂, hb₂⟩ := ih htl fun k f hf => hH k f (Ioc_subset_Ioc_left hlo_le hf)
    rw [List.map_cons, List.sum_cons, Rat.cast_add]
    refine ⟨add_nonneg h0₁ h0₂, ?_⟩
    rw [← Ioc_union_Ioc_eq_Ioc hlo_le hhi_le, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), ENNReal.ofReal_add h0₁ h0₂]
    exact add_le_add hb₁ hb₂

end Cslib.Electrical
