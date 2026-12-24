/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime
import CslibFrontier.Foundations.Analysis.ChebyshevAlternation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# The best filter at its worst frequency

A real filter with `2 L + 1` coefficients is to approximate a desired real frequency response `D` on
a compact set `F` of frequencies, such as a passband and a stopband. Its quality is the greatest
error on `F`, weighted by a positive function `W`. A filter is better than all the others if and
only if its error takes its greatest absolute value at `L + 2` frequencies, with opposite values at
neighbouring ones. These values are all `0` if the fit is exact.
This filter is symmetric.

Frequencies are in cycles per sample, between `0` and `1 / 2`. The response of a real filter at `-f`
is the conjugate of its response at `f`. The coefficients are at the times from `-L` to `L`. For a
causal filter they are delayed by `L` samples, which multiplies the response by a character.

## Main definitions

* `Cslib.DiscreteTime.maxFilterError`: the greatest weighted error of a filter on `F`.
* `Cslib.DiscreteTime.ErrorAlternates`: the weighted error takes its greatest absolute value at
  `n + 1` frequencies, with opposite values at neighbouring ones.

## Main results

* `Cslib.DiscreteTime.errorAlternates_iff_forall_maxFilterError_lt`: a real filter is better than
  every other one with coefficients at the same times if and only if its error alternates at `L + 2`
  frequencies.
* `Cslib.DiscreteTime.ErrorAlternates.apply_neg`: such a filter is symmetric.
* `Cslib.DiscreteTime.exists_errorAlternates`: there is such a filter.

## Proof

The real part of the response of a real filter is a polynomial of degree at most `L` in the cosine
of `2 π f`, since `cos (n θ)` is the Chebyshev polynomial `T n` at `cos θ`. All these polynomials
occur for symmetric filters, whose response is real. So the alternation theorem for polynomials
applies. The error of any real filter is at least that of the real part of its response. If a filter
is as good as the best symmetric one, the real parts of the responses are the same, and at the
`L + 2` frequencies of the alternation the imaginary part vanishes. The difference of the two
responses is then `0` at `2 L + 2` points of the unit circle, too many for a polynomial of degree
`2 L`. A filter is compared with its symmetric part to show that it is symmetric.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], the filters (7.87) and (7.89), the change of variable
  (7.92)-(7.95), the weighted error (7.96) (pp. 554-556), the Alternation Theorem (pp. 557-558) and
  its use for type I filters (§7.7.1, pp. 559-560).

The book compares symmetric filters only. The comparison with real filters that are not symmetric is
not in the book. The book states the result for a lowpass filter;
here the desired response and the weight are any continuous functions on `F`. The book does not say
that `F` must have at least `L + 2` points.
-/

public section

open scoped FourierTransform ComplexConjugate
open Finset Polynomial Real

namespace Cslib.DiscreteTime

/-- The greatest error on `F` of the real filter `h` as an approximation of the frequency response
`D`, weighted by `W`. It is the least upper bound, which is `0` if the error is not bounded on `F`
or `F` is empty. -/
@[expose] noncomputable def maxFilterError (F : Set ℝ) (W D : ℝ → ℝ) (h : ℤ → ℝ) : ℝ :=
  ⨆ f : F, W f * ‖(D f : ℂ) - dtft (fun n => h n) f‖

/-- The weighted error of `h` takes its greatest absolute value at `n + 1` increasing frequencies in
`F`, with opposite values at neighbouring ones. The values are those of `D` minus the real part
of the response, and are all `0` for an exact fit. The greatest error includes the imaginary part,
so where the weight is positive the response is real at these frequencies. -/
@[expose] def ErrorAlternates (F : Set ℝ) (W D : ℝ → ℝ) (h : ℤ → ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin (n + 1) → ℝ, StrictMono f ∧ (∀ i, f i ∈ F) ∧
    (∀ i, W (f i) * |D (f i) - (dtft (fun k => h k) (f i)).re| = maxFilterError F W D h) ∧
    ∀ i : Fin n, W (f i.castSucc) * (D (f i.castSucc) - (dtft (fun k => h k) (f i.castSucc)).re) =
      -(W (f i.succ) * (D (f i.succ) - (dtft (fun k => h k) (f i.succ)).re))

variable {F : Set ℝ} {W D : ℝ → ℝ} {g h : ℤ → ℝ} {L : ℕ}

/-- The polynomial in the cosine of the frequency that is the real part of the response. -/
private noncomputable def cosPoly (L : ℕ) (h : ℤ → ℝ) : ℝ[X] :=
  ∑ n ∈ Icc (-L : ℤ) L, C (h n) * Chebyshev.T ℝ n

private theorem degree_cosPoly (L : ℕ) (h : ℤ → ℝ) : (cosPoly L h).degree ≤ L := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun n hn => ?_)
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans ?_
  rw [Chebyshev.degree_T]
  have := mem_Icc.mp hn
  exact_mod_cast (by omega : n.natAbs ≤ L)

private theorem dtft_eq_sum (supp : ∀ n : ℤ, L < |n| → h n = 0) (f : ℝ) :
    dtft (fun n => h n) f = ∑ n ∈ Icc (-L : ℤ) L, (h n : ℂ) * 𝐞 (-(n * f)) :=
  tsum_eq_sum fun n hn => by simp [supp n (by rw [mem_Icc, ← abs_le] at hn; omega)]

private theorem re_dtft (supp : ∀ n : ℤ, L < |n| → h n = 0) (f : ℝ) :
    (dtft (fun n => h n) f).re = (cosPoly L h).eval (cos (2 * π * f)) := by
  rw [dtft_eq_sum supp, Complex.re_sum, cosPoly, eval_finsetSum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, Chebyshev.T_real_cos, Complex.re_ofReal_mul, fourierChar_apply,
    Complex.exp_ofReal_mul_I_re, ← cos_neg]
  congr 2
  ring

private theorem conj_dtft (h : ℤ → ℝ) (f : ℝ) :
    conj (dtft (fun n => h n) f) = dtft (fun n => h n) (-f) := by
  rw [dtft, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, mul_neg]

private theorem im_dtft (symm : ∀ n, h (-n) = h n) (f : ℝ) :
    (dtft (fun n => h n) f).im = 0 := by
  rw [← Complex.conj_eq_iff_im, conj_dtft, dtft, dtft,
    ← (Equiv.neg ℤ).tsum_eq fun n : ℤ => (h n : ℂ) * 𝐞 (-(n * f))]
  refine tsum_congr fun n => ?_
  simp [symm]

/-- Every polynomial of degree at most `L` comes from a symmetric filter. -/
private theorem exists_cosPoly_eq {Q : ℝ[X]} (hQ : Q.degree ≤ L) :
    ∃ h : ℤ → ℝ, (∀ n, h (-n) = h n) ∧ (∀ n : ℤ, L < |n| → h n = 0) ∧ cosPoly L h = Q := by
  have span := (Chebyshev.chebyshevTSequence ℝ).span_degreeLE (m := L) fun i _ => by simp
  rw [← mem_degreeLE, ← span] at hQ
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' : k ≤ L := hk
    refine ⟨fun n => (if n = k then 1 / 2 else 0) + if n = -k then 1 / 2 else 0, fun n => ?_,
      fun n hn => ?_, ?_⟩
    · simp only [neg_eq_iff_eq_neg, neg_neg]
      exact add_comm _ _
    · have h₁ : n ≠ k := by rintro rfl; rw [Nat.abs_cast] at hn; omega
      have h₂ : n ≠ -k := by rintro rfl; rw [abs_neg, Nat.abs_cast] at hn; omega
      simp [h₁, h₂]
    · have m₁ : (k : ℤ) ∈ Icc (-L : ℤ) L := mem_Icc.mpr (by omega)
      have m₂ : (-k : ℤ) ∈ Icc (-L : ℤ) L := mem_Icc.mpr (by omega)
      simp only [cosPoly, map_add, add_mul, sum_add_distrib, apply_ite C, C_0, ite_mul, zero_mul,
        sum_ite_eq', ite_eq_left m₁, ite_eq_left m₂, Chebyshev.T_neg]
      rw [← add_mul, ← C_add, add_halves, C_1, one_mul]
      rfl
  | zero => exact ⟨0, by simp, by simp, by simp [cosPoly]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, sa, ta, rfl⟩ := hx
    obtain ⟨b, sb, tb, rfl⟩ := hy
    exact ⟨a + b, fun n => by simp [sa, sb], fun n hn => by simp [ta n hn, tb n hn],
      by simp [cosPoly, add_mul, sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨a, sa, ta, rfl⟩ := hx
    exact ⟨c • a, fun n => by simp [sa], fun n hn => by simp [ta n hn],
      by simp [cosPoly, smul_eq_C_mul, mul_sum, mul_assoc]⟩

/-- A filter of length `2 L + 1` whose response vanishes at more than `2 L` frequencies in one
period is zero. -/
private theorem eq_zero_of_card_lt {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (supp : ∀ n : ℤ, L < |n| → h n = 0) (inj : Function.Injective φ) (card : 2 * L < Fintype.card ι)
    (range : ∀ j, -(1 / 2) < φ j ∧ φ j ≤ 1 / 2) (zero : ∀ j, dtft (fun n => h n) (φ j) = 0) :
    h = 0 := by
  let R : ℂ[X] := ∑ n ∈ Icc (-L : ℤ) L, C (h n : ℂ) * X ^ (n + L).toNat
  have eval (x : ℝ) : R.eval (𝐞 (-x) : ℂ) = 𝐞 (-(L * x)) * dtft (fun n => h n) x := by
    rw [dtft_eq_sum supp, mul_sum, eval_finsetSum]
    refine sum_congr rfl fun n hn => ?_
    have := (mem_Icc.mp hn).1
    have e : (((n + L).toNat : ℤ) : ℝ) = n + L := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_left_comm, ← coe_fourierChar_add,
      ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 3
    rw [← Int.cast_natCast, e]
    ring
  have hR : R = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun j => (𝐞 (-φ j) : ℂ)) univ
      (fun i _ j _ h => inj ?_) ?_ fun j _ => by rw [eval, zero, mul_zero]
    · have h' := Circle.ext h
      rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, inv_inj, fourierChar_apply',
        fourierChar_apply', ← div_one (2 * π), ← AddCircle.toCircle_apply_mk,
        ← AddCircle.toCircle_apply_mk] at h'
      have mem (k) : φ k ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
        ⟨(range k).1, by linarith [(range k).2]⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (mem i) (mem j)).mp
        (AddCircle.injective_toCircle one_ne_zero h')
    · refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun n hn => ?_)
      refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
      have := mem_Icc.mp hn
      rw [card_univ]
      exact_mod_cast (by omega : (n + L).toNat < Fintype.card ι)
  funext n
  by_cases hn : L < |n|
  · exact supp n hn
  have hn' : n ∈ Icc (-L : ℤ) L := by rw [mem_Icc, ← abs_le]; omega
  have := congrArg (fun p : ℂ[X] => p.coeff (n + L).toNat) hR
  simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [sum_eq_single n (fun m hm ne => ?_) (absurd hn')] at this
  · simpa using this
  · rw [ite_eq_right, mul_zero]
    have := mem_Icc.mp hm
    have := mem_Icc.mp hn'
    omega

/-- A filter of length `2 L + 1` whose response vanishes at `L + 2` frequencies between `0` and
`1 / 2` is zero. -/
private theorem eq_zero_of_dtft_eq_zero (supp : ∀ n : ℤ, L < |n| → h n = 0) {f : Fin (L + 2) → ℝ}
    (hf : StrictMono f) (mem : ∀ i, f i ∈ Set.Icc 0 (1 / 2))
    (zero : ∀ i, dtft (fun n => h n) (f i) = 0) : h = 0 := by
  let φ : Fin (L + 2) ⊕ Fin L → ℝ := Sum.elim f fun i => -f i.succ.castSucc
  have inner (i : Fin L) : 0 < f i.succ.castSucc ∧ f i.succ.castSucc < 1 / 2 :=
    ⟨(mem 0).1.trans_lt (hf (by simp [Fin.lt_def])),
      (hf (by simp [Fin.lt_def] : i.succ.castSucc < Fin.last _)).trans_le (mem _).2⟩
  have range (j) : -(1 / 2) < φ j ∧ φ j ≤ 1 / 2 := by
    rcases j with i | i
    · have := mem i
      exact ⟨by simp only [φ, Sum.elim_inl]; linarith [this.1], this.2⟩
    · have := inner i
      constructor <;> simp only [φ, Sum.elim_inr] <;> linarith
  have inj : Function.Injective φ := by
    refine hf.injective.sumElim (fun i j h => ?_) fun i j h => ?_
    · simpa using hf.injective (neg_injective h)
    · linarith [(mem i).1, (inner j).1]
  have zero' (j) : dtft (fun n => h n) (φ j) = 0 := by
    rcases j with i | i
    · exact zero i
    · simp only [φ, Sum.elim_inr]
      rw [← conj_dtft, zero, map_zero]
  exact eq_zero_of_card_lt supp inj
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) range zero'

/-! ### Passing to the cosine of the frequency -/

/-- The frequency between `0` and `1 / 2` with the given cosine. -/
private noncomputable def freq (x : ℝ) : ℝ := arccos x / (2 * π)

/-- The cosine of the frequency. -/
private noncomputable def cosine (f : ℝ) : ℝ := cos (2 * π * f)

private theorem freq_cosine {f : ℝ} (hf : f ∈ Set.Icc 0 (1 / 2)) : freq (cosine f) = f := by
  have := pi_pos
  rw [freq, cosine, arccos_cos (by nlinarith [hf.1]) (by nlinarith [hf.2])]
  field_simp

private theorem cosine_lt {a b : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2)) (hb : b ∈ Set.Icc 0 (1 / 2))
    (h : a < b) : cosine b < cosine a := by
  have := pi_pos
  exact strictAntiOn_cos ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
    ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩ (by nlinarith)

private theorem continuousOn_comp_freq (hF : F ⊆ Set.Icc 0 (1 / 2)) (hW : ContinuousOn W F) :
    ContinuousOn (W ∘ freq) (cosine '' F) := by
  refine hW.comp (by unfold freq; fun_prop) ?_
  rintro _ ⟨f, hf, rfl⟩
  rwa [freq_cosine (hF hf)]

open ChebyshevApproximation in
private theorem weightedError_cosine (hF : F ⊆ Set.Icc 0 (1 / 2))
    (supp : ∀ n : ℤ, L < |n| → h n = 0) {f : ℝ} (hf : f ∈ F) :
    weightedError (W ∘ freq) (D ∘ freq) (cosPoly L h) (cosine f) =
      W f * (D f - (dtft (fun n => h n) f).re) := by
  rw [weightedError, Function.comp_apply, Function.comp_apply, freq_cosine (hF hf), re_dtft supp]
  rfl

open ChebyshevApproximation in
private theorem maxError_cosine (hF : F ⊆ Set.Icc 0 (1 / 2))
    (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    maxError (cosine '' F) (W ∘ freq) (D ∘ freq) (cosPoly L h) =
      ⨆ f : F, |W f * (D f - (dtft (fun n => h n) f).re)| := by
  rw [maxError, ← (Set.imageFactorization_surjective (f := cosine) (s := F)).iSup_comp]
  exact iSup_congr fun f => congrArg abs (weightedError_cosine hF supp f.property)

private theorem abs_le_norm_sub (d : ℝ) (z : ℂ) : |d - z.re| ≤ ‖(d : ℂ) - z‖ := by
  simpa using Complex.abs_re_le_norm ((d : ℂ) - z)

private theorem summable_of_supp (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    Summable fun n => (h n : ℂ) :=
  summable_of_ne_finset_zero (s := Icc (-L : ℤ) L) fun n hn => by
    simp [supp n (by rw [mem_Icc, ← abs_le] at hn; omega)]

private theorem le_maxFilterError (cF : IsCompact F) (hW : ContinuousOn W F) (hD : ContinuousOn D F)
    (supp : ∀ n : ℤ, L < |n| → h n = 0) {f : ℝ} (hf : f ∈ F) :
    W f * ‖(D f : ℂ) - dtft (fun n => h n) f‖ ≤ maxFilterError F W D h := by
  have c : ContinuousOn (fun f => W f * ‖(D f : ℂ) - dtft (fun n => h n) f‖) F :=
    hW.mul ((Complex.continuous_ofReal.comp_continuousOn hD).sub
      (continuous_dtft (summable_of_supp supp)).continuousOn).norm
  have b := (cF.image_of_continuousOn c).bddAbove
  rw [Set.image_eq_range] at b
  exact le_ciSup b ⟨f, hf⟩

open ChebyshevApproximation in
private theorem maxError_le_maxFilterError (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (ne : F.Nonempty) (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f) (hD : ContinuousOn D F)
    (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    maxError (cosine '' F) (W ∘ freq) (D ∘ freq) (cosPoly L h) ≤ maxFilterError F W D h := by
  have := ne.to_subtype
  rw [maxError_cosine hF supp]
  refine ciSup_le fun f => (le_trans ?_ (le_maxFilterError cF hW hD supp f.property))
  rw [abs_mul, abs_of_pos (pos f f.property)]
  exact mul_le_mul_of_nonneg_left (abs_le_norm_sub _ _) (pos f f.property).le

private theorem norm_sub_eq (symm : ∀ n, h (-n) = h n) (d f : ℝ) :
    ‖(d : ℂ) - dtft (fun n => h n) f‖ = |d - (dtft (fun n => h n) f).re| := by
  have : dtft (fun n => h n) f = ((dtft (fun n => h n) f).re : ℂ) :=
    Complex.ext rfl (im_dtft symm f)
  rw [this, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, Complex.ofReal_re]

open ChebyshevApproximation in
private theorem maxError_eq_maxFilterError (hF : F ⊆ Set.Icc 0 (1 / 2)) (pos : ∀ f ∈ F, 0 < W f)
    (symm : ∀ n, h (-n) = h n) (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    maxError (cosine '' F) (W ∘ freq) (D ∘ freq) (cosPoly L h) = maxFilterError F W D h := by
  rw [maxError_cosine hF supp]
  exact iSup_congr fun f => by rw [norm_sub_eq symm, abs_mul, abs_of_pos (pos f f.property)]

open ChebyshevApproximation in
private theorem alternates_cosine_iff (hF : F ⊆ Set.Icc 0 (1 / 2)) (pos : ∀ f ∈ F, 0 < W f)
    (symm : ∀ n, h (-n) = h n) (supp : ∀ n : ℤ, L < |n| → h n = 0) {n : ℕ} :
    Alternates (cosine '' F) (W ∘ freq) (D ∘ freq) (cosPoly L h) n ↔ ErrorAlternates F W D h n := by
  have abs' {f : ℝ} (hf : f ∈ F) : |W f * (D f - (dtft (fun n => h n) f).re)| =
      W f * |D f - (dtft (fun n => h n) f).re| := by rw [abs_mul, abs_of_pos (pos f hf)]
  constructor
  · rintro ⟨x, hx, mem, eq, alt⟩
    choose f hf hfx using mem
    obtain rfl : (fun i => cosine (f i)) = x := funext hfx
    refine ⟨fun i => f i.rev, fun i j hij => ?_, fun i => hf _, fun i => ?_, fun i => ?_⟩
    · by_contra! le
      rcases le.eq_or_lt with e | lt
      · exact (hx (Fin.rev_lt_rev.mpr hij)).ne (congrArg cosine e)
      · exact (hx (Fin.rev_lt_rev.mpr hij)).not_gt (cosine_lt (hF (hf _)) (hF (hf _)) lt)
    · rw [← abs' (hf _), ← weightedError_cosine hF supp (hf _), eq,
        maxError_eq_maxFilterError hF pos symm supp]
    · have := alt i.rev
      rw [weightedError_cosine hF supp (hf _), weightedError_cosine hF supp (hf _)] at this
      simp only [Fin.rev_castSucc, Fin.rev_succ]
      rw [this, neg_neg]
  · rintro ⟨f, hf, mem, eq, alt⟩
    refine ⟨fun i => cosine (f i.rev), fun i j hij => cosine_lt (hF (mem _)) (hF (mem _))
      (hf (Fin.rev_lt_rev.mpr hij)), fun i => ⟨_, mem _, rfl⟩, fun i => ?_, fun i => ?_⟩
    · rw [weightedError_cosine hF supp (mem _), abs' (mem _), eq,
        maxError_eq_maxFilterError hF pos symm supp]
    · have := alt i.rev
      rw [weightedError_cosine hF supp (mem _), weightedError_cosine hF supp (mem _)]
      simp only [Fin.rev_castSucc, Fin.rev_succ]
      rw [this, neg_neg]

private theorem encard_cosine (hF : F ⊆ Set.Icc 0 (1 / 2)) : (cosine '' F).encard = F.encard :=
  Set.InjOn.encard_image fun a ha b hb e => by rw [← freq_cosine (hF ha), e, freq_cosine (hF hb)]

private theorem isCompact_cosine (cF : IsCompact F) : IsCompact (cosine '' F) :=
  cF.image (by unfold cosine; fun_prop)

private theorem pos_freq (hF : F ⊆ Set.Icc 0 (1 / 2)) (pos : ∀ f ∈ F, 0 < W f) :
    ∀ x ∈ cosine '' F, 0 < (W ∘ freq) x := by
  rintro _ ⟨f, hf, rfl⟩
  rw [Function.comp_apply, freq_cosine (hF hf)]
  exact pos f hf

/-- Uniqueness, for a filter that is known to be symmetric. -/
private theorem eq_of_symm (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f) (hD : ContinuousOn D F)
    (symm : ∀ n, h (-n) = h n) (supp : ∀ n : ℤ, L < |n| → h n = 0)
    (suppg : ∀ n : ℤ, L < |n| → g n = 0) (alt : ErrorAlternates F W D h (L + 1))
    (le : maxFilterError F W D g ≤ maxFilterError F W D h) : g = h := by
  have poly : cosPoly L g = cosPoly L h :=
    ((alternates_cosine_iff hF pos symm supp).mpr alt).eq_of_maxError_le (isCompact_cosine cF)
      (continuousOn_comp_freq hF hW) (pos_freq hF pos) (continuousOn_comp_freq hF hD)
      (degree_cosPoly L h) (degree_cosPoly L g) (by
        obtain ⟨f, -, mem, -⟩ := alt
        rw [maxError_eq_maxFilterError hF pos symm supp]
        exact (maxError_le_maxFilterError cF hF ⟨_, mem 0⟩ hW pos hD suppg).trans le)
  obtain ⟨f, hf, mem, eq, -⟩ := alt
  have re (x) : (dtft (fun n => g n) x).re = (dtft (fun n => h n) x).re := by
    rw [re_dtft suppg, re_dtft supp, poly]
  have same (i) : dtft (fun n => g n) (f i) = dtft (fun n => h n) (f i) := by
    refine Complex.ext (re _) ?_
    rw [im_dtft symm]
    have b := (le_maxFilterError cF hW hD suppg (mem i)).trans (le.trans (eq i).ge)
    have b := le_of_mul_le_mul_left b (pos _ (mem i))
    rw [← re, ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, Complex.sq_norm,
      Complex.normSq_apply] at b
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at b
    nlinarith
  rw [← sub_eq_zero]
  refine eq_zero_of_dtft_eq_zero (L := L) (fun n hn => by simp [supp n hn, suppg n hn]) hf
    (fun i => hF (mem i)) fun i => ?_
  rw [← sub_eq_zero.mpr (same i), dtft_eq_sum suppg, dtft_eq_sum supp,
    dtft_eq_sum fun n hn => by simp [supp n hn, suppg n hn], ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by simp [sub_mul]

/-- The symmetric part of a filter has the same real part of the response, so its error is not
greater. -/
private theorem exists_symm_part (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2)) (ne : F.Nonempty)
    (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f) (hD : ContinuousOn D F)
    (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    ∃ g : ℤ → ℝ, (∀ n, g (-n) = g n) ∧ (∀ n : ℤ, L < |n| → g n = 0) ∧
      (∀ f, (dtft (fun n => g n) f).re = (dtft (fun n => h n) f).re) ∧
      maxFilterError F W D g ≤ maxFilterError F W D h := by
  obtain ⟨g, symm, suppg, eq⟩ := exists_cosPoly_eq (degree_cosPoly L h)
  refine ⟨g, symm, suppg, fun f => by rw [re_dtft suppg, re_dtft supp, eq], ?_⟩
  rw [← maxError_eq_maxFilterError hF pos symm suppg, eq]
  exact maxError_le_maxFilterError cF hF ne hW pos hD supp

/-- A filter whose error alternates at `L + 2` frequencies is symmetric. -/
theorem ErrorAlternates.apply_neg (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f) (hD : ContinuousOn D F)
    (supp : ∀ n : ℤ, L < |n| → h n = 0) (alt : ErrorAlternates F W D h (L + 1)) (n : ℤ) :
    h (-n) = h n := by
  obtain ⟨f, hf, mem, eq, alt⟩ := alt
  obtain ⟨g, symm, suppg, re, le⟩ := exists_symm_part cF hF ⟨_, mem 0⟩ hW pos hD supp
  have ge : maxFilterError F W D h ≤ maxFilterError F W D g := by
    rw [← eq 0, ← re]
    exact (mul_le_mul_of_nonneg_left (abs_le_norm_sub _ _) (pos _ (mem 0)).le).trans
      (le_maxFilterError cF hW hD suppg (mem 0))
  have altg : ErrorAlternates F W D g (L + 1) :=
    ⟨f, hf, mem, fun i => by rw [re, eq, ge.antisymm le], fun i => by rw [re, re, alt]⟩
  rw [eq_of_symm cF hF hW pos hD symm suppg supp altg ge, symm]

/-- If the error of a filter alternates at `L + 2` frequencies, no other real filter with
coefficients from `-L` to `L` is as good. -/
theorem ErrorAlternates.eq_of_maxFilterError_le (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f) (hD : ContinuousOn D F)
    (supp : ∀ n : ℤ, L < |n| → h n = 0) (suppg : ∀ n : ℤ, L < |n| → g n = 0)
    (alt : ErrorAlternates F W D h (L + 1)) (le : maxFilterError F W D g ≤ maxFilterError F W D h) :
    g = h :=
  eq_of_symm cF hF hW pos hD (alt.apply_neg cF hF hW pos hD supp) supp suppg alt le

/-- **The alternation theorem for filters.** A real filter with coefficients from `-L` to `L` has a
smaller greatest error on `F` than every other one if and only if its weighted error takes its
greatest absolute value at `L + 2` increasing frequencies in `F`, with opposite values at
neighbouring ones. Symmetry is not assumed. It follows, by `ErrorAlternates.apply_neg`. -/
theorem errorAlternates_iff_forall_maxFilterError_lt (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (card : (L + 2 : ℕ) ≤ F.encard) (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f)
    (hD : ContinuousOn D F) (supp : ∀ n : ℤ, L < |n| → h n = 0) :
    ErrorAlternates F W D h (L + 1) ↔ ∀ g : ℤ → ℝ, (∀ n : ℤ, L < |n| → g n = 0) → g ≠ h →
      maxFilterError F W D h < maxFilterError F W D g := by
  refine ⟨fun alt g suppg ne => lt_of_not_ge fun le =>
    ne (alt.eq_of_maxFilterError_le cF hF hW pos hD supp suppg le), fun best => ?_⟩
  have ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at card
  have symm : ∀ n, h (-n) = h n := by
    obtain ⟨g, symm, suppg, -, le⟩ := exists_symm_part cF hF ne hW pos hD supp
    obtain rfl : g = h := by_contra fun h => (best g suppg h).not_ge le
    exact symm
  rw [← alternates_cosine_iff hF pos symm supp]
  refine ChebyshevApproximation.alternates_of_forall_maxError_le (isCompact_cosine cF)
    (by rwa [encard_cosine hF]) (continuousOn_comp_freq hF hW)
    (fun x hx => (pos_freq hF pos x hx).le) (continuousOn_comp_freq hF hD) (degree_cosPoly L h)
    fun Q hQ => ?_
  obtain ⟨g, symmg, suppg, rfl⟩ := exists_cosPoly_eq hQ
  rw [maxError_eq_maxFilterError hF pos symm supp, maxError_eq_maxFilterError hF pos symmg suppg]
  rcases eq_or_ne g h with rfl | ne
  · exact le_rfl
  · exact (best g suppg ne).le

/-- **The best filter exists and is symmetric.** There is a symmetric filter that is better than
every other real filter with coefficients from `-L` to `L`, and its error alternates at `L + 2`
frequencies. -/
theorem exists_errorAlternates (cF : IsCompact F) (hF : F ⊆ Set.Icc 0 (1 / 2))
    (card : (L + 2 : ℕ) ≤ F.encard) (hW : ContinuousOn W F) (pos : ∀ f ∈ F, 0 < W f)
    (hD : ContinuousOn D F) :
    ∃ h : ℤ → ℝ, (∀ n, h (-n) = h n) ∧ (∀ n : ℤ, L < |n| → h n = 0) ∧
      ErrorAlternates F W D h (L + 1) ∧ ∀ g : ℤ → ℝ, (∀ n : ℤ, L < |n| → g n = 0) → g ≠ h →
        maxFilterError F W D h < maxFilterError F W D g := by
  obtain ⟨P, ⟨hP, alt⟩, -⟩ := ChebyshevApproximation.existsUnique_alternates (isCompact_cosine cF)
    (by rwa [encard_cosine hF]) (continuousOn_comp_freq hF hW) (pos_freq hF pos)
    (continuousOn_comp_freq hF hD)
  obtain ⟨h, symm, supp, rfl⟩ := exists_cosPoly_eq hP
  have alt := (alternates_cosine_iff hF pos symm supp).mp alt
  exact ⟨h, symm, supp, alt,
    (errorAlternates_iff_forall_maxFilterError_lt cF hF card hW pos hD supp).mp alt⟩

end Cslib.DiscreteTime
