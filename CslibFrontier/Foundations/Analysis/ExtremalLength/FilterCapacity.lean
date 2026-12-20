/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.LandenCertificate
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.RingTheory.Polynomial.Content

/-!
# From a filter specification to two-slit capacities

A real-rational transfer function `H = P / Q` meets a two-band **gain specification** if its
squared gain `G(ω) = |P(i ω)|² / |Q(i ω)|²` satisfies `c / L ≤ G ≤ c` on the passband `[0, ω_p]`
and `G ≤ c / M` on the stopband `[ω_s, ∞)`, for a reference level `c > 0`, a passband ratio
`L = 1 + ε²` and a stopband ratio `M = A²` (`Cslib.ForMathlib.Complex.MeetsGainSpec`). The
reference level is explicit and must bound the gain throughout the passband. The DC gain can serve
as the reference when it bounds the gain on that band.

**The reduction** (`Cslib.ForMathlib.Complex.twoSlitCap_le_mul_of_meetsGainSpec`, Lemma 1 of the
proof of #10482, milestone 6). In the variable `x = (ω / ω_s) ²`, the function
`u = (c / G - 1) / (M - 1)` is a real-rational function of degree at most
`d = max (deg P) (deg Q)`. It maps the passband `[0, (ω_p / ω_s) ²]` into
`[0, (L - 1) / (M - 1)]` and the stopband `[1, ∞]` into `[1, ∞]`, so the pull-back lemma
`Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational` gives

  `twoSlitCap ((ω_p / ω_s) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1))`.

**The filter theorem** (`Cslib.ForMathlib.Complex.lt_max_natDegree_of_filterCertOk`) refutes this
inequality with a Landen certificate (`Complex.not_twoSlitCap_le_mul`): if the Boolean check
`filterCertOk` holds for rational band edges, a rational upper bound `e2 ≥ L - 1` and a rational
lower bound `a2 ≤ M`, then every `P / Q` meeting the specification has
`max (deg P) (deg Q) > d`. The check is decidable by the kernel, so one `decide` call can rule out
degrees at most `d` for a concrete specification.

## Main definitions

* `Cslib.ForMathlib.Polynomial.magSq P`: the real polynomial with
  `(magSq P).eval (ω ^ 2) = ‖P (i ω)‖ ^ 2`.
* `Cslib.ForMathlib.Polynomial.gainSq P Q ω`: the squared gain `‖P (i ω)‖ ^ 2 / ‖Q (i ω)‖ ^ 2`.
* `Cslib.ForMathlib.Complex.MeetsGainSpec`: the two-band gain specification.
* `Cslib.ForMathlib.Complex.filterCertOk`: the check, with a `Complex.LandenCert` certificate.

## Main results

* `Cslib.ForMathlib.Polynomial.tendsto_eval_div_cocompact`: a rational function whose values at
  large positive reals lie in a closed set `F` tends to `F` or to `∞` at `∞`.
* `Cslib.ForMathlib.Complex.twoSlitCap_le_mul_of_eval_div`: a real-rational function of degree at
  most `d` mapping the plates of one two-slit ring into those of another compares their capacities.
* `Cslib.ForMathlib.Complex.twoSlitCap_le_mul_of_meetsGainSpec`: the reduction of a filter to
  two-slit rings.
* `Cslib.ForMathlib.Complex.MeetsGainSpec.natDegree_le`: a filter meeting the specification has
  `deg P ≤ deg Q`.
* `Cslib.ForMathlib.Complex.lt_max_natDegree_of_filterCertOk`: the certified lower bound on the
  filter degree.

## Implementation notes

The comparison composes the mapping of Lemma 1 in the [filter-order note][filter-order-note]
with the existing capacity pull-back. The note also explains how to adjust the reference and
ratios for a two-sided tolerance about DC. `Cslib.ForMathlib.Complex.condenserCap` is a variant of
[Dubinin2014], §1.2, p. 6, over arbitrary sets.

`|P(i ω)|²` is a polynomial in `ω ²` because `P` has real coefficients: `P(s) P(-s)` is even, so it
is `R(s ²)` for `R = contract 2 (P(X) P(-X))`, and `|P(i ω)|² = P(i ω) P(-i ω) = R(-ω ²)`.
`Cslib.ForMathlib.Polynomial.magSq P` is `R(-X)`, of degree at most `deg P`.

The numerator and denominator of `u` may have common zeros (for `H = (s - 1) / (s + 1)` the gain is
constant), and the pull-back lemma needs coprime ones. They are divided by their `gcd` over `ℂ`.
No common zero lies on the plates, because there `|Q(i ω)|² ≠ 0`, so the reduced function agrees
with `u` on both plates.

`Q(i ω) ≠ 0` on both bands is part of the specification: with Lean's `x / 0 = 0`, a pole of `H` in
the stopband would otherwise read as `G = 0` and satisfy the stopband bound.

[filter-order-note]: https://github.com/cslib-community/cslib-frontier/issues/10482#issuecomment-7417730451
-/

public section

open Set Filter Topology Polynomial
open scoped ENNReal ComplexConjugate

namespace Cslib.ForMathlib.Polynomial

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  rw [← neg_one_mul, ← C_1, ← C_neg, comp_C_mul_X_coeff, mul_comm]

/-- `P(X) P(-X)` is even, so it is the expansion of its contraction by `2`. -/
private theorem expand_contract_mul_comp_neg_X (P : ℝ[X]) :
    expand ℝ 2 (contract 2 (P * P.comp (-X))) = P * P.comp (-X) := by
  set R := P * P.comp (-X)
  have hR : R.comp (-X) = R := by
    simp only [R, mul_comp, comp_neg_X_comp_neg_X, mul_comm]
  ext n
  rw [coeff_expand two_pos, coeff_contract two_ne_zero]
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · have h' := coeff_comp_neg_X R n
    rw [hR, Odd.neg_one_pow (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h))] at h'
    linarith

/-- The **squared-magnitude polynomial** of a real polynomial `P`: the real polynomial with
`(magSq P).eval (ω ^ 2) = ‖P (i ω)‖ ^ 2` (`Cslib.ForMathlib.Polynomial.eval_magSq`). It is `R(-X)`,
where `R(s ^ 2) = P(s) P(-s)`. -/
noncomputable def magSq (P : ℝ[X]) : ℝ[X] := (contract 2 (P * P.comp (-X))).comp (-X)

/-- `magSq P` has degree at most that of `P`. -/
theorem natDegree_magSq_le (P : ℝ[X]) : (magSq P).natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [natDegree_neg, natDegree_X, mul_one, natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_contract two_ne_zero]
  refine coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt ?_)
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have : P.natDegree < n := by exact_mod_cast hn
  omega

/-- **The squared magnitude at `i ω`.** `(magSq P).eval (ω ^ 2) = ‖P (i ω)‖ ^ 2`. -/
theorem eval_magSq (P : ℝ[X]) (ω : ℝ) :
    (magSq P).eval (ω ^ 2) = ‖aeval ((ω : ℂ) * Complex.I) P‖ ^ 2 := by
  set z := (ω : ℂ) * Complex.I
  apply Complex.ofReal_injective
  have hconj : conj z = -z := by simp [z]
  calc (((magSq P).eval (ω ^ 2) : ℝ) : ℂ) = aeval (z ^ 2) (contract 2 (P * P.comp (-X))) := by
        have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (ω ^ 2) (magSq P)
        rw [Complex.coe_algebraMap] at h
        rw [← h, magSq, aeval_comp]
        simp [z, mul_pow]
    _ = aeval z P * conj (aeval z P) := by
        rw [← expand_aeval, expand_contract_mul_comp_neg_X, map_mul, aeval_comp, ← aeval_conj,
          hconj]
        simp
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The **squared gain** `‖P (i ω)‖ ^ 2 / ‖Q (i ω)‖ ^ 2` of the real-rational transfer function
`P / Q` at the angular frequency `ω`. Lean division gives zero at a denominator root. -/
@[expose] noncomputable def gainSq (P Q : ℝ[X]) (ω : ℝ) : ℝ :=
  ‖aeval ((ω : ℂ) * Complex.I) P‖ ^ 2 / ‖aeval ((ω : ℂ) * Complex.I) Q‖ ^ 2

open Bornology in
/-- **A rational function at `∞`.** If `q ≠ 0` and `p x / q x` lies in the closed set `F` for all
large reals `x` off the zeros of `q`, then `p z / q z` tends to `F` or to `∞` as `z → ∞` in `ℂ`.
A higher-degree numerator gives divergence. In the other cases the limit is finite, and the
restriction to the positive real axis puts it in `F`. -/
theorem tendsto_eval_div_cocompact {p q : ℂ[X]} (hq : q ≠ 0) {F : Set ℂ} (hF : IsClosed F)
    (h : ∀ᶠ x : ℝ in atTop, q.eval (x : ℂ) ≠ 0 → p.eval (x : ℂ) / q.eval (x : ℂ) ∈ F) :
    Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ) := by
  have finiteLimit (L : ℂ) (hlim : Tendsto (fun z => p.eval z / q.eval z) (cobounded ℂ) (𝓝 L)) :
      Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ) := by
    rw [Metric.cobounded_eq_cocompact] at hlim
    have hreal : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa [Complex.norm_real] using tendsto_abs_atTop_atTop
    have hq' := (eventually_eval_ne_zero_cofinite hq).filter_mono
      (cocompact_le_cofinite (X := ℂ))
    have hL := hF.mem_of_tendsto (hlim.comp hreal) (by
      filter_upwards [h, hreal.eventually hq'] with x hx hx' using hx hx')
    exact hlim.mono_right ((nhds_le_nhdsSet hL).trans le_sup_left)
  rcases lt_trichotomy p.degree q.degree with hlt | heq | hgt
  · exact finiteLimit 0 (isLittleO_cobounded_of_degree_lt hlt).tendsto_div_nhds_zero
  · apply finiteLimit (p.leadingCoeff / q.leadingCoeff)
    have hn := le_antisymm (natDegree_le_natDegree heq.le) (natDegree_le_natDegree heq.ge)
    refine (isEquivalent_cobounded_leading_monomial.div
      isEquivalent_cobounded_leading_monomial).symm.tendsto_nhds ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [le_cofinite_iff_eventually_ne.mp (le_cofinite (α := ℂ)) 0] with z hz
    rw [Pi.div_apply, hn, mul_div_mul_right _ _ (pow_ne_zero _ hz)]
  · have hp := ne_zero_of_degree_gt hgt
    have hdiv := (isLittleO_cobounded_of_degree_lt hgt).tendsto_div_nhds_zero
    have hq' := (eventually_eval_ne_zero_cofinite hq).filter_mono (le_cofinite (α := ℂ))
    have hp' := (eventually_eval_ne_zero_cofinite hp).filter_mono (le_cofinite (α := ℂ))
    have hzero : Tendsto (fun z => q.eval z / p.eval z) (cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdiv, hq'.mp (hp'.mono fun z hpz hqz => div_ne_zero hqz hpz)⟩
    have hinv := tendsto_inv₀_nhdsNE_zero.comp hzero
    simp only [Function.comp_def, inv_div, Metric.cobounded_eq_cocompact] at hinv
    exact hinv.mono_right le_sup_right

end Cslib.ForMathlib.Polynomial

open Complex Cslib.ForMathlib.Polynomial

namespace Cslib.ForMathlib.Complex

/-- Dividing two real polynomials by their `gcd` over `ℂ`: the reduced pair has no common zero and
agrees with `N / D` at each real point where `N` or `D` does not vanish. -/
private theorem exists_reduced {N D : ℝ[X]} (hD : D ≠ 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ p.natDegree ≤ N.natDegree ∧ q.natDegree ≤ D.natDegree ∧
      (∀ z, q.eval z = 0 → p.eval z ≠ 0) ∧ ∀ x : ℝ, (N.eval x ≠ 0 ∨ D.eval x ≠ 0) →
        (q.eval (x : ℂ) = 0 ↔ D.eval x = 0) ∧
          p.eval (x : ℂ) / q.eval (x : ℂ) = ((N.eval x / D.eval x : ℝ) : ℂ) := by
  set Nc := N.map ofRealHom
  set Dc := D.map ofRealHom
  have hDc : Dc ≠ 0 := (Polynomial.map_ne_zero_iff ofRealHom.injective).mpr hD
  set g := gcd Nc Dc
  have hg : g ≠ 0 := gcd_ne_zero_of_right hDc
  have hNg : Nc = g * (Nc / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)).symm
  have hDg : Dc = g * (Dc / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)).symm
  have hev : ∀ (R : ℝ[X]) (x : ℝ), (R.map ofRealHom).eval (x : ℂ) = ((R.eval x : ℝ) : ℂ) :=
    fun R x => by rw [eval_map]; exact eval₂_at_apply ofRealHom x
  refine ⟨Nc / g, Dc / g, right_div_gcd_ne_zero hDc,
    (natDegree_le_natDegree (degree_div_le _ _)).trans natDegree_map_le,
    (natDegree_le_natDegree (degree_div_le _ _)).trans natDegree_map_le, fun z hq => ?_,
    fun x hx => ?_⟩
  · have hz : aeval z (Nc / g) ≠ 0 ∨ aeval z (Dc / g) ≠ 0 :=
      aeval_ne_zero_of_isCoprime (isCoprime_div_gcd_div_gcd (p := Nc) hDc) z
    simpa [aeval_def, hq] using hz
  · have hNx : Nc.eval (x : ℂ) = g.eval (x : ℂ) * (Nc / g).eval (x : ℂ) := by
      rw [← eval_mul, ← hNg]
    have hDx : Dc.eval (x : ℂ) = g.eval (x : ℂ) * (Dc / g).eval (x : ℂ) := by
      rw [← eval_mul, ← hDg]
    rw [hev] at hNx hDx
    have hgx : g.eval (x : ℂ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul, ofReal_eq_zero] at hNx hDx
      rcases hx with hx | hx
      · exact hx hNx
      · exact hx hDx
    refine ⟨?_, ?_⟩
    · rw [← ofReal_eq_zero, hDx, mul_eq_zero, or_iff_right hgx]
    · rw [ofReal_div, hNx, hDx, mul_div_mul_left _ _ hgx]

/-- **A real-rational map of two-slit rings.** Let `N` and `D` be real polynomials of degree at
most `d`. If `N / D` maps `[0, s]` into `[0, s']` (with no zero of `D` there, which entails
`D ≠ 0` since `0 ≤ s`), maps `[1, ∞)` into `[1, ∞]` (`D x = 0` being allowed only where
`N x ≠ 0`), and `s' < 1`, then `twoSlitCap s ≤ d * twoSlitCap s'`. The common zeros of `N` and
`D` are cancelled over `ℂ`; the behaviour at `∞` follows from that on `[1, ∞)`
(`Cslib.ForMathlib.Polynomial.tendsto_eval_div_cocompact`). -/
theorem twoSlitCap_le_mul_of_eval_div {N D : ℝ[X]} {d : ℕ} {s s' : ℝ}
    (hN : N.natDegree ≤ d) (hDd : D.natDegree ≤ d) (hs : 0 ≤ s) (hs' : s' < 1)
    (hE : ∀ x ∈ Icc 0 s, D.eval x ≠ 0 ∧ N.eval x / D.eval x ∈ Icc 0 s')
    (hF : ∀ x, 1 ≤ x → D.eval x ≠ 0 → 1 ≤ N.eval x / D.eval x)
    (hpole : ∀ x, 1 ≤ x → D.eval x = 0 → N.eval x ≠ 0) :
    twoSlitCap s ≤ d * twoSlitCap s' := by
  have hD : D ≠ 0 := fun h0 => (hE 0 ⟨le_rfl, hs⟩).1 (by simp [h0])
  obtain ⟨p, q, hq0, hpN, hqD, hpq, hval⟩ := exists_reduced (N := N) hD
  have hval' : ∀ x : ℝ, 1 ≤ x → (q.eval (x : ℂ) = 0 ↔ D.eval x = 0) ∧
      (D.eval x ≠ 0 → p.eval (x : ℂ) / q.eval (x : ℂ) = ((N.eval x / D.eval x : ℝ) : ℂ)) :=
    fun x hx => by
      by_cases hDx : D.eval x = 0
      · exact ⟨(hval x (Or.inl (hpole x hx hDx))).1, fun h => absurd hDx h⟩
      · exact ⟨(hval x (Or.inr hDx)).1, fun _ => (hval x (Or.inr hDx)).2⟩
  -- a constant cannot map `0` into `[0, s']` and `1` into `[1, ∞)`
  have hd : d ≠ 0 := by
    rintro rfl
    have hN0 := eq_C_of_natDegree_le_zero hN
    have hD0 := eq_C_of_natDegree_le_zero hDd
    have hc : D.coeff 0 ≠ 0 := fun h => hD (by rw [hD0, h, C_0])
    have h0 := (hE 0 ⟨le_rfl, hs⟩).2.2
    have h1 := hF 1 le_rfl (by rw [hD0, eval_C]; exact hc)
    rw [hN0, hD0, eval_C, eval_C] at h0 h1
    linarith
  have hmul := condenserCap_le_mul_of_rational (E := ((↑) : ℝ → ℂ) '' Icc 0 s')
    (F := ((↑) : ℝ → ℂ) '' Ici 1) (E' := ((↑) : ℝ → ℂ) '' Icc 0 s)
    (F' := ((↑) : ℝ → ℂ) '' Ici 1) hd (hpN.trans hN) (hqD.trans hDd) hpq ?_ ?_ ?_
  · exact hmul
  · rintro _ ⟨x, hx, rfl⟩
    have h := hval x (Or.inr (hE x hx).1)
    exact ⟨fun h0 => (hE x hx).1 (h.1.mp h0), h.2 ▸ mem_image_of_mem _ (hE x hx).2⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hDx : D.eval x = 0
    · exact Or.inl ((hval' x hx).1.mpr hDx)
    · exact Or.inr ((hval' x hx).2 hDx ▸ mem_image_of_mem _ (hF x hx hDx))
  · refine tendsto_eval_div_cocompact hq0
      (isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx hqx
    have hDx : D.eval x ≠ 0 := fun h => hqx ((hval' x hx).1.mpr h)
    exact (hval' x hx).2 hDx ▸ mem_image_of_mem _ (hF x hx hDx)

/-- A real-rational transfer function `P / Q` meets the **two-band gain specification** with
passband `[0, wp]`, stopband `[ws, ∞)`, passband ratio `L` and stopband ratio `M` about the
reference level `c`: `Q (i ω) ≠ 0` on both bands, `c / L ≤ G ω ≤ c` on the passband and
`G ω ≤ c / M` on the stopband, for the squared gain `G = gainSq P Q`. In decibels, a ripple of
`r` dB and an attenuation of `a` dB are `L = 10 ^ (r / 10)` and `M = 10 ^ (a / 10)`. -/
structure MeetsGainSpec (P Q : ℝ[X]) (wp ws L M c : ℝ) : Prop where
  /-- On the passband, `H` has no pole and `c / L ≤ G ≤ c`. -/
  pass : ∀ ω ∈ Icc 0 wp, aeval ((ω : ℂ) * I) Q ≠ 0 ∧ c / L ≤ gainSq P Q ω ∧ gainSq P Q ω ≤ c
  /-- On the stopband, `H` has no pole and `G ≤ c / M`. -/
  stop : ∀ ω ∈ Ici ws, aeval ((ω : ℂ) * I) Q ≠ 0 ∧ gainSq P Q ω ≤ c / M

/-- A specification with a nonempty passband has passband ratio `L ≥ 1`. -/
theorem MeetsGainSpec.one_le {P Q : ℝ[X]} {wp ws L M c : ℝ} (h : MeetsGainSpec P Q wp ws L M c)
    (hc : 0 < c) (hwp : 0 ≤ wp) (hL : 0 < L) : 1 ≤ L := by
  obtain ⟨-, h1, h2⟩ := h.pass 0 ⟨le_rfl, hwp⟩
  have := h1.trans h2
  rwa [div_le_iff₀ hL, le_mul_iff_one_le_right hc] at this

/-- A gain specification implies every weaker one: with a passband `[0, wp'] ⊆ [0, wp]`, a stopband
`[ws', ∞) ⊆ [ws, ∞)`, a passband ratio `L' ≥ L` and a stopband ratio `0 < M' ≤ M`. -/
theorem MeetsGainSpec.mono {P Q : ℝ[X]} {wp ws L M c wp' ws' L' M' : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) (hwp : wp' ≤ wp) (hws : ws ≤ ws') (hL : 0 < L)
    (hLL : L ≤ L') (hM : 0 < M') (hMM : M' ≤ M) : MeetsGainSpec P Q wp' ws' L' M' c := by
  have hc : 0 ≤ c := by
    have h0 : 0 ≤ gainSq P Q ws := by rw [gainSq]; positivity
    have := h0.trans (h.stop ws (mem_Ici.mpr le_rfl)).2
    rwa [le_div_iff₀ (hM.trans_le hMM), zero_mul] at this
  refine ⟨fun ω hω => ?_, fun ω hω => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.pass ω ⟨hω.1, hω.2.trans hwp⟩
    exact ⟨h0, (div_le_div_of_nonneg_left hc hL hLL).trans h1, h2⟩
  · obtain ⟨h0, h1⟩ := h.stop ω (mem_Ici.mpr (hws.trans hω))
    exact ⟨h0, h1.trans (div_le_div_of_nonneg_left hc hM hMM)⟩

/-- The gain specification in the variable `y = (ω / ws) ^ 2`, for `A` and `B` the squared
magnitudes of `P` and `Q` at `ω = ws √y`. -/
private theorem MeetsGainSpec.bands {P Q : ℝ[X]} {wp ws L M c : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) (hwp : 0 ≤ wp) (hws : 0 < ws) :
    let A := (magSq P).comp (C (ws ^ 2) * X)
    let B := (magSq Q).comp (C (ws ^ 2) * X)
    (∀ y ∈ Icc 0 ((wp / ws) ^ 2),
      0 < B.eval y ∧ c / L ≤ A.eval y / B.eval y ∧ A.eval y / B.eval y ≤ c) ∧
    (∀ y, 1 ≤ y → 0 < B.eval y ∧ A.eval y / B.eval y ≤ c / M) ∧ ∀ y, 0 ≤ y → 0 ≤ A.eval y := by
  intro A B
  set S : ℝ[X] := C (ws ^ 2) * X
  have hev : ∀ (R : ℝ[X]) (y : ℝ), 0 ≤ y →
      ((magSq R).comp S).eval y = ‖aeval (((ws * √y : ℝ) : ℂ) * I) R‖ ^ 2 := fun R y hy => by
    rw [eval_comp, eval_mul, eval_C, eval_X, ← eval_magSq, mul_pow, Real.sq_sqrt hy]
  have hG : ∀ y, 0 ≤ y → gainSq P Q (ws * √y) = A.eval y / B.eval y := fun y hy => by
    rw [hev P y hy, hev Q y hy, gainSq]
  have hB : ∀ y, 0 ≤ y → aeval (((ws * √y : ℝ) : ℂ) * I) Q ≠ 0 → 0 < B.eval y :=
    fun y hy hQy => by rw [hev Q y hy]; positivity
  have hA : ∀ y, 0 ≤ y → 0 ≤ A.eval y := fun y hy => by rw [hev P y hy]; positivity
  have hpass : ∀ y ∈ Icc 0 ((wp / ws) ^ 2),
      0 < B.eval y ∧ c / L ≤ A.eval y / B.eval y ∧ A.eval y / B.eval y ≤ c := fun y hy => by
    have hω : ws * √y ∈ Icc 0 wp := by
      refine ⟨by positivity, ?_⟩
      have := Real.sqrt_le_sqrt hy.2
      rw [Real.sqrt_sq (div_nonneg hwp hws.le)] at this
      calc ws * √y ≤ ws * (wp / ws) := by gcongr
        _ = wp := by field_simp
    obtain ⟨hQy, h1, h2⟩ := h.pass _ hω
    rw [hG y hy.1] at h1 h2
    exact ⟨hB y hy.1 hQy, h1, h2⟩
  have hstop : ∀ y, 1 ≤ y → 0 < B.eval y ∧ A.eval y / B.eval y ≤ c / M := fun y hy => by
    have hω : ws * √y ∈ Ici ws :=
      le_mul_of_one_le_right hws.le (Real.one_le_sqrt.mpr hy)
    obtain ⟨hQy, h1⟩ := h.stop _ hω
    rw [hG y (by linarith)] at h1
    exact ⟨hB y (by linarith) hQy, h1⟩
  exact ⟨hpass, hstop, hA⟩

open Bornology in
/-- **A filter meeting the gain specification is proper**: `deg P ≤ deg Q`. The stopband bound
`G ω ≤ c / M` holds for all large `ω`, while `G ω → ∞` if `deg P > deg Q`. -/
theorem MeetsGainSpec.natDegree_le {P Q : ℝ[X]} {wp ws L M c : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) : P.natDegree ≤ Q.natDegree := by
  by_contra hlt
  rw [not_le] at hlt
  have hev (R : ℝ[X]) (z : ℂ) :
      ((R.map (algebraMap ℝ ℂ)).comp (C I * X)).eval z = aeval ((z : ℂ) * I) R := by
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_map_algebraMap, mul_comm]
  have hdeg (R : ℝ[X]) : ((R.map (algebraMap ℝ ℂ)).comp (C I * X)).natDegree = R.natDegree := by
    rw [natDegree_comp, natDegree_map, natDegree_C_mul_X _ I_ne_zero, mul_one]
  have hp : (P.map (algebraMap ℝ ℂ)).comp (C I * X) ≠ 0 := fun h0 => by
    have := hdeg P
    rw [h0, natDegree_zero] at this
    omega
  set p := (P.map (algebraMap ℝ ℂ)).comp (C I * X) with hpd
  set q := (Q.map (algebraMap ℝ ℂ)).comp (C I * X) with hqd
  have hreal : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [Complex.norm_real] using tendsto_abs_atTop_atTop
  have hlim := (((isLittleO_cobounded_of_degree_lt (P := q) (Q := p)
    (degree_lt_degree (by rw [hdeg, hdeg]; exact hlt))).tendsto_div_nhds_zero.comp
      hreal).norm.pow 2).const_mul (c / M)
  rw [norm_zero, zero_pow two_ne_zero, mul_zero] at hlim
  have hp' := (eventually_eval_ne_zero_cofinite hp).filter_mono (le_cofinite (α := ℂ))
  obtain ⟨x, hx1, hx2, hx3⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    ((eventually_ge_atTop ws).and (hreal.eventually hp'))).exists
  obtain ⟨hQx, hG⟩ := h.stop x hx2
  simp only [Function.comp_apply, hpd, hqd, hev, norm_div, div_pow] at hx1 hx3
  rw [gainSq, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hQx) 2)] at hG
  rw [← mul_div_assoc, div_lt_one (pow_pos (norm_pos_iff.mpr hx3) 2)] at hx1
  linarith

/-- **The reduction of a filter to two-slit rings** (Lemma 1 of the proof for #10482,
milestone 6). If `P / Q` meets the gain specification with reference level `c > 0`, passband edge
`0 ≤ wp`, and ratios `0 < L < M` (which entail `0 < ws` and `deg P ≤ deg Q`), and `Q` has degree
at most `d`, then `twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1))`. The map is
`u = (c / G - 1) / (M - 1)` in the variable `x = (ω / ws) ^ 2`. -/
theorem twoSlitCap_le_mul_of_meetsGainSpec {P Q : ℝ[X]} {wp ws L M c : ℝ} {d : ℕ}
    (h : MeetsGainSpec P Q wp ws L M c) (hc : 0 < c) (hwp : 0 ≤ wp) (hL : 0 < L)
    (hLM : L < M) (hQ : Q.natDegree ≤ d) :
    twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1)) := by
  have hws : 0 < ws := by
    by_contra hle
    rw [not_lt] at hle
    have hp0 := (h.pass 0 ⟨le_rfl, hwp⟩).2.1
    have hs0 := (h.stop 0 (mem_Ici.mpr hle)).2
    have hdiv : c / M < c / L := div_lt_div_of_pos_left hc hL hLM
    linarith
  have hP : P.natDegree ≤ d := h.natDegree_le.trans hQ
  have hL1 := h.one_le hc hwp hL
  have hM1 : 0 < M - 1 := by linarith
  obtain ⟨hpass, hstop, hA⟩ := h.bands hwp hws
  set S : ℝ[X] := C (ws ^ 2) * X
  set A := (magSq P).comp S
  set B := (magSq Q).comp S
  have : (magSq P).natDegree ≤ d := (natDegree_magSq_le P).trans hP
  have : (magSq Q).natDegree ≤ d := (natDegree_magSq_le Q).trans hQ
  refine twoSlitCap_le_mul_of_eval_div (N := C c * B - A) (D := C (M - 1) * A)
    (by nat_degree) (by nat_degree) (by positivity)
    ((div_lt_one hM1).mpr (by linarith)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hB0, h1, h2⟩ := hpass y hy
    have hA0 : 0 < A.eval y := by
      have := (div_pos hc hL).trans_le h1
      exact (div_pos_iff_of_pos_right hB0).mp this
    rw [div_le_div_iff₀ hL hB0] at h1
    rw [div_le_iff₀ hB0] at h2
    simp only [eval_sub, eval_mul, eval_C]
    refine ⟨by positivity, div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_div_iff₀ (by positivity) hM1]
    nlinarith
  · intro y hy hD
    obtain ⟨hB0, h1⟩ := hstop y hy
    simp only [eval_sub, eval_mul, eval_C] at hD ⊢
    have hA0 : 0 < A.eval y :=
      lt_of_le_of_ne (hA y (by linarith)) (fun h => hD (by rw [← h, mul_zero]))
    rw [div_le_div_iff₀ hB0 (by linarith)] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · intro y hy hD h0
    simp only [eval_sub, eval_mul, eval_C, mul_eq_zero, hM1.ne', false_or] at hD h0
    rw [hD, sub_zero] at h0
    exact (mul_pos hc (hstop y hy).1).ne' h0

/-- **The filter certificate check.** For rational band edges `wp`, `ws`, a rational upper bound
`e2` on the passband ratio minus one and a rational lower bound `a2` on the stopband ratio, it
checks `0 ≤ wp`, `0 < ws`, `0 ≤ e2 < a2 - 1`, and the Landen certificate refuting
`twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap (e2 / (a2 - 1))`. -/
@[expose] def filterCertOk (wp ws e2 a2 : ℚ) (d : ℕ) (cert : LandenCert) : Bool :=
  decide (0 ≤ wp) && decide (0 < ws) && decide (0 ≤ e2) && decide (e2 < a2 - 1) &&
    landenCertOk ((wp / ws) ^ 2) (e2 / (a2 - 1)) d cert

/-- **The certified lower bound on the order of a filter.** If `filterCertOk wp ws e2 a2 d cert`
holds, then every real-rational `P / Q` meeting the gain specification with passband `[0, wp]`,
stopband `[ws, ∞)`, a reference level `c > 0`, a passband ratio `0 < L ≤ 1 + e2` and a stopband
ratio `M ≥ a2` has `max (deg P) (deg Q) > d`. -/
theorem lt_max_natDegree_of_filterCertOk {P Q : ℝ[X]} {wp ws e2 a2 : ℚ} {L M c : ℝ} {d : ℕ}
    {cert : LandenCert} (hcert : filterCertOk wp ws e2 a2 d cert = true)
    (h : MeetsGainSpec P Q wp ws L M c) (hc : 0 < c) (hL : 0 < L) (hLe : L ≤ 1 + e2)
    (hM : a2 ≤ M) : d < max P.natDegree Q.natDegree := by
  simp only [filterCertOk, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨hwp, _⟩, he0⟩, hea⟩, hok⟩ := hcert
  have hwp' : (0 : ℝ) ≤ wp := by exact_mod_cast hwp
  have hea' : (e2 : ℝ) < a2 - 1 := by exact_mod_cast hea
  have hL1 := h.one_le hc hwp' hL
  by_contra hle
  rw [not_lt] at hle
  have hcap := twoSlitCap_le_mul_of_meetsGainSpec h hc hwp' hL (by linarith)
    (le_of_max_le_right hle)
  refine not_twoSlitCap_le_mul hok ?_
  have hmono : (L - 1) / (M - 1) ≤ (e2 : ℝ) / (a2 - 1) := by
    calc (L - 1) / (M - 1) ≤ (L - 1) / (a2 - 1) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      _ ≤ e2 / (a2 - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  push_cast
  exact hcap.trans (by gcongr; exact twoSlitCap_mono hmono)

end Cslib.ForMathlib.Complex
