/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic

import CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational and Meromorphic Dominant-Pole Transfer Theorems

This module formalizes subtracted-singularities coefficient bounds, holomorphic-quotient transfer,
and the univariate supercritical sequence schema, following `[FlajoletSedgewick2009, Section IV.5.2
(pp. 258–259), Section IV.6 (pp. 266–267), and Section V.2.2 (pp. 294–295)]`:

* **Subtracted-singularities coefficient bound** (a step toward `[FlajoletSedgewick2009,
  Section IV.5.2, Theorem IV.10 Proof (i) "Subtracted singularities", Eq. (29)–(31), pp. 258–259]`;
  full `MeromorphicOn` Theorem IV.10 remains open under `#18163`):
  `Cslib.Combinatorics.Analytic.coeff_sub_principalPart_isBigO_of_diffContOnCl` proves the
  subtracted-singularities coefficient bound `p.coeff n - ∑_{i ∈ s} (∑_{j < m i} c i j *
  C(n + j, j)) * (ρ i)⁻¹ ^ n = O(r⁻¹ ^ n)` given an explicit polar principal-part decomposition
  whose remainder extends to `DiffContOnCl ℂ g (Metric.ball 0 r)`. Using the negative-binomial
  building block `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_div_one_sub_div_pow`,
  `Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isBigO` specializes this to a
  holomorphic quotient `A / B` at a simple zero `ρ` of `B`.
* **Supercritical sequence schema** (`[FlajoletSedgewick2009, Section V.2.2, Definition V.1 &
  Theorem V.1, pp. 294–295]`):
  `Cslib.Combinatorics.Analytic.supercritical_seq_isBigO` and the `r`-free first-order equivalence
  `Cslib.Combinatorics.Analytic.supercritical_seq_isEquivalent` formalize the univariate
  coefficient asymptotic `[z^n] (1 - G(z))⁻¹ = (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n + O(r⁻¹ ^ n)` (for some
  `r ∈ (ρ, R')`) without requiring `G(0) = 0` and taking the positive root `ρ ∈ (0, R')` of
  `G(ρ) = 1` as input; the bivariate mean/variance estimates of Theorem V.1 (pp. 294–295) are not
  formalized here. The explicit-radius variant is
  `Cslib.Combinatorics.Analytic.supercritical_seq_isBigO_of_ne_one`. The aperiodic theorems assume
  the support-gcd condition `gcd {n | g n ≠ 0} = 1` (`∀ ζ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) →
  ζ = 1`, `[FlajoletSedgewick2009, Section V.2.2, Definition V.1, p. 294]`). Because
  `gcd (Supp G) ∣ gcd (Supp G - Supp G)`, this condition is strictly weaker than the
  shift-aperiodicity `gcd (Supp - Supp) = 1` of the Daffodil Lemma (`[FlajoletSedgewick2009,
  Section IV.6, Definition IV.5 & Lemma IV.1, pp. 266–267]`), and yields the correspondingly weaker
  conclusion `G z ≠ 1` on `Metric.closedBall 0 ρ \ {ρ}` rather than Lemma IV.1's strict modulus
  bound `‖G z‖ < G ‖z‖`.

Concrete combinatorial applications (ordered Bell / surjection EGF and derangement EGF) are
separated into the leaf module
`CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicApplications`.

## Main results

* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_div_one_sub_div_pow`: Taylor expansion
  of `1 / (1 - z / ρ) ^ (m + 1)` on the disk of radius `‖ρ‖`.
* `Cslib.Combinatorics.Analytic.coeff_sub_principalPart_isBigO_of_diffContOnCl`:
  subtracted-singularities `O(r⁻¹ ^ n)` bound for a finite family of poles of arbitrary orders
  given a holomorphic remainder `DiffContOnCl ℂ g (Metric.ball 0 r)`.
* `Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isBigO`: `O(r⁻¹ ^ n)` transfer for a
  holomorphic quotient `A / B` with a simple zero `ρ` of `B` and no other zeros in
  `Metric.closedBall 0 r`.
* `Cslib.Combinatorics.Analytic.supercritical_seq_isBigO_of_ne_one`: `O(r⁻¹ ^ n)` transfer for
  `(1 - G(z))⁻¹` given an explicit zero-free radius `0 < r < R'`.
* `Cslib.Combinatorics.Analytic.supercritical_seq_isBigO`: aperiodic supercritical sequence
  transfer for `(1 - G(z))⁻¹`, deriving `deriv G ρ ≠ 0` and a zero-free radius `r ∈ (ρ, R')`.
* `Cslib.Combinatorics.Analytic.supercritical_seq_isEquivalent`: `r`-free asymptotic equivalence
  `p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n` for an aperiodic supercritical sequence.

## References

* `[FlajoletSedgewick2009, Section IV.5.2, Theorem IV.10 Proof (i) (pp. 258–259); Section IV.6,
  Definition IV.5 & Lemma IV.1 (pp. 266–267); Section V.2.2, Definition V.1 & Theorem V.1
  (pp. 294–295)]`
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal

namespace Cslib.Combinatorics.Analytic

section PoleExpansion

/-- Negative-binomial power series expansion of `1 / (1 - z / ρ) ^ (m + 1)` centered at `0` on
the open disk of radius `‖ρ‖`. -/
theorem hasFPowerSeriesOnBall_one_div_one_sub_div_pow (m : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => 1 / (1 - z / ρ) ^ (m + 1))
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n + m).choose m : ℂ) * ρ⁻¹ ^ n)
      0 ‖ρ‖ₑ := by
  have hbase := (Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero m hρ).const_smul
    (c := ρ ^ (m + 1))
  have hseries : ρ ^ (m + 1) • FormalMultilinearSeries.ofScalars ℂ
        (fun n => (ρ ^ (n + m + 1))⁻¹ * ((m + n).choose m : ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ fun n => ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by
    ext n
    rw [FormalMultilinearSeries.smul_apply, FormalMultilinearSeries.ofScalars,
      FormalMultilinearSeries.ofScalars, smul_smul, Nat.add_comm m n]
    have hpow : ρ ^ (m + 1) * (ρ ^ (n + m + 1))⁻¹ = ρ⁻¹ ^ n := by
      rw [show n + m + 1 = n + (m + 1) by omega, pow_add ρ n (m + 1), mul_inv, inv_pow]
      field_simp [hρ]
    have hcoeff : ρ ^ (m + 1) * ((ρ ^ (n + m + 1))⁻¹ * ((n + m).choose m : ℂ)) =
        ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by
      calc
        ρ ^ (m + 1) * ((ρ ^ (n + m + 1))⁻¹ * ((n + m).choose m : ℂ))
            = (ρ ^ (m + 1) * (ρ ^ (n + m + 1))⁻¹) * ((n + m).choose m : ℂ) := by ring
        _ = ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by rw [hpow, mul_comm]
    rw [hcoeff]
  rw [hseries] at hbase
  refine hbase.congr fun z _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsub : 1 - z / ρ = (ρ - z) / ρ := by field_simp [hρ]
  rw [hsub, div_pow, one_div_div, mul_one_div]

private lemma hasFPowerSeriesAt_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ} {Q : ι → FormalMultilinearSeries ℂ ℂ ℂ} {x : ℂ}
    (h : ∀ i ∈ s, HasFPowerSeriesAt (F i) (Q i) x) :
    HasFPowerSeriesAt (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, Q i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, constFormalMultilinearSeries_zero] using
      hasFPowerSeriesAt_const (𝕜 := ℂ) (e := x) (c := (0 : ℂ))
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, Pi.add_def] using h1.add h2

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι)
    (Q : ι → FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (∑ i ∈ s, Q i).coeff n = ∑ i ∈ s, (Q i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (Q a n + (∑ i ∈ t, Q i) n) 1 = _
    rw [add_apply, ← FormalMultilinearSeries.coeff, ← FormalMultilinearSeries.coeff, ih]

private lemma hasFPowerSeriesAt_meromorphic_remainder {ι : Type*} (s : Finset ι)
    {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ι → ℂ} {m : ι → ℕ} {c : ι → ℕ → ℂ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hp : HasFPowerSeriesAt f p 0)
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1)) :
    ∃ q : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt g q 0 ∧ ∀ n : ℕ,
      q.coeff n = p.coeff n - ∑ i ∈ s,
        (∑ j ∈ Finset.range (m i), c i j * ((n + j).choose j : ℂ)) * (ρ i)⁻¹ ^ n := by
  let Q : ι → FormalMultilinearSeries ℂ ℂ ℂ := fun i =>
    ∑ j ∈ Finset.range (m i),
      c i j • FormalMultilinearSeries.ofScalars ℂ fun n => ((n + j).choose j : ℂ) * (ρ i)⁻¹ ^ n
  have hP : HasFPowerSeriesAt
      (fun z => ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1))
      (∑ i ∈ s, Q i) 0 := by
    refine hasFPowerSeriesAt_finset_sum s fun i hi => ?_
    refine hasFPowerSeriesAt_finset_sum (Finset.range (m i)) fun j _ => ?_
    have h1 := (hasFPowerSeriesOnBall_one_div_one_sub_div_pow j (hρ i hi)).hasFPowerSeriesAt
    exact (h1.const_smul (c := c i j)).congr (.of_forall fun z => by simp [div_eq_mul_inv])
  refine ⟨p - ∑ i ∈ s, Q i, (hp.sub hP).congr heq.symm, fun n => ?_⟩
  have hsub_coeff : (p - ∑ i ∈ s, Q i).coeff n = p.coeff n - (∑ i ∈ s, Q i).coeff n := by
    change (p n - (∑ i ∈ s, Q i) n) 1 = p n 1 - (∑ i ∈ s, Q i) n 1
    rw [sub_apply]
  rw [hsub_coeff, coeff_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (c i j • FormalMultilinearSeries.ofScalars ℂ
      (fun n => ((n + j).choose j : ℂ) * (ρ i)⁻¹ ^ n) n) 1 = _
  rw [smul_apply, smul_eq_mul, ← FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff_ofScalars, mul_assoc]

end PoleExpansion

section MeromorphicTransfer

private lemma isEquivalent_of_sub_isBigO_pow {a : ℕ → ℂ} {ρ c : ℂ} {r : ℝ}
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hρr : ‖ρ‖ < r)
    (hbig : (fun n : ℕ => a n - c * ρ⁻¹ ^ n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n) :
    a ~[atTop] fun n : ℕ => c * ρ⁻¹ ^ n := by
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hr : 0 < r := hρ_pos.trans hρr
  have hlittle : (fun n : ℕ => (r⁻¹ : ℝ) ^ n) =o[atTop] fun n : ℕ => (‖ρ‖⁻¹ : ℝ) ^ n :=
    isLittleO_pow_pow_of_lt_left (inv_nonneg.mpr hr.le) ((inv_lt_inv₀ hr hρ_pos).mpr hρr)
  have hdom : (fun n : ℕ => (‖ρ‖⁻¹ : ℝ) ^ n) =O[atTop] fun n : ℕ => c * ρ⁻¹ ^ n := by
    refine IsBigO.of_bound ‖c‖⁻¹ (.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_pow, norm_inv,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
  exact (hbig.trans_isLittleO hlittle).trans_isBigO hdom

/-- Subtracted-singularities coefficient bound (a step toward Flajolet–Sedgewick Theorem IV.10,
Proof (i), Eq. (29)–(31), `[FlajoletSedgewick2009, Section IV.5.2, pp. 258–259]`; full
`MeromorphicOn` Theorem IV.10 remains open under `#18163`): subtracting a caller-supplied finite
family of polar principal parts whose remainder extends to `DiffContOnCl ℂ g (ball 0 r)` gives an
`O(r⁻¹ ^ n)` error bound. -/
theorem coeff_sub_principalPart_isBigO_of_diffContOnCl {ι : Type*} (s : Finset ι)
    {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ι → ℂ} {m : ι → ℕ} {c : ι → ℕ → ℂ} {r : ℝ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1)) :
    (fun n : ℕ => p.coeff n - ∑ i ∈ s,
      (∑ j ∈ Finset.range (m i), c i j * ((n + j).choose j : ℂ)) * (ρ i)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  classical
  obtain ⟨q, hq, hcoeff⟩ := hasFPowerSeriesAt_meromorphic_remainder s hρ hp heq
  simpa only [hcoeff] using isBigO_coeff_inv_pow hr hg hq

private lemma meromorphic_simple_pole_isBigO {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ c : ℂ} {r : ℝ} (hρ : ρ ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z => f z - c / (1 - z / ρ)) :
    (fun n : ℕ => p.coeff n - c * ρ⁻¹ ^ n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  simpa using coeff_sub_principalPart_isBigO_of_diffContOnCl ({()} : Finset Unit) (ρ := fun _ => ρ)
    (m := fun _ => 1) (c := fun _ _ => c) (fun _ _ => hρ) hr hp hg (by simpa using heq)

end MeromorphicTransfer

section QuotientTransfer

private lemma exists_diffContOnCl_div_sub_simple_pole {A B : ℂ → ℂ} {ρ : ℂ} {r R' : ℝ}
    (hρ : ρ ≠ 0) (hr : 0 < r) (hρR' : ‖ρ‖ < R') (hrR' : r < R')
    (hA : DifferentiableOn ℂ A (ball 0 R')) (hB : DifferentiableOn ℂ B (ball 0 R'))
    (hBρ : B ρ = 0) (hB'ρ : deriv B ρ ≠ 0)
    (hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → B z ≠ 0) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) ∧
      g =ᶠ[𝓝 0] fun z => A z / B z - (-A ρ / (ρ * deriv B ρ)) / (1 - z / ρ) := by
  have hρ_ball : ρ ∈ ball (0 : ℂ) R' := mem_ball_zero_iff.mpr hρR'
  have hnhds : ball (0 : ℂ) R' ∈ 𝓝 ρ := isOpen_ball.mem_nhds hρ_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R' := closedBall_subset_ball hrR'
  set c : ℂ := -A ρ / (ρ * deriv B ρ)
  set N : ℂ → ℂ := fun z => A z + c * ρ * dslope B ρ z
  have hdB : DifferentiableOn ℂ (dslope B ρ) (ball 0 R') :=
    (Complex.differentiableOn_dslope hnhds).mpr hB
  have hdN : DifferentiableOn ℂ (dslope N ρ) (ball 0 R') :=
    (Complex.differentiableOn_dslope hnhds).mpr (hA.add (hdB.const_mul (c * ρ)))
  have hNρ : N ρ = 0 := by
    simp only [N, dslope_same, c]
    field_simp [hρ, hB'ρ]
    ring
  have hdB_ne : ∀ z ∈ closedBall (0 : ℂ) r, dslope B ρ z ≠ 0 := fun z hz => by
    rcases eq_or_ne z ρ with rfl | hne
    · simpa only [dslope_same] using hB'ρ
    · rw [dslope_of_ne _ hne, slope_def_field, hBρ, sub_zero]
      exact div_ne_zero (hBne z hz hne) (sub_ne_zero.mpr hne)
  have hg_diff : DifferentiableOn ℂ (fun z => dslope N ρ z / dslope B ρ z) (closedBall 0 r) :=
    (hdN.mono hsub).div (hdB.mono hsub) hdB_ne
  refine ⟨fun z => dslope N ρ z / dslope B ρ z,
    hg_diff.diffContOnCl_ball Subset.rfl, ?_⟩
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (min ‖ρ‖ r) :=
    mem_ball_self (lt_min (norm_pos_iff.mpr hρ) hr)
  filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
  have hz_min : ‖z‖ < min ‖ρ‖ r := mem_ball_zero_iff.mp hz
  have hzρ : z ≠ ρ := fun h =>
    lt_irrefl ‖ρ‖ ((h ▸ hz_min).trans_le (min_le_left _ _))
  have hz_closed : z ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.mpr (hz_min.le.trans (min_le_right _ _))
  have hBz : B z ≠ 0 := hBne z hz_closed hzρ
  have h1z : 1 - z / ρ ≠ 0 := by
    have : 1 - z / ρ = -(z - ρ) / ρ := by
      field_simp [hρ]
      ring
    rw [this]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hzρ)) hρ
  rw [dslope_of_ne _ hzρ, dslope_of_ne _ hzρ, slope_def_field, slope_def_field, hNρ, hBρ,
    sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hzρ)]
  simp only [N, dslope_of_ne _ hzρ, slope_def_field, hBρ, sub_zero]
  field_simp [hρ, hBz, sub_ne_zero.mpr hzρ, h1z]
  ring

/-- **Quotient meromorphic transfer (`IsBigO` form)**: if `A` and `B` are holomorphic on
`ball 0 R'`, `B` has a simple zero at `ρ ∈ ball 0 R'` (`ρ ≠ 0`) and no other zeros in
`closedBall 0 r` (`0 < r < R'`), and `p` is the Taylor series of `A / B` at `0`, then
`p.coeff n - (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem meromorphic_div_simple_pole_isBigO {A B : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ℂ} {r R' : ℝ} (hρ : ρ ≠ 0) (hr : 0 < r) (hρR' : ‖ρ‖ < R') (hrR' : r < R')
    (hA : DifferentiableOn ℂ A (ball 0 R')) (hB : DifferentiableOn ℂ B (ball 0 R'))
    (hBρ : B ρ = 0) (hB'ρ : deriv B ρ ≠ 0)
    (hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → B z ≠ 0)
    (hp : HasFPowerSeriesAt (fun z => A z / B z) p 0) :
    (fun n : ℕ => p.coeff n - (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  obtain ⟨g, hg, heq⟩ :=
    exists_diffContOnCl_div_sub_simple_pole hρ hr hρR' hrR' hA hB hBρ hB'ρ hBne
  exact meromorphic_simple_pole_isBigO hρ hr hp hg heq

end QuotientTransfer

section SupercriticalSequence

private lemma exists_pos_coeff_of_nonneg_series {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 ≠ 1) (hGρ : G (ρ : ℂ) = 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < g n := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ n : ℕ, n ≠ 0 → g n = 0 := fun n hn =>
    le_antisymm (hnone n (Nat.pos_of_ne_zero hn)) (hg_nn n)
  have hg0 : (g 0 : ℂ) = G 0 := by
    have h0 := hG.hasFPowerSeriesAt.coeff_zero (fun _ => 0)
    simpa [FormalMultilinearSeries.ofScalars] using h0
  have hmem : (ρ : ℂ) ∈ eball (0 : ℂ) (ENNReal.ofReal R') :=
    (Metric.eball_ofReal (x := (0 : ℂ))).symm ▸
      mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')
  have hsum := hG.hasSum hmem
  rw [zero_add, hGρ] at hsum
  have hconst : HasSum (fun n : ℕ =>
      (FormalMultilinearSeries.ofScalars ℂ fun m => (g m : ℂ)) n fun _ => (ρ : ℂ)) (g 0 : ℂ) := by
    refine (hasSum_ite_eq 0 (g 0 : ℂ)).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [FormalMultilinearSeries.ofScalars]
    · simp [FormalMultilinearSeries.ofScalars, hall n hn, hn]
  exact hG0 (hg0.symm.trans (hconst.unique hsum))

private lemma deriv_ne_zero_of_nonneg_series {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 ≠ 1) (hGρ : G (ρ : ℂ) = 1) :
    deriv G (ρ : ℂ) ≠ 0 := by
  obtain ⟨n, hn1, hgn⟩ := exists_pos_coeff_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  set pG := FormalMultilinearSeries.ofScalars ℂ (fun m => (g m : ℂ))
  have hρ_lt : ENNReal.ofReal ρ < pG.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff (hρ.trans hρR')).mpr hρR').trans_le hG.r_le
  have hρ_eNorm : (‖(ρ : ℂ)‖₊ : ℝ≥0∞) < ENNReal.ofReal R' := by
    rw [ENNReal.ofReal_eq_coe_nnreal (hρ.trans hρR').le]
    exact ENNReal.coe_lt_coe.mpr (by simpa [Real.nnNorm_of_nonneg hρ.le] using hρR')
  have hfderiv := hG.hasFDerivAt hρ_eNorm
  rw [zero_add] at hfderiv
  have hder : ‖pG.changeOrigin (ρ : ℂ) 1‖ = ‖deriv G (ρ : ℂ)‖ := by
    have h1 : deriv G (ρ : ℂ) = pG.changeOrigin (ρ : ℂ) 1 (fun _ => 1) := by
      simpa using hfderiv.hasDerivAt.deriv
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff]
    exact congrArg norm h1.symm
  have hlb := le_norm_changeOrigin_ofScalars hg_nn hρ.le hρ_lt 1 (n - 1)
  rw [Nat.add_sub_of_le hn1, hder] at hlb
  have hpos : (0 : ℝ) < (n.choose (n - 1) : ℝ) * g n * ρ ^ (n - 1) := by
    have hch : 0 < n.choose (n - 1) := Nat.choose_pos (Nat.sub_le n 1)
    positivity
  exact norm_pos_iff.mp (hpos.trans_le hlb)

/- Uses Definition V.1 aperiodicity (`gcd (Supp G) = 1`, p. 294), which is strictly weaker than
shift-aperiodicity (`gcd (Supp - Supp) = 1`, Definition IV.5 & Lemma IV.1, pp. 266–267) since
`gcd (Supp G) ∣ gcd (Supp G - Supp G)`, and yields the correspondingly weaker conclusion `G z ≠ 1`
on `closedBall 0 ρ \ {ρ}` rather than Lemma IV.1's `‖G z‖ < G ‖z‖`. -/
private lemma ne_one_on_closedBall_of_aperiodic {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hGρ : G (ρ : ℂ) = 1)
    (haper : ∀ ζ : ℂ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → ζ = 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) (hzρ : z ≠ (ρ : ℂ)) : G z ≠ 1 := by
  intro hGz
  have hznorm : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
  have hsum_z := Complex.reCLM.hasSum <| hG.hasSum <|
    (Metric.eball_ofReal (x := (0 : ℂ))).symm ▸ mem_ball_zero_iff.mpr (hznorm.trans_lt hρR')
  have hsum_ρ := Complex.reCLM.hasSum <| hG.hasSum (y := (ρ : ℂ)) <|
    (Metric.eball_ofReal (x := (0 : ℂ))).symm ▸
      mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')
  simp only [zero_add, hGz, hGρ, Complex.reCLM_apply, Complex.one_re,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow] at hsum_z hsum_ρ
  have hdiff := hsum_ρ.sub hsum_z
  rw [sub_self] at hdiff
  have hterm_nn : ∀ n : ℕ, 0 ≤ g n * ρ ^ n - g n * (z ^ n).re := fun n => by
    have hre : (z ^ n).re ≤ ρ ^ n := (Complex.re_le_norm (z ^ n)).trans
      (norm_pow z n ▸ pow_le_pow_left₀ (norm_nonneg z) hznorm n)
    nlinarith [hg_nn n]
  have hall_zero : ∀ n : ℕ, g n * ρ ^ n - g n * (z ^ n).re = 0 := fun n =>
    le_antisymm (hdiff.tsum_eq ▸ hdiff.summable.le_tsum n fun k _ => hterm_nn k) (hterm_nn n)
  rcases hznorm.lt_or_eq with hlt | heq
  · have hex : ∃ n : ℕ, 1 ≤ n ∧ 0 < g n := by
      by_contra hnone
      push Not at hnone
      have hneg : (-1 : ℂ) = 1 := haper (-1) (by simp) fun n hgn => by
        have hn0 : n = 0 := by_contra fun hn =>
          hgn (le_antisymm (hnone n (Nat.pos_of_ne_zero hn)) (hg_nn n))
        simp [hn0]
      norm_num at hneg
    obtain ⟨n, hn1, hgn⟩ := hex
    have hre_lt : (z ^ n).re < ρ ^ n := (Complex.re_le_norm (z ^ n)).trans_lt
      (norm_pow z n ▸ pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega))
    nlinarith [hall_zero n]
  · set ζ : ℂ := z / (ρ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_self hρ.ne']
    have hζ_eq : ζ = 1 := haper ζ hζ_norm fun n hgn => by
      have hre : (z ^ n).re = ρ ^ n := mul_left_cancel₀ hgn (sub_eq_zero.mp (hall_zero n)).symm
      have hζre : (ζ ^ n).re = 1 := by
        rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re, hre,
          div_self (pow_ne_zero n hρ.ne')]
      have h1 : Complex.normSq (ζ ^ n) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow, hζ_norm, one_pow, one_pow]
      have hnsq : Complex.normSq (ζ ^ n - 1) = 0 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, sub_zero] at h1 ⊢
        nlinarith
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnsq)
    exact hzρ ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hρ.ne')).mp hζ_eq)

/-- **Supercritical sequence schema (`IsBigO` with explicit zero-free radius)**: if `G` has
nonnegative Taylor coefficients on `ball 0 R'`, `G ρ = 1` for `0 < ρ < R'`, and `G z ≠ 1` on
`closedBall 0 r \ {ρ}` (`0 < r < R'`), then the coefficients `p.coeff n` of `(1 - G(z))⁻¹` satisfy
`p.coeff n - (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`.

Unlike the combinatorial `SEQ(G)` schema (`[FlajoletSedgewick2009, Section V.2.2, Definition V.1 &
Theorem V.1, pp. 294–295]`), no `G 0 = 0` hypothesis or `ρ < r` lower bound is required. -/
theorem supercritical_seq_isBigO_of_ne_one {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R' ρ r : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hρR' : ρ < R') (hrR' : r < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hGρ : G (ρ : ℂ) = 1)
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → G z ≠ 1)
    (hp : HasFPowerSeriesAt (fun z => (1 - G z)⁻¹) p 0) :
    (fun n : ℕ => p.coeff n - ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hG0 : G 0 ≠ 1 := hne 0 (mem_closedBall_self hr.le) hρ_ne.symm
  have hG' : deriv G (ρ : ℂ) ≠ 0 := deriv_ne_zero_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  have hG_diff : DifferentiableOn ℂ G (ball 0 R') :=
    Metric.eball_ofReal (x := (0 : ℂ)) ▸ hG.analyticOnNhd.differentiableOn
  have hB_diff : DifferentiableOn ℂ (fun z => 1 - G z) (ball 0 R') :=
    (differentiableOn_const 1).sub hG_diff
  have hBρ : (1 : ℂ) - G (ρ : ℂ) = 0 := sub_eq_zero.mpr hGρ.symm
  have hB'ρ : deriv (fun z => 1 - G z) (ρ : ℂ) = -deriv G (ρ : ℂ) := by
    have hd : DifferentiableAt ℂ G (ρ : ℂ) :=
      hG_diff.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')))
    simpa only [zero_sub] using ((hasDerivAt_const (ρ : ℂ) (1 : ℂ)).fun_sub hd.hasDerivAt).deriv
  have hρ_norm : ‖(ρ : ℂ)‖ < R' := by simpa [abs_of_pos hρ] using hρR'
  have hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → (1 : ℂ) - G z ≠ 0 := fun z hz hne' =>
    sub_ne_zero.mpr (hne z hz hne').symm
  have hp' : HasFPowerSeriesAt (fun z => (1 : ℂ) / (1 - G z)) p 0 := by
    simpa only [one_div] using hp
  have hconst : -(1 : ℂ) / ((ρ : ℂ) * deriv (fun z => 1 - G z) (ρ : ℂ)) =
      ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ := by
    rw [hB'ρ, mul_neg, neg_div_neg_eq, one_div]
  have hB'ne : deriv (fun z => 1 - G z) (ρ : ℂ) ≠ 0 := hB'ρ ▸ neg_ne_zero.mpr hG'
  simpa only [hconst] using meromorphic_div_simple_pole_isBigO hρ_ne hr hρ_norm hrR'
    (differentiableOn_const 1) hB_diff hBρ hB'ne hBne hp'

private lemma exists_radius_ne_one_of_closedBall_ne_one {G : ℂ → ℂ} {R' ρ : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R') (hG_diff : DifferentiableOn ℂ G (ball 0 R'))
    (hGρ : G (ρ : ℂ) = 1) (hG' : deriv G (ρ : ℂ) ≠ 0)
    (hne : ∀ z ∈ closedBall (0 : ℂ) ρ, z ≠ (ρ : ℂ) → G z ≠ 1) :
    ∃ r ∈ Ioo ρ R', ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → G z ≠ 1 := by
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) R' :=
    mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')
  have hslope := hasDerivAt_iff_tendsto_slope.mp
    (hG_diff.differentiableAt (isOpen_ball.mem_nhds hρ_ball)).hasDerivAt
  have hev_ne : ∀ᶠ z in 𝓝 (ρ : ℂ), z = (ρ : ℂ) ∨ G z ≠ 1 := by
    have h : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), G z ≠ 1 :=
      (hslope.eventually_ne hG').mono fun z hz hGz => by simp [slope_def_field, hGz, hGρ] at hz
    rw [eventually_nhdsWithin_iff] at h
    exact h.mono fun z hz => by_cases Or.inl fun hne' => Or.inr (hz hne')
  set U : Set ℂ := { z ∈ ball (0 : ℂ) R' | z = (ρ : ℂ) ∨ G z ≠ 1 }
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz => by
    rcases hz with ⟨hz_ball, rfl | hGz⟩
    · exact Filter.inter_mem (isOpen_ball.mem_nhds hρ_ball) hev_ne
    · have hcont := (hG_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).continuousAt
      filter_upwards [isOpen_ball.mem_nhds hz_ball,
        hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hGz)] with w hw1 hw2
      exact ⟨hw1, Or.inr hw2⟩
  let r₀ : ℝ := (ρ + R') / 2
  have hr₀_gt : ρ < r₀ := left_lt_add_div_two.mpr hρR'
  have hr₀_lt : r₀ < R' := add_div_two_lt_right.mpr hρR'
  set K : Set ℂ := closedBall (0 : ℂ) r₀ \ U
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨r₀, ⟨hr₀_gt, hr₀_lt⟩, fun z hz hzρ => ?_⟩
    exact (by_contra fun hnot => Set.eq_empty_iff_forall_notMem.mp hK_empty z ⟨hz, hnot⟩ :
      z ∈ U).2.resolve_left hzρ
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
      ((isCompact_closedBall (0 : ℂ) r₀).diff hU_open).exists_isMinOn hK_ne
        continuous_norm.continuousOn
    have hρ_lt_z₀ : ρ < ‖z₀‖ := by_contra fun hle => hz₀K.2
      ⟨mem_ball_zero_iff.mpr ((not_lt.mp hle).trans_lt hρR'),
        by_cases Or.inl fun h => Or.inr (hne z₀ (mem_closedBall_zero_iff.mpr (not_lt.mp hle)) h)⟩
    set r : ℝ := min ((ρ + ‖z₀‖) / 2) r₀
    refine ⟨r, ⟨lt_min (by linarith) hr₀_gt, (min_le_right _ _).trans_lt hr₀_lt⟩,
      fun z hz hzρ => ?_⟩
    have hz_lt : ‖z‖ < ‖z₀‖ :=
      (mem_closedBall_zero_iff.mp hz).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hz_cl : z ∈ closedBall (0 : ℂ) r₀ :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _))
    exact (by_contra fun hnot => not_lt_of_ge (hz₀_min ⟨hz_cl, hnot⟩) hz_lt :
      z ∈ U).2.resolve_left hzρ

/-- **Supercritical sequence schema (`IsBigO`, aperiodic form)**: if `G` is analytic on `ball 0 R'`
with nonnegative Taylor coefficients `g n ≥ 0`, `G ρ = 1` for `0 < ρ < R'`, and `G` satisfies
Definition V.1 aperiodicity (`gcd {n | g n ≠ 0} = 1`), then there exists `r ∈ (ρ, R')` such that
the Taylor coefficients `p.coeff n` of `(1 - G(z))⁻¹` satisfy
`p.coeff n - (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem supercritical_seq_isBigO {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R' ρ : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hGρ : G (ρ : ℂ) = 1)
    (haper : ∀ ζ : ℂ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → ζ = 1)
    (hp : HasFPowerSeriesAt (fun z => (1 - G z)⁻¹) p 0) :
    ∃ r ∈ Ioo ρ R',
      (fun n : ℕ => p.coeff n - ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) =O[atTop]
        fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hne_ρ : ∀ z ∈ closedBall (0 : ℂ) ρ, z ≠ (ρ : ℂ) → G z ≠ 1 := fun z hz hzρ =>
    ne_one_on_closedBall_of_aperiodic hg_nn hρ hρR' hG hGρ haper hz hzρ
  have hG0 : G 0 ≠ 1 :=
    hne_ρ 0 (mem_closedBall_self hρ.le) (Complex.ofReal_ne_zero.mpr hρ.ne').symm
  have hG' : deriv G (ρ : ℂ) ≠ 0 := deriv_ne_zero_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  have hG_diff : DifferentiableOn ℂ G (ball 0 R') :=
    Metric.eball_ofReal (x := (0 : ℂ)) ▸ hG.analyticOnNhd.differentiableOn
  obtain ⟨r, ⟨hρr, hrR'⟩, hne⟩ :=
    exists_radius_ne_one_of_closedBall_ne_one hρ hρR' hG_diff hGρ hG' hne_ρ
  exact ⟨r, ⟨hρr, hrR'⟩,
    supercritical_seq_isBigO_of_ne_one hg_nn hρ (hρ.trans hρr) hρR' hrR' hG hGρ hne hp⟩

/-- **Supercritical sequence schema (asymptotic equivalence, aperiodic form)**: under the
hypotheses of `supercritical_seq_isBigO`, the Taylor coefficients `p.coeff n` of `(1 - G(z))⁻¹`
satisfy `p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n`. -/
theorem supercritical_seq_isEquivalent {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R' ρ : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hGρ : G (ρ : ℂ) = 1)
    (haper : ∀ ζ : ℂ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → ζ = 1)
    (hp : HasFPowerSeriesAt (fun z => (1 - G z)⁻¹) p 0) :
    (fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hG0 : G 0 ≠ 1 :=
    ne_one_on_closedBall_of_aperiodic hg_nn hρ hρR' hG hGρ haper (mem_closedBall_self hρ.le)
      hρ_ne.symm
  have hG' : deriv G (ρ : ℂ) ≠ 0 := deriv_ne_zero_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  obtain ⟨r, ⟨hρr, _⟩, hbig⟩ := supercritical_seq_isBigO hg_nn hρ hρR' hG hGρ haper hp
  exact isEquivalent_of_sub_isBigO_pow hρ_ne (inv_ne_zero (mul_ne_zero hρ_ne hG'))
    (by simpa [abs_of_pos hρ] using hρr) hbig

end SupercriticalSequence

/-! ### Boundary and non-vacuity checks -/

-- Non-vacuity witness for `coeff_sub_principalPart_isBigO_of_diffContOnCl` with a double pole at
-- `1` and nonzero holomorphic remainder `g(z) = 1 / (2 - z)` on `closedBall 0 (3 / 2)`.
private example :
    (fun n : ℕ => (((n + 1 : ℕ) : ℂ) + (2 : ℂ)⁻¹ ^ (n + 1)) - ((n + 1 : ℕ) : ℂ)) =O[atTop]
      fun n : ℕ => ((3 / 2 : ℝ)⁻¹) ^ n := by
  have hp1 := hasFPowerSeriesOnBall_one_div_one_sub_div_pow 1 (ρ := (1 : ℂ)) one_ne_zero
  have hp2 := (hasFPowerSeriesOnBall_one_div_one_sub_div_pow 0 (ρ := (2 : ℂ))
    (by norm_num)).const_smul (c := (2 : ℂ)⁻¹)
  have hf : HasFPowerSeriesAt (fun z : ℂ => 1 / (1 - z) ^ 2 + 1 / (2 - z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n + 1 : ℕ) : ℂ) + (2 : ℂ)⁻¹ ^ (n + 1)) 0 := by
    have hsum := hp1.hasFPowerSeriesAt.add hp2.hasFPowerSeriesAt
    have hser : FormalMultilinearSeries.ofScalars ℂ
          (fun n => ((n + 1).choose 1 : ℂ) * (1 : ℂ)⁻¹ ^ n) +
        (2 : ℂ)⁻¹ • FormalMultilinearSeries.ofScalars ℂ
          (fun n => ((n + 0).choose 0 : ℂ) * (2 : ℂ)⁻¹ ^ n) =
        FormalMultilinearSeries.ofScalars ℂ
          (fun n => ((n + 1 : ℕ) : ℂ) + (2 : ℂ)⁻¹ ^ (n + 1)) := by
      ext n
      simp only [FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
        FormalMultilinearSeries.ofScalars, Nat.choose_one_right, inv_one, one_pow, mul_one,
        Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ',
        add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hser] at hsum
    refine hsum.congr (.of_forall fun z => ?_)
    simp only [div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [one_div, one_div, ← mul_inv]
    congr 1
    ring
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ => 1 / (2 - z)) (ball 0 2) :=
    (differentiableOn_const 1).div ((differentiableOn_const 2).sub differentiableOn_id)
      fun w hw => sub_ne_zero.mpr fun h => by
        have hlt := mem_ball_zero_iff.mp hw
        rw [← h, Complex.norm_ofNat] at hlt
        linarith
  have hbig := coeff_sub_principalPart_isBigO_of_diffContOnCl ({()} : Finset Unit)
    (f := fun z : ℂ => 1 / (1 - z) ^ 2 + 1 / (2 - z)) (g := fun z : ℂ => 1 / (2 - z))
    (ρ := fun _ => (1 : ℂ)) (m := fun _ => 2) (c := fun _ j => if j = 1 then 1 else 0)
    (r := 3 / 2) (fun _ _ => one_ne_zero) (by norm_num) hf
    (hg_diff.diffContOnCl_ball (closedBall_subset_ball (by norm_num)))
    (.of_forall fun z => by simp [Finset.sum_range_succ])
  simpa [Finset.sum_range_succ, Nat.choose_one_right] using hbig

end Cslib.Combinatorics.Analytic
