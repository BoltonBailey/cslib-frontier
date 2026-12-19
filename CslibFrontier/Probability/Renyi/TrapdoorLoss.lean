/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Renyi
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rényi Divergence Probability Preservation, Multi-Query Additivity, and Relative-Error Bounds

This module extends `CslibFrontier.Probability.Renyi` (`Cslib.Probability.renyiMoment` and
`Cslib.Probability.PMF.renyiDiv`) with three general discrete-distribution tools used in lattice
signature security analyses (including [Prest2017] and [JacksonMiller2026]):

1. **Rényi probability preservation on arbitrary discrete `PMF`s**
   (`toOuterMeasure_rpow_le_renyiMoment_mul`, `toReal_toOuterMeasure_le_exp_renyiDiv_mul`):
   derived directly in `ℝ≥0∞` via the data-processing inequality `PMF.renyiMoment_bind_le` applied
   to the event-indicator kernel `x ↦ PMF.pure (decide (x ∈ E))`, giving
   `(p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1)` and
   `Pr_p[E] ≤ exp (((α - 1) / α) * ε) * Pr_q[E] ^ (1 - 1 / α)`.
2. **Multi-query product additivity** (`renyiDiv_piFin_le_sum`, `renyiDiv_iid_le`):
   sequential composition across `PMF.piFin` and `PMF.iid` via `PMF.renyiDiv_bind_pair_le`,
   universe-polymorphic in the sample type.
3. **Prest (2017) quadratic relative-error Rényi bounds** (`prestRenyiBound`,
   `one_le_prestRenyiBound`, `rpow_le_linear_add_quad_of_mem_Icc`, `renyiMoment_two_le_one_add_sq`,
   `renyiMoment_le_prestRenyiBound`, `renyiDiv_le_log_prestRenyiBound`):
   when `(1 - δ) * q x ≤ p x ≤ (1 + δ) * q x` pointwise (`0 ≤ δ < 1`),
   `renyiMoment 2 p q ≤ 1 + δ ^ 2` (exact sharp order-2 bound) and for general `α > 1`,
   `renyiMoment α p q ≤ 1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))`, hence
   `PMF.renyiDiv α p q ≤ Real.log (prestRenyiBound α δ) / (α - 1)`.
   (Note: printed Eq. (29) of [JacksonMiller2026], Lemma 4, p. 13, writes the outer exponent
   `1 / (a + 1)` instead of Prest's exact `1 / (a - 1)`; this module formalizes the exact
   `1 / (α - 1)` normalization.)

## Main definitions

* `Cslib.Probability.prestRenyiBound`: quadratic relative-error Rényi moment upper bound
  `1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))`.

## Main results

* `Cslib.Probability.toOuterMeasure_rpow_le_renyiMoment_mul`:
  `(p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1)`.
* `Cslib.Probability.toReal_toOuterMeasure_le_exp_renyiDiv_mul`:
  `Pr_p[E] ≤ exp (((α - 1) / α) * ε) * Pr_q[E] ^ (1 - 1 / α)`.
* `Cslib.Probability.renyiDiv_piFin_le_sum`, `Cslib.Probability.renyiDiv_iid_le`:
  product-distribution additivity of `PMF.renyiDiv`.
* `Cslib.Probability.rpow_le_linear_add_quad_of_mem_Icc`,
  `Cslib.Probability.renyiMoment_two_le_one_add_sq`,
  `Cslib.Probability.renyiMoment_le_prestRenyiBound`,
  `Cslib.Probability.renyiDiv_le_log_prestRenyiBound`: quadratic relative-error Rényi bounds.

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Section 2 (p. 6) and Lemma 4 (p. 13).
* [T. Prest, *Sharpening the security proof of NTRU-based signature schemes*][Prest2017],
  ASIACRYPT 2017 (bibliographic metadata only; locator not verified).
-/

public section

namespace Cslib.Probability

open scoped BigOperators ENNReal NNReal

/-! ### Rényi Probability Preservation via Data Processing -/

section ProbabilityPreservation

variable {X : Type*}

/-- **Rényi probability preservation (moment form)** ([Prest2017], locator not verified; cf.
[JacksonMiller2026], Section 2, p. 6): for `1 < α`, discrete distributions `p, q : PMF X` with
finite `renyiMoment α p q`, and any event `E : Set X`,
`(p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1)`.
The finiteness guard `hfin` avoids the `ℝ≥0∞` degenerate product `⊤ * 0 = 0` when `q(E) = 0 < p(E)`.
-/
theorem toOuterMeasure_rpow_le_renyiMoment_mul {α : ℝ} (hα : 1 < α) {p q : PMF X}
    (hfin : renyiMoment α p q ≠ ⊤) (E : Set X) :
    (p.toOuterMeasure E) ^ α ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1) := by
  classical
  let K : X → PMF Bool := fun x => _root_.PMF.pure (decide (x ∈ E))
  have hK (r : PMF X) : (r.bind K) true = r.toOuterMeasure E := by
    rw [_root_.PMF.bind_apply, _root_.PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ E <;> simp [K, hx]
  have htrue :
      p.toOuterMeasure E * (p.toOuterMeasure E / q.toOuterMeasure E) ^ (α - 1) ≤
        renyiMoment α p q := by
    rw [← hK p, ← hK q]
    exact (le_tsum (fun b => (p.bind K) b * ((p.bind K) b / (q.bind K) b) ^ (α - 1)) true).trans
      (PMF.renyiMoment_bind_le hα.le p q K)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  by_cases hp0 : p.toOuterMeasure E = 0
  · simp [hp0, ENNReal.zero_rpow_of_pos hα0]
  · by_cases hq0 : q.toOuterMeasure E = 0
    · exfalso
      rw [hq0, ENNReal.div_zero hp0, ENNReal.top_rpow_of_pos hα1, ENNReal.mul_top hp0] at htrue
      exact hfin (top_unique htrue)
    · have hptop : p.toOuterMeasure E ≠ ⊤ := PMF.toOuterMeasure_ne_top p E
      have hqtop : q.toOuterMeasure E ≠ ⊤ := PMF.toOuterMeasure_ne_top q E
      calc (p.toOuterMeasure E) ^ α
          = (p.toOuterMeasure E) ^ (1 + (α - 1)) := by rw [add_sub_cancel]
        _ = p.toOuterMeasure E * (p.toOuterMeasure E) ^ (α - 1) := by
            rw [ENNReal.rpow_add 1 (α - 1) hp0 hptop, ENNReal.rpow_one]
        _ = p.toOuterMeasure E * (p.toOuterMeasure E / q.toOuterMeasure E) ^ (α - 1) *
              (q.toOuterMeasure E) ^ (α - 1) := by
            rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hα1.le,
              ENNReal.div_mul_cancel hq0 hqtop]
        _ ≤ renyiMoment α p q * (q.toOuterMeasure E) ^ (α - 1) :=
            mul_le_mul_left htrue _

/-- **Rényi probability preservation (`PMF.renyiDiv` real form)** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Section 2, p. 6): if `1 < α`, `0 ≤ ε`, and
`PMF.renyiDiv α p q ≤ ENNReal.ofReal ε`, then for every event `E : Set X`,
`Pr_p[E] ≤ exp (((α - 1) / α) * ε) * Pr_q[E] ^ (1 - 1 / α)`. -/
theorem toReal_toOuterMeasure_le_exp_renyiDiv_mul {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {p q : PMF X} (hdiv : PMF.renyiDiv α p q ≤ ENNReal.ofReal ε) (E : Set X) :
    (p.toOuterMeasure E).toReal ≤
      Real.exp (((α - 1) / α) * ε) * (q.toOuterMeasure E).toReal ^ (1 - 1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmom : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (PMF.renyiDiv_le_ofReal_iff hα p q hε).mp hdiv
  have hfin : renyiMoment α p q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom
  have hpres := (toOuterMeasure_rpow_le_renyiMoment_mul hα hfin E).trans (mul_le_mul_left hmom _)
  have hp_top : (p.toOuterMeasure E) ^ α ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hα0.le (PMF.toOuterMeasure_ne_top p E)
  have hq_top : (q.toOuterMeasure E) ^ (α - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα.le) (PMF.toOuterMeasure_ne_top q E)
  ennreal_to_real at hpres
  have hpow := Real.rpow_le_rpow (by positivity) hpres (by positivity : 0 ≤ 1 / α)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hα0.ne', Real.rpow_one,
    Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
    ← Real.rpow_mul ENNReal.toReal_nonneg] at hpow
  simpa only [show ((α - 1) * ε) * (1 / α) = ((α - 1) / α) * ε by ring,
    show (α - 1) * (1 / α) = 1 - 1 / α by field_simp [hα0.ne']] using hpow

end ProbabilityPreservation

/-! ### Multi-Query Rényi Composition -/

section MultiQueryComposition

/-- Sequential composition of `PMF.renyiDiv` across `PMF.piFin`: the order-`α` Rényi divergence
between `k`-step independent product distributions is at most the sum of coordinate divergences. -/
theorem renyiDiv_piFin_le_sum {α : ℝ} (hα : 1 < α) :
    ∀ {k : ℕ} {β : Fin k → Type*} (p q : ∀ j, PMF (β j)),
      PMF.renyiDiv α (PMF.piFin p) (PMF.piFin q) ≤ ∑ j : Fin k, PMF.renyiDiv α (p j) (q j)
  | 0, _, _, _ => by
    simp only [PMF.piFin, PMF.renyiDiv_self, Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  | k + 1, β, p, q => by
    rw [Fin.sum_univ_succ]
    have hmap (r : ∀ j : Fin (k + 1), PMF (β j)) :
        PMF.piFin r =
          ((r 0).bind fun a : β 0 =>
            (PMF.piFin fun j : Fin k => r j.succ).bind fun rest : (∀ j : Fin k, β j.succ) =>
              _root_.PMF.pure (a, rest)).map
            (fun z : β 0 × (∀ j : Fin k, β j.succ) => Fin.cons z.1 z.2) := by
      simp only [PMF.piFin, _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
      rfl
    rw [hmap p, hmap q]
    refine (PMF.renyiDiv_map_le hα _ _ _).trans ?_
    refine (PMF.renyiDiv_bind_pair_le hα (p 0) (q 0)
      (B := PMF.renyiDiv α (PMF.piFin fun j => p j.succ) (PMF.piFin fun j => q j.succ))
      (fun _ _ => le_rfl)).trans ?_
    exact add_le_add le_rfl (renyiDiv_piFin_le_sum hα (fun j => p j.succ) (fun j => q j.succ))

/-- `Q`-query independent Rényi divergence additivity on `PMF.iid`. -/
theorem renyiDiv_iid_le {X : Type*} {α : ℝ} (hα : 1 < α) (p q : PMF X) (Q : ℕ) :
    PMF.renyiDiv α (PMF.iid p Q) (PMF.iid q Q) ≤ (Q : ℝ≥0∞) * PMF.renyiDiv α p q := by
  rw [← PMF.piFin_const, ← PMF.piFin_const]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    renyiDiv_piFin_le_sum hα (fun _ : Fin Q => p) (fun _ : Fin Q => q)

end MultiQueryComposition

/-! ### Prest (2017) Relative-Error Quadratic Rényi Bound -/

section RelativeErrorBound

/-- Prest's quadratic relative-error Rényi moment upper bound
`1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))` for order `α > 1` and pointwise relative
error `δ ∈ [0, 1)` ([Prest2017], locator not verified; cf. [JacksonMiller2026], Lemma 4, p. 13). -/
@[expose] noncomputable def prestRenyiBound (α δ : ℝ) : ℝ :=
  1 + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))

/-- `prestRenyiBound α δ ≥ 1` whenever `1 < α` and `δ < 1`. -/
theorem one_le_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ1 : δ < 1) :
    1 ≤ prestRenyiBound α δ := by
  unfold prestRenyiBound
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2 : 0 < α - 1 := sub_pos.mpr hα
  have h3 : 0 < α := zero_lt_one.trans hα
  linarith [show 0 ≤ α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) by positivity]

/-- **Second-order Taylor upper bound for `t ^ α`** on `[1 - δ, 1 + δ]`:
for `1 < α`, `0 ≤ δ < 1`, and `t ∈ [1 - δ, 1 + δ]`,
`t ^ α ≤ 1 + α * (t - 1) + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))`. -/
theorem rpow_le_linear_add_quad_of_mem_Icc {α δ t : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht1 : 1 - δ ≤ t) (ht2 : t ≤ 1 + δ) :
    t ^ α ≤ 1 + α * (t - 1) + α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  set C : ℝ := α * (α - 1) / (1 - δ) ^ (α + 1)
  let g : ℝ → ℝ := fun x => 1 + α * (x - 1) + C / 2 * (x - 1) ^ 2 - x ^ α
  let g' : ℝ → ℝ := fun x => α + C * (x - 1) - α * x ^ (α - 1)
  have hderiv_g (x : ℝ) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hlin := (hasDerivAt_id x).sub_const 1
    convert (((hlin.const_mul α).const_add 1).add ((hlin.pow 2).const_mul (C / 2))).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')) using 1
    · ext y; rfl
    · dsimp only [g', id_eq]; ring
  have hderiv_g' (x : ℝ) (hx : 0 < x) : HasDerivAt g' (C - α * (α - 1) * x ^ (α - 2)) x := by
    convert ((((hasDerivAt_id x).sub_const 1).const_mul C).const_add α).sub
      ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul α) using 1
    · ext y; rfl
    · rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hpow2 (x : ℝ) (hx1 : 1 - δ ≤ x) (hx2 : x ≤ 1 + δ) : x ^ (α - 2) ≤ ((1 - δ) ^ (α + 1))⁻¹ := by
    rw [← Real.rpow_neg h1m.le]
    rcases le_or_gt 2 α with hα2 | hα2
    · have hinv : x ≤ (1 - δ)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1m]
        nlinarith [mul_le_mul_of_nonneg_left hx2 h1m.le, sq_nonneg δ]
      exact (Real.rpow_le_rpow (h1m.trans_le hx1).le hinv (sub_nonneg.mpr hα2)).trans
        (by rw [Real.inv_rpow h1m.le, ← Real.rpow_neg h1m.le]
            exact Real.rpow_le_rpow_of_exponent_ge h1m (by linarith) (by linarith))
    · exact (Real.rpow_le_rpow_of_nonpos h1m hx1 (sub_nonpos.mpr hα2.le)).trans
        (Real.rpow_le_rpow_of_exponent_ge h1m (by linarith) (by linarith))
  have hg'_mono : MonotoneOn g' (Set.Icc (1 - δ) (1 + δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hderiv_g' x (h1m.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv_g' x (h1m.trans_le
        (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hderiv_g' x (h1m.trans_le hx'.1)).deriv]
    have hmul := mul_le_mul_of_nonneg_left (hpow2 x hx'.1 hx'.2)
      (mul_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
    rw [show C = α * (α - 1) * ((1 - δ) ^ (α + 1))⁻¹ by dsimp only [C]; rw [div_eq_mul_inv]]
    linarith
  have hmvt (a b : ℝ) (hab : a < b) (ha : 1 - δ ≤ a) :
      ∃ c ∈ Set.Ioo a b, g' c = (g b - g a) / (b - a) :=
    exists_hasDerivAt_eq_slope g g' hab
      (fun x hx => (hderiv_g x (h1m.trans_le (ha.trans hx.1))).continuousAt.continuousWithinAt)
      (fun x hx => hderiv_g x (h1m.trans_le (ha.trans hx.1.le)))
  have hgt_nonneg : 0 ≤ g t := by
    have hg'1 : g' 1 = 0 := by simp [g']
    have hg1 : g 1 = 0 := by simp [g]
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := hmvt t 1 hlt ht1
      have hle0 : g' c ≤ 0 := hg'1 ▸ hg'_mono ⟨ht1.trans hc.1.le, by linarith [hc.2]⟩
        ⟨by linarith, by linarith⟩ hc.2.le
      rw [hslope, hg1, zero_sub, div_le_iff₀ (sub_pos.mpr hlt)] at hle0
      linarith
    · exact hg1.ge
    · obtain ⟨c, hc, hslope⟩ := hmvt 1 t hgt (by linarith)
      have hge0 : 0 ≤ g' c := hg'1 ▸ hg'_mono ⟨by linarith, by linarith⟩
        ⟨by linarith [hc.1], hc.2.le.trans ht2⟩ hc.1.le
      rw [hslope, hg1, sub_zero, le_div_iff₀ (sub_pos.mpr hgt)] at hge0
      linarith
  have hstep : C / 2 * (t - 1) ^ 2 ≤ α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1)) :=
    (mul_le_mul_of_nonneg_left (by nlinarith : (t - 1) ^ 2 ≤ δ ^ 2)
      (by positivity : 0 ≤ C / 2)).trans_eq (by dsimp only [C]; ring)
  dsimp only [g] at hgt_nonneg
  linarith

variable {X : Type*}

private theorem toReal_bounds_of_rel_error {δ : ℝ} (hδ0 : 0 ≤ δ) {p q : PMF X} {x : X}
    (hlo : ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    (1 - δ) * (q x).toReal ≤ (p x).toReal ∧ (p x).toReal ≤ (1 + δ) * (q x).toReal := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (1 - δ) with h1 | h1
    · ennreal_to_real at hlo
      exact hlo
    · nlinarith [ENNReal.toReal_nonneg (a := p x), ENNReal.toReal_nonneg (a := q x)]
  · have h1p : 0 ≤ 1 + δ := by linarith
    ennreal_to_real at hhi
    exact hhi

/-- **Sharp order-2 relative-error Rényi bound**: if `∀ x, (1 - δ) * q x ≤ p x ≤ (1 + δ) * q x`
with `0 ≤ δ`, then `renyiMoment 2 p q ≤ ENNReal.ofReal (1 + δ ^ 2)`. -/
theorem renyiMoment_two_le_one_add_sq {δ : ℝ} (hδ0 : 0 ≤ δ) {p q : PMF X}
    (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    renyiMoment 2 p q ≤ ENNReal.ofReal (1 + δ ^ 2) := by
  have hsumP : Summable (fun x : X => (p x).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumQ : Summable (fun x : X => (q x).toReal) :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  let f : X → ℝ := fun x => 2 * (p x).toReal - (1 - δ ^ 2) * (q x).toReal
  have hpoint (x : X) : p x * (p x / q x) ^ ((2 : ℝ) - 1) ≤ ENNReal.ofReal (f x) ∧ 0 ≤ f x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    by_cases hqx : q x = 0
    · have hpx : p x = 0 := le_antisymm (by simpa [hqx] using hhi x) bot_le
      simp [f, hpx, hqx]
    have hb : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    obtain ⟨ha_lo, ha_hi⟩ := toReal_bounds_of_rel_error hδ0 (hlo x) (hhi x)
    have hreal : (p x).toReal * ((p x).toReal / (q x).toReal) ≤ f x := by
      have hdiv : ((p x).toReal - (q x).toReal) ^ 2 / (q x).toReal ≤ δ ^ 2 * (q x).toReal :=
        (div_le_iff₀ hb).mpr (by nlinarith)
      have hid : (p x).toReal * ((p x).toReal / (q x).toReal) =
          2 * (p x).toReal - (q x).toReal + ((p x).toReal - (q x).toReal) ^ 2 / (q x).toReal := by
        field_simp [hb.ne']
        ring
      dsimp only [f]
      linarith
    have hne : p x * (p x / q x) ≠ ⊤ :=
      ENNReal.mul_ne_top (p.apply_ne_top x) (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    refine ⟨?_, (by positivity : 0 ≤ (p x).toReal * ((p x).toReal / (q x).toReal)).trans hreal⟩
    rw [← ENNReal.ofReal_toReal hne, ENNReal.toReal_mul, ENNReal.toReal_div]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsumRHS : Summable f := (hsumP.mul_left 2).sub (hsumQ.mul_left (1 - δ ^ 2))
  calc renyiMoment 2 p q
      ≤ ∑' x : X, ENNReal.ofReal (f x) := tsum_le_tsum fun x => (hpoint x).1
    _ = ENNReal.ofReal (∑' x : X, f x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => (hpoint x).2) hsumRHS).symm
    _ = ENNReal.ofReal (1 + δ ^ 2) := by
        rw [Summable.tsum_sub (hsumP.mul_left 2) (hsumQ.mul_left (1 - δ ^ 2)),
          tsum_mul_left, tsum_mul_left, PMF.tsum_toReal, PMF.tsum_toReal]
        congr 1
        ring

/-- **Prest (2017) quadratic relative-error Rényi moment bound** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Lemma 4, p. 13): if `1 < α`, `0 ≤ δ < 1`, and
`∀ x, (1 - δ) * q x ≤ p x ≤ (1 + δ) * q x`, then
`renyiMoment α p q ≤ ENNReal.ofReal (prestRenyiBound α δ)`. -/
theorem renyiMoment_le_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p q : PMF X} (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    renyiMoment α p q ≤ ENNReal.ofReal (prestRenyiBound α δ) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  set K : ℝ := α * (α - 1) * δ ^ 2 / (2 * (1 - δ) ^ (α + 1))
  have hsumP : Summable (fun x : X => (p x).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumQ : Summable (fun x : X => (q x).toReal) :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  let f : X → ℝ := fun x => (1 - α + K) * (q x).toReal + α * (p x).toReal
  have hpoint (x : X) : p x * (p x / q x) ^ (α - 1) ≤ ENNReal.ofReal (f x) ∧ 0 ≤ f x := by
    by_cases hqx : q x = 0
    · have hpx : p x = 0 := le_antisymm (by simpa [hqx] using hhi x) bot_le
      simp [f, hpx, hqx]
    have hb : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    obtain ⟨ha_lo, ha_hi⟩ := toReal_bounds_of_rel_error hδ0 (hlo x) (hhi x)
    have ha : 0 < (p x).toReal := (mul_pos h1m hb).trans_le ha_lo
    have hsc := rpow_le_linear_add_quad_of_mem_Icc hα hδ0 hδ1
      ((le_div_iff₀ hb).mpr ha_lo) ((div_le_iff₀ hb).mpr ha_hi)
    have hreal : (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) ≤ f x := by
      have hlhs : (q x).toReal * ((p x).toReal / (q x).toReal) ^ α =
          (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) := by
        rw [Real.rpow_sub_one (div_pos ha hb).ne']
        field_simp [ha.ne', hb.ne']
      have hrhs : (q x).toReal * (1 + α * ((p x).toReal / (q x).toReal - 1) + K) = f x := by
        dsimp only [f, K]
        field_simp [hb.ne']
        ring
      rw [← hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hsc hb.le
    have hne : p x * (p x / q x) ^ (α - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (p.apply_ne_top x)
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hα.le)
          (ENNReal.div_ne_top (p.apply_ne_top x) hqx))
    have hnn_f : 0 ≤ f x :=
      (by positivity : 0 ≤ (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1)).trans hreal
    refine ⟨?_, hnn_f⟩
    ennreal_to_real
    exact hreal
  have hsumF : Summable f := (hsumQ.mul_left (1 - α + K)).add (hsumP.mul_left α)
  calc renyiMoment α p q
      ≤ ∑' x : X, ENNReal.ofReal (f x) := tsum_le_tsum fun x => (hpoint x).1
    _ = ENNReal.ofReal (∑' x : X, f x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => (hpoint x).2) hsumF).symm
    _ = ENNReal.ofReal (prestRenyiBound α δ) := by
        rw [show (∑' x : X, f x) = (1 - α + K) * (∑' x, (q x).toReal) +
            α * (∑' x, (p x).toReal) by
          rw [Summable.tsum_add (hsumQ.mul_left _) (hsumP.mul_left _), tsum_mul_left,
            tsum_mul_left], PMF.tsum_toReal, PMF.tsum_toReal]
        congr 1
        dsimp only [prestRenyiBound, K]
        ring

/-- **Prest (2017) quadratic relative-error Rényi divergence bound** ([Prest2017], locator not
verified; cf. [JacksonMiller2026], Lemma 4, p. 13, with exact exponent `1 / (α - 1)`). -/
theorem renyiDiv_le_log_prestRenyiBound {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p q : PMF X} (hlo : ∀ x, ENNReal.ofReal (1 - δ) * q x ≤ p x)
    (hhi : ∀ x, p x ≤ ENNReal.ofReal (1 + δ) * q x) :
    PMF.renyiDiv α p q ≤ ENNReal.ofReal (Real.log (prestRenyiBound α δ) / (α - 1)) := by
  have h1 : 1 ≤ prestRenyiBound α δ := one_le_prestRenyiBound hα hδ1
  have hpos : 0 < prestRenyiBound α δ := zero_lt_one.trans_le h1
  have hε : 0 ≤ Real.log (prestRenyiBound α δ) / (α - 1) :=
    div_nonneg (Real.log_nonneg h1) (sub_pos.mpr hα).le
  rw [PMF.renyiDiv_le_ofReal_iff hα p q hε, mul_div_cancel₀ _ (sub_pos.mpr hα).ne',
    Real.exp_log hpos]
  exact renyiMoment_le_prestRenyiBound hα hδ0 hδ1 hlo hhi

end RelativeErrorBound

/-! ### Quantitative Non-Vacuity and Sharpness Witness -/

section Witness

-- Exact sharpness of `renyiMoment_two_le_one_add_sq` at `δ = 1 / 4` on `p = Bernoulli(5 / 8)` and
-- `q = Bernoulli(1 / 2)`: `renyiMoment 2 p q = 17 / 16` matches `1 + (1 / 4) ^ 2` with equality
-- and is strictly below `prestRenyiBound 2 (1 / 4) = 31 / 27`.
private example :
    let p : PMF Bool := PMF.coin ⟨5 / 8, by norm_num, by norm_num⟩
    let q : PMF Bool := PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩
    renyiMoment 2 p q = ENNReal.ofReal (17 / 16 : ℝ) ∧
      renyiMoment 2 p q ≤ ENNReal.ofReal (1 + (1 / 4 : ℝ) ^ 2) ∧
      renyiMoment 2 p q < ENNReal.ofReal (prestRenyiBound 2 (1 / 4)) ∧
      prestRenyiBound 2 (1 / 4) = 31 / 27 := by
  intro p q
  have hlo (b : Bool) : ENNReal.ofReal (1 - (1 / 4 : ℝ)) * q b ≤ p b := by
    cases b <;> simp only [p, q, PMF.coin_apply, ↓reduceIte, Bool.false_eq_true] <;>
      rw [← ENNReal.ofReal_mul (by norm_num)] <;> exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hhi (b : Bool) : p b ≤ ENNReal.ofReal (1 + (1 / 4 : ℝ)) * q b := by
    cases b <;> simp only [p, q, PMF.coin_apply, ↓reduceIte, Bool.false_eq_true] <;>
      rw [← ENNReal.ofReal_mul (by norm_num)] <;> exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hmom : renyiMoment 2 p q = ENNReal.ofReal (17 / 16 : ℝ) := by
    rw [renyiMoment, tsum_bool, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_one]
    simp only [p, q, PMF.coin_apply, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hprest : prestRenyiBound 2 (1 / 4) = 31 / 27 := by unfold prestRenyiBound; norm_num
  refine ⟨hmom, renyiMoment_two_le_one_add_sq (by norm_num) hlo hhi, ?_, hprest⟩
  rw [hmom, hprest]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

end Witness

end Cslib.Probability
