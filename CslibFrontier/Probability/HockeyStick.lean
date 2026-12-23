/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.PMF.SupportTsum
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.ENNRealToReal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hockey-stick divergence of discrete distributions

For discrete distributions `p, q : PMF α` and a scale factor `c : ℝ≥0∞`, the *hockey-stick
divergence* `hockeyStick c p q = ∑' a, (p a - c * q a)` is the total truncated excess of `p` over
`c · q`. At `c = 1` it is total variation distance
(`hockeyStick_one_le_iff_closeTo`), and at `c = exp ε` it is the optimal additive slack `δ` for
`(ε, δ)`-differential privacy (`forall_toOuterMeasure_le_iff_hockeyStick_le`, [DworkRoth2014]).

## Main definitions

* `Cslib.Probability.PMF.hockeyStick`: the hockey-stick divergence `∑' a, (p a - c * q a)`.

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_le_mul_add_hockeyStick`,
  `Cslib.Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le`: variational event
  characterization.
* `Cslib.Probability.PMF.hockeyStick_eq_zero_iff`,
  `Cslib.Probability.PMF.hockeyStick_one_le_iff_closeTo`: pure-ratio and `c = 1` characterizations.
* `Cslib.Probability.PMF.tsum_mul_le_mul_tsum_mul_add_hockeyStick`,
  `Cslib.Probability.PMF.tsum_mul_le_add_of_closeTo`: `[0, 1]`-valued expectation transfer.
* `Cslib.Probability.PMF.hockeyStick_eq_efDiv`: identification as a Csiszár `f`-divergence.
* `Cslib.Probability.PMF.hockeyStick_bind_le`, `Cslib.Probability.PMF.hockeyStick_map_le`:
  data processing via `FDivergence`.
* `Cslib.Probability.PMF.hockeyStick_mul_le`: multiplicative triangle inequality across an
  intermediate distribution.
* `Cslib.Probability.PMF.hockeyStick_bind_pair_le`: adaptive two-stage composition.
* `Cslib.Probability.PMF.hockeyStick_le_of_one_sub_mul_le`: mixture / conditioning transfer
  under pointwise `(1 - δ) * p₀ ≤ p` and `(1 - δ) * q₀ ≤ q`.
* `Cslib.Probability.PMF.exists_subprob_of_hockeyStick_le`: decomposition of a pair with symmetric
  hockey-stick bound `δ` at `c ≥ 1` into `c`-close sub-probability weights with equal total mass
  retaining `1 - δ` mass.
* `Cslib.Probability.tsum_tsub_le_mul_rpow_tsum`,
  `Cslib.Probability.PMF.hockeyStick_le_mul_rpow_tsum`,
  `Cslib.Probability.PMF.hockeyStick_le_sharp_mul_rpow_tsum`: Markov and weighted-AM-GM
  power-ratio moment bounds for truncated excess / hockey-stick divergence (the analytic step
  underlying [CanonneKamathSteinke2020, Proposition 12]).

## References

* [CanonneKamathSteinke2020]
* [DworkRoth2014]
* [KairouzOhViswanath2017]
-/

public section

open scoped ENNReal

namespace Cslib.Probability

section MomentBound

variable {α : Type*}

/-- Pointwise weighted-AM-GM likelihood-ratio step (used in the proof of
[CanonneKamathSteinke2020, Proposition 12]): for `t ≥ 0`,
`p - exp ε' · q ≤ exp (-t ε') / (t + 1) · (t / (t + 1)) ^ t · p · (p / q) ^ t`. -/
private theorem tsub_mul_exp_le_sharp_mul_rpow {t : ℝ} (ht : 0 ≤ t) (ε' : ℝ) (p q : ℝ≥0∞) :
    p - ENNReal.ofReal (Real.exp ε') * q ≤
      ENNReal.ofReal (Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t) * (p * (p / q) ^ t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  set E := ENNReal.ofReal (Real.exp ε')
  rcases le_or_gt p (E * q) with h | h
  · simp [tsub_eq_zero_of_le h]
  have ht1 : 0 < t + 1 := by linarith
  have hC_ne : ENNReal.ofReal (Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (mul_pos (div_pos (Real.exp_pos _) ht1) (Real.rpow_pos_of_pos (div_pos ht ht1) _))).ne'
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hq_top : q ≠ ⊤ := by rintro rfl; rw [ENNReal.mul_top hE0] at h; exact not_top_lt h
  have hp_ne : p ≠ 0 := h.ne_bot
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp [ENNReal.top_div_of_ne_top hq_top, ENNReal.top_rpow_of_pos ht, ENNReal.mul_top hC_ne]
  rcases eq_or_ne q 0 with rfl | hq_ne
  · simp [ENNReal.div_zero hp_ne, ENNReal.top_rpow_of_pos ht, ENNReal.mul_top hp_ne,
      ENNReal.mul_top hC_ne]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  set a := Real.exp ε' * q.toReal
  have ha_pos : 0 < a := mul_pos (Real.exp_pos _) hq_pos
  set x := t / (t + 1) * (p.toReal / a)
  have hx_pos : 0 < x := mul_pos (div_pos ht ht1) (div_pos hp_pos ha_pos)
  have ham := Real.geom_mean_le_arith_mean2_weighted (div_pos ht ht1).le
    (div_pos zero_lt_one ht1).le zero_le_one (Real.rpow_nonneg hx_pos.le (t + 1))
    (show t / (t + 1) + 1 / (t + 1) = 1 by field_simp [ht1.ne'])
  rw [Real.one_rpow, one_mul, ← Real.rpow_mul hx_pos.le, mul_one_div_cancel ht1.ne',
    Real.rpow_one, mul_one] at ham
  have hmul := mul_le_mul_of_nonneg_left ham (mul_pos ha_pos (div_pos ht1 ht)).le
  have hpow : (p.toReal / a) ^ t = Real.exp (-(t * ε')) * (p.toReal / q.toReal) ^ t := by
    rw [show p.toReal / a = Real.exp (-ε') * (p.toReal / q.toReal) by
        dsimp [a]; rw [Real.exp_neg]; field_simp,
      Real.mul_rpow (Real.exp_pos _).le (div_pos hp_pos hq_pos).le,
      ← Real.exp_mul, neg_mul, mul_comm ε' t]
  have hreal : p.toReal ≤ Real.exp ε' * q.toReal +
      Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t *
        (p.toReal * (p.toReal / q.toReal) ^ t) := by
    calc p.toReal = a * ((t + 1) / t) * x := by dsimp [x]; field_simp
      _ ≤ a * ((t + 1) / t) * (t / (t + 1) + 1 / (t + 1) * x ^ (t + 1)) := hmul
      _ = a + 1 / (t + 1) * (t / (t + 1)) ^ t * (p.toReal * (p.toReal / a) ^ t) := by
          dsimp [x]
          rw [Real.mul_rpow (div_pos ht ht1).le (div_pos hp_pos ha_pos).le,
            Real.rpow_add_one (div_pos ht ht1).ne', Real.rpow_add_one (div_pos hp_pos ha_pos).ne']
          field_simp
      _ = Real.exp ε' * q.toReal + Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t *
            (p.toReal * (p.toReal / q.toReal) ^ t) := by
          rw [hpow]; dsimp [a]; ring
  have hr_top : (p / q) ^ t ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ht.le (ENNReal.div_ne_top hp_top hq_ne)
  rw [tsub_le_iff_left]
  dsimp only [E]
  ennreal_to_real using hreal

/-- Pointwise Markov bound for likelihood ratios: either `p ≤ exp ε' · q`, or the excess is
controlled by `exp (-t ε') · p · (p / q) ^ t`. -/
private theorem tsub_mul_exp_le_mul_rpow {t : ℝ} (ht : 0 ≤ t) (ε' : ℝ) (p q : ℝ≥0∞) :
    p - ENNReal.ofReal (Real.exp ε') * q ≤
      ENNReal.ofReal (Real.exp (-(t * ε'))) * (p * (p / q) ^ t) := by
  refine (tsub_mul_exp_le_sharp_mul_rpow ht ε' p q).trans ?_
  gcongr
  have ht1 : 0 < t + 1 := by linarith
  calc Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t
      = Real.exp (-(t * ε')) * (1 / (t + 1)) * (t / (t + 1)) ^ t := by ring
    _ ≤ Real.exp (-(t * ε')) * 1 * 1 := by
        gcongr
        · exact (div_le_one ht1).mpr (by linarith)
        · exact Real.rpow_le_one (div_nonneg ht ht1.le) ((div_le_one ht1).mpr (by linarith)) ht
    _ = Real.exp (-(t * ε')) := by ring

/-- **Markov conversion from power-ratio moments to truncated excess**: for `t ≥ 0` and any mass
functions `p, q : α → ℝ≥0∞`,
`∑' a, (p a - exp ε' · q a) ≤ exp (-t ε') · ∑' a, p a · (p a / q a) ^ t`. -/
theorem tsum_tsub_le_mul_rpow_tsum {t : ℝ} (ht : 0 ≤ t) (ε' : ℝ) (p q : α → ℝ≥0∞) :
    ∑' a, (p a - ENNReal.ofReal (Real.exp ε') * q a) ≤
      ENNReal.ofReal (Real.exp (-(t * ε'))) * ∑' a, p a * (p a / q a) ^ t := by
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun a => tsub_mul_exp_le_mul_rpow ht ε' (p a) (q a)

end MomentBound

namespace PMF

variable {α β : Type*}

/-- The hockey-stick divergence `∑' a, (p a - c * q a)` of `p` from `q` at factor `c`. -/
@[expose] noncomputable def hockeyStick (c : ℝ≥0∞) (p q : PMF α) : ℝ≥0∞ :=
  ∑' a, (p a - c * q a)

theorem hockeyStick_def (c : ℝ≥0∞) (p q : PMF α) :
    hockeyStick c p q = ∑' a, (p a - c * q a) :=
  rfl

/-- On a finite type, the hockey-stick divergence is an ordinary finite sum. -/
theorem hockeyStick_eq_sum [Fintype α] (c : ℝ≥0∞) (p q : PMF α) :
    hockeyStick c p q = ∑ a, (p a - c * q a) :=
  tsum_fintype _

theorem hockeyStick_le_one (c : ℝ≥0∞) (p q : PMF α) : hockeyStick c p q ≤ 1 :=
  (tsum_le_tsum fun _ => tsub_le_self).trans p.tsum_coe.le

theorem hockeyStick_ne_top (c : ℝ≥0∞) (p q : PMF α) : hockeyStick c p q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one c p q)

/-- Every event `S` satisfies `p(S) ≤ c · q(S) + hockeyStick c p q`. -/
theorem toOuterMeasure_le_mul_add_hockeyStick (c : ℝ≥0∞) (p q : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ c * q.toOuterMeasure S + hockeyStick c p q := by
  calc p.toOuterMeasure S = ∑' a, S.indicator p a := _root_.PMF.toOuterMeasure_apply p S
    _ ≤ ∑' a, (c * S.indicator q a + (p a - c * q a)) :=
      tsum_le_tsum fun a => by by_cases ha : a ∈ S <;> simp [ha, le_add_tsub]
    _ = c * q.toOuterMeasure S + hockeyStick c p q := by
      rw [tsum_add, ENNReal.tsum_mul_left, _root_.PMF.toOuterMeasure_apply, hockeyStick]

/-- For a finite factor `c`, the event bounds `p(S) ≤ c · q(S) + δ` hold for all events `S`
if and only if `hockeyStick c p q ≤ δ`. The event `{a | c · q a < p a}` attains the excess. -/
theorem forall_toOuterMeasure_le_iff_hockeyStick_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (p q : PMF α)
    (δ : ℝ≥0∞) :
    (∀ S : Set α, p.toOuterMeasure S ≤ c * q.toOuterMeasure S + δ) ↔ hockeyStick c p q ≤ δ := by
  classical
  constructor
  · intro h
    set T : Set α := {a | c * q a < p a}
    have hsplit : p.toOuterMeasure T = c * q.toOuterMeasure T + hockeyStick c p q := by
      rw [_root_.PMF.toOuterMeasure_apply, _root_.PMF.toOuterMeasure_apply, hockeyStick,
        ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ T
      · simpa only [Set.indicator_of_mem ha] using (add_tsub_cancel_of_le ha.le).symm
      · simpa [Set.indicator_of_notMem ha] using (tsub_eq_zero_of_le (not_lt.mp ha)).symm
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hc (toOuterMeasure_ne_top q T))).mp
      (hsplit ▸ h T)
  · exact fun h S => (toOuterMeasure_le_mul_add_hockeyStick c p q S).trans (add_le_add le_rfl h)

/-- The hockey-stick divergence vanishes if and only if `p` is pointwise bounded by `c · q`. -/
theorem hockeyStick_eq_zero_iff (c : ℝ≥0∞) (p q : PMF α) :
    hockeyStick c p q = 0 ↔ ∀ a, p a ≤ c * q a := by
  rw [hockeyStick, tsum_eq_zero_iff]
  exact forall_congr' fun _ => tsub_eq_zero_iff_le

/-- For `1 ≤ c`, a distribution has zero hockey-stick divergence from itself. -/
theorem hockeyStick_self {c : ℝ≥0∞} (hc : 1 ≤ c) (p : PMF α) : hockeyStick c p p = 0 :=
  (hockeyStick_eq_zero_iff c p p).mpr fun _ => le_mul_of_one_le_left' hc

/-- The hockey-stick divergence is antitone in the scale factor `c`. -/
theorem hockeyStick_anti {c₁ c₂ : ℝ≥0∞} (hc : c₁ ≤ c₂) (p q : PMF α) :
    hockeyStick c₂ p q ≤ hockeyStick c₁ p q :=
  tsum_le_tsum fun a => tsub_le_tsub_left (mul_le_mul_of_nonneg_right hc zero_le) (p a)

/-- At `c = 1`, the hockey-stick divergence characterizes statistical closeness (`CloseTo`). -/
theorem hockeyStick_one_le_iff_closeTo {α : Type*} (p q : PMF α) (δ : ℝ≥0∞) :
    hockeyStick 1 p q ≤ δ ↔ CloseTo p q δ := by
  simpa [hockeyStick] using closeTo_iff_tsum_tsub_le.symm

/-- At `c = 1`, the hockey-stick divergence is symmetric. -/
theorem hockeyStick_one_comm (p q : PMF α) : hockeyStick 1 p q = hockeyStick 1 q p := by
  simpa [hockeyStick] using tsum_tsub_comm p q

/-- Expectations of a `[0, 1]`-valued function under `p` and `q` differ by at most the
hockey-stick divergence: `E_p[g] ≤ c · E_q[g] + hockeyStick c p q`. -/
theorem tsum_mul_le_mul_tsum_mul_add_hockeyStick (c : ℝ≥0∞) (p q : PMF α) {g : α → ℝ≥0∞}
    (hg : ∀ a, g a ≤ 1) :
    ∑' a, p a * g a ≤ c * ∑' a, q a * g a + hockeyStick c p q := by
  calc ∑' a, p a * g a ≤ ∑' a, (c * (q a * g a) + (p a - c * q a)) := by
        refine tsum_le_tsum fun a => ?_
        calc p a * g a ≤ (c * q a + (p a - c * q a)) * g a := by gcongr; exact le_add_tsub
          _ = c * (q a * g a) + (p a - c * q a) * g a := by ring
          _ ≤ c * (q a * g a) + (p a - c * q a) := by
            gcongr; exact mul_le_of_le_one_right' (hg a)
    _ = c * ∑' a, q a * g a + hockeyStick c p q := by
        rw [tsum_add, ENNReal.tsum_mul_left, hockeyStick]

/-- Expectations of `[0, 1]`-valued functions differ by at most `δ` under `CloseTo p q δ`. -/
theorem tsum_mul_le_add_of_closeTo {p q : PMF α} {δ : ℝ≥0∞} (hδ : CloseTo p q δ)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    ∑' a, p a * g a ≤ ∑' a, q a * g a + δ := by
  simpa only [one_mul] using (tsum_mul_le_mul_tsum_mul_add_hockeyStick 1 p q hg).trans
    (add_le_add le_rfl ((hockeyStick_one_le_iff_closeTo p q δ).mpr hδ))

/-- Identification of finite-factor hockey-stick divergence as a Csiszár `f`-divergence with
generator `hockeyStickGen c.toReal` and recession slope `1`. -/
theorem hockeyStick_eq_efDiv {c : ℝ≥0∞} (hc : c ≠ ⊤) (p q : PMF α) :
    hockeyStick c p q = efDiv (hockeyStickGen c.toReal) 1 p q := by
  rw [hockeyStick, efDiv_eq_tsum]
  refine tsum_congr fun a => ?_
  rcases eq_or_ne (q a) 0 with hqa | hqa
  · simp [hqa]
  · rw [efDivTerm_of_ne_zero _ _ hqa, hockeyStickGen]
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
    have hmax : (q a).toReal * max ((p a).toReal / (q a).toReal - c.toReal) 0 =
        max ((p a).toReal - c.toReal * (q a).toReal) 0 := by
      rw [mul_max_of_nonneg _ _ hq_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hq_pos.ne',
        mul_comm (q a).toReal c.toReal]
    conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal (q.apply_ne_top a)]
    rw [← ENNReal.ofReal_mul hq_pos.le, hmax, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero,
      ENNReal.ofReal_sub _ (mul_nonneg ENNReal.toReal_nonneg hq_pos.le),
      ENNReal.ofReal_toReal (p.apply_ne_top a), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hc, ENNReal.ofReal_toReal (q.apply_ne_top a)]

/-- Identification of infinite-factor hockey-stick divergence (`c = ⊤`) as a Csiszár
`f`-divergence with zero generator and recession slope `1`. -/
private theorem hockeyStick_top_eq_efDiv (p q : PMF α) :
    hockeyStick ⊤ p q = efDiv (fun _ => 0) 1 p q := by
  rw [hockeyStick, efDiv_eq_tsum]
  refine tsum_congr fun a => ?_
  rcases eq_or_ne (q a) 0 with hqa | hqa
  · simp [hqa]
  · simp [efDivTerm_of_ne_zero _ _ hqa, ENNReal.top_mul hqa]

/-- **Data processing**: applying a Markov kernel `K` cannot increase the hockey-stick
divergence, specialized from `efDiv_bind_le`. -/
theorem hockeyStick_bind_le (c : ℝ≥0∞) (p q : PMF α) (K : α → PMF β) :
    hockeyStick c (p.bind K) (q.bind K) ≤ hockeyStick c p q := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · rw [hockeyStick_top_eq_efDiv, hockeyStick_top_eq_efDiv]
    exact efDiv_bind_le isFDivGen_zero_one p q K
  · rw [hockeyStick_eq_efDiv hc, hockeyStick_eq_efDiv hc]
    exact efDiv_bind_le (isFDivGen_hockeyStickGen c.toReal) p q K

/-- Deterministic post-processing cannot increase the hockey-stick divergence. -/
theorem hockeyStick_map_le (c : ℝ≥0∞) (p q : PMF α) (f : α → β) :
    hockeyStick c (p.map f) (q.map f) ≤ hockeyStick c p q := by
  simpa only [_root_.PMF.bind_pure_comp] using hockeyStick_bind_le c p q (_root_.PMF.pure ∘ f)

/-- **Multiplicative triangle inequality** (group privacy step): comparing `p` to `r` at factor
`c₁ * c₂` is bounded by `hockeyStick c₁ p q + c₁ * hockeyStick c₂ q r`. -/
theorem hockeyStick_mul_le (c₁ c₂ : ℝ≥0∞) (p q r : PMF α) :
    hockeyStick (c₁ * c₂) p r ≤ hockeyStick c₁ p q + c₁ * hockeyStick c₂ q r := by
  rw [hockeyStick, hockeyStick, hockeyStick, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [tsub_le_iff_left]
  calc p a ≤ c₁ * q a + (p a - c₁ * q a) := le_add_tsub
    _ ≤ c₁ * (c₂ * r a + (q a - c₂ * r a)) + (p a - c₁ * q a) := by
        gcongr; exact le_add_tsub
    _ = c₁ * c₂ * r a + ((p a - c₁ * q a) + c₁ * (q a - c₂ * r a)) := by ring

/-- **Mixture / conditioning transfer for hockey-stick divergence**: if `(1 - δ) * p₀ ≤ p` and
`(1 - δ) * q₀ ≤ q` pointwise, then
`hockeyStick c p q ≤ δ + (1 - δ) * hockeyStick c p₀ q₀`. -/
theorem hockeyStick_le_of_one_sub_mul_le (c δ : ℝ≥0∞) {p q p₀ q₀ : PMF α}
    (hp : ∀ a, (1 - δ) * p₀ a ≤ p a) (hq : ∀ a, (1 - δ) * q₀ a ≤ q a) :
    hockeyStick c p q ≤ δ + (1 - δ) * hockeyStick c p₀ q₀ := by
  have hrem : ∑' a, (p a - (1 - δ) * p₀ a) ≤ δ := by
    have hsum : ∑' a, (p a - (1 - δ) * p₀ a) + (1 - δ) = 1 := by
      calc ∑' a, (p a - (1 - δ) * p₀ a) + (1 - δ)
          = ∑' a, (p a - (1 - δ) * p₀ a) + ∑' a, (1 - δ) * p₀ a := by
            rw [ENNReal.tsum_mul_left, p₀.tsum_coe, mul_one]
        _ = ∑' a, ((p a - (1 - δ) * p₀ a) + (1 - δ) * p₀ a) := tsum_add.symm
        _ = ∑' a, p a := tsum_congr fun a => tsub_add_cancel_of_le (hp a)
        _ = 1 := p.tsum_coe
    have hfin : (1 - δ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    exact (ENNReal.add_le_add_iff_right hfin).mp (hsum.trans_le le_add_tsub)
  calc hockeyStick c p q
      ≤ ∑' a, ((p a - (1 - δ) * p₀ a) + (1 - δ) * (p₀ a - c * q₀ a)) := by
        refine tsum_le_tsum fun a => tsub_le_iff_left.mpr ?_
        calc p a = (p a - (1 - δ) * p₀ a) + (1 - δ) * p₀ a := (tsub_add_cancel_of_le (hp a)).symm
          _ ≤ (p a - (1 - δ) * p₀ a) + (1 - δ) * (c * q₀ a + (p₀ a - c * q₀ a)) := by
              gcongr; exact le_add_tsub
          _ = c * ((1 - δ) * q₀ a) +
                ((p a - (1 - δ) * p₀ a) + (1 - δ) * (p₀ a - c * q₀ a)) := by ring
          _ ≤ c * q a + ((p a - (1 - δ) * p₀ a) + (1 - δ) * (p₀ a - c * q₀ a)) := by
              gcongr; exact hq a
    _ = ∑' a, (p a - (1 - δ) * p₀ a) + (1 - δ) * hockeyStick c p₀ q₀ := by
        rw [tsum_add, ENNReal.tsum_mul_left, hockeyStick]
    _ ≤ δ + (1 - δ) * hockeyStick c p₀ q₀ := add_le_add hrem le_rfl

/-- **Adaptive two-stage composition** for hockey-stick divergence: if `K a` and `L a` have
hockey-stick divergence at most `δ₂` at factor `c₂` for every `a ∈ p.support`, the joint pairs
`(a, b)` have hockey-stick divergence at most `hockeyStick c₁ p q + δ₂` at factor `c₁ * c₂`. -/
theorem hockeyStick_bind_pair_le {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ ⊤)
    (p q : PMF α) {K L : α → PMF β} {δ₂ : ℝ≥0∞}
    (hKL : ∀ a ∈ p.support, hockeyStick c₂ (K a) (L a) ≤ δ₂) :
    hockeyStick (c₁ * c₂)
      (p.bind fun a => (K a).bind fun b => _root_.PMF.pure (a, b))
      (q.bind fun a => (L a).bind fun b => _root_.PMF.pure (a, b)) ≤
      hockeyStick c₁ p q + δ₂ := by
  rw [← forall_toOuterMeasure_le_iff_hockeyStick_le (ENNReal.mul_ne_top hc₁ hc₂)]
  intro S
  have hsec (M : α → PMF β) (a : α) :
      ((M a).bind fun b => _root_.PMF.pure (a, b)).toOuterMeasure S =
        (M a).toOuterMeasure (Prod.mk a ⁻¹' S) :=
    _root_.PMF.toOuterMeasure_map_apply (Prod.mk a) (M a) S
  simp only [_root_.PMF.toOuterMeasure_bind_apply, hsec]
  set A : α → ℝ≥0∞ := fun a => (K a).toOuterMeasure (Prod.mk a ⁻¹' S)
  set B : α → ℝ≥0∞ := fun a => (L a).toOuterMeasure (Prod.mk a ⁻¹' S)
  have hA (a : α) (ha : a ∈ p.support) : A a ≤ min 1 (c₂ * B a) + δ₂ := by
    rw [← min_add_add_right]
    exact le_min ((toOuterMeasure_le_one _ _).trans le_self_add)
      ((toOuterMeasure_le_mul_add_hockeyStick c₂ (K a) (L a) _).trans
        (add_le_add le_rfl (hKL a ha)))
  calc ∑' a, p a * A a
      ≤ ∑' a, p a * (min 1 (c₂ * B a) + δ₂) := tsum_mul_mono_support p hA
    _ = ∑' a, p a * min 1 (c₂ * B a) + δ₂ := by
        simpa only [one_mul] using tsum_mul_affine p (fun a => min 1 (c₂ * B a)) 1 δ₂
    _ ≤ (c₁ * ∑' a, q a * min 1 (c₂ * B a) + hockeyStick c₁ p q) + δ₂ :=
        add_le_add (tsum_mul_le_mul_tsum_mul_add_hockeyStick c₁ p q fun _ => min_le_left _ _) le_rfl
    _ ≤ (c₁ * ∑' a, q a * (c₂ * B a) + hockeyStick c₁ p q) + δ₂ := by
        gcongr with a; exact min_le_right _ _
    _ = c₁ * c₂ * ∑' a, q a * B a + (hockeyStick c₁ p q + δ₂) := by
        simp only [add_assoc, mul_left_comm _ c₂, ENNReal.tsum_mul_left, mul_assoc]

/-- **Power-ratio moment bound for `PMF` hockey-stick divergence** (analytic step toward
[CanonneKamathSteinke2020, Proposition 12]): for `t ≥ 0`, `hockeyStick (exp ε') p q` is bounded by
`exp (-t ε') / (t + 1) · (t / (t + 1)) ^ t · ∑' a, p a · (p a / q a) ^ t`. -/
theorem hockeyStick_le_sharp_mul_rpow_tsum {t : ℝ} (ht : 0 ≤ t) (ε' : ℝ) (p q : PMF α) :
    hockeyStick (ENNReal.ofReal (Real.exp ε')) p q ≤
      ENNReal.ofReal (Real.exp (-(t * ε')) / (t + 1) * (t / (t + 1)) ^ t) *
        ∑' a, p a * (p a / q a) ^ t := by
  rw [hockeyStick, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun a => tsub_mul_exp_le_sharp_mul_rpow ht ε' (p a) (q a)

/-- **Markov conversion** for `PMF`s: `hockeyStick (exp ε') p q` is bounded by `exp (-t ε')` times
the power-ratio moment `∑' a, p a · (p a / q a) ^ t`. -/
theorem hockeyStick_le_mul_rpow_tsum {t : ℝ} (ht : 0 ≤ t) (ε' : ℝ) (p q : PMF α) :
    hockeyStick (ENNReal.ofReal (Real.exp ε')) p q ≤
      ENNReal.ofReal (Real.exp (-(t * ε'))) * ∑' a, p a * (p a / q a) ^ t :=
  tsum_tsub_le_mul_rpow_tsum ht ε' p q

/-! ### Sub-probability decomposition -/

section Subprob

private theorem min_le_mul_min {c : ℝ≥0∞} (hc : 1 ≤ c) (x y : ℝ≥0∞) :
    min y (c * x) ≤ c * min x (c * y) := by
  rcases le_total x (c * y) with h | h
  · simpa only [min_eq_left h] using min_le_right y (c * x)
  · simpa only [min_eq_right h] using (min_le_left y (c * x)).trans
      ((le_mul_of_one_le_left' hc).trans (le_mul_of_one_le_left' hc))

private theorem exists_mix {P : α → ℝ≥0∞} {c : ℝ≥0∞} (hc : 1 ≤ c) (p₀ q₀ : α → ℝ≥0∞)
    (hp₀ : ∀ a, p₀ a ≤ P a) (hpq : ∀ a, p₀ a ≤ c * q₀ a) (hqp : ∀ a, q₀ a ≤ c * p₀ a)
    (hfin : ∑' a, p₀ a ≠ ⊤) (hlt : ∑' a, q₀ a < ∑' a, p₀ a) :
    ∃ p : α → ℝ≥0∞, (∀ a, p a ≤ P a) ∧ (∀ a, p a ≤ c * q₀ a) ∧ (∀ a, q₀ a ≤ c * p a) ∧
      ∑' a, p a = ∑' a, q₀ a := by
  set u : α → ℝ≥0∞ := fun a => min (p₀ a) (q₀ a)
  have hup : ∀ a, u a ≤ p₀ a := fun a => min_le_left _ _
  have huq : ∀ a, u a ≤ q₀ a := fun a => min_le_right _ _
  have hfq : ∑' a, q₀ a ≠ ⊤ := ne_top_of_lt hlt
  have hfu : ∑' a, u a ≠ ⊤ := ne_top_of_le_ne_top hfin (tsum_le_tsum hup)
  set mp := ∑' a, p₀ a with hmp
  set mq := ∑' a, q₀ a
  set mu := ∑' a, u a with hmu
  have hmuq : mu.toReal ≤ mq.toReal := (ENNReal.toReal_le_toReal hfu hfq).mpr (tsum_le_tsum huq)
  have hmqp : mq.toReal < mp.toReal := (ENNReal.toReal_lt_toReal hfq hfin).mpr hlt
  have hden : 0 < mp.toReal - mu.toReal := by linarith
  set s := (mp.toReal - mq.toReal) / (mp.toReal - mu.toReal)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hsden : s * (mp.toReal - mu.toReal) = mp.toReal - mq.toReal := div_mul_cancel₀ _ hden.ne'
  have hθ : ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hs0, sub_add_cancel, ENNReal.ofReal_one]
  have hcu (a : α) : q₀ a ≤ c * u a := by
    rcases le_total (p₀ a) (q₀ a) with h | h
    · simpa only [u, min_eq_left h] using hqp a
    · simpa only [u, min_eq_right h] using le_mul_of_one_le_left' hc
  refine ⟨fun a => ENNReal.ofReal (1 - s) * p₀ a + ENNReal.ofReal s * u a, fun a => ?_,
    fun a => ?_, fun a => ?_, ?_⟩
  · calc ENNReal.ofReal (1 - s) * p₀ a + ENNReal.ofReal s * u a
        ≤ ENNReal.ofReal (1 - s) * P a + ENNReal.ofReal s * P a := by
          gcongr; exacts [hp₀ a, (hup a).trans (hp₀ a)]
      _ = P a := by rw [← add_mul, hθ, one_mul]
  · calc ENNReal.ofReal (1 - s) * p₀ a + ENNReal.ofReal s * u a
        ≤ ENNReal.ofReal (1 - s) * (c * q₀ a) + ENNReal.ofReal s * (c * q₀ a) := by
          gcongr; exacts [hpq a, (huq a).trans (le_mul_of_one_le_left' hc)]
      _ = c * q₀ a := by rw [← add_mul, hθ, one_mul]
  · calc q₀ a = ENNReal.ofReal (1 - s) * q₀ a + ENNReal.ofReal s * q₀ a := by
          rw [← add_mul, hθ, one_mul]
      _ ≤ ENNReal.ofReal (1 - s) * (c * p₀ a) + ENNReal.ofReal s * (c * u a) := by
          gcongr; exacts [hqp a, hcu a]
      _ = c * (ENNReal.ofReal (1 - s) * p₀ a + ENNReal.ofReal s * u a) := by ring
  · rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← hmp, ← hmu,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hfu, ← ENNReal.ofReal_toReal hfq,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hs0,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        (mul_nonneg hs0 ENNReal.toReal_nonneg)]
    congr 1
    linear_combination -hsden

/-- **Sub-probability decomposition**: if both hockey-stick divergences of `P` and `Q` at factor
`c ≥ 1` are at most `δ`, there exist sub-probability weights `p ≤ P` and `q ≤ Q` whose likelihood
ratio lies in `[c⁻¹, c]`, with equal total mass `∑' p = ∑' q` and `1 ≤ ∑' p + δ`. -/
theorem exists_subprob_of_hockeyStick_le (P Q : PMF α) {c : ℝ≥0∞} (hc : 1 ≤ c) {δ : ℝ≥0∞}
    (hPQ : hockeyStick c P Q ≤ δ) (hQP : hockeyStick c Q P ≤ δ) :
    ∃ p q : α → ℝ≥0∞, (∀ a, p a ≤ P a) ∧ (∀ a, q a ≤ Q a) ∧ (∀ a, p a ≤ c * q a) ∧
      (∀ a, q a ≤ c * p a) ∧ ∑' a, p a = ∑' a, q a ∧ 1 ≤ ∑' a, p a + δ := by
  have hmass : ∀ P Q : PMF α, hockeyStick c P Q ≤ δ →
      1 ≤ ∑' a, min (P a) (c * Q a) + δ := fun P Q h => by
    calc (1 : ℝ≥0∞) = ∑' a, P a := P.tsum_coe.symm
      _ = hockeyStick c P Q + ∑' a, min (P a) (c * Q a) := by
          rw [hockeyStick, ← tsum_add]
          exact tsum_congr fun a => tsub_add_min.symm
      _ ≤ ∑' a, min (P a) (c * Q a) + δ := by rw [add_comm]; gcongr
  have hpq : ∀ a, min (P a) (c * Q a) ≤ c * min (Q a) (c * P a) := fun a => min_le_mul_min hc _ _
  have hqp : ∀ a, min (Q a) (c * P a) ≤ c * min (P a) (c * Q a) := fun a => min_le_mul_min hc _ _
  rcases lt_trichotomy (∑' a, min (P a) (c * Q a)) (∑' a, min (Q a) (c * P a)) with hlt | heq | hgt
  · obtain ⟨q, hqQ, hqp', hpq', hsum⟩ := exists_mix hc _ _ (fun a => min_le_left _ _) hqp hpq
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((tsum_le_tsum fun a => min_le_left _ _).trans Q.tsum_coe.le)) hlt
    exact ⟨_, q, fun a => min_le_left _ _, hqQ, hpq', hqp', hsum.symm, hmass P Q hPQ⟩
  · exact ⟨_, _, fun a => min_le_left _ _, fun a => min_le_left _ _, hpq, hqp, heq,
      hmass P Q hPQ⟩
  · obtain ⟨p, hpP, hpq', hqp', hsum⟩ := exists_mix hc _ _ (fun a => min_le_left _ _) hpq hqp
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((tsum_le_tsum fun a => min_le_left _ _).trans P.tsum_coe.le)) hgt
    exact ⟨p, _, hpP, fun a => min_le_left _ _, hpq', hqp', hsum, hsum ▸ hmass Q P hQP⟩

end Subprob

end PMF

end Cslib.Probability
