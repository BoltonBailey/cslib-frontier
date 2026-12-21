/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation

import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kullback–Leibler and mutual-information bounds for pure differential privacy

Pure `(ε, 0)`-differential privacy constrains the Kullback–Leibler divergence between adjacent
output distributions quadratically in `ε`, and bounds the mutual information between a dataset and
a mechanism's output linearly in `ε n`.

* **Expected privacy loss / KL divergence ([Vadhan2016, §2.2, Claim 2.5, pp. 16–17]):** if two
  finite distributions `p, q : PMF R` satisfy `p r ≤ exp ε · q r` and `q r ≤ exp ε · p r` for
  every `r`, then their symmetrized Kullback–Leibler divergence satisfies
  `D(p ‖ q) + D(q ‖ p) ≤ 2 ε (1 - exp (-ε))` (`klDiv_add_klDiv_le_of_le_mul`). In particular,
  for any pure `(ε, 0)`-differentially private mechanism `M : D → PMF R` on a finite output type
  and mutually adjacent inputs `Adj x y` and `Adj y x`, the output laws satisfy
  `D(M x ‖ M y) + D(M y ‖ M x) ≤ 2 ε (1 - exp (-ε))`
  (`DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure`) and hence `D(M x ‖ M y) ≤ 2 ε²`
  (`DifferentiallyPrivate.klDiv_le_of_pure`), holding for all `ε ≥ 0` (removing the manuscript's
  `ε ≤ 1` side condition, and deriving `0 ≤ ε` on the adjacent pair).
* **Mutual information ([Vadhan2016, §9.2, Theorem 9.5, pp. 76–77]):** if `M : (ι → X) → PMF Y`
  is `(ε, 0)`-differentially private for `HammingAdjacent` over finite `ι`, `X`, and `Y`, then
  group privacy (`DifferentiallyPrivate.hammingDist_le_of_pure`) bounds `D(M x ‖ M x₀)` by
  `n · ε` nats for every dataset `x`, and
  `Cslib.Probability.PMF.mutualInfo_bind_mul_log_two_le_of_klDiv_le`
  yields `I(X; M(X)) ≤ n · ε / log 2` (`DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure`)
  and `I(X; M(X)) ≤ (3 / 2) · ε · n` (`DifferentiallyPrivate.mutualInfo_le_of_pure`) in bits for
  every input distribution `μ : PMF (ι → X)`.

## Main results

* `Cslib.Privacy.klDiv_le_of_apply_le`: pointwise likelihood-ratio bound `p ≤ exp B · q` implies
  `klDiv p.toMeasure q.toMeasure ≤ ofReal B`.
* `Cslib.Privacy.klDiv_add_klDiv_le_of_le_mul`: symmetrized KL bound `2 ε (1 - exp (-ε))` for
  `ε`-indistinguishable finite distributions.
* `Cslib.Privacy.DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure`,
  `Cslib.Privacy.DifferentiallyPrivate.klDiv_le_of_pure`: [Vadhan2016, Claim 2.5].
* `Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure`,
  `Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_of_pure`: [Vadhan2016, Theorem 9.5].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §2.2 Claim 2.5 (pp. 16–17)
  and §9.2 Theorem 9.5 (pp. 76–77) of the August 9, 2016 tutorial manuscript.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section KLDivergence

variable {R : Type*} [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]

omit [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] in
private theorem support_subset_of_apply_le {p q : PMF R} {B : ℝ}
    (h : ∀ r, p r ≤ ENNReal.ofReal (Real.exp B) * q r) : p.support ⊆ q.support := by
  intro r hr hqr
  exact hr (le_antisymm (by simpa [hqr] using h r) zero_le)

/-- A pointwise likelihood-ratio bound `p r ≤ exp B · q r` on a finite type implies
`klDiv p.toMeasure q.toMeasure ≤ ofReal B` (in nats). -/
theorem klDiv_le_of_apply_le {p q : PMF R} {B : ℝ}
    (h : ∀ r, p r ≤ ENNReal.ofReal (Real.exp B) * q r) :
    InformationTheory.klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal B := by
  let _ := Fintype.ofFinite R
  have hsupp : p.support ⊆ q.support := support_subset_of_apply_le h
  rw [Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ r : R, (p r).toReal * Real.log ((p r).toReal / (q r).toReal)
      ≤ ∑ r : R, (p r).toReal * B := by
        refine Finset.sum_le_sum fun r _ => ?_
        rcases eq_or_ne (p r) 0 with hpr | hpr
        · simp [hpr]
        · have hqr : q r ≠ 0 := hsupp hpr
          have hp_pos : 0 < (p r).toReal := ENNReal.toReal_pos hpr (p.apply_ne_top r)
          have hq_pos : 0 < (q r).toReal := ENNReal.toReal_pos hqr (q.apply_ne_top r)
          have hreal : (p r).toReal ≤ Real.exp B * (q r).toReal := by ennreal_to_real using h r
          have hlog : Real.log ((p r).toReal / (q r).toReal) ≤ B := by
            rw [Real.log_le_iff_le_exp (div_pos hp_pos hq_pos)]
            exact (div_le_iff₀ hq_pos).mpr hreal
          exact mul_le_mul_of_nonneg_left hlog hp_pos.le
    _ = B := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

omit [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] in
private theorem sub_mul_log_div_le {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (hab : a ≤ Real.exp ε * b) (hba : b ≤ Real.exp ε * a) :
    (a - b) * Real.log (a / b) ≤ ε * (1 - Real.exp (-ε)) * (a + b) := by
  wlog hle : b ≤ a generalizing a b
  · have hflip : (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
      rw [← inv_div, Real.log_inv]; ring
    rw [hflip, add_comm a b]
    exact this hb ha hba hab (le_of_not_ge hle)
  have h1e : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
  have hε1 : 0 ≤ ε * (1 - Real.exp (-ε)) := mul_nonneg hε h1e
  have hlog : Real.log (a / b) ≤ ε :=
    (Real.log_le_iff_le_exp (div_pos ha hb)).mpr ((div_le_iff₀ hb).mpr hab)
  have hdiff : a - b ≤ (1 - Real.exp (-ε)) * a := by
    have hb_ge : Real.exp (-ε) * a ≤ b := by
      rw [Real.exp_neg]; exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mpr hab
    linarith
  calc (a - b) * Real.log (a / b)
      ≤ (a - b) * ε := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hle)
    _ ≤ ((1 - Real.exp (-ε)) * a) * ε := mul_le_mul_of_nonneg_right hdiff hε
    _ ≤ ε * (1 - Real.exp (-ε)) * (a + b) := by nlinarith [hε1, hb]

/-- **Symmetrized KL divergence of `ε`-indistinguishable finite distributions**
([Vadhan2016, §2.2, Claim 2.5 proof, p. 17]): if `p r ≤ exp ε · q r` and `q r ≤ exp ε · p r`
for all `r`, then `D(p ‖ q) + D(q ‖ p) ≤ 2 ε (1 - exp (-ε))`. -/
theorem klDiv_add_klDiv_le_of_le_mul {p q : PMF R} {ε : ℝ}
    (hpq : ∀ r, p r ≤ ENNReal.ofReal (Real.exp ε) * q r)
    (hqp : ∀ r, q r ≤ ENNReal.ofReal (Real.exp ε) * p r) :
    InformationTheory.klDiv p.toMeasure q.toMeasure +
        InformationTheory.klDiv q.toMeasure p.toMeasure ≤
      ENNReal.ofReal (2 * ε * (1 - Real.exp (-ε))) := by
  let _ := Fintype.ofFinite R
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul hpq
  have hsupp_pq : p.support ⊆ q.support := support_subset_of_apply_le hpq
  have hsupp_qp : q.support ⊆ p.support := support_subset_of_apply_le hqp
  rw [Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp_pq,
    Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp_qp,
    ← ENNReal.ofReal_add (Probability.PMF.sum_mul_log_div_nonneg hsupp_pq)
      (Probability.PMF.sum_mul_log_div_nonneg hsupp_qp)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm (r : R) :
      (p r).toReal * Real.log ((p r).toReal / (q r).toReal) +
          (q r).toReal * Real.log ((q r).toReal / (p r).toReal) ≤
        ε * (1 - Real.exp (-ε)) * ((p r).toReal + (q r).toReal) := by
    rcases eq_or_ne (p r) 0 with hpr | hpr
    · have hqr : q r = 0 := by by_contra hq0; exact hsupp_qp hq0 hpr
      simp [hpr, hqr]
    · have hqr : q r ≠ 0 := hsupp_pq hpr
      have hsym : (p r).toReal * Real.log ((p r).toReal / (q r).toReal) +
          (q r).toReal * Real.log ((q r).toReal / (p r).toReal) =
          ((p r).toReal - (q r).toReal) * Real.log ((p r).toReal / (q r).toReal) := by
        rw [← inv_div, Real.log_inv]; ring
      rw [hsym]
      exact sub_mul_log_div_le (ENNReal.toReal_pos hpr (p.apply_ne_top r))
        (ENNReal.toReal_pos hqr (q.apply_ne_top r)) hε
        (by ennreal_to_real using hpq r) (by ennreal_to_real using hqp r)
  calc (∑ r : R, (p r).toReal * Real.log ((p r).toReal / (q r).toReal)) +
        ∑ r : R, (q r).toReal * Real.log ((q r).toReal / (p r).toReal)
      = ∑ r : R, ((p r).toReal * Real.log ((p r).toReal / (q r).toReal) +
          (q r).toReal * Real.log ((q r).toReal / (p r).toReal)) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ r : R, ε * (1 - Real.exp (-ε)) * ((p r).toReal + (q r).toReal) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = 2 * ε * (1 - Real.exp (-ε)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Probability.PMF.sum_toReal,
          Probability.PMF.sum_toReal]
        ring

/-- **Symmetrized KL divergence bound for pure DP** ([Vadhan2016, §2.2, Claim 2.5 proof, p. 17]):
if `M : D → PMF R` is `(ε, 0)`-differentially private and `x, y : D` are mutually adjacent
(`Adj x y` and `Adj y x`), then `D(M x ‖ M y) + D(M y ‖ M x) ≤ 2 ε (1 - exp (-ε))`. -/
theorem DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure {D : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {ε : ℝ} (h : DifferentiallyPrivate Adj M ε 0)
    {x y : D} (hxy : Adj x y) (hyx : Adj y x) :
    InformationTheory.klDiv (M x).toMeasure (M y).toMeasure +
        InformationTheory.klDiv (M y).toMeasure (M x).toMeasure ≤
      ENNReal.ofReal (2 * ε * (1 - Real.exp (-ε))) :=
  klDiv_add_klDiv_le_of_le_mul (DifferentiallyPrivate.iff_apply_le.mp h hxy)
    (DifferentiallyPrivate.iff_apply_le.mp h hyx)

/-- **Expected privacy loss / KL divergence bound for pure DP**
([Vadhan2016, §2.2, Claim 2.5, pp. 16–17]): if `M : D → PMF R` is `(ε, 0)`-differentially private
and `x, y : D` are mutually adjacent (`Adj x y` and `Adj y x`), then `D(M x ‖ M y) ≤ 2 ε²`
(holding for all `ε ≥ 0`, without requiring `ε ≤ 1`). -/
theorem DifferentiallyPrivate.klDiv_le_of_pure {D : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {ε : ℝ} (h : DifferentiallyPrivate Adj M ε 0)
    {x y : D} (hxy : Adj x y) (hyx : Adj y x) :
    InformationTheory.klDiv (M x).toMeasure (M y).toMeasure ≤ ENNReal.ofReal (2 * ε ^ 2) := by
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul (DifferentiallyPrivate.iff_apply_le.mp h hxy)
  have h1e : 1 - Real.exp (-ε) ≤ ε := by linarith [Real.add_one_le_exp (-ε)]
  calc InformationTheory.klDiv (M x).toMeasure (M y).toMeasure
      ≤ InformationTheory.klDiv (M x).toMeasure (M y).toMeasure +
          InformationTheory.klDiv (M y).toMeasure (M x).toMeasure := le_self_add
    _ ≤ ENNReal.ofReal (2 * ε * (1 - Real.exp (-ε))) := h.klDiv_add_klDiv_le_of_pure hxy hyx
    _ ≤ ENNReal.ofReal (2 * ε ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)

end KLDivergence

section MutualInformation

/-- **Mutual-information bound for pure DP with the unrounded constant `1 / log 2`**
([Vadhan2016, §9.2, Theorem 9.5 proof, p. 77]): the tighter linear bound derived in the manuscript's
proof before rounding `1 / log 2 ≤ 3 / 2`. For any `(ε, 0)`-differentially private mechanism
`M : (ι → X) → PMF Y` under `HammingAdjacent` and any input distribution `μ : PMF (ι → X)`,
`I(X; M(X)) ≤ |ι| · ε / log 2` (in bits). -/
theorem DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure
    {ι X Y : Type*} [Fintype ι] [Finite X] [Finite Y]
    {M : (ι → X) → PMF Y} {ε : ℝ}
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0) (μ : PMF (ι → X)) :
    Probability.PMF.mutualInfo (μ.bind fun x => (M x).map (x, ·)) ≤
      Fintype.card ι * ε / Real.log 2 := by
  classical
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨x₀, _⟩ := μ.support_nonempty
  have hgroup := hM.hammingDist_le_of_pure (Fintype.card ι)
  have hratio : ∀ x : ι → X, ∀ y : Y,
      M x y ≤ ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * ε)) * M x₀ y := fun x =>
    DifferentiallyPrivate.iff_apply_le.mp hgroup (hammingDist_le_card_fintype (x := x) (y := x₀))
  have hsupp : ∀ x ∈ μ.support, (M x).support ⊆ (M x₀).support := fun x _ =>
    support_subset_of_apply_le (hratio x)
  have hkl : ∀ x ∈ μ.support,
      (InformationTheory.klDiv (M x).toMeasure (M x₀).toMeasure).toReal ≤ Fintype.card ι * ε := by
    intro x _
    have hle := klDiv_le_of_apply_le (hratio x)
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * ε := nonneg_of_apply_le_exp_mul (hratio x)
    ennreal_to_real using hle
  have hmi := Probability.PMF.mutualInfo_bind_mul_log_two_le_of_klDiv_le μ M hsupp hkl
  have hswap : (μ.bind fun x => (M x).map (·, x)).map Prod.swap =
      μ.bind fun x => (M x).map (x, ·) := by
    rw [PMF.map_bind]
    congr 1; funext x
    rw [PMF.map_comp]
    rfl
  rw [← hswap, Probability.PMF.mutualInfo_map_swap]
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hmi

/-- **Differential privacy implies low mutual information** ([Vadhan2016, §9.2, Theorem 9.5,
pp. 76–77]): for any `(ε, 0)`-differentially private mechanism `M : (ι → X) → PMF Y` under
`HammingAdjacent` and any input distribution `μ : PMF (ι → X)`,
`I(X; M(X)) ≤ (3 / 2) * ε * |ι|` (i.e. `1.5 ε n`, in bits). -/
theorem DifferentiallyPrivate.mutualInfo_le_of_pure
    {ι X Y : Type*} [Fintype ι] [Finite X] [Finite Y]
    {M : (ι → X) → PMF Y} {ε : ℝ}
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0) (μ : PMF (ι → X)) :
    Probability.PMF.mutualInfo (μ.bind fun x => (M x).map (x, ·)) ≤
      (3 / 2) * ε * Fintype.card ι := by
  obtain ⟨x₀, _⟩ := μ.support_nonempty
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul
    (DifferentiallyPrivate.iff_apply_le.mp hM (HammingAdjacent.refl x₀))
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc Probability.PMF.mutualInfo (μ.bind fun x => (M x).map (x, ·))
      ≤ Fintype.card ι * ε / Real.log 2 := hM.mutualInfo_le_div_log_two_of_pure μ
    _ ≤ Fintype.card ι * ε / (2 / 3) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hε) (by norm_num) hlog2.le
    _ = (3 / 2) * ε * Fintype.card ι := by ring

end MutualInformation

end Cslib.Privacy
