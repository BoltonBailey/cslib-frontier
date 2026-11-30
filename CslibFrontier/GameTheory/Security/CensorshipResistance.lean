/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Red–Blue utility and censorship resistance in peer-to-peer networks

Danezis and Anderson [DanezisAnderson2005] (presented in [AndersonMooreNagarajaOzment2007],
§25.4.1–§25.4.2, pp. 640–643, Equations (25.1)–(25.11)) model the trade-off between diversity and
solidarity in censorship-resistant peer-to-peer storage networks. Each node `i` has a preference
`r_i ∈ [0, 1]` for "red" resources (and `b_i = 1 - r_i` for "blue" resources) and derives
quadratic-in-ratio, linear-in-volume utility

`U_i(R, B) = -T (R / T - r_i - 1) (R / T - r_i + 1) = T (1 - (R / T - r_i)²)`

from holding `T = R + B` resources (Eq. (25.1)). Under discretionary storage, a node holds its
preferred mixture `(r_i T, b_i T)`; under enforced random/DHT storage, it holds the systemwide
average mixture `(r_s T, b_s T)` with `r_s = R / (R + B), b_s = B / (R + B)` (Eq. (25.2)).

When a censor attempts to impose mixture `(r_c, b_c)`, a node with total capacity `T` diverts a
defense budget `t ∈ [0, T]` to resist censorship, succeeding with probability `P(t)` and serving
the remaining `T - t` resources (Eqs. (25.4) and (25.7)). Under the linear survival model
`P(t) = t / T` (Eq. (25.5)), the optimal defense budgets `t_d` and `t_s` (Eqs. (25.6) and (25.8),
clamped to `[0, T]`) satisfy `t_s ≤ t_d` pointwise and `∑ i ∈ S, t_{si} ≤ ∑ i ∈ S, t_{di}`
in aggregate (Eq. (25.11)), with the same monotonicity holding for every concave strictly
increasing survival probability `P` with `P(0) = 0`.

## Notes on primary-source subtleties

* **Eq. (25.10), [AndersonMooreNagarajaOzment2007], printed p. 642:** the published book prints
  `2 U_i(r_c, b_c) < U_i(r_c, b_c)` instead of `2 U_i(r_c, b_c) < U_i(r_s, b_s)`. Moreover, when
  censorship benefits a node (`U_i(r_s, b_s) < U_i(r_c, b_c)`), expected utility is convex rather
  than concave, so the unconstrained stationary ratio in Eq. (25.9) is positive (`≥ T`) even though
  `t = 0` uniquely maximizes utility on `[0, T]`. `linearDefenseBudget_pos_iff` proves the corrected
  threshold `0 < t_s ↔ 2 U_i(r_c, b_c) < U_i(r_s, b_s)`.
* **Equality after Eq. (25.11), printed p. 643:** the prose claims `t_d = t_s` holds only when
  `r_i = r_s` (homogeneous preferences). In fact equality also occurs when `r_i ≠ r_s` if both
  budgets clamp to `0` (`1 / 2 ≤ U_i(r_c, b_c)`) or if the censor is maximally opposed
  (`U_i(r_c, b_c) = 0`) while `0 < U_i(r_s, b_s)` (both equal `T / 2`).
  `randomDefenseBudget_lt_discretionaryDefenseBudget_iff` gives the exact strictness condition.

## Main definitions

* `Cslib.GameTheory.redBlueUtility`: Red–Blue node utility `U_i(R, B)` (Eq. (25.1)).
* `Cslib.GameTheory.censorshipUtility`: expected utility under censorship for a general survival
  probability `P` (Eqs. (25.4) and (25.7)).
* `Cslib.GameTheory.linearSurvival`: linear survival probability `P(t) = t / T` (Eq. (25.5)).
* `Cslib.GameTheory.linearDefenseBudget`, `Cslib.GameTheory.discretionaryDefenseBudget`,
  `Cslib.GameTheory.randomDefenseBudget`: optimal clamped defense budgets on `[0, T]`
  (Eqs. (25.6) and (25.8)).

## Main results

* `Cslib.GameTheory.redBlueUtility_le_preferred`,
  `Cslib.GameTheory.redBlueUtility_eq_preferred_iff`,
  `Cslib.GameTheory.redBlueUtility_system_le_preferred`: discretionary storage weakly dominates
  random storage (Eqs. (25.2)–(25.3)), with equality iff `r_s = r_i`.
* `Cslib.GameTheory.strictConcaveOn_censorshipUtility`,
  `Cslib.GameTheory.defense_le_of_isMaxOn_censorshipUtility`: for any concave strictly increasing
  survival curve `P` with `P 0 = 0`, discretionary storage induces at least as large an optimal
  defense budget as random storage.
* `Cslib.GameTheory.isMaxOn_censorshipUtility_linear`,
  `Cslib.GameTheory.eq_linearDefenseBudget_of_isMaxOn`: exact global optimality and uniqueness of
  `linearDefenseBudget` on `[0, T]` (Eqs. (25.6) and (25.8)).
* `Cslib.GameTheory.linearDefenseBudget_pos_iff`: positivity threshold
  `0 < t* ↔ 2 u_c < u_keep` (Eq. (25.9) and corrected Eq. (25.10)).
* `Cslib.GameTheory.randomDefenseBudget_le_discretionaryDefenseBudget`,
  `Cslib.GameTheory.randomDefenseBudget_lt_discretionaryDefenseBudget_iff`,
  `Cslib.GameTheory.sum_randomDefenseBudget_le_sum_discretionaryDefenseBudget`,
  `Cslib.GameTheory.sum_randomDefenseBudget_lt_sum_discretionaryDefenseBudget`: pointwise and
  aggregate censorship-cost dominance of discretionary over random storage (Eq. (25.11)).

## References

* [R. Anderson, T. Moore, S. Nagaraja, and A. Ozment, *Incentives and Information
  Security*][AndersonMooreNagarajaOzment2007], §§25.4.1–25.4.2, pp. 640–643
* [G. Danezis and R. J. Anderson, *The Economics of Resisting Censorship*][DanezisAnderson2005]
-/

public noncomputable section

open Finset

namespace Cslib.GameTheory

/-! ### Red–Blue utility function (Eqs. (25.1)–(25.3)) -/

/-- **Red–Blue node utility** ([AndersonMooreNagarajaOzment2007], §25.4.1, Eq. (25.1), p. 640;
[DanezisAnderson2005]): utility `U_i(R, B) = -(R + B) (R / (R + B) - r - 1) (R / (R + B) - r + 1)`
for a node with red preference `r ∈ [0, 1]` holding `R` red and `B` blue resources. -/
@[expose] def redBlueUtility (r R B : ℝ) : ℝ :=
  -(R + B) * (R / (R + B) - r - 1) * (R / (R + B) - r + 1)

/-- Quadratic simplification `U_i(R, B) = (R + B) (1 - (R / (R + B) - r)²)` of Eq. (25.1). -/
theorem redBlueUtility_eq_mul_one_sub_sq (r R B : ℝ) :
    redBlueUtility r R B = (R + B) * (1 - (R / (R + B) - r) ^ 2) := by
  simp only [redBlueUtility]
  ring

/-- Utility of a normalized distribution `(p, q)` with `p + q = 1` scaled by total volume `T`:
`U_i(p T, q T) = T (1 - (p - r)²)`. -/
theorem redBlueUtility_scale (r p q T : ℝ) (hpq : p + q = 1) :
    redBlueUtility r (p * T) (q * T) = T * (1 - (p - r) ^ 2) := by
  rw [redBlueUtility_eq_mul_one_sub_sq]
  have hsum : p * T + q * T = T := by
    calc p * T + q * T = (p + q) * T := by ring
      _ = T := by rw [hpq, one_mul]
  rw [hsum]
  by_cases hT : T = 0
  · simp [hT]
  · rw [mul_div_cancel_right₀ p hT]

/-- Unit-volume utility `U_i(p, q) = 1 - (p - r)²` when `p + q = 1`. -/
theorem redBlueUtility_unit (r p q : ℝ) (hpq : p + q = 1) :
    redBlueUtility r p q = 1 - (p - r) ^ 2 := by
  simpa only [mul_one, one_mul] using redBlueUtility_scale r p q 1 hpq

/-- A node holding one unit of its preferred mixture `(r, 1 - r)` attains unit utility `1`. -/
@[simp] theorem redBlueUtility_self (r : ℝ) : redBlueUtility r r (1 - r) = 1 := by
  rw [redBlueUtility_unit r r (1 - r) (by ring)]
  ring

/-- Homogeneity of `redBlueUtility` in total resource volume `T` for any normalized mixture
`p + q = 1`. -/
theorem redBlueUtility_homog (r p q T : ℝ) (hpq : p + q = 1) :
    redBlueUtility r (p * T) (q * T) = T * redBlueUtility r p q := by
  rw [redBlueUtility_scale r p q T hpq, redBlueUtility_unit r p q hpq]

/-- For `r ∈ [0, 1]` and nonnegative resource counts `R, B ≥ 0`, `redBlueUtility r R B ≥ 0`. -/
theorem redBlueUtility_nonneg {r R B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B) : 0 ≤ redBlueUtility r R B := by
  rw [redBlueUtility_eq_mul_one_sub_sq]
  by_cases hT : R + B = 0
  · simp [hT]
  · have hTpos : 0 < R + B := lt_of_le_of_ne (add_nonneg hR hB) (Ne.symm hT)
    have hdiv0 : 0 ≤ R / (R + B) := div_nonneg hR hTpos.le
    have hdiv1 : R / (R + B) ≤ 1 := (div_le_one hTpos).mpr (by linarith)
    have hsq : (R / (R + B) - r) ^ 2 ≤ 1 := by nlinarith
    exact mul_nonneg hTpos.le (sub_nonneg.mpr hsq)

/-- For `R + B ≥ 0`, `redBlueUtility r R B ≤ R + B`. -/
theorem redBlueUtility_le_total {r R B : ℝ} (hT : 0 ≤ R + B) :
    redBlueUtility r R B ≤ R + B := by
  rw [redBlueUtility_eq_mul_one_sub_sq]
  nlinarith [sq_nonneg (R / (R + B) - r)]

/-- **Discretionary vs. arbitrary-mixture utility dominance** ([AndersonMooreNagarajaOzment2007],
§25.4.1, Eq. (25.3), p. 641; [DanezisAnderson2005]): for `T ≥ 0` and any mixture `p + q = 1`,
`U_i(p T, q T) ≤ U_i(r T, (1 - r) T)`. -/
theorem redBlueUtility_le_preferred {r p q T : ℝ} (hpq : p + q = 1) (hT : 0 ≤ T) :
    redBlueUtility r (p * T) (q * T) ≤ redBlueUtility r (r * T) ((1 - r) * T) := by
  rw [redBlueUtility_scale r p q T hpq, redBlueUtility_scale r r (1 - r) T (by ring)]
  nlinarith [sq_nonneg (p - r)]

/-- **Exact equality characterization for Eq. (25.3)** ([AndersonMooreNagarajaOzment2007], §25.4.1,
p. 641): for positive capacity `T > 0` and mixture `p + q = 1`, a node achieves the same utility
under `(p T, q T)` as under its preferred mixture `(r T, (1 - r) T)` if and only if `p = r`. -/
theorem redBlueUtility_eq_preferred_iff {r p q T : ℝ} (hpq : p + q = 1) (hT : 0 < T) :
    redBlueUtility r (p * T) (q * T) = redBlueUtility r (r * T) ((1 - r) * T) ↔ p = r := by
  rw [redBlueUtility_scale r p q T hpq, redBlueUtility_scale r r (1 - r) T (by ring)]
  constructor
  · intro h
    have hsq : (p - r) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- **Random/DHT system-average utility inequality** ([AndersonMooreNagarajaOzment2007], §25.4.1,
Eqs. (25.2)–(25.3), p. 641): with systemwide ratios `r_s = R / (R + B)` and `b_s = B / (R + B)`
(`R + B ≠ 0`), every node's random-storage utility is at most its discretionary utility. -/
theorem redBlueUtility_system_le_preferred {r R B T : ℝ} (hRB : R + B ≠ 0) (hT : 0 ≤ T) :
    redBlueUtility r (R / (R + B) * T) (B / (R + B) * T) ≤
      redBlueUtility r (r * T) ((1 - r) * T) :=
  redBlueUtility_le_preferred (by field_simp) hT

/-! ### General censorship-resistance expected utility and concave comparative statics -/

/-- **Expected utility under censorship** ([AndersonMooreNagarajaOzment2007], §25.4.2, Eqs. (25.4)
and (25.7), pp. 641–642; [DanezisAnderson2005]): a node with capacity `T` and preference `r_i`
diverts defense effort `t` to resist a censor imposing `(r_c, 1 - r_c)`; with probability `P t` it
retains distribution `(r_keep, 1 - r_keep)` over the remaining `T - t` resources, and with
probability `1 - P t` the censor prevails.

Setting `r_keep = r_i` gives Eq. (25.4) (discretionary storage); setting `r_keep = r_s` gives
Eq. (25.7) (enforced random/DHT storage). -/
@[expose] def censorshipUtility (P : ℝ → ℝ) (T r_i r_keep r_c t : ℝ) : ℝ :=
  P t * redBlueUtility r_i (r_keep * (T - t)) ((1 - r_keep) * (T - t)) +
    (1 - P t) * redBlueUtility r_i (r_c * (T - t)) ((1 - r_c) * (T - t))

/-- Reduced form of `censorshipUtility` via homogeneity in remaining capacity `T - t`. -/
theorem censorshipUtility_eq (P : ℝ → ℝ) (T r_i r_keep r_c t : ℝ) :
    censorshipUtility P T r_i r_keep r_c t =
      (T - t) * (P t * redBlueUtility r_i r_keep (1 - r_keep) +
        (1 - P t) * redBlueUtility r_i r_c (1 - r_c)) := by
  rw [censorshipUtility, redBlueUtility_homog r_i r_keep (1 - r_keep) (T - t) (by ring),
    redBlueUtility_homog r_i r_c (1 - r_c) (T - t) (by ring)]
  ring

/-- For any concave strictly increasing survival curve `P` on `[0, T]`, the expected surviving
volume `t ↦ (T - t) * P t` is strictly concave on `[0, T]`. -/
private theorem strictConcaveOn_remainingSurvival {P : ℝ → ℝ} {T : ℝ}
    (hConc : ConcaveOn ℝ (Set.Icc 0 T) P) (hMono : StrictMonoOn P (Set.Icc 0 T)) :
    StrictConcaveOn ℝ (Set.Icc 0 T) (fun t => (T - t) * P t) := by
  refine ⟨convex_Icc 0 T, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hP := hConc.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hP ⊢
  have hcomb : 0 ≤ T - (a * x + b * y) := by
    have h1 : a * x + b * y ≤ a * T + b * T :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le) (mul_le_mul_of_nonneg_left hy.2 hb.le)
    have h2 : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
    linarith
  have hprod : 0 < (y - x) * (P y - P x) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hMono hx hy hlt))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr (hMono hy hx hgt))
  have hmul : (T - (a * x + b * y)) * (a * P x + b * P y) ≤
      (T - (a * x + b * y)) * P (a * x + b * y) :=
    mul_le_mul_of_nonneg_left hP hcomb
  have hident : (T - (a * x + b * y)) * (a * P x + b * P y) -
      (a * ((T - x) * P x) + b * ((T - y) * P y)) =
      a * b * ((y - x) * (P y - P x)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  nlinarith [mul_pos (mul_pos ha hb) hprod]

/-- **Strict concavity of expected utility under censorship**: whenever censorship strictly harms
the node (`U_i(r_c, b_c) < U_i(r_keep, b_keep)`) and `P` is concave and strictly increasing on
`[0, T]`, `censorshipUtility P T r_i r_keep r_c` is strictly concave on `[0, T]` (hence admits at
most one optimal defense budget on `[0, T]`). -/
theorem strictConcaveOn_censorshipUtility {P : ℝ → ℝ} {T r_i r_keep r_c : ℝ}
    (hConc : ConcaveOn ℝ (Set.Icc 0 T) P) (hMono : StrictMonoOn P (Set.Icc 0 T))
    (hHarm : redBlueUtility r_i r_c (1 - r_c) < redBlueUtility r_i r_keep (1 - r_keep)) :
    StrictConcaveOn ℝ (Set.Icc 0 T) (censorshipUtility P T r_i r_keep r_c) := by
  have hg := strictConcaveOn_remainingSurvival hConc hMono
  refine ⟨convex_Icc 0 T, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hgx := hg.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, censorshipUtility_eq] at hgx ⊢
  set uK := redBlueUtility r_i r_keep (1 - r_keep)
  set uC := redBlueUtility r_i r_c (1 - r_c)
  have hlin : (T - (a * x + b * y)) * uC = a * ((T - x) * uC) + b * ((T - y) * uC) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  have hstep : ∀ t, (T - t) * (P t * uK + (1 - P t) * uC) =
      (T - t) * uC + (uK - uC) * ((T - t) * P t) := fun t => by ring
  rw [hstep, hstep, hstep]
  have hdiff : 0 < uK - uC := sub_pos.mpr hHarm
  nlinarith [mul_lt_mul_of_pos_left hgx hdiff]

/-- **Pro-censor / indifferent nodes do not resist** ([AndersonMooreNagarajaOzment2007], §25.4.2,
p. 642): when `P 0 = 0`, `0 ≤ P t` on `[0, T]`, `0 ≤ U_i(r_c, b_c)`, and censorship does not reduce
the node's unit utility (`U_i(r_keep, b_keep) ≤ U_i(r_c, b_c)`), zero defense effort `t = 0`
maximizes expected utility on `[0, T]`. -/
theorem isMaxOn_censorshipUtility_zero_of_le {P : ℝ → ℝ} {T r_i r_keep r_c : ℝ}
    (hP0 : P 0 = 0) (hPnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ P t)
    (huC : 0 ≤ redBlueUtility r_i r_c (1 - r_c))
    (hBen : redBlueUtility r_i r_keep (1 - r_keep) ≤ redBlueUtility r_i r_c (1 - r_c)) :
    IsMaxOn (censorshipUtility P T r_i r_keep r_c) (Set.Icc 0 T) 0 := by
  intro t ht
  change censorshipUtility P T r_i r_keep r_c t ≤ censorshipUtility P T r_i r_keep r_c 0
  rw [censorshipUtility_eq, censorshipUtility_eq, hP0]
  have h1 : (T - t) * (P t * redBlueUtility r_i r_keep (1 - r_keep) +
      (1 - P t) * redBlueUtility r_i r_c (1 - r_c)) ≤
      (T - t) * redBlueUtility r_i r_c (1 - r_c) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hPnn t ht]) (sub_nonneg.mpr ht.2)
  have h2 : (T - t) * redBlueUtility r_i r_c (1 - r_c) ≤
      T * redBlueUtility r_i r_c (1 - r_c) :=
    mul_le_mul_of_nonneg_right (by linarith [ht.1]) huC
  linarith

/-- **General discretionary vs. random defense dominance** (original generalization of
[AndersonMooreNagarajaOzment2007], §25.4.2, Eq. (25.11), pp. 641–643): for *every* concave strictly
increasing survival curve `P` on `[0, T]` with `P 0 = 0`, if `0 ≤ U_i(r_c, b_c)` and the random
objective is not identically zero (`0 < U_i(r_s, b_s) ∨ 0 < U_i(r_c, b_c)`), then any optimal
defense effort `t_s ∈ [0, T]` under random storage `(r_s, 1 - r_s)` is at most any optimal defense
effort `t_d ∈ [0, T]` under discretionary storage `(r_i, 1 - r_i)`. -/
theorem defense_le_of_isMaxOn_censorshipUtility {P : ℝ → ℝ} {T r_i r_s r_c t_s t_d : ℝ}
    (hConc : ConcaveOn ℝ (Set.Icc 0 T) P) (hMono : StrictMonoOn P (Set.Icc 0 T))
    (hP0 : P 0 = 0) (huC : 0 ≤ redBlueUtility r_i r_c (1 - r_c))
    (hNondeg : 0 < redBlueUtility r_i r_s (1 - r_s) ∨ 0 < redBlueUtility r_i r_c (1 - r_c))
    (hts_mem : t_s ∈ Set.Icc 0 T) (htd_mem : t_d ∈ Set.Icc 0 T)
    (hts_max : IsMaxOn (censorshipUtility P T r_i r_s r_c) (Set.Icc 0 T) t_s)
    (htd_max : IsMaxOn (censorshipUtility P T r_i r_i r_c) (Set.Icc 0 T) t_d) :
    t_s ≤ t_d := by
  set uC := redBlueUtility r_i r_c (1 - r_c)
  set uS := redBlueUtility r_i r_s (1 - r_s)
  set uD := redBlueUtility r_i r_i (1 - r_i)
  have hTnn : 0 ≤ T := hts_mem.1.trans hts_mem.2
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hTnn⟩
  have hPnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ P t := fun t ht =>
    hP0 ▸ hMono.monotoneOn h0_mem ht ht.1
  have huSD : uS ≤ uD := by
    simpa only [uS, uD, mul_one] using
      redBlueUtility_le_preferred (r := r_i) (p := r_s) (q := 1 - r_s) (T := 1) (by ring)
        zero_le_one
  rcases le_or_gt uS uC with hBen | hHarm
  · -- When censorship does not harm the node (`uS ≤ uC`), `0 < uC` forces `t_s = 0`.
    have huC_pos : 0 < uC := hNondeg.elim (fun h => h.trans_le hBen) id
    have hts0 : t_s = 0 := by
      by_contra hne
      have hts_pos : 0 < t_s := lt_of_le_of_ne hts_mem.1 (Ne.symm hne)
      have hle0 : censorshipUtility P T r_i r_s r_c 0 ≤ censorshipUtility P T r_i r_s r_c t_s :=
        hts_max h0_mem
      rw [censorshipUtility_eq, censorshipUtility_eq, hP0] at hle0
      have h1 : (T - t_s) * (P t_s * uS + (1 - P t_s) * uC) ≤ (T - t_s) * uC :=
        mul_le_mul_of_nonneg_left (by nlinarith [hPnn t_s hts_mem]) (sub_nonneg.mpr hts_mem.2)
      change (T - 0) * (0 * uS + (1 - 0) * uC) ≤
        (T - t_s) * (P t_s * uS + (1 - P t_s) * uC) at hle0
      nlinarith
    rw [hts0]
    exact htd_mem.1
  · -- When `uC < uS ≤ uD`, both objectives are strictly concave on `[0, T]`.
    have hScS := strictConcaveOn_censorshipUtility hConc hMono hHarm
    rcases eq_or_lt_of_le huSD with heq | hlt
    · -- Equal unit utilities give identical strictly concave objectives, so `t_s = t_d`.
      have hsame : censorshipUtility P T r_i r_s r_c = censorshipUtility P T r_i r_i r_c := by
        funext t
        rw [censorshipUtility_eq, censorshipUtility_eq]
        change (T - t) * (P t * uS + (1 - P t) * uC) = (T - t) * (P t * uD + (1 - P t) * uC)
        rw [heq]
      exact (hScS.eq_of_isMaxOn hts_max (hsame ▸ htd_max) hts_mem htd_mem).le
    · -- Strictly greater discretionary utility (`uS < uD`): optimality implies `g t_s ≤ g t_d`,
      -- which would contradict `t_d < t_s` by strict concavity of `U_s`.
      by_contra hnotle
      have hgt : t_d < t_s := lt_of_not_ge hnotle
      have h1 : censorshipUtility P T r_i r_i r_c t_s ≤ censorshipUtility P T r_i r_i r_c t_d :=
        htd_max hts_mem
      have h2 : censorshipUtility P T r_i r_s r_c t_d ≤ censorshipUtility P T r_i r_s r_c t_s :=
        hts_max htd_mem
      rw [censorshipUtility_eq, censorshipUtility_eq] at h1 h2
      have hg_le : (T - t_s) * P t_s ≤ (T - t_d) * P t_d := by
        have hsum : 0 ≤ (uD - uS) * ((T - t_d) * P t_d - (T - t_s) * P t_s) := by
          nlinarith
        nlinarith [sub_pos.mpr hlt]
      have hUs_le : censorshipUtility P T r_i r_s r_c t_s ≤
          censorshipUtility P T r_i r_s r_c t_d := by
        rw [censorshipUtility_eq, censorshipUtility_eq]
        nlinarith [sub_pos.mpr hHarm]
      have htd_isMaxS : IsMaxOn (censorshipUtility P T r_i r_s r_c) (Set.Icc 0 T) t_d :=
        fun t ht => (hts_max ht).trans hUs_le
      exact hgt.ne' (hScS.eq_of_isMaxOn hts_max htd_isMaxS hts_mem htd_mem)

/-! ### Linear survival model and closed-form optimal defense budgets (Eqs. (25.5)–(25.11)) -/

/-- **Linear censorship-survival probability** ([AndersonMooreNagarajaOzment2007], §25.4.2,
Eq. (25.5), p. 642; [DanezisAnderson2005]): `P(t) = t / T`. -/
@[expose] def linearSurvival (T t : ℝ) : ℝ := t / T

/-- **Clamped optimal defense budget under linear survival** ([AndersonMooreNagarajaOzment2007],
§25.4.2, Eqs. (25.6), (25.8), (25.9), and corrected Eq. (25.10), pp. 642–643): equals
`(T / 2) * ((2 * u_c - u_keep) / (u_c - u_keep))` when `2 * u_c < u_keep`, and `0` otherwise. -/
@[expose] noncomputable def linearDefenseBudget (T u_keep u_c : ℝ) : ℝ :=
  if 2 * u_c < u_keep then (T / 2) * ((2 * u_c - u_keep) / (u_c - u_keep)) else 0

/-- **Optimal discretionary defense budget `t_d`** ([AndersonMooreNagarajaOzment2007], §25.4.2,
Eq. (25.6), p. 642), clamped to `[0, T]`. -/
@[expose] noncomputable def discretionaryDefenseBudget (T r_i r_c : ℝ) : ℝ :=
  linearDefenseBudget T (redBlueUtility r_i r_i (1 - r_i)) (redBlueUtility r_i r_c (1 - r_c))

/-- **Optimal random/DHT defense budget `t_s`** ([AndersonMooreNagarajaOzment2007], §25.4.2,
Eq. (25.8), p. 642), clamped to `[0, T]`. -/
@[expose] noncomputable def randomDefenseBudget (T r_i r_s r_c : ℝ) : ℝ :=
  linearDefenseBudget T (redBlueUtility r_i r_s (1 - r_s)) (redBlueUtility r_i r_c (1 - r_c))

private theorem linearDefenseRatio_eq_div (u u_c : ℝ) :
    (2 * u_c - u) / (u_c - u) = (u - 2 * u_c) / (u - u_c) := by
  rw [show 2 * u_c - u = -(u - 2 * u_c) by ring, show u_c - u = -(u - u_c) by ring,
    neg_div_neg_eq]

private theorem linearDefenseRatio_eq_one_sub {u u_c : ℝ} (hne : u - u_c ≠ 0) :
    (2 * u_c - u) / (u_c - u) = 1 - u_c / (u - u_c) := by
  rw [linearDefenseRatio_eq_div]
  field_simp [hne]
  ring

private theorem linearUtility_gap_interior {T uK uC t : ℝ} (hT : T ≠ 0) (hden : uC - uK ≠ 0) :
    let t0 : ℝ := T / 2 * ((2 * uC - uK) / (uC - uK))
    (T - t0) * (t0 / T * uK + (1 - t0 / T) * uC) -
      (T - t) * (t / T * uK + (1 - t / T) * uC) =
      ((uK - uC) / T) * (t - t0) ^ 2 := by
  intro t0
  simp only [t0]
  field_simp [hT, hden]
  ring

private theorem linearUtility_gap_zero {T uK uC t : ℝ} (hT : T ≠ 0) :
    (T - 0) * (0 / T * uK + (1 - 0 / T) * uC) -
      (T - t) * (t / T * uK + (1 - t / T) * uC) =
      (t / T) * ((uK - uC) * t + T * (2 * uC - uK)) := by
  field_simp [hT]
  ring

/-- The optimal linear defense budget always lies in `[0, T / 2]` (hence in `[0, T]`) whenever
`0 ≤ T` and `0 ≤ u_c`. -/
theorem linearDefenseBudget_mem_Icc {T u_keep u_c : ℝ} (hT : 0 ≤ T) (huC : 0 ≤ u_c) :
    linearDefenseBudget T u_keep u_c ∈ Set.Icc 0 (T / 2) := by
  simp only [linearDefenseBudget, Set.mem_Icc]
  split_ifs with h
  · have hden : 0 < u_keep - u_c := by linarith
    have hnum : 0 < u_keep - 2 * u_c := by linarith
    rw [linearDefenseRatio_eq_div]
    refine ⟨mul_nonneg (by linarith) (div_nonneg hnum.le hden.le), ?_⟩
    have hle1 : (u_keep - 2 * u_c) / (u_keep - u_c) ≤ 1 := (div_le_one hden).mpr (by linarith)
    nlinarith
  · exact ⟨le_rfl, by linarith⟩

/-- **Positivity threshold for defense effort** ([AndersonMooreNagarajaOzment2007], §25.4.2,
Eq. (25.9) and corrected Eq. (25.10), printed p. 642): for `0 < T` and `0 ≤ u_c`, the optimal
defense budget on `[0, T]` is strictly positive if and only if `2 * u_c < u_keep`.

Note: the published book misprints Eq. (25.10) on p. 642 as `2 U_i(r_c, b_c) < U_i(r_c, b_c)`
instead of `2 U_i(r_c, b_c) < U_i(r_s, b_s)`. -/
theorem linearDefenseBudget_pos_iff {T u_keep u_c : ℝ} (hT : 0 < T) (huC : 0 ≤ u_c) :
    0 < linearDefenseBudget T u_keep u_c ↔ 2 * u_c < u_keep := by
  simp only [linearDefenseBudget]
  split_ifs with h
  · rw [linearDefenseRatio_eq_div]
    exact iff_of_true (mul_pos (by linarith) (div_pos (by linarith) (by linarith))) h
  · exact iff_of_false (lt_irrefl 0) h

/-- **Global optimality of `linearDefenseBudget` on `[0, T]`** ([AndersonMooreNagarajaOzment2007],
§25.4.2, Eqs. (25.5)–(25.8), p. 642): for `0 < T` and `0 ≤ U_i(r_c, 1 - r_c)`,
`linearDefenseBudget T (U_i(r_keep, 1 - r_keep)) (U_i(r_c, 1 - r_c))` maximizes
`censorshipUtility (linearSurvival T) T r_i r_keep r_c` over `[0, T]`. -/
theorem isMaxOn_censorshipUtility_linear {T r_i r_keep r_c : ℝ} (hT : 0 < T)
    (huC : 0 ≤ redBlueUtility r_i r_c (1 - r_c)) :
    IsMaxOn (censorshipUtility (linearSurvival T) T r_i r_keep r_c) (Set.Icc 0 T)
      (linearDefenseBudget T (redBlueUtility r_i r_keep (1 - r_keep))
        (redBlueUtility r_i r_c (1 - r_c))) := by
  set uK := redBlueUtility r_i r_keep (1 - r_keep)
  set uC := redBlueUtility r_i r_c (1 - r_c)
  intro t ht
  change censorshipUtility (linearSurvival T) T r_i r_keep r_c t ≤
    censorshipUtility (linearSurvival T) T r_i r_keep r_c (linearDefenseBudget T uK uC)
  rw [censorshipUtility_eq, censorshipUtility_eq]
  change (T - t) * (linearSurvival T t * uK + (1 - linearSurvival T t) * uC) ≤
    (T - linearDefenseBudget T uK uC) *
      (linearSurvival T (linearDefenseBudget T uK uC) * uK +
        (1 - linearSurvival T (linearDefenseBudget T uK uC)) * uC)
  simp only [linearSurvival, linearDefenseBudget]
  split_ifs with h
  · have hgap := linearUtility_gap_interior (uK := uK) (uC := uC) (t := t) hT.ne' (by linarith)
    have hsq : 0 ≤ ((uK - uC) / T) * (t - T / 2 * ((2 * uC - uK) / (uC - uK))) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) hT.le) (sq_nonneg _)
    linarith
  · have hgap := linearUtility_gap_zero (uK := uK) (uC := uC) (t := t) hT.ne'
    have hinner : 0 ≤ (uK - uC) * t + T * (2 * uC - uK) := by
      rcases le_or_gt uC uK with hle | hlt
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    have hnn : 0 ≤ (t / T) * ((uK - uC) * t + T * (2 * uC - uK)) :=
      mul_nonneg (div_nonneg ht.1 hT.le) hinner
    linarith

/-- **Uniqueness of the optimal defense budget under linear survival**
([AndersonMooreNagarajaOzment2007], §25.4.2, Eqs. (25.6) and (25.8), p. 642): whenever the
objective is not identically zero (`0 < U_i(r_keep, 1 - r_keep) ∨ 0 < U_i(r_c, 1 - r_c)`),
`linearDefenseBudget` is the *unique* maximizer of `censorshipUtility (linearSurvival T)` on
`[0, T]`. -/
theorem eq_linearDefenseBudget_of_isMaxOn {T r_i r_keep r_c t : ℝ} (hT : 0 < T)
    (huC : 0 ≤ redBlueUtility r_i r_c (1 - r_c))
    (hNondeg : 0 < redBlueUtility r_i r_keep (1 - r_keep) ∨ 0 < redBlueUtility r_i r_c (1 - r_c))
    (ht_mem : t ∈ Set.Icc 0 T)
    (ht_max : IsMaxOn (censorshipUtility (linearSurvival T) T r_i r_keep r_c) (Set.Icc 0 T) t) :
    t = linearDefenseBudget T (redBlueUtility r_i r_keep (1 - r_keep))
      (redBlueUtility r_i r_c (1 - r_c)) := by
  set uK := redBlueUtility r_i r_keep (1 - r_keep)
  set uC := redBlueUtility r_i r_c (1 - r_c)
  set tStar := linearDefenseBudget T uK uC
  have htStar_mem : tStar ∈ Set.Icc 0 T := by
    have hmem := linearDefenseBudget_mem_Icc (u_keep := uK) hT.le huC
    exact ⟨hmem.1, hmem.2.trans (by linarith)⟩
  have hge : censorshipUtility (linearSurvival T) T r_i r_keep r_c tStar ≤
      censorshipUtility (linearSurvival T) T r_i r_keep r_c t := ht_max htStar_mem
  rw [censorshipUtility_eq, censorshipUtility_eq] at hge
  change (T - tStar) * (linearSurvival T tStar * uK + (1 - linearSurvival T tStar) * uC) ≤
    (T - t) * (linearSurvival T t * uK + (1 - linearSurvival T t) * uC) at hge
  simp only [linearSurvival, tStar, linearDefenseBudget] at hge ⊢
  split_ifs at hge ⊢ with h
  · have hgap := linearUtility_gap_interior (uK := uK) (uC := uC) (t := t) hT.ne' (by linarith)
    set t0 : ℝ := T / 2 * ((2 * uC - uK) / (uC - uK))
    have hsq0 : (t - t0) ^ 2 = 0 := by
      have hcoef : 0 < (uK - uC) / T := div_pos (by linarith) hT
      nlinarith [sq_nonneg (t - t0)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · by_contra hne
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (Ne.symm hne)
    have hgap := linearUtility_gap_zero (uK := uK) (uC := uC) (t := t) hT.ne'
    have huC_pos : 0 < uC := hNondeg.elim (fun hK => by linarith) id
    have hinner_pos : 0 < (uK - uC) * t + T * (2 * uC - uK) := by
      rcases lt_trichotomy uC uK with hlt | heq | hgt
      · nlinarith
      · rw [← heq]; nlinarith
      · nlinarith [ht_mem.2]
    have hpos : 0 < (t / T) * ((uK - uC) * t + T * (2 * uC - uK)) :=
      mul_pos (div_pos ht_pos hT) hinner_pos
    linarith

/-- Monotonicity of `linearDefenseBudget` in the retained unit utility `u_keep`. -/
theorem linearDefenseBudget_mono {T u₁ u₂ u_c : ℝ} (hT : 0 ≤ T) (huC : 0 ≤ u_c) (hle : u₁ ≤ u₂) :
    linearDefenseBudget T u₁ u_c ≤ linearDefenseBudget T u₂ u_c := by
  simp only [linearDefenseBudget]
  split_ifs with h1 h2 h2
  · have hden1 : 0 < u₁ - u_c := by linarith
    have hden2 : 0 < u₂ - u_c := by linarith
    rw [linearDefenseRatio_eq_one_sub hden1.ne', linearDefenseRatio_eq_one_sub hden2.ne']
    have hfrac : u_c / (u₂ - u_c) ≤ u_c / (u₁ - u_c) :=
      div_le_div_of_nonneg_left huC hden1 (by linarith)
    nlinarith
  · exact False.elim (h2 (lt_of_lt_of_le h1 hle))
  · rw [linearDefenseRatio_eq_div]
    exact mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
  · exact le_rfl

/-- Exact characterization of strict monotonicity of `linearDefenseBudget` in `u_keep`:
strict inequality holds iff `2 * u_c < u₂`, `u₁ < u₂`, and either `0 < u_c` or `u₁ = 0`. -/
theorem linearDefenseBudget_lt_iff {T u₁ u₂ u_c : ℝ} (hT : 0 < T) (huC : 0 ≤ u_c)
    (hu1 : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    linearDefenseBudget T u₁ u_c < linearDefenseBudget T u₂ u_c ↔
      2 * u_c < u₂ ∧ u₁ < u₂ ∧ (0 < u_c ∨ u₁ = 0) := by
  simp only [linearDefenseBudget]
  split_ifs with h1 h2 h2
  · have hden1 : 0 < u₁ - u_c := by linarith
    have hden2 : 0 < u₂ - u_c := by linarith
    rw [linearDefenseRatio_eq_one_sub hden1.ne', linearDefenseRatio_eq_one_sub hden2.ne']
    constructor
    · intro hlt
      have hfrac : u_c / (u₂ - u_c) < u_c / (u₁ - u_c) := by nlinarith
      have huC_pos : 0 < u_c := by
        rcases eq_or_lt_of_le huC with rfl | hpos
        · simp at hfrac
        · exact hpos
      have hu12 : u₁ < u₂ := by
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact False.elim (lt_irrefl _ hfrac)
        · exact hlt'
      exact ⟨h2, hu12, Or.inl huC_pos⟩
    · rintro ⟨_, hu12, huC_pos | hu1_zero⟩
      · have hfrac : u_c / (u₂ - u_c) < u_c / (u₁ - u_c) :=
          div_lt_div_of_pos_left huC_pos hden1 (by linarith)
        nlinarith
      · linarith
  · exact False.elim (h2 (lt_of_lt_of_le h1 hle))
  · rw [linearDefenseRatio_eq_div]
    have hpos : 0 < T / 2 * ((u₂ - 2 * u_c) / (u₂ - u_c)) :=
      mul_pos (by linarith) (div_pos (by linarith) (by linarith))
    have hu12 : u₁ < u₂ := by linarith
    have hdisj : 0 < u_c ∨ u₁ = 0 := by
      rcases eq_or_lt_of_le huC with rfl | hposC
      · exact Or.inr (by linarith)
      · exact Or.inl hposC
    exact iff_of_true hpos ⟨h2, hu12, hdisj⟩
  · exact iff_of_false (lt_irrefl 0) fun h => h2 h.1

/-- **Pointwise discretionary vs. random defense inequality** ([AndersonMooreNagarajaOzment2007],
§25.4.2, p. 643): for every node `i` with `r_i, r_c ∈ [0, 1]` and capacity `T ≥ 0`, discretionary
storage induces at least as large an optimal defense budget as random storage at any `r_s`. -/
theorem randomDefenseBudget_le_discretionaryDefenseBudget {T r_i r_s r_c : ℝ}
    (hT : 0 ≤ T) (hr0 : 0 ≤ r_i) (hr1 : r_i ≤ 1) (hc0 : 0 ≤ r_c) (hc1 : r_c ≤ 1) :
    randomDefenseBudget T r_i r_s r_c ≤ discretionaryDefenseBudget T r_i r_c :=
  linearDefenseBudget_mono hT
    (redBlueUtility_nonneg hr0 hr1 hc0 (sub_nonneg.mpr hc1))
    (by
      simpa only [mul_one] using
        redBlueUtility_le_preferred (r := r_i) (p := r_s) (q := 1 - r_s) (T := 1)
          (by ring) zero_le_one)

/-- **Exact strictness characterization for `t_s < t_d`** (refining the homogeneity remark after
Eq. (25.11) in [AndersonMooreNagarajaOzment2007], §25.4.2, p. 643): for `0 < T` and
`r_i, r_s, r_c ∈ [0, 1]`, `randomDefenseBudget T r_i r_s r_c < discretionaryDefenseBudget T r_i r_c`
holds if and only if `2 U_i(r_c, 1 - r_c) < 1`, `r_s ≠ r_i`, and either `0 < U_i(r_c, 1 - r_c)` or
`U_i(r_s, 1 - r_s) = 0`. -/
theorem randomDefenseBudget_lt_discretionaryDefenseBudget_iff {T r_i r_s r_c : ℝ}
    (hT : 0 < T) (hr0 : 0 ≤ r_i) (hr1 : r_i ≤ 1) (hs0 : 0 ≤ r_s) (hs1 : r_s ≤ 1)
    (hc0 : 0 ≤ r_c) (hc1 : r_c ≤ 1) :
    randomDefenseBudget T r_i r_s r_c < discretionaryDefenseBudget T r_i r_c ↔
      2 * redBlueUtility r_i r_c (1 - r_c) < 1 ∧ r_s ≠ r_i ∧
        (0 < redBlueUtility r_i r_c (1 - r_c) ∨ redBlueUtility r_i r_s (1 - r_s) = 0) := by
  have huC_nn : 0 ≤ redBlueUtility r_i r_c (1 - r_c) :=
    redBlueUtility_nonneg hr0 hr1 hc0 (sub_nonneg.mpr hc1)
  have huS_nn : 0 ≤ redBlueUtility r_i r_s (1 - r_s) :=
    redBlueUtility_nonneg hr0 hr1 hs0 (sub_nonneg.mpr hs1)
  have huSD : redBlueUtility r_i r_s (1 - r_s) ≤ redBlueUtility r_i r_i (1 - r_i) := by
    simpa only [mul_one] using
      redBlueUtility_le_preferred (r := r_i) (p := r_s) (q := 1 - r_s) (T := 1)
        (by ring) zero_le_one
  rw [randomDefenseBudget, discretionaryDefenseBudget,
    linearDefenseBudget_lt_iff hT huC_nn huS_nn huSD, redBlueUtility_self]
  have hlt_iff : redBlueUtility r_i r_s (1 - r_s) < 1 ↔ r_s ≠ r_i := by
    rw [redBlueUtility_unit r_i r_s (1 - r_s) (by ring)]
    constructor
    · intro h heq; subst heq; linarith
    · intro hne
      have : 0 < (r_s - r_i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
  rw [hlt_iff]

/-- **Aggregate censorship-cost dominance (Eq. (25.11))** ([AndersonMooreNagarajaOzment2007],
§25.4.2, Eq. (25.11), p. 643; [DanezisAnderson2005]): for any target node subset `S : Finset ι`,
the aggregate defense budget (censorship cost) under discretionary storage is at least that under
enforced random storage. -/
theorem sum_randomDefenseBudget_le_sum_discretionaryDefenseBudget {ι : Type*}
    (S : Finset ι) (T r : ι → ℝ) (r_s r_c : ℝ)
    (hT : ∀ i ∈ S, 0 ≤ T i) (hr0 : ∀ i ∈ S, 0 ≤ r i) (hr1 : ∀ i ∈ S, r i ≤ 1)
    (hc0 : 0 ≤ r_c) (hc1 : r_c ≤ 1) :
    ∑ i ∈ S, randomDefenseBudget (T i) (r i) r_s r_c ≤
      ∑ i ∈ S, discretionaryDefenseBudget (T i) (r i) r_c :=
  sum_le_sum fun i hi =>
    randomDefenseBudget_le_discretionaryDefenseBudget (hT i hi) (hr0 i hi) (hr1 i hi) hc0 hc1

/-- **Strict aggregate censorship-cost advantage**: if at least one targeted node `i₀ ∈ S` has
positive capacity `T i₀ > 0`, disagrees with the system ratio (`r i₀ ≠ r_s`), and faces an active
non-degenerate censor (`2 U_{i₀}(r_c, 1 - r_c) < 1` and
`0 < U_{i₀}(r_c, 1 - r_c) ∨ U_{i₀}(r_s, 1 - r_s) = 0`), then discretionary storage strictly
increases aggregate censorship cost over random storage. -/
theorem sum_randomDefenseBudget_lt_sum_discretionaryDefenseBudget {ι : Type*}
    (S : Finset ι) (T r : ι → ℝ) (r_s r_c : ℝ)
    (hT : ∀ i ∈ S, 0 ≤ T i) (hr0 : ∀ i ∈ S, 0 ≤ r i) (hr1 : ∀ i ∈ S, r i ≤ 1)
    (hs0 : 0 ≤ r_s) (hs1 : r_s ≤ 1) (hc0 : 0 ≤ r_c) (hc1 : r_c ≤ 1)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hTi₀ : 0 < T i₀) (hne : r_s ≠ r i₀)
    (hActive : 2 * redBlueUtility (r i₀) r_c (1 - r_c) < 1)
    (hNondeg : 0 < redBlueUtility (r i₀) r_c (1 - r_c) ∨
      redBlueUtility (r i₀) r_s (1 - r_s) = 0) :
    ∑ i ∈ S, randomDefenseBudget (T i) (r i) r_s r_c <
      ∑ i ∈ S, discretionaryDefenseBudget (T i) (r i) r_c :=
  sum_lt_sum
    (fun i hi =>
      randomDefenseBudget_le_discretionaryDefenseBudget (hT i hi) (hr0 i hi) (hr1 i hi) hc0 hc1)
    ⟨i₀, hi₀,
      (randomDefenseBudget_lt_discretionaryDefenseBudget_iff hTi₀ (hr0 i₀ hi₀) (hr1 i₀ hi₀)
        hs0 hs1 hc0 hc1).mpr ⟨hActive, hne, hNondeg⟩⟩

/-- **Homogeneous-preference equality** ([AndersonMooreNagarajaOzment2007], §25.4.2, p. 643):
when every node in `S` shares the systemwide preference `r i = r_s`, discretionary and random
storage yield identical aggregate defense budgets. -/
theorem sum_randomDefenseBudget_eq_of_homogeneous {ι : Type*}
    (S : Finset ι) (T r : ι → ℝ) (r_s r_c : ℝ) (hHom : ∀ i ∈ S, r i = r_s) :
    ∑ i ∈ S, randomDefenseBudget (T i) (r i) r_s r_c =
      ∑ i ∈ S, discretionaryDefenseBudget (T i) (r i) r_c :=
  sum_congr rfl fun i hi => by
    simp only [randomDefenseBudget, discretionaryDefenseBudget, hHom i hi]

end Cslib.GameTheory
