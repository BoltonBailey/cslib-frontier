/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.CoverTime
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.Tactic.SumRing

/-!
# Matthews' cover time upper and lower bounds

This module proves Matthews' (1988) harmonic upper and subset lower bounds for the cover time of a
finite Markov chain `P : MarkovChain V` ([LevinPeres2017], 2nd ed., Section 11.2, Theorem 11.2,
printed p. 151 / PDF p. 167, and Proposition 11.4, printed pp. 151–152 / PDF pp. 167–168):

* **Worst-case hitting and cover times (`maxHittingTime`, `maxCoverTime`):**
  `t_hit = ⨆ x, ⨆ y, hittingTime P y x` and `t_cov = ⨆ x, coverTime P x` in `ℝ≥0∞`, reusing
  `hittingTime`, `visitTime`, and `coverTime` together with Mathlib's `harmonic`.
* **Exact last-state decomposition (`visitTime_insert_eq`):**
  `E_x[τ_{insert v A}] = E_x[τ_A] + ∑ y, q_x(A, v, y) * E_y[τ_v]`, where `q_x(A, v, y)` is the
  probability of first covering `A` at state `y` before hitting `v`. Averaging over
  `v ∈ B.erase x` yields an elementary inductive harmonic recurrence in `ℝ≥0∞` without
  measure-theoretic overhead or finiteness hypotheses.
* **Matthews' upper bound (`coverTime_le_harmonic_mul_maxHittingTime`,
  `maxCoverTime_le_harmonic_mul_maxHittingTime`, [LevinPeres2017], Section 11.2, Theorem 11.2,
  printed p. 151 / PDF p. 167):**
  `maxCoverTime P ≤ ENNReal.ofReal (harmonic (Fintype.card V - 1)) * maxHittingTime P`, with
  finite-set refinement.
* **Matthews' subset lower bound (`harmonic_mul_le_visitTime`, `harmonic_mul_le_maxCoverTime`,
  [LevinPeres2017], Section 11.2, Proposition 11.4, printed pp. 151–152 / PDF pp. 167–168):**
  for every `A : Finset V` and start state `x : V`,
  `ENNReal.ofReal (harmonic (A.card - 1)) * (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), hittingTime P b a)`
  is at most `visitTime P A x` (hence at most `coverTime P x` and `maxCoverTime P`), extended from
  `x ∈ A` to all `x : V` by a minimum principle.

## Main definitions

* `Cslib.Probability.MarkovChain.maxHittingTime`: worst-case expected hitting time `t_hit`.
* `Cslib.Probability.MarkovChain.maxCoverTime`: worst-case expected cover time `t_cov`.

## Main results

* `Cslib.Probability.MarkovChain.visitTime_le_harmonic_card_erase_mul_maxHittingTime`:
  Matthews' finite-set upper bound.
* `Cslib.Probability.MarkovChain.coverTime_le_harmonic_mul_maxHittingTime`,
  `Cslib.Probability.MarkovChain.maxCoverTime_le_harmonic_mul_maxHittingTime`:
  Matthews' cover time upper bound ([LevinPeres2017], Section 11.2, Theorem 11.2, printed p. 151 /
  PDF p. 167).
* `Cslib.Probability.MarkovChain.harmonic_mul_le_visitTime_of_le`,
  `Cslib.Probability.MarkovChain.harmonic_mul_le_visitTime`,
  `Cslib.Probability.MarkovChain.harmonic_mul_le_coverTime`,
  `Cslib.Probability.MarkovChain.harmonic_mul_le_maxCoverTime`:
  Matthews' subset lower bound ([LevinPeres2017], Section 11.2, Proposition 11.4, printed
  pp. 151–152 / PDF pp. 167–168).

## References

* [D. A. Levin, Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., Section 10.2 (pp. 129-131 /
  PDF pp. 145-147; eq. (10.6) on p. 129 / PDF p. 145) and Sections 11.1-11.2 (pp. 150-152 / PDF
  pp. 166-168: eq. (11.1) on p. 150 / PDF p. 166, Theorem 11.2 on p. 151 / PDF p. 167, and
  Proposition 11.4 on pp. 151-152 / PDF pp. 167-168)][LevinPeres2017]
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Worst-case hitting and cover times -/

/-- The **worst-case expected hitting time** `t_hit = max_{x, y} E_x[τ_y]` of a finite Markov
chain `P` ([LevinPeres2017], Section 10.2, eq. (10.6), printed p. 129 / PDF p. 145; recalled in
Section 11.2, printed p. 150 / PDF p. 166). -/
@[expose] noncomputable def maxHittingTime (P : MarkovChain V) : ℝ≥0∞ :=
  ⨆ x, ⨆ y, hittingTime P y x

/-- The **worst-case expected cover time** `t_cov = max_x E_x[τ_cov]` of a finite Markov
chain `P` ([LevinPeres2017], Section 11.1, eq. (11.1), printed p. 150 / PDF p. 166). -/
@[expose] noncomputable def maxCoverTime (P : MarkovChain V) : ℝ≥0∞ :=
  ⨆ x, coverTime P x

theorem hittingTime_le_maxHittingTime (P : MarkovChain V) (v x : V) :
    hittingTime P v x ≤ maxHittingTime P :=
  (le_iSup (fun y => hittingTime P y x) v).trans
    (le_iSup (fun z => ⨆ y, hittingTime P y z) x)

theorem maxHittingTime_le_iff {P : MarkovChain V} {c : ℝ≥0∞} :
    maxHittingTime P ≤ c ↔ ∀ x y, hittingTime P y x ≤ c := by
  simp only [maxHittingTime, iSup_le_iff]

theorem coverTime_le_maxCoverTime (P : MarkovChain V) (x : V) :
    coverTime P x ≤ maxCoverTime P :=
  le_iSup (fun z => coverTime P z) x

theorem maxCoverTime_le_iff {P : MarkovChain V} {c : ℝ≥0∞} :
    maxCoverTime P ≤ c ↔ ∀ x, coverTime P x ≤ c := by
  simp only [maxCoverTime, iSup_le_iff]

/-! ### Harmonic and tail-sum helpers -/

private theorem ofReal_harmonic_succ (k : ℕ) :
    ENNReal.ofReal (harmonic (k + 1) : ℝ) =
      ENNReal.ofReal (harmonic k : ℝ) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    ENNReal.ofReal_add (Rat.cast_nonneg.2 (harmonic_nonneg k)) (inv_nonneg.mpr hpos.le),
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]

private theorem mul_ofReal_harmonic_succ (k : ℕ) (c : ℝ≥0∞) :
    ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic (k + 1) : ℝ) * c) =
      ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic k : ℝ) * c) + c := by
  rw [ofReal_harmonic_succ, add_mul, mul_add,
    ← mul_assoc ((k + 1 : ℕ) : ℝ≥0∞) ((k + 1 : ℕ) : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (ENNReal.natCast_ne_top _),
    one_mul]

private theorem one_le_of_forall_add_visitSurvival {P : MarkovChain V} {B : Finset V} {x : V}
    {s : ℝ≥0∞} (hfin : visitTime P B x ≠ ⊤)
    (h : ∀ t, 1 ≤ s + visitSurvival P B t x) : 1 ≤ s := by
  by_contra hlt
  have hpos : 0 < 1 - s := tsub_pos_of_lt (not_le.mp hlt)
  have htop : (⊤ : ℝ≥0∞) ≤ visitTime P B x := by
    calc (⊤ : ℝ≥0∞) = (⨆ n : ℕ, (n : ℝ≥0∞)) * (1 - s) := by
          rw [ENNReal.iSup_natCast, ENNReal.top_mul hpos.ne']
      _ = ⨆ n : ℕ, (n : ℝ≥0∞) * (1 - s) := ENNReal.iSup_mul _ _
      _ ≤ visitTime P B x := iSup_le fun n => by
          calc (n : ℝ≥0∞) * (1 - s) = ∑ _ ∈ range n, (1 - s) := by simp
            _ ≤ ∑ t ∈ range n, visitSurvival P B t x :=
                sum_le_sum fun t _ => tsub_le_iff_left.mpr (h t)
            _ ≤ visitTime P B x := sum_le_tsum _
  exact hfin (top_le_iff.mp htop)

/-! ### Exact last-state decomposition -/

/-- `firstCoverAvoiding P A v t x y` is the probability `P_x(τ_A = t, X_t = y, τ_v > t)` that
the chain started at `x` first finishes covering `A` at time `t` at state `y` without visiting `v`
during times `0, …, t`. -/
private noncomputable def firstCoverAvoiding (P : MarkovChain V) :
    Finset V → V → ℕ → V → V → ℝ≥0∞
  | A, v, 0, x, y => if x ≠ v ∧ A.erase x = ∅ ∧ x = y then 1 else 0
  | A, v, t + 1, x, y =>
      if x ≠ v ∧ A.erase x ≠ ∅ then
        ∑ z, P x z * firstCoverAvoiding P (A.erase x) v t z y
      else 0

private theorem firstCoverAvoiding_self (P : MarkovChain V) (A : Finset V) (v : V) (t : ℕ)
    (y : V) : firstCoverAvoiding P A v t v y = 0 := by
  cases t <;> simp [firstCoverAvoiding]

private theorem firstCoverAvoiding_eq_zero_of_notMem (P : MarkovChain V) :
    ∀ (t : ℕ) {A : Finset V} (v x y : V), A.Nonempty → y ∉ A →
      firstCoverAvoiding P A v t x y = 0
  | 0, A, v, x, y, ⟨a, ha⟩, hy => by
    unfold firstCoverAvoiding
    split_ifs with h
    · exfalso
      have hax : a = x := by
        by_contra hne
        exact notMem_empty a (h.2.1 ▸ mem_erase.mpr ⟨hne, ha⟩)
      exact hy (h.2.2 ▸ hax ▸ ha)
    · rfl
  | t + 1, A, v, x, y, _, hy => by
    unfold firstCoverAvoiding
    split_ifs with h
    · refine sum_eq_zero fun z _ => ?_
      rw [firstCoverAvoiding_eq_zero_of_notMem P t v z y (ne_empty_iff_nonempty.mp h.2)
        fun hy' => hy (erase_subset x A hy'), mul_zero]
    · rfl

omit [Fintype V] in
private theorem erase_erase_ne_empty {B : Finset V} {x v : V} (h : 2 ≤ (B.erase x).card) :
    (B.erase x).erase v ≠ ∅ :=
  (card_pos.mp (show 0 < ((B.erase x).erase v).card by
    have := card_sub_one_le_card_erase (s := B.erase x) (a := v)
    omega)).ne_empty

/-- Exact stepwise decomposition of `visitSurvival P (insert v A)` into `visitSurvival P A` plus
the paths that first finish covering `A` at some time `j ≤ t` at state `y` while avoiding `v`, and
then continue avoiding `v` for the remaining `t - j` steps. -/
private theorem visitSurvival_insert_eq (P : MarkovChain V) (A : Finset V) (v : V) :
    ∀ (t : ℕ) (x : V),
      visitSurvival P (insert v A) t x =
        visitSurvival P A t x +
          ∑ j ∈ range (t + 1), ∑ y, firstCoverAvoiding P A v j x y * survival P v (t - j) y
  | 0, x => by
    rcases eq_or_ne x v with rfl | hxv
    · simp [visitSurvival_insert_self, firstCoverAvoiding_self]
    · have hne : (insert v A).erase x ≠ ∅ := by
        rw [Finset.erase_insert_of_ne hxv.symm]
        exact (insert_nonempty v _).ne_empty
      by_cases hemp : A.erase x = ∅
      · simp [visitSurvival, hemp, hne, firstCoverAvoiding, hxv, survival_zero_of_ne hxv]
      · simp [visitSurvival, hemp, hne, firstCoverAvoiding, hxv]
  | t + 1, x => by
    rcases eq_or_ne x v with rfl | hxv
    · simp [visitSurvival_insert_self, firstCoverAvoiding_self]
    · by_cases hemp : A.erase x = ∅
      · have her : (insert v A).erase x = {v} := by
          rw [Finset.erase_insert_of_ne hxv.symm, hemp, insert_empty_eq]
        have hsurv : visitSurvival P (insert v A) (t + 1) x = survival P v (t + 1) x := by
          simp only [visitSurvival, her, (singleton_nonempty v).ne_empty, ↓reduceIte,
            survival_succ_of_ne hxv]
          exact sum_congr rfl fun z _ => by rw [visitSurvival_singleton]
        rw [hsurv, visitSurvival_of_erase_eq_empty hemp, zero_add, sum_range_succ']
        have htail : ∑ j ∈ range (t + 1), ∑ y,
            firstCoverAvoiding P A v (j + 1) x y * survival P v (t + 1 - (j + 1)) y = 0 :=
          sum_eq_zero fun j _ => sum_eq_zero fun y _ => by simp [firstCoverAvoiding, hemp]
        rw [htail, zero_add]
        simp [firstCoverAvoiding, hxv, hemp]
      · have hne' : insert v (A.erase x) ≠ ∅ := (insert_nonempty v _).ne_empty
        have hstep : visitSurvival P (insert v A) (t + 1) x =
            ∑ z, P x z * (visitSurvival P (A.erase x) t z +
              ∑ j ∈ range (t + 1),
                ∑ y, firstCoverAvoiding P (A.erase x) v j z y * survival P v (t - j) y) := by
          simp only [visitSurvival, Finset.erase_insert_of_ne hxv.symm, hne', ↓reduceIte]
          exact sum_congr rfl fun z _ => by rw [visitSurvival_insert_eq P (A.erase x) v t z]
        have hrhs : visitSurvival P A (t + 1) x =
            ∑ z, P x z * visitSurvival P (A.erase x) t z := by simp [visitSurvival, hemp]
        have hzero : ∑ y, firstCoverAvoiding P A v 0 x y * survival P v (t + 1) y = 0 :=
          sum_eq_zero fun y _ => by simp [firstCoverAvoiding, hemp]
        have hsucc (j : ℕ) (y : V) : firstCoverAvoiding P A v (j + 1) x y =
            ∑ z, P x z * firstCoverAvoiding P (A.erase x) v j z y := by
          simp [firstCoverAvoiding, hxv, hemp]
        rw [hstep, hrhs, sum_range_succ', Nat.sub_zero, hzero, add_zero]
        sum_ring [hsucc, Nat.add_sub_add_right]

/-- Exact visit-time decomposition for adding one vertex `v` to a target set `A`. -/
private theorem visitTime_insert_eq (P : MarkovChain V) (A : Finset V) (v x : V) :
    visitTime P (insert v A) x =
      visitTime P A x + ∑ y, (∑' j, firstCoverAvoiding P A v j x y) * hittingTime P v y := by
  rw [visitTime, visitTime]
  simp_rw [visitSurvival_insert_eq P A v]
  rw [tsum_add]
  congr 1
  simp_rw [sum_comm (s := range _) (t := univ)]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine sum_congr rfl fun y _ => ?_
  rw [hittingTime_eq_tsum_survival, ENNReal.tsum_mul_tsum_eq_tsum_sum_range]

/-- Probability of covering `B.erase v` within `t` steps without hitting `v`, summed over
`v ∈ B.erase x`. -/
private noncomputable def lastAvoidSum (P : MarkovChain V) (B : Finset V) (t : ℕ) (x : V) :
    ℝ≥0∞ :=
  ∑ v ∈ B.erase x, ∑ j ∈ range (t + 1), ∑ y, firstCoverAvoiding P (B.erase v) v j x y

/-- Probability that `v` is avoided until all of `B.erase v` has been visited. -/
private noncomputable def lastAvoidProb (P : MarkovChain V) (B : Finset V) (v x : V) : ℝ≥0∞ :=
  ∑' j, ∑ y, firstCoverAvoiding P (B.erase v) v j x y

private theorem lastAvoidSum_of_card_erase_eq_one (P : MarkovChain V) {B : Finset V} {x : V}
    (h : (B.erase x).card = 1) (t : ℕ) : lastAvoidSum P B t x = 1 := by
  obtain ⟨w, hw⟩ := card_eq_one.mp h
  have hwx : w ≠ x := (mem_erase.mp (hw ▸ mem_singleton_self w)).1
  have her : (B.erase w).erase x = ∅ := by rw [erase_right_comm, hw, erase_singleton]
  rw [lastAvoidSum, hw, sum_singleton, sum_range_succ']
  have htail : ∑ j ∈ range t, ∑ y, firstCoverAvoiding P (B.erase w) w (j + 1) x y = 0 :=
    sum_eq_zero fun j _ => sum_eq_zero fun y _ => by simp [firstCoverAvoiding, her]
  rw [htail, zero_add]
  simp [firstCoverAvoiding, hwx.symm, her]

private theorem lastAvoidSum_succ_of_two_le (P : MarkovChain V) {B : Finset V} {x : V}
    (h : 2 ≤ (B.erase x).card) (t : ℕ) :
    lastAvoidSum P B (t + 1) x = ∑ z, P x z * lastAvoidSum P (B.erase x) t z := by
  have hterm (v : V) (hv : v ∈ B.erase x) :
      ∑ j ∈ range (t + 2), ∑ y, firstCoverAvoiding P (B.erase v) v j x y =
        ∑ j ∈ range (t + 1), ∑ y, ∑ z,
          P x z * firstCoverAvoiding P ((B.erase x).erase v) v j z y := by
    have hxv : x ≠ v := (mem_erase.mp hv).1.symm
    have hne' := erase_erase_ne_empty (v := v) h
    rw [sum_range_succ']
    have h0 : ∑ y, firstCoverAvoiding P (B.erase v) v 0 x y = 0 :=
      sum_eq_zero fun y _ => by simp [firstCoverAvoiding, erase_right_comm, hne']
    rw [h0, add_zero]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    simp [firstCoverAvoiding, hxv, erase_right_comm, hne']
  have hdrop (z : V) :
      ∑ v ∈ B.erase x, ∑ j ∈ range (t + 1), ∑ y,
        firstCoverAvoiding P ((B.erase x).erase v) v j z y =
      lastAvoidSum P (B.erase x) t z := by
    symm
    refine sum_subset (erase_subset z (B.erase x)) fun v hv hv' => ?_
    have hvz : v = z := not_not.mp fun hne => hv' (mem_erase.mpr ⟨hne, hv⟩)
    rw [hvz]
    exact sum_eq_zero fun j _ => sum_eq_zero fun y _ => firstCoverAvoiding_self P _ z j y
  calc lastAvoidSum P B (t + 1) x
      = ∑ v ∈ B.erase x, ∑ j ∈ range (t + 1), ∑ y, ∑ z,
          P x z * firstCoverAvoiding P ((B.erase x).erase v) v j z y := sum_congr rfl hterm
    _ = ∑ z, P x z * ∑ v ∈ B.erase x, ∑ j ∈ range (t + 1), ∑ y,
          firstCoverAvoiding P ((B.erase x).erase v) v j z y := by sum_ring
    _ = ∑ z, P x z * lastAvoidSum P (B.erase x) t z := sum_congr rfl fun z _ => by rw [hdrop z]

private theorem lastAvoidSum_le_one (P : MarkovChain V) :
    ∀ (t : ℕ) (B : Finset V) (x : V), lastAvoidSum P B t x ≤ 1
  | 0, B, x => by
    by_cases h0 : (B.erase x).card = 0
    · simp [lastAvoidSum, card_eq_zero.mp h0]
    · by_cases h1 : (B.erase x).card = 1
      · rw [lastAvoidSum_of_card_erase_eq_one P h1]
      · have h2 : 2 ≤ (B.erase x).card := by omega
        have hz : lastAvoidSum P B 0 x = 0 := sum_eq_zero fun v _ => by
          simp [firstCoverAvoiding, erase_right_comm, erase_erase_ne_empty (v := v) h2]
        rw [hz]
        exact zero_le
  | t + 1, B, x => by
    by_cases h0 : (B.erase x).card = 0
    · simp [lastAvoidSum, card_eq_zero.mp h0]
    · by_cases h1 : (B.erase x).card = 1
      · rw [lastAvoidSum_of_card_erase_eq_one P h1]
      · rw [lastAvoidSum_succ_of_two_le P (by omega)]
        calc ∑ z, P x z * lastAvoidSum P (B.erase x) t z
            ≤ ∑ z, P x z * 1 :=
              sum_le_sum fun z _ => mul_le_mul_right (lastAvoidSum_le_one P t (B.erase x) z) _
          _ = 1 := by simp [sum_apply P x]

private theorem one_le_lastAvoidSum_add_visitSurvival (P : MarkovChain V) :
    ∀ (t : ℕ) (B : Finset V) (x : V), B.erase x ≠ ∅ →
      1 ≤ lastAvoidSum P B t x + visitSurvival P B t x
  | 0, B, x, hne => by simp [visitSurvival, hne]
  | t + 1, B, x, hne => by
    have hpos : 0 < (B.erase x).card := card_pos.mpr (ne_empty_iff_nonempty.mp hne)
    by_cases h1 : (B.erase x).card = 1
    · rw [lastAvoidSum_of_card_erase_eq_one P h1]
      exact le_self_add
    · have h2 : 2 ≤ (B.erase x).card := by omega
      have hvs : visitSurvival P B (t + 1) x = ∑ z, P x z * visitSurvival P (B.erase x) t z := by
        simp [visitSurvival, hne]
      rw [lastAvoidSum_succ_of_two_le P h2, hvs, ← sum_add_distrib]
      calc (1 : ℝ≥0∞) = ∑ z, P x z * 1 := by simp [sum_apply P x]
        _ ≤ ∑ z, P x z * (lastAvoidSum P (B.erase x) t z + visitSurvival P (B.erase x) t z) :=
            sum_le_sum fun z _ => mul_le_mul_right
              (one_le_lastAvoidSum_add_visitSurvival P t (B.erase x) z
                (erase_erase_ne_empty (v := z) h2)) _
        _ = ∑ z, (P x z * lastAvoidSum P (B.erase x) t z +
              P x z * visitSurvival P (B.erase x) t z) :=
            sum_congr rfl fun z _ => mul_add _ _ _

private theorem sum_lastAvoidProb_erase_le_one (P : MarkovChain V) (B : Finset V) (x : V) :
    ∑ v ∈ B.erase x, lastAvoidProb P B v x ≤ 1 := by
  simp_rw [lastAvoidProb]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine ENNReal.tsum_le_of_sum_range_le fun
    | 0 => by simp
    | t + 1 => by
      rw [sum_comm]
      exact lastAvoidSum_le_one P t B x

private theorem one_le_sum_lastAvoidProb_erase (P : MarkovChain V) {B : Finset V} {x : V}
    (hne : B.erase x ≠ ∅) (hfin : visitTime P B x ≠ ⊤) :
    1 ≤ ∑ v ∈ B.erase x, lastAvoidProb P B v x := by
  refine one_le_of_forall_add_visitSurvival hfin fun t => ?_
  refine (one_le_lastAvoidSum_add_visitSurvival P t B x hne).trans (add_le_add_left ?_ _)
  simp_rw [lastAvoidProb]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, lastAvoidSum, sum_comm]
  exact sum_le_tsum _

/-! ### Matthews' upper bound (Levin–Peres, Theorem 11.2) -/

omit [Fintype V] [DecidableEq V] in
private theorem harmonic_step_le {k : ℕ} {s : Finset V} {w : V → ℝ≥0∞} {a c : ℝ≥0∞}
    (hs : s.card = k + 1) (hw : ∑ v ∈ s, w v ≤ 1)
    (ha : ∀ v ∈ s, a ≤ ENNReal.ofReal (harmonic k : ℝ) * c + w v * c) :
    a ≤ ENNReal.ofReal (harmonic (k + 1) : ℝ) * c := by
  have hmul : ((k + 1 : ℕ) : ℝ≥0∞) * a ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic (k + 1) : ℝ) * c) := by
    calc ((k + 1 : ℕ) : ℝ≥0∞) * a
        = ∑ _ ∈ s, a := by rw [sum_const, hs, nsmul_eq_mul]
      _ ≤ ∑ v ∈ s, (ENNReal.ofReal (harmonic k : ℝ) * c + w v * c) := sum_le_sum ha
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic k : ℝ) * c) +
            (∑ v ∈ s, w v) * c := by rw [sum_add_distrib, sum_const, hs, nsmul_eq_mul, ← sum_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic k : ℝ) * c) + 1 * c :=
          add_le_add_right (mul_le_mul_left hw _) _
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic (k + 1) : ℝ) * c) := by
          rw [one_mul, mul_ofReal_harmonic_succ]
  exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    (ENNReal.natCast_ne_top _)).mp hmul

/-- **Matthews' finite-set upper bound**: the expected time to visit every vertex of `B` starting
from `x` is at most `H_{|B \ {x}|} * maxHittingTime P`. -/
theorem visitTime_le_harmonic_card_erase_mul_maxHittingTime (P : MarkovChain V) (B : Finset V)
    (x : V) :
    visitTime P B x ≤ ENNReal.ofReal (harmonic (B.erase x).card : ℝ) * maxHittingTime P := by
  suffices h : ∀ (k : ℕ) (B : Finset V), (B.erase x).card = k →
      visitTime P B x ≤ ENNReal.ofReal (harmonic k : ℝ) * maxHittingTime P from
    h (B.erase x).card B rfl
  intro k
  induction k with
  | zero =>
    intro B hk
    have h0 : visitTime P B x = 0 := by
      simp [visitTime, visitSurvival_of_erase_eq_empty (card_eq_zero.mp hk)]
    rw [h0]
    exact zero_le
  | succ k ih =>
    intro B hk
    refine harmonic_step_le hk (sum_lastAvoidProb_erase_le_one P B x) fun v hv => ?_
    have hvB : v ∈ B := (mem_erase.mp hv).2
    have hcard' : ((B.erase v).erase x).card = k := by
      rw [erase_right_comm, card_erase_of_mem hv, hk]
      exact Nat.pred_succ k
    calc visitTime P B x
        = visitTime P (insert v (B.erase v)) x := by rw [insert_erase hvB]
      _ = visitTime P (B.erase v) x +
            ∑ y, (∑' j, firstCoverAvoiding P (B.erase v) v j x y) * hittingTime P v y :=
          visitTime_insert_eq P (B.erase v) v x
      _ ≤ ENNReal.ofReal (harmonic k : ℝ) * maxHittingTime P +
            ∑ y, (∑' j, firstCoverAvoiding P (B.erase v) v j x y) * maxHittingTime P :=
          add_le_add (ih (B.erase v) hcard')
            (sum_le_sum fun y _ => mul_le_mul_right (hittingTime_le_maxHittingTime P v y) _)
      _ = ENNReal.ofReal (harmonic k : ℝ) * maxHittingTime P +
            lastAvoidProb P B v x * maxHittingTime P := by
          rw [← sum_mul, lastAvoidProb,
            Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]

/-- **Matthews' Cover Time Upper Bound** (pointwise form, [LevinPeres2017], Section 11.2,
Theorem 11.2, printed p. 151 / PDF p. 167): from every start state `x`,
`E_x[τ_cov] ≤ H_{|V| - 1} * t_hit`. -/
theorem coverTime_le_harmonic_mul_maxHittingTime (P : MarkovChain V) (x : V) :
    coverTime P x ≤ ENNReal.ofReal (harmonic (Fintype.card V - 1) : ℝ) * maxHittingTime P := by
  simpa [coverTime, card_erase_of_mem (mem_univ x), card_univ] using
    visitTime_le_harmonic_card_erase_mul_maxHittingTime P Finset.univ x

/-- **Matthews' Cover Time Upper Bound** ([LevinPeres2017], Section 11.2, Theorem 11.2, printed
p. 151 / PDF p. 167): for every finite Markov chain `P` on `V`,
`t_cov ≤ H_{|V| - 1} * t_hit`. -/
theorem maxCoverTime_le_harmonic_mul_maxHittingTime (P : MarkovChain V) :
    maxCoverTime P ≤ ENNReal.ofReal (harmonic (Fintype.card V - 1) : ℝ) * maxHittingTime P :=
  maxCoverTime_le_iff.mpr fun x => coverTime_le_harmonic_mul_maxHittingTime P x

/-! ### Matthews' subset lower bound (Levin–Peres, Proposition 11.4) -/

omit [Fintype V] [DecidableEq V] in
private theorem le_harmonic_step {k : ℕ} {s : Finset V} {w : V → ℝ≥0∞} {a c : ℝ≥0∞}
    (hs : s.card = k + 1) (hw : 1 ≤ ∑ v ∈ s, w v)
    (ha : ∀ v ∈ s, ENNReal.ofReal (harmonic k : ℝ) * c + w v * c ≤ a) :
    ENNReal.ofReal (harmonic (k + 1) : ℝ) * c ≤ a := by
  have hmul : ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic (k + 1) : ℝ) * c) ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * a := by
    calc ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic (k + 1) : ℝ) * c)
        = ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic k : ℝ) * c) + 1 * c := by
          rw [mul_ofReal_harmonic_succ, one_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (harmonic k : ℝ) * c) +
            (∑ v ∈ s, w v) * c := add_le_add_right (mul_le_mul_left hw _) _
      _ = ∑ v ∈ s, (ENNReal.ofReal (harmonic k : ℝ) * c + w v * c) := by
          rw [sum_add_distrib, sum_const, hs, nsmul_eq_mul, ← sum_mul]
      _ ≤ ∑ _ ∈ s, a := sum_le_sum ha
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * a := by rw [sum_const, hs, nsmul_eq_mul]
  exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    (ENNReal.natCast_ne_top _)).mp hmul

private theorem visitTime_eq_one_add_of_notMem (P : MarkovChain V) {A : Finset V} (hne : A.Nonempty)
    {x : V} (hx : x ∉ A) : visitTime P A x = 1 + ∑ z, P x z * visitTime P A z := by
  have her : A.erase x = A := erase_eq_of_notMem hx
  calc visitTime P A x
      = visitSurvival P A 0 x + ∑' t, visitSurvival P A (t + 1) x :=
        tsum_eq_zero_add' CompleteLattice.summable
    _ = 1 + ∑' t, ∑ z, P x z * visitSurvival P A t z := by
        simp [visitSurvival, her, hne.ne_empty]
    _ = 1 + ∑ z, P x z * visitTime P A z := by
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        simp_rw [ENNReal.tsum_mul_left, visitTime]

/-- Minimum principle for `visitTime`: if `c ≤ visitTime P A a` for every `a ∈ A`, then
`c ≤ visitTime P A x` for every start state `x` (including `x ∉ A`). -/
private theorem le_visitTime_of_forall_mem (P : MarkovChain V) {A : Finset V} (hne : A.Nonempty)
    {c : ℝ≥0∞} (hc : ∀ a ∈ A, c ≤ visitTime P A a) (x : V) : c ≤ visitTime P A x := by
  have ⟨a₀, _⟩ := hne
  obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (visitTime P A) ⟨a₀, mem_univ a₀⟩
  refine le_trans ?_ (hx₀ x (mem_univ x))
  by_cases hmem : x₀ ∈ A
  · exact hc x₀ hmem
  · by_cases htop : visitTime P A x₀ = ⊤
    · exact htop.symm ▸ le_top
    · exfalso
      have hge : 1 + visitTime P A x₀ ≤ visitTime P A x₀ := by
        calc 1 + visitTime P A x₀
            = 1 + ∑ z, P x₀ z * visitTime P A x₀ := by rw [← sum_mul, sum_apply, one_mul]
          _ ≤ 1 + ∑ z, P x₀ z * visitTime P A z :=
              add_le_add_right (sum_le_sum fun z _ => mul_le_mul_right (hx₀ z (mem_univ z)) _) _
          _ = visitTime P A x₀ := (visitTime_eq_one_add_of_notMem P hne hmem).symm
      have h10 : (1 : ℝ≥0∞) ≤ 0 :=
        (ENNReal.add_le_add_iff_right htop).mp (by simpa using hge)
      exact one_ne_zero (nonpos_iff_eq_zero.mp h10)

/-- Inductive Matthews lower bound for starting states `x ∈ A`. -/
private theorem harmonic_mul_le_visitTime_of_mem (P : MarkovChain V) {m : ℝ≥0∞} :
    ∀ (k : ℕ) (A : Finset V), A.card = k + 1 →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ hittingTime P b a) →
      ∀ x ∈ A, ENNReal.ofReal (harmonic k : ℝ) * m ≤ visitTime P A x
  | 0, _, _, _, _, _ => by simp
  | k + 1, A, hcard, hm, x, hx => by
    by_cases hfin : visitTime P A x = ⊤
    · exact hfin.symm ▸ le_top
    · have hcard_er : (A.erase x).card = k + 1 := by
        rw [card_erase_of_mem hx, hcard]
        exact Nat.pred_succ _
      have hne_er : A.erase x ≠ ∅ := (card_pos.mp (by omega)).ne_empty
      refine le_harmonic_step hcard_er (one_le_sum_lastAvoidProb_erase P hne_er hfin) fun v hv => ?_
      obtain ⟨hvx, hvA⟩ := mem_erase.mp hv
      have hcard' : (A.erase v).card = k + 1 := by
        rw [card_erase_of_mem hvA, hcard]
        exact Nat.pred_succ _
      have hne' : (A.erase v).Nonempty := card_pos.mp (by omega)
      have hih := harmonic_mul_le_visitTime_of_mem P k (A.erase v) hcard'
        (fun a ha b hb => hm a (erase_subset v A ha) b (erase_subset v A hb))
        x (mem_erase.mpr ⟨hvx.symm, hx⟩)
      have hhit (y : V) :
          (∑' j, firstCoverAvoiding P (A.erase v) v j x y) * m ≤
            (∑' j, firstCoverAvoiding P (A.erase v) v j x y) * hittingTime P v y := by
        by_cases hy : y ∈ A.erase v
        · obtain ⟨hyv, hyA⟩ := mem_erase.mp hy
          exact mul_le_mul_right (hm y hyA v hvA hyv) _
        · have hz : ∑' j, firstCoverAvoiding P (A.erase v) v j x y = 0 := by
            simp [firstCoverAvoiding_eq_zero_of_notMem P _ v x y hne' hy]
          rw [hz, zero_mul, zero_mul]
      calc ENNReal.ofReal (harmonic k : ℝ) * m + lastAvoidProb P A v x * m
          = ENNReal.ofReal (harmonic k : ℝ) * m +
              ∑ y, (∑' j, firstCoverAvoiding P (A.erase v) v j x y) * m := by
            rw [← sum_mul, lastAvoidProb,
              Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        _ ≤ visitTime P (A.erase v) x +
              ∑ y, (∑' j, firstCoverAvoiding P (A.erase v) v j x y) * hittingTime P v y :=
            add_le_add hih (sum_le_sum fun y _ => hhit y)
        _ = visitTime P (insert v (A.erase v)) x := (visitTime_insert_eq P (A.erase v) v x).symm
        _ = visitTime P A x := by rw [insert_erase hvA]

/-- **Matthews' Subset Lower Bound** (parametric form, [LevinPeres2017], Section 11.2,
Proposition 11.4, printed pp. 151–152 / PDF pp. 167–168): if every ordered pair of distinct states
in `A` has expected hitting time at least `m`, then the expected time to visit all of `A` from any
start state `x` is at least `H_{|A| - 1} * m`. -/
theorem harmonic_mul_le_visitTime_of_le (P : MarkovChain V) {A : Finset V} {m : ℝ≥0∞}
    (hm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ hittingTime P b a) (x : V) :
    ENNReal.ofReal (harmonic (A.card - 1) : ℝ) * m ≤ visitTime P A x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard : A.card = (A.card - 1) + 1 := (Nat.sub_add_cancel hne.card_pos).symm
    exact le_visitTime_of_forall_mem P hne
      (harmonic_mul_le_visitTime_of_mem P (A.card - 1) A hcard hm) x

/-- **Matthews' Subset Lower Bound** (finite-set form, [LevinPeres2017], Section 11.2,
Proposition 11.4, printed pp. 151–152 / PDF pp. 167–168): for every subset `A : Finset V` and
start state `x`, `H_{|A| - 1} * min_{a ≠ b ∈ A} E_a[τ_b] ≤ E_x[τ_A]`. -/
theorem harmonic_mul_le_visitTime (P : MarkovChain V) (A : Finset V) (x : V) :
    ENNReal.ofReal (harmonic (A.card - 1) : ℝ) *
      (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), hittingTime P b a) ≤ visitTime P A x :=
  harmonic_mul_le_visitTime_of_le P (fun a ha b hb hab =>
    iInf₂_le_of_le a ha <| iInf₂_le_of_le b hb <|
      iInf_le (fun _ : a ≠ b => hittingTime P b a) hab) x

/-- **Matthews' Subset Lower Bound** (pointwise cover time form, [LevinPeres2017], Section 11.2,
Proposition 11.4, printed pp. 151–152 / PDF pp. 167–168): for every subset `A : Finset V` and
every start state `x`, `H_{|A| - 1} * min_{a ≠ b ∈ A} E_a[τ_b] ≤ E_x[τ_cov]`. -/
theorem harmonic_mul_le_coverTime (P : MarkovChain V) (A : Finset V) (x : V) :
    ENNReal.ofReal (harmonic (A.card - 1) : ℝ) *
      (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), hittingTime P b a) ≤ coverTime P x :=
  (harmonic_mul_le_visitTime P A x).trans (visitTime_mono (subset_univ A) x)

/-- **Matthews' Subset Lower Bound** ([LevinPeres2017], Section 11.2, Proposition 11.4, statement
printed p. 151 / PDF p. 167, proof printed p. 152 / PDF p. 168): for every subset `A : Finset V`,
`H_{|A| - 1} * min_{a ≠ b ∈ A} E_a[τ_b] ≤ t_cov`. -/
theorem harmonic_mul_le_maxCoverTime (P : MarkovChain V) (A : Finset V) :
    ENNReal.ofReal (harmonic (A.card - 1) : ℝ) *
      (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), hittingTime P b a) ≤ maxCoverTime P := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · simp
  · exact (harmonic_mul_le_coverTime P A x).trans (coverTime_le_maxCoverTime P x)

end Cslib.Probability.MarkovChain
