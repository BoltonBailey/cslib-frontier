/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.Basic
public import CslibFrontier.Probability.OptimalStopping.Secretary
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive limited-supply online secretary auction (`Auction 3`)

In the single-unit limited-supply online auction environment ([Parkes2007], §16.3.3, pp. 424–427),
one indivisible non-expiring item is allocated to at most one of
`N` dynamically arriving and departing agents with single-valued types `θᵢ = (aᵢ, dᵢ, vᵢ)`, under
*no early-arrival* and *arbitrary departure* misreports (`AgentType.NoEarlyArrival`).

A naive secretary auction (`naiveSecretaryMechanism k`) observes the first `k` bids, sets the
maximum observed bid `p` as a posted price, and never sells at the transition; [Parkes2007],
Example 16.20 (p. 426) shows that a patient early high-value bidder can profitably delay its arrival
into the accepting phase (`naiveSecretary_not_isDSIC`).

`Auction 3` (`secretaryMechanism k`, [Parkes2007], §16.3.3, p. 426) fixes this by checking at the
transition period `τ` (the earliest period by which at least `k` bids have arrived) whether the
highest-value bidder `w*` among those `S = {j | aⱼ ≤ τ}` (ties broken by smallest index,
independently of departures) is still present (`τ ≤ d_{w*}`):
* **Transition**: if `τ ≤ d_{w*}`, allocate to `w*` at period `τ` for price
  `q = max_{j ∈ S \ {w*}} vⱼ` (or `0` if `S = {w*}`).
* **Accepting**: otherwise, allocate to the earliest arriving agent strictly after `τ` (ties broken
  by smallest index) with value at least `p = v_{w*}`, at its arrival period for price `p`.

## Main definitions

* `naiveSecretaryPolicy`, `naiveSecretaryMechanism`: straw-man fixed-cutoff secretary auction
  ([Parkes2007], §16.3.3, pp. 425–426).
* `secretaryPolicy`, `secretaryMechanism`, `auction3Cutoff`: adaptive limited-supply secretary
  auction `Auction 3` with learning cutoff `k` and standard `⌊N / e⌋` cutoff
  ([Parkes2007], §16.3.3, p. 426).
* `randomOrderProfile`, `expectedWelfare`, `expectedRevenue`: random-ordering adversarial model
  matching `N` values with `N` arrival–departure windows uniformly over `Equiv.Perm (Fin N)`
  ([Parkes2007], §16.3.3, p. 425).
* `binomialExpectedWelfare`, `binomialExpectedRevenue`: randomized `Binomial(N, 1/2)` sample-split
  variant of `Auction 3` (inspired by [HajiaghayiKleinbergParkes2004]; primary PDF not inspected
  locally, so no internal theorem or page locator is claimed).

## Main results

* `naiveSecretary_not_isDSIC`: [Parkes2007], Example 16.20 (p. 426) — the naive `⌊6/e⌋ = 2` cutoff
  secretary auction fails DSIC via delayed arrival.
* `secretaryPolicy_isCausal`, `secretaryPolicy_atMostOne`, `secretaryPolicy_isMonotone`:
  causality, single-unit feasibility, and online monotonicity of `Auction 3`.
* `secretaryMechanism_transition_outcome`, `secretaryMechanism_accepting_outcome`: exact
  Transition and Accepting phase allocation and payment characterizations of `Auction 3`.
* `secretaryMechanism_payment_eq_criticalPayment`, `secretaryMechanism_isIR`,
  `secretaryMechanism_isNPT`, `secretaryMechanism_isLoserZero`,
  `secretaryMechanism_isDSICNoEarlyArrival`: **Theorem 16.21** of [Parkes2007] (p. 426) —
  `Auction 3` is strongly truthful under no early-arrival and arbitrary departure misreports, with
  payments equal to online critical values.
* `expectedWelfare_ge`, `expectedRevenue_ge`: exact finite-`N` random-ordering efficiency and VCG
  revenue lower bounds for cutoffs `k`, reusing
  `Cslib.Probability.OptimalStopping.Secretary.cutoffValue`.
* `expectedWelfare_floor_ge`, `expectedRevenue_floor_ge`, `tendsto_revenueRatio_floor`:
  **Theorem 16.23** of [Parkes2007] (p. 427) — with `k = ⌊N/e⌋`, `Auction 3` achieves expected
  efficiency at least `(1/e - 1/N) · v_max` (`e + o(1)`-competitive) and expected revenue at least
  `(⌊N/e⌋ (⌊N/e⌋ - 1) / (N (N - 1))) · v_second` (`e² + o(1)`-competitive as `N → ∞`).
* `binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`: self-contained finite-`N` proofs of
  `4`-competitive efficiency and `8`-competitive VCG revenue for every `N ≥ 2` under
  `Binomial(N, 1/2)` cutoffs (inspired by [HajiaghayiKleinbergParkes2004]; locator not verified
  against primary PDF).

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
* [M. T. Hajiaghayi, R. Kleinberg, and D. C. Parkes, *Adaptive Limited-Supply Online
  Auctions*][HajiaghayiKleinbergParkes2004]
-/

open scoped BigOperators ENNReal
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Secretary

public section

namespace Cslib.GameTheory.OnlineMechanism

/-! ### Common Learning-Phase Helpers -/

section PriorityHelpers

variable {ι : Type*} [LinearOrder ι] {T : ℕ}

/-- Strict value-priority relation: higher value wins, ties broken by smaller agent index
(independent of departure times). -/
private def ValBeats (θ : ι → AgentType (Fin T)) (i j : ι) : Prop :=
  (θ j).value < (θ i).value ∨ ((θ j).value = (θ i).value ∧ i < j)

private theorem valBeats_irrefl (θ : ι → AgentType (Fin T)) (i : ι) : ¬ ValBeats θ i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem valBeats_trans {θ : ι → AgentType (Fin T)} {i j k : ι}
    (h1 : ValBeats θ i j) (h2 : ValBeats θ j k) : ValBeats θ i k := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he2.trans he1, hl1.trans hl2⟩

private theorem valBeats_le {θ : ι → AgentType (Fin T)} {i j : ι} (h : ValBeats θ i j) :
    (θ j).value ≤ (θ i).value := by
  rcases h with h | ⟨h, _⟩ <;> exact h.le

/-- Lexicographic minimizer on a nonempty finset `S` with key `f : ι → β`, breaking ties by
smallest index `i : ι`. -/
private theorem exists_lex_min {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) :
    ∃ w ∈ S, ∀ j ∈ S, j ≠ w → f w < f j ∨ (f w = f j ∧ w < j) := by
  classical
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image S f hS
  set M := S.filter fun j => f j = f m
  have hM : M.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, rfl⟩⟩
  set w := M.min' hM
  obtain ⟨hwS, hwf⟩ := Finset.mem_filter.mp (Finset.min'_mem M hM)
  refine ⟨w, hwS, fun j hj hne => ?_⟩
  have hle : f w ≤ f j := hwf ▸ hm_min j hj
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · have hjM : j ∈ M := Finset.mem_filter.mpr ⟨hj, heq.symm.trans hwf⟩
    exact Or.inr ⟨heq, lt_of_le_of_ne (Finset.min'_le M j hjM) (Ne.symm hne)⟩

/-- Every nonempty finite set of agents has a unique `ValBeats`-maximum. -/
private theorem exists_topVal (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty) :
    ∃ w ∈ S, ∀ j ∈ S, j ≠ w → ValBeats θ w j := by
  obtain ⟨w, hw, hmin⟩ := exists_lex_min (fun j => -(θ j).value) hS
  refine ⟨w, hw, fun j hj hne => ?_⟩
  rcases hmin j hj hne with hlt | ⟨heq, hlt⟩
  · exact Or.inl (neg_lt_neg_iff.mp hlt)
  · exact Or.inr ⟨(neg_inj.mp heq).symm, hlt⟩

private theorem topVal_unique {θ : ι → AgentType (Fin T)} {S : Finset ι} {w₁ w₂ : ι}
    (hw₁ : w₁ ∈ S) (h1 : ∀ j ∈ S, j ≠ w₁ → ValBeats θ w₁ j)
    (hw₂ : w₂ ∈ S) (h2 : ∀ j ∈ S, j ≠ w₂ → ValBeats θ w₂ j) : w₁ = w₂ := by
  by_contra hne
  exact valBeats_irrefl θ w₁ (valBeats_trans (h1 w₂ hw₂ (Ne.symm hne)) (h2 w₁ hw₁ hne))

/-- Unique `ValBeats`-maximum of a nonempty finset `S`. -/
private noncomputable def topVal (θ : ι → AgentType (Fin T)) {S : Finset ι}
    (hS : S.Nonempty) : ι :=
  Classical.choose (exists_topVal θ hS)

private theorem topVal_mem (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty) :
    topVal θ hS ∈ S :=
  (Classical.choose_spec (exists_topVal θ hS)).1

private theorem topVal_beats (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) (hne : j ≠ topVal θ hS) : ValBeats θ (topVal θ hS) j :=
  (Classical.choose_spec (exists_topVal θ hS)).2 j hj hne

private theorem topVal_eq_of_beats (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {w : ι} (hw : w ∈ S) (hb : ∀ j ∈ S, j ≠ w → ValBeats θ w j) : topVal θ hS = w :=
  topVal_unique (topVal_mem θ hS) (fun _ hj hne => topVal_beats θ hS hj hne) hw hb

private theorem value_le_topVal (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) : (θ j).value ≤ (θ (topVal θ hS)).value := by
  rcases eq_or_ne j (topVal θ hS) with rfl | hne
  · exact le_rfl
  · exact valBeats_le (topVal_beats θ hS hj hne)

/-- Strict earliest-arrival relation: strictly earlier arrival wins, ties broken by smaller index
(independent of values and departures). -/
private def ArrBefore (θ : ι → AgentType (Fin T)) (i j : ι) : Prop :=
  (θ i).arrival < (θ j).arrival ∨ ((θ i).arrival = (θ j).arrival ∧ i < j)

private theorem arrBefore_irrefl (θ : ι → AgentType (Fin T)) (i : ι) : ¬ ArrBefore θ i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem arrBefore_trans {θ : ι → AgentType (Fin T)} {i j k : ι}
    (h1 : ArrBefore θ i j) (h2 : ArrBefore θ j k) : ArrBefore θ i k := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩

private theorem exists_firstArr (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty) :
    ∃ w ∈ Q, ∀ j ∈ Q, j ≠ w → ArrBefore θ w j :=
  exists_lex_min (fun j => (θ j).arrival) hQ

private theorem firstArr_unique {θ : ι → AgentType (Fin T)} {Q : Finset ι} {w₁ w₂ : ι}
    (hw₁ : w₁ ∈ Q) (h1 : ∀ j ∈ Q, j ≠ w₁ → ArrBefore θ w₁ j)
    (hw₂ : w₂ ∈ Q) (h2 : ∀ j ∈ Q, j ≠ w₂ → ArrBefore θ w₂ j) : w₁ = w₂ := by
  by_contra hne
  exact arrBefore_irrefl θ w₁ (arrBefore_trans (h1 w₂ hw₂ (Ne.symm hne)) (h2 w₁ hw₁ hne))

private noncomputable def firstArr (θ : ι → AgentType (Fin T)) {Q : Finset ι}
    (hQ : Q.Nonempty) : ι :=
  Classical.choose (exists_firstArr θ hQ)

private theorem firstArr_mem (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty) :
    firstArr θ hQ ∈ Q :=
  (Classical.choose_spec (exists_firstArr θ hQ)).1

private theorem firstArr_before (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty)
    {j : ι} (hj : j ∈ Q) (hne : j ≠ firstArr θ hQ) : ArrBefore θ (firstArr θ hQ) j :=
  (Classical.choose_spec (exists_firstArr θ hQ)).2 j hj hne

private theorem firstArr_eq_of_before (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty)
    {w : ι} (hw : w ∈ Q) (hb : ∀ j ∈ Q, j ≠ w → ArrBefore θ w j) : firstArr θ hQ = w :=
  firstArr_unique (firstArr_mem θ hQ) (fun _ hj hne => firstArr_before θ hQ hj hne) hw hb

/-- Maximum value among agents in `S` other than `w`, or `0` if `S.erase w` is empty. -/
private noncomputable def maxOtherVal (θ : ι → AgentType (Fin T)) (S : Finset ι) (w : ι) : ℝ :=
  open Classical in
  if h : (S.erase w).Nonempty then (S.erase w).sup' h fun j => (θ j).value else 0

private theorem maxOtherVal_nonneg (θ : ι → AgentType (Fin T)) (S : Finset ι) (w : ι) :
    0 ≤ maxOtherVal θ S w := by
  classical
  unfold maxOtherVal
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (θ j).value_nonneg.trans (Finset.le_sup' (f := fun j => (θ j).value) hj)
  · exact le_rfl

private theorem value_le_maxOtherVal {θ : ι → AgentType (Fin T)} {S : Finset ι} {w j : ι}
    (hj : j ∈ S) (hne : j ≠ w) : (θ j).value ≤ maxOtherVal θ S w := by
  classical
  have hmem : j ∈ S.erase w := Finset.mem_erase.mpr ⟨hne, hj⟩
  unfold maxOtherVal
  rw [dite_eq_left ⟨j, hmem⟩]
  exact Finset.le_sup' (f := fun x => (θ x).value) hmem

private theorem maxOtherVal_le_iff {θ : ι → AgentType (Fin T)} {S : Finset ι} {w : ι} {c : ℝ}
    (hc : 0 ≤ c) :
    maxOtherVal θ S w ≤ c ↔ ∀ j ∈ S, j ≠ w → (θ j).value ≤ c := by
  classical
  unfold maxOtherVal
  split_ifs with h
  · simp only [Finset.sup'_le_iff, Finset.mem_erase, and_imp]
    exact ⟨fun hle j hj hne => hle j hne hj, fun hle j hne hj => hle j hj hne⟩
  · exact ⟨fun _ j hj hne => absurd ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩ h, fun _ => hc⟩

private theorem maxOtherVal_le_topVal (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty) :
    maxOtherVal θ S (topVal θ hS) ≤ (θ (topVal θ hS)).value := by
  rw [maxOtherVal_le_iff (θ (topVal θ hS)).value_nonneg]
  intro j hj _
  exact value_le_topVal θ hS hj

end PriorityHelpers

section ArrivalHelpers

variable {ι : Type*} [Fintype ι] {T : ℕ}

/-- The set of agents whose reported arrival is at most `t`. -/
private noncomputable def arrivedBy (θ : ι → AgentType (Fin T)) (t : Fin T) : Finset ι :=
  open Classical in Finset.univ.filter fun j => (θ j).arrival ≤ t

/-- The set of periods by which at least `k` agents have arrived. -/
private noncomputable def transitionSet (k : ℕ) (θ : ι → AgentType (Fin T)) : Finset (Fin T) :=
  open Classical in Finset.univ.filter fun t => k ≤ (arrivedBy θ t).card

private theorem arrivedBy_nonempty_of_transition {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty) :
    (arrivedBy θ ((transitionSet k θ).min' htr)).Nonempty :=
  Finset.card_pos.mp (by have := (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2; omega)

private theorem arrivedBy_eq_of_agree {θ θ' : ι → AgentType (Fin T)} {t s : Fin T} (hst : s ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    arrivedBy θ s = arrivedBy θ' s := by
  classical
  ext j
  simp only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (hagree j (.inl (h.trans hst))) ▸ h,
    fun h => (hagree j (.inr (h.trans hst))).symm ▸ h⟩

end ArrivalHelpers

/-! ### Naive Fixed-Cutoff Secretary Auction & Example 16.20 -/

section NaiveSecretary

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

open Classical in
/-- Straw-man fixed-cutoff secretary allocation policy ([Parkes2007], §16.3.3, pp. 425–426):
observe all bids arriving by the transition period `τ` (when `k ≥ 1` bids have arrived), set
`p = max_{j ∈ arrivedBy θ τ} vⱼ`, and allocate at arrival to the earliest agent arriving strictly
after `τ` with value strictly greater than `p` (breaking ties by smallest index). -/
noncomputable def naiveSecretaryPolicy (k : ℕ) : Policy ι (Fin T) where
  alloc θ i :=
    if hk : 1 ≤ k then
      if htr : (transitionSet k θ).Nonempty then
        let τ := (transitionSet k θ).min' htr
        let p := (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value
        if hQ : Q.Nonempty then
          if i = firstArr θ hQ then some (θ i).arrival else none
        else none
      else none
    else none
  alloc_in_window θ i t ht := by
    dsimp only at ht
    split_ifs at ht
    · have hteq := Option.some.inj ht
      rw [← hteq]
      exact ⟨le_rfl, (θ i).arrival_le_departure⟩

open Classical in
/-- Straw-man fixed-cutoff secretary auction ([Parkes2007], §16.3.3, pp. 425–426): pairs
`naiveSecretaryPolicy k` with charging the winner the learning-phase maximum `p`. -/
noncomputable def naiveSecretaryMechanism (k : ℕ) : Mechanism ι (Fin T) where
  policy := naiveSecretaryPolicy k
  payment θ i :=
    if hk : 1 ≤ k then
      if htr : (transitionSet k θ).Nonempty then
        let τ := (transitionSet k θ).min' htr
        let p := (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value
        if hQ : Q.Nonempty then
          if i = firstArr θ hQ then p else 0
        else 0
      else 0
    else 0

/-- Helper for Example 16.20: if `arrivedBy θ t` has size `≥ 2` and every period `< t` has at most
one arrival (`arrivedBy θ m ⊆ {a}`), then the transition period for `k = 2` is `t`. -/
private theorem transition_min_eq_of_singleton_before {θ : Fin 6 → AgentType (Fin 10)}
    {t : Fin 10} {a : Fin 6}
    (ht : 2 ≤ (arrivedBy θ t).card)
    (hbefore : ∀ m : Fin 10, m < t → arrivedBy θ m ⊆ {a}) :
    ∃ htr : (transitionSet 2 θ).Nonempty, (transitionSet 2 θ).min' htr = t := by
  classical
  have hmem : t ∈ transitionSet 2 θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  refine ⟨⟨t, hmem⟩, le_antisymm (Finset.min'_le _ t hmem) ?_⟩
  by_contra hlt
  push Not at hlt
  have hge := (Finset.mem_filter.mp (Finset.min'_mem _ ⟨t, hmem⟩)).2
  have hle : (arrivedBy θ ((transitionSet 2 θ).min' ⟨t, hmem⟩)).card ≤ 1 :=
    (Finset.card_le_card (hbefore _ hlt)).trans (by simp)
  omega

/-- **Example 16.20** of [Parkes2007] (p. 426): with `N = 6` agents and cutoff `⌊6 / e⌋ = 2`,
the naive fixed-cutoff secretary auction is not DSIC even under no early-arrival and no
late-departure misreports. On types `(1, 7, 6), (3, 7, 2), (4, 8, 4), (6, 7, 8)` (plus two later
agents), agent `0` loses truthfully (utility `0`, while agent `3` wins at `6` for price `6`),
whereas delaying arrival to `(5, 7, 6)` lets agent `0` win at period `5` for price `4`
(utility `2 > 0`). -/
theorem naiveSecretary_not_isDSIC :
    ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 ∧
    ¬ (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSIC := by
  classical
  have hfloor : ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hlo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hhi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    constructor
    · rw [le_div_iff₀ hepos]; push_cast; linarith
    · rw [div_lt_iff₀ hepos]; push_cast; linarith
  refine ⟨hfloor, fun hdsic => ?_⟩
  let θ_true : Fin 6 → AgentType (Fin 10) :=
    ![⟨1, 7, 6, by decide, by norm_num⟩,
      ⟨3, 7, 2, by decide, by norm_num⟩,
      ⟨4, 8, 4, by decide, by norm_num⟩,
      ⟨6, 7, 8, by decide, by norm_num⟩,
      ⟨8, 9, 1, by decide, by norm_num⟩,
      ⟨9, 9, 1, by decide, by norm_num⟩]
  let θ_delay : Fin 6 → AgentType (Fin 10) :=
    Function.update θ_true 0 ⟨5, 7, 6, by decide, by norm_num⟩
  have hmis : (θ_true 0).IsValidMisreport (θ_delay 0) := by
    simp [θ_true, θ_delay, AgentType.IsValidMisreport]
  have hupd : Function.update θ_delay 0 (θ_true 0) = θ_true := by simp [θ_delay]
  have hS_true : arrivedBy θ_true 3 = {0, 1} := by
    ext j; fin_cases j <;> simp [arrivedBy, θ_true]
  obtain ⟨htr_true, hτ_true⟩ :=
    transition_min_eq_of_singleton_before (θ := θ_true) (t := 3) (a := 0)
    (by rw [hS_true]; decide) fun m hm j hj => by
      have hm' : m.val < 3 := hm
      have hja : (θ_true j).arrival.val ≤ m.val := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact Finset.mem_singleton_self 0
      all_goals (dsimp [θ_true] at hja; omega)
  have htop_true :
      ∀ hS : (arrivedBy θ_true 3).Nonempty, topVal θ_true hS = 0 := fun hS => by
    apply topVal_eq_of_beats θ_true hS (by rw [hS_true]; simp)
    intro j hj hne
    rw [hS_true] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [θ_true]; norm_num)
  have hQ_true :
      (Finset.univ.filter fun j : Fin 6 =>
        (3 : Fin 10) < (θ_true j).arrival ∧ (6 : ℝ) < (θ_true j).value) = {3} := by
    ext j; fin_cases j <;> simp [θ_true] <;> norm_num
  have hfa_true : firstArr θ_true (Finset.singleton_nonempty (3 : Fin 6)) = 3 :=
    firstArr_eq_of_before θ_true _ (Finset.mem_singleton_self 3) fun j hj hne =>
      absurd (Finset.mem_singleton.mp hj) hne
  have halloc_true_0 : (naiveSecretaryPolicy 2).alloc θ_true 0 = none := by
    simp only [naiveSecretaryPolicy, show (1 : ℕ) ≤ 2 by decide, ↓reduceDIte, htr_true, hτ_true]
    have hval : (θ_true (topVal θ_true
        (hτ_true ▸ arrivedBy_nonempty_of_transition (by decide) htr_true))).value = 6 := by
      rw [htop_true]; simp [θ_true]
    simp only [hval, hQ_true, Finset.singleton_nonempty, ↓reduceDIte, hfa_true]
    decide
  have hpay_true_0 : (naiveSecretaryMechanism 2).payment θ_true 0 = 0 := by
    simp only [naiveSecretaryMechanism, show (1 : ℕ) ≤ 2 by decide, ↓reduceDIte, htr_true, hτ_true]
    have hval : (θ_true (topVal θ_true
        (hτ_true ▸ arrivedBy_nonempty_of_transition (by decide) htr_true))).value = 6 := by
      rw [htop_true]; simp [θ_true]
    simp only [hval, hQ_true, Finset.singleton_nonempty, ↓reduceDIte, hfa_true]
    simp
  -- Delayed profile `θ_delay`: transition occurs at `t = 4` (agents 1 and 2, max value `4`).
  have hS_del : arrivedBy θ_delay 4 = {1, 2} := by
    ext j; fin_cases j <;> simp [arrivedBy, θ_delay, θ_true]
  obtain ⟨htr_del, hτ_del⟩ := transition_min_eq_of_singleton_before (θ := θ_delay) (t := 4) (a := 1)
    (by rw [hS_del]; decide) fun m hm j hj => by
      have hm' : m.val < 4 := hm
      have hja : (θ_delay j).arrival.val ≤ m.val := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp [θ_delay] at hja; omega
      · exact Finset.mem_singleton_self 1
      all_goals (simp [θ_delay, θ_true] at hja; omega)
  have htop_del :
      ∀ hS : (arrivedBy θ_delay 4).Nonempty, topVal θ_delay hS = 2 := fun hS => by
    apply topVal_eq_of_beats θ_delay hS (by rw [hS_del]; simp)
    intro j hj hne
    rw [hS_del] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Or.inl (by simp [θ_delay, θ_true]; norm_num)
    · exact absurd rfl hne
  have hQ_del :
      (Finset.univ.filter fun j : Fin 6 =>
        (4 : Fin 10) < (θ_delay j).arrival ∧ (4 : ℝ) < (θ_delay j).value) = {0, 3} := by
    ext j; fin_cases j <;> simp [θ_delay, θ_true] <;> norm_num
  have hfa_del :
      ∀ hQ : ({0, 3} : Finset (Fin 6)).Nonempty, firstArr θ_delay hQ = 0 := fun hQ => by
    apply firstArr_eq_of_before θ_delay hQ (by simp)
    intro j hj hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [θ_delay, θ_true])
  have halloc_del_0 : (naiveSecretaryPolicy 2).alloc θ_delay 0 = some 5 := by
    simp only [naiveSecretaryPolicy, show (1 : ℕ) ≤ 2 by decide, ↓reduceDIte, htr_del, hτ_del]
    have hval : (θ_delay (topVal θ_delay
        (hτ_del ▸ arrivedBy_nonempty_of_transition (by decide) htr_del))).value = 4 := by
      rw [htop_del]; simp [θ_delay, θ_true]
    simp only [hval, hQ_del, show ({0, 3} : Finset (Fin 6)).Nonempty from ⟨0, by simp⟩, ↓reduceDIte,
      hfa_del]
    simp [θ_delay]
  have hpay_del_0 : (naiveSecretaryMechanism 2).payment θ_delay 0 = 4 := by
    simp only [naiveSecretaryMechanism, show (1 : ℕ) ≤ 2 by decide, ↓reduceDIte, htr_del, hτ_del]
    have hval : (θ_delay (topVal θ_delay
        (hτ_del ▸ arrivedBy_nonempty_of_transition (by decide) htr_del))).value = 4 := by
      rw [htop_del]; simp [θ_delay, θ_true]
    simp only [hval, hQ_del, show ({0, 3} : Finset (Fin 6)).Nonempty from ⟨0, by simp⟩, ↓reduceDIte,
      hfa_del]
    simp
  have hle := hdsic 0 θ_delay (θ_true 0) hmis
  rw [hupd] at hle
  have hpol : (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).policy = naiveSecretaryPolicy 2 :=
    rfl
  have hu_true : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_true = 0 := by
    rw [Mechanism.utility, hpol, halloc_true_0, hpay_true_0, AgentType.realizedValue_none, sub_self]
  have hu_del : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_delay = 2 := by
    have hin : (θ_true 0).InWindow 5 := by simp [θ_true, AgentType.InWindow]
    rw [Mechanism.utility, hpol, halloc_del_0, hpay_del_0,
      AgentType.realizedValue_some_of_inWindow hin]
    simp only [θ_true, Matrix.cons_val_zero]; norm_num
  linarith

end NaiveSecretary

/-! ### Adaptive Limited-Supply Secretary Auction (`Auction 3`, Theorem 16.21) -/

section Auction3

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

/-- Outcome of `Auction 3` with learning cutoff `k` on profile `θ`: returns `some (w, t, pay)`
when agent `w` wins at period `t` for payment `pay`, or `none` when no agent wins. For `k = 0`,
no agent is allocated. -/
private noncomputable def auction3Outcome (k : ℕ) (θ : ι → AgentType (Fin T)) :
    Option (ι × Fin T × ℝ) :=
  open Classical in
  if hk : 1 ≤ k then
    if htr : (transitionSet k θ).Nonempty then
      let τ := (transitionSet k θ).min' htr
      let S := arrivedBy θ τ
      let hS : S.Nonempty := arrivedBy_nonempty_of_transition hk htr
      let wStar := topVal θ hS
      if τ ≤ (θ wStar).departure then
        some (wStar, τ, maxOtherVal θ S wStar)
      else
        let p := (θ wStar).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p ≤ (θ j).value
        if hQ : Q.Nonempty then
          let w := firstArr θ hQ
          some (w, (θ w).arrival, p)
        else none
    else none
  else none

/-- Destructuring lemma for `auction3Outcome k θ = some (w, t, pay)`. -/
private theorem auction3Outcome_eq_some_cases {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    ∃ (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty),
      let τ := (transitionSet k θ).min' htr
      let hS := arrivedBy_nonempty_of_transition hk htr
      let wStar := topVal θ hS
      (w = wStar ∧ t = τ ∧ τ ≤ (θ wStar).departure ∧
          pay = maxOtherVal θ (arrivedBy θ τ) wStar) ∨
      (¬ τ ≤ (θ wStar).departure ∧
        ∃ hQ : (Finset.univ.filter fun j =>
            τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty,
          w = firstArr θ hQ ∧ t = (θ w).arrival ∧ pay = (θ wStar).value) := by
  classical
  unfold auction3Outcome at ho
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk] at ho
    by_cases htr : (transitionSet k θ).Nonempty
    · rw [dite_eq_left htr] at ho
      dsimp only at ho
      refine ⟨hk, htr, ?_⟩
      set τ := (transitionSet k θ).min' htr
      set hS := arrivedBy_nonempty_of_transition hk htr
      set wStar := topVal θ hS
      by_cases hpres : τ ≤ (θ wStar).departure
      · rw [ite_eq_left hpres] at ho
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        exact Or.inl ⟨rfl, rfl, hpres, rfl⟩
      · rw [ite_eq_right hpres] at ho
        by_cases hQ : (Finset.univ.filter fun j =>
            τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty
        · rw [dite_eq_left hQ] at ho
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
          exact Or.inr ⟨hpres, hQ, rfl, rfl, rfl⟩
        · rw [dite_eq_right hQ] at ho; cases ho
    · rw [dite_eq_right htr] at ho; cases ho
  · rw [dite_eq_right hk] at ho; cases ho

/-- Transition-win characterization of `auction3Outcome`. -/
private theorem auction3Outcome_eq_some_transition {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    {τ : Fin T} (hτ : (transitionSet k θ).min' htr = τ)
    {wStar : ι} (hS : (arrivedBy θ τ).Nonempty) (hw : topVal θ hS = wStar)
    (hpres : τ ≤ (θ wStar).departure) :
    auction3Outcome k θ = some (wStar, τ, maxOtherVal θ (arrivedBy θ τ) wStar) := by
  classical
  unfold auction3Outcome
  rw [dite_eq_left hk, dite_eq_left htr]
  subst hτ
  simp only [hw, hpres, ↓reduceIte]

/-- Accepting-phase characterization of `auction3Outcome`. -/
private theorem auction3Outcome_eq_some_accepting {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    {τ : Fin T} (hτ : (transitionSet k θ).min' htr = τ)
    {wStar : ι} (hS : (arrivedBy θ τ).Nonempty) (hw : topVal θ hS = wStar)
    (habs : ¬ τ ≤ (θ wStar).departure)
    (hQ : (Finset.univ.filter fun j => τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty)
    {w : ι} (hfa : firstArr θ hQ = w) :
    auction3Outcome k θ = some (w, (θ w).arrival, (θ wStar).value) := by
  classical
  unfold auction3Outcome
  rw [dite_eq_left hk, dite_eq_left htr]
  subst hτ
  simp only [hw, habs, ↓reduceIte, dite_eq_left hQ, hfa]

/-- The allocation policy of **Auction 3** ([Parkes2007], §16.3.3, p. 426) with learning cutoff `k`:
at transition period `τ` (earliest period with `≥ k` arrived bids), if the top bidder `w*` among
`arrivedBy θ τ` (ties broken by smallest index) is still present (`τ ≤ d_{w*}`), allocate to `w*`
at `τ`; otherwise allocate to the earliest arriving agent strictly after `τ` (ties broken by
smallest index) with value at least `(θ w*).value`, at its arrival period. For `k = 0`, no agent is
allocated. -/
noncomputable def secretaryPolicy (k : ℕ) : Policy ι (Fin T) where
  alloc θ i :=
    match auction3Outcome k θ with
    | some (w, t, _) => if i = w then some t else none
    | none => none
  alloc_in_window θ i t ht := by
    cases ho : auction3Outcome k θ with
    | none => simp [ho] at ht
    | some val =>
      rcases val with ⟨w, s, pay⟩
      simp only [ho] at ht
      split_ifs at ht with hi
      subst hi
      have hst : s = t := Option.some.inj ht
      subst hst
      obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨rfl, rfl, hpres, _⟩ | ⟨_, _, _, rfl, _⟩
      · exact ⟨(Finset.mem_filter.mp (topVal_mem θ
          (arrivedBy_nonempty_of_transition hk htr))).2, hpres⟩
      · exact ⟨le_rfl, (θ _).arrival_le_departure⟩

/-- **Auction 3** ([Parkes2007], §16.3.3, p. 426) with learning cutoff `k`: pairs
`secretaryPolicy k` with payment `q = max_{j ∈ S \ {w*}} vⱼ` on a transition win and payment
`p = v_{w*}` on an accepting-phase win. -/
noncomputable def secretaryMechanism (k : ℕ) : Mechanism ι (Fin T) where
  policy := secretaryPolicy k
  payment θ i :=
    match auction3Outcome k θ with
    | some (w, _, pay) => if i = w then pay else 0
    | none => 0

/-- Standard `⌊N / e⌋` learning cutoff for `Auction 3` ([Parkes2007], §16.3.3, p. 426). -/
@[expose] noncomputable def auction3Cutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / Real.exp 1⌋₊

private theorem secretaryPolicy_alloc_eq_some {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    (secretaryPolicy k).alloc θ w = some t := by
  simp [secretaryPolicy, ho]

private theorem secretaryMechanism_payment_eq {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    (secretaryMechanism k).payment θ w = pay := by
  simp [secretaryMechanism, ho]

/-- At most one agent is allocated under `secretaryPolicy k`. -/
theorem secretaryPolicy_atMostOne (k : ℕ) (θ : ι → AgentType (Fin T))
    {i j : ι} {t₁ t₂ : Fin T}
    (hi : (secretaryPolicy k).alloc θ i = some t₁)
    (hj : (secretaryPolicy k).alloc θ j = some t₂) : i = j := by
  simp only [secretaryPolicy] at hi hj
  cases h : auction3Outcome k θ with
  | none => simp [h] at hi
  | some val =>
    rcases val with ⟨w, t, pay⟩
    simp only [h] at hi hj
    split_ifs at hi with h1
    split_ifs at hj with h2
    exact h1.trans h2.symm

/-- Shared private setup pinning the transition period `τ` and top learning-phase bidder `wStar`
from explicit specification hypotheses. -/
private theorem transition_topVal_of_spec {k : ℕ}
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar : ι}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j)) :
    ∃ (htr : (transitionSet k θ).Nonempty) (hS : (arrivedBy θ τ).Nonempty),
      (transitionSet k θ).min' htr = τ ∧ topVal θ hS = wStar := by
  classical
  have htr_mem : τ ∈ transitionSet k θ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcard : (arrivedBy θ τ).card =
        (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card := by
      unfold arrivedBy; congr 1
    exact hcard.symm ▸ hτ_ge
  have htr : (transitionSet k θ).Nonempty := ⟨τ, htr_mem⟩
  have hτ_eq : (transitionSet k θ).min' htr = τ := by
    refine le_antisymm (Finset.min'_le _ _ htr_mem) ?_
    by_contra hlt
    push Not at hlt
    have hge : k ≤ (arrivedBy θ ((transitionSet k θ).min' htr)).card :=
      (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2
    have hlt' := hτ_min _ hlt
    have hcard_eq : (arrivedBy θ ((transitionSet k θ).min' htr)).card =
        (Finset.univ.filter fun j => (θ j).arrival ≤ (transitionSet k θ).min' htr).card := by
      unfold arrivedBy; congr 1
    omega
  have hS : (arrivedBy θ τ).Nonempty :=
    ⟨wStar, by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hw_arr⟩
  have htop : topVal θ hS = wStar := by
    refine topVal_eq_of_beats θ hS
      (by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hw_arr) ?_
    intro j hj hne
    have hj_arr : (θ j).arrival ≤ τ := by
      simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    rcases hw_top j hj_arr hne with hlt | ⟨heq, hidx⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hidx⟩
  exact ⟨htr, hS, hτ_eq, htop⟩

/-- Transition-phase outcome characterization for `Auction 3` ([Parkes2007], §16.3.3, p. 426):
if `τ` is the earliest period by which at least `k ≥ 1` bids have arrived, `wStar` achieves the
highest value among `{j | (θ j).arrival ≤ τ}` (ties broken by smallest index) and is still present
at `τ`, and `q ≥ 0` is the maximum value among the remaining arrived bidders (or `0` if `wStar` is
the only arrived bidder), then `Auction 3` allocates to `wStar` at `τ` for payment `q` and gives
every other agent `none` and `0`. -/
theorem secretaryMechanism_transition_outcome {k : ℕ} (hk : 1 ≤ k)
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar : ι} {q : ℝ}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (hpres : τ ≤ (θ wStar).departure)
    (hq_nonneg : 0 ≤ q)
    (hq_ub : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar → (θ j).value ≤ q)
    (hq_lb : (∃ j, (θ j).arrival ≤ τ ∧ j ≠ wStar ∧ (θ j).value = q) ∨ q = 0) :
    (secretaryPolicy k).alloc θ wStar = some τ ∧
    (secretaryMechanism k).payment θ wStar = q ∧
    (∀ i, i ≠ wStar → (secretaryPolicy k).alloc θ i = none ∧
      (secretaryMechanism k).payment θ i = 0) := by
  classical
  obtain ⟨htr, hS, hτ_eq, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hq_eq : maxOtherVal θ (arrivedBy θ τ) wStar = q := by
    apply le_antisymm
    · rw [maxOtherVal_le_iff hq_nonneg]
      intro j hj hne
      have hj_arr : (θ j).arrival ≤ τ := by
        simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      exact hq_ub j hj_arr hne
    · rcases hq_lb with ⟨j, hj, hne, rfl⟩ | rfl
      · exact value_le_maxOtherVal
          (by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj) hne
      · exact maxOtherVal_nonneg _ _ _
  have hout := auction3Outcome_eq_some_transition hk htr hτ_eq hS htop hpres
  rw [hq_eq] at hout
  refine ⟨secretaryPolicy_alloc_eq_some hout, secretaryMechanism_payment_eq hout, fun i hi => ?_⟩
  simp [secretaryPolicy, secretaryMechanism, hout, hi]

/-- Accepting-phase outcome characterization for `Auction 3` ([Parkes2007], §16.3.3, p. 426):
if `τ` is the transition period, the top arrived bidder `wStar` has already departed before `τ`,
and `w` is the earliest-arriving agent strictly after `τ` (ties broken by smallest index) with
value at least `(θ wStar).value`, then `Auction 3` allocates to `w` at `(θ w).arrival` for payment
`(θ wStar).value` and gives every other agent `none` and `0`. -/
theorem secretaryMechanism_accepting_outcome {k : ℕ} (hk : 1 ≤ k)
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar w : ι}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (habs : ¬ τ ≤ (θ wStar).departure)
    (hw_after : τ < (θ w).arrival)
    (hw_val : (θ wStar).value ≤ (θ w).value)
    (hw_first : ∀ j, τ < (θ j).arrival → (θ wStar).value ≤ (θ j).value → j ≠ w →
      (θ w).arrival < (θ j).arrival ∨ ((θ w).arrival = (θ j).arrival ∧ w < j)) :
    (secretaryPolicy k).alloc θ w = some (θ w).arrival ∧
    (secretaryMechanism k).payment θ w = (θ wStar).value ∧
    (∀ i, i ≠ w → (secretaryPolicy k).alloc θ i = none ∧
      (secretaryMechanism k).payment θ i = 0) := by
  classical
  obtain ⟨htr, hS, hτ_eq, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hwQ : w ∈ Finset.univ.filter fun j =>
      τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_after, hw_val⟩
  have hQ : (Finset.univ.filter fun j =>
      τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty := ⟨w, hwQ⟩
  have hfa : firstArr θ hQ = w := by
    refine firstArr_eq_of_before θ hQ hwQ ?_
    intro j hj hne
    obtain ⟨hj_after, hj_val⟩ := (Finset.mem_filter.mp hj).2
    exact hw_first j hj_after hj_val hne
  have hout := auction3Outcome_eq_some_accepting hk htr hτ_eq hS htop habs hQ hfa
  refine ⟨secretaryPolicy_alloc_eq_some hout, secretaryMechanism_payment_eq hout, fun i hi => ?_⟩
  simp [secretaryPolicy, secretaryMechanism, hout, hi]

/-- Helper: if `θ` and `θ'` agree on all bids arrived by `t`, and transition `τ ≤ t` occurs for `θ`,
then `θ'` has the exact same transition period `τ`, learning set, and top bidder `wStar`. -/
private theorem transition_invariance_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (hτt : (transitionSet k θ).min' htr ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    let τ := (transitionSet k θ).min' htr
    let hS := arrivedBy_nonempty_of_transition hk htr
    let wStar := topVal θ hS
    ∃ (htr' : (transitionSet k θ').Nonempty) (hS' : (arrivedBy θ' τ).Nonempty),
      (transitionSet k θ').min' htr' = τ ∧
      arrivedBy θ' τ = arrivedBy θ τ ∧
      topVal θ' hS' = wStar ∧
      θ wStar = θ' wStar := by
  classical
  intro τ hS wStar
  have hSeq : arrivedBy θ' τ = arrivedBy θ τ := (arrivedBy_eq_of_agree hτt hagree).symm
  have htr' : (transitionSet k θ').Nonempty :=
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hSeq.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2⟩⟩
  have hτ' : (transitionSet k θ').min' htr' = τ := by
    apply le_antisymm
    · exact Finset.min'_le _ τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSeq.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2⟩)
    · by_contra hlt
      push Not at hlt
      set s := (transitionSet k θ').min' htr'
      have hs := (Finset.mem_filter.mp (Finset.min'_mem _ htr')).2
      rw [← arrivedBy_eq_of_agree (hlt.le.trans hτt) hagree] at hs
      exact not_le_of_gt hlt (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  have hS' : (arrivedBy θ' τ).Nonempty := hSeq.symm ▸ hS
  have hwEq : θ wStar = θ' wStar :=
    hagree wStar (.inl ((Finset.mem_filter.mp (topVal_mem θ hS)).2.trans hτt))
  have htop' : topVal θ' hS' = wStar := by
    apply topVal_eq_of_beats θ' hS' (hSeq.symm ▸ topVal_mem θ hS)
    intro j hj hne
    have hjS : j ∈ arrivedBy θ τ := hSeq ▸ hj
    have hjeq := hagree j (.inl ((Finset.mem_filter.mp hjS).2.trans hτt))
    have hb := topVal_beats θ hS hjS hne
    simpa only [ValBeats, hjeq, hwEq, wStar] using hb
  exact ⟨htr', hS', hτ', hSeq, htop', hwEq⟩

/-- Helper for causality: if `secretaryPolicy k` allocates to `i` at period `t` under `θ`, then
any profile `θ'` agreeing with `θ` on arrivals `≤ t` also allocates to `i` at period `t`. -/
private theorem secretaryPolicy_alloc_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) {i : ι}
    (h : (secretaryPolicy k).alloc θ i = some t) :
    (secretaryPolicy k).alloc θ' i = some t := by
  classical
  have hout : ∃ pay, auction3Outcome k θ = some (i, t, pay) := by
    simp only [secretaryPolicy] at h
    cases ho : auction3Outcome k θ with
    | none => simp [ho] at h
    | some val =>
      rcases val with ⟨w, s, pay⟩
      simp only [ho] at h
      split_ifs at h with hi
      subst hi
      have hst : s = t := Option.some.inj h
      subst hst
      exact ⟨pay, rfl⟩
  obtain ⟨pay, hout⟩ := hout
  obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases hout
  set τ := (transitionSet k θ).min' htr
  set hS := arrivedBy_nonempty_of_transition hk htr
  set wStar := topVal θ hS
  rcases hcase with ⟨rfl, rfl, hpres, _⟩ | ⟨habs, hQ, rfl, ht_eq, _⟩
  · obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ := transition_invariance_of_agree hk htr le_rfl hagree
    exact secretaryPolicy_alloc_eq_some
      (auction3Outcome_eq_some_transition hk htr' hτ' hS' htop' (hwEq ▸ hpres))
  · have hiQ : firstArr θ hQ ∈ Finset.univ.filter fun j =>
        τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value := firstArr_mem θ hQ
    have hτlt : τ < t := ht_eq ▸ (Finset.mem_filter.mp hiQ).2.1
    obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ :=
      transition_invariance_of_agree hk htr hτlt.le hagree
    have hieq : θ (firstArr θ hQ) = θ' (firstArr θ hQ) := hagree _ (.inl ht_eq.symm.le)
    have hiQ' : firstArr θ hQ ∈ Finset.univ.filter fun j =>
        τ < (θ' j).arrival ∧ (θ' wStar).value ≤ (θ' j).value :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hieq ▸ (Finset.mem_filter.mp hiQ).2.1,
        hwEq ▸ hieq ▸ (Finset.mem_filter.mp hiQ).2.2⟩
    have hQ' : (Finset.univ.filter fun j =>
        τ < (θ' j).arrival ∧ (θ' wStar).value ≤ (θ' j).value).Nonempty := ⟨_, hiQ'⟩
    have hfa' : firstArr θ' hQ' = firstArr θ hQ := by
      apply firstArr_eq_of_before θ' hQ' hiQ'
      intro j hj hne
      rcases lt_or_ge t (θ' j).arrival with hgt | hle
      · exact Or.inl (hieq ▸ ht_eq ▸ hgt)
      · have hjeq := hagree j (.inr hle)
        have hjQ : j ∈ Finset.univ.filter fun x =>
            τ < (θ x).arrival ∧ (θ wStar).value ≤ (θ x).value :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hjeq ▸ (Finset.mem_filter.mp hj).2.1,
            hwEq ▸ hjeq ▸ (Finset.mem_filter.mp hj).2.2⟩
        simpa only [ArrBefore, hieq, hjeq] using firstArr_before θ hQ hjQ hne
    have hout' := auction3Outcome_eq_some_accepting hk htr' hτ' hS' htop' (hwEq ▸ habs) hQ' hfa'
    have hres := secretaryPolicy_alloc_eq_some hout'
    rwa [← hieq, ← ht_eq] at hres

/-- `Auction 3` is online-causal: allocations at period `t` depend only on bids arrived by `t`. -/
theorem secretaryPolicy_isCausal (k : ℕ) : (secretaryPolicy (ι := ι) (T := T) k).IsCausal :=
  fun _ _ _ hagree _ =>
    ⟨secretaryPolicy_alloc_of_agree hagree,
      secretaryPolicy_alloc_of_agree fun j hj => (hagree j hj.symm).symm⟩

/-- `Auction 3` has no positive transfers (`0 ≤ payment`). -/
theorem secretaryMechanism_isNPT (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsNPT := by
  intro i θ
  simp only [secretaryMechanism]
  cases ho : auction3Outcome k θ with
  | none => exact le_rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    dsimp only
    split_ifs with hi
    · obtain ⟨_, _, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact maxOtherVal_nonneg _ _ _
      · exact (θ _).value_nonneg
    · exact le_rfl

/-- `Auction 3` charges unallocated agents `0`. -/
theorem secretaryMechanism_isLoserZero (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsLoserZero := by
  intro i θ hnone
  simp only [secretaryMechanism, secretaryPolicy] at hnone ⊢
  cases ho : auction3Outcome k θ with
  | none => rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    simp only [ho] at hnone ⊢
    by_cases hi : i = w <;> simp [hi] at hnone ⊢

/-- `Auction 3` is ex-post individually rational. -/
theorem secretaryMechanism_isIR (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsIR := by
  intro i θ
  simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy]
  cases ho : auction3Outcome k θ with
  | none => simp
  | some val =>
    rcases val with ⟨w, t, pay⟩
    dsimp only
    split_ifs with hi
    · subst hi
      obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨rfl, rfl, hpres, rfl⟩ | ⟨_, hQ, rfl, rfl, rfl⟩
      · rw [AgentType.realizedValue_some_of_inWindow
          ⟨(Finset.mem_filter.mp (topVal_mem θ (arrivedBy_nonempty_of_transition hk htr))).2,
            hpres⟩]
        linarith [maxOtherVal_le_topVal θ (arrivedBy_nonempty_of_transition hk htr)]
      · rw [AgentType.realizedValue_some_of_inWindow ⟨le_rfl, (θ _).arrival_le_departure⟩]
        linarith [(Finset.mem_filter.mp (firstArr_mem θ hQ)).2.2]
    · simp

/-- Updating agent `i`'s arrival to an earlier (or equal) time moves the transition period weakly
earlier. -/
private theorem transition_le_of_arrival_le {k : ℕ} {θ : ι → AgentType (Fin T)} {i : ι}
    {θ_new : AgentType (Fin T)} (ha : θ_new.arrival ≤ (θ i).arrival)
    (htr : (transitionSet k θ).Nonempty) :
    ∃ htr' : (transitionSet k (Function.update θ i θ_new)).Nonempty,
      (transitionSet k (Function.update θ i θ_new)).min' htr' ≤ (transitionSet k θ).min' htr := by
  classical
  set τ := (transitionSet k θ).min' htr
  have hsub : arrivedBy θ τ ⊆ arrivedBy (Function.update θ i θ_new) τ := by
    intro j hj
    have hja := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simpa only [Function.update_self] using ha.trans hja
    · simpa only [Function.update_of_ne hne] using hja
  have hmem : τ ∈ transitionSet k (Function.update θ i θ_new) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp (Finset.min'_mem _ htr)).2).trans (Finset.card_le_card hsub)⟩
  exact ⟨⟨τ, hmem⟩, Finset.min'_le _ τ hmem⟩

/-- When `θ_new.arrival ≤ τ_old`, the new transition period cannot occur strictly before
`θ_new.arrival`. -/
private theorem arrival_le_transition_of_le {k : ℕ} {θ : ι → AgentType (Fin T)} {i : ι}
    {θ_new : AgentType (Fin T)}
    (htr : (transitionSet k θ).Nonempty)
    (hnew_le : θ_new.arrival ≤ (transitionSet k θ).min' htr)
    (htr' : (transitionSet k (Function.update θ i θ_new)).Nonempty) :
    θ_new.arrival ≤ (transitionSet k (Function.update θ i θ_new)).min' htr' := by
  classical
  by_contra hlt
  push Not at hlt
  set τ' := (transitionSet k (Function.update θ i θ_new)).min' htr'
  have hsub : arrivedBy (Function.update θ i θ_new) τ' ⊆ arrivedBy θ τ' := by
    intro j hj
    have hja := (Finset.mem_filter.mp hj).2
    rcases eq_or_ne j i with rfl | hne
    · simp only [Function.update_self] at hja
      exact absurd hja (not_le_of_gt hlt)
    · simp only [Function.update_of_ne hne] at hja
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩
  have hmem : τ' ∈ transitionSet k θ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp (Finset.min'_mem _ htr')).2).trans (Finset.card_le_card hsub)⟩
  have hle : (transitionSet k θ).min' htr ≤ τ' := Finset.min'_le _ τ' hmem
  exact not_le_of_gt (hle.trans_lt hlt) hnew_le

/-- **Theorem 16.21** of [Parkes2007] (p. 426): for every cutoff `k`, `Auction 3` is strongly
truthful under *no early-arrival* and *arbitrary departure* misreports (`IsDSICNoEarlyArrival`). -/
theorem secretaryMechanism_isDSICNoEarlyArrival (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsDSICNoEarlyArrival := by
  classical
  intro i θ θ_true ha
  set θ_t := Function.update θ i θ_true
  have hir_true : 0 ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    simpa only [θ_t, Function.update_self] using secretaryMechanism_isIR (ι := ι) (T := T) k i θ_t
  -- Shared transition-win step when `θ_true` arrives by `τ_rep` and stays through `τ_rep`.
  have hwin_at_trans :
      ∀ (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty) (pay_rep : ℝ),
        θ_true.arrival ≤ (transitionSet k θ).min' htr →
        (transitionSet k θ).min' htr ≤ θ_true.departure →
        (∀ j ∈ arrivedBy θ ((transitionSet k θ).min' htr), j ≠ i → (θ j).value ≤ pay_rep) →
        0 ≤ pay_rep →
        θ_true.value - pay_rep ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    intro hk htr pay_rep ha_le_τ hτ_le_d hbound hpay_nonneg
    obtain ⟨htr', hτ'_le⟩ := transition_le_of_arrival_le (k := k) (θ := θ) (i := i) ha htr
    set τ' := (transitionSet k θ_t).min' htr'
    have ha_le_τ' : θ_true.arrival ≤ τ' := arrival_le_transition_of_le htr ha_le_τ htr'
    have hS' : (arrivedBy θ_t τ').Nonempty := arrivedBy_nonempty_of_transition hk htr'
    have hq_le : maxOtherVal θ_t (arrivedBy θ_t τ') i ≤ pay_rep := by
      rw [maxOtherVal_le_iff hpay_nonneg]
      intro j hj hne
      have hja : (θ j).arrival ≤ (transitionSet k θ).min' htr := by
        have := (Finset.mem_filter.mp hj).2
        simp only [θ_t, Function.update_of_ne hne] at this
        exact this.trans hτ'_le
      simpa only [θ_t, Function.update_of_ne hne] using
        hbound j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩) hne
    rcases le_or_gt θ_true.value (maxOtherVal θ_t (arrivedBy θ_t τ') i) with hv_le | hv_gt
    · linarith
    · have hiS' : i ∈ arrivedBy θ_t τ' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [θ_t, Function.update_self]⟩
      have htop' : topVal θ_t hS' = i := by
        apply topVal_eq_of_beats θ_t hS' hiS'
        intro j hj hne
        exact Or.inl (by
          simpa only [θ_t, Function.update_self] using
            (value_le_maxOtherVal hj hne).trans_lt hv_gt)
      have hpres' : τ' ≤ (θ_t i).departure := by
        simpa only [θ_t, Function.update_self] using hτ'_le.trans hτ_le_d
      have hout' := auction3Outcome_eq_some_transition hk htr' rfl hS' htop' hpres'
      have hu' : (secretaryMechanism k).utility i θ_true θ_t =
          θ_true.value - maxOtherVal θ_t (arrivedBy θ_t τ') i := by
        rw [Mechanism.utility, show (secretaryMechanism k).policy = secretaryPolicy k from rfl,
          secretaryPolicy_alloc_eq_some hout', secretaryMechanism_payment_eq hout',
          AgentType.realizedValue_some_of_inWindow ⟨ha_le_τ', hτ'_le.trans hτ_le_d⟩]
      linarith
  cases ho : auction3Outcome k θ with
  | none =>
    conv_lhs => simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho,
      AgentType.realizedValue_none, sub_self]
    exact hir_true
  | some val =>
    rcases val with ⟨w, t_rep, pay_rep⟩
    by_cases hiw : i = w
    · subst hiw
      by_cases hin : θ_true.InWindow t_rep
      · conv_lhs =>
          simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, ↓reduceIte,
            AgentType.realizedValue_some_of_inWindow hin]
        obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
        set τ := (transitionSet k θ).min' htr
        set hS := arrivedBy_nonempty_of_transition hk htr
        set wStar := topVal θ hS
        rcases hcase with ⟨rfl, rfl, _, rfl⟩ | ⟨habs, hQ, rfl, ht_eq, rfl⟩
        · -- Case 1: transition win at `τ`
          have hi_arr : (θ wStar).arrival ≤ τ := (Finset.mem_filter.mp (topVal_mem θ hS)).2
          exact hwin_at_trans hk htr _ (ha.trans hi_arr) hin.2
            (fun j hj hne => value_le_maxOtherVal hj hne) (maxOtherVal_nonneg _ _ _)
        · -- Case 2: accepting-phase win at `t_rep = (θ w).arrival > τ`
          have hiQ : firstArr θ hQ ∈ Finset.univ.filter fun j =>
              τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value := firstArr_mem θ hQ
          have hτ_lt_a : τ < (θ (firstArr θ hQ)).arrival := (Finset.mem_filter.mp hiQ).2.1
          rcases le_or_gt θ_true.arrival τ with ha_le_τ | hτ_lt_true
          · exact hwin_at_trans hk htr _ ha_le_τ (hτ_lt_a.le.trans (ht_eq ▸ hin.2))
              (fun j hj _ => value_le_topVal θ hS hj) (θ wStar).value_nonneg
          · have hagree : ∀ j, (θ j).arrival ≤ τ ∨ (θ_t j).arrival ≤ τ → θ j = θ_t j := by
              intro j hj
              rcases eq_or_ne j (firstArr θ hQ) with rfl | hne
              · rcases hj with h | h
                · exact absurd h (not_le_of_gt hτ_lt_a)
                · simp only [θ_t, Function.update_self] at h
                  exact absurd h (not_le_of_gt hτ_lt_true)
              · simp [θ_t, Function.update_of_ne hne]
            obtain ⟨htr', hS', hτ', _, htop', hwEq_raw⟩ :=
              transition_invariance_of_agree hk htr le_rfl hagree
            have hwEq : θ wStar = θ_t wStar := hwEq_raw
            rcases lt_or_ge θ_true.value (θ wStar).value with hv_lt | hv_ge
            · linarith
            · have hiQ' : firstArr θ hQ ∈ Finset.univ.filter fun j =>
                  τ < (θ_t j).arrival ∧ (θ_t wStar).value ≤ (θ_t j).value :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa only [θ_t, Function.update_self] using hτ_lt_true,
                  by simpa only [← hwEq, θ_t, Function.update_self] using hv_ge⟩
              have hQ' : (Finset.univ.filter fun j =>
                  τ < (θ_t j).arrival ∧ (θ_t wStar).value ≤ (θ_t j).value).Nonempty := ⟨_, hiQ'⟩
              have hfa' : firstArr θ_t hQ' = firstArr θ hQ := by
                apply firstArr_eq_of_before θ_t hQ' hiQ'
                intro j hj hne
                have hjQ : j ∈ Finset.univ.filter fun x =>
                    τ < (θ x).arrival ∧ (θ wStar).value ≤ (θ x).value := by
                  have := (Finset.mem_filter.mp hj).2
                  simp only [← hwEq, θ_t, Function.update_of_ne hne] at this
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
                have hb := firstArr_before θ hQ hjQ hne
                simp only [ArrBefore, θ_t, Function.update_self, Function.update_of_ne hne]
                rcases hb with hlt | ⟨heq, hji⟩
                · exact Or.inl (lt_of_le_of_lt ha hlt)
                · rcases lt_or_eq_of_le ha with hlt | heqa
                  · exact Or.inl (heq ▸ hlt)
                  · exact Or.inr ⟨heqa.trans heq, hji⟩
              have hout' := auction3Outcome_eq_some_accepting hk htr' hτ' hS' htop'
                (hwEq ▸ habs) hQ' hfa'
              have hu' : (secretaryMechanism k).utility (firstArr θ hQ) θ_true θ_t =
                  θ_true.value - (θ wStar).value := by
                rw [Mechanism.utility,
                  show (secretaryMechanism k).policy = secretaryPolicy k from rfl,
                  secretaryPolicy_alloc_eq_some hout', secretaryMechanism_payment_eq hout']
                simp only [← hwEq_raw, θ_t, Function.update_self,
                  AgentType.realizedValue_some_of_inWindow ⟨le_rfl, θ_true.arrival_le_departure⟩]
                rfl
              linarith
      · have hpay_nonneg : 0 ≤ pay_rep := by
          have := secretaryMechanism_isNPT k i θ
          simpa only [secretaryMechanism, ho, ↓reduceIte] using this
        conv_lhs =>
          simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, ↓reduceIte,
            AgentType.realizedValue_some_of_not_inWindow hin, zero_sub]
        linarith
    · conv_lhs => simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, hiw,
        ↓reduceIte, AgentType.realizedValue_none, sub_self]
      exact hir_true

/-- `Auction 3` is online-monotone (`Policy.IsMonotone`). -/
theorem secretaryPolicy_isMonotone (k : ℕ) : (secretaryPolicy (ι := ι) (T := T) k).IsMonotone :=
  ((secretaryMechanism_isDSICNoEarlyArrival (ι := ι) (T := T) k).isDSIC).isMonotone
    (secretaryMechanism_isIR k) (secretaryMechanism_isLoserZero k)

/-- The payment rule of `Auction 3` coincides identically with online critical-value payments
(`Policy.criticalPayment`) on every profile. -/
theorem secretaryMechanism_payment_eq_criticalPayment (k : ℕ) (θ : ι → AgentType (Fin T)) (i : ι) :
    (secretaryMechanism k).payment θ i = (secretaryPolicy k).criticalPayment θ i :=
  ((secretaryMechanism_isDSICNoEarlyArrival (ι := ι) (T := T) k).isDSIC).payment_eq_criticalPayment
    (secretaryMechanism_isIR k) (secretaryMechanism_isNPT k)
    (secretaryMechanism_isLoserZero k) θ i

end Auction3

/-! ### Random-Ordering Competitive Analysis (Theorem 16.23 & Binomial Bounds) -/

section RandomOrdering

/-- Random-ordering agent profile ([Parkes2007], §16.3.3, p. 425): matches `N` arrival–departure
windows `(a i, d i)` with `N` values `v` via permutation `σ : Equiv.Perm (Fin N)`. -/
@[expose] def randomOrderProfile {N T : ℕ} (a d : Fin N → Fin T) (had : ∀ i, a i ≤ d i)
    (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N)) :
    Fin N → AgentType (Fin T) :=
  fun i => ⟨a i, d i, v (σ i), had i, hv (σ i)⟩

/-- Expected welfare of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedWelfare {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      welfare (randomOrderProfile a d had v hv σ)
        ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ))) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected revenue of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedRevenue {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ)) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected welfare of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF): draws
learning cutoff `K ~ Binomial(N, 1/2)` independently of bids and runs `secretaryMechanism K`. -/
@[expose] noncomputable def binomialExpectedWelfare {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedWelfare k a d had v hv

/-- Expected revenue of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF). -/
@[expose] noncomputable def binomialExpectedRevenue {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedRevenue k a d had v hv

/-- Learning-phase prefix `{j : Fin N | j.val < k}` and its cardinality/partition laws. -/
private abbrev prefixFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => j.val < k

private theorem card_prefixFinset {N k : ℕ} (hkN : k ≤ N) :
    (prefixFinset N k).card = k :=
  Fin.card_filter_val_lt.trans (min_eq_right hkN)

private theorem card_present_add_departed {N T k : ℕ} (hkN : k ≤ N)
    (d : Fin N → Fin T) (τ : Fin T) :
    ((prefixFinset N k).filter fun j => τ ≤ d j).card +
      ((prefixFinset N k).filter fun j => ¬ τ ≤ d j).card = k := by
  classical
  rw [Finset.card_filter_add_card_filter_not, card_prefixFinset hkN]

/-- For strictly increasing arrival times `a` and `1 ≤ k ≤ N`, the transition period is `a (k - 1)`
and the learning set `arrivedBy` is `{j | j.val < k}`. -/
private theorem transition_of_strictMono {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N)) :
    let θ := randomOrderProfile a d had v hv σ
    let kIdx : Fin N := ⟨k - 1, by omega⟩
    ∃ htr : (transitionSet k θ).Nonempty,
      (transitionSet k θ).min' htr = a kIdx ∧
      arrivedBy θ (a kIdx) = prefixFinset N k := by
  classical
  intro θ kIdx
  have hS_eq : arrivedBy θ (a kIdx) = prefixFinset N k := by
    ext j
    simp only [arrivedBy, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, θ,
      randomOrderProfile, ha.le_iff_le, Fin.le_def, kIdx]
    omega
  have hS_card : (arrivedBy θ (a kIdx)).card = k := hS_eq ▸ card_prefixFinset hkN
  have hmem : a kIdx ∈ transitionSet k θ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card.ge⟩
  refine ⟨⟨a kIdx, hmem⟩, le_antisymm (Finset.min'_le _ _ hmem) ?_, hS_eq⟩
  by_contra hlt
  push Not at hlt
  set τ := (transitionSet k θ).min' ⟨a kIdx, hmem⟩
  have hsub : arrivedBy θ τ ⊆ prefixFinset N (k - 1) := by
    intro j hj
    have hja : a j ≤ τ := (Finset.mem_filter.mp hj).2
    have hjl : j < kIdx := ha.lt_iff_lt.mp (hja.trans_lt hlt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩
  have hcard_lt : (arrivedBy θ τ).card ≤ k - 1 :=
    (Finset.card_le_card hsub).trans (card_prefixFinset (by omega)).le
  have hge : k ≤ (arrivedBy θ τ).card := (Finset.mem_filter.mp (Finset.min'_mem _ ⟨a kIdx, hmem⟩)).2
  omega

/-- Number of permutations mapping a fixed domain element into a subset `P` of `Fin N` is
`P.card * (N - 1)!`, via `Equiv.Perm.card_filter_forall_eq_of_injOn`. -/
private theorem card_perm_symm_mem {N : ℕ} (x : Fin N) (P : Finset (Fin N)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x ∈ P).card =
      P.card * Nat.factorial (N - 1) := by
  classical
  have hpart :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x ∈ P).card =
        ∑ p ∈ P, (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ p = x).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨σ.symm x, h, σ.apply_symm_apply x⟩,
        fun ⟨p, hp, hpx⟩ => (σ.symm_apply_eq.mpr hpx.symm) ▸ hp⟩
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne (σ.injective ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
  rw [hpart]
  have hconst : ∀ p : Fin N,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ p = x).card = Nat.factorial (N - 1) := by
    intro p
    have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ p = x) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          ∀ u ∈ ({p} : Finset (Fin N)), σ u = x := by
      ext σ; simp
    rw [hset]
    simpa [Fintype.card_fin] using
      Equiv.Perm.card_filter_forall_eq_of_injOn ({p} : Finset (Fin N)) (fun _ => x)
        (by simp [Set.InjOn])
  simp_rw [hconst, Finset.sum_const, smul_eq_mul]

/-- Number of permutations mapping distinct `x₁ ≠ x₂` into disjoint sets `A` and `B` is
`A.card * B.card * (N - 2)!`, via `Equiv.Perm.card_filter_forall_eq_of_injOn`. -/
private theorem card_perm_symm_pair {N : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂)
    (A B : Finset (Fin N)) (hdisj : Disjoint A B) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
      A.card * B.card * Nat.factorial (N - 2) := by
  classical
  have hsingle : ∀ a b : Fin N, a ≠ b →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ a = x₁ ∧ σ b = x₂).card =
        Nat.factorial (N - 2) := by
    intro a b hab
    let U : Finset (Fin N) := {a, b}
    let f : Fin N → Fin N := fun u => if u = a then x₁ else x₂
    have hf : Set.InjOn f U := by
      intro u hu v hv huv
      simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · simp only [f, ↓reduceIte, hab.symm] at huv; exact absurd huv hx
      · simp only [f, ↓reduceIte, hab.symm] at huv; exact absurd huv.symm hx
      · rfl
    have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ a = x₁ ∧ σ b = x₂) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u ∈ U, σ u = f u := by
      ext σ; simp [U, f, hab.symm]
    rw [hset]
    have hres := Equiv.Perm.card_filter_forall_eq_of_injOn U f hf
    rw [Fintype.card_fin, Finset.card_pair hab] at hres
    convert hres
  have hpart :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
        ∑ p ∈ A ×ˢ B,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ p.1 = x₁ ∧ σ p.2 = x₂).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(σ.symm x₁, σ.symm x₂), ⟨h1, h2⟩,
          σ.apply_symm_apply x₁, σ.apply_symm_apply x₂⟩,
        fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2⟩ =>
          ⟨(σ.symm_apply_eq.mpr h1.symm) ▸ ha, (σ.symm_apply_eq.mpr h2.symm) ▸ hb⟩⟩
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (σ.injective (h1a.trans h2a.symm)) (σ.injective (h1b.trans h2b.symm)))
  rw [hpart]
  have hcongr : ∀ p ∈ A ×ˢ B,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ p.1 = x₁ ∧ σ p.2 = x₂).card =
        Nat.factorial (N - 2) := fun p hp =>
    hsingle p.1 p.2 fun heq =>
      Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1
        (heq ▸ (Finset.mem_product.mp hp).2)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_product, smul_eq_mul]

/-- Cyclic rotation of the first `k` indices of `Fin N` by `r : Fin k`, fixing indices `≥ k`. -/
private def rotPrefix {k N : ℕ} (hkN : k ≤ N) (r : Fin k) : Equiv.Perm (Fin N) where
  toFun j :=
    if h : j.val < k then ⟨(j.val + r.val) % k, (Nat.mod_lt _ (by omega)).trans_le hkN⟩
    else j
  invFun j :=
    if h : j.val < k then
      ⟨(j.val + (k - r.val)) % k, (Nat.mod_lt _ (by omega)).trans_le hkN⟩
    else j
  left_inv j := by
    by_cases h : j.val < k
    · have hmod : (j.val + r.val) % k < k := Nat.mod_lt _ (by omega)
      simp only [h, hmod, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, show j.val + r.val + (k - r.val) = j.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp [h]
  right_inv j := by
    by_cases h : j.val < k
    · have hmod : (j.val + (k - r.val)) % k < k := Nat.mod_lt _ (by omega)
      simp only [h, hmod, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, show j.val + (k - r.val) + r.val = j.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp [h]

private theorem rotPrefix_lt_iff {k N : ℕ} (hkN : k ≤ N) (r : Fin k) (j : Fin N) :
    (rotPrefix hkN r j).val < k ↔ j.val < k := by
  simp only [rotPrefix, Equiv.coe_fn_mk]
  split_ifs with h
  · exact iff_of_true (Nat.mod_lt _ (by omega)) h
  · exact iff_of_false h h

private theorem rotPrefix_of_ge {k N : ℕ} (hkN : k ≤ N) (r : Fin k) {j : Fin N} (hj : k ≤ j.val) :
    rotPrefix hkN r j = j := by
  simp [rotPrefix, not_lt.mpr hj]

private theorem rotPrefix_val_of_lt {k N : ℕ} (hkN : k ≤ N) (r : Fin k) {j : Fin N}
    (hj : j.val < k) : (rotPrefix hkN r j).val = (j.val + r.val) % k := by
  simp [rotPrefix, hj]

/-- Characterization of `Secretary.Wins (cutoffRule (k + 1)) σ`: the global maximum lands at index
`i* ≥ k` and every earlier post-cutoff index `k ≤ j < i*` is strictly dominated by some prefix
index `l < k`. -/
private theorem wins_cutoffRule_succ_iff {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) σ ↔
      ∃ i : Fin N, k ≤ i.val ∧ (∀ j : Fin N, σ j ≤ σ i) ∧
        ∀ j : Fin N, k ≤ j.val → j < i → ∃ l : Fin N, l.val < k ∧ σ j < σ l := by
  have hstop : ∀ (xs : List ℕ) (past : List ℕ) (m : ℕ),
      stopIndex (cutoffRule (k + 1)) past xs = some m ↔
        ∃ hm : m < xs.length,
          k ≤ past.length + m ∧ xs[m] = 0 ∧
          ∀ j : ℕ, (hj : j < m) → ¬ (k ≤ past.length + j ∧ xs[j]'(hj.trans hm) = 0) := by
    intro xs
    induction xs with
    | nil =>
      intro past m
      simp [stopIndex]
    | cons x rest ih =>
      intro past m
      simp only [stopIndex, cutoffRule, List.length_cons, List.head?_cons, Option.some.injEq]
      by_cases hnow : k + 1 ≤ past.length + 1 ∧ x = 0
      · simp only [hnow, and_self, decide_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.zero_lt_succ _, by omega, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · rintro ⟨_, _, _, hprev⟩
          by_contra hm0
          exact hprev 0 (Nat.pos_of_ne_zero (Ne.symm hm0)) ⟨by omega, rfl⟩
      · simp only [hnow, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases m with
        | zero =>
          simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
          rintro ⟨_, hk0, hx0, _⟩
          exact hnow ⟨by omega, hx0⟩
        | succ m' =>
          simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right, ih, List.length_cons,
            List.getElem_cons_succ, Nat.succ_lt_succ_iff]
          constructor
          · rintro ⟨hm', hkm', hxm', hprev⟩
            refine ⟨hm', by omega, hxm', fun j hj => ?_⟩
            cases j with
            | zero => exact fun h => hnow ⟨by omega, h.2⟩
            | succ j' =>
              have h1 := hprev j' (Nat.lt_of_succ_lt_succ hj)
              simpa only [show past.length + (j' + 1) = past.length + 1 + j' by omega,
                List.getElem_cons_succ] using h1
          · rintro ⟨hm', hkm', hxm', hprev⟩
            refine ⟨hm', by omega, hxm', fun j hj => ?_⟩
            have h1 := hprev (j + 1) (Nat.succ_lt_succ hj)
            simpa only [show past.length + 1 + j = past.length + (j + 1) by omega,
              List.getElem_cons_succ] using h1
  simp only [Wins, hstop, List.length_nil, zero_add, relRanks, List.length_ofFn,
    List.getElem_ofFn]
  constructor
  · rintro ⟨i, ⟨_, hki, hri0, hprev⟩, hmax⟩
    refine ⟨i, hki, hmax, fun j hkj hji => ?_⟩
    have hrj : relRank σ j ≠ 0 := fun h0 => hprev j.val hji ⟨hkj, h0⟩
    have hex : ∃ l : Fin N, l < j ∧ σ j < σ l := by
      by_contra hnone
      push Not at hnone
      exact hrj ((relRank_eq_zero_iff σ j).mpr fun l hl =>
        lt_of_le_of_ne (hnone l hl) fun he => hl.ne (σ.injective he))
    have hlt_ne : (Finset.univ.filter fun l : Fin N => l < j).Nonempty :=
      let ⟨l, hl, _⟩ := hex; ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image _ (fun x => σ x) hlt_ne
    have hlj : l < j := (Finset.mem_filter.mp hl_mem).2
    have hσjl : σ j < σ l := by
      obtain ⟨l₀, hl₀j, hσl₀⟩ := hex
      exact hσl₀.trans_le (hl_max l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀j⟩))
    have hlk : l.val < k := by
      by_contra hkl
      push Not at hkl
      have hrl0 : relRank σ l = 0 := (relRank_eq_zero_iff σ l).mpr fun x hx =>
        lt_of_le_of_ne (hl_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans hlj⟩))
          fun he => hx.ne (σ.injective he)
      exact hprev l.val (hlj.trans hji) ⟨hkl, hrl0⟩
    exact ⟨l, hlk, hσjl⟩
  · rintro ⟨i, hki, hmax, hdom⟩
    refine ⟨i, ⟨i.isLt, hki, (relRank_eq_zero_iff σ i).mpr fun j hj =>
        lt_of_le_of_ne (hmax j) fun he => hj.ne (σ.injective he), fun j hji ⟨hkj, hrj0⟩ => ?_⟩,
      hmax⟩
    have hjN : j < N := hji.trans i.isLt
    obtain ⟨l, hlk, hσjl⟩ := hdom ⟨j, hjN⟩ hkj hji
    have hlj : l < ⟨j, hjN⟩ := Fin.mk_lt_mk.mpr (hlk.trans_le hkj)
    exact not_lt_of_ge ((relRank_eq_zero_iff σ ⟨j, hjN⟩).mp hrj0 l hlj).le hσjl

/-- Prefix rotations preserve `Secretary.Wins (cutoffRule (k + 1))`. -/
private theorem wins_cutoffRule_comp_rotPrefix {N k : ℕ} (hkN : k ≤ N) (r : Fin k)
    (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) ((rotPrefix hkN r).trans σ) ↔ Wins (cutoffRule (k + 1)) σ := by
  rw [wins_cutoffRule_succ_iff, wins_cutoffRule_succ_iff]
  constructor
  · rintro ⟨i, hki, hmax, hdom⟩
    refine ⟨i, hki, fun j => ?_, fun j hkj hji => ?_⟩
    · have h := hmax ((rotPrefix hkN r).symm j)
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, rotPrefix_of_ge hkN r hki] using h
    · obtain ⟨l, hlk, hlt⟩ := hdom j hkj hji
      refine ⟨rotPrefix hkN r l, (rotPrefix_lt_iff hkN r l).mpr hlk, ?_⟩
      simpa only [Equiv.trans_apply, rotPrefix_of_ge hkN r hkj] using hlt
  · rintro ⟨i, hki, hmax, hdom⟩
    refine ⟨i, hki, fun j => ?_, fun j hkj hji => ?_⟩
    · simpa only [Equiv.trans_apply, rotPrefix_of_ge hkN r hki] using hmax (rotPrefix hkN r j)
    · obtain ⟨l, hlk, hlt⟩ := hdom j hkj hji
      refine ⟨(rotPrefix hkN r).symm l, ?_, ?_⟩
      · rwa [← rotPrefix_lt_iff hkN r, Equiv.apply_symm_apply]
      · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, rotPrefix_of_ge hkN r hkj] using hlt

/-- Exact finite-`N` random-ordering efficiency bound for `Auction 3` with cutoff `1 ≤ k < N`
([Parkes2007], §16.3.3, Theorem 16.23): for any `N` distinct nonnegative values (`StrictMono v`)
and `N` strictly ordered arrival windows, expected welfare is at least
`min (k / N) (cutoffValue N k) * v_max`. -/
theorem expectedWelfare_ge {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    min ((k : ℝ) / N) (cutoffValue N k) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  classical
  have hN1 : 1 ≤ N := by omega
  set vmax : ℝ := v ⟨N - 1, by omega⟩
  have hvmax_nonneg : 0 ≤ vmax := hv _
  set kIdx : Fin N := ⟨k - 1, by omega⟩
  set τ : Fin T := a kIdx
  set S : Finset (Fin N) := prefixFinset N k
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [card_prefixFinset hkN.le]; omega)
  set P : Finset (Fin N) := S.filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := S.filter fun j => ¬ τ ≤ d j
  have hPQ_card : P.card + Q.card = k := card_present_add_departed hkN.le d τ
  -- Prefix argmax of `σ` on `S`.
  let prefMax (σ : Equiv.Perm (Fin N)) : Fin N :=
    Classical.choose (Finset.exists_max_image S (fun x => σ x) hS_ne)
  have hprefMax_mem : ∀ σ : Equiv.Perm (Fin N), prefMax σ ∈ S := fun σ =>
    (Classical.choose_spec (Finset.exists_max_image S (fun x => σ x) hS_ne)).1
  have hprefMax_max : ∀ (σ : Equiv.Perm (Fin N)), ∀ j ∈ S, σ j ≤ σ (prefMax σ) := fun σ =>
    (Classical.choose_spec (Finset.exists_max_image S (fun x => σ x) hS_ne)).2
  have hprefMax_eq : ∀ (σ : Equiv.Perm (Fin N)) (w : Fin N), w ∈ S →
      (∀ j ∈ S, σ j ≤ σ w) → prefMax σ = w :=
    fun σ w hw hle => σ.injective (le_antisymm (hle _ (hprefMax_mem σ)) (hprefMax_max σ w hw))
  let EvA : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ => σ.symm ⟨N - 1, by omega⟩ ∈ P
  let EvB : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ => Wins (cutoffRule (k + 1)) σ ∧ prefMax σ ∈ Q
  have hdisj : Disjoint EvA EvB := by
    rw [Finset.disjoint_left]
    intro σ hA hB
    have hiP : σ.symm ⟨N - 1, by omega⟩ ∈ P := (Finset.mem_filter.mp hA).2
    have hiS : (σ.symm ⟨N - 1, by omega⟩).val < k :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hiP).1).2
    obtain ⟨i, hki, hmax, _⟩ := (wins_cutoffRule_succ_iff σ).mp (Finset.mem_filter.mp hB).2.1
    have hi_eq : i = σ.symm ⟨N - 1, by omega⟩ := σ.injective (by
      apply le_antisymm
      · rw [Equiv.apply_symm_apply]
        exact Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ i).isLt)
      · simpa only [Equiv.apply_symm_apply] using hmax (σ.symm ⟨N - 1, by omega⟩))
    omega
  have hwin_ge : ∀ σ ∈ EvA ∪ EvB,
      vmax ≤ welfare (randomOrderProfile a d had v hv σ)
        ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ)) := by
    intro σ hσ
    set θ := randomOrderProfile a d had v hv σ
    obtain ⟨htr, hτ_eq, hSeq⟩ := transition_of_strictMono hk1 hkN.le ha had hv σ
    have hSθ : (arrivedBy θ τ).Nonempty := hSeq.symm ▸ hS_ne
    have htop_eq : topVal θ hSθ = prefMax σ := by
      apply topVal_eq_of_beats θ hSθ (hSeq.symm ▸ hprefMax_mem σ)
      intro j hj hne
      have hjS : j ∈ S := by dsimp only [S]; rw [← hSeq]; exact hj
      have hlt : σ j < σ (prefMax σ) :=
        lt_of_le_of_ne (hprefMax_max σ j hjS) fun he => hne (σ.injective he)
      exact Or.inl (hv_mono hlt)
    rcases Finset.mem_union.mp hσ with hA | hB
    · set iStar : Fin N := σ.symm ⟨N - 1, by omega⟩
      have hiP : iStar ∈ P := (Finset.mem_filter.mp hA).2
      have hiS : iStar ∈ S := (Finset.mem_filter.mp hiP).1
      have hpm : prefMax σ = iStar := hprefMax_eq σ iStar hiS fun j _ => by
        simpa only [iStar, Equiv.apply_symm_apply] using
          Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ j).isLt)
      have hout := auction3Outcome_eq_some_transition hk1 htr hτ_eq hSθ (htop_eq.trans hpm)
        (Finset.mem_filter.mp hiP).2
      have halloc : (secretaryPolicy k).alloc θ iStar = some τ :=
        secretaryPolicy_alloc_eq_some hout
      have hrv : (θ iStar).realizedValue ((secretaryPolicy k).alloc θ iStar) = vmax := by
        rw [halloc, AgentType.realizedValue_some_of_inWindow
          ((secretaryPolicy k).alloc_in_window θ iStar τ halloc)]
        simp [θ, randomOrderProfile, iStar, vmax]
      exact hrv ▸ Finset.single_le_sum (fun j _ => (θ j).realizedValue_nonneg _)
        (Finset.mem_univ iStar)
    · obtain ⟨hWins, hpmQ⟩ := (Finset.mem_filter.mp hB).2
      obtain ⟨iStar, hki, hmax, hdom⟩ := (wins_cutoffRule_succ_iff σ).mp hWins
      have habs : ¬ τ ≤ (θ (prefMax σ)).departure := (Finset.mem_filter.mp hpmQ).2
      have hi_eq : σ iStar = ⟨N - 1, by omega⟩ :=
        le_antisymm (Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ iStar).isLt))
          (by simpa only [Equiv.apply_symm_apply] using hmax (σ.symm ⟨N - 1, by omega⟩))
      have hi_arr : τ < (θ iStar).arrival := ha (Fin.mk_lt_mk.mpr (by omega))
      have hi_val : (θ (prefMax σ)).value ≤ (θ iStar).value := hv_mono.monotone (hmax _)
      have hiQ_mem : iStar ∈ Finset.univ.filter fun j =>
          τ < (θ j).arrival ∧ (θ (prefMax σ)).value ≤ (θ j).value :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_arr, hi_val⟩
      have hQ_ne : (Finset.univ.filter fun j =>
          τ < (θ j).arrival ∧ (θ (prefMax σ)).value ≤ (θ j).value).Nonempty := ⟨iStar, hiQ_mem⟩
      have hfa : firstArr θ hQ_ne = iStar := by
        apply firstArr_eq_of_before θ hQ_ne hiQ_mem
        intro j hj hne
        obtain ⟨hj_arr, hj_val⟩ := (Finset.mem_filter.mp hj).2
        have hkj : k ≤ j.val := by
          have hklt : kIdx.val < j.val := ha.lt_iff_lt.mp hj_arr
          dsimp only [kIdx] at hklt
          omega
        rcases lt_or_gt_of_ne hne with hji | hij
        · obtain ⟨l, hlk, hσjl⟩ := hdom j hkj hji
          have hle := hprefMax_max σ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk⟩)
          exact absurd (hv_mono (hσjl.trans_le hle)) (not_lt_of_ge hj_val)
        · exact Or.inl (ha hij)
      have hout := auction3Outcome_eq_some_accepting hk1 htr hτ_eq hSθ htop_eq habs hQ_ne hfa
      have halloc : (secretaryPolicy k).alloc θ iStar = some (θ iStar).arrival :=
        secretaryPolicy_alloc_eq_some hout
      have hrv : (θ iStar).realizedValue ((secretaryPolicy k).alloc θ iStar) = vmax := by
        rw [halloc, AgentType.realizedValue_some_of_inWindow
          ((secretaryPolicy k).alloc_in_window θ iStar _ halloc)]
        simp [θ, randomOrderProfile, hi_eq, vmax]
      exact hrv ▸ Finset.single_le_sum (fun j _ => (θ j).realizedValue_nonneg _)
        (Finset.mem_univ iStar)
  have hsum_ge : ((EvA.card + EvB.card : ℕ) : ℝ) * vmax ≤
      ∑ σ : Equiv.Perm (Fin N),
        welfare (randomOrderProfile a d had v hv σ)
          ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ)) := by
    rw [← Finset.card_union_of_disjoint hdisj, ← nsmul_eq_mul]
    calc (EvA ∪ EvB).card • vmax
        ≤ ∑ σ ∈ EvA ∪ EvB, welfare (randomOrderProfile a d had v hv σ)
            ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ)) :=
          Finset.card_nsmul_le_sum _ _ _ hwin_ge
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun σ _ _ => welfare_nonneg _ _
  have hcardA : EvA.card = P.card * Nat.factorial (N - 1) :=
    card_perm_symm_mem ⟨N - 1, by omega⟩ P
  set EvW : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun σ => Wins (cutoffRule (k + 1)) σ
  have hcardB : k * EvB.card = Q.card * EvW.card := by
    have hlhs : ∑ r : Fin k,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          Wins (cutoffRule (k + 1)) ((rotPrefix hkN.le r).trans σ) ∧
          prefMax ((rotPrefix hkN.le r).trans σ) ∈ Q).card = k * EvB.card := by
      have hconst : ∀ r : Fin k,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
            Wins (cutoffRule (k + 1)) ((rotPrefix hkN.le r).trans σ) ∧
            prefMax ((rotPrefix hkN.le r).trans σ) ∈ Q).card = EvB.card := fun r => by
        refine Finset.card_bij (fun σ _ => (rotPrefix hkN.le r).trans σ) ?_ ?_ ?_
        · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
        · intro σ₁ _ σ₂ _ h
          refine Equiv.ext fun x => ?_
          have := congrArg (fun e : Equiv.Perm (Fin N) => e ((rotPrefix hkN.le r).symm x)) h
          simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using this
        · intro τ hτ
          refine ⟨(rotPrefix hkN.le r).symm.trans τ, ?_, by ext x; simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsimp : (rotPrefix hkN.le r).trans ((rotPrefix hkN.le r).symm.trans τ) = τ := by
            ext x; simp
          rw [hsimp]
          exact (Finset.mem_filter.mp hτ).2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hlhs]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        (∑ r : Fin k, if Wins (cutoffRule (k + 1)) ((rotPrefix hkN.le r).trans σ) ∧
            prefMax ((rotPrefix hkN.le r).trans σ) ∈ Q then 1 else 0) =
          if σ ∈ EvW then Q.card else 0 := by
      intro σ
      by_cases hW : Wins (cutoffRule (k + 1)) σ
      · have hWmem : σ ∈ EvW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩
        rw [ite_eq_left hWmem, ← Finset.card_filter]
        refine Finset.card_bij (fun r _ => prefMax ((rotPrefix hkN.le r).trans σ)) ?_ ?_ ?_
        · intro r hr; exact (Finset.mem_filter.mp hr).2.2
        · intro r₁ _ r₂ _ hpm_eq
          have hrot : ∀ r : Fin k,
              prefMax ((rotPrefix hkN.le r).trans σ) = (rotPrefix hkN.le r).symm (prefMax σ) :=
            fun r => by
              apply hprefMax_eq
              · have hm := (Finset.mem_filter.mp (hprefMax_mem σ)).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rwa [← rotPrefix_lt_iff hkN.le r, Equiv.apply_symm_apply]
              · intro j hj
                simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
                exact hprefMax_max σ (rotPrefix hkN.le r j)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (rotPrefix_lt_iff hkN.le r j).mpr (Finset.mem_filter.mp hj).2⟩)
          rw [hrot r₁, hrot r₂] at hpm_eq
          have hval := congrArg Fin.val (congrArg (fun x => rotPrefix hkN.le r₁ x) hpm_eq)
          simp only [Equiv.apply_symm_apply] at hval
          have hm : (prefMax σ).val < k := (Finset.mem_filter.mp (hprefMax_mem σ)).2
          have h1 : ((rotPrefix hkN.le r₂).symm (prefMax σ)).val =
              ((prefMax σ).val + (k - r₂.val)) % k := by simp [rotPrefix, hm]
          have h2 : ((rotPrefix hkN.le r₂).symm (prefMax σ)).val < k := by
            rw [h1]; exact Nat.mod_lt _ (by omega)
          rw [rotPrefix_val_of_lt hkN.le r₁ h2, h1, Nat.mod_add_mod] at hval
          have hmod_eq : ((prefMax σ).val + (k - r₂.val) + r₁.val) % k = (prefMax σ).val % k :=
            hval.symm.trans (Nat.mod_eq_of_lt hm).symm
          have hr1 := r₁.isLt
          have hr2 := r₂.isLt
          have hdvd : k ∣ (k - r₂.val) + r₁.val := by
            have hme : Nat.ModEq k (prefMax σ).val ((prefMax σ).val + ((k - r₂.val) + r₁.val)) := by
              rw [Nat.ModEq, ← Nat.add_assoc]; exact hmod_eq.symm
            simpa only [Nat.add_sub_cancel_left] using
              (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hme
          obtain ⟨q, hq⟩ := hdvd
          apply Fin.ext
          rcases q with _ | _ | q
          · simp at hq; omega
          · simp at hq; omega
          · have h2k : k * 2 ≤ k * (q + 1 + 1) := Nat.mul_le_mul_left k (by omega)
            omega
        · intro q hq
          have hqS : q.val < k := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have hm : (prefMax σ).val < k := (Finset.mem_filter.mp (hprefMax_mem σ)).2
          let r : Fin k := ⟨((prefMax σ).val + (k - q.val)) % k, Nat.mod_lt _ (by omega)⟩
          have hrot_q : rotPrefix hkN.le r q = prefMax σ := by
            apply Fin.ext
            rw [rotPrefix_val_of_lt hkN.le r hqS]
            dsimp only [r]
            rw [Nat.add_mod_mod, show q.val + ((prefMax σ).val + (k - q.val)) =
              (prefMax σ).val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
          have hpm_r : prefMax ((rotPrefix hkN.le r).trans σ) = q := by
            apply hprefMax_eq _ q (Finset.mem_filter.mp hq).1
            intro j hj
            simp only [Equiv.trans_apply, hrot_q]
            exact hprefMax_max σ (rotPrefix hkN.le r j)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (rotPrefix_lt_iff hkN.le r j).mpr (Finset.mem_filter.mp hj).2⟩)
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (wins_cutoffRule_comp_rotPrefix hkN.le r σ).mpr hW, hpm_r.symm ▸ hq⟩, hpm_r⟩
      · have hWn : σ ∉ EvW := fun hm => hW (Finset.mem_filter.mp hm).2
        rw [ite_eq_right hWn]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]
        intro ⟨hWr, _⟩
        exact hW ((wins_cutoffRule_comp_rotPrefix hkN.le r σ).mp hWr)
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hEvW_eq : (EvW.card : ℝ) / (Nat.factorial N : ℝ) = cutoffValue N k := by
    rw [← successProb_cutoffRule_succ k N, successProb, PMF.toOuterMeasure_apply]
    have htsum :
        (∑' σ : Equiv.Perm (Fin N),
            Set.indicator {σ | Wins (cutoffRule (k + 1)) σ}
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))) σ) =
          (EvW.card : ℝ≥0∞) / (Nat.factorial N : ℝ≥0∞) := by
      rw [tsum_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rfl
    rw [htsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hfac_rel : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
  have hA_div : (EvA.card : ℝ) / (Nat.factorial N : ℝ) = (P.card : ℝ) / (N : ℝ) := by
    rw [hcardA, Nat.cast_mul, hfac_rel]
    have hfac1 : (Nat.factorial (N - 1) : ℝ) ≠ 0 := by positivity
    field_simp
  have hB_div : (EvB.card : ℝ) / (Nat.factorial N : ℝ) =
      ((Q.card : ℝ) / (k : ℝ)) * cutoffValue N k := by
    have hkB : (k : ℝ) * (EvB.card : ℝ) = (Q.card : ℝ) * (EvW.card : ℝ) := by exact_mod_cast hcardB
    rw [← hEvW_eq]
    field_simp
    linarith
  have hcomb : min ((k : ℝ) / N) (cutoffValue N k) ≤
      (EvA.card : ℝ) / (Nat.factorial N : ℝ) + (EvB.card : ℝ) / (Nat.factorial N : ℝ) := by
    rw [hA_div, hB_div]
    have hPQ_real : (P.card : ℝ) + (Q.card : ℝ) = (k : ℝ) := by exact_mod_cast hPQ_card
    have h1 : (P.card : ℝ) / (k : ℝ) * min ((k : ℝ) / N) (cutoffValue N k) ≤
        (P.card : ℝ) / (N : ℝ) := by
      calc (P.card : ℝ) / (k : ℝ) * min ((k : ℝ) / N) (cutoffValue N k)
          ≤ (P.card : ℝ) / (k : ℝ) * ((k : ℝ) / N) := by gcongr; exact min_le_left _ _
        _ = (P.card : ℝ) / (N : ℝ) := by field_simp
    have h2 : (Q.card : ℝ) / (k : ℝ) * min ((k : ℝ) / N) (cutoffValue N k) ≤
        (Q.card : ℝ) / (k : ℝ) * cutoffValue N k := by
      gcongr; exact min_le_right _ _
    have hsum1 : (P.card : ℝ) / (k : ℝ) + (Q.card : ℝ) / (k : ℝ) = 1 := by
      rw [← add_div, hPQ_real, div_self hk_pos.ne']
    calc min ((k : ℝ) / N) (cutoffValue N k)
        = ((P.card : ℝ) / (k : ℝ) + (Q.card : ℝ) / (k : ℝ)) *
            min ((k : ℝ) / N) (cutoffValue N k) := by rw [hsum1, one_mul]
      _ = (P.card : ℝ) / (k : ℝ) * min ((k : ℝ) / N) (cutoffValue N k) +
            (Q.card : ℝ) / (k : ℝ) * min ((k : ℝ) / N) (cutoffValue N k) := add_mul _ _ _
      _ ≤ (P.card : ℝ) / (N : ℝ) + (Q.card : ℝ) / (k : ℝ) * cutoffValue N k := add_le_add h1 h2
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = (Nat.factorial N : ℝ) := by
    simp [Fintype.card_perm]
  unfold expectedWelfare
  rw [hcard_perm]
  calc min ((k : ℝ) / N) (cutoffValue N k) * vmax
      ≤ ((EvA.card : ℝ) / (Nat.factorial N : ℝ) +
          (EvB.card : ℝ) / (Nat.factorial N : ℝ)) * vmax :=
        mul_le_mul_of_nonneg_right hcomb hvmax_nonneg
    _ = (((EvA.card + EvB.card : ℕ) : ℝ) * vmax) / (Nat.factorial N : ℝ) := by
        push_cast; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hsum_ge hfacN_pos.le

/-- Piecewise finite-`N` random-ordering VCG revenue bound for `Auction 3` with `1 ≤ k ≤ N`
and `N ≥ 2`. -/
private theorem expectedRevenue_ge_piecewise {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (if k < N then
        (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
      else 1 / (N : ℝ)) * v ⟨N - 2, by omega⟩ ≤
      expectedRevenue k a d had v hv := by
  classical
  set i1 : Fin N := ⟨N - 1, by omega⟩
  set i2 : Fin N := ⟨N - 2, by omega⟩
  have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
  set v2 : ℝ := v i2
  have hv2_nonneg : 0 ≤ v2 := hv i2
  set kIdx : Fin N := ⟨k - 1, by omega⟩
  set τ : Fin T := a kIdx
  set S : Finset (Fin N) := prefixFinset N k
  have hS_card : S.card = k := card_prefixFinset hkN
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set P : Finset (Fin N) := S.filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := S.filter fun j => ¬ τ ≤ d j
  set Sc : Finset (Fin N) := Finset.univ.filter fun j : Fin N => k ≤ j.val
  have hP_pos : 1 ≤ P.card := Finset.one_le_card.mpr
    ⟨kIdx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [kIdx]; omega⟩,
      had kIdx⟩⟩
  have hPQ_card : P.card + Q.card = k := card_present_add_departed hkN d τ
  have hSc_card : Sc.card = N - k := by
    have hdisj : Disjoint S Sc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S ∪ Sc = Finset.univ := by
      ext j; simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge j.val k
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hS_card] at htot
    omega
  let EvA : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ => σ.symm i1 ∈ P ∧ σ.symm i2 ∈ S
  let EvB : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ => σ.symm i1 ∈ Sc ∧ σ.symm i2 ∈ Q
  have hdisjAB : Disjoint EvA EvB := by
    rw [Finset.disjoint_left]
    intro σ hA hB
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2.1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).2.1).2
    omega
  have hrev_ge : ∀ σ ∈ EvA ∪ EvB,
      v2 ≤ revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ) := by
    intro σ hσ
    set θ := randomOrderProfile a d had v hv σ
    obtain ⟨htr, hτ_eq, hSeq⟩ := transition_of_strictMono hk1 hkN ha had hv σ
    have hSθ : (arrivedBy θ τ).Nonempty := hSeq.symm ▸ hS_ne
    rcases Finset.mem_union.mp hσ with hA | hB
    · obtain ⟨h1P, h2S⟩ := (Finset.mem_filter.mp hA).2
      have h1S : σ.symm i1 ∈ arrivedBy θ τ := hSeq.symm ▸ (Finset.mem_filter.mp h1P).1
      have h2S' : σ.symm i2 ∈ arrivedBy θ τ := hSeq.symm ▸ h2S
      have htop : topVal θ hSθ = σ.symm i1 := by
        apply topVal_eq_of_beats θ hSθ h1S
        intro j _ hne
        have hlt : σ j < i1 := lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ j).isLt))
          fun he => hne (σ.injective (he.trans (σ.apply_symm_apply i1).symm))
        exact Or.inl (by
          simpa only [θ, randomOrderProfile, Equiv.apply_symm_apply] using hv_mono hlt)
      have hpres : τ ≤ (θ (σ.symm i1)).departure := (Finset.mem_filter.mp h1P).2
      have hout := auction3Outcome_eq_some_transition hk1 htr hτ_eq hSθ htop hpres
      have hpay : (secretaryMechanism k).payment θ (σ.symm i1) =
          maxOtherVal θ (arrivedBy θ τ) (σ.symm i1) :=
        secretaryMechanism_payment_eq hout
      have h2ne1 : σ.symm i2 ≠ σ.symm i1 := fun h => hi12 (σ.symm.injective h).symm
      have hq_ge : v2 ≤ maxOtherVal θ (arrivedBy θ τ) (σ.symm i1) := by
        simpa only [θ, randomOrderProfile, Equiv.apply_symm_apply, v2] using
          value_le_maxOtherVal (θ := θ) h2S' h2ne1
      exact (hq_ge.trans_eq hpay.symm).trans (Finset.single_le_sum
        (fun j _ => secretaryMechanism_isNPT k j θ) (Finset.mem_univ (σ.symm i1)))
    · obtain ⟨h1Sc, h2Q⟩ := (Finset.mem_filter.mp hB).2
      have h2S : σ.symm i2 ∈ arrivedBy θ τ := hSeq.symm ▸ (Finset.mem_filter.mp h2Q).1
      have htop : topVal θ hSθ = σ.symm i2 := by
        apply topVal_eq_of_beats θ hSθ h2S
        intro j hj hne
        have hjS : j.val < k :=
          (Finset.mem_filter.mp (by dsimp only [S]; rw [← hSeq]; exact hj : j ∈ S)).2
        have h1ge : k ≤ (σ.symm i1).val := (Finset.mem_filter.mp h1Sc).2
        have hσj_ne1 : σ j ≠ i1 := fun he => by
          have : j = σ.symm i1 := σ.injective (he.trans (σ.apply_symm_apply i1).symm)
          omega
        have hσj_ne2 : σ j ≠ i2 := fun he =>
          hne (σ.injective (he.trans (σ.apply_symm_apply i2).symm))
        have hlt : σ j < i2 := by
          have h1 := (σ j).isLt
          have h2 : (σ j).val ≠ N - 1 := fun h => hσj_ne1 (Fin.ext h)
          have h3 : (σ j).val ≠ N - 2 := fun h => hσj_ne2 (Fin.ext h)
          exact Fin.lt_def.mpr (by dsimp only [i2]; omega)
        exact Or.inl (by
          simpa only [θ, randomOrderProfile, Equiv.apply_symm_apply] using hv_mono hlt)
      have habs : ¬ τ ≤ (θ (σ.symm i2)).departure := (Finset.mem_filter.mp h2Q).2
      have h1_arr : τ < (θ (σ.symm i1)).arrival :=
        ha (Fin.mk_lt_mk.mpr (by
          have h1ge : k ≤ (σ.symm i1).val := (Finset.mem_filter.mp h1Sc).2
          change k - 1 < (σ.symm i1).val; omega))
      have h1_val : (θ (σ.symm i2)).value ≤ (θ (σ.symm i1)).value := by
        simp only [θ, randomOrderProfile, Equiv.apply_symm_apply]
        exact hv_mono.monotone (Fin.le_def.mpr (by dsimp [i1, i2]; omega))
      have hQ_ne : (Finset.univ.filter fun j =>
          τ < (θ j).arrival ∧ (θ (σ.symm i2)).value ≤ (θ j).value).Nonempty :=
        ⟨σ.symm i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_arr, h1_val⟩⟩
      set w := firstArr θ hQ_ne
      have hout := auction3Outcome_eq_some_accepting hk1 htr hτ_eq hSθ htop habs hQ_ne rfl
      have hpay : (secretaryMechanism k).payment θ w = v2 := by
        rw [secretaryMechanism_payment_eq hout]
        simp [randomOrderProfile, v2]
      exact hpay ▸ Finset.single_le_sum (fun j _ => secretaryMechanism_isNPT k j θ)
        (Finset.mem_univ w)
  have hcardA : EvA.card = P.card * (k - 1) * Nat.factorial (N - 2) := by
    have hsplit : EvA.card =
        ∑ p ∈ P, (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          σ.symm i1 ∈ ({p} : Finset (Fin N)) ∧ σ.symm i2 ∈ S.erase p).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [EvA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ⟨h1P, h2S⟩
          exact ⟨σ.symm i1, h1P, rfl, fun heq => hi12 (σ.symm.injective heq).symm, h2S⟩
        · rintro ⟨p, hpP, h1eq, _, h2S⟩
          exact ⟨h1eq ▸ hpP, h2S⟩
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_singleton.mp (Finset.mem_filter.mp h1).2.1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_filter.mp h2).2.1))
    rw [hsplit]
    have hterm : ∀ p ∈ P,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          σ.symm i1 ∈ ({p} : Finset (Fin N)) ∧ σ.symm i2 ∈ S.erase p).card =
          (k - 1) * Nat.factorial (N - 2) := fun p hp => by
      have hdisj : Disjoint ({p} : Finset (Fin N)) (S.erase p) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p S)
      rw [card_perm_symm_pair hi12 {p} (S.erase p) hdisj, Finset.card_singleton, one_mul,
        Finset.card_erase_of_mem (Finset.mem_filter.mp hp).1, hS_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hcardB : EvB.card = (N - k) * Q.card * Nat.factorial (N - 2) := by
    have hdisjScQ : Disjoint Sc Q := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hge := (Finset.mem_filter.mp h1).2
      have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    rw [card_perm_symm_pair hi12 Sc Q hdisjScQ, hSc_card]
  have hsum_ge : ((EvA.card + EvB.card : ℕ) : ℝ) * v2 ≤
      ∑ σ : Equiv.Perm (Fin N),
        revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ) := by
    rw [← Finset.card_union_of_disjoint hdisjAB, ← nsmul_eq_mul]
    calc (EvA ∪ EvB).card • v2
        ≤ ∑ σ ∈ EvA ∪ EvB, revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ) :=
          Finset.card_nsmul_le_sum _ _ _ hrev_ge
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun σ _ _ => revenue_nonneg (secretaryMechanism_isNPT k) _
  have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
  have hfac_rel2 : (Nat.factorial N : ℝ) =
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (Nat.factorial (N - 2) : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [Nat.factorial_succ, Nat.factorial_succ]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    push_cast; ring
  have hratio_eq : ((EvA.card + EvB.card : ℕ) : ℝ) / (Nat.factorial N : ℝ) =
      ((P.card * (k - 1) + (N - k) * Q.card : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
    rw [hcardA, hcardB, ← Nat.add_mul, Nat.cast_mul, hfac_rel2]
    have hfac2 : (Nat.factorial (N - 2) : ℝ) ≠ 0 := by positivity
    field_simp
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = (Nat.factorial N : ℝ) := by
    simp [Fintype.card_perm]
  have hcoeff_le :
      (if k < N then
          (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
            ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
        else 1 / (N : ℝ)) ≤
        ((EvA.card + EvB.card : ℕ) : ℝ) / (Nat.factorial N : ℝ) := by
    rw [hratio_eq]
    split_ifs with hlt
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rcases le_or_gt (k - 1) (N - k) with hle | hgt
      · refine (min_le_left _ _).trans ?_
        have hnat : k * (k - 1) ≤ P.card * (k - 1) + (N - k) * Q.card := by
          have h1 : Q.card * (k - 1) ≤ Q.card * (N - k) := Nat.mul_le_mul_left _ hle
          calc k * (k - 1) = (P.card + Q.card) * (k - 1) := by rw [hPQ_card]
            _ = P.card * (k - 1) + Q.card * (k - 1) := Nat.add_mul _ _ _
            _ ≤ P.card * (k - 1) + Q.card * (N - k) := Nat.add_le_add_left h1 _
            _ = P.card * (k - 1) + (N - k) * Q.card := by rw [Nat.mul_comm Q.card]
        exact_mod_cast hnat
      · refine (min_le_right _ _).trans ?_
        have hnat : (k - 1) * (N - k + 1) ≤ P.card * (k - 1) + (N - k) * Q.card := by
          have h1 : (P.card - 1) * (N - k) ≤ (P.card - 1) * (k - 1) :=
            Nat.mul_le_mul_left _ hgt.le
          have hPsplit : P.card = 1 + (P.card - 1) := by omega
          have hPQ1 : P.card - 1 + Q.card = k - 1 := by omega
          calc (k - 1) * (N - k + 1)
              = (k - 1) + (k - 1) * (N - k) := by ring
            _ = 1 * (k - 1) + (P.card - 1 + Q.card) * (N - k) := by rw [one_mul, hPQ1]
            _ = 1 * (k - 1) + (P.card - 1) * (N - k) + Q.card * (N - k) := by ring
            _ ≤ 1 * (k - 1) + (P.card - 1) * (k - 1) + Q.card * (N - k) := by omega
            _ = (1 + (P.card - 1)) * (k - 1) + (N - k) * Q.card := by ring
            _ = P.card * (k - 1) + (N - k) * Q.card := by rw [← hPsplit]
        exact_mod_cast hnat
    · have hk_eq : k = N := by omega
      have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hnum : ((N - 1 : ℕ) : ℝ) ≤ ((P.card * (k - 1) + (N - k) * Q.card : ℕ) : ℝ) := by
        have : N - 1 ≤ P.card * (k - 1) + (N - k) * Q.card := by
          rw [hk_eq]
          calc N - 1 = 1 * (N - 1) := (one_mul _).symm
            _ ≤ P.card * (N - 1) := Nat.mul_le_mul_right _ hP_pos
            _ ≤ _ := Nat.le_add_right _ _
        exact_mod_cast this
      calc 1 / (N : ℝ) = ((N - 1 : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  unfold expectedRevenue
  rw [hcard_perm]
  calc _ ≤ (((EvA.card + EvB.card : ℕ) : ℝ) / (Nat.factorial N : ℝ)) * v2 :=
        mul_le_mul_of_nonneg_right hcoeff_le hv2_nonneg
    _ = (((EvA.card + EvB.card : ℕ) : ℝ) * v2) / (Nat.factorial N : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum_ge hfacN_pos.le

/-- Exact finite-`N` random-ordering VCG revenue bound for `Auction 3` when `2 * k ≤ N + 1`
(in particular for `k = ⌊N / e⌋`): expected revenue is at least
`(k * (k - 1) / (N * (N - 1))) * v (N - 2)`. -/
theorem expectedRevenue_ge {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N + 1)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 2, by omega⟩ ≤
      expectedRevenue k a d had v hv := by
  have hkN : k < N := by omega
  have h := expectedRevenue_ge_piecewise hN2 hk1 hkN.le ha had hv_mono hv
  rw [ite_eq_left hkN] at h
  have hmin : ((k * (k - 1) : ℕ) : ℝ) ≤ (((k - 1) * (N - k + 1) : ℕ) : ℝ) := by
    have : k * (k - 1) ≤ (k - 1) * (N - k + 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left (k - 1) (by omega)
    exact_mod_cast this
  rwa [min_eq_left hmin] at h

/-- Floor bound `1 / e - 1 / N ≤ ⌊N / e⌋ / N` for every `N ≥ 1`. -/
private theorem exp_neg_one_sub_le_cutoff_div {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1) - 1 / (N : ℝ) ≤ (auction3Cutoff N : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (N : ℝ) / Real.exp 1 - 1 < (auction3Cutoff N : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) / Real.exp 1)
    unfold auction3Cutoff; linarith
  have hexp : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  rw [hexp, le_div_iff₀ hNpos]
  have : (1 / Real.exp 1 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / Real.exp 1 - 1 := by field_simp
  linarith

/-- **Theorem 16.23 (Efficiency)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected social welfare at least `(1 / e - 1 / N) * v_max` (hence `e + o(1)`-competitive as
`N → ∞`). -/
theorem expectedWelfare_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (Real.exp (-1) - 1 / (N : ℝ)) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare (auction3Cutoff N) a d had v hv := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hk1 : 1 ≤ auction3Cutoff N := by
    unfold auction3Cutoff
    rw [Nat.one_le_floor_iff, le_div_iff₀ he_pos]; linarith
  have hkN : auction3Cutoff N < N := by
    unfold auction3Cutoff
    have hle : ((⌊(N : ℝ) / Real.exp 1⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / Real.exp 1 :=
      Nat.floor_le (by positivity)
    have hlt : (N : ℝ) / Real.exp 1 < (N : ℝ) := by
      rw [div_lt_iff₀ he_pos]; nlinarith
    exact_mod_cast hle.trans_lt hlt
  have h1 := exp_neg_one_sub_le_cutoff_div (by omega : 1 ≤ N)
  have h2 : Real.exp (-1) - 1 / (N : ℝ) ≤ cutoffValue N (auction3Cutoff N) :=
    exp_neg_one_sub_le_cutoffValue_floor (by omega : 1 ≤ N)
  exact (mul_le_mul_of_nonneg_right (le_min h1 h2) (hv _)).trans
    (expectedWelfare_ge hk1 hkN ha had hv_mono hv)

/-- **Theorem 16.23 (VCG Revenue)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected revenue at least `(⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))) * v (N - 2)` (hence
`e² + o(1)`-competitive against offline VCG revenue as `N → ∞`). -/
theorem expectedRevenue_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) *
        v ⟨N - 2, by omega⟩ ≤
      expectedRevenue (auction3Cutoff N) a d had v hv := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hk1 : 1 ≤ auction3Cutoff N := by
    unfold auction3Cutoff
    rw [Nat.one_le_floor_iff, le_div_iff₀ he_pos]; linarith
  have h2k : 2 * auction3Cutoff N ≤ N + 1 := by
    have hle : ((auction3Cutoff N : ℕ) : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
    have h2le : (2 : ℝ) * (auction3Cutoff N : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) * ((N : ℝ) / Real.exp 1) ≤ (N : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ he_pos]; nlinarith
      linarith
    have h2nat : 2 * auction3Cutoff N ≤ N := by exact_mod_cast h2le
    omega
  exact expectedRevenue_ge (by omega) hk1 h2k ha had hv_mono hv

/-- Asymptotic VCG revenue guarantee of `Auction 3` ([Parkes2007], Theorem 16.23, p. 427):
the finite-`N` VCG revenue guarantee `⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))` tends to
`1 / e² = exp (-2)` as `N → ∞`. -/
theorem tendsto_revenueRatio_floor :
    Filter.Tendsto
      (fun N : ℕ =>
        ((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.exp (-2))) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hfloor_div :
      Filter.Tendsto (fun N : ℕ => (auction3Cutoff N : ℝ) / (N : ℝ)) Filter.atTop
        (nhds (Real.exp (-1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => Real.exp (-1) - 1 / (N : ℝ))
      (h := fun _ : ℕ => Real.exp (-1))
      (by
        simpa using
          (tendsto_const_nhds (x := Real.exp (-1))).sub tendsto_one_div_atTop_nhds_zero_nat)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact exp_neg_one_sub_le_cutoff_div hN
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hle : (auction3Cutoff N : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
      have hexp : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      rw [hexp, div_le_iff₀ hNpos]
      have : (1 / Real.exp 1) * (N : ℝ) = (N : ℝ) / Real.exp 1 := by ring
      linarith
  have hfloor_sub :
      Filter.Tendsto (fun N : ℕ => ((auction3Cutoff N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))
        Filter.atTop (nhds (Real.exp (-1))) := by
    have hshift :
        Filter.Tendsto (fun N : ℕ => ((N : ℝ) / ((N - 1 : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N - 1 : ℕ) : ℝ)) Filter.atTop
          (nhds (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_sub_atTop_nat 1))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp
      ring
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_sub_atTop_nat 1)
    have hprod := (hfloor_div.mul hshift).sub h0
    have hlim : Real.exp (-1) * 1 - 0 = Real.exp (-1) := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk1 : 1 ≤ auction3Cutoff N := by
      unfold auction3Cutoff; rw [Nat.one_le_floor_iff, le_div_iff₀ he_pos]; linarith
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
    rw [Nat.cast_sub hk1, Nat.cast_one]
    field_simp
  have hmul := hfloor_div.mul hfloor_sub
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  rw [hexp2] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N _
  push_cast
  ring

/-- Combinatorial identity: `∑_{k=0}^N C(N, k) * k * (N - k) = N * (N - 1) * 2^(N - 2)` for `N ≥ 2`.
-/
private theorem sum_choose_mul_sub {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) = N * (N - 1) * 2 ^ (N - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hterm : ∀ k ∈ Finset.range (m + 2 + 1),
      Nat.choose (m + 2) k * (k * (m + 2 - k)) =
        if 1 ≤ k ∧ k ≤ m + 1 then (m + 2) * (m + 1) * Nat.choose m (k - 1) else 0 := by
    intro k hk
    have hk_le : k ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hjm : j ≤ m := by omega
      have h1 : (j + 1) * Nat.choose (m + 2) (j + 1) = (m + 2) * Nat.choose (m + 1) j := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (m + 1) j]
      have h2 : (m + 1 - j) * Nat.choose (m + 1) j = (m + 1) * Nat.choose m j := by
        rw [Nat.mul_comm, ← Nat.choose_mul_succ_eq m j, Nat.mul_comm]
      have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [hsub, hsub2]
      calc Nat.choose (m + 2) (j + 1) * ((j + 1) * (m + 1 - j))
          = ((j + 1) * Nat.choose (m + 2) (j + 1)) * (m + 1 - j) := by ring
        _ = (m + 2) * ((m + 1 - j) * Nat.choose (m + 1) j) := by rw [h1]; ring
        _ = (m + 2) * (m + 1) * Nat.choose m j := by rw [h2]; ring
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hkeq : k = m + 2 := by omega
        subst hkeq; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (m + 2 + 1)).filter (fun k => 1 ≤ k ∧ k ≤ m + 1) =
      (Finset.range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨k - 1, by omega, by change (k - 1).succ = k; omega⟩,
      fun ⟨j, hj, hjk⟩ => by
        have hjk' : j + 1 = k := hjk
        omega⟩
  rw [hfilt, Finset.sum_map]
  have hsum_eq : ∑ x ∈ Finset.range (m + 1),
      (m + 2) * (m + 1) * Nat.choose m ((x + 1) - 1) =
      (m + 2) * (m + 1) * 2 ^ m := by
    simp only [Nat.add_sub_cancel, ← Finset.mul_sum, Nat.sum_range_choose]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  exact hsum_eq

/-- Helper: `expectedWelfare k` for `1 ≤ k < N` is at least `(k * (N - k) / (N * (N - 1))) * v_max`.
-/
private theorem expectedWelfare_ge_quad {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  have hge := expectedWelfare_ge hk1 hkN ha had hv_mono hv
  refine (mul_le_mul_of_nonneg_right ?_ (hv _)).trans hge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  refine le_min ?_ ?_
  · rw [Nat.cast_mul, mul_div_mul_comm]
    calc (k : ℝ) / (N : ℝ) * (((N - k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))
        ≤ (k : ℝ) / (N : ℝ) * 1 := by
          gcongr
          rw [div_le_one hN1_pos]
          exact_mod_cast (show N - k ≤ N - 1 by omega)
      _ = (k : ℝ) / (N : ℝ) := mul_one _
  · rw [← successProb_cutoffRule_succ k N, successProb_cutoffRule (by omega : 2 ≤ k + 1)]
    push_cast
    rw [add_sub_cancel_right, mul_div_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard : (Finset.Icc (k + 1) N).card = N - k := by rw [Nat.card_Icc]; omega
    have hlb : ∀ i ∈ Finset.Icc (k + 1) N,
        (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((i : ℝ) - 1) := by
      intro i hi
      have hi1 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      have hpos : (0 : ℝ) < (i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        linarith
      have hle : (i : ℝ) - 1 ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
        linarith
      exact one_div_le_one_div_of_le hpos hle
    calc ((N - k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
        = (Finset.Icc (k + 1) N).card • ((1 : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
          rw [hcard, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ Finset.Icc (k + 1) N, (1 : ℝ) / ((i : ℝ) - 1) :=
          Finset.card_nsmul_le_sum _ _ _ hlb

/-- Binomial expectation identity: `E_{K ~ Bin(N, 1/2)}[K(N - K) / (N(N - 1))] = 1 / 4` for `N ≥ 2`.
-/
private theorem sum_binomial_quad_eq_quarter {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
          (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) = (1 / 4 : ℝ) := by
  have hre :
      ∑ k ∈ Finset.range (N + 1),
          ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
            (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) =
        ((∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) : ℕ) : ℝ) /
          ((2 : ℝ) ^ N * ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hre, sum_choose_mul_sub hN2]
  have hpow : (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (N - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    simp [pow_add]; ring
  push_cast
  rw [hpow]
  have h2m : (2 : ℝ) ^ (N - 2) ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  field_simp

/-- **Binomial(`N, 1/2`) `Auction 3` is `4`-competitive for efficiency** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): drawing cutoff `K ~ Binomial(N, 1/2)` independently of bids
preserves strong truthfulness for every realization (`secretaryMechanism_isDSICNoEarlyArrival`) and
guarantees expected welfare at least `(1 / 4) * v_max`. -/
theorem binomialExpectedWelfare_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 4 : ℝ) * v ⟨N - 1, by omega⟩ ≤ binomialExpectedWelfare a d had v hv := by
  set vmax : ℝ := v ⟨N - 1, by omega⟩
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
        ((((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * vmax) ≤
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedWelfare k a d had v hv := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_mul, Nat.cast_zero, zero_div, expectedWelfare]
      exact div_nonneg (Finset.sum_nonneg fun σ _ =>
        welfare_nonneg (randomOrderProfile a d had v hv σ) _) (Nat.cast_nonneg _)
    · by_cases hkeq : k = N
      · subst hkeq
        simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, zero_mul, expectedWelfare]
        exact div_nonneg (Finset.sum_nonneg fun σ _ =>
          welfare_nonneg (randomOrderProfile a d had v hv σ) _) (Nat.cast_nonneg _)
      · exact expectedWelfare_ge_quad hN2 (by omega) (by omega) ha had hv_mono hv
  have hsum := Finset.sum_le_sum hterm
  have hlhs :
      ∑ k ∈ Finset.range (N + 1),
          ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
            ((((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * vmax) =
        (1 / 4 : ℝ) * vmax := by
    rw [← sum_binomial_quad_eq_quarter hN2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact hlhs.symm.trans_le hsum

/-- **Binomial(`N, 1/2`) `Auction 3` is `8`-competitive for VCG revenue** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): guarantees expected revenue at least `(1 / 8) * v (N - 2)`. -/
theorem binomialExpectedRevenue_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 8 : ℝ) * v ⟨N - 2, by omega⟩ ≤ binomialExpectedRevenue a d had v hv := by
  set v2 : ℝ := v ⟨N - 2, by omega⟩
  have hv2_nonneg : 0 ≤ v2 := hv _
  let r : ℕ → ℝ := fun k =>
    if k = 0 then 0
    else if k < N then
      (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
    else 1 / (N : ℝ)
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    · positivity
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * (r k * v2) ≤
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedRevenue k a d had v hv := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk0 : k = 0
    · simp only [r, hk0, ↓reduceIte, zero_mul]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => revenue_nonneg (secretaryMechanism_isNPT 0) _)
        (Nat.cast_nonneg _)
    · dsimp only [r]
      rw [ite_eq_right hk0]
      exact expectedRevenue_ge_piecewise hN2 (by omega) hkN ha had hv_mono hv
  have hsum := Finset.sum_le_sum hterm
  suffices hcoeff : (1 / 8 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k by
    unfold binomialExpectedRevenue
    have hmul : (1 / 8 : ℝ) * v2 ≤
        (∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k) * v2 :=
      mul_le_mul_of_nonneg_right hcoeff hv2_nonneg
    rw [Finset.sum_mul] at hmul
    exact hmul.trans (by simpa only [mul_assoc] using hsum)
  rcases (show N = 2 ∨ N = 3 ∨ 4 ≤ N by omega) with rfl | rfl | hN4
  · simp [Finset.sum_range_succ, r]; norm_num
  · simp [Finset.sum_range_succ, r]; norm_num
  · have hpair : ∀ k ∈ Finset.range (N + 1),
        ((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤ r k + r (N - k) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hden_pos : (0 : ℝ) < (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        have : 0 < N := by omega
        have : 0 < N - 1 := by omega
        positivity
      wlog hkm : k ≤ N - k generalizing k
      · have hsym := this (N - k) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
        have hsub : N - (N - k) = k := by omega
        rw [hsub, Nat.mul_comm, add_comm] at hsym
        exact hsym
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [zero_mul, Nat.cast_zero, zero_div]
        exact add_nonneg (hr_nonneg 0) (hr_nonneg N)
      · set m := N - k
        have hm1 : 1 ≤ m := by omega
        have hmN : m < N := by omega
        have hkN' : k < N := by omega
        have hrm : r m =
            (min ((m * (m - 1) : ℕ) : ℝ) (((m - 1) * (N - m + 1) : ℕ) : ℝ)) /
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
          simp [r, show m ≠ 0 by omega, hmN]
        have hrk : r k =
            (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
          simp [r, show k ≠ 0 by omega, hkN']
        by_cases hgap : k + 2 ≤ m
        · have h1 : ((k * m : ℕ) : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast (show k * m ≤ m * (m - 1) by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m (by omega))
          have h2 : ((k * m : ℕ) : ℝ) ≤ (((m - 1) * (N - m + 1) : ℕ) : ℝ) := by
            have : k * m ≤ (m - 1) * (k + 1) := by zify [hm1]; nlinarith
            exact_mod_cast (this.trans (by rw [show N - m + 1 = k + 1 by omega]))
          have hrm_ge : ((k * m : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤ r m := by
            rw [hrm]
            exact div_le_div_of_nonneg_right (le_min h1 h2) hden_pos.le
          linarith [hr_nonneg k]
        · have hk2 : 2 ≤ k := by omega
          have hrk_eq : r k = ((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
            rw [hrk, min_eq_left]
            exact_mod_cast (show k * (k - 1) ≤ (k - 1) * (N - k + 1) by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (k - 1) (by omega))
          have hrm_eq : r m = ((m * (m - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
            rw [hrm, min_eq_left]
            exact_mod_cast (show m * (m - 1) ≤ (m - 1) * (N - m + 1) by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (m - 1) (by omega))
          rw [hrk_eq, hrm_eq, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have hnat : k * m ≤ k * (k - 1) + m * (m - 1) := by
            zify [hkpos, hm1]; nlinarith
          exact_mod_cast hnat
    have hsym_sum :
        ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r (N - k) =
          ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k := by
      have href := Finset.sum_range_reflect
        (fun k => ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k) (N + 1)
      rw [← href]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : N + 1 - 1 - k = N - k := by omega
      rw [hsub, Nat.choose_symm hkN]
    have hdouble :
        (1 / 4 : ℝ) ≤
          2 * ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k := by
      have h2sum :
          2 * ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * r k =
            ∑ k ∈ Finset.range (N + 1),
              ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * (r k + r (N - k)) := by
        rw [two_mul]
        conv_lhs => rhs; rw [← hsym_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h2sum]
      have hsum_pair :
          ∑ k ∈ Finset.range (N + 1),
              ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
                (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) ≤
            ∑ k ∈ Finset.range (N + 1),
              ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * (r k + r (N - k)) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hpair k hk) (by positivity)
      exact (sum_binomial_quad_eq_quarter hN2).symm.trans_le hsum_pair
    linarith

end RandomOrdering

end Cslib.GameTheory.OnlineMechanism
