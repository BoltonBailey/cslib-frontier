/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.GameTheory.Mechanism.PriorityOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adaptive limited-supply online secretary auction (`Auction 3`): mechanism and truthfulness

Defines the straw-man fixed-cutoff secretary auction (`naiveSecretaryPolicy`,
`naiveSecretaryMechanism`) and Parkes's adaptive limited-supply secretary auction `Auction 3`
(`secretaryPolicy`, `secretaryMechanism`, `auction3Cutoff`) ([Parkes2007], §16.3.3, pp. 424–426),
together with Example 16.20 (`naiveSecretary_not_isDSIC`) and Theorem 16.21
(`secretaryMechanism_isDSICNoEarlyArrival`, causality, single-unit feasibility, Transition and
Accepting outcome characterizations, IR, NPT, loser-zero, monotonicity, and critical payments).

## Main definitions

* `naiveSecretaryPolicy`, `naiveSecretaryMechanism`: straw-man fixed-cutoff secretary auction.
* `secretaryPolicy`, `secretaryMechanism`, `auction3Cutoff`: `Auction 3` and `⌊N / e⌋` cutoff.

## Main results

* `naiveSecretary_not_isDSIC`: **Example 16.20** of [Parkes2007] (p. 426).
* `secretaryPolicy_isCausal`, `secretaryPolicy_atMostOne`, `secretaryPolicy_isMonotone`,
  `secretaryMechanism_transition_outcome`, `secretaryMechanism_accepting_outcome`,
  `secretaryMechanism_payment_eq_criticalPayment`, `secretaryMechanism_isIR`,
  `secretaryMechanism_isNPT`, `secretaryMechanism_isLoserZero`,
  `secretaryMechanism_isDSICNoEarlyArrival`: **Theorem 16.21** of [Parkes2007] (p. 426).

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
-/

public section

namespace Cslib.GameTheory.OnlineMechanism

/-! ### Common Learning-Phase and Single-Winner Helpers -/

section PriorityHelpers

variable {ι β : Type*} [LinearOrder ι] [LinearOrder β] {T : ℕ}

private noncomputable def beatsMax (s : ι → β) {S : Finset ι} (hS : S.Nonempty) : ι :=
  Classical.choose (PriorityOrder.exists_beats_max s hS)

private theorem beatsMax_mem {s : ι → β} {S : Finset ι} (hS : S.Nonempty) :
    beatsMax s hS ∈ S :=
  (Classical.choose_spec (PriorityOrder.exists_beats_max s hS)).1

private theorem beatsMax_beats {s : ι → β} {S : Finset ι} (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) (hne : j ≠ beatsMax s hS) : PriorityOrder.Beats s (beatsMax s hS) j :=
  (Classical.choose_spec (PriorityOrder.exists_beats_max s hS)).2 j hj hne

private theorem beatsMax_eq_of_beats {s : ι → β} {S : Finset ι} (hS : S.Nonempty)
    {w : ι} (hw : w ∈ S) (hb : ∀ j ∈ S, j ≠ w → PriorityOrder.Beats s w j) :
    beatsMax s hS = w :=
  by_contra fun hne =>
    PriorityOrder.beats_asymm (beatsMax_beats hS hw (Ne.symm hne)) (hb _ (beatsMax_mem hS) hne)

private theorem le_beatsMax (s : ι → β) {S : Finset ι} (hS : S.Nonempty) {j : ι} (hj : j ∈ S) :
    s j ≤ s (beatsMax s hS) :=
  (eq_or_ne j (beatsMax s hS)).elim (fun h => h ▸ le_rfl) fun hne =>
    PriorityOrder.le_of_beats (beatsMax_beats hS hj hne)

private noncomputable abbrev topVal (θ : ι → AgentType (Fin T)) {S : Finset ι}
    (hS : S.Nonempty) : ι :=
  beatsMax (fun k => (θ k).value) hS

private noncomputable abbrev firstArr (θ : ι → AgentType (Fin T)) {Q : Finset ι}
    (hQ : Q.Nonempty) : ι :=
  beatsMax (fun k => OrderDual.toDual (θ k).arrival) hQ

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

end PriorityHelpers

section ArrivalHelpers

variable {ι : Type*} [Fintype ι] {T : ℕ}

private abbrev arrivedBy (θ : ι → AgentType (Fin T)) (t : Fin T) : Finset ι :=
  Finset.univ.filter fun j => (θ j).arrival ≤ t

private theorem mem_arrivedBy {θ : ι → AgentType (Fin T)} {t : Fin T} {j : ι} :
    j ∈ arrivedBy θ t ↔ (θ j).arrival ≤ t := by
  simp [arrivedBy]

private abbrev transitionSet (k : ℕ) (θ : ι → AgentType (Fin T)) : Finset (Fin T) :=
  Finset.univ.filter fun t => k ≤ (arrivedBy θ t).card

private theorem mem_transitionSet {k : ℕ} {θ : ι → AgentType (Fin T)} {t : Fin T} :
    t ∈ transitionSet k θ ↔ k ≤ (arrivedBy θ t).card := by
  simp [transitionSet]

private theorem arrivedBy_nonempty_of_transition {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty) :
    (arrivedBy θ ((transitionSet k θ).min' htr)).Nonempty :=
  Finset.card_pos.mp (hk.trans (mem_transitionSet.mp (Finset.min'_mem _ htr)))

private theorem arrivedBy_eq_of_agree {θ θ' : ι → AgentType (Fin T)} {t s : Fin T} (hst : s ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    arrivedBy θ s = arrivedBy θ' s := by
  ext j
  simp only [mem_arrivedBy]
  exact ⟨fun h => (hagree j (.inl (h.trans hst))) ▸ h,
    fun h => (hagree j (.inr (h.trans hst))).symm ▸ h⟩

private theorem transition_min_eq_of_spec {k : ℕ} {θ : ι → AgentType (Fin T)} {τ : Fin T}
    (hτ_ge : k ≤ (arrivedBy θ τ).card)
    (hτ_min : ∀ t < τ, (arrivedBy θ t).card < k) :
    ∃ htr : (transitionSet k θ).Nonempty, (transitionSet k θ).min' htr = τ := by
  have hmem : τ ∈ transitionSet k θ := mem_transitionSet.mpr hτ_ge
  refine ⟨⟨τ, hmem⟩, le_antisymm (Finset.min'_le _ τ hmem) ?_⟩
  by_contra hlt
  have hge := mem_transitionSet.mp (Finset.min'_mem _ ⟨τ, hmem⟩)
  have := hτ_min _ (not_le.mp hlt)
  omega

private theorem transition_topVal_of_spec [LinearOrder ι] {k : ℕ}
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar : ι}
    (hτ_ge : k ≤ (arrivedBy θ τ).card) (hτ_min : ∀ t < τ, (arrivedBy θ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j)) :
    ∃ (htr : (transitionSet k θ).Nonempty) (hS : (arrivedBy θ τ).Nonempty),
      (transitionSet k θ).min' htr = τ ∧ topVal θ hS = wStar := by
  obtain ⟨htr, hτ_eq⟩ := transition_min_eq_of_spec hτ_ge hτ_min
  have hS : (arrivedBy θ τ).Nonempty := ⟨wStar, mem_arrivedBy.mpr hw_arr⟩
  exact ⟨htr, hS, hτ_eq,
    beatsMax_eq_of_beats hS (mem_arrivedBy.mpr hw_arr) fun j hj => hw_top j (mem_arrivedBy.mp hj)⟩

end ArrivalHelpers

section SingleWinner

variable {ι : Type*} [DecidableEq ι] {T : ℕ}

private noncomputable def singleWinnerPolicy
    (out : (ι → AgentType (Fin T)) → Option (ι × Fin T × ℝ))
    (hwin : ∀ θ w t pay, out θ = some (w, t, pay) → (θ w).InWindow t) : Policy ι (Fin T) where
  alloc θ i :=
    match out θ with
    | some (w, t, _) => if i = w then some t else none
    | none => none
  alloc_in_window θ i t ht := by
    cases ho : out θ with
    | none => simp [ho] at ht
    | some val =>
      rcases val with ⟨w, s, pay⟩
      simp only [ho] at ht
      split_ifs at ht with hi
      subst hi
      cases ht
      exact hwin θ i t pay ho

private noncomputable def singleWinnerMechanism
    (out : (ι → AgentType (Fin T)) → Option (ι × Fin T × ℝ))
    (hwin : ∀ θ w t pay, out θ = some (w, t, pay) → (θ w).InWindow t) : Mechanism ι (Fin T) where
  policy := singleWinnerPolicy out hwin
  payment θ i :=
    match out θ with
    | some (w, _, pay) => if i = w then pay else 0
    | none => 0

private theorem singleWinnerPolicy_alloc_eq_some_iff
    {out : (ι → AgentType (Fin T)) → Option (ι × Fin T × ℝ)}
    {hwin : ∀ θ w t pay, out θ = some (w, t, pay) → (θ w).InWindow t}
    {θ : ι → AgentType (Fin T)} {i : ι} {t : Fin T} :
    (singleWinnerPolicy out hwin).alloc θ i = some t ↔ ∃ pay, out θ = some (i, t, pay) := by
  simp only [singleWinnerPolicy]
  cases ho : out θ with
  | none => simp
  | some val =>
    rcases val with ⟨w, s, pay⟩
    by_cases hi : i = w <;> simp [hi, eq_comm]

private theorem singleWinner_spec_of_outcome
    {out : (ι → AgentType (Fin T)) → Option (ι × Fin T × ℝ)}
    {hwin : ∀ θ w t pay, out θ = some (w, t, pay) → (θ w).InWindow t}
    {θ : ι → AgentType (Fin T)} {w : ι} {t : Fin T} {pay : ℝ} (ho : out θ = some (w, t, pay)) :
    (singleWinnerPolicy out hwin).alloc θ w = some t ∧
    (singleWinnerMechanism out hwin).payment θ w = pay ∧
    (∀ i, i ≠ w → (singleWinnerPolicy out hwin).alloc θ i = none ∧
      (singleWinnerMechanism out hwin).payment θ i = 0) :=
  ⟨by simp [singleWinnerPolicy, ho], by simp [singleWinnerMechanism, ho],
    fun i hi => by simp [singleWinnerPolicy, singleWinnerMechanism, ho, hi]⟩

end SingleWinner

/-! ### Naive Fixed-Cutoff Secretary Auction & Example 16.20 -/

section NaiveSecretary

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

private noncomputable def naiveOutcome (k : ℕ) (θ : ι → AgentType (Fin T)) :
    Option (ι × Fin T × ℝ) :=
  open Classical in
  if hk : 1 ≤ k then
    if htr : (transitionSet k θ).Nonempty then
      let τ := (transitionSet k θ).min' htr
      let p := (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value
      let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value
      if hQ : Q.Nonempty then
        let w := firstArr θ hQ
        some (w, (θ w).arrival, p)
      else none
    else none
  else none

private theorem naiveOutcome_inWindow {k : ℕ} (θ : ι → AgentType (Fin T)) (w : ι) (t : Fin T)
    (pay : ℝ) (ho : naiveOutcome k θ = some (w, t, pay)) : (θ w).InWindow t := by
  classical
  unfold naiveOutcome at ho
  dsimp only at ho
  split_ifs at ho
  rcases Option.some.inj ho with ⟨rfl, rfl, rfl⟩
  exact ⟨le_rfl, (θ _).arrival_le_departure⟩

/-- Straw-man fixed-cutoff secretary allocation policy ([Parkes2007], §16.3.3, pp. 425–426):
observe all bids arriving by the transition period `τ` (when `k ≥ 1` bids have arrived), set
`p = max_{j ∈ arrivedBy θ τ} vⱼ`, and allocate at arrival to the earliest agent arriving strictly
after `τ` with value strictly greater than `p` (breaking ties by smallest index). -/
noncomputable def naiveSecretaryPolicy (k : ℕ) : Policy ι (Fin T) :=
  singleWinnerPolicy (naiveOutcome k) (naiveOutcome_inWindow (k := k))

/-- Straw-man fixed-cutoff secretary auction ([Parkes2007], §16.3.3, pp. 425–426): pairs
`naiveSecretaryPolicy k` with charging the winner the learning-phase maximum `p`. -/
noncomputable def naiveSecretaryMechanism (k : ℕ) : Mechanism ι (Fin T) :=
  singleWinnerMechanism (naiveOutcome k) (naiveOutcome_inWindow (k := k))

private theorem naiveSecretary_eval_of_spec {k : ℕ} (hk : 1 ≤ k) {θ : ι → AgentType (Fin T)}
    {τ : Fin T} {wStar w : ι} (hτ_ge : k ≤ (arrivedBy θ τ).card)
    (hτ_min : ∀ t < τ, (arrivedBy θ t).card < k) (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (hw_after : τ < (θ w).arrival) (hw_val : (θ wStar).value < (θ w).value)
    (hw_first : ∀ j, τ < (θ j).arrival → (θ wStar).value < (θ j).value → j ≠ w →
      (θ w).arrival < (θ j).arrival ∨ ((θ w).arrival = (θ j).arrival ∧ w < j)) :
    (naiveSecretaryPolicy k).alloc θ w = some (θ w).arrival ∧
    (naiveSecretaryMechanism k).payment θ w = (θ wStar).value ∧
    (∀ i, i ≠ w → (naiveSecretaryPolicy k).alloc θ i = none ∧
      (naiveSecretaryMechanism k).payment θ i = 0) := by
  classical
  obtain ⟨htr, _, hτ, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hwQ : w ∈ Finset.univ.filter fun j => τ < (θ j).arrival ∧ (θ wStar).value < (θ j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_after, hw_val⟩
  have hQ : (Finset.univ.filter fun j =>
      τ < (θ j).arrival ∧ (θ wStar).value < (θ j).value).Nonempty := ⟨w, hwQ⟩
  have hfa : firstArr θ hQ = w := beatsMax_eq_of_beats hQ hwQ fun j hj hne => by
    obtain ⟨hja, hjv⟩ := (Finset.mem_filter.mp hj).2
    exact (hw_first j hja hjv hne).imp id fun ⟨heq, hlt⟩ => ⟨heq.symm, hlt⟩
  exact singleWinner_spec_of_outcome (by
    unfold naiveOutcome
    rw [dite_eq_left hk, dite_eq_left htr]
    subst hτ
    simp only [htop, dite_eq_left hQ, hfa])

/-- **Example 16.20** of [Parkes2007] (p. 426): with `N = 6` agents and cutoff `⌊6 / e⌋ = 2`,
the naive fixed-cutoff secretary auction is not DSIC even under no early-arrival and no
late-departure misreports. On types `(1, 7, 6), (3, 7, 2), (4, 8, 4), (6, 7, 8)` (plus two later
agents), agent `0` loses truthfully (utility `0`, while agent `3` wins at `6` for price `6`),
whereas delaying arrival to `(5, 7, 6)` lets agent `0` win at period `5` for price `4`
(utility `2 > 0`). -/
theorem naiveSecretary_not_isDSIC :
    ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 ∧
    ¬ (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSIC := by
  have hfloor : ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 := by
    have hlo := Real.exp_one_gt_d9
    have hhi := Real.exp_one_lt_d9
    have hepos := Real.exp_pos 1
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨(le_div_iff₀ hepos).mpr ?_,
      (div_lt_iff₀ hepos).mpr ?_⟩ <;> norm_num <;> linarith
  refine ⟨hfloor, fun hdsic => ?_⟩
  let θ_true : Fin 6 → AgentType (Fin 10) :=
    ![⟨1, 7, 6, by decide, by norm_num⟩, ⟨3, 7, 2, by decide, by norm_num⟩,
      ⟨4, 8, 4, by decide, by norm_num⟩, ⟨6, 7, 8, by decide, by norm_num⟩,
      ⟨8, 9, 1, by decide, by norm_num⟩, ⟨9, 9, 1, by decide, by norm_num⟩]
  let θ_delay : Fin 6 → AgentType (Fin 10) :=
    Function.update θ_true 0 ⟨5, 7, 6, by decide, by norm_num⟩
  obtain ⟨_, _, htrue_other⟩ :=
    naiveSecretary_eval_of_spec (k := 2) (by decide) (θ := θ_true) (τ := 3) (wStar := 0) (w := 3)
      (by decide) (by decide) (by decide)
      (fun j hj hne => by
        fin_cases j <;> simp_all [θ_true]
        norm_num)
      (by decide) (by norm_num [θ_true])
      (fun j hja hjv hne => by
        fin_cases j <;> simp_all [θ_true]
        norm_num at hjv)
  obtain ⟨halloc_del_0, hpay_del_0, _⟩ :=
    naiveSecretary_eval_of_spec (k := 2) (by decide) (θ := θ_delay) (τ := 4) (wStar := 2) (w := 0)
      (by decide) (by decide) (by decide)
      (fun j hj hne => by
        fin_cases j <;> simp_all [θ_delay, θ_true]
        norm_num)
      (by decide) (by norm_num [θ_delay, θ_true])
      (fun j hja hjv hne => by
        fin_cases j <;> simp_all [θ_delay, θ_true])
  obtain ⟨halloc_true_0, hpay_true_0⟩ := htrue_other 0 (by decide)
  have hle := hdsic 0 θ_delay (θ_true 0) (by simp [θ_true, θ_delay, AgentType.IsValidMisreport])
  rw [show Function.update θ_delay 0 (θ_true 0) = θ_true by simp [θ_delay]] at hle
  have hpol : (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).policy =
      naiveSecretaryPolicy 2 := rfl
  have hu_true : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_true = 0 := by
    simp [Mechanism.utility, hpol, halloc_true_0, hpay_true_0]
  have hu_del : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_delay = 2 := by
    simp only [Mechanism.utility, hpol, halloc_del_0, hpay_del_0, θ_delay, Function.update_self]
    rw [AgentType.realizedValue_some_of_inWindow (by simp [θ_true, AgentType.InWindow])]
    norm_num [θ_true]
  linarith

end NaiveSecretary

/-! ### Adaptive Limited-Supply Secretary Auction (`Auction 3`, Theorem 16.21) -/

section Auction3

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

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
  dsimp only at ho
  split_ifs at ho with hk htr hpres hQ
  · rcases Option.some.inj ho with ⟨rfl, rfl, rfl⟩
    exact ⟨hk, htr, Or.inl ⟨rfl, rfl, hpres, rfl⟩⟩
  · rcases Option.some.inj ho with ⟨rfl, rfl, rfl⟩
    exact ⟨hk, htr, Or.inr ⟨hpres, hQ, rfl, rfl, rfl⟩⟩

private theorem auction3Outcome_bounds {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    (θ w).InWindow t ∧ 0 ≤ pay ∧ pay ≤ (θ w).value := by
  obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
  rcases hcase with ⟨rfl, rfl, hpres, rfl⟩ | ⟨_, hQ, rfl, rfl, rfl⟩
  · exact ⟨⟨mem_arrivedBy.mp (beatsMax_mem _), hpres⟩, maxOtherVal_nonneg _ _ _,
      (maxOtherVal_le_iff (θ _).value_nonneg).mpr fun _ hj _ =>
        le_beatsMax (fun x => (θ x).value) _ hj⟩
  · exact ⟨⟨le_rfl, (θ _).arrival_le_departure⟩,
      (θ _).value_nonneg, (Finset.mem_filter.mp (beatsMax_mem hQ)).2.2⟩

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
noncomputable def secretaryPolicy (k : ℕ) : Policy ι (Fin T) :=
  singleWinnerPolicy (auction3Outcome k) fun _ _ _ _ ho => (auction3Outcome_bounds ho).1

/-- **Auction 3** ([Parkes2007], §16.3.3, p. 426) with learning cutoff `k`: pairs
`secretaryPolicy k` with payment `q = max_{j ∈ S \ {w*}} vⱼ` on a transition win and payment
`p = v_{w*}` on an accepting-phase win. -/
noncomputable def secretaryMechanism (k : ℕ) : Mechanism ι (Fin T) :=
  singleWinnerMechanism (auction3Outcome k) fun _ _ _ _ ho => (auction3Outcome_bounds ho).1

/-- Standard `⌊N / e⌋` learning cutoff for `Auction 3` ([Parkes2007], §16.3.3, p. 426). -/
@[expose] noncomputable def auction3Cutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / Real.exp 1⌋₊

private theorem utility_of_auction3Outcome {k : ℕ} {θ : ι → AgentType (Fin T)}
    {i : ι} {t : Fin T} {pay : ℝ} {θ_true : AgentType (Fin T)}
    (ho : auction3Outcome k θ = some (i, t, pay)) (hin : θ_true.InWindow t) :
    (secretaryMechanism k).utility i θ_true θ = θ_true.value - pay := by
  have hspec := singleWinner_spec_of_outcome
    (hwin := fun _ _ _ _ h => (auction3Outcome_bounds h).1) ho
  have ha : (secretaryPolicy k).alloc θ i = some t := hspec.1
  have hp : (secretaryMechanism k).payment θ i = pay := hspec.2.1
  rw [Mechanism.utility, show (secretaryMechanism k).policy = secretaryPolicy k from rfl,
    ha, hp, AgentType.realizedValue_some_of_inWindow hin]

/-- At most one agent is allocated under `secretaryPolicy k`. -/
theorem secretaryPolicy_atMostOne (k : ℕ) (θ : ι → AgentType (Fin T))
    {i j : ι} {t₁ t₂ : Fin T}
    (hi : (secretaryPolicy k).alloc θ i = some t₁)
    (hj : (secretaryPolicy k).alloc θ j = some t₂) : i = j := by
  obtain ⟨_, h₁⟩ := singleWinnerPolicy_alloc_eq_some_iff.mp hi
  obtain ⟨_, h₂⟩ := singleWinnerPolicy_alloc_eq_some_iff.mp hj
  exact (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).1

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
  obtain ⟨htr, hS, hτ_eq, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hq_eq : maxOtherVal θ (arrivedBy θ τ) wStar = q := le_antisymm
    ((maxOtherVal_le_iff hq_nonneg).mpr fun j hj => hq_ub j (mem_arrivedBy.mp hj))
    (hq_lb.elim (fun ⟨_, hj, hne, hjeq⟩ => hjeq ▸ value_le_maxOtherVal (mem_arrivedBy.mpr hj) hne)
      fun h => h ▸ maxOtherVal_nonneg _ _ _)
  exact singleWinner_spec_of_outcome
    (hq_eq ▸ auction3Outcome_eq_some_transition hk htr hτ_eq hS htop hpres)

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
  have hfa : firstArr θ hQ = w := beatsMax_eq_of_beats hQ hwQ fun j hj hne => by
    obtain ⟨hja, hjv⟩ := (Finset.mem_filter.mp hj).2
    exact (hw_first j hja hjv hne).imp id fun ⟨heq, hlt⟩ => ⟨heq.symm, hlt⟩
  exact singleWinner_spec_of_outcome
    (auction3Outcome_eq_some_accepting hk htr hτ_eq hS htop habs hQ hfa)

private theorem transition_invariance_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (hτt : (transitionSet k θ).min' htr ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    let τ := (transitionSet k θ).min' htr
    let hS := arrivedBy_nonempty_of_transition hk htr
    let wStar := topVal θ hS
    ∃ (htr' : (transitionSet k θ').Nonempty) (hS' : (arrivedBy θ' τ).Nonempty),
      (transitionSet k θ').min' htr' = τ ∧ arrivedBy θ' τ = arrivedBy θ τ ∧
      topVal θ' hS' = wStar ∧ θ wStar = θ' wStar := by
  intro τ hS wStar
  have hSeq : arrivedBy θ' τ = arrivedBy θ τ := (arrivedBy_eq_of_agree hτt hagree).symm
  obtain ⟨htr', hτ'⟩ := transition_min_eq_of_spec
    (hSeq.symm ▸ mem_transitionSet.mp (Finset.min'_mem _ htr)) fun s hs => by
      rw [← arrivedBy_eq_of_agree (hs.le.trans hτt) hagree]
      exact lt_of_not_ge fun hge =>
        not_le_of_gt hs (Finset.min'_le _ s (mem_transitionSet.mpr hge))
  have hS' : (arrivedBy θ' τ).Nonempty := hSeq.symm ▸ hS
  have hwEq : θ wStar = θ' wStar :=
    hagree wStar (.inl ((mem_arrivedBy.mp (beatsMax_mem hS)).trans hτt))
  have htop' : topVal θ' hS' = wStar :=
    beatsMax_eq_of_beats hS' (hSeq.symm ▸ beatsMax_mem hS) fun j hj hne => by
      have hjS : j ∈ arrivedBy θ τ := hSeq ▸ hj
      have hjeq := hagree j (.inl ((mem_arrivedBy.mp hjS).trans hτt))
      simpa only [PriorityOrder.Beats, hjeq, hwEq, wStar] using beatsMax_beats hS hjS hne
  exact ⟨htr', hS', hτ', hSeq, htop', hwEq⟩

private theorem auction3Outcome_accepting_of_agree {k : ℕ} {θ θ' : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (habs : ¬ (transitionSet k θ).min' htr ≤
      (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).departure)
    (hagree : ∀ j, (θ j).arrival ≤ (transitionSet k θ).min' htr ∨
        (θ' j).arrival ≤ (transitionSet k θ).min' htr → θ j = θ' j)
    {w : ι} (hτw : (transitionSet k θ).min' htr < (θ' w).arrival)
    (hvw : (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ' w).value)
    (hbefore : ∀ j, (transitionSet k θ).min' htr < (θ' j).arrival →
      (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ' j).value →
      j ≠ w → PriorityOrder.Beats (fun x => OrderDual.toDual (θ' x).arrival) w j) :
    auction3Outcome k θ' =
      some (w, (θ' w).arrival, (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value) := by
  classical
  obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ := transition_invariance_of_agree hk htr le_rfl hagree
  set τ := (transitionSet k θ).min' htr
  set wStar := topVal θ (arrivedBy_nonempty_of_transition hk htr)
  have hwQ' : w ∈ Finset.univ.filter fun j =>
      τ < (θ' j).arrival ∧ (θ' wStar).value ≤ (θ' j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτw, hwEq ▸ hvw⟩
  have hQ' : (Finset.univ.filter fun j =>
      τ < (θ' j).arrival ∧ (θ' wStar).value ≤ (θ' j).value).Nonempty := ⟨w, hwQ'⟩
  have hfa' : firstArr θ' hQ' = w := beatsMax_eq_of_beats hQ' hwQ' fun j hj hne => by
    obtain ⟨hja, hjv⟩ := (Finset.mem_filter.mp hj).2
    exact hbefore j hja (hwEq ▸ hjv) hne
  simpa only [← hwEq] using auction3Outcome_eq_some_accepting hk htr' hτ' hS' htop'
    (hwEq ▸ habs) hQ' hfa'

private theorem secretaryPolicy_alloc_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) {i : ι}
    (h : (secretaryPolicy k).alloc θ i = some t) :
    (secretaryPolicy k).alloc θ' i = some t := by
  classical
  obtain ⟨pay, hout⟩ := singleWinnerPolicy_alloc_eq_some_iff.mp h
  obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases hout
  rcases hcase with ⟨rfl, rfl, hpres, _⟩ | ⟨habs, hQ, rfl, ht_eq, _⟩
  · obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ := transition_invariance_of_agree hk htr le_rfl hagree
    exact (singleWinner_spec_of_outcome (hwin := fun _ _ _ _ h => (auction3Outcome_bounds h).1)
      (auction3Outcome_eq_some_transition hk htr' hτ' hS' htop' (hwEq ▸ hpres))).1
  · have hiQ := (Finset.mem_filter.mp
      (beatsMax_mem (s := fun x => OrderDual.toDual (θ x).arrival) hQ)).2
    have hτlt : (transitionSet k θ).min' htr < t := ht_eq ▸ hiQ.1
    have hieq : θ (firstArr θ hQ) = θ' (firstArr θ hQ) := hagree _ (.inl ht_eq.symm.le)
    have hout' := auction3Outcome_accepting_of_agree hk htr habs
      (fun j hj => hagree j (hj.imp (fun h => h.trans hτlt.le) fun h => h.trans hτlt.le))
      (hieq ▸ hiQ.1) (hieq ▸ hiQ.2) fun j hja hjv hne => by
        rcases lt_or_ge t (θ' j).arrival with hgt | hle
        · exact Or.inl (OrderDual.toDual_lt_toDual.2 (hieq ▸ ht_eq ▸ hgt))
        · have hjeq := hagree j (.inr hle)
          have hjQ : j ∈ Finset.univ.filter fun x =>
              (transitionSet k θ).min' htr < (θ x).arrival ∧
                (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ x).value :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq ▸ hja, hjeq ▸ hjv⟩
          simpa only [PriorityOrder.Beats, hieq, hjeq] using
            beatsMax_beats (s := fun x => OrderDual.toDual (θ x).arrival) hQ hjQ hne
    have hres : (secretaryPolicy k).alloc θ' (firstArr θ hQ) = some (θ' (firstArr θ hQ)).arrival :=
      (singleWinner_spec_of_outcome (hwin := fun _ _ _ _ h => (auction3Outcome_bounds h).1) hout').1
    rwa [← hieq, ← ht_eq] at hres

/-- `Auction 3` is online-causal: allocations at period `t` depend only on bids arrived by `t`. -/
theorem secretaryPolicy_isCausal (k : ℕ) : (secretaryPolicy (ι := ι) (T := T) k).IsCausal :=
  fun _ _ _ hagree _ =>
    ⟨secretaryPolicy_alloc_of_agree hagree,
      secretaryPolicy_alloc_of_agree fun j hj => (hagree j hj.symm).symm⟩

/-- `Auction 3` has no positive transfers (`0 ≤ payment`). -/
theorem secretaryMechanism_isNPT (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsNPT := by
  intro i θ
  simp only [secretaryMechanism, singleWinnerMechanism]
  cases ho : auction3Outcome k θ with
  | none => exact le_rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    dsimp only
    split_ifs
    · exact (auction3Outcome_bounds ho).2.1
    · exact le_rfl

/-- `Auction 3` charges unallocated agents `0`. -/
theorem secretaryMechanism_isLoserZero (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsLoserZero := by
  intro i θ hnone
  simp only [secretaryMechanism, singleWinnerMechanism, singleWinnerPolicy] at hnone ⊢
  cases ho : auction3Outcome k θ with
  | none => rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    simp only [ho] at hnone ⊢
    by_cases hi : i = w <;> simp [hi] at hnone ⊢

/-- `Auction 3` is ex-post individually rational. -/
theorem secretaryMechanism_isIR (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsIR := by
  intro i θ
  cases h : (secretaryPolicy k).alloc θ i with
  | none =>
    rw [Mechanism.utility_of_alloc_none _ h, secretaryMechanism_isLoserZero k i θ h, neg_zero]
  | some t =>
    obtain ⟨pay, ho⟩ := singleWinnerPolicy_alloc_eq_some_iff.mp h
    rw [utility_of_auction3Outcome ho (auction3Outcome_bounds ho).1]
    linarith [(auction3Outcome_bounds ho).2.2]

private theorem utility_ge_of_transition_bound {k : ℕ} {θ : ι → AgentType (Fin T)} {i : ι}
    {θ_true : AgentType (Fin T)} {p : ℝ} (ha : θ_true.arrival ≤ (θ i).arrival)
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (ha_le_τ : θ_true.arrival ≤ (transitionSet k θ).min' htr)
    (hτ_le_d : (transitionSet k θ).min' htr ≤ θ_true.departure)
    (hbound : ∀ j ∈ arrivedBy θ ((transitionSet k θ).min' htr), j ≠ i → (θ j).value ≤ p)
    (hp : 0 ≤ p) :
    θ_true.value - p ≤ (secretaryMechanism k).utility i θ_true (Function.update θ i θ_true) := by
  set θ_t := Function.update θ i θ_true
  set τ := (transitionSet k θ).min' htr
  have hir : 0 ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    simpa only [θ_t, Function.update_self] using secretaryMechanism_isIR (ι := ι) (T := T) k i θ_t
  have hmem : τ ∈ transitionSet k θ_t := mem_transitionSet.mpr <|
    (mem_transitionSet.mp (Finset.min'_mem _ htr)).trans <| Finset.card_le_card fun j hj =>
      mem_arrivedBy.mpr <| by
        rcases eq_or_ne j i with rfl | hne
        · simpa only [θ_t, Function.update_self] using ha.trans (mem_arrivedBy.mp hj)
        · simpa only [θ_t, Function.update_of_ne hne] using mem_arrivedBy.mp hj
  have htr' : (transitionSet k θ_t).Nonempty := ⟨τ, hmem⟩
  set τ' := (transitionSet k θ_t).min' htr'
  have hτ'_le : τ' ≤ τ := Finset.min'_le _ τ hmem
  have ha_le_τ' : θ_true.arrival ≤ τ' := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hmem' : τ' ∈ transitionSet k θ := mem_transitionSet.mpr <|
      (mem_transitionSet.mp (Finset.min'_mem _ htr')).trans <| Finset.card_le_card fun j hj =>
        mem_arrivedBy.mpr <| by
          rcases eq_or_ne j i with rfl | hne
          · exact absurd (by simpa only [θ_t, Function.update_self] using mem_arrivedBy.mp hj)
              (not_le_of_gt hlt')
          · simpa only [θ_t, Function.update_of_ne hne] using mem_arrivedBy.mp hj
    exact not_le_of_gt ((Finset.min'_le _ τ' hmem').trans_lt hlt') ha_le_τ
  have hq_le : maxOtherVal θ_t (arrivedBy θ_t τ') i ≤ p :=
    (maxOtherVal_le_iff hp).mpr fun j hj hne => by
      simpa only [θ_t, Function.update_of_ne hne] using hbound j (mem_arrivedBy.mpr
        (by simpa only [θ_t, Function.update_of_ne hne] using
          (mem_arrivedBy.mp hj).trans hτ'_le)) hne
  rcases le_or_gt θ_true.value (maxOtherVal θ_t (arrivedBy θ_t τ') i) with _ | hv_gt
  · linarith
  · have htop' : topVal θ_t (arrivedBy_nonempty_of_transition hk htr') = i :=
      beatsMax_eq_of_beats _ (mem_arrivedBy.mpr (by simpa only [θ_t, Function.update_self]))
        fun j hj hne => Or.inl (by simpa only [θ_t, Function.update_self] using
          (value_le_maxOtherVal hj hne).trans_lt hv_gt)
    have hout' := auction3Outcome_eq_some_transition hk htr' rfl
      (arrivedBy_nonempty_of_transition hk htr') htop'
      (by simpa only [θ_t, Function.update_self] using hτ'_le.trans hτ_le_d)
    rw [utility_of_auction3Outcome hout' ⟨ha_le_τ', hτ'_le.trans hτ_le_d⟩]
    linarith

/-- **Theorem 16.21** of [Parkes2007] (p. 426): for every cutoff `k`, `Auction 3` is strongly
truthful under *no early-arrival* and *arbitrary departure* misreports (`IsDSICNoEarlyArrival`). -/
theorem secretaryMechanism_isDSICNoEarlyArrival (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsDSICNoEarlyArrival := by
  intro i θ θ_true ha
  set θ_t := Function.update θ i θ_true
  have hir_true : 0 ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    simpa only [θ_t, Function.update_self] using secretaryMechanism_isIR (ι := ι) (T := T) k i θ_t
  by_cases hall : ∃ t pay, auction3Outcome k θ = some (i, t, pay) ∧ θ_true.InWindow t
  swap
  · have hrv : θ_true.realizedValue ((secretaryPolicy k).alloc θ i) = 0 := by
      cases h : (secretaryPolicy k).alloc θ i with
      | none => rfl
      | some t =>
        obtain ⟨pay, ho⟩ := singleWinnerPolicy_alloc_eq_some_iff.mp h
        exact AgentType.realizedValue_some_of_not_inWindow fun hin => hall ⟨t, pay, ho, hin⟩
    have hpay := secretaryMechanism_isNPT k i θ
    rw [Mechanism.utility, show (secretaryMechanism k).policy = secretaryPolicy k from rfl, hrv]
    linarith
  obtain ⟨t_rep, pay_rep, ho, hin⟩ := hall
  rw [utility_of_auction3Outcome ho hin]
  obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
  set τ := (transitionSet k θ).min' htr
  set hS := arrivedBy_nonempty_of_transition hk htr
  set wStar := topVal θ hS
  rcases hcase with ⟨rfl, rfl, _, rfl⟩ | ⟨habs, hQ, rfl, ht_eq, rfl⟩
  · exact utility_ge_of_transition_bound ha hk htr (ha.trans (mem_arrivedBy.mp (beatsMax_mem hS)))
      hin.2 (fun _ hj hne => value_le_maxOtherVal hj hne) (maxOtherVal_nonneg _ _ _)
  · have hτ_lt_a : τ < (θ (firstArr θ hQ)).arrival :=
      (Finset.mem_filter.mp (beatsMax_mem (s := fun x => OrderDual.toDual (θ x).arrival) hQ)).2.1
    rcases le_or_gt θ_true.arrival τ with ha_le_τ | hτ_lt_true
    · exact utility_ge_of_transition_bound ha hk htr ha_le_τ (hτ_lt_a.le.trans (ht_eq ▸ hin.2))
        (fun _ hj _ => le_beatsMax (fun x => (θ x).value) hS hj) (θ wStar).value_nonneg
    · rcases lt_or_ge θ_true.value (θ wStar).value with _ | hv_ge
      · linarith
      · have hagree : ∀ j, (θ j).arrival ≤ τ ∨ (θ_t j).arrival ≤ τ → θ j = θ_t j := fun j hj => by
          rcases eq_or_ne j (firstArr θ hQ) with rfl | hne
          · exact absurd (hj.elim (not_le_of_gt hτ_lt_a)
              (by simpa only [θ_t, Function.update_self] using not_le_of_gt hτ_lt_true)) id
          · simp [θ_t, Function.update_of_ne hne]
        have hout' := auction3Outcome_accepting_of_agree hk htr habs hagree (w := firstArr θ hQ)
          (by simpa only [θ_t, Function.update_self] using hτ_lt_true)
          (by simpa only [θ_t, Function.update_self] using hv_ge) fun j hja hjv hne => by
            have hjQ : j ∈ Finset.univ.filter fun x =>
                τ < (θ x).arrival ∧ (θ wStar).value ≤ (θ x).value :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa only [θ_t, Function.update_of_ne hne] using And.intro hja hjv⟩
            have hb := PriorityOrder.beats_update_left
              (s := fun x => OrderDual.toDual (θ x).arrival) (v := OrderDual.toDual θ_true.arrival)
              (OrderDual.toDual_le_toDual.mpr ha)
              (beatsMax_beats (s := fun x => OrderDual.toDual (θ x).arrival) hQ hjQ hne)
            simpa only [PriorityOrder.Beats, θ_t, Function.update_self, Function.update_of_ne hne]
              using hb
        rw [utility_of_auction3Outcome hout'
          (by simpa only [θ_t, Function.update_self] using ⟨le_rfl, θ_true.arrival_le_departure⟩)]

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

end Cslib.GameTheory.OnlineMechanism
