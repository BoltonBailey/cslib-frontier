/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.FailureDetectors.AsyncRound
import CslibFrontier.Tactic.FinsetCard

/-!
# `|P| ≤ 2t` Resilience Lower Bound Under `◇P` (`IsEventuallyPerfect`)

Formalizes the partitioning impossibility step for asynchronous-round consensus under eventually
perfect failure detectors (`◇P`) after
[Chandra and Toueg, §6.3, Theorem 6.3.1, pp. 247–248][ChandraToueg1996] (part of #7503): when
`2 ≤ Fintype.card P ≤ 2 * t` and `[Nontrivial V]`, partitioning `P` into halves `A₀` and `A₁` of
size `≤ t` shows that no `FDAsyncRoundProtocol` solves `t`-resilient consensus even under `◇P`.

## Main results

* `Cslib.Distributed.FailureDetectors.not_solvesFDAsyncRoundConsensus_eventuallyPerfect`:
  `2 ≤ |P| ≤ 2t` impossibility step under `◇P`.

## References

* [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for Reliable Distributed
  Systems*][ChandraToueg1996]
-/

public section

namespace Cslib.Distributed.FailureDetectors

open Finset

/-- Prefix indistinguishability on a closed group `S : P → Prop` for `FDAsyncRoundProtocol.state`:
if `x₁` and `x₂` agree on `S`, and before subround `N` every `p` in `S` is non-crashed in both
runs, observes identical failure-detector sets, and receives messages from the exact same set of
non-crashed senders (all belonging to `S`), then `state` agrees on `S` for all `k ≤ N`. -/
private theorem fdState_eq_of_prefix {P V State Msg : Type*} [DecidableEq P]
    (π : FDAsyncRoundProtocol P V State Msg)
    {F₁ F₂ : FailurePattern P} {H₁ H₂ : DetectorHistory P}
    {tick : ℕ → ℕ} {d₁ d₂ : ℕ → P → P → Bool} {x₁ x₂ : P → V}
    {S : P → Prop} {N : ℕ}
    (hx : ∀ p, S p → x₁ p = x₂ p)
    (hstep : ∀ k < N, ∀ p, S p →
      p ∉ F₁ (tick k) ∧ p ∉ F₂ (tick k) ∧ H₁ p (tick k) = H₂ p (tick k) ∧
      ∀ q, ((q ∉ F₁ (tick k) ∧ d₁ k q p = true) ↔ (q ∉ F₂ (tick k) ∧ d₂ k q p = true)) ∧
        ((q ∉ F₂ (tick k) ∧ d₂ k q p = true) → S q)) :
    ∀ k ≤ N, ∀ p, S p →
      π.state F₁ H₁ tick d₁ x₁ k p = π.state F₂ H₂ tick d₂ x₂ k p
  | 0, _, p, hp => by simp only [FDAsyncRoundProtocol.state, hx p hp]
  | k + 1, hk, p, hp => by
    obtain ⟨hp₁, hp₂, hH, hdel⟩ := hstep k (by omega) p hp
    simp only [FDAsyncRoundProtocol.state, hp₁, hp₂, ↓reduceIte]
    have hprev := fdState_eq_of_prefix π hx hstep k (by omega) p hp
    have hinc : π.incoming F₁ tick d₁ (π.state F₁ H₁ tick d₁ x₁ k) k p =
        π.incoming F₂ tick d₂ (π.state F₂ H₂ tick d₂ x₂ k) k p := by
      funext q
      obtain ⟨hiff, hclosed⟩ := hdel q
      simp only [FDAsyncRoundProtocol.incoming]
      by_cases hq₂ : q ∉ F₂ (tick k) ∧ d₂ k q p = true
      · simp only [hiff.mpr hq₂, hq₂, not_false_eq_true, and_self, ↓reduceIte,
          fdState_eq_of_prefix π hx hstep k (by omega) q (hclosed hq₂)]
      · simp only [mt hiff.mp hq₂, hq₂, ↓reduceIte]
    rw [hprev, hH, hinc]

/-- In a partitioned `◇P` scenario where `C = univ \ A` crashes at `t = 0`, `H = fun _ _ => C`, and
all inputs equal `v`, any protocol solving `SolvesFDAsyncRoundConsensus t IsEventuallyPerfect` leads
`a ∈ A` to decide `some v` at some subround `K`. -/
private theorem isolated_half_decides {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : FDAsyncRoundProtocol P V S M} {t : ℕ}
    (hsol : π.SolvesFDAsyncRoundConsensus t
      (fun F H => F.Correct.Nonempty ∧ IsEventuallyPerfect F H))
    {A C : Finset P} (hC : ∀ p, p ∈ C ↔ p ∉ A)
    (hC_le : C.card ≤ t) (hA_quorum : Fintype.card P - t ≤ A.card)
    {a : P} (ha : a ∈ A) (partDeliver : ℕ → P → P → Bool)
    (hdel : ∀ k q p, partDeliver k q p = true ↔ (q ∈ A ↔ p ∈ A)) (v : V) :
    ∃ K, π.decision (FailurePattern.const C) (fun _ _ => C) id partDeliver (fun _ => v) K a =
      some v := by
  let F_c : FailurePattern P := FailurePattern.const C
  let H_c : DetectorHistory P := fun _ _ => C
  have hEP : IsEventuallyPerfect F_c H_c := by
    refine ⟨⟨0, fun p hp _ _ _ _ => ?_⟩, ⟨0, fun _ _ p hp _ _ => ?_⟩⟩
    · simpa only [F_c, FailurePattern.crashed_const, mem_coe] using hp
    · simpa only [F_c, H_c, FailurePattern.correct_const, Set.mem_compl_iff, mem_coe] using hp
  have hp_A {p : P} (hp : p ∈ F_c.Correct) : p ∈ A :=
    Decidable.byContradiction fun hnA => hp 0 ((hC p).mpr hnA)
  have hadm : AdmissibleFDNetwork F_c H_c t id partDeliver := by
    refine ⟨strictMono_id, fun k p hp q => ?_, fun k p hp => ?_⟩
    · by_cases hq_A : q ∈ A
      · exact Or.inl ⟨fun hq_C => ((hC q).mp hq_C) hq_A,
          (hdel k q p).mpr (iff_of_true hq_A (hp_A hp))⟩
      · exact Or.inr ((hC q).mpr hq_A)
    · have heq : (Finset.univ.filter fun q =>
          decide (q ∉ F_c (id k) ∧ partDeliver k q p = true)) = A := by
        ext q
        simp only [F_c, FailurePattern.const_apply, mem_filter, mem_univ, true_and,
          decide_eq_true_eq, hC q, Classical.not_not, hdel k q p, hp_A hp, iff_true, and_self]
      exact heq ▸ hA_quorum
  have ha_corr : a ∈ F_c.Correct := fun _ hc => ((hC a).mp hc) ha
  obtain ⟨K, hK⟩ := hsol.termination F_c (fun _ => hC_le) H_c id partDeliver (fun _ => v)
    hadm ⟨⟨a, ha_corr⟩, hEP⟩ a ha_corr
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hK
  obtain ⟨_, hw_eq⟩ := hsol.validity F_c (fun _ => hC_le) H_c id partDeliver (fun _ => v)
    hadm ⟨⟨a, ha_corr⟩, hEP⟩ K a w hw
  exact ⟨K, hw_eq ▸ hw⟩

/-- Transports an isolated-half decision on `A` (with complement `C` crashed) to a zero-crash run
whose partition heals at subround `G ≥ K`. -/
private theorem decision_healed_of_isolated {P V S M : Type*} [DecidableEq P]
    (π : FDAsyncRoundProtocol P V S M)
    {H_A : DetectorHistory P} {deliver_A partDeliver : ℕ → P → P → Bool} {x_A : P → V}
    {A C : Finset P} {v : V} {K : ℕ} {a : P}
    (hC : ∀ p, p ∈ C ↔ p ∉ A)
    (hx : ∀ p ∈ A, x_A p = v)
    (hH : ∀ k < K, ∀ p ∈ A, H_A p k = C)
    (hdel_A : ∀ k < K, ∀ p ∈ A, ∀ q, deliver_A k q p = true ↔ q ∈ A)
    (hdel_p : ∀ k q p, p ∈ A → (partDeliver k q p = true ↔ q ∈ A))
    (ha : a ∈ A)
    (hw : π.decision (FailurePattern.const C) (fun _ _ => C) id partDeliver (fun _ => v) K a =
      some v) :
    π.decision (FailurePattern.const ∅) H_A id deliver_A x_A K a = some v := by
  change π.output a (π.state (FailurePattern.const ∅) H_A id deliver_A x_A K a) = some v
  rw [fdState_eq_of_prefix π (F₂ := FailurePattern.const C) (H₂ := fun _ _ => C)
    (d₂ := partDeliver) (x₂ := fun _ => v) (S := fun p => p ∈ A) hx
    (fun k hk p hp => by
      refine ⟨by simp, fun h => (hC p).mp h hp, hH k hk p hp, fun q => ⟨?_, ?_⟩⟩
      · simp only [FailurePattern.const_apply, notMem_empty, not_false_eq_true, true_and,
          hdel_A k hk p hp q, hC q, Classical.not_not, hdel_p k q p hp, and_self]
      · exact fun hq => by simpa only [hdel_p k q p hp] using hq.2)
    K le_rfl a ha]
  exact hw

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Theorem 6.3.1, pp. 247–248][ChandraToueg1996]): when
`2 ≤ Fintype.card P ≤ 2 * t` and `V` has at least two distinct values, no `FDAsyncRoundProtocol`
solves consensus even when the eventually perfect detector is required only on runs with
a surviving process. Both isolated halves and the healed run have survivors. -/
theorem not_solvesFDAsyncRoundConsensus_eventuallyPerfect_with_survivor {P V S M : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (π : FDAsyncRoundProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h2t : Fintype.card P ≤ 2 * t) :
    ¬ π.SolvesFDAsyncRoundConsensus t
      (fun F H => F.Correct.Nonempty ∧ IsEventuallyPerfect F H) := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨A₀, -, hA₀_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset P)) (n := Fintype.card P / 2) (by finset_card)
  let A₁ : Finset P := Finset.univ \ A₀
  have hA₀_quorum : Fintype.card P - t ≤ A₀.card := by finset_card
  have hA₁_quorum : Fintype.card P - t ≤ A₁.card := by finset_card
  obtain ⟨a₀, ha₀⟩ : A₀.Nonempty := by finset_card
  obtain ⟨a₁, ha₁⟩ : A₁.Nonempty := by finset_card
  have hC₀ : ∀ p, p ∈ A₁ ↔ p ∉ A₀ := fun p => by simp only [A₁, mem_sdiff, mem_univ, true_and]
  have hC₁ : ∀ p, p ∈ A₀ ↔ p ∉ A₁ := fun p => by simp only [hC₀, Classical.not_not]
  let partDeliver : ℕ → P → P → Bool := fun _ q p => decide (q ∈ A₀ ↔ p ∈ A₀)
  -- Scenario 0 (`A₁` crashes at `t = 0`, inputs `v₀`) and Scenario 1 (`A₀` crashes, inputs `v₁`):
  obtain ⟨K₀, hw₀⟩ := isolated_half_decides hsol hC₀ (by finset_card : A₁.card ≤ t) hA₀_quorum ha₀
    partDeliver (fun _ _ _ => decide_eq_true_iff) v₀
  obtain ⟨K₁, hw₁⟩ := isolated_half_decides hsol hC₁ (by omega : A₀.card ≤ t) hA₁_quorum ha₁
    partDeliver (fun _ q p => by simp [partDeliver, hC₀, not_iff_not]) v₁
  -- Scenario A: zero crashes (`F_A = const ∅`), partition heals at `G = max K₀ K₁` while `H_A`
  -- suspects the opposite half before `G` and `∅` from `G` onward (`IsEventuallyPerfect F_A H_A`).
  let G := max K₀ K₁
  let F_A : FailurePattern P := FailurePattern.const ∅
  let H_A : DetectorHistory P := fun p s =>
    if s < G then (if p ∈ A₀ then A₁ else A₀) else ∅
  let deliver_A : ℕ → P → P → Bool := fun k q p =>
    if k < G then partDeliver k q p else true
  let x_A : P → V := fun p => if p ∈ A₀ then v₀ else v₁
  have hEP_A : IsEventuallyPerfect F_A H_A :=
    ⟨⟨0, fun _ hp => by simp [F_A] at hp⟩,
      ⟨G, fun s hs _ _ _ _ => by simp [H_A, Nat.not_lt.mpr hs]⟩⟩
  have hadm_A : AdmissibleFDNetwork F_A H_A t id deliver_A := by
    refine ⟨strictMono_id, fun k p _ q => ?_, fun k p _ => ?_⟩
    · by_cases hk : k < G <;> by_cases hp : p ∈ A₀ <;> by_cases hq : q ∈ A₀ <;>
        simp [deliver_A, H_A, F_A, partDeliver, A₁, hk, hp, hq]
    · have heq : (Finset.univ.filter fun q => decide (q ∉ F_A (id k) ∧ deliver_A k q p = true)) =
          if k < G then (if p ∈ A₀ then A₀ else A₁) else Finset.univ := by
        ext q
        by_cases hk : k < G <;> by_cases hp : p ∈ A₀ <;> by_cases hq : q ∈ A₀ <;>
          simp [F_A, deliver_A, partDeliver, A₁, hk, hp, hq]
      rw [heq]
      split_ifs
      exacts [hA₀_quorum, hA₁_quorum, by finset_card]
  have hdec_a₀ := decision_healed_of_isolated π (H_A := H_A) (deliver_A := deliver_A) (x_A := x_A)
    hC₀ (fun p hp => by simp only [x_A, hp, ↓reduceIte])
    (fun k hk p hp => by
      have hkG : k < G := lt_of_lt_of_le hk (le_max_left K₀ K₁)
      simp only [H_A, hkG, hp, ↓reduceIte])
    (fun k hk p hp q => by
      have hkG : k < G := lt_of_lt_of_le hk (le_max_left K₀ K₁)
      simp only [deliver_A, partDeliver, hkG, hp, ↓reduceIte, iff_true, decide_eq_true_eq])
    (fun _ q p hp => by simp only [partDeliver, hp, iff_true, decide_eq_true_eq]) ha₀ hw₀
  have hdec_a₁ := decision_healed_of_isolated π (H_A := H_A) (deliver_A := deliver_A) (x_A := x_A)
    hC₁ (fun p hp => by simp only [x_A, (hC₀ p).mp hp, ↓reduceIte])
    (fun k hk p hp => by
      have hkG : k < G := lt_of_lt_of_le hk (le_max_right K₀ K₁)
      simp only [H_A, hkG, (hC₀ p).mp hp, ↓reduceIte])
    (fun k hk p hp q => by
      have hkG : k < G := lt_of_lt_of_le hk (le_max_right K₀ K₁)
      simp only [deliver_A, partDeliver, hkG, (hC₀ p).mp hp, ↓reduceIte, iff_false,
        decide_eq_true_eq, hC₀])
    (fun _ q p hp => by
      simp only [partDeliver, (hC₀ p).mp hp, iff_false, decide_eq_true_eq, hC₀]) ha₁ hw₁
  exact hne (hsol.agreement F_A (fun _ => by simp [F_A]) H_A id deliver_A x_A hadm_A
    ⟨⟨a₀, by simp [F_A]⟩, hEP_A⟩
    K₀ K₁ a₀ (by simp [F_A]) a₁ (by simp [F_A]) v₀ v₁ hdec_a₀ hdec_a₁)

/-- Shared-clock asynchronous-round step for #7503, after [ChandraToueg1996], Theorem 6.3.1:
the same partition rules out an eventually perfect detector with no survivor restriction.
This is an intermediate model-specific step, not the cited result itself. -/
theorem not_solvesFDAsyncRoundConsensus_eventuallyPerfect {P V S M : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (π : FDAsyncRoundProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h2t : Fintype.card P ≤ 2 * t) :
    ¬ π.SolvesFDAsyncRoundConsensus t IsEventuallyPerfect :=
  fun h => not_solvesFDAsyncRoundConsensus_eventuallyPerfect_with_survivor π h2 h2t
    (h.mono fun _ _ _ hEP => hEP.2)

end Cslib.Distributed.FailureDetectors
