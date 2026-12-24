/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gale–Shapley deferred acceptance

This module implements proposer-proposing deferred acceptance [GaleShapley1962] as a total,
computable Lean function on `Instance n`, and proves that it terminates within the classical
proposal bound, that its output is stable, and that it is proposer-optimal.

We use the iterative formulation in which one rejection happens at a time; McVitie and Wilson
[McVitieWilson1971] showed that the outcome does not depend on the order of rejections. A state
records, for each proposer `p`, how many receivers have turned `p`
down; `p` currently proposes to its next choice. While some receiver receives proposals from two
proposers, it turns down the one it likes less, which moves on to its next choice. The step
function always turns down the first outranked proposer in index order, so `deferredAcceptance`
is a definite function that `decide` evaluates on concrete instances. The proposal bound follows
from `step_cases` and the invariant `Inv`. Viewing a complete market as one with incomplete lists
preserves each round of the run, so the stability and proposer-optimality proofs transfer from
the incomplete-list algorithm.

## Main definitions

* `Instance.step`, `Instance.run`: one rejection step, and the state after `k` steps.
* `Instance.finalState`: the state after `(n - 1)^2` steps, which is fixed.
* `Instance.deferredAcceptance`: the proposer-proposing deferred-acceptance matching.
* `Instance.proposals`: the number of proposals made, `∑ p, (finalState p + 1)`.
* `Instance.toIncompleteInstance`: view a complete-list market as an incomplete-list market.

## Main results

* `Instance.deferredAcceptance_toIncompleteInstance`: both algorithms compute the same matching.
* `Instance.step_run_fixed`, `Instance.run_eq_finalState`: the run stops after at most
  `(n - 1)^2` rejections.
* `Instance.proposals_le`: at most `n^2 - n + 1` proposals are made (see [GusfieldIrving1989]);
  `Instance.proposals_eq` expresses the count through the final partners only.
* `Instance.isStable_deferredAcceptance`, `Instance.exists_isStable`: the output is a (perfect)
  stable matching; hence a stable matching always exists ([GaleShapley1962], Theorem 1).
* `Instance.propRank_deferredAcceptance_le`, `Instance.isProposerOptimal_deferredAcceptance`:
  every proposer weakly prefers its deferred-acceptance partner to its partner in any stable
  matching ([GaleShapley1962], Theorem 2), and receivers are correspondingly worst off
  ([McVitieWilson1971]); `Instance.isProposerOptimal_iff` characterizes the output.
* `Instance.receiverDeferredAcceptance`: receiver-proposing deferred acceptance, which is
  receiver-optimal and proposer-pessimal.

## Cost model

`proposals` counts proposals, the standard cost measure for deferred acceptance. This module does
not charge the cost of finding an outranked proposer or of the surrounding bookkeeping on any
machine model.

## References

* [GaleShapley1962]
* [McVitieWilson1971]
* [GusfieldIrving1989]
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- A complete-list market as a market with incomplete lists: every agent lists every agent of
the other side, from most to least preferred. -/
@[expose] def toIncompleteInstance : IncompleteInstance n n where
  propPref p := List.ofFn (I.propPref p)
  recvPref r := List.ofFn (I.recvPref r)

theorem mem_toIncompleteInstance_propPref (p r : Fin n) :
    r ∈ I.toIncompleteInstance.propPref p :=
  List.mem_ofFn.2 ⟨_, (I.propPref p).apply_symm_apply r⟩

theorem mem_toIncompleteInstance_recvPref (r p : Fin n) :
    p ∈ I.toIncompleteInstance.recvPref r :=
  List.mem_ofFn.2 ⟨_, (I.recvPref r).apply_symm_apply p⟩

/-- In the list of a permutation, an agent's position is its rank. -/
private theorem idxOf_ofFn_perm (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (List.ofFn σ).idxOf a = (σ.symm a).val := by
  simpa [σ.apply_symm_apply a] using
    (List.nodup_ofFn.2 σ.injective).idxOf_getElem (σ.symm a).val (by simp)

theorem toIncompleteInstance_propRank_some (p r : Fin n) :
    I.toIncompleteInstance.propRank p (some r) = (I.propRank p r).val :=
  idxOf_ofFn_perm _ r

theorem toIncompleteInstance_recvRank_some (r p : Fin n) :
    I.toIncompleteInstance.recvRank r (some p) = (I.recvRank r p).val :=
  idxOf_ofFn_perm _ p

theorem toIncompleteInstance_propRank_none (p : Fin n) :
    I.toIncompleteInstance.propRank p none = n :=
  List.length_ofFn

theorem toIncompleteInstance_recvRank_none (r : Fin n) :
    I.toIncompleteInstance.recvRank r none = n :=
  List.length_ofFn

/-- Exchanging the sides commutes with forgetting completeness. -/
theorem toIncompleteInstance_swap : I.swap.toIncompleteInstance = I.toIncompleteInstance.swap :=
  rfl

/-- A perfect matching is stable for the complete-list market exactly when it is stable as a
partial matching for the same market viewed with incomplete lists. -/
theorem isStable_toIncompleteInstance_iff (μ : Matching n) :
    I.toIncompleteInstance.IsStable μ.toPEquiv ↔ I.IsStable μ := by
  have hIR : I.toIncompleteInstance.IsIndividuallyRational μ.toPEquiv := fun p r _ =>
    ⟨I.mem_toIncompleteInstance_propPref p r, I.mem_toIncompleteInstance_recvPref r p⟩
  simp only [IncompleteInstance.IsStable, hIR, true_and, IncompleteInstance.IsBlockingPair,
    Equiv.toPEquiv_apply, ← Equiv.toPEquiv_symm, toIncompleteInstance_propRank_some,
    toIncompleteInstance_recvRank_some, IsStable, isBlockingPair_iff, Fin.lt_def]

/-- A deferred-acceptance state: `s p` is the number of receivers that have turned proposer `p`
down so far. Proposer `p` currently proposes to its choice of rank `s p`. -/
abbrev State (n : ℕ) := Fin n → ℕ

/-- The receiver proposer `p` currently proposes to: its choice of rank `s p` (clamped to the
last rank, which reachable states never exceed). -/
@[expose] def target (s : State n) (p : Fin n) : Fin n :=
  I.propPref p ⟨min (s p) (n - 1), by have := p.isLt; omega⟩

/-- Proposer `p` is outranked when its current receiver also receives a proposal from someone it
strictly prefers to `p`. -/
@[expose] def Outranked (s : State n) (p : Fin n) : Prop :=
  ∃ q, I.target s q = I.target s p ∧ I.RecvPrefers (I.target s p) q p

instance (s : State n) (p : Fin n) : Decidable (I.Outranked s p) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- One step of deferred acceptance: the first outranked proposer is turned down and moves on to
its next choice. A state with no outranked proposer is fixed. -/
@[expose] def step (s : State n) : State n :=
  match (List.finRange n).find? (fun p => decide (I.Outranked s p)) with
  | some p => Function.update s p (s p + 1)
  | none => s

/-- The state after `k` steps, starting with every proposer at its first choice. -/
@[expose] def run (k : ℕ) : State n := (I.step)^[k] (fun _ => 0)

/-- A step either fixes a state with no outranked proposer or turns down one outranked proposer. -/
theorem step_cases (s : State n) :
    (I.step s = s ∧ ∀ p, ¬ I.Outranked s p) ∨
      ∃ p, I.Outranked s p ∧ I.step s = Function.update s p (s p + 1) := by
  unfold step
  split
  · rename_i p hp
    exact .inr ⟨p, by simpa using List.find?_some hp, rfl⟩
  · rename_i hp
    exact .inl ⟨rfl, fun p => by simpa using List.find?_eq_none.1 hp p (List.mem_finRange p)⟩

/-- Within the list, `target` is the choice of rank `s p`. -/
theorem target_of_lt {s : State n} {p : Fin n} (h : s p < n) :
    I.target s p = I.propPref p ⟨s p, h⟩ := by
  simp [target, Nat.min_eq_left (Nat.le_sub_one_of_lt h)]

/-- The deferred-acceptance invariant: every proposer is within its list; whenever proposer `p`
has been turned down by its choice of rank `k`, that receiver currently receives a proposal from
someone it prefers to `p`; and at most one proposer has reached its last choice. -/
structure Inv (s : State n) : Prop where
  /-- Every proposer is within its list. -/
  lt : ∀ p, s p < n
  /-- A receiver that turned `p` down currently holds a proposal it prefers to `p`. -/
  rejected : ∀ p (k : Fin n), k.val < s p →
    ∃ q, I.target s q = I.propPref p k ∧ I.RecvPrefers (I.propPref p k) q p
  /-- At most one proposer has reached its last choice. -/
  last_unique : ∀ p q, s p + 1 = n → s q + 1 = n → p = q

/-- The initial state satisfies the invariant. -/
theorem inv_init : I.Inv (fun _ => 0) where
  lt p := by have := p.isLt; omega
  rejected p k hk := absurd hk (Nat.not_lt_zero _)
  last_unique p q hp _ := Fin.ext ((Nat.lt_one_iff.mp (hp.symm ▸ p.isLt)).trans
    (Nat.lt_one_iff.mp (hp.symm ▸ q.isLt)).symm)

private theorem target_update_ne (s : State n) {p x : Fin n} (h : x ≠ p) (v : ℕ) :
    I.target (Function.update s p v) x = I.target s x := by
  simp only [target, Function.update_of_ne h]

/-- After a step, each receiver still gets a proposal from someone at least as good. -/
private theorem held_step {s : State n} {p : Fin n} (hp : I.Outranked s p)
    {q x r : Fin n} (hq : I.target s q = r) (hx : I.RecvPrefers r q x) :
    ∃ q', I.target (Function.update s p (s p + 1)) q' = r ∧ I.RecvPrefers r q' x := by
  by_cases hqp : q = p
  · subst hqp
    obtain ⟨y, hy, hyp⟩ := hp
    have hyq : y ≠ q := fun h => lt_irrefl _ (h ▸ hyp)
    exact ⟨y, by rw [I.target_update_ne s hyq, hy, hq], lt_trans (hq ▸ hyp) hx⟩
  · exact ⟨q, by rw [I.target_update_ne s hqp, hq], hx⟩

private theorem ne_of_outranks {s : State n} {p q : Fin n}
    (h : I.RecvPrefers (I.target s p) q p) : q ≠ p := by
  exact fun hqp => lt_irrefl _ (hqp ▸ h)

/-- Once some proposer has reached its last choice, every receiver is proposed to. -/
private theorem target_surjective_of_last {s : State n} (hs : I.Inv s) {p : Fin n}
    (hp : s p + 1 = n) : Function.Surjective (I.target s) := by
  intro r
  obtain ⟨k, rfl⟩ := (I.propPref p).surjective r
  rcases Nat.lt_or_ge k.val (s p) with h | h
  · exact (hs.rejected p k h).imp fun _ hq => hq.1
  · have hk : k = ⟨s p, hs.lt p⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ (k.isLt.trans_eq hp.symm)) h)
    exact ⟨p, by rw [I.target_of_lt (hs.lt p), hk]⟩

private theorem not_outranked_of_last {s : State n} (hs : I.Inv s) {p : Fin n}
    (hp : s p + 1 = n) (x : Fin n) : ¬ I.Outranked s x := by
  rintro ⟨q, hq, hqx⟩
  exact I.ne_of_outranks hqx
    (Finite.injective_iff_surjective.2 (I.target_surjective_of_last hs hp) hq)

private theorem inv_update_lt {s : State n} (hs : I.Inv s) {p : Fin n} (hp : I.Outranked s p)
    (x : Fin n) : Function.update s p (s p + 1) x < n := by
  rcases eq_or_ne x p with rfl | hxp
  · rw [Function.update_self]
    have := hs.lt x
    have : s x + 1 ≠ n := fun h => I.not_outranked_of_last hs h x hp
    omega
  · simpa only [Function.update_of_ne hxp] using hs.lt x

private theorem inv_update {s : State n} (hs : I.Inv s) {p : Fin n} (hp : I.Outranked s p) :
    I.Inv (Function.update s p (s p + 1)) where
  lt := I.inv_update_lt hs hp
  rejected x k hk := by
    rcases eq_or_ne x p with rfl | hxp
    · rw [Function.update_self] at hk
      rcases Nat.lt_or_ge k.val (s x) with h | h
      · obtain ⟨q, hq, hqx⟩ := hs.rejected x k h
        exact I.held_step hp hq hqx
      · obtain rfl : k = ⟨s x, hs.lt x⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hk) h)
        obtain ⟨y, hy, hyx⟩ := hp
        rw [← I.target_of_lt (hs.lt x)]
        exact I.held_step ⟨y, hy, hyx⟩ hy hyx
    · rw [Function.update_of_ne hxp] at hk
      obtain ⟨q, hq, hqx⟩ := hs.rejected x k hk
      exact I.held_step hp hq hqx
  last_unique a b ha hb := by
    have key (x : Fin n) (hx : Function.update s p (s p + 1) x + 1 = n) : x = p :=
      by_contra fun hxp => I.not_outranked_of_last hs (Function.update_of_ne hxp _ _ ▸ hx) p hp
    exact (key a ha).trans (key b hb).symm

/-- Steps preserve the invariant. -/
theorem inv_step {s : State n} (hs : I.Inv s) : I.Inv (I.step s) :=
  (I.step_cases s).elim (fun ⟨h, _⟩ => h.symm ▸ hs) fun ⟨_, hp, h⟩ => h.symm ▸ I.inv_update hs hp

/-- Every state of the run satisfies the invariant. -/
theorem inv_run (k : ℕ) : I.Inv (I.run k) := by
  induction k with
  | zero => exact I.inv_init
  | succ k ih =>
    rw [run, Function.iterate_succ_apply']
    exact I.inv_step ih

private theorem sq_aux (n : ℕ) :
    (n - 1) * (n - 2) + (n - 1) = (n - 1) ^ 2 ∧ n * (n - 2) ≤ (n - 1) ^ 2 :=
  match n with
  | 0 | 1 => by simp
  | m + 2 => show (m + 1) * m + (m + 1) = (m + 1) ^ 2 ∧ (m + 2) * m ≤ (m + 1) ^ 2 from
    ⟨by ring,
      by nlinarith⟩

/-- The total number of rejections in an invariant state is at most `(n - 1)^2`. -/
theorem sum_le {s : State n} (hs : I.Inv s) : ∑ p, s p ≤ (n - 1) ^ 2 := by
  by_cases hlast : ∃ p, s p + 1 = n
  · obtain ⟨p, hp⟩ := hlast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hrest : ∑ x ∈ Finset.univ.erase p, s x ≤ (n - 1) * (n - 2) := by
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul (Finset.univ.erase p) s (n - 2)
        fun x hx => by
          have := hs.lt x
          have : s x + 1 ≠ n := fun h => Finset.ne_of_mem_erase hx (hs.last_unique x p h hp)
          omega
    have := (sq_aux n).1
    omega
  · push Not at hlast
    refine le_trans ?_ (sq_aux n).2
    simpa using Finset.sum_le_card_nsmul Finset.univ s (n - 2) fun x _ => by
      have := hs.lt x
      have := hlast x
      omega


private theorem sum_update_succ (s : State n) (p : Fin n) :
    ∑ x, Function.update s p (s p + 1) x = ∑ x, s x + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ p),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ p) s]
  omega

/-- Either the run has stopped by step `k`, or it has made exactly `k` rejections. -/
private theorem run_fixed_or_sum (k : ℕ) :
    (∃ j ≤ k, I.step (I.run j) = I.run j) ∨ ∑ x, I.run k x = k := by
  induction k with
  | zero => exact Or.inr (by simp [run])
  | succ k ih =>
    rcases ih with ⟨j, hj, hfix⟩ | hsum
    · exact Or.inl ⟨j, by omega, hfix⟩
    · rcases I.step_cases (I.run k) with ⟨h, -⟩ | ⟨p, -, h⟩
      · exact Or.inl ⟨k, by omega, h⟩
      · right
        rw [run, Function.iterate_succ_apply', ← run, h, sum_update_succ, hsum]

/-- Once the run reaches a fixed state, it stays there. -/
theorem run_fixed_of_le {j k : ℕ} (hjk : j ≤ k) (h : I.step (I.run j) = I.run j) :
    I.run k = I.run j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [run, Function.iterate_succ_apply', ← run, ih, h]

/-- Deferred acceptance stops after at most `(n - 1)^2` rejections. -/
theorem step_run_fixed : I.step (I.run ((n - 1) ^ 2)) = I.run ((n - 1) ^ 2) := by
  rcases I.run_fixed_or_sum ((n - 1) ^ 2) with ⟨i, hi, hfix⟩ | hsum
  · rw [I.run_fixed_of_le hi hfix, hfix]
  · rcases I.step_cases (I.run ((n - 1) ^ 2)) with ⟨h, -⟩ | ⟨p, -, h⟩
    · exact h
    · have := I.sum_le (I.inv_step (I.inv_run ((n - 1) ^ 2)))
      rw [h, sum_update_succ, hsum] at this
      omega


/-- The state reached by deferred acceptance. -/
@[expose] def finalState : State n := I.run ((n - 1) ^ 2)

/-- The final state satisfies the invariant. -/
theorem inv_finalState : I.Inv I.finalState := I.inv_run _

/-- One more round of the run is one more step. -/
theorem run_succ (k : ℕ) : I.run (k + 1) = I.step (I.run k) :=
  Function.iterate_succ_apply' _ _ _

/-- Rejection counts never decrease along the run. -/
theorem run_le_run_succ (k : ℕ) (p : Fin n) : I.run k p ≤ I.run (k + 1) p := by
  rw [run_succ]
  rcases I.step_cases (I.run k) with ⟨h, -⟩ | ⟨_, -, h⟩ <;> rw [h]
  grind [Function.update_apply]

/-- Rejection counts are monotone in the number of rounds. -/
theorem run_mono {j k : ℕ} (hjk : j ≤ k) (p : Fin n) : I.run j p ≤ I.run k p := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (I.run_le_run_succ k p)

/-- After `(n - 1) ^ 2` rounds the run has reached the final state. -/
theorem run_eq_finalState {k : ℕ} (hk : (n - 1) ^ 2 ≤ k) : I.run k = I.finalState :=
  I.run_fixed_of_le hk I.step_run_fixed

/-- Every intermediate rejection count is bounded by the final one. -/
theorem run_le_finalState (k : ℕ) (p : Fin n) : I.run k p ≤ I.finalState p :=
  (le_total k ((n - 1) ^ 2)).elim (fun h => I.run_mono h p) fun h => I.run_eq_finalState h ▸ le_rfl

/-- No proposer is outranked in the final state. -/
theorem not_outranked_finalState (p : Fin n) : ¬ I.Outranked I.finalState p := by
  rcases I.step_cases I.finalState with ⟨-, h⟩ | ⟨q, -, h⟩
  · exact h p
  · have h' := congrFun (h.symm.trans I.step_run_fixed) q
    simp only [finalState, Function.update_self] at h'
    omega

/-- Distinct proposers end at distinct receivers. -/
theorem target_finalState_injective : Function.Injective (I.target I.finalState) := by
  intro p q hpq
  by_contra hne
  rcases lt_trichotomy (I.recvRank (I.target I.finalState p) p)
      (I.recvRank (I.target I.finalState p) q) with h | h | h
  · exact I.not_outranked_finalState q ⟨p, hpq, hpq ▸ h⟩
  · exact hne ((I.recvPref _).symm.injective h)
  · exact I.not_outranked_finalState p ⟨q, hpq.symm, h⟩

/-- The proposer-proposing deferred-acceptance matching. -/
@[expose] def deferredAcceptance : Matching n :=
  permOfInjective (I.target I.finalState) I.target_finalState_injective

/-- Proposer `p` is matched to the receiver it proposes to in the final state. -/
theorem deferredAcceptance_apply (p : Fin n) :
    I.deferredAcceptance p = I.target I.finalState p := rfl

/-- Proposer `p` ends at its choice of rank `finalState p`. -/
theorem propRank_deferredAcceptance (p : Fin n) :
    (I.propRank p (I.deferredAcceptance p)).val = I.finalState p := by
  rw [deferredAcceptance_apply, I.target_of_lt (I.inv_finalState.lt p), propRank_propPref]

private theorem target_toIncompleteInstance {s : State n} (hs : ∀ p, s p < n) (p : Fin n) :
    I.toIncompleteInstance.target s p = some (I.target s p) := by
  rw [IncompleteInstance.target, toIncompleteInstance, List.getElem?_ofFn, dite_eq_left (hs p),
    I.target_of_lt (hs p)]

private theorem rejected_toIncompleteInstance_iff {s : State n} (hs : ∀ p, s p < n)
    (p : Fin n) : I.toIncompleteInstance.Rejected s p ↔ I.Outranked s p := by
  simp only [IncompleteInstance.Rejected, IncompleteInstance.TurnsDown,
    I.target_toIncompleteInstance hs, Option.some.injEq, mem_toIncompleteInstance_recvPref,
    not_true_eq_false, false_or, toIncompleteInstance_recvRank_some, ← Fin.lt_def]
  constructor
  · rintro ⟨_, rfl, q, hq, hpq⟩
    exact ⟨q, hq, hpq⟩
  · rintro ⟨q, hq, hpq⟩
    exact ⟨_, rfl, q, hq, hpq⟩

private theorem run_toIncompleteInstance (k : ℕ) : I.toIncompleteInstance.run k = I.run k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [IncompleteInstance.run_succ, I.run_succ, ih, IncompleteInstance.step, step]
    simp only [I.rejected_toIncompleteInstance_iff (I.inv_run k).lt]
    cases (List.finRange n).find? (fun p => decide (I.Outranked (I.run k) p)) <;> rfl

private theorem finalState_toIncompleteInstance :
    I.toIncompleteInstance.finalState = I.finalState := by
  rw [IncompleteInstance.finalState, run_toIncompleteInstance]
  apply I.run_eq_finalState
  change (n - 1) ^ 2 ≤ ∑ p, (List.ofFn (I.propPref p)).length
  simpa [Finset.sum_const, pow_two] using
    Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 1)

/-- Deferred acceptance for incomplete lists, run on a complete-list market, computes the same
matching as deferred acceptance for complete lists. -/
theorem deferredAcceptance_toIncompleteInstance :
    I.toIncompleteInstance.deferredAcceptance = I.deferredAcceptance.toPEquiv := by
  apply PEquiv.ext
  intro p
  change I.toIncompleteInstance.target I.toIncompleteInstance.finalState p =
    some (I.target I.finalState p)
  rw [finalState_toIncompleteInstance, I.target_toIncompleteInstance I.inv_finalState.lt]

/-- Deferred acceptance outputs a stable matching ([GaleShapley1962], Theorem 1). -/
theorem isStable_deferredAcceptance : I.IsStable I.deferredAcceptance :=
  (I.isStable_toIncompleteInstance_iff _).1
    (I.deferredAcceptance_toIncompleteInstance ▸ I.toIncompleteInstance.isStable_deferredAcceptance)

/-- Proposer-optimality ([GaleShapley1962], Theorem 2): every proposer weakly prefers its
deferred-acceptance partner to its partner in any stable matching. -/
theorem propRank_deferredAcceptance_le {ν : Matching n} (hν : I.IsStable ν) (p : Fin n) :
    I.propRank p (I.deferredAcceptance p) ≤ I.propRank p (ν p) := by
  have h := I.toIncompleteInstance.propRank_deferredAcceptance_le_of_isStable
    ((I.isStable_toIncompleteInstance_iff ν).2 hν) p
  simpa only [deferredAcceptance_toIncompleteInstance, Equiv.toPEquiv_apply,
    toIncompleteInstance_propRank_some, Fin.le_def] using h

/-- The number of proposals made by deferred acceptance: proposer `p` proposed to its first
`finalState p + 1` choices. -/
@[expose] def proposals : ℕ := ∑ p, (I.finalState p + 1)

/-- The number of proposals depends only on the output: proposer `p` proposed to every receiver
that it ranks no lower than its final partner. -/
theorem proposals_eq :
    I.proposals = ∑ p, ((I.propRank p (I.deferredAcceptance p)).val + 1) := by
  simp only [proposals, propRank_deferredAcceptance]

/-- Deferred acceptance makes at most `n^2 - n + 1` proposals (see [GusfieldIrving1989]). -/
theorem proposals_le : I.proposals ≤ n ^ 2 - n + 1 := by
  have h := I.sum_le I.inv_finalState
  rw [proposals, Finset.sum_add_distrib]
  rcases n with _ | m
  · simp at h ⊢
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Nat.add_sub_cancel] at h ⊢
    have : (m + 1) ^ 2 = m ^ 2 + (m + 1) + m := by ring
    omega

/-- Deferred acceptance is the proposer-optimal stable matching. -/
theorem isProposerOptimal_deferredAcceptance : I.IsProposerOptimal I.deferredAcceptance :=
  ⟨I.isStable_deferredAcceptance, fun _ hν p => I.propRank_deferredAcceptance_le hν p⟩

/-- Deferred acceptance is receiver-pessimal ([McVitieWilson1971]). -/
theorem isReceiverPessimal_deferredAcceptance : I.IsReceiverPessimal I.deferredAcceptance :=
  I.isProposerOptimal_deferredAcceptance.isReceiverPessimal

/-- Every market has a stable matching ([GaleShapley1962], Theorem 1). -/
theorem exists_isStable : ∃ μ : Matching n, I.IsStable μ :=
  ⟨I.deferredAcceptance, I.isStable_deferredAcceptance⟩

/-- Every market has a (unique) proposer-optimal stable matching. -/
theorem isProposerOptimal_iff (μ : Matching n) :
    I.IsProposerOptimal μ ↔ μ = I.deferredAcceptance :=
  ⟨fun h => h.unique I.isProposerOptimal_deferredAcceptance,
    fun h => h ▸ I.isProposerOptimal_deferredAcceptance⟩

/-- Receiver-proposing deferred acceptance: run deferred acceptance on the swapped market. -/
@[expose] def receiverDeferredAcceptance : Matching n := I.swap.deferredAcceptance.symm

theorem isStable_receiverDeferredAcceptance : I.IsStable I.receiverDeferredAcceptance :=
  (I.isStable_swap_iff _).1
    (Equiv.symm_symm I.swap.deferredAcceptance ▸ I.swap.isStable_deferredAcceptance)

/-- Receiver-proposing deferred acceptance is receiver-optimal. -/
theorem isReceiverOptimal_receiverDeferredAcceptance :
    I.IsReceiverOptimal I.receiverDeferredAcceptance :=
  (I.isReceiverOptimal_iff_swap _).2
    (Equiv.symm_symm I.swap.deferredAcceptance ▸ I.swap.isProposerOptimal_deferredAcceptance)

/-- Receiver-proposing deferred acceptance is proposer-pessimal. -/
theorem isProposerPessimal_receiverDeferredAcceptance :
    I.IsProposerPessimal I.receiverDeferredAcceptance :=
  I.isReceiverOptimal_receiverDeferredAcceptance.isProposerPessimal

/-! ### Materialized compiler implementations -/

/-- One fold step of `bestProposer`: record proposer `p` for its current target receiver if it is
preferred over the receiver's best proposal seen so far. -/
private def bestProposerStep (targs : Vector (Fin n) n) (best : Vector (Option (Fin n)) n)
    (p : Fin n) : Vector (Option (Fin n)) n :=
  let r := targs[p.val]
  match best[r.val] with
  | none => best.set r.val (some p)
  | some q => if I.recvRank r p < I.recvRank r q then best.set r.val (some p) else best

/-- For each receiver, the proposer it ranks highest among all proposers currently proposing to it,
or `none` if it receives no proposals. -/
private def bestProposer (targs : Vector (Fin n) n) : Vector (Option (Fin n)) n :=
  (List.finRange n).foldl (I.bestProposerStep targs) (Vector.replicate n none)

private def BestProposerInv (targs : Vector (Fin n) n) (S : Fin n → Prop)
    (best : Vector (Option (Fin n)) n) : Prop :=
  ∀ r : Fin n, match best[r.val] with
    | none => ∀ p, S p → targs[p.val] ≠ r
    | some q =>
      S q ∧ targs[q.val] = r ∧ ∀ p, S p → targs[p.val] = r → I.recvRank r q ≤ I.recvRank r p

private theorem bestProposerInv_ne {targs : Vector (Fin n) n} {S : Fin n → Prop}
    {best : Vector (Option (Fin n)) n} (h : I.BestProposerInv targs S best) {p r : Fin n}
    (hne : targs[p.val] ≠ r) :
    match best[r.val] with
    | none => ∀ x, (S x ∨ x = p) → targs[x.val] ≠ r
    | some q => (S q ∨ q = p) ∧ targs[q.val] = r ∧
        ∀ x, (S x ∨ x = p) → targs[x.val] = r → I.recvRank r q ≤ I.recvRank r x := by
  have hr := h r
  cases hbr : best[r.val] with
  | none =>
    rw [hbr] at hr
    rintro x (hxS | rfl)
    · exact hr x hxS
    · exact hne
  | some q =>
    rw [hbr] at hr
    refine ⟨Or.inl hr.1, hr.2.1, fun x hx htx => ?_⟩
    rcases hx with hxS | rfl
    · exact hr.2.2 x hxS htx
    · exact absurd htx hne

private theorem bestProposerInv_step {targs : Vector (Fin n) n} {S : Fin n → Prop}
    {best : Vector (Option (Fin n)) n} (h : I.BestProposerInv targs S best) (p : Fin n) :
    I.BestProposerInv targs (fun x => S x ∨ x = p) (I.bestProposerStep targs best p) := by
  intro r
  unfold bestProposerStep
  dsimp only
  have hr₀ := h targs[p.val]
  cases hb : best[(targs[p.val]).val] with
  | none =>
    rw [hb] at hr₀
    by_cases hrr : r = targs[p.val]
    · subst hrr
      rw [Vector.getElem_set_self]
      exact ⟨Or.inr rfl, rfl, fun x hx htx =>
        hx.elim (fun hs => absurd htx (hr₀ x hs)) fun hxp => by subst hxp; exact le_rfl⟩
    · rw [Vector.getElem_set_ne (targs[p.val]).isLt r.isLt (Fin.val_ne_of_ne (Ne.symm hrr))]
      exact I.bestProposerInv_ne h (Ne.symm hrr)
  | some q =>
    rw [hb] at hr₀
    dsimp only
    split_ifs with hlt
    · by_cases hrr : r = targs[p.val]
      · subst hrr
        rw [Vector.getElem_set_self]
        exact ⟨Or.inr rfl, rfl, fun x hx htx =>
          hx.elim (fun hs => le_of_lt (lt_of_lt_of_le hlt (hr₀.2.2 x hs htx)))
            fun hxp => by subst hxp; exact le_rfl⟩
      · rw [Vector.getElem_set_ne (targs[p.val]).isLt r.isLt (Fin.val_ne_of_ne (Ne.symm hrr))]
        exact I.bestProposerInv_ne h (Ne.symm hrr)
    · by_cases hrr : r = targs[p.val]
      · subst hrr
        rw [hb]
        exact ⟨Or.inl hr₀.1, hr₀.2.1, fun x hx htx =>
          hx.elim (fun hs => hr₀.2.2 x hs htx) fun hxp => by subst hxp; exact not_lt.1 hlt⟩
      · exact I.bestProposerInv_ne h (Ne.symm hrr)

private theorem bestProposerInv_foldl (targs : Vector (Fin n) n) :
    ∀ (l : List (Fin n)) (S : Fin n → Prop) (best : Vector (Option (Fin n)) n),
      I.BestProposerInv targs S best →
      I.BestProposerInv targs (fun x => S x ∨ x ∈ l) (l.foldl (I.bestProposerStep targs) best)
  | [], _, best, h => by simpa using h
  | p :: l, S, best, h => by
    rw [List.foldl_cons]
    have h' := bestProposerInv_foldl targs l (fun x => S x ∨ x = p) _ (I.bestProposerInv_step h p)
    simpa only [List.mem_cons, or_assoc] using h'

private theorem bestProposer_spec (targs : Vector (Fin n) n) :
    I.BestProposerInv targs (fun _ => True) (I.bestProposer targs) := by
  have h0 : I.BestProposerInv targs (fun _ => False) (Vector.replicate n none) := by
    intro r; simp only [Vector.getElem_replicate]; exact fun _ hf => hf.elim
  have h1 := I.bestProposerInv_foldl targs (List.finRange n) _ _ h0
  simpa only [bestProposer, List.mem_finRange, false_or] using h1

/-- Find the first outranked proposer in a materialized state vector in `O(n)` time. -/
private def firstOutrankedVec (v : Vector ℕ n) : Option (Fin n) :=
  let targs : Vector (Fin n) n := Vector.ofFn fun p => I.target v.get p
  let best := I.bestProposer targs
  (List.finRange n).find? fun p => best[(targs[p.val]).val] != some p

private theorem firstOutrankedVec_eq (v : Vector ℕ n) :
    I.firstOutrankedVec v = (List.finRange n).find? (fun p => decide (I.Outranked v.get p)) := by
  unfold firstOutrankedVec
  dsimp only
  set targs : Vector (Fin n) n := Vector.ofFn fun p => I.target v.get p
  set best := I.bestProposer targs
  have htargs : ∀ p : Fin n, targs[p.val] = I.target v.get p := fun p => Vector.getElem_ofFn ..
  have hspec := I.bestProposer_spec targs
  congr 1
  funext p
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  set r := targs[p.val]
  have hr := hspec r
  cases hbr : best[r.val] with
  | none => exact absurd rfl (by rw [hbr] at hr; exact hr p trivial)
  | some q =>
    rw [hbr] at hr
    have hrp : r = I.target v.get p := htargs p
    constructor
    · intro hne
      have hqp : q ≠ p := fun h => hne (congrArg some h)
      refine ⟨q, (htargs q).symm.trans (hr.2.1.trans hrp), ?_⟩
      rw [RecvPrefers, ← hrp]
      exact lt_of_le_of_ne (hr.2.2 p trivial rfl) fun heq => hqp (I.recvRank_injective r heq)
    · rintro ⟨q', hq', hlt⟩ hEq
      have hqp : q = p := Option.some.inj hEq
      subst hqp
      have hle := hr.2.2 q' trivial ((htargs q').trans (hq'.trans hrp.symm))
      rw [RecvPrefers, ← hrp] at hlt
      exact not_lt_of_ge hle hlt

/-- Run up to `k` rejection steps on a materialized state vector, stopping early at a fixed
point. -/
private def runVec (I : Instance n) : ℕ → Vector ℕ n → Vector ℕ n
  | 0, v => v
  | k + 1, v =>
    match I.firstOutrankedVec v with
    | none => v
    | some p => runVec I k (v.set p.val (v[p.val] + 1))

private theorem get_runVec (k : ℕ) (v : Vector ℕ n) :
    (I.runVec k v).get = (I.step)^[k] v.get := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [runVec, Function.iterate_succ_apply]
    cases h : I.firstOutrankedVec v with
    | none =>
      have hstep : I.step v.get = v.get := by rw [step, ← firstOutrankedVec_eq, h]
      exact (Function.iterate_fixed hstep k).symm.trans (congrArg _ hstep.symm)
    | some p =>
      have hstep : I.step v.get = Function.update v.get p (v.get p + 1) := by
        rw [step, ← firstOutrankedVec_eq, h]
      rw [hstep, ih]
      congr 1
      funext x
      by_cases hx : x = p
      · subst hx
        simp only [Vector.get_eq_getElem, Vector.getElem_set_self, Function.update_self]
      · simp only [Vector.get_eq_getElem, Function.update_of_ne hx]
        exact Vector.getElem_set_ne p.isLt x.isLt (Fin.val_ne_of_ne (Ne.symm hx))

/-- Invert a bijective `Fin n` vector into a materialized `Vector (Fin n) n`. -/
private def invertFinVec {n : ℕ} (fwd : Vector (Fin n) n) : Vector (Fin n) n :=
  if hn : 0 < n then
    (List.finRange n).foldl (fun inv p => inv.set (fwd[p.val]).val p)
      (Vector.replicate n ⟨0, hn⟩)
  else
    Vector.ofFn fun i => i

private theorem invertFinVec_foldl {n : ℕ} (fwd : Vector (Fin n) n)
    (hinj : Function.Injective fwd.get) :
    ∀ (l : List (Fin n)) (inv : Vector (Fin n) n) (p : Fin n),
      l.Nodup →
      (p ∈ l → (l.foldl (fun acc x => acc.set (fwd[x.val]).val x) inv)[(fwd[p.val]).val] = p) ∧
      (p ∉ l → (l.foldl (fun acc x => acc.set (fwd[x.val]).val x) inv)[(fwd[p.val]).val] =
        inv[(fwd[p.val]).val])
  | [], inv, p, _ => ⟨fun h => absurd h (List.not_mem_nil), fun _ => rfl⟩
  | x :: l, inv, p, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    have ih := invertFinVec_foldl fwd hinj l (inv.set (fwd[x.val]).val x) p hnd'
    rw [List.foldl_cons]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hpl
      · rw [ih.2 hx, Vector.getElem_set_self]
      · exact ih.1 hpl
    · have hne : p ≠ x := fun h => hp (h ▸ List.mem_cons_self)
      have hpl : p ∉ l := fun h => hp (List.mem_cons_of_mem x h)
      have hfne : (fwd[x.val]).val ≠ (fwd[p.val]).val := fun h =>
        hne (hinj (Fin.ext h)).symm
      rw [ih.2 hpl, Vector.getElem_set_ne (by omega) (by omega) hfne]

private theorem invertFinVec_leftInverse {n : ℕ} (fwd : Vector (Fin n) n)
    (hinj : Function.Injective fwd.get) (p : Fin n) :
    (invertFinVec fwd).get (fwd.get p) = p := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  simp only [invertFinVec, hn, ↓reduceDIte, Vector.get]
  exact (invertFinVec_foldl fwd hinj (List.finRange n) _ p (List.nodup_finRange n)).1
    (List.mem_finRange p)

/-- Compiler implementation of `Instance.step` finding the first outranked proposer in `O(n)` time
via a materialized state vector within a single step (multi-step runs use `Instance.runImpl`, since
`State n` is a function `Fin n → ℕ`). -/
def stepImpl (s : State n) : State n :=
  match I.firstOutrankedVec (Vector.ofFn s) with
  | some p => Function.update s p (s p + 1)
  | none => s

/-- Proved compiler replacement of `Instance.step` by `Instance.stepImpl`. -/
@[csimp] theorem step_eq_stepImpl : @step = @stepImpl := by
  funext n I s
  have hof : (Vector.ofFn s).get = s := funext (Vector.get_ofFn s)
  rw [stepImpl, firstOutrankedVec_eq, hof, step]

/-- Compiler implementation of `Instance.run` iterating on a materialized state vector. -/
def runImpl (k : ℕ) : State n :=
  (I.runVec k (Vector.replicate n 0)).get

/-- Proved compiler replacement of `Instance.run` by `Instance.runImpl`. -/
@[csimp] theorem run_eq_runImpl : @run = @runImpl := by
  funext n I k
  rw [runImpl, get_runVec, run]
  congr 1
  funext p
  simp only [Vector.get_eq_getElem, Vector.getElem_replicate]

/-- Compiler implementation of `Instance.finalState` using a materialized state vector. -/
def finalStateImpl : State n :=
  (I.runVec ((n - 1) ^ 2) (Vector.replicate n 0)).get

/-- Proved compiler replacement of `Instance.finalState` by `Instance.finalStateImpl`. -/
@[csimp] theorem finalState_eq_finalStateImpl : @finalState = @finalStateImpl := by
  funext n I
  rw [finalState, finalStateImpl, run_eq_runImpl, runImpl]

/-- Compiler implementation of `Instance.deferredAcceptance` computing the final state and both
forward and inverse matching tables once. -/
def deferredAcceptanceImpl : Matching n :=
  let v := I.runVec ((n - 1) ^ 2) (Vector.replicate n 0)
  let fwd : Vector (Fin n) n := Vector.ofFn fun p => I.target v.get p
  have hfwd : fwd.get = I.target I.finalState := by
    funext p
    rw [Vector.get_ofFn, get_runVec]
    have h0 : (Vector.replicate n 0).get = (fun _ : Fin n => 0) :=
      funext fun _ => by simp only [Vector.get_eq_getElem, Vector.getElem_replicate]
    rw [h0]; rfl
  have hinj : Function.Injective fwd.get := hfwd ▸ I.target_finalState_injective
  let inv := invertFinVec fwd
  { toFun := fwd.get
    invFun := inv.get
    left_inv := invertFinVec_leftInverse fwd hinj
    right_inv := fun r => by
      obtain ⟨p, rfl⟩ := Finite.injective_iff_surjective.1 hinj r
      rw [invertFinVec_leftInverse fwd hinj p] }

/-- Proved compiler replacement of `Instance.deferredAcceptance` by
`Instance.deferredAcceptanceImpl`. -/
@[csimp] theorem deferredAcceptance_eq_deferredAcceptanceImpl :
    @deferredAcceptance = @deferredAcceptanceImpl := by
  funext n I
  apply Equiv.ext
  intro p
  change I.target I.finalState p =
    (Vector.ofFn fun q => I.target (I.runVec ((n - 1) ^ 2) (Vector.replicate n 0)).get q).get p
  rw [Vector.get_ofFn, get_runVec]
  have h0 : (Vector.replicate n 0).get = (fun _ : Fin n => 0) :=
    funext fun _ => by simp only [Vector.get_eq_getElem, Vector.getElem_replicate]
  rw [h0]; rfl

/-- Compiler implementation of `Instance.proposals` computing the materialized final state once. -/
def proposalsImpl : ℕ :=
  let v := I.runVec ((n - 1) ^ 2) (Vector.replicate n 0)
  ∑ p : Fin n, (v[p.val] + 1)

/-- Proved compiler replacement of `Instance.proposals` by `Instance.proposalsImpl`. -/
@[csimp] theorem proposals_eq_proposalsImpl : @proposals = @proposalsImpl := by
  funext n I
  simp only [proposals, proposalsImpl, finalState_eq_finalStateImpl, finalStateImpl,
    Vector.get_eq_getElem]

/-- Compiler implementation of `Instance.receiverDeferredAcceptance` delegating to
`Instance.deferredAcceptanceImpl`. -/
def receiverDeferredAcceptanceImpl : Matching n := I.swap.deferredAcceptanceImpl.symm

/-- Proved compiler replacement of `Instance.receiverDeferredAcceptance` by
`Instance.receiverDeferredAcceptanceImpl`. -/
@[csimp] theorem receiverDeferredAcceptance_eq_receiverDeferredAcceptanceImpl :
    @receiverDeferredAcceptance = @receiverDeferredAcceptanceImpl := by
  funext n I
  rw [receiverDeferredAcceptance, receiverDeferredAcceptanceImpl,
    deferredAcceptance_eq_deferredAcceptanceImpl]

end Instance

end Cslib.Algorithms.Lean.StableMatching
