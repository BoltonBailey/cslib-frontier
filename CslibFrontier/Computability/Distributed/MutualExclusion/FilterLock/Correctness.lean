/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.FilterLock.Defs
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Correctness of Peterson's Bounded-State Filter Lock

This module establishes the inductive level-capacity invariant, mutual exclusion, and finite
progress witness for Peterson's `(n - 1)`-level `n`-process filter lock (`filterLock`,
[Peterson1981], Fig. 3, p. 116):

* Each waiting room `r : Fin (n - 1)` admits at most `n - (r + 1)` processes (`card_at_level_le`),
  and every process in `s.atLevel ℓ` has `(s.level p).val ≥ ℓ` (`atLevel_level_ge`).
* At the final level `ℓ = n - 1`, capacity `n - (n - 1) = 1` yields mutual exclusion
  (`filterLock_mutualExclusion`).
* Inspecting the highest occupied waiting room (`filterLock_step_progress`) yields an enabled
  finite trying-only execution reaching `CriticalSection` (`filterLock_exists_cs_execution`, a
  finite progress witness; fair-execution progress across infinite runs with a sequenced room scan
  remains open in #7296).

## Main results

* `Cslib.Distributed.MutualExclusion.atLevel_level_ge`,
  `Cslib.Distributed.MutualExclusion.card_at_level_le`: inductive level-capacity bounds for
  Peterson's Fig. 3 protocol.
* `Cslib.Distributed.MutualExclusion.filterLock_mutualExclusion`: mutual exclusion for `filterLock`
  ([Peterson1981], Fig. 3, p. 116).
* `Cslib.Distributed.MutualExclusion.filterLock_step_progress`,
  `Cslib.Distributed.MutualExclusion.filterLock_exists_cs_execution`: single-step potential
  progress and finite trying-only execution witness reaching `CriticalSection` (#7296).

## References

* [G. L. Peterson, *Myths About the Mutual Exclusion Problem*][Peterson1981]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib

/-! ### Filter lock inductive invariants, capacity bound, and mutual exclusion -/

/-- Process has set `victim[r]` (or passed room `r`) and has not exited `.cs`. -/
private def FilterPhase.atOrAboveRoom {n : ℕ} (r : Fin (n - 1)) : FilterPhase n → Bool
  | .remainder => false
  | .ready ℓ => decide (r.val + 1 ≤ ℓ.val)
  | .writeVictim r' => decide (r.val < r'.val)
  | .waitRoom r' _ => decide (r.val ≤ r'.val)
  | .cs => true

private def FilterPhase.localInv {n : ℕ} (p lv : Fin n) : FilterPhase n → Prop
  | .remainder => lv.val = 0
  | .ready ℓ => lv.val = ℓ.val ∧ (1 < n → ℓ.val + 1 < n)
  | .writeVictim r => lv.val = r.val + 1
  | .waitRoom r cleared => lv.val = r.val + 1 ∧ p ∉ cleared
  | .cs => n ≤ 1 ∨ lv.val = n - 1

attribute [local grind =] FilterPhase.atOrAboveRoom FilterPhase.aboveRoom
  FilterPhase.isTrying FilterPhase.localInv FilterState.isTrying FilterState.inCS
  FilterAction.actor nextAfterRoom

private structure FilterInv {n : ℕ} (s : FilterState n) : Prop where
  local_inv : ∀ p, (s.phase p).localInv p (s.level p)
  cleared_disjoint : ∀ r cleared, s.phase (s.victim r) = .waitRoom r cleared →
    ∀ q ∈ cleared, (s.phase q).atOrAboveRoom r = false
  victim_unique_above : ∀ r, (s.phase (s.victim r)).aboveRoom r = true →
    ∀ q, q ≠ s.victim r → (s.phase q).atOrAboveRoom r = false
  victim_mem : ∀ r q, (s.phase q).atOrAboveRoom r = true →
    (s.phase (s.victim r)).atOrAboveRoom r = true

private theorem filterInv_init (n : ℕ) : FilterInv (FilterState.init n) := by
  constructor <;> grind [FilterState.init]

private theorem filterInv_step {n : ℕ} {s s' : FilterState n} {μ : FilterAction n}
    (hinv : FilterInv s) (htr : filterStep? s μ = some s') : FilterInv s' := by
  have ⟨hloc, hcl, huniq, hvmem⟩ := hinv
  have hdisj {p target : Fin n} {r₀ : Fin (n - 1)} {cl : Finset (Fin n)}
      (hph : s.phase p = .waitRoom r₀ cl) (hvp : s.victim r₀ = p)
      (hlv : (s.level target).val < r₀.val + 1) (q : Fin n) (hq : q ∈ insert target cl) :
      (s.phase q).atOrAboveRoom r₀ = false := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have := hloc q
      cases hphq : s.phase q <;> grind
    · exact hcl r₀ cl (hvp.symm ▸ hph) q hq
  cases μ <;> dsimp only [filterStep?] at htr <;> split at htr <;>
    (try split_ifs at htr) <;> cases htr <;> first | exact hinv | (constructor <;> grind)

private theorem FilterState.Reachable.filterInv {n : ℕ} {s : FilterState n}
    (hr : s.Reachable) : FilterInv s :=
  hr.elim fun _ hmtr => LTS.mtrInv_of_trInv (lts := filterLock n)
    (fun _ _ _ htr hi => filterInv_step hi htr) _ _ _ hmtr (filterInv_init n)

/-- Every process in `s.atLevel ℓ` has `(s.level p).val ≥ ℓ`. -/
theorem atLevel_level_ge {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    {ℓ : ℕ} {p : Fin n} (hp : p ∈ s.atLevel ℓ) : ℓ ≤ (s.level p).val := by
  cases ℓ with
  | zero => exact Nat.zero_le _
  | succ k =>
    simp only [FilterState.atLevel] at hp
    split at hp
    · have := hr.filterInv.local_inv p
      cases hph : s.phase p <;> grind
    · exact absurd hp (Finset.notMem_empty p)

/-- Inductive level-capacity invariant (proof infrastructure for Peterson's Fig. 3 protocol,
[Peterson1981], p. 116): in every reachable state of `filterLock n`, for every level `ℓ < n`, at
most `n - ℓ` processes belong to `s.atLevel ℓ` (having reached `level ≥ ℓ` and passed all waiting
rooms `< ℓ`). -/
theorem card_at_level_le {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (ℓ : ℕ) (hℓ : ℓ < n) : (s.atLevel ℓ).card ≤ n - ℓ := by
  have hinv := hr.filterInv
  induction ℓ with
  | zero => simp [FilterState.atLevel]
  | succ k ih =>
    have hk : k < n - 1 := by omega
    let r : Fin (n - 1) := ⟨k, hk⟩
    let atRoom := Finset.univ.filter fun p => (s.phase p).atOrAboveRoom r = true
    let above := Finset.univ.filter fun p => (s.phase p).aboveRoom r = true
    have hprev : (s.atLevel r.val).card ≤ n - k := ih (by omega)
    have hat_prev : atRoom ⊆ s.atLevel r.val := fun p hp => by
      rcases hr0 : r.val with _ | m
      · simp [FilterState.atLevel]
      · simp only [FilterState.atLevel, show m < n - 1 by omega, ↓reduceDIte]
        cases hph : s.phase p <;> grind
    rw [FilterState.atLevel, dite_eq_left_of_eq_true (eq_true hk)]
    change above.card ≤ n - (k + 1)
    rcases above.eq_empty_or_nonempty with hne | ⟨q₀, hq₀⟩
    · simp [hne]
    have hab_at : above ⊆ atRoom := fun p hp => by
      cases hph : s.phase p <;> grind
    have hv_at : s.victim r ∈ atRoom := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hinv.victim_mem r q₀ (Finset.mem_filter.mp (hab_at hq₀)).2⟩
    by_cases hv_ab : s.victim r ∈ above
    · have hsub : above ⊆ {s.victim r} := fun q hq => by
        have := And.intro (hinv.victim_unique_above r (Finset.mem_filter.mp hv_ab).2 q) (hab_at hq)
        grind
      finset_card
    · finset_card

/-- **Mutual Exclusion for Peterson's Filter Lock** ([Peterson1981], Fig. 3, p. 116): in every
reachable state of `filterLock n`, at most one process is in `CriticalSection`. -/
theorem filterLock_mutualExclusion {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    {p q : Fin n} (hp : s.inCS p) (hq : s.inCS q) : p = q := by
  by_cases hn2 : n ≤ 1
  · exact Fin.ext (by omega)
  · have hmem {x : Fin n} (hx : s.phase x = .cs) : x ∈ s.atLevel (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, FilterState.atLevel,
        dite_eq_left_of_eq_true (eq_true (by omega : n - 2 < n - 1))]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hx, FilterPhase.aboveRoom]⟩
    exact Finset.card_le_one.mp ((card_at_level_le hr (n - 1) (by omega)).trans (by omega))
      p (hmem hp) q (hmem hq)

/-! ### Deadlock freedom of Peterson's filter lock -/

private theorem potential_le {n : ℕ} (s : FilterState n) :
    s.potential ≤ n * (n * (n + 2)) := by
  have hterm (p : Fin n) : (s.phase p).potential ≤ n * (n + 2) := by
    cases h : s.phase p <;> simp only [FilterPhase.potential]
    · exact Nat.zero_le _
    · nlinarith [Fin.isLt ‹_›]
    · nlinarith [show (‹Fin (n - 1)› : ℕ) + 1 ≤ n by omega]
    · nlinarith [show (‹Fin (n - 1)› : ℕ) + 2 ≤ n by omega,
        (Finset.card_le_univ ‹Finset (Fin n)›).trans_eq (Fintype.card_fin n)]
    · exact le_rfl
  exact (Finset.sum_le_sum fun p _ => hterm p).trans_eq (by simp)

private theorem potential_update_gt {n : ℕ} {s s' : FilterState n} {p : Fin n}
    {ph' : FilterPhase n} (hupd : s'.phase = Function.update s.phase p ph')
    (hlt : (s.phase p).potential < ph'.potential) :
    s.potential < s'.potential := by
  have := Finset.sum_apply_update_add_of_mem (Finset.mem_univ p)
    (fun _ (ph : FilterPhase n) => ph.potential) s.phase ph'
  simp only [FilterState.potential, hupd]
  omega

private theorem nextAfterRoom_potential_gt {n : ℕ} {s : FilterState n} {p : Fin n}
    {r : Fin (n - 1)} {cl : Finset (Fin n)} (hph : s.phase p = .waitRoom r cl)
    (hl : (s.phase p).localInv p (s.level p)) :
    (s.phase p).potential < (nextAfterRoom r).potential := by
  have hnm : p ∉ cl := by grind
  have : cl.card < n := (Finset.card_lt_univ_of_notMem hnm).trans_eq (Fintype.card_fin n)
  have : r.val + 2 ≤ n := by omega
  unfold nextAfterRoom
  split <;> simp only [hph, FilterPhase.potential] <;> nlinarith

/-- Single-step potential-progress lemma (proof infrastructure for
`filterLock_exists_cs_execution`): in any reachable state where the set of trying processes is
nonempty and no process is in `CriticalSection`, some trying process has an enabled step (advancing
from `.ready`/`.writeVictim`, passing the highest occupied waiting room `r_max` when not
`victim[r_max]`, or recording a lower-level witness at `r_max` when it is the unique occupant) that
strictly increases `FilterState.potential` without waking any remainder process. -/
theorem filterLock_step_progress {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (htry : ∃ p, s.isTrying p) (hno_cs : ∀ p, ¬ s.inCS p) :
    ∃ μ s', s.isTrying μ.actor ∧ (filterLock n).Tr s μ s' ∧
      s.potential < s'.potential := by
  let rank : FilterPhase n → ℕ | .ready _ | .writeVictim _ => n | .waitRoom r _ => r.val | _ => 0
  obtain ⟨p₀, hp₀⟩ := htry
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := Finset.exists_max_image (Finset.univ.filter (s.isTrying ·))
    (fun p => rank (s.phase p)) ⟨p₀, by grind⟩
  cases hp₁_ph : s.phase p₁ with
  | remainder | cs => grind
  | ready ℓ =>
    by_cases hlt : ℓ.val + 1 < n
    · exact ⟨.setLevel p₁,
        { s with phase := Function.update s.phase p₁ (.writeVictim ⟨ℓ.val, by omega⟩),
                 level := Function.update s.level p₁ ⟨ℓ.val + 1, hlt⟩ },
        by grind, by simp [filterLock, filterStep?, hp₁_ph, hlt],
        potential_update_gt rfl (by simp [hp₁_ph, FilterPhase.potential])⟩
    · refine ⟨.enterCSOne p₁, { s with phase := Function.update s.phase p₁ .cs },
        by grind, by simp [filterLock, filterStep?, hp₁_ph, hlt], potential_update_gt rfl ?_⟩
      simp only [hp₁_ph, FilterPhase.potential]
      nlinarith [ℓ.isLt]
  | writeVictim r =>
    exact ⟨.setVictim p₁,
      { s with phase := Function.update s.phase p₁ (.waitRoom r ∅),
               victim := Function.update s.victim r p₁ },
      by grind, by simp [filterLock, filterStep?, hp₁_ph],
      potential_update_gt rfl (by simp [hp₁_ph, FilterPhase.potential])⟩
  | waitRoom r_max cl₁ =>
    have hinv := hr.filterInv
    by_cases hex_nonvic : ∃ p cl, s.phase p = .waitRoom r_max cl ∧ s.victim r_max ≠ p
    · obtain ⟨p, cl, hp_ph, hvne⟩ := hex_nonvic
      exact ⟨.checkVictim p, { s with phase := Function.update s.phase p (nextAfterRoom r_max) },
        by grind, by simp [filterLock, filterStep?, hp_ph, hvne],
        potential_update_gt rfl (nextAfterRoom_potential_gt hp_ph (hinv.local_inv p))⟩
    · obtain ⟨q, hqp₁, hq⟩ : ∃ q, q ≠ p₁ ∧ (q ∉ cl₁ ∨ insert q cl₁ = Finset.univ.erase p₁) := by
        by_cases hex : ∃ q, q ≠ p₁ ∧ q ∉ cl₁
        · exact hex.imp fun _ h => ⟨h.1, .inl h.2⟩
        · have := r_max.isLt
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
          obtain ⟨q, hqp₁⟩ := exists_ne p₁
          exact ⟨q, hqp₁, .inr (Finset.ext fun x => by grind [hinv.local_inv p₁])⟩
      have hlv_q : (s.level q).val < r_max.val + 1 := by
        have := And.intro (hinv.local_inv q) (hno_cs q)
        cases hph_q : s.phase q with
        | remainder | cs => grind
        | ready _ | writeVictim _ | waitRoom _ _ =>
          have := hp₁_max q (by grind)
          grind
      by_cases hall_cl : insert q cl₁ = Finset.univ.erase p₁
      · exact ⟨.checkLevel p₁ q,
          { s with phase := Function.update s.phase p₁ (nextAfterRoom r_max) },
          by grind, by simp [filterLock, filterStep?, hp₁_ph, hqp₁, hlv_q, hall_cl],
          potential_update_gt rfl (nextAfterRoom_potential_gt hp₁_ph (hinv.local_inv p₁))⟩
      · refine ⟨.checkLevel p₁ q,
          { s with phase := Function.update s.phase p₁ (.waitRoom r_max (insert q cl₁)) },
          by grind, by simp [filterLock, filterStep?, hp₁_ph, hqp₁, hlv_q, hall_cl],
          potential_update_gt rfl ?_⟩
        simp only [hp₁_ph, FilterPhase.potential]
        finset_card [hq.resolve_right hall_cl]

/-- **Finite Progress Witness for `filterLock`**: from any reachable state where at least one
process is trying (`∃ p, s.isTrying p`), there exists **an** enabled finite execution stepping only
trying processes (never waking `.remainder` processes or exiting `.cs`) that reaches a state with a
process in `CriticalSection`.

This provides an existential finite execution witness (which may schedule several trying
processes, can be empty if some process is already in `.cs`, and only promises that some process is
in `.cs` at the end), rather than progress across all fair infinite executions (`OmegaExecution`),
which requires sequencing the waiting-room scan (#7296). -/
theorem filterLock_exists_cs_execution {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (htry : ∃ p, s.isTrying p) :
    ∃ μs s', (filterLock n).MTr s μs s' ∧
      (∀ μ ∈ μs, ∀ p, μ ≠ .requestCS p ∧ μ ≠ .exitCS p) ∧
      (∃ p, s'.inCS p) := by
  induction s using
    (_root_.measure fun s : FilterState n => n * (n * (n + 2)) - s.potential).wf.induction
  rename_i s ih
  by_cases hex_cs : ∃ p, s.inCS p
  · exact ⟨[], s, .refl, fun _ h => (List.not_mem_nil h).elim, hex_cs⟩
  push Not at hex_cs
  obtain ⟨μ, s', htry_act, htr, hpot_lt⟩ := filterLock_step_progress hr htry hex_cs
  have hstep : (∀ p, μ ≠ .requestCS p ∧ μ ≠ .exitCS p) ∧
      (s'.isTrying μ.actor ∨ s'.inCS μ.actor) := by
    cases μ <;> dsimp only [filterLock, filterStep?] at htr <;>
      split at htr <;> (try split_ifs at htr) <;> cases htr <;> grind
  rcases hstep.2 with htry' | hcs'
  · obtain ⟨μs, s'', hmtr, hclean, hcs''⟩ := ih s'
      (Nat.sub_lt_sub_left (hpot_lt.trans_le (potential_le s')) hpot_lt) (hr.step htr)
      ⟨μ.actor, htry'⟩
    exact ⟨μ :: μs, s'', .stepL htr hmtr, List.forall_mem_cons.mpr ⟨hstep.1, hclean⟩, hcs''⟩
  · exact ⟨[μ], s', .single (filterLock n) htr, List.forall_mem_singleton.mpr hstep.1,
      ⟨μ.actor, hcs'⟩⟩

end Cslib.Distributed.MutualExclusion
