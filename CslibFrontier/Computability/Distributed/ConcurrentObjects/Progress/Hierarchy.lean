/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Progress Hierarchy, Bounded-Shared-Change Lock-Freedom, and Atomic Increment

Implications among the three non-blocking progress conditions (`IsWaitFree → IsLockFree →
IsObstructionFree`), the reusable bounded-shared-change criterion for optimistic `CAS`
implementations (`ProgressSystem.isLockFree_of_bounded_shared_changes`), the wait-free single-step
atomic increment witness (`atomicIncSystem`), and two-thread map helpers (`twoThreads`) shared by
the hierarchy separation witnesses.

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.AtomicIncState`,
  `Cslib.Distributed.ConcurrentObjects.atomicIncSystem`: single-step wait-free atomic increment
  witness.

## Main results

* `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree.isLockFree`: in a deterministic
  `ProgressSystem` over `[Finite P]`, wait-freedom implies lock-freedom (after [MoirShavit2007],
  §1.1.3, p. 1-5).
* `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsLockFree.isObstructionFree`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree.isObstructionFree`: in a
  deterministic `ProgressSystem`, lock-freedom and wait-freedom imply obstruction-freedom (for
  arbitrary `P`, without finiteness).
* `Cslib.Distributed.ConcurrentObjects.ProgressSystem.eventually_frozen_of_committed`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.isLockFree_of_eventually_frozen_shared`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.isLockFree_of_bounded_shared_changes`:
  original reusable lock-freedom criteria for optimistic `CAS` implementations (shared by
  `casCounterSystem`, `TreiberStack`, `TreiberStack.ABA`, and `MichaelScottQueue`).
* `Cslib.Distributed.ConcurrentObjects.atomicIncSystem_isWaitFree`: atomic increment accepts calls
  and is wait-free.

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
* [M. Herlihy, V. Luchangco, M. Moir, *Obstruction-Free Synchronization: Double-Ended Queues as an
  Example*][HerlihyLuchangcoMoir2003]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

namespace ProgressSystem

variable {P : Type*}

/-! ### Preservation of active status without completions and finite-process properties -/

/-- If no operation completes in `[n₁, n₂)`, any process active at `n₁` remains active at `n₂`. -/
theorem InfiniteExec.active_of_no_completion {sys : ProgressSystem P} (exec : sys.InfiniteExec)
    {p : P} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (hact : sys.Active (exec.states n₁) p)
    (hno : ∀ m, n₁ ≤ m → m < n₂ → (exec.labels m).isCompleted = false) :
    sys.Active (exec.states n₂) p := by
  induction n₂, hle using Nat.le_induction with
  | base => exact hact
  | succ m hlt ih =>
    have hm_act := ih (fun j hj₁ hj₂ => hno j hj₁ (by omega))
    have htr := exec.valid m
    have hnc := hno m hlt (Nat.lt_succ_self m)
    cases hlbl : exec.labels m with
    | invoke q =>
      rw [hlbl] at htr
      have hqp : p ≠ q := fun h => by
        subst h
        exact sys.invoke_only_idle htr hm_act
      exact (sys.invoke_frame_active htr hqp).mpr hm_act
    | exec q done =>
      rw [hlbl] at htr hnc
      simp only [StepLabel.isCompleted_exec] at hnc
      subst hnc
      obtain ⟨hq_act, hstep⟩ := htr
      have h1 : (sys.step (exec.states m) q).1 = exec.states (m + 1) := congrArg Prod.fst hstep
      rw [← h1]
      by_cases hqp : p = q
      · subst hqp
        exact sys.active_after_step_false hm_act (congrArg Prod.snd hstep)
      · exact (sys.step_frame_active hq_act hqp).mpr hm_act

/-- Without completions in `[N, ∞)`, no process can invoke more than once at or after `N`. -/
theorem InfiniteExec.invoke_injective_of_no_completion {sys : ProgressSystem P}
    (exec : sys.InfiniteExec) {N n₁ n₂ : ℕ} {p₁ p₂ : P}
    (hno : ∀ m ≥ N, (exec.labels m).isCompleted = false)
    (hN : N ≤ n₁) (hlt : n₁ < n₂)
    (hl₁ : exec.labels n₁ = .invoke p₁) (hl₂ : exec.labels n₂ = .invoke p₂) :
    p₁ ≠ p₂ := by
  intro hp
  subst hp
  have htr₁ := exec.valid n₁
  rw [hl₁] at htr₁
  have hact₁ : sys.Active (exec.states (n₁ + 1)) p₁ := sys.active_after_invoke htr₁
  have hact₂ : sys.Active (exec.states n₂) p₁ :=
    exec.active_of_no_completion (by omega) hact₁ (fun m hm _ => hno m (by omega))
  have htr₂ := exec.valid n₂
  rw [hl₂] at htr₂
  exact sys.invoke_only_idle htr₂ hact₂

private noncomputable def chooseGeSeq {Q : ℕ → Prop} (hex : ∀ M, ∃ n ≥ M, Q n) : ℕ → ℕ
  | 0 => Classical.choose (hex 0)
  | k + 1 => Classical.choose (hex (chooseGeSeq hex k + 1))

private theorem chooseGeSeq_spec {Q : ℕ → Prop} (hex : ∀ M, ∃ n ≥ M, Q n) :
    (∀ k, Q (chooseGeSeq hex k)) ∧ ∀ k₁ k₂, k₁ < k₂ → chooseGeSeq hex k₁ < chooseGeSeq hex k₂ := by
  have hP : ∀ k, Q (chooseGeSeq hex k) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k' => exact (Classical.choose_spec (hex (chooseGeSeq hex k' + 1))).2
  have hstep : ∀ k, chooseGeSeq hex k < chooseGeSeq hex (k + 1) := by
    intro k
    have hge := (Classical.choose_spec (hex (chooseGeSeq hex k + 1))).1
    simp only [chooseGeSeq]
    omega
  refine ⟨hP, fun k₁ k₂ hlt => ?_⟩
  induction k₂ with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k₁ < m
    · exact Nat.lt_trans (ih hkm) (hstep m)
    · have : k₁ = m := by omega
      subst this
      exact hstep k₁

/-- An infinite fiber of `f : ℕ → P` contains arbitrarily large indices. -/
private theorem exists_ge_of_infinite_fiber {f : ℕ → P} {p : P} (h : Infinite (f ⁻¹' {p}))
    (K : ℕ) : ∃ k ≥ K, f k = p := by
  by_contra hbdd
  refine Set.infinite_coe_iff.mp h ((Set.finite_lt_nat K).subset fun k hk => ?_)
  by_contra hge
  exact hbdd ⟨k, Nat.le_of_not_lt hge, hk⟩

/-- If `Q` holds for arbitrarily large `n ≥ N` and `P` is finite, then `f : ℕ → P` repeats a value
at two indices `N ≤ n₁ < n₂` both satisfying `Q`. -/
private theorem exists_lt_map_eq_of_unbounded [Finite P] {Q : ℕ → Prop} (f : ℕ → P)
    (N : ℕ) (hunbdd : ∀ M, ∃ n ≥ M, N ≤ n ∧ Q n) :
    ∃ n₁ n₂, N ≤ n₁ ∧ n₁ < n₂ ∧ Q n₁ ∧ Q n₂ ∧ f n₁ = f n₂ := by
  let idx := chooseGeSeq hunbdd
  obtain ⟨hspec, hmono⟩ := chooseGeSeq_spec hunbdd
  obtain ⟨k₁, k₂, hkne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => f (idx k))
  rcases Nat.lt_or_gt_of_ne hkne with h₁₂ | h₂₁
  · exact ⟨idx k₁, idx k₂, (hspec k₁).1, hmono k₁ k₂ h₁₂, (hspec k₁).2, (hspec k₂).2, hfeq⟩
  · exact ⟨idx k₂, idx k₁, (hspec k₂).1, hmono k₂ k₁ h₂₁, (hspec k₂).2, (hspec k₁).2, hfeq.symm⟩

/-- A `ℕ`-valued sequence `g : ℕ → ℕ` that is non-increasing from `N` onward cannot strictly drop
infinitely often. -/
private theorem not_inf_strict_drop_of_antitone {g : ℕ → ℕ} {N : ℕ}
    (hle : ∀ m ≥ N, g (m + 1) ≤ g m)
    (hdrop : ∀ K, ∃ k ≥ K, g (N + k + 1) < g (N + k)) : False := by
  have hmono : ∀ {a b}, N ≤ a → a ≤ b → g b ≤ g a := fun {a b} ha hab => by
    induction b, hab using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ m hlt ih => exact (hle m (by omega)).trans ih
  have hbound : ∀ r : ℕ, ∃ k, g (N + k) + r ≤ g N := by
    intro r
    induction r with
    | zero => exact ⟨0, Nat.le_refl _⟩
    | succ r' ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      obtain ⟨k₁, hk₁_ge, hk₁_lt⟩ := hdrop k₀
      have hle_01 := hmono (a := N + k₀) (b := N + k₁) (by omega) (by omega)
      exact ⟨k₁ + 1, by
        rw [← Nat.add_assoc N]
        omega⟩
  obtain ⟨_, hk_bad⟩ := hbound (g N + 1)
  omega

/-- Over finitely many processes `[Finite P]`, if no operation completes at or after `N`, then
eventually every transition is an implementation step (`.exec`). -/
theorem InfiniteExec.eventually_isExec_of_no_completion [Finite P] {sys : ProgressSystem P}
    (exec : sys.InfiniteExec) {N : ℕ} (hno : ∀ m ≥ N, (exec.labels m).isCompleted = false) :
    ∃ N₁ ≥ N, ∀ n ≥ N₁, (exec.labels n).isExec = true := by
  by_contra hnot
  obtain ⟨n₁, n₂, hN₁, hlt, he₁, he₂, hpeq⟩ :=
    exists_lt_map_eq_of_unbounded (Q := fun n => (exec.labels n).isExec = false)
      (fun n => (exec.labels n).proc) N fun M => by
        by_contra hnone
        exact hnot ⟨max N M, Nat.le_max_left N M, fun n hn =>
          Bool.of_not_eq_false fun hb => hnone ⟨n, by omega, by omega, hb⟩⟩
  have hinv {n} (hf : (exec.labels n).isExec = false) :
      exec.labels n = .invoke (exec.labels n).proc := by
    cases hlbl : exec.labels n with
    | invoke _ => rfl
    | exec _ _ =>
      rw [hlbl, StepLabel.isExec_exec] at hf
      cases hf
  exact exec.invoke_injective_of_no_completion hno hN₁ hlt (hinv he₁) (hinv he₂) hpeq

/-- Over finitely many processes `[Finite P]`, every infinite execution takes infinitely many
implementation steps (`.exec`). -/
theorem InfiniteExec.infinitely_many_isExec [Finite P] {sys : ProgressSystem P}
    (exec : sys.InfiniteExec) (M : ℕ) :
    ∃ n ≥ M, (exec.labels n).isExec = true := by
  by_cases hcomp : ∃ n ≥ M, (exec.labels n).isCompleted = true
  · obtain ⟨n, hn, hc⟩ := hcomp
    exact ⟨n, hn, StepLabel.isExec_of_isCompleted hc⟩
  · obtain ⟨N₁, hN₁, hall⟩ := exec.eventually_isExec_of_no_completion
      fun n hn => Bool.of_not_eq_true fun hb => hcomp ⟨n, hn, hb⟩
    exact ⟨N₁, hN₁, hall N₁ (Nat.le_refl N₁)⟩

/-! ### The Non-Blocking Progress Hierarchy (`IsWaitFree → IsLockFree → IsObstructionFree`) -/

/-- In a deterministic `ProgressSystem` over finitely many processes (`[Finite P]`), wait-freedom
implies lock-freedom (after [MoirShavit2007], §1.1.3, p. 1-5): in any infinite execution taking
infinitely many implementation steps, some process steps infinitely often by infinite pigeonhole
(`Finite.exists_infinite_fiber`) and therefore completes infinitely often. -/
theorem IsWaitFree.isLockFree [Finite P] {sys : ProgressSystem P} (hwf : sys.IsWaitFree) :
    sys.IsLockFree := by
  intro exec hexec M
  by_contra hnone
  have hex : ∀ K, ∃ n ≥ K, M ≤ n ∧ (exec.labels n).isExec = true := by
    intro K
    obtain ⟨n, hn, he⟩ := hexec (max M K)
    exact ⟨n, by omega, by omega, he⟩
  let idx := chooseGeSeq hex
  obtain ⟨hspec, hmono⟩ := chooseGeSeq_spec hex
  have idx_ge : ∀ k, k ≤ idx k := fun k => by
    induction k with
    | zero => omega
    | succ k ih =>
      have : idx k < idx (k + 1) := hmono k (k + 1) (by omega)
      omega
  let procOf : ℕ → P := fun k => (exec.labels (idx k)).proc
  obtain ⟨p, hinf_fiber⟩ := Finite.exists_infinite_fiber procOf
  have hp_unbdd := exists_ge_of_infinite_fiber hinf_fiber
  obtain ⟨k₀, -, hk₀_p⟩ := hp_unbdd 0
  let t₀ := idx k₀
  have ht₀_act : sys.Active (exec.states t₀) p := by
    have htr := exec.valid t₀
    have he := (hspec k₀).2
    cases hlbl : exec.labels t₀ with
    | invoke _ =>
      rw [hlbl, StepLabel.isExec_invoke] at he
      cases he
    | exec q done =>
      rw [hlbl] at htr
      obtain rfl : q = p := by simpa only [procOf, t₀, hlbl, StepLabel.proc_exec] using hk₀_p
      exact htr.1
  obtain ⟨n, hn, hdone⟩ := hwf exec p t₀ ht₀_act fun K _ =>
    let ⟨k, hk, hkp⟩ := hp_unbdd K
    ⟨idx k, hk.trans (idx_ge k), (hspec k).2, hkp⟩
  exact hnone ⟨n, (hspec k₀).1.trans hn, hdone ▸ rfl⟩

private def nonCompletingSoloExec {sys : ProgressSystem P} {s : sys.State} {p : P}
    (hs : sys.Reachable s) (hact : sys.Active s p)
    (hnever : ¬ ∃ k : ℕ, (sys.step (sys.soloIter s p k) p).2 = true) : sys.InfiniteExec :=
  have hfalse : ∀ k, (sys.step (sys.soloIter s p k) p).2 = false := fun k => by
    cases hb : (sys.step (sys.soloIter s p k) p).2
    · rfl
    · exact False.elim (hnever ⟨k, hb⟩)
  have hact_all : ∀ k, sys.Active (sys.soloIter s p k) p := fun k => by
    induction k with
    | zero => exact hact
    | succ k' ih => exact sys.active_after_step_false ih (hfalse k')
  { states := sys.soloIter s p
    labels := fun _ => .exec p false
    reachable_zero := hs
    valid := fun k => ⟨hact_all k, Prod.ext rfl (hfalse k)⟩ }

/-- In a deterministic `ProgressSystem`, lock-freedom implies obstruction-freedom (after
[HerlihyLuchangcoMoir2003], §1, p. 1; [MoirShavit2007], §1.1.3, p. 1-5): if an active process `p`
failed to complete in every finite prefix of its solo trajectory `soloIter` from a reachable state
`s`, scheduling `p` forever in isolation would yield a valid infinite execution with zero
completions. -/
theorem IsLockFree.isObstructionFree {sys : ProgressSystem P} (hlf : sys.IsLockFree) :
    sys.IsObstructionFree := by
  intro s hs p hact
  by_contra hnever
  obtain ⟨n, _, hc⟩ :=
    hlf (nonCompletingSoloExec hs hact hnever) (fun M => ⟨M, Nat.le_refl M, rfl⟩) 0
  exact Bool.noConfusion hc

/-- In a deterministic `ProgressSystem` over arbitrary `P` (including infinite process sets,
without `[Finite P]`), wait-freedom implies obstruction-freedom (after [Herlihy1991], §2.3, p. 129;
[MoirShavit2007], §1.1.3, p. 1-5): scheduling an active process `p` along its always-enabled solo
trajectory `soloIter` gives `p` infinitely many implementation steps, so `IsWaitFree` forces `p` to
complete at some step `n`. -/
theorem IsWaitFree.isObstructionFree {sys : ProgressSystem P} (hwf : sys.IsWaitFree) :
    sys.IsObstructionFree := by
  intro s hs p hact
  by_contra hnever
  obtain ⟨n, _, hc⟩ :=
    hwf (nonCompletingSoloExec hs hact hnever) p 0 hact
      (fun M _ => ⟨M, Nat.le_refl M, rfl, rfl⟩)
  dsimp only [nonCompletingSoloExec] at hc
  nomatch hc

/-! ### Reusable bounded-shared-change engines for lock-free `CAS` implementations -/

/-- Extract the executing process, active hypothesis, and non-completing step equation at index `n`
from a suffix of an infinite execution consisting solely of non-completing `.exec` steps. -/
private theorem exec_step_of_only_exec {sys : ProgressSystem P} (exec : sys.InfiniteExec)
    {n : ℕ} (he : (exec.labels n).isExec = true) (hc : (exec.labels n).isCompleted = false) :
    ∃ p, exec.labels n = .exec p false ∧
      sys.Active (exec.states n) p ∧ (sys.step (exec.states n) p).1 = exec.states (n + 1) ∧
      (sys.step (exec.states n) p).2 = false := by
  have htr := exec.valid n
  cases hlbl : exec.labels n with
  | invoke _ => simp [hlbl] at he
  | exec p done =>
    obtain rfl : done = false := by simpa only [hlbl, StepLabel.isCompleted_exec] using hc
    rw [hlbl] at htr
    exact ⟨p, rfl, htr.1, congrArg Prod.fst htr.2, congrArg Prod.snd htr.2⟩

/-- If every non-completing step of `p` that modifies `shared` places `p` into a `Committed` state
that persists across other processes' steps and from which `p` cannot modify `shared` without
completing, then over `[Finite P]` every completion-free `.exec`-only suffix `[N₁, ∞)` of an
infinite execution eventually freezes `shared` at some `N₂ ≥ N₁`. -/
theorem eventually_frozen_of_committed [Finite P] {sys : ProgressSystem P} {α : Type*}
    (exec : sys.InfiniteExec) {N₁ : ℕ}
    (honly : ∀ n ≥ N₁, (exec.labels n).isExec = true ∧ (exec.labels n).isCompleted = false)
    (shared : sys.State → α)
    (Committed : sys.State → P → Prop)
    (committed_of_shared_ne : ∀ {s p}, sys.Reachable s → sys.Active s p → (sys.step s p).2 = false →
      shared (sys.step s p).1 ≠ shared s → Committed (sys.step s p).1 p)
    (committed_frame : ∀ {s p q}, sys.Reachable s → sys.Active s p → (sys.step s p).2 = false →
      q ≠ p → Committed s q → Committed (sys.step s p).1 q)
    (committed_step_preserves : ∀ {s p}, sys.Reachable s → sys.Active s p →
      (sys.step s p).2 = false → Committed s p →
      Committed (sys.step s p).1 p ∧ shared (sys.step s p).1 = shared s) :
    ∃ N₂ ≥ N₁, ∀ n ≥ N₂, shared (exec.states (n + 1)) = shared (exec.states n) := by
  have hcomm_persist {n₁ n₂ p} (hN₁ : N₁ ≤ n₁) (hle : n₁ ≤ n₂)
      (hcomm : Committed (exec.states n₁) p) : Committed (exec.states n₂) p := by
    induction n₂, hle using Nat.le_induction with
    | base => exact hcomm
    | succ m hlt ih =>
      obtain ⟨q, -, hq_act, hq1, hq2⟩ :=
        exec_step_of_only_exec exec (honly m (hN₁.trans hlt)).1 (honly m (hN₁.trans hlt)).2
      by_cases hpq : p = q
      · subst hpq
        exact hq1 ▸ (committed_step_preserves (exec.reachable m) hq_act hq2 ih).1
      · exact hq1 ▸ committed_frame (exec.reachable m) hq_act hq2 hpq ih
  by_contra hnot_fr
  push Not at hnot_fr
  obtain ⟨n₁, n₂, hn₁_N₁, hlt, hchg₁, hchg₂, hp_eq⟩ :=
    exists_lt_map_eq_of_unbounded
      (Q := fun n => shared (exec.states (n + 1)) ≠ shared (exec.states n))
      (fun n => (exec.labels n).proc) N₁ fun K =>
        let ⟨n, hn, hne⟩ := hnot_fr (max N₁ K) (Nat.le_max_left N₁ K)
        ⟨n, by omega, by omega, hne⟩
  obtain ⟨p₁, hl₁, hact₁, h1, h2⟩ :=
    exec_step_of_only_exec exec (honly n₁ hn₁_N₁).1 (honly n₁ hn₁_N₁).2
  obtain ⟨p₂, hl₂, hact₂, h1', h2'⟩ :=
    exec_step_of_only_exec exec (honly n₂ (by omega)).1 (honly n₂ (by omega)).2
  obtain rfl : p₁ = p₂ := by simpa only [hl₁, hl₂, StepLabel.proc_exec] using hp_eq
  have hcomm₁ : Committed (exec.states (n₁ + 1)) p₁ :=
    h1 ▸ committed_of_shared_ne (exec.reachable n₁) hact₁ h2 (h1.symm ▸ hchg₁)
  have hcomm₂ : Committed (exec.states n₂) p₁ := hcomm_persist (by omega) (by omega) hcomm₁
  exact hchg₂ (h1' ▸ (committed_step_preserves (exec.reachable n₂) hact₂ h2' hcomm₂).2)

/-- **Eventually-frozen-shared lock-freedom criterion**: in a deterministic `ProgressSystem` over
`[Finite P]`, suppose:
1. In every completion-free `.exec`-only suffix `[N₁, ∞)` of an infinite execution, some shared
   projection `shared` eventually freezes (`eventually_frozen`).
2. Whenever `shared` is unchanged across a non-completing step of `p` from a reachable state, a
   natural-number measure `rank s p` strictly decreases for `p` (`rank_lt_of_shared_eq`) and does
   not increase for any `q ≠ p` (`rank_le_of_shared_eq_ne`).

Then `sys` is lock-free (`sys.IsLockFree`). -/
theorem isLockFree_of_eventually_frozen_shared [Finite P] {sys : ProgressSystem P} {α : Type*}
    (shared : sys.State → α)
    (rank : sys.State → P → ℕ)
    (eventually_frozen : ∀ (exec : sys.InfiniteExec) (N₁ : ℕ),
      (∀ n ≥ N₁, (exec.labels n).isExec = true ∧ (exec.labels n).isCompleted = false) →
      ∃ N₂ ≥ N₁, ∀ n ≥ N₂, shared (exec.states (n + 1)) = shared (exec.states n))
    (rank_lt_of_shared_eq : ∀ {s p}, sys.Reachable s → sys.Active s p → (sys.step s p).2 = false →
      shared (sys.step s p).1 = shared s → rank (sys.step s p).1 p < rank s p)
    (rank_le_of_shared_eq_ne : ∀ {s p q}, sys.Reachable s → sys.Active s p →
      (sys.step s p).2 = false → shared (sys.step s p).1 = shared s → q ≠ p →
      rank (sys.step s p).1 q ≤ rank s q) :
    sys.IsLockFree := by
  intro exec _ M
  by_contra hnone
  have hno : ∀ n ≥ M, (exec.labels n).isCompleted = false :=
    fun n hn => Bool.of_not_eq_true fun hb => hnone ⟨n, hn, hb⟩
  obtain ⟨N₁, hN₁_M, honly_exec⟩ := exec.eventually_isExec_of_no_completion hno
  have honly : ∀ n ≥ N₁, (exec.labels n).isExec = true ∧ (exec.labels n).isCompleted = false :=
    fun n hn => ⟨honly_exec n hn, hno n (hN₁_M.trans hn)⟩
  obtain ⟨N₂, hN₂_N₁, hfrozen⟩ := eventually_frozen exec N₁ honly
  obtain ⟨p, hinf_p⟩ :=
    Finite.exists_infinite_fiber (fun k : ℕ => (exec.labels (N₂ + k)).proc)
  have hp_unbdd := exists_ge_of_infinite_fiber hinf_p
  refine not_inf_strict_drop_of_antitone (g := fun m => rank (exec.states m) p) (N := N₂) ?_ ?_
  · intro m hm
    obtain ⟨q, -, hq_act, hq1, hq2⟩ :=
      exec_step_of_only_exec exec (honly m (by omega)).1 (honly m (by omega)).2
    have hsh : shared (sys.step (exec.states m) q).1 = shared (exec.states m) :=
      (congrArg shared hq1).trans (hfrozen m hm)
    rw [← hq1]
    by_cases hqp : q = p
    · subst hqp
      exact (rank_lt_of_shared_eq (exec.reachable m) hq_act hq2 hsh).le
    · exact rank_le_of_shared_eq_ne (exec.reachable m) hq_act hq2 hsh (Ne.symm hqp)
  · intro K
    obtain ⟨k, hk_ge, hk_p⟩ := hp_unbdd K
    obtain ⟨q, hlq, hq_act, hq1, hq2⟩ :=
      exec_step_of_only_exec exec (honly (N₂ + k) (by omega)).1 (honly (N₂ + k) (by omega)).2
    obtain rfl : q = p := by simpa only [hlq, StepLabel.proc_exec] using hk_p
    refine ⟨k, hk_ge, ?_⟩
    rw [← hq1]
    exact rank_lt_of_shared_eq (exec.reachable (N₂ + k)) hq_act hq2
      ((congrArg shared hq1).trans (hfrozen (N₂ + k) (by omega)))

/-- **Bounded-shared-change lock-freedom criterion**: in an optimistic `CAS`-based implementation
over `[Finite P]`, suppose:
1. Every non-completing step of `p` that modifies the shared projection `shared` places `p` into a
   `Committed` state (`committed_of_shared_ne`), `Committed` is preserved by other processes'
   non-completing steps (`committed_frame`), and any step by an already-`Committed` process
   immediately completes (`complete_of_committed`); hence `shared` can change at most `|P|` times
   without an operation completing.
2. Whenever `shared` is unchanged across a non-completing step of `p`, a natural-number measure
   `rank s p` strictly decreases for `p` (`rank_lt_of_shared_eq`) and does not increase for any
   `q ≠ p` (`rank_le_of_shared_eq_ne`).

Then `sys` is lock-free (`sys.IsLockFree`). `casCounterSystem`, `treiberFreshNodeSystem`, and
`treiberTaggedSystem` instantiate this criterion directly. -/
theorem isLockFree_of_bounded_shared_changes [Finite P] {sys : ProgressSystem P} {α : Type*}
    (shared : sys.State → α)
    (Committed : sys.State → P → Prop)
    (rank : sys.State → P → ℕ)
    (committed_of_shared_ne : ∀ {s p}, sys.Active s p → (sys.step s p).2 = false →
      shared (sys.step s p).1 ≠ shared s → Committed (sys.step s p).1 p)
    (committed_frame : ∀ {s p q}, sys.Active s p → (sys.step s p).2 = false → q ≠ p →
      Committed s q → Committed (sys.step s p).1 q)
    (complete_of_committed : ∀ {s p}, sys.Active s p → Committed s p → (sys.step s p).2 = true)
    (rank_lt_of_shared_eq : ∀ {s p}, sys.Active s p → (sys.step s p).2 = false →
      shared (sys.step s p).1 = shared s → rank (sys.step s p).1 p < rank s p)
    (rank_le_of_shared_eq_ne : ∀ {s p q}, sys.Active s p → (sys.step s p).2 = false →
      shared (sys.step s p).1 = shared s → q ≠ p → rank (sys.step s p).1 q ≤ rank s q) :
    sys.IsLockFree :=
  isLockFree_of_eventually_frozen_shared shared rank
    (fun exec _ honly => eventually_frozen_of_committed exec honly shared Committed
      (fun _ => committed_of_shared_ne) (fun _ => committed_frame)
      fun _ hact hfalse hcomm => by simp [complete_of_committed hact hcomm] at hfalse)
    (fun _ => rank_lt_of_shared_eq) (fun _ => rank_le_of_shared_eq_ne)

/-! ### Two-thread phase maps for separation witnesses -/

/-- Thread-phase map assigning `ph₀` to `p₀`, `ph₁` to `p₁`, and `dflt` to all other processes. -/
@[expose]
def twoThreads {α : Type*} [DecidableEq P] (dflt : α) (p₀ p₁ : P) (ph₀ ph₁ : α) : P → α :=
  Function.update (Function.update (fun _ : P => dflt) p₀ ph₀) p₁ ph₁

theorem twoThreads_fst {α : Type*} [DecidableEq P] {dflt : α} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (ph₀ ph₁ : α) : twoThreads dflt p₀ p₁ ph₀ ph₁ p₀ = ph₀ := by
  simp only [twoThreads, Function.update_of_ne hne, Function.update_self]

theorem twoThreads_snd {α : Type*} [DecidableEq P] {dflt : α} {p₀ p₁ : P} (ph₀ ph₁ : α) :
    twoThreads dflt p₀ p₁ ph₀ ph₁ p₁ = ph₁ := by
  simp only [twoThreads, Function.update_self]

theorem update_twoThreads_fst {α : Type*} [DecidableEq P] {dflt : α} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    (ph₀ ph₁ ph₀' : α) :
    Function.update (twoThreads dflt p₀ p₁ ph₀ ph₁) p₀ ph₀' = twoThreads dflt p₀ p₁ ph₀' ph₁ := by
  simp only [twoThreads, Function.update_comm hne.symm, Function.update_idem]

theorem update_twoThreads_snd {α : Type*} [DecidableEq P] {dflt : α} {p₀ p₁ : P}
    (ph₀ ph₁ ph₁' : α) :
    Function.update (twoThreads dflt p₀ p₁ ph₀ ph₁) p₁ ph₁' = twoThreads dflt p₀ p₁ ph₀ ph₁' := by
  simp only [twoThreads, Function.update_idem]

theorem twoThreads_snd_eq_dflt {α : Type*} [DecidableEq P] {dflt : α} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (ph₀ : α) :
    twoThreads dflt p₀ p₁ ph₀ dflt = Function.update (fun _ : P => dflt) p₀ ph₀ := by
  funext q
  by_cases hq : q = p₁
  · subst hq
    simp only [twoThreads, Function.update_self, Function.update_of_ne hne.symm]
  · simp only [twoThreads, Function.update_of_ne hq]

end ProgressSystem

/-! ### Wait-free witness: single-step atomic increment -/

/-- State of a single-step atomic increment counter over processes `P`: `counter` holds the shared
natural number and `pending p = true` iff `p` has an uncompleted increment invocation. -/
@[ext]
structure AtomicIncState (P : Type*) where
  /-- Current shared counter value. -/
  counter : ℕ
  /-- Per-process pending-operation flag. -/
  pending : P → Bool

/-- Wait-free single-step atomic increment system over processes `P`. -/
@[expose]
def atomicIncSystem (P : Type*) [DecidableEq P] : ProgressSystem P where
  State := AtomicIncState P
  init := { counter := 0, pending := fun _ => false }
  Active s p := s.pending p = true
  Invoke s p s' :=
    s.pending p = false ∧ s' = { s with pending := Function.update s.pending p true }
  step s p :=
    if s.pending p then
      ({ counter := s.counter + 1, pending := Function.update s.pending p false }, true)
    else
      (s, false)
  invoke_only_idle := by
    rintro s p _ ⟨hp, _⟩ hact
    rw [hp] at hact
    exact Bool.noConfusion hact
  active_after_invoke := by
    rintro s p _ ⟨_, rfl⟩
    simp only [Function.update_self]
  invoke_frame_active := by
    rintro s p q _ ⟨_, rfl⟩ hqp
    simp only [Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    simp only [hact, ↓reduceIte] at hfalse
    exact Bool.noConfusion hfalse
  idle_after_step_true := by
    intro s p hact _
    simp only [hact, ↓reduceIte, Function.update_self, Bool.false_eq_true, not_false_eq_true]
  step_frame_active := by
    intro s p q hact hqp
    simp only [hact, ↓reduceIte, Function.update_of_ne hqp]

/-- Single-step atomic increment starts idle, accepts calls whenever idle and is wait-free. -/
theorem atomicIncSystem_isWaitFree (P : Type*) [DecidableEq P] :
    (atomicIncSystem P).AcceptsInvocations ∧ (atomicIncSystem P).IsWaitFree := by
  refine ⟨⟨fun _ => Bool.false_ne_true, ?_⟩, ?_⟩
  · intro s _ p hp
    dsimp only [atomicIncSystem] at hp ⊢
    exact ⟨_, Bool.eq_false_iff.mpr hp, rfl⟩
  intro exec p t₀ _ hinf
  obtain ⟨n, hn, he, hp⟩ := hinf t₀ (Nat.le_refl t₀)
  have htr := exec.valid n
  cases hlbl : exec.labels n with
  | invoke _ =>
    rw [hlbl, StepLabel.isExec_invoke] at he
    exact Bool.noConfusion he
  | exec q done =>
    rw [hlbl, StepLabel.proc_exec] at hp
    subst hp
    rw [hlbl] at htr
    obtain ⟨hact_n, hstep_n⟩ := htr
    have hdone : done = true := by
      have h2 := congrArg Prod.snd hstep_n
      dsimp only [atomicIncSystem] at hact_n h2
      simp only [hact_n, ↓reduceIte] at h2
      exact h2.symm
    subst hdone
    exact ⟨n, hn, hlbl⟩

end Cslib.Distributed.ConcurrentObjects
