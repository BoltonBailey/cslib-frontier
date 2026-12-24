/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Ring

/-!
# Bounded Reachability, Scan Loops, Boot, and Fence Extension

Develops the operational semantics of `lmtTM M emptyAns` on structured configurations `lmtCfg`
whose `k + 1` data and marker heads move in lockstep [LangeMcKenzieTapp2000]:

1. **Bounded reachability (`lmtCfg`, `InRange`, `ReachesWithin`)**: reflexive-transitive
   reachability keeping all `2 * (k + 1)` work-tape heads inside `[-B, B]` at every step,
   paired with action-application normal forms (`apply_*_lmtCfg`, `lmt_reaches_*`).
2. **Generic 3-state Fredkin scan loops (`lmt_scanLoop_run`)**: executes any scan loop `id`
   from `scanEnter id` to `scanExit M id` whenever the continuation predicate `scanKeep id` holds
   strictly on the interior of the segment.
3. **Reversible fence extension (`lmt_extFence_run`)**: extends all `k + 1` companion marker
   tapes from `fenceTape S` to `fenceTape (S + 1)` and runs the 3-step `peek` gate, staying
   within `InRange (S + 2)`.
4. **Boot sequence (`lmt_boot_run`)**: initializes `fenceTape 0` on non-empty inputs and enters
   the initial tour scan within `InRange 1`.

## Main definitions

* `Cslib.Complexity.LangeMcKenzieTapp.originHeads`: zero work-tape head vector `fun _ => 0`.
* `Cslib.Complexity.LangeMcKenzieTapp.lmtCfg`: lockstep data/marker configuration builder.
* `Cslib.Complexity.LangeMcKenzieTapp.InRange`, `ReachesWithin`: space-bounded head-range
  invariant and reachability relation.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.lmt_scanLoop_run`
* `Cslib.Complexity.LangeMcKenzieTapp.lmt_extFence_run`
* `Cslib.Complexity.LangeMcKenzieTapp.lmt_boot_run`

## Implementation notes

* `apply_allMarkWriteAct_lmtCfg` complements `apply_markWriteAct_lmtCfg`, factoring the boot
  marker write out of `lmt_boot_run`.
* `lmt_extFence_side` handles both positive and negative fence endpoints uniformly via a
  single direction parameter `dOut : SignType`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Zero head-position vector placing all `K` work-tape heads at the origin `0`. -/
abbrev originHeads (K : ℕ) : Fin K → ℤ := fun _ => 0

/-- Initial non-empty input head position `1 : Fin (input.length + 2)`. -/
abbrev initInputPos {input : List Bool} (hne : 1 ≤ input.length) : Fin (input.length + 2) :=
  ⟨1, by omega⟩

@[simp] theorem signType_coe_pos : ((SignType.pos : SignType) : ℤ) = 1 := rfl

@[simp] theorem signType_coe_neg : ((SignType.neg : SignType) : ℤ) = -1 := rfl

/-! ### Lockstep configurations, `InRange`, and `ReachesWithin` -/

section ConfigAndReachability

variable {k : ℕ} {State : Type} [Fintype State]

/-- Configuration of `lmtTM M` with paired data/marker tapes and lockstep head positions `heads`. -/
@[expose] def lmtCfg (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (out : List Bool) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input where
  state := st
  inputPos := inPos
  workTapes := Fin.addCases dTapes mTapes
  workTapePos := Fin.addCases heads heads
  output := out

/-- All `2 * (k + 1)` work-tape heads of `c` lie in `[-B, B]`. -/
@[expose] def InRange {M : MultiTapeTM (k + 1) Bool State} {input : List Bool} (B : ℕ)
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  ∀ j : Fin ((k + 1) + (k + 1)), -(B : ℤ) ≤ c.workTapePos j ∧ c.workTapePos j ≤ (B : ℤ)

theorem inRange_lmtCfg {M : MultiTapeTM (k + 1) Bool State} {input : List Bool} {B : ℕ}
    {st : Option (LmtState (k + 1) State M)} {inPos : Fin (input.length + 2)}
    {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool} {heads : Fin (k + 1) → ℤ} {out : List Bool}
    (h : ∀ i : Fin (k + 1), -(B : ℤ) ≤ heads i ∧ heads i ≤ (B : ℤ)) :
    InRange B (lmtCfg M st inPos dTapes mTapes heads out) := by
  intro j
  rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [lmtCfg, Fin.addCases_left] using h m
  · simpa only [lmtCfg, fin_addCases_addNat, Fin.addCases_right] using h m

/-- Reachability of `c₂` from `c₁` under `lmtTM M emptyAns` keeping all work-tape heads in
`[-B, B]` at every intermediate step and never entering `.boot` at any positive step. -/
@[expose] def ReachesWithin (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (B : ℕ)
    (c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  ∃ τ : ℕ, (lmtTM M emptyAns).runFrom c₁ τ = c₂ ∧
    (∀ s ≤ τ, InRange B ((lmtTM M emptyAns).runFrom c₁ s)) ∧
    ∀ s, 0 < s → s ≤ τ → ((lmtTM M emptyAns).runFrom c₁ s).state ≠ some .boot

theorem ReachesWithin.refl {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool}
    {input : List Bool} {B : ℕ}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (h : InRange B c) : ReachesWithin M emptyAns B c c :=
  ⟨0, rfl, fun s hs => by
    obtain rfl : s = 0 := Nat.le_zero.mp hs
    exact h, fun s hpos hle => by omega⟩

theorem ReachesWithin.step {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool}
    {input : List Bool} {B : ℕ}
    {c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hs : (lmtTM M emptyAns).step c₁ = c₂) (h1 : InRange B c₁) (h2 : InRange B c₂)
    (hne : c₂.state ≠ some .boot := by simp [lmtCfg]) :
    ReachesWithin M emptyAns B c₁ c₂ :=
  ⟨1, by rw [runFrom, Function.iterate_one, hs], fun s hle => by
    rcases s with _ | s
    · exact h1
    · obtain rfl : s = 0 := by omega
      rw [runFrom, Function.iterate_one, hs]
      exact h2, fun s hpos hle => by
    obtain rfl : s = 1 := by omega
    rw [runFrom, Function.iterate_one, hs]
    exact hne⟩

theorem ReachesWithin.trans {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool}
    {input : List Bool} {B : ℕ}
    {c₁ c₂ c₃ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (h12 : ReachesWithin M emptyAns B c₁ c₂) (h23 : ReachesWithin M emptyAns B c₂ c₃) :
    ReachesWithin M emptyAns B c₁ c₃ := by
  obtain ⟨τ₁, heq₁, hr₁, hnb₁⟩ := h12
  obtain ⟨τ₂, heq₂, hr₂, hnb₂⟩ := h23
  refine ⟨τ₁ + τ₂, by rw [runFrom_add, heq₁, heq₂], fun s hs => ?_, fun s hpos hs => ?_⟩
  · by_cases hle : s ≤ τ₁
    · exact hr₁ s hle
    · have hge : τ₁ ≤ s := by omega
      rw [← Nat.add_sub_of_le hge, runFrom_add, heq₁]
      exact hr₂ (s - τ₁) (by omega)
  · by_cases hle : s ≤ τ₁
    · exact hnb₁ s hpos hle
    · have hge : τ₁ ≤ s := by omega
      rw [← Nat.add_sub_of_le hge, runFrom_add, heq₁]
      exact hnb₂ (s - τ₁) (by omega) (by omega)

theorem ReachesWithin.mono {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool}
    {input : List Bool} {B₁ B₂ : ℕ}
    {c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hle : B₁ ≤ B₂) (h : ReachesWithin M emptyAns B₁ c₁ c₂) :
    ReachesWithin M emptyAns B₂ c₁ c₂ := by
  obtain ⟨τ, heq, hr, hnb⟩ := h
  refine ⟨τ, heq, fun s hs j => ?_, hnb⟩
  obtain ⟨hlo, hhi⟩ := hr s hs j
  omega

@[simp] theorem lmtCfg_wData (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (out : List Bool) (i : Fin (k + 1)) :
    wData (lmtCfg M st inPos dTapes mTapes heads out).workTapeSymbols i = dTapes i (heads i) := by
  simp [wData, Cfg.workTapeSymbols, lmtCfg]

@[simp] theorem lmtCfg_wMark (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (out : List Bool) (i : Fin (k + 1)) :
    wMark (lmtCfg M st inPos dTapes mTapes heads out).workTapeSymbols i = mTapes i (heads i) := by
  simp [wMark, Cfg.workTapeSymbols, lmtCfg]

end ConfigAndReachability

/-! ### Action-application normal forms on `lmtCfg` -/

section ActionApply

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}

private theorem apply_pairWorkAction_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (dIn : SignType)
    (dAct mAct : Fin (k + 1) → Option (Option Bool) × SignType)
    (hsame : ∀ i, (dAct i).2 = (mAct i).2) :
    Action.apply (Action.mk dIn (pairWorkAction dAct mAct) none st')
        (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' (moveInputPos inPos dIn)
        (fun i z => if z = heads i then (dAct i).1.getD (dTapes i z) else dTapes i z)
        (fun i z => if z = heads i then (mAct i).1.getD (mTapes i z) else mTapes i z)
        (fun i => heads i + ((dAct i).2 : ℤ)) out := by
  refine Cfg.ext rfl (by simp [Action.apply_inputPos, lmtCfg]) ?_ ?_
    (by simp [Action.apply_output, lmtCfg])
  · funext j z
    rw [Action.apply_workTapes_eq_ite]
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      simp [pairWorkAction, lmtCfg]
  · funext j
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      simp [Action.apply_workTapePos, pairWorkAction, lmtCfg, hsame]

private theorem apply_noopAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) :
    (noopAct (K := k + 1) st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes mTapes heads out := by
  refine Cfg.ext rfl (by simp [Action.apply_inputPos, noopAct, lmtCfg]) ?_ ?_
    (by simp [Action.apply_output, noopAct, lmtCfg])
  · funext j z
    rw [Action.apply_workTapes_eq_ite]
    simp only [noopAct, Option.getD_none, lmtCfg]
    exact ite_self _
  · funext j
    simp [Action.apply_workTapePos, noopAct, lmtCfg]

private theorem apply_singleMoveAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (i : Fin (k + 1)) (d : SignType) :
    (singleMoveAct i d st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes mTapes (Function.update heads i (heads i + (d : ℤ))) out := by
  dsimp only [singleMoveAct]
  rw [apply_pairWorkAction_lmtCfg M st st' inPos dTapes mTapes heads out 0 _ _ (fun _ => rfl)]
  simp only [moveInputPos_zero, Option.getD_none, ite_self]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem apply_markWriteAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (i : Fin (k + 1)) (val : Option Bool) :
    (markWriteAct i val st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes
        (Function.update mTapes i (Function.update (mTapes i) (heads i) val)) heads out := by
  dsimp only [markWriteAct]
  rw [apply_pairWorkAction_lmtCfg M st st' inPos dTapes mTapes heads out 0
    (fun _ => (none, 0)) (fun j => (if j = i then some val else none, 0)) (fun _ => rfl)]
  simp only [moveInputPos_zero, Option.getD_none, ite_self, SignType.coe_zero, add_zero]
  congr 1
  funext j z
  by_cases hj : j = i
  · subst hj
    by_cases hz : z = heads j <;> simp [hz]
  · simp [hj]

private theorem apply_allMarkWriteAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (vals : Fin (k + 1) → Option Bool) :
    (allMarkWriteAct vals st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes
        (fun i => Function.update (mTapes i) (heads i) (vals i)) heads out := by
  dsimp only [allMarkWriteAct]
  rw [apply_pairWorkAction_lmtCfg M st st' inPos dTapes mTapes heads out 0
    (fun _ => (none, 0)) (fun j => (some (vals j), 0)) (fun _ => rfl)]
  simp only [moveInputPos_zero, Option.getD_none, ite_self, SignType.coe_zero, add_zero]
  congr 1
  funext j z
  by_cases hz : z = heads j <;> simp [hz]

private theorem apply_lockstepMoveAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (dIn : SignType) (dW : Fin (k + 1) → SignType) :
    (lockstepMoveAct dIn dW st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' (moveInputPos inPos dIn) dTapes mTapes (fun i => heads i + (dW i : ℤ)) out := by
  simpa [lockstepMoveAct] using
    apply_pairWorkAction_lmtCfg M st st' inPos dTapes mTapes heads out dIn
      (fun j => (none, dW j)) (fun j => (none, dW j)) (fun _ => rfl)

theorem apply_dataWriteAct_lmtCfg (st st' : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ) (out : List Bool) (wr : Fin (k + 1) → Option (Option Bool)) :
    (dataWriteAct wr st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos
        (fun i z => if z = heads i then (wr i).getD (dTapes i z) else dTapes i z)
        mTapes heads out := by
  simpa [dataWriteAct, moveInputPos_zero] using
    apply_pairWorkAction_lmtCfg M st st' inPos dTapes mTapes heads out 0
      (fun j => (wr j, 0)) (fun _ => (none, 0)) (fun _ => rfl)

/-- No scan-loop exit state is `.boot`. -/
@[simp] theorem scanExit_ne_boot (id : ScanId (k + 1)) : scanExit M id ≠ .boot := by
  cases id <;> dsimp only [scanExit] <;>
    first | (intro h; cases h) | (split_ifs <;> intro h <;> cases h)

theorem lmt_reaches_noop (emptyAns : Bool) {B : ℕ} {q q' : LmtState (k + 1) State M}
    {inPos : Fin (input.length + 2)} {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool}
    {heads : Fin (k + 1) → ℤ} {out : List Bool}
    (hir : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols = noopAct (some q'))
    (hne : q' ≠ .boot := by simp) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos dTapes mTapes heads out) := by
  refine ReachesWithin.step ?_ hir hir (by simp [lmtCfg, hne])
  rw [step_of_state (q := q) rfl, lmtTM_tr, htr]
  exact apply_noopAct_lmtCfg M _ _ _ _ _ _ _

private theorem lmt_reaches_singleMove (emptyAns : Bool) {B : ℕ} {q q' : LmtState (k + 1) State M}
    {inPos : Fin (input.length + 2)} {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool}
    {heads heads' : Fin (k + 1) → ℤ} {out : List Bool} {i : Fin (k + 1)} {d : SignType}
    (hir1 : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (hir2 : InRange B (lmtCfg M (some q') inPos dTapes mTapes heads' out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols =
      singleMoveAct i d (some q'))
    (hupd : Function.update heads i (heads i + (d : ℤ)) = heads')
    (hne : q' ≠ .boot := by simp) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos dTapes mTapes heads' out) := by
  refine ReachesWithin.step ?_ hir1 hir2 (by simp [lmtCfg, hne])
  rw [step_of_state (q := q) rfl, lmtTM_tr, htr, apply_singleMoveAct_lmtCfg, hupd]

theorem lmt_reaches_lockstep (emptyAns : Bool) {B : ℕ} {q q' : LmtState (k + 1) State M}
    {inPos inPos' : Fin (input.length + 2)} {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool}
    {heads heads' : Fin (k + 1) → ℤ} {out : List Bool} {dIn : SignType}
    {dW : Fin (k + 1) → SignType}
    (hir1 : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (hir2 : InRange B (lmtCfg M (some q') inPos' dTapes mTapes heads' out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols =
      lockstepMoveAct dIn dW (some q'))
    (hin : moveInputPos inPos dIn = inPos')
    (hhd : (fun i => heads i + (dW i : ℤ)) = heads')
    (hne : q' ≠ .boot := by simp) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos' dTapes mTapes heads' out) := by
  refine ReachesWithin.step ?_ hir1 hir2 (by simp [lmtCfg, hne])
  rw [step_of_state (q := q) rfl, lmtTM_tr, htr, apply_lockstepMoveAct_lmtCfg, hin, hhd]

end ActionApply

/-! ### Generic Fredkin scan loops, fence extension, and boot -/

section ScanAndFence

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}

/-- Generic execution theorem for any 3-state Fredkin scan loop (`scanEnter → … → scanExit`). -/
theorem lmt_scanLoop_run {B : ℕ} (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (len : ℕ) (hlen : 1 ≤ len)
    (hother : ∀ j : Fin (k + 1), j ≠ scanTape id → -(B : ℤ) ≤ heads j ∧ heads j ≤ (B : ℤ))
    (hrange : ∀ u ≤ len, -(B : ℤ) ≤ heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ) ∧
      heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ) ≤ (B : ℤ))
    (hstart : scanKeep id (mTapes (scanTape id) (heads (scanTape id)))
      (dTapes (scanTape id) (heads (scanTape id))) = false)
    (hmid : ∀ u, 0 < u → u < len →
      scanKeep id (mTapes (scanTape id) (heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ)))
        (dTapes (scanTape id) (heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ))) = true)
    (hend : scanKeep id (mTapes (scanTape id) (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ)))
      (dTapes (scanTape id) (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ))) = false) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some (.scanEnter id)) inPos dTapes mTapes heads [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes mTapes
        (Function.update heads (scanTape id)
          (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ))) []) := by
  let i := scanTape id
  let d := scanDir id
  let z0 := heads i
  have hB_st : ∀ (st : Option (LmtState (k + 1) State M)) (u : ℕ), u ≤ len →
      InRange B (lmtCfg M st inPos dTapes mTapes
        (Function.update heads i (z0 + (u : ℤ) * (d : ℤ))) []) := fun _ u hu =>
    inRange_lmtCfg fun j => by
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using hrange u hu
      · rw [Function.update_of_ne hj]
        exact hother j hj
  have hB0 : ∀ st, InRange B (lmtCfg M st inPos dTapes mTapes heads []) := fun st => by
    simpa [z0] using hB_st st 0 (Nat.zero_le _)
  have hstep1 := lmt_reaches_noop M emptyAns (q := .scanEnter id) (q' := .scanMove id) (hB0 _) (by
    dsimp only [lmtTr]
    rw [lmtCfg_wMark, lmtCfg_wData, hstart, ite_eq_right (by decide)])
  have hstep2 := lmt_reaches_singleMove M emptyAns (q := .scanMove id) (q' := .scanTest id)
    (hB0 _) (hB_st _ 1 hlen) rfl (by
      funext j
      by_cases hj : j = i <;> simp [hj, z0, i, d])
  have hloop : ∀ rem : ℕ, rem < len →
      ReachesWithin M emptyAns B
        (lmtCfg M (some (.scanTest id)) inPos dTapes mTapes
          (Function.update heads i (z0 + ((len - rem : ℕ) : ℤ) * (d : ℤ))) [])
        (lmtCfg M (some (scanExit M id)) inPos dTapes mTapes
          (Function.update heads i (z0 + (len : ℤ) * (d : ℤ))) []) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact lmt_reaches_noop M emptyAns (hB_st _ len le_rfl) (by
        dsimp only [lmtTr]
        rw [lmtCfg_wMark, lmtCfg_wData, Function.update_self, hend, ite_eq_right (by decide)])
    | succ rem ih =>
      intro hlt
      let u := len - (rem + 1)
      have hu_succ : u + 1 = len - rem := by omega
      have hs1 := lmt_reaches_noop M emptyAns (q := .scanTest id) (q' := .scanMove id)
        (hB_st _ u (by omega)) (by
          dsimp only [lmtTr]
          rw [lmtCfg_wMark, lmtCfg_wData, Function.update_self, hmid u (by omega) (by omega),
            ite_eq_left rfl])
      have hs2 := lmt_reaches_singleMove M emptyAns (q := .scanMove id) (q' := .scanTest id)
        (hB_st _ u (by omega)) (hB_st _ (len - rem) (by omega)) rfl (by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, ← hu_succ, i, d]
            push_cast
            ring
          · simp [Function.update_of_ne hj, i])
      exact (hs1.trans hs2).trans (ih (by omega))
  exact (hstep1.trans hstep2).trans
    (by simpa only [show len - (len - 1) = 1 by omega] using hloop (len - 1) (by omega))

private theorem fenceTape_update_pos (S : ℕ) :
    Function.update (fenceTape S) ((S : ℤ) + 1) (some false) = fun z =>
      if z = 0 then some true
      else if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) + 1 then some false
      else none := by
  funext z
  simp only [Function.update_apply, fenceTape]
  split_ifs <;> first | rfl | omega

private theorem fenceTape_update_neg (S : ℕ) :
    Function.update (Function.update (fenceTape S) ((S : ℤ) + 1) (some false))
      (-((S : ℤ) + 1)) (some false) = fenceTape (S + 1) := by
  rw [fenceTape_update_pos]
  funext z
  simp only [Function.update_apply, fenceTape]
  split_ifs <;> first | rfl | omega

private theorem inRange_origin_update {B : ℕ} (st : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2)) (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (z : ℤ) (hz : -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)) :
    InRange B (lmtCfg M st inPos dTapes mTapes (Function.update (originHeads (k + 1)) i z) []) :=
  inRange_lmtCfg fun j => by
    by_cases hj : j = i
    · subst hj
      simpa only [Function.update_self] using hz
    · rw [Function.update_of_ne hj]
      dsimp only [originHeads]
      omega

/-- Single-side fence extension (`extGo → extMark → extStep → extRet`) for either the positive
or negative endpoint of marker tape `i`. -/
private theorem lmt_extFence_side (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes mTapes mTapes' : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (goId retId : ScanId (k + 1)) (markSt stepSt : LmtState (k + 1) State M)
    (dOut : SignType) (zMark zOvershoot : ℤ)
    (hgo_tape : scanTape goId = i) (hgo_dir : scanDir goId = dOut)
    (hgo_keep : scanKeep goId = keepFalse) (hgo_exit : scanExit M goId = markSt)
    (hret_tape : scanTape retId = i) (hret_dir : scanDir retId = -dOut)
    (hret_keep : scanKeep retId = keepFalse)
    (hd_cases : (dOut = .pos ∧ zMark = (S : ℤ) + 1 ∧ zOvershoot = (S : ℤ) + 2) ∨
      (dOut = .neg ∧ zMark = -((S : ℤ) + 1) ∧ zOvershoot = -((S : ℤ) + 2)))
    (hm_mark : ∀ inp w, lmtTr M emptyAns markSt inp w =
      markWriteAct i (cycleOptBoolInv (wMark w i)) (some stepSt))
    (hm_step : ∀ inp w, lmtTr M emptyAns stepSt inp w =
      singleMoveAct i dOut (some (.scanEnter retId)))
    (hm_upd : Function.update mTapes i (Function.update (mTapes i) zMark (some false)) = mTapes')
    (hm0 : mTapes i 0 = some true)
    (hm_mid : ∀ u : ℕ, 0 < u → u < S + 1 → mTapes i ((u : ℤ) * (dOut : ℤ)) = some false)
    (hm_end : mTapes i zMark = none)
    (hm'_over : mTapes' i zOvershoot = none)
    (hm'_mid : ∀ u : ℕ, 0 < u → u < S + 2 →
      mTapes' i (zOvershoot + (u : ℤ) * ((-dOut : SignType) : ℤ)) = some false)
    (hm'_0 : mTapes' i 0 = some true) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter goId)) inPos dTapes mTapes (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M retId)) inPos dTapes mTapes' (originHeads (k + 1)) []) := by
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  have hz : (0 : ℤ) + ((S + 1 : ℕ) : ℤ) * (dOut : ℤ) = zMark := by
    rcases hd_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have hstep_z : zMark + (dOut : ℤ) = zOvershoot := by
    rcases hd_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp <;> ring
  have hret_z : zOvershoot + ((S + 2 : ℕ) : ℤ) * ((-dOut : SignType) : ℤ) = 0 := by
    rcases hd_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have h1 := lmt_scanLoop_run M emptyAns (B := S + 2) goId inPos dTapes mTapes h0 (S + 1)
    (by omega)
    (fun _ _ => by
      dsimp only [h0, originHeads]
      omega)
    (fun u hu => by
      rw [hgo_tape, hgo_dir]
      dsimp only [h0, originHeads]
      rcases hd_cases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp <;> omega)
    (by simp [hgo_tape, hgo_keep, keepFalse, h0, hm0])
    (fun u hu1 hu2 => by simp [hgo_tape, hgo_dir, hgo_keep, keepFalse, h0, hm_mid u hu1 hu2])
    (by
      rw [hgo_tape, hgo_dir, hgo_keep]
      change keepFalse (mTapes i ((0 : ℤ) + ((S + 1 : ℕ) : ℤ) * (dOut : ℤ))) _ = false
      rw [hz, hm_end]
      rfl)
  simp only [hgo_exit, hgo_tape, hgo_dir, h0, hz] at h1
  have hir_m (st) (mT) : InRange (S + 2)
      (lmtCfg M st inPos dTapes mT (Function.update h0 i zMark) []) :=
    inRange_origin_update M st inPos dTapes mT i zMark
      (by rcases hd_cases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega)
  have hir_o (st) : InRange (S + 2)
      (lmtCfg M st inPos dTapes mTapes' (Function.update h0 i zOvershoot) []) :=
    inRange_origin_update M st inPos dTapes mTapes' i zOvershoot
      (by rcases hd_cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega)
  have h2 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some markSt) inPos dTapes mTapes (Function.update h0 i zMark) [])
      (lmtCfg M (some stepSt) inPos dTapes mTapes' (Function.update h0 i zMark) []) :=
    ReachesWithin.step (by
      rw [step_of_state (q := markSt) rfl, lmtTM_tr, hm_mark, lmtCfg_wMark, Function.update_self,
        hm_end, cycleOptBoolInv_none, apply_markWriteAct_lmtCfg, Function.update_self, hm_upd])
      (hir_m _ _) (hir_m _ _) (by
        simp only [lmtCfg, ne_eq, Option.some.injEq]
        rintro rfl
        have h := congrArg Action.state (hm_step none (fun _ => none))
        simp [lmtTr, noopAct, singleMoveAct] at h)
  have h3 := lmt_reaches_singleMove M emptyAns (hir_m _ _) (hir_o _) (hm_step _ _) (by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hstep_z]
    · simp [Function.update_of_ne hj])
  have h4 := lmt_scanLoop_run M emptyAns (B := S + 2) retId inPos dTapes mTapes'
    (Function.update h0 i zOvershoot) (S + 2) (by omega)
    (fun j hj => by
      rw [Function.update_of_ne (hret_tape ▸ hj)]
      dsimp only [h0, originHeads]
      omega)
    (fun u hu => by
      simp only [hret_tape, hret_dir, Function.update_self]
      rcases hd_cases with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp <;> omega)
    (by simp [hret_tape, hret_keep, keepFalse, Function.update_self, hm'_over])
    (fun u hu1 hu2 => by
      rw [hret_tape, hret_dir, hret_keep, Function.update_self, hm'_mid u hu1 hu2]
      rfl)
    (by
      rw [hret_tape, hret_dir, hret_keep, Function.update_self, hret_z, hm'_0]
      rfl)
  have hupd : Function.update (Function.update h0 i zOvershoot) i
      (zOvershoot + ((S + 2 : ℕ) : ℤ) * ((-dOut : SignType) : ℤ)) = h0 := by
    rw [Function.update_idem, hret_z]
    exact Function.update_eq_self i h0
  simp only [hret_tape, hret_dir, Function.update_self, hupd] at h4
  exact ((h1.trans h2).trans h3).trans h4

/-- Extending fence `S` to `S + 1` on a single marker tape `i`. -/
private theorem lmt_extFence_tape (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (hmi : mTapes i = fenceTape S) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter (.extGoR i))) inPos dTapes mTapes (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M (.extRetR i))) inPos dTapes
        (Function.update mTapes i (fenceTape (S + 1))) (originHeads (k + 1)) []) := by
  let mT1 := Function.update mTapes i (Function.update (fenceTape S) ((S : ℤ) + 1) (some false))
  let mT2 := Function.update mTapes i (fenceTape (S + 1))
  have hright := lmt_extFence_side M emptyAns S inPos dTapes mTapes mT1 i
    (.extGoR i) (.extRetL i) (.extMarkR i) (.extStepR i) .pos ((S : ℤ) + 1) ((S : ℤ) + 2)
    rfl rfl rfl rfl rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [mT1, hmi])
    (by simp [hmi, fenceTape])
    (fun u hu1 hu2 => by
      simp only [hmi, fenceTape, signType_coe_pos, mul_one]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [hmi, fenceTape]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [mT1, Function.update_self, fenceTape_update_pos]
      split_ifs <;> first | rfl | omega)
    (fun u hu1 hu2 => by
      simp only [mT1, Function.update_self, fenceTape_update_pos, SignType.coe_neg,
        signType_coe_pos]
      split_ifs <;> first | rfl | omega)
    (by simp [mT1, fenceTape_update_pos])
  have hleft := lmt_extFence_side M emptyAns S inPos dTapes mT1 mT2 i
    (.extGoL i) (.extRetR i) (.extMarkL i) (.extStepL i) .neg (-((S : ℤ) + 1)) (-((S : ℤ) + 2))
    rfl rfl rfl rfl rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by simp only [mT1, mT2, Function.update_idem, Function.update_self, fenceTape_update_neg])
    (by simp [mT1, fenceTape_update_pos])
    (fun u hu1 hu2 => by
      simp only [mT1, Function.update_self, fenceTape_update_pos, signType_coe_neg]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [mT1, Function.update_self, fenceTape_update_pos]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [mT2, Function.update_self, fenceTape]
      split_ifs <;> first | rfl | omega)
    (fun u hu1 hu2 => by
      simp only [mT2, Function.update_self, fenceTape, SignType.coe_neg, signType_coe_neg]
      split_ifs <;> first | rfl | omega)
    (by simp [mT2, fenceTape])
  exact hright.trans hleft

/-- The 3-step `peekStartR b → peekTest b → peekBackL → scanEnter (.invRetTrue (Fin.last k) none)`
probe distinguishing initial boot (`S = 0`, `b = false`) from fence extension (`S ≥ 1`,
`b = true`). -/
private theorem lmt_peek_run {B : ℕ} (hB : 1 ≤ B) (S : ℕ) (b : Bool)
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (hb : decide (fenceTape S 1 = some false) = b) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some (.peekStartR b)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) inPos dTapes
        (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hir0 (st) : InRange B (lmtCfg M st inPos dTapes mF h0 []) :=
    inRange_lmtCfg fun _ => by
      dsimp only [h0, originHeads]
      omega
  have hir1 (st) : InRange B (lmtCfg M st inPos dTapes mF (Function.update h0 0 1) []) :=
    inRange_origin_update M st inPos dTapes mF 0 1 (by omega)
  have hp1 := lmt_reaches_singleMove M emptyAns (q := .peekStartR b) (q' := .peekTest b)
    (hir0 _) (hir1 _) rfl (by simp [h0])
  have hp2 := lmt_reaches_noop M emptyAns (q := .peekTest b) (q' := .peekBackL) (hir1 _) (by
    dsimp only [lmtTr]
    rw [lmtCfg_wMark, Function.update_self]
    simp [mF, hb])
  have hp3 := lmt_reaches_singleMove M emptyAns (q := .peekBackL)
    (q' := .scanEnter (.invRetTrue (Fin.last k) none)) (hir1 _) (hir0 _) rfl (by
      funext j
      by_cases hj : j = 0 <;> simp [hj, h0])
  exact (hp1.trans hp2).trans hp3

/-- Full fence extension from `atCInit none` (with `fenceTape S`) to
`scanEnter (.invRetTrue (Fin.last k) none)` (with `fenceTape (S + 1)`), staying in
`InRange (S + 2)`. -/
theorem lmt_extFence_run (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.atCInit none)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) inPos dTapes
        (fun _ => fenceTape (S + 1)) (originHeads (k + 1)) []) := by
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  have hir0 : InRange (S + 2)
      (lmtCfg M (some (.atCInit none)) inPos dTapes (fun _ => fenceTape S) h0 []) :=
    inRange_lmtCfg fun _ => by
      dsimp only [h0, originHeads]
      omega
  have hstep0 := lmt_reaches_noop M emptyAns (q := .atCInit none) (q' := .scanEnter (.extGoR 0))
    hir0 rfl
  let mAt (n : ℕ) : Fin (k + 1) → ℤ → Option Bool :=
    fun j => if j.val < n then fenceTape (S + 1) else fenceTape S
  have hiter : ∀ n ≤ k + 1,
      ReachesWithin M emptyAns (S + 2)
        (lmtCfg M (some (.scanEnter (.extGoR 0))) inPos dTapes (fun _ => fenceTape S) h0 [])
        (lmtCfg M (some (if h : n < k + 1 then .scanEnter (.extGoR ⟨n, h⟩) else .peekStartR true))
          inPos dTapes (mAt n) h0 []) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hm0 : mAt 0 = fun _ => fenceTape S := funext fun j => by simp [mAt]
      rw [dite_eq_left (Nat.zero_lt_succ k), hm0]
      exact ReachesWithin.refl hir0
    | succ n ih =>
      intro hn
      have hlt : n < k + 1 := by omega
      have hprev := ih (by omega)
      rw [dite_eq_left hlt] at hprev
      have hstep := lmt_extFence_tape M emptyAns S inPos dTapes (mAt n) ⟨n, hlt⟩ (by simp [mAt])
      have hm_next : Function.update (mAt n) ⟨n, hlt⟩ (fenceTape (S + 1)) = mAt (n + 1) := by
        funext j
        by_cases hj : j = ⟨n, hlt⟩
        · subst hj
          simp [mAt]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ n := fun heq => hj (Fin.ext heq)
          simp only [mAt, show (j.val < n) ↔ (j.val < n + 1) by omega]
      rw [hm_next] at hstep
      exact hprev.trans hstep
  have hall := hiter (k + 1) le_rfl
  rw [dite_eq_right (lt_irrefl _),
    show mAt (k + 1) = fun _ => fenceTape (S + 1) from
      funext fun j => by simp only [mAt, j.isLt, ↓reduceIte]] at hall
  have hpeek := lmt_peek_run M emptyAns (B := S + 2) (by omega) (S + 1) true inPos dTapes (by
    simp only [fenceTape]
    split_ifs <;> first | rfl | omega)
  exact (hstep0.trans hall).trans hpeek

/-- Boot sequence on non-empty input `1 ≤ input.length`: creates `fenceTape 0` on all `k + 1`
marker tapes and enters `scanEnter (.invRetTrue (Fin.last k) none)` staying in `InRange 1`. -/
theorem lmt_boot_run (hne : 1 ≤ input.length) :
    ReachesWithin M emptyAns 1
      ((lmtTM M emptyAns).initCfg input)
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) (initInputPos hne)
        (fun _ _ => none) (fun _ => fenceTape 0) (originHeads (k + 1)) []) := by
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  let p1 : Fin (input.length + 2) := initInputPos hne
  have hinit_eq : (lmtTM M emptyAns).initCfg input =
      lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 [] := by
    refine Cfg.ext rfl (Fin.ext rfl) ?_ ?_ rfl
    · funext j z
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [lmtCfg, Cfg.init]
    · funext j
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [lmtCfg, Cfg.init, h0]
  rw [hinit_eq]
  have hir0 (st) (mT) : InRange 1 (lmtCfg M st p1 (fun _ _ => none) mT h0 []) :=
    inRange_lmtCfg fun _ => by
      dsimp only [h0, originHeads]
      omega
  have hs1 := lmt_reaches_noop M emptyAns (q := .boot) (q' := .bootMark) (hir0 _ _) (by
    have hin : (lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 []).inputSymbol =
        some (input[0]'(by omega)) :=
      inputSymbolInner (cfg := lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 [])
        0 rfl (by omega)
    rw [hin]
    rfl)
  have hs2 : ReachesWithin M emptyAns 1
      (lmtCfg M (some .bootMark) p1 (fun _ _ => none) (fun _ _ => none) h0 [])
      (lmtCfg M (some (.peekStartR false)) p1 (fun _ _ => none) (fun _ => fenceTape 0) h0 []) :=
    ReachesWithin.step (by
      rw [step_of_state (q := .bootMark) rfl, lmtTM_tr]
      dsimp only [lmtTr]
      rw [apply_allMarkWriteAct_lmtCfg]
      congr 1
      funext i z
      rw [lmtCfg_wMark]
      simp only [h0, originHeads, cycleOptBool_none, fenceTape, Function.update_apply]
      split_ifs <;> first | rfl | omega) (hir0 _ _) (hir0 _ _)
  exact (hs1.trans hs2).trans
    (lmt_peek_run M emptyAns (B := 1) le_rfl 0 false p1 (fun _ _ => none) (by simp [fenceTape]))

end ScanAndFence

end Cslib.Complexity.LangeMcKenzieTapp
