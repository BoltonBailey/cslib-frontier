/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Countdown
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Logspace input recomputation for `CountingStackMachine`

Pulls back a `Turing.CountingStackMachine` across a logspace-computable input transformation
`f : α → β` by recomputing `encB (f a)` on demand whenever the machine queries an input bit, then
compiles the resulting logspace `CountingStackMachine` to a native `Turing.CountingAuxPDA` via
`Turing.CountingStackMachine.exists_countingAuxPDA_logSpace`.

## Main results

* `Turing.CountingStackMachine.exists_countingAuxPDA_logSpace_recompute`: composes a
  logspace-computable input map with a logarithmic-space, polynomial-time `CountingStackMachine`,
  preserving exact accepting-branch counts in a native `CountingAuxPDA`.
-/

namespace Turing.CountingStackMachine

open MultiTapeTM MultiTapeTM.Universal MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.ForMathlib.List (foldl_countdown)

/-- State of a `CountingStackMachine` whose input bits are recomputed on demand by `d`. -/
private structure RecomputeStackState (σ : Type) where
  inner : σ
  cfg : SCfg
  count : ℕ
  found : Bool
  op : AuxPDA.StackOp BitStackSym

private enc_structure eRecomputeStack (σ : Type) (encS : σ ↪ List Bool) :
    RecomputeStackState σ where
  inner : encS, cfg : eCfg, count : encNat, found : encBool, op : encStackOp

private def recomputeStackStart {σ : Type} (M : CountingStackMachine σ) (d : Desc) (s : σ) :
    RecomputeStackState σ :=
  ⟨s, Universal.init d, M.query s + 1, false, M.stackOp s⟩

private def RecomputeStackState.answer {σ : Type} (s : RecomputeStackState σ) : Option Bool :=
  if s.count = 0 then some s.found else none

private def recomputeStackNext {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    (p : RecomputeStackState σ × StepEnv) : RecomputeStackState σ :=
  let ⟨s, env⟩ := p
  if s.cfg.state.isSome then
    let stepRes := stepWith d s.cfg (nuSym s.cfg.inputPos env.readBit)
    let ticked := NondeterministicQueryMachine.tickOpt (s.count, s.found) stepRes.2
    ⟨s.inner, stepRes.1, ticked.1, ticked.2, .stay⟩
  else
    recomputeStackStart M d (M.next (s.inner, ⟨s.answer, env.topStack, env.choice⟩))

private def recomputeStack {σ : Type} (M : CountingStackMachine σ) (d : Desc) :
    CountingStackMachine (RecomputeStackState σ) where
  init := recomputeStackStart M d M.init
  query s := s.cfg.inputPos - 1
  halted s := M.halted s.inner
  accept s := M.accept s.inner
  branches s := !s.cfg.state.isSome && M.branches s.inner
  stackOp s := s.op
  next := recomputeStackNext M d

private def recomputeStackAt {σ : Type} (M : CountingStackMachine σ) (d : Desc) (x : List Bool)
    (m : σ) (r : ℕ) : RecomputeStackState σ :=
  let em := NondeterministicQueryMachine.emitted d x r
  let tk := em.foldl NondeterministicQueryMachine.tick (M.query m + 1, false)
  ⟨m, Universal.run d (x.map eBit) r, tk.1, tk.2, if r = 0 then M.stackOp m else .stay⟩

private theorem recomputeStackAt_answer {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ}
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) (m : σ) :
    (recomputeStackAt M d x m u).answer = y[M.query m]? := by
  simp only [RecomputeStackState.answer, recomputeStackAt, hy]
  unfold NondeterministicQueryMachine.tick
  rw [foldl_countdown (fun n => decide (n ≠ 0)) _ _ _ 0]
  simp only [show 0 < M.query m + 1 by omega, true_and, List.length_map, Nat.add_sub_cancel]
  by_cases hq : M.query m < y.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]
    simp only [show M.query m + 1 - y.length = 0 by omega,
      show M.query m + 1 ≤ y.length by omega, ↓reduceIte, Option.map_some, Option.getD_some]
    cases y[M.query m] <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    simp only [show M.query m + 1 - y.length ≠ 0 by omega, ↓reduceIte]

private theorem nuSym_readBit (x : List Bool) (cfg : SCfg) :
    nuSym cfg.inputPos x[cfg.inputPos - 1]? = inputSymbol (x.map eBit) cfg.inputPos := by
  simp only [nuSym, inputSymbol]
  split_ifs with h
  · rfl
  · rw [← List.map_drop, List.head?_map, List.head?_drop]

private theorem recomputeStack_step_lt {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    {x : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (m : σ) (stk : List BitStackSym) {r : ℕ} (hr : r < u) (b : Bool) :
    (recomputeStack M d).branches (recomputeStackAt M d x m r) = false ∧
    (recomputeStack M d).stepState x (recomputeStackAt M d x m r) stk b =
      recomputeStackAt M d x m (r + 1) ∧
    (recomputeStack M d).stackOp (recomputeStackAt M d x m (r + 1)) = .stay := by
  have hrun : (Universal.run d (x.map eBit) r).state.isSome = true := by
    rw [Option.isSome_iff_ne_none, ne_eq, hhalt]
    omega
  have htick : ∀ (p : ℕ × Bool) (o : Option ℕ),
      o.toList.foldl NondeterministicQueryMachine.tick p =
        NondeterministicQueryMachine.tickOpt p o := fun p o => by cases o <;> rfl
  refine ⟨by simp only [recomputeStack, recomputeStackAt, hrun, Bool.not_true, Bool.false_and], ?_,
    by simp only [recomputeStack, recomputeStackAt, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte]⟩
  simp only [CountingStackMachine.stepState, recomputeStack, recomputeStackNext, recomputeStackAt,
    hrun, ↓reduceIte, nuSym_readBit, ← step_eq_stepWith]
  simp only [Universal.run_succ, NondeterministicQueryMachine.emitted, List.range_succ,
    List.map_append, List.flatten_append, List.foldl_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, htick, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte]

private theorem recomputeStack_step_halt {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit)
    (m : σ) (stk : List BitStackSym) (b : Bool) :
    (recomputeStack M d).branches (recomputeStackAt M d x m u) = M.branches m ∧
    (recomputeStack M d).stepState x (recomputeStackAt M d x m u) stk b =
      recomputeStackAt M d x (M.stepState y m stk b) 0 ∧
    (recomputeStack M d).stackOp (recomputeStackAt M d x (M.stepState y m stk b) 0) =
      M.stackOp (M.stepState y m stk b) := by
  have hrun : (Universal.run d (x.map eBit) u).state.isSome = false := by
    rw [Bool.eq_false_iff, ne_eq, Option.isSome_iff_ne_none, not_not, hhalt]
  refine ⟨by simp only [recomputeStack, recomputeStackAt, hrun, Bool.not_false, Bool.true_and], ?_,
    by simp only [recomputeStack, recomputeStackAt, ↓reduceIte]⟩
  simp only [CountingStackMachine.stepState, recomputeStack, recomputeStackNext, recomputeStackAt,
    hrun, Bool.false_eq_true, ↓reduceIte]
  rw [show (⟨m, Universal.run d (x.map eBit) u, _, _, _⟩ : RecomputeStackState σ) =
      recomputeStackAt M d x m u from rfl, recomputeStackAt_answer M d hy m]
  rfl

/-- Stepping deterministically through `u - r` recomputation steps from `r` to `u` preserves
`HaltsIn` and exact `countAccept`. -/
private theorem recomputeStack_runTo_halt {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    {x : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    {m : σ} (hlive : M.halted m = false) (stk : List BitStackSym) {t : ℕ}
    (hEnd : (recomputeStack M d).HaltsIn x t (recomputeStackAt M d x m u) stk) :
    ∀ k ≤ u,
      (recomputeStack M d).HaltsIn x (k + t) (recomputeStackAt M d x m (u - k)) stk ∧
      (recomputeStack M d).countAccept x (k + t) (recomputeStackAt M d x m (u - k)) stk =
        (recomputeStack M d).countAccept x t (recomputeStackAt M d x m u) stk := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simpa only [Nat.zero_add, Nat.sub_zero] using hEnd, by simp⟩
  | succ k ih =>
    intro hk
    have hlt : u - (k + 1) < u := by omega
    have hsucc : u - (k + 1) + 1 = u - k := by omega
    obtain ⟨hbr, hst, hop⟩ := recomputeStack_step_lt M d hhalt m stk hlt false
    obtain ⟨hh, hc⟩ := ih (by omega)
    rw [hsucc] at hst hop
    have hhlive : (recomputeStack M d).halted (recomputeStackAt M d x m (u - (k + 1))) = false :=
      hlive
    refine ⟨?_, ?_⟩
    · rw [Nat.succ_add]
      refine .det hhlive hbr ?_
      simpa only [hst, hop, applySafeStackOp] using hh
    · rw [Nat.succ_add]
      simp only [CountingStackMachine.countAccept, hhlive, Bool.false_eq_true, ↓reduceIte, hbr,
        hst, hop, applySafeStackOp]
      exact hc

/-- Exact `HaltsIn` and `countAccept` preservation across on-demand recomputation. -/
private theorem recomputeStack_haltsIn_and_countAccept {σ : Type} (M : CountingStackMachine σ)
    (d : Desc) {x y : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) :
    ∀ {t m stk}, M.HaltsIn y t m stk →
      (recomputeStack M d).HaltsIn x ((u + 1) * t) (recomputeStackAt M d x m 0) stk ∧
      (recomputeStack M d).countAccept x ((u + 1) * t) (recomputeStackAt M d x m 0) stk =
        M.countAccept y t m stk := by
  intro t m stk hH
  induction hH with
  | @halt t m stk hh =>
    refine ⟨.halt hh, ?_⟩
    unfold CountingStackMachine.countAccept
    simp [recomputeStack, recomputeStackAt, hh]
  | @det t m stk hlive hdet _ ih =>
    obtain ⟨hh', hc'⟩ := ih
    obtain ⟨hbr, hst, hop⟩ := recomputeStack_step_halt M d hhalt hy m stk false
    have hAtU : (recomputeStack M d).HaltsIn x ((u + 1) * t + 1)
        (recomputeStackAt M d x m u) stk := by
      refine .det hlive (hbr.trans hdet) ?_
      simpa only [hst, hop] using hh'
    obtain ⟨hfull, hcnt⟩ := recomputeStack_runTo_halt M d hhalt hlive stk hAtU u le_rfl
    have hmul : u + ((u + 1) * t + 1) = (u + 1) * (t + 1) := by ring
    rw [Nat.sub_self, hmul] at hfull hcnt
    refine ⟨hfull, hcnt.trans ?_⟩
    have hbrU := hbr.trans hdet
    have hstepEq :
        (recomputeStack M d).countAccept x ((u + 1) * t + 1) (recomputeStackAt M d x m u) stk =
        (recomputeStack M d).countAccept x ((u + 1) * t)
          (recomputeStackAt M d x (M.stepState y m stk false) 0)
          (applySafeStackOp (M.stackOp (M.stepState y m stk false)) stk) := by
      conv_lhs => unfold CountingStackMachine.countAccept
      simp only [show (recomputeStack M d).halted (recomputeStackAt M d x m u) = false from hlive,
        Bool.false_eq_true, ↓reduceIte, hbrU, hst, hop]
    rw [hstepEq, hc']
    conv_rhs => unfold CountingStackMachine.countAccept
    simp only [hlive, Bool.false_eq_true, ↓reduceIte, hdet]
  | @branch t m stk hlive hbrM _ ih =>
    have hAtU : (recomputeStack M d).HaltsIn x ((u + 1) * t + 1)
        (recomputeStackAt M d x m u) stk := by
      refine .branch hlive ((recomputeStack_step_halt M d hhalt hy m stk false).1.trans hbrM)
        fun b => ?_
      obtain ⟨_, hst, hop⟩ := recomputeStack_step_halt M d hhalt hy m stk b
      simpa only [hst, hop] using (ih b).1
    obtain ⟨hfull, hcnt⟩ := recomputeStack_runTo_halt M d hhalt hlive stk hAtU u le_rfl
    have hmul : u + ((u + 1) * t + 1) = (u + 1) * (t + 1) := by ring
    rw [Nat.sub_self, hmul] at hfull hcnt
    refine ⟨hfull, hcnt.trans ?_⟩
    have hbrU := (recomputeStack_step_halt M d hhalt hy m stk false).1.trans hbrM
    obtain ⟨_, hst0, hop0⟩ := recomputeStack_step_halt M d hhalt hy m stk false
    obtain ⟨_, hst1, hop1⟩ := recomputeStack_step_halt M d hhalt hy m stk true
    have hstepEq :
        (recomputeStack M d).countAccept x ((u + 1) * t + 1) (recomputeStackAt M d x m u) stk =
        (recomputeStack M d).countAccept x ((u + 1) * t)
          (recomputeStackAt M d x (M.stepState y m stk false) 0)
          (applySafeStackOp (M.stackOp (M.stepState y m stk false)) stk) +
        (recomputeStack M d).countAccept x ((u + 1) * t)
          (recomputeStackAt M d x (M.stepState y m stk true) 0)
          (applySafeStackOp (M.stackOp (M.stepState y m stk true)) stk) := by
      conv_lhs => unfold CountingStackMachine.countAccept
      simp only [show (recomputeStack M d).halted (recomputeStackAt M d x m u) = false from hlive,
        Bool.false_eq_true, ↓reduceIte, hbrU, hst0, hop0, hst1, hop1]
    rw [hstepEq, (ih false).2, (ih true).2]
    conv_rhs => unfold CountingStackMachine.countAccept
    simp only [hlive, Bool.false_eq_true, ↓reduceIte, hbrM]

/-- Every state reachable by `recomputeStack M d` lies along a recomputation pass of a reachable
configuration of `M`. -/
private theorem recomputeStack_reachable_mem {σ : Type} (M : CountingStackMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ} (s0 : σ)
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) :
    ∀ {rs stk}, (recomputeStack M d).Reachable x (recomputeStackStart M d s0) rs stk →
      ∃ m r, r ≤ u ∧ M.Reachable y s0 m stk ∧ rs = recomputeStackAt M d x m r := by
  intro rs stk hr
  induction hr with
  | init => exact ⟨s0, 0, Nat.zero_le _, .init, rfl⟩
  | @det rs stk _ hlive hdet ih =>
    obtain ⟨m, r, hru, hm, rfl⟩ := ih
    rcases Nat.lt_or_eq_of_le hru with hlt | rfl
    · obtain ⟨_, hst, hop⟩ := recomputeStack_step_lt M d hhalt m stk hlt false
      exact ⟨m, r + 1, by omega, by simpa only [hst, hop, applySafeStackOp] using hm, hst⟩
    · obtain ⟨hbr, hst, hop⟩ := recomputeStack_step_halt M d hhalt hy m stk false
      exact ⟨M.stepState y m stk false, 0, Nat.zero_le _,
        by simpa only [hst, hop] using hm.det hlive (hbr.symm.trans hdet), hst⟩
  | @branch rs stk _ hlive hbr b ih =>
    obtain ⟨m, r, hru, hm, rfl⟩ := ih
    rcases Nat.lt_or_eq_of_le hru with hlt | rfl
    · have hbrF := (recomputeStack_step_lt M d hhalt m stk hlt b).1
      exact absurd (hbrF.symm.trans hbr) (by decide)
    · obtain ⟨hbrEq, hst, hop⟩ := recomputeStack_step_halt M d hhalt hy m stk b
      exact ⟨M.stepState y m stk b, 0, Nat.zero_le _,
        by simpa only [hst, hop] using hm.branch hlive (hbrEq.symm.trans hbr) b, hst⟩

attribute [local fun_prop] nuSym_budget

private theorem recomputeStack_next_inSpace {σ : Type} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ) (d : Desc)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hstackOp : ComputableInSpaceWithOutput M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length) :
    ComputableInSpaceWithOutput (recomputeStack M d).next
      (encProd (eRecomputeStack σ encS) encStepEnv) (eRecomputeStack σ encS)
      fun p => (encProd (eRecomputeStack σ encS) encStepEnv p).length := by
  let E := encProd (eRecomputeStack σ encS) encStepEnv
  have hstep : ComputableInSpaceWithOutput (fun q : RecomputeStackState σ × StepEnv =>
      stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2.readBit)) E (encProd eCfg eSym)
      fun q => (E q).length :=
    budget_comp_linear (f := fun q : RecomputeStackState σ × StepEnv =>
      ((d, q.1.cfg), nuSym q.1.cfg.inputPos q.2.readBit)) (of_inO stepWith_inO) (by space)
  have htick : ComputableInSpaceWithOutput (fun q : RecomputeStackState σ × StepEnv =>
      NondeterministicQueryMachine.tickOpt (q.1.count, q.1.found)
        (stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2.readBit)).2) E
      (encProd encNat encBool) fun q => (E q).length :=
    (by space : ComputableInSpaceWithOutput (fun q : RecomputeStackState σ × StepEnv =>
      let o := (stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2.readBit)).2
      if o.isSome then (q.1.count - 1, if decide (q.1.count = 1) then decide (o ≠ some 0)
        else q.1.found) else (q.1.count, q.1.found)) E (encProd encNat encBool)
      fun q => (E q).length).of_enc_eq fun q => by
        cases (stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2.readBit)).2 <;>
          simp [NondeterministicQueryMachine.tickOpt, NondeterministicQueryMachine.tick]
  space [recomputeStack, recomputeStackNext, recomputeStackStart, RecomputeStackState.answer]

private theorem recomputeStack_size_le {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ) (d : Desc) {y : α → List Bool} {u : α → ℕ}
    (start : α → σ) {cf cS cq : ℕ}
    (hhalt_d : ∀ a r, (Universal.run d ((enc a).map eBit) r).state = none ↔ u a ≤ r)
    (hy : ∀ a, NondeterministicQueryMachine.emitted d (enc a) (u a) = (y a).map eBit)
    (hcfg_le : ∀ a r, r ≤ u a →
      (eCfg (Universal.run d ((enc a).map eBit) r)).length ≤
        (12 * descLen d + 40) *
          (cf * (Nat.log2 (enc a).length + 1) + (encNat ((enc a).length + 1)).length + 1))
    (hS : ∀ a s stk, M.Reachable (y a) (start a) s stk →
      (encS s).length ≤ cS * (Nat.log2 (enc a).length + 1))
    (hcq : ∀ s, (encNat (M.query s)).length ≤ cq * ((encS s).length + 1)) :
    ∃ cR, ∀ a rs stk,
      (recomputeStack M d).Reachable (enc a) (recomputeStackStart M d (start a)) rs stk →
      (eRecomputeStack σ encS rs).length ≤ cR * (Nat.log2 (enc a).length + 1) := by
  set K := 12 * descLen d + 40
  refine ⟨2 * cS + 2 * K * (cf + 3) + 2 * cq * (cS + 1) + 24, fun a rs stk hreach => ?_⟩
  obtain ⟨m, r, hr, hmReach, rfl⟩ :=
    recomputeStack_reachable_mem M d (start a) (hhalt_d a) (hy a) hreach
  have hm := hS a m stk hmReach
  have hc_le : ((NondeterministicQueryMachine.emitted d (enc a) r).foldl
      NondeterministicQueryMachine.tick (M.query m + 1, false)).1 ≤ M.query m + 1 := by
    unfold NondeterministicQueryMachine.tick
    rw [foldl_countdown (fun n => decide (n ≠ 0)) _ _ _ 0]
    omega
  have hcfg := hcfg_le a r hr
  have hq := hcq m
  have hq1 : (encNat (M.query m + 1)).length ≤ (encNat (M.query m)).length + 1 :=
    length_encNat_add_le _ 1
  have hn : (encNat ((enc a).length + 1)).length ≤ Nat.log2 (enc a).length + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hop : (encStackOp (if r = 0 then M.stackOp m else .stay)).length ≤ 3 :=
    length_encStackOp_le _
  have hL : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
  have h1 : cf * (Nat.log2 (enc a).length + 1) + (encNat ((enc a).length + 1)).length + 1 ≤
      (cf + 3) * (Nat.log2 (enc a).length + 1) := by nlinarith
  have h2 : (eCfg (Universal.run d ((enc a).map eBit) r)).length ≤
      K * ((cf + 3) * (Nat.log2 (enc a).length + 1)) := hcfg.trans (Nat.mul_le_mul_left K h1)
  have h3 : cq * ((encS m).length + 1) ≤
      cq * (cS * (Nat.log2 (enc a).length + 1) + (Nat.log2 (enc a).length + 1)) :=
    Nat.mul_le_mul_left cq (by omega)
  have hlen_rec : (eRecomputeStack σ encS (recomputeStackAt M d (enc a) m r)).length ≤
      2 * (encS m).length + 2 * (eCfg (Universal.run d ((enc a).map eBit) r)).length +
        2 * (encNat (M.query m + 1)).length + 12 := by
    have hcnt_len := length_encNat_mono hc_le
    enc_len [eRecomputeStack_apply, eRecomputeStackFields, recomputeStackAt]
  nlinarith

/-- **End-to-end `CountingStackMachine` compilation with logspace input recomputation:** if `f` is
computable in logspace and `M` halts on `encB (f a)` in polynomial abstract time and logarithmic
state size, then a single native `CountingAuxPDA` preserves exact accepting-branch counts in
`O(log n)` work space and polynomial all-branches time on `enc a`. -/
public theorem exists_countingAuxPDA_logSpace_recompute {α β σ : Type}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (hbranches : ComputableInSpaceWithOutput M.branches encS encBool fun s => (encS s).length)
    (hstackOp : ComputableInSpaceWithOutput M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length)
    {f : α → β} (hf : ComputableInLogSpace f enc encB)
    (start : α → σ)
    (hstart : ComputableInSpaceWithOutput start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a s stk, M.Reachable (encB (f a)) (start a) s stk →
      (encS s).length ≤ c * (Nat.log2 (enc a).length + 1))
    {T_abs : α → ℕ} (hpolyT : PolyBounded (fun a => (enc a).length) T_abs)
    (hhalt_abs : ∀ a, M.HaltsIn (encB (f a)) (T_abs a) (start a) []) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (A : CountingAuxPDA k Bool BitStackSym State) (c : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A.CountsInTimeAndSpace enc
        (fun a => M.countAccept (encB (f a)) (T_abs a) (start a) [])
        (fun a => c * (Nat.log2 (enc a).length + 1)) tNat := by
  classical
  obtain ⟨t, cf, kf, Sf, hfinSf, tm, htm⟩ := hf
  let := Fintype.ofFinite Sf
  obtain ⟨ef, hef⟩ := Countable.exists_injective_nat Sf
  set d := desc ⟨ef, hef⟩ eBit tm
  choose u _ hu using fun a => exists_haltsAt_of_runsInTime (let ⟨_, hTime, _⟩ := htm a; hTime)
  have hhalt_d (a : α) := run_desc_halted ⟨ef, hef⟩ tm (enc a) (hu a)
  have hy (a : α) :
      NondeterministicQueryMachine.emitted d (enc a) (u a) = (encB (f a)).map eBit :=
    (congrArg Prod.fst (simulate_eq d _ (u a))).symm.trans
      (simulate_desc_output ⟨ef, hef⟩ tm (enc a) (let ⟨hOut, _, _⟩ := htm a; hOut) (hu a))
  obtain ⟨d_u, hd_u⟩ :=
    MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log tm.toMultiTapeNTM cf
  have hu_poly (a : α) : u a ≤ polyClock d_u (enc a).length := by
    obtain ⟨_, hTime, hSpace⟩ := htm a
    have hrt : tm.toMultiTapeNTM.RunsInTime (enc a) (polyClock d_u (enc a).length) :=
      hd_u hSpace hTime
    by_contra hgt
    have hrun := (hu a).not_halted (show polyClock d_u (enc a).length < u a by omega)
    let p : tm.toMultiTapeNTM.ComputationPath (enc a) :=
      ⟨⟨polyClock d_u (enc a).length, fun i => tm.runFrom (tm.initCfg (enc a)) i.val,
        fun i => by simp [MultiTapeTM.step_iff, MultiTapeTM.runFrom_succ]⟩, rfl⟩
    exact hrun (hrt p (by simp [p, MultiTapeNTM.ComputationPath.time, MultiTapeNTM.RunPath.time]))
  obtain ⟨cS, hS⟩ := hsize
  obtain ⟨cq, hcq⟩ := hquery.length_le
  have hrec_size := recomputeStack_size_le (enc := enc) M d start hhalt_d hy
    (fun a r hr => (length_eCfg_le_cfgSpace d _ hr).trans
      (cfgSpace_desc_le ⟨ef, hef⟩ tm (enc a)
        (by
          obtain ⟨_, _, hSpace⟩ := htm a
          exact hSpace)
        (u a))) hS hcq
  have hpolyClock :
      PolyBounded (fun a : α => (enc a).length) (fun a => polyClock d_u (enc a).length) :=
    PolyBounded.of_forall_le (2 * 2 ^ d_u) d_u fun _ => by
      simp only [polyClock, mul_pow]
      rw [← mul_assoc]
  let timeRec (a : α) : ℕ := (polyClock d_u (enc a).length + 1) * T_abs a
  have hrec_spec (a : α) :
      (recomputeStack M d).HaltsIn (enc a) (timeRec a) (recomputeStackStart M d (start a)) [] ∧
      (recomputeStack M d).countAccept (enc a) (timeRec a) (recomputeStackStart M d (start a)) [] =
        M.countAccept (encB (f a)) (T_abs a) (start a) [] := by
    obtain ⟨hh, hc⟩ := recomputeStack_haltsIn_and_countAccept M d (hhalt_d a) (hy a) (hhalt_abs a)
    have hle : (u a + 1) * T_abs a ≤ timeRec a :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (hu_poly a) 1)
    exact ⟨CountingStackMachine.HaltsIn.mono _ _ hh hle,
      (CountingStackMachine.HaltsIn.countAccept_eq _ _ hh hle).trans hc⟩
  have hstartRec : ComputableInSpaceWithOutput (fun a => recomputeStackStart M d (start a))
      enc (eRecomputeStack σ encS) fun a => Nat.log2 (enc a).length + 1 :=
    eRecomputeStack_mk_budget σ encS hstart (budget_const (Universal.init d))
      (budget_natSucc (budget_comp_linear hquery hstart)) (budget_const false)
      (budget_comp_linear hstackOp hstart)
  obtain ⟨k, State, hfinState, A, cA, tNat, hpolyNat, hcounts⟩ :=
    exists_countingAuxPDA_logSpace (enc := enc) (encS := eRecomputeStack σ encS)
      (recomputeStack M d) (by space [recomputeStack]) (by space [recomputeStack])
      (by space [recomputeStack]) (by space [recomputeStack]) (by space [recomputeStack])
      (recomputeStack_next_inSpace M d hquery hstackOp hnext)
      (fun a => recomputeStackStart M d (start a)) hstartRec hrec_size
      timeRec (by growth_poly) (fun a => (hrec_spec a).1)
  have hcntEq :
      (fun a => (recomputeStack M d).countAccept (enc a) (timeRec a)
        (recomputeStackStart M d (start a)) []) =
      (fun a => M.countAccept (encB (f a)) (T_abs a) (start a) []) :=
    funext fun a => (hrec_spec a).2
  exact ⟨k, State, hfinState, A, cA, tNat, hpolyNat, hcntEq ▸ hcounts⟩

end Turing.CountingStackMachine
