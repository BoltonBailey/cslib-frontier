/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Foundations.Semantics.LTS.RelSeries

/-!
# Counting auxiliary pushdown automata

`Turing.CountingAuxPDA` equips an auxiliary pushdown automaton with an ordered list of transition
occurrences at each local view (control state, input symbol, work-tape symbols, top stack symbol),
mirroring `Turing.MultiTapeCTM` and `Turing.MultiTapeCTM.CountsInSpace`. Repeated entries in the
transition list count as distinct branches.

A branch is a list of occurrence indices stopping at the first halted configuration. An out-of-range
index or an action attempting `StackOp.pop` on an empty stack fails (`step? = none`) and is never
counted as an accepting or rejecting branch. `CountingAuxPDA.HaltsWithin` requires every reachable
running configuration to have a nonempty transition list, every listed transition to avoid stack
underflow, and every branch to halt within the clock bound.

This is original machine infrastructure for cslib-frontier #7920 (Work Package 3), supplying the
exact accepting-path count behind `Cslib.Complexity.UAuxPDA` and `Cslib.Complexity.coUAuxPDA`.

## Main definitions

* `Turing.CountingAuxPDA`: counting auxiliary pushdown automaton with ordered transition lists.
* `Turing.CountingAuxPDA.toAuxPDA`: forget transition multiplicity to obtain an `AuxPDA`.
* `Turing.CountingAuxPDA.extendTapes`: run on selected work tapes with the caller's stack.
* `Turing.CountingAuxPDA.step?`, `Turing.CountingAuxPDA.lts`, `Turing.CountingAuxPDA.runBranch`,
  `Turing.CountingAuxPDA.branches`: occurrence-labelled transitions and bounded terminal branches.
* `Turing.CountingAuxPDA.HaltsWithin`: all-branches clock bound excluding stuck states and stack
  underflow.
* `Turing.CountingAuxPDA.branchCount`, `Turing.CountingAuxPDA.acceptCount`,
  `Turing.CountingAuxPDA.rejectCount`: exact terminal branch counts.
* `Turing.CountingAuxPDA.CountsInTimeAndSpace`: accepting-count witness with work space and
  all-branches clock bounds.
* `Turing.CountingAuxPDA.ofMultiTapeCTM`: embedding of a `MultiTapeCTM` with an unused stack.

## Main results

* `Turing.CountingAuxPDA.mem_branches_iff`: `branches` enumerates exactly the bounded first-halting
  traces.
* `Turing.CountingAuxPDA.runBranch_embedTapes`: embedding preserves every occurrence trace and the
  caller's other work tapes.
* `Turing.CountingAuxPDA.HaltsWithin.branches_eq`,
  `Turing.CountingAuxPDA.HaltsWithin.branchCount_eq`: sufficient clocks are stable under increase.
* `Turing.CountingAuxPDA.HaltsWithin.branchCount_pos_iff`: positive count equals existence of a
  halted unlabelled run path with the verdict.
* `Turing.CountingAuxPDA.CountsInTimeAndSpace.decidesInTimeAndSpace`: forgetting multiplicity gives
  a nondeterministic `AuxPDA` decider within the same space and time bounds.
* `Turing.CountingAuxPDA.ofMultiTapeCTM_acceptCount`,
  `Turing.CountingAuxPDA.ofMultiTapeCTM_haltsWithin_iff`: exact branch-count preservation from
  `MultiTapeCTM`.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
-/

@[expose] public section

namespace Turing

/-- A counting auxiliary pushdown automaton: at each local view (control state, input head symbol,
work-tape head symbols, top stack symbol), `tr` gives an ordered list of transition occurrences.
Repeated entries in the list count as distinct branches. -/
structure CountingAuxPDA (k : ℕ) (Symbol StackSym State : Type*) where
  /-- The initial control state. -/
  q₀ : State
  /-- Ordered list of transition occurrences at each local view. -/
  tr (q : State) (input : Option Symbol) (work : Fin k → Option Symbol)
    (top : Option StackSym) : List (AuxPDA.Action k Symbol StackSym State)

namespace CountingAuxPDA

open Cslib.LTS (IndexedPartialStep)

variable {k : ℕ} {Symbol StackSym State : Type*} {input : List Symbol}

/-- The ordered list of live transition occurrences at `cfg`; empty when halted. -/
def actions (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    List (AuxPDA.Action k Symbol StackSym State) :=
  match cfg.tapes.state with
  | none => []
  | some q => M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym

/-- Forget transition multiplicity to obtain the underlying nondeterministic `AuxPDA`. -/
def toAuxPDA (M : CountingAuxPDA k Symbol StackSym State) :
    AuxPDA k Symbol StackSym State where
  q₀ := M.q₀
  Tr q inp work top act := act ∈ M.tr q inp work top

/-- Execute occurrence `index` at `cfg`. Returns `none` when halted, out of range, or on stack
underflow. -/
def step? (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (index : ℕ) :
    Option (AuxPDA.Cfg k Symbol StackSym State input) :=
  ((M.actions cfg)[index]?).bind (fun act => act.apply? cfg)

/-- The labelled transition system of `M` on `input`, labelled by occurrence index. -/
def lts (M : CountingAuxPDA k Symbol StackSym State) (input : List Symbol) :
    Cslib.LTS (AuxPDA.Cfg k Symbol StackSym State input) ℕ where
  Tr cfg index next := M.step? cfg index = some next

/-- Replay a list of occurrence indices from `cfg`, stopping without padding after halting. -/
def runBranch (M : CountingAuxPDA k Symbol StackSym State) :
    AuxPDA.Cfg k Symbol StackSym State input → List ℕ →
      Option (AuxPDA.Cfg k Symbol StackSym State input) :=
  fun cfg choices => choices.foldlM M.step? cfg

@[simp]
theorem runBranch_nil (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    M.runBranch cfg [] = some cfg := rfl

theorem runBranch_cons (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (index : ℕ) (rest : List ℕ) :
    M.runBranch cfg (index :: rest) =
      (M.step? cfg index).bind (fun next => M.runBranch next rest) := rfl

theorem actions_of_halted (M : CountingAuxPDA k Symbol StackSym State)
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : cfg.Halted) :
    M.actions cfg = [] := by
  simp [actions, h]

theorem step?_of_halted (M : CountingAuxPDA k Symbol StackSym State)
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : cfg.Halted) (index : ℕ) :
    M.step? cfg index = none := by
  simp [step?, M.actions_of_halted h]

theorem runBranch_of_halted (M : CountingAuxPDA k Symbol StackSym State)
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : cfg.Halted) (choices : List ℕ) :
    M.runBranch cfg choices = if choices = [] then some cfg else none :=
  Cslib.LTS.foldlM_eq_if_nil_of_step_none M.step? (M.step?_of_halted h) choices

theorem runBranch_append (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (first second : List ℕ) :
    M.runBranch cfg (first ++ second) =
      (M.runBranch cfg first).bind (fun next => M.runBranch next second) :=
  List.foldlM_append

theorem runBranch_eq_some_iff (M : CountingAuxPDA k Symbol StackSym State)
    (cfg final : AuxPDA.Cfg k Symbol StackSym State input) (choices : List ℕ) :
    M.runBranch cfg choices = some final ↔ (M.lts input).MTr cfg choices final :=
  Cslib.LTS.foldlM_eq_some_iff_mTr M.step? cfg final choices

theorem step?_eq_some_iff (M : CountingAuxPDA k Symbol StackSym State)
    (cfg final : AuxPDA.Cfg k Symbol StackSym State input) (index : ℕ) :
    M.step? cfg index = some final ↔
      ∃ h : index < (M.actions cfg).length, (M.actions cfg)[index].apply? cfg = some final := by
  simp only [step?, Option.bind_eq_some_iff, List.getElem?_eq_some_iff]
  exact ⟨fun ⟨_, ⟨h, rfl⟩, hact⟩ => ⟨h, hact⟩, fun ⟨h, hact⟩ => ⟨_, ⟨h, rfl⟩, hact⟩⟩

/-- If every configuration offers at most one occurrence, any two complete traces from
the same configuration have the same occurrence list. -/
theorem runBranch_unique_of_actions_length_le_one (M : CountingAuxPDA k Symbol StackSym State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Symbol StackSym State input, (M.actions cfg).length ≤ 1)
    {cfg x y : AuxPDA.Cfg k Symbol StackSym State input} {first second : List ℕ}
    (hx : M.runBranch cfg first = some x) (hy : M.runBranch cfg second = some y)
    (hxh : x.Halted) (hyh : y.Halted) : first = second :=
  Cslib.LTS.foldlM_unique_of_step_unique M.step? (fun c a b _ _ ha hb => by
    have ha' := ((M.step?_eq_some_iff c _ a).mp ha).1
    have hb' := ((M.step?_eq_some_iff c _ b).mp hb).1
    have hle := hdet c
    omega) hx hy (M.step?_of_halted hxh) (M.step?_of_halted hyh)

private theorem runningStep_iff (M : CountingAuxPDA k Symbol StackSym State)
    {cfg next : AuxPDA.Cfg k Symbol StackSym State input} :
    (¬cfg.Halted ∧ M.toAuxPDA.Step cfg next) ↔ ∃ i, M.step? cfg i = some next := by
  cases hstate : cfg.tapes.state with
  | none => simp [AuxPDA.Cfg.Halted, Turing.Cfg.Halted, hstate, M.step?_of_halted hstate]
  | some q =>
    simp only [AuxPDA.Cfg.Halted, Turing.Cfg.Halted, AuxPDA.Step, hstate, toAuxPDA,
      step?_eq_some_iff, actions, List.mem_iff_getElem, reduceCtorEq, not_false_eq_true, true_and]
    exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hact⟩ => ⟨i, hi, hact⟩,
      fun ⟨i, hi, hact⟩ => ⟨_, ⟨i, hi, rfl⟩, hact⟩⟩

/-- Before halting, an unlabelled `toAuxPDA` step is precisely a valid occurrence index. -/
theorem step_toAuxPDA_iff (M : CountingAuxPDA k Symbol StackSym State)
    {cfg next : AuxPDA.Cfg k Symbol StackSym State input} (hrun : ¬cfg.Halted) :
    M.toAuxPDA.Step cfg next ↔ ∃ i, M.step? cfg i = some next :=
  (and_iff_right hrun).symm.trans M.runningStep_iff

/-- Enumerate all first-halting occurrence traces of length at most `fuel` starting from `cfg`.
Underflowing transitions (`apply? = none`) contribute no branches. -/
def branches (M : CountingAuxPDA k Symbol StackSym State) :
    ℕ → AuxPDA.Cfg k Symbol StackSym State input → Finset (List ℕ)
  | fuel, cfg => match cfg.tapes.state with
    | none => {[]}
    | some _ => match fuel with
      | 0 => ∅
      | fuel + 1 =>
        Finset.univ.biUnion fun index : Fin (M.actions cfg).length =>
          match (M.actions cfg)[index.val].apply? cfg with
          | none => ∅
          | some next => (M.branches fuel next).image (List.cons index.val)

/-- The indexed partial-step transition system induced by `M` on `input`. -/
private def indexedStep (M : CountingAuxPDA k Symbol StackSym State) (input : List Symbol) :
    IndexedPartialStep (AuxPDA.Cfg k Symbol StackSym State input) where
  halted cfg := cfg.tapes.state.isNone
  nexts cfg := (M.actions cfg).map (fun act => act.apply? cfg)
  nexts_of_halted h := by simp [M.actions_of_halted (Option.isNone_iff_eq_none.mp h)]

private theorem step?_eq_indexed (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (index : ℕ) :
    M.step? cfg index = (M.indexedStep input).step? cfg index := by
  cases h : (M.actions cfg)[index]? <;> simp [step?, indexedStep, IndexedPartialStep.step?, h]

private theorem runBranch_eq_indexed (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (choices : List ℕ) :
    M.runBranch cfg choices = (M.indexedStep input).runBranch cfg choices :=
  congrArg (fun f => choices.foldlM f cfg) (funext fun c => funext (M.step?_eq_indexed c))

private theorem branches_eq_indexed (M : CountingAuxPDA k Symbol StackSym State)
    (fuel : ℕ) (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    M.branches fuel cfg = (M.indexedStep input).branches fuel cfg := by
  induction fuel generalizing cfg with
  | zero =>
    cases hs : cfg.tapes.state <;> simp [branches, hs, indexedStep, IndexedPartialStep.branches]
  | succ fuel ih => cases hs : cfg.tapes.state with
    | none => simp [branches, hs, indexedStep, IndexedPartialStep.branches]
    | some _ =>
      ext choices
      have hrun : (M.indexedStep input).halted cfg = false := by simp [indexedStep, hs]
      have hnexts : (M.indexedStep input).nexts cfg =
          (M.actions cfg).map (fun act => act.apply? cfg) := rfl
      simp only [branches, hs, IndexedPartialStep.branches, hrun, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_iff, hnexts, List.length_map,
        List.getElem_map]
      refine exists_congr fun i => exists_congr fun hi => ?_
      cases (M.actions cfg)[i].apply? cfg <;> simp [ih]

theorem branches_of_halted (M : CountingAuxPDA k Symbol StackSym State)
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : cfg.Halted) (fuel : ℕ) :
    M.branches fuel cfg = {[]} :=
  (M.branches_eq_indexed fuel cfg).trans
    ((M.indexedStep input).branches_of_halted (Option.isNone_iff_eq_none.mpr h) fuel)

@[simp]
theorem nil_mem_branches (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (fuel : ℕ) :
    [] ∈ M.branches fuel cfg ↔ cfg.Halted := by
  rw [M.branches_eq_indexed, (M.indexedStep input).nil_mem_branches, indexedStep,
    Option.isNone_iff_eq_none, AuxPDA.Cfg.Halted, Turing.Cfg.Halted]

theorem cons_mem_branches (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (fuel index : ℕ) (rest : List ℕ) :
    index :: rest ∈ M.branches (fuel + 1) cfg ↔
      ∃ next, M.step? cfg index = some next ∧ rest ∈ M.branches fuel next := by
  simpa only [branches_eq_indexed, step?_eq_indexed] using
    (M.indexedStep input).cons_mem_branches cfg fuel index rest

/-- `branches` enumerates precisely the first-halting occurrence traces within `fuel` steps. -/
theorem mem_branches_iff (M : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (fuel : ℕ) (choices : List ℕ) :
    choices ∈ M.branches fuel cfg ↔ choices.length ≤ fuel ∧
      ∃ final, M.runBranch cfg choices = some final ∧ final.Halted := by
  simpa only [branches_eq_indexed, runBranch_eq_indexed, indexedStep, Option.isNone_iff_eq_none,
    AuxPDA.Cfg.Halted, Turing.Cfg.Halted] using
    (M.indexedStep input).mem_branches_iff cfg fuel choices

/-- A path of running `toAuxPDA` steps can be replayed by occurrence indices. -/
theorem exists_runBranch_of_runningPath (M : CountingAuxPDA k Symbol StackSym State)
    (p : RelSeries (M.toAuxPDA.runningStepRel input)) :
    ∃ indices, M.runBranch p.head indices = some p.last ∧ indices.length = p.length := by
  obtain ⟨indices, hr, hlen⟩ := Cslib.LTS.exists_mTr_of_relSeries (lts := M.lts input)
    (p.ofLE fun _ hs => M.runningStep_iff.mp hs)
  exact ⟨indices, (M.runBranch_eq_some_iff _ _ _).mpr hr, hlen⟩

/-- Every unlabelled path has an occurrence replay with the same endpoints. A path can
include stationary steps after halting, which are omitted from its occurrence replay. -/
theorem exists_runBranch_of_runPath (M : CountingAuxPDA k Symbol StackSym State)
    (p : M.toAuxPDA.RunPath input) : ∃ indices, M.runBranch p.head indices = some p.last := by
  by_cases hhalt : p.last.Halted
  · obtain ⟨q, hhead, hlast, _, _⟩ := p.exists_running hhalt
    obtain ⟨indices, hrun, _⟩ := M.exists_runBranch_of_runningPath q
    exact ⟨indices, by simpa only [hhead, hlast] using hrun⟩
  · obtain ⟨indices, hrun, _⟩ := M.exists_runBranch_of_runningPath
      ⟨p.length, p.toFun, fun j =>
        ⟨fun hj => hhalt (p.last_eq_of_halted j.castSucc hj ▸ hj), p.step j⟩⟩
    exact ⟨indices, hrun⟩

/-- The displacement of a work head during a replay is at most the number of occurrences. -/
theorem abs_workTapePos_sub_le_length (M : CountingAuxPDA k Symbol StackSym State)
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input} {indices : List ℕ}
    (h : M.runBranch cfg indices = some out) (i : Fin k) :
    |out.tapes.workTapePos i - cfg.tapes.workTapePos i| ≤ (indices.length : ℤ) := by
  induction indices generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj h
    simp
  | cons j indices ih =>
    obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hmove := AuxPDA.Step.workTapePos_le (M.runningStep_iff.mpr ⟨j, hstep⟩).2 i
    have hle := abs_sub_le (out.tapes.workTapePos i) (mid.tapes.workTapePos i)
      (cfg.tapes.workTapePos i)
    refine hle.trans ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact add_le_add (ih hrest) hmove

/-- A length bound on a replay increases a symmetric bound on the starting head coordinates
by at most that length. -/
theorem abs_workTapePos_le_of_length_le
    {machine : CountingAuxPDA k Symbol StackSym State}
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input}
    {r n : ℕ} {indices : List ℕ} (h : machine.runBranch cfg indices = some out)
    (hpos : ∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ)) (ht : indices.length ≤ n) :
    ∀ i, |out.tapes.workTapePos i| ≤ (r + n : ℕ) := by
  intro i
  have hmove := machine.abs_workTapePos_sub_le_length h i
  have htriangle := abs_add_le (out.tapes.workTapePos i - cfg.tapes.workTapePos i)
    (cfg.tapes.workTapePos i)
  rw [sub_add_cancel] at htriangle
  have hi := hpos i
  push_cast
  omega

/-- If all reachable work heads stay in fixed sets of cells, the space of every path
from the same entry is at most the sum of the sizes of those sets. -/
theorem space_le_of_runBranch (M : CountingAuxPDA k Symbol StackSym State)
    (p : M.toAuxPDA.RunPath input) (cells : Fin k → Finset ℤ)
    (h : ∀ indices out, M.runBranch p.head indices = some out →
      ∀ i, out.tapes.workTapePos i ∈ cells i) :
    p.space ≤ ∑ i, (cells i).card := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro z hz
  obtain ⟨c, ⟨j, hj⟩, rfl⟩ := p.mem_visitedByTapeHead.mp hz
  obtain ⟨indices, hr⟩ := M.exists_runBranch_of_runPath (p.take j)
  rw [RelSeries.head_take, RelSeries.last_take, hj] at hr
  exact h indices c hr i

/-- Bounding every reachable work head within a radius of its tape's fixed centre
bounds the number of visited cells on each tape. -/
theorem space_le_of_runBranch_headRadius (M : CountingAuxPDA k Symbol StackSym State)
    (p : M.toAuxPDA.RunPath input) (centre : Fin k → ℤ) (radius : ℕ)
    (h : ∀ indices out, M.runBranch p.head indices = some out →
      ∀ i, |out.tapes.workTapePos i - centre i| ≤ (radius : ℤ)) :
    p.space ≤ k * (2 * radius + 1) := by
  let cells (i : Fin k) := Finset.Icc (centre i - (radius : ℤ)) (centre i + (radius : ℤ))
  have hbound := M.space_le_of_runBranch p cells (fun indices out hr i => by
    have hi := abs_le.mp (h indices out hr i)
    apply Finset.mem_Icc.mpr
    constructor <;> omega)
  have hcard (i : Fin k) : (cells i).card = 2 * radius + 1 := by
    change (Finset.Icc (centre i - (radius : ℤ)) (centre i + (radius : ℤ))).card = _
    rw [Int.card_Icc]
    omega
  simpa only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id] using hbound

/-- A successful occurrence replay yields a path of running `toAuxPDA` steps. -/
theorem exists_runningPath_of_runBranch (M : CountingAuxPDA k Symbol StackSym State)
    {c d : AuxPDA.Cfg k Symbol StackSym State input} {indices : List ℕ}
    (h : M.runBranch c indices = some d) :
    ∃ p : RelSeries (M.toAuxPDA.runningStepRel input),
      p.head = c ∧ p.last = d ∧ p.length = indices.length := by
  obtain ⟨p, hhead, hlast, hlen⟩ := ((M.runBranch_eq_some_iff c d indices).mp h).exists_relSeries
  exact ⟨p.ofLE (fun _ hs => M.runningStep_iff.mpr hs), hhead, hlast, hlen⟩

private theorem exists_runPath_of_runBranch (M : CountingAuxPDA k Symbol StackSym State)
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input} {indices : List ℕ}
    (h : M.runBranch cfg indices = some out) :
    ∃ p : M.toAuxPDA.RunPath input, p.head = cfg ∧ p.last = out := by
  obtain ⟨run, hhead, hlast, _⟩ := M.exists_runningPath_of_runBranch h
  exact ⟨run.map ⟨id, fun hs => hs.2⟩, hhead, hlast⟩

/-- Occurrence replay leaves a work-tape cell unchanged if no reachable head visits it. -/
theorem runBranch_workTapes_eq_of_unvisited (M : CountingAuxPDA k Symbol StackSym State)
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input} {trace : List ℕ}
    (hrun : M.runBranch cfg trace = some out) (tape : Fin k) (cell : ℤ)
    (hpos : ∀ initialTrace reached, M.runBranch cfg initialTrace = some reached →
      cell ≠ reached.tapes.workTapePos tape) :
    out.tapes.workTapes tape cell = cfg.tapes.workTapes tape cell := by
  obtain ⟨p, hhead, hlast⟩ := M.exists_runPath_of_runBranch hrun
  by_contra hne
  have hmem : cell ∈ p.visitedByTapeHead tape :=
    p.mem_visitedByTapeHead_of_workTapes_ne (by rwa [hhead, hlast])
  obtain ⟨reached, ⟨j, hj⟩, he⟩ := p.mem_visitedByTapeHead.mp hmem
  obtain ⟨initialTrace, hr⟩ := M.exists_runBranch_of_runPath (p.take j)
  rw [RelSeries.head_take, RelSeries.last_take, hhead, hj] at hr
  exact hpos initialTrace reached hr he.symm

/-- A bound on the visited work cells of paths from an entry also bounds the head
displacement of each occurrence replay from that entry. -/
theorem abs_workTapePos_sub_le_of_space_le
    (M : CountingAuxPDA k Symbol StackSym State)
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input} {indices : List ℕ} {space : ℕ}
    (hspace : ∀ p : M.toAuxPDA.RunPath input, p.head = cfg → p.space ≤ space)
    (h : M.runBranch cfg indices = some out) (i : Fin k) :
    |out.tapes.workTapePos i - cfg.tapes.workTapePos i| ≤ (space : ℤ) := by
  obtain ⟨p, hhead, hlast⟩ := M.exists_runPath_of_runBranch h
  have hmem : p.last.tapes.workTapePos i ∈ p.visitedByTapeHead i :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last _))
  have hused : p.spaceUsedByTape i ≤ p.space :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (p.spaceUsedByTape j)) (Finset.mem_univ i)
  have hdist := ((p.natAbs_le_spaceUsedByTape_of_mem_visited hmem).trans hused).trans
    (hspace p hhead)
  rw [hhead, hlast] at hdist
  rwa [← Int.natCast_natAbs, Int.ofNat_le]

/-- A complete trace of a deterministic phase is its only branch under any clock
that includes that trace. -/
theorem branches_eq_singleton_of_actions_length_le_one
    (M : CountingAuxPDA k Symbol StackSym State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Symbol StackSym State input, (M.actions cfg).length ≤ 1)
    {cfg out : AuxPDA.Cfg k Symbol StackSym State input} {trace : List ℕ} {fuel : ℕ}
    (hrun : M.runBranch cfg trace = some out) (hh : out.Halted) (hlen : trace.length ≤ fuel) :
    M.branches fuel cfg = {trace} := by
  ext indices
  simp only [mem_branches_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, hr, hf⟩ => M.runBranch_unique_of_actions_length_le_one hdet hr hrun hf hh,
    fun h => h ▸ ⟨hlen, out, hrun, hh⟩⟩

/-- Every branch from `cfg` halts within `fuel` steps, with no stuck configurations and no stack
underflow on any reachable transition occurrence. -/
inductive HaltsWithin (M : CountingAuxPDA k Symbol StackSym State) :
    ℕ → AuxPDA.Cfg k Symbol StackSym State input → Prop
  | halt {fuel cfg} (halted : cfg.Halted) : HaltsWithin M fuel cfg
  | step {fuel cfg}
      (nonempty : M.actions cfg ≠ [])
      (valid : ∀ index : Fin (M.actions cfg).length,
        ((M.actions cfg)[index.val].apply? cfg).isSome)
      (next : ∀ (index : Fin (M.actions cfg).length)
        (nextCfg : AuxPDA.Cfg k Symbol StackSym State input),
        (M.actions cfg)[index.val].apply? cfg = some nextCfg →
        HaltsWithin M fuel nextCfg) :
      HaltsWithin M (fuel + 1) cfg

private theorem haltsWithin_iff_indexed (M : CountingAuxPDA k Symbol StackSym State)
    {fuel : ℕ} {cfg : AuxPDA.Cfg k Symbol StackSym State input} :
    M.HaltsWithin fuel cfg ↔ (M.indexedStep input).HaltsWithin fuel cfg := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | halt hh => exact .halt (Option.isNone_iff_eq_none.mpr hh)
    | @step _ c hne hval _ ih =>
      exact .step (by simpa [indexedStep] using hne)
        (fun i hi => by
          have hi' : i < (M.actions c).length := by simpa [indexedStep] using hi
          simpa [← step?_eq_indexed, step?, hi'] using hval ⟨i, hi'⟩)
        (fun i t ht => ((M.step?_eq_some_iff c t i).mp (M.step?_eq_indexed c i ▸ ht)).elim
          fun hi hact => ih ⟨i, hi⟩ t hact)
  · induction h with
    | halt hh => exact .halt (Option.isNone_iff_eq_none.mp hh)
    | step hne hval _ ih =>
      exact .step (by simpa [indexedStep] using hne)
        (fun i => by
          simpa [← step?_eq_indexed, step?, i.isLt] using hval i.val (by simp [indexedStep]))
        (fun i t ht => ih i.val t
          (M.step?_eq_indexed _ i.val ▸ (M.step?_eq_some_iff _ t i.val).mpr ⟨i.isLt, ht⟩))

/-- A successful halting trace of a machine with at most one occurrence per configuration
bounds every computation from its starting configuration. -/
theorem haltsWithin_of_runBranch_of_actions_length_le_one
    (M : CountingAuxPDA k Symbol StackSym State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Symbol StackSym State input, (M.actions cfg).length ≤ 1)
    {cfg final : AuxPDA.Cfg k Symbol StackSym State input} {indices : List ℕ}
    (hrun : M.runBranch cfg indices = some final) (hhalt : final.Halted) :
    M.HaltsWithin indices.length cfg :=
  M.haltsWithin_iff_indexed.mpr <|
    (M.indexedStep input).haltsWithin_of_runBranch_of_length_le_one
      (fun c => by simpa [indexedStep] using hdet c)
      (M.runBranch_eq_indexed cfg indices ▸ hrun) (Option.isNone_iff_eq_none.mpr hhalt)

/-- A counting-machine clock bounds every unlabelled `toAuxPDA` path from `cfg`. -/
theorem HaltsWithin.paths_halted {M : CountingAuxPDA k Symbol StackSym State}
    {fuel : ℕ} {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : M.HaltsWithin fuel cfg) :
    ∀ p : M.toAuxPDA.RunPath input, p.head = cfg → fuel ≤ p.length → p.last.Halted :=
    fun p hp hlen => by
  by_contra hnhalt
  obtain ⟨_, hrun, hilen⟩ := M.exists_runBranch_of_runningPath
    ⟨p.length, p.toFun, fun j =>
      ⟨fun hj => hnhalt (p.last_eq_of_halted j.castSucc hj ▸ hj), p.step j⟩⟩
  exact hnhalt <| Option.isNone_iff_eq_none.mp <|
    (M.haltsWithin_iff_indexed.mp h).halted_of_runBranch
      (M.runBranch_eq_indexed _ _ ▸ hp ▸ hrun) (hilen ▸ hlen)

/-- Enlarging a sufficient clock preserves `HaltsWithin`. -/
theorem HaltsWithin.mono {M : CountingAuxPDA k Symbol StackSym State}
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} {fuel larger : ℕ}
    (h : M.HaltsWithin fuel cfg) (hle : fuel ≤ larger) :
    M.HaltsWithin larger cfg :=
  M.haltsWithin_iff_indexed.mpr ((M.haltsWithin_iff_indexed.mp h).mono hle)

/-- A clock transfers along a configuration map that maps each action occurrence and
its effect. An additional clock bounds the target continuation at each embedded source halt. -/
theorem haltsWithin_map_actions {m : ℕ} {First Second : Type*}
    (source : CountingAuxPDA k Symbol StackSym First)
    (target : CountingAuxPDA m Symbol StackSym Second)
    (embed : AuxPDA.Cfg k Symbol StackSym First input → AuxPDA.Cfg m Symbol StackSym Second input)
    (lift : AuxPDA.Action k Symbol StackSym First → AuxPDA.Action m Symbol StackSym Second)
    (actions_eq : ∀ cfg, ¬ cfg.Halted → target.actions (embed cfg) = (source.actions cfg).map lift)
    (apply_eq : ∀ cfg act, (lift act).apply? (embed cfg) = (act.apply? cfg).map embed)
    {cfg : AuxPDA.Cfg k Symbol StackSym First input} {fuel bound : ℕ}
    (h : source.HaltsWithin fuel cfg)
    (hcontinuation : ∀ indices out, source.runBranch cfg indices = some out →
      out.Halted → target.HaltsWithin bound (embed out)) :
    target.HaltsWithin (fuel + bound) (embed cfg) :=
  target.haltsWithin_iff_indexed.mpr <|
    (source.haltsWithin_iff_indexed.mp h).map embed
      (fun c hc => by simp [indexedStep,
        actions_eq c (Option.isSome_iff_ne_none.mp (Option.isNone_eq_false_iff.mp hc)),
        Function.comp_def, apply_eq])
      (fun indices out hr hh => target.haltsWithin_iff_indexed.mp
        (hcontinuation indices out (source.runBranch_eq_indexed cfg indices ▸ hr)
          (Option.isNone_iff_eq_none.mp hh)))


section ExtendTapes

variable {m : ℕ} {Alphabet Control : Type} {word : List Alphabet}

open MultiTapeTM MultiTapeMachine

/-- Put an auxiliary pushdown configuration on selected work tapes, with arbitrary
preserved storage on the remaining tapes. The stack and input cursor are shared. -/
def _root_.Turing.AuxPDA.Cfg.embedTapes (cfg : AuxPDA.Cfg k Alphabet StackSym Control word)
    (e : Fin k ↪ Fin m) (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ) :
    AuxPDA.Cfg m Alphabet StackSym Control word :=
  ⟨embed e cfg.tapes extraTapes extraPos, cfg.stack⟩

/-- Project selected work tapes, retaining the state, input cursor, output and stack. -/
def _root_.Turing.AuxPDA.Cfg.viewTapes (cfg : AuxPDA.Cfg m Alphabet StackSym Control word)
    (e : Fin k ↪ Fin m) : AuxPDA.Cfg k Alphabet StackSym Control word :=
  ⟨viewCfg e cfg.tapes, cfg.stack⟩

/-- Projecting an embedded auxiliary configuration recovers the original configuration. -/
theorem _root_.Turing.AuxPDA.Cfg.viewTapes_embedTapes
    (cfg : AuxPDA.Cfg k Alphabet StackSym Control word) (e : Fin k ↪ Fin m)
    (cells : Fin m → ℤ → Option Alphabet) (heads : Fin m → ℤ) :
    (cfg.embedTapes e cells heads).viewTapes e = cfg :=
  AuxPDA.Cfg.ext (viewCfg_embed e cfg.tapes cells heads) rfl

/-- Re-embedding a view with the ambient storage recovers the full configuration. -/
theorem _root_.Turing.AuxPDA.Cfg.embedTapes_viewTapes
    (cfg : AuxPDA.Cfg m Alphabet StackSym Control word) (e : Fin k ↪ Fin m) :
    (cfg.viewTapes e).embedTapes e cfg.tapes.workTapes cfg.tapes.workTapePos = cfg :=
  AuxPDA.Cfg.ext (embed_viewCfg e cfg.tapes) rfl

/-- Reindex the work-tape action and retain the stack operation. -/
def _root_.Turing.AuxPDA.Action.extendTapes (act : AuxPDA.Action k Alphabet StackSym Control)
    (e : Fin k ↪ Fin m) : AuxPDA.Action m Alphabet StackSym Control :=
  ⟨MultiTapeMachine.extendAction act.tape e, act.stackOp⟩

/-- Run a counting AuxPDA on selected work tapes. Stack actions and occurrence indices
are carried over verbatim. All extra work tapes retain their contents and head positions. -/
def extendTapes (M : CountingAuxPDA k Alphabet StackSym Control) (e : Fin k ↪ Fin m) :
    CountingAuxPDA m Alphabet StackSym Control where
  q₀ := M.q₀
  tr q inp work top := (M.tr q inp (fun j => work (e j)) top).map (AuxPDA.Action.extendTapes · e)

private theorem extendTapeAction_apply? (e : Fin k ↪ Fin m)
    (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ)
    (cfg : AuxPDA.Cfg k Alphabet StackSym Control word)
    (act : AuxPDA.Action k Alphabet StackSym Control) :
    (act.extendTapes e).apply? (cfg.embedTapes e extraTapes extraPos) =
      (act.apply? cfg).map (fun next => next.embedTapes e extraTapes extraPos) := by
  have h := congrArg Config.tapes
    (Config.step_embed (Config.emptyOracleEquiv.symm cfg.tapes) e extraTapes extraPos act.tape
      Empty.elim Empty.elim)
  change (MultiTapeMachine.extendAction act.tape e).apply
      (embed e cfg.tapes extraTapes extraPos) =
    embed e (act.tape.apply cfg.tapes) extraTapes extraPos at h
  simp only [AuxPDA.Action.apply?, AuxPDA.Action.extendTapes, AuxPDA.Cfg.embedTapes,
    Option.map_map, Function.comp_def, h]

private theorem actions_embedTapes (M : CountingAuxPDA k Alphabet StackSym Control)
    (e : Fin k ↪ Fin m) (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ)
    (cfg : AuxPDA.Cfg k Alphabet StackSym Control word) :
    (M.extendTapes e).actions (cfg.embedTapes e extraTapes extraPos) =
      (M.actions cfg).map (AuxPDA.Action.extendTapes · e) := by
  cases hs : cfg.tapes.state <;>
    simp [extendTapes, actions, AuxPDA.Cfg.embedTapes, hs, Cfg.inputSymbol, AuxPDA.Cfg.topSym]

/-- Tape extension preserves each occurrence trace, including stack errors and partial traces. -/
theorem runBranch_embedTapes (M : CountingAuxPDA k Alphabet StackSym Control)
    (e : Fin k ↪ Fin m) (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ)
    (cfg : AuxPDA.Cfg k Alphabet StackSym Control word) (indices : List ℕ) :
    (M.extendTapes e).runBranch (cfg.embedTapes e extraTapes extraPos) indices =
      (M.runBranch cfg indices).map (fun out => out.embedTapes e extraTapes extraPos) :=
  Cslib.LTS.foldlM_map_of_step_map M.step? (M.extendTapes e).step?
    (fun out => out.embedTapes e extraTapes extraPos) (fun c i => by
      rw [step?, step?, actions_embedTapes, List.getElem?_map]
      cases (M.actions c)[i]? with
      | none => rfl
      | some act => exact extendTapeAction_apply? e extraTapes extraPos c act)
    cfg indices

/-- Tape extension uses the same all-branches clock from the embedded configuration. -/
theorem HaltsWithin.embedTapes {M : CountingAuxPDA k Alphabet StackSym Control}
    (e : Fin k ↪ Fin m) (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ)
    {cfg : AuxPDA.Cfg k Alphabet StackSym Control word} {fuel : ℕ}
    (h : M.HaltsWithin fuel cfg) :
    (M.extendTapes e).HaltsWithin fuel (cfg.embedTapes e extraTapes extraPos) := by
  rw [← Nat.add_zero fuel]
  exact haltsWithin_map_actions M (M.extendTapes e)
    (fun c => c.embedTapes e extraTapes extraPos) (AuxPDA.Action.extendTapes · e)
    (fun c _ => actions_embedTapes M e extraTapes extraPos c)
    (extendTapeAction_apply? e extraTapes extraPos) h
    (fun _ _ _ hh => .halt hh)

/-- An embedded phase replays on the selected view and keeps the unselected tapes. -/
theorem runBranch_extendTapes_view
    (M : CountingAuxPDA k Alphabet StackSym Control) (e : Fin k ↪ Fin m)
    (cfg : AuxPDA.Cfg m Alphabet StackSym Control word) (indices : List ℕ) :
    (M.extendTapes e).runBranch cfg indices =
      (M.runBranch (cfg.viewTapes e) indices).map
        (fun out => out.embedTapes e cfg.tapes.workTapes cfg.tapes.workTapePos) := by
  calc
    _ = (M.extendTapes e).runBranch
        ((cfg.viewTapes e).embedTapes e cfg.tapes.workTapes cfg.tapes.workTapePos) indices :=
      congrArg (fun c => (M.extendTapes e).runBranch c indices) (cfg.embedTapes_viewTapes e).symm
    _ = _ := runBranch_embedTapes M e _ _ _ _

/-- Selecting work tapes leaves the number and order of offered actions unchanged. -/
theorem actions_extendTapes_view
    (M : CountingAuxPDA k Alphabet StackSym Control) (e : Fin k ↪ Fin m)
    (cfg : AuxPDA.Cfg m Alphabet StackSym Control word) :
    (M.extendTapes e).actions cfg =
      (M.actions (cfg.viewTapes e)).map (AuxPDA.Action.extendTapes · e) := by
  calc
    _ = (M.extendTapes e).actions
        ((cfg.viewTapes e).embedTapes e cfg.tapes.workTapes cfg.tapes.workTapePos) :=
      congrArg (M.extendTapes e).actions (cfg.embedTapes_viewTapes e).symm
    _ = _ := actions_embedTapes M e _ _ _

/-- A phase satisfies its clock on ambient tapes if it satisfies it on the selected view. -/
theorem HaltsWithin.extendTapes_view
    {M : CountingAuxPDA k Alphabet StackSym Control} {e : Fin k ↪ Fin m}
    {cfg : AuxPDA.Cfg m Alphabet StackSym Control word} {fuel : ℕ}
    (h : M.HaltsWithin fuel (cfg.viewTapes e)) :
    (M.extendTapes e).HaltsWithin fuel cfg :=
  (cfg.embedTapes_viewTapes e) ▸ h.embedTapes e cfg.tapes.workTapes cfg.tapes.workTapePos

/-- An all-path space bound in the source gives a fixed interval for each embedded head.
The centres and the unused tapes may contain arbitrary caller data. -/
theorem space_le_embedTapes (M : CountingAuxPDA k Alphabet StackSym Control)
    (e : Fin k ↪ Fin m) (extraTapes : Fin m → ℤ → Option Alphabet) (extraPos : Fin m → ℤ)
    (cfg : AuxPDA.Cfg k Alphabet StackSym Control word) (space : ℕ)
    (hspace : ∀ p : M.toAuxPDA.RunPath word, p.head = cfg → p.space ≤ space)
    (path : (M.extendTapes e).toAuxPDA.RunPath word)
    (hhead : path.head = cfg.embedTapes e extraTapes extraPos) :
    path.space ≤ m * (2 * space + 1) := by
  let start := cfg.embedTapes e extraTapes extraPos
  apply (M.extendTapes e).space_le_of_runBranch_headRadius path start.tapes.workTapePos space
  intro indices out hr i
  rw [hhead, runBranch_embedTapes] at hr
  obtain ⟨source, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    simpa only [start, AuxPDA.Cfg.embedTapes, embed_workTapePos_embed] using
      M.abs_workTapePos_sub_le_of_space_le hspace hs j
  · simp only [start, AuxPDA.Cfg.embedTapes, embed_workTapePos_of_notMem_range _ _ _ _ hi,
      sub_self, abs_zero, Int.natCast_nonneg]

end ExtendTapes

/-- No valid replay can exceed an all-branches halting clock. -/
theorem HaltsWithin.length_le {M : CountingAuxPDA k Symbol StackSym State}
    {cfg final : AuxPDA.Cfg k Symbol StackSym State input} {fuel : ℕ}
    (h : M.HaltsWithin fuel cfg) {choices : List ℕ}
    (hrun : M.runBranch cfg choices = some final) :
    choices.length ≤ fuel :=
  (M.haltsWithin_iff_indexed.mp h).length_le (M.runBranch_eq_indexed cfg choices ▸ hrun)

/-- Increasing a sufficient clock does not change the finite set of terminal branches. -/
theorem HaltsWithin.branches_eq {M : CountingAuxPDA k Symbol StackSym State}
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} {fuel larger : ℕ}
    (h : M.HaltsWithin fuel cfg) (hle : fuel ≤ larger) :
    M.branches larger cfg = M.branches fuel cfg := by
  simpa only [branches_eq_indexed] using (M.haltsWithin_iff_indexed.mp h).branches_eq hle

/-- A `HaltsWithin` clock guarantees at least one terminal branch. -/
theorem HaltsWithin.branches_nonempty {M : CountingAuxPDA k Symbol StackSym State}
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} {fuel : ℕ}
    (h : M.HaltsWithin fuel cfg) : (M.branches fuel cfg).Nonempty := by
  simpa only [branches_eq_indexed] using (M.haltsWithin_iff_indexed.mp h).branches_nonempty

/-- Count terminal branches whose final output satisfies `verdict`. Failed replays (stuck states
or stack underflow) are never counted. -/
def branchCount (M : CountingAuxPDA k Symbol StackSym State) (verdict : List Symbol → Bool)
    (fuel : ℕ) (cfg : AuxPDA.Cfg k Symbol StackSym State input) : ℕ :=
  ((M.branches fuel cfg).filter fun choices =>
    (M.runBranch cfg choices).any (fun final => verdict final.tapes.output)).card

private theorem branchCount_eq_indexed (M : CountingAuxPDA k Symbol StackSym State)
    (verdict : List Symbol → Bool) (fuel : ℕ)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    M.branchCount verdict fuel cfg =
      (M.indexedStep input).branchCount (fun c => verdict c.tapes.output) fuel cfg := by
  simp only [branchCount, IndexedPartialStep.branchCount, branches_eq_indexed, runBranch_eq_indexed]

theorem HaltsWithin.branchCount_eq {M : CountingAuxPDA k Symbol StackSym State}
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} {fuel larger : ℕ}
    (h : M.HaltsWithin fuel cfg) (hle : fuel ≤ larger) (verdict : List Symbol → Bool) :
    M.branchCount verdict larger cfg = M.branchCount verdict fuel cfg := by
  simpa only [branchCount_eq_indexed] using
    (M.haltsWithin_iff_indexed.mp h).branchCount_eq hle (fun c => verdict c.tapes.output)

/-- A positive branch count within a sufficient clock is equivalent to existence of a halted
unlabelled `toAuxPDA` run path realizing `verdict`. -/
theorem HaltsWithin.branchCount_pos_iff {M : CountingAuxPDA k Symbol StackSym State}
    {fuel : ℕ} {cfg : AuxPDA.Cfg k Symbol StackSym State input} (h : M.HaltsWithin fuel cfg)
    (verdict : List Symbol → Bool) :
    0 < M.branchCount verdict fuel cfg ↔
      ∃ p : M.toAuxPDA.RunPath input, p.head = cfg ∧ p.last.Halted ∧
        verdict p.last.tapes.output := by
  rw [M.branchCount_eq_indexed,
    (M.haltsWithin_iff_indexed.mp h).branchCount_pos_iff (fun c => verdict c.tapes.output)]
  refine ⟨fun ⟨_, _, hrun, hh, hv⟩ => ?_, fun ⟨p, hp, hh, hv⟩ => ?_⟩
  · obtain ⟨p, hhead, hlast⟩ := M.exists_runPath_of_runBranch (M.runBranch_eq_indexed _ _ ▸ hrun)
    exact ⟨p, hhead, hlast ▸ Option.isNone_iff_eq_none.mp hh, hlast ▸ hv⟩
  · obtain ⟨i, hi⟩ := M.exists_runBranch_of_runPath p
    exact ⟨i, p.last, M.runBranch_eq_indexed _ _ ▸ hp ▸ hi, Option.isNone_iff_eq_none.mpr hh, hv⟩

/-- Complementary verdicts partition the terminal branches without counting stuck or underflowing
traces. -/
theorem branchCount_add_not (M : CountingAuxPDA k Symbol StackSym State)
    (verdict : List Symbol → Bool) (fuel : ℕ)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    M.branchCount verdict fuel cfg + M.branchCount (fun out => !verdict out) fuel cfg =
      (M.branches fuel cfg).card := by
  simpa only [branchCount_eq_indexed, branches_eq_indexed] using
    (M.indexedStep input).branchCount_add_not (fun c => verdict c.tapes.output) fuel cfg

/-- Branch counts at a running configuration sum over transition occurrences (skipping any
underflowing occurrences). -/
theorem branchCount_succ (M : CountingAuxPDA k Symbol StackSym State)
    (verdict : List Symbol → Bool) (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (fuel : ℕ) (state : State) (h : cfg.tapes.state = some state) :
    M.branchCount verdict (fuel + 1) cfg =
      ∑ index : Fin (M.actions cfg).length,
        match (M.actions cfg)[index.val].apply? cfg with
        | none => 0
        | some next => M.branchCount verdict fuel next := by
  rw [M.branchCount_eq_indexed,
    (M.indexedStep input).branchCount_succ (fun c => verdict c.tapes.output) cfg fuel
      (by simp [indexedStep, h])]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_
  simp only [indexedStep, List.getElem_map, finCongr_apply, Fin.val_cast]
  cases (M.actions cfg)[i.val].apply? cfg with
  | none => rfl
  | some next => exact (M.branchCount_eq_indexed verdict fuel next).symm

/-- Accepting branch count under the standard `[true]` output convention. -/
def acceptCount (M : CountingAuxPDA k Bool StackSym State)
    {input : List Bool} (fuel : ℕ) (cfg : AuxPDA.Cfg k Bool StackSym State input) : ℕ :=
  M.branchCount (· == [true]) fuel cfg

/-- Rejecting branch count: terminal outputs other than `[true]` (excluding stuck or underflowing
branches). -/
def rejectCount (M : CountingAuxPDA k Bool StackSym State)
    {input : List Bool} (fuel : ℕ) (cfg : AuxPDA.Cfg k Bool StackSym State input) : ℕ :=
  M.branchCount (fun out => !(out == [true])) fuel cfg

theorem acceptCount_add_rejectCount (M : CountingAuxPDA k Bool StackSym State)
    {input : List Bool} (fuel : ℕ) (cfg : AuxPDA.Cfg k Bool StackSym State input) :
    M.acceptCount fuel cfg + M.rejectCount fuel cfg = (M.branches fuel cfg).card :=
  M.branchCount_add_not _ _ _

/-- `M` realizes the accepting count `f` within work space `s` and all-branches clock `t` relative
to `enc`: every prefix visits at most `s a` work-tape cells, every branch halts within `t a` steps
without stuck states or stack underflow, and `f a` equals `M.acceptCount (t a)` from the initial
configuration. -/
def CountsInTimeAndSpace {α : Type*} (M : CountingAuxPDA k Bool StackSym State)
    (enc : α ↪ List Bool) (f : α → ℕ) (s t : α → ℕ) : Prop :=
  ∀ a, M.toAuxPDA.RunsInSpace (enc a) (s a) ∧
    M.HaltsWithin (t a) (M.toAuxPDA.initCfg (enc a)) ∧
    f a = M.acceptCount (t a) (M.toAuxPDA.initCfg (enc a))

/-- Monotone resource closure for `CountsInTimeAndSpace`: increasing either the space bound or the
clock bound preserves the exact accepting count. -/
theorem CountsInTimeAndSpace.mono {α : Type*} {M : CountingAuxPDA k Bool StackSym State}
    {enc : α ↪ List Bool} {f : α → ℕ} {s s' t t' : α → ℕ}
    (h : M.CountsInTimeAndSpace enc f s t)
    (hs : ∀ a, s a ≤ s' a) (ht : ∀ a, t a ≤ t' a) :
    M.CountsInTimeAndSpace enc f s' t' := fun a => by
  obtain ⟨hspace, hclock, hcount⟩ := h a
  exact ⟨hspace.mono (hs a), hclock.mono (ht a),
    hcount.trans (hclock.branchCount_eq (ht a) (· == [true])).symm⟩

/-- **Forgetting transition multiplicity gives a nondeterministic `AuxPDA` decider** within the
same work space and clock bounds. -/
theorem CountsInTimeAndSpace.decidesInTimeAndSpace {α : Type*}
    {M : CountingAuxPDA k Bool StackSym State} {enc : α ↪ List Bool} {f : α → ℕ}
    {s t : α → ℕ} {A : Set α} (h : M.CountsInTimeAndSpace enc f s t)
    (hA : ∀ a, a ∈ A ↔ 0 < f a) :
    M.toAuxPDA.DecidesInTimeAndSpace enc A s t := fun a => by
  obtain ⟨hspace, hclock, hf⟩ := h a
  refine ⟨hspace, fun p hp => hclock.paths_halted p.toRunPath p.head_eq hp, (hA a).trans ?_⟩
  rw [hf, acceptCount, hclock.branchCount_pos_iff]
  exact ⟨fun ⟨p, hp, hh, hout⟩ => ⟨⟨p, hp⟩, hh, beq_iff_eq.mp hout⟩,
    fun ⟨p, hh, hout⟩ => ⟨p.toRunPath, p.head_eq, hh, beq_iff_eq.mpr hout⟩⟩

/-! ### Embedding multi-tape counting Turing machines -/

/-- Embed any `MultiTapeCTM` into a `CountingAuxPDA` that leaves the stack unchanged
(`StackOp.stay`) on every occurrence. -/
def ofMultiTapeCTM (M : MultiTapeCTM k Symbol State) :
    CountingAuxPDA k Symbol StackSym State where
  q₀ := M.initial
  tr q inp work _ :=
    (M.tr q inp work Empty.elim).map fun act =>
      ⟨MultiTapeMachine.Action.emptyOracleEquiv act, .stay⟩

lemma ofMultiTapeCTM_actions (M : MultiTapeCTM k Symbol State)
    (c : Turing.Cfg k Symbol State input) (s : List StackSym) :
    (ofMultiTapeCTM M).actions ⟨c, s⟩ = (M.actions c).map (fun act => ⟨act, .stay⟩) := by
  cases hs : c.state <;> simp [actions, MultiTapeCTM.actions, ofMultiTapeCTM, hs]

theorem ofMultiTapeCTM_toAuxPDA (M : MultiTapeCTM k Symbol State) :
    (ofMultiTapeCTM (StackSym := PUnit) M).toAuxPDA = AuxPDA.ofMultiTapeNTM M.toNTM := by
  cases M
  simp only [toAuxPDA, ofMultiTapeCTM, AuxPDA.ofMultiTapeNTM, MultiTapeCTM.toNTM]
  congr 1
  funext q inp work top ⟨tape, stackOp⟩
  simp only [List.mem_map, AuxPDA.Action.mk.injEq, eq_iff_iff]
  exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h2.symm, by simpa [← h1] using ha⟩,
    fun ⟨rfl, ha⟩ => ⟨MultiTapeMachine.Action.emptyOracleEquiv.symm tape, ha, by simp, rfl⟩⟩

lemma ofMultiTapeCTM_step? (M : MultiTapeCTM k Symbol State)
    (c : Turing.Cfg k Symbol State input) (s : List StackSym) (i : ℕ) :
    (ofMultiTapeCTM M).step? ⟨c, s⟩ i = (M.step? c i).map (fun c' => ⟨c', s⟩) := by
  simp only [step?, MultiTapeCTM.step?, ofMultiTapeCTM_actions, List.getElem?_map,
    Option.bind_map, Option.map_map]
  cases (M.actions c)[i]? <;> rfl

lemma ofMultiTapeCTM_runBranch (M : MultiTapeCTM k Symbol State)
    (c : Turing.Cfg k Symbol State input) (s : List StackSym) (choices : List ℕ) :
    (ofMultiTapeCTM M).runBranch ⟨c, s⟩ choices =
      (M.runBranch c choices).map (fun c' => ⟨c', s⟩) :=
  Cslib.LTS.foldlM_map_of_step_map M.step? (ofMultiTapeCTM M).step? (fun c' => ⟨c', s⟩)
    (fun c' i => ofMultiTapeCTM_step? M c' s i) c choices

theorem ofMultiTapeCTM_branches (M : MultiTapeCTM k Symbol State) (fuel : ℕ)
    (c : Turing.Cfg k Symbol State input) (s : List StackSym) :
    (ofMultiTapeCTM M).branches fuel ⟨c, s⟩ = M.branches fuel c := by
  ext choices
  simp only [mem_branches_iff, MultiTapeCTM.mem_branches_iff, ofMultiTapeCTM_runBranch,
    Option.map_eq_some_iff]
  exact ⟨fun ⟨hlen, _, ⟨c', hc', rfl⟩, hh⟩ => ⟨hlen, c', hc', hh⟩,
    fun ⟨hlen, c', hc', hh⟩ => ⟨hlen, ⟨c', s⟩, ⟨c', hc', rfl⟩, hh⟩⟩

theorem ofMultiTapeCTM_haltsWithin_iff (M : MultiTapeCTM k Symbol State) (fuel : ℕ)
    (c : Turing.Cfg k Symbol State input) (s : List StackSym) :
    (ofMultiTapeCTM M).HaltsWithin fuel ⟨c, s⟩ ↔ M.HaltsWithin fuel c := by
  rw [haltsWithin_iff_indexed, M.haltsWithin_iff_indexed]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [Nat.add_zero] using h.map (target := M.indexedStep input) (bound := 0)
      AuxPDA.Cfg.tapes (fun ⟨c', s'⟩ _ => by
        simp [indexedStep, MultiTapeCTM.indexedStep, ofMultiTapeCTM_actions,
          AuxPDA.Action.apply?, Function.comp_def]) (fun _ _ _ hh => .halt hh)
  · simpa only [Nat.add_zero] using h.map (target := (ofMultiTapeCTM M).indexedStep input)
      (bound := 0) (fun c' => ⟨c', s⟩) (fun c' _ => by
        simp [indexedStep, MultiTapeCTM.indexedStep, ofMultiTapeCTM_actions,
          AuxPDA.Action.apply?, Function.comp_def]) (fun _ _ _ hh => .halt hh)

theorem ofMultiTapeCTM_acceptCount (M : MultiTapeCTM k Bool State) {input : List Bool}
    (fuel : ℕ) (c : Turing.Cfg k Bool State input) (s : List StackSym) :
    (ofMultiTapeCTM M).acceptCount fuel ⟨c, s⟩ = M.acceptCount fuel c := by
  simp only [acceptCount, MultiTapeCTM.acceptCount, branchCount, MultiTapeCTM.branchCount,
    ofMultiTapeCTM_branches, ofMultiTapeCTM_runBranch]
  exact congrArg Finset.card
    (Finset.filter_congr fun choices _ => by cases M.runBranch c choices <;> rfl)

/-- The auxiliary lift of a deterministic tape machine offers at most one occurrence. -/
theorem ofDeterministic_actions_length_le_one {State Alphabet Stack : Type}
    {input : List Alphabet}
    (tm : MultiTapeTM k Alphabet State) (cfg : AuxPDA.Cfg k Alphabet Stack State input) :
    ((ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tm)).actions cfg).length ≤ 1 := by
  obtain ⟨c, stack⟩ := cfg
  rw [ofMultiTapeCTM_actions, List.length_map]
  cases hc : c.state with
  | none => simp [MultiTapeCTM.actions, hc]
  | some q => simp [MultiTapeCTM.actions_ofDeterministic _ c q hc]

/-- The lift of a bounded deterministic run stays within its certified space of the
starting work heads. This applies to every occurrence prefix, including the empty trace. -/
theorem ofDeterministic_abs_workTapePos_sub_le_space {State Alphabet Stack : Type}
    {input : List Alphabet} (tm : MultiTapeTM k Alphabet State)
    (cfg out : AuxPDA.Cfg k Alphabet Stack State input) {fuel s : ℕ} {indices : List ℕ}
    (hclock : (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tm)).HaltsWithin fuel cfg)
    (hspace : (MultiTapeNTM.RunPath.ofDeterministic tm cfg.tapes fuel).space ≤ s)
    (h : (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tm)).runBranch cfg indices = some out)
    (i : Fin k) : |out.tapes.workTapePos i - cfg.tapes.workTapePos i| ≤ (s : ℤ) := by
  have hlen := hclock.length_le h
  obtain ⟨cfgTapes, cfgStack⟩ := cfg
  rw [ofMultiTapeCTM_runBranch, Option.map_eq_some_iff] at h
  obtain ⟨result, hrun, rfl⟩ := h
  obtain ⟨_, hr⟩ := MultiTapeCTM.runBranch_ofDeterministic_eq_some tm cfgTapes result indices hrun
  let p := MultiTapeNTM.RunPath.ofDeterministic tm cfgTapes fuel
  have hz : result.workTapePos i ∈ p.visitedByTapeHead i :=
    MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr
      ⟨indices.length, hlen, by rw [hr]⟩
  have hd := MultiTapeNTM.RunPath.natAbs_le_spaceUsedByTape_of_mem_visited p hz
  have hi : p.spaceUsedByTape i ≤ p.space :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (p.spaceUsedByTape j)) (Finset.mem_univ i)
  have hb := (hd.trans hi).trans hspace
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact hb

/-- A deterministic tape routine has exactly one complete AuxPDA occurrence trace under
a sufficient clock. Running the routine leaves the existing stack untouched. -/
theorem existsUnique_runBranch_ofDeterministic {State : Type} {Symbol StackSym : Type}
    {input : List Symbol} (machine : MultiTapeTM k Symbol State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (fuel : ℕ)
    (h : (machine.runFrom cfg.tapes fuel).Halted) :
    ∃! indices : List ℕ, indices.length ≤ fuel ∧
      (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic machine)).runBranch cfg indices =
        some ⟨machine.runFrom cfg.tapes fuel, cfg.stack⟩ := by
  have hsingle := MultiTapeCTM.existsUnique_runBranch_ofDeterministic machine cfg.tapes fuel h
  refine (existsUnique_congr fun indices => and_congr_right fun _ => ?_).mp hsingle
  cases cfg with
  | mk tapes stack =>
    rw [ofMultiTapeCTM_runBranch, Option.map_eq_some_iff]
    exact ⟨fun hr => ⟨_, hr, rfl⟩, fun ⟨out, hr, he⟩ => by
      have hout : out = machine.runFrom tapes fuel := congrArg AuxPDA.Cfg.tapes he
      exact hout ▸ hr⟩

end CountingAuxPDA

end Turing
