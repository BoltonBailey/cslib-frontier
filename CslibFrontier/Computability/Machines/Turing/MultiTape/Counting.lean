/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
import CslibFrontier.Foundations.Semantics.LTS.RelSeries
public import CslibFrontier.Foundations.Semantics.LTS.PartialStep
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Labelled branches of counting machines

`MultiTapeCTM` specializes the shared multi-tape machine to lists of transition occurrences.
An occurrence is identified by its list index: two equal actions in the list remain two choices.
Deterministic instructions have singleton lists. Configurations, actions and tape operations are
the existing `Turing` ones; no new machine storage or instruction model is introduced.

A branch records occurrence indices and stops at its first halted configuration. In contrast to
the upstream unlabelled step relation, halted configurations have no further labelled steps.
An empty list at a running configuration is stuck, not a rejecting halt.

## Main definitions

* `Turing.MultiTapeCTM`: the list-choice specialization of the common machine.
* `Turing.MultiTapeCTM.lts`: labelled transitions, using the existing `Cslib.LTS` interface.
* `Turing.MultiTapeCTM.runBranch`: replay a list of occurrence indices.
* `Turing.MultiTapeCTM.branches`: first-halting branches of bounded length.
* `Turing.MultiTapeCTM.HaltsWithin`: an all-branches time bound excluding stuck states.
* `Turing.MultiTapeCTM.Nonblocking`: no local view has an empty live transition list.
* `Turing.MultiTapeCTM.acceptCount`, `Turing.MultiTapeCTM.rejectCount`: terminal branch counts.

## Main results

* `Turing.MultiTapeCTM.mem_branches_iff`: the enumeration is exactly the bounded terminal traces.
* `Turing.MultiTapeCTM.HaltsWithin.branches_eq`: larger sufficient clocks preserve every branch.
* `Turing.MultiTapeCTM.haltsWithin_of_paths_of_haltsWithin`: tighten a `HaltsWithin` clock via
  unlabelled run paths.
* `Turing.MultiTapeCTM.exists_branchBound`: finite control and alphabet bound occurrence counts.

This is operational counting semantics, without a claimed polynomial-time verifier or a new
storage/instruction model. Canonical certificates are developed in `MultiTape.Counting.Certificate`.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994]

The shared machine calculus is adapted from the cslib `crypto` branch; its source and authors are
credited in `MultiTape.Machine` and `MultiTape.Machine.Equivalence`. The counting layer retains
the transition identities forgotten by the relation-based nondeterministic interface.
-/

@[expose] public section

namespace Turing

/-- A shared-core machine with a finite list of transition occurrences at each local view. -/
abbrev MultiTapeCTM (k : ℕ) (Symbol State : Type*) :=
  MultiTapeMachine k Symbol State Empty List

namespace MultiTapeCTM

open Cslib.LTS (IndexedPartialStep)

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The ordered transition occurrences at a running local view. -/
def localActions (machine : MultiTapeCTM k Symbol State) (state : State)
    (symbol : Option Symbol) (work : Fin k → Option Symbol) :
    List (Turing.Action k Symbol State) :=
  (machine.tr state symbol work Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv

/-- The live transition occurrences, in their specified order. A halted state has no choices. -/
def actions (machine : MultiTapeCTM k Symbol State) (cfg : Cfg k Symbol State input) :
    List (Turing.Action k Symbol State) :=
  match cfg.state with
  | none => []
  | some state =>
    (machine.tr state cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
      MultiTapeMachine.Action.emptyOracleEquiv

/-- Forget the multiplicity of transition occurrences for reasoning about reachable configurations.
Use the original counting machine when counting branches. -/
def toNTM (M : MultiTapeCTM k Symbol State) : MultiTapeNTM k Symbol State where
  q₀ := M.initial
  Tr state symbol work action :=
    MultiTapeMachine.Action.emptyOracleEquiv.symm action ∈ M.tr state symbol work Empty.elim

/-- Forgetting transition multiplicity preserves the initial configuration. -/
theorem initCfg_toNTM (machine : MultiTapeCTM k Symbol State) (input : List Symbol) :
    machine.toNTM.initCfg input = (machine.initialConfig input).tapes := rfl

/-- Every running local view has a transition occurrence. This excludes stuck states even on
unreachable configurations; a native `HaltsWithin` hypothesis only needs the reachable ones. -/
def Nonblocking (machine : MultiTapeCTM k Symbol State) : Prop :=
  ∀ state symbol work, machine.tr state symbol work Empty.elim ≠ []

/-- A nonblocking transition table has an occurrence at every running configuration. -/
theorem Nonblocking.actions_ne_nil {machine : MultiTapeCTM k Symbol State}
    (h : machine.Nonblocking) (cfg : Cfg k Symbol State input) (hrun : cfg.state ≠ none) :
    machine.actions cfg ≠ [] := by
  cases hs : cfg.state with
  | none => exact (hrun hs).elim
  | some state => simpa [actions, hs] using h state cfg.inputSymbol cfg.workTapeSymbols

/-- Execute one occurrence. Invalid indices and attempts to step a halted configuration fail. -/
def step? (machine : MultiTapeCTM k Symbol State) (cfg : Cfg k Symbol State input) (index : ℕ) :
    Option (Cfg k Symbol State input) :=
  ((machine.actions cfg)[index]?).map (fun action => action.apply cfg)

/-- The native labelled transition system; labels identify occurrences, not their effects. -/
def lts (machine : MultiTapeCTM k Symbol State) (input : List Symbol) :
    Cslib.LTS (Cfg k Symbol State input) ℕ where
  Tr cfg index next := machine.step? cfg index = some next

/-- Replay actual transitions, with no implicit padding after halting. -/
def runBranch (machine : MultiTapeCTM k Symbol State) :
    Cfg k Symbol State input → List ℕ → Option (Cfg k Symbol State input) :=
  fun cfg choices => choices.foldlM machine.step? cfg

@[simp]
theorem runBranch_nil (machine : MultiTapeCTM k Symbol State) (cfg : Cfg k Symbol State input) :
    machine.runBranch cfg [] = some cfg := rfl

theorem runBranch_cons (machine : MultiTapeCTM k Symbol State) (cfg : Cfg k Symbol State input)
    (index : ℕ) (rest : List ℕ) :
    machine.runBranch cfg (index :: rest) =
      (machine.step? cfg index).bind (fun next => machine.runBranch next rest) := rfl

/-- Replay is exactly the existing LTS multistep relation, with the occurrence labels retained. -/
theorem runBranch_eq_some_iff (machine : MultiTapeCTM k Symbol State)
    (cfg final : Cfg k Symbol State input) (choices : List ℕ) :
    machine.runBranch cfg choices = some final ↔ (machine.lts input).MTr cfg choices final :=
  Cslib.LTS.foldlM_eq_some_iff_mTr machine.step? cfg final choices

theorem actions_of_halted (machine : MultiTapeCTM k Symbol State)
    {cfg : Cfg k Symbol State input} (h : cfg.Halted) : machine.actions cfg = [] := by
  simp [actions, h]

theorem step?_of_halted (machine : MultiTapeCTM k Symbol State)
    {cfg : Cfg k Symbol State input} (h : cfg.Halted) (index : ℕ) :
    machine.step? cfg index = none := by
  simp [step?, machine.actions_of_halted h]

/-- From a halted configuration, only the empty trace can be replayed. -/
theorem runBranch_of_halted (machine : MultiTapeCTM k Symbol State)
    {cfg : Cfg k Symbol State input} (h : cfg.Halted) (choices : List ℕ) :
    machine.runBranch cfg choices = if choices = [] then some cfg else none :=
  Cslib.LTS.foldlM_eq_if_nil_of_step_none machine.step? (machine.step?_of_halted h) choices

/-- Replaying concatenated traces is sequential replay; a premature halt cannot be crossed. -/
theorem runBranch_append (machine : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (first second : List ℕ) :
    machine.runBranch cfg (first ++ second) =
      (machine.runBranch cfg first).bind (fun next => machine.runBranch next second) :=
  List.foldlM_append

/-- Enumerate first-halting traces of at most the supplied number of actual transitions. -/
def branches (machine : MultiTapeCTM k Symbol State) :
    ℕ → Cfg k Symbol State input → Finset (List ℕ)
  | fuel, cfg => match cfg.state with
    | none => {[]}
    | some _ => match fuel with
      | 0 => ∅
      | fuel + 1 =>
        Finset.univ.biUnion fun index : Fin (machine.actions cfg).length =>
          (machine.branches fuel ((machine.actions cfg)[index].apply cfg)).image
            (List.cons index.val)

/-- The indexed partial-step transition system induced by a counting machine on `input`. -/
def indexedStep (M : MultiTapeCTM k Symbol State) (input : List Symbol) :
    IndexedPartialStep (Cfg k Symbol State input) where
  halted cfg := cfg.state.isNone
  nexts cfg := (M.actions cfg).map (fun act => some (act.apply cfg))
  nexts_of_halted h := by simp [M.actions_of_halted (Option.isNone_iff_eq_none.mp h)]

private theorem step?_eq_indexed (M : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (index : ℕ) :
    M.step? cfg index = (M.indexedStep input).step? cfg index := by
  cases h : (M.actions cfg)[index]? <;> simp [step?, indexedStep, IndexedPartialStep.step?, h]

private theorem runBranch_eq_indexed (M : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (choices : List ℕ) :
    M.runBranch cfg choices = (M.indexedStep input).runBranch cfg choices :=
  congrArg (fun f => choices.foldlM f cfg) (funext fun c => funext (M.step?_eq_indexed c))

/-- A labelled step is exactly an in-range list occurrence, even if other occurrences agree. -/
theorem step?_eq_some_iff (machine : MultiTapeCTM k Symbol State)
    (cfg final : Cfg k Symbol State input) (index : ℕ) :
    machine.step? cfg index = some final ↔
      ∃ h : index < (machine.actions cfg).length,
        (machine.actions cfg)[index].apply cfg = final := by
  simp [step?, Option.map_eq_some_iff, List.getElem?_eq_some_iff]

private theorem branches_eq_indexed (M : MultiTapeCTM k Symbol State)
    (fuel : ℕ) (cfg : Cfg k Symbol State input) :
    M.branches fuel cfg = (M.indexedStep input).branches fuel cfg := by
  induction fuel generalizing cfg with
  | zero => cases hs : cfg.state <;> simp [branches, hs, indexedStep, IndexedPartialStep.branches]
  | succ fuel ih => cases hs : cfg.state with
    | none => simp [branches, hs, indexedStep, IndexedPartialStep.branches]
    | some _ =>
      ext (_ | ⟨i, rest⟩)
      · simp [branches, hs, indexedStep]
      · simp [branches, hs, IndexedPartialStep.cons_mem_branches, ← step?_eq_indexed,
          step?_eq_some_iff, Fin.exists_iff, ih]

theorem branches_of_halted (machine : MultiTapeCTM k Symbol State)
    {cfg : Cfg k Symbol State input} (h : cfg.Halted) (fuel : ℕ) :
    machine.branches fuel cfg = {[]} :=
  (machine.branches_eq_indexed fuel cfg).trans
    ((machine.indexedStep input).branches_of_halted (Option.isNone_iff_eq_none.mpr h) fuel)

private theorem runningStep_iff (M : MultiTapeCTM k Symbol State)
    {cfg next : Cfg k Symbol State input} :
    (¬cfg.Halted ∧ M.toNTM.Step cfg next) ↔ ∃ i, M.step? cfg i = some next := by
  cases hstate : cfg.state with
  | none => simp [Cfg.Halted, hstate, M.step?_of_halted hstate]
  | some q =>
    simp only [Cfg.Halted, MultiTapeNTM.Step, hstate, toNTM, step?_eq_some_iff, actions,
      List.length_map, List.getElem_map, List.mem_iff_getElem, reduceCtorEq, not_false_eq_true,
      true_and]
    exact ⟨fun ⟨_, ⟨i, hi, he⟩, hnext⟩ => ⟨i, hi, by rw [he, Equiv.apply_symm_apply, hnext]⟩,
      fun ⟨i, hi, hnext⟩ => ⟨_, ⟨i, hi, by simp⟩, hnext.symm⟩⟩

/-- Before halting, a step of the unlabelled machine is precisely a valid occurrence. -/
theorem step_toNTM_iff (M : MultiTapeCTM k Symbol State)
    {cfg next : Cfg k Symbol State input} (hrun : ¬cfg.Halted) :
    M.toNTM.Step cfg next ↔ ∃ i, M.step? cfg i = some next :=
  (and_iff_right hrun).symm.trans M.runningStep_iff

@[simp]
theorem nil_mem_branches (machine : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (fuel : ℕ) :
    [] ∈ machine.branches fuel cfg ↔ cfg.Halted := by
  rw [machine.branches_eq_indexed, (machine.indexedStep input).nil_mem_branches, indexedStep,
    Option.isNone_iff_eq_none, Cfg.Halted]

theorem cons_mem_branches (machine : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (fuel index : ℕ) (rest : List ℕ) :
    index :: rest ∈ machine.branches (fuel + 1) cfg ↔
      ∃ next, machine.step? cfg index = some next ∧ rest ∈ machine.branches fuel next := by
  simpa only [branches_eq_indexed, step?_eq_indexed] using
    (machine.indexedStep input).cons_mem_branches cfg fuel index rest

/-- A path containing only running steps can be replayed by occurrence indices. -/
theorem exists_runBranch_of_runningPath (M : MultiTapeCTM k Symbol State)
    (p : RelSeries (M.toNTM.runningStepRel input)) :
    ∃ indices, M.runBranch p.head indices = some p.last ∧
      indices.length = p.length := by
  obtain ⟨indices, hr, hlen⟩ := Cslib.LTS.exists_mTr_of_relSeries (lts := M.lts input)
    (p.ofLE fun _ hs => M.runningStep_iff.mp hs)
  exact ⟨indices, (M.runBranch_eq_some_iff _ _ _).mpr hr, hlen⟩

/-- A successful occurrence replay gives a path of running steps. -/
theorem exists_runningPath_of_runBranch (M : MultiTapeCTM k Symbol State)
    {c d : Cfg k Symbol State input} {indices : List ℕ}
    (h : M.runBranch c indices = some d) :
    ∃ p : RelSeries (M.toNTM.runningStepRel input),
      p.head = c ∧ p.last = d ∧ p.length = indices.length := by
  obtain ⟨p, hhead, hlast, hlen⟩ := ((M.runBranch_eq_some_iff c d indices).mp h).exists_relSeries
  exact ⟨p.ofLE (fun _ hs => M.runningStep_iff.mpr hs), hhead, hlast, hlen⟩

/-- The finite enumeration is exactly the first-halting LTS traces within the given clock. -/
theorem mem_branches_iff (machine : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (fuel : ℕ) (choices : List ℕ) :
    choices ∈ machine.branches fuel cfg ↔ choices.length ≤ fuel ∧
      ∃ final, machine.runBranch cfg choices = some final ∧ final.Halted := by
  simpa only [branches_eq_indexed, runBranch_eq_indexed, indexedStep, Option.isNone_iff_eq_none,
    Cfg.Halted] using (machine.indexedStep input).mem_branches_iff cfg fuel choices

/-- Every branch halts within this many actual transitions. Running configurations must have
at least one occurrence, so a stuck branch cannot make a time bound hold vacuously. -/
inductive HaltsWithin (machine : MultiTapeCTM k Symbol State) :
    ℕ → Cfg k Symbol State input → Prop
  | halt {fuel cfg} (halted : cfg.Halted) : HaltsWithin machine fuel cfg
  | step {fuel cfg} (nonempty : machine.actions cfg ≠ [])
      (next : ∀ index : Fin (machine.actions cfg).length,
        HaltsWithin machine fuel ((machine.actions cfg)[index].apply cfg)) :
      HaltsWithin machine (fuel + 1) cfg

/-- `MultiTapeCTM.HaltsWithin` coincides with `HaltsWithin` on the induced indexed partial-step
system. -/
theorem haltsWithin_iff_indexed (M : MultiTapeCTM k Symbol State)
    {fuel : ℕ} {cfg : Cfg k Symbol State input} :
    M.HaltsWithin fuel cfg ↔ (M.indexedStep input).HaltsWithin fuel cfg := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | halt hh => exact .halt (Option.isNone_iff_eq_none.mpr hh)
    | @step _ c hne _ ih =>
      exact .step (by simpa [indexedStep] using hne)
        (fun i hi => by
          simp [← step?_eq_indexed, step?, show i < _ by simpa [indexedStep] using hi])
        (fun i t ht => ((M.step?_eq_some_iff c t i).mp (M.step?_eq_indexed c i ▸ ht)).elim
          fun hi he => he ▸ ih ⟨i, hi⟩)
  · induction h with
    | halt hh => exact .halt (Option.isNone_iff_eq_none.mp hh)
    | step hne _ _ ih =>
      exact .step (by simpa [indexedStep] using hne) fun i =>
        ih i.val _ (M.step?_eq_indexed _ i.val ▸ (M.step?_eq_some_iff _ _ i.val).mpr ⟨i.isLt, rfl⟩)

private theorem halted_of_runBranch_of_paths {M : MultiTapeCTM k Symbol State}
    {fuel : ℕ} {cfg : Cfg k Symbol State input}
    (h : ∀ p : M.toNTM.RunPath input, p.head = cfg → fuel ≤ p.length → p.last.Halted)
    {choices : List ℕ} {t : Cfg k Symbol State input}
    (hrun : (M.indexedStep input).runBranch cfg choices = some t) (hlen : fuel ≤ choices.length) :
    (M.indexedStep input).halted t = true := by
  obtain ⟨q, hhead, hlast, hqlen⟩ :=
    M.exists_runningPath_of_runBranch (M.runBranch_eq_indexed cfg choices ▸ hrun)
  exact Option.isNone_iff_eq_none.mpr (hlast ▸ h (q.map ⟨id, fun hs => hs.2⟩) hhead (hqlen ▸ hlen))

/-- An unlabelled time bound certifies termination of a nonblocking counting machine. -/
theorem haltsWithin_of_paths {M : MultiTapeCTM k Symbol State} (hM : M.Nonblocking)
    {fuel : ℕ} {cfg : Cfg k Symbol State input}
    (h : ∀ p : M.toNTM.RunPath input, p.head = cfg → fuel ≤ p.length → p.last.Halted) :
    M.HaltsWithin fuel cfg :=
  M.haltsWithin_iff_indexed.mpr <|
    (M.indexedStep input).haltsWithin_of_invariant (fun _ => True)
      (fun c _ hh => by simpa [indexedStep] using
        hM.actions_ne_nil c (Option.isSome_iff_ne_none.mp (Option.isNone_eq_false_iff.mp hh)))
      (fun c _ _ i hi => by
        simp [← step?_eq_indexed, step?, show i < _ by simpa [indexedStep] using hi])
      (fun _ _ _ _ _ _ => trivial) trivial (fun _ _ hr hl => halted_of_runBranch_of_paths h hr hl)

/-- If a `MultiTapeCTM` already satisfies `HaltsWithin` at some clock `t₁` (ruling out stuck
reachable configurations) and every unlabelled run path of length at least `t₂` halts, then it
also satisfies `HaltsWithin` at clock `t₂`. -/
theorem haltsWithin_of_paths_of_haltsWithin {M : MultiTapeCTM k Symbol State} {t₁ t₂ : ℕ}
    {cfg : Cfg k Symbol State input} (h₁ : M.HaltsWithin t₁ cfg)
    (h₂ : ∀ p : M.toNTM.RunPath input, p.head = cfg → t₂ ≤ p.length → p.last.Halted) :
    M.HaltsWithin t₂ cfg :=
  M.haltsWithin_iff_indexed.mpr <|
    (M.indexedStep input).haltsWithin_of_haltsWithin (M.haltsWithin_iff_indexed.mp h₁)
      (fun _ _ hr hl => halted_of_runBranch_of_paths h₂ hr hl)

/-- A counting-machine clock also bounds its unlabelled paths. Erasing the occurrence indices
preserves the halting configuration of every path of at least that length. -/
theorem HaltsWithin.paths_halted {M : MultiTapeCTM k Symbol State}
    {fuel : ℕ} {cfg : Cfg k Symbol State input} (h : M.HaltsWithin fuel cfg) :
    ∀ p : M.toNTM.RunPath input, p.head = cfg → fuel ≤ p.length → p.last.Halted :=
    fun p hp hlen => by
  by_contra hnhalt
  obtain ⟨_, hrun, hilen⟩ := M.exists_runBranch_of_runningPath
    ⟨p.length, p.toFun, fun j =>
      ⟨fun hj => hnhalt (p.last_eq_of_halted j.castSucc hj ▸ hj), p.step j⟩⟩
  exact hnhalt <| Option.isNone_iff_eq_none.mp <|
    (M.haltsWithin_iff_indexed.mp h).halted_of_runBranch
      (M.runBranch_eq_indexed _ _ ▸ hp ▸ hrun) (hilen ▸ hlen)

/-- Enlarging a sufficient clock does not add transitions after a branch halts. -/
theorem HaltsWithin.mono {machine : MultiTapeCTM k Symbol State}
    {cfg : Cfg k Symbol State input} {fuel larger : ℕ}
    (h : machine.HaltsWithin fuel cfg) (hle : fuel ≤ larger) :
    machine.HaltsWithin larger cfg :=
  machine.haltsWithin_iff_indexed.mpr ((machine.haltsWithin_iff_indexed.mp h).mono hle)

/-- A successful replay cannot pass the all-branches halting bound. -/
theorem HaltsWithin.length_le {machine : MultiTapeCTM k Symbol State}
    {cfg final : Cfg k Symbol State input} {fuel : ℕ} (h : machine.HaltsWithin fuel cfg)
    {choices : List ℕ} (hrun : machine.runBranch cfg choices = some final) :
    choices.length ≤ fuel :=
  (machine.haltsWithin_iff_indexed.mp h).length_le (machine.runBranch_eq_indexed _ _ ▸ hrun)

/-- A sufficient clock can be increased without changing any terminal branch multiplicity. -/
theorem HaltsWithin.branches_eq {machine : MultiTapeCTM k Symbol State}
    {cfg : Cfg k Symbol State input} {fuel larger : ℕ}
    (h : machine.HaltsWithin fuel cfg) (hle : fuel ≤ larger) :
    machine.branches larger cfg = machine.branches fuel cfg := by
  simpa only [branches_eq_indexed] using (machine.haltsWithin_iff_indexed.mp h).branches_eq hle

/-- The no-stuck condition guarantees at least one terminal branch. -/
theorem HaltsWithin.branches_nonempty {machine : MultiTapeCTM k Symbol State}
    {cfg : Cfg k Symbol State input} {fuel : ℕ} (h : machine.HaltsWithin fuel cfg) :
    (machine.branches fuel cfg).Nonempty := by
  simpa only [branches_eq_indexed] using (machine.haltsWithin_iff_indexed.mp h).branches_nonempty

/-- Count terminal branches whose output satisfies a Boolean verdict. A failed replay is never
counted, even for the complementary verdict. -/
def branchCount (machine : MultiTapeCTM k Symbol State) (verdict : List Symbol → Bool)
    (fuel : ℕ) (cfg : Cfg k Symbol State input) : ℕ :=
  ((machine.branches fuel cfg).filter fun choices =>
    (machine.runBranch cfg choices).any (fun final => verdict final.output)).card

/-- `MultiTapeCTM.branchCount` agrees with `branchCount` on the induced indexed partial-step
system. -/
theorem branchCount_eq_indexed (M : MultiTapeCTM k Symbol State)
    (verdict : List Symbol → Bool) (fuel : ℕ) (cfg : Cfg k Symbol State input) :
    M.branchCount verdict fuel cfg =
      (M.indexedStep input).branchCount (fun c => verdict c.output) fuel cfg := by
  simp only [branchCount, IndexedPartialStep.branchCount, branches_eq_indexed, runBranch_eq_indexed]

/-- A terminal verdict occurs within a sufficient clock exactly when a halted unlabelled
path realizes it. -/
theorem HaltsWithin.branchCount_pos_iff {M : MultiTapeCTM k Symbol State}
    {fuel : ℕ} {cfg : Cfg k Symbol State input} (h : M.HaltsWithin fuel cfg)
    (verdict : List Symbol → Bool) :
    0 < M.branchCount verdict fuel cfg ↔
      ∃ p : M.toNTM.RunPath input, p.head = cfg ∧ p.last.Halted ∧ verdict p.last.output := by
  rw [M.branchCount_eq_indexed,
    (M.haltsWithin_iff_indexed.mp h).branchCount_pos_iff (fun c => verdict c.output)]
  refine ⟨fun ⟨_, _, hrun, hh, hv⟩ => ?_, fun ⟨p, hp, hh, hv⟩ => ?_⟩
  · obtain ⟨q, hhead, hlast, _⟩ :=
      M.exists_runningPath_of_runBranch (M.runBranch_eq_indexed _ _ ▸ hrun)
    exact ⟨q.map ⟨id, fun hs => hs.2⟩, hhead, hlast ▸ Option.isNone_iff_eq_none.mp hh, hlast ▸ hv⟩
  · obtain ⟨q, hhead, hlast, _, _⟩ := p.exists_running hh
    obtain ⟨i, hi, _⟩ := M.exists_runBranch_of_runningPath q
    exact ⟨i, p.last, by rwa [hhead, hp, hlast, M.runBranch_eq_indexed] at hi,
      Option.isNone_iff_eq_none.mpr hh, hv⟩

/-- Acceptance and rejection partition the terminal branches, without counting stuck states. -/
theorem branchCount_add_not (machine : MultiTapeCTM k Symbol State)
    (verdict : List Symbol → Bool) (fuel : ℕ) (cfg : Cfg k Symbol State input) :
    machine.branchCount verdict fuel cfg + machine.branchCount (fun out => !verdict out) fuel cfg =
      (machine.branches fuel cfg).card := by
  simpa only [branchCount_eq_indexed, branches_eq_indexed] using
    (machine.indexedStep input).branchCount_add_not (fun c => verdict c.output) fuel cfg

/-- The accepting terminal count uses the standard one-bit `true` output convention. -/
def acceptCount (machine : MultiTapeCTM k Bool State)
    {input : List Bool} (fuel : ℕ) (cfg : Cfg k Bool State input) : ℕ :=
  machine.branchCount (· == [true]) fuel cfg

/-- Every terminal output other than the one-bit `true` word rejects. Invalid or stuck traces
are not rejecting branches. -/
def rejectCount (machine : MultiTapeCTM k Bool State)
    {input : List Bool} (fuel : ℕ) (cfg : Cfg k Bool State input) : ℕ :=
  machine.branchCount (fun out => !(out == [true])) fuel cfg

theorem acceptCount_add_rejectCount (machine : MultiTapeCTM k Bool State)
    {input : List Bool} (fuel : ℕ) (cfg : Cfg k Bool State input) :
    machine.acceptCount fuel cfg + machine.rejectCount fuel cfg =
      (machine.branches fuel cfg).card :=
  machine.branchCount_add_not _ _ _

theorem HaltsWithin.branchCount_eq {machine : MultiTapeCTM k Symbol State}
    {cfg : Cfg k Symbol State input} {fuel larger : ℕ}
    (h : machine.HaltsWithin fuel cfg) (hle : fuel ≤ larger) (verdict : List Symbol → Bool) :
    machine.branchCount verdict larger cfg = machine.branchCount verdict fuel cfg := by
  simpa only [branchCount_eq_indexed] using
    (machine.haltsWithin_iff_indexed.mp h).branchCount_eq hle (fun c => verdict c.output)

/-- Finite control and a fixed finite alphabet give one fixed bound on transition occurrences.
Repeated actions are counted separately; their multiplicity is not bounded by `Nat.card Action`.
-/
theorem exists_branchBound (machine : MultiTapeCTM k Symbol State)
    [Finite State] [Finite Symbol] :
    ∃ bound : ℕ, ∀ (input : List Symbol) (cfg : Cfg k Symbol State input),
      (machine.actions cfg).length ≤ bound := by
  classical
  let := Fintype.ofFinite State
  let := Fintype.ofFinite Symbol
  let size : State × Option Symbol × (Fin k → Option Symbol) → ℕ
    | (state, symbol, work) => (machine.tr state symbol work Empty.elim).length
  refine ⟨Finset.univ.sup size, fun input cfg => ?_⟩
  cases hs : cfg.state with
  | none => simp [actions, hs]
  | some state =>
    simpa only [actions, hs, List.length_map] using
      (Finset.le_sup (f := size) (Finset.mem_univ (state, cfg.inputSymbol, cfg.workTapeSymbols)))

end MultiTapeCTM

end Turing
