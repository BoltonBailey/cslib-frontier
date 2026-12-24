/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BinarySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace

/-!
# Space-Bounded and Conditional Space-Bounded Kolmogorov Complexity (`C^s(x)` and `C^s(x | y)`)

Extending the universal multi-tape description method `DescriptionMethod.universalTM` and its
conditional counterpart `condUniversalTM`, this module defines the space-bounded universal
description methods `spaceUniversalTM s` and `condSpaceUniversalTM s y`, yielding the
space-bounded Kolmogorov complexities `spaceBounded` (`C^s(x)`) and `condSpaceBounded`
(`C^s(x | y)`) ([Hartmanis1983], [LiVitanyi2019]).

## Modeling conventions

* **Binary-alphabet descriptions and canonical framing:**
  In `Turing.MultiTapeTM.Universal.Desc`, work-tape symbols are encoded as `Option ℕ`. Counting
  only raw visited work-tape cells `simSpace` without restricting the alphabet or charging the
  description size would allow unbounded alphabet packing (compressing `b` binary cells into one
  cell of a `3^b`-symbol alphabet) and arbitrary zero-space finite control, violating reverse
  linear-space invariance against fixed finite-state binary universal Turing machines. To match the
  textbook fixed-UTM model of [Hartmanis1983] and [LiVitanyi2019] while keeping threshold predicates
  and target sets directly computable, `universalTMRunForSpace` restricts accepted programs to
  canonically framed (`p = delimit (eDesc d) ++ dropDelimited p`) binary-alphabet descriptions
  (`isBinaryDesc d = true`).
* **Physical-equivalent space accounting and two-sided linear-space invariance:**
  A halting computation of `d := decodeDesc (undelimit p)` at step `t` is accepted at budget `s`
  when `(descLen d + 1) * (simSpace d ((dropDelimited p).map eBit) t + 1) ≤ s + idSpaceOverhead`,
  where `idSpaceOverhead := descLen idDesc + 1` is the fixed baseline of the minimal zero-work-tape
  binary identity description `idDesc`. Charging `descLen d + 1` accounts for the finite control
  and tape count of `d` while preserving finiteness at `s = 0` (`spaceBounded 0 x ≤ |x| + O(1)`).
  Every finite-state binary `MultiTapeTM` is simulated in `O(s + 1)` space
  (`exists_spaceBounded_le_ofMultiTapeTMInSpace`,
  `exists_condSpaceBounded_le_condOfMultiTapeTMInSpace`), and conversely one fixed finite-state
  binary universal `MultiTapeTM` simulates `spaceUniversalTM s` and `condSpaceUniversalTM s y` in
  `O(s + 1)` physical visited work space (`exists_fixed_universalTM_spaceBounded_le`,
  `exists_fixed_universalTM_condSpaceBounded_le`).
* **Configuration-count clock and decidability:**
  Because visited space stabilizes once a machine halts, the space-restricted runner is monotone in
  the step count, and any accepted halting computation already halts within `spaceClock s p` steps,
  giving computable decidability of `C^s(x) ≤ k` and `C^s(x | y) ≤ k` and the computable target set
  `condSpaceTargetSet`.

## Main definitions

* `Cslib.Kolmogorov.DescriptionMethod.isBinaryOpt`,
  `Cslib.Kolmogorov.DescriptionMethod.isBinaryDesc`: binary-alphabet check on `Universal.Desc`.
* `Cslib.Kolmogorov.DescriptionMethod.idDesc`,
  `Cslib.Kolmogorov.DescriptionMethod.idSpaceOverhead`: minimal zero-work-tape binary identity
  description and its physical-equivalent baseline overhead.
* `Cslib.Kolmogorov.DescriptionMethod.spaceBudgetOk`,
  `Cslib.Kolmogorov.DescriptionMethod.universalTMRunForSpace`: space-budgeted universal runner.
* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM`: unconditional and conditional
  space-bounded universal multi-tape description methods.
* `Cslib.Kolmogorov.DescriptionMethod.ofMultiTapeTMInSpace`,
  `Cslib.Kolmogorov.DescriptionMethod.condOfMultiTapeTMInSpace`: space-bounded description methods
  of a fixed finite-state binary `MultiTapeTM`.
* `Cslib.Kolmogorov.DescriptionMethod.spaceClock`: configuration-count step bound sufficient for
  any halting computation accepted at space budget `s`.
* `Cslib.Kolmogorov.spaceBounded`, `Cslib.Kolmogorov.condSpaceBounded`: unconditional and
  conditional space-bounded Kolmogorov complexity `C^s(x)` and `C^s(x | y)`.
* `Cslib.Kolmogorov.condSpaceTargetSet`: explicit computable `Finset` of all `n`-bit strings `x`
  with `condSpaceBounded s x y ≤ k`.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM_produces_iff_spaceClock`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM_produces_iff_spaceClock`:
  configuration-count clock equivalence showing space-bounded production is decidable.
* `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM`:
  linear-space simulation of every finite-state binary multi-tape Turing machine.
* `Cslib.Kolmogorov.exists_spaceBounded_le_ofMultiTapeTMInSpace`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_condOfMultiTapeTMInSpace`,
  `Cslib.Kolmogorov.exists_fixed_universalTM_spaceBounded_le`,
  `Cslib.Kolmogorov.exists_fixed_universalTM_condSpaceBounded_le`: two-sided `O(s + 1)`
  linear-space invariance between `spaceBounded`/`condSpaceBounded` and fixed binary `MultiTapeTM`s.
* `Cslib.Kolmogorov.exists_spaceBounded_le_of_computableInSpace`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_of_computableInSpace`: unconditional and conditional
  invariance for functions computable in bounded space.
* `Cslib.Kolmogorov.exists_spaceBounded_zero_le_length_add`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_self_le`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_length_add`: zero-space literal and linear-space
  conditional upper bounds.
* `Cslib.Kolmogorov.spaceBounded_antitone`, `Cslib.Kolmogorov.condSpaceBounded_antitone`,
  `Cslib.Kolmogorov.plain_le_spaceBounded`, `Cslib.Kolmogorov.condPlain_le_condSpaceBounded`,
  `Cslib.Kolmogorov.exists_iInf_spaceBounded_le_plain_add`,
  `Cslib.Kolmogorov.exists_iInf_condSpaceBounded_le_condPlain_add`:
  monotonicity in space and additive equivalence with plain unconditional and conditional
  complexity in the large-space limit.
* `Cslib.Kolmogorov.decidableSpaceBoundedLe`, `Cslib.Kolmogorov.decidableCondSpaceBoundedLe`:
  decidability of the threshold predicates `C^s(x) ≤ k` and `C^s(x | y) ≤ k` via `spaceClock`.
* `Cslib.Kolmogorov.encard_setOf_spaceBounded_lt`,
  `Cslib.Kolmogorov.encard_setOf_condSpaceBounded_lt`,
  `Cslib.Kolmogorov.exists_length_eq_forall_le_spaceBounded`,
  `Cslib.Kolmogorov.exists_length_eq_forall_le_condSpaceBounded`,
  `Cslib.Kolmogorov.mem_condSpaceTargetSet_iff`, `Cslib.Kolmogorov.card_condSpaceTargetSet_lt`:
  counting, incompressibility, and computable target-set bounds.

## References

* [J. Hartmanis, *Generalized Kolmogorov Complexity and the Structure of Feasible
  Computations*][Hartmanis1983]
* [M. Li, P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
-/

public section

namespace Cslib.Kolmogorov

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib.BitString

namespace DescriptionMethod

/-! ### Binary descriptions, minimal identity baseline, and space budget -/

/-- Whether an optional natural-number tape symbol is either blank (`none`) or a binary symbol
(`0` or `1`). -/
@[expose] def isBinaryOpt (o : Option ℕ) : Bool :=
  match o with
  | none => true
  | some n => decide (n ≤ 1)

@[simp]
theorem isBinaryOpt_none : isBinaryOpt none = true :=
  rfl

@[simp]
theorem isBinaryOpt_some (n : ℕ) : isBinaryOpt (some n) = decide (n ≤ 1) :=
  rfl

private theorem isBinaryOpt_map_eBit (o : Option Bool) : isBinaryOpt (o.map eBit) = true := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Whether every input, work-tape, and output symbol appearing in the transition table of `d` lies
in the binary alphabet `{0, 1}` (plus blank `none`). -/
@[expose] def isBinaryDesc (d : Desc) : Bool :=
  d.table.all fun entry =>
    isBinaryOpt entry.1.input &&
      entry.1.work.all isBinaryOpt &&
      entry.2.workTapes.all (fun a => a.1.elim true isBinaryOpt) &&
      isBinaryOpt entry.2.output

/-- The encoded description of any finite-state binary multi-tape Turing machine satisfies
`isBinaryDesc`. -/
theorem isBinaryDesc_desc {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) : isBinaryDesc (desc eS eBit tm) = true := by
  simp only [isBinaryDesc, desc, List.all_map, List.all_eq_true, Function.comp_apply,
    Bool.and_eq_true]
  rintro ⟨q, inp, work⟩ _
  dsimp only [key, Act.ofAction, Action.map]
  refine ⟨⟨⟨isBinaryOpt_map_eBit inp, ?_⟩, ?_⟩, isBinaryOpt_map_eBit _⟩
  · simp only [List.mem_ofFn, Function.comp_apply, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i => isBinaryOpt_map_eBit (work i)
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro i
    cases ((tm.tr q inp work).workTapes i).1 with
    | none => rfl
    | some o => exact isBinaryOpt_map_eBit o

/-- Minimal zero-work-tape binary identity machine description: copies each input bit to the output
tape and halts on the trailing blank. -/
@[expose] def idDesc : Desc :=
  ⟨0, 0,
    [(⟨0, some 0, []⟩, ⟨1, [], some 0, some 0⟩),
     (⟨0, some 1, []⟩, ⟨1, [], some 1, some 0⟩)]⟩

/-- `idDesc` is a binary-alphabet description. -/
theorem isBinaryDesc_idDesc : isBinaryDesc idDesc = true := by
  decide

/-- `idDesc` has zero work tapes and therefore zero simulated work space at every step. -/
@[simp]
theorem simSpace_idDesc (x : List ℕ) (t : ℕ) : simSpace idDesc x t = 0 := by
  simp [simSpace, idDesc]

private theorem stepOut_iterate_idDesc (x : List Bool) :
    ∀ k ≤ x.length,
      (stepOut idDesc (x.map eBit))^[k] (init idDesc, []) =
        (⟨some 0, k + 1, []⟩, (x.take k).map eBit)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', stepOut_iterate_idDesc x k (by omega)]
    have hklt : k < x.length := by omega
    have hinp : inputSymbol (x.map eBit) (k + 1) = some (eBit x[k]) := by
      simp [inputSymbol, List.drop_eq_getElem_cons (show k < (x.map eBit).length by simpa)]
    have hstep : Universal.step idDesc (x.map eBit) ⟨some 0, k + 1, []⟩ =
        (⟨some 0, k + 2, []⟩, some (eBit x[k])) := by
      rw [step_eq_stepWith, hinp, stepWith]
      cases hx : x[k]
      · simp only [show eBit false = 0 from rfl]; rfl
      · simp only [show eBit true = 1 from rfl]; rfl
    simp only [stepOut, hstep, Option.toList_some, List.take_succ_eq_append_getElem hklt,
      List.map_append, List.map_singleton]

private theorem simulate_idDesc (x : List Bool) :
    simulate idDesc (x.map eBit) (x.length + 1) = (x.map eBit, true) := by
  rw [simulate, Function.iterate_succ_apply', stepOut_iterate_idDesc x x.length le_rfl]
  have hinp : inputSymbol (x.map eBit) (x.length + 1) = none := by
    simp [inputSymbol]
  have hstep : Universal.step idDesc (x.map eBit) ⟨some 0, x.length + 1, []⟩ =
      (⟨none, x.length + 1, []⟩, none) := by
    rw [step_eq_stepWith, hinp]; rfl
  simp [stepOut, hstep]

/-- Physical-equivalent work-space baseline of `idDesc`, allowing literal copying at budget
`s = 0`. -/
def idSpaceOverhead : ℕ :=
  descLen idDesc + 1

/-- Unfolding equation for `idSpaceOverhead`. -/
theorem idSpaceOverhead_eq : idSpaceOverhead = descLen idDesc + 1 := by
  rfl

/-- Whether `p` is a canonically framed binary-alphabet machine description whose
physical-equivalent space charge `(descLen d + 1) * (simSpace d x t + 1)` fits within
`s + idSpaceOverhead`. -/
def spaceBudgetOk (s : ℕ) (p : List Bool) (t : ℕ) : Bool :=
  let d := decodeDesc (undelimit p)
  decide (p = delimit (eDesc d) ++ dropDelimited p) &&
    isBinaryDesc d &&
    decide ((descLen d + 1) * (simSpace d ((dropDelimited p).map eBit) t + 1) ≤
      s + idSpaceOverhead)

/-- Unpacking `spaceBudgetOk s p t = true` into canonical framing, binary alphabet, and
physical-equivalent space bound. -/
theorem spaceBudgetOk_eq_true_iff {s : ℕ} {p : List Bool} {t : ℕ} :
    spaceBudgetOk s p t = true ↔
      let d := decodeDesc (undelimit p)
      p = delimit (eDesc d) ++ dropDelimited p ∧
        isBinaryDesc d = true ∧
        (descLen d + 1) * (simSpace d ((dropDelimited p).map eBit) t + 1) ≤
          s + idSpaceOverhead := by
  simp only [spaceBudgetOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Clocked evaluation of a binary program `p` under `universalTM` for `t` steps, succeeding only
when `p` satisfies `spaceBudgetOk s p t`. -/
def universalTMRunForSpace (s : ℕ) (p : List Bool) (t : ℕ) : Option (List Bool) :=
  if spaceBudgetOk s p t then
    universalTMRunFor p t
  else
    none

/-- Membership in `universalTMRunForSpace s p t` unpacks into `spaceBudgetOk s p t = true` and
membership in `universalTMRunFor p t`. -/
theorem mem_universalTMRunForSpace_iff {s : ℕ} {p x : List Bool} {t : ℕ} :
    x ∈ universalTMRunForSpace s p t ↔
      spaceBudgetOk s p t = true ∧ x ∈ universalTMRunFor p t := by
  unfold universalTMRunForSpace
  split_ifs with hsp <;> simp [hsp]

/-- Running `universalTMRunForSpace` for `0` steps always returns `none`. -/
@[simp]
theorem universalTMRunForSpace_zero (s : ℕ) (p : List Bool) :
    universalTMRunForSpace s p 0 = none := by
  simp [universalTMRunForSpace]

/-- Step monotonicity of `universalTMRunForSpace`: once the simulated machine halts within the
space budget, both its output and its visited work-tape cells remain fixed at all later steps. -/
theorem universalTMRunForSpace_mono (s : ℕ) (p : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s p t₁) :
    x ∈ universalTMRunForSpace s p t₂ := by
  obtain ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  obtain ⟨hframe, hbin, hbound⟩ := spaceBudgetOk_eq_true_iff.mp hsp
  have hstate := Option.isNone_iff_eq_none.mp (mem_universalTMRunFor_iff_simulate.mp hrun).1
  refine mem_universalTMRunForSpace_iff.mpr
    ⟨spaceBudgetOk_eq_true_iff.mpr ⟨hframe, hbin, ?_⟩, universalTMRunFor_mono p ht hrun⟩
  rwa [simSpace_eq_of_state_eq_none _ _ hstate ht]

/-- Monotonicity of `universalTMRunForSpace` in the space budget `s`. -/
theorem universalTMRunForSpace_mono_space {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (p : List Bool) (t : ℕ)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s₁ p t) :
    x ∈ universalTMRunForSpace s₂ p t := by
  obtain ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  obtain ⟨hframe, hbin, hbound⟩ := spaceBudgetOk_eq_true_iff.mp hsp
  exact mem_universalTMRunForSpace_iff.mpr
    ⟨spaceBudgetOk_eq_true_iff.mpr ⟨hframe, hbin, hbound.trans (Nat.add_le_add_right hs _)⟩, hrun⟩

/-- The space-bounded universal multi-tape Turing machine description method at work-space budget
`s`: a program `p` outputs `x` if it is a canonically framed binary-alphabet machine description
halting with output `x` within physical-equivalent space `s + idSpaceOverhead`. -/
def spaceUniversalTM (s : ℕ) : DescriptionMethod (List Bool) where
  run p := ⟨universalTMRunForSpace s p, fun t _ hx => universalTMRunForSpace_mono s p t.le_succ hx⟩

@[simp]
theorem spaceUniversalTM_runFor (s : ℕ) (p : List Bool) (t : ℕ) :
    ((spaceUniversalTM s).run p).runFor t = universalTMRunForSpace s p t := by
  rfl

/-- The conditional space-bounded universal multi-tape description method at work-space budget `s`
and condition string `y`. -/
def condSpaceUniversalTM (s : ℕ) (y : List Bool) : DescriptionMethod (List Bool) where
  run p := (spaceUniversalTM s).run (condUniversalTMProgram p y)

@[simp]
theorem condSpaceUniversalTM_runFor (s : ℕ) (y p : List Bool) (t : ℕ) :
    ((condSpaceUniversalTM s y).run p).runFor t =
      universalTMRunForSpace s (condUniversalTMProgram p y) t := by
  rfl

/-- Production under `spaceUniversalTM s` is equivalent to halting under `universalTM` at some step
with `spaceBudgetOk s p t = true`. -/
theorem spaceUniversalTM_produces_iff {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔
      ∃ t : ℕ, spaceBudgetOk s p t = true ∧ x ∈ universalTMRunFor p t := by
  simp only [produces_iff_exists_mem_runFor, spaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff]

/-- Production under `condSpaceUniversalTM s y` is equivalent to halting under `condUniversalTM y`
at some step with `spaceBudgetOk s (condUniversalTMProgram p y) t = true`. -/
theorem condSpaceUniversalTM_produces_iff {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      ∃ t : ℕ,
        spaceBudgetOk s (condUniversalTMProgram p y) t = true ∧
          x ∈ condUniversalTMRunFor p y t := by
  simp only [produces_iff_exists_mem_runFor, condSpaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff, condUniversalTMRunFor]

/-- **Configuration-count clock for space-bounded universal execution:** any simulation of program
`p` accepted at space budget `s` that ever halts must already halt within `spaceClock s p` steps. -/
def spaceClock (s : ℕ) (p : List Bool) : ℕ :=
  let d := decodeDesc (undelimit p)
  2 ^ (cfgSpaceBound (descLen d) ((dropDelimited p).map eBit).length d.tapes
    ((s + idSpaceOverhead) / (descLen d + 1) - 1) + 1)

/-- **Clocked characterization of space-bounded production:** `spaceUniversalTM s` produces `x`
from `p` if and only if it produces `x` by step `spaceClock s p`. -/
theorem spaceUniversalTM_produces_iff_spaceClock {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔ x ∈ universalTMRunForSpace s p (spaceClock s p) := by
  refine ⟨fun h => ?_, fun h =>
    spaceUniversalTM_produces_iff.mpr ⟨_, mem_universalTMRunForSpace_iff.mp h⟩⟩
  obtain ⟨t, hsp, hrun⟩ := spaceUniversalTM_produces_iff.mp h
  obtain ⟨hframe, hbin, hbound⟩ := spaceBudgetOk_eq_true_iff.mp hsp
  obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
  let d := decodeDesc (undelimit p)
  let inp := (dropDelimited p).map eBit
  have hcell : simSpace d inp t ≤ (s + idSpaceOverhead) / (descLen d + 1) - 1 := by
    have hdiv : simSpace d inp t + 1 ≤ (s + idSpaceOverhead) / (descLen d + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm])
    omega
  have hb : cfgSpaceBound (descLen d) inp.length d.tapes (simSpace d inp t) ≤
      cfgSpaceBound (descLen d) inp.length d.tapes
        ((s + idSpaceOverhead) / (descLen d + 1) - 1) := by
    unfold cfgSpaceBound
    gcongr
  obtain ⟨t₀, ht₀_le, ht₀_sp, ht₀_eq⟩ := exists_simSpace_le_and_universal_le_two_pow d inp
    le_rfl (show (simulate d inp t).2 = true by rw [hout]) hb
  have hbound₀ : (descLen d + 1) * (simSpace d inp t₀ + 1) ≤ s + idSpaceOverhead :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht₀_sp 1)).trans hbound
  exact universalTMRunForSpace_mono s p ht₀_le
    (mem_universalTMRunForSpace_iff.mpr
      ⟨spaceBudgetOk_eq_true_iff.mpr ⟨hframe, hbin, hbound₀⟩,
        mem_universalTMRunFor_iff.mpr ⟨out, ht₀_eq.trans hout, rfl⟩⟩)

/-- **Clocked characterization of conditional space-bounded production:** `condSpaceUniversalTM s y`
produces `x` from `p` if and only if `condUniversalTMProgram p y` produces `x` at space budget `s`
by step `spaceClock s (condUniversalTMProgram p y)`. -/
theorem condSpaceUniversalTM_produces_iff_spaceClock {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) := by
  rw [produces_iff_exists_mem_runFor]
  simpa only [condSpaceUniversalTM_runFor, ← spaceUniversalTM_runFor,
    ← produces_iff_exists_mem_runFor] using
    spaceUniversalTM_produces_iff_spaceClock (s := s) (p := condUniversalTMProgram p y) (x := x)

/-! ### Fixed binary multi-tape Turing machines at a physical space budget -/

private theorem runForInSpace_mono {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (s : ℕ) (p : List Bool) {t : ℕ} {x : List Bool}
    (hx : x ∈ if (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s then
      tm.runFor p t else none) :
    x ∈ if (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) (t + 1)).space ≤ s then
      tm.runFor p (t + 1) else none := by
  by_cases hsp : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s
  · simp only [hsp, ↓reduceIte] at hx
    have hhalt : (tm.runFrom (tm.initCfg p) t).Halted := (tm.mem_runFor_iff.mp hx).1
    have hsp' : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) (t + 1)).space ≤ s :=
      tm.space_eq_of_halt (tm.initCfg p) t.le_succ hhalt ▸ hsp
    simp only [hsp', ↓reduceIte]
    exact tm.runFor_mono p t.le_succ hx
  · simp only [hsp, ↓reduceIte] at hx
    exact (Option.not_mem_none _ hx).elim

/-- Space-bounded description method of a fixed binary multi-tape Turing machine `tm` at physical
visited work-space budget `s`: a program `p` outputs `x` if `tm` halts on `p` with output `x`
while visiting at most `s` work-tape cells. -/
noncomputable def ofMultiTapeTMInSpace {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (s : ℕ) : DescriptionMethod (List Bool) where
  run p :=
    ⟨fun t =>
      if (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s then
        tm.runFor p t
      else none,
    fun _ _ hx => runForInSpace_mono tm s p hx⟩

/-- Production under `ofMultiTapeTMInSpace tm s` is equivalent to `tm` computing `x` from `p` in
some time `t` and physical visited work space `s`. -/
theorem ofMultiTapeTMInSpace_produces_iff {k : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {s : ℕ} {p x : List Bool} :
    (ofMultiTapeTMInSpace tm s).Produces p x ↔ ∃ t : ℕ, tm.ComputesInTimeAndSpace p x t s := by
  rw [produces_iff_exists_mem_runFor]
  constructor
  · rintro ⟨t, ht⟩
    change x ∈ (if (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s then
      tm.runFor p t else none) at ht
    by_cases hsp : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s
    · simp only [hsp, ↓reduceIte] at ht
      obtain ⟨hhalt, hout⟩ := tm.mem_runFor_iff.mp ht
      exact ⟨t, ⟨t, hhalt, hout⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalt,
        tm.runsInSpace_of_halted hhalt hsp⟩
    · simp only [hsp, ↓reduceIte] at ht
      exact (Option.not_mem_none _ ht).elim
  · rintro ⟨t, hcomp, htime, hspace⟩
    refine ⟨t, ?_⟩
    change x ∈ (if (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s then
      tm.runFor p t else none)
    have hsp : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg p) t).space ≤ s :=
      MultiTapeTM.runsInSpace_iff.mp hspace t
    simp only [hsp, ↓reduceIte]
    exact (mem_ofMultiTapeTM_runFor_iff (tm := tm)).mpr ⟨htime, hcomp⟩

/-- Conditional space-bounded description method of a fixed binary multi-tape Turing machine `tm`
at physical work-space budget `s` and condition string `y`: program `p` is evaluated on the paired
input `encProd encBits encBits (p, y)`. -/
noncomputable def condOfMultiTapeTMInSpace {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (s : ℕ) (y : List Bool) : DescriptionMethod (List Bool) where
  run p := (ofMultiTapeTMInSpace tm s).run (encProd encBits encBits (p, y))

/-- Production under `condOfMultiTapeTMInSpace tm s y` is equivalent to `tm` computing `x` from
`encProd encBits encBits (p, y)` in some time `t` and physical visited work space `s`. -/
theorem condOfMultiTapeTMInSpace_produces_iff {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State} {s : ℕ} {y p x : List Bool} :
    (condOfMultiTapeTMInSpace tm s y).Produces p x ↔
      ∃ t : ℕ, tm.ComputesInTimeAndSpace (encProd encBits encBits (p, y)) x t s := by
  rw [produces_iff_exists_mem_runFor]
  exact (produces_iff_exists_mem_runFor (M := ofMultiTapeTMInSpace tm s)
    (p := encProd encBits encBits (p, y))).symm.trans ofMultiTapeTMInSpace_produces_iff

/-! ### Forward simulation of binary multi-tape Turing machines -/

private theorem spaceUniversalTM_produces_delimit_eDesc {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {t s : ℕ} {w x : List Bool}
    (hcomp : tm.ComputesInTimeAndSpace w x t s) :
    let d := desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding) eBit tm
    (spaceUniversalTM ((descLen d + 1) * (s + 1))).Produces (delimit (eDesc d) ++ w) x := by
  intro d
  refine spaceUniversalTM_produces_iff.mpr ⟨t, spaceBudgetOk_eq_true_iff.mpr ?_, ?_⟩
  · simp only [undelimit_delimit_append, decodeDesc_eDesc, dropDelimited_delimit_append]
    refine ⟨trivial, isBinaryDesc_desc _ tm, ?_⟩
    have hsimSp : simSpace d (w.map eBit) t =
        (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) t).space :=
      simSpace_desc _ _ tm w t
    rw [hsimSp]
    have hsp : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) t).space ≤ s :=
      MultiTapeTM.runsInSpace_iff.mp hcomp.2.2 t
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsp 1)).trans (Nat.le_add_right _ _)
  · rw [universalTMRunFor_delimit_eDesc_append]
    exact (mem_ofMultiTapeTM_runFor_iff (tm := tm)).mpr ⟨hcomp.2.1, hcomp.1⟩

/-- **Linear-space simulation of binary `MultiTapeTM`:** for every finite-state binary multi-tape
Turing machine `tm`, there exist constants `c_s` and `c_p` such that whenever `tm` computes `x`
from `w` within `t` steps and `s` work-tape cells, `spaceUniversalTM (c_s * (s + 1))` describes `x`
by a program of length at most `w.length + c_p`. -/
theorem exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ (c_s c_p : ℕ), ∀ (t s : ℕ) (w x : List Bool),
      tm.ComputesInTimeAndSpace w x t s →
        (spaceUniversalTM (c_s * (s + 1))).ecomplexity x ≤ (w.length + c_p : ℕ) := by
  have := Fintype.ofFinite State
  let d := desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding) eBit tm
  refine ⟨descLen d + 1, (delimit (eDesc d)).length, fun t s w x hcomp =>
    (ecomplexity_le_length (spaceUniversalTM_produces_delimit_eDesc tm hcomp)).trans ?_⟩
  rw [List.length_append, Nat.add_comm]

/-- **Linear-space conditional simulation of binary `MultiTapeTM`:** for every finite-state binary
multi-tape Turing machine `tm`, there exist constants `c_s` and `c_p` such that whenever `tm`
computes `x` on `encProd encBits encBits (w, y)` within `t` steps and `s` work-tape cells,
`condSpaceUniversalTM (c_s * (s + 1)) y` describes `x` by a program of length at most
`w.length + c_p`. -/
theorem exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type}
    [Finite State] (tm : MultiTapeTM k Bool State) :
    ∃ (c_s c_p : ℕ), ∀ (t s : ℕ) (w y x : List Bool),
      tm.ComputesInTimeAndSpace (encProd encBits encBits (w, y)) x t s →
        (condSpaceUniversalTM (c_s * (s + 1)) y).ecomplexity x ≤ (w.length + c_p : ℕ) := by
  have := Fintype.ofFinite State
  let d := desc ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding) eBit tm
  refine ⟨descLen d + 1, (delimit (eDesc d)).length,
    fun t s w y x hcomp => (ecomplexity_le_length (p := delimit (eDesc d) ++ w) ?_).trans ?_⟩
  · simpa only [condSpaceUniversalTM, Produces, condUniversalTMProgram,
      undelimit_delimit_append, dropDelimited_delimit_append] using
      spaceUniversalTM_produces_delimit_eDesc tm hcomp
  · rw [List.length_append, Nat.add_comm]

end DescriptionMethod

open DescriptionMethod

/-- Space-bounded Kolmogorov complexity `C^s(x)` of a binary string `x` at work-space budget `s`,
taking values in `ℕ∞` ([Hartmanis1983], [LiVitanyi2019]). -/
@[expose] noncomputable def spaceBounded (s : ℕ) (x : List Bool) : ℕ∞ :=
  (spaceUniversalTM s).ecomplexity x

/-- Conditional space-bounded Kolmogorov complexity `C^s(x | y)` of `x` given `y` at work-space
budget `s`, taking values in `ℕ∞` ([Hartmanis1983], [LiVitanyi2019]). -/
@[expose] noncomputable def condSpaceBounded (s : ℕ) (x y : List Bool) : ℕ∞ :=
  (condSpaceUniversalTM s y).ecomplexity x

/-- Threshold characterization of `spaceBounded`: `C^s(x) ≤ k` iff some program of length at most
`k` outputs `x` at some step satisfying `spaceBudgetOk s p t`. -/
theorem spaceBounded_le_natCast_iff {s : ℕ} {x : List Bool} {k : ℕ} :
    spaceBounded s x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ, spaceBudgetOk s p t = true ∧ x ∈ universalTMRunFor p t := by
  simp only [spaceBounded, ecomplexity_le_natCast_iff, spaceUniversalTM_produces_iff]

/-- Threshold characterization of `condSpaceBounded`: `C^s(x | y) ≤ k` iff some program of length
at most `k` outputs `x` given `y` at some step satisfying
`spaceBudgetOk s (condUniversalTMProgram p y) t`. -/
theorem condSpaceBounded_le_natCast_iff {s : ℕ} {x y : List Bool} {k : ℕ} :
    condSpaceBounded s x y ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ,
          spaceBudgetOk s (condUniversalTMProgram p y) t = true ∧
            x ∈ condUniversalTMRunFor p y t := by
  simp only [condSpaceBounded, ecomplexity_le_natCast_iff, condSpaceUniversalTM_produces_iff]

/-- Antitonicity of `spaceBounded` in the space budget `s`. -/
theorem spaceBounded_antitone (x : List Bool) : Antitone (spaceBounded · x) := fun _ _ hs =>
  le_iInf₂ fun p hp => ecomplexity_le_length <|
    let ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, universalTMRunForSpace_mono_space hs p t ht⟩

/-- Antitonicity of `condSpaceBounded` in the space budget `s`. -/
theorem condSpaceBounded_antitone (x y : List Bool) : Antitone (condSpaceBounded · x y) :=
  fun _ _ hs => le_iInf₂ fun p hp => ecomplexity_le_length <|
    let ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
    produces_iff_exists_mem_runFor.mpr
      ⟨t, universalTMRunForSpace_mono_space hs (condUniversalTMProgram p y) t ht⟩

/-- Dropping the space budget cannot increase unconditional complexity: `C(x) ≤ C^s(x)`. -/
theorem plain_le_spaceBounded (s : ℕ) (x : List Bool) : plain x ≤ spaceBounded s x :=
  le_iInf₂ fun _ hp => ecomplexity_le_length <|
    let ⟨t, _, hrun⟩ := spaceUniversalTM_produces_iff.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-- Dropping the space budget cannot increase conditional complexity: `C(x | y) ≤ C^s(x | y)`. -/
theorem condPlain_le_condSpaceBounded (s : ℕ) (x y : List Bool) :
    condPlain x y ≤ condSpaceBounded s x y :=
  le_iInf₂ fun _ hp => ecomplexity_le_length <|
    let ⟨t, _, hrun⟩ := condSpaceUniversalTM_produces_iff.mp hp
    produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-! ### Two-sided linear-space invariance with fixed binary `MultiTapeTM`s -/

/-- **Forward linear-space invariance:** for every finite-state binary `MultiTapeTM` `tm`, there is
a constant `c` such that `C^{c * (s + 1)}(x) ≤ C_tm^s(x) + c` for all `s` and `x`. -/
theorem exists_spaceBounded_le_ofMultiTapeTMInSpace {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (s : ℕ) (x : List Bool),
      spaceBounded (c * (s + 1)) x ≤ (ofMultiTapeTMInSpace tm s).ecomplexity x + c := by
  obtain ⟨c_s, c_p, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨max c_s c_p, fun s x => ?_⟩
  by_cases htop : (ofMultiTapeTMInSpace tm s).ecomplexity x = ⊤
  · simp [htop]
  · obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity htop
    obtain ⟨t, hcomp⟩ := ofMultiTapeTMInSpace_produces_iff.mp hprod
    have hmono := spaceBounded_antitone x (Nat.mul_le_mul_right (s + 1) (le_max_left c_s c_p))
    refine (hmono.trans (hsim t s p x hcomp)).trans ?_
    rw [← hlen]; norm_cast; exact Nat.add_le_add_left (le_max_right c_s c_p) p.length

/-- **Forward conditional linear-space invariance:** for every finite-state binary `MultiTapeTM`
`tm`, there is a constant `c` such that `C^{c * (s + 1)}(x | y) ≤ C_tm^s(x | y) + c`. -/
theorem exists_condSpaceBounded_le_condOfMultiTapeTMInSpace {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (s : ℕ) (x y : List Bool),
      condSpaceBounded (c * (s + 1)) x y ≤ (condOfMultiTapeTMInSpace tm s y).ecomplexity x + c := by
  obtain ⟨c_s, c_p, hsim⟩ := exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨max c_s c_p, fun s x y => ?_⟩
  by_cases htop : (condOfMultiTapeTMInSpace tm s y).ecomplexity x = ⊤
  · simp [htop]
  · obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity htop
    obtain ⟨t, hcomp⟩ := condOfMultiTapeTMInSpace_produces_iff.mp hprod
    have hmono := condSpaceBounded_antitone x y (Nat.mul_le_mul_right (s + 1) (le_max_left c_s c_p))
    refine (hmono.trans (hsim t s p y x hcomp)).trans ?_
    rw [← hlen]; norm_cast; exact Nat.add_le_add_left (le_max_right c_s c_p) p.length

private theorem length_delimit_undelimit_append_dropDelimited_le (p : List Bool) :
    (delimit (undelimit p) ++ dropDelimited p).length ≤ p.length + 1 := by
  fun_induction undelimit p with
  | case1 b v ih =>
    simp only [delimit_cons, dropDelimited_true_cons_cons, List.cons_append, List.length_cons] at *
    omega
  | case2 w hw =>
    cases w with
    | nil => simp
    | cons a rest =>
      cases a with
      | false => simp
      | true =>
        cases rest with
        | nil => simp
        | cons b v => simp at hw

private theorem encProd_delimit_append (u w y : List Bool) :
    encProd encBits encBits (delimit u ++ w, y) =
      doubled (delimit u) ++ encProd encBits encBits (w, y) := by
  simp only [encProd_apply, encBits_apply, delimit_eq_doubled, doubled_append, List.append_assoc]

/-- **Reverse linear-space invariance:** there exists one fixed finite-state binary multi-tape
Turing machine `U` and a constant `c` such that `C_U^{c * (s + 1)}(x) ≤ C^s(x)` for all space
budgets `s` and binary strings `x` ([Hartmanis1983], [LiVitanyi2019]). -/
theorem exists_fixed_universalTM_spaceBounded_le :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (U : MultiTapeTM K Bool S) (c : ℕ),
      ∀ (s : ℕ) (x : List Bool),
        (ofMultiTapeTMInSpace U (c * (s + 1))).ecomplexity x ≤ spaceBounded s x := by
  obtain ⟨K, S, hfin, U, C, hU⟩ := exists_binary_space_interpreter
  refine ⟨K, S, hfin, U, C * idSpaceOverhead, fun s x => le_iInf₂ fun p hp => ?_⟩
  obtain ⟨t, hsp, hrun⟩ := spaceUniversalTM_produces_iff.mp hp
  obtain ⟨hframe, _, hbound⟩ := spaceBudgetOk_eq_true_iff.mp hsp
  obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
  obtain ⟨t', hcomp⟩ := hU.computes_of_simulate hout
  have hsle : C * ((descLen (decodeDesc (undelimit p)) + 1) *
      (simSpace (decodeDesc (undelimit p)) ((dropDelimited p).map eBit) t + 1)) ≤
      C * idSpaceOverhead * (s + 1) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left C (hbound.trans ?_)
    have h1 : 1 ≤ idSpaceOverhead := Nat.succ_pos _
    nlinarith
  exact ecomplexity_le_length (ofMultiTapeTMInSpace_produces_iff.mpr
    ⟨t', hframe.symm ▸ ⟨hcomp.1, hcomp.2.1, hcomp.2.2.mono hsle⟩⟩)

/-- **Reverse conditional linear-space invariance:** there exists one fixed finite-state binary
multi-tape Turing machine `U` and a constant `c` such that `C_U^{c * (s + 1)}(x | y) ≤ C^s(x | y)
+ 1` for all space budgets `s` and binary strings `x, y` ([Hartmanis1983], [LiVitanyi2019]). -/
theorem exists_fixed_universalTM_condSpaceBounded_le :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (U : MultiTapeTM K Bool S) (c : ℕ),
      ∀ (s : ℕ) (x y : List Bool),
        (condOfMultiTapeTMInSpace U (c * (s + 1)) y).ecomplexity x ≤
          condSpaceBounded s x y + 1 := by
  obtain ⟨K, S, hfin, U, C, hU⟩ := exists_cond_binary_space_interpreter
  refine ⟨K, S, hfin, U, C * idSpaceOverhead, fun s x y => ?_⟩
  by_cases htop : condSpaceBounded s x y = ⊤
  · simp [htop]
  · obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity htop
    obtain ⟨t, hsp, hrun⟩ := condSpaceUniversalTM_produces_iff.mp hp
    obtain ⟨hframe, _, hbound⟩ := spaceBudgetOk_eq_true_iff.mp hsp
    simp only [undelimit_condUniversalTMProgram,
      dropDelimited_condUniversalTMProgram] at hframe hbound
    have hund : undelimit p = eDesc (decodeDesc (undelimit p)) :=
      (delimit_append_inj hframe).1
    obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
    simp only [undelimit_condUniversalTMProgram, dropDelimited_condUniversalTMProgram] at hout
    obtain ⟨t', hcomp⟩ := hU.computes_of_simulate hout
    have hsle : C * ((descLen (decodeDesc (undelimit p)) + 1) *
        (simSpace (decodeDesc (undelimit p))
          ((encProd encBits encBits (dropDelimited p, y)).map eBit) t + 1)) ≤
        C * idSpaceOverhead * (s + 1) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left C (hbound.trans ?_)
      have h1 : 1 ≤ idSpaceOverhead := Nat.succ_pos _
      nlinarith
    let p' := delimit (eDesc (decodeDesc (undelimit p))) ++ dropDelimited p
    have hprod : (condOfMultiTapeTMInSpace U (C * idSpaceOverhead * (s + 1)) y).Produces p'
        (out.map (· != 0)) := condOfMultiTapeTMInSpace_produces_iff.mpr
      ⟨t', (encProd_delimit_append _ _ _).symm ▸ ⟨hcomp.1, hcomp.2.1, hcomp.2.2.mono hsle⟩⟩
    refine (ecomplexity_le_length hprod).trans ?_
    change (p'.length : ℕ∞) ≤ (condSpaceUniversalTM s y).ecomplexity _ + 1
    rw [← hlen]
    have hplen : p'.length ≤ p.length + 1 := by
      simpa only [p', ← hund] using length_delimit_undelimit_append_dropDelimited_le p
    exact_mod_cast hplen

/-! ### Large-space convergence to plain complexity -/

/-- A sufficiently large space budget matches plain unconditional complexity up to an additive
constant. -/
theorem exists_spaceBounded_le_plain_add :
    ∃ c : ℕ, ∀ x : List Bool, ∃ s : ℕ, spaceBounded s x ≤ plain x + c := by
  classical
  obtain ⟨k, State, hfin, tm, C, D, hsearch, _⟩ :=
    exists_unboundedSearch computableInPolyTime_universalTMRunFor
  obtain ⟨c_s, c_p, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨c_p, fun x => ?_⟩
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (plain_ne_top x)
  obtain ⟨t₁, ht₁⟩ := produces_iff_exists_mem_runFor.mp hprod
  have hex : ∃ t, (universalTMRunFor p t).isSome :=
    ⟨t₁, Option.isSome_iff_exists.mpr ⟨x, Option.mem_def.mp ht₁⟩⟩
  let t := Nat.find hex
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  have hpy : universalTM.Produces p y :=
    produces_iff_exists_mem_runFor.mpr ⟨t, Option.mem_def.mpr hy⟩
  have hyx : y = x := hpy.unique hprod
  have hcomp := hsearch p t x (fun m hm => Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hm))
    (hyx ▸ hy)
  refine ⟨c_s * (C * (t + p.length + 1) ^ D + 1), (hsim _ _ p x hcomp).trans ?_⟩
  change ((p.length + c_p : ℕ) : ℕ∞) ≤ universalTM.ecomplexity x + c_p
  rw [← hlen]; norm_cast

/-- The large-space infimum of `spaceBounded` agrees with `plain` up to an additive constant. -/
theorem exists_iInf_spaceBounded_le_plain_add :
    ∃ c : ℕ, ∀ x : List Bool, (⨅ s : ℕ, spaceBounded s x) ≤ plain x + c := by
  obtain ⟨c, hc⟩ := exists_spaceBounded_le_plain_add
  exact ⟨c, fun x => let ⟨s, hs⟩ := hc x; (iInf_le _ s).trans hs⟩

/-- A sufficiently large space budget matches plain conditional complexity up to an additive
constant. -/
theorem exists_condSpaceBounded_le_condPlain_add :
    ∃ c : ℕ, ∀ x y : List Bool, ∃ s : ℕ, condSpaceBounded s x y ≤ condPlain x y + c := by
  classical
  let f : (List Bool × List Bool) → ℕ → Option (List Bool) :=
    fun py t => condUniversalTMRunFor py.1 py.2 t
  have hrun : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => f p.1 p.2)
      (encProd (encProd encBits encBits) encUnary) (encSilentOption encBits) :=
    (computableInPolyTime_universalTMRunFor.comp
      ((computableInPolyTime_condUniversalTMProgram.comp
        (ComputableInPolyTime.fst (encProd encBits encBits) encUnary)).prod
        (ComputableInPolyTime.snd (encProd encBits encBits) encUnary))).of_enc_eq fun _ => rfl
  obtain ⟨k, State, hfin, tm, C, D, hsearch, _⟩ :=
    exists_unboundedSearch (encIn := encProd encBits encBits) (encOut := encBits) (f := f) hrun
  obtain ⟨c_s, c_p, hsim⟩ := exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨c_p, fun x y => ?_⟩
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (condPlain_ne_top x y)
  obtain ⟨t₁, ht₁⟩ := produces_iff_exists_mem_runFor.mp hprod
  have hex : ∃ t, (condUniversalTMRunFor p y t).isSome :=
    ⟨t₁, Option.isSome_iff_exists.mpr ⟨x, Option.mem_def.mp ht₁⟩⟩
  let t := Nat.find hex
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  have hpz : (condUniversalTM y).Produces p z :=
    produces_iff_exists_mem_runFor.mpr ⟨t, Option.mem_def.mpr hz⟩
  have hzx : z = x := hpz.unique hprod
  have hcomp := hsearch (p, y) t x
    (fun m hm => Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hm)) (hzx ▸ hz)
  refine ⟨c_s * (C * (t + (encProd encBits encBits (p, y)).length + 1) ^ D + 1),
    (hsim _ _ p y x hcomp).trans ?_⟩
  change ((p.length + c_p : ℕ) : ℕ∞) ≤ (condUniversalTM y).ecomplexity x + c_p
  rw [← hlen]; norm_cast

/-- The large-space infimum of `condSpaceBounded` agrees with `condPlain` up to an additive
constant. -/
theorem exists_iInf_condSpaceBounded_le_condPlain_add :
    ∃ c : ℕ, ∀ x y : List Bool, (⨅ s : ℕ, condSpaceBounded s x y) ≤ condPlain x y + c := by
  obtain ⟨c, hc⟩ := exists_condSpaceBounded_le_condPlain_add
  exact ⟨c, fun x y => let ⟨s, hs⟩ := hc x y; (iInf_le _ s).trans hs⟩

/-! ### Invariance for space-bounded functions and basic upper bounds -/

/-- **Space-bounded invariance for `ComputableInSpaceWithOutput`:** if `f : List Bool → List Bool`
is computable in space `O(S)`, then there exist constants `c_s` and `c_p` such that for every `w`,
`C^{c_s (S w + 1)}(f w) ≤ |w| + c_p`. -/
theorem exists_spaceBounded_le_of_computableInSpace {f : List Bool → List Bool}
    {S : List Bool → ℕ} (hf : ComputableInSpaceWithOutput f encBits encBits S) :
    ∃ (c_s c_p : ℕ), ∀ w : List Bool,
      spaceBounded (c_s * (S w + 1)) (f w) ≤ (w.length + c_p : ℕ) := by
  obtain ⟨tf, c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hf
  obtain ⟨c₂, c_p, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨c₂ * (c₁ + 1), c_p, fun w => (spaceBounded_antitone (f w) ?_).trans
    (hsim (tf w) (c₁ * (S w + 1)) w (f w) (htm w))⟩
  have h1 : 1 ≤ S w + 1 := Nat.succ_pos _
  nlinarith

/-- **Space-bounded conditional invariance for `ComputableInSpaceWithOutput`:** if
`F : List Bool × List Bool → List Bool` is computable in space `O(S)`, then there exist constants
`c_s` and `c_p` such that for all `w` and `y`,
`C^{c_s (S (w, y) + 1)}(F (w, y) | y) ≤ |w| + c_p`. -/
theorem exists_condSpaceBounded_le_of_computableInSpace
    {F : List Bool × List Bool → List Bool} {S : List Bool × List Bool → ℕ}
    (hF : ComputableInSpaceWithOutput F (encProd encBits encBits) encBits S) :
    ∃ (c_s c_p : ℕ), ∀ (w y : List Bool),
      condSpaceBounded (c_s * (S (w, y) + 1)) (F (w, y)) y ≤ (w.length + c_p : ℕ) := by
  obtain ⟨tF, c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  obtain ⟨c₂, c_p, hsim⟩ := exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM tm
  refine ⟨c₂ * (c₁ + 1), c_p, fun w y => (condSpaceBounded_antitone (F (w, y)) y ?_).trans
    (hsim (tF (w, y)) (c₁ * (S (w, y) + 1)) w y (F (w, y)) (htm (w, y)))⟩
  have h1 : 1 ≤ S (w, y) + 1 := Nat.succ_pos _
  nlinarith

/-- At space budget `0`, the minimal binary identity description `idDesc` copies any input `x`
to the output tape in `x.length + 1` steps. -/
theorem mem_universalTMRunForSpace_zero_idDesc (x : List Bool) :
    x ∈ universalTMRunForSpace 0 (delimit (eDesc idDesc) ++ x) (x.length + 1) := by
  refine mem_universalTMRunForSpace_iff.mpr ⟨spaceBudgetOk_eq_true_iff.mpr ?_, ?_⟩
  · simp only [undelimit_delimit_append, decodeDesc_eDesc, dropDelimited_delimit_append,
      simSpace_idDesc]
    exact ⟨trivial, isBinaryDesc_idDesc, by simp [idSpaceOverhead_eq]⟩
  · refine mem_universalTMRunFor_iff.mpr ⟨x.map eBit, ?_, ?_⟩
    · simpa only [undelimit_delimit_append, decodeDesc_eDesc, dropDelimited_delimit_append] using
        simulate_idDesc x
    · induction x with
      | nil => rfl
      | cons b _ ih =>
        cases b <;> simp [show eBit false = 0 from rfl, show eBit true = 1 from rfl, ih]

/-- **Zero-space unconditional upper bound:** every binary string `x` can be printed at space
budget `0` (using `idDesc`) by a program of length at most `|x| + O(1)`. -/
theorem exists_spaceBounded_zero_le_length_add :
    ∃ c : ℕ, ∀ x : List Bool, spaceBounded 0 x ≤ (x.length + c : ℕ) := by
  refine ⟨(delimit (eDesc idDesc)).length, fun x => ?_⟩
  have hprod : (spaceUniversalTM 0).Produces (delimit (eDesc idDesc) ++ x) x :=
    produces_iff_exists_mem_runFor.mpr ⟨x.length + 1, mem_universalTMRunForSpace_zero_idDesc x⟩
  refine (ecomplexity_le_length hprod).trans ?_
  rw [List.length_append, Nat.add_comm]

/-- Every string has finite unconditional space-bounded complexity at every space budget `s`. -/
theorem spaceBounded_ne_top (s : ℕ) (x : List Bool) : spaceBounded s x ≠ ⊤ := by
  obtain ⟨c, hc⟩ := exists_spaceBounded_zero_le_length_add
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := x.length + c))
    ((spaceBounded_antitone x (Nat.zero_le s)).trans (hc x))

/-- **Space-bounded self-conditioning (`C^{O(|y|)}(y | y) ≤ O(1)`):** every string has constant
conditional complexity given itself within linear work space. -/
theorem exists_condSpaceBounded_self_le :
    ∃ (c_s c_p : ℕ), ∀ y : List Bool,
      condSpaceBounded (c_s * (y.length + 2)) y y ≤ c_p := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace
      (ComputableInSpaceWithOutput.snd encBits encBits)
  exact ⟨c_s, c_p, fun y => by simpa [add_assoc] using hbound [] y⟩

/-- **Space-bounded trivial upper bound (`C^{O(|x| + |y|)}(x | y) ≤ |x| + O(1)`):** every string
`x` is described given `y` within linear work space by a program of length at most `|x| + O(1)`. -/
theorem exists_condSpaceBounded_le_length_add :
    ∃ (c_s c_p : ℕ), ∀ x y : List Bool,
      condSpaceBounded (c_s * (2 * x.length + y.length + 2)) x y ≤ (x.length + c_p : ℕ) := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace
      (ComputableInSpaceWithOutput.fst encBits encBits)
  exact ⟨c_s, c_p, fun x y => by
    have hlen : (encProd encBits encBits (x, y)).length + 1 = 2 * x.length + y.length + 2 := by
      simp only [encProd_apply, encBits_apply, List.length_append, length_delimit]
      omega
    exact hlen ▸ hbound x y⟩

/-! ### Counting, incompressibility, decidability, and computable target sets -/

/-- Fewer than `2 ^ r` strings of length `n` have `spaceBounded s x < r`. -/
theorem encard_setOf_spaceBounded_lt (s n r : ℕ) :
    {x : List Bool | x.length = n ∧ spaceBounded s x < r}.encard < 2 ^ r :=
  lt_of_le_of_lt (Set.encard_le_encard fun _ hx => hx.2)
    ((spaceUniversalTM s).encard_setOf_ecomplexity_lt r)

/-- For every length `n`, there exists an `n`-bit string incompressible under every space budget
`s` ([Hartmanis1983], [LiVitanyi2019]). -/
theorem exists_length_eq_forall_le_spaceBounded (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ, (n : ℕ∞) ≤ spaceBounded s x := by
  obtain ⟨x, hx, hplain⟩ := universalTM.exists_length_eq_le_ecomplexity n
  exact ⟨x, hx, fun s => hplain.trans (plain_le_spaceBounded s x)⟩

/-- Fewer than `2 ^ r` strings of length `n` have `condSpaceBounded s x y < r`. -/
theorem encard_setOf_condSpaceBounded_lt (s : ℕ) (y : List Bool) (n r : ℕ) :
    {x : List Bool | x.length = n ∧ condSpaceBounded s x y < r}.encard < 2 ^ r :=
  lt_of_le_of_lt (Set.encard_le_encard fun _ hx => hx.2)
    ((condSpaceUniversalTM s y).encard_setOf_ecomplexity_lt r)

/-- For every condition `y` and length `n`, there exists a string `x` of length `n` that is
incompressible under every space budget `s`. -/
theorem exists_length_eq_forall_le_condSpaceBounded (y : List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ, (n : ℕ∞) ≤ condSpaceBounded s x y :=
  let ⟨x, hx, hall⟩ := exists_length_eq_forall_le_condTimeBoundedAt y n
  ⟨x, hx, fun s => ((iInf_condTimeBoundedAt x y) ▸ le_iInf hall).trans
    (condPlain_le_condSpaceBounded s x y)⟩

private theorem exists_length_le_iff_fin {P : List Bool → Prop} {k : ℕ} :
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool, P (List.ofFn f)) ↔
      ∃ p : List Bool, p.length ≤ k ∧ P p :=
  ⟨fun ⟨m, f, h⟩ => ⟨List.ofFn f, by simp [Nat.lt_succ_iff.mp m.isLt], h⟩,
    fun ⟨p, hp, h⟩ => ⟨⟨p.length, Nat.lt_succ_of_le hp⟩, p.get, by simpa [List.ofFn_get] using h⟩⟩

/-- Decidability of `spaceBounded s x ≤ k`, by bounded search over binary programs of length at most
`k` run up to their configuration-count clock `spaceClock`. -/
instance decidableSpaceBoundedLe (s : ℕ) (x : List Bool) (k : ℕ) :
    Decidable (spaceBounded s x ≤ k) :=
  decidable_of_iff
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool,
      x ∈ universalTMRunForSpace s (List.ofFn f) (spaceClock s (List.ofFn f))) <| by
    simp only [spaceBounded, ecomplexity_le_natCast_iff, spaceUniversalTM_produces_iff_spaceClock]
    exact exists_length_le_iff_fin (P := fun p => x ∈ universalTMRunForSpace s p (spaceClock s p))

/-- Decidability of `condSpaceBounded s x y ≤ k`, by bounded search over binary programs of length
at most `k` run up to their configuration-count clock `spaceClock`. -/
instance decidableCondSpaceBoundedLe (s : ℕ) (x y : List Bool) (k : ℕ) :
    Decidable (condSpaceBounded s x y ≤ k) :=
  decidable_of_iff
    (∃ m : Fin (k + 1), ∃ f : Fin m.val → Bool,
      x ∈ universalTMRunForSpace s (condUniversalTMProgram (List.ofFn f) y)
        (spaceClock s (condUniversalTMProgram (List.ofFn f) y))) <| by
    simp only [condSpaceBounded, ecomplexity_le_natCast_iff,
      condSpaceUniversalTM_produces_iff_spaceClock]
    exact exists_length_le_iff_fin (P := fun p =>
      x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)))

/-- Explicit computable enumeration of all `n`-bit strings with `condSpaceBounded s x y ≤ k`,
constructed by running every binary program of length at most `k` up to its configuration-count
clock `spaceClock`. -/
def condSpaceTargetSet (s k : ℕ) (y : List Bool) (n : ℕ) : Finset (BitString n) :=
  (Finset.range (k + 1)).biUnion fun m =>
    (Finset.univ : Finset (Fin m → Bool)).biUnion fun f =>
      let p := List.ofFn f
      match universalTMRunForSpace s (condUniversalTMProgram p y)
          (spaceClock s (condUniversalTMProgram p y)) with
      | none => ∅
      | some out =>
        if h : out.length = n then {fun i : Fin n => out[i.val]'(h.symm ▸ i.isLt)} else ∅

/-- Membership in `condSpaceTargetSet s k y n` is exact: it consists precisely of those `n`-bit
strings `x` satisfying `condSpaceBounded s (List.ofFn x) y ≤ k`. -/
theorem mem_condSpaceTargetSet_iff {s k n : ℕ} {y : List Bool} {x : BitString n} :
    x ∈ condSpaceTargetSet s k y n ↔ condSpaceBounded s (List.ofFn x) y ≤ k := by
  simp only [condSpaceTargetSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm, f, hx⟩
    cases hrun : universalTMRunForSpace s (condUniversalTMProgram (List.ofFn f) y)
        (spaceClock s (condUniversalTMProgram (List.ofFn f) y)) with
    | none => simp [hrun] at hx
    | some out =>
      simp only [hrun] at hx
      split_ifs at hx with hlen
      · simp only [Finset.mem_singleton] at hx
        rw [show List.ofFn x = out from List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [hx]]
        exact ecomplexity_le_natCast_iff.mpr
          ⟨List.ofFn f, by simp [hm],
            condSpaceUniversalTM_produces_iff_spaceClock.mpr (by simp [hrun])⟩
      · simp at hx
  · intro hle
    obtain ⟨p, hplen, hprod⟩ := ecomplexity_le_natCast_iff.mp hle
    refine ⟨p.length, hplen, p.get, ?_⟩
    simp [Option.mem_def.mp (condSpaceUniversalTM_produces_iff_spaceClock.mp hprod)]

/-- The computable space-bounded conditional target set has cardinality strictly less than
`2 ^ (k + 1)`. -/
theorem card_condSpaceTargetSet_lt (s k : ℕ) (y : List Bool) (n : ℕ) :
    (condSpaceTargetSet s k y n).card < 2 ^ (k + 1) := by
  have henc := (condSpaceUniversalTM s y).encard_setOf_ecomplexity_le_lt
    (fun (_ _ : BitString n) h => List.ofFn_inj.mp h) k
  rw [show {x : BitString n | (condSpaceUniversalTM s y).ecomplexity (List.ofFn x) ≤ k} =
      (condSpaceTargetSet s k y n : Set (BitString n)) from
        Set.ext fun _ => mem_condSpaceTargetSet_iff.symm,
    Set.encard_coe_eq_coe_finsetCard] at henc
  exact_mod_cast henc

end Cslib.Kolmogorov
