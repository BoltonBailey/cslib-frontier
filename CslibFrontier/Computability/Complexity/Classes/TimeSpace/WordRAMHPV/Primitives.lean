/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.InputBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.IterateUntil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Turing-machine primitives for the Hopcroft–Paul–Valiant Word-RAM evaluator

Provides concrete multi-tape Turing-machine encodings and `ComputableInSpaceWithOutput` certificates
for
the primitive operations used when lowering `Cslib.WordRAM.HPV.evalHPV` (`#15039`):

* `Cslib.WordRAM.HPV.TMCPU`, `encTMCPU`, `encWriteInfo`: `r`-independent CPU state and write
  records, with `toCPU` / `toTM` bridges and `WordsLt` length bounds.
* `Cslib.WordRAM.HPV.stepQueryTM`, `stepAdvanceTM`: single-step Word-RAM instruction dispatch
  using `LinearSpaceBasis B`.
* `Cslib.WordRAM.HPV.initMem_inSpace`, `codeLookup_inSpace`, `codeStrictInc_inSpace`,
  `logWidth_inSpace`, `twoPowLogWidth_inSpace`, `hpvBudgetMax_inSpace`: space-bounded primitives.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### `TMCPU` and `WriteInfo` encodings -/

/-- Register-list representation of `CPUState r` independent of `r`, suitable for `MultiTapeTM`. -/
structure TMCPU where
  /-- Whether the CPU has halted (`pc` stores the halt output). -/
  halted : Bool
  /-- Whether the CPU has faulted. -/
  faulted : Bool
  /-- Program counter when running, or output word when halted. -/
  pc : ℕ
  /-- Register file stored as a list. -/
  regs : List ℕ
  deriving DecidableEq, Inhabited

/-- Binary framing encoding of `TMCPU`. -/
enc_structure encTMCPU : TMCPU where
  halted : encBool,
  faulted : encBool,
  pc : encNat,
  regs : (encList encNat)

/-- Binary framing encoding of `WriteInfo`. -/
enc_structure encWriteInfo : WriteInfo where
  hasWrite : encBool,
  addr : encNat,
  val : encNat

/-- Default non-faulted, non-halted dummy CPU state with empty registers. -/
@[expose] def TMCPU.defaultCPU : TMCPU := ⟨false, false, 0, []⟩

/-- `TMCPU.defaultCPU` is not halted. -/
@[simp]
theorem TMCPU.defaultCPU_halted : TMCPU.defaultCPU.halted = false := rfl

/-- `TMCPU.defaultCPU` is not faulted. -/
@[simp]
theorem TMCPU.defaultCPU_faulted : TMCPU.defaultCPU.faulted = false := rfl

/-- `TMCPU.defaultCPU` has program counter `0`. -/
@[simp]
theorem TMCPU.defaultCPU_pc : TMCPU.defaultCPU.pc = 0 := rfl

/-- `TMCPU.defaultCPU` has an empty register list. -/
@[simp]
theorem TMCPU.defaultCPU_regs : TMCPU.defaultCPU.regs = [] := rfl

/-- Convert a `TMCPU` back to `CPUState r`. -/
@[expose] def TMCPU.toCPU (r : ℕ) (s : TMCPU) : CPUState r :=
  if s.faulted then .faulted
  else if s.halted then .halted s.pc
  else .running s.pc (fun i => s.regs.getD i.val 0)

/-- Convert `CPUState r` into `TMCPU`. -/
@[expose] def CPUState.toTM {r : ℕ} : CPUState r → TMCPU
  | .running pc regs => ⟨false, false, pc, List.ofFn regs⟩
  | .halted out => ⟨true, false, out, []⟩
  | .faulted => ⟨false, true, 0, []⟩

/-- Running invariant: whenever `s` is in running mode, its register list has length `r`. -/
@[expose] def TMCPU.ValidRegs (r : ℕ) (s : TMCPU) : Prop :=
  s.faulted = false → s.halted = false → s.regs.length = r

/-- Word-width bound on a `TMCPU`: all words are `< 2 ^ w` and running `pc ≤ pcBound`. -/
@[expose] def TMCPU.WordsLt (w pcBound : ℕ) (s : TMCPU) : Prop :=
  (if s.halted then s.pc < 2 ^ w else s.pc ≤ pcBound) ∧ ∀ v ∈ s.regs, v < 2 ^ w

/-- Word-width bound on a `WriteInfo`. -/
@[expose] def WriteInfo.WordsLt (w : ℕ) (wr : WriteInfo) : Prop :=
  wr.addr < 2 ^ w ∧ wr.val < 2 ^ w

/-- Round-trip conversion from `CPUState r` to `TMCPU` and back. -/
@[simp]
theorem TMCPU.toCPU_toTM {r : ℕ} (σ : CPUState r) : σ.toTM.toCPU r = σ := by
  cases σ with
  | faulted => rfl
  | halted out => rfl
  | running pc regs =>
    simp only [CPUState.toTM, TMCPU.toCPU, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Converting a `TMCPU` to `CPUState r` preserves the `faulted` flag. -/
@[simp]
theorem TMCPU.isFaulted_toCPU {r : ℕ} (s : TMCPU) : (s.toCPU r).isFaulted = s.faulted := by
  unfold TMCPU.toCPU
  cases s.faulted
  · cases s.halted <;> rfl
  · rfl

/-- `CPUState.toTM` always produces a `TMCPU` with valid register length. -/
@[simp]
theorem CPUState.toTM_validRegs {r : ℕ} (σ : CPUState r) : σ.toTM.ValidRegs r := by
  cases σ with
  | faulted =>
    intro hf
    cases hf
  | halted out =>
    intro _ hh
    cases hh
  | running pc regs =>
    intro _ _
    simp [CPUState.toTM]

/-- `TMCPU.defaultCPU` satisfies `WordsLt w pcBound`. -/
@[simp]
theorem TMCPU.defaultCPU_wordsLt {w pcBound : ℕ} : TMCPU.defaultCPU.WordsLt w pcBound :=
  ⟨Nat.zero_le _, fun _ h => nomatch h⟩

/-- `(initCPU r).toTM` satisfies `WordsLt w pcBound`. -/
@[simp]
theorem CPUState.initCPU_wordsLt {r w pcBound : ℕ} :
    (initCPU r).toTM.WordsLt w pcBound := by
  refine ⟨by simp [initCPU, CPUState.toTM], fun v hv => ?_⟩
  simp only [initCPU, CPUState.toTM, List.mem_ofFn] at hv
  obtain ⟨_, rfl⟩ := hv
  exact Nat.two_pow_pos w

/-- `WriteInfo.none` satisfies `WordsLt w`. -/
@[simp]
theorem WriteInfo.none_wordsLt (w : ℕ) : WriteInfo.none.WordsLt w :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩

private lemma length_encBool (b : Bool) : (encBool b).length = 1 := rfl

/-- Length bound on `encTMCPU s` under `WordsLt w pcBound` and `s.regs.length ≤ r`. -/
theorem length_encTMCPU_le {r w pcBound : ℕ} {s : TMCPU} (hw : s.WordsLt w pcBound)
    (hlen : s.regs.length ≤ r) :
    (encTMCPU s).length ≤
      8 * ((r + 1) * (w + 1) + (encNat pcBound).length + 4) := by
  have hpc : (encNat s.pc).length ≤ w + (encNat pcBound).length + 1 := by
    rcases Bool.eq_false_or_eq_true s.halted with hh | hh
    · have h1 := hw.1
      simp only [hh, ↓reduceIte] at h1
      have hsz := length_encNat_le_of_lt_two_pow h1
      omega
    · have h1 := hw.1
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1
      have hsz : (encNat s.pc).length ≤ (encNat pcBound).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size h1
      omega
  have hregs : (encList encNat s.regs).length ≤ r * (2 * w + 1) := by
    rw [length_encList]
    have hmap : (s.regs.map fun a => 2 * (encNat a).length + 1).sum ≤
        (s.regs.map fun _ => 2 * w + 1).sum := by
      refine List.sum_le_sum fun a ha => ?_
      have := length_encNat_le_of_lt_two_pow (hw.2 a ha)
      omega
    have hsum : (s.regs.map fun _ => 2 * w + 1).sum = s.regs.length * (2 * w + 1) := by
      simp [List.map_const', List.sum_replicate]
    exact hmap.trans (hsum ▸ Nat.mul_le_mul_right _ hlen)
  simp only [encTMCPU_apply, encTMCPUFields, length_encProd, length_encBool]
  nlinarith

/-- Length bound on `encWriteInfo wr` under `WriteInfo.WordsLt w`. -/
theorem length_encWriteInfo_le {w : ℕ} {wr : WriteInfo} (hw : wr.WordsLt w) :
    (encWriteInfo wr).length ≤ 8 * (w + 2) := by
  have h1 := length_encNat_le_of_lt_two_pow hw.1
  have h2 := length_encNat_le_of_lt_two_pow hw.2
  enc_len [encWriteInfo_apply, encWriteInfoFields]

/-! ### Single-step Word-RAM query and advance on `TMCPU` -/

/-- Extract the memory address queried by instruction `ins` on `TMCPU` state `s`, if any. -/
@[expose] def stepQueryInstr {B : Basis} {r : ℕ} (ins : Option (Instr B r)) (s : TMCPU) :
    Option ℕ :=
  match ins with
  | some (.op (.load _ a)) => some (s.regs.getD a.val 0)
  | _ => none

/-- Compute `stepQuery` on a `TMCPU`. -/
def stepQueryTM {B : Basis} {r : ℕ} (p : Program B r) (s : TMCPU) : Option ℕ :=
  if s.faulted || s.halted then none else stepQueryInstr ((p.map some).getD s.pc none) s

/-- Definitional unfolding of `stepQueryTM` in terms of `stepQueryInstr`. -/
theorem stepQueryTM_eq_instr {B : Basis} {r : ℕ} (p : Program B r) (s : TMCPU) :
    stepQueryTM p s =
      if s.faulted || s.halted then none else stepQueryInstr ((p.map some).getD s.pc none) s := by
  unfold stepQueryTM
  rfl

private lemma getD_map_some_eq {α : Type*} (l : List α) (i : ℕ) :
    (l.map some).getD i none = l[i]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem stepQueryTM_eq {B : Basis} {r : ℕ} (p : Program B r) {s : TMCPU} :
    stepQueryTM p s = stepQuery p (s.toCPU r) := by
  unfold stepQueryTM stepQuery TMCPU.toCPU
  cases hf : s.faulted <;> cases hh : s.halted
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, getD_map_some_eq, stepQueryInstr]
    cases hp : p[s.pc]? with
    | none => rfl
    | some ins => cases ins with
      | op o => cases o <;> rfl
      | jump _ | branch _ _ | halt _ | rand _ _ => rfl
  · simp
  · simp
  · simp

theorem stepQueryTM_wordsLt {B : Basis} {r w pcBound a : ℕ} (p : Program B r) {s : TMCPU}
    (hw : s.WordsLt w pcBound) (hq : stepQueryTM p s = some a) : a < 2 ^ w := by
  unfold stepQueryTM at hq
  by_cases hfh : (s.faulted || s.halted) = true
  · rw [ite_eq_left hfh] at hq
    cases hq
  rw [ite_eq_right hfh, getD_map_some_eq] at hq
  unfold stepQueryInstr at hq
  cases hpc : p[s.pc]? with
  | none =>
    rw [hpc] at hq
    cases hq
  | some ins =>
    rw [hpc] at hq
    cases ins with
    | op o =>
      cases o with
      | load _ reg =>
        simp only [Option.some.injEq] at hq
        rw [← hq, List.getD_eq_getElem?_getD]
        cases hget : s.regs[reg.val]? with
        | none => simp [Nat.two_pow_pos w]
        | some v =>
          simp only [Option.getD_some]
          exact hw.2 v (List.mem_of_getElem? hget)
      | const _ _ | copy _ _ | alu _ _ _ | store _ _ => cases hq
    | jump _ | branch _ _ | halt _ | rand _ _ => cases hq

/-- `stepQueryTM p` is computable in linear space. -/
theorem stepQueryTM_inSpace {B : Basis} {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput (stepQueryTM p) encTMCPU (encSilentOption encNat)
      fun s => (encTMCPU s).length := by
  have hdisp :
    ComputableInSpaceWithOutput (fun s : TMCPU => stepQueryInstr ((p.map some).getD s.pc none) s)
      encTMCPU (encSilentOption encNat) fun s => (encTMCPU s).length := by
    refine budget_dispatch (p.map some) none stepQueryInstr (fun ins _ => ?_) (by space)
    cases ins with
    | none => exact budget_const none
    | some ins => cases ins with
      | op o => cases o with
        | load _ _ => space [stepQueryInstr]
        | const _ _ | copy _ _ | alu _ _ _ | store _ _ => exact budget_const none
      | jump _ | branch _ _ | halt _ | rand _ _ => exact budget_const none
  have hfh : ComputableInSpaceWithOutput (fun s : TMCPU => s.faulted || s.halted) encTMCPU encBool
      fun s => (encTMCPU s).length := by space
  exact (budget_ite hfh (budget_const none) hdisp).of_enc_eq fun _ => rfl

/-- Jump target PC of `ins` (`0` for non-jump instructions). -/
@[expose] def instrJumpTarget {B : Basis} {r : ℕ} : Instr B r → ℕ
  | .jump t | .branch _ t => t
  | _ => 0

/-- Program-counter upper bound for a fixed program `p`. -/
@[expose] def programPCBound {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  p.length + (p.map instrJumpTarget).sum

/-- Valid instruction index gives program-counter and jump-target bounds via `programPCBound p`. -/
theorem pcBound_of_getElem? {B : Basis} {r : ℕ} {p : Program B r} {pc : ℕ} {ins : Instr B r}
    (hp : p[pc]? = some ins) :
    pc + 1 ≤ programPCBound p ∧ instrJumpTarget ins ≤ programPCBound p := by
  have hlt : pc < p.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hp
    cases hp
  have hle : instrJumpTarget ins ≤ (p.map instrJumpTarget).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨ins, List.mem_of_getElem? hp, rfl⟩)
  refine ⟨by unfold programPCBound; omega, ?_⟩
  unfold programPCBound
  exact hle.trans (Nat.le_add_left _ _)

/-- Read the argument words of basis operation `f` at register indices `args` from `regs`. -/
@[expose] def readArgs {B : Basis} {r : ℕ} (f : B.Op) (args : Fin (B.Arity f) → Fin r)
    (regs : List ℕ) : List ℕ :=
  (List.finRange (B.Arity f)).map fun k => regs.getD (args k).val 0

/-- Execute one Word-RAM instruction `ins` on `TMCPU` state `s` with word width `w`. -/
@[expose] def stepInstrTM {B : Basis} {r : ℕ} (ins : Option (Instr B r)) :
    (ℕ × ℕ) × TMCPU × ℕ → TMCPU × WriteInfo
  | ((w, twoPowW), (s, lv)) =>
    match ins with
    | none => (⟨false, true, 0, []⟩, WriteInfo.none)
    | some (.rand _ _) => (⟨false, true, 0, []⟩, WriteInfo.none)
    | some (.halt i) => (⟨true, false, s.regs.getD i.val 0, []⟩, WriteInfo.none)
    | some (.jump t) => (⟨false, false, t, s.regs⟩, WriteInfo.none)
    | some (.branch c t) =>
      let cond := match c with
        | .eq i j => decide (s.regs.getD i.val 0 = s.regs.getD j.val 0)
        | .lt i j => decide (s.regs.getD i.val 0 < s.regs.getD j.val 0)
      (⟨false, false, if cond then t else s.pc + 1, s.regs⟩, WriteInfo.none)
    | some (.op (.const d v)) =>
      if v < twoPowW then (⟨false, false, s.pc + 1, s.regs.set d.val v⟩, WriteInfo.none)
      else (⟨false, true, 0, []⟩, WriteInfo.none)
    | some (.op (.copy d src)) =>
      (⟨false, false, s.pc + 1, s.regs.set d.val (s.regs.getD src.val 0)⟩, WriteInfo.none)
    | some (.op (.load d _)) =>
      (⟨false, false, s.pc + 1, s.regs.set d.val lv⟩, WriteInfo.none)
    | some (.op (.store a src)) =>
      (⟨false, false, s.pc + 1, s.regs⟩, ⟨true, s.regs.getD a.val 0, s.regs.getD src.val 0⟩)
    | some (.op (.alu f d args)) =>
      (interpChecked B w f (readArgs f args s.regs)).elim
        (⟨false, true, 0, []⟩, WriteInfo.none)
        fun val => (⟨false, false, s.pc + 1, s.regs.set d.val val⟩, WriteInfo.none)

/-- Execute one step of `p` on `((w, twoPowW), s, lv)`. -/
def stepAdvanceTM {B : Basis} {r : ℕ} (p : Program B r) :
    (ℕ × ℕ) × TMCPU × ℕ → TMCPU × WriteInfo
  | ((w, twoPowW), (s, lv)) =>
    if s.faulted || s.halted then (s, WriteInfo.none)
    else stepInstrTM ((p.map some).getD s.pc none) ((w, twoPowW), s, lv)

/-- Definitional unfolding of `stepAdvanceTM` in terms of `stepInstrTM`. -/
theorem stepAdvanceTM_eq_stepInstr {B : Basis} {r : ℕ} (p : Program B r) (w twoPowW : ℕ)
    (s : TMCPU) (lv : ℕ) :
    stepAdvanceTM p ((w, twoPowW), s, lv) =
      if s.faulted || s.halted then (s, WriteInfo.none)
      else stepInstrTM ((p.map some).getD s.pc none) ((w, twoPowW), s, lv) := by
  unfold stepAdvanceTM
  rfl

private lemma regs_set_toCPU {r : ℕ} (regs : List ℕ) (hlen : regs.length = r) (d : Fin r)
    (v : ℕ) :
    (fun i : Fin r => (regs.set d.val v).getD i.val 0) =
      Function.update (fun i : Fin r => regs.getD i.val 0) d v := by
  funext i
  by_cases hi : i = d
  · subst hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : i.val < regs.length)]
  · have hne : d.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, hi]

private lemma readArgs_getD {B : Basis} {r : ℕ} (f : B.Op) (args : Fin (B.Arity f) → Fin r)
    (regs : List ℕ) (k : Fin (B.Arity f)) :
    (readArgs f args regs).getD k.val 0 = regs.getD (args k).val 0 := by
  simp [readArgs, List.getD_eq_getElem?_getD, k.isLt]

private lemma stepAdvance_match_op {B : Basis} {r : ℕ} (p : Program B r) (o : Op B r)
    {w twoPowW lv : ℕ} {s : TMCPU} (hp : p[s.pc]? = some (.op o))
    (htp : twoPowW = 2 ^ w) (hlen : s.regs.length = r) :
    let res := stepInstrTM (some (.op o)) ((w, twoPowW), s, lv)
    let adv := stepAdvance p w (.running s.pc (fun i => s.regs.getD i.val 0)) lv
    res.1.toCPU r = adv.1 ∧ res.2 = adv.2 ∧ res.1.ValidRegs r := by
  cases o with
  | const d v =>
    dsimp only [stepInstrTM, stepAdvance]
    rw [hp]
    by_cases hv : v < twoPowW
    · have hfv : Fits w v := by simpa [Fits, htp] using hv
      simp only [hv, ↓reduceIte, step, hp, Op.eval_const, Data.put_of_fits hfv,
        TMCPU.toCPU, Bool.false_eq_true, WriteInfo.none]
      refine ⟨congrArg (CPUState.running _) (regs_set_toCPU s.regs hlen d v), trivial,
        fun _ _ => by simp [hlen]⟩
    · have hnfv : ¬ Fits w v := by simpa [Fits, htp] using hv
      simp [hv, step, hp, Op.eval_const, Data.put, hnfv, TMCPU.toCPU, TMCPU.ValidRegs]
  | copy d src =>
    dsimp only [stepInstrTM, stepAdvance]
    simp only [hp, step, Op.eval_copy, TMCPU.toCPU, Bool.false_eq_true, ↓reduceIte, WriteInfo.none]
    refine ⟨congrArg (CPUState.running _) (regs_set_toCPU s.regs hlen d _), trivial,
      fun _ _ => by simp [hlen]⟩
  | load d a =>
    dsimp only [stepInstrTM, stepAdvance]
    simp only [hp, step, Op.eval_load, TMCPU.toCPU, Bool.false_eq_true, ↓reduceIte, WriteInfo.none]
    refine ⟨congrArg (CPUState.running _) (regs_set_toCPU s.regs hlen d lv), trivial,
      fun _ _ => by simp [hlen]⟩
  | store a src =>
    dsimp only [stepInstrTM, stepAdvance]
    simp only [hp, step, Op.eval_store, TMCPU.toCPU, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, trivial, fun _ _ => hlen⟩
  | alu f d args =>
    dsimp only [stepInstrTM, stepAdvance]
    have hfun : (fun k : Fin (B.Arity f) => (readArgs f args s.regs).getD k.val 0) =
        fun k => s.regs.getD (args k).val 0 :=
      funext fun k => readArgs_getD f args s.regs k
    have hi : interpChecked B w f (readArgs f args s.regs) =
        (B.interp w f (fun k => s.regs.getD (args k).val 0)).bind
          (fun v => if v < 2 ^ w then some v else none) := by
      unfold interpChecked
      rw [hfun]
      cases B.interp w f _ <;> rfl
    rw [hi]
    simp only [step, hp, Op.eval_alu, Function.comp_def]
    cases hbi : B.interp w f (fun k => s.regs.getD (args k).val 0) with
    | none => simp [TMCPU.toCPU, TMCPU.ValidRegs, WriteInfo.none]
    | some val =>
      by_cases hv : val < 2 ^ w
      · have hfv : Fits w val := by simpa [Fits] using hv
        simp only [Option.bind_some, hv, ↓reduceIte, Option.elim_some,
          Data.put_of_fits hfv, TMCPU.toCPU, Bool.false_eq_true, WriteInfo.none]
        refine ⟨congrArg (CPUState.running (s.pc + 1)) (regs_set_toCPU s.regs hlen d val),
          trivial, fun _ _ => by simp [hlen]⟩
      · simp [hv, Data.put, fits_iff, TMCPU.toCPU, TMCPU.ValidRegs, WriteInfo.none]

/-- Correctness bridge between `stepAdvanceTM` and `stepAdvance`. -/
theorem stepAdvanceTM_eq {B : Basis} {r : ℕ} (p : Program B r) {w twoPowW lv : ℕ} {s : TMCPU}
    (htp : twoPowW = 2 ^ w) (hs : s.ValidRegs r) :
    let res := stepAdvanceTM p ((w, twoPowW), s, lv)
    let adv := stepAdvance p w (s.toCPU r) lv
    res.1.toCPU r = adv.1 ∧ res.2 = adv.2 ∧ res.1.ValidRegs r := by
  dsimp only [stepAdvanceTM]
  cases hf : s.faulted
  · cases hh : s.halted
    · have hlen := hs hf hh
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, getD_map_some_eq, TMCPU.toCPU,
        hf, hh]
      cases hp : p[s.pc]? with
      | none =>
        simp [stepInstrTM, stepAdvance, step, hp, TMCPU.ValidRegs, WriteInfo.none]
      | some ins => cases ins with
        | rand _ _ =>
          simp [stepInstrTM, stepAdvance, step, hp, TMCPU.ValidRegs, WriteInfo.none]
        | halt i =>
          simp [stepInstrTM, stepAdvance, step, hp, TMCPU.ValidRegs, WriteInfo.none]
        | jump t =>
          simp only [stepInstrTM, stepAdvance, step, hp, Bool.false_eq_true, ↓reduceIte,
            WriteInfo.none]
          exact ⟨trivial, trivial, fun _ _ => hlen⟩
        | branch c t =>
          simp only [stepInstrTM, stepAdvance, step, hp]
          cases c <;> simp [Cond.Holds, TMCPU.ValidRegs, hlen]
        | op o => exact stepAdvance_match_op p o hp htp hlen
    · simp only [Bool.or_true, ↓reduceIte, TMCPU.toCPU, hf, hh, Bool.false_eq_true, stepAdvance]
      exact ⟨trivial, trivial, fun _ hh' => by rw [hh] at hh'; cases hh'⟩
  · simp only [Bool.true_or, ↓reduceIte, TMCPU.toCPU, hf, stepAdvance]
    exact ⟨trivial, trivial, fun hf' => by rw [hf] at hf'; cases hf'⟩

private lemma regs_getD_lt {w : ℕ} {regs : List ℕ} (hw : ∀ v ∈ regs, v < 2 ^ w) (i : ℕ) :
    regs.getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : regs[i]? with
  | none => exact Nat.two_pow_pos w
  | some v => exact hw v (List.mem_of_getElem? hg)

private lemma regs_set_lt {w : ℕ} {regs : List ℕ} (hw : ∀ v ∈ regs, v < 2 ^ w) {i v : ℕ}
    (hv : v < 2 ^ w) : ∀ u ∈ regs.set i v, u < 2 ^ w := by
  induction regs generalizing i with
  | nil =>
    intro u hu
    cases hu
  | cons a rest ih =>
    intro u hu
    cases i with
    | zero =>
      dsimp only [List.set] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hv
      · exact hw u (List.mem_cons_of_mem _ hu')
    | succ i =>
      dsimp only [List.set] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hw u List.mem_cons_self
      · exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ hu'

/-- Any value returned by `interpChecked B w f args` is strictly less than `2 ^ w`. -/
theorem interpChecked_lt_two_pow {B : Basis} {w : ℕ} {f : B.Op} {args : List ℕ} {val : ℕ}
    (hi : interpChecked B w f args = some val) : val < 2 ^ w := by
  unfold interpChecked at hi
  cases hb : B.interp w f (fun i => args.getD i.val 0) with
  | none =>
    rw [hb] at hi
    cases hi
  | some x =>
    rw [hb] at hi
    dsimp only at hi
    by_cases hlt : x < 2 ^ w
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hi
      exact hi ▸ hlt
    · simp only [hlt, ↓reduceIte] at hi
      cases hi

private lemma stepAdvanceTM_wordsLt_op {B : Basis} {r w twoPowW lv : ℕ} {p : Program B r}
    {s : TMCPU} (o : Op B r) (hp : p[s.pc]? = some (.op o)) (htp : twoPowW = 2 ^ w)
    (hsw : s.WordsLt w (programPCBound p)) (hlv : lv < 2 ^ w) :
    let res := stepInstrTM (some (.op o)) ((w, twoPowW), s, lv)
    res.1.WordsLt w (programPCBound p) ∧ res.2.WordsLt w := by
  have hpc := (pcBound_of_getElem? hp).1
  cases o with
  | const d v =>
    dsimp only [stepInstrTM]
    by_cases hv : v < twoPowW
    · have hv' : v < 2 ^ w := htp ▸ hv
      simp only [hv, ↓reduceIte]
      exact ⟨⟨hpc, regs_set_lt hsw.2 hv'⟩, WriteInfo.none_wordsLt w⟩
    · simp only [hv, ↓reduceIte]
      exact ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, WriteInfo.none_wordsLt w⟩
  | copy d src =>
    exact ⟨⟨hpc, regs_set_lt hsw.2 (regs_getD_lt hsw.2 _)⟩, WriteInfo.none_wordsLt w⟩
  | load d _ =>
    exact ⟨⟨hpc, regs_set_lt hsw.2 hlv⟩, WriteInfo.none_wordsLt w⟩
  | store a src =>
    exact ⟨⟨hpc, hsw.2⟩, ⟨regs_getD_lt hsw.2 _, regs_getD_lt hsw.2 _⟩⟩
  | alu f d args =>
    dsimp only [stepInstrTM]
    cases hi : interpChecked B w f (readArgs f args s.regs) with
    | none =>
      simp only [Option.elim_none]
      exact ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, WriteInfo.none_wordsLt w⟩
    | some val =>
      have hval : val < 2 ^ w := interpChecked_lt_two_pow hi
      simp only [Option.elim_some]
      exact ⟨⟨hpc, regs_set_lt hsw.2 hval⟩, WriteInfo.none_wordsLt w⟩

/-- `stepAdvanceTM` preserves `WordsLt w (programPCBound p)` and register length. -/
theorem stepAdvanceTM_wordsLt {B : Basis} {r w twoPowW lv : ℕ} {p : Program B r} {s : TMCPU}
    (htp : twoPowW = 2 ^ w) (hsw : s.WordsLt w (programPCBound p)) (hlv : lv < 2 ^ w) :
    let res := stepAdvanceTM p ((w, twoPowW), s, lv)
    res.1.WordsLt w (programPCBound p) ∧ res.2.WordsLt w ∧
      res.1.regs.length ≤ s.regs.length := by
  dsimp only [stepAdvanceTM]
  by_cases hfh : (s.faulted || s.halted) = true
  · simp only [hfh, ↓reduceIte]
    exact ⟨hsw, WriteInfo.none_wordsLt w, le_rfl⟩
  simp only [hfh, Bool.false_eq_true, ↓reduceIte, getD_map_some_eq]
  cases hp : p[s.pc]? with
  | none => exact ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, WriteInfo.none_wordsLt w, Nat.zero_le _⟩
  | some ins =>
    have hb := pcBound_of_getElem? hp
    cases ins with
    | rand _ _ =>
      exact ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, WriteInfo.none_wordsLt w, Nat.zero_le _⟩
    | halt i =>
      exact ⟨⟨regs_getD_lt hsw.2 _, fun _ h => by cases h⟩, WriteInfo.none_wordsLt w, Nat.zero_le _⟩
    | jump t =>
      dsimp only [instrJumpTarget] at hb
      exact ⟨⟨hb.2, hsw.2⟩, WriteInfo.none_wordsLt w, le_rfl⟩
    | branch c t =>
      dsimp only [instrJumpTarget] at hb
      refine ⟨⟨?_, hsw.2⟩, WriteInfo.none_wordsLt w, le_rfl⟩
      simp only [stepInstrTM, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact hb.2
      · exact hb.1
    | op o =>
      obtain ⟨hw1, hw2⟩ := stepAdvanceTM_wordsLt_op o hp htp hsw hlv
      refine ⟨hw1, hw2, ?_⟩
      cases o with
      | const _ _ =>
        dsimp only [stepInstrTM]
        split_ifs <;> simp
      | copy _ _ | load _ _ | store _ _ => simp [stepInstrTM]
      | alu _ _ _ =>
        dsimp only [stepInstrTM]
        cases interpChecked B w _ _ <;> simp

private lemma readArgsList_inSpace (ks : List ℕ) :
    ComputableInSpaceWithOutput (fun regs : List ℕ => ks.map fun idx => regs.getD idx 0)
      (encList encNat) (encList encNat) fun regs => (encList encNat regs).length := by
  induction ks with
  | nil => exact budget_const []
  | cons idx ks ih =>
    simpa only [List.map_cons] using
      budget_cons (budget_getD (budget_id (.refl _)) (budget_const idx)) ih

private lemma readArgs_length_le {B : Basis} {r : ℕ} (f : B.Op) (args : Fin (B.Arity f) → Fin r)
    (regs : List ℕ) :
    (encList encNat (readArgs f args regs)).length ≤
      (2 * B.Arity f + 1) * ((encList encNat regs).length + 1) := by
  rw [readArgs, length_encList, List.map_map]
  have hle : ((List.finRange (B.Arity f)).map fun k =>
      2 * (encNat (regs.getD (args k).val 0)).length + 1).sum ≤
      ((List.finRange (B.Arity f)).map fun _ => 2 * (encList encNat regs).length + 1).sum := by
    refine List.sum_le_sum fun k _ => ?_
    rw [List.getD_eq_getElem?_getD]
    cases hg : regs[(args k).val]? with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      have := length_le_encList_of_mem encNat (List.mem_of_getElem? hg)
      omega
  have hsum : ((List.finRange (B.Arity f)).map fun _ => 2 * (encList encNat regs).length + 1).sum =
      B.Arity f * (2 * (encList encNat regs).length + 1) := by
    simp [List.map_const', List.sum_replicate, List.length_finRange]
  exact hle.trans (hsum ▸ by nlinarith)

private lemma stepInstrTM_alu_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) :
    ComputableInSpaceWithOutput (stepInstrTM (some (.op (.alu f d args))))
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  let S (q : (ℕ × ℕ) × TMCPU × ℕ) :=
    q.1.1 + (encIn q).length
  have hS : (fun q => (encIn q).length) ≼ S :=
    .of_le fun _ => Nat.le_add_left _ _
  have hid := budget_id hS
  have hs : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ => q.2.1) encIn encTMCPU S :=
    fst' (snd' hid)
  have hargs :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ => readArgs f args q.2.1.regs)
      encIn (encList encNat) S := by
    have hmap := budget_comp_linear
      (readArgsList_inSpace ((List.finRange (B.Arity f)).map fun k => (args k).val))
      (encTMCPU_regs_budget hs)
    exact hmap.of_enc_eq fun q => by simp [readArgs, List.map_map, Function.comp_def]
  have hinterp : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ => interpChecked B q.1.1 f (readArgs f args q.2.1.regs))
      encIn (encSilentOption encNat) S := by
    refine budget_comp (hB f) (budget_prod (fst' (fst' hid)) hargs) ?_
    refine .of_le_linear (2 * B.Arity f + 2) (2 * B.Arity f + 1) fun q => ?_
    have ha := readArgs_length_le f args q.2.1.regs
    have hregs := encTMCPU_regs_length_le q.2.1
    have hs_len : (encTMCPU q.2.1).length ≤ (encIn q).length := by
      dsimp only [encIn]
      enc_len
    dsimp only [S]
    nlinarith
  have hnone : ComputableInSpaceWithOutput (fun _ : TMCPU => (⟨false, true, 0, []⟩, WriteInfo.none))
      encTMCPU (encProd encTMCPU encWriteInfo) fun s => (encTMCPU s).length :=
    budget_const _
  have hsome : ComputableInSpaceWithOutput
      (fun p : TMCPU × ℕ =>
        (⟨false, false, p.1.pc + 1, p.1.regs.set d.val p.2⟩, WriteInfo.none))
      (encProd encTMCPU encNat) (encProd encTMCPU encWriteInfo)
      fun p => (encProd encTMCPU encNat p).length := by
    space [WriteInfo.none]
  have hcont : ComputableInSpaceWithOutput (fun p : TMCPU × Option ℕ =>
      p.2.elim (⟨false, true, 0, []⟩, WriteInfo.none) fun val =>
        (⟨false, false, p.1.pc + 1, p.1.regs.set d.val val⟩, WriteInfo.none))
      (encProd encTMCPU (encSilentOption encNat)) (encProd encTMCPU encWriteInfo)
      fun p => (encProd encTMCPU (encSilentOption encNat) p).length :=
    (optionElimSnd hnone hsome).of_enc_eq fun _ => rfl
  exact (budget_comp_linear hcont (budget_prod hs hinterp)).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => by
    simp [stepInstrTM]

private lemma stepInstrTM_op_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (o : Op B r) :
    ComputableInSpaceWithOutput (stepInstrTM (some (.op o)))
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  let encOut := encProd encTMCPU encWriteInfo
  let S (q : (ℕ × ℕ) × TMCPU × ℕ) := q.1.1 + (encIn q).length
  have hS : (fun q => (encIn q).length) ≼ S := .of_le fun _ => Nat.le_add_left _ _
  have hid := budget_id hS
  have hs := fst' (snd' hid)
  have htwoPow := snd' (fst' hid)
  have hlv := snd' (snd' hid)
  cases o with
  | const d v =>
    exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
        if v < q.1.2 then (⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val v⟩,
          WriteInfo.none)
        else (⟨false, true, 0, []⟩, WriteInfo.none))
      encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | copy d src =>
    exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
        (⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val (q.2.1.regs.getD src.val 0)⟩,
          WriteInfo.none))
      encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | load d _ =>
    exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
        (⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val q.2.2⟩, WriteInfo.none))
      encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | store a src =>
    exact (by space : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
        (⟨false, false, q.2.1.pc + 1, q.2.1.regs⟩,
          ⟨true, q.2.1.regs.getD a.val 0, q.2.1.regs.getD src.val 0⟩))
      encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | alu f d args => exact stepInstrTM_alu_inSpace hB f d args

private lemma stepInstrTM_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (ins : Option (Instr B r)) :
    ComputableInSpaceWithOutput (stepInstrTM ins)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  let encOut := encProd encTMCPU encWriteInfo
  let S (q : (ℕ × ℕ) × TMCPU × ℕ) := q.1.1 + (encIn q).length
  have hS : (fun q => (encIn q).length) ≼ S := .of_le fun _ => Nat.le_add_left _ _
  have hid := budget_id hS
  have hs := fst' (snd' hid)
  cases ins with
  | none => exact (budget_const _).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | some ins => cases ins with
    | rand _ _ => exact (budget_const _).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
    | halt i =>
      exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
        (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
          (⟨true, false, q.2.1.regs.getD i.val 0, []⟩, WriteInfo.none))
        encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
    | jump t =>
      exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
        (fun q : (ℕ × ℕ) × TMCPU × ℕ => (⟨false, false, t, q.2.1.regs⟩, WriteInfo.none))
        encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
    | branch c t => cases c with
      | eq i j =>
        exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
          (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
            (⟨false, false, if decide (q.2.1.regs.getD i.val 0 = q.2.1.regs.getD j.val 0)
              then t else q.2.1.pc + 1, q.2.1.regs⟩, WriteInfo.none))
          encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
      | lt i j =>
        exact (by space [WriteInfo.none] : ComputableInSpaceWithOutput
          (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
            (⟨false, false, if decide (q.2.1.regs.getD i.val 0 < q.2.1.regs.getD j.val 0)
              then t else q.2.1.pc + 1, q.2.1.regs⟩, WriteInfo.none))
          encIn encOut S).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
    | op o => exact stepInstrTM_op_inSpace hB o

/-- `stepAdvanceTM p` is computable within `w + |encInput|` workspace for any `LinearSpaceBasis`. -/
theorem stepAdvanceTM_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput (stepAdvanceTM p)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  let S (q : (ℕ × ℕ) × TMCPU × ℕ) :=
    q.1.1 + (encIn q).length
  have hS : (fun q => (encIn q).length) ≼ S :=
    .of_le fun _ => Nat.le_add_left _ _
  have hid := budget_id hS
  have hs := fst' (snd' hid)
  have hdisp := budget_dispatch (p.map some) none stepInstrTM (fun _ _ => stepInstrTM_inSpace hB _)
    (encTMCPU_pc_budget hs)
  have hfh :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ => q.2.1.faulted || q.2.1.halted)
      encIn encBool S := by space
  exact (budget_ite hfh (budget_prod hs (budget_const WriteInfo.none)) hdisp).of_enc_eq
    fun ⟨⟨_, _⟩, _, _⟩ => rfl

/-! ### Initial memory, cross-load table codec, width, and potential primitives -/

/-- `initMem x a` is computable from `(a, x)` in `(encNat a).length + Nat.log2 (encBits x).length`
workspace. -/
theorem initMem_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × List Bool => initMem q.2 q.1)
      (encProd encNat encBits) encNat
      fun q => (encNat q.1).length + Nat.log2 (encBits q.2).length := by
  let S (q : ℕ × List Bool) := (encNat q.1).length + Nat.log2 (encBits q.2).length
  have hcov : CoversContext encNat encBits S := .refl S
  have ha := budget_registers hcov
  have hlen := budget_inputLength hcov
  have hbit := budget_inputBit (budget_natPred ha) hcov
  have hval := budget_finite (encC := encNat) Bool.toNat (budget_optionGetD false hbit)
  refine (budget_ite (budget_natIsZero ha) hlen hval).of_enc_eq fun q => ?_
  simp only [initMem, decide_eq_true_eq]
  split_ifs with h0
  · rfl
  · simp only [encBits_apply, List.getD_eq_getElem?_getD]

/-- `initMem` with a general context `(x, aux)` where `x = q.2.1`. -/
theorem initMem_ctx_inSpace {α : Type} {encA : α ↪ List Bool} :
    ComputableInSpaceWithOutput (fun q : ℕ × (List Bool × α) => initMem q.2.1 q.1)
      (encProd encNat (encProd encBits encA)) encNat
      fun q => (encNat q.1).length + Nat.log2 (encProd encBits encA q.2).length := by
  have hproj : ComputableInLogSpace (fun q : ℕ × (List Bool × α) => (q.1, q.2.1))
      (encProd encNat (encProd encBits encA)) (encProd encNat encBits) :=
    .pair (.fst encNat _) ((ComputableInLogSpace.fst encBits encA).comp' (.snd encNat _))
  refine (initMem_inSpace.comp_logSpace hproj).weaken ⟨5, fun q => ?_⟩
  have h1 := Turing.MultiTapeTM.log2_length_encProd_le encNat (encProd encBits encA) q
  have h2 : Nat.log2 (encBits q.2.1).length ≤ Nat.log2 (encProd encBits encA q.2).length :=
    Nat.log2_mono_le (length_le_encProd_left encBits encA q.2)
  have h3 : Nat.log2 (encNat q.1).length ≤ (encNat q.1).length := Nat.log2_le_self _
  dsimp only
  omega

private structure CodeLookupSt where
  hiV : ℕ
  V : ℕ
  tau : ℕ
  remM : ℕ
  remCode : ℕ
  res : Option ℕ

private instance : Inhabited CodeLookupSt := ⟨⟨0, 0, 0, 0, 0, none⟩⟩

private enc_structure encCodeLookupSt : CodeLookupSt where
  hiV : encNat,
  V : encNat,
  tau : encNat,
  remM : encNat,
  remCode : encNat,
  res : (encSilentOption encNat)

private def codeLookupStep (st : CodeLookupSt) : CodeLookupSt :=
  if st.remM = 0 then st
  else if st.res.isSome then st
  else
    let d := st.remCode % st.hiV
    if d / st.V = st.tau then
      { st with remM := st.remM - 1, remCode := st.remCode / st.hiV, res := some (d % st.V) }
    else
      { st with remM := st.remM - 1, remCode := st.remCode / st.hiV }

private def codeLookupDone (st : CodeLookupSt) : Bool :=
  if st.remM = 0 then true else st.res.isSome

private lemma codeLookupStep_iterate (hi V tau : ℕ) :
    ∀ M code, ∃ n ≤ M,
      codeLookupDone ((codeLookupStep^[n] ⟨hi * V, V, tau, M, code, none⟩)) = true ∧
      (∀ j < n, codeLookupDone (codeLookupStep^[j] ⟨hi * V, V, tau, M, code, none⟩) = false) ∧
      (codeLookupStep^[n] ⟨hi * V, V, tau, M, code, none⟩).res = codeLookup hi V M code tau ∧
      ∀ j ≤ n, (encCodeLookupSt (codeLookupStep^[j] ⟨hi * V, V, tau, M, code, none⟩)).length ≤
        8 * ((encNat (hi * V)).length + (encNat V).length + (encNat tau).length +
          (encNat M).length + (encNat code).length + 6) := by
  intro M
  induction M with
  | zero =>
    intro code
    refine ⟨0, le_rfl, by simp [codeLookupDone], fun j hj => by omega, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp only [Function.iterate_zero, id_eq]
    enc_len [encCodeLookupSt_apply, encCodeLookupStFields]
  | succ M ih =>
    intro code
    set st0 : CodeLookupSt := ⟨hi * V, V, tau, M + 1, code, none⟩
    have hnd : codeLookupDone st0 = false := by simp [codeLookupDone, st0]
    have hdiv := length_encNat_mono (Nat.div_le_self code (hi * V))
    have hM := length_encNat_mono (Nat.le_add_right M 1)
    by_cases hhit : (code % (hi * V)) / V = tau
    · have hst1 : codeLookupStep st0 =
          ⟨hi * V, V, tau, M, code / (hi * V), some (code % (hi * V) % V)⟩ := by
        simp [codeLookupStep, st0, hhit]
      refine ⟨1, by omega, by simp [hst1, codeLookupDone],
        fun j hj => (congrArg (fun k => codeLookupDone (codeLookupStep^[k] st0))
          (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hj))).trans hnd,
        by simp [hst1, codeLookup, hhit], fun j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hj0
      · have hmod :=
          length_encNat_mono (n := code) ((Nat.mod_le _ V).trans (Nat.mod_le code (hi * V)))
        simp only [Function.iterate_one, hst1]
        enc_len [encCodeLookupSt_apply, encCodeLookupStFields]
      · obtain rfl : j = 0 := by omega
        simp only [Function.iterate_zero, id_eq, st0]
        enc_len [encCodeLookupSt_apply, encCodeLookupStFields]
    · have hst1 : codeLookupStep st0 = ⟨hi * V, V, tau, M, code / (hi * V), none⟩ := by
        simp [codeLookupStep, st0, hhit]
      obtain ⟨n, hnM, hdn, hlt, hres, hlen⟩ := ih (code / (hi * V))
      refine ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply, hst1], ?_, ?_, fun j hj => ?_⟩
      · rintro (_ | j) hj'
        · exact hnd
        · rw [Function.iterate_succ_apply, hst1]
          exact hlt j (by omega)
      · rw [Function.iterate_succ_apply, hst1]
        simp [codeLookup, hhit, hres]
      rcases j with _ | j
      · simp only [Function.iterate_zero, id_eq, st0]
        enc_len [encCodeLookupSt_apply, encCodeLookupStFields]
      · rw [Function.iterate_succ_apply, hst1]
        exact (hlen j (by omega)).trans (by omega)

private lemma codeLookup_space_le (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    let encIn := encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
    let B := 8 * ((encNat (q.1.1 * q.1.2)).length + (encNat q.1.2).length +
      (encNat q.2.2.2).length + (encNat q.2.1).length + (encNat q.2.2.1).length + 6)
    (encIn q).length + (B + B) + B ≤ 64 * (encIn q).length + 256 := by
  have hmul := length_encNat_mul_le q.1.1 q.1.2
  dsimp only
  enc_len

/-- `codeLookup hi V M code tau` is computable in linear space. -/
theorem codeLookup_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeLookup q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      (encSilentOption encNat)
      fun q =>
        (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
  let init (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : CodeLookupSt :=
    ⟨q.1.1 * q.1.2, q.1.2, q.2.2.2, q.2.1, q.2.2.1, none⟩
  have hinit : ComputableInSpaceWithOutput init encIn encCodeLookupSt fun q => (encIn q).length :=
    by
    space [init]
  have hstep : ComputableInSpaceWithOutput codeLookupStep encCodeLookupSt encCodeLookupSt
      fun st => (encCodeLookupSt st).length := by
    space [codeLookupStep]
  have hdone : ComputableInSpaceWithOutput codeLookupDone encCodeLookupSt encBool
      fun st => (encCodeLookupSt st).length := by
    space [codeLookupDone]
  have hspec := fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    codeLookupStep_iterate q.1.1 q.1.2 q.2.2.2 q.2.1 q.2.2.1
  choose n _ hdn hlt hres hlen using hspec
  let B (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) := 8 * ((encNat (q.1.1 * q.1.2)).length +
    (encNat q.1.2).length + (encNat q.2.2.2).length + (encNat q.2.1).length +
    (encNat q.2.2.1).length + 6)
  have hit := iterateUntil hinit hstep hdone hdn hlt (Q := fun q => B q + B q) (B := B)
    (fun q j hj => Nat.add_le_add (hlen q j hj) (hlen q j hj)) hlen
  have hres' : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeLookup q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      encIn (encSilentOption encNat) (fun q => (encIn q).length + (B q + B q) + B q) :=
    (encCodeLookupSt_res_budget hit).of_enc_eq fun q =>
      congrArg (encSilentOption encNat) (hres q).symm
  exact hres'.weaken (.of_le_linear 64 256 codeLookup_space_le)

private structure CodeStrictSt where
  hi : ℕ
  hiV : ℕ
  V : ℕ
  remM : ℕ
  remCode : ℕ
  lo : ℕ
  ok : Bool
  done : Bool

private instance : Inhabited CodeStrictSt := ⟨⟨0, 0, 0, 0, 0, 0, false, false⟩⟩

private enc_structure encCodeStrictSt : CodeStrictSt where
  hi : encNat,
  hiV : encNat,
  V : encNat,
  remM : encNat,
  remCode : encNat,
  lo : encNat,
  ok : encBool,
  done : encBool

private def codeStrictStep (st : CodeStrictSt) : CodeStrictSt :=
  if st.done then st
  else if !st.ok then { st with done := true }
  else if st.remM = 0 then { st with done := true }
  else
    let k := (st.remCode % st.hiV) / st.V
    if st.lo ≤ k ∧ k < st.hi then
      { st with remM := st.remM - 1, remCode := st.remCode / st.hiV, lo := k + 1 }
    else
      { st with ok := false, done := true }

private lemma codeStrictStep_iterate (hi V : ℕ) :
    ∀ M code lo, ∃ n ≤ M + 1,
      (codeStrictStep^[n] ⟨hi, hi * V, V, M, code, lo, true, false⟩).done = true ∧
      (∀ j < n, (codeStrictStep^[j] ⟨hi, hi * V, V, M, code, lo, true, false⟩).done = false) ∧
      (codeStrictStep^[n] ⟨hi, hi * V, V, M, code, lo, true, false⟩).ok =
        codeStrictInc hi V M code lo ∧
      ∀ j ≤ n,
        (encCodeStrictSt (codeStrictStep^[j] ⟨hi, hi * V, V, M, code, lo, true, false⟩)).length ≤
        16 * ((encNat hi).length + (encNat (hi * V)).length + (encNat V).length +
          (encNat M).length + (encNat code).length + max (encNat lo).length (encNat hi).length +
          10) := by
  intro M
  induction M with
  | zero =>
    intro code lo
    refine ⟨1, by omega, by simp [codeStrictStep], ?_,
      by simp [codeStrictStep, codeStrictInc], fun j hj => ?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      rfl
    rcases eq_or_lt_of_le hj with rfl | hj0
    · simp only [Function.iterate_one, codeStrictStep, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true]
      enc_len [encCodeStrictSt_apply, encCodeStrictStFields]
    · obtain rfl : j = 0 := by omega
      simp only [Function.iterate_zero, id_eq]
      enc_len [encCodeStrictSt_apply, encCodeStrictStFields]
  | succ M ih =>
    intro code lo
    set st0 : CodeStrictSt := ⟨hi, hi * V, V, M + 1, code, lo, true, false⟩
    set k := (code % (hi * V)) / V
    have hdiv := length_encNat_mono (Nat.div_le_self code (hi * V))
    have hM := length_encNat_mono (Nat.le_add_right M 1)
    by_cases hcond : lo ≤ k ∧ k < hi
    · have hst1 : codeStrictStep st0 = ⟨hi, hi * V, V, M, code / (hi * V), k + 1, true, false⟩ := by
        simp [codeStrictStep, st0, k, hcond]
      obtain ⟨n, hnM, hdn, hlt, hok, hlen⟩ := ih (code / (hi * V)) (k + 1)
      have hk1 := length_encNat_mono (by omega : k + 1 ≤ hi)
      refine ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply, hst1], ?_, ?_, fun j hj => ?_⟩
      · rintro (_ | j) hj'
        · rfl
        · rw [Function.iterate_succ_apply, hst1]
          exact hlt j (by omega)
      · rw [Function.iterate_succ_apply, hst1, hok]
        simp [codeStrictInc, k, hcond.1, hcond.2]
      · rcases j with _ | j
        · simp only [Function.iterate_zero, id_eq, st0]
          enc_len [encCodeStrictSt_apply, encCodeStrictStFields]
        · rw [Function.iterate_succ_apply, hst1]
          exact (hlen j (by omega)).trans (by omega)
    · have hst1 : codeStrictStep st0 = { st0 with ok := false, done := true } := by
        simp [codeStrictStep, st0, k, hcond]
      refine ⟨1, by omega, by simp [hst1], ?_,
        by simp [hst1, codeStrictInc, k, hcond], fun j hj => ?_⟩
      · intro j hj
        obtain rfl : j = 0 := by omega
        rfl
      rcases eq_or_lt_of_le hj with rfl | hj0
      · simp only [Function.iterate_one, hst1, st0]
        enc_len [encCodeStrictSt_apply, encCodeStrictStFields]
      · obtain rfl : j = 0 := by omega
        simp only [Function.iterate_zero, id_eq, st0]
        enc_len [encCodeStrictSt_apply, encCodeStrictStFields]

private lemma codeStrictInc_space_le (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    let encIn := encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
    let B := 16 * ((encNat q.1.1).length + (encNat (q.1.1 * q.1.2)).length +
      (encNat q.1.2).length + (encNat q.2.1).length + (encNat q.2.2.1).length +
      max (encNat q.2.2.2).length (encNat q.1.1).length + 10)
    (encIn q).length + (B + B) + B ≤ 128 * (encIn q).length + 600 := by
  have hmul := length_encNat_mul_le q.1.1 q.1.2
  dsimp only
  enc_len

/-- `codeStrictInc hi V M code lo` is computable in linear space. -/
theorem codeStrictInc_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeStrictInc q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      encBool
      fun q =>
        (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat))
  let init (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : CodeStrictSt :=
    ⟨q.1.1, q.1.1 * q.1.2, q.1.2, q.2.1, q.2.2.1, q.2.2.2, true, false⟩
  have hinit : ComputableInSpaceWithOutput init encIn encCodeStrictSt fun q => (encIn q).length :=
    by
    space [init]
  have hstep : ComputableInSpaceWithOutput codeStrictStep encCodeStrictSt encCodeStrictSt
      fun st => (encCodeStrictSt st).length := by
    space [codeStrictStep]
  have hdone : ComputableInSpaceWithOutput CodeStrictSt.done encCodeStrictSt encBool
      fun st => (encCodeStrictSt st).length := by
    space
  choose n _ hdn hlt hok hlen using fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    codeStrictStep_iterate q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2
  let B (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) := 16 * ((encNat q.1.1).length +
    (encNat (q.1.1 * q.1.2)).length + (encNat q.1.2).length + (encNat q.2.1).length +
    (encNat q.2.2.1).length + max (encNat q.2.2.2).length (encNat q.1.1).length + 10)
  have hit := iterateUntil hinit hstep hdone hdn hlt (Q := fun q => B q + B q) (B := B)
    (fun q j hj => Nat.add_le_add (hlen q j hj) (hlen q j hj)) hlen
  have hok' : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeStrictInc q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      encIn encBool (fun q => (encIn q).length + (B q + B q) + B q) :=
    (encCodeStrictSt_ok_budget hit).of_enc_eq fun q => congrArg encBool (hok q).symm
  exact hok'.weaken (.of_le_linear 128 600 codeStrictInc_space_le)

/-- `logWidth k x.length` is computable from `x` in `Nat.log2 (encBits x).length` space. -/
theorem logWidth_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun x : List Bool => logWidth k x.length) encBits encNat
      fun x => Nat.log2 (encBits x).length := by
  have hlog : ComputableInSpaceWithOutput (fun x : List Bool => Nat.log2 x.length) encBits encNat
      fun x => Nat.log2 (encBits x).length := log2BitsLength
  have hmul := budget_natMul (budget_const k) (budget_natSucc hlog)
  exact hmul.of_enc_eq fun x => by simp [logWidth, Nat.log2_eq_log_two]

/-- `2 ^ logWidth k x.length` is computable from `x` in
`logWidth k x.length + Nat.log2 (encBits x).length` space. -/
theorem twoPowLogWidth_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun x : List Bool => 2 ^ logWidth k x.length) encBits encNat
      fun x => logWidth k x.length + Nat.log2 (encBits x).length :=
  budget_twoPow ((logWidth_inSpace k).mono_le fun _ => Nat.le_add_left _ _)
    (.of_le fun _ => Nat.le_add_right _ _)

/-- `hpvBudgetMax T` is computable from `T` in linear space `(encNat T).length`. -/
theorem hpvBudgetMax_inSpace :
    ComputableInSpaceWithOutput hpvBudgetMax encNat encNat fun T => (encNat T).length := by
  have hsz : ComputableInSpaceWithOutput Nat.size encNat encNat fun T => (encNat T).length :=
    natSize
  have hid := budget_id (enc := encNat) (.refl _)
  have hdiv := budget_natDiv hid hsz
  have hres := budget_natAdd (budget_natMul (budget_const 192) hdiv) (budget_const 3074)
  exact hres.of_enc_eq fun T => by
    simp only [hpvBudgetMax, Nat.log2_eq_size_sub_one]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have : 1 ≤ T.size := Nat.size_pos.mpr hT
      rw [Nat.sub_add_cancel this]

end Cslib.WordRAM.HPV
