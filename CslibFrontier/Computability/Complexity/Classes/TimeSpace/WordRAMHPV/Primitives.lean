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
  | faulted | halted _ => rfl
  | running pc regs =>
    simp [CPUState.toTM, TMCPU.toCPU, List.getD_eq_getElem?_getD]

/-- Converting a `TMCPU` to `CPUState r` preserves the `faulted` flag. -/
@[simp]
theorem TMCPU.isFaulted_toCPU {r : ℕ} (s : TMCPU) : (s.toCPU r).isFaulted = s.faulted := by
  rcases s with ⟨_ | _, _ | _, _, _⟩ <;> rfl

/-- `CPUState.toTM` always produces a `TMCPU` with valid register length. -/
@[simp]
theorem CPUState.toTM_validRegs {r : ℕ} (σ : CPUState r) : σ.toTM.ValidRegs r := by
  cases σ <;> simp [CPUState.toTM, TMCPU.ValidRegs]

/-- `TMCPU.defaultCPU` satisfies `WordsLt w pcBound`. -/
@[simp]
theorem TMCPU.defaultCPU_wordsLt {w pcBound : ℕ} : TMCPU.defaultCPU.WordsLt w pcBound :=
  ⟨Nat.zero_le _, fun _ h => nomatch h⟩

/-- `(initCPU r).toTM` satisfies `WordsLt w pcBound`. -/
@[simp]
theorem CPUState.initCPU_wordsLt {r w pcBound : ℕ} :
    (initCPU r).toTM.WordsLt w pcBound :=
  ⟨by simp [initCPU, CPUState.toTM], by simp [initCPU, CPUState.toTM]⟩

/-- `WriteInfo.none` satisfies `WordsLt w`. -/
@[simp]
theorem WriteInfo.none_wordsLt (w : ℕ) : WriteInfo.none.WordsLt w :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩

/-- Length bound on `encTMCPU s` under `WordsLt w pcBound` and `s.regs.length ≤ r`. -/
theorem length_encTMCPU_le {r w pcBound : ℕ} {s : TMCPU} (hw : s.WordsLt w pcBound)
    (hlen : s.regs.length ≤ r) :
    (encTMCPU s).length ≤
      8 * ((r + 1) * (w + 1) + (encNat pcBound).length + 4) := by
  have hpc : (encNat s.pc).length ≤ w + (encNat pcBound).length + 1 := by
    have h1 := hw.1
    cases hh : s.halted
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1
      exact (length_encNat_mono h1).trans (by omega)
    · simp only [hh, ↓reduceIte] at h1
      exact (length_encNat_le_of_lt_two_pow h1).trans (by omega)
  have hregs : (encList encNat s.regs).length ≤ r * (2 * w + 1) :=
    (Turing.MultiTapeTM.length_encList_le encNat s.regs fun a ha =>
      length_encNat_le_of_lt_two_pow (hw.2 a ha)).trans (Nat.mul_le_mul_right _ hlen)
  have hlen_b : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
  simp only [encTMCPU_apply, encTMCPUFields, length_encProd, hlen_b]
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

private lemma regs_getD_lt {w : ℕ} {regs : List ℕ} (hw : ∀ v ∈ regs, v < 2 ^ w) (i : ℕ) :
    regs.getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : regs[i]? with
  | none => exact Nat.two_pow_pos w
  | some v => exact hw v (List.mem_of_getElem? hg)

private lemma getD_map_some_eq {α : Type*} (l : List α) (i : ℕ) :
    (l.map some).getD i none = l[i]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem stepQueryTM_eq {B : Basis} {r : ℕ} (p : Program B r) {s : TMCPU} :
    stepQueryTM p s = stepQuery p (s.toCPU r) := by
  cases hf : s.faulted <;> cases hh : s.halted <;>
    simp only [stepQueryTM, stepQuery, TMCPU.toCPU, hf, hh, Bool.false_or, Bool.true_or,
      Bool.or_true, Bool.false_eq_true, ↓reduceIte, getD_map_some_eq, stepQueryInstr]
  cases p[s.pc]? with
  | none => rfl
  | some ins => cases ins with
    | op o => cases o <;> rfl
    | jump _ | branch _ _ | halt _ | rand _ _ => rfl

theorem stepQueryTM_wordsLt {B : Basis} {r w pcBound a : ℕ} (p : Program B r) {s : TMCPU}
    (hw : s.WordsLt w pcBound) (hq : stepQueryTM p s = some a) : a < 2 ^ w := by
  unfold stepQueryTM at hq
  cases hfh : s.faulted || s.halted
  · simp only [hfh, Bool.false_eq_true, ↓reduceIte, getD_map_some_eq] at hq
    cases hpc : p[s.pc]? with
    | none => simp [hpc, stepQueryInstr] at hq
    | some ins => cases ins with
      | op o => cases o with
        | load _ reg =>
          simp only [hpc, stepQueryInstr, Option.some.injEq] at hq
          exact hq ▸ regs_getD_lt hw.2 reg.val
        | _ => simp [hpc, stepQueryInstr] at hq
      | _ => simp [hpc, stepQueryInstr] at hq
  · simp [hfh] at hq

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
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hp
  have hle : instrJumpTarget ins ≤ (p.map instrJumpTarget).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨ins, List.mem_of_getElem? hp, rfl⟩)
  exact ⟨by dsimp only [programPCBound]; omega, hle.trans (Nat.le_add_left _ _)⟩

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

private lemma stepAdvance_set_ok {r : ℕ} {s : TMCPU} (hlen : s.regs.length = r) (d : Fin r)
    (v : ℕ) :
    (TMCPU.mk false false (s.pc + 1) (s.regs.set d.val v)).toCPU r =
      .running (s.pc + 1) (Function.update (fun i => s.regs.getD i.val 0) d v) ∧
    WriteInfo.none = WriteInfo.none ∧
    (TMCPU.mk false false (s.pc + 1) (s.regs.set d.val v)).ValidRegs r :=
  ⟨congrArg (CPUState.running _) (regs_set_toCPU s.regs hlen d v), rfl, fun _ _ => by simp [hlen]⟩

private lemma stepAdvance_match_op {B : Basis} {r : ℕ} (p : Program B r) (o : Op B r)
    {w twoPowW lv : ℕ} {s : TMCPU} (hp : p[s.pc]? = some (.op o))
    (htp : twoPowW = 2 ^ w) (hlen : s.regs.length = r) :
    let res := stepInstrTM (some (.op o)) ((w, twoPowW), s, lv)
    let adv := stepAdvance p w (.running s.pc (fun i => s.regs.getD i.val 0)) lv
    res.1.toCPU r = adv.1 ∧ res.2 = adv.2 ∧ res.1.ValidRegs r := by
  cases o with
  | const d v =>
    dsimp only [stepInstrTM, stepAdvance]
    by_cases hv : v < twoPowW
    · have hfv : Fits w v := by simpa [Fits, htp] using hv
      simpa only [hv, ↓reduceIte, step, hp, Op.eval_const, Data.put_of_fits hfv, Data.set] using
        stepAdvance_set_ok hlen d v
    · have hnfv : ¬ Fits w v := by simpa [Fits, htp] using hv
      simp [hv, step, hp, Op.eval_const, Data.put, hnfv, TMCPU.toCPU, TMCPU.ValidRegs]
  | copy d src =>
    simpa only [stepInstrTM, stepAdvance, hp, step, Op.eval_copy, Data.set] using
      stepAdvance_set_ok hlen d (s.regs.getD src.val 0)
  | load d a =>
    simpa only [stepInstrTM, stepAdvance, hp, step, Op.eval_load, Data.set] using
      stepAdvance_set_ok hlen d lv
  | store a src =>
    simp only [stepInstrTM, stepAdvance, hp, step, Op.eval_store, TMCPU.toCPU,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, trivial, fun _ _ => hlen⟩
  | alu f d args =>
    have hfun : (fun k : Fin (B.Arity f) => (readArgs f args s.regs).getD k.val 0) =
        fun k => s.regs.getD (args k).val 0 := funext (readArgs_getD f args s.regs)
    dsimp only [stepInstrTM, stepAdvance]
    simp only [interpChecked, hfun, step, hp, Op.eval_alu, Function.comp_def]
    cases B.interp w f (fun k => s.regs.getD (args k).val 0) with
    | none => simp [TMCPU.toCPU, TMCPU.ValidRegs, WriteInfo.none]
    | some val =>
      by_cases hv : val < 2 ^ w
      · have hfv : Fits w val := by simpa [Fits] using hv
        simpa only [Option.bind_some, hv, ↓reduceIte, Option.elim_some,
          Data.put_of_fits hfv, Data.set] using stepAdvance_set_ok hlen d val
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
      | none => simp [stepInstrTM, stepAdvance, step, hp, TMCPU.ValidRegs, WriteInfo.none]
      | some ins => cases ins with
        | rand _ _ | halt _ =>
          simp [stepInstrTM, stepAdvance, step, hp, TMCPU.ValidRegs, WriteInfo.none]
        | jump t =>
          simp only [stepInstrTM, stepAdvance, step, hp, Bool.false_eq_true, ↓reduceIte,
            WriteInfo.none]
          exact ⟨trivial, trivial, fun _ _ => hlen⟩
        | branch c t =>
          simp only [stepInstrTM, stepAdvance, step, hp]
          cases c <;> simp [Cond.Holds, TMCPU.ValidRegs, hlen]
        | op o => exact stepAdvance_match_op p o hp htp hlen
    · simp [TMCPU.toCPU, TMCPU.ValidRegs, hf, hh, stepAdvance]
  · simp [TMCPU.toCPU, TMCPU.ValidRegs, hf, stepAdvance]

private lemma regs_set_lt {w : ℕ} {regs : List ℕ} (hw : ∀ v ∈ regs, v < 2 ^ w) {i v : ℕ}
    (hv : v < 2 ^ w) : ∀ u ∈ regs.set i v, u < 2 ^ w := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [List.getElem_set]
  split_ifs
  · exact hv
  · exact hw _ (List.getElem_mem (by simpa using hk))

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
    split_ifs at hi with hlt
    exact Option.some.inj hi ▸ hlt

private lemma faulted_wordsLt {w pcBound n : ℕ} :
    (TMCPU.mk false true 0 []).WordsLt w pcBound ∧ WriteInfo.none.WordsLt w ∧
      ([] : List ℕ).length ≤ n :=
  ⟨⟨Nat.zero_le _, fun _ h => nomatch h⟩, WriteInfo.none_wordsLt w, Nat.zero_le _⟩

private lemma stepSet_wordsLt {r w pcBound : ℕ} {s : TMCPU} {d : Fin r} {v : ℕ}
    (hpc : s.pc + 1 ≤ pcBound) (hw : ∀ u ∈ s.regs, u < 2 ^ w) (hv : v < 2 ^ w) :
    (TMCPU.mk false false (s.pc + 1) (s.regs.set d.val v)).WordsLt w pcBound ∧
      WriteInfo.none.WordsLt w ∧ (s.regs.set d.val v).length ≤ s.regs.length :=
  ⟨⟨hpc, regs_set_lt hw hv⟩, WriteInfo.none_wordsLt w, by simp⟩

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
  | none => exact faulted_wordsLt
  | some ins =>
    have hb := pcBound_of_getElem? hp
    cases ins with
    | rand _ _ => exact faulted_wordsLt
    | halt i =>
      exact ⟨⟨regs_getD_lt hsw.2 _, fun _ h => nomatch h⟩, WriteInfo.none_wordsLt w, Nat.zero_le _⟩
    | jump t => exact ⟨⟨hb.2, hsw.2⟩, WriteInfo.none_wordsLt w, le_rfl⟩
    | branch c t =>
      refine ⟨⟨?_, hsw.2⟩, WriteInfo.none_wordsLt w, le_rfl⟩
      simp only [stepInstrTM, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact hb.2; exact hb.1]
    | op o => cases o with
      | const d v =>
        dsimp only [stepInstrTM]
        split_ifs with hv
        · exact stepSet_wordsLt hb.1 hsw.2 (htp ▸ hv)
        · exact faulted_wordsLt
      | copy d src => exact stepSet_wordsLt hb.1 hsw.2 (regs_getD_lt hsw.2 _)
      | load d _ => exact stepSet_wordsLt hb.1 hsw.2 hlv
      | store a src =>
        exact ⟨⟨hb.1, hsw.2⟩, ⟨regs_getD_lt hsw.2 _, regs_getD_lt hsw.2 _⟩, le_rfl⟩
      | alu f d args =>
        dsimp only [stepInstrTM]
        cases hi : interpChecked B w f (readArgs f args s.regs) with
        | none => exact faulted_wordsLt
        | some val => exact stepSet_wordsLt hb.1 hsw.2 (interpChecked_lt_two_pow hi)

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
  have hle : (encList encNat (readArgs f args regs)).length ≤
      (readArgs f args regs).length * (2 * (encList encNat regs).length + 1) := by
    refine Turing.MultiTapeTM.length_encList_le encNat _ fun a ha => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    rw [List.getD_eq_getElem?_getD]
    cases hg : regs[(args k).val]? with
    | none => simp
    | some v => exact length_le_encList_of_mem encNat (List.mem_of_getElem? hg)
  have hlen : (readArgs f args regs).length = B.Arity f := by
    simp [readArgs]
  rw [hlen] at hle
  nlinarith

private lemma stepInstrTM_of_cpu {B : Basis} {r : ℕ} {ins : Option (Instr B r)}
    (f : (ℕ × ℕ) × TMCPU × ℕ → TMCPU)
    (hf : ComputableInSpaceWithOutput f
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) encTMCPU
      fun q => (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length)
    (heq : ∀ w tp s lv,
      (f ((w, tp), s, lv), WriteInfo.none) = stepInstrTM ins ((w, tp), s, lv) := by
      intros
      rfl) :
    ComputableInSpaceWithOutput (stepInstrTM ins)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length :=
  ((budget_prod hf (budget_const WriteInfo.none)).mono_le fun _ => Nat.le_add_left _ _).of_enc_eq
    fun ⟨⟨w, tp⟩, s, lv⟩ => congrArg _ (heq w tp s lv).symm

private lemma stepInstrTM_alu_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) :
    ComputableInSpaceWithOutput (stepInstrTM (some (.op (.alu f d args))))
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  let S (q : (ℕ × ℕ) × TMCPU × ℕ) := q.1.1 + (encIn q).length
  have hid := budget_id
    (.of_le fun q : (ℕ × ℕ) × TMCPU × ℕ => Nat.le_add_left (encIn q).length q.1.1)
  have hs := fst' (snd' hid)
  have hargs :
      ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ => readArgs f args q.2.1.regs)
      encIn (encList encNat) S :=
    (budget_comp_linear
      (readArgsList_inSpace ((List.finRange (B.Arity f)).map fun k => (args k).val))
      (encTMCPU_regs_budget hs)).of_enc_eq fun q => by
        simp [readArgs, List.map_map, Function.comp_def]
  have hinterp : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × TMCPU × ℕ => interpChecked B q.1.1 f (readArgs f args q.2.1.regs))
      encIn (encSilentOption encNat) S := by
    refine budget_comp (hB f) (budget_prod (fst' (fst' hid)) hargs)
      (.of_le_linear (2 * B.Arity f + 2) (2 * B.Arity f + 1) fun q => ?_)
    have ha := readArgs_length_le f args q.2.1.regs
    have hregs := encTMCPU_regs_length_le q.2.1
    have hs_len : (encTMCPU q.2.1).length ≤ (encIn q).length := by enc_len [encIn]
    dsimp only [S]
    nlinarith
  have hsome : ComputableInSpaceWithOutput
      (fun p : TMCPU × ℕ => (⟨false, false, p.1.pc + 1, p.1.regs.set d.val p.2⟩, WriteInfo.none))
      (encProd encTMCPU encNat) (encProd encTMCPU encWriteInfo)
      fun p => (encProd encTMCPU encNat p).length := by
    space [WriteInfo.none]
  exact (budget_comp_linear ((optionElimSnd (budget_const (⟨false, true, 0, []⟩, WriteInfo.none))
      hsome).of_enc_eq fun _ => rfl) (budget_prod hs hinterp)).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => by
    simp [stepInstrTM]

private lemma stepInstrTM_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (ins : Option (Instr B r)) :
    ComputableInSpaceWithOutput (stepInstrTM ins)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  cases ins with
  | none => exact (budget_const _).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
  | some ins => cases ins with
    | rand _ _ => exact (budget_const _).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
    | halt i =>
      exact stepInstrTM_of_cpu (fun q => ⟨true, false, q.2.1.regs.getD i.val 0, []⟩) (by space)
    | jump t => exact stepInstrTM_of_cpu (fun q => ⟨false, false, t, q.2.1.regs⟩) (by space)
    | branch c t => cases c with
      | eq i j =>
        exact stepInstrTM_of_cpu (fun q => ⟨false, false,
          if decide (q.2.1.regs.getD i.val 0 = q.2.1.regs.getD j.val 0) then t else q.2.1.pc + 1,
          q.2.1.regs⟩) (by space)
      | lt i j =>
        exact stepInstrTM_of_cpu (fun q => ⟨false, false,
          if decide (q.2.1.regs.getD i.val 0 < q.2.1.regs.getD j.val 0) then t else q.2.1.pc + 1,
          q.2.1.regs⟩) (by space)
    | op o => cases o with
      | const d v =>
        exact stepInstrTM_of_cpu (fun q =>
          if v < q.1.2 then ⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val v⟩
          else ⟨false, true, 0, []⟩) (by space)
          fun _ _ _ _ => by
            dsimp only [stepInstrTM]
            split_ifs <;> rfl
      | copy d src =>
        exact stepInstrTM_of_cpu (fun q =>
          ⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val (q.2.1.regs.getD src.val 0)⟩) (by space)
      | load d _ =>
        exact stepInstrTM_of_cpu (fun q =>
          ⟨false, false, q.2.1.pc + 1, q.2.1.regs.set d.val q.2.2⟩) (by space)
      | store a src =>
        have hst : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ =>
            (⟨false, false, q.2.1.pc + 1, q.2.1.regs⟩,
              ⟨true, q.2.1.regs.getD a.val 0, q.2.1.regs.getD src.val 0⟩))
            (encProd (encProd encNat encNat) (encProd encTMCPU encNat))
            (encProd encTMCPU encWriteInfo)
            fun q => (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
          space
        exact (hst.mono_le fun _ => Nat.le_add_left _ _).of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl
      | alu f d args => exact stepInstrTM_alu_inSpace hB f d args

/-- `stepAdvanceTM p` is computable within `w + |encInput|` workspace for any `LinearSpaceBasis`. -/
theorem stepAdvanceTM_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ} (p : Program B r) :
    ComputableInSpaceWithOutput (stepAdvanceTM p)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => q.1.1 + (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  have hs := fst' (snd' (budget_id (.of_le fun q : (ℕ × ℕ) × TMCPU × ℕ =>
    Nat.le_add_left (encIn q).length q.1.1)))
  have hdisp := budget_dispatch (p.map some) none stepInstrTM (fun _ _ => stepInstrTM_inSpace hB _)
    (encTMCPU_pc_budget hs)
  have hfh :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × TMCPU × ℕ => q.2.1.faulted || q.2.1.halted)
      encIn encBool fun q => q.1.1 + (encIn q).length := by space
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

private structure IterRuns {σ : Type*} (step : σ → σ) (done : σ → Bool)
    (encS : σ ↪ List Bool) (B : ℕ) (s₀ s₁ : σ) (n : ℕ) : Prop where
  eq : step^[n] s₀ = s₁
  done_end : done s₁ = true
  not_done : ∀ j < n, done (step^[j] s₀) = false
  len_le : ∀ j ≤ n, (encS (step^[j] s₀)).length ≤ B

private lemma IterRuns.zero {σ : Type*} {step : σ → σ} {done : σ → Bool} {encS : σ ↪ List Bool}
    {B : ℕ} {s₀ : σ} (hd : done s₀ = true) (hb : (encS s₀).length ≤ B) :
    IterRuns step done encS B s₀ s₀ 0 where
  eq := rfl
  done_end := hd
  not_done := fun _ h => nomatch h
  len_le := fun _ hj => Nat.eq_zero_of_le_zero hj ▸ hb

private lemma IterRuns.one {σ : Type*} {step : σ → σ} {done : σ → Bool} {encS : σ ↪ List Bool}
    {B : ℕ} {s₀ : σ} (hnd : done s₀ = false) (hd : done (step s₀) = true)
    (hb0 : (encS s₀).length ≤ B) (hb1 : (encS (step s₀)).length ≤ B) :
    IterRuns step done encS B s₀ (step s₀) 1 where
  eq := rfl
  done_end := hd
  not_done := fun _ hj => Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hj) ▸ hnd
  len_le := fun _ hj => (eq_or_lt_of_le hj).elim (· ▸ hb1) fun h0 =>
    Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h0) ▸ hb0

private lemma IterRuns.cons {σ : Type*} {step : σ → σ} {done : σ → Bool} {encS : σ ↪ List Bool}
    {B B' n : ℕ} {s₀ s₁ : σ} (hnd : done s₀ = false) (hb0 : (encS s₀).length ≤ B')
    (hB : B ≤ B') (h : IterRuns step done encS B (step s₀) s₁ n) :
    IterRuns step done encS B' s₀ s₁ (n + 1) where
  eq := (Function.iterate_succ_apply step n s₀).trans h.eq
  done_end := h.done_end
  not_done := fun j hj => match j with
    | 0 => hnd
    | j + 1 => (Function.iterate_succ_apply step j s₀).symm ▸ h.not_done j (by omega)
  len_le := fun j hj => match j with
    | 0 => hb0
    | j + 1 => (Function.iterate_succ_apply step j s₀).symm ▸ (h.len_le j (by omega)).trans hB

private lemma iterateUntil_of_iterRuns {α σ β : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {init : α → σ} {step : σ → σ} {done : σ → Bool} {proj : σ → β} {f : α → β} {B : α → ℕ}
    {c d : ℕ}
    (hinit : ComputableInSpaceWithOutput init encA encS fun q => (encA q).length)
    (hstep : ComputableInSpaceWithOutput step encS encS fun st => (encS st).length)
    (hdone : ComputableInSpaceWithOutput done encS encBool fun st => (encS st).length)
    (hproj : ComputableInSpaceWithOutput proj encS encB fun st => (encS st).length)
    (hspec : ∀ q, ∃ n s₁, IterRuns step done encS (B q) (init q) s₁ n ∧ proj s₁ = f q)
    (hlin : ∀ q, (encA q).length + (B q + B q) + B q ≤ c * (encA q).length + d) :
    ComputableInSpaceWithOutput f encA encB fun q => (encA q).length := by
  choose n s₁ hrun hres using hspec
  have hit := iterateUntil hinit hstep hdone (fun q => (hrun q).eq ▸ (hrun q).done_end)
    (fun q => (hrun q).not_done) (Q := fun q => B q + B q) (B := B)
    (fun q j hj => Nat.add_le_add ((hrun q).len_le j hj) ((hrun q).len_le j hj))
    (fun q => (hrun q).len_le)
  exact ((budget_comp_linear hproj hit).of_enc_eq fun q => by
    rw [(hrun q).eq, hres q]).weaken (.of_le_linear c d hlin)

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
    ∀ M code, ∃ n s₁,
      IterRuns codeLookupStep codeLookupDone encCodeLookupSt
        (8 * ((encNat (hi * V)).length + (encNat V).length + (encNat tau).length +
          (encNat M).length + (encNat code).length + 6))
        ⟨hi * V, V, tau, M, code, none⟩ s₁ n ∧
      s₁.res = codeLookup hi V M code tau := by
  intro M
  induction M with
  | zero =>
    intro code
    exact ⟨0, _, .zero (by simp [codeLookupDone])
      (by enc_len [encCodeLookupSt_apply, encCodeLookupStFields]), rfl⟩
  | succ M ih =>
    intro code
    set st0 : CodeLookupSt := ⟨hi * V, V, tau, M + 1, code, none⟩
    set B0 := 8 * ((encNat (hi * V)).length + (encNat V).length + (encNat tau).length +
      (encNat (M + 1)).length + (encNat code).length + 6)
    have hnd : codeLookupDone st0 = false := by simp [codeLookupDone, st0]
    have hdiv := length_encNat_mono (Nat.div_le_self code (hi * V))
    have hM := length_encNat_mono (Nat.le_add_right M 1)
    have hb0 : (encCodeLookupSt st0).length ≤ B0 := by
      enc_len [st0, B0, encCodeLookupSt_apply, encCodeLookupStFields]
    by_cases hhit : (code % (hi * V)) / V = tau
    · have hst1 : codeLookupStep st0 =
          ⟨hi * V, V, tau, M, code / (hi * V), some (code % (hi * V) % V)⟩ := by
        simp [codeLookupStep, st0, hhit]
      have hmod :=
        length_encNat_mono (n := code) ((Nat.mod_le _ V).trans (Nat.mod_le code (hi * V)))
      refine ⟨1, _, .one hnd (by simp [hst1, codeLookupDone]) hb0 ?_,
        by simp [hst1, codeLookup, hhit]⟩
      rw [hst1]
      enc_len [encCodeLookupSt_apply, encCodeLookupStFields]
    · have hst1 : codeLookupStep st0 = ⟨hi * V, V, tau, M, code / (hi * V), none⟩ := by
        simp [codeLookupStep, st0, hhit]
      obtain ⟨n, s₁, hrun, hres⟩ := ih (code / (hi * V))
      exact ⟨n + 1, s₁, .cons hnd hb0 (by omega) (hst1 ▸ hrun), by simp [codeLookup, hhit, hres]⟩

/-- `codeLookup hi V M code tau` is computable in linear space. -/
theorem codeLookup_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeLookup q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      (encSilentOption encNat)
      fun q =>
        (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)) q).length := by
  let init (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : CodeLookupSt :=
    ⟨q.1.1 * q.1.2, q.1.2, q.2.2.2, q.2.1, q.2.2.1, none⟩
  exact iterateUntil_of_iterRuns (init := init) (step := codeLookupStep) (done := codeLookupDone)
    (proj := CodeLookupSt.res) (c := 64) (d := 256)
    (by space [init]) (by space [codeLookupStep]) (by space [codeLookupDone]) (by space)
    (fun q => codeLookupStep_iterate q.1.1 q.1.2 q.2.2.2 q.2.1 q.2.2.1)
    fun q => by
      have hmul := length_encNat_mul_le q.1.1 q.1.2
      enc_len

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
    ∀ M code lo, ∃ n s₁,
      IterRuns codeStrictStep CodeStrictSt.done encCodeStrictSt
        (16 * ((encNat hi).length + (encNat (hi * V)).length + (encNat V).length +
          (encNat M).length + (encNat code).length + max (encNat lo).length (encNat hi).length +
          10))
        ⟨hi, hi * V, V, M, code, lo, true, false⟩ s₁ n ∧
      s₁.ok = codeStrictInc hi V M code lo := by
  intro M
  induction M with
  | zero =>
    intro code lo
    refine ⟨1, _, .one rfl (by simp [codeStrictStep])
      (by enc_len [encCodeStrictSt_apply, encCodeStrictStFields]) ?_,
      by simp [codeStrictStep, codeStrictInc]⟩
    simp only [codeStrictStep, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    enc_len [encCodeStrictSt_apply, encCodeStrictStFields]
  | succ M ih =>
    intro code lo
    set st0 : CodeStrictSt := ⟨hi, hi * V, V, M + 1, code, lo, true, false⟩
    set B0 := 16 * ((encNat hi).length + (encNat (hi * V)).length + (encNat V).length +
      (encNat (M + 1)).length + (encNat code).length + max (encNat lo).length (encNat hi).length +
      10)
    set k := (code % (hi * V)) / V
    have hdiv := length_encNat_mono (Nat.div_le_self code (hi * V))
    have hM := length_encNat_mono (Nat.le_add_right M 1)
    have hb0 : (encCodeStrictSt st0).length ≤ B0 := by
      enc_len [st0, B0, encCodeStrictSt_apply, encCodeStrictStFields]
    by_cases hcond : lo ≤ k ∧ k < hi
    · have hst1 : codeStrictStep st0 = ⟨hi, hi * V, V, M, code / (hi * V), k + 1, true, false⟩ := by
        simp [codeStrictStep, st0, k, hcond]
      obtain ⟨n, s₁, hrun, hok⟩ := ih (code / (hi * V)) (k + 1)
      have hk1 := length_encNat_mono (by omega : k + 1 ≤ hi)
      exact ⟨n + 1, s₁, .cons rfl hb0 (by omega) (hst1 ▸ hrun),
        by simp [codeStrictInc, k, hcond.1, hcond.2, hok]⟩
    · have hst1 : codeStrictStep st0 = { st0 with ok := false, done := true } := by
        simp [codeStrictStep, st0, k, hcond]
      refine ⟨1, _, .one rfl (by simp [hst1]) hb0 ?_, by simp [hst1, codeStrictInc, k, hcond]⟩
      rw [hst1]
      enc_len [st0, B0, encCodeStrictSt_apply, encCodeStrictStFields]

/-- `codeStrictInc hi V M code lo` is computable in linear space. -/
theorem codeStrictInc_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => codeStrictInc q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))
      encBool
      fun q =>
        (encProd (encProd encNat encNat) (encProd encNat (encProd encNat encNat)) q).length := by
  let init (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : CodeStrictSt :=
    ⟨q.1.1, q.1.1 * q.1.2, q.1.2, q.2.1, q.2.2.1, q.2.2.2, true, false⟩
  exact iterateUntil_of_iterRuns (init := init) (step := codeStrictStep) (done := CodeStrictSt.done)
    (proj := CodeStrictSt.ok) (c := 128) (d := 600)
    (by space [init]) (by space [codeStrictStep]) (by space) (by space)
    (fun q => codeStrictStep_iterate q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
    fun q => by
      have hmul := length_encNat_mul_le q.1.1 q.1.2
      enc_len

/-- `logWidth k x.length` is computable from `x` in `Nat.log2 (encBits x).length` space. -/
theorem logWidth_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun x : List Bool => logWidth k x.length) encBits encNat
      fun x => Nat.log2 (encBits x).length :=
  (budget_natMul (budget_const k) (budget_natSucc log2BitsLength)).of_enc_eq fun x => by
    simp [logWidth, Nat.log2_eq_log_two]

/-- `2 ^ logWidth k x.length` is computable from `x` in
`logWidth k x.length + Nat.log2 (encBits x).length` space. -/
theorem twoPowLogWidth_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (fun x : List Bool => 2 ^ logWidth k x.length) encBits encNat
      fun x => logWidth k x.length + Nat.log2 (encBits x).length :=
  budget_twoPow ((logWidth_inSpace k).mono_le fun _ => Nat.le_add_left _ _)
    (.of_le fun _ => Nat.le_add_right _ _)

/-- `hpvBudgetMax T` is computable from `T` in linear space `(encNat T).length`. -/
theorem hpvBudgetMax_inSpace :
    ComputableInSpaceWithOutput hpvBudgetMax encNat encNat fun T => (encNat T).length :=
  (budget_natAdd (budget_natMul (budget_const 192)
      (budget_natDiv (budget_id (enc := encNat) (.refl _)) natSize))
    (budget_const 3074)).of_enc_eq fun T => by
    simp only [hpvBudgetMax, Nat.log2_eq_size_sub_one]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · rw [Nat.sub_add_cancel (Nat.size_pos.mpr hT)]

end Cslib.WordRAM.HPV
