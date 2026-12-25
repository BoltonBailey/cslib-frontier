/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.Computability.WordRAM.RegisterReduce.ExactAdditive
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro
import CslibFrontier.Computability.WordRAM.AddressSpace.ExactAdditive
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Generic 2-register reduction for address-space word RAMs

This module compiles structured address-space programs `Code σ B r` to `Code σ B 2` by prepending
the `r` virtual registers as cells `[0, r)` of a designated writable port `t_park : ι` and shifting
every `t_park` user address and `t_park` frontier upward by `r`. Two physical scratch registers
`r0` and `r1` suffice whenever `B` simulates `exactAdditive` (for address and length offsetting on
`t_park`) and every operation of `B` has arity at most `2`.

Since the parked prefix sits at `[0, r)` and every valid source shrink on `t_park` pops above the
prefix, shrinking compiles verbatim to `.op (.shrink t ht)` with no shrink-free restriction and no
lower-bounded execution predicate. Single-cell `grow` on `t_park` allocates at the shifted frontier
and subtracts `r` from the returned index. Ports other than `t_park` are untouched by embedding.

## Main definitions

* `Cslib.WordRAM.AddressSpace.RegisterReduce.dilation`: uniform `9`-step dilation bound.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.embWith`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.embCleared`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.decode`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.shiftPeak`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.OkState`: `r`-to-`2` state embeddings, left inverse,
  peak-frontier shift, and per-state register/width invariant.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClear`: structured `r`-to-`2` compiler (via
  `CodeMacro.compileCode`) and prefix-clearing wrapper.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.clearPrefix`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.clearCost`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroCost`: descending unrolled `2`-register prefix
  clear (cost `2 * r`) and zero-initialized prefix grow (substrate for `.full` growable-port
  initialization starting from a zero-filled parking bank of any initial frontier).
* `Cslib.WordRAM.AddressSpace.RegisterReduce.CompileRel`: abstract block-level simulation relation
  backing the `SubprogSim` and `StepSim` certificates (introduced by
  `compileCodeSubprogSim_rel_entry`).
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCodeSubprogSim`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClearStepSim`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClearWrappedSim`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.prependGrowWrappedSim`: computable strict (`q = 0`,
  `c = dilation`) simulation certificates with `shiftPeak` peak propagation, exit-clear epilogue
  (`cHalt = clearCost r + 1`), and optional entry-grow prologue (`cPre = growZeroCost r`).

## Main results

* `Cslib.WordRAM.AddressSpace.RegisterReduce.decode_emb`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb_injective`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb_bounded`: unconditional left inverse and
  injectivity plus boundedness transport when `w ≤ (x.addressSpaces t_park).width`.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_size_le`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.clearPrefix_size`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix_size`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.clearPrefix_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClear_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix_not_readsWidth`: assembled-size
  bound/equations and CPU word-width independence preservation.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.clearPrefix_execPeak`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix_init_execPeak`: forward `CodeExecPeak`
  specifications for the prefix-clear epilogue (for all `r ≤ 2 ^ w`) and prefix-grow prologue.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCodeSubprogSim_isSingleRand`: single-`rand`
  lowering witness enabling `StepSim.compSingleRandLeft` and `WrappedSim.compSingleRandLeft`.
-/

public section

namespace Cslib.WordRAM.AddressSpace.RegisterReduce

open Cslib.Program (Contains)
open Cslib.WordRAM.RegisterReduce (exactAdditive condRegs not_readsWidth_exactAdditive)

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Layout, embedding, and projection -/

/-- First physical scratch register. -/
abbrev r0 : Fin 2 := 0

/-- Second physical scratch register. -/
abbrev r1 : Fin 2 := 1

/-- Uniform per-step and per-instruction dilation factor. -/
abbrev dilation : ℕ := 9

/-- Embed `x` with scratch values `v0`, `v1`, parking `x.regs` at the front of `t_park`. -/
@[expose] def embWith [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) : Data ι 2 :=
  ⟨![v0, v1], Function.update x.addressSpaces t_park (prependBank x.regs (x.addressSpaces t_park))⟩

/-- Canonical `2`-register embedding with both scratch registers cleared to `0`. -/
@[expose] def emb [DecidableEq ι] (t_park : ι) (x : Data ι r) : Data ι 2 :=
  embWith t_park 0 0 x

/-- `emb t_park x` with all parked virtual-register cells overwritten with `0`. -/
@[expose] def embCleared [DecidableEq ι] (t_park : ι) (x : Data ι r) : Data ι 2 :=
  emb t_park (Data.init (r := r) x.addressSpaces)

/-- Recover source registers and address spaces from any `2`-register state. -/
@[expose] def decode [DecidableEq ι] (t_park : ι) (z : Data ι 2) : Data ι r :=
  ⟨fun j => (z.addressSpaces t_park).mem j.val,
    Function.update z.addressSpaces t_park (dropBank r (z.addressSpaces t_park))⟩

/-- Shift a per-port peak vector by `+ r` at `t_park` and leave other ports unchanged. -/
@[expose] def shiftPeak [DecidableEq ι] (r : ℕ) (t_park : ι) (pk : ι → ℕ) (i : ι) : ℕ :=
  if i = t_park then pk i + r else pk i

private def condOp : Cond r → Cond 2
  | .eq _ _ => .eq r0 r1
  | .lt _ _ => .lt r0 r1

private def embCond [DecidableEq ι] (t_park : ι) (c : Cond r) (x : Data ι r) : Data ι 2 :=
  embWith t_park (x.regs (condRegs c).1) (x.regs (condRegs c).2) x

private theorem update_prependMem_lt (regs : Fin r → ℕ) (mem : ℕ → ℕ) (j : Fin r) (v : ℕ) :
    Function.update (prependMem regs mem) j.val v =
      prependMem (Function.update regs j v) mem := by
  funext a
  by_cases ha : a = j.val
  · subst ha
    simp [prependMem_lt]
  · rw [Function.update_of_ne ha]
    unfold prependMem
    split_ifs with h
    · rw [Function.update_of_ne (fun heq => ha (congrArg Fin.val heq))]
    · rfl

/-- Port `t_park` of `embWith` is `prependBank` applied to the source bank. -/
@[simp] theorem embWith_park [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) :
    (embWith t_park v0 v1 x).addressSpaces t_park =
      prependBank x.regs (x.addressSpaces t_park) := by
  simp [embWith]

/-- Ports other than `t_park` are unchanged by `embWith`. -/
theorem embWith_ne [DecidableEq ι] {t_park i : ι} (hne : i ≠ t_park) (v0 v1 : ℕ) (x : Data ι r) :
    (embWith t_park v0 v1 x).addressSpaces i = x.addressSpaces i := by
  simp [embWith, Function.update_of_ne hne]

/-- Embedded per-port frontiers are `shiftPeak` of source frontiers. -/
theorem embWith_frontier [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) (i : ι) :
    ((embWith t_park v0 v1 x).addressSpaces i).frontier =
      shiftPeak r t_park (fun t => (x.addressSpaces t).frontier) i := by
  by_cases hi : i = t_park <;> simp [embWith, prependBank, shiftPeak, hi]

/-- Embedding preserves every port's cell width. -/
@[simp] theorem embWith_width [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) (i : ι) :
    ((embWith t_park v0 v1 x).addressSpaces i).width = (x.addressSpaces i).width := by
  by_cases hi : i = t_park <;> simp [embWith, prependBank, hi]

/-- Setting `r0` rewrites the first scratch parameter of `embWith`. -/
@[simp] theorem set_embWith_r0 [DecidableEq ι] {t_park : ι} {v0 v1 v : ℕ} {x : Data ι r} :
    (embWith t_park v0 v1 x).set r0 v = embWith t_park v v1 x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private theorem set_embWith_r1 [DecidableEq ι] {t_park : ι} {v0 v1 v : ℕ} {x : Data ι r} :
    (embWith t_park v0 v1 x).set r1 v = embWith t_park v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private theorem setAddressSpace_embWith_ne [DecidableEq ι] {t_park t : ι} (hne : t ≠ t_park)
    (v0 v1 : ℕ) (x : Data ι r) (b : AddressSpace) :
    (embWith t_park v0 v1 x).setAddressSpace t b =
      embWith t_park v0 v1 (x.setAddressSpace t b) := by
  refine Data.ext rfl ?_
  simp [embWith, Data.setAddressSpace, Function.update_of_ne hne.symm, Function.update_comm hne]

private theorem setAddressSpace_embWith_park [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ)
    (x : Data ι r) (b : AddressSpace) :
    (embWith t_park v0 v1 x).setAddressSpace t_park (prependBank x.regs b) =
      embWith t_park v0 v1 (x.setAddressSpace t_park b) := by
  refine Data.ext rfl ?_
  simp [embWith, Data.setAddressSpace]

/-- `decode` is an unconditional left inverse of `emb`. -/
@[simp] theorem decode_emb [DecidableEq ι] (t_park : ι) (x : Data ι r) :
    decode t_park (emb t_park x) = x := by
  refine Data.ext (funext fun j => ?_) ?_
  · simp [decode, emb, prependBank]
  · simp [decode, emb, embWith]

/-- `emb t_park` is unconditionally injective. -/
theorem emb_injective [DecidableEq ι] (t_park : ι) :
    Function.Injective (emb (ι := ι) (r := r) t_park) :=
  Function.LeftInverse.injective (decode_emb t_park)

private theorem condOp_holds [DecidableEq ι] (t_park : ι) (c : Cond r) (x : Data ι r) :
    (condOp c).Holds ⟨(embCond t_park c x).regs, fun _ => 0⟩ ↔
      c.Holds ⟨x.regs, fun _ => 0⟩ := by
  cases c <;> rfl

private theorem shiftPeak_max [DecidableEq ι] (r : ℕ) (t_park : ι) (p₁ p₂ : ι → ℕ) :
    (fun i => max (shiftPeak r t_park p₁ i) (shiftPeak r t_park p₂ i)) =
      shiftPeak r t_park (fun i => max (p₁ i) (p₂ i)) := by
  funext i
  by_cases hi : i = t_park <;> simp [shiftPeak, hi]

/-- `shiftPeak` is monotone in pointwise ordering. -/
theorem shiftPeak_mono [DecidableEq ι] {r : ℕ} {t_park : ι} {p₁ p₂ : ι → ℕ}
    (h : ∀ i, p₁ i ≤ p₂ i) (i : ι) :
    shiftPeak r t_park p₁ i ≤ shiftPeak r t_park p₂ i := by
  by_cases hi : i = t_park
  · simp [shiftPeak, hi, h t_park]
  · simp [shiftPeak, hi, h i]

/-- `emb t_park x` is bounded at width `w` when `x` is and `t_park` is at least `w` bits wide. -/
theorem emb_bounded [DecidableEq ι] {w : ℕ} {t_park : ι} {x : Data ι r}
    (hx : x.Bounded w) (hwid : w ≤ (x.addressSpaces t_park).width) :
    (emb t_park x).Bounded w := by
  refine ⟨fun i => by fin_cases i <;> exact fits_zero w, fun i => ?_⟩
  by_cases hi : i = t_park
  · subst hi
    simpa [emb, embWith] using (hx.2 i).prependBank (fun j => (hx.1 j).mono hwid)
  · simpa [emb, embWith, Function.update_of_ne hi] using hx.2 i

/-! ## Gadgets and structured `r`-to-`2` compiler -/

private def loadReg (t_park : ι) (j : Fin r) (dst : Fin 2) : Code σ B 2 :=
  .seq (.op (.const dst j.val)) (.op (.load dst t_park dst))

private def storeReg (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (j : Fin r) (val tmp : Fin 2) : Code σ B 2 :=
  .seq (.op (.const tmp j.val)) (.op (.store t_park hwp tmp val))

private def clearScratch : Code σ B 2 :=
  .seq (.op (.const r0 0)) (.op (.const r1 0))

private def storeAndClear (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (d : Fin r) : Code σ B 2 :=
  .seq (storeReg t_park hwp d r0 r1) clearScratch

private def loadCond (t_park : ι) (c : Cond r) : Code σ B 2 :=
  .seq (loadReg t_park (condRegs c).1 r0) (loadReg t_park (condRegs c).2 r1)

private def compileOp [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) : Op σ B r → Code σ B 2
  | .const d v => .seq (.op (.const r0 v)) (storeAndClear t_park hwp d)
  | .copy d s => .seq (loadReg t_park s r0) (storeAndClear t_park hwp d)
  | .alu f d args =>
    .seq (if h0 : 0 < B.Arity f then loadReg t_park (args ⟨0, h0⟩) r0 else .skip)
      (.seq (if h1 : 1 < B.Arity f then loadReg t_park (args ⟨1, h1⟩) r1 else .skip)
        (.seq (.op (.alu f r0 (fun i => if i.val = 0 then r0 else r1)))
          (storeAndClear t_park hwp d)))
  | .load d t a =>
    if t = t_park then
      .seq (loadReg t_park a r0)
        (.seq (.op (.const r1 r))
          (.seq (.op (exactAddOp φ r0 r0 r1))
            (.seq (.op (.load r0 t r0)) (storeAndClear t_park hwp d))))
    else
      .seq (loadReg t_park a r0)
        (.seq (.op (.load r0 t r0)) (storeAndClear t_park hwp d))
  | .store t ht a s =>
    if t = t_park then
      .seq (loadReg t_park a r0)
        (.seq (.op (.const r1 r))
          (.seq (.op (exactAddOp φ r0 r0 r1))
            (.seq (loadReg t_park s r1)
              (.seq (.op (.store t ht r0 r1)) clearScratch))))
    else
      .seq (loadReg t_park a r0)
        (.seq (loadReg t_park s r1)
          (.seq (.op (.store t ht r0 r1)) clearScratch))
  | .grow d t ht =>
    if t = t_park then
      .seq (.op (.grow r0 t ht))
        (.seq (.op (.const r1 r))
          (.seq (.op (exactSubOp φ r0 r0 r1)) (storeAndClear t_park hwp d)))
    else
      .seq (.op (.grow r0 t ht)) (storeAndClear t_park hwp d)
  | .shrink t ht => .op (.shrink t ht)
  | .addressSpaceLen d t =>
    if t = t_park then
      .seq (.op (.addressSpaceLen r0 t))
        (.seq (.op (.const r1 r))
          (.seq (.op (exactSubOp φ r0 r0 r1)) (storeAndClear t_park hwp d)))
    else
      .seq (.op (.addressSpaceLen r0 t)) (storeAndClear t_park hwp d)
  | .addressSpaceWidth d t =>
    .seq (.op (.addressSpaceWidth r0 t)) (storeAndClear t_park hwp d)

private def compileRand (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (dst src : Fin r) : Code σ B 2 :=
  .seq (loadReg t_park src r0)
    (.seq (.rand r0 r0) (storeAndClear t_park hwp dst))

private def reduceMacro [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) : CodeMacro σ B r σ B 2 where
  fOp := compileOp t_park hwp φ
  fRand := compileRand t_park hwp
  fCond := .gadget (loadCond t_park) condOp clearScratch

/-- Compile structured `Code σ B r` to `Code σ B 2` parking virtual registers in `t_park`. -/
@[nospecialize, noinline]
def compileCode [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) : Code σ B 2 :=
  (reduceMacro t_park hwp φ).compileCode c

/-! ### Static properties of compiled code -/

private theorem compileOp_size_bounds [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) (o : Op σ B r) :
    0 < (compileOp t_park hwp φ o).size ∧ (compileOp t_park hwp φ o).size ≤ dilation := by
  cases o with
  | alu f d args =>
    by_cases h0 : 0 < B.Arity f <;> by_cases h1 : 1 < B.Arity f <;>
      simp [compileOp, h0, h1, loadReg, storeAndClear, storeReg, clearScratch, dilation]
  | load _ t _ | store t _ _ _ | grow _ t _ | addressSpaceLen _ t =>
    by_cases ht : t = t_park <;>
      simp [compileOp, ht, loadReg, storeAndClear, storeReg, clearScratch, dilation]
  | _ => simp [compileOp, loadReg, storeAndClear, storeReg, clearScratch, dilation]

/-- Compiling `c` multiplies its assembled size by at most `dilation`. -/
theorem compileCode_size_le [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) :
    (compileCode t_park hwp φ c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode, CodeMacro.compileCode]
  | op a =>
    cases a with
    | op o =>
      simpa [compileCode, CodeMacro.compileCode, reduceMacro] using
        (compileOp_size_bounds t_park hwp φ o).2
    | rand =>
      simp [compileCode, CodeMacro.compileCode, reduceMacro, compileRand, loadReg, storeAndClear,
        storeReg, clearScratch, dilation]
  | seq _ _ ih₁ ih₂ =>
    simp only [compileCode, CodeMacro.compileCode, Cslib.Program.Code.size, Nat.mul_add]
    exact Nat.add_le_add ih₁ ih₂
  | branch _ _ _ ihp ihn =>
    simp only [compileCode, CodeMacro.compileCode, reduceMacro, loadCond, loadReg, clearScratch,
      Cslib.Program.Code.size, dilation] at ihp ihn ⊢
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, CodeMacro.compileCode, reduceMacro, loadCond, loadReg, clearScratch,
      Cslib.Program.Code.size, dilation] at ih ⊢
    omega

private theorem nrw_loadReg {t_park : ι} {j : Fin r} {dst : Fin 2} :
    ¬(loadReg (σ := σ) (B := B) t_park j dst).ReadsWidth := by
  simp [loadReg, Op.ReadsWidth]

private theorem nrw_clearScratch : ¬(clearScratch : Code σ B 2).ReadsWidth := by
  simp [clearScratch, Op.ReadsWidth]

private theorem nrw_storeAndClear {t_park : ι} {hwp : (σ t_park).canWrite = true} {d : Fin r} :
    ¬(storeAndClear (B := B) t_park hwp d).ReadsWidth := by
  simp [storeAndClear, storeReg, nrw_clearScratch, Op.ReadsWidth]

private theorem nrw_loadCond {t_park : ι} {c : Cond r} :
    ¬(loadCond (σ := σ) (B := B) t_park c).ReadsWidth := by
  simp [loadCond, nrw_loadReg]

private theorem compileOp_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {o : Op σ B r}
    (ho : ¬o.ReadsWidth) : ¬(compileOp t_park hwp φ o).ReadsWidth := by
  cases o with
  | const | addressSpaceWidth => simp [compileOp, nrw_storeAndClear, Op.ReadsWidth]
  | copy => simp [compileOp, nrw_loadReg, nrw_storeAndClear]
  | shrink => simp [compileOp, Op.ReadsWidth]
  | alu f _ _ =>
    have hf : ¬B.ReadsWidth f := ho
    by_cases h0 : 0 < B.Arity f <;> by_cases h1 : 1 < B.Arity f <;>
      simp [compileOp, h0, h1, nrw_loadReg, nrw_storeAndClear, Op.ReadsWidth, hf]
  | load _ t _ =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, exactAddOp, Op.mapSimulates, nrw_loadReg, nrw_storeAndClear,
        Op.ReadsWidth] using not_readsWidth_exactAdditive φ _
    · simp [compileOp, ht, nrw_loadReg, nrw_storeAndClear, Op.ReadsWidth]
  | store t _ _ _ =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, exactAddOp, Op.mapSimulates, nrw_loadReg, nrw_clearScratch,
        Op.ReadsWidth] using not_readsWidth_exactAdditive φ _
    · simp [compileOp, ht, nrw_loadReg, nrw_clearScratch, Op.ReadsWidth]
  | grow _ t _ | addressSpaceLen _ t =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, exactSubOp, Op.mapSimulates, nrw_storeAndClear, Op.ReadsWidth] using
        not_readsWidth_exactAdditive φ _
    · simp [compileOp, ht, nrw_storeAndClear, Op.ReadsWidth]

/-- Compilation does not introduce CPU-register-width reads. -/
theorem compileCode_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {c : Code σ B r}
    (hc : ¬c.ReadsWidth) : ¬(compileCode t_park hwp φ c).ReadsWidth :=
  CodeMacro.compileCode_not_readsWidth
    (fun _ => compileOp_not_readsWidth t_park hwp φ)
    (fun _ _ => by simp [reduceMacro, compileRand, nrw_loadReg, nrw_storeAndClear])
    ⟨fun _ => nrw_loadCond, nrw_clearScratch⟩ hc

/-! ## Gadget and per-atom `CodeExecPeak` proofs -/

section Exec

variable [DecidableEq ι]

private def FlatExec (w : ℕ) (c : Code σ B 2) (x y : Data ι 2) (n : ℕ) : Prop :=
  CodeExecPeak w c x (fun z pk => z = y ∧ ∀ i, pk i = (x.addressSpaces i).frontier) n ∧
    ∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier

private theorem FlatExec.skip {w : ℕ} {x : Data ι 2} :
    FlatExec (σ := σ) (B := B) w .skip x x 0 :=
  ⟨.skip ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩

private theorem FlatExec.of_eval {w : ℕ} {o : Op σ B 2} {x y : Data ι 2}
    (he : o.eval w x = some y)
    (hfr : ∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier) :
    FlatExec w (.op o) x y 1 :=
  ⟨.op he ⟨rfl, fun i => by simp [hfr i]⟩, hfr⟩

private theorem FlatExec.seq {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B 2} {x y z : Data ι 2}
    (h₁ : FlatExec w c₁ x y n₁) (h₂ : FlatExec w c₂ y z n₂) :
    FlatExec w (.seq c₁ c₂) x z (n₁ + n₂) :=
  ⟨CodeExecPeak.seq_eq_same h₁.1 (fun i => (h₁.2 i).symm.le)
    (h₂.1.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => (hp i).trans (h₁.2 i)⟩) le_rfl),
    fun i => (h₂.2 i).trans (h₁.2 i)⟩

private theorem FlatExec.toPeak {w n m : ℕ} {t_park : ι} {v0 v1 : ℕ} {x : Data ι r}
    {c : Code σ B 2} {y : Data ι 2} (h : FlatExec w c (embWith t_park v0 v1 x) y n) (hn : n ≤ m) :
    CodeExecPeak w c (embWith t_park v0 v1 x)
      (fun z pk => z = y ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) m :=
  h.1.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, funext fun i => (hp i).trans (embWith_frontier ..)⟩) hn

private theorem const_r0_flat {w v v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (hv : Fits w v) :
    FlatExec (σ := σ) (B := B) w (.op (.const r0 v))
      (embWith t_park v0 v1 x) (embWith t_park v v1 x) 1 :=
  .of_eval (Data.put_eq_some.mpr ⟨hv, set_embWith_r0⟩) fun _ => rfl

private theorem const_r1_flat {w v v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (hv : Fits w v) :
    FlatExec (σ := σ) (B := B) w (.op (.const r1 v))
      (embWith t_park v0 v1 x) (embWith t_park v0 v x) 1 :=
  .of_eval (Data.put_eq_some.mpr ⟨hv, set_embWith_r1⟩) fun _ => rfl

private theorem add_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r}
    (φ : exactAdditive.Simulates B) (hv : Fits w (v0 + v1)) :
    FlatExec (σ := σ) w (.op (exactAddOp φ r0 r0 r1))
      (embWith t_park v0 v1 x) (embWith t_park (v0 + v1) v1 x) 1 :=
  .of_eval ((eval_exactAddOp φ hv).trans (congrArg some set_embWith_r0)) fun _ => rfl

private theorem sub_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r}
    (φ : exactAdditive.Simulates B) (hle : v1 ≤ v0) (hv : Fits w (v0 - v1)) :
    FlatExec (σ := σ) w (.op (exactSubOp φ r0 r0 r1))
      (embWith t_park v0 v1 x) (embWith t_park (v0 - v1) v1 x) 1 :=
  .of_eval ((eval_exactSubOp φ hle hv).trans (congrArg some set_embWith_r0)) fun _ => rfl

private theorem read_park_slot {v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (j : Fin r) :
    ((embWith t_park v0 v1 x).addressSpaces t_park).read? j.val = some (x.regs j) := by
  have hlt : j.val < (x.addressSpaces t_park).frontier + r := Nat.lt_add_left _ j.isLt
  simp [prependBank, AddressSpace.read?, hlt]

private theorem loadReg_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} {j : Fin r}
    (hr : Fits w r) (hv : Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadReg t_park j r0)
      (embWith t_park v0 v1 x) (embWith t_park (x.regs j) v1 x) 2 := by
  have he : (Op.load (σ := σ) (B := B) r0 t_park r0).eval w (embWith t_park j.val v1 x) =
      some (embWith t_park (x.regs j) v1 x) := by
    change (((embWith t_park j.val v1 x).addressSpaces t_park).read? j.val).bind _ = _
    rw [read_park_slot j, Option.bind_some, Data.put_eq_some]
    exact ⟨hv, set_embWith_r0⟩
  exact (const_r0_flat (by fits [j.isLt])).seq (.of_eval he fun _ => rfl)

private theorem loadReg_r1_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} {j : Fin r}
    (hr : Fits w r) (hv : Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadReg t_park j r1)
      (embWith t_park v0 v1 x) (embWith t_park v0 (x.regs j) x) 2 := by
  have he : (Op.load (σ := σ) (B := B) r1 t_park r1).eval w (embWith t_park v0 j.val x) =
      some (embWith t_park v0 (x.regs j) x) := by
    change (((embWith t_park v0 j.val x).addressSpaces t_park).read? j.val).bind _ = _
    rw [read_park_slot j, Option.bind_some, Data.put_eq_some]
    exact ⟨hv, set_embWith_r1⟩
  exact (const_r1_flat (by fits [j.isLt])).seq (.of_eval he fun _ => rfl)

private theorem clearScratch_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} :
    FlatExec (σ := σ) (B := B) w clearScratch (embWith t_park v0 v1 x) (emb t_park x) 2 :=
  (const_r0_flat (fits_zero w)).seq (const_r1_flat (fits_zero w))

private theorem storeReg_flat {w v0 v1 : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {x : Data ι r} {d : Fin r} (hd : Fits w d.val)
    (hv : Fits (x.addressSpaces t_park).width v0) :
    FlatExec (B := B) w (storeReg t_park hwp d r0 r1)
      (embWith t_park v0 v1 x) (embWith t_park v0 d.val (x.set d v0)) 2 := by
  have hlt : d.val < (x.addressSpaces t_park).frontier + r := Nat.lt_add_left _ d.isLt
  have hst : (Op.store (σ := σ) (B := B) t_park hwp r1 r0).eval w (embWith t_park v0 d.val x) =
      some (embWith t_park v0 d.val (x.set d v0)) := by
    change (((embWith t_park v0 d.val x).addressSpaces t_park).write? d.val v0).map _ = _
    simp [embWith, prependBank, AddressSpace.write?, hlt, hv, Data.setAddressSpace,
      Data.set, update_prependMem_lt]
  exact (const_r1_flat hd).seq
    (.of_eval hst fun i => by simp [embWith_frontier, Data.set])

private theorem storeAndClear_flat {w v0 v1 : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {x : Data ι r} {d : Fin r} (hr : Fits w r) (hv : Fits w v0)
    (hwid : w ≤ (x.addressSpaces t_park).width) :
    FlatExec (B := B) w (storeAndClear t_park hwp d)
      (embWith t_park v0 v1 x) (emb t_park (x.set d v0)) 4 :=
  (storeReg_flat (by fits [d.isLt]) (hv.mono hwid)).seq clearScratch_flat

private theorem loadCond_flat {w : ℕ} {t_park : ι} {x : Data ι r} {c : Cond r}
    (hr : Fits w r) (hregs : ∀ j, Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadCond t_park c) (emb t_park x) (embCond t_park c x) 4 :=
  (loadReg_r0_flat hr (hregs _)).seq (loadReg_r1_flat hr (hregs _))

/-- Per-state compilation precondition: registers fit `w` and `t_park` cells are at least `w` bits
wide. -/
@[expose] def OkState (w : ℕ) (t_park : ι) (x : Data ι r) : Prop :=
  (∀ j, Fits w (x.regs j)) ∧ w ≤ (x.addressSpaces t_park).width

private theorem eval_okState {w : ℕ} {t_park : ι} {o : Op σ B r} {x y : Data ι r}
    (hx : OkState w t_park x) (he : o.eval w x = some y) : OkState w t_park y :=
  ⟨Op.eval_regs_fits hx.1 he, (Op.eval_width_eq he t_park).symm ▸ hx.2⟩

private theorem eval_alu_loaded {w v : ℕ} {t_park : ι} {x : Data ι r}
    {f : B.Op} {args : Fin (B.Arity f) → Fin r} {v0 v1 : ℕ}
    (hAr : B.Arity f ≤ 2)
    (h0 : ∀ h : 0 < B.Arity f, v0 = x.regs (args ⟨0, h⟩))
    (h1 : ∀ h : 1 < B.Arity f, v1 = x.regs (args ⟨1, h⟩))
    (hint : B.interp w f (x.regs ∘ args) = some v) (hfit : Fits w v) :
    (Op.alu (σ := σ) f r0 (fun i => if i.val = 0 then r0 else r1)).eval w
      (embWith t_park v0 v1 x) = some (embWith t_park v v1 x) := by
  have hargs : ((embWith t_park v0 v1 x).regs ∘ fun i : Fin (B.Arity f) =>
      if i.val = 0 then r0 else r1) = x.regs ∘ args := by
    funext ⟨iv, hiv⟩
    rcases iv with _ | _ | iv
    · simp [embWith, r0, h0 hiv]
    · simp [embWith, r1, h1 hiv]
    · omega
  rw [Op.eval, hargs, hint, Option.bind_some, Data.put_eq_some]
  exact ⟨hfit, set_embWith_r0⟩

private theorem compileAlu_exec {w v : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {f : B.Op} {d : Fin r} {args : Fin (B.Arity f) → Fin r}
    {x : Data ι r} (hAr : B.Arity f ≤ 2) (hr : Fits w r) (hok : OkState w t_park x)
    (hint : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    CodeExecPeak w (compileOp t_park hwp φ (.alu f d args)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d v) ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) dilation := by
  have mk {v0 v1 : ℕ} (h0 : ∀ h : 0 < B.Arity f, v0 = x.regs (args ⟨0, h⟩))
      (h1 : ∀ h : 1 < B.Arity f, v1 = x.regs (args ⟨1, h⟩)) :
      FlatExec (σ := σ) w (.seq (.op (.alu f r0 (fun i => if i.val = 0 then r0 else r1)))
          (storeAndClear t_park hwp d))
        (embWith t_park v0 v1 x) (emb t_park (x.set d v)) 5 :=
    (FlatExec.of_eval (eval_alu_loaded hAr h0 h1 hint hv) fun _ => rfl).seq
      (storeAndClear_flat hr hv hok.2)
  by_cases hc0 : 0 < B.Arity f <;> by_cases hc1 : 1 < B.Arity f
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact ((loadReg_r0_flat hr (hok.1 _)).seq ((loadReg_r1_flat hr (hok.1 _)).seq
      (mk (fun _ => rfl) (fun _ => rfl)))).toPeak (by decide)
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact ((loadReg_r0_flat hr (hok.1 _)).seq (FlatExec.skip.seq
      (mk (fun _ => rfl) (fun h => absurd h hc1)))).toPeak (by decide)
  · omega
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact (FlatExec.skip.seq (FlatExec.skip.seq
      (mk (fun h => absurd h hc0) (fun h => absurd h hc1)))).toPeak (by decide)

private theorem compileLoad_exec {w L v : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d a : Fin r} {x : Data ι r}
    (hfit : Fits w (L + r)) (hok : OkState w t_park x) (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hrd : (x.addressSpaces t).read? (x.regs a) = some v) (hv : Fits w v) :
    CodeExecPeak w (compileOp t_park hwp φ (.load d t a)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d v) ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  by_cases hte : t = t_park
  · subst hte
    obtain ⟨hlt, rfl⟩ := AddressSpace.read?_eq_some.mp hrd
    have hadd : Fits w (x.regs a + r) := by fits
    have hld : FlatExec (σ := σ) (B := B) w (.op (.load r0 t r0))
        (embWith t (x.regs a + r) r x) (embWith t ((x.addressSpaces t).mem (x.regs a)) r x) 1 :=
      .of_eval (by
        change (((embWith t (x.regs a + r) r x).addressSpaces t).read? (x.regs a + r)).bind _ = _
        rw [embWith_park, AddressSpace.read?_eq_some.mpr
          ⟨Nat.add_lt_add_right hlt r, prependMem_add ..⟩, Option.bind_some, Data.put_eq_some]
        exact ⟨hv, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((const_r1_flat hr).seq ((add_r0_flat φ hadd).seq
      (hld.seq (storeAndClear_flat hr hv hok.2))))).toPeak (by decide)
  · have hld : FlatExec (σ := σ) (B := B) w (.op (.load r0 t r0))
        (embWith t_park (x.regs a) 0 x) (embWith t_park v 0 x) 1 :=
      .of_eval (by
        change (((embWith t_park (x.regs a) 0 x).addressSpaces t).read? (x.regs a)).bind _ = _
        rw [embWith_ne hte, hrd, Option.bind_some, Data.put_eq_some]
        exact ⟨hv, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, hte, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq
      (hld.seq (storeAndClear_flat hr hv hok.2))).toPeak (by decide)

private theorem compileStore_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {ht : (σ t).canWrite = true} {φ : exactAdditive.Simulates B} {a s : Fin r} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t_park x)
    (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hwr : (x.addressSpaces t).write? (x.regs a) (x.regs s) = some b') :
    CodeExecPeak w (compileOp t_park hwp φ (.store t ht a s)) (emb t_park x)
      (fun z pk => z = emb t_park (x.setAddressSpace t b') ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  have hfr' : ∀ i, ((x.setAddressSpace t b').addressSpaces i).frontier =
      (x.addressSpaces i).frontier := by
    obtain ⟨_, _, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
    intro i
    by_cases hi : i = t <;> simp [Data.setAddressSpace, hi]
  by_cases hte : t = t_park
  · subst hte
    obtain ⟨hlt, hsv, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
    let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier,
      Function.update (x.addressSpaces t).mem (x.regs a) (x.regs s)⟩
    have hadd : Fits w (x.regs a + r) := by fits
    have hwrp : (prependBank x.regs (x.addressSpaces t)).write? (x.regs a + r) (x.regs s) =
        some (prependBank x.regs b') := by
      rw [AddressSpace.write?_eq_some]
      exact ⟨Nat.add_lt_add_right hlt r, hsv, by simp [prependBank, b', update_prependMem_add]⟩
    have hst : FlatExec (B := B) w (.op (.store t ht r0 r1))
        (embWith t (x.regs a + r) (x.regs s) x)
        (embWith t (x.regs a + r) (x.regs s) (x.setAddressSpace t b')) 1 :=
      .of_eval (by
        change (((embWith t (x.regs a + r) (x.regs s) x).addressSpaces t).write?
          (x.regs a + r) (x.regs s)).map _ = _
        rw [embWith_park, hwrp, Option.map_some, setAddressSpace_embWith_park])
        fun i => by simp [embWith_frontier, b', hfr']
    simp only [compileOp, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((const_r1_flat hr).seq ((add_r0_flat φ hadd).seq
      ((loadReg_r1_flat hr (hok.1 s)).seq (hst.seq clearScratch_flat))))).toPeak (by decide)
  · have hst : FlatExec (B := B) w (.op (.store t ht r0 r1))
        (embWith t_park (x.regs a) (x.regs s) x)
        (embWith t_park (x.regs a) (x.regs s) (x.setAddressSpace t b')) 1 :=
      .of_eval (by
        change (((embWith t_park (x.regs a) (x.regs s) x).addressSpaces t).write?
          (x.regs a) (x.regs s)).map _ = _
        rw [embWith_ne hte, hwr, Option.map_some, setAddressSpace_embWith_ne hte])
        fun i => by simp [embWith_frontier, hfr']
    simp only [compileOp, hte, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((loadReg_r1_flat hr (hok.1 s)).seq
      (hst.seq clearScratch_flat))).toPeak (by decide)

private theorem compileShrink_exec {w : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {ht : (σ t).canShrink = true} {φ : exactAdditive.Simulates B} {x : Data ι r}
    {b' : AddressSpace} (hpp : (x.addressSpaces t).pop? = some b') :
    CodeExecPeak w (compileOp (r := r) t_park hwp φ (.shrink t ht)) (emb t_park x)
      (fun z pk => z = emb t_park (x.setAddressSpace t b') ∧
        pk = shiftPeak r t_park (fun i =>
          max (x.addressSpaces i).frontier
            ((x.setAddressSpace t b').addressSpaces i).frontier)) dilation := by
  have he : (Op.shrink (B := B) t ht).eval w (emb t_park x) =
      some (emb t_park (x.setAddressSpace t b')) := by
    by_cases hte : t = t_park
    · subst hte
      obtain ⟨h1, rfl⟩ := AddressSpace.pop?_eq_some.mp hpp
      let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier - 1,
        Function.update (x.addressSpaces t).mem ((x.addressSpaces t).frontier - 1) 0⟩
      have hpp' : (prependBank x.regs (x.addressSpaces t)).pop? =
          some (prependBank x.regs b') := by
        have hf : (x.addressSpaces t).frontier + r - 1 =
            (x.addressSpaces t).frontier - 1 + r := by omega
        rw [AddressSpace.pop?_eq_some]
        refine ⟨Nat.le_add_right_of_le h1, ?_⟩
        simp [prependBank, b', hf, update_prependMem_add]
      rw [Op.eval, emb, embWith_park, hpp', Option.map_some, setAddressSpace_embWith_park]
      rfl
    · rw [Op.eval, emb, embWith_ne hte, hpp, Option.map_some, setAddressSpace_embWith_ne hte]
      rfl
  exact (CodeExecPeak.op he ⟨rfl, by
    simpa only [emb, embWith_frontier] using shiftPeak_max r t_park _ _⟩).mono_bound (by decide)

private theorem compileLen_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {x : Data ι r}
    (hfit : Fits w (L + r)) (hok : OkState w t_park x) (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hf : Fits w (x.addressSpaces t).frontier) :
    CodeExecPeak w (compileOp t_park hwp φ (.addressSpaceLen d t)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  by_cases hte : t = t_park
  · subst hte
    have hfr : Fits w ((x.addressSpaces t).frontier + r) := by fits
    have hlen : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceLen r0 t))
        (emb t x) (embWith t ((x.addressSpaces t).frontier + r) 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_park, Data.put_eq_some]
        exact ⟨hfr, set_embWith_r0⟩) fun _ => rfl
    have hsub := sub_r0_flat (σ := σ) (t_park := t) (x := x) φ
      (Nat.le_add_left r (x.addressSpaces t).frontier) (by simpa only [Nat.add_sub_cancel] using hf)
    rw [Nat.add_sub_cancel] at hsub
    simp only [compileOp, ↓reduceIte]
    exact (hlen.seq ((const_r1_flat hr).seq (hsub.seq
      (storeAndClear_flat hr hf hok.2)))).toPeak (by decide)
  · have hlen : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceLen r0 t))
        (emb t_park x) (embWith t_park (x.addressSpaces t).frontier 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_ne hte, Data.put_eq_some]
        exact ⟨hf, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, hte, ↓reduceIte]
    exact (hlen.seq (storeAndClear_flat hr hf hok.2)).toPeak (by decide)

private theorem compileGrow_park_exec {w L : ℕ} {t : ι} {hwp : (σ t).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {ht : (σ t).canGrow = true} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t x)
    (hgfit : Fits w ((x.addressSpaces t).frontier + 1))
    (hL1 : (x.addressSpaces t).frontier + 1 ≤ L)
    (hpush0 : (x.addressSpaces t).push? 0 = some b') :
    CodeExecPeak w (compileOp t hwp φ (.grow d t ht)) (emb t x)
      (fun z pk => z = emb t ((x.setAddressSpace t b').set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t (fun i => ((x.setAddressSpace t b').addressSpaces i).frontier))
      dilation := by
  have hr : Fits w r := by fits
  obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
  let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + 1,
    Function.update (x.addressSpaces t).mem (x.addressSpaces t).frontier 0⟩
  have hgfit' : Fits w (((emb t x).addressSpaces t).frontier + 1) := by
    simp only [emb, embWith_park, prependBank]
    fits
  simp only [compileOp, ↓reduceIte]
  refine (CodeExecPeak.grow_seq hgfit' (n := 6) ?_).mono_bound (by decide)
  have hpb : (⟨((emb t x).addressSpaces t).width,
      ((emb t x).addressSpaces t).frontier + 1,
      Function.update ((emb t x).addressSpaces t).mem
        ((emb t x).addressSpaces t).frontier 0⟩ : AddressSpace) =
      prependBank x.regs b' := by
    simp only [emb, embWith_park, prependBank, b', update_prependMem_add]
    exact congrArg (AddressSpace.mk _ · _) (Nat.add_right_comm ..)
  have hmid : ((emb t x).setAddressSpace t (prependBank x.regs b')).set r0
        ((emb t x).addressSpaces t).frontier =
      embWith t ((x.addressSpaces t).frontier + r) 0 (x.setAddressSpace t b') := by
    rw [emb, embWith_park, setAddressSpace_embWith_park, set_embWith_r0]
    rfl
  rw [hpb, hmid]
  have hf : Fits w (x.addressSpaces t).frontier := by fits
  have hsub := sub_r0_flat (σ := σ) (t_park := t) (x := x.setAddressSpace t b') φ
    (Nat.le_add_left r _) (by simpa only [Nat.add_sub_cancel] using hf)
  rw [Nat.add_sub_cancel] at hsub
  have hw' : w ≤ ((x.setAddressSpace t b').addressSpaces t).width := by
    simpa [Data.setAddressSpace, b'] using hok.2
  exact ((const_r1_flat hr).seq (hsub.seq (storeAndClear_flat hr hf hw'))).toPeak le_rfl

private theorem compileGrow_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {ht : (σ t).canGrow = true} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t_park x)
    (hgfit : Fits w ((x.addressSpaces t).frontier + 1))
    (hL : ((x.setAddressSpace t b').addressSpaces t_park).frontier ≤ L)
    (hpush0 : (x.addressSpaces t).push? 0 = some b') :
    CodeExecPeak w (compileOp t_park hwp φ (.grow d t ht)) (emb t_park x)
      (fun z pk =>
        z = emb t_park ((x.setAddressSpace t b').set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t_park (fun i =>
          max (x.addressSpaces i).frontier
            ((x.setAddressSpace t b').addressSpaces i).frontier)) dilation := by
  have hmax : (fun i => max (x.addressSpaces i).frontier
      ((x.setAddressSpace t b').addressSpaces i).frontier) =
      fun i => ((x.setAddressSpace t b').addressSpaces i).frontier := by
    obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
    funext i
    by_cases hi : i = t <;> simp [Data.setAddressSpace, hi]
  rw [hmax]
  by_cases hte : t = t_park
  · subst hte
    have hL1 : (x.addressSpaces t).frontier + 1 ≤ L := by
      obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
      simpa [Data.setAddressSpace] using hL
    exact compileGrow_park_exec hfit hok hgfit hL1 hpush0
  · have hr : Fits w r := by fits
    have hgfit' : Fits w (((emb t_park x).addressSpaces t).frontier + 1) := by
      rwa [emb, embWith_ne hte]
    simp only [compileOp, hte, ↓reduceIte]
    refine (CodeExecPeak.grow_seq hgfit' (n := 4) ?_).mono_bound (by decide)
    rw [emb, embWith_ne hte, (AddressSpace.push?_eq_some.mp hpush0).2,
      setAddressSpace_embWith_ne hte, set_embWith_r0]
    have hf : Fits w (x.addressSpaces t).frontier := by fits
    have hw' : w ≤ ((x.setAddressSpace t b').addressSpaces t_park).width := by
      simpa [Data.setAddressSpace, Function.update_of_ne (Ne.symm hte)] using hok.2
    exact (storeAndClear_flat hr hf hw').toPeak le_rfl

private theorem compileOp_exec {w L : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hfit : 0 < r → Fits w (L + r))
    {o : Op σ B r} {x y : Data ι r} (hok : OkState w t_park x)
    (hL : max (x.addressSpaces t_park).frontier (y.addressSpaces t_park).frontier ≤ L)
    (he : o.eval w x = some y) :
    CodeExecPeak w (compileOp t_park hwp φ o) (emb t_park x)
      (fun z pk => z = emb t_park y ∧
        pk = shiftPeak r t_park (fun t =>
          max (x.addressSpaces t).frontier (y.addressSpaces t).frontier)) dilation := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · cases o with
    | shrink =>
      obtain ⟨_, hpp, rfl⟩ := Option.map_eq_some_iff.mp he
      exact compileShrink_exec hpp
    | const d _ | copy d _ | alu _ d _ | load d _ _ | store _ _ d _
    | grow d _ _ | addressSpaceLen d _ | addressSpaceWidth d _ => exact d.elim0
  have hfit := hfit hpos
  have hr : Fits w r := by fits
  have hLx : (x.addressSpaces t_park).frontier ≤ L := (Nat.le_max_left _ _).trans hL
  cases o with
  | const _ _ =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    simpa only [compileOp, emb, Data.set, max_self] using
      ((const_r0_flat hv).seq (storeAndClear_flat hr hv hok.2)).toPeak (by decide)
  | copy _ s =>
    cases he
    simpa only [compileOp, emb, Data.set, max_self] using
      ((loadReg_r0_flat hr (hok.1 s)).seq
        (storeAndClear_flat hr (hok.1 s) hok.2)).toPeak (by decide)
  | alu f _ _ =>
    obtain ⟨v, hint, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    simpa only [Data.set, max_self] using compileAlu_exec (hArity f) hr hok hint hv
  | load =>
    obtain ⟨_, hrd, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    simpa only [Data.set, max_self] using compileLoad_exec hfit hok hLx hrd hv
  | store _ _ _ _ =>
    have hle i := Op.eval_frontier_le_of_ne_grow he (t := i) (fun _ _ h => nomatch h)
    obtain ⟨_, hwr, rfl⟩ := Option.map_eq_some_iff.mp he
    exact (compileStore_exec hfit hok hLx hwr).mono (fun _ _ ⟨hz, hp⟩ =>
      ⟨hz, hp.trans (congrArg _ (funext fun i => (Nat.max_eq_left (hle i)).symm))⟩) le_rfl
  | grow =>
    obtain ⟨hgf, _, hpush, rfl⟩ := Op.eval_grow_eq_some.mp he
    exact compileGrow_exec hfit hok hgf ((Nat.le_max_right _ _).trans hL) hpush
  | shrink =>
    obtain ⟨_, hpp, rfl⟩ := Option.map_eq_some_iff.mp he
    exact compileShrink_exec hpp
  | addressSpaceLen =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp he
    simpa only [Data.set, max_self] using compileLen_exec hfit hok hLx hf
  | addressSpaceWidth _ t =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp he
    have hw0 : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceWidth r0 t))
        (emb t_park x) (embWith t_park (x.addressSpaces t).width 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_width, Data.put_eq_some]
        exact ⟨hf, set_embWith_r0⟩) fun _ => rfl
    simpa only [compileOp, emb, Data.set, max_self] using
      (hw0.seq (storeAndClear_flat hr hf hok.2)).toPeak (by decide)

/-! ### `CodeMacro` soundness and `SubprogSim` certificate -/

private theorem reduceMacro_singleRand (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) :
    (reduceMacro (r := r) t_park hwp φ).SingleRand w w
      (fun x₁ x₂ => OkState w t_park x₁ ∧ x₂ = emb t_park x₁)
      (fun pk => 0 < r → Fits w (pk t_park + r)) (shiftPeak r t_park) dilation := by
  rintro dst src x₁ _ p₂ pc₂ ⟨hok, rfl⟩ hfit hpk hp
  have hpk := hpk dst.pos
  dsimp only at hpk
  have hr : Fits w r := by fits
  have hrest := contains_seq_right hp
  obtain ⟨_, _, ka, hka, _, ⟨rfl, rfl⟩, hpre⟩ :=
    DetReach.of_codeExecPeak ((loadReg_r0_flat hr hfit).toPeak le_rfl) hp.append_left
  refine ⟨_, ka, r0, r0, hpre, hrest.append_left.head, rfl, hfit, fun j => ?_⟩
  have hj : Fits w j.val := by fits [j.isLt]
  obtain ⟨_, _, kb, hkb, _, ⟨rfl, rfl⟩, hpost⟩ :=
    DetReach.of_codeExecPeak ((storeAndClear_flat (v1 := 0) hr hj hok.2).toPeak le_rfl)
      (contains_seq_right hrest)
  have hsz : pc₂ + (loadReg (σ := σ) (B := B) t_park src r0).size + 1 +
      (storeAndClear (B := B) t_park hwp dst).size =
      pc₂ + ((reduceMacro t_park hwp φ).fRand dst src).size := by
    simp [reduceMacro, compileRand, Nat.add_assoc]
  refine ⟨emb t_park (x₁.set dst j.val), kb, show ka + 1 + kb ≤ 9 by omega, ?_,
    ⟨fun i => by by_cases hi : i = dst <;> simp [Data.set, hi, hj, hok.1], hok.2⟩, rfl⟩
  simpa only [set_embWith_r0, Cslib.Program.Code.size, hsz] using hpost

private def reduceSound (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) :
    (reduceMacro (r := r) t_park hwp φ).Sound w w where
  dataRel x₁ x₂ := OkState w t_park x₁ ∧ x₂ = emb t_park x₁
  opOk _ := True
  randOk := True
  peakOk pk := 0 < r → Fits w (pk t_park + r)
  peakOk_anti hfg hg hr := (hg hr).of_le (Nat.add_le_add_right (hfg t_park) r)
  peakMap := shiftPeak r t_park
  peakMap_mono _ _ h := shiftPeak_mono h
  c := dilation
  c_pos := by decide
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := fun ⟨_, hx⟩ t => hx ▸ (embWith_frontier ..).le
  op_size_pos := fun {o} _ => (compileOp_size_bounds t_park hwp φ o).1
  op_sound := fun _ ⟨hok, hx⟩ he hpk =>
    hx ▸ (compileOp_exec hArity hpk hok le_rfl he).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨⟨eval_okState hok he, hz⟩, hp.le⟩) le_rfl
  rand_sound := fun _ =>
    (@reduceMacro_singleRand ι σ B r _ w t_park hwp φ).geomExec
  condSound := .gadget
    (fun cd x₁ x₂ => OkState w t_park x₁ ∧ x₂ = embCond t_park cd x₁)
    4 2 (by decide)
    (fun {cd _ _} ⟨hok, hx⟩ hpk =>
      hx ▸ ((loadCond_flat ((hpk (condRegs cd).1.pos).of_le (Nat.le_add_left _ _)) hok.1).toPeak
        le_rfl).mono
        (fun _ _ ⟨hz, hp⟩ => ⟨⟨hok, hz⟩, hp.le⟩) le_rfl)
    (fun ⟨_, hx⟩ => hx ▸ condOp_holds t_park _ _)
    (fun ⟨hok, hx⟩ _ =>
      hx ▸ (clearScratch_flat.toPeak le_rfl).mono
        (fun _ _ ⟨hz, hp⟩ => ⟨⟨hok, hz⟩, hp.le⟩) le_rfl)

/-- Abstract block-level simulation relation linking states of `c.program` to states of a flat
target program containing `(compileCode t_park hwp φ c).assemble pc₂` at `pc₂`. Introduce entry
pairs with `compileCodeSubprogSim_rel_entry`. -/
def CompileRel (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (c : Code σ B r) (pc₂ : ℕ) (s₁ : State ι r) (s₂ : State ι 2) : Prop :=
  (reduceSound w t_park hwp φ hArity).BlockRel c pc₂ s₁ s₂

/-- Strict (`q = 0`, `c = dilation`, `cExit = 0`) subprogram simulation of `c.program` by any flat
target program `p₂` containing `(compileCode t_park hwp φ c).assemble pc₂` at `pc₂`, with
`peakOk := fun pk => 0 < r → Fits w (pk t_park + r)` (unconditionally satisfied when `r = 0`). -/
@[expose] def compileCodeSubprogSim (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code σ B r} {p₂ : Program σ B 2} {pc₂ : ℕ}
    (hp₂ : Contains p₂ pc₂ ((compileCode t_park hwp φ c).assemble pc₂)) :
    SubprogSim w w c.program p₂ (pc₂ + (compileCode t_park hwp φ c).size) where
  Rel := CompileRel w t_park hwp φ hArity c pc₂
  peakOk pk := 0 < r → Fits w (pk t_park + r)
  peakOk_anti hfg hg hr := (hg hr).of_le (Nat.add_le_add_right (hfg t_park) r)
  peakMap := shiftPeak r t_park
  peakMap_mono _ _ h := shiftPeak_mono h
  c := dilation
  c_pos := by decide
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := by
    exact ((reduceSound w t_park hwp φ hArity).toSubprogSim hp₂
      (fun _ _ => trivial) (fun _ _ _ => trivial)).frontier_le
  det_step := by
    exact ((reduceSound w t_park hwp φ hArity).toSubprogSim hp₂
      (fun _ _ => trivial) (fun _ _ _ => trivial)).det_step
  rand_step := by
    exact ((reduceSound w t_park hwp φ hArity).toSubprogSim hp₂
      (fun _ _ => trivial) (fun _ _ _ => trivial)).rand_step
  cExit := 0
  ExitRel x₁ x₂ := OkState w t_park x₁ ∧ x₂ = emb t_park x₁
  exit_step := by
    exact ((reduceSound w t_park hwp φ hArity).toSubprogSim hp₂
      (fun _ _ => trivial) (fun _ _ _ => trivial)).exit_step

/-- Establish `CompileRel` (the entry relation of `compileCodeSubprogSim` and
`compileWithClearStepSim`) from `OkState w t_park x`. -/
theorem compileCodeSubprogSim_rel_entry (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code σ B r} {pc₂ : ℕ} {x : Data ι r} (hok : OkState w t_park x) :
    CompileRel w t_park hwp φ hArity c pc₂ ⟨0, x⟩ ⟨pc₂, emb t_park x⟩ :=
  (reduceSound w t_park hwp φ hArity).blockRel_entry ⟨hok, rfl⟩

/-- `compileCodeSubprogSim` lowers every `Instr.rand` to a single target `Instr.rand` of the same
bound between deterministic load and store-and-clear traces. -/
theorem compileCodeSubprogSim_isSingleRand (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code σ B r} {p₂ : Program σ B 2} {pc₂ : ℕ}
    (hp₂ : Contains p₂ pc₂ ((compileCode t_park hwp φ c).assemble pc₂)) :
    (compileCodeSubprogSim w t_park hwp φ hArity hp₂).IsSingleRand :=
  (reduceSound w t_park hwp φ hArity).toSubprogSim_isSingleRand hp₂
    (fun _ _ => trivial) (fun _ _ _ => trivial) (reduceMacro_singleRand w t_park hwp φ)

end Exec

/-! ## Unrolled prefix clear and prefix grow -/

/-- Clear parked prefix `[0, k)` in descending order assuming `r0 = 0`. Storing slot `0` last leaves
`r1 = 0` when `0 < k`, while `k = 0` is `.skip` and leaves `r1` unchanged. -/
@[expose] def clearPrefix (t_park : ι) (hwp : (σ t_park).canWrite = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 =>
    .seq (.seq (.op (.const r1 k)) (.op (.store t_park hwp r1 r0)))
      (clearPrefix t_park hwp k)

/-- Step cost and assembled size of `clearPrefix t_park hwp r`. -/
@[expose] def clearCost (r : ℕ) : ℕ := 2 * r

/-- The assembled size of `clearPrefix t_park hwp k` equals `clearCost k`. -/
theorem clearPrefix_size (t_park : ι) (hwp : (σ t_park).canWrite = true) (k : ℕ) :
    (clearPrefix (B := B) t_park hwp k).size = clearCost k := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp only [clearPrefix, clearCost, Cslib.Program.Code.size, ih]
    omega

/-- Compile `c` and then zero the parked register prefix `[0, r)`. -/
@[expose] def compileWithClear [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) : Code σ B 2 :=
  .seq (compileCode t_park hwp φ c) (clearPrefix t_park hwp r)

/-- `clearPrefix` does not read the CPU word width. -/
theorem clearPrefix_not_readsWidth (t_park : ι) (hwp : (σ t_park).canWrite = true) (k : ℕ) :
    ¬(clearPrefix (B := B) t_park hwp k).ReadsWidth := by
  induction k with
  | zero => simp [clearPrefix]
  | succ _ ih => simp [clearPrefix, ih, Op.ReadsWidth]

/-- `compileWithClear` does not introduce CPU-register-width reads. -/
theorem compileWithClear_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {c : Code σ B r}
    (hc : ¬c.ReadsWidth) : ¬(compileWithClear t_park hwp φ c).ReadsWidth := by
  simp [compileWithClear, compileCode_not_readsWidth t_park hwp φ hc, clearPrefix_not_readsWidth]

private def zeroBelow (k : ℕ) (x : Data ι r) : Data ι r :=
  ⟨fun j => if j.val < k then 0 else x.regs j, x.addressSpaces⟩

private theorem clearPrefix_flat [DecidableEq ι] {w : ℕ} {t_park : ι}
    {hwp : (σ t_park).canWrite = true} (hr : r ≤ 2 ^ w) :
    ∀ k, k ≤ r → ∀ (v1 : ℕ) (x : Data ι r), (k = 0 → v1 = 0) →
      FlatExec (B := B) w (clearPrefix t_park hwp k)
        (embWith t_park 0 v1 x) (emb t_park (zeroBelow k x)) (2 * k) := by
  intro k
  induction k with
  | zero =>
    intro _ v1 x hv1
    have hx0 : zeroBelow 0 x = x := Data.ext (funext fun j => by simp [zeroBelow]) rfl
    rw [hv1 rfl, hx0]
    exact FlatExec.skip
  | succ k ih =>
    intro hk v1 x _
    let jk : Fin r := ⟨k, hk⟩
    have hstep : zeroBelow k (x.set jk 0) = zeroBelow (k + 1) x := by
      refine Data.ext (funext fun j => ?_) rfl
      by_cases hjk : j = jk
      · subst hjk
        simp [Data.set, zeroBelow, jk]
      · have hne : j.val ≠ k := fun he => hjk (Fin.ext he)
        have hiff : j.val < k ↔ j.val < k + 1 := by omega
        simp [Data.set, Function.update_of_ne hjk, zeroBelow, hiff]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, ← hstep]
    exact (storeReg_flat (d := jk) (Nat.lt_of_lt_of_le hk hr) (fits_zero _)).seq
      (ih (Nat.le_of_succ_le hk) k (x.set jk 0) id)

/-- Forward `CodeExecPeak` spec for clearing the parked prefix of `emb t_park x`. Only slot indices
strictly below `r` are loaded as literals, so `r ≤ 2 ^ w` suffices (including `r = 2 ^ w`). -/
theorem clearPrefix_execPeak [DecidableEq ι] {w : ℕ} (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (hr : r ≤ 2 ^ w) (x : Data ι r) :
    CodeExecPeak (B := B) w (clearPrefix t_park hwp r) (emb t_park x)
      (fun z pk => z = embCleared t_park x ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) (clearCost r) := by
  have hzb : zeroBelow r x = Data.init x.addressSpaces :=
    Data.ext (funext fun j => ite_eq_left j.isLt) rfl
  exact ((clearPrefix_flat (B := B) (hwp := hwp) hr r le_rfl 0 x
    (fun _ => rfl)).toPeak le_rfl).mono
    (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans (congrArg (emb t_park) hzb), hpk⟩) le_rfl

private theorem clearPrefix_epilogue [DecidableEq ι] {w pc₂ : ℕ} {t_park : ι}
    {hwp : (σ t_park).canWrite = true} {φ : exactAdditive.Simulates B}
    {c : Code σ B r} {p₂ : Program σ B 2}
    (hp₂ : Contains p₂ pc₂ ((compileWithClear t_park hwp φ c).assemble pc₂))
    (hhalt : p₂[pc₂ + (compileWithClear t_park hwp φ c).size]? = some .halt)
    {y₁ : Data ι r} {y₂ : Data ι 2} (hex : OkState w t_park y₁ ∧ y₂ = emb t_park y₁)
    (hpk : 0 < r → Fits w ((y₁.addressSpaces t_park).frontier + r)) :
    ∃ fin₂, HaltsPeak w p₂ ⟨pc₂ + (compileCode t_park hwp φ c).size, y₂⟩
        (fun fin' q => fin' = fin₂ ∧ q ≤ shiftPeak r t_park fun t => (y₁.addressSpaces t).frontier)
        (clearCost r + 1) ∧
      fin₂ = Function.update y₁.addressSpaces t_park
        (prependBank (fun _ : Fin r => 0) (y₁.addressSpaces t_park)) := by
  obtain ⟨_, rfl⟩ := hex
  have hr : r ≤ 2 ^ w := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact Nat.zero_le _
    · have := hpk hpos
      exact Nat.le_of_lt (show Fits w r by fits)
  obtain ⟨_, _, k, hk, _, ⟨rfl, rfl⟩, hdr⟩ :=
    DetReach.of_codeExecPeak (clearPrefix_execPeak t_park hwp hr y₁) (contains_seq_right hp₂)
  have hhalt' : p₂[pc₂ + (compileCode t_park hwp φ c).size +
      (clearPrefix (B := B) t_park hwp r).size]? = some .halt := by
    simpa only [compileWithClear, Cslib.Program.Code.size, Nat.add_assoc] using hhalt
  obtain ⟨_, _, _, hsub, hgo⟩ := hdr.haltsPeak
  have hlast : HaltsPeak w p₂ _
      (fun f q => f = (embCleared t_park y₁).addressSpaces ∧
        q ≤ shiftPeak r t_park fun t => (y₁.addressSpaces t).frontier) 1 :=
    .halt hhalt' ⟨rfl, hdr.frontier_le_end⟩
  exact ⟨_, (hgo hlast).mono (fun _ _ ⟨_, h, heq⟩ => ⟨h.1, heq ▸ sup_le hsub h.2⟩)
    (Nat.succ_le_succ hk), rfl⟩

/-- Strict (`q = 0`, `c = dilation`, `cHalt = clearCost r + 1`) whole-program simulation of
`c.program` by any flat program `p₂` containing `(compileWithClear t_park hwp φ c).assemble pc₂` at
`pc₂` immediately followed by `Instr.halt`, with
`peakOk := fun pk => 0 < r → Fits w (pk t_park + r)` (unconditionally satisfied when `r = 0`). Upon
halting, `t_park` carries `r` zeroed prefix cells before the source bank and all other ports are
unchanged. -/
@[expose] def compileWithClearStepSim [DecidableEq ι] (w : ℕ) (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {c : Code σ B r} {p₂ : Program σ B 2} {pc₂ : ℕ}
    (hp₂ : Contains p₂ pc₂ ((compileWithClear t_park hwp φ c).assemble pc₂))
    (hhalt : p₂[pc₂ + (compileWithClear t_park hwp φ c).size]? = some .halt) :
    StepSim w w c.program p₂ :=
  let S := compileCodeSubprogSim w t_park hwp φ hArity (c := c) (p₂ := p₂) (pc₂ := pc₂)
    (by exact hp₂.append_left)
  let exitRel (fin₁ fin₂ : AddressSpaceStore ι) : Prop :=
    fin₂ = Function.update fin₁ t_park (prependBank (fun _ : Fin r => 0) (fin₁ t_park))
  { toStepSimCore := S.toStepSimCore
    cHalt := clearCost r + 1
    ExitRel := exitRel
    halt_step := fun hrel hs hok => by
      simpa only [SubprogSim.toStepSim, S, compileCodeSubprogSim, Nat.zero_add] using
        (S.toStepSim (clearCost r + 1) exitRel
          (fun hex hpk _ => clearPrefix_epilogue hp₂ hhalt hex hpk)).halt_step hrel hs hok }

/-- Zero-prologue `WrappedSim` for `(compileWithClear t_park hwp φ c).program` starting from
`⟨0, emb t_park x⟩`, with `c = dilation`, `q = 0`, `cPre = 0`, `cHalt = clearCost r + 1`, and
`peakOk := fun pk => 0 < r → Fits w (pk t_park + r)` (unconditionally satisfied when `r = 0`). -/
@[expose] def compileWithClearWrappedSim [DecidableEq ι] (w : ℕ) (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (c : Code σ B r) {x : Data ι r}
    (hok : OkState w t_park x) :
    WrappedSim w w c.program (compileWithClear t_park hwp φ c).program
      ⟨0, x⟩ ⟨0, emb t_park x⟩ :=
  (compileWithClearStepSim w t_park hwp φ hArity
    (p₂ := (compileWithClear t_park hwp φ c).program) (pc₂ := 0)
    ⟨[], [.halt], rfl, rfl⟩ (by simp [Code.program])).toWrappedSim
    (compileCodeSubprogSim_rel_entry w t_park hwp φ hArity hok)

private def growZeroAux (t_park : ι) (hg : (σ t_park).canGrow = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 => .seq (growZeroAux t_park hg k) (.op (.grow r1 t_park hg))

/-- Grow `t_park` by `k` zero-initialized cells, leaving `r0` untouched and clearing `r1` to `0`
when `k > 0`. -/
def growZeroPrefix (t_park : ι) (hg : (σ t_park).canGrow = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 => .seq (growZeroAux t_park hg (k + 1)) (.op (.const r1 0))

/-- Step cost and assembled size of `growZeroPrefix t_park hg k`. -/
@[expose] def growZeroCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

private theorem growZeroAux_size (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    (growZeroAux (B := B) t_park hg k).size = k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [growZeroAux, ih]

/-- The assembled size of `growZeroPrefix t_park hg k` equals `growZeroCost k`. -/
theorem growZeroPrefix_size (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    (growZeroPrefix (B := B) t_park hg k).size = growZeroCost k := by
  cases k with
  | zero => rfl
  | succ k => simp [growZeroPrefix, growZeroCost, growZeroAux_size]

private theorem growZeroAux_not_readsWidth (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    ¬(growZeroAux (B := B) t_park hg k).ReadsWidth := by
  induction k with
  | zero => simp [growZeroAux]
  | succ _ ih => simp [growZeroAux, ih, Op.ReadsWidth]

/-- `growZeroPrefix` does not read the CPU word width. -/
theorem growZeroPrefix_not_readsWidth (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    ¬(growZeroPrefix (B := B) t_park hg k).ReadsWidth := by
  cases k with
  | zero => simp [growZeroPrefix]
  | succ k => simp [growZeroPrefix, growZeroAux_not_readsWidth, Op.ReadsWidth]

private theorem growZeroAux_exec [DecidableEq ι] {w : ℕ} {t_park : ι}
    {hg : (σ t_park).canGrow = true} {st : AddressSpaceStore ι} :
    ∀ k, (0 < k → Fits w ((st t_park).frontier + k)) → ∃ v1',
      CodeExecPeak (B := B) w (growZeroAux t_park hg k) ⟨![0, 0], st⟩
        (fun u pk =>
          u = ⟨![0, v1'], Function.update st t_park
            ⟨(st t_park).width, (st t_park).frontier + k,
              clear (st t_park).mem (st t_park).frontier k⟩⟩ ∧
          ∀ i, pk i ≤ (u.addressSpaces i).frontier) k := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨0, .skip ⟨by simp [clear_zero], fun _ => le_rfl⟩⟩
  | succ k ih =>
    have hk' : Fits w ((st t_park).frontier + (k + 1)) := hk (Nat.succ_pos k)
    obtain ⟨vk, hih⟩ := ih fun _ => by fits
    let b := st t_park
    let bk : AddressSpace := ⟨b.width, b.frontier + k, clear b.mem b.frontier k⟩
    refine ⟨b.frontier + k, CodeExecPeak.seq_eq_le
      (y := ⟨![0, vk], Function.update st t_park bk⟩)
      (hih.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => hu ▸ hp i⟩) le_rfl) ?_⟩
    refine (CodeExecPeak.op_grow (by simpa [bk, b, Nat.add_assoc] using hk')).mono ?_ le_rfl
    rintro _ _ ⟨rfl, hpk⟩
    refine ⟨Data.ext (funext fun j => by
      fin_cases j <;> simp [Data.set, Data.setAddressSpace, bk, r1]) ?_, fun i => (hpk i).le⟩
    simp only [Data.set, Data.setAddressSpace, Function.update_self, Function.update_idem, bk, b,
      Nat.add_assoc, clear_succ]

private theorem growZeroPrefix_execPeak [DecidableEq ι] {w k : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) {st : AddressSpaceStore ι}
    (hfit : 0 < k → Fits w ((st t_park).frontier + k)) :
    CodeExecPeak (B := B) w (growZeroPrefix t_park hg k) (Data.init st)
      (fun u pk =>
        u = ⟨![0, 0], Function.update st t_park
          ⟨(st t_park).width, (st t_park).frontier + k,
            clear (st t_park).mem (st t_park).frontier k⟩⟩ ∧
        pk = shiftPeak k t_park (fun t => (st t).frontier))
      (growZeroCost k) := by
  have hinit : (Data.init st : Data ι 2) = ⟨![0, 0], st⟩ :=
    Data.ext (funext fun j => by fin_cases j <;> rfl) rfl
  cases k with
  | zero =>
    refine .skip ⟨hinit.trans (by simp [clear_zero]), funext fun i => ?_⟩
    by_cases hi : i = t_park <;> simp [shiftPeak, Data.init, hi]
  | succ k =>
    obtain ⟨v1', haux⟩ := growZeroAux_exec (B := B) (hg := hg) (st := st) (k + 1) hfit
    let bk' : AddressSpace :=
      ⟨(st t_park).width, (st t_park).frontier + (k + 1),
        clear (st t_park).mem (st t_park).frontier (k + 1)⟩
    have hc1 := (CodeExecPeak.const (σ := σ) (B := B) (d := r1)
      (x := (⟨![0, v1'], Function.update st t_park bk'⟩ : Data ι 2)) (fits_zero w)).mono
      (post₂ := fun u pk => u = ⟨![0, 0], Function.update st t_park bk'⟩ ∧
        pk = shiftPeak (k + 1) t_park (fun t => (st t).frontier))
      (fun _ _ ⟨hy, hp⟩ => ⟨hy.trans (Data.ext (funext fun j => by fin_cases j <;> rfl) rfl),
        funext fun i => (hp i).trans (by
          by_cases hi : i = t_park <;> simp [shiftPeak, bk', hi])⟩) le_rfl
    exact hinit ▸ CodeExecPeak.seq_eq_le (n₁ := k + 1) (n₂ := 1)
      (haux.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => hu ▸ hp i⟩) le_rfl) hc1

/-- `growZeroPrefix` yields `emb t_park (Data.init st)` from `Data.init st`, unconditionally when
`r = 0` and whenever `t_park` is zero-filled and `(st t_park).frontier + r` fits in `w` bits when
`0 < r`. -/
theorem growZeroPrefix_init_execPeak [DecidableEq ι] {w : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) {st : AddressSpaceStore ι}
    (hzero : 0 < r → ∀ a, (st t_park).mem a = 0)
    (hfit : 0 < r → Fits w ((st t_park).frontier + r)) :
    CodeExecPeak (B := B) w (growZeroPrefix t_park hg r) (Data.init st)
      (fun u pk => u = emb t_park (Data.init (r := r) st) ∧
        pk = shiftPeak r t_park (fun t => (st t).frontier))
      (growZeroCost r) := by
  refine (growZeroPrefix_execPeak t_park hg hfit).mono ?_ le_rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨Data.ext rfl (congrArg (Function.update st t_park) ?_), rfl⟩
  refine AddressSpace.ext rfl rfl (funext fun a => ?_)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [clear_zero, prependBank, prependMem, Data.init]
  · by_cases ha : a < r <;> simp [clear, prependBank, prependMem, Data.init, ha, hzero hr]

private theorem prependGrow_prologue [DecidableEq ι] {w : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (c : Code σ B r) (st : AddressSpaceStore ι)
    (hzero : 0 < r → ∀ a, (st t_park).mem a = 0)
    (hfit : 0 < r → Fits w ((st t_park).frontier + r))
    (hwid : w ≤ (st t_park).width) :
    let hwp := AddressSpaceMode.canWrite_of_canGrow hg
    let p₂ := (Code.seq (growZeroPrefix t_park hg r) (compileWithClear t_park hwp φ c)).program
    ∃ s₂ k, k ≤ growZeroCost r ∧
      DetReach w p₂ (shiftPeak r t_park fun t => (st t).frontier) (.init st) s₂ k ∧
      CompileRel w t_park hwp φ hArity c (growZeroPrefix (B := B) t_park hg r).size
        (.init st) s₂ := by
  intro hwp p₂
  have hfull : Contains p₂ 0
      ((Code.seq (growZeroPrefix t_park hg r) (compileWithClear t_park hwp φ c)).assemble 0) :=
    ⟨[], [.halt], rfl, rfl⟩
  obtain ⟨_, _, k, hk, _, ⟨rfl, rfl⟩, hdr⟩ :=
    DetReach.of_codeExecPeak (growZeroPrefix_init_execPeak t_park hg hzero hfit) hfull.append_left
  refine ⟨⟨(growZeroPrefix (B := B) t_park hg r).size, emb t_park (Data.init (r := r) st)⟩,
    k, hk, by simpa only [Nat.zero_add, State.init] using hdr, ?_⟩
  exact compileCodeSubprogSim_rel_entry w t_park hwp φ hArity ⟨fun _ => fits_zero w, hwid⟩

/-- Whole-call `WrappedSim` that allocates `r` zeroed parked slots via `growZeroPrefix` and then
runs `compileWithClear` from `State.init st`, with `c = dilation`, `q = 0`,
`cPre = growZeroCost r`, `cHalt = clearCost r + 1`,
`pkPre = shiftPeak r t_park (fun t => (st t).frontier)`, and
`peakOk := fun pk => 0 < r → Fits w (pk t_park + r)` (unconditionally satisfied when `r = 0`). The
`hzero` and `hfit` preconditions are guarded by `0 < r`, matching `growZeroPrefix_init_execPeak`. -/
@[expose] def prependGrowWrappedSim [DecidableEq ι] (w : ℕ) (t_park : ι)
    (hg : (σ t_park).canGrow = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (c : Code σ B r) (st : AddressSpaceStore ι)
    (hzero : 0 < r → ∀ a, (st t_park).mem a = 0)
    (hfit : 0 < r → Fits w ((st t_park).frontier + r))
    (hwid : w ≤ (st t_park).width) :
    WrappedSim w w c.program
      (Code.seq (growZeroPrefix t_park hg r)
        (compileWithClear t_park (AddressSpaceMode.canWrite_of_canGrow hg) φ c)).program
      (.init st) (.init st) where
  sim := compileWithClearStepSim w t_park (AddressSpaceMode.canWrite_of_canGrow hg) φ hArity
    (pc₂ := (growZeroPrefix (B := B) t_park hg r).size)
    (by
      simpa only [Nat.zero_add, List.nil_append, Code.program] using
        contains_seq_right (pc := 0) ⟨[], [.halt], rfl, rfl⟩)
    (by simp [Code.program])
  cPre := growZeroCost r
  pkPre := shiftPeak r t_park (fun t => (st t).frontier)
  prologue := by exact prependGrow_prologue t_park hg φ hArity c st hzero hfit hwid

/-! ## Examples -/

section Examples

open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)

private abbrev exSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private abbrev exStore (wd : ℕ) : AddressSpaceStore Unit := fun _ => .empty wd

-- Boundary witness: `r = 0, w = 0` (`Fits 0 0` holds and `clearCost 0 = 0`).
private example :
    let c : Code exSig .exact 0 := .skip
    let W := compileWithClearWrappedSim 0 () rfl exactAdditiveSimExact arity_le_two_exact c
      (x := Data.init (r := 0) (exStore 0)) ⟨fun j => j.elim0, le_rfl⟩
    W.sim.IsSingleRand ∧
      HaltsPeak 0 (compileWithClear () rfl exactAdditiveSimExact c).program
        ⟨0, emb () (Data.init (r := 0) (exStore 0))⟩
        (fun fin pk => fin = exStore 0 ∧ pk () = 0) 1 := by
  intro c W
  refine ⟨compileCodeSubprogSim_isSingleRand 0 () rfl exactAdditiveSimExact arity_le_two_exact
    (Contains.append_left (p := (compileWithClear () rfl exactAdditiveSimExact c).program)
      ⟨[], [.halt], rfl, rfl⟩), ?_⟩
  have hsrc : HaltsPeak 0 c.program ⟨0, Data.init (r := 0) (exStore 0)⟩
      (fun fin pk => fin = exStore 0 ∧ pk () = 0) (0 + 1) := .halt rfl ⟨rfl, rfl⟩
  refine (W.haltsPeak hsrc fun _ _ _ h => absurd h (Nat.lt_irrefl 0)).mono ?_ le_rfl
  rintro _ _ ⟨_, _, ⟨rfl, hp⟩, rfl, hle⟩
  refine ⟨funext fun ⟨⟩ => AddressSpace.ext rfl rfl (funext fun _ => rfl), ?_⟩
  simpa [W, compileWithClearWrappedSim, compileWithClearStepSim, compileCodeSubprogSim,
    StepSim.toWrappedSim, frontierOf, emb, prependBank, shiftPeak, hp, exStore,
    AddressSpace.empty, Data.init] using hle ()

-- Boundary witness: `r = 2 ^ w` (`w = 1, r = 2`, where `¬Fits 1 2`) for `clearPrefix_execPeak`,
-- an `r = 0` `prependGrowWrappedSim` `W.haltsPeak` transfer on `.op (.shrink () rfl)` over a
-- nonzero, non-fitting bank (`ofList 4 [7, 9]`), and a negative `peakOk` check at `w = 1, r = 1`.
private example :
    let x : Data Unit 2 := ⟨![1, 1], exStore 1⟩
    let st₀ : AddressSpaceStore Unit := fun _ => AddressSpace.ofList 4 [7, 9]
    let c₀ : Code exSig .exact 0 := .op (.shrink () rfl)
    let W₁ := prependGrowWrappedSim 1 () rfl exactAdditiveSimExact arity_le_two_exact
      (Code.skip : Code exSig .exact 1) (exStore 1) (fun _ _ => rfl) (fun _ => by decide) le_rfl
    ¬Fits 1 2 ∧
      CodeExecPeak (σ := exSig) (B := .exact) 1 (clearPrefix () rfl 2) (emb () x)
        (fun z pk => z = embCleared () x ∧ pk () = 2) 4 ∧
      HaltsPeak 1
        (Code.seq (growZeroPrefix () rfl 0)
          (compileWithClear () rfl exactAdditiveSimExact c₀)).program
        (.init st₀) (fun fin pk => (fin ()).frontier = 1 ∧ pk () ≤ 2)
        (growZeroCost 0 + dilation * 1 + (clearCost 0 + 1)) ∧
      ¬W₁.sim.peakOk (fun _ => 1) := by
  intro x st₀ c₀ W₁
  have hsrc : CodeExecPeak (σ := exSig) (B := .exact) 1 c₀ (Data.init (r := 0) st₀)
      (fun y pk => (y.addressSpaces ()).frontier = 1 ∧ pk () ≤ 2) 1 :=
    (CodeExecPeak.shrink (by decide : 1 ≤ (st₀ ()).frontier)).mono
      (fun _ _ ⟨hy, hp⟩ => ⟨by simp [hy, Data.setAddressSpace, Data.init, st₀, AddressSpace.ofList],
        by simpa [Data.init, st₀, AddressSpace.ofList] using (hp ()).le⟩) le_rfl
  let W₀ := prependGrowWrappedSim 1 () rfl exactAdditiveSimExact arity_le_two_exact c₀ st₀
    (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)
  refine ⟨by decide, (clearPrefix_execPeak (σ := exSig) (B := .exact) () rfl
    (by decide : 2 ≤ 2 ^ 1) x).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, by
      simp [hp, shiftPeak, x, exStore, AddressSpace.empty]⟩) le_rfl, ?_, ?_⟩
  · refine (W₀.haltsPeak hsrc.program_halts fun _ _ _ h => absurd h (Nat.lt_irrefl 0)).mono
      ?_ le_rfl
    rintro _ _ ⟨_, pk, ⟨y, rfl, hyf, hpk⟩, rfl, hle⟩
    refine ⟨by simp [prependBank, hyf], ?_⟩
    have h0 := hle ()
    simp only [W₀, prependGrowWrappedSim, compileWithClearStepSim, compileCodeSubprogSim,
      Pi.sup_apply, shiftPeak, ↓reduceIte, st₀, AddressSpace.ofList, Nat.add_zero] at h0
    exact h0.trans (max_le le_rfl hpk)
  · intro hok
    exact absurd (hok Nat.zero_lt_one) (by decide : ¬Fits 1 (1 + 1))

-- Non-vacuity witness: grow-store-shrink on `t_park` with `r = 3, w = 4`, exercising
-- `prependGrowWrappedSim` and `IsSingleRand` together with grow/shrink and prefix clearing.
private abbrev exCode : Code exSig .exact 3 :=
  .seq (.op (.grow 0 () rfl)) (.seq (.op (.store () rfl 0 0)) (.op (.shrink () rfl)))

private example :
    let W := prependGrowWrappedSim 4 () rfl exactAdditiveSimExact arity_le_two_exact exCode
      (exStore 4) (fun _ _ => rfl) (fun _ => by decide) le_rfl
    W.sim.IsSingleRand ∧
      HaltsPeak 4
        (Code.seq (growZeroPrefix () rfl 3)
          (compileWithClear () rfl exactAdditiveSimExact exCode)).program
        (.init (exStore 4))
        (fun fin pk => (fin ()).frontier = 3 ∧ (∀ a < 3, (fin ()).mem a = 0) ∧ pk () ≤ 4)
        (growZeroCost 3 + dilation * 3 + (clearCost 3 + 1)) := by
  intro W
  refine ⟨compileCodeSubprogSim_isSingleRand 4 () rfl exactAdditiveSimExact arity_le_two_exact
    (by
      let g : Code exSig .exact 2 := growZeroPrefix () rfl 3
      let c' := compileWithClear () rfl exactAdditiveSimExact exCode
      have h : Contains (Code.seq g c').program g.size (c'.assemble g.size) := by
        simpa only [Nat.zero_add, List.nil_append, Code.program] using
          contains_seq_right (pc := 0) ⟨[], [.halt], rfl, rfl⟩
      exact h.append_left), ?_⟩
  have hsrc : CodeExecPeak (σ := exSig) (B := .exact) 4 exCode (Data.init (r := 3) (exStore 4))
      (fun y pk => (y.addressSpaces ()).frontier = 0 ∧ pk () ≤ 1) 3 := by
    refine (CodeExecPeak.grow_seq (by decide : Fits 4 (0 + 1)) (n := 1 + 1) ?_).mono_bound le_rfl
    refine CodeExecPeak.seq_eq_same
      (CodeExecPeak.store (by simp [Data.set, Data.setAddressSpace])
        (by simp [Data.set, Data.setAddressSpace, Data.init, exStore, AddressSpace.empty]))
      (fun _ => rfl.le) ?_
    exact (CodeExecPeak.shrink (by simp [Data.set, Data.setAddressSpace])).mono
      (fun _ _ ⟨hy, hp⟩ => ⟨hy ▸ rfl, (hp ()).le⟩) le_rfl
  refine (W.haltsPeak hsrc.program_halts fun _ _ ⟨_, _, _, hpk1⟩ _ =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hpk1 3) (by decide)).mono ?_ le_rfl
  rintro _ _ ⟨_, pk, ⟨y, rfl, hyf, hpk1⟩, rfl, hle⟩
  refine ⟨by simp [prependBank, hyf],
    fun a ha => by simpa [prependBank] using prependMem_lt (fun _ : Fin 3 => 0) _ ⟨a, ha⟩, ?_⟩
  have h0 := hle ()
  simp only [W, prependGrowWrappedSim, compileWithClearStepSim, compileCodeSubprogSim,
    Pi.sup_apply, shiftPeak, ↓reduceIte, exStore, AddressSpace.empty, Nat.zero_add] at h0
  exact h0.trans (max_le (by decide) (Nat.add_le_add_right hpk1 3))

end Examples

end Cslib.WordRAM.AddressSpace.RegisterReduce

end
