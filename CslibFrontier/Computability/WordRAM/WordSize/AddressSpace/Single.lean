/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Single
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Common
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Growing word-size simulation for address-space word RAMs (`w₁ ≤ w₂`)

This module compiles structured address-space programs running at uniform CPU and port width `w₁`
over `wordBasis isExact` into exact-basis programs with the same capability signature `σ` running at
uniform CPU and port width `w₂ ≥ w₁` (`0 < w₂`). Each port `t` is tightly packed starting at a
per-port anchor `baseOf t` with live target frontier `baseOf t + packedWords (src t).frontier w₁ w₂`
and `bgMem`-style preservation of cells below `baseOf t`. The target register file extends
`singleRegs r` with `k` logical-frontier slots indexed by an injection `portIdx : ι → Fin k` plus
two resize scratch lanes (matching `singleRegs r + 3` when `k = 1`).

Every flat data step (const, copy, ALU, load, and store) delegates directly to `compileOpSingle`:
stores lift through `Code.ofCode` using their `canWrite` witness, loads from possibly read-only
ports lift through `Code.ofCodeReadOnly` using `compileOpSingle_storeFree`, and register-only
operations lift port-free through `Code.ofCodeRegOnly` at `L = 0`. Growth and shrink delegate to
`WordSize.AddressSpace.growWordCode` and `shrinkWordCode`. Lowering is routed through
`CodeMacro.compileCode` with `CondLowering.direct`: `compileSingleWithRand` takes a pluggable
`Atom.rand` hook, and `compileSingle` forwards `rand` to `asSingleReg`-renamed `Atom.rand`,
yielding a strict (`q = 0`), single-`rand` `SubprogSim` certificate (`compileSingleSubprogSim`)
covering both deterministic and randomized runs.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asSingleRegs`, `asSingleEmbed`, `asSingleReg`,
  `asSingleBaseReg`, `asSingleWidthReg`, `asSingleSizeReg`, `asSingleResizeMap`,
  `asSingleStepFactor`: register layout and per-step dilation bound (`71`).
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleScratchZero`: canonical zero-scratch predicate
  preserved by every compiled atom and re-established after scratch-using atoms by a `13`-step
  port-free clearing epilogue.
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleRel`, `ASSingleSimRel`, `ASSingleBlockRel`:
  simulation invariants relating `w₁`-bounded source data and `w₂`-bounded target data across all
  ports, together with zero-scratch, unused-slot, and below-`baseOf` header framing and the abstract
  block-level relation backing `compileSingleSubprogSim`.
* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleWithRand`, `compileSingle`: structured growing
  compiler with pluggable `rand` hook and its `rand`-forwarding specialization.
* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleSubprogSim`: strict (`q = 0`, `cExit = 0`)
  `SubprogSim` certificate for `compileSingle` inside any enclosing flat program (with entry lemma
  `compileSingleSubprogSim_rel_entry`).

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleSubprogSim_isSingleRand`:
  `StepSimCore.IsSingleRand` witness for `compileSingleSubprogSim`.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Register layout, scratch clearing, and simulation relation -/

/-- Target register count for growing single-width simulation with `r` source registers and `k`
logical frontier slots plus `2` resize scratch lanes. -/
abbrev asSingleRegs (r k : ℕ) : ℕ := singleRegs r + (k + 2)

/-- Embed the `singleRegs r` window of `Compile.Single` into `asSingleRegs r k`. -/
abbrev asSingleEmbed (r k : ℕ) (i : Fin (singleRegs r)) : Fin (asSingleRegs r k) :=
  Fin.castAdd (k + 2) i

/-- Physical register holding logical source register `i`. -/
abbrev asSingleReg (r k : ℕ) (i : Fin r) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleReg r i)

/-- Per-operation base-anchor scratch register inherited from `singleBaseReg`. -/
abbrev asSingleBaseReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleBaseReg r)

/-- Physical register holding logical source width `w₁`. -/
abbrev asSingleWidthReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleWidthReg r)

/-- Physical register holding the logical frontier of the `j`-th port slot. -/
abbrev asSingleSizeReg (r k : ℕ) (j : Fin k) : Fin (asSingleRegs r k) :=
  ⟨singleRegs r + j.val, Nat.add_lt_add_left (Nat.lt_add_right 2 j.isLt) _⟩

/-- Injective embedding of the twelve resize scratch lanes (the `10` single-scratch lanes plus the
two trailing lanes) into `asSingleRegs r k`. -/
abbrev asSingleResizeMap (r k : ℕ) (i : Fin 12) : Fin (asSingleRegs r k) :=
  if hi : i.val < 10 then asSingleEmbed r k (singleScratch r ⟨i.val, hi⟩)
  else if i.val = 10 then ⟨singleRegs r + k, Nat.add_lt_add_left (by omega) _⟩
  else ⟨singleRegs r + k + 1, by grind⟩

/-- Per-source-step dilation factor of the address-space growing compiler. -/
abbrev asSingleStepFactor : ℕ := 71

private theorem asSingleResizeMap_inj (r k : ℕ) : Function.Injective (asSingleResizeMap r k) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold asSingleResizeMap at hv
  split_ifs at hv <;> exact Fin.ext (by grind)

private def IsKept (r k : ℕ) (j : Fin (asSingleRegs r k)) : Prop :=
  j.val < r ∨ j.val = r + 1 ∨ (r + 12 ≤ j.val ∧ j.val < r + 12 + k)

private theorem isKept_reg (r k : ℕ) (i : Fin r) : IsKept r k (asSingleReg r k i) :=
  .inl i.isLt

private theorem isKept_width (r k : ℕ) : IsKept r k (asSingleWidthReg r k) :=
  .inr (.inl rfl)

private theorem isKept_size (r k : ℕ) (q : Fin k) : IsKept r k (asSingleSizeReg r k q) :=
  .inr (.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.isLt _⟩)

private theorem not_isKept_base (r k : ℕ) : ¬IsKept r k (asSingleBaseReg r k) := by grind [IsKept]

private theorem not_isKept_resize (r k : ℕ) (m : Fin 12) :
    ¬IsKept r k (asSingleResizeMap r k m) := by grind [IsKept]

private def asSingleScratchList (r k : ℕ) : List (Fin (asSingleRegs r k)) :=
  asSingleBaseReg r k :: List.ofFn (asSingleResizeMap r k)

/-- `asSingleBaseReg` and all twelve `asSingleResizeMap` lanes are zero in `tgt`. -/
@[expose] def ASSingleScratchZero (r k : ℕ) (tgt : AddressSpace.Data ι (asSingleRegs r k)) :
    Prop :=
  tgt.regs (asSingleBaseReg r k) = 0 ∧ ∀ m : Fin 12, tgt.regs (asSingleResizeMap r k m) = 0

private def clearASSingleScratch (r k : ℕ) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  clearListCode (asSingleScratchList r k)

/-- Simulation invariant linking `w₁`-bounded, uniformly `w₁`-wide source data `src` and
`w₂`-bounded, uniformly `w₂`-wide target data `tgt` with logical registers mirrored, `w₁` in the
width register, per-port logical frontiers in `sizeReg ∘ portIdx`, and per-port packed memory
anchored at `baseOf`. -/
structure ASSingleRel {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asSingleRegs r k)) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (asSingleWidthReg r k) = w₁
  /-- Each logical register mirrors its source word verbatim. -/
  reg_eq : ∀ i : Fin r, tgt.regs (asSingleReg r k i) = src.regs i
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (asSingleSizeReg r k (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

/-- Step-boundary simulation invariant for `compileSingleSubprogSim`, pairing `ASSingleRel` with
canonical zeroed scratch registers, framed unused `asSingleSizeReg` slots (`unusedOf`), and
preserved per-port header cells strictly below `baseOf` (`hdrOf`). -/
structure ASSingleSimRel {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asSingleRegs r k)) : Prop where
  /-- Core register, width, frontier, and packed-memory relation. -/
  rel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt
  /-- Base-anchor and resize scratch registers are zero. -/
  scratch_zero : ASSingleScratchZero r k tgt
  /-- Logical-frontier slots outside `Set.range portIdx` match `unusedOf`. -/
  unused_eq : ∀ j : Fin k, j ∉ Set.range portIdx → tgt.regs (asSingleSizeReg r k j) = unusedOf j
  /-- Target memory cells strictly below `baseOf p` match `hdrOf p`. -/
  hdr_eq : ∀ p a, a < baseOf p → (tgt.addressSpaces p).mem a = hdrOf p a

private theorem size_ne_embed {r k : ℕ} (q : Fin k) (i : Fin (singleRegs r)) :
    asSingleSizeReg r k q ≠ asSingleEmbed r k i := by grind

private def singleLayout (r k : ℕ) : ASLayout (singleRegs r) (asSingleRegs r k) k where
  embed := asSingleEmbed r k
  baseSlot := singleBaseReg r
  widthSlot := singleWidthReg r
  sizeReg := asSingleSizeReg r k
  rmap := asSingleResizeMap r k
  kept := IsKept r k
  embed_inj := Fin.castAdd_injective _ _
  size_inj _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rmap_inj := asSingleResizeMap_inj r k
  width_kept := isKept_width r k
  size_kept := isKept_size r k
  base_not_kept := not_isKept_base r k
  rmap_not_kept := not_isKept_resize r k
  size_ne_embed := size_ne_embed

private def singleRegRel (r : ℕ) (sr : Fin r → ℕ) (tr : Fin (singleRegs r) → ℕ) : Prop :=
  ∀ i : Fin r, tr (singleReg r i) = sr i

private theorem singleRegRel_congr {r k : ℕ} {sr : Fin r → ℕ} {tr₁ tr₂ : Fin (singleRegs r) → ℕ}
    (h : ∀ i, (singleLayout r k).kept ((singleLayout r k).embed i) → tr₁ i = tr₂ i)
    (hr : singleRegRel r sr tr₁) : singleRegRel r sr tr₂ :=
  fun i => (h (singleReg r i) (isKept_reg r k i)).symm.trans (hr i)

private theorem singleRel_iff {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)} :
    ASSingleRel r k w₁ w₂ portIdx baseOf src tgt ↔
      ASPortRel (singleLayout r k) (singleRegRel r) w₁ w₂ portIdx baseOf src tgt :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
   fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

private theorem asSingleRel_set_reg {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src x)
    (d : Fin r) (hv : Fits w₁ v) :
    ASSingleRel r k w₁ w₂ portIdx baseOf (src.set d v) (x.set (asSingleReg r k d) v) where
  src_bounded := hrel.src_bounded.set hv
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_width := hrel.src_width
  tgt_width := hrel.tgt_width
  width_eq := by
    rw [AddressSpace.Data.set_regs, Function.update_of_ne (by grind), hrel.width_eq]
  reg_eq i := by
    simp only [AddressSpace.Data.set_regs, Function.update_apply]
    grind [hrel.reg_eq i]
  frontier_eq := hrel.frontier_eq
  size_eq t := by
    rw [AddressSpace.Data.set_regs, Function.update_of_ne (by grind),
      AddressSpace.Data.set_addressSpaces, hrel.size_eq t]
  packed := hrel.packed

private theorem asSingleScratchZero_set_reg {r k : ℕ}
    {x : AddressSpace.Data ι (asSingleRegs r k)} (h : ASSingleScratchZero r k x)
    (d : Fin r) (v : ℕ) :
    ASSingleScratchZero r k (x.set (asSingleReg r k d) v) :=
  ⟨by rw [AddressSpace.Data.set_regs, Function.update_of_ne (by grind), h.1],
    fun m => by rw [AddressSpace.Data.set_regs, Function.update_of_ne (by grind), h.2 m]⟩

/-! ## Compiler definition -/

private def compileSingleOp (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (o : AddressSpace.Op σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  compilePortOp (singleLayout r k) (compileOpSingle isExact) (clearASSingleScratch r k)
    (fun d s => .op (.copy (asSingleReg r k d) s))
    (fun d s => .op (.copy (asSingleReg r k d) s)) portIdx baseOf o

private def singleMacro (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    CodeMacro σ (wordBasis isExact) r σ .exact (asSingleRegs r k) :=
  ⟨compileSingleOp isExact portIdx baseOf, compileRand, .direct (Cond.rename (asSingleReg r k))⟩

/-- Compile structured address-space code over `wordBasis isExact` to exact-basis target code at
wider width `w₂ ≥ w₁`, threading `Atom.rand` through `compileRand`. -/
def compileSingleWithRand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    AddressSpace.Code σ (wordBasis isExact) r → AddressSpace.Code σ .exact (asSingleRegs r k) :=
  (singleMacro isExact portIdx baseOf compileRand).compileCode

/-- Wrapper instantiating `compileSingleWithRand` by forwarding `Atom.rand` through `asSingleReg`,
matching single-word randomized simulation when `w₁ ≤ w₂` (faulting under `CodeExecPeak`). -/
@[expose] def compileSingle (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  compileSingleWithRand isExact portIdx baseOf
    (fun d s => .rand (asSingleReg r k d) (asSingleReg r k s)) c

/-- Equation lemma for `compileSingleWithRand` on `Code.skip`. -/
@[simp] theorem compileSingleWithRand_skip (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    compileSingleWithRand isExact portIdx baseOf f .skip = .skip := by
  rw [compileSingleWithRand, CodeMacro.compileCode]

/-- Equation lemma for `compileSingleWithRand` on `Code.rand`. -/
@[simp] theorem compileSingleWithRand_rand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) (d s : Fin r) :
    compileSingleWithRand isExact portIdx baseOf f (.rand d s) = f d s := by
  rw [compileSingleWithRand, CodeMacro.compileCode, singleMacro]

/-- Equation lemma for `compileSingleWithRand` on `Code.seq`. -/
@[simp] theorem compileSingleWithRand_seq (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (c₁ c₂ : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.seq c₁ c₂) =
      .seq (compileSingleWithRand isExact portIdx baseOf f c₁)
        (compileSingleWithRand isExact portIdx baseOf f c₂) := by
  rw [compileSingleWithRand, CodeMacro.compileCode]

/-- Equation lemma for `compileSingleWithRand` on `Code.branch`. -/
@[simp] theorem compileSingleWithRand_branch (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (p q : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.branch cd p q) =
      .branch (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f p)
        (compileSingleWithRand isExact portIdx baseOf f q) := by
  rw [compileSingleWithRand, CodeMacro.compileCode, singleMacro]

/-- Equation lemma for `compileSingleWithRand` on `Code.loop`. -/
@[simp] theorem compileSingleWithRand_loop (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loop cd body) =
      .loop (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand, CodeMacro.compileCode, singleMacro]

/-- Equation lemma for `compileSingleWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileSingleWithRand_loopUntil (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loopUntil cd body) =
      .loopUntil (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand, CodeMacro.compileCode, singleMacro]

/-! ## Simulation helpers and per-atom correctness -/

private theorem asSingleCond_holds {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt) (cd : Cond r) :
    (cd.rename (asSingleReg r k)).Holds ⟨tgt.regs, fun _ => 0⟩ ↔
      cd.Holds ⟨src.regs, fun _ => 0⟩ := by
  cases cd <;> simp only [Cond.rename, Cond.Holds, hrel.reg_eq]

private abbrev SSimPost {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ) :=
  SimPost w₁ w₂ portIdx baseOf (asSingleSizeReg r k) (ASSingleRel r k w₁ w₂ portIdx baseOf)
    (ASSingleScratchZero r k)

private theorem clearASSingleScratch_exec [DecidableEq ι] {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASPortRel (singleLayout r k) (singleRegRel r) w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asSingleRegs r k),
      CodeExecPeak (σ := σ) w₂ (clearASSingleScratch r k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 13 ∧
      ASSingleRel r k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      ASSingleScratchZero r k y ∧
      ∀ q : Fin k, y.regs (asSingleSizeReg r k q) = x.regs (asSingleSizeReg r k q) := by
  obtain ⟨y, hy, hyb, has, hregs⟩ :=
    clearList_exec (σ := σ) (asSingleScratchList r k) hrel.tgt_bounded
  have hkept (j : Fin (asSingleRegs r k)) (hj : IsKept r k j) : y.regs j = x.regs j :=
    hregs.2 j fun hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact not_isKept_base r k hj
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hmem'
        exact not_isKept_resize r k m hj
  exact ⟨y, by simpa [clearASSingleScratch, asSingleScratchList] using hy,
    singleRel_iff.mpr (hrel.of_kept singleRegRel_congr hyb has hkept), has,
    ⟨hregs.1 _ (List.mem_cons_self ..), fun m => hregs.1 _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨m, rfl⟩))⟩,
    fun q => hkept _ (isKept_size r k q)⟩

private theorem singleFlatOpSim {isExact : Bool} {r w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (o : WordRAM.Op (wordBasis isExact) r) :
    FlatOpSim w₁ w₂ singleStepFactor (singleBaseReg r) (singleWidthReg r) (singleRegRel r) o
      (compileOpSingle isExact o) := by
  intro _ _ _ _ _ hfit hxb hsr hbase hwidth hreg hpack hb he
  obtain ⟨yd, hyd, hryd, hym⟩ :=
    compileOpSingle_execBounded hw₂ hle hfit ⟨hxb, hsr, hbase, hwidth, hreg, hpack⟩ hb he
  exact ⟨yd, hyd, hryd.width_eq, hryd.reg_eq, hryd.packed, hym⟩

private theorem copyKept_exec [DecidableEq ι] {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {d : Fin r} {s : Fin (asSingleRegs r k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v)
    (hp : post (src.set d v) (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) (B := .exact) w₂ (.op (.copy (asSingleReg r k d) s)) tgt
      (SSimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor :=
  (hs ▸ CodeExecPeak.copy (σ := σ) (B := .exact) (w := w₂) (x := tgt)
    (d := asSingleReg r k d) (s := s)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨⟨src.set d v, _, hp, asSingleRel_set_reg hle hrel d hv,
      fun p => (hpk p).trans (hrel.frontier_eq p)⟩,
      fun h => asSingleScratchZero_set_reg h d v,
      fun j _ => Function.update_of_ne (size_ne_embed j _) _ _,
      fun _ _ _ => rfl⟩) (by decide)

private theorem compileSingleOp_exec {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {o : AddressSpace.Op σ (wordBasis isExact) r}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hS : ∀ p, max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier ≤ S_peak p)
    (he : o.eval w₁ src = some src')
    (hp : post src' (fun p =>
      max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileSingleOp isExact portIdx baseOf o) tgt
      (SSimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor :=
  compilePortOp_exec (C := 1) hpInj hw₂ (by omega) (@singleRegRel_congr r k)
    (fun fo _ => singleFlatOpSim hw₂ hle fo) (fun _ _ => compileOpSingle_storeFree trivial)
    clearASSingleScratch_exec le_rfl (by decide) (fun _ _ _ => copyKept_exec hle hrel)
    (fun d t _ _ hfitE hfitS hpush hp' => by
      have hcpy := hrel.size_eq t ▸ CodeExecPeak.copy (σ := σ) (B := .exact) (w := w₂)
        (x := tgt) (d := asSingleReg r k d) (s := asSingleSizeReg r k (portIdx t))
      exact (withClear_exec
        (growPort_exec (C := 1) hpInj (by omega) (@singleRegRel_congr r k) hcpy
          (singleRel_iff.mp (asSingleRel_set_reg hle hrel d (by fits))) rfl
          (fun q => Function.update_of_ne (size_ne_embed q _) _ _)
          hfitE (hfitS.mono hle) hpush hp')
        clearASSingleScratch_exec).mono_bound (by decide))
    hfitEnd (singleRel_iff.mp hrel) hS he hp

/-! ## Step-by-step `SubprogSim` certificate -/

private theorem singleMacro_singleRand {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ) (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (hle : w₁ ≤ w₂) :
    (singleMacro (σ := σ) isExact portIdx baseOf
      (fun d s => .rand (asSingleReg r k d) (asSingleReg r k s))).SingleRand w₁ w₂
      (ASSingleSimRel r k w₁ w₂ portIdx baseOf hdrOf unusedOf)
      (fun pk => ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂))
      (fun pk p => baseOf p + packedWords (pk p) w₁ w₂) asSingleStepFactor := by
  rintro dst src x₁ x₂ _ pc₂ ⟨hrel, hscr, hunused, hhdr⟩ hfit _ hp
  have hfr : frontierOf (⟨pc₂, x₂⟩ : AddressSpace.State ι _) ≤
      fun p => baseOf p + packedWords (x₁.addressSpaces p).frontier w₁ w₂ :=
    fun p => (hrel.frontier_eq p).le
  have hreg := hrel.reg_eq src
  exact ⟨⟨pc₂, x₂⟩, 0, asSingleReg r k dst, asSingleReg r k src, .refl hfr, hp.head,
    hreg, hreg.symm ▸ hfit.mono hle, fun j =>
      ⟨x₂.set (asSingleReg r k dst) j.val, 0, by decide, .refl hfr,
        asSingleRel_set_reg hle hrel dst (by fits),
        asSingleScratchZero_set_reg hscr dst j.val,
        fun q hq => (Function.update_of_ne (size_ne_embed q _) _ _).trans (hunused q hq),
        hhdr⟩⟩

private def singleMacroSound {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) :
    (singleMacro (σ := σ) isExact portIdx baseOf
      (fun d s => .rand (asSingleReg r k d) (asSingleReg r k s))).Sound w₁ w₂ where
  dataRel := ASSingleSimRel r k w₁ w₂ portIdx baseOf hdrOf unusedOf
  opOk _ := True
  randOk := True
  peakOk pk := ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂)
  peakOk_anti h hg p := fits_packed_mono (hg p) (h p)
  peakMap pk p := baseOf p + packedWords (pk p) w₁ w₂
  peakMap_mono _ _ h p := Nat.add_le_add_left (packedWords_mono (h p) le_rfl) _
  c := asSingleStepFactor
  c_pos := by decide
  q := 0
  q_lt_one := zero_lt_one
  frontier_le h p := (h.rel.frontier_eq p).le
  op_size_pos _ := by
    refine compilePortOp_size_pos _ _ _ _ _ _ _ (fun _ _ => ?_) _
    exact Nat.zero_lt_one
  op_sound {_ _ y₁ _} _ h he hok :=
    (compileSingleOp_exec hpInj baseOf hw₂ hle hok h.rel (fun _ => le_rfl) he
      (post := fun y pk => y = y₁ ∧ pk = _) ⟨rfl, rfl⟩).mono
      (fun _ _ ⟨⟨_, _, ⟨rfl, rfl⟩, hr, hpk⟩, hclr, hout, hbg⟩ =>
        ⟨⟨hr, hclr h.scratch_zero, fun j hj => (hout j hj).trans (h.unused_eq j hj),
          fun p a ha => (hbg p a ha).trans (h.hdr_eq p a ha)⟩, fun p => (hpk p).le⟩) le_rfl
  rand_sound _ {_ _ _ _ _ _} hrel hfit hok hp :=
    CodeMacro.SingleRand.geomExec
      (dataRel := ASSingleSimRel r k w₁ w₂ portIdx baseOf hdrOf unusedOf)
      (peakOk := fun pk => ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂))
      (peakMap := fun pk p => baseOf p + packedWords (pk p) w₁ w₂)
      (c := asSingleStepFactor)
      (fun {_ _ _ _ _ _} hr =>
        singleMacro_singleRand (σ := σ) (isExact := isExact) portIdx baseOf hdrOf unusedOf hle hr)
      hrel hfit hok hp
  condSound := .direct fun h => asSingleCond_holds h.rel _

/-- Abstract block-level simulation relation backing `compileSingleSubprogSim`; introduce entry
pairs with `compileSingleSubprogSim_rel_entry`. -/
def ASSingleBlockRel {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (code : AddressSpace.Code σ (wordBasis isExact) r) (pc₂ : ℕ)
    (s₁ : AddressSpace.State ι r) (s₂ : AddressSpace.State ι (asSingleRegs r k)) : Prop :=
  (singleMacroSound (isExact := isExact) (σ := σ) hpInj baseOf hdrOf unusedOf hw₂ hle).BlockRel
    code pc₂ s₁ s₂

/-- Strict (`q = 0`, `c = asSingleStepFactor`, `cExit = 0`) `SubprogSim` certificate for
`compileSingle` placed at any address `pc₂` of an enclosing flat program `p₂`, covering both
deterministic and randomized execution for `0 < w₂` and `w₁ ≤ w₂`. -/
@[expose] def compileSingleSubprogSim {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ pc₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {p₂ : AddressSpace.Program σ .exact (asSingleRegs r k)}
    (hp₂ : Cslib.Program.Contains p₂ pc₂
      ((compileSingle isExact portIdx baseOf code).assemble pc₂)) :
    SubprogSim w₁ w₂ code.program p₂
      (pc₂ + (compileSingle isExact portIdx baseOf code).size) where
  Rel := ASSingleBlockRel hpInj baseOf hdrOf unusedOf hw₂ hle code pc₂
  peakOk pk := ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂)
  peakOk_anti h hg p := by exact fits_packed_mono (hg p) (h p)
  peakMap pk p := baseOf p + packedWords (pk p) w₁ w₂
  peakMap_mono _ _ h p := Nat.add_le_add_left (packedWords_mono (h p) le_rfl) _
  c := asSingleStepFactor
  c_pos := by decide
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := by
    exact ((singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).frontier_le
  det_step := by
    exact ((singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).det_step
  rand_step := by
    exact ((singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).rand_step
  cExit := 0
  ExitRel := ASSingleSimRel r k w₁ w₂ portIdx baseOf hdrOf unusedOf
  exit_step := by
    exact ((singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).exit_step

/-- Establish `ASSingleBlockRel` (the `Rel` field of `compileSingleSubprogSim`) at block entry
`⟨0, x₁⟩` and `⟨pc₂, x₂⟩` from `ASSingleSimRel`. -/
theorem compileSingleSubprogSim_rel_entry {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ pc₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {x₁ : AddressSpace.Data ι r} {x₂ : AddressSpace.Data ι (asSingleRegs r k)}
    (hdata : ASSingleSimRel r k w₁ w₂ portIdx baseOf hdrOf unusedOf x₁ x₂) :
    ASSingleBlockRel hpInj baseOf hdrOf unusedOf hw₂ hle code pc₂ ⟨0, x₁⟩ ⟨pc₂, x₂⟩ :=
  (singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).blockRel_entry hdata

/-- `compileSingleSubprogSim` lowers every non-faulting `Instr.rand` to a single target
`Instr.rand` with the same bound. -/
theorem compileSingleSubprogSim_isSingleRand {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ pc₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {p₂ : AddressSpace.Program σ .exact (asSingleRegs r k)}
    (hp₂ : Cslib.Program.Contains p₂ pc₂
      ((compileSingle isExact portIdx baseOf code).assemble pc₂)) :
    (compileSingleSubprogSim hpInj baseOf hdrOf unusedOf hw₂ hle hp₂).IsSingleRand :=
  (singleMacroSound hpInj baseOf hdrOf unusedOf hw₂ hle).toSubprogSim_isSingleRand
    hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun {_ _ _ _ _ _} hr =>
      singleMacro_singleRand (σ := σ) (isExact := isExact) portIdx baseOf hdrOf unusedOf hle hr)

/-! ## Boundary and non-vacuity witness -/

section Examples

private def exSig : AddressSpaceSig Bool
  | false => .readOnly
  | true => .readWrite .full

private def exPortIdx : Bool → Fin 2
  | false => 0
  | true => 1

private def exBaseOf : Bool → ℕ
  | false => 0
  | true => 1

private def exSrc : AddressSpace.Data Bool 3 :=
  AddressSpace.Data.init fun
    | false => AddressSpace.ofList 3 [5, 6]
    | true => AddressSpace.ofList 3 []

private def exTgt : AddressSpace.Data Bool (asSingleRegs 3 2) :=
  ((AddressSpace.Data.init fun
    | false => AddressSpace.ofList 4 [5, 3]
    | true => AddressSpace.ofList 4 [15]).set
    (asSingleWidthReg 3 2) 3).set (asSingleSizeReg 3 2 0) 2

private theorem exSrc_bounded : exSrc.Bounded 3 := by
  refine AddressSpace.Data.bounded_init 3 ?_
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_bounded : exTgt.Bounded 4 := by
  refine ((AddressSpace.Data.bounded_init 4 ?_).set (by decide)).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exRel : ASSingleRel 3 2 3 4 exPortIdx exBaseOf exSrc exTgt where
  src_bounded := exSrc_bounded
  tgt_bounded := exTgt_bounded
  src_width := by rintro (_ | _) <;> rfl
  tgt_width := by rintro (_ | _) <;> rfl
  width_eq := by decide
  reg_eq := by decide
  frontier_eq := by rintro (_ | _) <;> decide
  size_eq := by rintro (_ | _) <;> decide
  packed := by
    rintro (_ | _)
    · refine ⟨fun i hi => ?_, fun a _ ha => by
          have ha' : a < 2 := ha
          interval_cases a <;> decide,
        fun bit hlo hhi => by
          have hlo' : 6 ≤ bit := hlo
          have hhi' : bit < 8 := hhi
          interval_cases bit <;> decide⟩
      rw [readWord_eq_readPacked (by decide)]
      have hi' : i < 2 := hi
      interval_cases i <;> decide
    · exact packedMem_zero (base := 1) (S := 0) (w₁ := 3) (w₂ := 4) (by decide)
        fun _ hlo hhi => by
          simp only [packedWords_zero, Nat.add_zero] at hhi
          omega

private def exCode : AddressSpace.Code exSig (wordBasis true) 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 0 false 1)) <|
  .seq (.op (.grow 1 true rfl)) <|
  .seq (.op (.store true rfl 1 0)) <|
  .seq (.op (.addressSpaceLen 1 true)) <|
  .seq (.op (.addressSpaceWidth 2 false)) <|
  .op (.shrink true rfl)

private def exPost (y : AddressSpace.Data Bool 3) (pk : Bool → ℕ) : Prop :=
  y.regs 0 = 6 ∧ y.regs 1 = 1 ∧ y.regs 2 = 3 ∧ (y.addressSpaces true).frontier = 0 ∧
    pk false ≤ 2 ∧ pk true ≤ 1

private theorem exCode_exec : CodeExecPeak 3 exCode exSrc exPost 7 := by
  unfold exCode
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) ?_ le_rfl
  refine CodeExecPeak.seq_eq_same (CodeExecPeak.const (by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same (y := (exSrc.set 1 1).set 0 6)
    (.op (y := (exSrc.set 1 1).set 0 6) rfl ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) ?_
  refine CodeExecPeak.grow_seq (by decide) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.store (show 0 < 1 by decide) (show Fits 3 6 by decide))
    (fun p => by cases p <;> exact le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.addressSpaceLen (show Fits 3 1 by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (.op (AddressSpace.Data.put_eq_some.mpr ⟨show Fits 3 3 by decide, rfl⟩)
      ⟨rfl, fun _ => max_self _⟩)
    (fun _ => le_rfl) ?_
  exact (CodeExecPeak.shrink (show 1 ≤ 1 by decide)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨rfl, rfl, rfl, rfl, (hpk false).le, (hpk true).le⟩) le_rfl

-- Non-vacuity: `k = 2` with a read-only input, a cross-boundary load of `6` (`w₁ = 3 < w₂ = 4`),
-- `grow`/`store`/`addressSpaceLen`/`addressSpaceWidth`/`shrink` on a `.full` state port, checking
-- `IsSingleRand`, bounded final store, final frontier, preserved header word at
-- `0 < baseOf true = 1`, and packed peak bounds via `compileSingleSubprogSim`.
private example :
    let p₂ := (compileSingle true exPortIdx exBaseOf exCode).program
    let hp₂ : Cslib.Program.Contains p₂ 0
      ((compileSingle true exPortIdx exBaseOf exCode).assemble 0) := ⟨[], [.halt], rfl, rfl⟩
    let S := compileSingleSubprogSim (w₁ := 3) (w₂ := 4)
      (show Function.Injective exPortIdx by decide) exBaseOf
      (fun p => (exTgt.addressSpaces p).mem) (fun _ => 0) (by decide) (by decide) hp₂
    S.IsSingleRand ∧
      HaltsPeak 4 p₂ ⟨0, exTgt⟩
        (fun fin pk => fin.Bounded ∧ (fin true).frontier = 1 ∧ (fin true).mem 0 = 15 ∧
          pk false ≤ 2 ∧ pk true ≤ 2) 498 := by
  intro p₂ hp₂ S
  have hinj : Function.Injective exPortIdx := by decide
  have hsz : ASSingleScratchZero 3 2 exTgt := ⟨by decide, fun m => by fin_cases m <;> decide⟩
  have hdata : ASSingleSimRel 3 2 3 4 exPortIdx exBaseOf
      (fun p => (exTgt.addressSpaces p).mem) (fun _ => 0) exSrc exTgt :=
    ⟨exRel, hsz, fun j hj => absurd (match j with | 0 => ⟨false, rfl⟩ | 1 => ⟨true, rfl⟩) hj,
      fun _ _ _ => rfl⟩
  refine ⟨compileSingleSubprogSim_isSingleRand hinj exBaseOf _ _ (by decide) (by decide) hp₂, ?_⟩
  refine S.haltsPeak_cont (T_cont := 1)
    (compileSingleSubprogSim_rel_entry hinj exBaseOf _ _ (by decide) (by decide) hdata)
    exCode_exec.program_halts (fun _ _ ⟨_, _, _, _, h₁⟩ p => by
      obtain ⟨_, _, hf, ht⟩ := h₁
      cases p
      · exact fits_packed_mono (by decide : Fits 4 (0 + packedWords 2 3 4)) hf
      · exact fits_packed_mono (by decide : Fits 4 (1 + packedWords 1 3 4)) ht) ?_
  rintro _ _ pk₁ _ ⟨_, has, _, _, hrest⟩ hex _ hend hsub
  obtain ⟨_, hyf, hf, ht⟩ := hrest
  have hpf : S.peakMap pk₁ false ≤ 2 :=
    (Nat.add_le_add_left (packedWords_mono (w₁ := 3) (w₂ := 4) hf le_rfl) 0).trans (by decide)
  have hpt : S.peakMap pk₁ true ≤ 2 :=
    (Nat.add_le_add_left (packedWords_mono (w₁ := 3) (w₂ := 4) ht le_rfl) 1).trans (by decide)
  exact .halt (by simp [p₂, AddressSpace.Code.program])
    ⟨hex.rel.tgt_bounded.2,
      (hex.rel.frontier_eq true).trans (by simp [exBaseOf, ← has, hyf]),
      hex.hdr_eq true 0 (by decide),
      max_le ((hsub false).trans hpf) ((hend false).trans ((hsub false).trans hpf)),
      max_le ((hsub true).trans hpt) ((hend true).trans ((hsub true).trans hpt))⟩

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
