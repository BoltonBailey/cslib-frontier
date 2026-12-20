/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.MultiBase
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Common
import CslibFrontier.Computability.WordRAM.WordSize.Compile.Multi
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith

/-!
# Multi-limb word-size simulation for address-space word RAMs (`w₁ ≤ C * w₂`)

This module compiles structured address-space programs running at uniform CPU and port width `w₁`
over `wordBasis isExact` into exact-basis programs with the same capability signature `σ` running at
uniform CPU and port width `w₂ ≥ 2` with `w₁ ≤ C * w₂`. Source registers are encoded as `d = 3 * C`
little-endian half-word (`Multiword.radix w₂`) limbs, and each port `t` is tightly packed starting
at a compile-time anchor `baseOf t` with live target frontier
`baseOf t + packedWords (src t).frontier w₁ w₂` and preservation of cells below `baseOf t`. The
target register file extends `multiRegs r d` with `k` logical-frontier slots indexed by an injection
`portIdx : ι → Fin k`; the twelve resize scratch lanes reuse the head of `multiScratchCount d`.

Every flat data step (const, copy, ALU, load, and store) delegates to `compileOpMulti`: stores lift
through `Code.ofCode` using their `canWrite` witness, loads from possibly read-only ports lift
through `Code.ofCodeReadOnly` using `compileOpMulti_load_storeFree`, and register-only operations
lift port-free through `Code.ofCodeRegOnly` at `L = 0`. Control flow evaluates multi-limb guards
with `asMultiCondClean` (whose `compileCondMulti` pass already leaves a canonical `{0, 1}` flag),
zeroing working scratch and the base register at loop headers and clearing flags at bodies and
exits. Growth and shrink delegate to `WordSize.AddressSpace.growWordCode` and `shrinkWordCode`; the
grown index together with `addressSpaceLen` and `addressSpaceWidth` are expanded into destination
limbs by `splitWordCode` and `copyFromScratch`. Lowering is routed through `CodeMacro.compileCode`
with `CondLowering.gadget` (`multiMacro`), and `multiMacroSound` proves the shared `CodeMacro.Sound`
certificate parameterized by the `Atom.rand` gadget and its `(c, q)` `GeomExec` specification.
`compileMulti` installs a placeholder `rand` (faulting under `CodeExecPeak`) and obtains a strict
(`q = 0`) deterministic `SubprogSim` certificate (`compileMultiSubprogSim`) via
`CodeMacro.Sound.toSubprogSimDet`, allowing unreached `Atom.rand` nodes in untaken branches.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asMultiRegs`, `asMultiEmbed`, `asMultiLimb`,
  `asMultiBaseReg`, `asMultiWidthReg`, `asMultiCondReg`, `asMultiOneReg`, `asMultiScratch`,
  `asMultiSizeReg`, `asMultiFlag`: register layout and loop-header flag test.
* `Cslib.WordRAM.WordSize.AddressSpace.asMaxConstBits`, `asMultiStepFactor`: compile-time literal
  bit-length bound and per-step dilation.
* `Cslib.WordRAM.WordSize.AddressSpace.ASMultiWorkZero`, `ASMultiScratchZero`, `clearASMultiFlags`,
  `clearASMultiAll`, `asMultiCondClean`: canonical scratch predicates, clearing epilogues, and
  normalized guard evaluation.
* `Cslib.WordRAM.WordSize.AddressSpace.ASMultiRel`, `ASMultiSimRel`: multi-limb simulation
  invariants relating `w₁`-bounded source data and `w₂`-bounded target data across all ports, with
  zero-scratch, unused-slot, and below-`baseOf` header framing.
* `Cslib.WordRAM.WordSize.AddressSpace.compileMultiOp`, `multiMacro`, `compileMultiWithRand`,
  `compileMulti`: per-operation gadget, shared `CodeMacro`, structured multi-limb compiler with
  pluggable `rand` hook, and its deterministic specialization.
* `Cslib.WordRAM.WordSize.AddressSpace.multiMacroSound`, `compileMultiSubprogSim`: shared
  `CodeMacro.Sound` certificate parameterized by `fRand` and `(c, q)`, and the deterministic
  `SubprogSim` certificate for `compileMulti`.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.toMultiRelZero`, `asMultiRel_of_regZero`: restriction to and
  reconstruction from the embedded `multiRegs r d` window for register-only updates.
* `Cslib.WordRAM.WordSize.AddressSpace.clearASMultiFlags_execPeak`, `clearASMultiAll_execPeak`,
  `asMultiCondClean_execPeak`: scratch-clearing and guard-evaluation `CodeExecPeak` lemmas.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open scoped ENNReal
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword (radix value Bounded)
open Cslib.WordRAM.Multiword.Exact (divModSteps)

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Register layout, step factor, and simulation relation -/

/-- Target register count for multi-limb simulation with `r` source registers of `d` limbs each and
`k` logical frontier slots. -/
abbrev asMultiRegs (r d k : ℕ) : ℕ := multiRegs r d + k

/-- Embed the `multiRegs r d` window of `Compile.MultiBase` into `asMultiRegs r d k`. -/
abbrev asMultiEmbed (r d k : ℕ) (i : Fin (multiRegs r d)) : Fin (asMultiRegs r d k) :=
  Fin.castAdd k i

/-- Physical register holding limb `l` of logical source register `i`. -/
abbrev asMultiLimb (r d k : ℕ) (i : Fin r) (l : Fin d) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiLimb r d i l)

/-- Per-operation base-anchor scratch register inherited from `multiBaseReg`. -/
abbrev asMultiBaseReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiBaseReg r d)

/-- Physical register holding logical source width `w₁`. -/
abbrev asMultiWidthReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiWidthReg r d)

/-- Physical register holding the Boolean guard flag. -/
abbrev asMultiCondReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiCondReg r d)

/-- Physical register holding `1` alongside `asMultiCondReg` at compiled branch/loop guards. -/
abbrev asMultiOneReg (r d k : ℕ) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiOneReg r d)

/-- Working scratch window of `multiScratchCount d` registers. -/
abbrev asMultiScratch (r d k : ℕ) (m : Fin (multiScratchCount d)) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (multiScratch r d m)

/-- Physical register holding the logical frontier of the `j`-th port slot. -/
abbrev asMultiSizeReg (r d k : ℕ) (j : Fin k) : Fin (asMultiRegs r d k) :=
  Fin.natAdd (multiRegs r d) j

private abbrev asMultiResizeMap (r d k : ℕ) (i : Fin 12) : Fin (asMultiRegs r d k) :=
  asMultiEmbed r d k (scratchEmbed r d 12 (by omega) i)

/-- Flag-equality test `asMultiCondReg = asMultiOneReg` guarding compiled branches and loops. -/
abbrev asMultiFlag (r d k : ℕ) : Cond (asMultiRegs r d k) :=
  .eq (asMultiCondReg r d k) (asMultiOneReg r d k)

/-- Maximum `Nat.log 2 v + 1` over `Op.const _ v` atoms in an address-space program (`0` when no
constant atom is present). -/
@[expose] def asMaxConstBits {B : Basis} {r : ℕ} : AddressSpace.Code σ B r → ℕ
  | Cslib.Program.Code.skip => 0
  | Cslib.Program.Code.op a =>
    match a with
    | .op (.const _ v) => Nat.log 2 v + 1
    | _ => 0
  | Cslib.Program.Code.seq c₁ c₂ | Cslib.Program.Code.branch _ c₁ c₂ =>
    max (asMaxConstBits c₁) (asMaxConstBits c₂)
  | Cslib.Program.Code.loop _ body | Cslib.Program.Code.loopUntil _ body => asMaxConstBits body

/-- Every data operation occurring in `c.ops` has literal bit length at most `asMaxConstBits c`. -/
theorem asMaxConstBits_op_le_of_mem {B : Basis} {r : ℕ} {c : AddressSpace.Code σ B r}
    {o : AddressSpace.Op σ B r} (ho : Atom.op o ∈ c.ops) :
    asMaxConstBits (AddressSpace.Code.op o) ≤ asMaxConstBits c := by
  induction c with
  | skip => simp at ho
  | op a =>
    simp only [Cslib.Program.Code.ops, List.mem_singleton] at ho
    cases ho
    exact le_rfl
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    simp only [Cslib.Program.Code.ops, List.mem_append] at ho
    exact ho.elim (fun h => (ih₁ h).trans (le_max_left _ _))
      (fun h => (ih₂ h).trans (le_max_right _ _))
  | loop _ _ ih | loopUntil _ _ ih => exact ih ho

/-- Per-source-step dilation factor of the address-space multi-limb compiler (`d = 3 * C`),
including the per-op base-anchor `const` and `7 * d + 17`-step scratch and flag clear. -/
@[expose] def asMultiStepFactor (C maxBits : ℕ) : ℕ :=
  multiStepFactor C maxBits + (7 * (3 * C) + 18)

private theorem asMultiEmbed_inj (r d k : ℕ) : Function.Injective (asMultiEmbed r d k) :=
  Fin.castAdd_injective _ _

private theorem asMultiResizeMap_inj (r d k : ℕ) :
    Function.Injective (asMultiResizeMap r d k) :=
  (asMultiEmbed_inj r d k).comp (scratchEmbed_injective r d 12 (by omega))

private def IsKept (r d k : ℕ) (j : Fin (asMultiRegs r d k)) : Prop :=
  j.val < r * d ∨ j.val = r * d + 1 ∨ multiRegs r d ≤ j.val

private theorem isKept_limb (r d k : ℕ) (i : Fin r) (l : Fin d) :
    IsKept r d k (asMultiLimb r d k i l) :=
  .inl (multiLimb_lt r d i l)

private theorem isKept_width (r d k : ℕ) : IsKept r d k (asMultiWidthReg r d k) :=
  .inr (.inl rfl)

private theorem isKept_size (r d k : ℕ) (q : Fin k) : IsKept r d k (asMultiSizeReg r d k q) :=
  .inr (.inr (Nat.le_add_right _ _))

private theorem not_isKept_base (r d k : ℕ) : ¬IsKept r d k (asMultiBaseReg r d k) := by
  grind [IsKept]

private theorem not_isKept_cond (r d k : ℕ) : ¬IsKept r d k (asMultiCondReg r d k) := by
  grind [IsKept]

private theorem not_isKept_one (r d k : ℕ) : ¬IsKept r d k (asMultiOneReg r d k) := by
  grind [IsKept]

private theorem not_isKept_scratch (r d k : ℕ) (m : Fin (multiScratchCount d)) :
    ¬IsKept r d k (asMultiScratch r d k m) := by grind [IsKept]

private theorem not_isKept_resize (r d k : ℕ) (m : Fin 12) :
    ¬IsKept r d k (asMultiResizeMap r d k m) := by grind [IsKept]

private def asMultiWorkList (r d k : ℕ) : List (Fin (asMultiRegs r d k)) :=
  asMultiBaseReg r d k :: List.ofFn (asMultiScratch r d k)

/-- `asMultiBaseReg` and all `multiScratchCount d` working scratch registers are zero (leaving
`asMultiCondReg` and `asMultiOneReg` unconstrained). -/
@[expose] def ASMultiWorkZero (r d k : ℕ) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) :
    Prop :=
  tgt.regs (asMultiBaseReg r d k) = 0 ∧
    ∀ m : Fin (multiScratchCount d), tgt.regs (asMultiScratch r d k m) = 0

/-- Both flag registers, `asMultiBaseReg`, and all working scratch registers are zero. -/
@[expose] def ASMultiScratchZero (r d k : ℕ) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) :
    Prop :=
  tgt.regs (asMultiCondReg r d k) = 0 ∧ tgt.regs (asMultiOneReg r d k) = 0 ∧
    ASMultiWorkZero r d k tgt

/-- Port-free code zeroing `asMultiCondReg` and `asMultiOneReg` (`2` steps). -/
def clearASMultiFlags (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  clearListCode [asMultiCondReg r d k, asMultiOneReg r d k]

private def clearASMultiScratch (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  clearListCode (asMultiWorkList r d k)

/-- Port-free code zeroing both flags, `asMultiBaseReg`, and all working scratch registers
(`7 * d + 17` steps). -/
def clearASMultiAll (r d k : ℕ) : AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (clearASMultiFlags r d k) (clearASMultiScratch r d k)

/-- Evaluate `cd` via `compileCondMulti` (writing a canonical `0`/`1` into `asMultiCondReg` with
`asMultiOneReg = 1`) and wipe `asMultiBaseReg` and working scratch (`13 * d + 20` steps). -/
def asMultiCondClean (r d k : ℕ) (cd : Cond r) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq ((AddressSpace.Code.ofCodeRegOnly (compileCondMulti r d cd)).rename (asMultiEmbed r d k))
    (clearASMultiScratch r d k)

/-- Multi-limb simulation invariant linking `w₁`-bounded, uniformly `w₁`-wide source data `src` and
`w₂`-bounded, uniformly `w₂`-wide target data `tgt` with `d` bounded little-endian `radix w₂` limbs
per source register, `w₁` in the width register, per-port logical frontiers in `sizeReg ∘ portIdx`,
and per-port packed memory anchored at `baseOf`. Base, flag, and scratch registers are unconstrained
beyond `tgt_bounded`. Together, `tgt_bounded` and `width_eq` entail `Fits w₂ w₁` (`w₁ < 2 ^ w₂`). -/
structure ASMultiRel {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (asMultiWidthReg r d k) = w₁
  /-- Every limb of every logical register is strictly below `radix w₂`. -/
  limbs_bounded : ∀ (i : Fin r) (l : Fin d), tgt.regs (asMultiLimb r d k i l) < radix w₂
  /-- Each logical register's `d` limbs reconstruct `src.regs i` in base `radix w₂`. -/
  reg_eq : ∀ i : Fin r,
    Nat.ofDigits (radix w₂) (List.ofFn fun l : Fin d => tgt.regs (asMultiLimb r d k i l)) =
      src.regs i
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (asMultiSizeReg r d k (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

/-- Step-boundary simulation invariant for `multiMacroSound` and `compileMultiSubprogSim`, pairing
`ASMultiRel` with canonical zeroed flags and scratch registers, framed unused `asMultiSizeReg` slots
(`unusedOf`), and preserved per-port header cells strictly below `baseOf` (`hdrOf`). -/
structure ASMultiSimRel {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asMultiRegs r d k)) : Prop where
  /-- Core multi-limb register, width, frontier, and packed-memory relation. -/
  rel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt
  /-- Flag, base-anchor, and working scratch registers are zero. -/
  scratch_zero : ASMultiScratchZero r d k tgt
  /-- Logical-frontier slots outside `Set.range portIdx` match `unusedOf`. -/
  unused_eq : ∀ j : Fin k, j ∉ Set.range portIdx → tgt.regs (asMultiSizeReg r d k j) = unusedOf j
  /-- Target memory cells strictly below `baseOf p` match `hdrOf p`. -/
  hdr_eq : ∀ p a, a < baseOf p → (tgt.addressSpaces p).mem a = hdrOf p a

private def multiLayout (r d k : ℕ) : ASLayout (multiRegs r d) (asMultiRegs r d k) k where
  embed := asMultiEmbed r d k
  baseSlot := multiBaseReg r d
  widthSlot := multiWidthReg r d
  sizeReg := asMultiSizeReg r d k
  rmap := asMultiResizeMap r d k
  kept := IsKept r d k
  embed_inj := asMultiEmbed_inj r d k
  size_inj := Fin.natAdd_injective _ _
  rmap_inj := asMultiResizeMap_inj r d k
  width_kept := isKept_width r d k
  size_kept := isKept_size r d k
  base_not_kept := not_isKept_base r d k
  rmap_not_kept := not_isKept_resize r d k
  size_ne_embed q i := (Fin.castAdd_ne_natAdd i q).symm

private def multiRegRel (r d w₂ : ℕ) (sr : Fin r → ℕ) (tr : Fin (multiRegs r d) → ℕ) : Prop :=
  (∀ (i : Fin r) (l : Fin d), tr (multiLimb r d i l) < radix w₂) ∧
    ∀ i : Fin r,
      Nat.ofDigits (radix w₂) (List.ofFn fun l : Fin d => tr (multiLimb r d i l)) = sr i

private theorem multiRegRel_congr {r d k w₂ : ℕ} {sr : Fin r → ℕ}
    {tr₁ tr₂ : Fin (multiRegs r d) → ℕ}
    (h : ∀ i, (multiLayout r d k).kept ((multiLayout r d k).embed i) → tr₁ i = tr₂ i)
    (hr : multiRegRel r d w₂ sr tr₁) : multiRegRel r d w₂ sr tr₂ :=
  ⟨fun i l => h (multiLimb r d i l) (isKept_limb r d k i l) ▸ hr.1 i l,
   fun i => by
     simp only [← h (multiLimb r d i _) (isKept_limb r d k i _)]
     exact hr.2 i⟩

private theorem multiRel_iff {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r d k)} :
    ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt ↔
      ASPortRel (multiLayout r d k) (multiRegRel r d w₂) w₁ w₂ portIdx baseOf src tgt :=
  ⟨fun ⟨a, b, c, e, f, g, h, i, j, l⟩ => ⟨a, b, c, e, f, ⟨g, h⟩, i, j, l⟩,
   fun ⟨a, b, c, e, f, ⟨g, h⟩, i, j, l⟩ => ⟨a, b, c, e, f, g, h, i, j, l⟩⟩

private theorem mkMultiRel {r d base S w₁ w₂ : ℕ} {srcF : WordRAM.Data r}
    {x : WordRAM.Data (multiRegs r d)} (hxb : x.Bounded w₂) (hsr : ∀ i, Fits w₁ (srcF.regs i))
    (hbase : x.regs (multiBaseReg r d) = base) (hwidth : x.regs (multiWidthReg r d) = w₁)
    (hreg : multiRegRel r d w₂ srcF.regs x.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem x.mem) :
    MultiRel r d base S w₁ w₂ srcF x where
  tgt_bounded := hxb
  src_regs_lt := hsr
  base_eq := hbase
  width_eq := hwidth
  limbs_bounded i _ ha := by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    exact hreg.1 i l
  reg_eq i := by
    simpa only [value, multiLimbList, List.map_ofFn, Function.comp_def] using hreg.2 i
  packed := hpack

/-- Restrict `ASMultiRel` to the `multiRegs r d` window over an empty (`S = 0`) zeroed flat memory,
keeping `x.regs (asMultiBaseReg r d k)` as the base anchor. -/
theorem toMultiRelZero {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    MultiRel r d (x.regs (asMultiBaseReg r d k)) 0 w₁ w₂ ⟨src.regs, fun _ => 0⟩
      ⟨x.regs ∘ asMultiEmbed r d k, fun _ => 0⟩ :=
  mkMultiRel ⟨(hrel.tgt_bounded.comap _).1, fun _ => fits_zero w₂⟩ hrel.src_bounded.1 rfl
    hrel.width_eq ⟨hrel.limbs_bounded, hrel.reg_eq⟩
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => Nat.two_pow_pos _,
      fun _ _ hhi => by simp [packedWords_zero] at hhi⟩

private theorem multiRegRel_of_multiRel {r d base S w₁ w₂ : ℕ} {srcF : WordRAM.Data r}
    {yd : WordRAM.Data (multiRegs r d)} (hryd : MultiRel r d base S w₁ w₂ srcF yd) :
    multiRegRel r d w₂ srcF.regs yd.regs :=
  ⟨fun i l => hryd.limbs_bounded i _ (List.mem_ofFn.mpr ⟨l, rfl⟩),
   fun i => by
     simpa only [value, multiLimbList, List.map_ofFn, Function.comp_def] using hryd.reg_eq i⟩

/-! ## Compiler definition -/

private def storeWordToLimbs (r d : ℕ) (dst : Fin r) : WordRAM.Code .exact (multiRegs r d) :=
  .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega)))
    (copyFromScratch r d 5 (by omega) dst)

private def storeKeptToLimbs {r d k : ℕ} (dst : Fin r) (s : Fin (asMultiRegs r d k)) :
    AddressSpace.Code σ .exact (asMultiRegs r d k) :=
  .seq (.op (.copy (asMultiResizeMap r d k 4) s))
    ((AddressSpace.Code.ofCodeRegOnly (storeWordToLimbs r d dst)).rename (asMultiEmbed r d k))

/-- Compile a single `AddressSpace.Op` over `wordBasis isExact` onto the multi-limb exact-basis
layout (`3 * C` digits per source register), clearing flags and scratch afterward. -/
def compileMultiOp (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (o : AddressSpace.Op σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  compilePortOp (multiLayout r (3 * C) k) (compileOpMulti isExact C)
    (clearASMultiAll r (3 * C) k)
    (fun dst s => .seq (storeKeptToLimbs dst s) (clearASMultiAll r (3 * C) k))
    storeKeptToLimbs portIdx baseOf o

/-- Shared `CodeMacro` lowering `wordBasis isExact` onto the multi-limb exact-basis layout (`3 * C`
digits per source register) with caller-supplied `fRand` and `asMultiCondClean` / `asMultiFlag` /
`clearASMultiFlags` condition lowering. -/
@[expose] def multiMacro (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (fRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) :
    CodeMacro σ (wordBasis isExact) r σ .exact (asMultiRegs r (3 * C) k) :=
  ⟨compileMultiOp isExact C portIdx baseOf, fRand,
    .gadget (asMultiCondClean r (3 * C) k) (fun _ => asMultiFlag r (3 * C) k)
      (clearASMultiFlags r (3 * C) k)⟩

/-- Compile structured address-space code over `wordBasis isExact` onto the multi-limb exact-basis
target (`3 * C` digits per source register, valid for `2 ≤ w₂` and `w₁ ≤ C * w₂`), clearing scratch
and flags and threading `Atom.rand` through `compileRand`. -/
@[expose] def compileMultiWithRand (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) :
    AddressSpace.Code σ (wordBasis isExact) r →
      AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  (multiMacro isExact C portIdx baseOf compileRand).compileCode

/-- Deterministic specialization of `compileMultiWithRand`, emitting a target `rand` placeholder on
`Atom.rand` as `compileCodeMulti` does (faulting under `CodeExecPeak`). -/
@[expose] def compileMulti (isExact : Bool) (C : ℕ) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k) :=
  let z : Fin (asMultiRegs r (3 * C) k) := ⟨0, by grind⟩
  compileMultiWithRand isExact C portIdx baseOf (fun _ _ => .rand z z) c

/-- Equation lemma for `compileMultiWithRand` on `Code.skip`. -/
@[simp] theorem compileMultiWithRand_skip (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) :
    compileMultiWithRand isExact C portIdx baseOf f .skip = .skip := rfl

/-- Equation lemma for `compileMultiWithRand` on `Code.rand`. -/
@[simp] theorem compileMultiWithRand_rand (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k)) (dst s : Fin r) :
    compileMultiWithRand isExact C portIdx baseOf f (.rand dst s) = f dst s := rfl

/-- Equation lemma for `compileMultiWithRand` on `Code.seq`. -/
@[simp] theorem compileMultiWithRand_seq (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (c₁ c₂ : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.seq c₁ c₂) =
      .seq (compileMultiWithRand isExact C portIdx baseOf f c₁)
        (compileMultiWithRand isExact C portIdx baseOf f c₂) := rfl

/-- Equation lemma for `compileMultiWithRand` on `Code.branch`. -/
@[simp] theorem compileMultiWithRand_branch (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (p q : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.branch cd p q) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.branch (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (compileMultiWithRand isExact C portIdx baseOf f p))
          (.seq (clearASMultiFlags r (3 * C) k)
            (compileMultiWithRand isExact C portIdx baseOf f q))) := rfl

/-- Equation lemma for `compileMultiWithRand` on `Code.loop`. -/
@[simp] theorem compileMultiWithRand_loop (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.loop cd body) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.seq (.loop (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (.seq (compileMultiWithRand isExact C portIdx baseOf f body)
              (asMultiCondClean r (3 * C) k cd))))
          (clearASMultiFlags r (3 * C) k)) := rfl

/-- Equation lemma for `compileMultiWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileMultiWithRand_loopUntil (isExact : Bool) (C : ℕ) {r k : ℕ}
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileMultiWithRand isExact C portIdx baseOf f (.loopUntil cd body) =
      .seq (asMultiCondClean r (3 * C) k cd)
        (.seq (.loopUntil (asMultiFlag r (3 * C) k)
          (.seq (clearASMultiFlags r (3 * C) k)
            (.seq (compileMultiWithRand isExact C portIdx baseOf f body)
              (asMultiCondClean r (3 * C) k cd))))
          (clearASMultiFlags r (3 * C) k)) := rfl

/-! ## Clearing, condition cleaning, and lifting helpers -/

/-- `clearASMultiFlags` zeroes both flag registers in `2` steps, preserving `ASMultiRel`, address
spaces, all `sizeReg` slots, and upgrading `ASMultiWorkZero` to `ASMultiScratchZero`. -/
theorem clearASMultiFlags_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (clearASMultiFlags r d k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      y.regs (asMultiCondReg r d k) = 0 ∧ y.regs (asMultiOneReg r d k) = 0 ∧
      (ASMultiWorkZero r d k x → ASMultiScratchZero r d k y) ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  let ds : List (Fin (asMultiRegs r d k)) := [asMultiCondReg r d k, asMultiOneReg r d k]
  obtain ⟨y, hy, hyb, has, hregs⟩ := clearList_exec (σ := σ) ds hrel.tgt_bounded
  have hkept (j : Fin (asMultiRegs r d k)) (hj : IsKept r d k j) : y.regs j = x.regs j :=
    hregs.2 j fun hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact not_isKept_cond r d k hj
      · rcases List.mem_singleton.mp hq' with rfl
        exact not_isKept_one r d k hj
  have hc0 : y.regs (asMultiCondReg r d k) = 0 := hregs.1 _ (by simp [ds])
  have ho0 : y.regs (asMultiOneReg r d k) = 0 := hregs.1 _ (by simp [ds])
  have hout (q : Fin (asMultiRegs r d k)) (hqc : q.val ≠ r * d + 2) (hqo : q.val ≠ r * d + 3) :
      y.regs q = x.regs q :=
    hregs.2 q fun hm => by grind
  refine ⟨y, hy, multiRel_iff.mpr ((multiRel_iff.mp hrel).of_kept multiRegRel_congr hyb has hkept),
    has, hc0, ho0,
    fun ⟨hwb, hws⟩ => ⟨hc0, ho0, (hout _ (by grind) (by grind)).trans hwb,
      fun m => (hout _ (by grind) (by grind)).trans (hws m)⟩,
    fun q => hkept _ (isKept_size r d k q)⟩

private structure ClearScratchPost [DecidableEq ι] (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (src : AddressSpace.Data ι r)
    (x y : AddressSpace.Data ι (asMultiRegs r d k)) : Prop where
  exec : CodeExecPeak (σ := σ) w₂ (clearASMultiScratch r d k) x
    (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (7 * d + 15)
  rel : ASMultiRel r d k w₁ w₂ portIdx baseOf src y
  as_eq : y.addressSpaces = x.addressSpaces
  work_zero : ASMultiWorkZero r d k y
  cond_eq : y.regs (asMultiCondReg r d k) = x.regs (asMultiCondReg r d k)
  one_eq : y.regs (asMultiOneReg r d k) = x.regs (asMultiOneReg r d k)
  size_eq : ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q)

private theorem clearASMultiScratch_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      ClearScratchPost (σ := σ) r d k w₁ w₂ portIdx baseOf src x y := by
  obtain ⟨y, hy, hyb, has, hregs⟩ :=
    clearList_exec (σ := σ) (asMultiWorkList r d k) hrel.tgt_bounded
  have hkept (j : Fin (asMultiRegs r d k)) (hj : IsKept r d k j) : y.regs j = x.regs j :=
    hregs.2 j fun hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact not_isKept_base r d k hj
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hq'
        exact not_isKept_scratch r d k m hj
  have hkeep (q : Fin (asMultiRegs r d k)) (h1 : r * d < q.val) (h2 : q.val < r * d + 4) :
      y.regs q = x.regs q :=
    hregs.2 q fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · grind
      · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hm'
        grind
  refine ⟨y, hy.mono_bound (by simp [asMultiWorkList, multiScratchCount]),
    multiRel_iff.mpr ((multiRel_iff.mp hrel).of_kept multiRegRel_congr hyb has hkept),
    has,
    ⟨hregs.1 _ (List.mem_cons_self ..), fun m => hregs.1 _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨m, rfl⟩))⟩,
    hkeep _ (by grind) (by grind), hkeep _ (by grind) (by grind),
    fun q => hkept _ (isKept_size r d k q)⟩

/-- `clearASMultiAll` zeroes both flags, `asMultiBaseReg`, and all working scratch registers in
`7 * d + 17` steps, preserving `ASMultiRel`, address spaces, and all `sizeReg` slots. -/
theorem clearASMultiAll_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (clearASMultiAll r d k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (7 * d + 17) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      ASMultiScratchZero r d k y ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  obtain ⟨u, hu, hru, huas, huf⟩ := clearASMultiFlags_execPeak (σ := σ) hrel
  obtain ⟨huc, huo, _, husz⟩ := huf
  obtain ⟨y, hy⟩ := clearASMultiScratch_execPeak (σ := σ) hru
  refine ⟨y, (CodeExecPeak.seq_eq_same hu (fun p => by rw [huas])
    (hy.exec.mono (fun _ pk ⟨hz, hp⟩ => ⟨hz, fun p => (hp p).trans (by rw [huas])⟩)
      le_rfl)).mono_bound (by omega),
    hy.rel, hy.as_eq.trans huas, ⟨hy.cond_eq.trans huc, hy.one_eq.trans huo, hy.work_zero⟩,
    fun q => (hy.size_eq q).trans (husz q)⟩

private theorem liftRegZero_exec [DecidableEq ι] {r d k w₂ T : ℕ}
    {code : WordRAM.Code .exact (multiRegs r d)}
    {x : AddressSpace.Data ι (asMultiRegs r d k)} {yd : WordRAM.Data (multiRegs r d)}
    (h : ExecBounded w₂ 0 code ⟨(x.comap (asMultiEmbed r d k)).regs, fun _ => 0⟩ yd T) :
    let y : AddressSpace.Data ι (asMultiRegs r d k) :=
      (⟨yd.regs, x.addressSpaces⟩ : AddressSpace.Data ι (multiRegs r d)).extend
        (asMultiEmbed r d k) x
    CodeExecPeak (σ := σ) w₂
      ((AddressSpace.Code.ofCodeRegOnly code).rename (asMultiEmbed r d k)) x
      (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) T ∧
    y.addressSpaces = x.addressSpaces ∧
    (∀ i : Fin (multiRegs r d), y.regs (asMultiEmbed r d k i) = yd.regs i) ∧
    ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) :=
  ⟨(CodeExecPeak.of_execBounded_zero (σ := σ)
      (x := x.comap (asMultiEmbed r d k)) h).rename_eq (asMultiEmbed_inj r d k),
    rfl,
    fun i => AddressSpace.Data.extend_regs_apply (asMultiEmbed_inj r d k) _ _ i,
    fun q => AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨j, hj⟩ =>
      Fin.castAdd_ne_natAdd j q hj⟩

/-- Rebuild `ASMultiRel` after a register-only update on the embedded `multiRegs r d` window that
leaves all address spaces and `asMultiSizeReg` slots unchanged. -/
theorem asMultiRel_of_regZero {r d k base S w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r} {srcF : WordRAM.Data r}
    {x y : AddressSpace.Data ι (asMultiRegs r d k)} {yd : WordRAM.Data (multiRegs r d)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x)
    (hryd : MultiRel r d base S w₁ w₂ srcF yd)
    (has : y.addressSpaces = x.addressSpaces)
    (hin : ∀ i : Fin (multiRegs r d), y.regs (asMultiEmbed r d k i) = yd.regs i)
    (hsz : ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q)) :
    ASMultiRel r d k w₁ w₂ portIdx baseOf ⟨srcF.regs, src.addressSpaces⟩ y := by
  have ⟨hlb, hre⟩ := multiRegRel_of_multiRel hryd
  have hyb : y.Bounded w₂ :=
    ⟨Fin.addCases (fun i => hin i ▸ hryd.tgt_bounded.1 i)
        (fun q => hsz q ▸ hrel.tgt_bounded.1 (asMultiSizeReg r d k q)),
      has ▸ hrel.tgt_bounded.2⟩
  exact ⟨⟨hryd.src_regs_lt, hrel.src_bounded.2⟩, hyb, hrel.src_width,
    fun p => has ▸ hrel.tgt_width p,
    (hin _).trans hryd.width_eq, fun i l => hin (multiLimb r d i l) ▸ hlb i l,
    fun i => by simpa only [asMultiLimb, hin] using hre i,
    fun p => has ▸ hrel.frontier_eq p, fun p => (hsz _).trans (hrel.size_eq p),
    fun p => has ▸ hrel.packed p⟩

/-- `asMultiCondClean` evaluates `cd` into a canonical `0`/`1` flag in `asMultiCondReg` with
`asMultiOneReg = 1` and establishes `ASMultiWorkZero` in `13 * d + 20` steps, preserving
`ASMultiRel`, address spaces, and all `sizeReg` slots. -/
theorem asMultiCondClean_execPeak [DecidableEq ι] {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} (hw₂ : 1 ≤ w₂) (cd : Cond r) {src : AddressSpace.Data ι r}
    {x : AddressSpace.Data ι (asMultiRegs r d k)}
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src x) :
    ∃ v : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (asMultiCondClean r d k cd) x
        (fun z pk => z = v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) (13 * d + 20) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf src v ∧ v.addressSpaces = x.addressSpaces ∧
      v.regs (asMultiOneReg r d k) = 1 ∧
      v.regs (asMultiCondReg r d k) = (if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0) ∧
      ASMultiWorkZero r d k v ∧
      ∀ q : Fin k, v.regs (asMultiSizeReg r d k q) = x.regs (asMultiSizeReg r d k q) := by
  have hmrel := toMultiRelZero hrel
  obtain ⟨yd, hyd, hryd, hcond⟩ := compileCondMulti_execBounded (L := 0) hw₂ cd hmrel
  obtain ⟨_, hy1, hyle, hyiff⟩ := hcond
  obtain ⟨he1, hu₁as, hin, hu₁sz⟩ := liftRegZero_exec (σ := σ) hyd
  have hru₁ := asMultiRel_of_regZero hrel hryd hu₁as hin hu₁sz
  have hc' : yd.regs (multiCondReg r d) =
      if cd.Holds ⟨src.regs, fun _ => 0⟩ then 1 else 0 := by grind
  obtain ⟨v, hv⟩ := clearASMultiScratch_execPeak (σ := σ) hru₁
  refine ⟨v, (CodeExecPeak.seq_eq_same he1 (fun _ => le_rfl) hv.exec).mono_bound (by omega),
    hv.rel, hv.as_eq.trans hu₁as, hv.one_eq.trans ((hin _).trans hy1),
    hv.cond_eq.trans ((hin _).trans hc'), hv.work_zero,
    fun q => (hv.size_eq q).trans (hu₁sz q)⟩

private theorem flag_holds {r d k : ℕ} {u : AddressSpace.Data ι (asMultiRegs r d k)}
    {Q : Prop} [Decidable Q] (h1 : u.regs (asMultiOneReg r d k) = 1)
    (hc : u.regs (asMultiCondReg r d k) = if Q then 1 else 0) :
    (asMultiFlag r d k).Holds ⟨u.regs, fun _ => 0⟩ ↔ Q := by
  simp only [Cond.Holds, h1, hc]
  split_ifs with h <;> simp [h]

/-! ## Per-atom correctness -/

private abbrev MSimPost {ι : Type*} (r d k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ) :=
  SimPost w₁ w₂ portIdx baseOf (asMultiSizeReg r d k) (ASMultiRel r d k w₁ w₂ portIdx baseOf)
    (ASMultiScratchZero r d k)

private theorem asMultiStep_ge (C maxBits : ℕ) :
    4 * C + 13 * (3 * C) + 69 + (7 * (3 * C) + 18) ≤ asMultiStepFactor C maxBits := by
  dsimp only [asMultiStepFactor, multiStepFactor, divModSteps]
  nlinarith

private theorem multiFlatOpSim {isExact : Bool} {C r w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {o : AddressSpace.Op σ (wordBasis isExact) r}
    (hbits : asMaxConstBits (AddressSpace.Code.op o) ≤ maxBits)
    (fo : WordRAM.Op (wordBasis isExact) r) (hfo : ∀ d v, fo = .const d v → o = .const d v) :
    FlatOpSim w₁ w₂ (multiStepFactor C maxBits) (multiBaseReg r (3 * C))
      (multiWidthReg r (3 * C)) (multiRegRel r (3 * C) w₂) fo (compileOpMulti isExact C fo) := by
  have hfb : maxConstBits (.op fo) ≤ maxBits := by
    cases fo with
    | const d v =>
      cases hfo d v rfl
      exact hbits
    | _ => exact Nat.zero_le _
  intro _ _ _ _ _ hfit hxb hsr hbase hwidth hreg hpack hb he
  obtain ⟨yd, hyd, hryd, hym⟩ := compileOpMulti_execBounded hw₂ hC hfit hfb
    (mkMultiRel hxb hsr hbase hwidth hreg hpack) hb he
  exact ⟨yd, hyd, hryd.width_eq, multiRegRel_of_multiRel hryd, hryd.packed, hym⟩

private theorem storeKeptToLimbs_exec [DecidableEq ι] {r d k w₁ w₂ v : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {dst : Fin r} {s : Fin (asMultiRegs r d k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2))
    (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v) :
    ∃ y : AddressSpace.Data ι (asMultiRegs r d k),
      CodeExecPeak (σ := σ) w₂ (storeKeptToLimbs dst s) tgt
        (fun u pk => u = y ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) (3 * d + 8) ∧
      ASMultiRel r d k w₁ w₂ portIdx baseOf (src.set dst v) y ∧
      y.addressSpaces = tgt.addressSpaces ∧
      ∀ q : Fin k, y.regs (asMultiSizeReg r d k q) = tgt.regs (asMultiSizeReg r d k q) := by
  have hv₂ : Fits w₂ v := hs ▸ hrel.tgt_bounded.1 s
  let u := tgt.set (asMultiResizeMap r d k 4) v
  have hru : ASMultiRel r d k w₁ w₂ portIdx baseOf src u :=
    multiRel_iff.mpr ((multiRel_iff.mp hrel).of_kept multiRegRel_congr
      (hrel.tgt_bounded.set hv₂) rfl fun j hk =>
        Function.update_of_ne (fun h : j = asMultiResizeMap r d k 4 =>
          not_isKept_resize r d k 4 (h ▸ hk)) _ _)
  have hmrel := toMultiRelZero hru
  let hm : d + 5 ≤ 7 * d + 14 := by omega
  let ux : WordRAM.Data (multiRegs r d) := ⟨(u.comap (asMultiEmbed r d k)).regs, fun _ => 0⟩
  have hin4 : (ux.comap (scratchEmbed r d (d + 5) hm)).regs (splitWordIn d) = v := by
    simp [ux, u, AddressSpace.Data.set, splitWordIn, asMultiResizeMap, scratchEmbed]
  obtain ⟨z, hz, hzb, hzval, hzm⟩ := splitWordCode_exec hw₂ d
    (ux.comap (scratchEmbed r d (d + 5) hm)) (hin4.symm ▸ hv₂)
  obtain ⟨h₁, hr₁⟩ := execScratchRegOnly (L := 0) hm (splitWordCode_isRegOnlyCode d) hmrel hz hzm.1
  have hext := extend_slice_map hm (show 5 + d ≤ d + 5 by omega) z ux
  have hmod := Nat.mod_eq_of_lt (lt_of_lt_of_le hv (two_pow_le_radix_pow hcap))
  obtain ⟨yd, h₂, hr₂, _⟩ := copyFromScratch_exec (L := 0) (by omega) hr₁ dst hv
    (bounded_of_map_eq hext hzb)
    ((value_of_map_eq hext).trans (by
      simpa only [splitWordOut, Multiword.Schoolbook.registers, hin4, hmod] using hzval))
  obtain ⟨hlift, has, hin, hsz⟩ :=
    liftRegZero_exec (σ := σ) (x := u) (code := storeWordToLimbs r d dst) (h₁.seq h₂)
  have hcpy := hs ▸ CodeExecPeak.copy (σ := σ) (B := .exact) (w := w₂) (x := tgt)
    (d := asMultiResizeMap r d k 4) (s := s)
  exact ⟨_, (CodeExecPeak.seq_eq_same hcpy (fun _ => le_rfl) hlift).mono_bound (by omega),
    asMultiRel_of_regZero hru hr₂ has hin hsz, has,
    fun q => (hsz q).trans (Function.update_of_ne (Fin.castAdd_ne_natAdd _ q).symm _ _)⟩

private theorem storeKept_sim [DecidableEq ι] {C r k w₁ w₂ maxBits v : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {dst : Fin r} {s : Fin (asMultiRegs r (3 * C) k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v)
    (hp : post (src.set dst v) (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (.seq (storeKeptToLimbs dst s) (clearASMultiAll r (3 * C) k)) tgt
      (MSimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hge := asMultiStep_ge C maxBits
  obtain ⟨y, hy, hry, has, hsz⟩ := storeKeptToLimbs_exec (σ := σ) hw₂
    (width_le_three_mul_half hw₂ hC) hrel hs hv
  exact (withClear_exec (S₁ := fun _ => True)
    (hy.mono (fun _ pk ⟨hu, hpk⟩ => hu ▸ ⟨⟨src.set dst v, _, hp, hry,
      fun p => (hpk p).trans (hrel.frontier_eq p)⟩, id, fun j _ => hsz j,
      fun p a _ => by rw [has]⟩) le_rfl)
    clearASMultiAll_execPeak).mono_bound (by omega)

private theorem growAtom_exec [DecidableEq ι] {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {hg : (σ t).canGrow = true} {dst : Fin r} {src : AddressSpace.Data ι r} {t' : AddressSpace}
    {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hfitEnd : Fits w₂ (baseOf t + packedWords ((src.addressSpaces t).frontier + 1) w₁ w₂))
    (hfitS : Fits w₁ ((src.addressSpaces t).frontier + 1))
    (hpush : (src.addressSpaces t).push? 0 = some t')
    (hp : post ((src.setAddressSpace t t').set dst (src.addressSpaces t).frontier)
      (fun i => max (src.addressSpaces i).frontier
        ((src.setAddressSpace t t').addressSpaces i).frontier)) :
    CodeExecPeak w₂
      (.seq (.seq (storeKeptToLimbs dst (asMultiSizeReg r (3 * C) k (portIdx t)))
        (growPortCode (multiLayout r (3 * C) k) (portIdx t) (baseOf t) t hg))
        (clearASMultiAll r (3 * C) k)) tgt
      (MSimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hge := asMultiStep_ge C maxBits
  have hfitS₂ : Fits w₂ ((src.addressSpaces t).frontier + 1) := by
    by_cases hle : w₁ ≤ w₂
    · exact hfitS.mono hle
    · have := le_packedWords_of_le (S := (src.addressSpaces t).frontier + 1)
        (show 0 < w₂ by omega) (show w₂ ≤ w₁ by omega)
      fits
  obtain ⟨u₀, hsk, hru₀, hu₀as, hu₀sz⟩ := storeKeptToLimbs_exec (σ := σ) (dst := dst)
    (s := asMultiSizeReg r (3 * C) k (portIdx t)) hw₂ (width_le_three_mul_half hw₂ hC)
    hrel (hrel.size_eq t) (by fits)
  exact (withClear_exec
    (growPort_exec hpInj hC (@multiRegRel_congr r (3 * C) k w₂) hsk (multiRel_iff.mp hru₀)
      hu₀as hu₀sz hfitEnd hfitS₂ hpush hp)
    (fun h => clearASMultiAll_execPeak (σ := σ) (multiRel_iff.mpr h))).mono_bound (by omega)

private theorem compileMultiOp_exec {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ maxBits : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {o : AddressSpace.Op σ (wordBasis isExact) r}
    (hbits : asMaxConstBits (AddressSpace.Code.op o) ≤ maxBits)
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r (3 * C) k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf src tgt)
    (hS : ∀ p, max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier ≤ S_peak p)
    (he : o.eval w₁ src = some src')
    (hp : post src' (fun p =>
      max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileMultiOp isExact C portIdx baseOf o) tgt
      (MSimPost r (3 * C) k w₁ w₂ portIdx baseOf tgt post) (asMultiStepFactor C maxBits) := by
  have hge := asMultiStep_ge C maxBits
  exact compilePortOp_exec hpInj (by omega) hC (@multiRegRel_congr r (3 * C) k w₂)
    (multiFlatOpSim hw₂ hC hbits) (compileOpMulti_load_storeFree isExact C)
    (fun h => clearASMultiAll_execPeak (σ := σ) (multiRel_iff.mpr h)) le_rfl (by omega)
    (fun _ _ _ => storeKept_sim hw₂ hC hrel)
    (fun _ _ _ _ => growAtom_exec hpInj hw₂ hC hrel) hfitEnd (multiRel_iff.mp hrel) hS he hp

/-! ## Shared `CodeMacro.Sound` and deterministic `SubprogSim` -/

/-- Shared `(c, q)` `CodeMacro.Sound` certificate for `multiMacro`, parameterized by the `Atom.rand`
gadget `fRand`, its gate `randOk`, a step bound `c ≥ asMultiStepFactor C maxBits`, a retry bound
`q < 1`, and the `GeomExec` specification of `fRand`. -/
@[expose] def multiMacroSound {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ maxBits c : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hc : asMultiStepFactor C maxBits ≤ c)
    (fRand : Fin r → Fin r → AddressSpace.Code σ .exact (asMultiRegs r (3 * C) k))
    (randOk : Prop) (q : ℝ≥0∞) (hq : q < 1)
    (hrand : randOk → ∀ {dst src x₁ x₂ p₂ pc₂},
      ASMultiSimRel r (3 * C) k w₁ w₂ portIdx baseOf hdrOf unusedOf x₁ x₂ →
      Fits w₁ (x₁.regs src) →
      (∀ p, Fits w₂ (baseOf p + packedWords (x₁.addressSpaces p).frontier w₁ w₂)) →
      Cslib.Program.Contains p₂ pc₂ ((fRand dst src).assemble pc₂) →
      GeomExec w₂ p₂ ⟨pc₂, x₂⟩
        (fun p => baseOf p + packedWords (x₁.addressSpaces p).frontier w₁ w₂) c q
        (Cslib.ProbComp.unifFin (x₁.regs src)).eval
        (fun j s₂' => s₂'.pc = pc₂ + (fRand dst src).size ∧
          ASMultiSimRel r (3 * C) k w₁ w₂ portIdx baseOf hdrOf unusedOf
            (x₁.set dst j.val) s₂'.data)) :
    (multiMacro isExact C portIdx baseOf fRand).Sound w₁ w₂ where
  dataRel := ASMultiSimRel r (3 * C) k w₁ w₂ portIdx baseOf hdrOf unusedOf
  opOk o := asMaxConstBits (AddressSpace.Code.op o) ≤ maxBits
  randOk := randOk
  peakOk pk := ∀ p, Fits w₂ (baseOf p + packedWords (pk p) w₁ w₂)
  peakOk_anti h hg p := by exact fits_packed_mono (hg p) (h p)
  peakMap pk p := baseOf p + packedWords (pk p) w₁ w₂
  peakMap_mono _ _ h p := Nat.add_le_add_left (packedWords_mono (h p) le_rfl) _
  c := c
  c_pos := by
    have := asMultiStep_ge C maxBits
    omega
  q := q
  q_lt_one := hq
  frontier_le h p := (h.rel.frontier_eq p).le
  op_size_pos _ := by
    refine compilePortOp_size_pos _ _ _ _ _ _ _ (fun _ _ => ?_) _
    simp only [storeKeptToLimbs, Cslib.Program.Code.size]
    omega
  op_sound {_ _ y₁ _} hbits h he hok := by
    exact (compileMultiOp_exec hpInj baseOf hw₂ hC hok hbits h.rel (fun _ => le_rfl) he
      (post := fun y pk => y = y₁ ∧ pk = _) ⟨rfl, rfl⟩).mono
      (fun _ _ ⟨⟨_, _, ⟨rfl, rfl⟩, hr, hpk⟩, hclr, hout, hbg⟩ =>
        ⟨⟨hr, hclr h.scratch_zero, fun j hj => (hout j hj).trans (h.unused_eq j hj),
          fun p a ha => (hbg p a ha).trans (h.hdr_eq p a ha)⟩, fun p => (hpk p).le⟩) hc
  rand_sound := hrand
  condSound := .gadget
    (fun cd x₁ x₂ =>
      ASMultiRel r (3 * C) k w₁ w₂ portIdx baseOf x₁ x₂ ∧
      x₂.regs (asMultiOneReg r (3 * C) k) = 1 ∧
      x₂.regs (asMultiCondReg r (3 * C) k) =
        (if cd.Holds ⟨x₁.regs, fun _ => 0⟩ then 1 else 0) ∧
      ASMultiWorkZero r (3 * C) k x₂ ∧
      (∀ j : Fin k, j ∉ Set.range portIdx →
        x₂.regs (asMultiSizeReg r (3 * C) k j) = unusedOf j) ∧
      ∀ p a, a < baseOf p → (x₂.addressSpaces p).mem a = hdrOf p a)
    (13 * (3 * C) + 20) 2
    (by
      have := asMultiStep_ge C maxBits
      omega)
    (fun {cd _ _} h _ => by
      obtain ⟨v, hev, hrv, hvas, hrest⟩ :=
        asMultiCondClean_execPeak (σ := σ) (by omega) cd h.rel
      obtain ⟨hv1, hvc, hvw, hvsz⟩ := hrest
      exact hev.mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
        ⟨⟨hrv, hv1, hvc, hvw, fun j hj => (hvsz j).trans (h.unused_eq j hj),
          fun p a ha => hvas ▸ h.hdr_eq p a ha⟩,
          fun p => ((hpk p).trans (h.rel.frontier_eq p)).le⟩) le_rfl)
    (fun h => by
      obtain ⟨_, h1, hc, -⟩ := h
      exact flag_holds h1 hc)
    (fun h _ => by
      obtain ⟨hrel, _, _, hwork, hrem⟩ := h
      obtain ⟨hunused, hhdr⟩ := hrem
      obtain ⟨z, hez, hrz, hzas, hrest⟩ := clearASMultiFlags_execPeak (σ := σ) hrel
      obtain ⟨_, _, hzs, hzsz⟩ := hrest
      exact hez.mono (fun _ pk ⟨hu, hpk⟩ => hu ▸
        ⟨⟨hrz, hzs hwork, fun j hj => (hzsz j).trans (hunused j hj),
          fun p a ha => hzas ▸ hhdr p a ha⟩,
          fun p => ((hpk p).trans (hrel.frontier_eq p)).le⟩) le_rfl)

/-- Strict (`q = 0`, `c = asMultiStepFactor C (asMaxConstBits code)`, `cExit = 0`) `SubprogSim`
certificate for deterministically halting runs of `compileMulti` placed at any address `pc₂` of an
enclosing flat program `p₂`, allowing unreached `Atom.rand` nodes in untaken branches. -/
@[expose] def compileMultiSubprogSim {isExact : Bool} [DecidableEq ι] {C r k w₁ w₂ pc₂ : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx) (baseOf : ι → ℕ)
    (hdrOf : ι → ℕ → ℕ) (unusedOf : Fin k → ℕ) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {code : AddressSpace.Code σ (wordBasis isExact) r}
    {p₂ : AddressSpace.Program σ .exact (asMultiRegs r (3 * C) k)}
    (hp₂ : Cslib.Program.Contains p₂ pc₂
      ((compileMulti isExact C portIdx baseOf code).assemble pc₂)) :
    SubprogSim w₁ w₂ code.program p₂
      (pc₂ + (compileMulti isExact C portIdx baseOf code).size) :=
  (multiMacroSound (maxBits := asMaxConstBits code) hpInj baseOf hdrOf unusedOf hw₂ hC le_rfl
    _ False 0 zero_lt_one False.elim).toSubprogSimDet hp₂ (fun _ => asMaxConstBits_op_le_of_mem)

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
    | false => AddressSpace.ofList 5 [21, 18]
    | true => AddressSpace.ofList 5 []

private def exTgt : AddressSpace.Data Bool (asMultiRegs 3 6 2) :=
  ((AddressSpace.Data.init fun
    | false => AddressSpace.ofList 3 [5, 2, 1, 1]
    | true => AddressSpace.ofList 3 [7]).set
    (asMultiWidthReg 3 6 2) 5).set (asMultiSizeReg 3 6 2 0) 2

private theorem exSrc_bounded : exSrc.Bounded 5 := by
  refine AddressSpace.Data.bounded_init 5 ?_
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_bounded : exTgt.Bounded 3 := by
  refine ((AddressSpace.Data.bounded_init 3 ?_).set (by decide)).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_regs_of_ne {j : Fin (asMultiRegs 3 6 2)}
    (hw : j ≠ asMultiWidthReg 3 6 2) (hs : j ≠ asMultiSizeReg 3 6 2 0) :
    exTgt.regs j = 0 := by
  simp only [exTgt, AddressSpace.Data.set, AddressSpace.Data.init]
  rw [Function.update_of_ne hs, Function.update_of_ne hw]

private theorem exTgt_limb_zero (i : Fin 3) (l : Fin 6) :
    exTgt.regs (asMultiLimb 3 6 2 i l) = 0 :=
  exTgt_regs_of_ne (by grind) (Fin.castAdd_ne_natAdd _ 0)

private theorem exRel : ASMultiRel 3 6 2 5 3 exPortIdx exBaseOf exSrc exTgt where
  src_bounded := exSrc_bounded
  tgt_bounded := exTgt_bounded
  src_width := by rintro (_ | _) <;> rfl
  tgt_width := by rintro (_ | _) <;> rfl
  width_eq := by decide
  limbs_bounded i l := exTgt_limb_zero i l ▸ Nat.two_pow_pos _
  reg_eq := by
    simp only [exTgt_limb_zero]
    decide
  frontier_eq := by rintro (_ | _) <;> decide
  size_eq := by rintro (_ | _) <;> decide
  packed := by
    rintro (_ | _)
    · refine ⟨fun i hi => ?_, fun a _ ha => by
          have ha' : a < 4 := ha
          interval_cases a <;> decide,
        fun bit hlo hhi => by
          have hlo' : 10 ≤ bit := hlo
          have hhi' : bit < 12 := hhi
          interval_cases bit <;> decide⟩
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [testBit_readWord, readBit_eq_testBit (by decide)]
      have hi' : i < 2 := hi
      by_cases hj : j < 5
      · interval_cases i <;> interval_cases j <;> decide
      · rw [decide_eq_false hj, Bool.false_and]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by interval_cases i <;> decide : _ < 2 ^ 5)
          (Nat.pow_le_pow_right Nat.two_pos (by omega)))).symm
    · exact packedMem_zero (base := 1) (S := 0) (w₁ := 5) (w₂ := 3) (by decide)
        fun _ hlo hhi => by
          simp only [packedWords_zero] at hhi
          omega

private def exCode : AddressSpace.Code exSig (wordBasis true) 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 0 false 1)) <|
  .branch (.lt 1 0)
    (.seq (.op (.grow 1 true rfl)) <|
     .seq (.op (.store true rfl 1 0)) <|
     .seq (.op (.addressSpaceLen 1 true)) <|
     .seq (.op (.addressSpaceWidth 2 false)) <|
     .op (.shrink true rfl))
    .skip

private def exPost (y : AddressSpace.Data Bool 3) (pk : Bool → ℕ) : Prop :=
  y.regs 0 = 18 ∧ y.regs 1 = 1 ∧ y.regs 2 = 5 ∧ (y.addressSpaces true).frontier = 0 ∧
    pk false ≤ 2 ∧ pk true ≤ 1

private theorem exCode_exec : CodeExecPeak 5 exCode exSrc exPost 8 := by
  unfold exCode
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + ((1 + (1 + (1 + (1 + 1)))) + 1))) ?_ le_rfl
  refine CodeExecPeak.seq_eq_same (CodeExecPeak.const (by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same (y := (exSrc.set 1 1).set 0 18)
    (.op (y := (exSrc.set 1 1).set 0 18) rfl ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) ?_
  refine CodeExecPeak.branch_pos (by decide) (CodeExecPeak.grow_seq (by decide) ?_)
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + (1 + 1))) ?_ (by decide)
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.store (show 0 < 1 by decide) (show Fits 5 18 by decide))
    (fun p : Bool => by cases p <;> exact le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.addressSpaceLen (show Fits 5 1 by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (.op (AddressSpace.Data.put_eq_some.mpr ⟨show Fits 5 5 by decide, rfl⟩)
      ⟨rfl, fun _ => max_self _⟩)
    (fun _ => le_rfl) ?_
  exact (CodeExecPeak.shrink (show 1 ≤ 1 by decide)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨rfl, rfl, rfl, rfl, (hpk false).le, (hpk true).le⟩) le_rfl

private theorem exTgt_scratchZero : ASMultiScratchZero 3 6 2 exTgt := by
  have hnk {j : Fin (asMultiRegs 3 6 2)} (hj : ¬IsKept 3 6 2 j) : exTgt.regs j = 0 :=
    exTgt_regs_of_ne (fun h => hj (h.symm ▸ isKept_width 3 6 2))
      (fun h => hj (h.symm ▸ isKept_size 3 6 2 0))
  exact ⟨hnk (not_isKept_cond 3 6 2), hnk (not_isKept_one 3 6 2),
    hnk (not_isKept_base 3 6 2), fun m => hnk (not_isKept_scratch 3 6 2 m)⟩

private theorem exMulti_halts {code : AddressSpace.Code exSig (wordBasis true) 3}
    {T pkT : ℕ} (hfitT : Fits 3 (1 + packedWords pkT 5 3))
    (hc : CodeExecPeak 5 code exSrc
      (fun y pk => (y.addressSpaces true).frontier = 0 ∧ pk false ≤ 2 ∧ pk true ≤ pkT) T) :
    HaltsPeak 3 (compileMulti true 2 exPortIdx exBaseOf code).program ⟨0, exTgt⟩
      (fun fin pk => fin.Bounded ∧ (fin true).frontier = 1 ∧ (fin true).mem 0 = 7 ∧
        pk false ≤ 4 ∧ pk true ≤ 1 + packedWords pkT 5 3)
      (asMultiStepFactor 2 (asMaxConstBits code) * T + 0 + 1) := by
  have hinj : Function.Injective exPortIdx := by decide
  have hdata : ASMultiSimRel 3 6 2 5 3 exPortIdx exBaseOf
      (fun p => (exTgt.addressSpaces p).mem) (fun _ => 0) exSrc exTgt :=
    ⟨exRel, exTgt_scratchZero,
      fun j hj => absurd (match j with | 0 => ⟨false, rfl⟩ | 1 => ⟨true, rfl⟩) hj,
      fun _ _ _ => rfl⟩
  have hh := hc.program_halts
  let p₂ := (compileMulti true 2 exPortIdx exBaseOf code).program
  have hp₂ : Cslib.Program.Contains p₂ 0
      ((compileMulti true 2 exPortIdx exBaseOf code).assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  let S := compileMultiSubprogSim (C := 2) (w₁ := 5) (w₂ := 3) hinj exBaseOf
    (fun p => (exTgt.addressSpaces p).mem) (fun _ => 0) (by decide) (by decide) hp₂
  refine S.haltsPeak_cont (T_cont := 1)
    ⟨CodeMacro.Sound.blockRel_entry _ hdata, _, hh.mono (fun _ _ _ => trivial) le_rfl⟩
    hh (fun _ _ ⟨_, _, _, hf, ht⟩ p => by
      cases p
      · exact fits_packed_mono (by decide : Fits 3 (0 + packedWords 2 5 3)) hf
      · exact fits_packed_mono hfitT ht) ?_
  rintro _ _ pk₁ _ ⟨_, has, hyf, hf, ht⟩ hex _ hend hsub
  have hpf : S.peakMap pk₁ false ≤ 4 :=
    (Nat.add_le_add_left (packedWords_mono (w₁ := 5) (w₂ := 3) hf le_rfl) 0).trans (by decide)
  have hpt : S.peakMap pk₁ true ≤ 1 + packedWords pkT 5 3 :=
    Nat.add_le_add_left (packedWords_mono (w₁ := 5) (w₂ := 3) ht le_rfl) 1
  exact .halt (by simp [p₂, AddressSpace.Code.program])
    ⟨hex.rel.tgt_bounded.2,
      (hex.rel.frontier_eq true).trans (by simp [exBaseOf, ← has, hyf]),
      hex.hdr_eq true 0 (by decide),
      max_le ((hsub false).trans hpf) ((hend false).trans ((hsub false).trans hpf)),
      max_le ((hsub true).trans hpt) ((hend true).trans ((hsub true).trans hpt))⟩

-- Non-vacuity in the shrinking regime `w₁ = 5 > w₂ = 3` (`C = 2`, `d = 6`, `radix 3 = 2`):
-- loads `18 ≥ 2 ^ w₂` from a `.readOnly` port, takes a multi-limb `lt` branch guarding `grow`,
-- runs `store`/`addressSpaceLen`/`addressSpaceWidth`/`shrink` on a `.full` port, and preserves
-- boundedness, final frontier, the header word at `0 < baseOf true = 1`, and packed peak bounds.
private example :
    HaltsPeak 3 (compileMulti true 2 exPortIdx exBaseOf exCode).program ⟨0, exTgt⟩
      (fun fin pk => fin.Bounded ∧ (fin true).frontier = 1 ∧ (fin true).mem 0 = 7 ∧
        pk false ≤ 4 ∧ pk true ≤ 3)
      (asMultiStepFactor 2 (asMaxConstBits exCode) * 8 + 1) :=
  (exMulti_halts (pkT := 1) (by decide)
    (exCode_exec.mono (fun _ _ ⟨_, _, _, hrest⟩ => hrest) le_rfl)).mono
    (fun _ _ h => h) (by simp only [Nat.add_zero, le_rfl])

-- `compileMultiSubprogSim` handles a deterministic run with a dead `Atom.rand` in an untaken
-- branch, preserving the header word below `baseOf true = 1` and packed peak bounds.
private example :
    let code : AddressSpace.Code exSig (wordBasis true) 3 :=
      .branch (.eq 0 1) .skip (.rand 0 1)
    HaltsPeak 3 (compileMulti true 2 exPortIdx exBaseOf code).program ⟨0, exTgt⟩
      (fun fin pk => (fin true).mem 0 = 7 ∧ pk false ≤ 4 ∧ pk true ≤ 1)
      (asMultiStepFactor 2 0 * 1 + 0 + 1) :=
  (exMulti_halts (pkT := 0) (by decide)
    ((CodeExecPeak.branch_pos (by decide) (.skip ⟨rfl, le_rfl, le_rfl⟩)).mono_bound le_rfl)).mono
    (fun _ _ ⟨_, _, hm, hf, ht⟩ => ⟨hm, hf, ht⟩) le_rfl

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
