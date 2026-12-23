/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDecodePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Fold

/-!
# Compact heads for local recipe decoding

A postfix recipe program (`Recipe.PostfixOp`) stores the stage data of its leaves, so its encoding
grows with the unary widths of its stages. A **compact head** (`Recipe.CompactHead`) describes
the same program without them: a register program of `Recipe.CompactReg` instructions computes
every width in binary from the halo bits, capping each value by `bound`; a fixed catalog
(`Recipe.CompactCatalog`) holds the grid shapes and scalar tables of the compressor; and the
operations (`Recipe.CompactOp`) hold only structural and register indices.
`Recipe.decodeCompactRecipe` runs the register program with cap `root ^ 10`, materializes every
operation to a `Recipe.PostfixOp`, and evaluates the program with `Recipe.evalOps`.

## Main definitions

* `Recipe.CompactReg`, `Recipe.runCompactRegs`: register instructions and capped programs.
* `Recipe.CompactCatalog`, `Recipe.CompactOp`, `Recipe.CompactHead`: catalogs, operations, heads.
* `Recipe.CompactOp.materialize`, `Recipe.decodeCompactRecipe`: materialization and decoding.

## Main results

* `Recipe.computableInPolyTime_runCompactRegs`: capped register programs are polynomial-time.
* `Recipe.computableInPolyTime_decodeCompactRecipe`: decoding a compact head is polynomial-time
  in the unary fuel `root`, the encoded head and the halo bits.
* `Recipe.length_eCompactHead_le`: a bound on the encoded length of a compact head by its indices,
  list lengths, constant bit-lengths and operation lengths, with no unary width.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Compact register programs -/

/-- One register instruction of a compact local decoder. Register values are binary naturals. -/
inductive CompactReg
  /-- LSB-first value of halo input bits at the given positions. -/
  | word (pos : List ℕ)
  /-- Binary constant. -/
  | const (val : ℕ)
  /-- Sum of earlier registers. -/
  | sum (regs : List ℕ)
  /-- Balanced block size `v / parts + if idx < v % parts then 1 else 0` of register `reg`. -/
  | balanced (reg parts idx : ℕ)
  /-- Grid copy count: the largest of the registers `regs`, divided by `denom`, plus one. -/
  | gridCopies (regs : List ℕ) (denom : ℕ)
  /-- Grid direction `valReg / (copiesReg * power) + 1`. -/
  | gridDir (valReg copiesReg power : ℕ)
  /-- Linear combination `mulReg * coeff + addReg`. -/
  | linear (mulReg coeff addReg : ℕ)
  /-- Product of two registers. -/
  | mul (a b : ℕ)
  /-- Truncated subtraction of two registers. -/
  | sub (a b : ℕ)
  deriving DecidableEq, Repr

/-- Encoding of a compact register instruction. Only `.const` carries a binary natural (`encNat`);
every register index, halo position and compressor constant is in unary (`encUnary`). -/
enc_inductive eCompactReg : CompactReg where
  | word : (encList encUnary)
  | const : encNat
  | sum : (encList encUnary)
  | balanced : encUnary, encUnary, encUnary
  | gridCopies : (encList encUnary), encUnary
  | gridDir : encUnary, encUnary, encUnary
  | linear : encUnary, encUnary, encUnary
  | mul : encUnary, encUnary
  | sub : encUnary, encUnary

/-- Uncapped value of a register instruction on halo bits `input` and earlier registers `regs`. -/
def CompactReg.evalRaw (input : List Bool) (regs : List ℕ) : CompactReg → ℕ
  | .word pos => BitString.lsbValue (pos.map (input.getD · false))
  | .const val => val
  | .sum rs => (rs.map (regs.getD · 0)).sum
  | .balanced r parts idx =>
    let v := regs.getD r 0
    v / parts + if idx < v % parts then 1 else 0
  | .gridCopies rs denom => listMax (regs.getD · 0) rs / denom + 1
  | .gridDir valReg copiesReg power =>
    regs.getD valReg 0 / (regs.getD copiesReg 0 * power) + 1
  | .linear mulReg coeff addReg =>
    regs.getD mulReg 0 * coeff + regs.getD addReg 0
  | .mul a b => regs.getD a 0 * regs.getD b 0
  | .sub a b => regs.getD a 0 - regs.getD b 0

/-- Run a compact register program, capping every register value by `bound`. -/
def runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) : List ℕ :=
  prog.foldl (fun rs g => rs ++ [min bound (g.evalRaw input rs)]) []

/-- Running a program with one more instruction appends the capped value of that instruction. -/
theorem runCompactRegs_concat (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (g : CompactReg) :
    runCompactRegs bound input (prog ++ [g]) =
      runCompactRegs bound input prog ++
        [min bound (g.evalRaw input (runCompactRegs bound input prog))] := by
  simp [runCompactRegs, List.foldl_append]

/-- The cap applies to every register, including constants. -/
private example : runCompactRegs 5 [true] [.word [0], .const 9, .sum [0, 1]] = [1, 5, 5] := rfl

/-- A register program computes one register per instruction. -/
@[simp] theorem length_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) :
    (runCompactRegs bound input prog).length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton prog g ih => simp [runCompactRegs_concat, ih]

private theorem runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (i : ℕ) :
    runCompactRegs bound input (prog.take i) = (runCompactRegs bound input prog).take i := by
  induction prog using List.reverseRecOn with
  | nil => simp
  | append_singleton prog g ih =>
    rw [runCompactRegs_concat]
    rcases le_or_gt i prog.length with hi | hi
    · rw [List.take_append_of_le_length hi, ih, List.take_append_of_le_length (by simpa using hi)]
    · rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simpa using hi),
        runCompactRegs_concat]

/-- Register `k` of a program is already computed by every prefix longer than `k`. -/
theorem getD_runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {k i : ℕ} (h : k < i) :
    (runCompactRegs bound input (prog.take i)).getD k 0 =
      (runCompactRegs bound input prog).getD k 0 := by
  rw [runCompactRegs_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt h]

/-- Register `i` of a program is the capped value of instruction `i` on the registers before it. -/
theorem getD_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {i : ℕ} (h : i < prog.length) :
    (runCompactRegs bound input prog).getD i 0 =
      min bound (prog[i].evalRaw input (runCompactRegs bound input (prog.take i))) := by
  have hlen : (runCompactRegs bound input (prog.take i)).length = i := by simp; omega
  rw [← getD_runCompactRegs_take bound input prog (Nat.lt_succ_self i),
    List.take_succ_eq_append_getElem h, runCompactRegs_concat]
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem computableInPolyTime_compactReg_evalRaw :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × CompactReg => p.2.evalRaw p.1.1 p.1.2)
      (encProd (encProd encBits (encList encNat)) eCompactReg) encNat := by
  let encP := encProd encBits (encList encNat)
  let indices := encList encUnary
  have env := fst encP indices
  have ids := snd encP indices
  obtain ⟨toList, toBits⟩ := bits_encList_polyTime encBool
  have bits := mapWith (listGetD (encA := encBool) false) (toList.comp env.fst') ids
  have word := bitsLsbValue (toBits.comp bits)
  have values := mapWith (listGetD (encA := encNat) 0) env.snd' ids
  let pair := encProd encUnary encUnary
  have bank := (fst encP (encProd encUnary pair)).snd'
  have args := snd encP (encProd encUnary pair)
  have value := listGetDWithInput bank args.fst' 0
  have second := unary_to_binary.comp args.snd'.fst'
  have third := unary_to_binary.comp args.snd'.snd'
  have extra := ite_decide (binary_lt' third (binary_mod' value second))
    (const (encOut := encNat) 1) (const 0)
  have balanced := binary_add' (binary_div' value second) extra
  have copies := listGetDWithInput bank args.snd'.fst' 0
  have direction := binary_add' (binary_div' value (binary_mul' copies third)) (const 1)
  have linear := binary_add' (binary_mul' value second) (listGetDWithInput bank args.snd'.snd' 0)
  let grid := encProd indices encUnary
  have widths := mapWith (listGetD (encA := encNat) 0)
    (fst encP grid).snd' (snd encP grid).fst'
  have denom := unary_to_binary.comp (snd encP grid).snd'
  have gridMax : ComputableInPolyTime (fun p : (List Bool × List ℕ) × List ℕ × ℕ =>
      listMax (p.1.2.getD · 0) p.2.1) (encProd encP grid) encNat :=
    (binary_foldl_max 0 widths).of_enc_eq fun _ => by simp [listMax, List.foldl_eq_foldr]
  have gridCopies := binary_add' (binary_div' gridMax denom) (const 1)
  have left := listGetDWithInput (fst encP pair).snd' (snd encP pair).fst' 0
  have right := listGetDWithInput (fst encP pair).snd' (snd encP pair).snd' 0
  have h := eCompactReg_elim_polyTime (encP := encP) (encE := encNat)
    word (snd encP encNat) (binary_sum.comp values) balanced gridCopies direction linear
    (binary_mul' left right) (binary_sub' left right)
  exact h.of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl

/-- Running a compact register program with unary cap `bound` is polynomial-time. -/
theorem computableInPolyTime_runCompactRegs :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List CompactReg => runCompactRegs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList eCompactReg)) (encList encNat) := by
  let encPar := encProd encUnary encBits
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × CompactReg =>
        q.1.2 ++ [min q.1.1.1 (q.2.evalRaw q.1.1.2 q.1.2)])
      (encProd (encProd encPar (encList encNat)) eCompactReg) (encList encNat) := by
    have h1 := fst (encProd encPar (encList encNat)) eCompactReg
    have heval := computableInPolyTime_compactReg_evalRaw.comp
      ((h1.fst'.snd'.prod h1.snd').prod (snd _ _))
    exact (listAppend encNat).comp
      (h1.snd'.prod ((cons encNat).comp
        ((binary_min' (unary_to_binary.comp h1.fst'.fst') heval).prod (const []))))
  exact foldlWith_of_bounded_growth (encA := eCompactReg) (encL := encList eCompactReg)
    (encP := encPar) (encB := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := fun p rs g => rs ++ [min p.1 (g.evalRaw p.2 rs)])
    (fst encPar (encList eCompactReg)) (snd encPar (encList eCompactReg)) (const []) hstep
    (growth := fun p => 2 * p.1.1 + 3)
    (by growth_poly)
    (fun p rs g _ => by
      have hsize : (min p.1.1 (g.evalRaw p.1.2 rs)).size ≤ p.1.1 :=
        (Nat.size_le_self _).trans (min_le_left ..)
      simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
        List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton,
        encNat_apply]
      rw [Nat.size_eq_bits_len]
      omega)

/-! ### Fixed compressor catalog and compact stage specifications -/

/-- Catalog entry for a shrinking map, fixed by the compressor. -/
structure ShrinkCatalogEntry where
  /-- Number of header bits of the selector. -/
  headerBits : ℕ
  /-- Number of selectors. -/
  selectors : ℕ
  /-- Grid widths of the map. -/
  widths : List (List ℕ)
  /-- Widths of the checked fields. -/
  checkWidths : List (List ℕ)
  /-- Chunk size. -/
  chunk : ℕ
  /-- Scalar table of the map. -/
  table : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

private enc_structure eShrinkCatalogEntry : ShrinkCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  checkWidths : (encList (encList encUnary)), chunk : encUnary,
  table : (encList (encList encUnary))

/-- Catalog entry for a refresh map, fixed by the compressor. -/
structure RefreshCatalogEntry where
  /-- Number of header bits of the selector. -/
  headerBits : ℕ
  /-- Number of selectors. -/
  selectors : ℕ
  /-- Grid widths of the map. -/
  widths : List (List ℕ)
  /-- Base width of each tie field. -/
  baseWidths : List ℕ
  /-- Widths of the checked fields. -/
  checkWidths : List (List ℕ)
  /-- Scalar table of the map. -/
  table : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

private enc_structure eRefreshCatalogEntry : RefreshCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  baseWidths : (encList encUnary), checkWidths : (encList (encList encUnary)),
  table : (encList (encList encUnary))

/-- The fixed catalog of a compressor. It is part of the verifier, not of a local job. -/
structure CompactCatalog where
  /-- Shrinking entries, keyed by a party index followed by direction values. -/
  shrink : List (List ℕ × ShrinkCatalogEntry)
  /-- Refresh entries, keyed by a port index followed by direction values. -/
  refresh : List (List ℕ × RefreshCatalogEntry)
  deriving DecidableEq, Repr

/-- A piece whose offsets and widths are read from registers. -/
inductive CompactPiece
  /-- Hidden bits at a register offset, of a register width. -/
  | hid (startReg widthReg : ℕ)
  /-- Received bits at a register offset, of a register width. -/
  | recv (startReg widthReg : ℕ)
  /-- Zero bits of a register width. -/
  | zero (widthReg : ℕ)
  /-- A slice of the given fields at a register offset, of a register width. -/
  | slice (fields : List ℕ) (startReg widthReg : ℕ)
  deriving DecidableEq, Repr

/-- Encoding of a compact piece, with all numbers in unary. -/
enc_inductive eCompactPiece : CompactPiece where
  | hid : encUnary, encUnary
  | recv : encUnary, encUnary
  | zero : encUnary
  | slice : (encList encUnary), encUnary, encUnary

/-- Compact specification of a shrinking map: only structural indices and register indices. -/
structure CompactMapSpec where
  /-- Party index of the catalog key. -/
  partyIdx : ℕ
  /-- Register of the number of copies. -/
  copiesReg : ℕ
  /-- Registers of the direction values of the catalog key. -/
  dirRegs : List ℕ
  /-- Anchor field. -/
  anchor : ℕ
  /-- Supply fields. -/
  supply : List ℕ
  /-- Registers of the check widths. -/
  checkRegs : List ℕ
  /-- Demand field. -/
  demand : ℕ
  deriving DecidableEq, Repr

/-- Encoding of a compact shrinking map specification, with all numbers in unary. -/
enc_structure eCompactMapSpec : CompactMapSpec where
  partyIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), checkRegs : (encList encUnary), demand : encUnary

/-- Compact specification of a shrinking stage leaf. -/
structure CompactStageSpec where
  /-- Register of the hidden width. -/
  hiddenReg : ℕ
  /-- Pieces of each field. -/
  fieldSpecs : List (List CompactPiece)
  /-- Maps of the stage. -/
  maps : List CompactMapSpec
  /-- Pieces of each old output field. -/
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

/-- Encoding of a compact shrinking stage specification. -/
enc_structure eCompactStageSpec : CompactStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact specification of a refresh map: only structural indices and register indices. -/
structure CompactCopyMapSpec where
  /-- Port index of the catalog key. -/
  portIdx : ℕ
  /-- Register of the number of copies. -/
  copiesReg : ℕ
  /-- Registers of the direction values of the catalog key. -/
  dirRegs : List ℕ
  /-- Anchor field. -/
  anchor : ℕ
  /-- Supply fields. -/
  supply : List ℕ
  /-- Registers of the payload widths. -/
  payloadRegs : List ℕ
  /-- Tie fields. -/
  tieFields : List ℕ
  /-- Registers of the tie widths. -/
  tieWidthRegs : List ℕ
  deriving DecidableEq, Repr

/-- Encoding of a compact refresh map specification, with all numbers in unary. -/
enc_structure eCompactCopyMapSpec : CompactCopyMapSpec where
  portIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), payloadRegs : (encList encUnary), tieFields : (encList encUnary),
  tieWidthRegs : (encList encUnary)

/-- Compact specification of a refresh stage leaf. -/
structure CompactCopyStageSpec where
  /-- Register of the hidden width. -/
  hiddenReg : ℕ
  /-- Pieces of each field. -/
  fieldSpecs : List (List CompactPiece)
  /-- Maps of the stage. -/
  maps : List CompactCopyMapSpec
  /-- Pieces of each old output field. -/
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

/-- Encoding of a compact refresh stage specification. -/
enc_structure eCompactCopyStageSpec : CompactCopyStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactCopyMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact postfix recipe operations, whose leaves hold register indices instead of widths. -/
inductive CompactOp
  /-- Push the recipe of a shrinking stage. -/
  | shrink (spec : CompactStageSpec)
  /-- Push the recipe of a refresh stage. -/
  | refresh (spec : CompactCopyStageSpec)
  /-- Push an identity recipe on `fields` fields of a register width. -/
  | identity (fields widthReg : ℕ)
  /-- Rekey the top recipe. -/
  | rekey (route : List (Option ℕ))
  /-- Compose the top recipe with the `lower` recipes below it. -/
  | append (lower : ℕ) (route : LocalRecipe.Route)
  deriving DecidableEq, Repr

/-- Encoding of a compact postfix operation. -/
enc_inductive eCompactOp : CompactOp where
  | shrink : eCompactStageSpec
  | refresh : eCompactCopyStageSpec
  | identity : encUnary, encUnary
  | rekey : (encList (encOption encUnary))
  | append : encUnary, eRoute

attribute [nolint defsWithUnderscore] eCompactReg_toSum eCompactReg_elim eCompactPiece_toSum
  eCompactPiece_elim eCompactOp_toSum eCompactOp_elim

/-- A compact decoder head: a register program and a compact postfix program. -/
abbrev CompactHead := List CompactReg × List CompactOp

/-- Encoding of a compact head. -/
abbrev eCompactHead : CompactHead ↪ List Bool :=
  encProd (encList eCompactReg) (encList eCompactOp)

/-! ### Materialization to `PostfixOp` and decoding -/

/-- Register `r`, capped by `bound`. -/
def regVal (bound : ℕ) (regs : List ℕ) (r : ℕ) : ℕ :=
  min bound (regs.getD r 0)

/-- Materialize a compact piece into a `Recipe.Piece`. -/
def CompactPiece.materialize (bound : ℕ) (regs : List ℕ) : CompactPiece → Piece
  | .hid s w => .hid (regVal bound regs s) (regVal bound regs w)
  | .recv s w => .recv (regVal bound regs s) (regVal bound regs w)
  | .zero w => .zero (regVal bound regs w)
  | .slice fs s w => .slice fs (regVal bound regs s) (regVal bound regs w)

/-- Materialize a compact shrinking map spec using the fixed catalog. A key missing from `cat`
gives the `default` entry (all fields `0` or `[]`). -/
def CompactMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactMapSpec) : MapSpec :=
  let key := m.partyIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.shrink.lookup key).getD default
  { copies := regVal bound regs m.copiesReg
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := (List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.checkRegs.getD i 0))
    demand := m.demand
    chunk := entry.chunk
    table := entry.table }

/-- Materialize a compact shrinking stage leaf into `StageData`. -/
def CompactStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactStageSpec) : StageData where
  hidden := regVal bound regs s.hiddenReg
  fields := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- The demand pieces for copy `i` of a compact refresh map. -/
def CompactCopyMapSpec.demandCopy (bound : ℕ) (regs : List ℕ) (baseWidths : List ℕ)
    (m : CompactCopyMapSpec) (i : ℕ) : List Piece :=
  ((List.range m.tieFields.length).map fun q =>
    let b := baseWidths.getD q 0
    let f := m.tieFields.getD q 0
    let tw := regVal bound regs (m.tieWidthRegs.getD q 0)
    [.slice [f] (i * b) b, .zero (b - (tw - i * b))]).flatten

/-- Materialize a compact refresh map spec using the fixed catalog. A key missing from `cat`
gives the `default` entry (all fields `0` or `[]`). -/
def CompactCopyMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactCopyMapSpec) : CopyMapSpec :=
  let key := m.portIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.refresh.lookup key).getD default
  let copies := regVal bound regs m.copiesReg
  { copies := copies
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := ((List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.payloadRegs.getD i 0))).dedup
    demand := (List.range copies).map (m.demandCopy bound regs entry.baseWidths)
    table := entry.table }

/-- Materialize a compact refresh stage leaf into `CopyStageData`. -/
def CompactCopyStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactCopyStageSpec) : CopyStageData where
  hidden := regVal bound regs s.hiddenReg
  pieces := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactCopyMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- Materialize a compact postfix operation into a `Recipe.PostfixOp`. -/
def CompactOp.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ) :
    CompactOp → PostfixOp
  | .shrink s => .shrink (s.materialize cat bound regs)
  | .refresh s => .refresh (s.materialize cat bound regs)
  | .identity f r => .identity f (regVal bound regs r)
  | .rekey route => .rekey route
  | .append lower route => .append lower route

/-- **Compact local decoder**: run the register program with cap `root ^ 10`, materialize every
operation into a `PostfixOp`, and evaluate the program with `evalOps`. Any fixed power of the unary
fuel keeps decoding polynomial-time; the exponent `10` covers every width the compiler emits. -/
def decodeCompactRecipe (cat : CompactCatalog) (root : ℕ) (head : CompactHead)
    (halo : List Bool) : LocalRecipe :=
  let bound := root ^ 10
  let regs := runCompactRegs bound halo head.1
  evalOps (head.2.map (CompactOp.materialize cat bound regs))

/-! ### Polynomial-time materialization and decoding -/

@[local fun_prop]
private theorem regVal_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {r : γ → ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => regVal (bound x) (regs x) (r x)) encIn encUnary :=
  binary_min_unary' hb (listGetDWithInput hregs hr 0)

attribute [local fun_prop] ePiece_hid_polyTime ePiece_recv_polyTime ePiece_slice_polyTime
  ePiece_zero_polyTime eMapSpec_mk_polyTime eCopyMapSpec_mk_polyTime ePostfixOp_shrink_polyTime
  ePostfixOp_refresh_polyTime ePostfixOp_identity_polyTime ePostfixOp_rekey_polyTime
  ePostfixOp_append_polyTime

private abbrev eCompactMatEnv : (ℕ × List ℕ) ↪ List Bool :=
  encProd encUnary (encList encNat)

private theorem computableInPolyTime_compactPiece_materialize :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactPiece => p.2.materialize p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactPiece) ePiece := by
  have h := eCompactPiece_elim_polyTime (encP := eCompactMatEnv) (encE := ePiece)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
      Piece.hid (regVal p.1.1 p.1.2 p.2.1) (regVal p.1.1 p.1.2 p.2.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
      Piece.recv (regVal p.1.1 p.1.2 p.2.1) (regVal p.1.1 p.1.2 p.2.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ =>
      Piece.zero (regVal p.1.1 p.1.2 p.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ × ℕ × ℕ =>
      Piece.slice p.2.1 (regVal p.1.1 p.1.2 p.2.2.1) (regVal p.1.1 p.1.2 p.2.2.2)) _ _)
  exact h.of_enc_eq fun ⟨_, pc⟩ => by cases pc <;> rfl

@[local fun_prop]
private theorem materializePieces_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {ps : γ → List (List CompactPiece)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hps : ComputableInPolyTime ps encIn (encList (encList eCompactPiece))) :
    ComputableInPolyTime
      (fun x => (ps x).map (List.map (CompactPiece.materialize (bound x) (regs x))))
      encIn eFieldPieces := by
  have row := mapWith computableInPolyTime_compactPiece_materialize
    (fst eCompactMatEnv (encList eCompactPiece)) (snd eCompactMatEnv (encList eCompactPiece))
  exact mapWith row (hb.prod hregs) hps

private theorem catalogLookup_polyTime {γ α : Type} [Inhabited α] {encIn : γ ↪ List Bool}
    (encEntry : α ↪ List Bool) (table : List (List ℕ × α))
    {regs dirs : γ → List ℕ} {idx : γ → ℕ}
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hdirs : ComputableInPolyTime dirs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x =>
      (table.lookup (idx x :: (dirs x).map ((regs x).getD · 0))).getD default) encIn encEntry := by
  have values := mapWith (listGetD (encA := encNat) 0) hregs hdirs
  have key := (cons encNat).comp ((unary_to_binary.comp hidx).prod values)
  exact optionGetDWithInput
    ((listLookup (encList encNat) encEntry).comp (key.prod (const table))) (const default)

@[local fun_prop]
private theorem materializeChecks_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs ids : γ → List ℕ} {widths : γ → List (List ℕ)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hcw : ComputableInPolyTime widths encIn (encList (encList encUnary)))
    (hids : ComputableInPolyTime ids encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (List.range (widths x).length).map fun i =>
      ((widths x).getD i [], regVal (bound x) (regs x) ((ids x).getD i 0)))
      encIn (encList (encProd (encList encUnary) encUnary)) :=
  mapWithInput (range.comp ((length (encList encUnary)).comp hcw))
    ((listGetDWithInput (hcw.comp (fst encIn encUnary)) (snd encIn encUnary) []).prod (by fun_prop))

private theorem computableInPolyTime_compactMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactMapSpec) eMapSpec := by
  have hm := snd eCompactMatEnv eCompactMapSpec
  have hentry := catalogLookup_polyTime eShrinkCatalogEntry cat.shrink
    (fst eCompactMatEnv eCompactMapSpec).snd' (eCompactMapSpec_partyIdx_polyTime hm)
    (eCompactMapSpec_dirRegs_polyTime hm)
  exact eMapSpec_mk_polyTime (by fun_prop) (eShrinkCatalogEntry_headerBits_polyTime hentry)
    (eShrinkCatalogEntry_selectors_polyTime hentry) (by fun_prop) (by fun_prop)
    (eShrinkCatalogEntry_widths_polyTime hentry)
    (materializeChecks_polyTime (by fun_prop) (by fun_prop)
      (eShrinkCatalogEntry_checkWidths_polyTime hentry) (by fun_prop))
    (by fun_prop) (eShrinkCatalogEntry_chunk_polyTime hentry)
    (eShrinkCatalogEntry_table_polyTime hentry)

private theorem computableInPolyTime_compactStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactStageSpec) eStageData := by
  have maps := mapWith (computableInPolyTime_compactMapSpec_materialize cat)
    (fst eCompactMatEnv eCompactStageSpec)
    (eCompactStageSpec_maps_polyTime (snd eCompactMatEnv eCompactStageSpec))
  exact ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × CompactStageSpec =>
    (regVal p.1.1 p.1.2 p.2.hiddenReg,
      (p.2.fieldSpecs.map (List.map (CompactPiece.materialize p.1.1 p.1.2)),
        (p.2.maps.map (CompactMapSpec.materialize cat p.1.1 p.1.2),
          p.2.oldOut.map (List.map (CompactPiece.materialize p.1.1 p.1.2))))))
    (encProd eCompactMatEnv eCompactStageSpec) _)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compactCopyMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactCopyMapSpec) eCopyMapSpec := by
  let enc := encProd eCompactMatEnv eCompactCopyMapSpec
  have hm := snd eCompactMatEnv eCompactCopyMapSpec
  have hentry := catalogLookup_polyTime eRefreshCatalogEntry cat.refresh
    (fst eCompactMatEnv eCompactCopyMapSpec).snd' (eCompactCopyMapSpec_portIdx_polyTime hm)
    (eCompactCopyMapSpec_dirRegs_polyTime hm)
  have hdemand : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec =>
        let entry :=
          (cat.refresh.lookup (p.2.portIdx :: p.2.dirRegs.map (p.1.2.getD · 0))).getD default
        (List.range (regVal p.1.1 p.1.2 p.2.copiesReg)).map
          (p.2.demandCopy p.1.1 p.1.2 entry.baseWidths))
      enc eFieldPieces := by
    refine mapWithInput (by fun_prop) ?_
    unfold CompactCopyMapSpec.demandCopy
    refine flatMapWithInput (by fun_prop) ?_
    have hp := fst (encProd enc encUnary) encUnary
    have hq := snd (encProd enc encUnary) encUnary
    have hbVal := listGetDWithInput ((eRefreshCatalogEntry_baseWidths_polyTime hentry).comp hp.fst')
      hq 0
    have hfVal := listGetDWithInput ((eCompactCopyMapSpec_tieFields_polyTime hm).comp hp.fst') hq 0
    have htwVal : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × CompactCopyMapSpec) × ℕ) × ℕ =>
          regVal q.1.1.1.1 q.1.1.1.2 (q.1.1.2.tieWidthRegs.getD q.2 0))
        (encProd (encProd enc encUnary) encUnary) encUnary := by fun_prop
    have hprod := unary_mul' hp.snd' hbVal
    exact (cons ePiece).comp
      ((ePiece_slice_polyTime ((cons encUnary).comp (hfVal.prod (const []))) hprod hbVal).prod
        ((cons ePiece).comp
          ((ePiece_zero_polyTime (unary_sub' hbVal (unary_sub' htwVal hprod))).prod (const []))))
  exact eCopyMapSpec_mk_polyTime (by fun_prop) (eRefreshCatalogEntry_headerBits_polyTime hentry)
    (eRefreshCatalogEntry_selectors_polyTime hentry) (by fun_prop) (by fun_prop)
    (eRefreshCatalogEntry_widths_polyTime hentry)
    (ComputableInPolyTime.dedup (materializeChecks_polyTime (by fun_prop) (by fun_prop)
      (eRefreshCatalogEntry_checkWidths_polyTime hentry) (by fun_prop)))
    hdemand (eRefreshCatalogEntry_table_polyTime hentry)

private theorem computableInPolyTime_compactCopyStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactCopyStageSpec) eCopyStageData := by
  have maps := mapWith (computableInPolyTime_compactCopyMapSpec_materialize cat)
    (fst eCompactMatEnv eCompactCopyStageSpec)
    (eCompactCopyStageSpec_maps_polyTime (snd eCompactMatEnv eCompactCopyStageSpec))
  exact ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × CompactCopyStageSpec =>
    (regVal p.1.1 p.1.2 p.2.hiddenReg,
      (p.2.fieldSpecs.map (List.map (CompactPiece.materialize p.1.1 p.1.2)),
        (p.2.maps.map (CompactCopyMapSpec.materialize cat p.1.1 p.1.2),
          p.2.oldOut.map (List.map (CompactPiece.materialize p.1.1 p.1.2))))))
    (encProd eCompactMatEnv eCompactCopyStageSpec) _)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compactOp_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactOp => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactOp) ePostfixOp := by
  have h := eCompactOp_elim_polyTime (encP := eCompactMatEnv) (encE := ePostfixOp)
    (ePostfixOp_shrink_polyTime (computableInPolyTime_compactStageSpec_materialize cat))
    (ePostfixOp_refresh_polyTime (computableInPolyTime_compactCopyStageSpec_materialize cat))
    (ePostfixOp_identity_polyTime (snd eCompactMatEnv (encProd encUnary encUnary)).fst'
      (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
        regVal p.1.1 p.1.2 p.2.2) _ _))
    (ePostfixOp_rekey_polyTime (snd eCompactMatEnv (encList (encOption encUnary))))
    (ePostfixOp_append_polyTime (snd eCompactMatEnv (encProd encUnary eRoute)).fst'
      (snd eCompactMatEnv (encProd encUnary eRoute)).snd')
  exact h.of_enc_eq fun ⟨_, op⟩ => by cases op <;> rfl

/-- **Compact local decoding is polynomial-time** in the unary fuel `root`, the encoded compact
head and the halo bits. -/
theorem computableInPolyTime_decodeCompactRecipe (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : ℕ × CompactHead × List Bool => decodeCompactRecipe cat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd eCompactHead encBits)) eLocalRecipe := by
  have := computableInPolyTime_runCompactRegs
  have := computableInPolyTime_compactOp_materialize cat
  have := computableInPolyTime_evalOps
  polytime [decodeCompactRecipe]

/-! ### Width-free size bound on `eCompactHead` -/

/-- Every structural natural in a compact register instruction is at most `M`, every list has
length at most `L`, and every binary `.const v` has bit-length at most `B`. -/
def CompactReg.Bounded (M L B : ℕ) : CompactReg → Prop
  | .word pos => pos.length ≤ L ∧ ∀ i ∈ pos, i ≤ M
  | .const val => val.size ≤ B
  | .sum rs => rs.length ≤ L ∧ ∀ r ∈ rs, r ≤ M
  | .balanced r p i => r ≤ M ∧ p ≤ M ∧ i ≤ M
  | .gridCopies rs d => rs.length ≤ L ∧ (∀ r ∈ rs, r ≤ M) ∧ d ≤ M
  | .gridDir v c p => v ≤ M ∧ c ≤ M ∧ p ≤ M
  | .linear m c a => m ≤ M ∧ c ≤ M ∧ a ≤ M
  | .mul a b => a ≤ M ∧ b ≤ M
  | .sub a b => a ≤ M ∧ b ≤ M

private theorem length_eCompactReg_le {M L B : ℕ} {g : CompactReg} (hg : g.Bounded M L B) :
    (eCompactReg g).length ≤ 2 * (L * (2 * M + 1)) + 5 * M + B + 16 := by
  cases g <;>
    simp only [CompactReg.Bounded, eCompactReg_apply, eCompactReg_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      length_encProd, encUnary_apply, List.length_replicate, encNat_apply,
      Nat.size_eq_bits_len] at hg ⊢
  case' word | sum => have := length_encList_unary_le hg.1 hg.2
  case' gridCopies => have := length_encList_unary_le hg.1 hg.2.1
  all_goals omega

/-- A head with `(M, L, B)`-bounded register instructions and operations encoding within `O_bound`
bits has length `O(head.1.length * ((L + 1) * (M + 1) + B) + head.2.length * (O_bound + 1))`. -/
theorem length_eCompactHead_le {M L B O_bound : ℕ} (head : CompactHead)
    (hregs : ∀ g ∈ head.1, g.Bounded M L B)
    (hops : ∀ op ∈ head.2, (eCompactOp op).length ≤ O_bound) :
    (eCompactHead head).length ≤
      2 * (head.1.length * (2 * (2 * (L * (2 * M + 1)) + 5 * M + B + 16) + 1)) + 1 +
        head.2.length * (2 * O_bound + 1) := by
  have h1 := length_encList_le eCompactReg head.1 fun g hg => length_eCompactReg_le (hregs g hg)
  have h2 := length_encList_le eCompactOp head.2 hops
  enc_len [eCompactHead]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
