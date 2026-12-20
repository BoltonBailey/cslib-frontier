/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
public import CslibFrontier.Computability.WordRAM.NatSqrt
public import CslibFrontier.Computability.WordRAM.Power
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Computability.WordRAM.Power.Rename
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Native preparation and encoding of shared matrix bands

The input is `L :: m :: N :: X ++ Y`, with both matrices in row-major order and their
signed entries encoded by `Signed.encode`. The native length header occupies address zero.
The program snapshots the complete initialized input before using the encoder's low workspace,
computes its subset tables, prepares and encodes each band once, and restores the input.

The dense inverse table uses zero for an unselected mask and rank plus one for a selected mask.
The forward table lists the first `K0²` masks of cardinality `m` in increasing numeric order.
The shared output catalogue consists of all left bands followed by all right bands, with
`10^L` consecutive cells per band. A tile refers to its two band entries in this catalogue.

`LeftVar.equiv` and `RightVar.equiv` identify the mathematical alphabets with
`Fin 3 ⊕ (Fin 2 × Fin 2)`, and `Term.equiv` identifies terms with `Option (Fin 3 × Fin 3)`.
The shared `DigitCodes.leftDigits`, `DigitCodes.rightDigits` and `DigitCodes.termDigits`
also fix the executable flat `Fin 7`/`Fin 10` order: the nine product terms are row-major,
with digit `3*i+j`, and `P0` has digit 9. This preparation retains that numbering unchanged.

This module defines the program, memory layout, and register map, and verifies header loading,
binary-mask population scans, mask counting, integer square-root sizing, scalar parameter setup,
and subset-table materialization.

## Main definitions

* `BandPreparation.program`: fixed native code, including the actual shared encoders.
* `BandPreparation.input`: flat header and matrix input for `State.init`.
* `BandPreparation.catalogueAddress`: the location of a band's encoding leaf.
* `BandPreparation.BandParameters`: persistent layout and scalar results computed by setup.
* `BandPreparation.tableStep`: the exact memory writes made by one table iteration.

## Main results

* `BandPreparation.exec_header`: header loads, five native power routines and address layout.
* `BandPreparation.exec_population`: native population scan in `6L+5` instructions.
* `BandPreparation.exec_countMasks`: complete binary-mask scan computing `K L m`.
* `BandPreparation.exec_root`: native integer square root and its square.
* `BandPreparation.exec_countCode`: binomial count, block count and band count setup.
* `BandPreparation.exec_tables`: full native materialization of both subset tables.

## References

Selective adaptation of the band preparation in [AlmanWilliams2026, Section 2.4.1] and
Anthropic's formal-math revision `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`,
[band-array preparation](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Encode/BandArray.lean)
and [all-band encoding](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Encode/AllBands.lean).
The mask scans, dense inverse table, native control and memory layout here are new;
the source's Light machine and execution semantics are not used.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Memory layout, registers and native code -/

@[expose] public section

/-- Original initialized input prefix, including the native length header and three parameters. -/
def inputEnd (m N : ℕ) : ℕ := 4 + 2 * (N * D m)

/-- The encoder's low workspace and the original input are both below the snapshot. -/
def snapshotBase (L m N : ℕ) : ℕ := inputEnd m N + Encoding.scratchBase L + 10 ^ L

/-- Dense mask-to-rank inverse table. -/
def inverseBase (L m N : ℕ) : ℕ := snapshotBase L m N + inputEnd m N

/-- Forward selected-mask table; `2^L` cells are reserved. -/
def tableBase (L m N : ℕ) : ℕ := inverseBase L m N + 2 ^ L

/-- Shared encoding catalogue, after the snapshot and both tables. -/
def catalogueBase (L m N : ℕ) : ℕ := tableBase L m N + 2 ^ L

/-- Every left band, then every right band, occupies one block of `10^L` words. -/
def catalogueAddress (L m N : ℕ) (rightSide : Bool) (β leaf : ℕ) : ℕ :=
  catalogueBase L m N + ((if rightSide then numBands L m N else 0) + β) * 10 ^ L + leaf

/-- One past all allocated memory. -/
def memoryEnd (L m N : ℕ) : ℕ := catalogueBase L m N + 2 * numBands L m N * 10 ^ L

/-- Explicit input-parameter bound used to derive every unsigned arithmetic/address fit.
The signed magnitude condition is separate. This is an ordinary numerical inequality,
without quantification over executions or intermediate states. -/
def wordBudget (L m N : ℕ) : ℕ :=
  256 * (L + N + N * D m + 2 ^ L + 10 ^ L + 2 * numBands L m N * 10 ^ L + 1)

/-- Row-major signed matrix input; no table, power or encoded band is supplied by the caller. -/
def input (L m N : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) : List ℕ :=
  [L, m, N] ++
    (List.finRange N).flatMap (fun i => List.ofFn fun k => Signed.encode (X i k)) ++
    (List.finRange (D m)).flatMap (fun k => List.ofFn fun j => Signed.encode (Y k j))

/-- Low registers are reserved for the existing encoder and copy routines. Persistent
parameters and preparation counters occupy registers 32 through 84 of a fixed bank of 96. -/
abbrev levels : Fin 96 := 32
@[inherit_doc levels] abbrev copySrc : Fin 96 := 0
@[inherit_doc levels] abbrev copyDst : Fin 96 := 1
@[inherit_doc levels] abbrev copyLen : Fin 96 := 2
@[inherit_doc levels] abbrev inner : Fin 96 := 33
@[inherit_doc levels] abbrev rows : Fin 96 := 34
@[inherit_doc levels] abbrev columns : Fin 96 := 35
@[inherit_doc levels] abbrev outerSize : Fin 96 := 36
@[inherit_doc levels] abbrev masks : Fin 96 := 37
@[inherit_doc levels] abbrev cells : Fin 96 := 38
@[inherit_doc levels] abbrev leaves : Fin 96 := 39
@[inherit_doc levels] abbrev prefixSize : Fin 96 := 40
@[inherit_doc levels] abbrev snapshot : Fin 96 := 41
@[inherit_doc levels] abbrev inverse : Fin 96 := 42
@[inherit_doc levels] abbrev table : Fin 96 := 43
@[inherit_doc levels] abbrev catalogue : Fin 96 := 44
@[inherit_doc levels] abbrev bands : Fin 96 := 45
@[inherit_doc levels] abbrev count : Fin 96 := 46
@[inherit_doc levels] abbrev root : Fin 96 := 47
@[inherit_doc levels] abbrev square : Fin 96 := 48
@[inherit_doc levels] abbrev temporary : Fin 96 := 49
@[inherit_doc levels] abbrev one : Fin 96 := 50
@[inherit_doc levels] abbrev two : Fin 96 := 51
@[inherit_doc levels] abbrev three : Fin 96 := 52
@[inherit_doc levels] abbrev four : Fin 96 := 53
@[inherit_doc levels] abbrev seven : Fin 96 := 54
@[inherit_doc levels] abbrev ten : Fin 96 := 55
@[inherit_doc levels] abbrev counter : Fin 96 := 56
@[inherit_doc levels] abbrev mask : Fin 96 := 57
@[inherit_doc levels] abbrev population : Fin 96 := 58
@[inherit_doc levels] abbrev residue : Fin 96 := 59
@[inherit_doc levels] abbrev digit : Fin 96 := 60
@[inherit_doc levels] abbrev limit : Fin 96 := 61
@[inherit_doc levels] abbrev rank : Fin 96 := 62
@[inherit_doc levels] abbrev address : Fin 96 := 63
@[inherit_doc levels] abbrev band : Fin 96 := 64
@[inherit_doc levels] abbrev index : Fin 96 := 66
@[inherit_doc levels] abbrev maskAcc : Fin 96 := 67
@[inherit_doc levels] abbrev outerAcc : Fin 96 := 68
@[inherit_doc levels] abbrev innerAcc : Fin 96 := 69
@[inherit_doc levels] abbrev maskPower : Fin 96 := 70
@[inherit_doc levels] abbrev outerPower : Fin 96 := 71
@[inherit_doc levels] abbrev innerPower : Fin 96 := 72
@[inherit_doc levels] abbrev level : Fin 96 := 73
@[inherit_doc levels] abbrev block : Fin 96 := 75
@[inherit_doc levels] abbrev row : Fin 96 := 77
@[inherit_doc levels] abbrev source : Fin 96 := 79
@[inherit_doc levels] abbrev value : Fin 96 := 80
@[inherit_doc levels] abbrev zero : Fin 96 := 84

/-- Register embedding for the unchanged shared encoders. -/
def encoderRegisters (i : Fin 32) : Fin 96 := ⟨i.val, by omega⟩

/-- Register embedding for the unchanged seven-register copy program. -/
def copyRegisters (i : Fin 7) : Fin 96 := ⟨i.val, by omega⟩

/-- Embed the five-register native power routine in the caller's chosen scalar registers. -/
def powerRegisters (v b n : Fin 96) : Fin 5 → Fin 96 := ![v, counter, b, n, one]

/-- The actual native power routine, with register renaming only. -/
def powerCode (v b n : Fin 96) : Code .standard 96 :=
  Power.program.rename (powerRegisters v b n)

/-- Popcount is computed by an explicit fixed-depth loop of divisions and remainders. -/
def populationCode : Code .standard 96 := ram[
  residue ← mask; population ← #0; counter ← #0;
  while counter < levels do [
    digit ← residue % two; population ← population + digit;
    residue ← residue / two; counter ← counter + one ] ]

/-- Load the three actual header parameters and the small constants. -/
def headerLoads : Code .standard 96 := ram[
  address ← #1; levels ← *address; address ← #2; inner ← *address;
  address ← #3; rows ← *address;
  zero ← #0; one ← #1; two ← #2; three ← #3; four ← #4; seven ← #7; ten ← #10 ]

/-- Compute all five powers with actual renamed native routines. -/
def headerPowers : Code .standard 96 :=
  .seq (powerCode columns four inner) (.seq (ram[ temporary ← levels - inner ])
    (.seq (powerCode outerSize three temporary) (.seq (powerCode masks two levels)
      (.seq (powerCode cells seven levels) (powerCode leaves ten levels)))))

/-- Compute concrete snapshot, table and catalogue addresses. -/
def headerLayout : Code .standard 96 := ram[
  prefixSize ← rows * columns; prefixSize ← prefixSize * two;
  prefixSize ← prefixSize + four;
  snapshot ← leaves * two; snapshot ← snapshot + cells; snapshot ← snapshot + two;
  snapshot ← snapshot + prefixSize;
  inverse ← snapshot + prefixSize; table ← inverse + masks; catalogue ← table + masks ]

/-- Compute the three header parameters, powers and addresses with charged native code. -/
def header : Code .standard 96 := .seq headerLoads (.seq headerPowers headerLayout)

/-- Save every original input word, including the actual length header. -/
def saveInput : Code .standard 96 := ram[
  copySrc ← #0; copyDst ← snapshot; copyLen ← prefixSize;
  ⟪ArrayCopy.program.rename copyRegisters⟫ ]

/-- Visit one mask and update the number of accepted masks. -/
def countBody : Code .standard 96 :=
  .seq populationCode (ram[
    if population = inner then [ count ← count + one ] else [ count ← count ];
    mask ← mask + one ])

/-- Count every size-`m` mask. -/
def countMasks : Code .standard 96 :=
  .seq (ram[ mask ← #0; count ← #0 ]) (.loop (.lt mask masks) countBody)

/-- Embed the six-register integer square-root kernel into the band-preparation register bank. -/
def rootRegisters : Fin 6 → Fin 96 := ![count, root, temporary, square, one, limit]

/-- Compute the integer square root and its square by renaming `NatSqrt.program` and charging
one final multiplication. No square-root instruction is added to the native basis. -/
def rootCode : Code .standard 96 :=
  .seq (NatSqrt.program.rename rootRegisters) (ram[ square ← root * root ])

/-- Compute the ceiling quotient giving the number of bands. -/
def bandCount : Code .standard 96 := ram[
  temporary ← root * outerSize;
  bands ← rows + temporary; bands ← bands - one; bands ← bands / temporary ]

/-- Complete scalar band parameters from native mask counting and root computation. -/
def countCode : Code .standard 96 := .seq countMasks (.seq rootCode bandCount)

/-- Store the two table entries belonging to the current mask and advance both counters. -/
def tableWrite : Code .standard 96 := ram[
    address ← inverse + mask; *address ← zero;
    if population = inner then [
      if rank < square then [
        temporary ← rank + one; *address ← temporary;
        address ← table + rank; *address ← mask ] else [ rank ← rank ];
      rank ← rank + one ] else [ rank ← rank ];
    mask ← mask + one ]

/-- One complete table iteration, including the actual population scan. -/
def tableBody : Code .standard 96 := .seq populationCode tableWrite

/-- Materialize both tables, explicitly initializing every inverse-table cell. -/
def tablesCode : Code .standard 96 :=
  .seq (ram[ mask ← #0; rank ← #0 ]) (.loop (.lt mask masks) tableBody)

/-- Initialize the three digit accumulators and their positional weights. -/
def splitHead : Code .standard 96 := ram[
  residue ← index; maskAcc ← #0; outerAcc ← #0; innerAcc ← #0;
  maskPower ← #1; outerPower ← #1; innerPower ← #1; level ← #0 ]

/-- One base-seven digit, with only ordinary native arithmetic and control. -/
def splitBody : Code .standard 96 := ram[
    digit ← residue % seven; residue ← residue / seven;
    if digit < three then [
      temporary ← digit * outerPower; outerAcc ← outerAcc + temporary;
      outerPower ← outerPower * three ] else [
      digit ← digit - three; temporary ← digit * innerPower;
      innerAcc ← innerAcc + temporary; innerPower ← innerPower * four;
      maskAcc ← maskAcc + maskPower ];
    maskPower ← maskPower * two; level ← level + one ]

/-- Decode a base-seven string into its inner mask and compressed base-three/base-four
offsets, in increasing level order. Every division, remainder, product and increment is native. -/
def splitCode : Code .standard 96 := .seq splitHead (.loop (.lt level levels) splitBody)

/-- Read a real matrix cell only after checking the padded row/column against `N`.
In particular, the potentially oversized row-major product is inside the guard. -/
def readCell (rightSide : Bool) : Code .standard 96 :=
  .seq (ram[
    address ← inverse + maskAcc; rank ← *address; value ← #0 ])
    (.branch (.lt zero rank)
      (.seq (ram[ rank ← rank - one ])
        (.seq (if rightSide then ram[ block ← rank % root ] else ram[ block ← rank / root ])
          (ram[
            temporary ← band * root; block ← temporary + block;
            row ← block * outerSize; row ← row + outerAcc;
            if row < rows then [
              ⟪if rightSide then ram[
                  address ← innerAcc * rows; address ← address + row;
                  temporary ← rows * columns; address ← address + temporary ]
                else ram[ address ← row * columns; address ← address + innerAcc ]⟫;
              address ← address + four; address ← snapshot + address; value ← *address
            ] else [ value ← value ] ])))
      (ram[ value ← value ]))

/-- Actual header and counter initialization for each band. -/
def prepareHead : Code .standard 96 := ram[
  address ← #1; *address ← levels; index ← #0 ]

/-- Decode, guard, load and store one band-array entry. -/
def prepareBody (rightSide : Bool) : Code .standard 96 := ram[
  ⟪splitCode⟫; ⟪readCell rightSide⟫;
  address ← index + two; *address ← value; index ← index + one ]

/-- Prepare every entry of one low-workspace band array, including all zero padding. -/
def prepareBand (rightSide : Bool) : Code .standard 96 :=
  .seq prepareHead (.loop (.lt index cells) (prepareBody rightSide))

/-- Set up the actual encoder-output copy, including its catalogue address arithmetic. -/
def collectHead (rightSide : Bool) : Code .standard 96 := ram[
  copySrc ← cells + two;
  ⟪if rightSide then ram[ temporary ← bands + band ] else ram[ temporary ← band ]⟫;
  temporary ← temporary * leaves; temporary ← catalogue + temporary;
  copyDst ← temporary; copyLen ← leaves ]

/-- Copy the actual encoder output to this band's shared catalogue entry. -/
def collectBand (rightSide : Bool) : Code .standard 96 :=
  .seq (collectHead rightSide) (ArrayCopy.program.rename copyRegisters)

/-- Prepare, encode and collect one shared band, then advance its counter. -/
def bandBody (rightSide : Bool) : Code .standard 96 :=
  .seq (.seq (prepareBand rightSide)
    (.seq ((Encoding.program rightSide).rename encoderRegisters) (collectBand rightSide)))
    (ram[ band ← band + one ])

/-- Each row/column band calls the actual unchanged finite native encoder exactly once. -/
def encodeBands (rightSide : Bool) : Code .standard 96 :=
  .seq (ram[ band ← #0 ]) (.loop (.lt band bands) (bandBody rightSide))

/-- Restore the complete original initialized input after all low-workspace calls. -/
def restoreInput : Code .standard 96 := ram[
  copySrc ← snapshot; copyDst ← #0; copyLen ← prefixSize;
  ⟪ArrayCopy.program.rename copyRegisters⟫ ]

/-- One fixed finite native program for the entire band-preparation component. Halt returns
`catalogue`, the base address of the shared encodings; it is appended by `Code.program`. -/
def program : Code .standard 96 :=
  .seq header (.seq saveInput (.seq countCode (.seq tablesCode
    (.seq (encodeBands false) (.seq (encodeBands true) restoreInput)))))

end

/-! ### Header loads, native powers and concrete band addresses -/

@[expose] public section

attribute [local wram_arith] wordBudget catalogueBase tableBase inverseBase snapshotBase inputEnd
  Encoding.scratchBase Encoding.outputBase

/-- Renaming the actual power routine has no instruction overhead and changes only its
accumulator, counter and constant-one register. -/
theorem exec_powerCode {w : ℕ} (v b n : Fin 96)
    (hinj : Function.Injective (powerRegisters v b n)) (B M : ℕ) (hB : 1 ≤ B)
    (x : Data 96) (hb : x.regs b = B) (hn : x.regs n = M)
    (hfit : Fits w (B ^ M + M + 2)) :
    ∃ y, ExecWithin w (powerCode v b n) x y (4 * M + 5) ∧
      y.regs v = B ^ M ∧ y.regs one = 1 ∧ y.mem = x.mem ∧
      (∀ i, i ≠ v → i ≠ counter → i ≠ one → y.regs i = x.regs i) := by
  obtain ⟨y, he, hv, _, ho, hm, -⟩ :=
    Power.exec_rename (powerRegisters v b n) hinj B M hB x hb hn hfit
  exact ⟨y, he, hv, ho, hm, fun _ hv' hc ho' =>
    he.regs_eq (Power.preserves_rename (powerRegisters v b n) hv' hc ho')⟩

/-- Scalar parameters loaded from the three actual input headers and small constants. -/
structure BasicParameters (L m N : ℕ) (x : Data 96) : Prop where
  /-- Input depth. -/
  levels : x.regs levels = L
  /-- Input inner cardinality. -/
  inner : x.regs inner = m
  /-- Input matrix dimension. -/
  rows : x.regs rows = N
  /-- Constant zero. -/
  zero : x.regs zero = 0
  /-- Constant one. -/
  one : x.regs one = 1
  /-- Constant two. -/
  two : x.regs two = 2
  /-- Constant three. -/
  three : x.regs three = 3
  /-- Constant four. -/
  four : x.regs four = 4
  /-- Constant seven. -/
  seven : x.regs seven = 7
  /-- Constant ten. -/
  ten : x.regs ten = 10

/-- The global numerical budget bounds every final header power and its exponent. -/
theorem power_fits {w L m N : ℕ} (hfit : Fits w (wordBudget L m N))
    (b n : ℕ) (hb : b ≤ 10) (hn : n ≤ L) : Fits w (b ^ n + n + 2) := by
  have hp : b ^ n ≤ 10 ^ L :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) hn)
  have hpos : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  dsimp only [wordBudget] at hfit
  fits

/-- All header powers are computed by five actual native loops. Their register embeddings
are injective and their complete cost is linear in the original depth. -/
theorem exec_headerPowers {w L m N : ℕ} (hm : m ≤ L) (x : Data 96)
    (hx : BasicParameters L m N x) (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w headerPowers x y (16 * L + 26) ∧ BasicParameters L m N y ∧
      y.regs columns = D m ∧ y.regs outerSize = N0 L m ∧ y.regs masks = 2 ^ L ∧
      y.regs cells = 7 ^ L ∧ y.regs leaves = 10 ^ L ∧ y.mem = x.mem := by
  have hL : Fits w (1 ^ L + L + 2) := power_fits hfit 1 L (by decide) le_rfl
  simp only [one_pow] at hL
  refine WP.exists_execWithin ?_
  unfold headerPowers
  wram_call (exec_powerCode columns four inner (by decide) 4 m (by decide))
    [power_fits hfit 4 m (by decide) hm] with x1 ⟨hD, ho1, hm1, hf1⟩
  wram_exec *
  wram_call (exec_powerCode outerSize three temporary (by decide) 3 (L - m) (by decide))
    [power_fits hfit 3 (L - m) (by decide) (Nat.sub_le _ _)] with x3 ⟨hN0, ho3, hm3, hf3⟩
  wram_call (exec_powerCode masks two levels (by decide) 2 L (by decide))
    [power_fits hfit 2 L (by decide) le_rfl] with x4 ⟨hS2, ho4, hm4, hf4⟩
  wram_call (exec_powerCode cells seven levels (by decide) 7 L (by decide))
    [power_fits hfit 7 L (by decide) le_rfl] with x5 ⟨hS7, ho5, hm5, hf5⟩
  wram_call (exec_powerCode leaves ten levels (by decide) 10 L (by decide))
    [power_fits hfit 10 L (by decide) le_rfl] with y ⟨hS10, ho6, hm6, hf6⟩
  exact ⟨by omega, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    hS10, hm6.trans (hm5.trans (hm4.trans (hm3.trans hm1)))⟩

/-- Concrete computed powers and addresses after native header initialization. -/
structure HeaderPost (L m N : ℕ) (x : Data 96) : Prop where
  /-- Original scalar headers and constants. -/
  fixed : BasicParameters L m N x
  /-- Thin dimension. -/
  columns : x.regs columns = D m
  /-- Outer block dimension. -/
  outerSize : x.regs outerSize = N0 L m
  /-- Complete mask scan range. -/
  masks : x.regs masks = 2 ^ L
  /-- Flat input length of each band array. -/
  cells : x.regs cells = 7 ^ L
  /-- Flat output length of each band encoding. -/
  leaves : x.regs leaves = 10 ^ L
  /-- Original initialized prefix length. -/
  prefixSize : x.regs prefixSize = inputEnd m N
  /-- Protected original-input copy address. -/
  snapshot : x.regs snapshot = snapshotBase L m N
  /-- Dense inverse-table address. -/
  inverse : x.regs inverse = inverseBase L m N
  /-- Selected-mask forward-table address. -/
  table : x.regs table = tableBase L m N
  /-- Shared band-encoding output address. -/
  catalogue : x.regs catalogue = catalogueBase L m N

/-- Header parameters are loaded from real memory, all five powers are computed natively,
and every concrete address calculation is charged. Header zero and all unrelated cells may
contain arbitrary words; initialization reads only addresses one through three. -/
theorem exec_header {w L m N : ℕ} (hm : m ≤ L) (x : Data 96)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w header x y (16 * L + 49) ∧ HeaderPost L m N y ∧ y.mem = x.mem := by
  have hfit' := hfit
  dsimp only [wordBudget] at hfit'
  have h256 : Fits w 256 := by fits
  have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have h2 : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have hlocal : Fits w (4 * (N * D m) + 8 * 10 ^ L + 16) := by fits
  unfold header headerLoads headerLayout
  wram_exec * [hL, hmemory, hN]
  wram_call (exec_headerPowers hm _ (by constructor <;> wram_simp) hfit)
    with z ⟨hbasic, hD, hN0, hS2, hS7, hS10, hzmem⟩
  wram_exec *
  refine ⟨?_, by wram_simp; exact hzmem⟩
  refine ⟨by regs_frame, by wram_simp [hD], by wram_simp [hN0], by wram_simp [hS2],
    by wram_simp [hS7], by wram_simp [hS10], ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    wram_simp [hD, hN0, hS2, hS7, hS10]
    wram_omega

end

/-! ### Mask population, counting and integer square root -/

public section

section
open MaskTable

/-- Popcount is a native loop, with a fit derived for each arithmetic operation from a
bound on its original mask and depth. No memory cell is touched. -/
theorem exec_population {w : ℕ} (L a : ℕ) (x : Data 96)
    (hl : x.regs levels = L) (ha : x.regs mask = a)
    (ho : x.regs one = 1) (ht : x.regs two = 2) (hfit : Fits w (a + L + 2)) :
    ∃ y, ExecWithin w populationCode x y (6 * L + 5) ∧
      y.regs population = MaskTable.population L a ∧ y.mem = x.mem ∧
      (∀ i, i ≠ residue → i ≠ population → i ≠ counter → i ≠ digit →
        y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data 96) : Prop :=
    y.mem = x.mem ∧ y.regs residue ≤ a ∧
      y.regs population + MaskTable.population (L - j) (y.regs residue) =
        MaskTable.population L a
  wram_exec * [populationCode]
  wram_loop_count P limit L cost 4 [hl]
  · intro j hjL v m hj ⟨hm, hr, hp⟩
    have hrec : MaskTable.population (L - j) (v residue) =
        v residue % 2 + MaskTable.population (L - (j + 1)) (v residue / 2) := by
      rw [show L - j = (L - (j + 1)) + 1 by omega, population_succ]
    have hpop := population_le L a
    wram_exec * [ho, ht, hj]
    wram_simp * [hj, hm]
    exact ⟨(Nat.div_le_self _ _).trans hr, by omega⟩
  · rintro v m - ⟨hymem, -, hypop⟩
    refine ⟨by omega, by simpa only [Nat.sub_self, population_zero, Nat.add_zero] using hypop,
      hymem, fun i hr hp' hc hd => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    wram_simp [hr, hp', hc]

/-- Scanning all masks computes `K L m`; neither that count nor a valid table is supplied
as an input. Every mask-counter and accepted-counter fit follows from the scan range. -/
theorem exec_countMasks {w : ℕ} (L m : ℕ) (x : Data 96)
    (hL : x.regs levels = L) (hm : x.regs inner = m) (hM : x.regs masks = 2 ^ L)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2) (hfit : Fits w (2 ^ L + L + 4)) :
    ∃ y, ExecWithin w countMasks x y ((6 * L + 11) * 2 ^ L + 4) ∧
      y.regs count = K L m ∧ y.regs mask = 2 ^ L ∧ y.mem = x.mem ∧
      (∀ i, i ≠ mask → i ≠ count → i ≠ residue → i ≠ population → i ≠ counter →
        i ≠ digit → y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data 96) : Prop := y.mem = x.mem ∧ y.regs count = prefixCount L m j
  wram_exec * [countMasks]
  wram_loop_count P limit (2 ^ L) cost (6 * L + 9) [hM]
  · simp [prefixCount_zero]
  · intro t htlt v m' ht ⟨hmem, hcount⟩
    have hpc := prefixCount_le L m t
    unfold countBody
    wram_call (exec_population L t _ (by wram_simp [hL]) (by wram_simp [ht])
      (by wram_simp [h1]) (by wram_simp [h2]) (by fits))
      with u ⟨hpop, humem, huf⟩
    have huc : u.regs count = prefixCount L m t :=
      (huf count (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hcount])
    have hum : u.regs inner = m :=
      (huf inner (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hm])
    have hu1 : u.regs one = 1 :=
      (huf one (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [h1])
    have hut : u.regs mask = t :=
      (huf mask (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [ht])
    wram_exec [hpop, huc, hum, hu1, hut] <;>
    · wram_simp [prefixCount_succ, hc, hut, huc]
      exact humem.trans (by wram_simp [hmem])
  · rintro v m' ht ⟨hymem, hycount⟩
    refine ⟨by nlinarith, by simpa only [prefixCount_full] using hycount, ht, hymem,
      fun i h1' h2' h3' h4' h5' h6' => ?_⟩
    rw [Data.havoc_regs_of_preserves (by
      revert i h1' h2' h3' h4' h5' h6'
      simp only [countBody, populationCode, Code.Preserves, Op.dest, Op.bin]
      decide)]
    wram_simp [h1', h2']

end

/-- The six-register square-root assignment is injective. -/
theorem rootRegisters_injective : Function.Injective rootRegisters := by decide

/-- Compute the floor square root and its square by renaming `NatSqrt.program` and charging one
final multiplication. The only intermediate bound is `4*k+4`, which covers `(sqrt k + 1)²`. -/
theorem exec_root {w : ℕ} (k : ℕ) (x : Data 96)
    (hk : x.regs count = k) (ho : x.regs one = 1) (hfit : Fits w (4 * k + 4)) :
    ∃ y, ExecWithin w rootCode x y (5 * Nat.sqrt k + 8) ∧
      y.regs root = Nat.sqrt k ∧ y.regs square = Nat.sqrt k * Nat.sqrt k ∧ y.mem = x.mem ∧
      (∀ i, i ≠ root → i ≠ square → i ≠ temporary → i ≠ limit → y.regs i = x.regs i) := by
  have hsq_le : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  refine WP.exists_execWithin ?_
  unfold rootCode
  wram_call (NatSqrt.exec_rename rootRegisters rootRegisters_injective x
    (by simpa only [rootRegisters, NatSqrt.arg, Matrix.cons_val_zero, hk] using hfit))
    with z ⟨hzroot, _, hzmem, hzone⟩
  have hpres (i : Fin 96) (hr : i ≠ root) (hs : i ≠ square) (ht : i ≠ temporary)
      (hl : i ≠ limit) (hone : i ≠ one) : z.regs i = x.regs i :=
    ‹ExecWithin _ _ _ z _›.regs_eq (by decide +revert)
  simp only [rootRegisters, NatSqrt.arg, NatSqrt.root, NatSqrt.one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk] at *
  wram_exec *
  wram_simp [hzroot, hzmem]
  intro i hr hs ht hl
  wram_simp [hs]
  by_cases hone : i = one
  · subst hone; exact hzone.trans ho.symm
  · exact hpres i hr hs ht hl hone

end

/-! ### Computed scalar parameters -/

@[expose] public section

/-- Registers containing the persistent header and concrete layout. -/
def headerRegisters : Finset (Fin 96) :=
  {levels, inner, rows, columns, outerSize, masks, cells, leaves, prefixSize,
    snapshot, inverse, table, catalogue, zero, one, two, three, four, seven, ten}

/-- The concrete layout survives any native execution that preserves its scalar registers. -/
theorem headerPost_reframe {L m N : ℕ} {x y : Data 96} (hx : HeaderPost L m N x)
    (h : ∀ i ∈ headerRegisters, y.regs i = x.regs i) : HeaderPost L m N y := by
  regs_frame

/-- Persistent concrete layout and the additional scalar results actually computed by
the mask-count/root/band-count code. No fit or execution bound is bundled here. -/
structure BandParameters (L m N : ℕ) (x : Data 96) : Prop extends HeaderPost L m N x where
  /-- Computed floor square root of the binomial count. -/
  root : x.regs root = K0 L m
  /-- Number of selected subset masks. -/
  square : x.regs square = K0 L m * K0 L m
  /-- Computed number of shared bands per side. -/
  bands : x.regs bands = numBands L m N

/-- All scalar parameters retained throughout preparation and encoder calls. -/
def parameterRegisters : Finset (Fin 96) := headerRegisters ∪ {root, square, bands}

/-- Preserve the computed parameters by preserving their actual registers. -/
theorem parameters_reframe {L m N : ℕ} {x y : Data 96} (hx : BandParameters L m N x)
    (h : ∀ i ∈ parameterRegisters, y.regs i = x.regs i) : BandParameters L m N y := by
  regs_frame

/-- A convenient local numerical bound, derived from the original global word budget. -/
theorem local_fits {w L m N : ℕ} (hfit : Fits w (wordBudget L m N)) :
    Fits w (16 * (L + N + N * D m + 2 ^ L + 10 ^ L + 1)) := by
  apply hfit.of_le
  unfold wordBudget
  nlinarith only [Nat.zero_le L, Nat.zero_le N, Nat.zero_le (N * D m),
    Nat.zero_le (2 ^ L), Nat.zero_le (10 ^ L),
    Nat.zero_le (2 * numBands L m N * 10 ^ L)]

/-- Compute the root and band counts with the actual native loops. -/
theorem exec_countCode {w L m N : ℕ} (x : Data 96)
    (hx : HeaderPost L m N x) (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w countCode x y ((6 * L + 16) * 2 ^ L + 16) ∧
      BandParameters L m N y ∧ y.mem = x.mem := by
  have hl := local_fits hfit
  have hK : K L m ≤ 2 ^ L := Nat.choose_le_two_pow _ _
  have hsqrt : Nat.sqrt (K L m) ≤ 2 ^ L := (Nat.sqrt_le_self _).trans hK
  have hB : K0 L m * N0 L m ≤ 7 ^ L := bandSize_le_seven_pow L m
  have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  refine WP.exists_execWithin ?_
  unfold countCode bandCount
  wram_call (exec_countMasks L m x hx.fixed.levels hx.fixed.inner hx.masks hx.fixed.one
    hx.fixed.two (by fits)) with c ⟨hcount, _, hcmem, _⟩
  wram_call (exec_root (K L m)) with r ⟨hroot, hsquare, hrmem, _⟩
  have hroot0 : r.regs root = K0 L m := by simpa only [K0] using hroot
  have hdivle : (N + K0 L m * N0 L m - 1) / (K0 L m * N0 L m) ≤ N + K0 L m * N0 L m :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  wram_exec *
  refine ⟨by nlinarith, ⟨by regs_frame, ?_, ?_, ?_⟩, hrmem.trans hcmem⟩
  · wram_simp [hroot0]
  · wram_simp [hsquare, K0]
  · wram_simp [numBands, bandSize]

end

/-! ### Materialization of the subset tables -/

@[expose] public section
open MaskTable

/-- The inverse word is initialized even for an unselected mask. Selected masks also write
one forward-table cell. This is only a mathematical description of the two native stores. -/
def tableStep (L m inv tab t : ℕ) (μ : ℕ → ℕ) : ℕ → ℕ :=
  let μ' := Function.update μ (inv + t) (lookup L m t)
  if lookup L m t = 0 then μ' else Function.update μ' (tab + prefixCount L m t) t

/-- The part of both tables computed after visiting `t` masks. The outside frame permits
arbitrary caller memory, including future query inputs and scratch regions. -/
structure TablesPrefix (L m inv tab t : ℕ) (initial current : ℕ → ℕ) : Prop where
  /-- Every visited inverse word has been initialized. -/
  inverse : ∀ a < t, current (inv + a) = lookup L m a
  /-- Every selected visited mask has been placed at its prefix rank. -/
  forward : ∀ a < t, lookup L m a ≠ 0 → current (tab + prefixCount L m a) = a
  /-- Only the two explicitly reserved table blocks may change. -/
  frame : ∀ a, ¬(inv ≤ a ∧ a < inv + 2 ^ L) → ¬(tab ≤ a ∧ a < tab + 2 ^ L) →
    current a = initial a

/-- Empty scan prefix, with no initialized-memory assumption. -/
theorem TablesPrefix.zero (L m inv tab : ℕ) (μ : ℕ → ℕ) :
    TablesPrefix L m inv tab 0 μ μ :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩

/-- The actual two stores extend the initialized table prefix by one mask. -/
theorem TablesPrefix.step {L m inv tab t : ℕ} {μ μ' : ℕ → ℕ}
    (h : TablesPrefix L m inv tab t μ μ') (ht : t < 2 ^ L)
    (hsep : inv + 2 ^ L ≤ tab) :
    TablesPrefix L m inv tab (t + 1) μ (tableStep L m inv tab t μ') := by
  have hr : prefixCount L m t < 2 ^ L := (prefixCount_le L m t).trans_lt ht
  constructor
  · intro a ha
    by_cases hat : a = t
    · subst a; update_simp [tableStep]
    · update_simp [tableStep]; exact h.inverse a (by omega)
  · intro a ha hselected
    by_cases hat : a = t
    · subst a; update_simp [tableStep]
    · have haold : a < t := by omega
      have hpop := (lookup_ne_zero_iff L m a).mp hselected |>.2.1
      have hless := prefixCount_lt hpop haold
      update_simp [tableStep]
      exact h.forward a haold hselected
  · intro a hi hf
    update_simp [tableStep]
    exact h.frame a hi hf

/-- Execute the stores after the population loop. The code neither searches a supplied
table nor receives a table-validity certificate. -/
theorem exec_tableWrite {w : ℕ} (L m inv tab t : ℕ) (x : Data 96)
    (ht : t < 2 ^ L) (hinv : x.regs inverse = inv) (htab : x.regs table = tab)
    (hmask : x.regs mask = t) (hrank : x.regs rank = prefixCount L m t)
    (hpop : x.regs population = MaskTable.population L t) (hm : x.regs inner = m)
    (hsq : x.regs square = K0 L m * K0 L m)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hfit : Fits w (inv + tab + 2 ^ L + 4)) :
    ∃ y, ExecWithin w tableWrite x y 10 ∧ y.mem = tableStep L m inv tab t x.mem ∧
      y.regs mask = t + 1 ∧ y.regs rank = prefixCount L m (t + 1) ∧
      (∀ i, i ≠ address → i ≠ temporary → i ≠ mask → i ≠ rank → y.regs i = x.regs i) := by
  have hbound := prefixCount_le L m t
  suffices ∃ y, ExecWithin w tableWrite x y 10 ∧ y.mem = tableStep L m inv tab t x.mem ∧
      y.regs mask = t + 1 ∧ y.regs rank = prefixCount L m (t + 1) by
    obtain ⟨y, he, hm', hmt, hrk⟩ := this
    refine ⟨y, he, hm', hmt, hrk, fun i ha htmp hm_ne hr_ne => he.regs_eq ?_⟩
    revert i ha htmp hm_ne hr_ne
    simp only [tableWrite, Code.Preserves, Op.dest, Op.bin]
    decide
  wram_exec * [tableWrite]
  · rename_i hp
    wram_simp [tableStep, lookup, ht, hp, hc, prefixCount_succ, Function.update_idem]
  · rename_i hp
    wram_simp [tableStep, lookup, ht, hp, hc, prefixCount_succ]
  · wram_simp [tableStep, lookup, ht, hc, prefixCount_succ, hrank, false_and]

/-- Persistent scalar parameters read by the table loops. These are register contents only;
there is no execution, fit or cost assumption in this postcondition. -/
structure TableParameters (L m inv tab : ℕ) (x : Data 96) : Prop where
  /-- Original depth. -/
  levels : x.regs levels = L
  /-- Original inner cardinality. -/
  inner : x.regs inner = m
  /-- Computed complete binary-mask range. -/
  masks : x.regs masks = 2 ^ L
  /-- Inverse-table base. -/
  inverse : x.regs inverse = inv
  /-- Forward-table base. -/
  table : x.regs table = tab
  /-- Computed number of selected masks. -/
  square : x.regs square = K0 L m * K0 L m
  /-- Constant zero. -/
  zero : x.regs zero = 0
  /-- Constant one. -/
  one : x.regs one = 1
  /-- Constant two. -/
  two : x.regs two = 2

/-- The complete native scan computes both tables, with all inner population scans and
outer controls charged. Outside memory may contain arbitrary caller data. -/
theorem exec_tables {w : ℕ} (L m inv tab : ℕ) (x : Data 96)
    (hx : TableParameters L m inv tab x) (hsep : inv + 2 ^ L ≤ tab)
    (hfit : Fits w (inv + tab + 2 ^ L + L + 4)) :
    ∃ y, ExecWithin w tablesCode x y ((6 * L + 17) * 2 ^ L + 4) ∧
      TableParameters L m inv tab y ∧
      (∀ a < 2 ^ L, y.mem (inv + a) = lookup L m a) ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        y.mem (tab + (pairRank gh).val) = (selectedMask gh).val) ∧
      (∀ a, ¬(inv ≤ a ∧ a < inv + 2 ^ L) → ¬(tab ≤ a ∧ a < tab + 2 ^ L) →
        y.mem a = x.mem a) := by
  let P (j : ℕ) (y : Data 96) : Prop :=
    y.regs rank = prefixCount L m j ∧ TablesPrefix L m inv tab j x.mem y.mem
  wram_exec * [tablesCode]
  wram_loop_count P limit (2 ^ L) cost (6 * L + 15) [hx.masks]
  · wram_simp
    exact Nat.zero_le _
  · exact ⟨by simp [prefixCount_zero], TablesPrefix.zero L m inv tab x.mem⟩
  · intro t htlt v m' ht ⟨hrank, hmem⟩
    unfold tableBody
    wram_call (exec_population L t _ (by wram_simp [hx.levels]) (by wram_simp [ht])
      (by wram_simp [hx.one]) (by wram_simp [hx.two]) (by fits))
      with u ⟨hpop, humem, huf⟩
    wram_call (exec_tableWrite (w := w) L m inv tab t)
      [htlt, hx.inverse, hx.table, ht, hrank, hpop, hx.inner, hx.square, hx.zero, hx.one]
      with z ⟨hzmem, hzt, hzr, _⟩
    refine ⟨by omega, hzt, hzr, ?_⟩
    rw [hzmem, humem, Data.havoc_mem]
    exact hmem.step htlt hsep
  · rintro v m' - ⟨-, hymem⟩
    refine ⟨by nlinarith, ⟨by wram_simp [hx.levels], by wram_simp [hx.inner],
      by wram_simp [hx.masks], by wram_simp [hx.inverse], by wram_simp [hx.table],
      by wram_simp [hx.square], by wram_simp [hx.zero], by wram_simp [hx.one],
      by wram_simp [hx.two]⟩, hymem.inverse, ?_, hymem.frame⟩
    intro gh
    have hlookup : lookup L m (selectedMask gh).val ≠ 0 := by rw [lookup_selectedMask]; omega
    simpa only [prefixCount_selectedMask] using
      hymem.forward (selectedMask gh).val (selectedMask gh).isLt hlookup

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
