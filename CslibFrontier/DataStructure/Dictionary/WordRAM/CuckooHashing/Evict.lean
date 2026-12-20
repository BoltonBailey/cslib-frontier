/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.DataStructure.Dictionary.Spec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.CuckooHashing.HashFamily
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.WramOmega

/-!
# Word-RAM Cuckoo Hashing: Memory Layout, Lookup, and Bounded Eviction

This module defines the contiguous Word-RAM memory layout, representation invariants, allocation and
initialization programs, deterministic two-probe lookup (`probeKeyCode`, `queryCode`), and bounded
two-table cuckoo displacement loop (`evictLoopCode`) for Pagh and Rodler's cuckoo hashing dictionary
[PaghRodler2004] backed by the regime-switched hash family from
`CslibFrontier.DataStructure.Dictionary.WordRAM.CuckooHashing.HashFamily` [Thorup2013].

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.space`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.spaceFactor`: Word-RAM memory footprint in
  words and its linear scale factor in `n_max + 1`.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.RepWithKeys`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.Rep`: insertion-order-indexed and
  existentially quantified Word-RAM representation invariants.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.allocSpan`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.initSetup`: bump-allocation span and
  randomized header/hash initialization subroutines.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.probeKeyCode`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.queryCode`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.queryStepsBound`: deterministic two-table
  slot probing, dictionary lookup subroutine, and `O_{c_exp}(1)` lookup step bound.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.evictLoopCode`: bounded two-table cuckoo
  displacement loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.space_le`: the total Word-RAM footprint is
  at most `spaceFactor c_exp * (n_max + 1)` words for every capacity `n_max : ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.Rep.unique`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.Rep.supported`: state uniqueness and
  memory-footprint framing for `Rep`.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.queryCode_execWithin`,
  `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.querySteps_le`: deterministic worst-case
  two-probe lookup specification preserving `RepWithKeys` and the in-memory seed, with step count at
  most `queryStepsBound c_exp` under `U ≤ max n_max 4 ^ c_exp`.
* `Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing.evictLoopCode_execWithin`: deterministic
  execution specification relating `evictLoopCode` to `pureEvict` and `evictRounds`.

## References

* [R. Pagh and F. F. Rodler, "Cuckoo hashing"][PaghRodler2004] (8 December 2003 author manuscript,
  Section 2, pp. 3–10).
* [M. Thorup, "Simple Tabulation, Fast Expanders, Double Tabulation, and High
  Independence"][Thorup2013] (FOCS 2013, pp. 90–99; `arXiv:1311.3121v2`, pp. 4–5, 11–13).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing

open Cslib.DataStructure.Dictionary.CuckooHashing
open Cslib.WordRAM
open Cslib.Probability
open Cslib.Probability.PMF
open Cslib.DataStructure.HashFamily.WordRAM
open scoped ENNReal

/-! ### Section 1: Memory layout, slot encoding, and representation invariants -/

/-- Base address of the hash pair region `[base + 20, t1Base base c_exp n_max)`. -/
@[expose, wram_arith]
def hashBase (base : ℕ) : ℕ :=
  base + 20

/-- Base address of the first cuckoo sub-table `T₁` of size `tableSize n_max`. -/
@[expose, wram_arith]
def t1Base (base c_exp n_max : ℕ) : ℕ :=
  hashBase base + hashPairSpace c_exp n_max

/-- Base address of the second cuckoo sub-table `T₂` of size `tableSize n_max`. -/
@[expose, wram_arith]
def t2Base (base c_exp n_max : ℕ) : ℕ :=
  t1Base base c_exp n_max + tableSize n_max

/-- Base address of the insertion-order key array `insKeys[0 .. n_max - 1]`. -/
@[expose, wram_arith]
def keysBase (base c_exp n_max : ℕ) : ℕ :=
  t2Base base c_exp n_max + tableSize n_max

/-- Base address of the insertion-order value array `insVals[0 .. n_max - 1]`. -/
@[expose, wram_arith]
def valsBase (base c_exp n_max : ℕ) : ℕ :=
  keysBase base c_exp n_max + n_max

/-- Total contiguous Word-RAM memory footprint `[base, base + space c_exp n_max)` in words. -/
@[expose, wram_arith]
def space (c_exp n_max : ℕ) : ℕ :=
  20 + hashPairSpace c_exp n_max + 2 * tableSize n_max + 2 * n_max

theorem le_space (c_exp n_max : ℕ) :
    77 ≤ space c_exp n_max := by
  wram_omega [le_hashPairSpace c_exp n_max, four_le_tableSize n_max]

/-- Constant factor `20 + hashPairSpaceFactor c_exp + 514` bounding `space c_exp n_max` by
`O_{c_exp}(n_max + 1)` across all `n_max : ℕ`. -/
@[expose]
def spaceFactor (c_exp : ℕ) : ℕ :=
  20 + hashPairSpaceFactor c_exp + 514

/-- Total memory footprint `space c_exp n_max` is `O_{c_exp}(n_max + 1)`: at most
`spaceFactor c_exp * (n_max + 1)` words for every `n_max : ℕ`. -/
theorem space_le (c_exp n_max : ℕ) :
    space c_exp n_max ≤ spaceFactor c_exp * (n_max + 1) := by
  have hhp := hashPairSpace_le c_exp n_max
  have hts := tableSize_le_sixtyFour_mul_max n_max
  have hmax : max n_max 4 ≤ 4 * (n_max + 1) := by omega
  dsimp only [space, spaceFactor]
  nlinarith

/-- Encode an optional `SlotEntry U` as a single machine word: `0` for `none` and `e.idx + 1` for
`some e`. -/
@[expose]
def encodeSlot {U : ℕ} : Option (SlotEntry U) → ℕ
  | none => 0
  | some e => e.idx + 1

@[simp]
theorem encodeSlot_none {U : ℕ} : encodeSlot (none : Option (SlotEntry U)) = 0 := rfl

@[simp]
theorem encodeSlot_some {U : ℕ} (e : SlotEntry U) : encodeSlot (some e) = e.idx + 1 := rfl

/-- Memory representation of the two cuckoo sub-tables `T₁` (at `t1Addr`) and `T₂` (at `t2Addr`).
-/
@[expose]
def TableSlotsRep {U M : ℕ} (t1Addr t2Addr : ℕ) (tbl : PureTable U (2 ^ M))
    (mem : ℕ → ℕ) : Prop :=
  (∀ b : Fin (2 ^ M), mem (t1Addr + b.val) = encodeSlot (tbl.t1 b)) ∧
  (∀ b : Fin (2 ^ M), mem (t2Addr + b.val) = encodeSlot (tbl.t2 b))

/-- Static header constants stored at `base + 0 .. 4` and `base + 6 .. 10`. -/
@[expose]
def HeaderConstsRep (base c_exp n_max U : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem base = n_max ∧
  mem (base + 1) = U ∧
  mem (base + 2) = tableBits n_max ∧
  mem (base + 3) = tableSize n_max ∧
  mem (base + 4) = maxEvictions n_max ∧
  mem (base + 6) = hashBase base ∧
  mem (base + 7) = t1Base base c_exp n_max ∧
  mem (base + 8) = t2Base base c_exp n_max ∧
  mem (base + 9) = keysBase base c_exp n_max ∧
  mem (base + 10) = valsBase base c_exp n_max

/-- Representation of the insertion-order arrays `insKeys` and `insVals` at `keysBase` and
`valsBase` realizing abstract dictionary state `s : Dictionary.State U`. -/
@[expose]
def KeysValsRep (base c_exp n_max U V : ℕ) (ks : List (Fin U)) (s : Dictionary.State U)
    (mem : ℕ → ℕ) : Prop :=
  ks.Nodup ∧
  ks.length ≤ n_max ∧
  mem (base + 5) = ks.length ∧
  (∀ u : Fin U, u ∈ ks ↔ u ∈ Dictionary.dom s) ∧
  (∀ (idx : ℕ) (h : idx < ks.length),
    mem (keysBase base c_exp n_max + idx) = (ks[idx]).val ∧
    s (ks[idx]) = some (mem (valsBase base c_exp n_max + idx))) ∧
  Dictionary.ValuesBounded V s

theorem KeysValsRep.card_dom_eq {base c_exp n_max U V : ℕ} {ks : List (Fin U)}
    {s : Dictionary.State U} {mem : ℕ → ℕ} (h : KeysValsRep base c_exp n_max U V ks s mem) :
    (Dictionary.dom s).card = ks.length := by
  rw [← (Finset.ext fun u => List.mem_toFinset.trans (h.2.2.2.1 u) : ks.toFinset = _),
    List.card_toFinset, List.dedup_eq_self.mpr h.1]

/-- Insertion-order-indexed representation invariant `RepWithKeys w base c_exp n_max U V ks s x`
for cuckoo hashing: stores the static header, the hash pair `θ_mem = extractSeed ... x.mem`, the
insertion-order key-value arrays `ks` for `s`, and a valid table placement `tbl` obtained by
replaying `ks` under `θ_mem`. -/
@[expose]
def RepWithKeys (w base c_exp n_max U V : ℕ) (ks : List (Fin U))
    (s : Dictionary.State U) (x : Data 19) : Prop :=
  let M := tableBits n_max
  let θ_mem := extractSeed (hashBase base) c_exp n_max U M x.mem
  x.Bounded w ∧
  x.regs 0 = base ∧
  HeaderConstsRep base c_exp n_max U x.mem ∧
  HashPairRep (hashBase base) c_exp n_max U M θ_mem x.mem ∧
  KeysValsRep base c_exp n_max U V ks s x.mem ∧
  ∃ tbl : PureTable U (2 ^ M),
    pureReplay (evalHash1 θ_mem) (evalHash2 θ_mem)
      (maxEvictions n_max) ks = some tbl ∧
    TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem

/-- Representation invariant `Rep w base c_exp n_max U V s x` for cuckoo hashing. -/
@[expose]
def Rep (w base c_exp n_max U V : ℕ) (s : Dictionary.State U) (x : Data 19) : Prop :=
  ∃ ks : List (Fin U), RepWithKeys w base c_exp n_max U V ks s x

theorem RepWithKeys.toRep {w base c_exp n_max U V : ℕ} {ks : List (Fin U)}
    {s : Dictionary.State U} {x : Data 19}
    (hrep : RepWithKeys w base c_exp n_max U V ks s x) :
    Rep w base c_exp n_max U V s x :=
  ⟨ks, hrep⟩

theorem RepWithKeys.extractSeed_mem_survivingSeeds {w base c_exp n_max U V : ℕ}
    {ks : List (Fin U)} {s : Dictionary.State U} {x : Data 19}
    (hrep : RepWithKeys w base c_exp n_max U V ks s x) :
    extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x.mem ∈
      survivingSeeds (Θ := Seed c_exp n_max U (tableBits n_max))
        evalHash1 evalHash2 (maxEvictions n_max) ks :=
  let ⟨_, _, _, _, _, _, hreplay, _⟩ := hrep
  mem_survivingSeeds.mpr (hreplay ▸ rfl)

theorem Rep.bounded {w base c_exp n_max U V : ℕ} {s : Dictionary.State U} {x : Data 19}
    (h : Rep w base c_exp n_max U V s x) : x.Bounded w :=
  let ⟨_, hbdd, _⟩ := h
  hbdd

/-- A machine state `x` represents at most one abstract dictionary state `s`. -/
theorem Rep.unique {w base c_exp n_max U V : ℕ}
    {s₁ s₂ : Dictionary.State U} {x : Data 19}
    (h₁ : Rep w base c_exp n_max U V s₁ x) (h₂ : Rep w base c_exp n_max U V s₂ x) :
    s₁ = s₂ := by
  obtain ⟨ks₁, _, _, _, _, hkv₁, _⟩ := h₁
  obtain ⟨ks₂, _, _, _, _, hkv₂, _⟩ := h₂
  obtain rfl : ks₁ = ks₂ := List.ext_getElem (hkv₁.2.2.1.symm.trans hkv₂.2.2.1)
    fun idx h1 h2 => Fin.ext ((hkv₁.2.2.2.2.1 idx h1).1.symm.trans (hkv₂.2.2.2.2.1 idx h2).1)
  funext u
  by_cases hu : u ∈ ks₁
  · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hu
    exact (hkv₁.2.2.2.2.1 idx hlt).2.trans (hkv₂.2.2.2.2.1 idx hlt).2.symm
  · rw [Dictionary.notMem_dom_iff.mp fun h => hu ((hkv₁.2.2.2.1 u).mpr h),
      Dictionary.notMem_dom_iff.mp fun h => hu ((hkv₂.2.2.2.1 u).mpr h)]

theorem RepWithKeys.supported {w base c_exp n_max U V : ℕ} {ks : List (Fin U)}
    {s : Dictionary.State U} {x x' : Data 19}
    (hreg0 : x'.regs 0 = x.regs 0)
    (hmem : ∀ a ∈ (Block.mk base (space c_exp n_max)).footprint, x'.mem a = x.mem a)
    (hbdd : x'.Bounded w)
    (hrep : RepWithKeys w base c_exp n_max U V ks s x) :
    RepWithKeys w base c_exp n_max U V ks s x' := by
  obtain ⟨_, h0, hhdr, hhash, hkv, tbl, hreplay, hslots⟩ := hrep
  have hθ_eq : extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x'.mem =
      extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x.mem :=
    extractSeed_congr_of_footprint fun a ha1 ha2 =>
      hmem a (Block.mem_footprint.mpr (by wram_omega))
  have hle_sp := le_space c_exp n_max
  have hlen_le : ks.length ≤ n_max := hkv.2.1
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  exact ⟨hbdd, by regs_frame, by struct_frame hhdr,
    hθ_eq ▸ hhash.congr_of_footprint (by mem_frame),
    by struct_frame hkv, tbl, hθ_eq ▸ hreplay, by struct_frame hslots⟩

/-- `Rep` depends only on `reg 0` and the owned memory block `[base, base + space c_exp n_max)`. -/
theorem Rep.supported {w base c_exp n_max U V : ℕ}
    {s : Dictionary.State U} {x x' : Data 19}
    (hreg0 : x'.regs 0 = x.regs 0)
    (hmem : ∀ a ∈ (Block.mk base (space c_exp n_max)).footprint, x'.mem a = x.mem a)
    (hbdd : x'.Bounded w)
    (hrep : Rep w base c_exp n_max U V s x) :
    Rep w base c_exp n_max U V s x' :=
  let ⟨ks, hrep_ks⟩ := hrep
  ⟨ks, hrep_ks.supported hreg0 hmem hbdd⟩

/-! ### Section 2: `allocSpan` and `initSetup` programs and specifications -/

/-- Subprogram loading `(1, M, 2 ^ M, MaxLoop, hashPairSpace, space)` into registers
`(6, 8, 9, 10, 11, 13)` while preserving `reg 0 .. 4` and all memory. -/
private def computeScaleCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (.op (.const 6 1))
  (.seq (.op (.const 8 (tableBits n_max)))
  (.seq (.op (.const 9 (tableSize n_max)))
  (.seq (.op (.const 10 (maxEvictions n_max)))
  (.seq (.op (.const 11 (hashPairSpace c_exp n_max)))
        (.op (.const 13 (space c_exp n_max)))))))

/-- `allocSpan` program: sets `reg 0 = base` and advances `reg 1` (`frontierReg`) to
`base + space c_exp n_max`. -/
def allocSpan (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (.op (.copy 0 1))
  (.seq (computeScaleCode c_exp n_max)
        (.op (.exactBin .add 1 0 13)))

/-- Exact step bound for `allocSpan`. -/
@[expose]
def spanSteps : ℕ :=
  8

theorem allocSpan_execWithin {w base c_exp n_max U : ℕ} {x : Data 19}
    (hfr : x.regs 1 = base) (h3 : x.regs 3 = n_max) (h4 : x.regs 4 = U)
    (hfit_end : Fits w (base + space c_exp n_max))
    (hfit_ev : Fits w (maxEvictions n_max)) :
    ∃ x₁ : Data 19,
      ExecWithin w (allocSpan c_exp n_max) x x₁ spanSteps ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base ∧
      x₁.regs 1 = base + space c_exp n_max ∧
      x₁.regs 3 = n_max ∧
      x₁.regs 4 = U := by
  have hM_lt : tableBits n_max < tableSize n_max := Nat.lt_two_pow_self
  have hsp : space c_exp n_max =
      20 + hashPairSpace c_exp n_max + 2 * tableSize n_max + 2 * n_max := rfl
  wram_exec * [allocSpan, spanSteps, computeScaleCode]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [h3], by wram_simp [h4]⟩

/-- Subprogram storing the static header constants `base + 0 .. 10`, saving `reg 1` (`frontierReg`)
at `base + 19`, and setting `(reg 0, reg 1, reg 2, reg 3) = (hashBase base, n_max, U, M)`. -/
private def writeHeaderAndAdvanceCode : Code .exact 19 :=
  .seq (.op (.store 0 3))
  (.seq (.op (.exactBin .add 12 0 6))
  (.seq (.op (.store 12 4))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.store 12 8))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.store 12 9))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.store 12 10))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.const 14 0))
  (.seq (.op (.store 12 14))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.const 15 20))
  (.seq (.op (.exactBin .add 16 0 15))
  (.seq (.op (.store 12 16))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.exactBin .add 17 16 11))
  (.seq (.op (.store 12 17))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.exactBin .add 17 17 9))
  (.seq (.op (.store 12 17))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.exactBin .add 17 17 9))
  (.seq (.op (.store 12 17))
  (.seq (.op (.exactBin .add 12 12 6))
  (.seq (.op (.exactBin .add 17 17 3))
  (.seq (.op (.store 12 17))
  (.seq (.op (.const 15 19))
  (.seq (.op (.exactBin .add 12 0 15))
  (.seq (.op (.store 12 1))
  (.seq (.op (.copy 0 16))
  (.seq (.op (.copy 1 3))
  (.seq (.op (.copy 2 4))
        (.op (.copy 3 8)))))))))))))))))))))))))))))))))))

private def restoreAfterHashInitCode : Code .exact 19 :=
  .seq (.op (.const 15 20))
  (.seq (.op (.exactBin .sub 0 0 15))
  (.seq (.op (.const 15 19))
  (.seq (.op (.exactBin .add 1 0 15))
        (.op (.load 1 1)))))

private def initSetupDetPrefix (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (computeScaleCode c_exp n_max)
  (.seq writeHeaderAndAdvanceCode
        (initTableHashPairCode c_exp n_max))

/-- Complete `initSetup` program for cuckoo hashing: populates the header, initializes the static
hash tables, samples the initial cuckoo hash pair `(h₁, h₂)`, and restores `base` and
`frontierReg`. -/
def initSetup (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (initSetupDetPrefix c_exp n_max)
  (.seq (resampleHashPairCode c_exp n_max (tableBits n_max))
        restoreAfterHashInitCode)

/-- Exact step bound for `initSetup`. -/
@[expose]
def setupSteps (c_exp n_max U : ℕ) : ℕ :=
  6 + 35 + initTableHashPairSteps c_exp n_max U (tableBits n_max) +
    resampleHashPairSteps c_exp n_max + 5

/-- Distributional execution specification for `resampleHashPairCode`. -/
private theorem resampleHashPairCode_execCodeDist {w hashBase c_exp n_max U M : ℕ} {x : Data 19}
    (htab : HashPairTableRep hashBase c_exp n_max U M x.mem)
    (h0 : x.regs 0 = hashBase)
    (hfit_end : Fits w (hashBase + hashPairSpace c_exp n_max))
    (hfit_q : Fits w (2 ^ Probability.trinomialDeg U M)) :
    let μ_res := (Prod.fst <$> resampleHashPairComp hashBase c_exp n_max U M x).eval
    ExecCodeDist w (resampleHashPairCode c_exp n_max M) x μ_res
      (resampleHashPairSteps c_exp n_max) ∧
    μ_res.map (fun y => extractSeed hashBase c_exp n_max U M y.mem) =
      seedLaw c_exp n_max U M ∧
    ∀ y ∈ μ_res.support,
      y.regs 0 = hashBase ∧
      HashPairRep hashBase c_exp n_max U M (extractSeed hashBase c_exp n_max U M y.mem) y.mem ∧
      (∀ a, (a < hashBase ∨ hashBase + hashPairSpace c_exp n_max ≤ a) → y.mem a = x.mem a) := by
  intro μ_res
  have hres := resampleHashPairCode_execRand (w := w) htab h0 hfit_end hfit_q
  refine ⟨by simpa only [μ_res, ProbComp.eval_map] using
      ExecCodeDist.of_execRand_le hres fun z hz => (mem_support_resampleHashPairComp htab h0 hz).1,
    by
      dsimp only [μ_res]
      rw [ProbComp.eval_map, PMF.map_comp]
      exact map_extractSeed_eval_resampleHashPairComp htab h0,
    fun y hy => ?_⟩
  dsimp only [μ_res] at hy
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact (mem_support_resampleHashPairComp htab h0 (ProbComp.support_eval _ ▸ hz)).2

/-- Couples a state distribution `μ : PMF (Data 19)` with its extracted in-memory seed. -/
noncomputable def coupleExtractedSeed (base c_exp n_max U : ℕ) (μ : PMF (Data 19)) :
    PMF (Seed c_exp n_max U (tableBits n_max) × Data 19) :=
  μ.map fun y => (extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem, y)

@[simp]
theorem map_snd_coupleExtractedSeed (base c_exp n_max U : ℕ) (μ : PMF (Data 19)) :
    (coupleExtractedSeed base c_exp n_max U μ).map Prod.snd = μ :=
  (PMF.map_comp _ _ _).trans (PMF.map_id _)

@[simp]
theorem map_fst_coupleExtractedSeed (base c_exp n_max U : ℕ) (μ : PMF (Data 19)) :
    (coupleExtractedSeed base c_exp n_max U μ).map Prod.fst =
      μ.map (fun y => extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem) :=
  PMF.map_comp _ _ _

theorem mem_support_coupleExtractedSeed {base c_exp n_max U : ℕ} {μ : PMF (Data 19)}
    {p : Seed c_exp n_max U (tableBits n_max) × Data 19}
    (hp : p ∈ (coupleExtractedSeed base c_exp n_max U μ).support) :
    p.1 = extractSeed (hashBase base) c_exp n_max U (tableBits n_max) p.2.mem ∧
    p.2 ∈ μ.support := by
  obtain ⟨_, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact ⟨rfl, hy⟩

/-- Coupled distributional specification for `initSetup`, directly returning the seed-coupled
initial distribution `ν₀`. -/
theorem initSetup_spec {w base c_exp n_max U V : ℕ} {x₁ : Data 19}
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs 0 = base)
    (hfr : x₁.regs 1 = base + space c_exp n_max)
    (h3 : x₁.regs 3 = n_max) (h4 : x₁.regs 4 = U)
    (hz : ∀ a ∈ (Block.mk base (space c_exp n_max)).footprint, x₁.mem a = 0)
    (hfit_ev : Fits w (maxEvictions n_max))
    (hfit_U : Fits w (max U 2 + 1))
    (hfit_q : Fits w (2 ^ Probability.trinomialDeg U (tableBits n_max))) :
    ∃ ν₀ : PMF (Seed c_exp n_max U (tableBits n_max) × Data 19),
      ExecCodeDist w (initSetup c_exp n_max) x₁ (ν₀.map Prod.snd) (setupSteps c_exp n_max U) ∧
      ν₀.map Prod.fst = seedLaw c_exp n_max U (tableBits n_max) ∧
      ∀ p ∈ ν₀.support,
        p.1 = extractSeed (hashBase base) c_exp n_max U (tableBits n_max) p.2.mem ∧
        p.2.regs 1 = base + space c_exp n_max ∧
        RepWithKeys w base c_exp n_max U V [] (Dictionary.empty U) p.2 ∧
        Modifies (Block.mk base (space c_exp n_max)).footprint x₁.mem p.2.mem := by
  have hfit_end : Fits w (base + space c_exp n_max) := hfr ▸ hx₁.1 1
  have hle_sp := le_space c_exp n_max
  have hle_hp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  have h4le := four_mul_max_le_tableSize n_max
  have hM_lt : tableBits n_max < tableSize n_max := Nat.lt_two_pow_self
  have ⟨d3, ⟨t_det, ht_det, he_det⟩, hd3_tab, hd3_0, hd3_hdr, hd3_m5, hd3_m19, hd3_frame⟩ :
      ∃ d3, ExecWithin w (initSetupDetPrefix c_exp n_max) x₁ d3
          (41 + initTableHashPairSteps c_exp n_max U (tableBits n_max)) ∧
        HashPairTableRep (hashBase base) c_exp n_max U (tableBits n_max) d3.mem ∧
        d3.regs 0 = hashBase base ∧ HeaderConstsRep base c_exp n_max U d3.mem ∧
        d3.mem (base + 5) = 0 ∧ d3.mem (base + 19) = base + space c_exp n_max ∧
        ∀ a, (a < base ∨ hashBase base + hashPairSpace c_exp n_max ≤ a) → d3.mem a = x₁.mem a := by
    wram_exec * [initSetupDetPrefix, computeScaleCode, writeHeaderAndAdvanceCode]
    refine WP.name fun d2 hd2 => ?_
    have hd2_hdr : HeaderConstsRep base c_exp n_max U d2.mem := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hd2] <;> rfl
    wram_call (initTableHashPairCode_execWithin (w := w) (hashBase := hashBase base)
        (c_exp := c_exp) (n_max := n_max) (U := U) (M := tableBits n_max)
        (by wram_simp [hd2, hashBase]) (by wram_simp [hd2]) (by wram_simp [hd2])
        (by wram_simp [hd2]) (by wram_omega) (by wram_omega) hfit_U hfit_q)
      with d3 ⟨hd3_tab, hd3_0, hd3_frame⟩
    exact ⟨by omega, hd3_tab, hd3_0, by struct_frame hd2_hdr,
      (hd3_frame _ (by wram_omega)).trans (by wram_simp [hd2]),
      (hd3_frame _ (by wram_omega)).trans (by wram_simp [hd2]),
      fun a ha => (hd3_frame a (by wram_omega)).trans (by mem_frame)⟩
  obtain ⟨hres_dist, hres_law, hres_supp⟩ :=
    resampleHashPairCode_execCodeDist (w := w) hd3_tab hd3_0 (by wram_omega) hfit_q
  let restoreFn : Data 19 → Data 19 := fun d =>
    ((((d.set 15 20).set 0 base).set 15 19).set 1 (base + 19)).set 1 (base + space c_exp n_max)
  let μ_init : PMF (Data 19) :=
    (Prod.fst <$> resampleHashPairComp (hashBase base) c_exp n_max U (tableBits n_max)
      d3).eval.map restoreFn
  have hfull_dist :
      ExecCodeDist w (initSetup c_exp n_max) x₁ μ_init (setupSteps c_exp n_max U) := by
    unfold initSetup restoreAfterHashInitCode setupSteps
    refine WP.Dist.execCodeDist ?_
    wram_rand_call he_det
    wram_rand_call hres_dist with z hz
    · wram_rand_exec [(hres_supp z hz).1,
        (hres_supp z hz).2.2 (base + 19) (by wram_omega) |>.trans hd3_m19, hashBase,
        Nat.add_sub_cancel]
    · exact ⟨by simp only [μ_init, restoreFn, ← PMF.bind_pure_comp, Function.comp_def],
        by exact_mod_cast (by omega : t_det + (resampleHashPairSteps c_exp n_max + 5) ≤ _)⟩
  refine ⟨coupleExtractedSeed base c_exp n_max U μ_init, by simpa using hfull_dist,
    ((map_fst_coupleExtractedSeed ..).trans (PMF.map_comp ..)).trans hres_law, fun ⟨θ₀, y⟩ hp => ?_⟩
  obtain ⟨hp1, hy⟩ := mem_support_coupleExtractedSeed hp
  obtain ⟨z₀, hz₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  have hz₀_out := (hres_supp z₀ hz₀).2.2
  have hrmem : (restoreFn z₀).mem = z₀.mem := rfl
  exact ⟨hp1, by wram_simp [restoreFn], ⟨hfull_dist.bounded hx₁ _ hy, by wram_simp [restoreFn],
    by struct_frame hd3_hdr, (hres_supp z₀ hz₀).2.1, ⟨List.nodup_nil, Nat.zero_le _, by mem_frame,
      fun _ => by simp [Dictionary.dom_empty], fun _ h => by simp at h,
      Dictionary.valuesBounded_empty U V⟩, PureTable.empty U (2 ^ tableBits n_max), rfl,
    by mem_frame, by mem_frame⟩, by mem_frame⟩

/-! ### Section 3: Base-shifted hash wrappers, `probeKeyCode`, and `queryCode` -/

/-- Encode `Option ℕ` as a single machine word (`0` for `none` and `v + 1` for `some v`). -/
@[expose]
def encodeOptionNat : Option ℕ → ℕ
  | none => 0
  | some v => v + 1

/-- Decode a single machine word into `Option ℕ` (`0` as `none` and `v + 1` as `some v`). -/
@[expose]
def decodeOptionNat : ℕ → Option ℕ
  | 0 => none
  | v + 1 => some v

@[simp]
theorem decodeOptionNat_encodeOptionNat (o : Option ℕ) :
    decodeOptionNat (encodeOptionNat o) = o := by
  cases o <;> rfl

private def shiftToHashBaseCode : Code .exact 19 :=
  .seq (.op (.const 15 20))
       (.op (.exactBin .add 0 0 15))

private def unshiftFromHashBaseCode : Code .exact 19 :=
  .seq (.op (.const 15 20))
       (.op (.exactBin .sub 0 0 15))

/-- Evaluates `h₁(u)` (`second = false`) or `h₂(u)` (`second = true`) with `reg 0 = base` and
`reg 1 = u.val`, placing the bucket index in `reg 2` and restoring `reg 0 = base` without modifying
memory. -/
private def evalHashAtBaseCode (second : Bool) (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq shiftToHashBaseCode
  (.seq (cond second (evalHash2Code c_exp n_max) (evalHash1Code c_exp n_max))
        unshiftFromHashBaseCode)

/-- Resamples `(h₁, h₂)` with `reg 0 = base` and restores `reg 0 = base`. -/
def resampleAtBaseCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq shiftToHashBaseCode
  (.seq (resampleHashPairCode c_exp n_max (tableBits n_max))
        unshiftFromHashBaseCode)

private def evalHashAtBaseSteps (c_exp n_max U : ℕ) : ℕ :=
  evalHashSteps c_exp n_max U (tableBits n_max) + 4

/-- Step bound for `resampleAtBaseCode`. -/
@[expose]
def resampleAtBaseSteps (c_exp n_max : ℕ) : ℕ :=
  resampleHashPairSteps c_exp n_max + 4

private theorem evalHashAtBaseCode_execWithin (second : Bool) {w base c_exp n_max U : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {u : Fin U} {x : Data 19}
    (hrep : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (h0 : x.regs 0 = base)
    (h1 : x.regs 1 = u.val)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    ∃ y : Data 19,
      ExecWithin w (evalHashAtBaseCode second c_exp n_max) x y
        (evalHashAtBaseSteps c_exp n_max U) ∧
      y.regs 0 = base ∧
      y.regs 2 = (cond second (evalHash2 θ u) (evalHash1 θ u)).val ∧
      y.mem = x.mem := by
  have hle_sp := le_space c_exp n_max
  have hfit_hp : Fits w (hashBase base + hashPairSpace c_exp n_max) := by wram_omega
  unfold evalHashAtBaseCode evalHashAtBaseSteps shiftToHashBaseCode unshiftFromHashBaseCode
  wram_exec * [show base + 20 = hashBase base from rfl]
  cases second <;>
    (first
      | wram_call (evalHash1Code_execWithin u hrep (by wram_simp) (by wram_simp [h1]) hw hfit_hp)
          with s2 ⟨hs2_0, -, hs2_2, -, hs2_mem⟩
      | wram_call (evalHash2Code_execWithin u hrep (by wram_simp) (by wram_simp [h1]) hw hfit_hp)
          with s2 ⟨hs2_0, -, hs2_2, -, hs2_mem⟩) <;>
    wram_exec * [hashBase, Nat.add_sub_cancel] <;>
    wram_simp [hs2_2, hs2_mem, Bool.cond_false, Bool.cond_true]

/-- Distributional execution specification for `resampleAtBaseCode`. -/
theorem resampleAtBaseCode_execCodeDist {w base c_exp n_max U : ℕ} {x : Data 19}
    (htab : HashPairTableRep (hashBase base) c_exp n_max U (tableBits n_max) x.mem)
    (h0 : x.regs 0 = base)
    (hfit_end : Fits w (base + space c_exp n_max))
    (hfit_q : Fits w (2 ^ Probability.trinomialDeg U (tableBits n_max))) :
    ∃ μ_res : PMF (Data 19),
      ExecCodeDist w (resampleAtBaseCode c_exp n_max) x μ_res (resampleAtBaseSteps c_exp n_max) ∧
      μ_res.map (fun y => extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem) =
        seedLaw c_exp n_max U (tableBits n_max) ∧
      ∀ y ∈ μ_res.support,
        y.regs 0 = base ∧
        HashPairRep (hashBase base) c_exp n_max U (tableBits n_max)
          (extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem) y.mem ∧
        (∀ a, (a < hashBase base ∨
          hashBase base + hashPairSpace c_exp n_max ≤ a) → y.mem a = x.mem a) := by
  have hle_sp := le_space c_exp n_max
  set s1 := (x.set 15 20).set 0 (hashBase base)
  obtain ⟨hres_dist, hres_law, hres_supp⟩ :=
    resampleHashPairCode_execCodeDist (w := w) (x := s1) htab (by wram_simp [s1]) (by wram_omega)
      hfit_q
  let unshiftFn : Data 19 → Data 19 := fun d => (d.set 15 20).set 0 base
  refine ⟨(Prod.fst <$> resampleHashPairComp (hashBase base) c_exp n_max U (tableBits n_max)
      s1).eval.map unshiftFn, ?_, (PMF.map_comp ..).trans hres_law, fun y hy => ?_⟩
  · unfold resampleAtBaseCode shiftToHashBaseCode unshiftFromHashBaseCode resampleAtBaseSteps
    wram_rand_exec [h0, show base + 20 = hashBase base from rfl]
    wram_rand_call hres_dist with z hz
    · wram_rand_exec [(hres_supp z hz).1, hashBase, Nat.add_sub_cancel]
    · refine ⟨by simp only [unshiftFn, ← PMF.bind_pure_comp, Function.comp_def], ?_⟩
      exact_mod_cast (by omega : 2 + (resampleHashPairSteps c_exp n_max + 2) ≤ _)
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨by wram_simp [unshiftFn], (hres_supp z hz).2⟩

/-- Helper subprogram that loads `mem[base + off]` into `reg dst` using `reg 15` as scratch. -/
@[expose]
def loadHeaderCode (dst : Fin 19) (off : ℕ) : Code .exact 19 :=
  .seq (.op (.const 15 off))
  (.seq (.op (.exactBin .add dst 0 15))
        (.op (.load dst dst)))

theorem loadHeaderCode_exec {w base off : ℕ} (dst : Fin 19) {x : Data 19}
    (h0 : x.regs 0 = base)
    (hfit_off : Fits w off)
    (hfit_addr : Fits w (base + off)) :
    Exec w (loadHeaderCode dst off) x
      (((x.set 15 off).set dst (base + off)).set dst (x.mem (base + off))) 3 := by
  wram_exec * [loadHeaderCode]

/-- Helper subprogram that stores `reg src` into `mem[base + off]` using `reg 15, 16` as scratch. -/
@[expose]
def storeHeaderCode (off : ℕ) (src : Fin 19) : Code .exact 19 :=
  .seq (.op (.const 15 off))
  (.seq (.op (.exactBin .add 16 0 15))
        (.op (.store 16 src)))

theorem storeHeaderCode_exec {w base off : ℕ} (src : Fin 19) {x : Data 19}
    (h0 : x.regs 0 = base)
    (hne15 : src ≠ 15) (hne16 : src ≠ 16)
    (hfit_off : Fits w off)
    (hfit_addr : Fits w (base + off)) :
    Exec w (storeHeaderCode off src) x
      (((x.set 15 off).set 16 (base + off)).write (base + off) (x.regs src)) 3 := by
  wram_exec * [storeHeaderCode]

/-- Helper subprogram that stores constant `val` into `mem[base + off]` using `reg 15, 16, 18` as
scratch. -/
@[expose]
def storeHeaderConstCode (off val : ℕ) : Code .exact 19 :=
  .seq (.op (.const 18 val))
       (storeHeaderCode off 18)

/-- Branches on `0 < mem[base + off]` using `reg 15, 16` as scratch. -/
@[expose]
def branchHeaderPosCode (off : ℕ) (posCode zeroCode : Code .exact 19) : Code .exact 19 :=
  .seq (loadHeaderCode 16 off)
  (.seq (.op (.const 15 0))
        (.branch (.lt 15 16) posCode zeroCode))

private def probeCheckOccupiedCode : Code .exact 19 :=
  .seq (.op (.const 15 1))
  (.seq (.op (.exactBin .sub 17 17 15))
  (.seq (loadHeaderCode 16 9)
  (.seq (.op (.exactBin .add 16 16 17))
  (.seq (.op (.load 16 16))
  (.seq (loadHeaderCode 18 11)
  (.branch (.eq 16 18)
    (.seq (storeHeaderConstCode 13 1)
          (storeHeaderCode 14 17))
    (.op (.const 15 0))))))))

/-- Probes sub-table `T₁` (`second = false`) or `T₂` (`second = true`) for the key `u` stored in
`mem[base + 11]`. If the probed slot holds `some e` with `e.key = u`, sets `mem[base + 13] = 1`
and `mem[base + 14] = e.idx`; otherwise leaves `mem[base + 13]` and `mem[base + 14]` unchanged. -/
private def probeTableSlotCode (second : Bool) (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (loadHeaderCode 1 11)
  (.seq (evalHashAtBaseCode second c_exp n_max)
  (.seq (loadHeaderCode 16 (cond second 8 7))
  (.seq (.op (.exactBin .add 16 16 2))
  (.seq (.op (.load 17 16))
  (.seq (.op (.const 15 0))
  (.branch (.lt 15 17)
    probeCheckOccupiedCode
    (.op (.const 15 0))))))))

private def probeTableSlotSteps (c_exp n_max U : ℕ) : ℕ :=
  evalHashAtBaseSteps c_exp n_max U + 31

private theorem probeTableSlotCode_execWithin (second : Bool) {w base c_exp n_max U : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    {tbl : PureTable U (2 ^ tableBits n_max)} {u : Fin U} {x : Data 19}
    (hhdr : HeaderConstsRep base c_exp n_max U x.mem)
    (hrep_hash : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (hslots : TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem)
    (htiv : TableIdxValid ks tbl)
    (hlen_le : ks.length ≤ n_max)
    (hmem_keys : ∀ idx (hlt : idx < ks.length),
      x.mem (keysBase base c_exp n_max + idx) = ks[idx].val)
    (h0 : x.regs 0 = base)
    (hm11 : x.mem (base + 11) = u.val)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    let slotOpt := cond second (tbl.t2 (evalHash2 θ u)) (tbl.t1 (evalHash1 θ u))
    ∃ y : Data 19,
      ExecWithin w (probeTableSlotCode second c_exp n_max) x y
        (probeTableSlotSteps c_exp n_max U) ∧
      y.regs 0 = base ∧
      y.mem (base + 13) =
        (match slotOpt with
         | some e => if e.key = u then 1 else x.mem (base + 13)
         | none => x.mem (base + 13)) ∧
      y.mem (base + 14) =
        (match slotOpt with
         | some e => if e.key = u then e.idx else x.mem (base + 14)
         | none => x.mem (base + 14)) ∧
      (∀ a, a ≠ base + 13 → a ≠ base + 14 → y.mem a = x.mem a) := by
  intro slotOpt
  have ⟨_, _, _, _, _, _, hm7, hm8, hm9, _⟩ := hhdr
  have hle_sp := le_space c_exp n_max
  have hhp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  let tableBase := cond second (t2Base base c_exp n_max) (t1Base base c_exp n_max)
  let b := cond second (evalHash2 θ u) (evalHash1 θ u)
  have hb_lt := b.isLt
  have ⟨hoff_le, hm_ptr, htb_hi, hslot_mem⟩ :
      cond second 8 7 ≤ 10 ∧ x.mem (base + cond second 8 7) = tableBase ∧
      tableBase + 2 ^ tableBits n_max ≤ base + space c_exp n_max ∧
      x.mem (tableBase + b.val) = encodeSlot slotOpt := by
    cases second <;> dsimp only [tableBase, b, slotOpt, Bool.cond_false, Bool.cond_true] <;>
      exact ⟨by decide, by first | exact hm7 | exact hm8, by wram_omega [hts],
        by first | exact hslots.1 _ | exact hslots.2 _⟩
  unfold probeTableSlotCode probeTableSlotSteps probeCheckOccupiedCode loadHeaderCode
    storeHeaderConstCode storeHeaderCode
  wram_exec *
  wram_call (evalHashAtBaseCode_execWithin second (u := u) hrep_hash (by regs_frame) (by wram_simp)
      hw hfit_end)
    with s2 ⟨hs2_0, hs2_2, hs2_mem⟩
  change s2.regs 2 = b.val at hs2_2
  cases hslot_eq : slotOpt with
  | none =>
    wram_exec * [hs2_mem, hm_ptr, hslot_mem, hslot_eq, encodeSlot_none]
    exact ⟨by regs_frame, by mem_frame, by mem_frame, by mem_frame⟩
  | some e =>
    obtain ⟨hidx_lt, hkey_idx⟩ : e.idx < ks.length ∧ ks[e.idx]? = some e.key := by
      cases second <;> first
        | exact htiv e (Or.inl ⟨evalHash1 θ u, hslot_eq⟩)
        | exact htiv e (Or.inr ⟨evalHash2 θ u, hslot_eq⟩)
    by_cases hku : e.key = u <;>
      wram_exec * [hs2_mem, hm_ptr, hslot_mem, hslot_eq, encodeSlot_some, hm9, hmem_keys _ hidx_lt,
        Option.some.inj (List.getElem?_eq_getElem hidx_lt ▸ hkey_idx), hku, Fin.val_inj,
        Nat.add_sub_cancel] <;>
      exact ⟨by regs_frame, by wram_simp [hku, hs2_mem], by wram_simp [hku, hs2_mem], by mem_frame⟩

/-- Two-probe cuckoo lookup (`probeKeyCode`): probes `T₁[h₁(u)]`, and if `u` is not found in `T₁`,
probes `T₂[h₂(u)]`. Stores `foundFlag ∈ {0, 1}` in `mem[base + 13]` and `foundIdx` in
`mem[base + 14]`. -/
def probeKeyCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (storeHeaderConstCode 13 0)
  (.seq (probeTableSlotCode false c_exp n_max)
  (.seq (loadHeaderCode 16 13)
  (.seq (.op (.const 15 0))
  (.branch (.eq 16 15)
    (probeTableSlotCode true c_exp n_max)
    (.op (.const 15 0))))))

/-- Step bound for `probeKeyCode`. -/
def probeKeySteps (c_exp n_max U : ℕ) : ℕ :=
  2 * probeTableSlotSteps c_exp n_max U + 12

theorem probeKeyCode_execWithin {w base c_exp n_max U : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    {tbl : PureTable U (2 ^ tableBits n_max)} {u : Fin U} {x : Data 19}
    (hhdr : HeaderConstsRep base c_exp n_max U x.mem)
    (hrep_hash : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (hslots : TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem)
    (htiv : TableIdxValid ks tbl)
    (hlen_le : ks.length ≤ n_max)
    (hmem_keys : ∀ idx (hlt : idx < ks.length),
      x.mem (keysBase base c_exp n_max + idx) = ks[idx].val)
    (h0 : x.regs 0 = base)
    (hm11 : x.mem (base + 11) = u.val)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    ∃ y : Data 19,
      ExecWithin w (probeKeyCode c_exp n_max) x y (probeKeySteps c_exp n_max U) ∧
      y.regs 0 = base ∧
      (match lookupEntry (evalHash1 θ) (evalHash2 θ) tbl u with
       | some e => y.mem (base + 13) = 1 ∧ y.mem (base + 14) = e.idx
       | none => y.mem (base + 13) = 0) ∧
      (∀ a, a ≠ base + 13 → a ≠ base + 14 → y.mem a = x.mem a) := by
  have hle_sp := le_space c_exp n_max
  have hhp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  unfold probeKeyCode probeKeySteps storeHeaderConstCode storeHeaderCode loadHeaderCode
  wram_exec *
  refine WP.name fun s1 hs1 => ?_
  wram_call (probeTableSlotCode_execWithin false (by struct_frame hhdr)
      (hrep_hash.congr_of_ge_hashBase (by mem_frame)) (by struct_frame hslots) htiv hlen_le
      (by mem_frame) (by regs_frame) (by mem_frame) hw hfit_end)
    with s2 ⟨hs2_0, hs2_13, hs2_14, hs2_frame⟩
  rw [(by mem_frame : s1.mem (base + 13) = 0)] at hs2_13
  by_cases hfound1 : ∃ e₁, tbl.t1 (evalHash1 θ u) = some e₁ ∧ e₁.key = u
  · obtain ⟨e₁, ht1, hk1⟩ := hfound1
    simp only [Bool.cond_false, ht1, hk1, ↓reduceIte] at hs2_13 hs2_14
    wram_exec *
    exact ⟨by regs_frame, by simp [lookupEntry, ht1, hk1, hs2_13, hs2_14], by mem_frame⟩
  · have hs2_13_eq : s2.mem (base + 13) = 0 := by
      cases ht1 : tbl.t1 (evalHash1 θ u) <;> simp_all
    wram_exec *
    wram_call (probeTableSlotCode_execWithin true (by struct_frame hhdr)
        (hrep_hash.congr_of_ge_hashBase (by mem_frame)) (by struct_frame hslots) htiv hlen_le
        (by mem_frame) (by regs_frame) (by mem_frame) hw hfit_end)
      with s5 ⟨hs5_0, hs5_13, hs5_14, hs5_frame⟩
    dsimp only [Bool.cond_true, Data.set] at hs5_13 hs5_14
    refine ⟨by omega, hs5_0, ?_, by mem_frame⟩
    dsimp only [lookupEntry]
    cases ht1 : tbl.t1 (evalHash1 θ u) <;> cases ht2 : tbl.t2 (evalHash2 θ u) <;> simp_all
    all_goals split_ifs <;> simp_all

private def queryFoundBranchCode : Code .exact 19 :=
  .seq (loadHeaderCode 17 14)
  (.seq (loadHeaderCode 16 10)
  (.seq (.op (.exactBin .add 16 16 17))
  (.seq (.op (.load 16 16))
  (.seq (.op (.const 15 1))
        (.op (.exactBin .add 2 16 15))))))

/-- Lookup operation (`queryCode`): stores `u.val` from `reg 3` into `mem[base + 11]`, runs
`probeKeyCode`, and writes `encodeOptionNat (s u)` into `reg 2`. -/
def queryCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (storeHeaderCode 11 3)
  (.seq (probeKeyCode c_exp n_max)
        (branchHeaderPosCode 13 queryFoundBranchCode (.op (.const 2 0))))

/-- Step bound for `queryCode`. -/
def querySteps (c_exp n_max U : ℕ) : ℕ :=
  probeKeySteps c_exp n_max U + 19

theorem queryCode_execWithin {w base c_exp n_max U V : ℕ}
    {ks : List (Fin U)} {s : Dictionary.State U}
    {u : Fin U} {x : Data 19}
    (hrep : RepWithKeys w base c_exp n_max U V ks s x)
    (h3 : x.regs 3 = u.val)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max))
    (hfit_V : Fits w V) :
    ∃ y : Data 19,
      ExecWithin w (queryCode c_exp n_max) x y (querySteps c_exp n_max U) ∧
      y.regs 2 = encodeOptionNat (s u) ∧
      RepWithKeys w base c_exp n_max U V ks s y ∧
      extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem =
        extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x.mem ∧
      Modifies (Block.mk base (space c_exp n_max)).footprint x.mem y.mem := by
  obtain ⟨hx_bdd, h0, hhdr, hhash, hkv, tbl, hreplay, hslots⟩ := hrep
  obtain ⟨hnodup, hlen_le, _, hdom_iff, hkv_idx, hvb⟩ := id hkv
  have hle_sp := le_space c_exp n_max
  have hhp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  unfold queryCode querySteps branchHeaderPosCode queryFoundBranchCode storeHeaderCode
    loadHeaderCode
  refine WP.exists_execWithin (WP.bounded hx_bdd ?_)
  wram_exec *
  refine WP.name fun s1 hs1 => ?_
  wram_call (probeKeyCode_execWithin (ks := ks) (tbl := tbl) (u := u)
      (by struct_frame hhdr) (hhash.congr_of_ge_hashBase (by mem_frame)) (by struct_frame hslots)
      (pureReplay_tableIdxValid hnodup hreplay) hlen_le
      (fun idx hlt => by have := (hkv_idx idx hlt).1; mem_frame)
      (by regs_frame) (by mem_frame) hw hfit_end)
    with s2 ⟨hs2_0, hs2_lookup, hs2_frame⟩
  have hs2_seed_x : extractSeed (hashBase base) c_exp n_max U (tableBits n_max) s2.mem =
      extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x.mem :=
    extractSeed_congr_of_ge_hashBase (by mem_frame)
  have hs2_hdr : HeaderConstsRep base c_exp n_max U s2.mem := by struct_frame hhdr
  have hs2_kv : KeysValsRep base c_exp n_max U V ks s s2.mem := by struct_frame hkv
  have hfin (y : Data 19) (hb : y.Bounded w) (hy0 : y.regs 0 = base) (hym : y.mem = s2.mem) :
      RepWithKeys w base c_exp n_max U V ks s y ∧
        extractSeed (hashBase base) c_exp n_max U (tableBits n_max) y.mem =
          extractSeed (hashBase base) c_exp n_max U (tableBits n_max) x.mem ∧
        Modifies (Block.mk base (space c_exp n_max)).footprint x.mem y.mem :=
    ⟨⟨hb, hy0, hym ▸ hs2_hdr, hym ▸ hs2_seed_x ▸ hhash.congr_of_ge_hashBase (by mem_frame),
      hym ▸ hs2_kv, tbl, hym ▸ hs2_seed_x ▸ hreplay,
      hym ▸ (by struct_frame hslots : TableSlotsRep _ _ tbl s2.mem)⟩,
      hym ▸ hs2_seed_x, hym ▸ (by mem_frame)⟩
  by_cases hmem : u ∈ ks
  · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [pureReplay_lookupEntry_of_mem hnodup hreplay hlt] at hs2_lookup
    have hsu := (hs2_kv.2.2.2.2.1 idx hlt).2
    have hv_lt : s2.mem (valsBase base c_exp n_max + idx) < V := hvb _ _ hsu
    wram_exec * [hs2_lookup.1, hs2_lookup.2, hs2_hdr.2.2.2.2.2.2.2.2.2]
    exact fun hb => ⟨by omega, by wram_simp [hsu, encodeOptionNat], hfin _ hb (by regs_frame) rfl⟩
  · rw [pureReplay_lookupEntry_of_notMem hnodup hreplay hmem] at hs2_lookup
    have hsu : s u = none := Dictionary.notMem_dom_iff.mp fun h => hmem ((hdom_iff u).mpr h)
    wram_exec *
    exact fun hb => ⟨by omega, by wram_simp [hsu, encodeOptionNat], hfin _ hb (by regs_frame) rfl⟩

/-! ### Section 4: Bounded cuckoo eviction loop (`putTableSlotCode`, `evictLoopCode`) -/

private def putDisplacedBranchCode : Code .exact 19 :=
  .seq (.op (.const 15 1))
  (.seq (.op (.exactBin .sub 17 17 15))
  (.seq (storeHeaderCode 12 17)
  (.seq (loadHeaderCode 16 9)
  (.seq (.op (.exactBin .add 16 16 17))
  (.seq (.op (.load 17 16))
  (.seq (storeHeaderCode 11 17)
        (storeHeaderConstCode 16 1)))))))

private def putSlotSwapCode (second : Bool) (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (loadHeaderCode 1 11)
  (.seq (evalHashAtBaseCode second c_exp n_max)
  (.seq (loadHeaderCode 16 (cond second 8 7))
  (.seq (.op (.exactBin .add 16 16 2))
  (.seq (.op (.load 17 16))
  (.seq (loadHeaderCode 18 12)
  (.seq (.op (.const 15 1))
  (.seq (.op (.exactBin .add 18 18 15))
        (.op (.store 16 18)))))))))

private def putTableSlotCode (second : Bool) (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (putSlotSwapCode second c_exp n_max)
  (.seq (.op (.const 15 0))
  (.branch (.lt 15 17)
    putDisplacedBranchCode
    (storeHeaderConstCode 16 0)))

private def putTableSlotSteps (c_exp n_max U : ℕ) : ℕ :=
  evalHashAtBaseSteps c_exp n_max U + 35

private theorem putTableSlotCode_execWithin (second : Bool) {w base c_exp n_max U : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    {tbl : PureTable U (2 ^ tableBits n_max)} {e : SlotEntry U} {x : Data 19}
    (hhdr : HeaderConstsRep base c_exp n_max U x.mem)
    (hrep_hash : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (hslots : TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem)
    (htiv : TableIdxValid ks tbl)
    (he : e.idx < ks.length ∧ ks[e.idx]? = some e.key)
    (hlen_le : ks.length ≤ n_max)
    (hmem_keys : ∀ idx (hlt : idx < ks.length),
      x.mem (keysBase base c_exp n_max + idx) = ks[idx].val)
    (h0 : x.regs 0 = base)
    (hm11 : x.mem (base + 11) = e.key.val)
    (hm12 : x.mem (base + 12) = e.idx)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    let res := cond second (putT2 (evalHash2 θ) tbl e) (putT1 (evalHash1 θ) tbl e)
    ∃ y : Data 19,
      ExecWithin w (putTableSlotCode second c_exp n_max) x y
        (putTableSlotSteps c_exp n_max U) ∧
      y.regs 0 = base ∧
      TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) res.1 y.mem ∧
      TableIdxValid ks res.1 ∧
      (match res.2 with
       | none => y.mem (base + 16) = 0
       | some e_old =>
         y.mem (base + 16) = 1 ∧ y.mem (base + 11) = e_old.key.val ∧
           y.mem (base + 12) = e_old.idx ∧
           e_old.idx < ks.length ∧ ks[e_old.idx]? = some e_old.key) ∧
      (∀ a, a ≠ base + 11 → a ≠ base + 12 → a ≠ base + 16 →
        (a < t1Base base c_exp n_max ∨ keysBase base c_exp n_max ≤ a) → y.mem a = x.mem a) := by
  intro res
  have ⟨_, _, _, _, _, _, hm7, hm8, hm9, _⟩ := hhdr
  have hle_sp := le_space c_exp n_max
  have hle_hp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  have he_idx : e.idx < n_max := lt_of_lt_of_le he.1 hlen_le
  let tableBase := cond second (t2Base base c_exp n_max) (t1Base base c_exp n_max)
  let b₀ := cond second (evalHash2 θ e.key) (evalHash1 θ e.key)
  let slotFn := cond second tbl.t2 tbl.t1
  have hb_lt := b₀.isLt
  have ⟨hptr_lt, hm_ptr, htb_ge, htb_le, hslots_side, hres2⟩ :
      cond second 8 7 < 20 ∧ x.mem (base + cond second 8 7) = tableBase ∧
      t1Base base c_exp n_max ≤ tableBase ∧
      tableBase + 2 ^ tableBits n_max ≤ keysBase base c_exp n_max ∧
      (∀ b : Fin (2 ^ tableBits n_max), x.mem (tableBase + b.val) = encodeSlot (slotFn b)) ∧
      res.2 = slotFn b₀ := by
    cases second <;> dsimp only [res, tableBase, slotFn, b₀, putT1, putT2, Bool.cond_false,
      Bool.cond_true] <;>
      exact ⟨by decide, by first | exact hm7 | exact hm8, by wram_omega, by wram_omega [hts],
        by first | exact hslots.1 | exact hslots.2, rfl⟩
  have hslots_post (m : ℕ → ℕ) (hm_self : m (tableBase + b₀.val) = e.idx + 1)
      (hm_other : ∀ a, a ≠ base + 11 → a ≠ base + 12 → a ≠ base + 16 →
        a ≠ tableBase + b₀.val → m a = x.mem a) :
      TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) res.1 m := by
    have hoth {a : ℕ} (h1 : t1Base base c_exp n_max ≤ a) (h2 : a ≠ tableBase + b₀.val) :
        m a = x.mem a := hm_other a (by wram_omega) (by wram_omega) (by wram_omega) h2
    have h1 (b : Fin (2 ^ tableBits n_max)) :
        m (tableBase + b.val) = encodeSlot (Function.update slotFn b₀ (some e) b) := by
      rcases eq_or_ne b b₀ with rfl | hb
      · simp [hm_self]
      · exact (hoth (by wram_omega) (fun h => hb (Fin.ext (by omega)))).trans
          ((hslots_side b).trans (Function.update_of_ne hb (some e) slotFn ▸ rfl))
    cases second
    · dsimp only [tableBase, Bool.cond_false] at hoth
      exact ⟨h1, fun b => (hoth (by wram_omega) (by wram_omega [b.isLt, b₀.isLt, hts])).trans
        (hslots.2 b)⟩
    · dsimp only [tableBase, Bool.cond_true] at hoth
      exact ⟨fun b => (hoth (by wram_omega) (by wram_omega [b.isLt, b₀.isLt, hts])).trans
        (hslots.1 b), h1⟩
  have htiv_res : TableIdxValid ks res.1 := by
    cases second <;> rintro d (⟨b, hb⟩ | ⟨b, hb⟩) <;>
      dsimp only [res, putT1, putT2, Bool.cond_false, Bool.cond_true] at hb
    · exact if h : b = evalHash1 θ e.key then Option.some.inj (by simpa [h] using hb) ▸ he
        else htiv d (Or.inl ⟨b, by simpa [Function.update_of_ne h] using hb⟩)
    · exact htiv d (Or.inr ⟨b, hb⟩)
    · exact htiv d (Or.inl ⟨b, hb⟩)
    · exact if h : b = evalHash2 θ e.key then Option.some.inj (by simpa [h] using hb) ▸ he
        else htiv d (Or.inr ⟨b, by simpa [Function.update_of_ne h] using hb⟩)
  unfold putTableSlotCode putTableSlotSteps putSlotSwapCode putDisplacedBranchCode
    storeHeaderConstCode storeHeaderCode loadHeaderCode
  wram_exec *
  wram_call (evalHashAtBaseCode_execWithin second (u := e.key) hrep_hash (by regs_frame)
      (by wram_simp) hw hfit_end)
    with s2 ⟨hs2_0, hs2_2, hs2_mem⟩
  change s2.regs 2 = b₀.val at hs2_2
  rw [hres2]
  cases hold : slotFn b₀ with
  | none =>
    wram_exec * [hs2_mem, hm_ptr, hm12, hslots_side b₀, hold, encodeSlot_none]
    exact ⟨by regs_frame, hslots_post _ (by mem_frame) (by mem_frame), htiv_res,
      by mem_frame, by mem_frame⟩
  | some e_old =>
    obtain ⟨hidx_lt, hkey_idx⟩ : e_old.idx < ks.length ∧ ks[e_old.idx]? = some e_old.key := by
      cases second <;> first
        | exact htiv e_old (Or.inl ⟨evalHash1 θ e.key, hold⟩)
        | exact htiv e_old (Or.inr ⟨evalHash2 θ e.key, hold⟩)
    wram_exec * [hs2_mem, hm_ptr, hm12, hslots_side b₀, hold, encodeSlot_some, hm9,
      hmem_keys _ hidx_lt, Option.some.inj (List.getElem?_eq_getElem hidx_lt ▸ hkey_idx),
      Nat.add_sub_cancel]
    exact ⟨by regs_frame, hslots_post _ (by mem_frame) (by mem_frame), htiv_res,
      ⟨by mem_frame, by mem_frame, by mem_frame, hidx_lt, hkey_idx⟩, by mem_frame⟩

private def decHeader15Code : Code .exact 19 :=
  .seq (loadHeaderCode 17 15)
  (.seq (.op (.const 15 1))
  (.seq (.op (.exactBin .sub 17 17 15))
        (storeHeaderCode 15 17)))

private def evictRoundBodyCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq (putTableSlotCode false c_exp n_max)
  (.seq (branchHeaderPosCode 16 (putTableSlotCode true c_exp n_max) (.op (.const 15 0)))
        decHeader15Code)

private def evictRoundSteps (c_exp n_max U : ℕ) : ℕ :=
  2 * putTableSlotSteps c_exp n_max U + 15

private theorem evictRoundBodyCode_execWithin {w base c_exp n_max U fuel : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    {tbl : PureTable U (2 ^ tableBits n_max)} {e : SlotEntry U} {x : Data 19}
    (hhdr : HeaderConstsRep base c_exp n_max U x.mem)
    (hrep_hash : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (hslots : TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem)
    (htiv : TableIdxValid ks tbl)
    (he : e.idx < ks.length ∧ ks[e.idx]? = some e.key)
    (hlen_le : ks.length ≤ n_max)
    (hmem_keys : ∀ idx (hlt : idx < ks.length),
      x.mem (keysBase base c_exp n_max + idx) = ks[idx].val)
    (h0 : x.regs 0 = base)
    (hm11 : x.mem (base + 11) = e.key.val)
    (hm12 : x.mem (base + 12) = e.idx)
    (hm15 : x.mem (base + 15) = fuel + 1)
    (hfit_fuel : Fits w fuel)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    let res := pureEvictRound (evalHash1 θ) (evalHash2 θ) tbl e
    ∃ y : Data 19,
      ExecWithin w (evictRoundBodyCode c_exp n_max) x y (evictRoundSteps c_exp n_max U) ∧
      y.regs 0 = base ∧
      HeaderConstsRep base c_exp n_max U y.mem ∧
      HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ y.mem ∧
      TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) res.1 y.mem ∧
      TableIdxValid ks res.1 ∧
      y.mem (base + 15) = fuel ∧
      (match res.2 with
       | none => y.mem (base + 16) = 0
       | some e' =>
         y.mem (base + 16) = 1 ∧ y.mem (base + 11) = e'.key.val ∧ y.mem (base + 12) = e'.idx ∧
           e'.idx < ks.length ∧ ks[e'.idx]? = some e'.key) ∧
      (∀ a, a ≠ base + 11 → a ≠ base + 12 → a ≠ base + 15 → a ≠ base + 16 →
        (a < t1Base base c_exp n_max ∨ keysBase base c_exp n_max ≤ a) → y.mem a = x.mem a) := by
  intro res
  have hle_sp := le_space c_exp n_max
  have hle_hp := le_hashPairSpace c_exp n_max
  have hts : tableSize n_max = 2 ^ tableBits n_max := rfl
  unfold evictRoundBodyCode evictRoundSteps branchHeaderPosCode decHeader15Code
    storeHeaderCode loadHeaderCode
  refine WP.exists_execWithin ?_
  wram_call (putTableSlotCode_execWithin false hhdr hrep_hash hslots htiv he hlen_le hmem_keys
      h0 hm11 hm12 hw hfit_end)
    with s1 ⟨hs1_0, hs1_slots, hs1_tiv, hs1_out, hs1_frame⟩
  rcases hput1 : putT1 (evalHash1 θ) tbl e with ⟨tbl₁, _ | e₁⟩ <;>
    simp only [Bool.cond_false, hput1] at hs1_slots hs1_tiv hs1_out
  · simp only [res, pureEvictRound, hput1]
    wram_exec * [Nat.add_sub_cancel, (by mem_frame : s1.mem (base + 15) = fuel + 1)]
    exact ⟨by regs_frame, by struct_frame hhdr, hrep_hash.congr_of_footprint (by mem_frame),
      by struct_frame hs1_slots, hs1_tiv, by mem_frame, by mem_frame, by mem_frame⟩
  · simp only [res, pureEvictRound, hput1]
    obtain ⟨hs1_16, hs1_11, hs1_12, he₁⟩ := hs1_out
    wram_exec *
    wram_call (putTableSlotCode_execWithin true (by struct_frame hhdr)
        (hrep_hash.congr_of_footprint (by mem_frame)) hs1_slots hs1_tiv he₁ hlen_le
        (by mem_frame) (by regs_frame) hs1_11 hs1_12 hw hfit_end)
      with s4 ⟨hs4_0, hs4_slots, hs4_tiv, hs4_out, hs4_frame⟩
    dsimp only [Bool.cond_true] at hs4_slots hs4_tiv hs4_out
    wram_exec * [Nat.add_sub_cancel, (by mem_frame : s4.mem (base + 15) = fuel + 1)]
    refine ⟨by regs_frame, by struct_frame hhdr, hrep_hash.congr_of_footprint (by mem_frame),
      by struct_frame hs4_slots, hs4_tiv, by mem_frame, ?_, by mem_frame⟩
    rcases hput2 : (putT2 (evalHash2 θ) tbl₁ e₁).2 with _ | e₂ <;> rw [hput2] at hs4_out
    · mem_frame
    · exact ⟨by mem_frame, by mem_frame, by mem_frame, hs4_out.2.2.2.1, hs4_out.2.2.2.2⟩

private def syncEvictCondCode : Code .exact 19 :=
  .seq (loadHeaderCode 16 16)
  (.seq (loadHeaderCode 17 15)
  (.seq (.op (.exactBin .mul 17 16 17))
        (.op (.const 18 0))))

private theorem syncEvictCondCode_exec {w base c_exp n_max act fuel : ℕ} {x : Data 19}
    (h0 : x.regs 0 = base)
    (hm15 : x.mem (base + 15) = fuel)
    (hm16 : x.mem (base + 16) = act)
    (hact : act ≤ 1)
    (hfit_fuel : Fits w fuel)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    ∃ y : Data 19,
      Exec w syncEvictCondCode x y 8 ∧
      y.regs 0 = base ∧
      y.regs 17 = act * fuel ∧
      y.regs 18 = 0 ∧
      y.mem = x.mem := by
  have hle_sp := le_space c_exp n_max
  have hfit_prod : Fits w (act * fuel) := by
    fits [(Nat.mul_le_mul_right fuel hact).trans_eq (Nat.one_mul fuel)]
  wram_exec * [syncEvictCondCode, loadHeaderCode]
  exact ⟨by regs_frame, by wram_simp, by wram_simp, rfl⟩

private def evictLoopInner (c_exp n_max : ℕ) : Code .exact 19 :=
  .loop (.lt 18 17) (.seq (evictRoundBodyCode c_exp n_max) syncEvictCondCode)

/-- Bounded cuckoo eviction loop (`evictLoopCode`): executes up to `remFuel = mem[base + 15]`
displacement rounds starting from `(curKey = mem[base + 11], curIdx = mem[base + 12])` with
`activeFlag = mem[base + 16] = 1`. -/
def evictLoopCode (c_exp n_max : ℕ) : Code .exact 19 :=
  .seq syncEvictCondCode (evictLoopInner c_exp n_max)

/-- Step bound per displacement round in `evictLoopCode`. -/
def evictIterSteps (c_exp n_max U : ℕ) : ℕ :=
  evictRoundSteps c_exp n_max U + 10

private theorem evictLoopInner_execWithin {w base c_exp n_max U : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    (hlen_le : ks.length ≤ n_max)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    ∀ (fuel : ℕ) {tbl : PureTable U (2 ^ tableBits n_max)} {e : SlotEntry U} {x : Data 19},
      HeaderConstsRep base c_exp n_max U x.mem →
      HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem →
      TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem →
      TableIdxValid ks tbl →
      (e.idx < ks.length ∧ ks[e.idx]? = some e.key) →
      (∀ idx (hlt : idx < ks.length), x.mem (keysBase base c_exp n_max + idx) = ks[idx].val) →
      x.regs 0 = base →
      x.regs 17 = fuel →
      x.regs 18 = 0 →
      x.mem (base + 11) = e.key.val →
      x.mem (base + 12) = e.idx →
      x.mem (base + 15) = fuel →
      x.mem (base + 16) = 1 →
      Fits w fuel →
      ∃ y : Data 19,
        ExecWithin w (evictLoopInner c_exp n_max) x y
          (evictRounds (evalHash1 θ) (evalHash2 θ) fuel tbl e *
            evictIterSteps c_exp n_max U + 2) ∧
        y.regs 0 = base ∧
        HeaderConstsRep base c_exp n_max U y.mem ∧
        HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ y.mem ∧
        (match pureEvict (evalHash1 θ) (evalHash2 θ) fuel tbl e with
         | some tbl' =>
           y.mem (base + 16) = 0 ∧
           TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl' y.mem ∧
           TableIdxValid ks tbl'
         | none =>
           y.mem (base + 16) = 1) ∧
        (∀ a, a ≠ base + 11 → a ≠ base + 12 → a ≠ base + 15 → a ≠ base + 16 →
          (a < t1Base base c_exp n_max ∨ keysBase base c_exp n_max ≤ a) → y.mem a = x.mem a)
  | 0, tbl, e, x, hhdr, hhash, _, _, _, _, h0, h17, h18, _, _, _, hm16, _ =>
    ⟨x, ⟨2, by simp [evictRounds], Exec.loop_exit (by simp [Cond.Holds, h17, h18])⟩,
      h0, hhdr, hhash, hm16, fun _ _ _ _ _ _ => rfl⟩
  | fuel + 1, tbl, e, x, hhdr, hhash, hslots, htiv, he, hmem_keys,
      h0, h17, h18, hm11, hm12, hm15, _, hfit_fuel1 => by
    have hfit_fuel : Fits w fuel := by fits
    obtain ⟨s1, he_bd, hs1_0, hs1_hdr, hs1_hash, hs1_slots, hs1_tiv, hs1_15, hs1_res, hs1_frame⟩ :=
      evictRoundBodyCode_execWithin (fuel := fuel) hhdr hhash hslots htiv he hlen_le hmem_keys
        h0 hm11 hm12 hm15 hfit_fuel hw hfit_end
    unfold pureEvict evictRounds
    rcases hround : pureEvictRound (evalHash1 θ) (evalHash2 θ) tbl e with ⟨tbl', _ | e'⟩
    · rw [hround] at hs1_slots hs1_tiv hs1_res
      obtain ⟨s2, he_sync, hs2_0, hs2_17, hs2_18, hs2_mem⟩ :=
        syncEvictCondCode_exec (act := 0) hs1_0 hs1_15 hs1_res (Nat.zero_le 1) hfit_fuel hfit_end
      exact ⟨s2, ((he_bd.seq he_sync.within).loop_iter (by simp [Cond.Holds, h17, h18])
        (ExecWithin.loop_exit (by simp [Cond.Holds, hs2_17, hs2_18]))).mono (by
          dsimp only [evictIterSteps]
          omega), hs2_0, hs2_mem ▸ hs1_hdr, hs2_mem ▸ hs1_hash,
        ⟨hs2_mem ▸ hs1_res, hs2_mem ▸ hs1_slots, hs1_tiv⟩, hs2_mem ▸ hs1_frame⟩
    · rw [hround] at hs1_slots hs1_tiv hs1_res
      obtain ⟨hs1_16, hs1_11, hs1_12, he'⟩ := hs1_res
      obtain ⟨s2, he_sync, hs2_0, hs2_17, hs2_18, hs2_mem⟩ :=
        syncEvictCondCode_exec (act := 1) hs1_0 hs1_15 hs1_16 le_rfl hfit_fuel hfit_end
      rw [← hs2_mem] at hs1_hdr hs1_hash hs1_slots hs1_11 hs1_12 hs1_15 hs1_16 hs1_frame
      obtain ⟨y, he_rec, hy_0, hy_hdr, hy_hash, hy_res, hy_frame⟩ :=
        evictLoopInner_execWithin hlen_le hw hfit_end fuel hs1_hdr hs1_hash hs1_slots hs1_tiv
          he' (by mem_frame) hs2_0 (Nat.one_mul fuel ▸ hs2_17) hs2_18 hs1_11 hs1_12 hs1_15 hs1_16
          hfit_fuel
      exact ⟨y, ((he_bd.seq he_sync.within).loop_iter (by simp [Cond.Holds, h17, h18])
        he_rec).mono (by
          simp only [evictIterSteps, Nat.add_mul, Nat.one_mul]
          omega), hy_0, hy_hdr, hy_hash, hy_res, by mem_frame⟩

/-- Deterministic execution specification for `evictLoopCode`, bounding steps in terms of
`evictRounds` and relating the post-state to `pureEvict`. -/
theorem evictLoopCode_execWithin {w base c_exp n_max U fuel : ℕ}
    {θ : Seed c_exp n_max U (tableBits n_max)} {ks : List (Fin U)}
    {tbl : PureTable U (2 ^ tableBits n_max)} {e : SlotEntry U} {x : Data 19}
    (hhdr : HeaderConstsRep base c_exp n_max U x.mem)
    (hrep_hash : HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ x.mem)
    (hslots : TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl x.mem)
    (htiv : TableIdxValid ks tbl)
    (he : e.idx < ks.length ∧ ks[e.idx]? = some e.key)
    (hlen_le : ks.length ≤ n_max)
    (hmem_keys : ∀ idx (hlt : idx < ks.length),
      x.mem (keysBase base c_exp n_max + idx) = ks[idx].val)
    (h0 : x.regs 0 = base)
    (hm11 : x.mem (base + 11) = e.key.val)
    (hm12 : x.mem (base + 12) = e.idx)
    (hm15 : x.mem (base + 15) = fuel)
    (hm16 : x.mem (base + 16) = 1)
    (hfit_fuel : Fits w fuel)
    (hw : 2 * Probability.trinomialDeg U (tableBits n_max) ≤ w)
    (hfit_end : Fits w (base + space c_exp n_max)) :
    ∃ y : Data 19,
      ExecWithin w (evictLoopCode c_exp n_max) x y
        (evictRounds (evalHash1 θ) (evalHash2 θ) fuel tbl e *
          evictIterSteps c_exp n_max U + 10) ∧
      y.regs 0 = base ∧
      HeaderConstsRep base c_exp n_max U y.mem ∧
      HashPairRep (hashBase base) c_exp n_max U (tableBits n_max) θ y.mem ∧
      (match pureEvict (evalHash1 θ) (evalHash2 θ) fuel tbl e with
       | some tbl' =>
         y.mem (base + 16) = 0 ∧
         TableSlotsRep (t1Base base c_exp n_max) (t2Base base c_exp n_max) tbl' y.mem ∧
         TableIdxValid ks tbl'
       | none =>
         y.mem (base + 16) = 1) ∧
      (∀ a, a ≠ base + 11 → a ≠ base + 12 → a ≠ base + 15 → a ≠ base + 16 →
        (a < t1Base base c_exp n_max ∨ keysBase base c_exp n_max ≤ a) → y.mem a = x.mem a) := by
  obtain ⟨s1, he_sync, hs1_0, hs1_17, hs1_18, hs1_mem⟩ :=
    syncEvictCondCode_exec (act := 1) h0 hm15 hm16 le_rfl hfit_fuel hfit_end
  rw [← hs1_mem] at hhdr hrep_hash hslots hmem_keys hm11 hm12 hm15 hm16
  obtain ⟨y, he_in, hy_0, hy_hdr, hy_hash, hy_res, hy_frame⟩ :=
    evictLoopInner_execWithin hlen_le hw hfit_end fuel hhdr hrep_hash hslots htiv he hmem_keys
      hs1_0 (Nat.one_mul fuel ▸ hs1_17) hs1_18 hm11 hm12 hm15 hm16 hfit_fuel
  exact ⟨y, (he_sync.within.seq he_in).mono (by omega), hy_0, hy_hdr, hy_hash, hy_res,
    hs1_mem ▸ hy_frame⟩

/-! ### Step-bound inequalities for `probeKeyCode`, `queryCode`, and `evictLoopCode` -/

private theorem tableBits_le_clog (c_exp n_max : ℕ) :
    tableBits n_max ≤ max c_exp 1 * Nat.clog 2 (max n_max 4) + 5 :=
  (tableBits_le n_max).trans (Nat.add_le_add_right
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (le_max_right c_exp 1)) 5)

private theorem evalHashSteps_tableBits_le {c_exp n_max U : ℕ}
    (hU : U ≤ max n_max 4 ^ c_exp) :
    evalHashSteps c_exp n_max U (tableBits n_max) ≤ evalHashBound c_exp :=
  evalHashSteps_le hU (tableBits_le_clog c_exp n_max)

attribute [local wram_arith] probeKeySteps probeTableSlotSteps evalHashAtBaseSteps querySteps
  evictIterSteps evictRoundSteps putTableSlotSteps

theorem probeKeySteps_le {c_exp n_max U : ℕ}
    (hU : U ≤ max n_max 4 ^ c_exp) :
    probeKeySteps c_exp n_max U ≤ 2 * (evalHashBound c_exp + 35) + 12 := by
  wram_omega [evalHashSteps_tableBits_le hU]

/-- `O(c_exp⁴) = O_{c_exp}(1)` worst-case step bound for `queryCode c_exp n_max`, independent of
`n_max` and `U` whenever `U ≤ max n_max 4 ^ c_exp`. -/
@[expose, local wram_arith]
def queryStepsBound (c_exp : ℕ) : ℕ :=
  2 * (evalHashBound c_exp + 36) + 31

theorem querySteps_le {c_exp n_max U : ℕ}
    (hU : U ≤ max n_max 4 ^ c_exp) :
    querySteps c_exp n_max U ≤ queryStepsBound c_exp := by
  wram_omega [probeKeySteps_le hU]

theorem evictIterSteps_le_add {c_exp n_max U : ℕ}
    (hU : U ≤ max n_max 4 ^ c_exp) :
    evictIterSteps c_exp n_max U ≤ 2 * (evalHashBound c_exp + 54) + 59 := by
  wram_omega [evalHashSteps_tableBits_le hU]

end Cslib.DataStructure.Dictionary.WordRAM.CuckooHashing
