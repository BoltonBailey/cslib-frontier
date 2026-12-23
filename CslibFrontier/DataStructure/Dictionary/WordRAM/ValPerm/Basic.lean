/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Common
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Core Data Layouts, Specifications, and Programs for Two-Pass Value Permutation

Defines the Word-RAM array layout (`ValPermArrays`), bit-packed optional pointer encoding
(`EncPtrs`), layout validity (`ValPermArraysValid`), higher-order slot relocation contract
(`SlotRelocSpec`), the generic two-pass in-place value permutation program (`twoPassValPermProg`),
and its `Prop`-valued exact-basis realization precondition structure (`TwoPassValPermPre`),
building on the storage-independent `ValPermGraph`, `ValPerm.OpenPathState`, and
`ValPerm.CycleState` declarations from `ValPerm.Common`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPermArrays`,
  `Cslib.DataStructure.Dictionary.WordRAM.encValPermArrays`: 7-word layout of the bit-packed
  `next`/`prev` partial-bijection arrays and 1-bit `done` bitmap.
* `Cslib.DataStructure.Dictionary.WordRAM.EncPtrs`: bit-packed optional pointer encoding
  (`0` = `none`, `j + 1` = `some j`).
* `Cslib.DataStructure.Dictionary.WordRAM.ValPermArraysValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.SlotRelocSpec`: memory-layout and higher-order
  slot-relocation specifications (re-exporting `ValPermGraph`, `ValPerm.OpenPathState`, and
  `ValPerm.CycleState` from `ValPerm.Common`).
* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.TwoPassValPermPre`: two-pass permutation `Memory.Prog`
  and its `Prop`-valued realization precondition structure.

## Implementation notes

* The internal loop states (`ValPerm.OpenPathState`, `ValPerm.CycleState`), step programs
  (`ValPerm.openPathStepProg`, `ValPerm.cycleStepProg`), and step safety structures
  (`ValPerm.OpenPathStepSafe`, `ValPerm.CycleStepSafe`) live in the `ValPerm` sub-namespace so
  the Pass 1, Pass 2, and `Realizes .exact` modules share them without polluting
  `Cslib.DataStructure.Dictionary.WordRAM`.
* `ValPermArraysValid.of_modifies` preserves the full `ValPermArraysValid` structure across
  modifications to `a.doneReg ∪ sR` (when `sR` is disjoint from `a.arrReg`), avoiding positional
  conjunction tuples for frontier and encoding preservation.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Core Structures, Encodings, Regions, and Specifications -/

/-- Arrays holding the bit-packed partial-bijection graph `next`/`prev` and 1-bit `done` flags. -/
structure ValPermArrays where
  /-- Base address of the packed `next` pointer array (`0` = none, `j + 1` = `some j`). -/
  nextBase : ℕ
  /-- Base address of the packed `prev` pointer array (`0` = none, `i + 1` = `some i`). -/
  prevBase : ℕ
  /-- Base address of the 1-bit packed `done` array. -/
  doneBase : ℕ
  /-- Word length of the `done` array (`packedWords len 1 w`). -/
  doneWords : ℕ
  /-- Number of logical slots. -/
  len : ℕ
  /-- Bit-width of encoded pointers (`len < 2 ^ ptrBits`, `ptrBits ≤ w`). -/
  ptrBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 7-word encoding of `ValPermArrays`. -/
word_enc_structure encValPermArrays : ValPermArrays where
  nextBase : wordWords,
  prevBase : wordWords,
  doneBase : wordWords,
  doneWords : wordWords,
  len : wordWords,
  ptrBits : wordWords,
  w : wordWords

instance : WordEncoding ValPermArrays := ⟨7, encValPermArrays⟩

/-- Memory at `b` encodes `fn` as `0` (`none`) or `j + 1` (`some j`). -/
@[expose] def EncPtrs (b pB w len : ℕ) (fn : Fin len → Option (Fin len)) (m : ℕ → ℕ) : Prop :=
  ∀ i : Fin len, readPacked b pB w m i.val = (fn i).elim 0 (·.val + 1)

namespace ValPermArrays

/-- Word region occupied by a `ptrBits`-packed array of length `a.len` starting at `b`. -/
@[expose, region_simps] def ptrReg (a : ValPermArrays) (b : ℕ) : Set ℕ :=
  Set.Ico b (b + packedWords a.len a.ptrBits a.w)

/-- Word region occupied by the `next` array. -/
@[expose, region_simps] def nextReg (a : ValPermArrays) : Set ℕ := a.ptrReg a.nextBase

/-- Word region occupied by the `prev` array. -/
@[expose, region_simps] def prevReg (a : ValPermArrays) : Set ℕ := a.ptrReg a.prevBase

/-- Word region occupied by the `done` bitmap. -/
@[expose, region_simps] def doneReg (a : ValPermArrays) : Set ℕ :=
  Set.Ico a.doneBase (a.doneBase + a.doneWords)

/-- Combined region of `next`, `prev`, and `done`. -/
@[expose, region_simps] def arrReg (a : ValPermArrays) : Set ℕ :=
  a.nextReg ∪ a.prevReg ∪ a.doneReg

end ValPermArrays

/-- Validity of the `ValPermArrays` memory layout and `EncPtrs` encodings. -/
structure ValPermArraysValid (w : ℕ) (a : ValPermArrays)
    (nF pF : Fin a.len → Option (Fin a.len)) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : a.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : a.ptrBits ≤ w
  /-- Number of slots fits strictly inside `2 ^ ptrBits`. -/
  len_lt : a.len < 2 ^ a.ptrBits
  /-- `doneWords` equals `packedWords a.len 1 w`. -/
  doneWords_eq : a.doneWords = packedWords a.len 1 w
  /-- All pointer/bitmap regions lie below the frontier. -/
  arr_lt : ∀ x ∈ a.arrReg, x < s.frontier
  /-- `nextReg` is disjoint from `doneReg`. -/
  next_disj_done : Disjoint a.nextReg a.doneReg
  /-- `prevReg` is disjoint from `doneReg`. -/
  prev_disj_done : Disjoint a.prevReg a.doneReg
  /-- `nextBase` encodes `nF`. -/
  next_enc : EncPtrs a.nextBase a.ptrBits w a.len nF s.mem
  /-- `prevBase` encodes `pF`. -/
  prev_enc : EncPtrs a.prevBase a.ptrBits w a.len pF s.mem

section ValPermArraysValidLemmas

variable {w : ℕ} {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)} {s : Memory.State}

/-- The slot count `a.len` fits in a `w`-bit word. -/
theorem ValPermArraysValid.fits_len (ha : ValPermArraysValid w a nF pF s) : Fits w a.len :=
  ha.len_lt.trans_le (Nat.pow_le_pow_right two_pos ha.ptrBits_le)

/-- The `next` pointer array lies below `s.frontier`. -/
theorem ValPermArraysValid.nextBase_add_le (ha : ValPermArraysValid w a nF pF s) :
    a.nextBase + packedWords a.len a.ptrBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ h => Or.inl (Or.inl (by simpa [ValPermArrays.nextReg, ValPermArrays.ptrReg, ha.w_eq]
      using h)))
    ha.arr_lt

/-- The `prev` pointer array lies below `s.frontier`. -/
theorem ValPermArraysValid.prevBase_add_le (ha : ValPermArraysValid w a nF pF s) :
    a.prevBase + packedWords a.len a.ptrBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ h => Or.inl (Or.inr (by simpa [ValPermArrays.prevReg, ValPermArrays.ptrReg, ha.w_eq]
      using h)))
    ha.arr_lt

/-- The `done` bitmap lies below `s.frontier`. -/
theorem ValPermArraysValid.doneBase_add_le (ha : ValPermArraysValid w a nF pF s) :
    a.doneBase + a.doneWords ≤ s.frontier :=
  ico_add_le_of_subset (ha.doneWords_eq ▸ by simp [packedWords]) (fun _ h => Or.inr h) ha.arr_lt

/-- Modifying `a.doneReg ∪ sR` (with `sR` disjoint from `a.arrReg`) preserves
`ValPermArraysValid`. -/
theorem ValPermArraysValid.of_modifies {t : Memory.State} {sR : Set ℕ}
    (ha : ValPermArraysValid w a nF pF s) (hdisj : Disjoint sR a.arrReg)
    (hfr : t.frontier = s.frontier) (hmod : Memory.Modifies (a.doneReg ∪ sR) s t) :
    ValPermArraysValid w a nF pF t := by
  have hn_disj : Disjoint (a.doneReg ∪ sR) a.nextReg :=
    Disjoint.union_left ha.next_disj_done.symm
      (Disjoint.mono_right (fun _ h => Or.inl (Or.inl h)) hdisj)
  have hp_disj : Disjoint (a.doneReg ∪ sR) a.prevReg :=
    Disjoint.union_left ha.prev_disj_done.symm
      (Disjoint.mono_right (fun _ h => Or.inl (Or.inr h)) hdisj)
  refine { ha with
    arr_lt := fun x hx => hfr ▸ ha.arr_lt x hx
    next_enc := fun i => ?_
    prev_enc := fun i => ?_ }
  · rw [← ha.next_enc i]
    exact readPacked_congr ha.w_pos (fun x hx => hmod.mem_eq_of_disjoint hn_disj
      (ha.arr_lt x (Or.inl (Or.inl (by
        simpa [ValPermArrays.nextReg, ValPermArrays.ptrReg, ha.w_eq] using hx))))
      (by simpa [ValPermArrays.nextReg, ValPermArrays.ptrReg, ha.w_eq] using hx)) i.isLt
  · rw [← ha.prev_enc i]
    exact readPacked_congr ha.w_pos (fun x hx => hmod.mem_eq_of_disjoint hp_disj
      (ha.arr_lt x (Or.inl (Or.inr (by
        simpa [ValPermArrays.prevReg, ValPermArrays.ptrReg, ha.w_eq] using hx))))
      (by simpa [ValPermArrays.prevReg, ValPermArrays.ptrReg, ha.w_eq] using hx)) i.isLt

end ValPermArraysValidLemmas

/-- Higher-order specification of read/write slot operations `(rO, wN)` for two-pass permutation. -/
structure SlotRelocSpec {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w : ℕ) (a : ValPermArrays) (env : Env) (nF : Fin a.len → Option (Fin a.len))
    (sR : Set ℕ) (Inv : Memory.State → Prop) (VOk : ℕ → Prop)
    (oV nV : Fin a.len → Memory.State → ℕ) (cR cW : ℕ) : Prop where
  /-- Slot write region is disjoint from `a.arrReg`. -/
  disj_arr : Disjoint sR a.arrReg
  /-- Modifying `a.doneReg` preserves `Inv`, `oV`, and `nV`. -/
  done_pres : ∀ t t', Inv t → Memory.WellFormed w t' → t'.frontier = t.frontier →
    Memory.Modifies a.doneReg t t' → Inv t' ∧ (∀ i, oV i t' = oV i t) ∧ (∀ i, nV i t' = nV i t)
  /-- `rO (env, i)` is read-only and returns `oV i t`. -/
  read_spec : ∀ t (i : Fin a.len), Inv t → Memory.WellFormed w t →
    rS w (env, i.val) t ∧
    Memory.FramedTriple w t (rO (env, i.val)) cR ∅ fun r t' => r = oV i t ∧ t' = t
  /-- `wN ((env, i), v)` writes `nV i := v`, preserving other `nV` and all non-target `oV`. -/
  write_spec : ∀ t (i : Fin a.len) v, Inv t → Memory.WellFormed w t → VOk v →
    wS w ((env, i.val), v) t ∧
    Memory.FramedTriple w t (wN ((env, i.val), v)) cW sR fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed w t') ∧ Inv t' ∧ nV i t' = v ∧
      (∀ j ≠ i, nV j t' = nV j t) ∧ (∀ j, nF i ≠ some j → oV j t' = oV j t)

/-! ## Loop States, Step Programs, and Preconditions -/

namespace ValPerm

/-- One step of Pass 1: locate an undone sink (`next[k] = 0`) and walk its `prev`-chain backward. -/
@[expose] def openPathStepProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) :
    (ValPermArrays × Env) × OpenPathState → Memory.Prog OpenPathState
  | ((a, env), st) => do
    let z0 ← (pure 0 : Memory.Prog ℕ)
    if st.mode = z0 then
      let d ← readPackedGenProg (((a.doneBase, 0), (1, a.w)), st.k)
      if d = z0 then
        let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.k)
        if nx = z0 then
          let v ← rO (env, st.k)
          wN ((env, st.k), v)
          writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.k), 1)
          let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), st.k)
          if pv = z0 then pure ⟨0, st.k + 1, 0⟩ else pure ⟨1, st.k, pv - 1⟩
        else
          pure ⟨0, st.k + 1, 0⟩
      else
        pure ⟨0, st.k + 1, 0⟩
    else
      let v ← rO (env, st.cur)
      wN ((env, st.cur), v)
      writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.cur), 1)
      let pv ← readPackedGenProg (((a.prevBase, 0), (a.ptrBits, a.w)), st.cur)
      if pv = z0 then pure ⟨0, st.k + 1, 0⟩ else pure ⟨1, st.k, pv - 1⟩

/-- One step of Pass 2: locate an undone cycle slot and rotate values forward along `next`. -/
@[expose] def cycleStepProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) :
    (ValPermArrays × Env) × CycleState → Memory.Prog CycleState
  | ((a, env), st) => do
    let z0 ← (pure 0 : Memory.Prog ℕ)
    if st.mode = z0 then
      let d ← readPackedGenProg (((a.doneBase, 0), (1, a.w)), st.k)
      if d = z0 then
        let sv ← rO (env, st.k)
        let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.k)
        if nx = z0 then pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
        else pure ⟨1, st.k, st.k, st.k, nx - 1, sv⟩
      else
        pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
    else
      if st.cur = st.start then
        wN ((env, st.pending), st.saved)
        writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1)
        pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
      else
        let v ← rO (env, st.cur)
        wN ((env, st.pending), st.saved)
        writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1)
        let nx ← readPackedGenProg (((a.nextBase, 0), (a.ptrBits, a.w)), st.cur)
        if nx = z0 then pure ⟨0, st.k + 1, 0, 0, 0, 0⟩
        else pure ⟨1, st.k, st.start, st.cur, nx - 1, v⟩

/-- Bounded-while loop for Pass 1 (open-path resolution). -/
@[expose] def openPhaseProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (d : ValPermArrays × Env) :
    Memory.Prog OpenPathState :=
  boundedWhile (fun d st => st.k < d.1.len) (openPathStepProg rO wN) d (2 * d.1.len) ⟨0, 0, 0⟩

/-- Bounded-while loop for Pass 2 (cycle resolution). -/
@[expose] def cyclePhaseProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (d : ValPermArrays × Env) :
    Memory.Prog CycleState :=
  boundedWhile (fun d st => st.k < d.1.len) (cycleStepProg rO wN) d (3 * d.1.len)
    ⟨0, 0, 0, 0, 0, 0⟩

/-- Safety of reading, writing, marking `done`, and reading `prev` for a single Pass 1 slot. -/
structure OpenPathSlotSafe {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (a : ValPermArrays) (env : Env) (idx : ℕ) (s : Memory.State) : Prop where
  /-- Reading slot `idx` with `rO` is safe at `s`. -/
  read_safe : rS w (env, idx) s
  /-- Writing the retrieved value with `wN` is safe after `rO`. -/
  write_safe : wS w ((env, idx), (Memory.spec 0).clientResult s (rO (env, idx)))
    ((Memory.spec 0).clientState s (rO (env, idx)))
  /-- The `done` bitmap remains below the frontier after `wN`. -/
  done_le_frontier :
    a.doneBase + packedWords a.len 1 w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (rO (env, idx)))
        (wN ((env, idx), (Memory.spec 0).clientResult s (rO (env, idx))))).frontier
  /-- The `prev` pointer array remains below the frontier after `wN`. -/
  prev_le_frontier :
    a.prevBase + packedWords a.len a.ptrBits w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (rO (env, idx)))
        (wN ((env, idx), (Memory.spec 0).clientResult s (rO (env, idx))))).frontier

/-- Exact-basis realization safety precondition for a single iteration of `openPathStepProg`,
indexed by named array layout `a`, caller environment `env`, and loop state `st`. -/
structure OpenPathStepSafeAt {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (a : ValPermArrays) (env : Env) (st : OpenPathState) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : a.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : a.ptrBits ≤ w
  /-- Slot count fits in a machine word. -/
  len_fits : Fits w a.len
  /-- `done` word range fits below the frontier. -/
  doneWords_le_frontier : a.doneBase + a.doneWords ≤ s.frontier
  /-- Next cursor value `k + 1` fits in a machine word. -/
  k_succ_fits : Fits w (st.k + 1)
  /-- Packed `done` array fits below the frontier. -/
  done_le_frontier : a.doneBase + packedWords a.len 1 w ≤ s.frontier
  /-- In scan mode (`mode = 0`), the cursor `k` is in bounds. -/
  mode0_k_lt : st.mode = 0 → st.k < a.len
  /-- In scan mode on an undone slot, the `next` array lies below the frontier. -/
  mode0_next_le_frontier : st.mode = 0 → readPacked a.doneBase 1 w s.mem st.k = 0 →
    a.nextBase + packedWords a.len a.ptrBits w ≤ s.frontier
  /-- In scan mode on an undone sink, relocating slot `k` is safe. -/
  mode0_slot : st.mode = 0 → readPacked a.doneBase 1 w s.mem st.k = 0 →
    readPacked a.nextBase a.ptrBits w s.mem st.k = 0 →
    OpenPathSlotSafe rS wS rO wN w a env st.k s
  /-- In backward-walk mode (`mode ≠ 0`), `cur` is in bounds. -/
  mode1_cur_lt : st.mode ≠ 0 → st.cur < a.len
  /-- In backward-walk mode, relocating slot `cur` is safe. -/
  mode1_slot : st.mode ≠ 0 → OpenPathSlotSafe rS wS rO wN w a env st.cur s

/-- Tuple-indexed safety predicate for `openPathStepProg`, wrapping `OpenPathStepSafeAt`. -/
@[expose] def OpenPathStepSafe {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (w : ℕ) :
    (ValPermArrays × Env) × OpenPathState → Memory.State → Prop
  | ((a, env), st), s => OpenPathStepSafeAt rS wS rO wN w a env st s

/-- Exact-basis realization safety precondition for a single iteration of `cycleStepProg`,
indexed by named array layout `a`, caller environment `env`, and loop state `st`. -/
structure CycleStepSafeAt {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (w : ℕ) (a : ValPermArrays) (env : Env) (st : CycleState) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : a.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : a.ptrBits ≤ w
  /-- Slot count fits in a machine word. -/
  len_fits : Fits w a.len
  /-- `done` word range fits below the frontier. -/
  doneWords_le_frontier : a.doneBase + a.doneWords ≤ s.frontier
  /-- Next cursor value `k + 1` fits in a machine word. -/
  k_succ_fits : Fits w (st.k + 1)
  /-- In scan mode (`mode = 0`), cursor `k` is in bounds. -/
  mode0_k_lt : st.mode = 0 → st.k < a.len
  /-- In scan mode, the `done` bitmap fits below the frontier. -/
  mode0_done_le_frontier : st.mode = 0 → a.doneBase + packedWords a.len 1 w ≤ s.frontier
  /-- In scan mode on an undone slot, reading `k` is safe. -/
  mode0_read_safe : st.mode = 0 → readPacked a.doneBase 1 w s.mem st.k = 0 →
    rS w (env, st.k) s
  /-- In scan mode on an undone slot, `next` remains below the frontier after reading `k`. -/
  mode0_next_le_frontier : st.mode = 0 → readPacked a.doneBase 1 w s.mem st.k = 0 →
    a.nextBase + packedWords a.len a.ptrBits w ≤
      ((Memory.spec 0).clientState s (rO (env, st.k))).frontier
  /-- In cycle-walk mode (`mode ≠ 0`), `pending` is in bounds. -/
  mode1_pending_lt : st.mode ≠ 0 → st.pending < a.len
  /-- When closing a cycle (`cur = start`), writing `saved` to `pending` is safe. -/
  mode1_close_write : st.mode ≠ 0 → st.cur = st.start →
    wS w ((env, st.pending), st.saved) s
  /-- When closing a cycle, `done` remains below the frontier after writing `pending`. -/
  mode1_close_done : st.mode ≠ 0 → st.cur = st.start →
    a.doneBase + packedWords a.len 1 w ≤
      ((Memory.spec 0).clientState s (wN ((env, st.pending), st.saved))).frontier
  /-- When stepping along a cycle (`cur ≠ start`), `cur` is in bounds. -/
  mode1_step_cur_lt : st.mode ≠ 0 → st.cur ≠ st.start → st.cur < a.len
  /-- When stepping along a cycle, reading `cur` is safe. -/
  mode1_step_read : st.mode ≠ 0 → st.cur ≠ st.start → rS w (env, st.cur) s
  /-- When stepping along a cycle, writing `pending` is safe after reading `cur`. -/
  mode1_step_write : st.mode ≠ 0 → st.cur ≠ st.start →
    wS w ((env, st.pending), st.saved) ((Memory.spec 0).clientState s (rO (env, st.cur)))
  /-- When stepping along a cycle, `done` remains below the frontier after writing `pending`. -/
  mode1_step_done : st.mode ≠ 0 → st.cur ≠ st.start →
    a.doneBase + packedWords a.len 1 w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (rO (env, st.cur)))
        (wN ((env, st.pending), st.saved))).frontier
  /-- When stepping along a cycle, `next` remains below the frontier after marking `done`. -/
  mode1_step_next : st.mode ≠ 0 → st.cur ≠ st.start →
    a.nextBase + packedWords a.len a.ptrBits w ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (rO (env, st.cur)))
          (wN ((env, st.pending), st.saved)))
        (writePackedGenProg ((((a.doneBase, 0), (1, a.w)), st.pending), 1))).frontier

/-- Tuple-indexed safety predicate for `cycleStepProg`, wrapping `CycleStepSafeAt`. -/
@[expose] def CycleStepSafe {Env : Type} (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop) (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (w : ℕ) :
    (ValPermArrays × Env) × CycleState → Memory.State → Prop
  | ((a, env), st), s => CycleStepSafeAt rS wS rO wN w a env st s

end ValPerm

/-- Generic two-pass in-place value permutation: clears `done`, resolves open paths backward from
sinks, and resolves remaining cycles forward along `next`. -/
def twoPassValPermProg {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (d : ValPermArrays × Env) : Memory.Prog Unit := do
  fillConstProg d.1.doneBase 0 d.1.doneWords
  let _ ← ValPerm.openPhaseProg rO wN d
  let _ ← ValPerm.cyclePhaseProg rO wN d
  pure ()

/-- Unfolding equation for `twoPassValPermProg` in terms of `fillConstProg`,
`ValPerm.openPhaseProg`, and `ValPerm.cyclePhaseProg`. -/
theorem ValPerm.twoPassValPermProg_eq {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit) (d : ValPermArrays × Env) :
    twoPassValPermProg rO wN d = (do
      fillConstProg d.1.doneBase 0 d.1.doneWords
      let _ ← ValPerm.openPhaseProg rO wN d
      let _ ← ValPerm.cyclePhaseProg rO wN d
      pure ()) := by rfl

/-- Precondition of `twoPassValPermProg` for exact-basis realization. -/
structure TwoPassValPermPre {Env : Type} (rO : Env × ℕ → Memory.Prog ℕ)
    (wN : (Env × ℕ) × ℕ → Memory.Prog Unit)
    (rS : ℕ → Env × ℕ → Memory.State → Prop)
    (wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop)
    (w : ℕ) (d : ValPermArrays × Env) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : d.1.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : d.1.ptrBits ≤ w
  /-- Slot count fits in a machine word. -/
  len_fits : Fits w d.1.len
  /-- The `done` bitmap fits below the frontier. -/
  done_le_frontier : d.1.doneBase + d.1.doneWords ≤ s.frontier
  /-- Pass 1 (open-path resolution) is safe after clearing the `done` bitmap. -/
  openPath_safe :
    whileSafe (fun d st => st.k < d.1.len) (ValPerm.openPathStepProg rO wN)
      (ValPerm.OpenPathStepSafe rS wS rO wN) w d (2 * d.1.len) ⟨0, 0, 0⟩
      ((Memory.spec 0).clientState s (fillConstProg d.1.doneBase 0 d.1.doneWords))
  /-- Pass 2 (cycle resolution) is safe after Pass 1 completes. -/
  cycle_safe :
    whileSafe (fun d st => st.k < d.1.len) (ValPerm.cycleStepProg rO wN)
      (ValPerm.CycleStepSafe rS wS rO wN) w d (3 * d.1.len) ⟨0, 0, 0, 0, 0, 0⟩
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillConstProg d.1.doneBase 0 d.1.doneWords))
        (ValPerm.openPhaseProg rO wN d))

/-! ## Shared `done`-Bitmap and Framed-Step Helpers -/

namespace ValPerm

/-- Pointwise `done` update at an undone slot `u` decreases the undone count by `1`. -/
theorem undone_sum_drop_step {a : ValPermArrays} {w : ℕ} {mem mem' : ℕ → ℕ}
    (u : Fin a.len) (hu0 : readPacked a.doneBase 1 w mem u.val = 0)
    (hdone : ∀ i : Fin a.len, readPacked a.doneBase 1 w mem' i.val =
      if i = u then 1 else readPacked a.doneBase 1 w mem i.val) :
    (∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem' i.val)) + 1 =
      ∑ i : Fin a.len, (1 - readPacked a.doneBase 1 w mem i.val) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  rw [hdone u, ite_eq_left rfl, hu0]
  have hcongr : ∑ i ∈ Finset.univ.erase u, (1 - readPacked a.doneBase 1 w mem' i.val) =
      ∑ i ∈ Finset.univ.erase u, (1 - readPacked a.doneBase 1 w mem i.val) :=
    Finset.sum_congr rfl fun i hi => by
      rw [hdone i, ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [hcongr]
  omega

/-- Post-state invariants for `done` and `nV` after writing `nV u := oV u s₀` and setting
`done[u] := 1`. -/
theorem done_write_post {w : ℕ} {a : ValPermArrays}
    {s₀ t t₂ t₃ : Memory.State} {oV nV : Fin a.len → Memory.State → ℕ}
    (hw : 0 < w)
    (hnV : ∀ i : Fin a.len, readPacked a.doneBase 1 w t.mem i.val = 1 → nV i t = oV i s₀)
    (hdone₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val)
    (u : Fin a.len) (hnVu : nV u t₂ = oV u s₀) (hnVo : ∀ j ≠ u, nV j t₂ = nV j t)
    (ht₃ : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩)
    (hnV_pres : ∀ i, nV i t₃ = nV i t₂) :
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val) ∧
    (∀ i : Fin a.len, readPacked a.doneBase 1 w t₃.mem i.val = 1 → nV i t₃ = oV i s₀) := by
  have hdone₃ (i : Fin a.len) : readPacked a.doneBase 1 w t₃.mem i.val =
      if i = u then 1 else readPacked a.doneBase 1 w t.mem i.val := by
    by_cases heq : i = u
    · subst heq
      simp [ht₃, readPacked_writePacked_self _ _ _ _ _ (by decide : 1 < 2 ^ 1)]
    · simp only [heq, ↓reduceIte, ht₃]
      rw [readPacked_writePacked_of_ne hw _ (Fin.val_ne_of_ne heq), hdone₂ i]
  refine ⟨hdone₃, fun i hi => ?_⟩
  rw [hnV_pres i]
  rw [hdone₃ i] at hi
  by_cases heq : i = u
  · subst heq
    exact hnVu
  · simp only [heq, ↓reduceIte] at hi
    rw [hnVo i heq, hnV i hi]

/-- Writing to a region `sR` disjoint from `a.arrReg` preserves every bit of `done`. -/
private theorem done_pres_of_disj {w : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State} {sR : Set ℕ}
    (ha : ValPermArraysValid w a nF pF s₀) (hdisj : Disjoint sR a.arrReg)
    (ht_fr : t.frontier = s₀.frontier) (hmod₂ : Memory.Modifies sR t t₂) :
    ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
      readPacked a.doneBase 1 w t.mem i.val := fun i =>
  readPacked_congr ha.w_pos (fun x hx => hmod₂.mem_eq_of_disjoint
    (Disjoint.mono_right (fun _ h => Or.inr h) hdisj)
    (ht_fr ▸ ha.arr_lt x (Or.inr (by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)))
    (by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)) i.isLt

/-- Framed triple for setting `done[idx] := 1`. -/
private theorem writeDone_framedTriple {w idx : ℕ} {a : ValPermArrays}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ s : Memory.State}
    (ha : ValPermArraysValid w a nF pF s₀) (hidx : idx < a.len)
    (hwf : Memory.WellFormed w s) (hd_fr : a.doneBase + a.doneWords ≤ s.frontier) :
    Memory.FramedTriple w s (writePackedGenProg ((((a.doneBase, 0), 1, w), idx), 1)) 4 a.doneReg
      fun r t' => r = () ∧
        t' = { mem := writePacked a.doneBase 1 w s.mem idx 1, frontier := s.frontier } :=
  (framedTriple_writePacked0 ha.w_pos ha.w_pos hidx hwf (ha.doneWords_eq ▸ hd_fr)
    (fun _ hx => by simpa [ValPermArrays.doneReg, ha.doneWords_eq] using hx)).mono le_rfl
    fun _ _ h => ⟨rfl, h.2⟩

/-- Bundled post-state facts produced by marking `done[u] := 1` after a slot write `t ↦ t₂`. -/
structure MarkDonePost (w : ℕ) (a : ValPermArrays) (s₀ t t₂ t₃ : Memory.State) (sR : Set ℕ)
    (Inv : Memory.State → Prop) (oV nV : Fin a.len → Memory.State → ℕ) (u : Fin a.len) : Prop where
  /-- Exact resulting state of `writePackedGenProg`. -/
  clientState_eq :
    (Memory.spec 0).clientState t₂
      (writePackedGenProg ((((a.doneBase, 0), 1, w), u.val), 1)) = t₃
  /-- Framed triple for writing `done[u] := 1`. -/
  writeDone_ft :
    Memory.FramedTriple w t₂ (writePackedGenProg ((((a.doneBase, 0), 1, w), u.val), 1)) 4
      a.doneReg (fun r t' => r = () ∧ t' = t₃)
  /-- The intermediate slot write `t ↦ t₂` preserved `done`. -/
  done_pres_t₂ : ∀ i : Fin a.len, readPacked a.doneBase 1 w t₂.mem i.val =
    readPacked a.doneBase 1 w t.mem i.val
  /-- Post-state well-formedness. -/
  wf : Memory.WellFormed w t₃
  /-- Frontier is unchanged. -/
  frontier_eq : t₃.frontier = t₂.frontier
  /-- Slot invariant is preserved. -/
  inv : Inv t₃
  /-- Original slot values are preserved across marking `done`. -/
  oV_eq : ∀ i, oV i t₃ = oV i t₂
  /-- Relocated slot values are preserved across marking `done`. -/
  nV_eq : ∀ i, nV i t₃ = nV i t₂
  /-- Cumulative frame from `s₀` to `t₃`. -/
  mod : Memory.Modifies (a.doneReg ∪ sR) s₀ t₃
  /-- Explicit memory update equality for `t₃`. -/
  state_eq : t₃ = ⟨writePacked a.doneBase 1 w t₂.mem u.val 1, t₂.frontier⟩

/-- Execute `done[u] := 1` after a slot write `t ↦ t₂` and collect all preserved invariants. -/
theorem markDone_spec {Env : Type} {w cR cW : ℕ} {a : ValPermArrays} {env : Env}
    {nF pF : Fin a.len → Option (Fin a.len)} {s₀ t t₂ : Memory.State} {sR : Set ℕ}
    {Inv : Memory.State → Prop} {VOk : ℕ → Prop} {oV nV : Fin a.len → Memory.State → ℕ}
    {rO : Env × ℕ → Memory.Prog ℕ} {wN : (Env × ℕ) × ℕ → Memory.Prog Unit}
    {rS : ℕ → Env × ℕ → Memory.State → Prop} {wS : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop}
    (ha : ValPermArraysValid w a nF pF s₀)
    (hs : SlotRelocSpec rO wN rS wS w a env nF sR Inv VOk oV nV cR cW)
    (ht_fr : t.frontier = s₀.frontier) (hmod : Memory.Modifies (a.doneReg ∪ sR) s₀ t)
    (hmod₂ : Memory.Modifies sR t t₂) (ht₂fr : t₂.frontier = t.frontier)
    (hwt₂ : Memory.WellFormed w t₂) (hinv₂ : Inv t₂) (u : Fin a.len) :
    ∃ t₃ : Memory.State, MarkDonePost w a s₀ t t₂ t₃ sR Inv oV nV u := by
  have hdone₂ := done_pres_of_disj ha hs.disj_arr ht_fr hmod₂
  have hwd_done := writeDone_framedTriple ha u.isLt hwt₂ (ht₂fr ▸ ht_fr ▸ ha.doneBase_add_le)
  obtain ⟨_, t₃, _, ht₃, hwd_eq, hmod_done, _, ht₃_eq⟩ := Memory.FramedTriple.exists_eq hwd_done
  have hwt₃ : Memory.WellFormed w t₃ := ht₃_eq ▸
    ⟨hwt₂.frontier_fits, writePacked_lt_two_pow ha.w_pos hwt₂.mem_fits _ _⟩
  have ht₃fr : t₃.frontier = t₂.frontier := by rw [ht₃_eq]
  obtain ⟨hinv₃, hoV₃, hnV₃⟩ := hs.done_pres t₂ t₃ hinv₂ hwt₃ ht₃fr hmod_done
  have hmod₀₃ : Memory.Modifies (a.doneReg ∪ sR) s₀ t₃ :=
    (hmod.trans (hmod₂.mono Set.subset_union_right)).trans (hmod_done.mono Set.subset_union_left)
  exact ⟨t₃, ⟨ht₃, hwd_eq.mono le_rfl fun _ _ h => ⟨rfl, h.2⟩, hdone₂, hwt₃, ht₃fr,
    hinv₃, hoV₃, hnV₃, hmod₀₃, ht₃_eq⟩⟩

end ValPerm

end Cslib.DataStructure.Dictionary.WordRAM

end
