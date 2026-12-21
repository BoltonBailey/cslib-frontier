/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Tactic.UpdateSimp

/-!
# OBDD Subcube Semantics, Register Bank, Word-RAM Programs, and Base Setup

Provides the shared subcube-function algebra and structured Word-RAM programs for both unknown-order
OBDD deciders (`PermOBDDWidthMCSP` and `PermOBDDReducedNodeMCSP`):

* Subcube function representation `subfunAt f U sub` and splitting identities
  (`subfunAt_split_false`, `subfunAt_split_true`, `subfunAt_eq_iff_split`,
  `image_subfunAt_eq_subfunctions`).
* The 28-register bank `OBDDReg`, structured Word-RAM programs (`setupCode`, `initU0Code`,
  `canonicalizeCode`, `widthDPCode`, `nodeDPCode`, `dpDecisionCode`), and array base addresses
  (`cntBase`, `dpBase`, `idBase`, `stampBase`, `valBase`).
* Shared invariants `BaseRegs` and `CanonUpTo`, together with verified execution of `setupCode`,
  `dpDecisionCode`, and `initU0Code`.

## Implementation notes

The five scratch arrays occupy contiguous blocks starting at `2 ^ n + 4`:
`countArr[0..2^n)` (`cntBase`), `dpArr[0..2^n)` (`dpBase`), `idTable[0..4^n)` (`idBase`),
`stampTable[0..4^n)` (`stampBase`), and `valTable[0..4^n)` (`valBase`), all fitting below
`16 * 4 ^ n = 2 ^ (2 * n + 4)` whenever `2 * n + 4 ≤ w`. Base registers `1..13` are read-only
after `setupCode` and packaged in `BaseRegs`.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

/-! ### Subcube function semantics -/

namespace PermOBDDAndAffineSubspace

/-- Canonical subfunction induced by free-variable mask `U` and fixed-variable bitmask `sub`. -/
@[expose] def subfunAt {n : ℕ} (f : BooleanFunction n) (U sub : ℕ) : BooleanFunction n :=
  fun a => f ((maskToFinset (n := n) U).piecewise a (fun i => sub.testBit i.val))

private theorem testBit_eq_false_of_submask_compl {n U sub : ℕ} (hU : U < 2 ^ n)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) {j : Fin n} (hj : j ∈ maskToFinset (n := n) U) :
    sub.testBit j.val = false := by
  have hsub' := ((mem_submaskSet_iff_subset (by omega : 2 ^ n - 1 - U < 2 ^ n)).mp hsub).2
  rw [maskToFinset_compl hU] at hsub'
  cases h : sub.testBit j.val with
  | false => rfl
  | true =>
    have hjmem : j ∈ maskToFinset (n := n) sub := by simp [maskToFinset, h]
    exact absurd hj (Finset.mem_compl.mp (hsub' hjmem))

theorem add_two_pow_mem_submaskSet_of_erase {n U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hU' : U' < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) :
    sub ∈ submaskSet (2 ^ n - 1 - U') ∧
      (sub + 2 ^ j.val) ∈ submaskSet (2 ^ n - 1 - U') := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hS : 2 ^ n - 1 - U < 2 ^ n := by omega
  have hS' : 2 ^ n - 1 - U' < 2 ^ n := by omega
  obtain ⟨hsub_lt, hsub_ss⟩ := (mem_submaskSet_iff_subset hS).mp hsub
  rw [maskToFinset_compl hU] at hsub_ss
  have hsub_compl : (maskToFinset (n := n) U)ᶜ ⊆ (maskToFinset (n := n) U')ᶜ := by
    intro v hv
    rw [Finset.mem_compl, herase]
    exact fun h => Finset.mem_compl.mp hv (Finset.mem_of_mem_erase h)
  have h1 : sub ∈ submaskSet (2 ^ n - 1 - U') := by
    rw [mem_submaskSet_iff_subset hS', maskToFinset_compl hU']
    exact ⟨hsub_lt, hsub_ss.trans hsub_compl⟩
  have hjfalse : sub.testBit j.val = false := testBit_eq_false_of_submask_compl hU hsub hj
  have hmask_add : maskToFinset (n := n) (sub + 2 ^ j.val) =
      insert j (maskToFinset (n := n) sub) := by
    ext v
    by_cases hv : v = j
    · subst hv
      simp [maskToFinset, testBit_add_two_pow_of_false hjfalse]
    · simp [maskToFinset, hv, show v.val ≠ j.val from fun h => hv (Fin.ext h),
        testBit_add_two_pow_of_false hjfalse]
  have hadd_lt : sub + 2 ^ j.val < 2 ^ n := by
    have hjnot : j ∉ maskToFinset (n := n) sub := by simp [maskToFinset, hjfalse]
    have hsum : finsetToMask (insert j (maskToFinset (n := n) sub)) = sub + 2 ^ j.val := by
      rw [finsetToMask, Finset.sum_insert hjnot, ← finsetToMask, finsetToMask_maskToFinset hsub_lt,
        add_comm]
    exact hsum ▸ finsetToMask_lt _
  refine ⟨h1, ?_⟩
  rw [mem_submaskSet_iff_subset hS', maskToFinset_compl hU', hmask_add]
  exact ⟨hadd_lt, Finset.insert_subset (Finset.mem_compl.mpr (herase ▸ Finset.notMem_erase j _))
    (hsub_ss.trans hsub_compl)⟩

theorem subfunAt_split_false {n : ℕ} (f : BooleanFunction n) {U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) (a : BitString n) :
    subfunAt f U' sub a = subfunAt f U sub (Function.update a j false) := by
  have hjfalse := testBit_eq_false_of_submask_compl hU hsub hj
  unfold subfunAt
  congr 1
  funext v
  by_cases hv : v = j
  · subst hv
    have hnotU' : v ∉ maskToFinset (n := n) U' := herase ▸ Finset.notMem_erase v _
    simp [Finset.piecewise, hj, hnotU', hjfalse]
  · have hiff : v ∈ maskToFinset (n := n) U' ↔ v ∈ maskToFinset (n := n) U := by simp [herase, hv]
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv]

theorem subfunAt_split_true {n : ℕ} (f : BooleanFunction n) {U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) (a : BitString n) :
    subfunAt f U' (sub + 2 ^ j.val) a = subfunAt f U sub (Function.update a j true) := by
  have hjfalse := testBit_eq_false_of_submask_compl hU hsub hj
  unfold subfunAt
  congr 1
  funext v
  by_cases hv : v = j
  · subst hv
    have hnotU' : v ∉ maskToFinset (n := n) U' := herase ▸ Finset.notMem_erase v _
    simp [Finset.piecewise, hj, hnotU', testBit_add_two_pow_of_false hjfalse]
  · have hiff : v ∈ maskToFinset (n := n) U' ↔ v ∈ maskToFinset (n := n) U := by simp [herase, hv]
    have hne : v.val ≠ j.val := fun h => hv (Fin.ext h)
    have hbit : (sub + 2 ^ j.val).testBit v.val = sub.testBit v.val := by
      rw [testBit_add_two_pow_of_false hjfalse, ite_eq_right hne]
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv, hbit]

theorem subfunAt_eq_iff_split {n : ℕ} (f : BooleanFunction n) {U U' : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    {sub₁ sub₂ : ℕ} (h₁ : sub₁ ∈ submaskSet (2 ^ n - 1 - U))
    (h₂ : sub₂ ∈ submaskSet (2 ^ n - 1 - U)) :
    subfunAt f U sub₁ = subfunAt f U sub₂ ↔
      subfunAt f U' sub₁ = subfunAt f U' sub₂ ∧
        subfunAt f U' (sub₁ + 2 ^ j.val) = subfunAt f U' (sub₂ + 2 ^ j.val) := by
  constructor
  · intro heq
    refine ⟨funext fun a => ?_, funext fun a => ?_⟩
    · rw [subfunAt_split_false f hU hj herase h₁, subfunAt_split_false f hU hj herase h₂, heq]
    · rw [subfunAt_split_true f hU hj herase h₁, subfunAt_split_true f hU hj herase h₂, heq]
  · rintro ⟨h0, h1⟩
    funext a
    cases haj : a j with
    | false =>
      have hupd : Function.update a j false = a := Function.update_eq_self_iff.mpr haj.symm
      have := congrFun h0 a
      rwa [subfunAt_split_false f hU hj herase h₁, subfunAt_split_false f hU hj herase h₂,
        hupd] at this
    | true =>
      have hupd : Function.update a j true = a := Function.update_eq_self_iff.mpr haj.symm
      have := congrFun h1 a
      rwa [subfunAt_split_true f hU hj herase h₁, subfunAt_split_true f hU hj herase h₂,
        hupd] at this

theorem image_subfunAt_eq_subfunctions {n : ℕ} (f : BooleanFunction n) {U : ℕ}
    (hU : U < 2 ^ n) :
    (submaskSet (2 ^ n - 1 - U)).image (subfunAt f U) =
      subfunctions f (maskToFinset (n := n) U) := by
  have hS : 2 ^ n - 1 - U < 2 ^ n :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one)
  ext g
  simp only [Finset.mem_image, mem_subfunctions]
  constructor
  · rintro ⟨sub, _, rfl⟩
    exact ⟨fun i => sub.testBit i.val, rfl⟩
  · rintro ⟨z, rfl⟩
    let T : Finset (Fin n) := (Finset.univ.filter fun i => z i = true) \ maskToFinset (n := n) U
    refine ⟨finsetToMask T, ?_, funext fun a => ?_⟩
    · rw [mem_submaskSet_iff_subset hS, maskToFinset_finsetToMask, maskToFinset_compl hU]
      refine ⟨finsetToMask_lt T, fun i hi => ?_⟩
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · unfold subfunAt
      congr 1
      funext i
      by_cases hi : i ∈ maskToFinset (n := n) U
      · simp [Finset.piecewise, hi]
      · simp only [Finset.piecewise, hi, ↓reduceIte, testBit_finsetToMask]
        have hmem : i ∈ T ↔ z i = true := by simp [T, hi]
        cases hzi : z i <;> simp [hmem, hzi]

private theorem subfunAt_zero_eq_const (x : MCSP.Instance) {sub : ℕ} (hsub : sub < 2 ^ x.arity)
    (a : BitString x.arity) :
    subfunAt x.function 0 sub a = x.table ⟨sub, hsub⟩ := by
  have hm0 : maskToFinset (n := x.arity) 0 = ∅ :=
    Finset.ext fun i => by simp [maskToFinset, Nat.zero_testBit]
  unfold subfunAt
  rw [hm0]
  simp only [Finset.piecewise_empty, MCSP.Instance.function, MCSP.truthTable_symm_apply]
  congr 1
  exact Fin.ext (BitString.val_equivFin_testBit hsub)

end PermOBDDAndAffineSubspace

/-! ### Register bank and structured Word-RAM programs for unknown-order OBDD MCSP -/

namespace OBDDReg

/-- Output register (`0`). -/
abbrev rOut : Fin 28 := ⟨0, by omega⟩
/-- Arity `n` register (`1`). -/
abbrev rN : Fin 28 := ⟨1, by omega⟩
/-- Threshold register (`2`). -/
abbrev rThr : Fin 28 := ⟨2, by omega⟩
/-- `2 ^ n` register (`3`). -/
abbrev rTwoN : Fin 28 := ⟨3, by omega⟩
/-- All-ones mask `2 ^ n - 1` register (`4`). -/
abbrev rAll : Fin 28 := ⟨4, by omega⟩
/-- `4 ^ n` register (`5`). -/
abbrev rFourN : Fin 28 := ⟨5, by omega⟩
/-- Base address of `countArr` (`6`). -/
abbrev rCntBase : Fin 28 := ⟨6, by omega⟩
/-- Base address of `dpArr` (`7`). -/
abbrev rDpBase : Fin 28 := ⟨7, by omega⟩
/-- Base address of `idTable` (`8`). -/
abbrev rIdBase : Fin 28 := ⟨8, by omega⟩
/-- Base address of `stampTable` (`9`). -/
abbrev rStampBase : Fin 28 := ⟨9, by omega⟩
/-- Base address of `valTable` (`10`). -/
abbrev rValBase : Fin 28 := ⟨10, by omega⟩
/-- Constant `0` register (`11`). -/
abbrev rZero : Fin 28 := ⟨11, by omega⟩
/-- Constant `1` register (`12`). -/
abbrev rOne : Fin 28 := ⟨12, by omega⟩
/-- Constant `3` register (`13`). -/
abbrev rThree : Fin 28 := ⟨13, by omega⟩
/-- Outer mask index `U` / `S` register (`14`). -/
abbrev rU : Fin 28 := ⟨14, by omega⟩
/-- Complement / reduced mask register (`15`). -/
abbrev rS : Fin 28 := ⟨15, by omega⟩
/-- Current submask / running minimum register (`16`). -/
abbrev rSub : Fin 28 := ⟨16, by omega⟩
/-- Row pointer for `U` / bit index `i` register (`17`). -/
abbrev rRowU : Fin 28 := ⟨17, by omega⟩
/-- Row pointer for `U'` / bit power `2 ^ i` register (`18`). -/
abbrev rRowUp : Fin 28 := ⟨18, by omega⟩
/-- Lowest-bit power `2 ^ j` register (`19`). -/
abbrev rBitJ : Fin 28 := ⟨19, by omega⟩
/-- Next canonical ID / level node counter register (`20`). -/
abbrev rNextId : Fin 28 := ⟨20, by omega⟩
/-- Stamp / submask cursor register (`21`). -/
abbrev rStamp : Fin 28 := ⟨21, by omega⟩
/-- Scratch register 1 (`22`). -/
abbrev rTmp1 : Fin 28 := ⟨22, by omega⟩
/-- Scratch register 2 (`23`). -/
abbrev rTmp2 : Fin 28 := ⟨23, by omega⟩
/-- Inner loop active flag register (`24`). -/
abbrev rDone : Fin 28 := ⟨24, by omega⟩
/-- Scratch register 3 (`25`). -/
abbrev rTmp3 : Fin 28 := ⟨25, by omega⟩
/-- Scratch register 4 (`26`). -/
abbrev rTmp4 : Fin 28 := ⟨26, by omega⟩
/-- Monotone timestamp epoch register for `nodeDPCode` (`27`). -/
abbrev rEpoch : Fin 28 := ⟨27, by omega⟩

/-- Load instance parameters and compute array base pointers (`15` instructions). -/
@[expose] def setupCode : Code .standard 28 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rAll ← rTwoN - rOne;
  rFourN ← rTwoN <<< rN;
  rTmp1 ← #4;
  rCntBase ← rTwoN + rTmp1;
  rDpBase ← rCntBase + rTwoN;
  rIdBase ← rDpBase + rTwoN;
  rStampBase ← rIdBase + rFourN;
  rValBase ← rStampBase + rFourN ]

/-- Single iteration of the `U = 0` initialization loop. -/
@[expose] def initU0Body : Code .standard 28 := ram[
  rTmp1 ← rThree + rSub;
  rTmp2 ← *rTmp1;
  rTmp1 ← rIdBase + rSub;
  *rTmp1 ← rTmp2;
  if rTmp2 = rZero then [ rTmp3 ← rOne ] else [ rTmp4 ← rOne ];
  rSub ← rSub + rOne ]

/-- Initialize `idTable[0, sub]` and `countArr[0]` for free-variable mask `U = 0`. -/
@[expose] def initU0Code : Code .standard 28 := ram[
  rSub ← #0;
  rTmp3 ← #0;
  rTmp4 ← #0;
  while rSub < rTwoN do [ ⟪initU0Body⟫ ];
  rTmp1 ← rTmp3 + rTmp4;
  *rCntBase ← rTmp1 ]

/-- First half of subcube canonicalization: hash `(id0, id1)` and write `idTable[U, sub]`. -/
@[expose] def canonHashStoreCode : Code .standard 28 := ram[
  rTmp1 ← rRowUp + rSub;
  rTmp3 ← *rTmp1;
  rTmp1 ← rTmp1 + rBitJ;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp3 <<< rN;
  rTmp1 ← rTmp1 + rTmp2;
  rTmp4 ← rStampBase + rTmp1;
  rTmp2 ← *rTmp4;
  rTmp1 ← rValBase + rTmp1;
  if rTmp2 = rStamp then [
    rTmp3 ← *rTmp1
  ] else [
    *rTmp4 ← rStamp;
    *rTmp1 ← rNextId;
    rTmp3 ← rNextId;
    rNextId ← rNextId + rOne
  ];
  rTmp1 ← rRowU + rSub;
  *rTmp1 ← rTmp3 ]

/-- Second half of subcube canonicalization: advance `sub` to the next submask of `S`. -/
@[expose] def canonSubStepCode : Code .standard 28 := ram[
  if rSub = rZero then [
    rDone ← rZero
  ] else [
    rSub ← rSub - rOne;
    rSub ← rSub &&& rS
  ] ]

/-- Single subcube canonicalization step for `(U, sub)`. -/
@[expose] def canonInnerBody : Code .standard 28 :=
  ram[ ⟪canonHashStoreCode⟫; ⟪canonSubStepCode⟫ ]

/-- Setup block of `canonOuterBody` before the submask loop (`12` instructions). -/
@[expose] def canonOuterSetupCode : Code .standard 28 := ram[
  rS ← rAll - rU;
  rTmp1 ← rU - rOne;
  rTmp2 ← rU &&& rTmp1;
  rBitJ ← rU - rTmp2;
  rTmp1 ← rU <<< rN;
  rRowU ← rIdBase + rTmp1;
  rTmp1 ← rTmp2 <<< rN;
  rRowUp ← rIdBase + rTmp1;
  rNextId ← #0;
  rStamp ← rU + rOne;
  rSub ← rS;
  rDone ← #1 ]

/-- Outer loop body canonicalizing all `2 ^ |S|` subcubes at free mask `U ≥ 1`. -/
@[expose] def canonOuterBody : Code .standard 28 := ram[
  ⟪canonOuterSetupCode⟫;
  while rZero < rDone do [ ⟪canonInnerBody⟫ ];
  rTmp1 ← rCntBase + rU;
  *rTmp1 ← rNextId;
  rU ← rU + rOne ]

/-- Full shared subcube canonicalizer over all `3 ^ n` subcubes. -/
@[expose] def canonicalizeCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪initU0Code⟫;
  rU ← #1;
  while rU < rTwoN do [ ⟪canonOuterBody⟫ ] ]

/-- Inner transition step for `widthDP` testing variable `i` (`rRowU`) in mask `S` (`rU`). -/
@[expose] def widthInnerBody : Code .standard 28 := ram[
  rTmp1 ← rU &&& rRowUp;
  if rTmp1 = rZero then [
    rRowU ← rRowU + rOne
  ] else [
    rTmp2 ← rU - rRowUp;
    rTmp1 ← rDpBase + rTmp2;
    rTmp2 ← *rTmp1;
    if rTmp2 < rSub then [ rSub ← rTmp2 ] else [ rTmp2 ← rTmp2 ];
    rRowU ← rRowU + rOne
  ];
  rRowUp ← rRowUp + rRowUp ]

/-- Outer step computing `dpArr[S] = widthDP f S` for `S = rU ≥ 1`. -/
@[expose] def widthOuterBody : Code .standard 28 := ram[
  rSub ← rTwoN + rOne;
  rRowU ← #0;
  rRowUp ← #1;
  while rRowU < rN do [ ⟪widthInnerBody⟫ ];
  rTmp1 ← rAll - rU;
  rTmp1 ← rCntBase + rTmp1;
  rTmp2 ← *rTmp1;
  if rSub < rTmp2 then [ rSub ← rTmp2 ] else [ rSub ← rSub ];
  rTmp1 ← rDpBase + rU;
  *rTmp1 ← rSub;
  rU ← rU + rOne ]

/-- Shared epilogue reading `dpArr[allM]` and comparing it against `rThr`. -/
@[expose] def dpDecisionCode : Code .standard 28 := ram[
  rTmp1 ← rDpBase + rAll;
  rTmp2 ← *rTmp1;
  ⟪thresholdDecisionCode rOut rZero rOne rThr rTmp2⟫ ]

/-- Phase 2 subset DP and threshold comparison for `PermOBDDWidthMCSP`. -/
@[expose] def widthDPCode : Code .standard 28 := ram[
  rTmp1 ← rCntBase + rAll;
  rTmp2 ← *rTmp1;
  *rDpBase ← rTmp2;
  rU ← #1;
  while rU < rTwoN do [ ⟪widthOuterBody⟫ ];
  ⟪dpDecisionCode⟫ ]

/-- First half of reduced-node inner step: check non-redundancy and deduplicate via `stampTable`. -/
@[expose] def nodeCheckCountCode : Code .standard 28 := ram[
  rTmp1 ← rRowUp + rStamp;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp1 + rBitJ;
  rTmp3 ← *rTmp1;
  if rTmp2 = rTmp3 then [
    rTmp1 ← rTmp1
  ] else [
    rTmp1 ← rTmp4 + rStamp;
    rTmp2 ← *rTmp1;
    rTmp1 ← rStampBase + rTmp2;
    rTmp3 ← *rTmp1;
    if rTmp3 = rEpoch then [
      rTmp1 ← rTmp1
    ] else [
      *rTmp1 ← rEpoch;
      rNextId ← rNextId + rOne
    ]
  ] ]

/-- Second half of reduced-node inner step: advance submask `rStamp` inside `rS`. -/
@[expose] def nodeSubStepCode : Code .standard 28 := ram[
  if rStamp = rZero then [
    rDone ← rZero
  ] else [
    rStamp ← rStamp - rOne;
    rStamp ← rStamp &&& rS
  ] ]

/-- Innermost submask step counting distinct non-redundant OBDD nodes for `(S', i)`. -/
@[expose] def nodeInnerBody : Code .standard 28 :=
  ram[ ⟪nodeCheckCountCode⟫; ⟪nodeSubStepCode⟫ ]

/-- Setup block of `nodeMidBody` when bit `i` belongs to mask `S` (`10` instructions). -/
@[expose] def nodeMidSetupCode : Code .standard 28 := ram[
  rS ← rU - rBitJ;
  rTmp1 ← rAll - rU;
  rTmp2 ← rTmp1 <<< rN;
  rRowUp ← rIdBase + rTmp2;
  rTmp1 ← rAll - rS;
  rTmp2 ← rTmp1 <<< rN;
  rTmp4 ← rIdBase + rTmp2;
  rNextId ← #0;
  rStamp ← rS;
  rDone ← #1 ]

/-- Epilogue block of `nodeMidBody` updating `rEpoch`, `rSub`, and `rRowU`. -/
@[expose] def nodeMidPostCode : Code .standard 28 := ram[
  rEpoch ← rEpoch + rOne;
  rTmp1 ← rDpBase + rS;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rNextId;
  if rTmp2 < rSub then [ rSub ← rTmp2 ] else [ rTmp2 ← rTmp2 ];
  rRowU ← rRowU + rOne ]

/-- Middle loop step testing candidate last variable `i` (`rRowU`) in `S` (`rU`). -/
@[expose] def nodeMidBody : Code .standard 28 := ram[
  rTmp1 ← rU &&& rBitJ;
  if rTmp1 = rZero then [
    rRowU ← rRowU + rOne
  ] else [
    ⟪nodeMidSetupCode⟫;
    while rZero < rDone do [ ⟪nodeInnerBody⟫ ];
    ⟪nodeMidPostCode⟫
  ];
  rBitJ ← rBitJ + rBitJ ]

/-- Outer step computing `dpArr[S] = nodeDP f S` for `S = rU ≥ 1`. -/
@[expose] def nodeOuterBody : Code .standard 28 := ram[
  rSub ← rTwoN;
  rRowU ← #0;
  rBitJ ← #1;
  while rRowU < rN do [ ⟪nodeMidBody⟫ ];
  rTmp1 ← rDpBase + rU;
  *rTmp1 ← rSub;
  rU ← rU + rOne ]

/-- Phase 2 subset DP and threshold comparison for `PermOBDDReducedNodeMCSP`. -/
@[expose] def nodeDPCode : Code .standard 28 := ram[
  *rDpBase ← rZero;
  rEpoch ← rTwoN + rOne;
  rU ← #1;
  while rU < rTwoN do [ ⟪nodeOuterBody⟫ ];
  ⟪dpDecisionCode⟫ ]

/-! ### Memory-layout constants and fit bounds -/

/-- Base address of `countArr[0..2^n)`. -/
@[expose] def cntBase (n : ℕ) : ℕ := 2 ^ n + 4
/-- Base address of `dpArr[0..2^n)`. -/
@[expose] def dpBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4
/-- Base address of `idTable[0..4^n)`. -/
@[expose] def idBase (n : ℕ) : ℕ := 3 * 2 ^ n + 4
/-- Base address of `stampTable[0..4^n)`. -/
@[expose] def stampBase (n : ℕ) : ℕ := 4 ^ n + 3 * 2 ^ n + 4
/-- Base address of `valTable[0..4^n)`. -/
@[expose] def valBase (n : ℕ) : ℕ := 2 * 4 ^ n + 3 * 2 ^ n + 4

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

theorem obdd_fits_bound {n w v : ℕ} (hw : 2 * n + 4 ≤ w) (hv : v < 16 * 4 ^ n) :
    Fits w v := by
  have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  exact fits_of_lt_two_pow_add (m := 2 * n) (k := 4) hw (by omega)

theorem obdd_addr_fits {n w a : ℕ} (hw : 2 * n + 4 ≤ w)
    (ha : a ≤ 3 * 4 ^ n + 3 * 2 ^ n + 4) : Fits w a := by
  have h1 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
  have h2 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
  exact obdd_fits_bound hw (by omega)

theorem obdd_shift_add_lt_four_pow {n U t : ℕ} (hU : U < 2 ^ n) (ht : t < 2 ^ n) :
    U <<< n + t < 4 ^ n := by
  have h4eq : 4 ^ n = 2 ^ n * 2 ^ n := mul_pow 2 2 n
  rw [Nat.shiftLeft_eq]
  linarith [Nat.mul_le_mul_right (2 ^ n) hU, Nat.succ_mul U (2 ^ n)]

theorem obdd_row_lt_of_lt {n V U t : ℕ} (hVU : V < U) (ht : t < 2 ^ n) :
    idBase n + (V <<< n) + t < idBase n + (U <<< n) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  linarith [Nat.mul_le_mul_right (2 ^ n) hVU, Nat.succ_mul V (2 ^ n)]

theorem obdd_row_lt_stampBase {n U t : ℕ} (hU : U < 2 ^ n) (ht : t < 2 ^ n) :
    idBase n + (U <<< n) + t < stampBase n := by
  have hle := obdd_shift_add_lt_four_pow hU ht
  wram_omega

theorem obdd_epoch_fits {n w e : ℕ} (hw : 2 * n + 4 ≤ w)
    (he : e ≤ 2 ^ n + 1 + n * 2 ^ n) : Fits w e := by
  have h24 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
  have h4n : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
  have hmul : n * 2 ^ n ≤ 4 ^ n :=
    (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans_eq (mul_pow 2 2 n).symm
  exact obdd_fits_bound hw (by omega)

/-! ### Shared base-register and canonicalization invariants -/

/-- Constant base registers (`1..13`) preserved across all OBDD phases. -/
structure BaseRegs (x : MCSP.Instance) (d : Data 28) : Prop where
  /-- `rZero = 0`. -/
  zero : d.regs rZero = 0
  /-- `rOne = 1`. -/
  one : d.regs rOne = 1
  /-- `rThree = 3`. -/
  three : d.regs rThree = 3
  /-- `rN = x.arity`. -/
  n : d.regs rN = x.arity
  /-- `rThr = x.threshold`. -/
  thr : d.regs rThr = x.threshold
  /-- `rTwoN = 2 ^ x.arity`. -/
  twoN : d.regs rTwoN = 2 ^ x.arity
  /-- `rAll = 2 ^ x.arity - 1`. -/
  all : d.regs rAll = 2 ^ x.arity - 1
  /-- `rFourN = 4 ^ x.arity`. -/
  fourN : d.regs rFourN = 4 ^ x.arity
  /-- `rCntBase = cntBase x.arity`. -/
  cntB : d.regs rCntBase = cntBase x.arity
  /-- `rDpBase = dpBase x.arity`. -/
  dpB : d.regs rDpBase = dpBase x.arity
  /-- `rIdBase = idBase x.arity`. -/
  idB : d.regs rIdBase = idBase x.arity
  /-- `rStampBase = stampBase x.arity`. -/
  stampB : d.regs rStampBase = stampBase x.arity
  /-- `rValBase = valBase x.arity`. -/
  valB : d.regs rValBase = valBase x.arity

theorem BaseRegs.of_regs_eq {x : MCSP.Instance} {d y : Data 28} (hb : BaseRegs x d)
    (h : ∀ i : Fin 28, 1 ≤ i.val → i.val ≤ 13 → y.regs i = d.regs i) : BaseRegs x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  all := (h rAll (by decide) (by decide)).trans hb.all
  fourN := (h rFourN (by decide) (by decide)).trans hb.fourN
  cntB := (h rCntBase (by decide) (by decide)).trans hb.cntB
  dpB := (h rDpBase (by decide) (by decide)).trans hb.dpB
  idB := (h rIdBase (by decide) (by decide)).trans hb.idB
  stampB := (h rStampBase (by decide) (by decide)).trans hb.stampB
  valB := (h rValBase (by decide) (by decide)).trans hb.valB

theorem BaseRegs.st {x : MCSP.Instance} {d : Data 28} (hb : BaseRegs x d)
    {r : Fin 28} (hr : r.val = 0 ∨ 13 < r.val) (v : ℕ) : BaseRegs x (d.set r v) :=
  hb.of_regs_eq (regs_eq_range_set hr v)

theorem BaseRegs.wr {x : MCSP.Instance} {d : Data 28} (hb : BaseRegs x d)
    (a v : ℕ) : BaseRegs x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => rfl

/-- Any code preserving registers `1..13` preserves `BaseRegs`. -/
theorem BaseRegs.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 28}
    {d y : Data 28} (hb : BaseRegs x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 28, 1 ≤ i.val → i.val ≤ 13 → c.Preserves i) : BaseRegs x y :=
  hb.of_regs_eq (regs_eq_range_of_preserves he hpres)

/-- Postcondition after canonicalizing all free-variable masks `U < limit`. -/
structure CanonUpTo (x : MCSP.Instance) (limit : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- `countArr[U]` stores the number of distinct subfunctions on free mask `U`. -/
  cnt : ∀ U < limit, mem (cntBase x.arity + U) =
    (subfunctions x.function (maskToFinset (n := x.arity) U)).card
  /-- Canonical IDs are strictly below `2 ^ n` when `n > 0`. -/
  id_lt : ∀ U < limit, ∀ sub ∈ submaskSet (2 ^ x.arity - 1 - U),
    0 < x.arity → mem (idBase x.arity + (U <<< x.arity) + sub) < 2 ^ x.arity
  /-- Two submasks at free mask `U` receive equal IDs iff they induce the same subfunction. -/
  id_iff : ∀ U < limit, ∀ sub₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
    ∀ sub₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
      mem (idBase x.arity + (U <<< x.arity) + sub₁) =
        mem (idBase x.arity + (U <<< x.arity) + sub₂) ↔
          subfunAt x.function U sub₁ = subfunAt x.function U sub₂
  /-- All timestamps in `stampTable` are bounded by `limit`. -/
  stamp_le : ∀ key < 4 ^ x.arity, mem (stampBase x.arity + key) ≤ limit
  /-- Original truth-table entries at `3 + j` remain unmodified. -/
  table_eq : ∀ j (hj : j < 2 ^ x.arity), mem (3 + j) = (x.table ⟨j, hj⟩).toNat

/-! ### Execution of `setupCode`, `dpDecisionCode`, and `initU0Code` -/

theorem exec_setupCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 15 ∧
      BaseRegs x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data 28).mem := by
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfcnt, hfdp⟩ :=
    setup_fits_common (n := x.arity) (by omega : x.arity + 4 ≤ w)
  have hsh2 : 2 ^ x.arity <<< x.arity = 4 ^ x.arity := by
    rw [Nat.shiftLeft_eq, ← pow_add, ← two_mul, pow_mul]
    norm_num
  wram_exec [setupCode, obdd_addr_fits hw, init_mem_one x, init_mem_two x,
    Nat.shiftLeft_eq, one_mul, hsh2]
  refine ⟨?_, rfl⟩
  constructor <;>
    first | (wram_simp [cntBase]; done) | (wram_simp [dpBase, idBase, stampBase, valBase]; omega)

theorem exec_dpDecisionCode (x : MCSP.Instance) {w v : ℕ} (hw : 2 * x.arity + 4 ≤ w)
    {d : Data 28} (hb : BaseRegs x d)
    (hv : d.mem (dpBase x.arity + (2 ^ x.arity - 1)) = v) :
    ∃ y, ExecWithin w dpDecisionCode d y 5 ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ v ≤ x.threshold) := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hfdpAll : Fits w (dpBase x.arity + (2 ^ x.arity - 1)) :=
    obdd_addr_fits hw (by wram_omega)
  unfold dpDecisionCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.dpB, hb.all, hv]
  refine WP.of_spec (exec_thresholdDecisionCode (w := w) (rOut := outReg)
    (by wram_simp [hb.zero]) (by wram_simp [hb.one]) (by wram_simp [hb.thr])
    (by wram_simp)) fun y ⟨hle, hiff⟩ => ⟨by omega, hle, hiff⟩

/-- Loop invariant for initializing `idTable[0, 0..j)` and tracking whether `false`/`true` appear
in the first `j` truth-table entries. -/
private structure InitU0Inv (x : MCSP.Instance) (j : ℕ) (d : Data 28) : Prop where
  j_le : j ≤ 2 ^ x.arity
  base : BaseRegs x d
  rSub_eq : d.regs rSub = j
  hasFalse_eq :
    d.regs rTmp3 = (if ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false then 1 else 0)
  hasTrue_eq :
    d.regs rTmp4 = (if ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true then 1 else 0)
  id_eq : ∀ t (_ : t < j) (htN : t < 2 ^ x.arity),
    d.mem (idBase x.arity + t) = (x.table ⟨t, htN⟩).toNat
  frame : ∀ a, ¬(idBase x.arity ≤ a ∧ a < idBase x.arity + j) →
    d.mem a = (Data.init (encodeMCSPWords x) : Data 28).mem a

private theorem exec_initU0Body (x : MCSP.Instance) {w j : ℕ} (hw : 2 * x.arity + 4 ≤ w)
    {y : Data 28} (hy : InitU0Inv x j y) (hjlt : j < 2 ^ x.arity) :
    ∃ z, ExecWithin w initU0Body y z 8 ∧ InitU0Inv x (j + 1) z ∧ z.regs rSub = j + 1 := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hmem_tab : y.mem (3 + j) = (x.table ⟨j, hjlt⟩).toNat :=
    mem_table_of_frame x (by wram_omega) hjlt hy.frame
  let entry (t : ℕ) : ℕ := if ht : t < 2 ^ x.arity then (x.table ⟨t, ht⟩).toNat else 0
  have ⟨hid', hfr'⟩ := prefix_write_step
    (z := Function.update y.mem (idBase x.arity + j) (x.table ⟨j, hjlt⟩).toNat)
    (d := idBase x.arity) (j := j) (e := entry)
    (fun t ht => by
      simpa only [entry, dite_eq_left (lt_trans ht hjlt)] using hy.id_eq t ht (lt_trans ht hjlt))
    hy.frame (by simp only [entry, dite_eq_left hjlt])
  have hiff_ne (b : Bool) (hne : x.table ⟨j, hjlt⟩ ≠ b) :
      ((∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = b) ↔
        ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = b) :=
    ⟨fun ⟨t, htj1, htN, htv⟩ =>
      if htj : t = j then absurd (htj ▸ htv) hne else ⟨t, by omega, htN, htv⟩,
     fun ⟨t, htj, htN, htv⟩ => ⟨t, by omega, htN, htv⟩⟩
  have hmk (z : Data 28) (hb : BaseRegs x z) (hsub : z.regs rSub = j + 1)
      (hf : z.regs rTmp3 =
        if ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false then 1 else 0)
      (ht : z.regs rTmp4 =
        if ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true then 1 else 0)
      (hmem : z.mem = Function.update y.mem (idBase x.arity + j) (x.table ⟨j, hjlt⟩).toNat) :
      InitU0Inv x (j + 1) z ∧ z.regs rSub = j + 1 :=
    ⟨{ j_le := by omega, base := hb, rSub_eq := hsub, hasFalse_eq := hf, hasTrue_eq := ht
       id_eq := fun t htj htN => by simpa only [hmem, entry, dite_eq_left htN] using hid' t htj
       frame := fun a ha => by simpa only [hmem] using hfr' a ha }, hsub⟩
  wram_exec [initU0Body, obdd_addr_fits hw, hy.base.zero, hy.base.one, hy.base.three, hy.base.idB,
    hy.rSub_eq, hmem_tab]
  · have hfalse : x.table ⟨j, hjlt⟩ = false := by
      have h0 : (x.table ⟨j, hjlt⟩).toNat = 0 := ‹_›
      cases ht : x.table ⟨j, hjlt⟩ <;> simp [ht] at h0 ⊢
    exact hmk _
      (by repeat (first | exact hy.base | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)))
      (by wram_simp)
      (by wram_simp [hy.base.one,
        show ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false from
          ⟨j, by omega, hjlt, hfalse⟩])
      (by wram_simp [hy.hasTrue_eq, hiff_ne true (by simp [hfalse])]) rfl
  · have htrue : x.table ⟨j, hjlt⟩ = true := by
      have hne : (x.table ⟨j, hjlt⟩).toNat ≠ 0 := ‹_›
      cases ht : x.table ⟨j, hjlt⟩ <;> simp [ht] at hne ⊢
    exact hmk _
      (by repeat (first | exact hy.base | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)))
      (by wram_simp)
      (by wram_simp [hy.hasFalse_eq, hiff_ne false (by simp [htrue])])
      (by wram_simp [hy.base.one,
        show ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true from
          ⟨j, by omega, hjlt, htrue⟩]) rfl

private theorem card_subfunctions_zero_eq (x : MCSP.Instance) :
    (subfunctions x.function (maskToFinset (n := x.arity) 0)).card =
      (if ∃ t < 2 ^ x.arity, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false then 1 else 0) +
      (if ∃ t < 2 ^ x.arity, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true then 1 else 0) := by
  classical
  set N := 2 ^ x.arity
  rw [← image_subfunAt_eq_subfunctions x.function (Nat.two_pow_pos x.arity)]
  have hsub_all : submaskSet (N - 1 - 0) = Finset.range N := by
    ext t
    rw [Nat.sub_zero, mem_submaskSet_iff_subset (Nat.sub_lt (Nat.two_pow_pos x.arity) one_pos),
      Finset.mem_range, maskToFinset_all]
    exact ⟨And.left, fun ht => ⟨ht, Finset.subset_univ _⟩⟩
  rw [hsub_all]
  let constFn (b : Bool) : BooleanFunction x.arity := fun _ => b
  have hmemB (b : Bool) : constFn b ∈ (Finset.range N).image (subfunAt x.function 0) ↔
      ∃ t < N, ∃ ht : t < N, x.table ⟨t, ht⟩ = b := by
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨t, ht, hteq⟩ => ⟨t, ht, ht, ?_⟩,
      fun ⟨t, ht, _, htb⟩ => ⟨t, ht, funext fun _ => by rw [subfunAt_zero_eq_const x ht, htb]⟩⟩
    simpa only [subfunAt_zero_eq_const x ht] using congrFun hteq (fun _ => false)
  have hsub_pair :
      (Finset.range N).image (subfunAt x.function 0) ⊆ {constFn false, constFn true} := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have ht' := Finset.mem_range.mp ht
    rw [show subfunAt x.function 0 t = constFn (x.table ⟨t, ht'⟩) from
      funext (subfunAt_zero_eq_const x ht')]
    cases x.table ⟨t, ht'⟩ <;> simp
  have hneFT : constFn false ≠ constFn true :=
    fun h => Bool.noConfusion (congrFun h (fun _ => false))
  rw [← Finset.inter_eq_right.mpr hsub_pair, ← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_pair hneFT]
  simp only [hmemB, N]

theorem exec_initU0Code (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) {d0 : Data 28} (hb : BaseRegs x d0)
    (hmem : d0.mem = (Data.init (encodeMCSPWords x) : Data 28).mem) :
    ∃ y, ExecWithin w initU0Code d0 y (10 * 2 ^ x.arity + 7) ∧
      BaseRegs x y ∧ CanonUpTo x 1 y.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hf0 : Fits w 0 := fits_zero w
  set N := 2 ^ x.arity
  unfold initU0Code
  refine (WP.seq ?_).exists_execWithin
  wram_exec
  refine WP.name fun d1 hd1 => ?_
  have hd1_sub : d1.regs rSub = 0 := hd1 ▸ (by wram_simp)
  have hd1_I : InitU0Inv x 0 d1 := by
    subst hd1
    exact
      { j_le := Nat.zero_le N
        base := by repeat (first | exact hb | apply BaseRegs.st _ (by decide))
        rSub_eq := by wram_simp
        hasFalse_eq := by wram_simp [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
        hasTrue_eq := by wram_simp [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
        id_eq := fun _ h _ => by omega
        frame := fun a _ => by simp [Data.set_mem, hmem] }
  have hloop : ∃ z, ExecWithin w (.loop (.lt rSub rTwoN) initU0Body) d1 z
      ((N - 0) * (8 + 2) + 2) ∧ InitU0Inv x N z ∧ z.regs rSub = N := by
    rw [← hd1_sub]
    exact ExecWithin.loop_count (index := rSub) (limit := rTwoN) (N := N) (T := 8) (InitU0Inv x)
      (fun _ hy => hy.base.twoN) (fun _ hy hlt => exec_initU0Body x hw hy hlt)
      (by omega) (by simpa only [hd1_sub] using hd1_I)
  wram_call hloop with z ⟨hzI, _⟩
  have hfsum : Fits w (z.regs rTmp3 + z.regs rTmp4) := by
    rw [hzI.hasFalse_eq, hzI.hasTrue_eq]
    split_ifs <;> exact obdd_fits_bound hw (by omega)
  have hsub_lt : ∀ sub ∈ submaskSet (N - 1 - 0), sub < N := fun sub hsub =>
    ((mem_submaskSet_iff_subset (Nat.sub_lt (Nat.two_pow_pos x.arity) one_pos)).mp
      (Nat.sub_zero (N - 1) ▸ hsub)).1
  wram_exec [hzI.base.cntB]
  refine ⟨by repeat (first | exact hzI.base | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
    { cnt := fun U hU => by
        obtain rfl : U = 0 := by omega
        rw [Data.write_mem, Data.set_mem, Nat.add_zero, Function.update_self,
          hzI.hasFalse_eq, hzI.hasTrue_eq, card_subfunctions_zero_eq]
      id_lt := fun U hU sub hsub hn => by
        obtain rfl : U = 0 := by omega
        have hlt := hsub_lt sub hsub
        simp only [Nat.zero_shiftLeft, Nat.add_zero]
        update_simp
        rw [hzI.id_eq sub hlt hlt]
        have hpow2 : 2 ≤ 2 ^ x.arity := by simpa using Nat.pow_le_pow_right Nat.two_pos hn
        cases x.table ⟨sub, hlt⟩ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      id_iff := fun U hU sub₁ hsub₁ sub₂ hsub₂ => by
        obtain rfl : U = 0 := by omega
        have hlt₁ := hsub_lt sub₁ hsub₁
        have hlt₂ := hsub_lt sub₂ hsub₂
        simp only [Nat.zero_shiftLeft, Nat.add_zero]
        update_simp
        rw [hzI.id_eq sub₁ hlt₁ hlt₁, hzI.id_eq sub₂ hlt₂ hlt₂]
        refine ⟨fun heq => funext fun _ => ?_, fun heq => ?_⟩
        · rw [subfunAt_zero_eq_const x hlt₁, subfunAt_zero_eq_const x hlt₂]
          cases h1 : x.table ⟨sub₁, hlt₁⟩ <;> cases h2 : x.table ⟨sub₂, hlt₂⟩ <;>
            simp [h1, h2] at heq ⊢
        · have := congrFun heq (fun _ => false)
          rw [subfunAt_zero_eq_const x hlt₁, subfunAt_zero_eq_const x hlt₂] at this
          rw [this]
      stamp_le := fun key _ => by
        update_simp
        rw [mem_zero_of_frame x (by wram_omega) (by wram_omega) hzI.frame]
        omega
      table_eq := fun j hj => by
        update_simp
        exact mem_table_of_frame x (by wram_omega) hj hzI.frame }⟩

end OBDDReg

end Cslib.MCSP
