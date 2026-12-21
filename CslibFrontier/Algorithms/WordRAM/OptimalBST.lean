/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.OptimalBST.Knuth
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp

/-!
# Word-RAM optimal binary search trees and Knuth's quadratic speedup

Checked Word-RAM implementations and `O(n³)` / `O(n²)` running-time bounds for the dynamic programs
of `CslibFrontier.Algorithms.Lean.OptimalBST.Knuth`:

* **Cubic optimal BST** (`plainBSTProgram`): fills the interval cost and root tables by increasing
  interval length `d + 1 = 1, …, n`, scanning every candidate root `k ∈ [i + 1, j]`. Computes
  `(plainBST I.weightFn I.numKeys).cost = optCost I.weightFn 0 I.numKeys` for **every** encoded
  weight table `I : OptimalBSTInstance` in at most `17 (n + 1)³` standard-basis instructions.
* **Knuth's window optimal BST** (`knuthBSTProgram`): restricts each cell `(i, j]` with `i + 1 < j`
  to the candidate-root window `[root(i, j - 1), root(i + 1, j)]` read from the previous diagonal in
  memory. Whenever `I.weightFn` satisfies `QuadrangleIneq` and `MonotoneOnIntervals`
  (`OptimalBSTInstance.IsKnuthValid`), the windows along each diagonal telescope
  (`sum_knuth_window_le`) and `knuthBSTProgram` computes `(knuthBST I.weightFn I.numKeys).cost` in
  at most `58 (n + 1)²` instructions.

Both programs instantiate a shared private dynamic-programming engine parameterized by the
candidate-window subprogram. Every header read, row-major address calculation, table lookup,
candidate comparison, memory store, loop branch/jump, and final `halt` is charged by the Word-RAM
semantics.

## Main definitions

* `Cslib.Algorithms.WordRAM.OptimalBST.OptimalBSTInstance`: an `n`-key instance carrying the
  `(n + 1) × (n + 1)` interval weight matrix `weights`, its clamped extension
  `OptimalBSTInstance.weightFn`, its flat word layout `OptimalBSTInstance.encode`, its word-width
  condition `OptimalBSTInstance.FitsWidth`, and the quadrangle/monotonicity predicate
  `OptimalBSTInstance.IsKnuthValid`.
* `Cslib.Algorithms.WordRAM.OptimalBST.OptimalBSTInstance.ofWeight`: restricts any interval weight
  `w : ℕ → ℕ → ℕ` to keys `1, …, n` while preserving `QuadrangleIneq` and `MonotoneOnIntervals`.
* `Cslib.Algorithms.WordRAM.OptimalBST.plainBSTProgram`, `knuthBSTProgram`: fixed
  `Program .standard 22` programs for the cubic and Knuth window algorithms.

## Main results

* `Cslib.Algorithms.WordRAM.OptimalBST.computesInTime_plainBST`,
  `uniformComputableInTime_plainBST`: `plainBSTProgram` computes
  `(plainBST I.weightFn I.numKeys).cost` in at most `17 (n + 1)³` instructions for every
  `OptimalBSTInstance` at fitting widths.
* `Cslib.Algorithms.WordRAM.OptimalBST.executes_knuthBST`, `computesInTime_knuthBST`,
  `uniformComputableInTime_knuthBST`: under `QuadrangleIneq` and `MonotoneOnIntervals`,
  `knuthBSTProgram` computes `(knuthBST I.weightFn I.numKeys).cost` in at most `58 (n + 1)²`
  instructions at fitting widths.
* `Cslib.Algorithms.WordRAM.OptimalBST.OptimalBSTInstance.isKnuthValid_knuthWeight`: instances built
  from `knuthWeight p q` satisfy `IsKnuthValid`.

## References

* [D. E. Knuth, *Optimum binary search trees*][Knuth1971]
* [F. F. Yao, *Efficient dynamic programming using quadrangle inequalities*][Yao1980b]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*, Section 15.5][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.OptimalBST

open Cslib.Algorithms.Lean.OptimalBST
open Cslib.WordRAM
open Finset

/-! ## Encoded optimal-BST instances -/

/-- An encoded optimal-BST instance on keys `1, …, numKeys` with interval weights
`weights i j` (`0 ≤ i, j ≤ numKeys`). -/
structure OptimalBSTInstance where
  /-- Number of keys `n`. -/
  numKeys : ℕ
  /-- Interval weight matrix `w(i, j)` for `0 ≤ i, j ≤ numKeys`. -/
  weights : Fin (numKeys + 1) → Fin (numKeys + 1) → ℕ

namespace OptimalBSTInstance

/-- Clamped extension of `I.weights` to `ℕ → ℕ → ℕ`, preserving `QuadrangleIneq` and
`MonotoneOnIntervals`. -/
@[expose] def weightFn (I : OptimalBSTInstance) (i j : ℕ) : ℕ :=
  I.weights ⟨min i I.numKeys, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    ⟨min j I.numKeys, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem weightFn_eq_weights (I : OptimalBSTInstance) {i j : ℕ} (hi : i ≤ I.numKeys)
    (hj : j ≤ I.numKeys) :
    I.weightFn i j = I.weights ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ := by
  simp only [weightFn, Nat.min_eq_left hi, Nat.min_eq_left hj]

/-- Row-major `(numKeys + 1)²`-word table of `I.weights`. -/
@[expose] def weightTable (I : OptimalBSTInstance) : List ℕ :=
  (List.finRange (I.numKeys + 1)).flatMap fun i => List.ofFn (I.weights i)

/-- Flat Word-RAM input `[numKeys] ++ weightTable`. -/
@[expose] def encode (I : OptimalBSTInstance) : List ℕ :=
  [I.numKeys] ++ I.weightTable

@[simp]
theorem length_weightTable (I : OptimalBSTInstance) :
    I.weightTable.length = (I.numKeys + 1) * (I.numKeys + 1) := by
  rw [weightTable, List.flatMap_ofFn_prod, List.length_ofFn]

@[simp]
theorem length_encode (I : OptimalBSTInstance) :
    I.encode.length = 1 + (I.numKeys + 1) * (I.numKeys + 1) := by
  simp only [encode, List.singleton_append, List.length_cons, length_weightTable]; omega

/-- Largest interval weight in `I.weightTable`. -/
@[expose] def maxWeight (I : OptimalBSTInstance) : ℕ :=
  I.weightTable.foldr max 0

/-- Address upper bound covering input words, loop counters, and both `(numKeys + 1)²`-word
working tables (`cost` and `root`). -/
@[expose] def addrBound (I : OptimalBSTInstance) : ℕ :=
  I.encode.length + I.numKeys + 2 * ((I.numKeys + 1) * (I.numKeys + 1)) + 4

/-- Value upper bound `(numKeys + 1) * maxWeight`, dominating every input weight and intermediate
DP cost sum on intervals inside `[0, numKeys]`. -/
@[expose] def valueBound (I : OptimalBSTInstance) : ℕ :=
  (I.numKeys + 1) * I.maxWeight

/-- Word-width condition for `plainBSTProgram` and `knuthBSTProgram`. -/
abbrev FitsWidth (I : OptimalBSTInstance) (w : ℕ) : Prop :=
  Fits w I.addrBound ∧ Fits w I.valueBound

theorem weights_le_maxWeight (I : OptimalBSTInstance) (i j : Fin (I.numKeys + 1)) :
    I.weights i j ≤ I.maxWeight :=
  List.le_max_of_le' 0
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_ofFn.2 ⟨j, rfl⟩⟩) le_rfl

theorem weightFn_le_maxWeight (I : OptimalBSTInstance) (i j : ℕ) :
    I.weightFn i j ≤ I.maxWeight :=
  I.weights_le_maxWeight _ _

/-- `FitsWidth` already bounds the length and every word of `I.encode`. -/
theorem FitsWidth.inputFits {I : OptimalBSTInstance} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  obtain ⟨hwAddr, hwVal⟩ := hw
  dsimp only [addrBound] at hwAddr
  refine ⟨by fits, fun v hv => ?_⟩
  rcases (by simpa [encode] using hv : v = I.numKeys ∨ v ∈ I.weightTable) with rfl | hwt
  · fits
  · exact hwVal.of_le <|
      (List.le_max_of_le' 0 hwt le_rfl).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Every `OptimalBSTInstance` admits a fitting word width. -/
theorem inputAdmissible : InputAdmissible (fun _ => encode) FitsWidth := fun I => by
  obtain ⟨w, hw0, _⟩ := InputFits.exists_width I.encode (max I.addrBound I.valueBound)
  have hw : I.FitsWidth w := ⟨by fits [(fits_self _).mono hw0], by fits [(fits_self _).mono hw0]⟩
  exact ⟨w, hw, hw.inputFits⟩

/-- `I.weightFn` satisfies the quadrangle inequality and interval monotonicity required by Knuth's
quadratic speedup. -/
abbrev IsKnuthValid (I : OptimalBSTInstance) : Prop :=
  QuadrangleIneq I.weightFn ∧ MonotoneOnIntervals I.weightFn

/-- Restrict any interval weight `w : ℕ → ℕ → ℕ` to keys `1, …, n`. -/
@[expose] def ofWeight (n : ℕ) (w : ℕ → ℕ → ℕ) : OptimalBSTInstance where
  numKeys := n
  weights i j := w i.val j.val

@[simp]
theorem ofWeight_numKeys (n : ℕ) (w : ℕ → ℕ → ℕ) : (ofWeight n w).numKeys = n := rfl

theorem ofWeight_weightFn_eq (n : ℕ) (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    (ofWeight n w).weightFn i j = w (min i n) (min j n) := rfl

theorem optCost_ofWeight_eq (n : ℕ) (w : ℕ → ℕ → ℕ) :
    optCost (ofWeight n w).weightFn 0 n = optCost w 0 n :=
  optCost_congr fun a b _ hab hb => by
    simp only [ofWeight_weightFn_eq, Nat.min_eq_left (hab.le.trans hb), Nat.min_eq_left hb]

theorem plainBST_cost_ofWeight (n : ℕ) (w : ℕ → ℕ → ℕ) :
    (plainBST (ofWeight n w).weightFn n).cost = (plainBST w n).cost := by
  rw [plainBST_eq, plainBST_eq, optCost_ofWeight_eq]

theorem isKnuthValid_ofWeight {w : ℕ → ℕ → ℕ} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) (n : ℕ) : (ofWeight n w).IsKnuthValid :=
  ⟨fun _ _ _ _ h₁ h₂ h₃ =>
      hqi (min_le_min_right n h₁) (min_le_min_right n h₂) (min_le_min_right n h₃),
    fun _ _ _ _ h₁ h₂ h₃ =>
      hmono (min_le_min_right n h₁) (min_le_min_right n h₂) (min_le_min_right n h₃)⟩

theorem knuthBST_cost_ofWeight {w : ℕ → ℕ → ℕ} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) (n : ℕ) :
    (knuthBST (ofWeight n w).weightFn n).cost = (knuthBST w n).cost := by
  rw [knuthBST_eq (isKnuthValid_ofWeight hqi hmono n).1 (isKnuthValid_ofWeight hqi hmono n).2,
    knuthBST_eq hqi hmono, optCost_ofWeight_eq]

theorem isKnuthValid_knuthWeight (n : ℕ) (p q : ℕ → ℕ) :
    (ofWeight n (knuthWeight p q)).IsKnuthValid :=
  isKnuthValid_ofWeight (quadrangleIneq_knuthWeight p q)
    (monotoneOnIntervals_knuthWeight (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)) n

theorem inputAdmissible_knuthValid :
    InputAdmissible (fun _ (I : {I : OptimalBSTInstance // I.IsKnuthValid}) => I.val.encode)
      (fun I w => I.val.FitsWidth w) :=
  fun ⟨I, _⟩ => inputAdmissible I

end OptimalBSTInstance

/-! ## Registers and shared Word-RAM DP engine -/

private abbrev regN : Fin 22 := 0
private abbrev regStride : Fin 22 := 1
private abbrev regWBase : Fin 22 := 2
private abbrev regCostBase : Fin 22 := 3
private abbrev regRootBase : Fin 22 := 4
private abbrev regOne : Fin 22 := 5
private abbrev regZero : Fin 22 := 6
private abbrev regD : Fin 22 := 7
private abbrev regLen : Fin 22 := 8
private abbrev regILim : Fin 22 := 9
private abbrev regI : Fin 22 := 10
private abbrev regJ : Fin 22 := 11
private abbrev regLo : Fin 22 := 12
private abbrev regHi : Fin 22 := 13
private abbrev regK : Fin 22 := 14
private abbrev regKLim : Fin 22 := 15
private abbrev regBestCost : Fin 22 := 16
private abbrev regBestRoot : Fin 22 := 17
private abbrev regCand : Fin 22 := 18
private abbrev regTmp0 : Fin 22 := 19
private abbrev regTmp1 : Fin 22 := 20
private abbrev regOut : Fin 22 := 21

private abbrev stride (I : OptimalBSTInstance) : ℕ := I.numKeys + 1
private abbrev costBase (I : OptimalBSTInstance) : ℕ := I.encode.length + 1
private abbrev rootBase (I : OptimalBSTInstance) : ℕ := costBase I + stride I * stride I
private abbrev costAddr (I : OptimalBSTInstance) (a b : ℕ) : ℕ :=
  costBase I + (a * stride I + b)
private abbrev rootAddr (I : OptimalBSTInstance) (a b : ℕ) : ℕ :=
  rootBase I + (a * stride I + b)

private structure FixedRegs (I : OptimalBSTInstance) (st : Data 22) : Prop where
  n : st.regs regN = I.numKeys
  str : st.regs regStride = stride I
  wb : st.regs regWBase = 2
  cb : st.regs regCostBase = costBase I
  rb : st.regs regRootBase = rootBase I
  one : st.regs regOne = 1
  zero : st.regs regZero = 0

private def bstSetup : Code .standard 22 :=
  ram[
    regZero ← #0;
    regOne ← #1;
    regWBase ← #2;
    regTmp0 ← #1;
    regN ← *regTmp0;
    regStride ← regN + regOne;
    regCostBase ← *regZero;
    regCostBase ← regCostBase + regOne;
    regTmp0 ← regStride * regStride;
    regRootBase ← regCostBase + regTmp0;
    regD ← #0 ]

private def plainWindowCode : Code .standard 22 :=
  ram[
    regLo ← regI + regOne;
    regHi ← regJ ]

private def knuthWindowPos : Code .standard 22 :=
  ram[
    regTmp0 ← regI * regStride;
    regTmp1 ← regJ - regOne;
    regTmp0 ← regTmp0 + regTmp1;
    regTmp0 ← regRootBase + regTmp0;
    regLo ← *regTmp0;
    regTmp0 ← regI + regOne;
    regTmp0 ← regTmp0 * regStride;
    regTmp0 ← regTmp0 + regJ;
    regTmp0 ← regRootBase + regTmp0;
    regHi ← *regTmp0 ]

private def knuthWindowCode : Code .standard 22 :=
  .branch (.lt regZero regD)
    knuthWindowPos
    (ram[
      regLo ← regJ;
      regHi ← regJ ])

private def evalCandLeft : Code .standard 22 :=
  ram[
    regTmp0 ← regI * regStride;
    regTmp1 ← regK - regOne;
    regTmp0 ← regTmp0 + regTmp1;
    regTmp0 ← regCostBase + regTmp0;
    regTmp0 ← *regTmp0 ]

private def evalCandRight : Code .standard 22 :=
  ram[
    regTmp1 ← regK * regStride;
    regTmp1 ← regTmp1 + regJ;
    regTmp1 ← regCostBase + regTmp1;
    regTmp1 ← *regTmp1;
    regCand ← regTmp0 + regTmp1 ]

private def evalCandCode : Code .standard 22 :=
  .seq evalCandLeft evalCandRight

private def scanInitCode : Code .standard 22 :=
  .seq (ram[ regK ← regLo ])
    (.seq evalCandCode
      (ram[
        regBestCost ← regCand;
        regBestRoot ← regLo;
        regK ← regLo + regOne;
        regKLim ← regHi + regOne ]))

private def scanUpdateCode : Code .standard 22 :=
  .branch (.lt regBestCost regCand)
    (ram[ regBestCost ← regBestCost ])
    (ram[
      regBestCost ← regCand;
      regBestRoot ← regK ])

private def scanStepCode : Code .standard 22 :=
  .seq evalCandCode (.seq scanUpdateCode (ram[ regK ← regK + regOne ]))

private def cellAddWeight : Code .standard 22 :=
  ram[
    regTmp0 ← regI * regStride;
    regTmp0 ← regTmp0 + regJ;
    regTmp1 ← regWBase + regTmp0;
    regTmp1 ← *regTmp1;
    regBestCost ← regTmp1 + regBestCost ]

private def cellStoreBoth : Code .standard 22 :=
  ram[
    regTmp1 ← regCostBase + regTmp0;
    *regTmp1 ← regBestCost;
    regTmp1 ← regRootBase + regTmp0;
    *regTmp1 ← regBestRoot;
    regI ← regI + regOne ]

private def cellWriteCode : Code .standard 22 :=
  .seq cellAddWeight cellStoreBoth

private def cellBody (winCode : Code .standard 22) : Code .standard 22 :=
  .seq (ram[ regJ ← regI + regLen ])
    (.seq winCode
      (.seq scanInitCode
        (.seq (.loop (.lt regK regKLim) scanStepCode)
          cellWriteCode)))

private def diagPreCode : Code .standard 22 :=
  ram[
    regLen ← regD + regOne;
    regILim ← regStride - regLen;
    regI ← #0 ]

private def diagBody (winCode : Code .standard 22) : Code .standard 22 :=
  .seq diagPreCode
    (.seq (.loop (.lt regI regILim) (cellBody winCode))
      (ram[ regD ← regD + regOne ]))

private def bstFinalRead : Code .standard 22 :=
  ram[
    regTmp0 ← regCostBase + regN;
    regOut ← *regTmp0 ]

private def bstCode (winCode : Code .standard 22) : Code .standard 22 :=
  .seq bstSetup
    (.seq (.loop (.lt regD regN) (diagBody winCode))
      bstFinalRead)

/-- Fixed standard-basis Word-RAM program for the `O(n³)` optimal-BST dynamic program. -/
def plainBSTProgram : Program .standard 22 :=
  (bstCode plainWindowCode).program regOut

/-- Fixed standard-basis Word-RAM program for Knuth's `O(n²)` window optimal-BST algorithm. -/
def knuthBSTProgram : Program .standard 22 :=
  (bstCode knuthWindowCode).program regOut

/-! ## Memory representation and framing lemmas -/

private theorem bst_read_weight (I : OptimalBSTInstance) {i j : ℕ} (hi : i ≤ I.numKeys)
    (hj : j ≤ I.numKeys) :
    (Data.init I.encode : Data 22).mem (2 + (i * stride I + j)) = I.weightFn i j := by
  simpa only [OptimalBSTInstance.encode, OptimalBSTInstance.weightTable, List.length_singleton,
    List.getD_flatMap_ofFn I.weights 0 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩,
    I.weightFn_eq_weights hi hj] using
    Data.init_mem_append (r := 22) [I.numKeys] I.weightTable (i * stride I + j)

private theorem optCost_le_mul_maxWeight (I : OptimalBSTInstance) (i j : ℕ) :
    optCost I.weightFn i j ≤ (j - i) * I.maxWeight :=
  Nat.nsmul_eq_mul .. ▸ optCost_le_nsmul fun a b _ _ _ => I.weightFn_le_maxWeight a b

private def memTable (I : OptimalBSTInstance) (mem : ℕ → ℕ) : Table ℕ :=
  fun a b =>
    if a ≤ I.numKeys ∧ b ≤ I.numKeys then
      ⟨mem (costAddr I a b), mem (rootAddr I a b)⟩
    else ⟨0, 0⟩

private theorem memTable_in_bounds (I : OptimalBSTInstance) (mem : ℕ → ℕ) {a b : ℕ}
    (ha : a ≤ I.numKeys) (hb : b ≤ I.numKeys) :
    memTable I mem a b = ⟨mem (costAddr I a b), mem (rootAddr I a b)⟩ := by
  simp [memTable, ha, hb]

private theorem mem_costAddr_of_agrees {I : OptimalBSTInstance} {d a b : ℕ} {mem : ℕ → ℕ}
    (hT : Agrees I.weightFn I.numKeys d (memTable I mem)) (ha : a ≤ I.numKeys)
    (hb : b ≤ I.numKeys) (hab : b - a ≤ d) :
    mem (costAddr I a b) = optCost I.weightFn a b :=
  congrArg Entry.cost ((memTable_in_bounds I mem ha hb).symm.trans (hT a b hb hab))

private def MidDiagMem (I : OptimalBSTInstance) (d i : ℕ) (mem : ℕ → ℕ) : Prop :=
  (∀ addr < costBase I, mem addr = (Data.init I.encode : Data 22).mem addr) ∧
    Agrees I.weightFn I.numKeys d (memTable I mem) ∧
    ∀ i' < i, memTable I mem i' (i' + d + 1) =
      ⟨optCost I.weightFn i' (i' + d + 1), optRoot I.weightFn i' (i' + d + 1)⟩

attribute [local wram_arith] costAddr costBase rootAddr rootBase stride
  OptimalBSTInstance.addrBound OptimalBSTInstance.valueBound

private theorem midDiagMem_init (I : OptimalBSTInstance) :
    MidDiagMem I 0 0 (Data.init I.encode : Data 22).mem := by
  refine ⟨fun _ _ => rfl, fun a b _ hab => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  simp only [optCost_of_le I.weightFn (by omega : b ≤ a),
    optRoot_of_le I.weightFn (by omega : b ≤ a), memTable]
  split_ifs <;> first | rfl | congr 1 <;> exact Data.init_mem_of_length_lt (by wram_omega)

private theorem midDiagMem_finish (I : OptimalBSTInstance) {d : ℕ} {mem : ℕ → ℕ}
    (hm : MidDiagMem I d (I.numKeys - d) mem) :
    MidDiagMem I (d + 1) 0 mem :=
  ⟨hm.1, fun a b hb hab => if h : b - a ≤ d then hm.2.1 a b hb h else
    (show b = a + d + 1 by omega) ▸ hm.2.2 a (by omega), fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem midDiagMem_step (I : OptimalBSTInstance) {d i : ℕ}
    (hi : i < I.numKeys - d) {mem : ℕ → ℕ} (hm : MidDiagMem I d i mem) :
    MidDiagMem I d (i + 1)
      (Function.update
        (Function.update mem (costAddr I i (i + d + 1)) (optCost I.weightFn i (i + d + 1)))
        (rootAddr I i (i + d + 1)) (optRoot I.weightFn i (i + d + 1))) := by
  have _ := List.mul_add_lt_sq (by omega : i < I.numKeys + 1) (by omega : i + d + 1 < I.numKeys + 1)
  have hother {a b : ℕ} (ha : a ≤ I.numKeys) (hb : b ≤ I.numKeys) (hne : a ≠ i ∨ b ≠ i + d + 1) :
      a * stride I + b ≠ i * stride I + (i + d + 1) ∧ a * stride I + b < stride I * stride I :=
    ⟨by rcases hne with h | h <;> stride_omega, List.mul_add_lt_sq (by wram_omega) (by wram_omega)⟩
  refine ⟨fun addr hlt => ?_, fun a b hb hab => ?_, fun i' hi' => ?_⟩
  · update_simp
    exact hm.1 addr hlt
  · rw [← hm.2.1 a b hb hab]
    unfold memTable
    split_ifs with h
    · have ⟨_, _⟩ := hother h.1 h.2 (by omega)
      update_simp
    · rfl
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | rfl
    · have ⟨_, _⟩ := hother (a := i') (b := i' + d + 1) (by omega) (by omega) (Or.inl (by omega))
      rw [← hm.2.2 i' hlt, memTable_in_bounds I _ (by omega) (by omega),
        memTable_in_bounds I _ (by omega) (by omega)]
      update_simp
    · rw [memTable_in_bounds I _ (by omega) (by omega)]
      update_simp

/-! ## Execution of setup, candidate evaluation, inner scan, and cell body -/

private theorem exec_bstSetup {w : ℕ} (I : OptimalBSTInstance) (hwAddr : Fits w I.addrBound) :
    ∃ x₀, ExecWithin w bstSetup (.init I.encode) x₀ 11 ∧
      FixedRegs I x₀ ∧ x₀.regs regD = 0 ∧ x₀.mem = (Data.init I.encode : Data 22).mem := by
  have _ := I.length_encode
  have hm1 : (Data.init I.encode : Data 22).mem 1 = I.numKeys := by simp [OptimalBSTInstance.encode]
  wram_exec * [bstSetup,
    show (Data.init I.encode : Data 22).mem 0 = I.encode.length from rfl, hm1]
  exact ⟨by constructor <;> wram_simp *, by wram_simp *, rfl⟩

private theorem exec_evalCandCode {w : ℕ} (I : OptimalBSTInstance)
    (hwAddr : Fits w I.addrBound) (hwVal : Fits w I.valueBound)
    {d i k : ℕ} (hi_lt : i < I.numKeys - d)
    (hik : i < k) (hkj : k ≤ i + d + 1)
    (st : Data 22) (hfix : FixedRegs I st)
    (hi_r : st.regs regI = i) (hj_r : st.regs regJ = i + d + 1) (hk_r : st.regs regK = k)
    (hT : Agrees I.weightFn I.numKeys d (memTable I st.mem)) :
    ∃ st', ExecWithin w evalCandCode st st' 10 ∧
      st'.mem = st.mem ∧
      st'.regs regCand = (memTable I st.mem).candidate i (i + d + 1) k := by
  have _ := I.length_encode
  have _ := List.mul_add_lt_sq (by omega : i < I.numKeys + 1) (by omega : k - 1 < I.numKeys + 1)
  have _ := List.mul_add_lt_sq (by omega : k < I.numKeys + 1) (by omega : i + d + 1 < I.numKeys + 1)
  have hm1 := mem_costAddr_of_agrees hT (a := i) (b := k - 1) (by omega) (by omega) (by omega)
  have hm2 := mem_costAddr_of_agrees hT (a := k) (b := i + d + 1) (by omega) (by omega) (by omega)
  have _ : optCost I.weightFn i (k - 1) + optCost I.weightFn k (i + d + 1) ≤ I.valueBound :=
    (Nat.add_le_add (optCost_le_mul_maxWeight I i (k - 1))
      (optCost_le_mul_maxWeight I k (i + d + 1))).trans <|
      Nat.add_mul .. ▸ Nat.mul_le_mul_right _ (by omega)
  wram_exec * [evalCandCode, evalCandLeft, evalCandRight, hm1, hm2, stride, costBase]
  exact ⟨rfl, by
    wram_simp * [Table.candidate, hT i (k - 1) (by omega) (by omega),
      hT k (i + d + 1) (by omega) (by omega)]⟩

private theorem exec_scanLoop {w : ℕ} (I : OptimalBSTInstance)
    (hwAddr : Fits w I.addrBound) (hwVal : Fits w I.valueBound)
    {d i lo hi : ℕ} (hi_lt : i < I.numKeys - d)
    (h₁ : i < lo) (h₂ : lo ≤ optRoot I.weightFn i (i + d + 1))
    (h₃ : optRoot I.weightFn i (i + d + 1) ≤ hi) (h₄ : hi ≤ i + d + 1)
    (st₀ : Data 22) (hfix₀ : FixedRegs I st₀)
    (hi₀ : st₀.regs regI = i) (hj₀ : st₀.regs regJ = i + d + 1)
    (hlo₀ : st₀.regs regLo = lo) (hhi₀ : st₀.regs regHi = hi)
    (hm : MidDiagMem I d i st₀.mem) :
    ∃ stf, ExecWithin w
        (.seq scanInitCode (.seq (.loop (.lt regK regKLim) scanStepCode) cellWriteCode)) st₀ stf
        (17 * (hi - lo) + 27) ∧
      stf.regs regI = i + 1 ∧ MidDiagMem I d (i + 1) stf.mem := by
  have _ := I.length_encode
  let c := (memTable I st₀.mem).candidate i (i + d + 1)
  let P (k : ℕ) (st : Data 22) : Prop :=
    lo + 1 ≤ k ∧ st.mem = st₀.mem ∧
      (⟨st.regs regBestCost, st.regs regBestRoot⟩ : Entry ℕ) =
        (List.range' (lo + 1) (k - (lo + 1))).foldl (bestStep c) ⟨c lo, lo⟩
  wram_exec * [scanInitCode]
  wram_call (exec_evalCandCode I hwAddr hwVal hi_lt h₁ ((h₂.trans h₃).trans h₄)
      _ (by regs_frame) ..) framed [hi₀, hj₀, hm.2.1] with v₀ _ ⟨rfl, hcand₀⟩
  wram_exec * [hcand₀]
  wram_loop_count P limit (hi + 1) cost 15 [Nat.sub_self]
  · exact ⟨le_rfl, by simp [c]⟩
  · rintro k hk_lt v _ hk_r ⟨hk_ge, rfl, hbest⟩
    set cur := (List.range' (lo + 1) (k - (lo + 1))).foldl (bestStep c) ⟨c lo, lo⟩ with hcur
    have hbc : v regBestCost = cur.cost := congrArg Entry.cost hbest
    have hbr : v regBestRoot = cur.root := congrArg Entry.root hbest
    unfold scanStepCode
    wram_call (exec_evalCandCode I hwAddr hwVal hi_lt (k := k) (by omega) (by omega)
        _ (by regs_frame) ..) framed [hi₀, hj₀, hk_r, hm.2.1] with v₁ _ ⟨rfl, hcand₁⟩
    wram_exec * [scanUpdateCode, hbc, hbr, hcand₁, hk_r] <;>
      · refine ⟨by wram_simp *, by omega, by wram_simp, ?_⟩
        rw [show k + 1 - (lo + 1) = (k - (lo + 1)) + 1 by omega, List.range'_concat,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          show lo + 1 + 1 * (k - (lo + 1)) = k by omega, ← hcur, bestStep]
        first | rw [ite_eq_right (by wram_simp * [hbc, hcand₁, c]; omega)]
              | rw [ite_eq_left (by wram_simp * [hbc, hcand₁, c]; omega)]
        ext <;> wram_simp * [hbc, hbr, hcand₁, hk_r, c]
  · rintro v _ _ ⟨_, rfl, hbestf⟩
    have hbest_eq := cell_eq_opt hm.2.1 (by omega) h₁ h₂ h₃ h₄
    rw [cell, scan, show hi - lo = hi + 1 - (lo + 1) by omega, ← hbestf] at hbest_eq
    obtain ⟨hbc, hbr⟩ : _ + v regBestCost = _ ∧ v regBestRoot = _ := Entry.mk.inj hbest_eq
    have := List.mul_add_lt_sq (by omega : i < I.numKeys + 1) (by omega : i + d + 1 < I.numKeys + 1)
    have hread_w : st₀.mem (2 + (i * stride I + (i + d + 1))) = I.weightFn i (i + d + 1) :=
      (hm.1 _ (by wram_omega)).trans (bst_read_weight I (by omega) (by omega))
    have _ := (optCost_le_mul_maxWeight I i (i + d + 1)).trans
      (Nat.mul_le_mul_right I.maxWeight (by omega : i + d + 1 - i ≤ I.numKeys + 1))
    wram_exec * [cellWriteCode, cellAddWeight, cellStoreBoth, hread_w, hbc,
      stride, costBase, rootBase]
    refine ⟨by wram_simp *, ?_⟩
    wram_simp * [hread_w, hbc, hbr]
    exact midDiagMem_step I hi_lt hm

/-! ## Parameterized execution of `bstCode` -/

private theorem exec_bstCode {w : ℕ} (I : OptimalBSTInstance) (hw : I.FitsWidth w)
    (W : Window ℕ) (winCode : Code .standard 22) (Tw diagWinSumBound : ℕ)
    (hW : W.Valid I.weightFn I.numKeys)
    (hW_congr : ∀ d (T₁ T₂ : Table ℕ) i,
      Agrees I.weightFn I.numKeys d T₁ → Agrees I.weightFn I.numKeys d T₂ →
        i + d + 1 ≤ I.numKeys →
        W.lo T₁ i (i + d + 1) = W.lo T₂ i (i + d + 1) ∧
          W.hi T₁ i (i + d + 1) = W.hi T₂ i (i + d + 1))
    (hsum : ∀ d (T : Table ℕ), d < I.numKeys → Agrees I.weightFn I.numKeys d T →
      ∑ i ∈ range (I.numKeys - d),
        (W.hi T i (i + d + 1) - W.lo T i (i + d + 1) + 1) ≤ diagWinSumBound)
    (hwin_pres : ∀ r : Fin 22, r.val < 12 → winCode.Preserves r)
    (hwin : ∀ d i, i < I.numKeys - d → ∀ (st : Data 22),
      FixedRegs I st → st.regs regD = d → st.regs regI = i → st.regs regJ = i + d + 1 →
      ∃ st', ExecWithin w winCode st st' Tw ∧
        st'.mem = st.mem ∧
        st'.regs regLo = W.lo (memTable I st.mem) i (i + d + 1) ∧
        st'.regs regHi = W.hi (memTable I st.mem) i (i + d + 1)) :
    ∃ xf, ExecWithin w (bstCode winCode) (.init I.encode) xf
        (I.numKeys * (17 * diagWinSumBound + (Tw + 13) * I.numKeys + 8) + 15) ∧
      xf.regs regOut = optCost I.weightFn 0 I.numKeys := by
  obtain ⟨hwAddr, hwVal⟩ := hw
  have hpres_cell (r : Fin 22) (hr : r.val < 10) : (cellBody winCode).Preserves r := by
    refine ⟨?_, hwin_pres r (by omega), ?_, ?_, ?_⟩ <;> revert r hr <;> decide
  have hpres_diag (r : Fin 22) (hr : r.val < 7) : (diagBody winCode).Preserves r := by
    refine ⟨?_, hpres_cell r (by omega), ?_⟩ <;> revert r hr <;> decide
  have _ := I.length_encode
  refine WP.exists_execWithin ?_
  unfold bstCode
  wram_call (exec_bstSetup I hwAddr) with x₀ ⟨hfix₀, hd₀, hmem₀⟩
  have hfix_diag v m : FixedRegs I (x₀.havoc (diagBody winCode) v m) := by
    have (r : Fin 22) (hr : r.val < 7) := Data.havoc_regs_of_preserves (hpres_diag r hr) x₀ v m
    regs_frame
  wram_loop_count (fun d st => MidDiagMem I d 0 st.mem) limit I.numKeys
    cost (17 * diagWinSumBound + (Tw + 13) * I.numKeys + 6) [hfix₀.n, hd₀]
  · exact hpres_diag regN (by decide)
  · simpa only [hd₀, hmem₀] using midDiagMem_init I
  · intro d hd_lt v₁ m₁ hd_r hdb
    have hfix_st := hfix_diag v₁ m₁
    rw [← Data.havoc_mem (diagBody winCode) x₀ v₁ m₁] at hdb
    generalize x₀.havoc (diagBody winCode) v₁ m₁ = st at hd_r hfix_st hdb ⊢
    let T₀ := memTable I st.mem
    let cellCost i := 17 * (W.hi T₀ i (i + d + 1) - W.lo T₀ i (i + d + 1) + 1) + (Tw + 13)
    wram_exec * [diagBody, diagPreCode]
    set st1 := ((st.set regLen (d + 1)).set regILim (stride I - (d + 1))).set regI 0
    have hst1_ilim : st1.regs regILim = I.numKeys - d := by wram_simp [st1, stride]; omega
    have hcell_st v m : let s := st1.havoc (cellBody winCode) v m
      FixedRegs I s ∧ s.regs regD = d ∧ s.regs regLen = d + 1 ∧ s.regs regILim = I.numKeys - d := by
      have (r : Fin 22) (hr : r.val < 10) := Data.havoc_regs_of_preserves (hpres_cell r hr) st1 v m
      regs_frame
    let Φ (q : Data 22) : ℕ := ∑ t ∈ Ico (q.regs regI) (I.numKeys - d), cellCost t
    refine WP.loop_potential
      (fun q => q.regs regI ≤ I.numKeys - d ∧ MidDiagMem I d (q.regs regI) q.mem) Φ
      ⟨by wram_simp [st1, Nat.zero_le],
        by simpa only [st1, Data.set_mem, Data.set_regs_self] using hdb⟩ ?_ ?_
    · intro v₂ m₂ ⟨hle, hqm⟩ hc
      obtain ⟨hfix_q, hd_q, hlen_q, hilim_q⟩ := hcell_st v₂ m₂
      generalize st1.havoc (cellBody winCode) v₂ m₂ = q at hle hqm hc hfix_q hd_q hlen_q hilim_q ⊢
      generalize hi_r : q.regs regI = i at hle hqm hc
      have hi_lt : i < I.numKeys - d := by simpa only [Cond.holds_lt, hilim_q, hi_r] using hc
      wram_exec * [cellBody]
      wram_call (hwin d i hi_lt _ (by regs_frame) ..) framed with v₃ _ ⟨rfl, hloW, hhiW⟩
      have hfr_win (r : Fin 22) (hr : r.val < 12) :=
        Data.havoc_regs_of_preserves (hwin_pres r hr) (q.set regJ (i + (d + 1))) v₃ q.mem
      obtain ⟨hlo_eq, hhi_eq⟩ := hW_congr d (memTable I q.mem) T₀ i hqm.2.1 hdb.2.1 (by omega)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hW d T₀ i hdb.2.1 (by omega)
      wram_call (exec_scanLoop I hwAddr hwVal hi_lt h₁ h₂ h₃ h₄ _ (by regs_frame) ..)
        framed [hfr_win, hi_r, hloW, hhiW, hlo_eq, hhi_eq, hqm] with v₆ m₆ ⟨hi6, hm6⟩
      refine ⟨⟨by omega, by simpa only [hi6] using hm6⟩, ?_⟩
      wram_simp [Φ, cellCost, hi_r, hi6, Finset.sum_eq_sum_Ico_succ_bot hi_lt]; omega
    · intro v₂ m₂ ⟨hle, hm2⟩ hstop
      obtain ⟨hfix_q, hd_q, _, hilim_q⟩ := hcell_st v₂ m₂
      have hi_end : (st1.havoc (cellBody winCode) v₂ m₂).regs regI = I.numKeys - d := by
        simp only [Cond.holds_lt, hilim_q] at hstop; omega
      wram_exec *
      refine ⟨?_, by wram_simp *,
        by simpa only [Data.set_mem] using midDiagMem_finish I (hi_end ▸ hm2)⟩
      dsimp only [Φ, cellCost]
      rw [show st1.regs regI = 0 by wram_simp [st1], Nat.Ico_zero_eq_range,
        sum_add_distrib, ← mul_sum, sum_const, card_range, Nat.nsmul_eq_mul]
      nlinarith [hsum d T₀ hd_lt hdb.2.1, Nat.sub_le I.numKeys d]
  · intro v₁ m₁ _ hdb₁
    have hfix_st := hfix_diag v₁ m₁
    have hmem_out : m₁ (costBase I + I.numKeys) = optCost I.weightFn 0 I.numKeys := by
      simpa only [costAddr, Nat.zero_mul, Nat.zero_add] using
        mem_costAddr_of_agrees hdb₁.2.1 (Nat.zero_le _) le_rfl (by omega)
    wram_exec * [bstFinalRead, hmem_out]
    exact ⟨by nlinarith, by wram_simp * [hmem_out]⟩

/-! ## Cubic algorithm (`plainBSTProgram`) and Knuth's quadratic algorithm (`knuthBSTProgram`) -/

/-- **Word-RAM cubic running time of `plainBST`.** For every `I : OptimalBSTInstance` (with no
quadrangle or monotonicity hypothesis), `plainBSTProgram` computes
`(plainBST I.weightFn I.numKeys).cost` in at most `17 (n + 1)³` instructions at every fitting
width `w`. -/
theorem computesInTime_plainBST :
    plainBSTProgram.ComputesInTime (fun _ => OptimalBSTInstance.encode)
      (fun I _ => 17 * (I.numKeys + 1) ^ 3)
      OptimalBSTInstance.FitsWidth
      (fun I => (plainBST I.weightFn I.numKeys).cost) :=
  ((bstCode plainWindowCode).computesInTime_program regOut
    (time := fun I _ => I.numKeys * (17 * (I.numKeys * I.numKeys) + (2 + 13) * I.numKeys + 8) + 15)
    fun I w hw _ => by
      rw [plainBST_eq]
      exact exec_bstCode I hw Window.plain plainWindowCode 2 (I.numKeys * I.numKeys)
        (Window.valid_plain I.weightFn I.numKeys) (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
        (fun d T hd _ => by
          simpa [Window.plain, Nat.add_sub_add_left] using
            Nat.mul_le_mul (Nat.sub_le I.numKeys d) (show d + 1 ≤ I.numKeys by omega))
        (by decide)
        (fun d i hi st hfix _ hi_r hj_r => by
          have _ := hw.1
          have _ := I.length_encode
          wram_exec * [plainWindowCode]
          refine ⟨rfl, ?_, ?_⟩ <;> wram_simp * [Window.plain])).mono
    (fun _ _ => by nlinarith) (fun _ _ h => h)

/-- Uniform `O(n³)` Word-RAM computability of `plainBST` cost, bundling width admissibility. -/
theorem uniformComputableInTime_plainBST :
    UniformComputableInTime .standard (fun I => (plainBST I.weightFn I.numKeys).cost)
      (fun _ => OptimalBSTInstance.encode)
      (fun I _ => 17 * (I.numKeys + 1) ^ 3) OptimalBSTInstance.FitsWidth :=
  ⟨22, plainBSTProgram, computesInTime_plainBST, OptimalBSTInstance.inputAdmissible⟩

private theorem exec_knuthWindowCode {w : ℕ} (I : OptimalBSTInstance)
    (hwAddr : Fits w I.addrBound)
    (d i : ℕ) (hi : i < I.numKeys - d) (st : Data 22)
    (hfix : FixedRegs I st) (hd_r : st.regs regD = d)
    (hi_r : st.regs regI = i) (hj_r : st.regs regJ = i + d + 1) :
    ∃ st', ExecWithin w knuthWindowCode st st' 11 ∧
      st'.mem = st.mem ∧
      st'.regs regLo = (Window.knuth : Window ℕ).lo (memTable I st.mem) i (i + d + 1) ∧
      st'.regs regHi = (Window.knuth : Window ℕ).hi (memTable I st.mem) i (i + d + 1) := by
  have _ := I.length_encode
  have _ := List.mul_add_lt_sq (by omega : i < I.numKeys + 1) (by omega : i + d < I.numKeys + 1)
  have _ := List.mul_add_lt_sq (n := stride I) (a := i + 1) (b := i + d + 1)
    (by wram_omega) (by wram_omega)
  wram_exec * [knuthWindowCode, knuthWindowPos, stride, costBase, rootBase]
  · refine ⟨rfl, ?_, ?_⟩ <;>
      wram_simp * [Window.knuth, show i + 1 < i + d + 1 by omega, rootAddr,
        memTable_in_bounds I st.mem (a := i) (b := i + d) (by omega) (by omega),
        memTable_in_bounds I st.mem (a := i + 1) (b := i + d + 1) (by omega) (by omega)]
  · refine ⟨rfl, ?_, ?_⟩ <;> wram_simp * [Window.knuth, show d = 0 by omega]

/-- `Program.ComputesInTime` theorem for `knuthBSTProgram` over instances satisfying
`OptimalBSTInstance.IsKnuthValid`. -/
theorem computesInTime_knuthBST :
    knuthBSTProgram.ComputesInTime
      (fun _ (I : {I : OptimalBSTInstance // I.IsKnuthValid}) => I.val.encode)
      (fun I _ => 58 * (I.val.numKeys + 1) ^ 2)
      (fun I w => I.val.FitsWidth w)
      (fun I => (knuthBST I.val.weightFn I.val.numKeys).cost) :=
  ((bstCode knuthWindowCode).computesInTime_program regOut
    (time := fun (I : {I : OptimalBSTInstance // I.IsKnuthValid}) _ =>
      I.val.numKeys * (17 * (2 * I.val.numKeys) + (11 + 13) * I.val.numKeys + 8) + 15)
    fun ⟨I, hqi, hmono⟩ _ hw _ => by
      rw [knuthBST_eq hqi hmono]
      exact exec_bstCode I hw Window.knuth knuthWindowCode 11 (2 * I.numKeys)
        (Window.valid_knuth hqi hmono I.numKeys)
        (fun d T₁ T₂ i hT₁ hT₂ hj => by
          simp only [Window.knuth, Nat.add_sub_cancel, hT₁ i (i + d) (by omega) (by omega),
            hT₂ i (i + d) (by omega) (by omega), hT₁ (i + 1) (i + d + 1) hj (by omega),
            hT₂ (i + 1) (i + d + 1) hj (by omega), and_self])
        (fun d T _ hT => by
          simpa only [show I.numKeys + 1 - (d + 1) = I.numKeys - d by omega, Nat.add_assoc] using
            sum_knuth_window_le hqi hmono hT)
        (by decide) (exec_knuthWindowCode I hw.1)).mono
    (fun ⟨_, _⟩ _ => by nlinarith) (fun _ _ h => h)

/-- **Word-RAM quadratic running time of Knuth's optimal-BST algorithm.** Whenever `I.weightFn`
satisfies `QuadrangleIneq` and `MonotoneOnIntervals`, `knuthBSTProgram` halts within
`58 (n + 1)²` instructions returning `(knuthBST I.weightFn I.numKeys).cost` at every fitting
width `w`. -/
theorem executes_knuthBST {I : OptimalBSTInstance} {w : ℕ}
    (hqi : QuadrangleIneq I.weightFn) (hmono : MonotoneOnIntervals I.weightFn)
    (hw : I.FitsWidth w) :
    ∃ n, Executes w knuthBSTProgram (.init I.encode) (knuthBST I.weightFn I.numKeys).cost n ∧
      n ≤ 58 * (I.numKeys + 1) ^ 2 :=
  computesInTime_knuthBST ⟨I, hqi, hmono⟩ w hw hw.inputFits

/-- Uniform `O(n²)` Word-RAM computability of Knuth's optimal-BST algorithm over instances
satisfying `OptimalBSTInstance.IsKnuthValid`. -/
theorem uniformComputableInTime_knuthBST :
    UniformComputableInTime .standard
      (fun I : {I : OptimalBSTInstance // I.IsKnuthValid} =>
        (knuthBST I.val.weightFn I.val.numKeys).cost)
      (fun _ I => I.val.encode)
      (fun I _ => 58 * (I.val.numKeys + 1) ^ 2)
      (fun I w => I.val.FitsWidth w) :=
  ⟨22, knuthBSTProgram, computesInTime_knuthBST, OptimalBSTInstance.inputAdmissible_knuthValid⟩

end Cslib.Algorithms.WordRAM.OptimalBST
