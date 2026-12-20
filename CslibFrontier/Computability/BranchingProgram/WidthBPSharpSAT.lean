/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.BranchingProgram.WidthBP
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCircuitCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.SqrtLog.Shifted
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Morgan compilation, exact `#SAT`, and `E^NP` transfer for width-`w` branching programs

Building on the canonical encoded `WidthBPInstance` model in
`CslibFrontier.Computability.BranchingProgram.WidthBP`, this module proves two original results:

1. **Closed-form De Morgan circuit compiler and native `MultiTapeTM` polynomial-space exact
   `#SAT`** (`compileWidthBP`, `size_compileWidthBP_le_six_mul`, `size_compileWidthBP_le`,
   `eval_compileWidthBP`, `satCount_compileWidthBP`, `exists_widthBP_sharpSatCounter`): compiles
   any `P : WidthBPInstance` in polynomial time to an equivalent De Morgan circuit of size
   `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)` (at most `6 * w * ⌈log₂ w⌉ * (L + 1)` gates for `w ≥ 2`),
   feeding directly into `ContractionCounting.exists_booleanCircuitSatCounter` [OpenAI2026ETH].
2. **`E^NP` all-width transfer corollary** (`exists_mem_ENP_frequently_widthBP_length_gt`): an
   original transfer corollary of the already-registered
   `Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` ([Williams2010],
   [Williams2014], relying internally on the contraction counter of the non-peer-reviewed
   manuscript [OpenAI2026ETH]). Throughout the super-linear regime `w * log₂ w ≤ c * N`
   (`c < 1 / 2`), the elementary finite-monoid Nečiporuk bound
   `mul_le_length_monoidProgram_elementDistinctness` in
   `CslibFrontier.Computability.BranchingProgram.MonoidNechiporuk` (on explicit
   `elementDistinctness ∈ P`) strictly dominates this lower bound, and deterministic
   `CslibFrontier.Computability.BranchingProgram.Nechiporuk` (`size = w * L = Ω(N² / log² N)`)
   dominates the `w * (L + 1)` node count across all widths; only in the narrow sub-linear
   high-width window `w = Θ(N / log₂ N)` does the `+ m` term of `MonoidNechiporuk` become vacuous
   at `L = 0` while this transfer still forces `L + 1 > Ω(√(log N))`.

## Main definitions

* `Cslib.BranchingPrograms.compileWidthBP`: polynomial-time De Morgan circuit compiler of size
  `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`.

## Main results

* `Cslib.BranchingPrograms.size_compileWidthBP_le_six_mul`,
  `Cslib.BranchingPrograms.size_compileWidthBP_le`, `Cslib.BranchingPrograms.eval_compileWidthBP`,
  `Cslib.BranchingPrograms.satCount_compileWidthBP`: size upper bounds, semantic correctness, and
  `#SAT` preservation of `compileWidthBP`.
* `Cslib.BranchingPrograms.exists_widthBP_sharpSatCounter`: native `MultiTapeTM` polynomial-space
  exact `#SAT` for width-`w` branching programs.
* `Cslib.BranchingPrograms.exists_mem_ENP_frequently_widthBP_length_gt`: `E^NP`-transfer
  corollary of `compileWidthBP` and `exists_mem_ENP_frequently_lt_circuitComplexity`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (non-peer-reviewed manuscript)
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
* [R. Williams, *Non-uniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Filter

/-! #### Closed-form De Morgan circuit compiler for `WidthBPInstance` -/

private def bpStepGateCount (w b : ℕ) : ℕ :=
  3 * w * b + 4 * b + 1

private def bpStateWire (n w b startMod t r : ℕ) : ℕ :=
  match t with
  | 0 => if startMod.testBit r then n + 1 else n
  | t' + 1 => n + (2 + t' * bpStepGateCount w b + b + 3 * w * b + 3 * r + 3)

private def bpNegGates (n w b startMod t : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range b).map fun r => (.not, [bpStateWire n w b startMod t r])

private def bpMintermOne (n w b startMod t base s : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range b).map fun r =>
    let mBase := base + b + s * b
    let prev := if r == 0 then n + 1 else n + mBase + r - 1
    let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
    (.and, [prev, lit])

private def bpMintermGates (n w b startMod t base : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range w).flatMap (bpMintermOne n w b startMod t base)

private def bpEqWire (n b base s : ℕ) : ℕ :=
  if b == 0 then n + 1 else n + base + b + s * b + b - 1

private def bpTabRow (n w b base : ℕ) (tbl : List ℕ) (tabBase r : ℕ) :
    List (Boolean.Op × List ℕ) :=
  (List.range w).map fun s =>
    let rBase := tabBase + r * w
    let prev := if s == 0 then n else n + rBase + s - 1
    let rhs := if (tbl.getD s 0 % w).testBit r then bpEqWire n b base s else n
    (.or, [prev, rhs])

private def bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    List (Boolean.Op × List ℕ) :=
  (List.range b).flatMap (bpTabRow n w b base tbl tabBase)

private def bpMuxBit (n w b base : ℕ) (st : WidthBPStep) (r : ℕ) :
    List (Boolean.Op × List ℕ) :=
  let varWire := if st.var < n then st.var else n
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  let mBase := muxBase + 1 + 3 * r
  [(.and, [varWire, n + trueBase + r * w + w - 1]),
   (.and, [n + muxBase, n + falseBase + r * w + w - 1]),
   (.or, [n + mBase, n + mBase + 1])]

private def bpMuxGates (n w b base : ℕ) (st : WidthBPStep) : List (Boolean.Op × List ℕ) :=
  (.not, [if st.var < n then st.var else n]) ::
    (List.range b).flatMap (bpMuxBit n w b base st)

private def bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    List (Boolean.Op × List ℕ) :=
  let base := 2 + t * bpStepGateCount w b
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  bpNegGates n w b startMod t ++
    bpMintermGates n w b startMod t base ++
    bpTabGates n w b base st.mapFalse falseBase ++
    bpTabGates n w b base st.mapTrue trueBase ++
    bpMuxGates n w b base st

private def bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) : List (Boolean.Op × List ℕ) :=
  let fBase := 2 + L * bpStepGateCount w b
  let accBase := fBase + b + w * b
  bpNegGates n w b startMod L ++
    bpMintermGates n w b startMod L fBase ++
    (List.range w).map fun s =>
      let prev := if s == 0 then n else n + accBase + s - 1
      let rhs := if acc.any (· == s) then bpEqWire n b fBase s else n
      (.or, [prev, rhs])

private def compileWidthBPCode (P : WidthBPInstance) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let n := P.numInputs
  let w := P.width
  if w = 0 then
    ([(.const false, [])], [n])
  else
    let b := Nat.clog 2 w
    let startMod := P.startState % w
    let L := P.steps.length
    let fBase := 2 + L * bpStepGateCount w b
    let gates :=
      [(.const false, []), (.const true, [])] ++
        P.steps.zipIdx.flatMap (fun p => bpStepGates n w b startMod p.1 p.2) ++
        bpFinalGates n w b startMod L P.acceptStates
    let outWire := n + fBase + b + w * b + w - 1
    (gates, [outWire])

private theorem length_flatMap_range {α : Type*} {N c : ℕ} {f : ℕ → List α}
    (hlen : ∀ i < N, (f i).length = c) :
    ((List.range N).flatMap f).length = N * c := by
  simpa only [List.length_range] using
    List.length_flatMap_of_forall_length_eq (k := c) fun i hi => hlen i (List.mem_range.1 hi)

private theorem length_bpNegGates (n w b startMod t : ℕ) :
    (bpNegGates n w b startMod t).length = b := by
  simp only [bpNegGates, List.length_map, List.length_range]

private theorem length_bpMintermGates (n w b startMod t base : ℕ) :
    (bpMintermGates n w b startMod t base).length = w * b :=
  length_flatMap_range fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range]

private theorem length_bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    (bpTabGates n w b base tbl tabBase).length = b * w :=
  length_flatMap_range fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range]

private theorem length_bpMuxGates (n w b base : ℕ) (st : WidthBPStep) :
    (bpMuxGates n w b base st).length = 1 + 3 * b := by
  rw [bpMuxGates, List.length_cons, length_flatMap_range (c := 3) fun _ _ => rfl]
  omega

private theorem length_bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    (bpStepGates n w b startMod st t).length = bpStepGateCount w b := by
  simp only [bpStepGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    length_bpTabGates, length_bpMuxGates, bpStepGateCount]
  ring

private theorem length_bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) :
    (bpFinalGates n w b startMod L acc).length = b + w * b + w := by
  simp only [bpFinalGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    List.length_map, List.length_range]

private theorem length_zipIdx_bpStepGates (n w b startMod : ℕ) (steps : List WidthBPStep) :
    (steps.zipIdx.flatMap fun p => bpStepGates n w b startMod p.1 p.2).length =
      steps.length * bpStepGateCount w b := by
  simpa only [List.length_zipIdx] using
    List.length_flatMap_of_forall_length_eq (l := steps.zipIdx) (k := bpStepGateCount w b)
      fun p _ => length_bpStepGates n w b startMod p.1 p.2

private theorem length_compileWidthBPCode_of_pos {P : WidthBPInstance} (hw : P.width ≠ 0) :
    (compileWidthBPCode P).1.length =
      2 + P.steps.length * bpStepGateCount P.width (Nat.clog 2 P.width) +
        (Nat.clog 2 P.width + P.width * Nat.clog 2 P.width + P.width) := by
  simp only [compileWidthBPCode, hw, ↓reduceIte, List.length_append, List.length_cons,
    List.length_nil, length_bpFinalGates, length_zipIdx_bpStepGates]

private theorem bpStateWire_lt {n w b startMod t r : ℕ} (hr : r < b) :
    bpStateWire n w b startMod t r < n + (2 + t * bpStepGateCount w b) := by
  cases t with
  | zero =>
    simp only [bpStateWire, Nat.zero_mul, Nat.add_zero]
    split_ifs <;> omega
  | succ t' =>
    simp only [bpStateWire, Nat.succ_mul, bpStepGateCount]
    omega

private theorem bpEqWire_lt {n w b base s : ℕ} (hbase : 2 ≤ base) (hs : s < w) :
    bpEqWire n b base s < n + (base + b + w * b) := by
  simp only [bpEqWire]
  split_ifs with hb
  · omega
  · have hb0 : b ≠ 0 := by simpa only [beq_iff_eq] using hb
    have hmul : s * b + b ≤ w * b := Nat.succ_mul s b ▸ Nat.mul_le_mul_right b hs
    omega

private theorem isCodeFrom_binScan (isOr : Bool) {n m base initWire : ℕ} {rhsWire : ℕ → ℕ}
    (hinit : initWire < n + base) (hrhs : ∀ j < m, rhsWire j < n + base) :
    Program.IsCodeFrom Boolean.signature n base
      ((List.range m).map fun j =>
        (if isOr then Boolean.Op.or else Boolean.Op.and,
          [if j == 0 then initWire else n + base + j - 1, rhsWire j])) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  rw [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨by cases isOr <;> rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · split_ifs <;> omega
  · have := hrhs j hj
    omega

private theorem isCodeFrom_bpNegMinterm {n w b startMod t : ℕ} :
    let base := 2 + t * bpStepGateCount w b
    Program.IsCodeFrom Boolean.signature n base
      (bpNegGates n w b startMod t ++ bpMintermGates n w b startMod t base) := by
  intro base
  rw [Program.isCodeFrom_append, length_bpNegGates]
  refine ⟨Program.isCodeFrom_of_forall fun g hg => ?_,
    Program.isCodeFrom_flatMap_range (K := b)
      (fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range]) fun s _ =>
      isCodeFrom_binScan false (by omega) fun r hr => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    refine ⟨rfl, fun i hi => ?_⟩
    rw [List.mem_singleton.1 hi]
    exact bpStateWire_lt (List.mem_range.1 hr)
  · split_ifs
    · have := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
      omega
    · omega

private theorem isCodeFrom_bpTabGates {n w b base : ℕ} (hbase : 2 ≤ base)
    (tbl : List ℕ) {tabBase : ℕ} (htab : base + b + w * b ≤ tabBase) :
    Program.IsCodeFrom Boolean.signature n tabBase (bpTabGates n w b base tbl tabBase) :=
  Program.isCodeFrom_flatMap_range (K := w)
    (fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range]) fun r _ =>
    isCodeFrom_binScan true (by omega) fun s hs => by
      split_ifs
      · have := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs
        omega
      · omega

private theorem isCodeFrom_bpMuxGates {n w b base : ℕ} (hw : 1 ≤ w) (hbase : 2 ≤ base)
    (st : WidthBPStep) :
    Program.IsCodeFrom Boolean.signature n (base + b + w * b + b * w + b * w)
      (bpMuxGates n w b base st) := by
  rw [bpMuxGates, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun i hi => by
    rw [List.mem_singleton.1 hi]
    split_ifs <;> omega⟩,
    Program.isCodeFrom_flatMap_range (K := 3) (fun _ _ => rfl) fun r hr => ?_⟩
  have hrw : r * w + w ≤ b * w := Nat.succ_mul r w ▸ Nat.mul_le_mul_right w hr
  simp only [bpMuxBit]
  rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, trivial⟩ <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
     rcases hi with rfl | rfl) <;>
    first | (split_ifs <;> omega) | omega

private theorem isCodeFrom_bpStepGates {n w b startMod : ℕ} (hw : 1 ≤ w) (st : WidthBPStep)
    (t : ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + t * bpStepGateCount w b)
      (bpStepGates n w b startMod st t) := by
  have hbase2 : 2 ≤ 2 + t * bpStepGateCount w b := Nat.le_add_right 2 _
  unfold bpStepGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append]
  simp only [List.length_append, length_bpNegGates, length_bpMintermGates, length_bpTabGates,
    ← Nat.add_assoc]
  exact ⟨⟨⟨isCodeFrom_bpNegMinterm, isCodeFrom_bpTabGates hbase2 st.mapFalse le_rfl⟩,
    isCodeFrom_bpTabGates hbase2 st.mapTrue (Nat.le_add_right _ _)⟩,
    isCodeFrom_bpMuxGates hw hbase2 st⟩

private theorem isCodeFrom_bpFinalGates {n w b startMod L : ℕ} (acc : List ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + L * bpStepGateCount w b)
      (bpFinalGates n w b startMod L acc) := by
  have hfBase2 : 2 ≤ 2 + L * bpStepGateCount w b := Nat.le_add_right 2 _
  unfold bpFinalGates
  rw [Program.isCodeFrom_append]
  simp only [List.length_append, length_bpNegGates, length_bpMintermGates]
  rw [← Nat.add_assoc (2 + L * bpStepGateCount w b)]
  refine ⟨isCodeFrom_bpNegMinterm, isCodeFrom_binScan true (by omega) fun s hs => ?_⟩
  split_ifs
  · have := bpEqWire_lt (n := n) (w := w) (b := b) hfBase2 hs
    omega
  · omega

private theorem isSome_ofCode_compileWidthBPCode (P : WidthBPInstance) :
    (Circuit.ofCode (σ := Boolean.signature) P.numInputs 1 (compileWidthBPCode P)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  unfold compileWidthBPCode
  by_cases hw : P.width = 0
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    rw [Program.isCodeFrom_cons]
    exact ⟨⟨⟨rfl, fun _ h => nomatch h⟩, trivial⟩, trivial, by omega⟩
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    have hzip (l : List WidthBPStep) (t₀ : ℕ) :
        Program.IsCodeFrom Boolean.signature P.numInputs
          (2 + t₀ * bpStepGateCount P.width (Nat.clog 2 P.width))
          ((l.zipIdx t₀).flatMap fun p =>
            bpStepGates P.numInputs P.width (Nat.clog 2 P.width)
              (P.startState % P.width) p.1 p.2) := by
      induction l generalizing t₀ with
      | nil => trivial
      | cons st l ih =>
        rw [List.zipIdx_cons, List.flatMap_cons, Program.isCodeFrom_append, length_bpStepGates]
        exact ⟨isCodeFrom_bpStepGates hw1 st t₀,
          (show 2 + t₀ * bpStepGateCount P.width (Nat.clog 2 P.width) +
              bpStepGateCount P.width (Nat.clog 2 P.width) =
            2 + (t₀ + 1) * bpStepGateCount P.width (Nat.clog 2 P.width) by ring) ▸ ih (t₀ + 1)⟩
    refine ⟨?_, trivial, by
      simp only [List.length_append, List.length_cons, List.length_nil, length_bpFinalGates,
        length_zipIdx_bpStepGates]
      omega⟩
    rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      length_zipIdx_bpStepGates]
    rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons]
    exact ⟨⟨⟨⟨rfl, fun _ h => nomatch h⟩, ⟨rfl, fun _ h => nomatch h⟩, trivial⟩,
      by simpa only [Nat.zero_mul, Nat.add_zero] using hzip P.steps 0⟩,
      isCodeFrom_bpFinalGates P.acceptStates⟩

/-- Compile a `WidthBPInstance` into an equivalent canonical De Morgan circuit of size
`O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`. -/
def compileWidthBP (P : WidthBPInstance) : Circuit Boolean.signature P.numInputs 1 :=
  (Circuit.ofCode P.numInputs 1 (compileWidthBPCode P)).get
    (isSome_ofCode_compileWidthBPCode P)

private theorem code_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).code = compileWidthBPCode P :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileWidthBPCode P)).symm

/-- Gate-count upper bound for `compileWidthBP`: for `2 ≤ P.width`,
`(compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1)`. -/
theorem size_compileWidthBP_le_six_mul {P : WidthBPInstance} (hw : 2 ≤ P.width) :
    (compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) := by
  rw [← Circuit.length_code_fst, code_compileWidthBP,
    length_compileWidthBPCode_of_pos (by omega), bpStepGateCount]
  set w := P.width
  set b := Nat.clog 2 w
  have hb1 : 1 ≤ b := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
  have hwb1 : 2 * b ≤ w * b := Nat.mul_le_mul_right b hw
  have hwb2 : w ≤ w * b := Nat.le_mul_of_pos_right w hb1
  have hstep := Nat.mul_le_mul_left P.steps.length
    (by omega : 3 * (w * b) + 4 * b + 1 ≤ 6 * (w * b))
  simp only [Nat.mul_assoc]
  calc _ ≤ P.steps.length * (6 * (w * b)) + 6 * (w * b) := by omega
    _ = 6 * (w * (b * (P.steps.length + 1))) := by ring

/-- Uniform gate-count upper bound for `compileWidthBP` valid for all `P : WidthBPInstance`
(including `P.width ≤ 1`). -/
theorem size_compileWidthBP_le (P : WidthBPInstance) :
    (compileWidthBP P).size ≤
      6 * (P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1) := by
  by_cases hw2 : 2 ≤ P.width
  · have hclog : Nat.clog 2 P.width ≤ Nat.clog 2 (P.width + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmul : 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) ≤
        6 * P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hclog)
    exact (size_compileWidthBP_le_six_mul hw2).trans (hmul.trans (by
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega))
  · rw [← Circuit.length_code_fst, code_compileWidthBP]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : P.width ≤ 1) with h0 | h1
    · simp [compileWidthBPCode, h0]
    · rw [length_compileWidthBPCode_of_pos (by omega), h1, Nat.clog_one_right, bpStepGateCount]
      have hB : 2 ≤ Nat.clog 2 (1 + 2) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
      have := Nat.mul_le_mul_right (P.steps.length + 1) hB
      simp only [Nat.one_mul]
      omega

/-! #### Semantic correctness of `compileWidthBP` -/

private theorem getD_of_prefix {α : Type*} {u v : List α} (h : u <+: v) {i : ℕ}
    (hi : i < u.length) (d : α) : v.getD i d = u.getD i d := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

private theorem getD_of_init_prefix {n : ℕ} {x : BitString n} {val : List Bool}
    (hv₀ : List.ofFn x ++ [false, true] <+: val) :
    (∀ i : Fin n, val.getD i.val false = x i) ∧
      val.getD n false = false ∧ val.getD (n + 1) false = true := by
  have hlen : (List.ofFn x ++ [false, true]).length = n + 2 := by simp
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [getD_of_prefix hv₀ (by omega)]
    simp [List.getElem?_append_left, i.isLt]
  · rw [getD_of_prefix hv₀ (by omega)]
    simp
  · rw [getD_of_prefix hv₀ (by omega)]
    simp

private theorem getD_evalCode_flatMap_range_eq {N c idx wire : ℕ}
    {f : ℕ → List (Boolean.Op × List ℕ)} {val : List Bool} {res : Bool}
    (hidx : idx < N) (hlen : ∀ i < N, (f i).length = c)
    (hw : wire < val.length + (idx + 1) * c)
    (hstep : ∀ val₁, val <+: val₁ → val₁.length = val.length + idx * c →
      (evalCode Boolean.interpretation false val₁ (f idx)).getD wire false = res) :
    (evalCode Boolean.interpretation false val ((List.range N).flatMap f)).getD wire false =
      res := by
  rw [show List.range N =
      List.range idx ++ [idx] ++ (List.range (N - (idx + 1))).map ((idx + 1) + ·) by
        rw [← List.range_succ, ← List.range_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt hidx)],
    List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    evalCode_append, evalCode_append]
  have hlen₁ : (evalCode Boolean.interpretation false val ((List.range idx).flatMap f)).length =
      val.length + idx * c := by
    rw [length_evalCode, length_flatMap_range fun i hi => hlen i (hi.trans hidx)]
  rw [getD_evalCode_of_lt _ _ _ _ (by
    rw [length_evalCode, hlen₁, hlen idx hidx]
    rw [Nat.succ_mul] at hw
    omega)]
  exact hstep _ (prefix_evalCode ..) hlen₁

private theorem getD_evalCode_binScan (isOr : Bool) {m initWire scanLen : ℕ}
    {rhsWire : ℕ → ℕ} {val : List Bool} {rhsVal : ℕ → Bool}
    (hm : 1 ≤ m) (hscan : val.length = scanLen) (hinit_lt : initWire < val.length)
    (hrhs_lt : ∀ j < m, rhsWire j < val.length)
    (hrhs_eq : ∀ j < m, val.getD (rhsWire j) false = rhsVal j) :
    let op := if isOr then Boolean.Op.or else Boolean.Op.and
    let fn := if isOr then (· || ·) else (· && ·)
    (evalCode Boolean.interpretation false val
      ((List.range m).map fun j =>
        (op, [if j == 0 then initWire else scanLen + j - 1, rhsWire j]))).getD
        (scanLen + m - 1) false =
      (List.range m).foldl (fun acc j => fn acc (rhsVal j)) (val.getD initWire false) := by
  subst hscan
  intro op fn
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    set pref := evalCode Boolean.interpretation false val ((List.range m).map _)
    have hplen : pref.length = val.length + m := by
      simp only [pref, length_evalCode, List.length_map, List.length_range]
    rw [show val.length + (m + 1) - 1 = pref.length by omega,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    have hprev : pref.getD (if m == 0 then initWire else val.length + m - 1) false =
        (List.range m).foldl (fun acc j => fn acc (rhsVal j)) (val.getD initWire false) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa using getD_evalCode_of_lt _ _ _ _ hinit_lt
      · rw [ite_eq_right (by simpa only [beq_iff_eq] using hm0)]
        exact ih (Nat.pos_of_ne_zero hm0) (fun j hj => hrhs_lt j (by omega))
          (fun j hj => hrhs_eq j (by omega))
    have hstep : Boolean.interpretation op
        (fun a => ([if m == 0 then initWire else val.length + m - 1, rhsWire m][a.val]?.elim
          false (pref.getD · false))) =
        fn (pref.getD (if m == 0 then initWire else val.length + m - 1) false)
          (pref.getD (rhsWire m) false) := by cases isOr <;> rfl
    rw [hstep, hprev, getD_evalCode_of_lt _ _ _ _ (hrhs_lt m (Nat.lt_succ_self m)),
      hrhs_eq m (Nat.lt_succ_self m)]

private theorem getD_evalCode_bpMintermGates {n w b startMod t base : ℕ} {val : List Bool}
    {x : BitString n} (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hlen : val.length = n + (base + b))
    (hbase : 2 + t * bpStepGateCount w b ≤ base) (hwb : w ≤ 2 ^ b)
    {cur : ℕ} (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (hneg : ∀ r < b, val.getD (n + base + r) false = !(cur.testBit r))
    {s : ℕ} (hs : s < w) :
    (evalCode Boolean.interpretation false val (bpMintermGates n w b startMod t base)).getD
        (bpEqWire n b base s) false = decide (cur = s) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hw1 : w ≤ 1 := by simpa only [pow_zero] using hwb
    simp only [bpEqWire, beq_self_eq_true, ↓reduceIte, show cur = s by omega, decide_true]
    rw [getD_evalCode_of_lt _ _ _ _ (by omega), (getD_of_init_prefix hv₀).2.2]
  · rw [bpEqWire, ite_eq_right (by simpa only [beq_iff_eq] using hb0), bpMintermGates]
    refine getD_evalCode_flatMap_range_eq (c := b) hs
      (fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range])
      (by
        rw [hlen, Nat.succ_mul]
        omega) fun val₁ hpref hlen₁ => ?_
    have hsw {r} (hr : r < b) :=
      bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
    have hscan := getD_evalCode_binScan false (val := val₁) (m := b) (initWire := n + 1)
      (scanLen := n + (base + b + s * b))
      (rhsWire := fun r => if s.testBit r then bpStateWire n w b startMod t r else n + base + r)
      (rhsVal := fun r => cur.testBit r == s.testBit r) (Nat.pos_of_ne_zero hb0) (by omega)
      (by omega) (fun r hr => by split_ifs <;> [exact (hsw hr).trans_le (by omega); omega])
      fun r hr => by
        split_ifs with hsb
        · rw [getD_of_prefix hpref ((hsw hr).trans_le (by omega)), hcur r hr]
          simp [hsb]
        · rw [getD_of_prefix hpref (by omega), hneg r hr]
          simp [hsb]
    simp only [Bool.false_eq_true, ↓reduceIte] at hscan
    rw [show n + base + b + s * b + b - 1 = n + (base + b + s * b) + b - 1 by omega, bpMintermOne,
      hscan, (getD_of_init_prefix (hv₀.trans hpref)).2.2, foldl_and_eq_and_all, Bool.true_and,
      Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun hall => Nat.eq_of_testBit_eq fun r => ?_, fun h r _ => h ▸ beq_self_eq_true _⟩
    by_cases hr : r < b
    · exact beq_iff_eq.1 (hall r (List.mem_range.2 hr))
    · have hpow : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (by omega)
      rw [Nat.testBit_eq_false_of_lt (hcur_lt.trans_le (hwb.trans hpow)),
        Nat.testBit_eq_false_of_lt (hs.trans_le (hwb.trans hpow))]

private theorem getD_evalCode_bpNegMinterm {n w b startMod t : ℕ} {val : List Bool}
    {x : BitString n} (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hlen : val.length = n + (2 + t * bpStepGateCount w b))
    (hwb : w ≤ 2 ^ b) {cur : ℕ} (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r) :
    let base := 2 + t * bpStepGateCount w b
    let u := evalCode Boolean.interpretation false
      (evalCode Boolean.interpretation false val (bpNegGates n w b startMod t))
      (bpMintermGates n w b startMod t base)
    u.length = n + (base + b + w * b) ∧
      val <+: u ∧
      ∀ s < w, u.getD (bpEqWire n b base s) false = decide (cur = s) := by
  intro base
  set v1 := val ++ (List.range b).map fun r => !(cur.testBit r)
  have hv1 : evalCode Boolean.interpretation false val (bpNegGates n w b startMod t) = v1 := by
    rw [evalCode_layer _ _ _ _ fun g hg i hi => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
        rw [List.mem_singleton.1 hi, hlen]
        exact bpStateWire_lt (List.mem_range.1 hr),
      bpNegGates, List.map_map]
    exact congrArg (val ++ ·) (List.map_congr_left fun r hr =>
      congrArg (!·) (hcur r (List.mem_range.1 hr)))
  have hpre1 : val <+: v1 := List.prefix_append ..
  have hv1_len : v1.length = n + (base + b) := by
    simp only [v1, List.length_append, hlen, List.length_map, List.length_range]
    omega
  rw [hv1]
  refine ⟨by
      rw [length_evalCode, hv1_len, length_bpMintermGates]
      omega,
    hpre1.trans (prefix_evalCode ..), fun s hs =>
    getD_evalCode_bpMintermGates (hv₀.trans hpre1) hv1_len le_rfl hwb hcur_lt
      (fun j hj => (getD_of_prefix hpre1 (hlen ▸ bpStateWire_lt hj) false).trans
        (hcur j hj))
      (fun j hj => by
        rw [← hlen, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        simp [hj]) hs⟩

private theorem getD_evalCode_orScan {n w : ℕ} {val : List Bool} {x : BitString n}
    {wireOf : ℕ → ℕ} {pred : ℕ → Bool} {scanBase : ℕ}
    (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hw : 1 ≤ w) (hscan : 1 ≤ scanBase) (hlen : val.length = n + scanBase)
    (hwires_lt : ∀ s < w, wireOf s < val.length) {cur : ℕ} (hcur_lt : cur < w)
    (hwires_eq : ∀ s < w, val.getD (wireOf s) false = decide (cur = s)) :
    (evalCode Boolean.interpretation false val
      ((List.range w).map fun s =>
        (Boolean.Op.or, [if s == 0 then n else n + scanBase + s - 1,
          if pred s then wireOf s else n]))).getD (n + scanBase + w - 1) false = pred cur := by
  have hcFalse := (getD_of_init_prefix hv₀).2.1
  have hscan' := getD_evalCode_binScan true (val := val) (m := w) (initWire := n)
    (scanLen := n + scanBase) (rhsWire := fun s => if pred s then wireOf s else n)
    (rhsVal := fun s => decide (cur = s) && pred s) hw hlen (by omega)
    (fun s hs => by split_ifs <;> [exact hwires_lt s hs; omega]) fun s hs => by
      split_ifs with hp
      · rw [hwires_eq s hs]
        simp [hp]
      · rw [hcFalse]
        simp [hp]
  simp only [↓reduceIte] at hscan'
  rw [hscan', hcFalse, List.foldl_or_eq, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
  exact ⟨fun ⟨s, _, hsp⟩ => of_decide_eq_true (Bool.and_eq_true_iff.1 hsp).1 ▸
      (Bool.and_eq_true_iff.1 hsp).2,
    fun hp => ⟨cur, List.mem_range.2 hcur_lt, by simp [hp]⟩⟩

private theorem getD_evalCode_bpTabGates {n w b base tabBase : ℕ} {val : List Bool}
    {x : BitString n} (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hw : 1 ≤ w) (hbase : 2 ≤ base) (htab : base + b + w * b ≤ tabBase)
    (hlen : val.length = n + tabBase) {cur : ℕ} (hcur_lt : cur < w)
    (heq : ∀ s < w, val.getD (bpEqWire n b base s) false = decide (cur = s)) (tbl : List ℕ) :
    let u := evalCode Boolean.interpretation false val (bpTabGates n w b base tbl tabBase)
    u.length = n + (tabBase + b * w) ∧ val <+: u ∧
      ∀ r < b, u.getD (n + tabBase + r * w + w - 1) false = (tbl.getD cur 0 % w).testBit r := by
  refine ⟨by
      rw [length_evalCode, hlen, length_bpTabGates]
      omega,
    prefix_evalCode .., fun r hr => ?_⟩
  rw [bpTabGates]
  refine getD_evalCode_flatMap_range_eq (c := w) hr
    (fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range])
    (by
      rw [hlen, Nat.succ_mul]
      omega) fun val₁ hpre hlen₁ => ?_
  rw [show n + tabBase + r * w + w - 1 = n + (tabBase + r * w) + w - 1 by omega]
  exact getD_evalCode_orScan (hv₀.trans hpre) (wireOf := bpEqWire n b base)
    (pred := fun s => (tbl.getD s 0 % w).testBit r) hw (by omega) (by omega)
    (fun s hs => (bpEqWire_lt hbase hs).trans_le (by omega))
    hcur_lt fun s hs =>
      (getD_of_prefix hpre ((bpEqWire_lt hbase hs).trans_le (by omega)) false).trans (heq s hs)

private theorem getD_evalCode_iteGates {val : List Bool} {mBase wSel wNotSel wT wF : ℕ}
    (hm : mBase = val.length) (hNot : wNotSel < val.length) (hF : wF < val.length)
    (hNotEq : val.getD wNotSel false = !(val.getD wSel false)) :
    (evalCode Boolean.interpretation false val
      [(Boolean.Op.and, [wSel, wT]), (Boolean.Op.and, [wNotSel, wF]),
        (Boolean.Op.or, [mBase, mBase + 1])]).getD (mBase + 2) false =
      if val.getD wSel false then val.getD wT false else val.getD wF false := by
  subst hm
  simp only [evalCode, evalCodeStep, List.foldl_cons, List.foldl_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_cons_zero, List.getD_cons_succ, Boolean.interpretation]
  simp only [List.getD_eq_getElem?_getD] at hNotEq ⊢
  rw [List.getElem?_eq_getElem hNot, Option.getD_some] at hNotEq
  cases h : val[wSel]?.getD false <;>
    simp [List.getElem?_append_left, hNot, hF, hNotEq, h]

private theorem getD_evalCode_bpMuxGates {n w b base : ℕ} {val : List Bool} {x : BitString n}
    (hv₀ : List.ofFn x ++ [false, true] <+: val) (hw : 1 ≤ w) (st : WidthBPStep)
    (hlen : val.length = n + (base + b + w * b + b * w + b * w))
    {sF sT : ℕ}
    (hF : ∀ r < b, val.getD (n + (base + b + w * b) + r * w + w - 1) false = sF.testBit r)
    (hT : ∀ r < b, val.getD (n + (base + b + w * b + b * w) + r * w + w - 1) false = sT.testBit r)
    {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpMuxGates n w b base st)).getD
        (n + (base + b + 3 * w * b + 3 * r + 3)) false =
      (if WidthBPInstance.evalVar x st.var then sT else sF).testBit r := by
  let muxBase := base + b + w * b + b * w + b * w
  let varWire := if st.var < n then st.var else n
  have h3 : 3 * w * b = w * b + b * w + b * w := by ring
  have hvar_lt : varWire < val.length := by
    dsimp only [varWire]
    split_ifs <;> omega
  have hvar_val : val.getD varWire false = WidthBPInstance.evalVar x st.var := by
    dsimp only [varWire, WidthBPInstance.evalVar]
    split_ifs with hlt
    · exact (getD_of_init_prefix hv₀).1 ⟨st.var, hlt⟩
    · exact (getD_of_init_prefix hv₀).2.1
  rw [bpMuxGates, ← List.singleton_append, evalCode_append,
    show evalCode Boolean.interpretation false val [(Boolean.Op.not, [varWire])] =
      val ++ [!(WidthBPInstance.evalVar x st.var)] from congrArg (fun b => val ++ [!b]) hvar_val]
  have hlen0 : (val ++ [!(WidthBPInstance.evalVar x st.var)]).length = val.length + 1 := by simp
  refine getD_evalCode_flatMap_range_eq (c := 3) hr (fun _ _ => rfl) (by omega)
    fun val₁ hpre1 hlen₁ => ?_
  have hpre : val <+: val₁ := (List.prefix_append ..).trans hpre1
  have hrw : r * w + w ≤ b * w := Nat.succ_mul r w ▸ Nat.mul_le_mul_right w hr
  have hnot₁ : val₁.getD (n + muxBase) false = !(val₁.getD varWire false) := by
    rw [getD_of_prefix hpre1 (by omega), show n + muxBase = val.length by omega,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
      getD_of_prefix hpre hvar_lt, hvar_val]
  rw [show n + (base + b + 3 * w * b + 3 * r + 3) = n + (muxBase + 1 + 3 * r) + 2 by omega,
    bpMuxBit, getD_evalCode_iteGates (by omega) (by omega) (by omega) hnot₁,
    getD_of_prefix hpre hvar_lt, hvar_val, getD_of_prefix hpre (by omega),
    getD_of_prefix hpre (by omega), hT r hr, hF r hr]
  cases WidthBPInstance.evalVar x st.var <;> rfl

private theorem getD_evalCode_bpStepGates {n w b startMod t cur : ℕ} {val : List Bool}
    {x : BitString n} (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hw : 1 ≤ w) (hwb : w ≤ 2 ^ b)
    (hlen : val.length = n + (2 + t * bpStepGateCount w b)) (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (st : WidthBPStep) {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpStepGates n w b startMod st t)).getD
        (bpStateWire n w b startMod (t + 1) r) false =
      (st.nextState w (WidthBPInstance.evalVar x st.var) cur).testBit r := by
  let base := 2 + t * bpStepGateCount w b
  unfold bpStepGates
  rw [evalCode_append, evalCode_append, evalCode_append, evalCode_append]
  obtain ⟨hv2_len, hpre2, hv2_eq⟩ := getD_evalCode_bpNegMinterm hv₀ hlen hwb hcur_lt hcur
  obtain ⟨hv3_len, hpre3, hv3_eq⟩ := getD_evalCode_bpTabGates (hv₀.trans hpre2) hw (by omega) le_rfl
    hv2_len hcur_lt hv2_eq st.mapFalse
  obtain ⟨hv4_len, hpre4, hv4_eq⟩ := getD_evalCode_bpTabGates (hv₀.trans (hpre2.trans hpre3)) hw
    (by omega) (Nat.le_add_right _ _) hv3_len hcur_lt
    (fun s hs => (getD_of_prefix hpre3 (hv2_len.symm ▸ bpEqWire_lt (by omega : 2 ≤ base) hs)
      false).trans (hv2_eq s hs)) st.mapTrue
  have hmux := getD_evalCode_bpMuxGates (hv₀.trans ((hpre2.trans hpre3).trans hpre4)) hw st hv4_len
    (fun j hj => by
      have hmul : j * w + w ≤ b * w := Nat.succ_mul j w ▸ Nat.mul_le_mul_right w hj
      exact (getD_of_prefix hpre4 (by omega) false).trans (hv3_eq j hj))
    hv4_eq hr
  exact hmux.trans (congrArg (fun u : ℕ => u.testBit r)
    (by cases WidthBPInstance.evalVar x st.var <;> rfl))

private theorem getD_evalCode_bpFinalGates {n w b startMod L cur : ℕ} {val : List Bool}
    {x : BitString n} (hv₀ : List.ofFn x ++ [false, true] <+: val)
    (hw : 1 ≤ w) (hwb : w ≤ 2 ^ b)
    (hlen : val.length = n + (2 + L * bpStepGateCount w b)) (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod L r) false = cur.testBit r)
    (acc : List ℕ) :
    (evalCode Boolean.interpretation false val (bpFinalGates n w b startMod L acc)).getD
        (n + (2 + L * bpStepGateCount w b) + b + w * b + w - 1) false =
      acc.any (· == cur) := by
  let fBase := 2 + L * bpStepGateCount w b
  unfold bpFinalGates
  rw [evalCode_append, evalCode_append]
  obtain ⟨hu2_len, hpre_u2, hu2_eq⟩ := getD_evalCode_bpNegMinterm hv₀ hlen hwb hcur_lt hcur
  rw [show n + fBase + b + w * b + w - 1 = n + (fBase + b + w * b) + w - 1 by omega]
  exact getD_evalCode_orScan (hv₀.trans hpre_u2) (wireOf := bpEqWire n b fBase)
    (pred := fun s => acc.any (· == s)) hw (by omega) hu2_len
    (fun s hs => hu2_len.symm ▸ bpEqWire_lt (by omega : 2 ≤ fBase) hs) hcur_lt hu2_eq

/-- Semantic correctness of `compileWidthBP`: the compiled De Morgan circuit evaluates to `P.eval`
on every input `x : BitString P.numInputs`. -/
theorem eval_compileWidthBP (P : WidthBPInstance) (x : BitString P.numInputs) :
    (compileWidthBP P).eval Boolean.interpretation x 0 = P.eval x := by
  rw [Circuit.eval_eq_getD _ _ false]
  have hout := congrArg (fun p => p.2.getD 0 0) (code_compileWidthBP P)
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero] at hout
  rw [code_compileWidthBP, hout]
  by_cases hw : P.width = 0
  · simp [compileWidthBPCode, WidthBPInstance.eval, hw, evalCode, evalCodeStep,
      Boolean.interpretation]
  · have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    let b := Nat.clog 2 P.width
    have hwb : P.width ≤ 2 ^ b := Nat.le_pow_clog one_lt_two P.width
    simp only [compileWidthBPCode, WidthBPInstance.eval, hw, ↓reduceIte, List.getD_cons_zero]
    rw [evalCode_append, evalCode_append,
      show evalCode Boolean.interpretation false (List.ofFn x)
        [(Boolean.Op.const false, []), (Boolean.Op.const true, [])] =
        List.ofFn x ++ [false, true] by
        simp [evalCode, evalCodeStep, Boolean.interpretation]]
    set v₀ := List.ofFn x ++ [false, true]
    have hsteps (steps : List WidthBPStep) :
        let vk := evalCode Boolean.interpretation false v₀
          (steps.zipIdx.flatMap fun p =>
            bpStepGates P.numInputs P.width b (P.startState % P.width) p.1 p.2)
        vk.length = P.numInputs + (2 + steps.length * bpStepGateCount P.width b) ∧
        ∀ r < b,
          vk.getD (bpStateWire P.numInputs P.width b (P.startState % P.width) steps.length r)
            false =
            (WidthBPInstance.evalSteps P.width steps x (P.startState % P.width)).testBit r := by
      induction steps using List.reverseRecOn with
      | nil =>
        simp only [List.zipIdx_nil, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.add_zero,
          WidthBPInstance.evalSteps, List.foldl_nil, bpStateWire]
        rw [evalCode_nil]
        refine ⟨by simp [v₀], fun r _ => ?_⟩
        split_ifs with hbit <;> simp [v₀, hbit]
      | append_singleton l st ih =>
        obtain ⟨hlen_l, hcur_l⟩ := ih
        simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
          List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton,
          WidthBPInstance.evalSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [evalCode_append]
        refine ⟨by
            rw [length_evalCode, hlen_l, length_bpStepGates]
            ring,
          fun r hr =>
          getD_evalCode_bpStepGates (prefix_evalCode ..) hw1 hwb hlen_l
            (WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)) hcur_l st hr⟩
    obtain ⟨hlen_L, hcur_L⟩ := hsteps P.steps
    exact getD_evalCode_bpFinalGates (prefix_evalCode ..) hw1 hwb hlen_L
      (WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)) hcur_L P.acceptStates

/-- Exact `#SAT` preservation of `compileWidthBP`. -/
theorem satCount_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).satCount Boolean.interpretation = P.satCount := by
  simp only [Circuit.satCount, WidthBPInstance.satCount, eval_compileWidthBP]

/-! #### Polynomial-time computability of `compileWidthBP` and `#WidthBP-SAT` -/

private theorem computableInPolyTime_bpStateWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpStateWire q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  let encQ := encProd (encProd encWidthBPInstance encUnary) encUnary
  have hbit : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ => (q.1.1.startState % q.1.1.width).testBit q.2)
      encQ encBool :=
    ComputableInPolyTime.binary_testBit (by polytime) (by polytime)
  have hite : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        if q.1.2 == 0 then
          if (q.1.1.startState % q.1.1.width).testBit q.2 then q.1.1.numInputs + 1
          else q.1.1.numInputs
        else q.1.1.numInputs + (2 + (q.1.2 - 1) * bpStepGateCount q.1.1.width
          (Nat.clog 2 q.1.1.width) + Nat.clog 2 q.1.1.width +
          3 * q.1.1.width * Nat.clog 2 q.1.1.width + 3 * q.2 + 3)) encQ encUnary := by
    polytime [bpStepGateCount]
  exact (ComputableInPolyTime.unary_to_binary.comp hite).of_enc_eq fun ⟨⟨_, t⟩, _⟩ => by
    cases t <;> rfl

private theorem computableInPolyTime_bpNegGates :
    ComputableInPolyTime
      (fun q : WidthBPInstance × ℕ =>
        bpNegGates q.1.numInputs q.1.width (Nat.clog 2 q.1.width)
          (q.1.startState % q.1.width) q.2)
      (encProd encWidthBPInstance encUnary) (encList Boolean.encGate) := by
  have hsw := computableInPolyTime_bpStateWire
  polytime [bpNegGates]

private theorem computableInPolyTime_bpMintermGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpMintermGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) (encList Boolean.encGate) := by
  have hsw := computableInPolyTime_bpStateWire
  polytime [bpMintermGates, bpMintermOne]

private theorem computableInPolyTime_bpEqWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpEqWire q.1.1.numInputs (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  refine ComputableInPolyTime.unary_to_binary.comp ?_
  polytime

private theorem computableInPolyTime_bpTabGates :
    ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × List ℕ) × ℕ =>
        bpTabGates q.1.1.1.numInputs q.1.1.1.width (Nat.clog 2 q.1.1.1.width)
          q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary)
      (encList Boolean.encGate) := by
  let encQ := encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary
  unfold bpTabGates
  refine ComputableInPolyTime.flatMapWithInput (by polytime) ?_
  unfold bpTabRow
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  have hbit : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        (x.1.1.1.2.getD x.2 0 % x.1.1.1.1.1.width).testBit x.1.2)
      (encProd (encProd encQ encUnary) encUnary) encBool :=
    ComputableInPolyTime.binary_testBit (by polytime) (by polytime)
  have heq := computableInPolyTime_bpEqWire
  polytime

private theorem computableInPolyTime_bpMuxGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        bpMuxGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encWidthBPStep) (encList Boolean.encGate) := by
  let encQ := encProd (encProd encWidthBPInstance encUnary) encWidthBPStep
  have hltQ : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep => decide (q.2.var < q.1.1.numInputs))
      encQ encBool :=
    ComputableInPolyTime.binary_lt' (by polytime) (by polytime)
  have hltR := hltQ.comp (ComputableInPolyTime.fst encQ encUnary)
  polytime [bpMuxGates, bpMuxBit]

private theorem computableInPolyTime_compileWidthBP :
    ComputableInPolyTime (fun P : WidthBPInstance => (⟨P.numInputs, compileWidthBP P⟩ :
      Σ n, Circuit Boolean.signature n 1)) encWidthBPInstance (Boolean.encCircuit 1) := by
  have hneg := computableInPolyTime_bpNegGates
  have hmin := computableInPolyTime_bpMintermGates
  have htab := computableInPolyTime_bpTabGates
  have hmux := computableInPolyTime_bpMuxGates
  have heq := computableInPolyTime_bpEqWire
  have hcode : ComputableInPolyTime (fun P : WidthBPInstance => (P.numInputs, compileWidthBPCode P))
      encWidthBPInstance (encProd encUnary Boolean.encCode) := by
    polytime [compileWidthBPCode, bpStepGates, bpFinalGates, bpStepGateCount]
  exact hcode.of_enc_eq fun P => by rw [Boolean.encCircuit_apply, code_compileWidthBP]

/-- **Native `MultiTapeTM` polynomial-space exact `#SAT` for width-`w` branching programs**:
compiling `P : WidthBPInstance` to an `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`-gate De Morgan circuit
and invoking `ContractionCounting.exists_booleanCircuitSatCounter` [OpenAI2026ETH] computes
`WidthBPInstance.satCount` in polynomial space and time
`O(2 ^ (A * S / √⌊log₂ (S + 2)⌋) * poly(|enc P|))`, where
`S = P.width * ⌈log₂ (P.width + 2)⌉ * (P.steps.length + 1) + 1`. -/
theorem exists_widthBP_sharpSatCounter :
    ∃ A e b : ℕ,
      ComputableInOWithOutput WidthBPInstance.satCount encWidthBPInstance encNat
        (fun P =>
          let S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
          2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) *
            ((encWidthBPInstance P).length + 1) ^ e)
        (fun P => ((encWidthBPInstance P).length + 1) ^ b) := by
  obtain ⟨count, A₀, e₀, b₀, hspec, hcountO⟩ :=
    ContractionCounting.exists_booleanCircuitSatCounter
  obtain ⟨d₁, _, hcomp_deg⟩ := computableInPolyTime_compileWidthBP.exists_degree
  obtain ⟨p, q, hcomp_len⟩ := computableInPolyTime_compileWidthBP.polyBounded_length.exists_le
  have htot := hcountO.comp hcomp_deg.inO
  rw [show (count ∘ fun P : WidthBPInstance => ⟨P.numInputs, compileWidthBP P⟩) =
      WidthBPInstance.satCount from funext fun P => (hspec _).trans (satCount_compileWidthBP P)]
    at htot
  set C : ℕ := 1 + (p + 1) ^ e₀ + (p + 1) ^ b₀
  have hpoly (P : WidthBPInstance) {E₀ E k : ℕ} (hE0 : 1 ≤ E) (hEE : E₀ ≤ E)
      (hC : 1 + (p + 1) ^ k ≤ C) :
      ((encWidthBPInstance P).length + 1) ^ d₁ +
        E₀ * ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ k ≤
        C * (E * ((encWidthBPInstance P).length + 1) ^ max d₁ (q * k) + 1) := by
    have hY1 : 1 ≤ (encWidthBPInstance P).length + 1 := Nat.le_add_left 1 _
    have h1 := (Nat.pow_le_pow_right hY1 (le_max_left d₁ (q * k))).trans
      (Nat.le_mul_of_pos_left _ hE0)
    have h2 := (Nat.mul_le_mul hEE ((Nat.add_one_pow_le_of_le_mul_pow hY1 (hcomp_len P) k).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (le_max_right d₁ (q * k)))))).trans_eq
      (mul_left_comm E ((p + 1) ^ k) _)
    exact (Nat.add_le_add h1 h2).trans <|
      (Nat.add_mul 1 _ _ ▸ Nat.one_mul _ ▸ le_rfl : _ ≤ (1 + (p + 1) ^ k) * _).trans
        (Nat.mul_le_mul hC (Nat.le_succ _))
  refine ⟨2 * A₀ * (8 * 6 + 14), max d₁ (q * e₀), max d₁ (q * b₀),
    htot.mono C (fun P => ?_) (fun P => ?_)⟩
  · set S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
    have hS1 : 1 ≤ S := Nat.le_add_left 1 _
    have hexp :
        A₀ * ((compileWidthBP P).size + 1) / Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2)) ≤
          2 * A₀ * (8 * 6 + 14) * S / Nat.sqrt (Nat.log 2 (S + 2)) :=
      (Nat.mul_succ_div_sqrt_log_two_le (A := A₀) (C := 6) (x := S)
        ((size_compileWidthBP_le P).trans (Nat.le_add_right _ 6))).trans
        (Nat.div_le_div_right <| (Nat.mul_le_mul_left _ (by omega : S + 1 ≤ 2 * S)).trans_eq
          (by ring))
    exact hpoly P Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos hexp) (by omega)
  · simpa only [one_mul] using hpoly P (E₀ := 1) (E := 1) le_rfl le_rfl (by omega)

/-! #### `E^NP` all-width transfer corollary -/

private theorem eval_eq_const_of_width_le_one {P : WidthBPInstance} (hw : P.width ≤ 1) :
    ∃ b : Bool, ∀ x : BitString P.numInputs, P.eval x = b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
  · exact ⟨false, fun x => by simp only [WidthBPInstance.eval, h0, ↓reduceIte]⟩
  · refine ⟨P.acceptStates.any (· == 0), fun x => ?_⟩
    simp only [WidthBPInstance.eval, WidthBPInstance.evalSteps, h1, Nat.one_ne_zero, ↓reduceIte]
    rw [Nat.lt_one_iff.1 (WidthBPStep.foldl_nextState_lt (w := 1)
      (fun st => WidthBPInstance.evalVar x st.var) P.steps (Nat.mod_lt _ Nat.zero_lt_one))]

/-- Original `E^NP`-transfer corollary of the registered
`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` via `compileWidthBP`: there exist
`ε > 0` and `L ∈ ENP encBits` such that at infinitely many input lengths `N`, every
`P : WidthBPInstance` on `N` inputs computing `L.slice N` satisfies
`ε * N * √(log N) < P.width * ⌈log₂ P.width⌉ * (P.steps.length + 1)` (with no `2 ≤ P.width`
guard, since `P.width ≤ 1` programs are constant and fail on all sufficiently large `N`).

Scope and domination note: follows internally via `exists_mem_ENP_frequently_lt_circuitComplexity`
from `ContractionCounting.exists_circuitSatCounter_sizeBudget` /
`ContractionCounting.exists_modelCounter` ([Williams2010], [Williams2014], non-peer-reviewed
manuscript [OpenAI2026ETH]). Throughout the super-linear regime `w * log₂ w ≤ c * N` (`c < 1 / 2`),
the elementary finite-monoid bound `mul_le_length_monoidProgram_elementDistinctness` in
`MonoidNechiporuk` (on explicit `elementDistinctness ∈ P`) strictly dominates this bound, and
deterministic `BranchingProgram.Nechiporuk` dominates the `w * (L + 1)` node count across all
widths; only in the narrow high-width sub-linear window `w = Θ(N / log₂ N)` is `MonoidNechiporuk`
vacuous at `L = 0` while this bound still forces `L + 1 > Ω(√(log N))`. -/
theorem exists_mem_ENP_frequently_widthBP_length_gt :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ N : ℕ in atTop,
        ∀ (P : WidthBPInstance) (hn : P.numInputs = N),
          (∀ x : BitString N, P.eval (hn.symm ▸ x) = L.slice N x) →
          ε * (N : ℝ) * Real.sqrt (Real.log N) <
            (P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1) := by
  obtain ⟨L, hL_mem, c, hc, hfreq⟩ := exists_mem_ENP_frequently_lt_circuitComplexity
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by cases op <;> simp
  let N₀ : ℕ := max (Nat.ceil (Real.exp 1) + 1) (Nat.ceil (1 / c) + 1)
  refine ⟨c / 6, by positivity, L, hL_mem,
    (hfreq.and_eventually (eventually_ge_atTop N₀)).mono fun N ⟨hN, hN₀⟩ P hn hcomp => ?_⟩
  subst hn
  have hcx (cir : Circuit Boolean.signature P.numInputs 1)
      (hcir : ∀ x, cir.eval Boolean.interpretation x 0 = L.slice P.numInputs x) :
      complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) ≤ cir.size := by
    obtain ⟨d, hd_eval, hd_size⟩ := cir.exists_simulation_le hsim
    exact (complexity_le_of_computes d fun x =>
      (congrFun hd_eval x).trans (Circuit.computes_single_iff.2 hcir x)).trans
      (hd_size.trans_eq (Nat.one_mul _))
  by_cases hw : 2 ≤ P.width
  · have hle_nat := (hcx (compileWidthBP P) fun x =>
      (eval_compileWidthBP P x).trans (hcomp x)).trans (size_compileWidthBP_le_six_mul hw)
    have hmul_eq : (6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) : ℝ) =
        6 * ((P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1)) := by ring
    cast_linarith [hle_nat, hmul_eq]
  · obtain ⟨b, hb⟩ := eval_eq_const_of_width_le_one (by omega : P.width ≤ 1)
    have hle1 : complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) ≤ 1 :=
      hcx ⟨Program.empty.gate ⟨Boolean.Op.const b, Fin.elim0⟩, fun _ => Wire.gate 0⟩ fun y =>
        (Program.eval_gate_last _ _ Boolean.interpretation y).trans ((hb y).symm.trans (hcomp y))
    have hge (y : ℝ) (hy : Nat.ceil y + 1 ≤ P.numInputs) : y ≤ (P.numInputs : ℝ) :=
      (Nat.le_ceil y).trans (by exact_mod_cast Nat.le_of_succ_le hy)
    have hlog1 : (1 : ℝ) ≤ Real.sqrt (Real.log (P.numInputs : ℝ)) :=
      Real.le_sqrt_of_sq_le <| by
        simpa only [one_pow, Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) (hge _ ((le_max_left _ _).trans hN₀))
    have hcN : (1 : ℝ) ≤ c * (P.numInputs : ℝ) := by
      simpa only [mul_div_cancel₀ _ hc.ne'] using
        mul_le_mul_of_nonneg_left (hge _ ((le_max_right _ _).trans hN₀)) hc.le
    have hbig : (1 : ℝ) ≤ c * (P.numInputs : ℝ) * Real.sqrt (Real.log (P.numInputs : ℝ)) :=
      (le_mul_of_one_le_right (by positivity) hlog1).trans' hcN
    exfalso
    cast_linarith [hle1, hN, hbig]

end Cslib.BranchingPrograms
