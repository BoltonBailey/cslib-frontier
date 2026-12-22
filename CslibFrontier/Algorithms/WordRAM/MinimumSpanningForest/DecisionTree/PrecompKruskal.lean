/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Tactic.UpdateSimp

/-!
# Bitmask Decoding, Enumeration Primitives, and In-Memory Kruskal for DT Precomputation

Implements and verifies the Word-RAM subroutines supporting optimal MSF decision-tree
precomputation ([PettieRamachandran2002], Section 4.1 and Section 5.1).

## Main definitions

* `DTPairsArgs`, `DTPowArgs`, `DTDecodeMaskArgs`, `DTKruskalProgArgs`: `word_enc_structure`
  argument bundles for the precomputation primitives.
* `dtFillAllPairsProg`: enumerates all `v.choose 2` unordered pairs `0 ≤ a < b < v` into
  `(arrA, arrB)`.
* `dtFillPowProg`: fills `powArr[0..len]` with `base ^ 0 .. base ^ len`.
* `dtDecodeMaskProg`: decodes a `maxE`-bit graph mask into edge endpoints `(edgeU, edgeV)` and
  pair indices `edgePair`.
* `dtKruskalMaskProg`: executes in-memory Kruskal over `orderArr[0..e-1]` and returns the
  `maskOfFinset (Cslib.Multigraph.msf ends p Finset.univ)` bitmask.

## Main results

* `dtFillAllPairsProg_spec`, `realizes_dtFillAllPairsProg`: pair enumeration specification and
  `work = 0` Word-RAM realization.
* `dtFillPowProg_spec`, `realizes_dtFillPowProg`: power-table specification and `work = 0`
  Word-RAM realization.
* `dtDecodeMaskProg_spec`, `realizes_dtDecodeMaskProg`: bitmask decoding specification and
  `work = 0` Word-RAM realization.
* `dtKruskalMaskProg_spec`, `realizes_dtKruskalMaskProg`: in-memory Kruskal specification against
  `Cslib.Multigraph.msf` and `work = 0` Word-RAM realization.

## References

* [Pettie and Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.Query.MinimumSpanningForest
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ## Section 1: Public Argument Structures -/

/-- Arguments for `dtFillAllPairsProg`. -/
structure DTPairsArgs where
  /-- Base of first-endpoint array. -/
  arrA : ℕ
  /-- Base of second-endpoint array. -/
  arrB : ℕ
  /-- Vertex count `numV`. -/
  numV : ℕ
  deriving DecidableEq

/-- Three-word encoding for `DTPairsArgs`. -/
word_enc_structure dtPairsArgsWords : DTPairsArgs where
  arrA : wordWords,
  arrB : wordWords,
  numV : wordWords

instance : WordEncoding DTPairsArgs := ⟨3, dtPairsArgsWords⟩

/-- Arguments for `dtFillPowProg`. -/
structure DTPowArgs where
  /-- Base of powers array. -/
  powArr : ℕ
  /-- Base of exponentiation. -/
  base : ℕ
  /-- Maximum exponent `len` (`len + 1` entries written). -/
  len : ℕ
  deriving DecidableEq

/-- Three-word encoding for `DTPowArgs`. -/
word_enc_structure dtPowArgsWords : DTPowArgs where
  powArr : wordWords,
  base : wordWords,
  len : wordWords

instance : WordEncoding DTPowArgs := ⟨3, dtPowArgsWords⟩

/-- Arguments for `dtDecodeMaskProg`. -/
structure DTDecodeMaskArgs where
  /-- Base of `allPairs r0` first endpoints. -/
  r0PairA : ℕ
  /-- Base of `allPairs r0` second endpoints. -/
  r0PairB : ℕ
  /-- Base of decoded edge first endpoints. -/
  edgeU : ℕ
  /-- Base of decoded edge second endpoints. -/
  edgeV : ℕ
  /-- Base of decoded edge `pairIdx` values. -/
  edgePair : ℕ
  /-- Graph bitmask. -/
  mask : ℕ
  /-- Number of unordered pairs `r0.choose 2`. -/
  maxE : ℕ
  deriving DecidableEq

/-- Seven-word encoding for `DTDecodeMaskArgs`. -/
word_enc_structure dtDecodeMaskArgsWords : DTDecodeMaskArgs where
  r0PairA : wordWords,
  r0PairB : wordWords,
  edgeU : wordWords,
  edgeV : wordWords,
  edgePair : wordWords,
  mask : wordWords,
  maxE : wordWords

instance : WordEncoding DTDecodeMaskArgs := ⟨7, dtDecodeMaskArgsWords⟩

/-- Arguments for `dtKruskalMaskProg`. -/
structure DTKruskalProgArgs where
  /-- Outer vertex bound `r0`. -/
  r0 : ℕ
  /-- Edge count `e`. -/
  e : ℕ
  /-- Base of `edgeU`. -/
  edgeU : ℕ
  /-- Base of `edgeV`. -/
  edgeV : ℕ
  /-- Base of edge ordering `orderArr`. -/
  orderArr : ℕ
  /-- Base of component scratch array `compArr`. -/
  compArr : ℕ
  deriving DecidableEq

/-- Six-word encoding for `DTKruskalProgArgs`. -/
word_enc_structure dtKruskalProgArgsWords : DTKruskalProgArgs where
  r0 : wordWords,
  e : wordWords,
  edgeU : wordWords,
  edgeV : wordWords,
  orderArr : wordWords,
  compArr : wordWords

instance : WordEncoding DTKruskalProgArgs := ⟨6, dtKruskalProgArgsWords⟩

/-! ## Section 2: Private Step Programs and Pure Arithmetic Helpers -/

private theorem testBit_or_one_shiftLeft (m k b : ℕ) :
    (m ||| (1 <<< k)).testBit b = (m.testBit b || decide (b = k)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  grind

private structure DTPairsInnerEnv where
  arrA : ℕ
  arrB : ℕ
  b : ℕ
  deriving DecidableEq

private word_enc_structure dtPairsInnerEnvWords : DTPairsInnerEnv where
  arrA : wordWords,
  arrB : wordWords,
  b : wordWords

private instance : WordEncoding DTPairsInnerEnv := ⟨3, dtPairsInnerEnvWords⟩

private structure DTPairsOuterEnv where
  arrA : ℕ
  arrB : ℕ
  deriving DecidableEq

private word_enc_structure dtPairsOuterEnvWords : DTPairsOuterEnv where
  arrA : wordWords,
  arrB : wordWords

private instance : WordEncoding DTPairsOuterEnv := ⟨2, dtPairsOuterEnvWords⟩

private structure DTPowEnv where
  powArr : ℕ
  base : ℕ
  deriving DecidableEq

private word_enc_structure dtPowEnvWords : DTPowEnv where
  powArr : wordWords,
  base : wordWords

private instance : WordEncoding DTPowEnv := ⟨2, dtPowEnvWords⟩

private structure DTDecodeMaskEnv where
  r0PairA : ℕ
  r0PairB : ℕ
  edgeU : ℕ
  edgeV : ℕ
  edgePair : ℕ
  mask : ℕ
  deriving DecidableEq

private word_enc_structure dtDecodeMaskEnvWords : DTDecodeMaskEnv where
  r0PairA : wordWords,
  r0PairB : wordWords,
  edgeU : wordWords,
  edgeV : wordWords,
  edgePair : wordWords,
  mask : wordWords

private instance : WordEncoding DTDecodeMaskEnv := ⟨6, dtDecodeMaskEnvWords⟩

private structure DTMergeEnv where
  compArr : ℕ
  cu : ℕ
  cv : ℕ
  deriving DecidableEq

private word_enc_structure dtMergeEnvWords : DTMergeEnv where
  compArr : wordWords,
  cu : wordWords,
  cv : wordWords

private instance : WordEncoding DTMergeEnv := ⟨3, dtMergeEnvWords⟩

private structure DTKruskalMergeArgs where
  r0 : ℕ
  compArr : ℕ
  cu : ℕ
  cv : ℕ
  idx : ℕ
  msfMask : ℕ
  deriving DecidableEq

private word_enc_structure dtKruskalMergeArgsWords : DTKruskalMergeArgs where
  r0 : wordWords,
  compArr : wordWords,
  cu : wordWords,
  cv : wordWords,
  idx : wordWords,
  msfMask : wordWords

private instance : WordEncoding DTKruskalMergeArgs := ⟨6, dtKruskalMergeArgsWords⟩

private structure DTKruskalEnv where
  r0 : ℕ
  edgeU : ℕ
  edgeV : ℕ
  orderArr : ℕ
  compArr : ℕ
  deriving DecidableEq

private word_enc_structure dtKruskalEnvWords : DTKruskalEnv where
  r0 : wordWords,
  edgeU : wordWords,
  edgeV : wordWords,
  orderArr : wordWords,
  compArr : wordWords

private instance : WordEncoding DTKruskalEnv := ⟨5, dtKruskalEnvWords⟩

private def dtFillPairsInnerBody (x : (DTPairsInnerEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (x.1.1.arrA + x.2) x.1.2
  Memory.write (x.1.1.arrB + x.2) x.1.1.b
  pure (x.2 + 1)

private theorem realizes_dtFillPairsInnerLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtFillPairsInnerBody env n init)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg (bodySafe := fun _ _ _ => True)
    (by
      unfold dtFillPairsInnerBody
      realize with hv
      all_goals
        rcases hv with ⟨⟨h1, _⟩, ⟨h2, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_write, Memory.valid] at h1 h2
        fits [hmem.frontier_fits])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _).consequence
    (fun _ _ _ _ _ _ => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨trivial, trivial⟩)
    fun _ _ => le_rfl

private def dtFillPairsOuterBody (x : (DTPairsOuterEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read x.1.1.arrA
  forRangeFoldProg dtFillPairsInnerBody ⟨x.1.1.arrA, x.1.1.arrB, x.1.2⟩ x.1.2 x.2

private theorem realizes_dtFillPairsOuterLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtFillPairsOuterBody env n init)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg (bodySafe := fun _ _ _ => True)
    (by
      unfold dtFillPairsOuterBody
      realize [realizes_dtFillPairsInnerLoop])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _).consequence
    (fun _ _ _ _ _ _ => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨trivial, trivial⟩)
    fun _ _ => le_rfl

private def dtFillPowBody (x : DTPowEnv × ℕ) : Memory.Prog Unit := do
  let v ← Memory.read (x.1.powArr + x.2)
  Memory.write (x.1.powArr + x.2 + 1) (v * x.1.base)

private def dtFillPowBodySafe (w : ℕ) (x : DTPowEnv × ℕ) (s : Memory.State) : Prop :=
  Fits w (s.mem (x.1.powArr + x.2) * x.1.base)

private theorem realizes_dtFillPowLoop : Realizes .exact
    (fun (env, n) => forRangeProg dtFillPowBody env n)
    WordEncoding.encode WordEncoding.encode
    (fun w (env, n) s => forRangeSafe dtFillPowBody dtFillPowBodySafe w env n s)
    (fun _ _ => 0) :=
  realizes_forRangeProg
    (by
      unfold dtFillPowBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, ⟨h2, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2
        fits [hmem.frontier_fits])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _

private def dtDecodeMaskBody (x : (DTDecodeMaskEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let a ← Memory.read (x.1.1.r0PairA + x.1.2)
  let b ← Memory.read (x.1.1.r0PairB + x.1.2)
  if (x.1.1.mask >>> x.1.2) &&& 1 = 1 then
    Memory.write (x.1.1.edgeU + x.2) a
    Memory.write (x.1.1.edgeV + x.2) b
    Memory.write (x.1.1.edgePair + x.2) x.1.2
    pure (x.2 + 1)
  else
    pure x.2

private theorem realizes_dtDecodeMaskLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtDecodeMaskBody env n init)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 2) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg (bodySafe := fun w _ _ => Fits w 2)
    (by
      unfold dtDecodeMaskBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, h2, hv⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2
        try simp only [hc, ite_true] at hv
        try rcases hv with ⟨⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩, _⟩
        try dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.step_write,
          Memory.valid] at h3 h4 h5
        fits [hmem.frontier_fits])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _).consequence
    (fun _ _ _ _ _ h2 => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h2, trivial⟩)
    fun _ _ => le_rfl

private def dtInitIdBody (x : ℕ × ℕ) : Memory.Prog Unit :=
  Memory.write (x.1 + x.2) x.2

private theorem realizes_dtInitIdLoop : Realizes .exact
    (fun (compArr, n) => forRangeProg dtInitIdBody compArr n)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by
      unfold dtInitIdBody
      realize with hv
      rcases hv with ⟨h1, _⟩
      dsimp only [StateTransitionSpec.stepFn, Memory.valid] at h1
      fits [hmem.frontier_fits])
    (fun _ _ => by rw [dtInitIdBody, memoryCost_write])
    fun _ _ _ _ _ _ _ _ _ => trivial

private def dtMergeCompBody (x : DTMergeEnv × ℕ) : Memory.Prog Unit := do
  let c ← Memory.read (x.1.compArr + x.2)
  if c = x.1.cu then Memory.write (x.1.compArr + x.2) x.1.cv else pure ()

private theorem realizes_dtMergeCompLoop : Realizes .exact
    (fun (env, n) => forRangeProg dtMergeCompBody env n)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by
      unfold dtMergeCompBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1
        fits [hmem.frontier_fits])
    (fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private def dtKruskalMerge (d : DTKruskalMergeArgs) : Memory.Prog ℕ := do
  if d.cu = d.cv then pure d.msfMask
  else
    forRangeProg dtMergeCompBody ⟨d.compArr, d.cu, d.cv⟩ d.r0
    pure (d.msfMask ||| (1 <<< d.idx))

private def dtKruskalMergeSafe (w : ℕ) (d : DTKruskalMergeArgs) (_s : Memory.State) : Prop :=
  Fits w 2 ∧ (d.cu ≠ d.cv → Fits w (d.msfMask ||| (1 <<< d.idx)))

private theorem realizes_dtKruskalMerge : Realizes .exact
    dtKruskalMerge dtKruskalMergeArgsWords WordEncoding.encode
    dtKruskalMergeSafe (fun _ _ => 0) := by
  unfold dtKruskalMerge
  realize [realizes_dtMergeCompLoop]
  exact h.2 hc

private def dtKruskalEdgeBody (x : (DTKruskalEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let idx ← Memory.read (x.1.1.orderArr + x.1.2)
  let u ← Memory.read (x.1.1.edgeU + idx)
  let v ← Memory.read (x.1.1.edgeV + idx)
  let cu ← Memory.read (x.1.1.compArr + u)
  let cv ← Memory.read (x.1.1.compArr + v)
  dtKruskalMerge ⟨x.1.1.r0, x.1.1.compArr, cu, cv, idx, x.2⟩

private def dtKruskalEdgeBodySafe (w : ℕ) (x : (DTKruskalEnv × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (x.2 ||| (1 <<< s.mem (x.1.1.orderArr + x.1.2)))

private theorem realizes_dtKruskalEdgeLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtKruskalEdgeBody env n init)
    WordEncoding.encode WordEncoding.encode
    (fun w ((env, n), init) s =>
      forRangeFoldSafe dtKruskalEdgeBody dtKruskalEdgeBodySafe w env n init s)
    (fun _ _ => 0) :=
  realizes_forRangeFoldProg
    (by
      unfold dtKruskalEdgeBody
      realize [realizes_dtKruskalMerge] with hv
      all_goals
        obtain ⟨h2, hmsf⟩ := h
        rcases hv with ⟨h0, h1, h2', h3, h4, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h0 h1 h2' h3 h4
        first
        | exact ⟨h2, fun _ => hmsf⟩
        | fits [hmem.frontier_fits])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _

/-! ## Section 3: Enumerating All Unordered Pairs (`dtFillAllPairsProg`) -/

/-- Fills `(d.arrA, d.arrB)` with all unordered pairs `(a, b)` for `0 ≤ a < b < d.numV`. -/
def dtFillAllPairsProg (d : DTPairsArgs) : Memory.Prog ℕ :=
  forRangeFoldProg dtFillPairsOuterBody ⟨d.arrA, d.arrB⟩ d.numV 0

/-- Word-RAM safety precondition for `dtFillAllPairsProg`. -/
def dtFillAllPairsProgSafe (w : ℕ) (d : DTPairsArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (d.numV + 1) ∧ Fits w (d.numV.choose 2 + 1) ∧
  (0 < d.numV → d.arrA < s.frontier) ∧
  d.arrA + d.numV.choose 2 ≤ s.frontier ∧ d.arrB + d.numV.choose 2 ≤ s.frontier ∧
  (d.arrA + d.numV.choose 2 ≤ d.arrB ∨ d.arrB + d.numV.choose 2 ≤ d.arrA)

/-- Unfolding equivalence for `dtFillAllPairsProgSafe`. -/
theorem dtFillAllPairsProgSafe_iff (w : ℕ) (d : DTPairsArgs) (s : Memory.State) :
    dtFillAllPairsProgSafe w d s ↔
      Fits w 2 ∧ Fits w (d.numV + 1) ∧ Fits w (d.numV.choose 2 + 1) ∧
      (0 < d.numV → d.arrA < s.frontier) ∧
      d.arrA + d.numV.choose 2 ≤ s.frontier ∧ d.arrB + d.numV.choose 2 ≤ s.frontier ∧
      (d.arrA + d.numV.choose 2 ≤ d.arrB ∨ d.arrB + d.numV.choose 2 ≤ d.arrA) := Iff.rfl

/-- Framed specification for `dtFillAllPairsProg`. -/
theorem dtFillAllPairsProg_spec {w : ℕ} {d : DTPairsArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : dtFillAllPairsProgSafe w d s) :
    Memory.FramedTriple w s (dtFillAllPairsProg d) (d.numV * (1 + 2 * d.numV))
      (Set.Ico d.arrA (d.arrA + d.numV.choose 2) ∪
        Set.Ico d.arrB (d.arrB + d.numV.choose 2))
      fun res s' =>
        res = d.numV.choose 2 ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsAllPairs d.numV d.arrA d.arrB s'.mem := by
  rcases d with ⟨arrA, arrB, numV⟩
  dsimp only [dtFillAllPairsProgSafe] at hsafe
  dsimp only at ⊢
  obtain ⟨_, hnumV, hmax, ha_pos, ha_lt, hb_lt, hdisj⟩ := hsafe
  let S : Set ℕ := Set.Ico arrA (arrA + numV.choose 2) ∪ Set.Ico arrB (arrB + numV.choose 2)
  let inv (b acc : ℕ) (t : Memory.State) : Prop :=
    acc = b.choose 2 ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    ∀ k (hk : k < b.choose 2), ∀ (hbm : b ≤ numV),
      let hk' : k < numV.choose 2 := hk.trans_le (Nat.choose_le_choose 2 hbm)
      t.mem (arrA + k) = ((allPairs numV)[k]'((length_allPairs numV).symm ▸ hk')).1.val ∧
      t.mem (arrB + k) = ((allPairs numV)[k]'((length_allPairs numV).symm ▸ hk')).2.val
  have hloop : Memory.FramedTriple w s (dtFillAllPairsProg ⟨arrA, arrB, numV⟩)
      ((1 + 2 * numV) * numV) S (inv numV) :=
    forRangeFoldProg_framed_triple inv
      ⟨rfl, rfl, hwf, fun k hk _ => by simp at hk⟩
      (fun b hb acc t ⟨hacc, htfr, hwt, hprev⟩ _ => by
        dsimp only at hb
        have hch_b1 : (b + 1).choose 2 ≤ numV.choose 2 := Nat.choose_le_choose 2 hb
        have hsucc : (b + 1).choose 2 = b.choose 2 + b := Nat.choose_two_succ b
        let innEnv : DTPairsInnerEnv := ⟨arrA, arrB, b⟩
        let innInv (i iacc : ℕ) (it : Memory.State) : Prop :=
          (iacc = b.choose 2 + i ∧ it.frontier = t.frontier ∧
            ∀ k (hk1 : k < b.choose 2 + i) (hk2 : k < b.choose 2 + b),
              let hk' : k < numV.choose 2 := (hk2.trans_eq hsucc.symm).trans_le hch_b1
              it.mem (arrA + k) = ((allPairs numV)[k]'((length_allPairs numV).symm ▸ hk')).1.val ∧
              it.mem (arrB + k) = ((allPairs numV)[k]'((length_allPairs numV).symm ▸ hk')).2.val) ∧
          Memory.WellFormed w it
        have hinn : Memory.FramedTriple w t
            (forRangeFoldProg dtFillPairsInnerBody innEnv b (b.choose 2)) (2 * b) S (innInv b) :=
          forRangeFoldProg_framed_triple innInv
            ⟨⟨rfl, rfl, fun k hk1 _ => hprev k (by omega) hb.le⟩, hwt⟩
            (fun i hi iacc it ⟨⟨hiacc, hitfr, hiprev⟩, hiwt⟩ _ => by
              subst iacc
              refine Memory.FramedTriple.wellFormed hiwt ?_
              dsimp only [dtFillPairsInnerBody, innEnv]
              framed_triple
              refine ⟨by omega, hitfr, fun k hk1 hk2 => ?_⟩
              by_cases hki : k < b.choose 2 + i
              · update_simp
                exact hiprev k hki hk2
              · obtain rfl : k = b.choose 2 + i := by omega
                have hget := getElem_allPairs_pairIdx (r := numV)
                  (a := ⟨i, by omega⟩) (b := ⟨b, hb⟩) hi
                have hpidx : Nat.pairIdx i b = b.choose 2 + i := by
                  rw [Nat.pairIdx, Nat.choose_two_right, Nat.mul_comm]
                update_simp
                simp [← hpidx, hget])
            fun _ _ h _ => h
        have ha_t : arrA < t.frontier := (ha_pos (by omega)).trans_eq htfr.symm
        dsimp only [dtFillPairsOuterBody]
        rw [hacc]
        exact (Memory.FramedTriple.read_bind
          (k := fun _ => forRangeFoldProg dtFillPairsInnerBody innEnv b (b.choose 2))
          ha_t hinn).mono
          (by omega) fun r t' ⟨⟨hr1, hfr, hvals⟩, hwf'⟩ =>
            ⟨by rw [hr1, hsucc], hfr.trans htfr, hwf',
              fun k hk _ => hvals k (by omega) (by omega)⟩)
      fun _ _ h _ => h
  exact hloop.mono (Nat.mul_comm _ _).le fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k hk le_rfl⟩

/-- `dtFillAllPairsProg` is uniformly realized with `work = 0`. -/
theorem realizes_dtFillAllPairsProg : Realizes .exact
    dtFillAllPairsProg dtPairsArgsWords WordEncoding.encode
    dtFillAllPairsProgSafe (fun _ _ => 0) := by
  unfold dtFillAllPairsProg
  realize [realizes_dtFillPairsOuterLoop]

/-! ## Section 4: Power-Table Filling (`dtFillPowProg`) -/

/-- Fills `d.powArr[0..d.len]` with `d.base ^ 0 .. d.base ^ d.len`. -/
def dtFillPowProg (d : DTPowArgs) : Memory.Prog ℕ := do
  Memory.write d.powArr 1
  forRangeProg dtFillPowBody ⟨d.powArr, d.base⟩ d.len
  pure d.len

/-- Word-RAM safety precondition for `dtFillPowProg`. -/
def dtFillPowProgSafe (w : ℕ) (d : DTPowArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (d.len + 1) ∧ 1 ≤ d.base ∧ Fits w (d.base ^ d.len) ∧
  d.powArr + d.len + 1 ≤ s.frontier

/-- Unfolding equivalence for `dtFillPowProgSafe`. -/
theorem dtFillPowProgSafe_iff (w : ℕ) (d : DTPowArgs) (s : Memory.State) :
    dtFillPowProgSafe w d s ↔
      Fits w 2 ∧ Fits w (d.len + 1) ∧ 1 ≤ d.base ∧ Fits w (d.base ^ d.len) ∧
      d.powArr + d.len + 1 ≤ s.frontier := Iff.rfl

private theorem dtFillPowProg_core {w powArr base len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h2 : Fits w 2) (_hlen : Fits w (len + 1))
    (hbase : 1 ≤ base) (hpow : Fits w (base ^ len)) (hbound : powArr + len + 1 ≤ s.frontier) :
    forRangeSafe dtFillPowBody dtFillPowBodySafe w ⟨powArr, base⟩ len
      ⟨Function.update s.mem powArr 1, s.frontier⟩ ∧
    Memory.FramedTriple w s (dtFillPowProg ⟨powArr, base, len⟩) (1 + 2 * len)
      (Set.Ico powArr (powArr + len + 1)) fun res s' =>
        res = len ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ∀ k ≤ len, s'.mem (powArr + k) = base ^ k := by
  let s0 : Memory.State := ⟨Function.update s.mem powArr 1, s.frontier⟩
  have hwf0 : Memory.WellFormed w s0 := ⟨hwf.frontier_fits, fun a => by
    by_cases ha : a = powArr
    · subst ha
      update_simp [s0]
      fits
    · update_simp [s0]
      exact hwf.mem_fits a⟩
  let S : Set ℕ := Set.Ico powArr (powArr + len + 1)
  let inv (k : ℕ) (t : Memory.State) : Prop :=
    (t.frontier = s.frontier ∧ ∀ j ≤ k, t.mem (powArr + j) = base ^ j) ∧ Memory.WellFormed w t
  obtain ⟨hsafe, hloop⟩ := forRangeProg_framed (s := s0) (body := dtFillPowBody)
    (bodySafe := dtFillPowBodySafe) (env := ⟨powArr, base⟩) (n := len) (c := 2) (S := S)
    (Q := inv len) inv
    ⟨⟨rfl, fun j hj => by cases j with | zero => simp [s0] | succ _ => omega⟩, hwf0⟩
    (fun k hk t ⟨⟨htfr, hprev⟩, hwt⟩ _ => by
      have hcur : t.mem (powArr + k) = base ^ k := hprev k le_rfl
      have hmul_fit : Fits w (t.mem (powArr + k) * base) := by
        rw [hcur, ← pow_succ]
        exact hpow.of_le (Nat.pow_le_pow_right hbase (by omega))
      refine ⟨hmul_fit, Memory.FramedTriple.wellFormed hwt ?_⟩
      dsimp only [dtFillPowBody]
      framed_triple
      refine ⟨htfr, fun j hj => ?_⟩
      have := hprev j
      grind [Function.update_apply, pow_succ])
    fun _ h _ => h
  refine ⟨hsafe, ?_⟩
  dsimp only [dtFillPowProg]
  exact (Memory.FramedTriple.write_bind_of_mem (S := S) (by omega) (by fits) ⟨le_rfl, by omega⟩
    (hloop.call (c₂ := 0) subset_rfl fun _ _ ⟨⟨hfr, hvals⟩, hwf'⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hfr, hwf', hvals⟩)).mono (by omega) fun _ _ h => h

/-- Framed specification for `dtFillPowProg`. -/
theorem dtFillPowProg_spec {w : ℕ} {d : DTPowArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : dtFillPowProgSafe w d s) :
    Memory.FramedTriple w s (dtFillPowProg d) (1 + 2 * d.len)
      (Set.Ico d.powArr (d.powArr + d.len + 1))
      fun res s' =>
        res = d.len ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ∀ k ≤ d.len, s'.mem (d.powArr + k) = d.base ^ k :=
  (dtFillPowProg_core hwf hsafe.1 hsafe.2.1 hsafe.2.2.1 hsafe.2.2.2.1 hsafe.2.2.2.2).2

set_option realize.tidy true in
private theorem realizes_dtFillPowProg_raw : Realizes .exact
    dtFillPowProg dtPowArgsWords WordEncoding.encode
    (fun w d s => Fits w 2 ∧ d.powArr < s.frontier ∧
      forRangeSafe dtFillPowBody dtFillPowBodySafe w ⟨d.powArr, d.base⟩ d.len
        ⟨Function.update s.mem d.powArr 1, s.frontier⟩)
    (fun _ _ => 0) := by
  unfold dtFillPowProg
  realize [realizes_dtFillPowLoop]
  fits [h.1]

/-- `dtFillPowProg` is uniformly realized with `work = 0`. -/
theorem realizes_dtFillPowProg : Realizes .exact
    dtFillPowProg dtPowArgsWords WordEncoding.encode
    dtFillPowProgSafe (fun _ _ => 0) :=
  realizes_dtFillPowProg_raw.consequence
    (fun _ _ _ _ hwf hs => ⟨hs.1, Nat.lt_of_lt_of_le (by omega) hs.2.2.2.2,
      (dtFillPowProg_core hwf hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).1⟩)
    (fun _ _ => le_rfl)

/-! ## Section 5: Graph Bitmask Decoding (`dtDecodeMaskProg`) -/

/-- Decodes bits `0 .. d.maxE - 1` of `d.mask` into `(edgeU, edgeV, edgePair)` and returns the
decoded edge count. -/
def dtDecodeMaskProg (d : DTDecodeMaskArgs) : Memory.Prog ℕ :=
  forRangeFoldProg dtDecodeMaskBody
    ⟨d.r0PairA, d.r0PairB, d.edgeU, d.edgeV, d.edgePair, d.mask⟩ d.maxE 0

/-- Word-RAM safety precondition for `dtDecodeMaskProg`. -/
def dtDecodeMaskProgSafe (w : ℕ) (d : DTDecodeMaskArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (d.maxE + 1) ∧
  d.r0PairA + d.maxE ≤ s.frontier ∧ d.r0PairB + d.maxE ≤ s.frontier ∧
  d.edgeU + d.maxE ≤ s.frontier ∧ d.edgeV + d.maxE ≤ s.frontier ∧
  d.edgePair + d.maxE ≤ s.frontier

/-- Unfolding equivalence for `dtDecodeMaskProgSafe`. -/
theorem dtDecodeMaskProgSafe_iff (w : ℕ) (d : DTDecodeMaskArgs) (s : Memory.State) :
    dtDecodeMaskProgSafe w d s ↔
      Fits w 2 ∧ Fits w (d.maxE + 1) ∧
      d.r0PairA + d.maxE ≤ s.frontier ∧ d.r0PairB + d.maxE ≤ s.frontier ∧
      d.edgeU + d.maxE ≤ s.frontier ∧ d.edgeV + d.maxE ≤ s.frontier ∧
      d.edgePair + d.maxE ≤ s.frontier := Iff.rfl

private def maskPrefixPairs (r mask k : ℕ) : List (Fin r × Fin r) :=
  (((allPairs r).take k).zipIdx.filter fun p => mask.testBit p.2).map Prod.fst

private theorem maskPrefixPairs_succ {r mask k : ℕ} (hk : k < r.choose 2) :
    maskPrefixPairs r mask (k + 1) =
      maskPrefixPairs r mask k ++
        (if mask.testBit k then
          [(allPairs r)[k]'((length_allPairs r).symm ▸ hk)]
        else []) := by
  have hk_all : k < (allPairs r).length := (length_allPairs r).symm ▸ hk
  have htake : (allPairs r).take (k + 1) = (allPairs r).take k ++ [(allPairs r)[k]'hk_all] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_all, Option.toList_some]
  dsimp only [maskPrefixPairs]
  rw [htake, List.zipIdx_append, List.length_take_of_le hk_all.le, Nat.zero_add,
    List.zipIdx_cons, List.zipIdx_nil, List.filter_append, List.map_append]
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp

private theorem length_maskPrefixPairs_le (r mask k : ℕ) :
    (maskPrefixPairs r mask k).length ≤ k :=
  ((List.length_map _).trans_le (List.length_filter_le _ _)).trans
    ((List.length_zipIdx ..).trans_le ((List.length_take ..).trans_le (Nat.min_le_left _ _)))

/-- Framed specification for `dtDecodeMaskProg`. -/
theorem dtDecodeMaskProg_spec {w r0 : ℕ} {d : DTDecodeMaskArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : dtDecodeMaskProgSafe w d s)
    (hmaxE : d.maxE = r0.choose 2)
    (hpairs : HoldsAllPairs r0 d.r0PairA d.r0PairB s.mem)
    (hduv : d.edgeU + r0.choose 2 ≤ d.edgeV ∨ d.edgeV + r0.choose 2 ≤ d.edgeU)
    (hdup : d.edgeU + r0.choose 2 ≤ d.edgePair ∨ d.edgePair + r0.choose 2 ≤ d.edgeU)
    (hdvp : d.edgeV + r0.choose 2 ≤ d.edgePair ∨ d.edgePair + r0.choose 2 ≤ d.edgeV)
    (hdua : d.edgeU + r0.choose 2 ≤ d.r0PairA ∨ d.r0PairA + r0.choose 2 ≤ d.edgeU)
    (hdub : d.edgeU + r0.choose 2 ≤ d.r0PairB ∨ d.r0PairB + r0.choose 2 ≤ d.edgeU)
    (hdva : d.edgeV + r0.choose 2 ≤ d.r0PairA ∨ d.r0PairA + r0.choose 2 ≤ d.edgeV)
    (hdvb : d.edgeV + r0.choose 2 ≤ d.r0PairB ∨ d.r0PairB + r0.choose 2 ≤ d.edgeV)
    (hdpa : d.edgePair + r0.choose 2 ≤ d.r0PairA ∨ d.r0PairA + r0.choose 2 ≤ d.edgePair)
    (hdpb : d.edgePair + r0.choose 2 ≤ d.r0PairB ∨ d.r0PairB + r0.choose 2 ≤ d.edgePair) :
    Memory.FramedTriple w s (dtDecodeMaskProg d) (5 * d.maxE)
      (Set.Ico d.edgeU (d.edgeU + d.maxE) ∪ Set.Ico d.edgeV (d.edgeV + d.maxE) ∪
        Set.Ico d.edgePair (d.edgePair + d.maxE))
      fun res s' =>
        res = (maskEdgePairs r0 d.mask).length ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ j (hj : j < (maskEdgePairs r0 d.mask).length),
          s'.mem (d.edgeU + j) = ((maskEdgePairs r0 d.mask)[j]).1.val ∧
          s'.mem (d.edgeV + j) = ((maskEdgePairs r0 d.mask)[j]).2.val ∧
          s'.mem (d.edgePair + j) =
            Nat.pairIdx ((maskEdgePairs r0 d.mask)[j]).1.val
              ((maskEdgePairs r0 d.mask)[j]).2.val := by
  rcases d with ⟨r0PairA, r0PairB, edgeU, edgeV, edgePair, mask, maxE⟩
  dsimp only [dtDecodeMaskProgSafe] at hsafe
  dsimp only at hmaxE hpairs hduv hdup hdvp hdua hdub hdva hdvb hdpa hdpb ⊢
  subst hmaxE
  obtain ⟨_, hmax, ha_lt, hb_lt, hu_lt, hv_lt, hp_lt⟩ := hsafe
  let env : DTDecodeMaskEnv := ⟨r0PairA, r0PairB, edgeU, edgeV, edgePair, mask⟩
  let S : Set ℕ := Set.Ico edgeU (edgeU + r0.choose 2) ∪ Set.Ico edgeV (edgeV + r0.choose 2) ∪
    Set.Ico edgePair (edgePair + r0.choose 2)
  let inv (k sacc : ℕ) (t : Memory.State) : Prop :=
    (sacc = (maskPrefixPairs r0 mask k).length ∧ t.frontier = s.frontier ∧
      ∀ j (hj : j < (maskPrefixPairs r0 mask k).length),
        t.mem (edgeU + j) = ((maskPrefixPairs r0 mask k)[j]).1.val ∧
        t.mem (edgeV + j) = ((maskPrefixPairs r0 mask k)[j]).2.val ∧
        t.mem (edgePair + j) =
          Nat.pairIdx ((maskPrefixPairs r0 mask k)[j]).1.val
            ((maskPrefixPairs r0 mask k)[j]).2.val) ∧
    Memory.WellFormed w t
  have hfull : maskPrefixPairs r0 mask (r0.choose 2) = maskEdgePairs r0 mask := by
    dsimp only [maskPrefixPairs, maskEdgePairs]
    rw [List.take_of_length_le (length_allPairs r0).le]
  refine forRangeFoldProg_framed_triple (body := dtDecodeMaskBody) (env := env)
    (n := r0.choose 2) (init := 0) (c := 5) (S := S) inv
    ⟨⟨by simp [maskPrefixPairs], rfl, fun j hj => by simp [maskPrefixPairs] at hj⟩, hwf⟩
    (fun k hk sacc t ⟨⟨hacc, htfr, hprev⟩, hwt⟩ ⟨_, htmod⟩ => by
      have haccle : sacc ≤ k := hacc ▸ length_maskPrefixPairs_le r0 mask k
      have hpref_step := maskPrefixPairs_succ (r := r0) (mask := mask) hk
      have hpa : t.mem (r0PairA + k) =
          ((allPairs r0)[k]'((length_allPairs r0).symm ▸ hk)).1.val :=
        (htmod _ (by omega) (by region_omega)).trans (hpairs k hk).1
      have hpb : t.mem (r0PairB + k) =
          ((allPairs r0)[k]'((length_allPairs r0).symm ▸ hk)).2.val :=
        (htmod _ (by omega) (by region_omega)).trans (hpairs k hk).2
      refine Memory.FramedTriple.wellFormed hwt ?_
      dsimp only [dtDecodeMaskBody, env]
      have hfa := hwt.mem_fits (r0PairA + k)
      have hfb := hwt.mem_fits (r0PairB + k)
      framed_triple
      · rename_i hbit
        have htb : mask.testBit k = true := by grind
        refine ⟨by simp [hpref_step, htb, hacc], htfr, fun j hj => ?_⟩
        simp only [hpref_step, htb, ↓reduceIte] at hj ⊢
        by_cases hjk : j < (maskPrefixPairs r0 mask k).length
        · rw [List.getElem_append_left hjk]
          update_simp
          exact hprev j hjk
        · obtain rfl : j = (maskPrefixPairs r0 mask k).length := by
            rw [List.length_append, List.length_singleton] at hj
            omega
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_singleton, ← hacc]
          update_simp
          rw [hpa, hpb, pairIdx_getElem_allPairs ((length_allPairs r0).symm ▸ hk)]
          exact ⟨rfl, rfl, rfl⟩
      · rename_i hbit
        have htb : mask.testBit k = false := by grind
        refine ⟨by simp [hpref_step, htb, hacc], htfr, fun j hj => ?_⟩
        simp only [hpref_step, htb, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hj ⊢
        exact hprev j hj)
    fun _ _ ⟨⟨h1, hfr, hvals⟩, hwf'⟩ _ =>
      ⟨by rw [h1, hfull], hfr, hwf', by simpa [hfull] using hvals⟩

/-- `dtDecodeMaskProg` is uniformly realized with `work = 0`. -/
theorem realizes_dtDecodeMaskProg : Realizes .exact
    dtDecodeMaskProg dtDecodeMaskArgsWords WordEncoding.encode
    dtDecodeMaskProgSafe (fun _ _ => 0) := by
  unfold dtDecodeMaskProg
  realize [realizes_dtDecodeMaskLoop]
  exact h.1

/-! ## Section 6: In-Memory Kruskal (`dtKruskalMaskProg`) -/

private theorem merge_eq_iff (a b cu cv : ℕ) :
    (if a = cu then cv else a) = (if b = cu then cv else b) ↔
      a = b ∨ (a = cu ∧ b = cv) ∨ (a = cv ∧ b = cu) := by
  grind

private theorem dtKruskalMerge_spec {w r0 compArr cu cv idx msfMask : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hca : compArr + r0 ≤ s.frontier) (hcv : Fits w cv) :
    let d : DTKruskalMergeArgs := ⟨r0, compArr, cu, cv, idx, msfMask⟩
    Memory.FramedTriple w s (dtKruskalMerge d) (2 * r0) (Set.Ico compArr (compArr + r0))
      fun res s' =>
        res = (if cu = cv then msfMask else msfMask ||| (1 <<< idx)) ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ a < s.frontier, a ∉ Set.Ico compArr (compArr + r0) → s'.mem a = s.mem a) ∧
        ∀ x < r0, s'.mem (compArr + x) =
          if s.mem (compArr + x) = cu then cv else s.mem (compArr + x) := by
  by_cases heq : cu = cv
  · dsimp only [dtKruskalMerge]
    simp only [heq, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl, hwf, fun _ _ _ => rfl, fun x _ => by grind⟩
  · let S : Set ℕ := Set.Ico compArr (compArr + r0)
    let inv (k : ℕ) (t : Memory.State) : Prop :=
      (t.frontier = s.frontier ∧
        ∀ x < r0, t.mem (compArr + x) =
          if x < k then (if s.mem (compArr + x) = cu then cv else s.mem (compArr + x))
          else s.mem (compArr + x)) ∧ Memory.WellFormed w t
    have hloop : Memory.FramedTriple w s (forRangeProg dtMergeCompBody ⟨compArr, cu, cv⟩ r0)
        (2 * r0) S (fun _ t => inv r0 t) :=
      forRangeProg_framed_triple inv ⟨⟨rfl, fun _ _ => by simp⟩, hwf⟩
        (fun k hk t ⟨⟨htfr, hprev⟩, hwt⟩ _ => by
          have hcur : t.mem (compArr + k) = s.mem (compArr + k) := by simpa using hprev k hk
          refine Memory.FramedTriple.wellFormed hwt ?_
          dsimp only [dtMergeCompBody]
          framed_triple
          · refine ⟨htfr, fun x hx => ?_⟩
            have := hprev x hx
            grind [Function.update_apply]
          · refine ⟨htfr, fun x hx => ?_⟩
            have := hprev x hx
            grind)
        fun _ h _ => h
    dsimp only [dtKruskalMerge]
    simp only [heq, ↓reduceIte]
    exact (hloop.call (c₂ := 0) subset_rfl fun _ _ ⟨⟨hfr, hvals⟩, hwf'⟩ hm =>
      Memory.FramedTriple.pure
        ⟨rfl, hfr, hwf', hm.2, fun x hx => by simpa [hx] using hvals x hx⟩).mono
      (by omega) fun _ _ h => h

private theorem dtKruskalEdgeBody_triple {w r0 edgeU edgeV orderArr compArr rk sacc : ℕ}
    {t : Memory.State} {S : Set ℕ} {Q : ℕ → Memory.State → Prop}
    (ho : orderArr + rk < t.frontier)
    (hu : edgeU + t.mem (orderArr + rk) < t.frontier)
    (hv : edgeV + t.mem (orderArr + rk) < t.frontier)
    (hcu : compArr + t.mem (edgeU + t.mem (orderArr + rk)) < t.frontier)
    (hcv : compArr + t.mem (edgeV + t.mem (orderArr + rk)) < t.frontier)
    (hmerge : Memory.FramedTriple w t
      (dtKruskalMerge ⟨r0, compArr,
        t.mem (compArr + t.mem (edgeU + t.mem (orderArr + rk))),
        t.mem (compArr + t.mem (edgeV + t.mem (orderArr + rk))),
        t.mem (orderArr + rk), sacc⟩)
      (2 * r0) S Q) :
    Memory.FramedTriple w t
      (dtKruskalEdgeBody ((⟨r0, edgeU, edgeV, orderArr, compArr⟩, rk), sacc))
      (5 + 2 * r0) S Q := by
  obtain ⟨r, s', -, -, hmerge', -, hQ⟩ := hmerge.exists_eq
  dsimp only [dtKruskalEdgeBody]
  framed_triple

/-- Runs in-memory Kruskal on the edge permutation stored in `d.orderArr[0..d.e-1]`, returning the
bitmask `maskOfFinset (Cslib.Multigraph.msf ends p Finset.univ)`. -/
def dtKruskalMaskProg (d : DTKruskalProgArgs) : Memory.Prog ℕ := do
  forRangeProg dtInitIdBody d.compArr d.r0
  forRangeFoldProg dtKruskalEdgeBody ⟨d.r0, d.edgeU, d.edgeV, d.orderArr, d.compArr⟩ d.e 0

/-- Word-RAM safety precondition for `dtKruskalMaskProg`. -/
def dtKruskalMaskProgSafe (w : ℕ) (d : DTKruskalProgArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (d.r0 + 1) ∧ Fits w (d.e + 1) ∧ Fits w (2 ^ d.e) ∧
  d.compArr + d.r0 ≤ s.frontier ∧ d.orderArr + d.e ≤ s.frontier ∧
  d.edgeU + d.e ≤ s.frontier ∧ d.edgeV + d.e ≤ s.frontier ∧
  (d.compArr + d.r0 ≤ d.orderArr ∨ d.orderArr + d.e ≤ d.compArr) ∧
  (d.compArr + d.r0 ≤ d.edgeU ∨ d.edgeU + d.e ≤ d.compArr) ∧
  (d.compArr + d.r0 ≤ d.edgeV ∨ d.edgeV + d.e ≤ d.compArr) ∧
  (∀ rk < d.e, s.mem (d.orderArr + rk) < d.e) ∧
  (∀ i < d.e, s.mem (d.edgeU + i) < d.r0 ∧ s.mem (d.edgeV + i) < d.r0)

/-- Unfolding equivalence for `dtKruskalMaskProgSafe`. -/
theorem dtKruskalMaskProgSafe_iff (w : ℕ) (d : DTKruskalProgArgs) (s : Memory.State) :
    dtKruskalMaskProgSafe w d s ↔
      Fits w 2 ∧ Fits w (d.r0 + 1) ∧ Fits w (d.e + 1) ∧ Fits w (2 ^ d.e) ∧
      d.compArr + d.r0 ≤ s.frontier ∧ d.orderArr + d.e ≤ s.frontier ∧
      d.edgeU + d.e ≤ s.frontier ∧ d.edgeV + d.e ≤ s.frontier ∧
      (d.compArr + d.r0 ≤ d.orderArr ∨ d.orderArr + d.e ≤ d.compArr) ∧
      (d.compArr + d.r0 ≤ d.edgeU ∨ d.edgeU + d.e ≤ d.compArr) ∧
      (d.compArr + d.r0 ≤ d.edgeV ∨ d.edgeV + d.e ≤ d.compArr) ∧
      (∀ rk < d.e, s.mem (d.orderArr + rk) < d.e) ∧
      (∀ i < d.e, s.mem (d.edgeU + i) < d.r0 ∧ s.mem (d.edgeV + i) < d.r0) := Iff.rfl

private theorem dtKruskalMaskProg_init_spec {w r0 compArr : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr0_fit : Fits w (r0 + 1)) (hca : compArr + r0 ≤ s.frontier) :
    Memory.FramedTriple w s (forRangeProg dtInitIdBody compArr r0) r0
      (Set.Ico compArr (compArr + r0)) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        ∀ x < r0, t.mem (compArr + x) = x := by
  let S : Set ℕ := Set.Ico compArr (compArr + r0)
  let initInv (k : ℕ) (t : Memory.State) : Prop :=
    (t.frontier = s.frontier ∧ ∀ x < k, t.mem (compArr + x) = x) ∧ Memory.WellFormed w t
  refine (forRangeProg_framed_triple (body := dtInitIdBody) (env := compArr) (n := r0)
    (c := 1) (S := S) (Q := initInv r0) initInv
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, hprev⟩, hwt⟩ _ => by
      refine Memory.FramedTriple.wellFormed hwt ?_
      dsimp only [dtInitIdBody]
      framed_triple
      refine ⟨htfr, fun x hx => ?_⟩
      have := hprev x
      grind [Function.update_apply])
    fun _ h _ => h).mono (Nat.one_mul r0).le fun _ _ ⟨⟨hfr, hvals⟩, hwf'⟩ => ⟨hfr, hwf', hvals⟩

private theorem mem_eq_of_disj_Ico {s t : Memory.State} {base len aBase aLen i : ℕ}
    (htmod : ∀ a < s.frontier, a ∉ Set.Ico base (base + len) → t.mem a = s.mem a)
    (ha_lt : aBase + aLen ≤ s.frontier) (hi : i < aLen)
    (hdisj : base + len ≤ aBase ∨ aBase + aLen ≤ base) :
    t.mem (aBase + i) = s.mem (aBase + i) :=
  htmod (aBase + i) (by omega) (by region_omega)

private theorem maskOfFinset_insert_eq_or {e : ℕ} (S : Finset (Fin e)) (i₀ : Fin e) :
    maskOfFinset (insert i₀ S) = maskOfFinset S ||| (1 <<< i₀.val) := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [testBit_or_one_shiftLeft, testBit_maskOfFinset]
  by_cases hbe : b < e
  · simp [hbe, Finset.mem_insert, Fin.ext_iff, Bool.or_comm]
  · simp [hbe, show b ≠ i₀.val by omega]

private theorem kruskal_pref_step {r0 e rk : ℕ} (ends : Fin e → Sym2 (Fin r0))
    (p : Equiv.Perm (Fin e)) (hrk : rk < e) {u v : Fin r0}
    (hui0 : ends (p.symm ⟨rk, hrk⟩) = s(u, v)) :
    let i0 : Fin e := p.symm ⟨rk, hrk⟩
    let prefE (k : ℕ) : Set (Fin e) := {i : Fin e | (p i).val < k}
    let prefM (k : ℕ) : Finset (Fin e) :=
      (Cslib.Multigraph.msf ends p Finset.univ).filter fun i : Fin e => (p i).val < k
    prefE (rk + 1) = insert i0 (prefE rk) ∧
    (i0 ∈ Cslib.Multigraph.msf ends p Finset.univ ↔ ¬Cslib.Multigraph.Joins ends (prefE rk) u v) ∧
    (Cslib.Multigraph.Joins ends (prefE rk) u v → prefM (rk + 1) = prefM rk) ∧
    (¬Cslib.Multigraph.Joins ends (prefE rk) u v → prefM (rk + 1) = insert i0 (prefM rk)) := by
  intro i0 prefE prefM
  have hpi0 : (p i0).val = rk := by simp [i0]
  have hlt_iff (j : Fin e) : (p j).val < rk + 1 ↔ j = i0 ∨ (p j).val < rk :=
    ⟨fun h => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim .inr
      (fun he => .inl (p.injective (Fin.ext (he.trans hpi0.symm)))),
     fun h => h.elim (· ▸ hpi0.symm ▸ Nat.lt_succ_self rk) Nat.lt_succ_of_lt⟩
  have hi0_msf : i0 ∈ Cslib.Multigraph.msf ends p Finset.univ ↔
      ¬Cslib.Multigraph.Joins ends (prefE rk) u v := by
    rw [Cslib.Multigraph.mem_msf_iff p hui0, show {f | f ∈ (Finset.univ : Finset (Fin e)) ∧
      p f < p i0} = prefE rk from Set.ext fun j => by simp [prefE, Fin.lt_def, hpi0]]
    simp
  refine ⟨Set.ext fun j => by simpa [prefE] using hlt_iff j, hi0_msf,
    fun hj_uv => Finset.ext fun j => by
      simp only [prefM, Finset.mem_filter, hlt_iff]
      grind,
    fun hj_uv => Finset.ext fun j => by
      simp only [prefM, Finset.mem_filter, Finset.mem_insert, hlt_iff]
      grind⟩

private theorem joins_insert_of_merge {r0 e : ℕ} {ends : Fin e → Sym2 (Fin r0)} {E : Set (Fin e)}
    {c : Fin r0 → ℕ} (hconn : ∀ x y : Fin r0, c x = c y ↔ Cslib.Multigraph.Joins ends E x y)
    {i0 : Fin e} {u v : Fin r0} (hui0 : ends i0 = s(u, v)) (x y : Fin r0) :
    (if c x = c u then c v else c x) = (if c y = c u then c v else c y) ↔
      Cslib.Multigraph.Joins ends (insert i0 E) x y := by
  rw [merge_eq_iff, Cslib.Multigraph.joins_insert_iff]
  simp only [hconn]
  refine ⟨fun h => h.elim .inl fun h => h.elim
      (fun ⟨h1, h2⟩ => .inr ⟨u, v, hui0, h1, h2.symm⟩)
      (fun ⟨h1, h2⟩ => .inr ⟨v, u, hui0.trans Sym2.eq_swap, h1, h2.symm⟩),
    fun h => h.elim .inl fun ⟨a', b', hab', hxa', hb'y⟩ => ?_⟩
  rcases Sym2.eq_iff.mp (hui0.symm.trans hab') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨hxa', hb'y.symm⟩)
  · exact .inr (.inr ⟨hxa', hb'y.symm⟩)

private theorem dtKruskalEdgeBody_step_framed {w r0 e edgeU edgeV orderArr compArr rk sacc : ℕ}
    {s t : Memory.State} (hwt : Memory.WellFormed w t) (htfr : t.frontier = s.frontier)
    (htmod : ∀ a < s.frontier, a ∉ Set.Ico compArr (compArr + r0) → t.mem a = s.mem a)
    (hca : compArr + r0 ≤ s.frontier) (hoa : orderArr + e ≤ s.frontier)
    (heu : edgeU + e ≤ s.frontier) (hev : edgeV + e ≤ s.frontier)
    (hco : compArr + r0 ≤ orderArr ∨ orderArr + e ≤ compArr)
    (hcu : compArr + r0 ≤ edgeU ∨ edgeU + e ≤ compArr)
    (hcv : compArr + r0 ≤ edgeV ∨ edgeV + e ≤ compArr)
    (hrk : rk < e) {idx u v : ℕ} (hidx : s.mem (orderArr + rk) = idx) (hidx_lt : idx < e)
    (hu : s.mem (edgeU + idx) = u) (hu_lt : u < r0)
    (hv : s.mem (edgeV + idx) = v) (hv_lt : v < r0) :
    let cu := t.mem (compArr + u)
    let cv := t.mem (compArr + v)
    Memory.FramedTriple w t
      (dtKruskalEdgeBody ((⟨r0, edgeU, edgeV, orderArr, compArr⟩, rk), sacc))
      (5 + 2 * r0) (Set.Ico compArr (compArr + r0)) fun res t' =>
        res = (if cu = cv then sacc else sacc ||| (1 <<< idx)) ∧
        t'.frontier = s.frontier ∧ Memory.WellFormed w t' ∧
        (∀ a < s.frontier, a ∉ Set.Ico compArr (compArr + r0) → t'.mem a = s.mem a) ∧
        ∀ x < r0, t'.mem (compArr + x) =
          if t.mem (compArr + x) = cu then cv else t.mem (compArr + x) := by
  have hidx_val : t.mem (orderArr + rk) = idx := (mem_eq_of_disj_Ico htmod hoa hrk hco).trans hidx
  have hu_val : t.mem (edgeU + idx) = u := (mem_eq_of_disj_Ico htmod heu hidx_lt hcu).trans hu
  have hv_val : t.mem (edgeV + idx) = v := (mem_eq_of_disj_Ico htmod hev hidx_lt hcv).trans hv
  refine dtKruskalEdgeBody_triple (by omega) (by omega) (by omega) (by grind) (by grind) ?_
  rw [hidx_val, hu_val, hv_val]
  refine (dtKruskalMerge_spec (w := w) (r0 := r0) (compArr := compArr)
    (cu := t.mem (compArr + u)) (cv := t.mem (compArr + v)) (idx := idx) (msfMask := sacc)
    hwt (by omega) (hwt.mem_fits _)).mono le_rfl fun res t' ⟨rfl, hfr, hwf', hmod_step, harr⟩ =>
    ⟨rfl, hfr.trans htfr, hwf',
      fun a ha haS => (hmod_step a (by omega) haS).trans (htmod a ha haS), harr⟩

/-- Framed specification for `dtKruskalMaskProg`. -/
theorem dtKruskalMaskProg_spec {w : ℕ} {d : DTKruskalProgArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : dtKruskalMaskProgSafe w d s)
    (p : Equiv.Perm (Fin d.e))
    (hord : ∀ rk (hrk : rk < d.e), s.mem (d.orderArr + rk) = (p.symm ⟨rk, hrk⟩).val)
    (ends : Fin d.e → Sym2 (Fin d.r0))
    (hends : ∀ i : Fin d.e, ∃ a b : Fin d.r0, ends i = s(a, b) ∧
      s.mem (d.edgeU + i.val) = a.val ∧ s.mem (d.edgeV + i.val) = b.val) :
    Memory.FramedTriple w s (dtKruskalMaskProg d) (d.r0 + d.e * (5 + 2 * d.r0))
      (Set.Ico d.compArr (d.compArr + d.r0)) fun res s' =>
        res = maskOfFinset (Cslib.Multigraph.msf ends p Finset.univ) ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' := by
  rcases d with ⟨r0, e, edgeU, edgeV, orderArr, compArr⟩
  dsimp only [dtKruskalMaskProgSafe] at hsafe
  dsimp only at p hord ends hends ⊢
  obtain ⟨_, hr0_fit, _, _, hca, hoa, heu, hev, hco, hcu, hcv, _, _⟩ := hsafe
  let S : Set ℕ := Set.Ico compArr (compArr + r0)
  let prefE (rk : ℕ) : Set (Fin e) := {i : Fin e | (p i).val < rk}
  let prefM (rk : ℕ) : Finset (Fin e) :=
    (Cslib.Multigraph.msf ends p Finset.univ).filter fun i : Fin e => (p i).val < rk
  let kEnv : DTKruskalEnv := ⟨r0, edgeU, edgeV, orderArr, compArr⟩
  let kInv (rk sacc : ℕ) (t : Memory.State) : Prop :=
    sacc = maskOfFinset (prefM rk) ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    (∀ a < s.frontier, a ∉ S → t.mem a = s.mem a) ∧
    (∀ x < r0, t.mem (compArr + x) < r0) ∧
    ∀ x y : Fin r0,
      t.mem (compArr + x.val) = t.mem (compArr + y.val) ↔
        Cslib.Multigraph.Joins ends (prefE rk) x y
  refine ((dtKruskalMaskProg_init_spec hwf hr0_fit hca).call subset_rfl
    fun _ s1 ⟨hfr1, hwf1, hinit_vals⟩ hmod1 =>
      forRangeFoldProg_framed_triple kInv
        ⟨by simp [prefM, maskOfFinset], hfr1, hwf1, fun a ha haS => hmod1.mem_eq_of_not_mem ha haS,
          fun x hx => (hinit_vals x hx).symm ▸ hx, fun x y => by
            rw [hinit_vals x.val x.isLt, hinit_vals y.val y.isLt,
              show prefE 0 = ∅ from Set.eq_empty_of_forall_notMem fun _ => Nat.not_lt_zero _,
              Cslib.Multigraph.joins_empty_iff]
            exact Fin.ext_iff.symm⟩
        (fun rk hrk sacc t ⟨hacc, htfr, hwt, htmod, hcomp_lt, hconn⟩ _ => by
          let i0 : Fin e := p.symm ⟨rk, hrk⟩
          obtain ⟨u, v, hui0, hu_orig, hv_orig⟩ := hends i0
          obtain ⟨hprefE_step, -, hprefM_eq, hprefM_ins⟩ := kruskal_pref_step ends p hrk hui0
          dsimp only at hprefE_step hprefM_eq hprefM_ins
          refine (dtKruskalEdgeBody_step_framed (sacc := sacc) hwt htfr htmod hca hoa heu hev
            hco hcu hcv hrk (hord rk hrk) i0.isLt hu_orig u.isLt hv_orig v.isLt).mono le_rfl
            fun res t' ⟨hres, hfr, hwf', hmod', harr⟩ => ?_
          refine ⟨?_, hfr, hwf', hmod', fun x hx => by grind, fun x y => ?_⟩
          · rw [hres]
            dsimp only [prefM]
            by_cases hcu_cv : t.mem (compArr + u.val) = t.mem (compArr + v.val)
            · simp only [prefM, hcu_cv, ↓reduceIte, hprefM_eq ((hconn u v).mp hcu_cv), hacc]
            · simp only [prefM, hcu_cv, ↓reduceIte, hprefM_ins (mt (hconn u v).mpr hcu_cv), hacc,
                maskOfFinset_insert_eq_or]
          · dsimp only [prefE]
            rw [harr x.val x.isLt, harr y.val y.isLt, hprefE_step]
            exact joins_insert_of_merge (c := fun z : Fin r0 => t.mem (compArr + z.val)) hconn
              hui0 x y)
        fun _ _ h _ => ⟨by simpa [prefM] using h.1, h.2.1, h.2.2.1⟩).mono
    (by rw [Nat.mul_comm]) fun _ _ h => h

private theorem realizes_dtKruskalMaskProg_raw : Realizes .exact
    dtKruskalMaskProg dtKruskalProgArgsWords WordEncoding.encode
    (fun w d s =>
      let s1 := (Memory.spec 0).clientState s (forRangeProg dtInitIdBody d.compArr d.r0)
      forRangeFoldSafe dtKruskalEdgeBody dtKruskalEdgeBodySafe w
        ⟨d.r0, d.edgeU, d.edgeV, d.orderArr, d.compArr⟩ d.e 0 s1)
    (fun _ _ => 0) := by
  unfold dtKruskalMaskProg
  realize [realizes_dtInitIdLoop, realizes_dtKruskalEdgeLoop]
  exact h

private theorem dtKruskalMaskProg_safe_raw_aux {w r0 e edgeU edgeV orderArr compArr : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (h2 : Fits w 2)
    (hr0_fit : Fits w (r0 + 1)) (h2e_fit : Fits w (2 ^ e))
    (hca : compArr + r0 ≤ s.frontier) (hoa : orderArr + e ≤ s.frontier)
    (heu : edgeU + e ≤ s.frontier) (hev : edgeV + e ≤ s.frontier)
    (hco : compArr + r0 ≤ orderArr ∨ orderArr + e ≤ compArr)
    (hcu : compArr + r0 ≤ edgeU ∨ edgeU + e ≤ compArr)
    (hcv : compArr + r0 ≤ edgeV ∨ edgeV + e ≤ compArr)
    (hord : ∀ rk < e, s.mem (orderArr + rk) < e)
    (hends : ∀ i < e, s.mem (edgeU + i) < r0 ∧ s.mem (edgeV + i) < r0) :
    let s1 := (Memory.spec 0).clientState s (forRangeProg dtInitIdBody compArr r0)
    forRangeFoldSafe dtKruskalEdgeBody dtKruskalEdgeBodySafe w
      ⟨r0, edgeU, edgeV, orderArr, compArr⟩ e 0 s1 := by
  let S : Set ℕ := Set.Ico compArr (compArr + r0)
  obtain ⟨_, s1, -, hs1_def, -, hmod1, hfr1, hwf1, _⟩ :=
    (dtKruskalMaskProg_init_spec hwf hr0_fit hca).exists_eq
  dsimp only
  rw [hs1_def]
  let kEnv : DTKruskalEnv := ⟨r0, edgeU, edgeV, orderArr, compArr⟩
  let kInv (_rk sacc : ℕ) (t : Memory.State) : Prop :=
    sacc < 2 ^ e ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    (∀ a < s.frontier, a ∉ S → t.mem a = s.mem a)
  exact (forRangeFoldProg_framed (body := dtKruskalEdgeBody) (bodySafe := dtKruskalEdgeBodySafe)
    (env := kEnv) (n := e) (init := 0) (c := 5 + 2 * r0) (S := S) (Q := kInv e) kInv
    ⟨Nat.two_pow_pos e, hfr1, hwf1, fun a ha haS => hmod1.mem_eq_of_not_mem ha haS⟩
    (fun rk hrk sacc t ⟨hacc_lt, htfr, hwt, htmod⟩ _ => by
      let idx := s.mem (orderArr + rk)
      have hidx_eq : t.mem (orderArr + rk) = idx := mem_eq_of_disj_Ico htmod hoa hrk hco
      have hidx_lt : idx < e := hord rk hrk
      have hmsf_lt : sacc ||| (1 <<< idx) < 2 ^ e := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.or_lt_two_pow hacc_lt (Nat.pow_lt_pow_right (by decide) hidx_lt)
      refine ⟨⟨h2, ?_⟩,
        (dtKruskalEdgeBody_step_framed (sacc := sacc) hwt htfr htmod hca hoa heu hev hco hcu
          hcv hrk rfl hidx_lt rfl (hends idx hidx_lt).1 rfl (hends idx hidx_lt).2).mono le_rfl
          fun res t' ⟨hres, hfr, hwf', hmod', _⟩ => ⟨by grind, hfr, hwf', hmod'⟩⟩
      dsimp only [dtKruskalEdgeBodySafe, kEnv]
      rw [hidx_eq]
      exact h2e_fit.of_le hmsf_lt.le)
    fun _ _ h _ => h).1

/-- `dtKruskalMaskProg` is uniformly realized with `work = 0`. -/
theorem realizes_dtKruskalMaskProg : Realizes .exact
    dtKruskalMaskProg dtKruskalProgArgsWords WordEncoding.encode
    dtKruskalMaskProgSafe (fun _ _ => 0) :=
  realizes_dtKruskalMaskProg_raw.consequence
    (fun _ _ _ _ hwf ⟨h2, hr0, _, h2e, hca, hoa, heu, hev, hco, hcu, hcv, hord, hends⟩ =>
      dtKruskalMaskProg_safe_raw_aux hwf h2 hr0 h2e hca hoa heu hev hco hcu hcv hord hends)
    fun _ _ => le_rfl

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
