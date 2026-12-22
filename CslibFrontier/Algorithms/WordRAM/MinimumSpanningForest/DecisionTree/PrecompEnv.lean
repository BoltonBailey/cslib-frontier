/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing

/-!
# Workspace Environments, Permutation Coding, and Entry Invariants for DT Precomputation

Defines the word-encoded workspace buffer records (`DTPrecompBufA`, `DTPrecompBufB`,
`DTPrecompBufC`, `DTPrecompEnv`, `DTCheckPermEnv`, `DTSkelEnv`), base-`e` permutation coding
(`permCode`, `CodeIsPerm`, `permOfCode`), contiguous scratch layout invariants (`DTEnvLayout`,
`mkDTPrecompEnv`), and per-mask table/input invariants (`DTMaskEntryValid`, `DTMaskIn`) shared
between `DecisionTree.PrecompEval`, `DecisionTree.PrecompMaskSearch`, and
`DecisionTree.PrecompSearch` ([PettieRamachandran2002], Section 4.1 and Section 5.1).

## Main definitions

* `DTPrecompBufA`, `DTPrecompBufB`, `DTPrecompBufC`, `DTPrecompEnv`, `DTCheckPermEnv`,
  `DTSkelEnv`, `mkDTPrecompEnv`: word-encoded workspace handles and contiguous constructor.
* `permCode`, `CodeIsPerm`, `permOfCode`: base-`e` permutation coding and decoding.
* `DTEnvLayout`, `DTMaskEntryValid`, `DTMaskIn`: scratch-workspace disjointness and per-mask
  table/input invariants.

## Main results

* `dtEnvLayout_mkDTPrecompEnv`: establishes `DTEnvLayout` for `mkDTPrecompEnv`.
* `dtMaskEntryValid_preserve`, `dtMaskEntryValid_empty_leaf`, `dtMaskIn_of_modifies`:
  frame preservation and empty-graph witness for table and mask invariants.

## References

* [Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), pp. 16–34, 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Word-Encoded Environments and Permutation Coding -/

/-- Workspace buffer group A (table base, pair index buffers, decoded edge buffers). -/
structure DTPrecompBufA where
  /-- Base address of the top-level mask pointer table. -/
  tableBase : ℕ
  /-- Base address of `r0` pair first endpoints (`allPairs r0`). -/
  r0PairA : ℕ
  /-- Base address of `r0` pair second endpoints (`allPairs r0`). -/
  r0PairB : ℕ
  /-- Base address of decoded edge first endpoints. -/
  edgeU : ℕ
  /-- Base address of decoded edge second endpoints. -/
  edgeV : ℕ
  /-- Base address of decoded edge pair indices. -/
  edgePair : ℕ
  deriving DecidableEq

/-- Six-word encoding of `DTPrecompBufA`. -/
word_enc_structure dtPrecompBufAWords : DTPrecompBufA where
  tableBase : wordWords, r0PairA : wordWords, r0PairB : wordWords,
  edgeU : wordWords, edgeV : wordWords, edgePair : wordWords

instance : WordEncoding DTPrecompBufA := ⟨6, dtPrecompBufAWords⟩

/-- Workspace buffer group B (per-mask pairs, leaf tables, permutation buffers). -/
structure DTPrecompBufB where
  /-- Base address of `e` pair first endpoints (`allPairs e`). -/
  allPairA : ℕ
  /-- Base address of `e` pair second endpoints (`allPairs e`). -/
  allPairB : ℕ
  /-- Base address of leaf MSF bitmask buffer (`2 ^ maxD` words). -/
  leafAns : ℕ
  /-- Base address of leaf seen-flag buffer (`2 ^ maxD` words). -/
  leafSeen : ℕ
  /-- Base address of permutation rank array (`maxE` words). -/
  rankArr : ℕ
  /-- Base address of permutation order array (`maxE` words). -/
  orderArr : ℕ
  deriving DecidableEq

/-- Six-word encoding of `DTPrecompBufB`. -/
word_enc_structure dtPrecompBufBWords : DTPrecompBufB where
  allPairA : wordWords, allPairB : wordWords, leafAns : wordWords,
  leafSeen : wordWords, rankArr : wordWords, orderArr : wordWords

instance : WordEncoding DTPrecompBufB := ⟨6, dtPrecompBufBWords⟩

/-- Workspace buffer group C (seen flags, Union-Find buffer, and power tables). -/
structure DTPrecompBufC where
  /-- Base address of permutation digit seen flags (`maxE` words). -/
  seenArr : ℕ
  /-- Base address of Union-Find component array (`r0` words). -/
  compArr : ℕ
  /-- Base address of `e ^ j` powers table (`maxE + 1` words). -/
  powEArr : ℕ
  /-- Base address of `(e.choose 2) ^ k` powers table (`2 ^ maxD` words). -/
  powSkelArr : ℕ
  deriving DecidableEq

/-- Four-word encoding of `DTPrecompBufC`. -/
word_enc_structure dtPrecompBufCWords : DTPrecompBufC where
  seenArr : wordWords, compArr : wordWords, powEArr : wordWords, powSkelArr : wordWords

instance : WordEncoding DTPrecompBufC := ⟨4, dtPrecompBufCWords⟩

/-- Global precomputation environment holding vertex bound `r0` and buffer addresses. -/
structure DTPrecompEnv where
  /-- Maximum vertex count `r0`. -/
  r0 : ℕ
  /-- Maximum edge count `r0.choose 2`. -/
  maxE : ℕ
  /-- Number of canonical graph bitmasks `2 ^ maxE`. -/
  numMasks : ℕ
  /-- Maximum tree depth `maxE.choose 2`. -/
  maxD : ℕ
  /-- Workspace buffer group A. -/
  bufA : DTPrecompBufA
  /-- Workspace buffer group B. -/
  bufB : DTPrecompBufB
  /-- Workspace buffer group C. -/
  bufC : DTPrecompBufC
  deriving DecidableEq

/-- Twenty-word encoding of `DTPrecompEnv`. -/
word_enc_structure dtPrecompEnvWords : DTPrecompEnv where
  r0 : wordWords, maxE : wordWords, numMasks : wordWords, maxD : wordWords,
  bufA : dtPrecompBufAWords, bufB : dtPrecompBufBWords, bufC : dtPrecompBufCWords

instance : WordEncoding DTPrecompEnv := ⟨20, dtPrecompEnvWords⟩

/-- Environment record for testing one candidate skeleton across all base-`e` codes. -/
structure DTCheckPermEnv where
  /-- Precomputation workspace environment. -/
  env : DTPrecompEnv
  /-- Edge count `e` of the current graph mask. -/
  e : ℕ
  /-- Candidate tree depth `d`. -/
  d : ℕ
  /-- Precomputed `2 ^ d`. -/
  pow2d : ℕ
  /-- Number of unordered edge pairs `e.choose 2`. -/
  numPairs : ℕ
  /-- Base address of precomputed permutation MSF answers. -/
  permAns : ℕ
  /-- Candidate base-`numPairs` skeleton integer. -/
  skelCode : ℕ
  deriving DecidableEq

/-- Twenty-six-word encoding of `DTCheckPermEnv`. -/
word_enc_structure dtCheckPermEnvWords : DTCheckPermEnv where
  env : dtPrecompEnvWords, e : wordWords, d : wordWords, pow2d : wordWords,
  numPairs : wordWords, permAns : wordWords, skelCode : wordWords

instance : WordEncoding DTCheckPermEnv := ⟨26, dtCheckPermEnvWords⟩

/-- Search environment for finding and writing a valid depth-`d` skeleton. -/
structure DTSkelEnv where
  /-- Precomputation workspace environment. -/
  env : DTPrecompEnv
  /-- Canonical graph bitmask under inspection. -/
  mask : ℕ
  /-- Edge count `e` of the graph mask. -/
  e : ℕ
  /-- Candidate decision-tree depth `d`. -/
  d : ℕ
  /-- Precomputed `2 ^ d`. -/
  pow2d : ℕ
  /-- Number of unordered edge pairs `e.choose 2`. -/
  numPairs : ℕ
  /-- Base address of precomputed permutation MSF answers. -/
  permAns : ℕ
  /-- Precomputed `e ^ e`. -/
  powE : ℕ
  /-- Total number of skeletons `numPairs ^ (2 ^ d - 1)`. -/
  numSkels : ℕ
  deriving DecidableEq

/-- Twenty-eight-word encoding of `DTSkelEnv`. -/
word_enc_structure dtSkelEnvWords : DTSkelEnv where
  env : dtPrecompEnvWords, mask : wordWords, e : wordWords, d : wordWords,
  pow2d : wordWords, numPairs : wordWords, permAns : wordWords,
  powE : wordWords, numSkels : wordWords

instance : WordEncoding DTSkelEnv := ⟨28, dtSkelEnvWords⟩

/-- Base-`e` radix encoding of an edge permutation `p : Equiv.Perm (Fin e)`. -/
def permCode {e : ℕ} (p : Equiv.Perm (Fin e)) : ℕ :=
  BitString.packRadix e e (fun i => if h : i < e then (p ⟨i, h⟩).val else 0)

/-- Every encoded permutation fits below `e ^ e`. -/
theorem permCode_lt {e : ℕ} (p : Equiv.Perm (Fin e)) : permCode p < e ^ e :=
  BitString.packRadix_lt _ fun j hj => by simpa only [dite_eq_left hj] using (p ⟨j, hj⟩).isLt

private theorem permCode_digit {e : ℕ} (p : Equiv.Perm (Fin e)) {i : ℕ} (hi : i < e) :
    (permCode p / e ^ i) % e = (p ⟨i, hi⟩).val := by
  have h := BitString.packRadix_field
    (fun j => if hj : j < e then (p ⟨j, hj⟩).val else 0)
    (fun j hj => by simpa only [dite_eq_left hj] using (p ⟨j, hj⟩).isLt) hi
  simpa only [permCode, dite_eq_left hi] using h

/-- Predicate characterizing base-`e` integers whose `e` digits are pairwise distinct. -/
@[expose] def CodeIsPerm (e code : ℕ) : Prop :=
  ∀ j₁ < e, ∀ j₂ < e, j₁ ≠ j₂ → (code / e ^ j₁) % e ≠ (code / e ^ j₂) % e

/-- Decode a valid base-`e` permutation integer `code` into `Equiv.Perm (Fin e)`. -/
@[expose] noncomputable def permOfCode {e : ℕ} (he : 1 ≤ e) (code : ℕ)
    (hcp : CodeIsPerm e code) : Equiv.Perm (Fin e) :=
  let f : Fin e → Fin e := fun i => ⟨(code / e ^ i.val) % e, Nat.mod_lt _ he⟩
  have hinj : Function.Injective f := fun i₁ i₂ h =>
    Classical.byContradiction fun hne =>
      hcp i₁.val i₁.isLt i₂.val i₂.isLt (fun h12 => hne (Fin.ext h12)) (congrArg Fin.val h)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

/-- Underlying `Nat` digit at index `i` of `permOfCode he code hcp`. -/
@[scoped grind =]
theorem permOfCode_apply_val {e : ℕ} (he : 1 ≤ e) (code : ℕ)
    (hcp : CodeIsPerm e code) (i : Fin e) :
    (permOfCode he code hcp i).val = (code / e ^ i.val) % e := rfl

/-- `permCode p` satisfies `CodeIsPerm e`. -/
theorem codeIsPerm_permCode {e : ℕ} (p : Equiv.Perm (Fin e)) :
    CodeIsPerm e (permCode p) := fun j₁ hj₁ j₂ hj₂ hne h => by
  rw [permCode_digit p hj₁, permCode_digit p hj₂] at h
  exact hne (congrArg Fin.val (p.injective (Fin.ext h)))

/-- Decoding `permCode p` via `permOfCode` recovers `p`. -/
@[scoped grind =]
theorem permOfCode_permCode {e : ℕ} (he : 1 ≤ e) (p : Equiv.Perm (Fin e)) :
    permOfCode he (permCode p) (codeIsPerm_permCode p) = p := by
  ext ⟨i, hi⟩
  rw [permOfCode_apply_val, permCode_digit p hi]

/-- Self-power upper bounds `e ≤ e ^ e`, `e.choose 2 ≤ e ^ e`, and `e * (e - 1) ≤ e ^ e`
for `2 ≤ e`. -/
theorem dtPow_le_self_bounds {e : ℕ} (he : 2 ≤ e) :
    e ≤ e ^ e ∧ e.choose 2 ≤ e ^ e ∧ e * (e - 1) ≤ e ^ e := by
  have hmul : e * (e - 1) ≤ e ^ e := by
    calc e * (e - 1) ≤ e * e := Nat.mul_le_mul_left e (Nat.sub_le e 1)
      _ = e ^ 2 := (sq e).symm
      _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) he
  exact ⟨Nat.le_self_pow (by omega) e,
    Nat.choose_two_right e ▸ (Nat.div_le_self _ 2).trans hmul, hmul⟩

/-! ## Section 2: Contiguous Layout Invariant and Per-Mask Predicates -/

/-- Exact contiguous scratch-workspace layout invariant for `env` ending at `wsEnd`. -/
@[expose, scoped grind =] def DTEnvLayout (env : DTPrecompEnv) (wsEnd : ℕ) : Prop :=
  2 ≤ env.r0 ∧ env.maxE = env.r0.choose 2 ∧ env.numMasks = 2 ^ env.maxE ∧
  env.maxD = env.maxE.choose 2 ∧ env.bufA.tableBase + env.numMasks ≤ env.bufA.r0PairA ∧
  env.bufA.r0PairB = env.bufA.r0PairA + env.maxE ∧
  env.bufA.edgeU = env.bufA.r0PairB + env.maxE ∧
  env.bufA.edgeV = env.bufA.edgeU + env.maxE ∧
  env.bufA.edgePair = env.bufA.edgeV + env.maxE ∧
  env.bufB.allPairA = env.bufA.edgePair + env.maxE ∧
  env.bufB.allPairB = env.bufB.allPairA + env.maxD ∧
  env.bufB.leafAns = env.bufB.allPairB + env.maxD ∧
  env.bufB.leafSeen = env.bufB.leafAns + 2 ^ env.maxD ∧
  env.bufB.rankArr = env.bufB.leafSeen + 2 ^ env.maxD ∧
  env.bufB.orderArr = env.bufB.rankArr + env.maxE ∧
  env.bufC.seenArr = env.bufB.orderArr + env.maxE ∧
  env.bufC.compArr = env.bufC.seenArr + env.maxE ∧
  env.bufC.powEArr = env.bufC.compArr + env.r0 ∧
  env.bufC.powSkelArr = env.bufC.powEArr + (env.maxE + 1) ∧
  env.bufC.powSkelArr + 2 ^ env.maxD ≤ wsEnd

/-- Standard contiguous `DTPrecompEnv` layout starting the lookup table at `tableBase` and the
scratch workspace at `b` with dimensions `(r0, maxE, numMasks, maxD, maxLeaves)`. -/
@[expose, scoped grind =] def mkDTPrecompEnv
    (r0 maxE numMasks maxD maxLeaves tableBase b : ℕ) : DTPrecompEnv :=
  let bufA : DTPrecompBufA :=
    ⟨tableBase, b, b + maxE, b + 2 * maxE, b + 3 * maxE, b + 4 * maxE⟩
  let bufB : DTPrecompBufB :=
    ⟨b + 5 * maxE, b + 5 * maxE + maxD, b + 5 * maxE + 2 * maxD,
      b + 5 * maxE + 2 * maxD + maxLeaves, b + 5 * maxE + 2 * maxD + 2 * maxLeaves,
      b + 6 * maxE + 2 * maxD + 2 * maxLeaves⟩
  let bufC : DTPrecompBufC :=
    ⟨b + 7 * maxE + 2 * maxD + 2 * maxLeaves, b + 8 * maxE + 2 * maxD + 2 * maxLeaves,
      b + 8 * maxE + 2 * maxD + 2 * maxLeaves + r0,
      b + 9 * maxE + 2 * maxD + 2 * maxLeaves + r0 + 1⟩
  ⟨r0, maxE, numMasks, maxD, bufA, bufB, bufC⟩

/-- `mkDTPrecompEnv` satisfies `DTEnvLayout` for the standard workspace size. -/
theorem dtEnvLayout_mkDTPrecompEnv {r0 tableBase : ℕ} (hr2 : 2 ≤ r0) :
    let maxE := r0.choose 2
    let numMasks := 2 ^ maxE
    let maxD := maxE.choose 2
    let maxLeaves := 2 ^ maxD
    let wsSz := 9 * maxE + 2 * maxD + 3 * maxLeaves + r0 + 1
    DTEnvLayout (mkDTPrecompEnv r0 maxE numMasks maxD maxLeaves tableBase (tableBase + numMasks))
      (tableBase + numMasks + wsSz) := by
  grind

/-- Lower bound `2 ≤ env.r0` extracted from `DTEnvLayout`. -/
theorem DTEnvLayout.r0_ge {env : DTPrecompEnv} {wsEnd : ℕ}
    (h : DTEnvLayout env wsEnd) : 2 ≤ env.r0 := h.1

/-- Address ordering and non-overlap bounds for `bufA` edge arrays in `DTEnvLayout`. -/
theorem DTEnvLayout.edges_bounds {env : DTPrecompEnv} {wsEnd : ℕ}
    (h : DTEnvLayout env wsEnd) :
    env.bufA.tableBase + env.numMasks ≤ env.bufA.r0PairA ∧
    env.bufA.r0PairA + env.maxE ≤ env.bufA.r0PairB ∧
    env.bufA.r0PairB + env.maxE ≤ env.bufA.edgeU ∧
    env.bufA.edgeU + env.maxE ≤ env.bufA.edgeV ∧
    env.bufA.edgeV + env.maxE ≤ env.bufA.edgePair ∧
    env.bufA.edgePair + env.maxE ≤ env.bufB.allPairA ∧
    env.bufA.edgePair + env.maxE ≤ env.bufC.powEArr ∧
    env.bufA.edgePair + env.maxE ≤ env.bufB.leafSeen ∧
    env.bufA.edgePair + env.maxE ≤ wsEnd ∧
    env.bufA.r0PairB + env.maxE ≤ env.bufC.powEArr := by
  grind

/-- Address ordering and non-overlap bounds for `bufB` and table regions in `DTEnvLayout`. -/
theorem DTEnvLayout.buf_bounds {env : DTPrecompEnv} {wsEnd : ℕ}
    (h : DTEnvLayout env wsEnd) :
    1 ≤ 2 ^ env.maxD ∧ 1 ≤ 2 ^ env.maxE ∧
    env.bufA.tableBase + env.numMasks ≤ env.bufB.allPairA ∧
    env.bufA.tableBase + env.numMasks ≤ env.bufB.leafSeen ∧
    env.bufA.tableBase + env.numMasks ≤ env.bufC.powEArr ∧
    env.bufA.tableBase + env.numMasks ≤ wsEnd ∧
    env.bufB.allPairA + env.maxD ≤ env.bufB.allPairB ∧
    env.bufB.allPairB + env.maxD ≤ env.bufB.leafAns ∧
    env.bufB.allPairB + env.maxD ≤ env.bufB.leafSeen ∧
    env.bufB.allPairB + env.maxD ≤ env.bufC.powEArr ∧
    env.bufB.allPairB + env.maxD ≤ env.bufC.powSkelArr ∧
    env.bufB.allPairB + env.maxD ≤ wsEnd ∧
    env.bufB.leafAns + 2 ^ env.maxD ≤ env.bufB.leafSeen ∧
    env.bufB.leafSeen + 2 ^ env.maxD ≤ env.bufB.rankArr ∧
    env.bufB.leafSeen + 2 ^ env.maxD ≤ env.bufC.powEArr ∧
    env.bufB.leafSeen + 2 ^ env.maxD ≤ env.bufC.powSkelArr ∧
    env.bufB.leafSeen + 2 ^ env.maxD ≤ wsEnd := by
  refine ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, ?_⟩
  grind

/-- Address ordering and non-overlap bounds for `bufC` scratch arrays in `DTEnvLayout`. -/
theorem DTEnvLayout.work_bounds {env : DTPrecompEnv} {wsEnd : ℕ}
    (h : DTEnvLayout env wsEnd) :
    env.bufB.rankArr + env.maxE ≤ env.bufB.orderArr ∧
    env.bufB.orderArr + env.maxE ≤ env.bufC.seenArr ∧
    env.bufC.seenArr + env.maxE ≤ env.bufC.compArr ∧
    env.bufC.compArr + env.r0 ≤ env.bufC.powEArr ∧
    env.bufC.powEArr + (env.maxE + 1) ≤ env.bufC.powSkelArr ∧
    env.bufC.powSkelArr + 2 ^ env.maxD ≤ wsEnd ∧
    env.bufC.powEArr + (env.maxE + 1) ≤ wsEnd ∧
    env.bufB.leafAns + 2 ^ env.maxD ≤ env.bufC.powSkelArr ∧
    env.bufA.edgeU ≤ env.bufB.allPairA ∧
    env.bufA.edgePair + env.maxE ≤ env.bufB.leafAns ∧
    env.bufB.allPairB + env.maxD ≤ env.bufB.rankArr := by
  grind

/-- Per-mask table-entry correctness and frontier-bounds invariant at depth `d`. -/
@[expose] def DTMaskEntryValid (r0 tableBase mask d : ℕ) (s : Memory.State) : Prop :=
  let entryPtr := s.mem (tableBase + mask)
  let pairs := maskEdgePairs r0 mask
  let e := pairs.length
  let intBase := entryPtr + 2 + e
  let leafBase := intBase + 2 * (2 ^ d - 1)
  s.mem entryPtr = e ∧ s.mem (entryPtr + 1) = d ∧
  (∀ j (hj : j < e),
    s.mem (entryPtr + 2 + j) = Nat.pairIdx (pairs[j]).1.val (pairs[j]).2.val) ∧
  (∃ T : MSFDT e, T.IsComplete d ∧ T.Correct (endsOfMask r0 mask) ∧
    HoldsCompleteTree d intBase leafBase d 1 s.mem T) ∧
  entryPtr + 2 + e + 2 * (2 ^ d - 1) + 2 ^ d ≤ s.frontier

/-- Preserves `DTMaskEntryValid` when the entry pointer and memory block `[entryPtr, frontier)`
remain unchanged. -/
theorem dtMaskEntryValid_preserve {r0 tableBase mask d : ℕ} {s₁ s₂ : Memory.State}
    (hv : DTMaskEntryValid r0 tableBase mask d s₁) (hfr : s₁.frontier ≤ s₂.frontier)
    (hptr : s₂.mem (tableBase + mask) = s₁.mem (tableBase + mask))
    (hent : ∀ a, s₁.mem (tableBase + mask) ≤ a → a < s₁.frontier → s₂.mem a = s₁.mem a) :
    DTMaskEntryValid r0 tableBase mask d s₂ := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rcases hv with ⟨he, hd, hep, ⟨T, hc, hcor, hh⟩, hbd⟩
  dsimp only [DTMaskEntryValid] at hbd ⊢
  rw [hptr]
  refine ⟨by grind, by grind, fun j hj => by grind,
    ⟨T, hc, hcor, HoldsCompleteTree.congr (fun k _ _ => by grind) (fun l _ _ => by grind)
      le_rfl le_rfl (by simp) hh⟩, by omega⟩

/-- Depth-`0` empty-leaf decision-tree witness whenever `maskEdgePairs r0 mask` is empty and
`mem (ep + 2) = 0`. -/
theorem dtMaskEntryValid_empty_leaf {r0 mask ep : ℕ} {mem : ℕ → ℕ}
    (hlen0 : (maskEdgePairs r0 mask).length = 0) (hleaf : mem (ep + 2) = 0) :
    ∃ T : MSFDT (maskEdgePairs r0 mask).length, T.IsComplete 0 ∧ T.Correct (endsOfMask r0 mask) ∧
      HoldsCompleteTree 0 (ep + 2 + (maskEdgePairs r0 mask).length)
        (ep + 2 + (maskEdgePairs r0 mask).length + 2 * (2 ^ 0 - 1)) 0 1 mem T :=
  ⟨.leaf ∅, MSFTree.isComplete_leaf,
    (MSFDT.correct_iff _ _).mpr fun _ => by
      ext x
      exact absurd (x.isLt.trans_eq hlen0) (Nat.not_lt_zero _),
    holdsCompleteTree_leaf.mpr ⟨le_rfl, by decide, by
      simp only [hlen0, Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero, hleaf,
        maskOfFinset, Finset.sum_empty]⟩⟩

/-- Per-mask precomputed input invariant holding `e`-powers, pair tables, edge indices, and
the `e ^ e` permutation MSF table in `permAns`. -/
@[expose] def DTMaskIn (env : DTPrecompEnv) {mask e : ℕ}
    (he_eq : e = (maskEdgePairs env.r0 mask).length) (permAns : ℕ) (he1 : 1 ≤ e)
    (s : Memory.State) : Prop :=
  (∀ j ≤ e, s.mem (env.bufC.powEArr + j) = e ^ j) ∧
  HoldsAllPairs e env.bufB.allPairA env.bufB.allPairB s.mem ∧
  (∀ j (hj : j < (maskEdgePairs env.r0 mask).length),
    s.mem (env.bufA.edgePair + j) =
      Nat.pairIdx (maskEdgePairs env.r0 mask)[j].1.val (maskEdgePairs env.r0 mask)[j].2.val) ∧
  (∀ code < e ^ e,
    (s.mem (permAns + code) = 0 ↔ ¬CodeIsPerm e code) ∧
    ∀ hcp : CodeIsPerm e code,
      let p := permOfCode he1 code hcp
      let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
      let p' : Equiv.Perm (Fin (maskEdgePairs env.r0 mask).length) := σ.symm.trans (p.trans σ)
      s.mem (permAns + code) =
        maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ) + 1)

/-- Frame preservation for `DTMaskIn` across any `Memory.Modifies S` disjoint from the mask's
read-only tables. -/
theorem dtMaskIn_of_modifies {env : DTPrecompEnv} {mask e permAns : ℕ}
    {he_eq : e = (maskEdgePairs env.r0 mask).length} {he1 : 1 ≤ e}
    {S : Set ℕ} {s₁ s₂ : Memory.State} (hm : DTMaskIn env he_eq permAns he1 s₁)
    (hmod : Memory.Modifies S s₁ s₂)
    (hpe_f : env.bufC.powEArr + (e + 1) ≤ s₁.frontier)
    (hpa_f : env.bufB.allPairA + e.choose 2 ≤ s₁.frontier)
    (hpb_f : env.bufB.allPairB + e.choose 2 ≤ s₁.frontier)
    (hep_f : env.bufA.edgePair + e ≤ s₁.frontier)
    (hpm_f : permAns + e ^ e ≤ s₁.frontier)
    (hdisj : ∀ a,
      ((env.bufC.powEArr ≤ a ∧ a < env.bufC.powEArr + (e + 1)) ∨
       (env.bufB.allPairA ≤ a ∧ a < env.bufB.allPairA + e.choose 2) ∨
       (env.bufB.allPairB ≤ a ∧ a < env.bufB.allPairB + e.choose 2) ∨
       (env.bufA.edgePair ≤ a ∧ a < env.bufA.edgePair + e) ∨
       (permAns ≤ a ∧ a < permAns + e ^ e)) → a ∉ S) :
    DTMaskIn env he_eq permAns he1 s₂ :=
  ⟨fun j hj => (hmod.mem_eq_of_not_mem (by omega) (hdisj _ (by grind))).trans (hm.1 j hj),
   fun pk hpk => ⟨(hmod.mem_eq_of_not_mem (by omega) (hdisj _ (by grind))).trans (hm.2.1 pk hpk).1,
     (hmod.mem_eq_of_not_mem (by omega) (hdisj _ (by grind))).trans (hm.2.1 pk hpk).2⟩,
   fun j hj => (hmod.mem_eq_of_not_mem (by grind) (hdisj _ (by grind))).trans (hm.2.2.1 j hj),
   fun code hc => by
     rw [hmod.mem_eq_of_not_mem (by omega) (hdisj _ (by grind))]
     exact hm.2.2.2 code hc⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
