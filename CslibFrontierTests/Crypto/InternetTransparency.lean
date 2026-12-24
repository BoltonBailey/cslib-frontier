/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.Transparency.CT
import CslibFrontier.Crypto.Protocols.Transparency.KeyTransparency
import CslibFrontier.Crypto.Protocols.Transparency.SCITTSecurity
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Concrete Vectors, Defensive Counterexample, and Non-Vacuity Tests for Internet Transparency

This test module exercises all three protocols in `CslibFrontier.Crypto.Protocols.Transparency`
through ordinary public imports (zero `import all`, zero `native_decide`):
1. **RFC 9162 CT v2 (`SUBPROOF`)**: kernel-checked `decide` vectors for `consistencySubproof`,
   `consistencyProof`, `verifyConsistency`, append-only transitivity, boundary rejections, and
   explicit collision extraction (`extractTransitivityCollision`,
   `extractLeafEquivocationCollision`).
2. **RFC 9942 SCITT MMR receipts**: kernel-checked `decide` vectors for `mmrPeaks` heights
   (`n = 0..8`), `mmrInclusionReceipt`/`verifyMMRInclusion`, `mmrConsistencyReceipt`/
   `verifyMMRConsistency`, boundary rejections, explicit collision extraction
   (`extractMMRBagCollision`, `extractMMRInclusionCollision`, `extractMMRConsistencyCollision`),
   and an executable witness of the **unequal-height MMR peak-bagging trap**
   (`unsafeBagPeaks` equivocation contrasted with safe `mmrBagPeaks`).
3. **IETF Key Transparency (`draft-ietf-keytrans-protocol`)**: kernel-checked `decide` vectors for
   depth-4 sparse prefix-tree inclusion and non-inclusion proofs, multi-epoch
   `ktBuildLookupReceipt`/`ktVerifyLookup`, boundary rejections, and explicit collision extraction
   (`extractPrefixCollision`, `extractKTEquivocationCollision`).
4. **Joint satisfiability and necessity witnesses**: a concrete joint instantiation theorem firing
   all five asymptotic security reductions simultaneously, paired with strict-PPT refutation
   witnesses proving that omitting collision resistance breaks every security property and omitting
   VRF uniqueness breaks `KTDirectoryBinding` even under an injective hash.
-/

namespace CslibFrontierTests.Crypto.InternetTransparency

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TLog Cslib.Crypto.Protocols.Transparency
open Cslib.Probability Turing.MultiTapeTM

/-! ### Deterministic test hashes -/

/-- Fixed 3-byte prime-modulus polynomial hash on byte lists (fast in kernel `decide +kernel` and
free of mod-256 nilpotency). -/
private def testHash (xs : List UInt8) : List UInt8 :=
  [UInt8.ofNat (xs.foldl (fun a b => (a * 131 + b.toNat + 1) % 251) 17),
   UInt8.ofNat (xs.foldl (fun a b => (a * 137 + b.toNat + 7) % 241) 43),
   UInt8.ofNat (xs.foldl (fun a b => (a * 149 + b.toNat + 13) % 239) 71)]

/-- Constant 1-byte colliding hash (used for collision-extraction and refutation witnesses). -/
private def constByteHash (_ : List UInt8) : List UInt8 := [0x42]

private theorem constByteHash_pairInj : DigestPairInjective constByteHash id :=
  DigestPairInjective.of_fixed_length Function.injective_id ⟨1, fun _ => rfl⟩

private abbrev sampleLeaves : List (List UInt8) :=
  [[0x01], [0x02], [0x03], [0x04], [0x05], [0x06], [0x07], [0x08]]

private abbrev sampleLeaves7 : List (List UInt8) := sampleLeaves.take 7

/-! ### 1. RFC 9162 CT v2 `SUBPROOF`, transitivity, and collision-extraction vectors -/

example :
    consistencySubproof testHash id 0 sampleLeaves7 true = [] ∧
    consistencySubproof testHash id 7 sampleLeaves7 true = [] ∧
    consistencySubproof testHash id 7 sampleLeaves7 false = [mth testHash id sampleLeaves7] ∧
    verifyConsistency testHash id 1 4 (mth testHash id (sampleLeaves.take 1))
      (mth testHash id (sampleLeaves.take 4))
      (consistencyProof testHash id (sampleLeaves.take 4) 1) = true ∧
    verifyConsistency testHash id 2 5 (mth testHash id (sampleLeaves.take 2))
      (mth testHash id (sampleLeaves.take 5))
      (consistencyProof testHash id (sampleLeaves.take 5) 2) = true ∧
    verifyConsistency testHash id 3 7 (mth testHash id (sampleLeaves.take 3))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3) = true ∧
    verifyConsistency testHash id 4 7 (mth testHash id (sampleLeaves.take 4))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 4) = true ∧
    verifyConsistency testHash id 5 7 (mth testHash id (sampleLeaves.take 5))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 5) = true ∧
    -- Transitivity chain (2 → 5 → 7)
    verifyConsistency testHash id 2 7 (mth testHash id (sampleLeaves.take 2))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 2) = true ∧
    -- Boundary rejections: zero size, reversed sizes, corrupted proof, tampered root
    verifyConsistency testHash id 0 4 (mth testHash id []) (mth testHash id (sampleLeaves.take 4))
      [] = false ∧
    verifyConsistency testHash id 5 2 (mth testHash id (sampleLeaves.take 5))
      (mth testHash id (sampleLeaves.take 2)) [] = false ∧
    verifyConsistency testHash id 3 7 (mth testHash id (sampleLeaves.take 3))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3).tail = false ∧
    verifyConsistency testHash id 3 7 [0x00, 0x00, 0x00] (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3) = false := by
  decide +kernel

-- Concrete RFC 9162 transitivity and leaf-equivocation collision extraction under `constByteHash`.
example :
    ∃ u v, extractTransitivityCollision constByteHash id
        [[0x01]] [[0x01], [0x02]] [[0x99], [0x02], [0x03]] [[0x42]] [[0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractTransitivityCollision_spec constByteHash_pairInj (by decide) (by decide) (by decide)

example :
    ∃ u v, extractLeafEquivocationCollision constByteHash id
        [[0x01]] [[0x02]] 0 [0x01] [0x02] [] [] [] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractLeafEquivocationCollision_spec constByteHash_pairInj (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 2. RFC 9942 SCITT MMR peaks, receipts, peak-bagging trap, and collision extraction -/

example :
    (mmrPeaks testHash id (sampleLeaves.take 0)).map MMRPeak.height = [] ∧
    (mmrPeaks testHash id (sampleLeaves.take 1)).map MMRPeak.height = [0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 2)).map MMRPeak.height = [1] ∧
    (mmrPeaks testHash id (sampleLeaves.take 3)).map MMRPeak.height = [1, 0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 4)).map MMRPeak.height = [2] ∧
    (mmrPeaks testHash id (sampleLeaves.take 5)).map MMRPeak.height = [2, 0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 6)).map MMRPeak.height = [2, 1] ∧
    (mmrPeaks testHash id (sampleLeaves.take 7)).map MMRPeak.height = [2, 1, 0] ∧
    (mmrPeaks testHash id sampleLeaves).map MMRPeak.height = [3] := by
  decide

example :
    (List.range 7).all (fun i =>
      verifyMMRInclusion testHash id i 7 (sampleLeaves7.getD i [])
        (mmrInclusionReceipt testHash id sampleLeaves7 i)
        (mmrRoot testHash id sampleLeaves7)) = true ∧
    -- Boundary rejections on SCITT MMR inclusion
    verifyMMRInclusion testHash id 2 7 [0xff]
      (mmrInclusionReceipt testHash id sampleLeaves7 2)
      (mmrRoot testHash id sampleLeaves7) = false ∧
    verifyMMRInclusion testHash id 2 6 [0x03]
      (mmrInclusionReceipt testHash id sampleLeaves7 2)
      (mmrRoot testHash id sampleLeaves7) = false ∧
    verifyMMRInclusion testHash id 2 7 [0x03]
      (mmrInclusionReceipt testHash id sampleLeaves7 2) [0x00, 0x00, 0x00] = false ∧
    -- SCITT MMR consistency completeness for (3 → 7), (4 → 7), (5 → 8)
    verifyMMRConsistency testHash id 3 7 (mmrRoot testHash id (sampleLeaves.take 3))
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = true ∧
    verifyMMRConsistency testHash id 4 7 (mmrRoot testHash id (sampleLeaves.take 4))
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 4) sampleLeaves7) = true ∧
    verifyMMRConsistency testHash id 5 8 (mmrRoot testHash id (sampleLeaves.take 5))
      (mmrRoot testHash id sampleLeaves)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 5) sampleLeaves) = true ∧
    -- Boundary rejections on SCITT MMR consistency
    verifyMMRConsistency testHash id 7 3 (mmrRoot testHash id sampleLeaves7)
      (mmrRoot testHash id (sampleLeaves.take 3))
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = false ∧
    verifyMMRConsistency testHash id 3 7 (mmrRoot testHash id [[0x99], [0x02], [0x03]])
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = false := by
  decide +kernel

-- Executable witness of the unequal-height MMR peak-bagging trap vs safe domain/height bagging.
example :
    let pL := nodeHash testHash id (leafHash testHash [0x01]) (leafHash testHash [0x02])
    let pR := nodeHash testHash id (leafHash testHash [0x03]) (leafHash testHash [0x04])
    let R := nodeHash testHash id pL pR
    let peaks4 : List (MMRPeak (List UInt8)) := [⟨2, R⟩]
    let peaks3 : List (MMRPeak (List UInt8)) := [⟨1, pL⟩, ⟨0, pR⟩]
    unsafeBagPeaks testHash id peaks4 = R ∧
    unsafeBagPeaks testHash id peaks3 = R ∧
    unsafeVerifyMMRInclusion testHash id 0 4 [0x01] ⟨0, [leafHash testHash [0x02], pR], peaks4⟩ R =
      true ∧
    unsafeVerifyMMRInclusion testHash id 0 3 [0x01] ⟨0, [leafHash testHash [0x02]], peaks3⟩ R =
      true ∧
    -- Safe height- and domain-separated bagging strictly distinguishes the two peak forests!
    mmrBagPeaks testHash id peaks4 ≠ mmrBagPeaks testHash id peaks3 := by
  decide +kernel

-- Concrete SCITT MMR collision extraction witnesses under `constByteHash`.
example :
    (match extractMMRBagCollision constByteHash id [⟨0, [0x42]⟩] [⟨1, [0x42]⟩] with
      | some (u, v) => decide (u ≠ v ∧ constByteHash u = constByteHash v)
      | none => false) = true := by
  decide

example :
    ∃ u v, extractMMRInclusionCollision constByteHash id [[0x01], [0x02]] 0 [0x99]
        (mmrInclusionReceipt constByteHash id [[0x01], [0x02]] 0) = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractMMRInclusionCollision_spec constByteHash_pairInj (by decide) (by decide) (by decide)

example :
    ∃ u v, extractMMRConsistencyCollision constByteHash id [[0x01]] [[0x99], [0x02]]
        (mmrConsistencyReceipt constByteHash id [[0x01]] [[0x01], [0x02]]) = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractMMRConsistencyCollision_spec constByteHash_pairInj (by decide) (by decide)

/-! ### 3. IETF Key Transparency sparse prefix-tree and epoch-log lookup vectors -/

private abbrev ktIdxA : List Bool := [false, true, false, true]
private abbrev ktIdxB : List Bool := [false, true, true, false]
private abbrev ktIdxAbsent : List Bool := [true, false, false, true]

private abbrev ktTree0 : SparsePrefixTree :=
  ptInsert 4 .empty ktIdxA [0xaa, 0x01]

private abbrev ktTree1 : SparsePrefixTree :=
  ptInsert 4 ktTree0 ktIdxB [0xbb, 0x02]

private abbrev ktTree2 : SparsePrefixTree :=
  ptInsert 4 ktTree1 ktIdxA [0xaa, 0x03]

private abbrev ktEpochs : List SparsePrefixTree := [ktTree0, ktTree1, ktTree2]

private def testVRFVerify (_ : Unit) (label : List UInt8) (idx : List Bool) (_ : Unit) : Bool :=
  (label == [0x10] && idx == ktIdxA) ||
  (label == [0x20] && idx == ktIdxB) ||
  (label == [0x30] && idx == ktIdxAbsent)

example :
    -- Prefix-tree lookup & inclusion / non-inclusion verification at depth 4
    ptLookup 4 ktTree1 ktIdxA = some [0xaa, 0x01] ∧
    ptLookup 4 ktTree1 ktIdxB = some [0xbb, 0x02] ∧
    ptLookup 4 ktTree1 ktIdxAbsent = none ∧
    verifyPrefixProof testHash id 4 ktIdxA (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = true ∧
    verifyPrefixProof testHash id 4 ktIdxAbsent none
      (ptProof testHash id 4 ktTree1 ktIdxAbsent) (ptRoot testHash id 4 ktTree1) = true ∧
    -- Boundary rejections: wrong value, inclusion vs non-inclusion swap, wrong depth
    verifyPrefixProof testHash id 4 ktIdxA (some [0xff])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 4 ktIdxA none
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 4 ktIdxAbsent (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxAbsent) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 3 ktIdxA (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    -- Full epoch-logged Key Transparency lookup receipts (present and absent labels)
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 0 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x01]) (ktBuildLookupReceipt testHash id 4 ktEpochs 0 ktIdxA ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x20] 0 3 (ktLogRoot testHash id 4 ktEpochs)
      none (ktBuildLookupReceipt testHash id 4 ktEpochs 0 ktIdxB ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x03]) (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x30] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      none (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxAbsent ()) = true ∧
    -- Reject stale epoch value at epoch 2
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x01]) (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = false := by
  decide +kernel

-- Concrete Key Transparency prefix-tree and epoch-log collision extraction witnesses.
example :
    ∃ u v, extractPrefixCollision constByteHash id ktIdxA (some [0x01]) (some [0x02])
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractPrefixCollision_spec constByteHash_pairInj (depth := 4) (root := [0x42])
    (by decide) (by decide) (by decide)

example :
    ∃ u v, extractPrefixCollision constByteHash id ktIdxA (some [0x01]) none
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractPrefixCollision_spec constByteHash_pairInj (depth := 4) (root := [0x42])
    (by decide) (by decide) (by decide)

example :
    ∃ u v, extractKTEquivocationCollision constByteHash id 0 1 (some [0x01]) (some [0x02])
        ⟨ktIdxA, (), [0x42], [], [[0x42], [0x42], [0x42], [0x42]]⟩
        ⟨ktIdxA, (), [0x42], [], [[0x42], [0x42], [0x42], [0x42]]⟩ = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractKTEquivocationCollision_spec constByteHash_pairInj
    (depth := 4) (vrfVerify := testVRFVerify) (vrfPK := ()) (label := [0x10]) (logRoot := [0x42])
    rfl (by decide) (by decide) (by decide)

/-! ### 4. Joint satisfiability and non-vacuity / necessity witnesses -/

/-- A trivial deterministic VRF (`verify _ _ idx _ := idx == [false]`) satisfying `VRF.UniqueOn`. -/
private def trivialUniqueVRF : VRF Bool Bool (List UInt8) (List Bool) Bool where
  keyGen := pure (false, false)
  eval _ _ := ([false], false)
  verify _ _ idx _ := idx == [false]

private theorem trivialUniqueVRF_unique (P : Bool → Prop) : trivialUniqueVRF.UniqueOn P := by
  intro _ _ _ y₁ y₂ _ _ h1 h2
  simp only [trivialUniqueVRF, beq_iff_eq] at h1 h2
  exact h1.trans h2.symm

/-- **Joint satisfiability witness**: every fixed-length polynomial-time collision-resistant hash
family `(setup, H)` (`D = List UInt8`, `toBytes = id`, `valid = fun _ _ _ => true`) jointly
satisfies the hypotheses of all five asymptotic security reductions (RFC 9162 CT transitivity and
leaf non-equivocation, RFC 9942 SCITT MMR inclusion and consistency soundness, and IETF Key
Transparency directory binding). -/
private theorem all_five_reductions_jointly_satisfiable {Param : Type}
    (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param) (H : Param → List Bool → List UInt8)
    (len : Param → ℕ)
    (hCR : CollisionResistantForOn (Digest := fun _ => List UInt8) encParam setup H
      (fun _ _ _ => true))
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encUInt8List)
    (hFixLen : ∀ d x, (H d x).length = len d)
    (hLenPoly : ∃ poly : Polynomial ℕ, ∀ d, 8 * len d ≤ poly.eval (encParam d).length) :
    CTTransitivitySound encParam encUInt8List setup H id ∧
    CTLeafEquivocationFree encParam encUInt8List setup H id ∧
    MMRInclusionSound encParam encUInt8List setup H id ∧
    MMRConsistencySound encParam encUInt8List setup H id ∧
    KTDirectoryBinding encParam encUInt8List encBool encBool setup H id 1
      (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  obtain ⟨poly, hpoly⟩ := hLenPoly
  have hDlen : ∃ p : Polynomial ℕ,
      ∀ d x, (encUInt8List (H d x)).length ≤ p.eval (encParam d).length :=
    ⟨poly, fun d x => by rw [length_encUInt8List, hFixLen]; exact hpoly d⟩
  have hpair : ∀ d, DigestPairInjective (byteHash H d) id := fun d =>
    DigestPairInjective.of_fixed_length Function.injective_id
      ⟨len d, fun x => hFixLen d (encUInt8List x)⟩
  have hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      (fun _ _ _ => true) n d (encUInt8List xs) = true :=
    Filter.Eventually.of_forall fun _ _ _ _ => rfl
  refine ⟨ctTransitivitySound_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    ctLeafEquivocationFree_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    mmrInclusionSound_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    mmrConsistencySound_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    ktDirectoryBinding_of_uniqueVRF_and_collisionResistant (vrf := fun _ => trivialUniqueVRF)
      (fun _ => trivialUniqueVRF_unique _) hCR hH hDlen .id' hpair hvalid⟩

private noncomputable def constSetup : ℕ → PMF Bool := fun _ => PMF.pure false
private def constHash (_ : Bool) (_ : List Bool) : List UInt8 := [0x00]

private theorem not_game_indistinguishable_of_pure_win {α : Type} {enc : α ↪ List Bool}
    {G : (ℕ → Bool → ProbComp α) → ℕ → Game}
    (adv : ℕ → Bool → ProbComp α)
    (hPPT : IsPPTOn (encProd encUnary encBool) enc (fun p => adv p.1 p.2))
    (hwin : ∀ n, G adv n = PMF.pure true) :
    ¬ Game.Indistinguishable G (fun _ _ => PMF.pure false)
        (fun a => IsPPTOn (encProd encUnary encBool) enc (fun p => a p.1 p.2)) := by
  intro hInd
  have hneg := Game.Indistinguishable.negligible_succProbability hInd adv hPPT
  have hone : ∀ n, 1 ≤ Game.succProbability (G adv n) := fun n => by
    rw [Game.succProbability, hwin n, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-- **Non-vacuity of `CTTransitivitySound`**: under `constHash`, a constant strict-PPT breaker wins
with probability `1`. -/
private theorem not_ctTransitivitySound_constHash :
    ¬ CTTransitivitySound encBool encUInt8List constSetup constHash id := by
  let out : CTTransitivityOutput (List UInt8) :=
    ⟨[[0x01]], [[0x01], [0x02]], [[0x02], [0x02], [0x03]], [[0x00]], [[0x00]]⟩
  have hok : isCTTransitivityBreak (byteHash constHash false) id out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp [ctTransitivityGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `CTLeafEquivocationFree`**: under `constHash`, a constant strict-PPT
equivocator wins with probability `1`. -/
private theorem not_ctLeafEquivocationFree_constHash :
    ¬ CTLeafEquivocationFree encBool encUInt8List constSetup constHash id := by
  let out : CTLeafEquivocationOutput (List UInt8) :=
    ⟨[[0x01]], [[0x02]], 0, [0x01], [0x02], [], [], []⟩
  have hok : isCTLeafEquivocation (byteHash constHash false) id out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp [ctLeafEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `MMRInclusionSound`**: under `constHash`, a constant strict-PPT inclusion
forger wins with probability `1`. -/
private theorem not_mmrInclusionSound_constHash :
    ¬ MMRInclusionSound encBool encUInt8List constSetup constHash id := by
  let out : MMRInclusionForgeryOutput (List UInt8) :=
    ⟨[[0x01]], 0, [0x02], ⟨0, [], [⟨0, [0x00]⟩]⟩⟩
  have hok : isMMRInclusionForgery (byteHash constHash false) id out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp [mmrInclusionForgeryGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `MMRConsistencySound`**: under `constHash`, a constant strict-PPT consistency
equivocator wins with probability `1`. -/
private theorem not_mmrConsistencySound_constHash :
    ¬ MMRConsistencySound encBool encUInt8List constSetup constHash id := by
  let out : MMRConsistencyEquivocationOutput (List UInt8) :=
    ⟨[[0x01]], [[0x02]], ⟨[⟨0, [0x00]⟩], [⟨0, [0x00]⟩], [⟨0, []⟩]⟩⟩
  have hok : isMMRConsistencyEquivocation (byteHash constHash false) id out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp [mmrConsistencyEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Necessity of CRHF for `KTDirectoryBinding`**: even with a perfectly unique VRF, under
`constHash` a constant strict-PPT equivocator wins with probability `1`. -/
private theorem not_ktDirectoryBinding_constHash :
    ¬ KTDirectoryBinding encBool encUInt8List encBool encBool constSetup constHash id 1
        (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  let out : KTDirectoryEquivocationOutput (List UInt8) Bool Bool :=
    ⟨false, [0x01], 0, 1, [0x00], some [0xaa], some [0xbb],
      ⟨[false], false, [0x00], [], [[0x00]]⟩, ⟨[false], false, [0x00], [], [[0x00]]⟩⟩
  have hok : isKTDirectoryEquivocation (byteHash constHash false) id 1 (fun _ => true)
      trivialUniqueVRF.verify out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp [ktDirectoryEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Necessity of VRF uniqueness for `KTDirectoryBinding`**: even under an injective hash
(`fun _ x => x`, zero collisions exist!), a non-unique VRF (`verify _ _ _ _ := true`) lets a
constant strict-PPT equivocator win with probability `1`. -/
private theorem not_ktDirectoryBinding_nonUniqueVRF :
    ¬ KTDirectoryBinding encBool encBits encBool encBool constSetup (fun _ x => x)
        (fun bits => bits.map fun b => if b then 1 else 0) 1
        (fun _ _ => true) (fun _ _ _ _ _ => true) := by
  let H : Bool → List Bool → List Bool := fun _ x => x
  let toBytes : List Bool → List UInt8 := fun bits => bits.map fun b => if b then 1 else 0
  let tr : SparsePrefixTree := ptInsert 1 .empty [false] [0xaa]
  let rcpt1 : KTLookupReceipt (List Bool) Bool :=
    ktBuildLookupReceipt (byteHash H false) toBytes 1 [tr] 0 [false] false
  let rcpt2 : KTLookupReceipt (List Bool) Bool :=
    ktBuildLookupReceipt (byteHash H false) toBytes 1 [tr] 0 [true] false
  let out : KTDirectoryEquivocationOutput (List Bool) Bool Bool :=
    ⟨false, [0x01], 0, 1, ktLogRoot (byteHash H false) toBytes 1 [tr],
      some [0xaa], none, rcpt1, rcpt2⟩
  have hkt (idx : List Bool) (hidx : idx.length = 1) :
      ktVerifyLookup (byteHash H false) toBytes 1 (fun _ _ _ _ => true) false [0x01] 0 1
        (ktLogRoot (byteHash H false) toBytes 1 [tr]) (ptLookup 1 tr idx)
        (ktBuildLookupReceipt (byteHash H false) toBytes 1 [tr] 0 idx false) = true := by
    have hpre := verifyPrefixProof_ptProof (byteHash H false) toBytes 1 tr idx hidx
    unfold ktVerifyLookup ktBuildLookupReceipt ktLogRoot ktEpochRoots
    rw [inclusionProof_eq]
    simp only [List.map_singleton, List.length_singleton, List.getD_cons_zero, le_refl, true_or,
      ↓reduceIte, verifyInclusion, Nat.not_le.mpr Nat.zero_lt_one, List.all_nil, Nat.sub_self,
      foldInclusion, mth_singleton, beq_self_eq_true, Bool.true_and, hpre]
  have hk1 : ktVerifyLookup (byteHash H false) toBytes 1 (fun _ _ _ _ => true) false [0x01] 0 1
      (ktLogRoot (byteHash H false) toBytes 1 [tr]) (some [0xaa]) rcpt1 = true :=
    hkt [false] rfl
  have hk2 : ktVerifyLookup (byteHash H false) toBytes 1 (fun _ _ _ _ => true) false [0x01] 0 1
      (ktLogRoot (byteHash H false) toBytes 1 [tr]) none rcpt2 = true :=
    hkt [true] rfl
  have hok : isKTDirectoryEquivocation (byteHash H false) toBytes 1 (fun _ => true)
      (fun _ _ _ _ => true) out = true := by
    rw [isKTDirectoryEquivocation_eq_true_iff]
    exact ⟨rfl, by decide, hk1, hk2⟩
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out) (by ppt) fun n => ?_
  simp only [ktDirectoryEquivocationGame, Game.withSetup, constSetup, pmf_norm]
  simpa [H, toBytes] using congrArg PMF.pure hok

-- Positive completeness witness calling `ktVerifyLookup_ktBuildLookupReceipt` on `testHash`.
example :
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (ptLookup 4 ktEpochs[2] ktIdxA)
      (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = true :=
  ktVerifyLookup_ktBuildLookupReceipt testHash id ⟨3, fun _ => rfl⟩ 4 testVRFVerify () [0x10]
    ktEpochs (epoch := 2) (by decide) ktIdxA () rfl rfl

end CslibFrontierTests.Crypto.InternetTransparency
