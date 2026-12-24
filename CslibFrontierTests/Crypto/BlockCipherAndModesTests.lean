/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Concrete
import CslibFrontier.Crypto.Computational.Encryption.NonceCTR.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete
import CslibFrontier.Crypto.Computational.EvenMansour.Concrete
import CslibFrontier.Crypto.Computational.LubyRackoff
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
import CslibFrontier.Crypto.Primitives.PRF.KWiseIndependent
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.BitString.AffineHash.ThreeWise
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.CTRModeUniform

/-!
# Block-cipher modes, CBC-MAC, Even–Mansour, and Luby–Rackoff tests

Consolidated executable `decide` checks, axiom-dependency guards, uniform CBC-mode checks,
Even–Mansour 1-bit separations, and 3/4-round Luby–Rackoff evaluations.
-/

set_option linter.privateModule false

/-! ## BlockCipherModes -/

section BlockCipherModesSection

namespace Cslib.Crypto.BlockCipherModes.Tests
open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal
/-! ### Concrete round-trip, keystream, and attack checks over `BitString 4` and `ZMod (2 ^ 4)` -/
/-- Sample involution on `BitString 4` (XOR with a fixed mask) used for concrete mode checks. -/
def sampleMask4 : BitString 4 := ![true, false, true, false]
/-- Sample block permutation on `BitString 4`. -/
def samplePerm4 : Equiv.Perm (BitString 4) := Equiv.addRight sampleMask4
/-- Sample non-invertible block function on `BitString 4` (constant mask). -/
def sampleConstBlock4 : BitString 4 → BitString 4 := fun _ => sampleMask4
/-- Sample counter schedule on `BitString 4`. -/
def sampleCounter4 (iv : BitString 4) (i : ℕ) : BitString 4 :=
  iv + fun k => decide (k.val = i % 4)
/-- Concrete 4-bit IV and 3-block message vectors. -/
def iv4 : BitString 4 := ![false, true, false, true]
/-- First concrete 4-bit plaintext block. -/
def msgA : BitString 4 := ![true, true, false, false]
/-- Second concrete 4-bit plaintext block. -/
def msgB : BitString 4 := ![true, false, false, true]
/-- Third concrete 4-bit plaintext block. -/
def msgC : BitString 4 := ![false, true, true, false]
example :
    cbcDecryptBlocks samplePerm4.symm iv4
      (cbcEncryptBlocks samplePerm4 iv4 [msgA, msgB, msgC]) = [msgA, msgB, msgC] := by
  decide
example :
    ofbDecryptBlocks sampleConstBlock4 iv4
      (ofbEncryptBlocks sampleConstBlock4 iv4 [msgA, msgB, msgC]) = [msgA, msgB, msgC] := by
  decide
example :
    cfbDecryptBlocks sampleConstBlock4 iv4
      (cfbEncryptBlocks sampleConstBlock4 iv4 [msgA, msgB, msgC]) = [msgA, msgB, msgC] := by
  decide
example :
    cfbEncryptBlocks sampleConstBlock4 iv4
      (cfbDecryptBlocks sampleConstBlock4 iv4 [msgA, msgB, msgC]) = [msgA, msgB, msgC] := by
  decide
example :
    ctrDecryptBlocks sampleConstBlock4 sampleCounter4 iv4
      (ctrEncryptBlocks sampleConstBlock4 sampleCounter4 iv4 [msgA, msgB, msgC]) =
      [msgA, msgB, msgC] := by
  decide
example :
    ofbChain samplePerm4 iv4 3 = cbcEncryptBlocks samplePerm4 iv4 (List.replicate 3 0) := by
  decide
example :
    List.zipWith (· + ·)
      (ofbEncryptBlocks samplePerm4 iv4 [msgB, msgC])
      (ofbEncryptBlocks samplePerm4 iv4 [msgC, msgB]) = [msgB + msgC, msgC + msgB] ∧
    List.zipWith (· + ·)
      (ctrEncryptBlocks samplePerm4 sampleCounter4 iv4 [msgB, msgC])
      (ctrEncryptBlocks samplePerm4 sampleCounter4 iv4 [msgC, msgB]) =
      [msgB + msgC, msgC + msgB] ∧
    streamIVReuseTest msgB msgC
      ((ofbEncryptBlocks samplePerm4 iv4 [msgB]).getD 0 0,
       (ofbEncryptBlocks samplePerm4 iv4 [msgC]).getD 0 0) = true ∧
    streamIVReuseTest msgB msgC
      ((ctrEncryptBlocks samplePerm4 sampleCounter4 iv4 [msgB]).getD 0 0,
       (ctrEncryptBlocks samplePerm4 sampleCounter4 iv4 [msgC]).getD 0 0) = true := by
  decide
example :
    let ctr := fun v (i : ℕ) => (samplePerm4^[i + 1]) v
    let c₁ := ctrEncryptBlocks samplePerm4 ctr iv4 [msgA, msgB]
    let c₂ := ctrEncryptBlocks samplePerm4 ctr (samplePerm4 iv4) [msgB, msgC]
    ((c₁.getD 0 0 + msgA, c₁.getD 1 0 + msgB),
     (c₂.getD 0 0 + msgB, c₂.getD 1 0 + msgC)) =
      overlappingStreamBlocks samplePerm4 samplePerm4 iv4 ∧
    overlappingStreamTest (overlappingStreamBlocks samplePerm4 samplePerm4 iv4) = true := by
  decide
example :
    cbcEncryptBlocks samplePerm4 iv4 [cbcPredictableIVQuery iv4 msgA msgB] =
      cbcEncryptBlocks samplePerm4 msgA [msgB] ∧
    cfbSameIVRecover msgA (samplePerm4 iv4 + msgA) (samplePerm4 iv4 + msgB) = msgB ∧
    xorFunctionCipherRecover
      (xorFunctionCipher sampleMask4 iv4 0)
      (xorFunctionCipher sampleMask4 msgA msgB) = msgB := by
  decide
/-- Concrete Exercise 3.25 check over modular addition `ZMod (2 ^ 4)` (`δ = 1`, `-δ = -1`) and
  over `BitString 4`. -/
example :
    let modPerm : ZMod (2 ^ 4) → ZMod (2 ^ 4) := fun x => x + 5
    additiveModeDistinguisher (additiveModeCipher modPerm 1 7 0 0) = false ∧
      additiveModeDistinguisher (additiveModeCipher modPerm 1 7 0 (-1)) = true ∧
      additiveModeDistinguisher (additiveModeCipher samplePerm4 sampleMask4 iv4 0 0) = false ∧
      additiveModeDistinguisher
        (additiveModeCipher samplePerm4 sampleMask4 iv4 0 (-sampleMask4)) = true := by
  decide
/-! ### Indexed OFB / CTR decryption against list-mode ciphertexts -/
/-- Nonconstant one-bit counter schedule: counter value `i` is the bit `i % 2`. -/
def parityCounter1 (_ : BitString 1) (i : ℕ) : BitString 1 := fun _ => decide (i % 2 = 1)
/-- The indexed ciphertext stream of a list-mode ciphertext: position `0` holds the IV and
  position `j + 1` holds list block `j`. -/
def indexedStream {n : ℕ} (iv : BitString n) (cs : List (BitString n)) : ℕ → BitString n :=
  fun j => if j = 0 then iv else cs.getD (j - 1) 0
/-- One-bit plaintext with alternating blocks. -/
def msgs1 : List (BitString 1) := [0, 0, 1, 1]
/-- Indexed CTR decryption with the identity block function, the parity counter schedule and the
  zero IV recovers every block of the actual list CTR ciphertext. -/
example :
    (List.range msgs1.length).map (fun j =>
      maskBlockDecrypt (ctrBlockMask id parityCounter1) 0
        (indexedStream 0 (ctrEncryptBlocks id parityCounter1 0 msgs1)) (j + 1)) = msgs1 := by
  decide
/-- The same agreement for OFB, with the nonlinear block function `samplePerm4`. -/
example :
    (List.range 3).map (fun j =>
      maskBlockDecrypt (ofbBlockMask samplePerm4) iv4
        (indexedStream iv4 (ofbEncryptBlocks samplePerm4 iv4 [msgA, msgB, msgC])) (j + 1)) =
      [msgA, msgB, msgC] := by
  decide
/-- The general CTR agreement theorem applied to the parity counter schedule. -/
example (j : ℕ) (hj : j < msgs1.length) :
    maskBlockDecrypt (ctrBlockMask id parityCounter1) 0
      (indexedStream 0 (ctrEncryptBlocks id parityCounter1 0 msgs1)) (j + 1) = msgs1[j] :=
  maskBlockDecrypt_ctrBlockMask_ctrEncryptBlocks id parityCounter1 0 msgs1 _
    (fun k hk => by
      simp only [indexedStream, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk),
        Option.getD_some]) j hj
/-! ### Concrete probabilistic and error-propagation instantiations -/
example (D : (Fin 2 → BitString 4) → Game) (m₀ m₁ : Fin 2 → BitString 4) :
    Game.advantage
      (((PMF.uniformOfFintype (BitString 4 → BitString 4)).map
        (fun g i => g (BitString.zeroExtend (BitString.indexBits i)) + m₀ i)).bind D)
      (((PMF.uniformOfFintype (BitString 4 → BitString 4)).map
        (fun g i => g (BitString.zeroExtend (BitString.indexBits i)) + m₁ i)).bind D) = 0 :=
  advantage_xorEvalPoints_eq_zero
    ((BitString.zeroExtend_injective (by decide)).comp BitString.indexBits_injective) m₀ m₁ D
example :
    ((PMF.uniformOfFintype (BitString 4)).bind fun iv =>
      (uniformBlocks (n := 4) [0, sampleMask4].length).map (iv, ·)).toOuterMeasure
      {p : BitString 4 × List (BitString 4) | ¬goodChain [0] p.1 [0, sampleMask4] p.2} ≤
    3 * ((2 : ℝ≥0∞) ^ 4)⁻¹ := by
  simpa using toOuterMeasure_badChain_le [0, sampleMask4] [0]
/-- The `bs.length.choose 2` term of `toOuterMeasure_badChain_le` is needed: against an empty table
a two-block chain can collide with itself, so no bound that vanishes at `ks = []` holds. -/
example (iv b₀ b₁ u : BitString 4) : ¬goodChain [] iv [b₀, b₁] [iv + b₀ + b₁, u] := by
  simp [goodChain]
example :
    Game.advantage
      (streamIVReuseRealGame (PMF.uniformOfFintype (BitString 4)) 0 sampleMask4)
      (streamIVReuseIdealGame (n := 4) 0 sampleMask4) = 1 - ((2 : ℝ≥0) ^ 4)⁻¹ ∧
    Game.advantage
      (overlappingStreamRealGame samplePerm4 samplePerm4 (PMF.uniformOfFintype (BitString 4)))
      (overlappingStreamIdealGame 4) = 1 - ((2 : ℝ≥0) ^ 4)⁻¹ ∧
    Game.advantage
      (cbcPredictableIVGame samplePerm4 0 sampleMask4 0 sampleMask4 false)
      (cbcPredictableIVGame samplePerm4 0 sampleMask4 0 sampleMask4 true) = 1 :=
  ⟨advantage_streamIVReuseGame_eq _ 0 sampleMask4,
   advantage_overlappingStreamGame_eq samplePerm4 samplePerm4 _,
   advantage_cbcPredictableIVGame_eq_one samplePerm4.injective 0 sampleMask4 0 sampleMask4
     (by decide)⟩
example (c : ℕ → BitString 4) :
    maskBlockDecrypt (ofbBlockMask samplePerm4) 0 (flipCipherBlockBit c 1 0) 1 0 =
      !(maskBlockDecrypt (ofbBlockMask samplePerm4) 0 c 1 0) ∧
    cbcBlockDecrypt samplePerm4.symm (flipCipherBlockBit c 1 0) 2 0 =
      !(cbcBlockDecrypt samplePerm4.symm c 2 0) ∧
    cfbBlockDecrypt samplePerm4 (flipCipherBlockBit c 1 0) 1 0 =
      !(cfbBlockDecrypt samplePerm4 c 1 0) ∧
    cbcBlockDecrypt samplePerm4.symm (dropCipherBlock c 1) 2 =
      cbcBlockDecrypt samplePerm4.symm c 3 ∧
    cfbBlockDecrypt samplePerm4 (dropCipherBlock c 1) 2 =
      cfbBlockDecrypt samplePerm4 c 3 :=
  ⟨(maskBlockDecrypt_flipBit (ofbBlockMask samplePerm4) 0 c 1 0).1,
   (cbcBlockDecrypt_flipBit samplePerm4.symm c 1 le_rfl 0).2.1,
   (cfbBlockDecrypt_flipBit samplePerm4 c 1 le_rfl 0).1,
   (cbcBlockDecrypt_dropBlock samplePerm4.symm c 1 le_rfl).2.2 2 (by decide),
   (cfbBlockDecrypt_dropBlock samplePerm4 c 1 le_rfl).2.2 2 (by decide)⟩
/-! ### Axiom guards for choice-free round-trip theorems -/
/--
info: 'Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cbcDecryptBlocks_cbcEncryptBlocks
/--
info: 'Cslib.Crypto.cfbDecryptBlocks_cfbEncryptBlocks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cfbDecryptBlocks_cfbEncryptBlocks
end Cslib.Crypto.BlockCipherModes.Tests

end BlockCipherModesSection

/-! ## CBCMAC -/

section CBCMACSection

namespace Cslib.Crypto.CBCMACTests
open Cslib.Crypto
/-- Concrete 4-bit block permutation `x ↦ x + 1^4`. -/
def testPerm : BitString 4 → BitString 4 := fun x => x + (1 : BitString 4)
/-- Concrete 4-bit zero block. -/
def b0 : BitString 4 := 0
/-- Concrete 4-bit all-ones block. -/
def b1 : BitString 4 := (1 : BitString 4)
/-- The final block of `cbcEncryptBlocks` equals `cbcMacBlocks` on `[b0, b1, b0]`. -/
example : (cbcEncryptBlocks testPerm b0 [b0, b1, b0]).getLast (by simp) =
      cbcMacBlocks testPerm b0 [b0, b1, b0] :=
  getLast_cbcEncryptBlocks_eq_cbcMacBlocks testPerm b0 b0 [b1, b0]
/-- Chaining append identity on concrete 4-bit blocks. -/
example : cbcMacBlocks testPerm b0 ([b0, b1] ++ [b1, b0]) =
      cbcMacBlocks testPerm (cbcMacBlocks testPerm b0 [b0, b1]) [b1, b0] :=
  cbcMacBlocks_append testPerm b0 [b0, b1] [b1, b0]
/-- Concrete 1-block `CBCInput 8 2` representing `[0]`. -/
def inputZero8 : CBCInput 8 2 := ⟨⟨0, by decide⟩, fun _ => 0⟩
/-- Concrete 1-block `CBCInput 8 2` representing `[(1 : BitString 8)]`. -/
def inputOne8 : CBCInput 8 2 := ⟨⟨0, by decide⟩, fun _ => (1 : BitString 8)⟩
/-- Concrete 2-block `CBCInput 8 2` representing `[(1 : BitString 8), 0]`. -/
def inputTwo8 : CBCInput 8 2 := ⟨⟨1, by decide⟩, ![(1 : BitString 8), 0]⟩
/-- Non-vacuous instantiation of prefix-free CBC-MAC smoothness at `n = 8, q = 2, ℓ = 2`, where
  `δ = 16 / 512 = 1 / 32 < 1` so the lower-bound factor `1 - δ = 31 / 32` is strictly positive. -/
example : CBCSmooth 8 2 2 ((2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 8)) ∧
      (0 : ℝ) < 1 - (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 8) :=
  ⟨cbcSmooth_of_prefixFree 8 2 2, by norm_num⟩
/-- Adaptive 2-query oracle program querying `inputZero8`, then adaptively querying either
  `inputOne8` (when the first tag is `0`) or `inputTwo8` (otherwise). -/
def twoQueryAdaptiveTree : OracleComp (CBCOracleSpec 8 2) Bool := do
  let tag1 ← OracleComp.query inputZero8
  if tag1 = 0 then
    let tag2 ← OracleComp.query inputOne8
    return decide (tag2 = 0)
  else
    let tag2 ← OracleComp.query inputTwo8
    return decide (tag2 = 0)
private theorem head_cbcInputBlocks_zero_ne_one :
    (cbcInputBlocks inputZero8).head? ≠ (cbcInputBlocks inputOne8).head? := by
  intro h
  have hval : (0 : BitString 8) ⟨0, by decide⟩ = (1 : BitString 8) ⟨0, by decide⟩ := by
    have h0 : (cbcInputBlocks inputZero8).head? = some 0 := rfl
    have h1 : (cbcInputBlocks inputOne8).head? = some ((1 : BitString 8)) := rfl
    rw [h0, h1, Option.some.injEq] at h
    exact congrFun h ⟨0, by decide⟩
  exact Bool.false_ne_true hval
private theorem head_cbcInputBlocks_zero_ne_two :
    (cbcInputBlocks inputZero8).head? ≠ (cbcInputBlocks inputTwo8).head? := by
  intro h
  have hval : (0 : BitString 8) ⟨0, by decide⟩ = (1 : BitString 8) ⟨0, by decide⟩ := by
    have h0 : (cbcInputBlocks inputZero8).head? = some 0 := rfl
    have h2 : (cbcInputBlocks inputTwo8).head? = some ((1 : BitString 8)) := rfl
    rw [h0, h2, Option.some.injEq] at h
    exact congrFun h ⟨0, by decide⟩
  exact Bool.false_ne_true hval
private theorem not_isPrefix_of_head_ne {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁ ≠ []) (h : l₁.head? ≠ l₂.head?) : ¬ l₁ <+: l₂ := by
  rcases l₁ with _ | ⟨a, tl₁⟩
  · exact absurd rfl h1
  rintro ⟨t, ht⟩
  rw [← ht] at h
  exact h rfl
/-- `twoQueryAdaptiveTree` is `2`-admissible along every oracle branch. -/
theorem twoQueryAdaptiveTree_admissible : CBCAdmissible 2 twoQueryAdaptiveTree := by
  intro oracle
  simp only [twoQueryAdaptiveTree, cbcQueryRun_query_bind]
  split_ifs with htag
  · refine ⟨?_, by
      simp only [cbcQueryRun_query_bind, cbcQueryRun_pure, List.length_cons, List.length_nil]
      omega⟩
    intro x hx y hy hxy
    simp only [cbcQueryRun_query_bind, cbcQueryRun_pure, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact not_isPrefix_of_head_ne (cbcInputBlocks_ne_nil _) head_cbcInputBlocks_zero_ne_one
    · exact not_isPrefix_of_head_ne (cbcInputBlocks_ne_nil _) head_cbcInputBlocks_zero_ne_one.symm
    · exact absurd rfl hxy
  · refine ⟨?_, by
      simp only [cbcQueryRun_query_bind, cbcQueryRun_pure, List.length_cons, List.length_nil]
      omega⟩
    intro x hx y hy hxy
    simp only [cbcQueryRun_query_bind, cbcQueryRun_pure, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact not_isPrefix_of_head_ne (cbcInputBlocks_ne_nil _) head_cbcInputBlocks_zero_ne_two
    · exact not_isPrefix_of_head_ne (cbcInputBlocks_ne_nil _) head_cbcInputBlocks_zero_ne_two.symm
    · exact absurd rfl hxy
/-- Non-vacuous instantiation of the adaptive uniform-random-function step (#6046) for
  `PMF.pure twoQueryAdaptiveTree` at `n = 8, q = 2, ℓ = 2` (advantage bound `16 / 512 = 1 / 32 <
  1`). -/
noncomputable example :
    |cbcUniformFunctionSuccess 8 2 (PMF.pure twoQueryAdaptiveTree) -
        cbcIdealSuccess 8 2 (PMF.pure twoQueryAdaptiveTree)| ≤
      (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 8) := by
  simpa using
    abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le 8 2 2 (PMF.pure twoQueryAdaptiveTree)
    (fun tree htree => by
      have hEq : tree = twoQueryAdaptiveTree := (PMF.mem_support_pure_iff _ _).1 htree
      subst hEq; exact twoQueryAdaptiveTree_admissible)
/-- Concrete instantiation of the 2-to-4-block forgery (`cbcTwoToFourAttack_valid`). -/
example : let trace := cbcTwoToFourAttack (cbcMacBlocks testPerm 0)
    trace.queries.length = 1 ∧ (∀ q ∈ trace.queries, q.length = 2) ∧
      trace.message.length = 4 ∧ trace.Valid (cbcMacBlocks testPerm 0) :=
  cbcTwoToFourAttack_valid testPerm
/-- Concrete instantiation of the 1/2-to-3-block splicing forgery (`cbcToThreeAttack_valid`). -/
example : let trace := cbcToThreeAttack (cbcMacBlocks testPerm 0)
    trace.queries.length = 2 ∧ trace.message.length = 3 ∧ trace.Valid (cbcMacBlocks testPerm 0) :=
  cbcToThreeAttack_valid testPerm
/-- Concrete instantiation of the leaked-intermediate-tags forgery (`cbcLeakedTagsAttack_valid`),
  with `testPerm 0 ≠ testPerm 1` exercising the `a.1 ≠ b.1` branch. -/
example : (let trace := cbcLeakedTagsAttack (cbcAllTagsTwo testPerm)
    trace.queries.length = 3 ∧ trace.Valid (cbcAllTagsTwo testPerm)) ∧
      testPerm 0 ≠ testPerm 1 :=
  ⟨cbcLeakedTagsAttack_valid (by decide) testPerm, by decide⟩
/-- Concrete instantiation of the random-IV CBC-MAC forgery (`cbcRandomIVAttack_valid`). -/
example : let (message, iv', tag) := cbcRandomIVAttack (cbcRandomIVMac testPerm b0 [0])
    message ≠ 0 ∧ cbcRandomIVMac testPerm iv' [message] = (iv', tag) :=
  cbcRandomIVAttack_valid (by decide) testPerm b0 rfl
/-- Concrete instantiation of the append-length CBC-MAC forgery (`cbcLengthSuffixAttack_valid`). -/
example : let encodeLength : ℕ → List (BitString 4) := fun _ => [b0]
    let trace := cbcLengthSuffixAttack encodeLength (lengthAppendedCBC testPerm encodeLength)
    trace.queries.length = 3 ∧ (∀ q ∈ trace.queries, q.length * 4 < 2 ^ 4) ∧
      trace.message.length * 4 < 2 ^ 4 ∧ trace.Valid (lengthAppendedCBC testPerm encodeLength) :=
  cbcLengthSuffixAttack_valid (by decide) (fun _ => b0) testPerm
/-- Concrete instantiation of the zero-padded CBC-MAC forgery (`zeroPadAttack_valid`). -/
example : let trace := zeroPadAttack (zeroPadCBC testPerm 1)
    trace.queries.length = 1 ∧ (∀ q ∈ trace.queries, q.length ≤ 1 * 2 ^ 4) ∧
      trace.message.length ≤ 1 * 2 ^ 4 ∧ trace.Valid (zeroPadCBC testPerm 1) :=
  zeroPadAttack_valid (by decide) (by decide) testPerm
/-- `BitString.padBlocks` reads a right-padded bit list as width-`2` blocks, and the floor block
  count drops the trailing odd bit position. -/
example : BitString.padBlocks 2 4 (List.rightpad 4 false [true]) = [![true, false], 0] ∧
    BitString.padBlocks 2 5 [true, false, true, true, true] = [![true, false], ![true, true]] := by
  decide
/-- info: 'Cslib.Crypto.getLast_cbcEncryptBlocks_eq_cbcMacBlocks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms getLast_cbcEncryptBlocks_eq_cbcMacBlocks
/-- info: 'Cslib.Crypto.cbcTwoToFourAttack_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cbcTwoToFourAttack_valid
/-- info: 'Cslib.Crypto.cbcToThreeAttack_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cbcToThreeAttack_valid
/-- info: 'Cslib.Crypto.cbcRandomIVAttack_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cbcRandomIVAttack_valid
end Cslib.Crypto.CBCMACTests

end CBCMACSection

/-! ## ComputationalEvenMansour -/

section ComputationalEvenMansourSection

namespace CslibFrontierTests.Crypto.ComputationalEvenMansour

open Cslib Cslib.Crypto Cslib.Crypto.EvenMansour Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete word-level Even–Mansour operations -/

example : evenMansourPreKeyWord [true, false, true, false] [false, false, true, true] =
    [true, false, false, true] := by decide

example : evenMansourPostKeyWord [true, true, false, false] [true, false, false, true] =
    [false, true, false, true] := by decide

example : splitTwoKeys 2 [true, false, false, true] = ([true, false], [false, true]) := by decide

example :
    let P : List Bool → List Bool := List.map Bool.not
    let k₁ := [true, false, true, false]
    let k₂ := [false, true, false, true]
    let x := [true, true, false, false]
    evenMansourDecryptWord P k₁ k₂ (evenMansourEncryptWord P k₁ k₂ x) = x ∧
      singleKeyEvenMansourDecryptWord P k₁ (singleKeyEvenMansourEncryptWord P k₁ x) = x := by
  decide

/-! ### Concrete `BlockCipher` instantiations -/

/-- Identity word family `(n, block) ↦ block`, used as a concrete polynomial-time permutation
family to instantiate `evenMansourCipher` and `singleKeyEvenMansourCipher`. -/
private def idWordFamily (_ : ℕ) (block : List Bool) : List Bool := block

private theorem computableInPolyTime_idWordFamily :
    ComputableInPolyTime (fun p : ℕ × List Bool => idWordFamily p.1 p.2)
      (encProd encUnary encBits) encBits :=
  ComputableInPolyTime.snd encUnary encBits

/-- Concrete two-key Even–Mansour `BlockCipher` built from `idWordFamily`. -/
private def idEvenMansourCipher : BlockCipher :=
  evenMansourCipher idWordFamily idWordFamily
    computableInPolyTime_idWordFamily computableInPolyTime_idWordFamily
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Concrete single-key Even–Mansour `BlockCipher` built from `idWordFamily`. -/
private def idSingleKeyEvenMansourCipher : BlockCipher :=
  singleKeyEvenMansourCipher idWordFamily idWordFamily
    computableInPolyTime_idWordFamily computableInPolyTime_idWordFamily
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

-- Concrete evaluation of `idEvenMansourCipher` and `idSingleKeyEvenMansourCipher` on 2-bit blocks,
-- including rejection of malformed queries.
example : idEvenMansourCipher.prpOracle 2 [true, false, false, true] [true, true] =
    [false, false] := by decide

example : idEvenMansourCipher.strongPRPOracle 2 [true, false, false, true] (true, [false, false]) =
    [true, true] := by decide

example : idEvenMansourCipher.prpOracle 2 [true, false, false, true] [true] = [] := by decide

example : idSingleKeyEvenMansourCipher.prpOracle 2 [true, false] [true, true] =
    [true, true] := by decide

example (n : ℕ) (key : List Bool) (hkey : key.length = 2 * n) :
    idEvenMansourCipher.permEquiv n key hkey =
      evenMansourEquiv
        (permOfWordFamily idWordFamily idWordFamily
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n)
        (BitString.ofList n (splitTwoKeys n key).1)
        (BitString.ofList n (splitTwoKeys n key).2) :=
  permEquiv_evenMansourCipher idWordFamily idWordFamily
    computableInPolyTime_idWordFamily computableInPolyTime_idWordFamily
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n key hkey

example (n : ℕ) (key : List Bool) (hkey : key.length = n) :
    idSingleKeyEvenMansourCipher.permEquiv n key hkey =
      singleKeyEvenMansourEquiv
        (permOfWordFamily idWordFamily idWordFamily
          (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n)
        (BitString.ofList n key) :=
  permEquiv_singleKeyEvenMansourCipher idWordFamily idWordFamily
    computableInPolyTime_idWordFamily computableInPolyTime_idWordFamily
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n key hkey

/-! ### Randomized (`ProbOracleComp`) two-sided distinguisher and security bounds -/

/-- A randomized distinguisher over an arbitrary group `G`: flips a fair coin (`unifFin 1`),
queries the cipher forward on `0`, queries the primitive permutation inverse on the ciphertext `y`,
and tests whether the result equals `0` (or `y = 0` on the other coin branch). -/
private def sampleProbDistinguisher (G : Type) [Zero G] [DecidableEq G] :
    ProbOracleComp (EvenMansourSpec G) Bool := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let y ← ProbOracleComp.query (spec := EvenMansourSpec G) (Sum.inl (.forward 0))
  let u ← ProbOracleComp.query (spec := EvenMansourSpec G) (Sum.inr (.inverse y))
  return if c = 0 then decide (u = 0) else decide (y = 0)

private theorem isProbCallBounded_sampleProbDistinguisher (G : Type) [Zero G] [DecidableEq G] :
    IsProbCallBounded (sampleProbDistinguisher G) 1 1 := by
  have hcost (cost : RandomPermutation.PermQuery G ⊕ RandomPermutation.PermQuery G → ℕ)
      (h1 : ∀ y, cost (Sum.inr (.inverse y)) = cost (Sum.inr (.inverse 0))) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (sampleProbDistinguisher G)
        (cost (Sum.inl (.forward 0)) + cost (Sum.inr (.inverse 0))) := by
    simpa only [sampleProbDistinguisher, Nat.zero_add, Nat.add_zero] using
      (ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin 1)).bind fun _ =>
        (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec G) cost
          (Sum.inl (.forward (0 : G)))).bind fun (y : G) =>
          h1 y ▸ (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec G) cost
            (Sum.inr (.inverse y))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  exact ⟨by simpa [cipherCost] using hcost cipherCost (fun _ => rfl),
    by simpa [permCost] using hcost permCost (fun _ => rfl)⟩

-- Concrete instantiation of the coin-fixing decomposition and randomized Even–Mansour bounds over
-- `ZMod 7` and `BitString 4`.
example :
    evenMansourProbRealGame (sampleProbDistinguisher (ZMod 7)) =
      ((ProbOracleComp.coinLaw (sampleProbDistinguisher (ZMod 7))).bind fun ω =>
        evenMansourRealGame (ProbOracleComp.fixCoins (sampleProbDistinguisher (ZMod 7)) ω)) ∧
    (Game.advantage (evenMansourProbRealGame (sampleProbDistinguisher (ZMod 7)))
      (evenMansourProbIdealGame (sampleProbDistinguisher (ZMod 7))) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) ∧
    (Game.advantage (singleKeyEvenMansourProbRealGame (sampleProbDistinguisher (ZMod 7)))
      (evenMansourProbIdealGame (sampleProbDistinguisher (ZMod 7))) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) ∧
    (Game.advantage (evenMansourProbRealGame (sampleProbDistinguisher (BitString 4)))
      (evenMansourProbIdealGame (sampleProbDistinguisher (BitString 4))) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 4 ∧
    (Game.advantage (singleKeyEvenMansourProbRealGame (sampleProbDistinguisher (BitString 4)))
      (evenMansourProbIdealGame (sampleProbDistinguisher (BitString 4))) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 4 :=
  ⟨evenMansourProbRealGame_eq_coinLaw_bind (sampleProbDistinguisher (ZMod 7)),
   advantage_evenMansourProbRealGame_evenMansourProbIdealGame_le
     (isProbCallBounded_sampleProbDistinguisher (ZMod 7)),
   advantage_singleKeyEvenMansourProbRealGame_evenMansourProbIdealGame_le
     (isProbCallBounded_sampleProbDistinguisher (ZMod 7)),
   advantage_evenMansourProbRealGame_bitString_le
     (isProbCallBounded_sampleProbDistinguisher (BitString 4)),
   advantage_singleKeyEvenMansourProbRealGame_bitString_le
     (isProbCallBounded_sampleProbDistinguisher (BitString 4))⟩

-- Concrete instantiation of the asymptotic `Negligible` theorems for the randomized distinguisher
-- family `fun n => sampleProbDistinguisher (BitString n)`.
example :
    Negligible (fun n =>
      Game.advantage (evenMansourProbRealGame (sampleProbDistinguisher (BitString n)))
        (evenMansourProbIdealGame (sampleProbDistinguisher (BitString n)))) ∧
    Negligible (fun n =>
      Game.advantage (singleKeyEvenMansourProbRealGame (sampleProbDistinguisher (BitString n)))
        (evenMansourProbIdealGame (sampleProbDistinguisher (BitString n)))) :=
  ⟨negligible_advantage_evenMansourProbRealGame
     (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1)
     (fun n => isProbCallBounded_sampleProbDistinguisher (BitString n)),
   negligible_advantage_singleKeyEvenMansourProbRealGame
     (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1)
     (fun n => isProbCallBounded_sampleProbDistinguisher (BitString n))⟩

/-! ### Function-oracle (`EvenMansourDistinguisher`) checks -/

/-- A concrete function-oracle distinguisher that queries cipher encryption on `0^n` and primitive
inverse on the returned ciphertext, and checks whether the result is `0^n`. -/
private def sampleWordDistinguisher : EvenMansourDistinguisher := fun n _ => do
  let z := List.replicate n false
  let y ← ProbOracleComp.query ((false, false), z)
  let u ← ProbOracleComp.query ((true, true), y)
  return decide (u = z)

private theorem isWordCallBounded_sampleWordDistinguisher (n : ℕ) :
    IsWordCallBounded (sampleWordDistinguisher n []) 1 1 := by
  have hcost (cost : (Bool × Bool) × List Bool → ℕ)
      (h1 : ∀ y, cost ((true, true), y) = cost ((true, true), [])) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (sampleWordDistinguisher n [])
        (cost ((false, false), List.replicate n false) + cost ((true, true), [])) := by
    simpa only [sampleWordDistinguisher, Nat.add_zero] using
      (ProbOracleComp.isCostBounded_query (spec := fun _ => List Bool) cost
        ((false, false), List.replicate n false)).bind fun (y : List Bool) =>
        h1 y ▸ (ProbOracleComp.isCostBounded_query (spec := fun _ => List Bool) cost
          ((true, true), y)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  exact ⟨by simpa [wordCipherCost] using hcost wordCipherCost (fun _ => rfl),
    by simpa [wordPermCost] using hcost wordPermCost (fun _ => rfl)⟩

example (n : ℕ) :
    (Game.advantage (ProbComp.eval (evenMansourWordRealGame sampleWordDistinguisher n))
      (ProbComp.eval (evenMansourWordIdealGame sampleWordDistinguisher n)) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n ∧
    (Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame sampleWordDistinguisher n))
      (ProbComp.eval (evenMansourWordIdealGame sampleWordDistinguisher n)) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
  ⟨advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le
     sampleWordDistinguisher n 1 1 (isWordCallBounded_sampleWordDistinguisher n),
   advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le
     sampleWordDistinguisher n 1 1 (isWordCallBounded_sampleWordDistinguisher n)⟩

example :
    Game.Indistinguishable
      (fun adversary n => (evenMansourWordRealGame adversary n).eval)
      (fun adversary n => (evenMansourWordIdealGame adversary n).eval)
      (IsOraclePPT encBool) ∧
    Game.Indistinguishable
      (fun adversary n => (singleKeyEvenMansourWordRealGame adversary n).eval)
      (fun adversary n => (evenMansourWordIdealGame adversary n).eval)
      (IsOraclePPT encBool) :=
  ⟨indistinguishable_evenMansourWordRealGame_evenMansourWordIdealGame,
   indistinguishable_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame⟩

/-! ### Reduced-axiom guard for round-trip theorem -/

/--
info: 'Cslib.Crypto.evenMansourDecryptWord_evenMansourEncryptWord' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms evenMansourDecryptWord_evenMansourEncryptWord

end CslibFrontierTests.Crypto.ComputationalEvenMansour

end ComputationalEvenMansourSection

/-! ## ConcreteEvenMansour -/

section ConcreteEvenMansourSection

namespace CslibFrontierTests.Crypto.ConcreteEvenMansour

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.EvenMansour
open scoped NNReal ENNReal

/-- Zero-query boundaries for Even–Mansour: `0` cipher queries or `0` primitive queries yield
exact `0` distinguishing advantage directly from `indistinguishableWithin_*_callBudgets` for both
function-oracle and typed `ProbOracleComp` distinguishers. -/
private theorem em_zero_query_boundaries (adv₁ adv₂ : EvenMansourDistinguisher)
    (prog₁ prog₂ : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) (n p q : ℕ)
    (hc : IsWordCallBounded (adv₁ n []) 0 p) (hp : IsWordCallBounded (adv₂ n []) q 0)
    (hpc : IsProbCallBounded (prog₁ n) 0 p) (hpp : IsProbCallBounded (prog₂ n) q 0) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₁ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ n)) = 0 ∧
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₂ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ n)) = 0 ∧
    Game.advantage (singleKeyEvenMansourProbRealGame (prog₁ n))
      (evenMansourProbIdealGame (prog₁ n)) = 0 ∧
    Game.advantage (evenMansourProbRealGame (prog₂ n))
      (evenMansourProbIdealGame (prog₂ n)) = 0 := by
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le,
    le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · simpa only [evenMansourBound_zero_left] using
      indistinguishableWithin_singleKey_callBudgets n (0, p) adv₁ hc
  · simpa only [evenMansourBound_zero_right] using
      indistinguishableWithin_twoKey_callBudgets n (q, 0) adv₂ hp
  · simpa only [evenMansourBound_zero_left] using
      indistinguishableWithin_singleKeyProb_callBudgets n (0, p) prog₁ hpc
  · simpa only [evenMansourBound_zero_right] using
      indistinguishableWithin_twoKeyProb_callBudgets n (q, 0) prog₂ hpp

/-- On 1-bit blocks (`BitString 1`), every permutation commutes with XOR, so single-key
Even–Mansour collapses to the underlying permutation `π`. -/
private theorem singleKeyEvenMansourEquiv_bitString_one (π : Equiv.Perm (BitString 1))
    (k x : BitString 1) :
    singleKeyEvenMansourEquiv π k x = π x := by
  funext i
  rw [Subsingleton.elim i 0]
  simp only [singleKeyEvenMansourEquiv, evenMansourEquiv_apply, Pi.add_apply, Bool.add_eq_xor]
  by_cases hk : k 0 = false
  · have hkx : x + k = x := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [hk, Bool.add_eq_xor]
    simp [hk, hkx]
  · have hne : x + k ≠ x := by
      intro heq
      have h0 := congrFun heq 0
      cases hx : x 0 <;> simp_all [Pi.add_apply]
    have hπne : π (x + k) 0 ≠ π x 0 := by
      intro h0
      apply π.injective.ne hne
      funext j
      rw [Subsingleton.elim j 0]
      exact h0
    have hkt : k 0 = true := Bool.eq_true_of_not_eq_false hk
    cases h1 : π (x + k) 0 <;> cases h2 : π x 0 <;> simp_all

/-- Explicit `(1, 1)`-query typed randomized distinguisher comparing `E(0)` and `π(0)`. -/
private noncomputable def singleKeyOneBitProbDistinguisher (n : ℕ) :
    ProbOracleComp (EvenMansourSpec (BitString n)) Bool := do
  let yE ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inl (.forward 0))
  let yP ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inr (.forward 0))
  pure (decide (yE = yP))

/-- `singleKeyOneBitProbDistinguisher` makes at most `1` cipher query and `1` primitive
permutation query at every parameter `n`. -/
private theorem isProbCallBounded_singleKeyOneBitProbDistinguisher (n : ℕ) :
    IsProbCallBounded (singleKeyOneBitProbDistinguisher n) 1 1 := by
  have hcost (c : RandomPermutation.PermQuery (BitString n) ⊕
      RandomPermutation.PermQuery (BitString n) → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (singleKeyOneBitProbDistinguisher n)
        (c (Sum.inl (.forward 0)) + c (Sum.inr (.forward 0))) := by
    unfold singleKeyOneBitProbDistinguisher
    refine (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
      (Sum.inl (.forward 0))).bind fun yE => ?_
    simpa only [Nat.add_zero] using
      (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
        (Sum.inr (.forward 0))).bind fun yP => .pure (decide (yE = yP)) 0
  exact ⟨by simpa [cipherCost] using hcost cipherCost,
    by simpa [permCost] using hcost permCost⟩

private theorem eval_singleKeyOneBitProbDistinguisher_real_one :
    singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1) = PMF.pure true := by
  simp only [pmf_norm, singleKeyEvenMansourProbRealGame, singleKeyOneBitProbDistinguisher,
    evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm,
    singleKeyEvenMansourEquiv_bitString_one, decide_true, PMF.bind_const]

private theorem eval_singleKeyOneBitProbDistinguisher_ideal_one :
    (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) true = 2⁻¹ := by
  have hstep : evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1) =
      (PMF.uniformOfFintype (BitString 1)).bind fun a =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b =>
          PMF.pure (decide (a = b)) := by
    simp only [pmf_norm, evenMansourProbIdealGame, singleKeyOneBitProbDistinguisher,
      evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm]
    rw [← RandomPermutation.uniformPerm_map_apply_eq_uniform (0 : BitString 1), PMF.bind_map]
    congr 1 with E : 1
    simp only [Function.comp_apply, PMF.bind_map]
    rfl
  rw [hstep, PMF.bind_apply]
  have hinner (a : BitString 1) :
      ((PMF.uniformOfFintype (BitString 1)).bind fun b => PMF.pure (decide (a = b))) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true (α := BitString 1) a]
    simp [BitString]
  simp only [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At `n = 1`, `singleKeyOneBitProbDistinguisher` achieves exact distinguishing advantage `1 / 2`
between `singleKeyEvenMansourProbRealGame` and `evenMansourProbIdealGame`. -/
private theorem advantage_singleKeyOneBitProbDistinguisher_one :
    Game.advantage (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 := by
  apply NNReal.eq
  rw [Game.coe_advantage]
  unfold Game.succProbability
  rw [eval_singleKeyOneBitProbDistinguisher_real_one, PMF.pure_apply_self, ENNReal.toNNReal_one,
    eval_singleKeyOneBitProbDistinguisher_ideal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

/-- **Non-vacuity (`n = 1`, `(1, 1)`-query exact `1 / 2` separation)**: checks exact `1 / 2`
advantage and refutes `< 1 / 2` under both `WithinProbCallBudgets` and an arbitrary caller-supplied
resource predicate via `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem em_nonvacuity_one_bit_separation :
    Game.advantage
      (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun p n => singleKeyEvenMansourProbRealGame (p n))
      (fun p n => evenMansourProbIdealGame (p n))
      WithinProbCallBudgets (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        singleKeyEvenMansourProbRealGame (prog n))
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        evenMansourProbIdealGame (prog n))
      (fun n (q : ℕ) (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) =>
        IsProbCallBounded (prog n) q q)
      (fun _ (_ : ℕ) => (1 / 3 : ℝ≥0)) :=
  ⟨advantage_singleKeyOneBitProbDistinguisher_one,
    Game.IndistinguishableWithin.not_of_lt 1 (1, 1) singleKeyOneBitProbDistinguisher
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1)
      (by simp only [advantage_singleKeyOneBitProbDistinguisher_one]; norm_num),
    Game.IndistinguishableWithin.not_of_lt 1 (1 : ℕ) singleKeyOneBitProbDistinguisher
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1)
      (by simp only [advantage_singleKeyOneBitProbDistinguisher_one]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteEvenMansour

end ConcreteEvenMansourSection

/-! ## ComputationalLubyRackoff -/

section ComputationalLubyRackoffSection

namespace CslibFrontierTests.Crypto.ComputationalLubyRackoff

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- A toy keyed family: the key masks the input. It is not pseudorandom. -/
def xorFamily (key query : List Bool) : List Bool := List.zipWith Bool.xor key query

theorem xorFamily_polyTime : ComputableInPolyTime
    (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2) (encProd encBits encBits)
      encBits := by
  unfold xorFamily
  polytime

theorem length_xorFamily (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- The Luby–Rackoff cipher of the toy family. -/
abbrev toyCipher : BlockCipher := lubyRackoffCipher xorFamily xorFamily_polyTime length_xorFamily

-- With `n = 1`, the key `[k₁, k₂, k₃]` and block `[u, v]`: `w = u ⊕ k₁ ⊕ v`,
-- `x = v ⊕ k₂ ⊕ w` and `y = w ⊕ k₃ ⊕ x`, so `[false, true]` encrypts to `[false, false]`
-- under the key `[true, true, false]`.
example : toyCipher.encrypt 1 [true, true, false] [false, true] = [false, false] := by decide
example : toyCipher.decrypt 1 [true, true, false] [false, false] = [false, true] := by decide
example : toyCipher.keyLen 5 = 15 := rfl
example : toyCipher.blockLen 5 = 10 := rfl

-- The encryption oracle rejects blocks of the wrong length.
example : toyCipher.prpOracle 1 [true, true, false] [false] = [] := by decide

-- Decryption inverts encryption on valid keys and blocks.
example : toyCipher.decrypt 2 [true, false, false, true, true, true]
    (toyCipher.encrypt 2 [true, false, false, true, true, true] [true, true, false, true]) =
      [true, true, false, true] :=
  toyCipher.decrypt_encrypt 2 _ _ (by decide) (by decide)

-- A malformed block is answered without any query.
example : lubyRackoffQuery 2 [true] = pure [] := by
  simp [lubyRackoffQuery]

/-- The four-round Luby–Rackoff cipher of the toy family. -/
abbrev toyCipher4 : BlockCipher := lubyRackoff4Cipher xorFamily xorFamily_polyTime length_xorFamily

-- A fourth round `(x, y) ↦ (y, x ⊕ k₄ ⊕ y)` follows the three-round output `[false, false]`.
example : toyCipher4.encrypt 1 [true, true, false, true] [false, true] = [false, true] := by
  decide
example : toyCipher4.decrypt 1 [true, true, false, true] [false, true] = [false, true] := by
  decide
example : toyCipher4.keyLen 5 = 20 := rfl

-- The decryption channel of the strong oracle inverts the encryption channel.
example : toyCipher4.strongPRPOracle 1 [true, true, false, true]
    (true, toyCipher4.strongPRPOracle 1 [true, true, false, true] (false, [true, false])) =
      [true, false] := by
  decide

-- A malformed bidirectional query is answered without any query.
example : strongLubyRackoffQuery 2 (true, [true]) = pure [] := by
  simp [strongLubyRackoffQuery]


end CslibFrontierTests.Crypto.ComputationalLubyRackoff

end ComputationalLubyRackoffSection

/-! ## CBCModeUniform -/

section CBCModeUniformSection

namespace CslibFrontierTests.Crypto.CBCModeUniform

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open CslibFrontierTests.Crypto.CTRModeUniform

/-! ### A concrete non-involution `BlockCipher` -/

/-- A toy `BlockCipher` with `keyLen = id` and `blockLen = id`: encryption XORs the key with the
block and reverses the bits; decryption reverses first and then XORs the key. For non-palindromic
keys `encrypt ≠ decrypt`. -/
def revXorCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  encrypt _ k x := (List.zipWith xor k x).reverse
  decrypt _ k y := List.zipWith xor k y.reverse
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt n k x hk hx := by simp [hk, hx]
  length_decrypt n k y hk hy := by simp [hk, hy]
  decrypt_encrypt n k x hk hx := by
    rw [List.reverse_reverse]
    exact BitString.zipWith_xor_self_left k x (hk.trans hx.symm)
  encrypt_decrypt n k y hk hy := by
    rw [BitString.zipWith_xor_self_left k y.reverse (by simp [hk, hy]), List.reverse_reverse]

/-- Under key `[true, false]` (`n = 2`), encryption and decryption of `revXorCipher` are distinct
operations: `encrypt 2 [true, false] [false, false] = [false, true]` whereas
`decrypt 2 [true, false] [false, false] = [true, false]`. -/
example :
    revXorCipher.encrypt 2 [true, false] [false, false] = [false, true] ∧
    revXorCipher.decrypt 2 [true, false] [false, false] = [true, false] := by
  decide

/-- Concrete 3-block CBC encryption and decryption from `iv = [true, true]` under `revXorCipher`
with key `[true, false]`, plus rejection of malformed ciphertexts. -/
example :
    let enc := fun k x => revXorCipher.encrypt k.length k x
    let dec := fun k y => revXorCipher.decrypt k.length k y
    let iv := [true, true]
    let k := [true, false]
    let msg := [true, false, false, true, true, true]
    let ct := iv ++ cbcWordBody enc 2 k iv msg
    cbcWordDecrypt dec 2 k ct = some msg ∧
      cbcWordDecrypt dec 2 k [] = none ∧
      cbcWordDecrypt dec 2 k [true, true, false] = none := by
  decide

/-- Round-trip decryption for `revXorCipher` on a 3-block message over all random IVs in support. -/
example {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (revXorCipher.cbcEncrypt 2 [true, false]
      [true, false, false, true, true, true])).support) :
    revXorCipher.cbcDecrypt 2 [true, false] ct =
      some [true, false, false, true, true, true] :=
  revXorCipher.cbcDecrypt_cbcEncrypt (n := 2) (k := [true, false]) rfl (by decide) hct

/-! ### Efficiency certificates for honest algorithms and reduction -/

/-- `revXorCipher.cbcEncrypt` is uniformly strict PPT. -/
example :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ((n, k, msg) : ℕ × List Bool × List Bool) => revXorCipher.cbcEncrypt n k msg) :=
  revXorCipher.isPPTOn_cbcEncrypt

/-- `revXorCipher.cbcDecrypt` is computable in polynomial time. -/
example :
    ComputableInPolyTime
      (fun ((n, k, ct) : ℕ × List Bool × List Bool) => revXorCipher.cbcDecrypt n k ct)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  revXorCipher.computableInPolyTime_cbcDecrypt

/-- The block-cipher reduction built from `oneBlockAdversary` is uniform strict oracle PPT. -/
example :
    IsOraclePPT encBool (revXorCipher.cbcToPrpDistinguisher oneBlockAdversary false) :=
  revXorCipher.isOraclePPT_cbcToPrpDistinguisher isOraclePPT_oneBlockAdversary false

/-! ### Non-vacuous concrete bound at `n = 16` -/

/-- At `n = 16`, the concrete block-cipher CPA bound for `revXorCipher` and
`oneBlockAdversary` (`Q = 1`, `L = 50`) has additive term
`4 * (50.choose 2 / 2 ^ 16) = 4900 / 65536 < 1`. -/
example :
    (Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (revXorCipher.blockLen m))
        (fun m => BitString.sampleList (revXorCipher.keyLen m))
        revXorCipher.cbcEncrypt oneBlockAdversary false 16))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (revXorCipher.blockLen m))
        (fun m => BitString.sampleList (revXorCipher.keyLen m))
        revXorCipher.cbcEncrypt oneBlockAdversary true 16)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (revXorCipher.prpRealGame
            (revXorCipher.cbcToPrpDistinguisher oneBlockAdversary false) 16))
        (ProbComp.eval
          (prpIdealGame revXorCipher.blockLen
            (revXorCipher.cbcToPrpDistinguisher oneBlockAdversary false) 16)) : ℝ) +
      (Game.advantage
        (ProbComp.eval
          (revXorCipher.prpRealGame
            (revXorCipher.cbcToPrpDistinguisher oneBlockAdversary true) 16))
        (ProbComp.eval
          (prpIdealGame revXorCipher.blockLen
            (revXorCipher.cbcToPrpDistinguisher oneBlockAdversary true) 16)) : ℝ) +
      4 * (((1 * 50).choose 2 : ℝ) / 2 ^ revXorCipher.blockLen 16) ∧
    4 * (((1 * 50).choose 2 : ℝ) / 2 ^ revXorCipher.blockLen 16) < 1 :=
  ⟨revXorCipher.advantage_cbcEncrypt_le oneBlockAdversary
      (isQueryBounded_oneBlockAdversary 16) (queriesSatisfy_oneBlockAdversary 16),
    by norm_num [revXorCipher, Nat.choose]⟩

/-! ### Asymptotic security theorem (including non-`id` Luby–Rackoff instantiation) -/

open scoped NNReal in
/-- Random-IV CBC mode is CPA-secure for every `BlockCipher.PRP` with super-polynomial block space
([BonehShoup2023], Theorem 5.4). -/
example {E : BlockCipher} (hprp : E.PRP)
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt :=
  hprp.indcpa_cbcEncrypt hneg

/-- End-to-end instantiation of Theorems 4.9 + 5.4 with non-`id` key and block schedules: for any
`PseudorandomFunction family`, random-IV CBC mode over the 3-round Luby–Rackoff cipher
(`keyLen n = 3 * n`, `blockLen n = 2 * n`) is CPA-secure. -/
example {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    let E := lubyRackoffCipher family hfamily.polyTime hfamily.length_eq
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt :=
  hfamily.prp_lubyRackoffCipher.indcpa_cbcEncrypt
    (negligible_inv_two_pow_comp_of_le fun n => by dsimp only [lubyRackoffCipher]; omega)

/-! ### Insecurity of random-IV CBC with the identity block cipher -/

/-- **Non-vacuity of the `BlockCipher.PRP` hypothesis:** with `cbcIdBlockCipher`
(`encrypt _ _ x = x`), random-IV CBC mode `cbcIdBlockCipher.cbcEncrypt` is **not** CPA-secure
(`cbcTwoBlockIdWordAttack` achieves advantage `1` for every `n ≥ 1`). -/
theorem not_indcpa_cbcEncrypt_idBlockCipher :
    ¬ SymmetricINDCPAOn (fun n => blockPairValid (cbcIdBlockCipher.blockLen n))
      (fun n => BitString.sampleList (cbcIdBlockCipher.keyLen n))
      cbcIdBlockCipher.cbcEncrypt := by
  intro hsec
  have hneg := (hsec cbcTwoBlockIdWordAttack isOraclePPT_cbcTwoBlockIdWordAttack).shift 1
  exact not_negligible_const (c := 1) one_ne_zero
    (by simpa only [advantage_cbcEncrypt_cbcIdBlockCipher_eq_one] using hneg)

end CslibFrontierTests.Crypto.CBCModeUniform

end CBCModeUniformSection

/-! ## CBCModeConcrete -/

section CBCModeConcreteSection

namespace CslibFrontierTests.Crypto.CBCModeConcrete

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

example :
    Game.advantage
      (cbcCpaGame (fun f : BitString 4 → BitString 4 => f) 2 false
        (cbcTwoBlockIdBlockAdversary 4))
      (cbcCpaGame (fun f : BitString 4 → BitString 4 => f) 2 true
        (cbcTwoBlockIdBlockAdversary 4)) ≤ 2 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) ∧
    Game.advantage
      (cbcCpaGame (fun π : Equiv.Perm (BitString 4) => ⇑π) 2 false
        (cbcTwoBlockIdBlockAdversary 4))
      (cbcCpaGame (fun π : Equiv.Perm (BitString 4) => ⇑π) 2 true
        (cbcTwoBlockIdBlockAdversary 4)) ≤ 4 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) ∧
    4 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) < 1 :=
  ⟨cbcRandomFunction_indistinguishableWithin (fun _ => 2) 4 2 cbcTwoBlockIdBlockAdversary
      (isCostBounded_cbcTwoBlockIdBlockAdversary 3),
   cbcRandomPermutation_indistinguishableWithin (fun _ => 2) 4 2 cbcTwoBlockIdBlockAdversary
      (isCostBounded_cbcTwoBlockIdBlockAdversary 3),
   by rw [← NNReal.coe_lt_coe]; norm_num [Nat.choose]⟩

example {Key : ℕ → Type} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (F : (n : ℕ) → Key n → BitString n → BitString n)
    (hPRF : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRF.realExperiment (F n) R))
        (ProbComp.eval (PRF.idealExperiment R)) ≤ (1 / 8 : ℝ≥0)) :
    Game.advantage
      (cbcCpaGame (F 4) 2 false (cbcTwoBlockIdBlockAdversary 4))
      (cbcCpaGame (F 4) 2 true (cbcTwoBlockIdBlockAdversary 4)) ≤
      2 * (1 / 8 : ℝ≥0) + 2 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) ∧
    2 * (1 / 8 : ℝ≥0) + 2 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) < 1 :=
  ⟨cbcCpaGame_prf_indistinguishableWithin F (fun _ => 2) hPRF 4 2
      cbcTwoBlockIdBlockAdversary (isCostBounded_cbcTwoBlockIdBlockAdversary 3),
   by rw [← NNReal.coe_lt_coe]; norm_num [Nat.choose]⟩

example {Key : ℕ → Type} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (E : (n : ℕ) → Key n → Equiv.Perm (BitString n))
    (hPRP : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRP.realExperiment (E n) R))
        (ProbComp.eval (PRP.idealExperiment R)) ≤ (1 / 8 : ℝ≥0)) :
    Game.advantage
      (cbcCpaGame (fun k => ⇑(E 4 k)) 2 false (cbcTwoBlockIdBlockAdversary 4))
      (cbcCpaGame (fun k => ⇑(E 4 k)) 2 true (cbcTwoBlockIdBlockAdversary 4)) ≤
      2 * (1 / 8 : ℝ≥0) + 4 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) ∧
    2 * (1 / 8 : ℝ≥0) + 4 * (((2 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 4) < 1 :=
  ⟨cbcCpaGame_prp_indistinguishableWithin E (fun _ => 2) hPRP 4 2
      cbcTwoBlockIdBlockAdversary (isCostBounded_cbcTwoBlockIdBlockAdversary 3),
   by rw [← NNReal.coe_lt_coe]; norm_num [Nat.choose]⟩

example :
    blockPairValid 16 (List.replicate 16 false) (List.replicate 16 false) = true ∧
    (encProd encBits encBits (List.replicate 16 false, List.replicate 16 false)).length = 49 ∧
    cbcCollisionError (2 * 49) 16 ≤ 2 * (((2 * 49 : ℕ) : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ 16) ∧
    cbcConcreteError (1 / 8) 2 49 16 < 1 :=
  ⟨by decide, by decide, cbcCollisionError_le_two_mul_sq (2 * 49) 16,
   cbcConcreteError_lt_one_of_bounds (Q := 2) (L := 49) (w := 16) (by norm_num) (by decide)⟩

private abbrev perm16Card : ℕ := Fintype.card (Equiv.Perm (BitString 16))
private abbrev perm16KeyLen : ℕ := 16 * 2 ^ 16 + 3

private noncomputable def perm16OfIndex (i : Fin perm16Card) : Equiv.Perm (BitString 16) :=
  (Fintype.equivFin (Equiv.Perm (BitString 16))).symm i

private noncomputable def perm16OfKey (key : List Bool) : Equiv.Perm (BitString 16) :=
  perm16OfIndex ⟨BitString.binaryValue key % perm16Card, Nat.mod_lt _ Fintype.card_pos⟩

private def encFinNat (m : ℕ) : Fin m ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

private theorem computableInPolyTime_perm16Action
    (g : Equiv.Perm (BitString 16) → Equiv.Perm (BitString 16)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.ofFn (g (perm16OfKey p.2.1) (BitString.ofList 16 p.2.2)))
      (encProd encUnary (encProd encBits encBits)) encBits := by
  have hidx : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (⟨BitString.binaryValue p.2.1 % perm16Card, Nat.mod_lt _ Fintype.card_pos⟩ :
          Fin perm16Card))
      (encProd encUnary (encProd encBits encBits)) (encFinNat perm16Card) :=
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.bitsBinaryValue.comp
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')))
      (ComputableInPolyTime.const perm16Card)).of_enc_eq fun _ => rfl
  have hblk : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => BitString.ofList 16 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encBitString 16) :=
    (Decoder.bitString 16).computableInPolyTime.comp
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
  exact (ComputableInPolyTime.of_finite
    (fun q : Fin perm16Card × BitString 16 => List.ofFn (g (perm16OfIndex q.1) q.2))).comp
    (hidx.prod hblk)

/-- Constant-block-length (`16`-bit) long-key `BlockCipher` indexing `Equiv.Perm (BitString 16)`
modulo `(2 ^ 16)!` using `16 * 2 ^ 16 + 3` key bits, unconditionally within statistical distance
`1 / 8` of a uniform `16`-bit permutation against arbitrary query-bounded adversaries. -/
private noncomputable def perm16Cipher : BlockCipher where
  keyLen _ := perm16KeyLen
  blockLen _ := 16
  keyLen_polyTime := ComputableInPolyTime.const _
  blockLen_polyTime := ComputableInPolyTime.const _
  encrypt _ key block := List.ofFn (perm16OfKey key (BitString.ofList 16 block))
  decrypt _ key block := List.ofFn ((perm16OfKey key).symm (BitString.ofList 16 block))
  encrypt_polyTime := computableInPolyTime_perm16Action id
  decrypt_polyTime := computableInPolyTime_perm16Action Equiv.symm
  length_encrypt _ _ _ _ _ := List.length_ofFn
  length_decrypt _ _ _ _ _ := List.length_ofFn
  decrypt_encrypt _ key block _ hblk := by
    simp only [BitString.ofList_ofFn, Equiv.symm_apply_apply, BitString.ofFn_ofList hblk]
  encrypt_decrypt _ key block _ hblk := by
    simp only [BitString.ofList_ofFn, Equiv.apply_symm_apply, BitString.ofFn_ofList hblk]

private theorem perm16Cipher_prp_withinQueries :
    Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (perm16Cipher.prpRealGame A m))
      (fun A m => ProbComp.eval (prpIdealGame perm16Cipher.blockLen A m))
      Game.WithinQueries (fun _ _ => 1 / 8) := by
  intro m _ adversary _
  have : NeZero perm16Card := ⟨Fintype.card_ne_zero⟩
  let cont (r : ℕ) : Game := ProbComp.eval ((adversary m []).run fun req =>
    pure (randomPermOracle 16
      (perm16OfIndex ⟨r % perm16Card, Nat.mod_lt _ Fintype.card_pos⟩) req.2))
  have hreal : ProbComp.eval (perm16Cipher.prpRealGame adversary m) =
      (ProbComp.eval (ProbComp.sampleModNat perm16KeyLen perm16Card)).bind cont := by
    simp only [BlockCipher.prpRealGame, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
      ProbComp.eval_bind, ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map,
      Function.comp_def, perm16Cipher]
    refine PMF.bind_congr_on_support _ _ _ fun key _ => ?_
    congr 2
    funext req
    simp only [BlockCipher.prpOracle, randomPermOracle, randomFunctionOracle, perm16OfKey,
      Nat.mod_mod]
  have hideal : ProbComp.eval (prpIdealGame perm16Cipher.blockLen adversary m) =
      (PMF.uniformOfFintype (Fin perm16Card)).bind fun i => cont i.val := by
    simp only [prpIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    change (PMF.uniformOfFintype (Equiv.Perm (BitString 16))).bind
        (fun a => ProbComp.eval ((adversary m []).run fun req =>
          pure (randomPermOracle 16 a req.2))) = _
    rw [← Probability.PMF.uniformOfFintype_map_equiv
        (Fintype.equivFin (Equiv.Perm (BitString 16))).symm, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
    simp only [cont, Function.comp_def, perm16OfIndex, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  dsimp only
  rw [hreal, hideal]
  refine (Game.advantage_bind_sampleModNat_fin_le perm16KeyLen perm16Card cont).trans ?_
  have hcard : perm16Card ≤ 2 ^ (16 * 2 ^ 16) := by
    have hfact : perm16Card = (2 ^ 16).factorial := by
      simp only [perm16Card, Fintype.card_perm, BitString.card]
    rw [hfact, pow_mul]
    exact Nat.factorial_le_pow (2 ^ 16)
  have hmul : 8 * perm16Card ≤ 2 ^ perm16KeyLen := by
    calc 8 * perm16Card ≤ 2 ^ 3 * 2 ^ (16 * 2 ^ 16) := by omega
      _ = 2 ^ perm16KeyLen := by rw [← pow_add, add_comm]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ≥0) < 8), one_mul, mul_comm]
  exact_mod_cast hmul

/-- Positive unconditional witness for `BlockCipher.cbcEncrypt_indistinguishableWithin_queries`:
for the concrete `16`-bit long-key cipher `perm16Cipher` and concrete `IsOraclePPT` distinguisher
`cbcTwoQueryCollisionAttack perm16Cipher` in `CBCWithinQueries 16 (2, 49)`, CPA advantage is
sandwiched strictly between `0 < 2 ^ (-16)` and `cbcConcreteError (1 / 8) 2 49 16 < 1`. -/
example :
    ((2 : ℝ≥0) ^ 16)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (perm16Cipher.blockLen m))
          (fun m => BitString.sampleList (perm16Cipher.keyLen m))
          perm16Cipher.cbcEncrypt (cbcTwoQueryCollisionAttack perm16Cipher) false 16))
        (ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (perm16Cipher.blockLen m))
          (fun m => BitString.sampleList (perm16Cipher.keyLen m))
          perm16Cipher.cbcEncrypt (cbcTwoQueryCollisionAttack perm16Cipher) true 16)) ∧
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn
        (fun m => blockPairValid (perm16Cipher.blockLen m))
        (fun m => BitString.sampleList (perm16Cipher.keyLen m))
        perm16Cipher.cbcEncrypt (cbcTwoQueryCollisionAttack perm16Cipher) false 16))
      (ProbComp.eval (symmetricCPAGameOn
        (fun m => blockPairValid (perm16Cipher.blockLen m))
        (fun m => BitString.sampleList (perm16Cipher.keyLen m))
        perm16Cipher.cbcEncrypt (cbcTwoQueryCollisionAttack perm16Cipher) true 16)) ≤
      cbcConcreteError (1 / 8) 2 49 16 ∧
    cbcConcreteError (1 / 8) 2 49 16 < 1 :=
  ⟨inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack perm16Cipher (n := 16) (by decide),
   perm16Cipher.cbcEncrypt_indistinguishableWithin_queries
     perm16Cipher_prp_withinQueries 16 (2, 49) (cbcTwoQueryCollisionAttack perm16Cipher)
     (cbcWithinQueries_twoQueryCollisionAttack perm16Cipher 16),
   cbcConcreteError_lt_one_of_bounds (Q := 2) (L := 49) (w := 16) (by norm_num) (by decide)⟩

/-- Concrete `2`-query XOR distinguisher refuting `revXorCipher` as a PRP: queries `0^m` and `1^m`
and tests whether the bitwise XOR of the two replies equals `1^m`. -/
private def revXorTwoQueryDist : OracleDistinguisher :=
  fun m _ => do
    let y₀ ← ProbOracleComp.query ((), List.replicate m false)
    let y₁ ← ProbOracleComp.query ((), List.replicate m true)
    return decide (List.zipWith xor y₀ y₁ = List.replicate m true)

private theorem withinQueries_revXorTwoQueryDist {m q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries m q revXorTwoQueryDist :=
  (ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono hq

private theorem eval_prpRealGame_revXorTwoQueryDist (m : ℕ) :
    ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame revXorTwoQueryDist m) =
      PMF.pure true := by
  simp only [BlockCipher.prpRealGame, revXorTwoQueryDist, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
    (PMF.bind_const _ _)
  have hkLen : key.length = m := BitString.length_of_mem_support_uniformList hkey
  simp only [BlockCipher.prpOracle, CBCModeUniform.revXorCipher, id_eq, List.length_replicate,
    ↓reduceIte]
  rw [decide_eq_true]
  refine List.ext_getElem (by simp [hkLen]) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_zipWith, List.getElem_reverse, List.length_zipWith,
    List.length_replicate, hkLen, min_self, List.getElem_replicate, Bool.xor_false, Bool.xor_true,
    Bool.xor_not_self]

private def revXorPairEmb {m : ℕ} (hm : 1 ≤ m) : Fin 2 ↪ BitString m :=
  ⟨fun b => if b = 0 then (fun _ => false) else (fun _ => true), by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (Bool.false_ne_true (congrFun hab ⟨0, hm⟩))
    · exact False.elim (Bool.false_ne_true.symm (congrFun hab ⟨0, hm⟩))
    · rfl⟩

private theorem eval_prpIdealGame_revXorTwoQueryDist {m : ℕ} (hm : 1 ≤ m) :
    let _ : Nonempty (Fin 2 ↪ BitString m) := ⟨revXorPairEmb hm⟩
    ProbComp.eval (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist m) =
      (PMF.uniformOfFintype (Fin 2 ↪ BitString m)).map
        (fun f => decide (f 1 = fun i => !(f 0 i))) := by
  have : Nonempty (Fin 2 ↪ BitString m) := ⟨revXorPairEmb hm⟩
  have hmap := Cslib.Probability.uniformPerm_map_embedding_eq_uniform (revXorPairEmb hm)
  have hcompl (a b : BitString m) :
      (List.zipWith xor (List.ofFn a) (List.ofFn b) = List.replicate m true) ↔
        b = fun i => !(a i) := by
    constructor
    · intro h
      funext i
      have hi : (List.zipWith xor (List.ofFn a) (List.ofFn b))[i.val]'(by simp) =
          (List.replicate m true)[i.val]'(by simp) := by simp only [h]
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_replicate] at hi
      cases h1 : a i <;> cases h2 : b i <;> simp [h1, h2] at hi ⊢
    · rintro rfl
      refine List.ext_getElem (by simp) fun i _ hi => ?_
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_replicate, Bool.xor_not_self]
  simp only [prpIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [CBCModeUniform.revXorCipher, id_eq, revXorTwoQueryDist, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, randomPermOracle, randomFunctionOracle,
    List.length_replicate, ↓reduceIte]
  rw [← hmap, PMF.map_comp]
  change (PMF.uniformOfFintype (Equiv.Perm (BitString m))).map _ = _
  refine congrArg (PMF.map · _) (funext fun π => ?_)
  have h0 : BitString.ofList m (List.replicate m false) = revXorPairEmb hm 0 :=
    funext fun i => by simp only [BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]; rfl
  have h1 : BitString.ofList m (List.replicate m true) = revXorPairEmb hm 1 :=
    funext fun i => by simp only [BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, i.isLt, ↓reduceIte, Option.getD_some]; rfl
  simp only [Function.comp_def, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    h0, h1, decide_eq_decide, hcompl]
  exact Iff.rfl

private theorem eval_prpIdealGame_revXorTwoQueryDist_true {m : ℕ} (hm : 1 ≤ m) :
    ProbComp.eval (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist m) true =
      ((2 ^ m - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have : Nonempty (Fin 2 ↪ BitString m) := ⟨revXorPairEmb hm⟩
  let mkComp (y : BitString m) : Fin 2 ↪ BitString m :=
    ⟨fun b => if b = 0 then y else (fun i => !(y i)), by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · have h0 := congrFun hab ⟨0, hm⟩; cases h : y ⟨0, hm⟩ <;> simp [h] at h0
      · have h0 := congrFun hab ⟨0, hm⟩; cases h : y ⟨0, hm⟩ <;> simp [h] at h0
      · rfl⟩
  have hfilter : (Finset.univ.filter fun f : Fin 2 ↪ BitString m => f 1 = fun i => !(f 0 i)) =
      Finset.univ.image mkComp := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hf => ⟨f 0, ?_⟩, fun ⟨y, hy⟩ => hy ▸ rfl⟩
    ext b i
    fin_cases b
    · rfl
    · exact congrFun hf.symm i
  have hmkInj : Function.Injective mkComp := fun _ _ h =>
    congrArg (fun f : Fin 2 ↪ BitString m => f 0) h
  have hcard : Fintype.card (Fin 2 ↪ BitString m) = 2 ^ m * (2 ^ m - 1) := by
    simp only [Fintype.card_embedding_eq, Fintype.card_fin, BitString.card,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, one_mul, mul_comm]
  rw [eval_prpIdealGame_revXorTwoQueryDist hm, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (∑ f : Fin 2 ↪ BitString m,
        if true = decide (f 1 = fun i => !(f 0 i)) then
          (((2 : ℝ≥0∞) ^ m * ((2 ^ m - 1 : ℕ) : ℝ≥0∞))⁻¹) else 0) =
      ((Finset.univ.filter fun f : Fin 2 ↪ BitString m => f 1 = fun i => !(f 0 i)).card : ℝ≥0∞) *
        (((2 : ℝ≥0∞) ^ m * ((2 ^ m - 1 : ℕ) : ℝ≥0∞))⁻¹) by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 3; ext f; simp]
  rw [hfilter, Finset.card_image_of_injective _ hmkInj, Finset.card_univ, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

private theorem advantage_revXorTwoQueryDist {m : ℕ} (hm : 1 ≤ m) :
    Game.advantage
        (ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame revXorTwoQueryDist m))
        (ProbComp.eval
          (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist m)) =
      1 - ((2 ^ m - 1 : ℕ) : ℝ≥0)⁻¹ := by
  rw [eval_prpRealGame_revXorTwoQueryDist, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability, eval_prpIdealGame_revXorTwoQueryDist_true hm]
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Negative `2`-query witness for `revXorCipher`: `revXorTwoQueryDist` achieves exact PRP
advantage `2 / 3` at `m = 2` and `65534 / 65535` at `m = 16`, refuting both the constant `1 / 8`
bound at `(m, q) = (2, 2)` and the gated `(m = 16 ∧ q ≤ 6)` bound at `(m, q) = (16, 2)`. -/
example :
    Game.advantage
        (ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame revXorTwoQueryDist 2))
        (ProbComp.eval
          (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist 2)) = 2 / 3 ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame A m))
      (fun A m => ProbComp.eval (prpIdealGame CBCModeUniform.revXorCipher.blockLen A m))
      Game.WithinQueries (fun _ _ => 1 / 8)) ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame A m))
      (fun A m => ProbComp.eval (prpIdealGame CBCModeUniform.revXorCipher.blockLen A m))
      Game.WithinQueries (fun m q => if m = 16 ∧ q ≤ 6 then 1 / 8 else 1)) := by
  have hadv2 :
      Game.advantage
          (ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame revXorTwoQueryDist 2))
          (ProbComp.eval
            (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist 2)) = 2 / 3 := by
    rw [advantage_revXorTwoQueryDist (by decide)]
    exact tsub_eq_of_eq_add (by norm_num)
  have hadv16 :
      Game.advantage
          (ProbComp.eval (CBCModeUniform.revXorCipher.prpRealGame revXorTwoQueryDist 16))
          (ProbComp.eval
            (prpIdealGame CBCModeUniform.revXorCipher.blockLen revXorTwoQueryDist 16)) =
        65534 / 65535 := by
    rw [advantage_revXorTwoQueryDist (by decide)]
    exact tsub_eq_of_eq_add (by norm_num)
  exact ⟨hadv2,
    Game.IndistinguishableWithin.not_of_lt 2 2 revXorTwoQueryDist
      (withinQueries_revXorTwoQueryDist le_rfl) (hadv2.symm ▸ by norm_num),
    Game.IndistinguishableWithin.not_of_lt 16 2 revXorTwoQueryDist
      (withinQueries_revXorTwoQueryDist le_rfl) (by rw [hadv16]; norm_num)⟩

example :
    (¬ Game.IndistinguishableWithin
        (fun A m => cbcCpaGame (fun (_ : Unit) (x : BitString m) => x) 2 false (A m))
        (fun A m => cbcCpaGame (fun (_ : Unit) (x : BitString m) => x) 2 true (A m))
        (CBCBlockWithin (fun _ => 2)) (fun _ _ => 1 / 2)) ∧
    (¬ Game.IndistinguishableWithin
        (fun A m => cbcCpaGame (fun (_ : Unit) => ⇑(Equiv.refl (BitString m))) 1 false (A m))
        (fun A m => cbcCpaGame (fun (_ : Unit) => ⇑(Equiv.refl (BitString m))) 1 true (A m))
        (CBCBlockWithin (fun _ => 1)) (fun _ _ => 0)) ∧
    (¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A false m))
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A true m))
        CBCWithinQueries (fun _ _ => 1 / 2)) ∧
    (¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A false m))
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A true m))
        CBCWithinQueries (fun _ _ => 1 / 4)) :=
  ⟨Game.IndistinguishableWithin.not_of_lt 1 2 cbcTwoBlockIdBlockAdversary
      (isCostBounded_cbcTwoBlockIdBlockAdversary 0)
      ((advantage_cbcCpaGame_id_eq_one 0).symm ▸ (by norm_num : (1 / 2 : ℝ≥0) < 1)),
   Game.IndistinguishableWithin.not_of_lt 1 2 (cbcIVCollisionBlockAdversary 1)
      (isCostBounded_cbcIVCollisionBlockAdversary 1 0)
      ((advantage_cbcCpaGame_ivCollision_eq (fun _ : Unit => Equiv.refl (BitString 1)) 1).symm ▸
        (by
          rw [pow_one, tsub_tsub_cancel_of_le (inv_le_one_of_one_le₀ (by norm_num))]
          positivity)),
   Game.IndistinguishableWithin.not_of_lt 1 (1, 7) cbcTwoBlockIdWordAttack
      (cbcWithinQueries_twoBlockIdWordAttack 1)
      ((advantage_cbcEncrypt_cbcIdBlockCipher_eq_one 0).symm ▸ (by norm_num : (1 / 2 : ℝ≥0) < 1)),
   Game.IndistinguishableWithin.not_of_lt 1 (2, 4) (cbcTwoQueryCollisionAttack cbcIdBlockCipher)
      (cbcWithinQueries_twoQueryCollisionAttack cbcIdBlockCipher 1)
      (lt_of_lt_of_le (by rw [← NNReal.coe_lt_coe]; simp [cbcIdBlockCipher]; norm_num)
        (inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack cbcIdBlockCipher (n := 1)
          (by decide)))⟩

example : IsOraclePPT encBool (cbcTwoQueryCollisionAttack cbcIdBlockCipher) :=
  isOraclePPT_cbcTwoQueryCollisionAttack cbcIdBlockCipher

end CslibFrontierTests.Crypto.CBCModeConcrete

end CBCModeConcreteSection

/-! ## ConcreteNonceCtrRealIdeal -/

section ConcreteNonceCtrRealIdealSection

namespace CslibFrontierTests.Crypto.ConcreteNonceCtrRealIdeal

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- One CPA query on the one-block message pair `(0ⁿ, 1ⁿ)` with empty nonce. -/
private def oneBlockCPAAdv : OracleDistinguisher :=
  fun n _ => do
    let _ ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
      (⟨List.replicate n false, List.replicate n true⟩, (), []))
    pure false

private theorem isQueryBounded_oneBlockCPAAdv (n : ℕ) : (oneBlockCPAAdv n []).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.bind (n := 1) (m := 0) (ProbOracleComp.IsQueryBounded.query _)
    fun _ => .pure _ 0

/-- At every parameter `n`, the adversary is in the budget of one query of one `n`-bit block. -/
example (n : ℕ) : NonceCTRWithinQueries n (1, 1) oneBlockCPAAdv := by
  refine ⟨isQueryBounded_oneBlockCPAAdv n, OracleComp.QueriesSatisfy.bind
    (ProbOracleComp.QueriesSatisfy.query ?_) fun _ => .pure _⟩
  intro pair d nonce h
  rw [OracleCodec.decodeQuery_encodeQuery] at h
  cases h
  simp only [List.length_replicate]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.div_self hn]

example : AEWithinQueries 2 (1, 0) (SymmetricCipher.cpaToAEAdversary id false oneBlockCPAAdv) :=
  aeWithinQueries_cpaToAEAdversary id false (isQueryBounded_oneBlockCPAAdv 2)

/-- External-module unfolding witness for `unscaledNonceCTRAdversary`. -/
example (n : ℕ) (aux : List Bool) :
    unscaledNonceCTRAdversary n aux = (do
      let z2 := List.replicate (2 * n) false
      let m1 := List.replicate n true ++ List.replicate n false
      let q₀ := Turing.MultiTapeTM.delimit z2 ++ Turing.MultiTapeTM.delimit z2 ++
        BitString.lowBits n 0
      let q₁ := Turing.MultiTapeTM.delimit z2 ++ Turing.MultiTapeTM.delimit m1 ++
        BitString.lowBits n 1
      let r₁ ← List.take (2 * n + 1) <$> ProbOracleComp.query ((), q₀)
      let r₂ ← List.take (2 * n + 1) <$> ProbOracleComp.query ((), q₁)
      return ((r₂.drop 1).take n == (r₁.drop 1).drop n)) := rfl

/-- External-module unfolding witnesses for `nonceCTRToPRF`, `nonceCTRSimView`, and
`nonceCTRHandler`. -/
example (nonceLen : ℕ → ℕ) (adv : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    nonceCTRToPRF nonceLen adv n aux = (do
      let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
      (· == b) <$> nonceCTRSimView nonceLen adv b n aux) := rfl

example (nonceLen : ℕ → ℕ) (adv : OracleDistinguisher) (b : Bool) (n : ℕ) (aux : List Bool) :
    nonceCTRSimView nonceLen adv b n aux = (do
      let (guess, ok, _) ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (nonceCTRHandler nonceLen n b))
          (adv n [])).run (true, [])
      return (ok && guess)) := rfl

example (nonceLen : ℕ → ℕ) (n : ℕ) (b : Bool) :
    nonceCTRHandler nonceLen n b ((), []) (true, []) = pure ([], (true, [])) := rfl

/-- Direct composition of `Game.IndistinguishableWithin.not_of_lt` with
`nonceCTRWithinQueries_unscaledNonceCTRAdversary` and
`advantage_cpaExperiment_unscaledNonceCTRAdversary`. -/
example (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (n : ℕ) (hn : 1 ≤ n) {ε : ℕ → ℕ × ℕ → NNReal} (hε : ε n (2, 2) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval ((unscaledNonceCTRCipher family k).cpaExperiment
          (BitString.sampleList k) (blockPairValid k) (nonceCTRValidNonce id k)
          (NonceCipher.unitCPACodec.adapt (adv k [])) false))
        (fun adv k => ProbComp.eval ((unscaledNonceCTRCipher family k).cpaExperiment
          (BitString.sampleList k) (blockPairValid k) (nonceCTRValidNonce id k)
          (NonceCipher.unitCPACodec.adapt (adv k [])) true))
        NonceCTRWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (2, 2) unscaledNonceCTRAdversary
    (nonceCTRWithinQueries_unscaledNonceCTRAdversary n)
    ((advantage_cpaExperiment_unscaledNonceCTRAdversary hlen hn).symm ▸ hε)

/-- Word-level `3`-wise independent Boolean affine family using `n * n + n`-bit keys on `n`-bit
inputs (`BitString.LinearHash.wordAffineHash`). -/
private def affineWordFamily (key query : List Bool) : List Bool :=
  BitString.LinearHash.wordAffineHash query.length key query

private theorem nonceCTR_affineWordFamily_withinQueries (nonceLen : ℕ → ℕ)
    (hs : ∀ n, nonceLen n ≤ n) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((nonceCTRCipher affineWordFamily n (nonceLen n)).cpaExperiment
        (BitString.sampleList (n * n + n)) (nonceCTRValid nonceLen n)
        (nonceCTRValidNonce nonceLen n) (NonceCipher.unitCPACodec.adapt (adv n [])) false))
      (fun adv n => ProbComp.eval ((nonceCTRCipher affineWordFamily n (nonceLen n)).cpaExperiment
        (BitString.sampleList (n * n + n)) (nonceCTRValid nonceLen n)
        (nonceCTRValidNonce nonceLen n) (NonceCipher.unitCPACodec.adapt (adv n [])) true))
      NonceCTRWithinQueries (fun _ r => 2 * (if r.1 * r.2 ≤ 3 then (0 : ℝ≥0) else 1)) := by
  refine nonceCTR_indistinguishableWithin_queries affineWordFamily (fun n => n * n + n)
    (fun _ _ _ _ hq => by simp [affineWordFamily, hq]) nonceLen hs
    (εPRF := fun _ q => if q ≤ 3 then (0 : ℝ≥0) else 1) fun n q adv hq => ?_
  by_cases hq3 : q ≤ 3
  · simp only [hq3, ↓reduceIte]
    have hF : (fun (k : BitString (n * n + n)) (x : BitString n) =>
        BitString.ofList n (affineWordFamily (List.ofFn k) (List.ofFn x))) =
      fun k x => BitString.LinearHash.affineHash
        (BitString.LinearHash.affineSeedEquiv n n k) x := by
      funext k x
      simp [affineWordFamily, BitString.LinearHash.wordAffineHash_eq_ofFn]
    rw [hF, ← PRF.idealExperiment_adapt]
    exact (PRF.prfAdvantage_eq_zero_of_isKWiseIndependentHash
      ((BitString.LinearHash.isThreeWiseIndependentHash_affineHash n n).comp_seedEquiv
        (BitString.LinearHash.affineSeedEquiv n n))
      ((OracleCodec.bitString n).isQueryBounded_adapt hq) hq3).le
  · simp only [hq3, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- One-query `2`-block CPA adversary (exercising counter stepping `j = 0, 1`). -/
private def twoBlockCPAAdv : OracleDistinguisher :=
  fun n _ => do
    let r ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
      (⟨List.replicate (2 * n) false, List.replicate (2 * n) true⟩, (), [false, false]))
    pure ((r.drop 1).headD false)

/-- Two-query `1`-block CPA adversary with distinct nonces (exercising multi-query uniqueness). -/
private def twoQueryOneBlockCPAAdv : OracleDistinguisher :=
  fun n _ => do
    let r₁ ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
      (⟨List.replicate n false, List.replicate n true⟩, (), [false, false]))
    let r₂ ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
      (⟨List.replicate n false, List.replicate n true⟩, (), [true, false]))
    pure (r₁ == r₂)

/-- Positive `< 1` multi-block (`r = (1, 2)`) and multi-query (`r = (2, 1)`) witnesses for
`nonceCTR_indistinguishableWithin_queries` using `3`-wise independent `affineWordFamily` with
`keyLen n = n * n + n`, achieving exact `0 < 1` CPA advantage on both `2`-block budgets. -/
example :
    Game.advantage
        (ProbComp.eval ((nonceCTRCipher affineWordFamily 4 (min 4 2)).cpaExperiment
          (BitString.sampleList (4 * 4 + 4)) (nonceCTRValid (fun n => min n 2) 4)
          (nonceCTRValidNonce (fun n => min n 2) 4)
          (NonceCipher.unitCPACodec.adapt (twoBlockCPAAdv 4 [])) false))
        (ProbComp.eval ((nonceCTRCipher affineWordFamily 4 (min 4 2)).cpaExperiment
          (BitString.sampleList (4 * 4 + 4)) (nonceCTRValid (fun n => min n 2) 4)
          (nonceCTRValidNonce (fun n => min n 2) 4)
          (NonceCipher.unitCPACodec.adapt (twoBlockCPAAdv 4 [])) true)) < 1 ∧
      Game.advantage
        (ProbComp.eval ((nonceCTRCipher affineWordFamily 4 (min 4 2)).cpaExperiment
          (BitString.sampleList (4 * 4 + 4)) (nonceCTRValid (fun n => min n 2) 4)
          (nonceCTRValidNonce (fun n => min n 2) 4)
          (NonceCipher.unitCPACodec.adapt (twoQueryOneBlockCPAAdv 4 [])) false))
        (ProbComp.eval ((nonceCTRCipher affineWordFamily 4 (min 4 2)).cpaExperiment
          (BitString.sampleList (4 * 4 + 4)) (nonceCTRValid (fun n => min n 2) 4)
          (nonceCTRValidNonce (fun n => min n 2) 4)
          (NonceCipher.unitCPACodec.adapt (twoQueryOneBlockCPAAdv 4 [])) true)) < 1 := by
  have hind :=
    nonceCTR_affineWordFamily_withinQueries (fun n => min n 2) (fun n => Nat.min_le_left n 2)
  have h12 : NonceCTRWithinQueries 4 (1, 2) twoBlockCPAAdv := by
    refine ⟨ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0,
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query fun pair d nonce h => ?_)
        fun _ => .pure _⟩
    rw [OracleCodec.decodeQuery_encodeQuery] at h
    cases h
    simp
  have h21 : NonceCTRWithinQueries 4 (2, 1) twoQueryOneBlockCPAAdv := by
    refine ⟨ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0,
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query fun pair d nonce h => ?_)
        fun _ => OracleComp.QueriesSatisfy.bind
          (ProbOracleComp.QueriesSatisfy.query fun pair d nonce h => ?_) fun _ => .pure _⟩ <;>
      · rw [OracleCodec.decodeQuery_encodeQuery] at h
        cases h
        simp
  exact ⟨(hind 4 (1, 2) twoBlockCPAAdv h12).trans_lt (by norm_num),
    (hind 4 (2, 1) twoQueryOneBlockCPAAdv h21).trans_lt (by norm_num)⟩

/-- Positive `< 1` single-block (`r = (1, 1)`) witness at `keyLen = id` using `List.zipWith xor`
(`PRF.prf_zipWithXor_indistinguishableWithin_oneQuery`) against a reply-reading `1`-block
adversary. -/
example :
    let adv : OracleDistinguisher := fun n _ => do
      let r ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
        (⟨List.replicate n false, List.replicate n true⟩, (), []))
      pure ((r.drop 1).headD false)
    Game.advantage
        (ProbComp.eval ((nonceCTRCipher (List.zipWith xor) 4 0).cpaExperiment
          (BitString.sampleList 4) (nonceCTRValid (fun _ => 0) 4)
          (nonceCTRValidNonce (fun _ => 0) 4)
          (NonceCipher.unitCPACodec.adapt (adv 4 [])) false))
        (ProbComp.eval ((nonceCTRCipher (List.zipWith xor) 4 0).cpaExperiment
          (BitString.sampleList 4) (nonceCTRValid (fun _ => 0) 4)
          (nonceCTRValidNonce (fun _ => 0) 4)
          (NonceCipher.unitCPACodec.adapt (adv 4 [])) true)) < 1 := by
  intro adv
  have hlen : ∀ key query, query.length = key.length →
      (List.zipWith xor key query).length = key.length := fun key query h => by simp [h]
  have hind := nonceCTR_indistinguishableWithin_queries (List.zipWith xor) (fun n => n)
    (fun _ key query hk hq => (hlen key query (hq.trans hk.symm)).trans hk)
    (fun _ => 0) (fun _ => Nat.zero_le _)
    (εPRF := fun _ q => if q ≤ 1 then (0 : ℝ≥0) else 1) fun n q A hq => by
      by_cases hq1 : q ≤ 1
      · simp only [hq1, ↓reduceIte]
        change Game.advantage
          (ProbComp.eval (PRF.realExperiment (PRF.atLevel (List.zipWith xor) n)
            ((OracleCodec.bitString n).adapt (A n [])))) _ ≤ 0
        rw [PRF.eval_realExperiment_atLevel_adapt hlen]
        exact PRF.prf_zipWithXor_indistinguishableWithin_oneQuery id (fun _ => le_rfl) n q A
          ⟨hq1, hq⟩
      · simp only [hq1, ↓reduceIte]
        exact Game.advantage_le_one _ _
  have h11 : NonceCTRWithinQueries 4 (1, 1) adv := by
    refine ⟨ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0,
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query fun pair d nonce h => ?_)
        fun _ => .pure _⟩
    rw [OracleCodec.decodeQuery_encodeQuery] at h
    cases h
    simp
  exact (hind 4 (1, 1) adv h11).trans_lt (by norm_num)

/-- Unbounded `2`-query Shannon key-enumeration distinguisher for `n`-bit keys (`prfRealGame id`):
queries `0^n` and `1^n` and checks whether some `n`-bit key reproduces both replies. -/
private noncomputable def prfKeyEnumDist
    (family : List Bool → List Bool → List Bool) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← ProbOracleComp.query ((), List.replicate n false)
    let y₁ ← ProbOracleComp.query ((), List.replicate n true)
    return decide (∃ k : BitString n,
      family (List.ofFn k) (List.replicate n false) = y₀ ∧
      family (List.ofFn k) (List.replicate n true) = y₁)

private theorem withinQueries_prfKeyEnumDist
    (family : List Bool → List Bool → List Bool) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfKeyEnumDist family) :=
  (ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono hq

private theorem eval_prfRealGame_prfKeyEnumDist
    (family : List Bool → List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (prfKeyEnumDist family) n) = PMF.pure true := by
  simp only [prfRealGame, id_eq, prfKeyEnumDist, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
    (PMF.bind_const _ _)
  have hkLen : key.length = n := BitString.length_of_mem_support_uniformList hkey
  rw [decide_eq_true ⟨BitString.ofList n key, by simp [prfOracle, BitString.ofFn_ofList hkLen],
    by simp [prfOracle, BitString.ofFn_ofList hkLen]⟩]

private theorem eval_prfIdealGame_prfKeyEnumDist_true_le
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (prfIdealGame id id (prfKeyEnumDist family) n) true ≤
      (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  classical
  let q₀ : BitString n := BitString.ofList n (List.replicate n false)
  let q₁ : BitString n := BitString.ofList n (List.replicate n true)
  have hqne : q₀ ≠ q₁ := fun h => by
    have h0 := congrFun h ⟨0, hn⟩
    simp [q₀, q₁, BitString.ofList, show 0 < n by omega] at h0
  have hlaw : ProbComp.eval (prfIdealGame id id (prfKeyEnumDist family) n) =
      (PMF.uniformOfFintype (BitString n)).bind fun v₀ =>
        (PMF.uniformOfFintype (BitString n)).bind fun v₁ =>
          PMF.pure (decide (∃ k : BitString n,
            family (List.ofFn k) (List.replicate n false) = List.ofFn v₀ ∧
            family (List.ofFn k) (List.replicate n true) = List.ofFn v₁)) := by
    simpa only [prfIdealGame, id_eq, prfKeyEnumDist, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_run, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, randomFunctionOracle, List.length_replicate, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind] using
      PRF.eval_ideal_two q₀ q₁ hqne fun v₀ v₁ =>
        pure (decide (∃ k : BitString n,
          family (List.ofFn k) (List.replicate n false) = List.ofFn v₀ ∧
          family (List.ofFn k) (List.replicate n true) = List.ofFn v₁))
  let S : Finset (BitString n × BitString n) := Finset.univ.image fun k : BitString n =>
    (BitString.ofList n (family (List.ofFn k) (List.replicate n false)),
      BitString.ofList n (family (List.ofFn k) (List.replicate n true)))
  have hsum :
      (∑ p : BitString n × BitString n,
        if true = decide (∃ k : BitString n,
            family (List.ofFn k) (List.replicate n false) = List.ofFn p.1 ∧
            family (List.ofFn k) (List.replicate n true) = List.ofFn p.2)
        then (1 : ℝ≥0∞) else 0) ≤ (2 : ℝ≥0∞) ^ n := by
    calc _ ≤ ∑ p : BitString n × BitString n, if p ∈ S then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            obtain ⟨k, hk₀, hk₁⟩ := of_decide_eq_true h1.symm
            exact h2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
              rw [hk₀, hk₁, BitString.ofList_ofFn, BitString.ofList_ofFn]⟩)
          · exact zero_le
          · exact le_rfl
      _ = (S.card : ℝ≥0∞) := by simp
      _ ≤ (2 : ℝ≥0∞) ^ n := by
          exact_mod_cast (Finset.card_image_le.trans_eq (by simp) : S.card ≤ 2 ^ n)
  rw [hlaw]
  simp only [PMF.bind_apply, PMF.pure_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, ← Fintype.sum_prod_type']
  have hne0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have hnet : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ p : BitString n × BitString n, _)
      ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞) ^ n) := by
        gcongr
        convert hsum
    _ = (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
        rw [ENNReal.inv_mul_cancel hne0 hnet, mul_one, one_div]

/-- Negative Shannon key-length boundary witness: when keys are locked to `n` bits (`prfRealGame id
family`), any `Game.WithinQueries` PRF bound forces `1 - 1 / 2 ^ n ≤ εPRF n (r.1 * r.2)` and
`1 ≤ 2 * εPRF n (r.1 * r.2)` for every `family`, `1 ≤ n`, and multi-query or multi-block budget
`2 ≤ r.1 * r.2`. -/
example (family : List Bool → List Bool → List Bool) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ × ℕ) (hr : 2 ≤ r.1 * r.2) :
    1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ εPRF n (r.1 * r.2) ∧
      (1 : ℝ≥0) ≤ 2 * εPRF n (r.1 * r.2) := by
  have hadv : 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ εPRF n (r.1 * r.2) := by
    refine (Game.tsub_le_advantage_of_le
      (by simp [eval_prfRealGame_prfKeyEnumDist, Game.succProbability]) ?_).trans
      (hPRF n (r.1 * r.2) (prfKeyEnumDist family) (withinQueries_prfKeyEnumDist family hr))
    rw [Game.succProbability_le_iff_apply_true_le]
    simpa only [ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using
      eval_prfIdealGame_prfKeyEnumDist_true_le family hn
  refine ⟨hadv, ?_⟩
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
  have hhalf : (1 : ℝ≥0) / 2 ≤ 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hdiv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le (by positivity) hpow
    rw [le_tsub_iff_right (hdiv.trans (by norm_num))]
    exact (add_le_add_right hdiv _).trans_eq (by norm_num)
  calc (1 : ℝ≥0) = 2 * ((1 : ℝ≥0) / 2) := by norm_num
    _ ≤ 2 * εPRF n (r.1 * r.2) := mul_le_mul_of_nonneg_left (hhalf.trans hadv) zero_le

end CslibFrontierTests.Crypto.ConcreteNonceCtrRealIdeal

end ConcreteNonceCtrRealIdealSection
