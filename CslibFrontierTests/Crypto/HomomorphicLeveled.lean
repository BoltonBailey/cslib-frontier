/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.Crypto.HomomorphicExample
import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation
import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.Layered.Correctness
import CslibFrontier.Crypto.Computational.Homomorphic.Layered.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Correctness
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Basic
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Homomorphic Bootstrapping, Evaluation, Layered, Fixed-Key, and Leveled Tests

Consolidated concrete refresh, layered evaluation, fixed-key bootstrapping, and depth-budgeted
leveled homomorphic encryption tests using the tagged fixture in `HomomorphicExample`.
-/

section

namespace CslibFrontierTests.HomomorphicRefresh

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.HomomorphicExample

-- Every evaluation-tagged ciphertext is outside the support of every fresh encryption.
example (n : ℕ) (pk : List Bool) (b message : Bool) :
    [b, true] ∉ (ProbComp.eval (tagged.encrypt n pk message)).support := by
  simp [tagged]

-- The same encrypted key bit is reused in both halves of the augmented circuit.
private theorem encrypted_key : tagged.FreshInputs 0 [true] [true] [[false, false]] := by
  simp [Scheme.FreshInputs, tagged]

-- Applying the base evaluator directly to an evaluated encryption of true gives false.
example : ProbComp.eval
    (tagged.evaluate 0 [true] ⟨1, Circuit.wiring Boolean.signature id⟩ [[false, true]]) =
    PMF.pure [true, true] := by
  simp [tagged, evaluatedBit]

-- Refresh can be repeated even though the first output is outside fresh-encryption support.
example : ProbComp.eval (do
    let c ← Scheme.refresh decryptionCircuits 0 [true] [[false, false]] [false, true]
    Scheme.refresh decryptionCircuits 0 [true] [[false, false]] c) = PMF.pure [false, true] := by
  simp [Scheme.refresh, Scheme.encryptBits, tagged, evaluatedBit, decryptionCircuits,
    eval_xorCircuit, decode, BitString.ofList]

-- Empty plaintext words are encrypted without introducing a ciphertext.
example : ProbComp.eval (tagged.encryptBits 0 [true] []) = PMF.pure [] := rfl

end CslibFrontierTests.HomomorphicRefresh

end

section

namespace CslibFrontierTests.HomomorphicEvaluation

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.HomomorphicExample Boolean.Layered

private def orCircuit : Circuit Boolean.signature 2 1 := Circuit.oneGate .or id

private def keys : List (List Bool × List Bool) :=
  [([false], [false]), ([true], [true]), ([false], [false])]

private def links : List (List (List Bool)) := [[[true, false]], [[true, false]]]

private theorem chain_supported :
    (keys, links) ∈ (ProbComp.eval (tagged.generateKeyChain 0 (2 * orCircuit.depth))).support := by
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨by simp [keys, orCircuit], ?_, ?_⟩
  · intro key hk
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    all_goals exact (keys_supported 0 _).2 ⟨_, rfl⟩
  · simp [Scheme.ValidLinks, Scheme.FreshInputs, keys, links, tagged]

-- The source has one OR gate. Compilation creates both negated intermediates and finishes
-- their NAND in the second layer, preserving the two original inputs and the shared gate slot.
example : compile 2 orCircuit.code =
    ([[.copy 0, .copy 1, .const false, .nand 0 0, .nand 1 1],
      [.copy 0, .copy 1, .nand 3 4, .const false, .const false]], [2]) := rfl

-- Every supported execution of the generated chain computes OR for all four input pairs.
example (a b : Bool) (outputs : List (List Bool))
    (h : outputs ∈ (ProbComp.eval
      (Scheme.evaluateCircuit decryptionCircuits 0 [[true], [false]] links
        [[a, false], [b, false]] 2 orCircuit.code)).support) :
    tagged.EncryptedWires (fun _ => 2) 0 [false] [a || b] outputs := by
  have hcorrect := Scheme.encryptedWires_evaluateCircuit_of_generatedChain decryptionCircuits
    tagged_correct tagged_width tagged_bootstrappable 0 keys links orCircuit chain_supported
    ![a, b] [[a, false], [b, false]]
    (by simp [Scheme.FreshInputs, keys, tagged]) outputs h
  simpa [keys, orCircuit, Circuit.eval_oneGate, Boolean.interpretation] using hcorrect

private theorem eval_augmentedXor (x : Fin 6 → Bool) :
    (augmentNand xorCircuit).eval Boolean.interpretation x 0 =
      !((x 1 ^^ x 0) && (x 4 ^^ x 3)) := by
  rw [augmentNand, Circuit.eval_comp, Boolean.eval_nandCircuit, Circuit.eval_parallel]
  change Bool.not ((xorCircuit.eval Boolean.interpretation (x ∘ Fin.castAdd 3) 0) &&
    (xorCircuit.eval Boolean.interpretation (x ∘ Fin.natAdd 3) 0)) = _
  rw [eval_xorCircuit, eval_xorCircuit]
  rfl

-- The final tag is evaluated, and the message decrypts to true under the final false key.
-- Simply feeding first-layer evaluated ciphertexts to the base evaluator would return false.
example : ProbComp.eval (Scheme.evaluateCircuit decryptionCircuits 0 [[true], [false]] links
    [[false, false], [true, false]] 2 orCircuit.code) = PMF.pure [[true, true]] := by
  have hcompile : compile 2 orCircuit.code =
      ([[.copy 0, .copy 1, .const false, .nand 0 0, .nand 1 1],
        [.copy 0, .copy 1, .nand 3 4, .const false, .const false]], [2]) := rfl
  rw [Scheme.evaluateCircuit, hcompile]
  simp [Scheme.evaluateLayers, Scheme.evaluateLayerStep, OracleComp.iterate,
    Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh, Scheme.refreshNand,
    Scheme.encryptBits, links, tagged, evaluatedBit, decryptionCircuits, eval_augmentedXor,
    eval_xorCircuit, decode, BitString.ofList]

private def wiring : Circuit Boolean.signature 2 3 := Circuit.wiring _ ![1, 0, 1]

-- No refresh or key transition occurs: output selection preserves exact ciphertexts and tags.
example (first second : List Bool) :
    Scheme.evaluateCircuit decryptionCircuits 0 [] [] [first, second] 2 wiring.code =
      pure [second, first, second] := by
  have hcompile : compile 2 wiring.code = ([], [1, 0, 1]) := rfl
  rw [Scheme.evaluateCircuit, hcompile]
  simp [Scheme.evaluateLayers]

-- The one-key generated chain retains the initial true secret key, including repeated outputs.
example (outputs : List (List Bool))
    (h : outputs ∈ (ProbComp.eval (Scheme.evaluateCircuit decryptionCircuits 0 [] []
      [[false, false], [true, false]] 2 wiring.code)).support) :
    tagged.EncryptedWires (fun _ => 2) 0 [true] [false, true, false] outputs := by
  have hchain : ([([true], [true])], []) ∈
      (ProbComp.eval (tagged.generateKeyChain 0 (2 * wiring.depth))).support := by
    rw [Scheme.mem_support_generateKeyChain_iff]
    refine ⟨by simp [wiring], ?_, by simp [Scheme.ValidLinks]⟩
    intro key hk
    obtain rfl := List.mem_singleton.1 hk
    exact (keys_supported 0 _).2 ⟨true, rfl⟩
  have hcorrect := Scheme.encryptedWires_evaluateCircuit_of_generatedChain decryptionCircuits
    tagged_correct tagged_width tagged_bootstrappable 0 [([true], [true])] [] wiring hchain
    ![true, false] [[false, false], [true, false]]
    (by simp [Scheme.FreshInputs, tagged]) outputs h
  simpa [wiring, Circuit.eval_wiring] using hcorrect

end CslibFrontierTests.HomomorphicEvaluation

end

section

namespace CslibFrontierTests.HomomorphicLayered

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.HomomorphicExample Boolean.Layered

private def keys : List (List Bool × List Bool) :=
  [([false], [false]), ([true], [true]), ([false], [false])]

private def links : List (List (List Bool)) := [[[true, false]], [[true, false]]]

private def layers : List (List Node) :=
  [[.nand 0 0, .copy 0, .const true], [.nand 0 1, .copy 1, .nand 1 1]]

private theorem eval_augmentedXor (x : Fin 6 → Bool) :
    (augmentNand xorCircuit).eval Boolean.interpretation x 0 =
      !((x 1 ^^ x 0) && (x 4 ^^ x 3)) := by
  rw [augmentNand, Circuit.eval_comp, Boolean.eval_nandCircuit, Circuit.eval_parallel]
  change Bool.not ((xorCircuit.eval Boolean.interpretation (x ∘ Fin.castAdd 3) 0) &&
    (xorCircuit.eval Boolean.interpretation (x ∘ Fin.natAdd 3) 0)) = _
  rw [eval_xorCircuit, eval_xorCircuit]
  rfl

private theorem chain_supported :
    (keys, links) ∈ (ProbComp.eval (tagged.generateKeyChain 0 2)).support := by
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro key hk
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    all_goals exact (keys_supported 0 _).2 ⟨_, rfl⟩
  · simp [Scheme.ValidLinks, Scheme.FreshInputs, keys, links, tagged]

-- The invariant applies to every output of this actual supported key chain.
example (outputs : List (List Bool))
    (h : outputs ∈ (ProbComp.eval
      (Scheme.evaluateLayers decryptionCircuits 0 [[true], [false]] links
        [[true, false]] layers)).support) :
    tagged.EncryptedWires (fun _ => 2) 0 [false] [true, true, false] outputs := by
  have hchain : (keys, links) ∈
      (ProbComp.eval (tagged.generateKeyChain 0 layers.length)).support := chain_supported
  exact Scheme.encryptedWires_evaluateLayers_of_generatedChain decryptionCircuits
    tagged_correct tagged_width tagged_bootstrappable 0 keys links layers hchain
    [true] [[true, false]] (by simp [Scheme.FreshInputs, keys, tagged])
    (by simp [WellFormed, Node.Valid, layers]) outputs h

-- The first layer mixes refresh and fresh constants under the new public key. Tags expose
-- the distinction: copies and NANDs are evaluated outputs, while constants are fresh.
example : ProbComp.eval (Scheme.evaluateLayer decryptionCircuits 0 [true] [[true, false]]
    [[true, false]] [.nand 0 0, .copy 0, .const true]) =
    PMF.pure [[true, true], [false, true], [false, false]] := by
  simp [Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh, Scheme.refreshNand,
    Scheme.encryptBits, tagged, evaluatedBit, decryptionCircuits, eval_augmentedXor,
    eval_xorCircuit, decode, BitString.ofList]

-- The second transition must accept the previous evaluation tags. Shared/repeated indices
-- are read from the previous layer, and all final wires retain fixed width.
example : ProbComp.eval (Scheme.evaluateLayers decryptionCircuits 0 [[true], [false]] links
    [[true, false]] layers) = PMF.pure [[true, true], [true, true], [false, true]] := by
  simp [Scheme.evaluateLayers, Scheme.evaluateLayerStep, OracleComp.iterate,
    Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh, Scheme.refreshNand,
    Scheme.encryptBits, layers, links, tagged, evaluatedBit, decryptionCircuits,
    eval_augmentedXor, eval_xorCircuit, decode, BitString.ofList]

-- No layers perform no key transition and preserve the input ciphertexts exactly.
example (inputs : List (List Bool)) :
    Scheme.evaluateLayers decryptionCircuits 0 [] [] inputs [] = pure inputs := by
  simp [Scheme.evaluateLayers]

example : (([([true], [true])], [])) ∈
    (ProbComp.eval (tagged.generateKeyChain 0 0)).support := by
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, by simp [Scheme.ValidLinks]⟩
  intro key hk
  obtain rfl := List.mem_singleton.1 hk
  exact (keys_supported 0 _).2 ⟨true, rfl⟩

-- Zero inputs and an empty first layer still allow constants in a later layer.
example : ProbComp.eval (Scheme.evaluateLayers decryptionCircuits 0 [[true], [false]] links
    [] [[], [.const false, .const true]]) = PMF.pure [[false, false], [true, false]] := by
  simp [Scheme.evaluateLayers, Scheme.evaluateLayerStep, OracleComp.iterate,
    Scheme.evaluateLayer, Scheme.evaluateNode, tagged]

-- For this sampler-only fixture the ciphertext records its plaintext and target public key.
-- Unlike XOR, the representation makes reversing the link direction observably wrong.
private noncomputable def labelled : Scheme :=
  { tagged with encrypt := fun _ pk bit => pure (bit :: pk) }

private def labelledCircuits : DecryptionCircuits labelled (fun _ => 1) (fun _ => 2) where
  circuit := decryptionCircuits.circuit
  correct := decryptionCircuits.correct

example : ProbComp.eval (labelled.encryptKeyLinks 0
    [([false], [false]), ([true], [true])]) = PMF.pure [[[false, true]]] := by
  simp [Scheme.encryptKeyLinks, Scheme.encryptBits, labelled]

example : ProbComp.eval (labelled.encryptBits 0 [false] [true]) = PMF.pure [[true, false]] := by
  simp [Scheme.encryptBits, labelled]

-- This malformed public key produces an oversized raw encryption. Even the constant branch
-- must actually truncate it, without a correctness or fixed-width premise for labelled.
example : ProbComp.eval (Scheme.evaluateNode labelledCircuits 0 [true, false, true, true]
    [] [] (.const false)) = PMF.pure [false, true, false] := by
  simp [Scheme.evaluateNode, labelled]

-- The plaintext and ciphertext defaults disagree, so a validity premise is essential.
example : Node.eval [] (.copy 0) = false ∧ tagged.decrypt 0 [true] [] = true := ⟨rfl, rfl⟩

end CslibFrontierTests.HomomorphicLayered

end

section

namespace CslibFrontierTests.HomomorphicFixedKey

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.HomomorphicExample Boolean.Layered

private def encryptedKey : List (List Bool) := [[false, false]]

private def artifact : List Bool × List Bool :=
  (FixedKey.encPublicKey ([true], encryptedKey), [true])

private theorem artifact_supported (n : ℕ) :
    artifact ∈ (ProbComp.eval (FixedKey.keyGen tagged n)).support := by
  rw [FixedKey.mem_support_keyGen_iff]
  refine ⟨([true], [true]), encryptedKey, (keys_supported n _).2 ⟨true, rfl⟩, ?_, rfl⟩
  simp [Scheme.FreshInputs, encryptedKey, tagged]

private def disjunction : Circuit Boolean.signature 2 1 := Circuit.oneGate .or id

private def constant : Circuit Boolean.signature 0 1 := Circuit.oneGate (.const true) Fin.elim0

private def wiring : Circuit Boolean.signature 2 3 := Circuit.wiring _ ![1, 0, 1]

private def deadWiring : Circuit Boolean.signature 1 1 :=
  (Circuit.ofCode (σ := Boolean.signature) 1 1
    ([(.not, [0]), (.not, [1])], [0])).get (by decide)

private theorem eval_augmentedXor (x : Fin 6 → Bool) :
    (augmentNand xorCircuit).eval Boolean.interpretation x 0 =
      !((x 1 ^^ x 0) && (x 4 ^^ x 3)) := by
  rw [augmentNand, Circuit.eval_comp, Boolean.eval_nandCircuit, Circuit.eval_parallel]
  change Bool.not ((xorCircuit.eval Boolean.interpretation (x ∘ Fin.castAdd 3) 0) &&
    (xorCircuit.eval Boolean.interpretation (x ∘ Fin.natAdd 3) 0)) = _
  rw [eval_xorCircuit, eval_xorCircuit]
  rfl

-- The same artifact is supported at parameter 0 and contains exactly one self-encrypted key.
example : artifact ∈ (ProbComp.eval (FixedKey.keyGen tagged 0)).support :=
  artifact_supported 0
example : FixedKey.publicKeyDecoder.decode artifact.1 = ([true], encryptedKey) := by
  simp [artifact]
example : ProbComp.eval (FixedKey.encrypt tagged 0 artifact.1 true) =
    PMF.pure [false, false] := by
  simp [FixedKey.encrypt, artifact, tagged]

-- Both input tags are arbitrary: refresh reads the old ciphertext as data, then feeds fresh
-- encryptions of its bits to the base evaluator. The second input represents true.
private theorem evaluate_or (firstTag secondTag : Bool) :
    ProbComp.eval (FixedKey.evaluate decryptionCircuits 0 artifact.1
      ⟨2, disjunction⟩ [[true, firstTag], [false, secondTag]]) =
      PMF.pure [false, true] := by
  have hcompile : compile 2 disjunction.code =
      ([[.copy 0, .copy 1, .const false, .nand 0 0, .nand 1 1],
        [.copy 0, .copy 1, .nand 3 4, .const false, .const false]], [2]) := rfl
  have hdepth : Boolean.depthCode 2 disjunction.code = 1 := by decide +kernel
  simp [FixedKey.evaluate, FixedKey.evaluateCircuit, artifact, hdepth,
    Scheme.evaluateCircuit, hcompile, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.refreshNand, Scheme.encryptBits, encryptedKey, tagged, evaluatedBit,
    decryptionCircuits, eval_augmentedXor, eval_xorCircuit, decode, BitString.ofList]

-- A real evaluation output is fed back to another evaluation with exactly the same public key.
example : ProbComp.eval (do
    let ciphertext ← FixedKey.evaluate decryptionCircuits 0 artifact.1
      ⟨2, disjunction⟩ [[true, false], [false, false]]
    FixedKey.evaluate decryptionCircuits 0 artifact.1
      ⟨2, disjunction⟩ [[true, false], ciphertext]) = PMF.pure [false, true] := by
  rw [ProbComp.eval_bind, evaluate_or, PMF.pure_bind]
  exact evaluate_or false true

-- The base evaluator returns false on those same evaluated inputs, and the evaluated
-- ciphertext is outside every fresh-encryption support.
example : ProbComp.eval (tagged.evaluate 0 [true] ⟨2, disjunction⟩
    [[true, false], [false, true]]) = PMF.pure [true, true] := by
  simp [tagged, evaluatedBit]
example (pk : List Bool) (bit : Bool) :
    [false, true] ∉ (ProbComp.eval (tagged.encrypt 0 pk bit)).support := by
  simp [tagged]

-- It nevertheless satisfies the stronger same-secret invariant used by fixed-key evaluation.
example : (FixedKey.scheme decryptionCircuits).EncryptedWires (fun _ => 2) 0 artifact.2
    [false, true] [[true, false], [false, true]] := by
  simp [Scheme.EncryptedWires, FixedKey.scheme, FixedKey.decrypt, artifact,
    decryptionCircuits, eval_xorCircuit, BitString.ofList]
example : FixedKey.decrypt decryptionCircuits 0 artifact.2 [false, false] = true ∧
    FixedKey.decrypt decryptionCircuits 0 artifact.2 [false, true] = true := by
  simp [FixedKey.decrypt, artifact, decryptionCircuits, eval_xorCircuit, BitString.ofList]

-- Zero-depth wiring preserves exact ciphertexts, including evaluated tags and repeated outputs.
example (first second : List Bool) :
    FixedKey.evaluateCircuit decryptionCircuits 0 [true] encryptedKey
      [first, second] 2 wiring.code = pure [second, first, second] := by
  have hcompile : compile 2 wiring.code = ([], [1, 0, 1]) := rfl
  simp [FixedKey.evaluateCircuit, Scheme.evaluateCircuit, hcompile, Scheme.evaluateLayers]

-- Nullary constants need no input ciphertexts and still return the unchanged base width.
example : ProbComp.eval (FixedKey.evaluate decryptionCircuits 0 artifact.1
    ⟨0, constant⟩ []) = PMF.pure [false, true] := by
  have hcompile : compile 0 constant.code =
      ([[.const false, .const true, .const false],
        [.copy 1, .const false, .const false]], [0]) := rfl
  have hdepth : Boolean.depthCode 0 constant.code = 1 := by decide +kernel
  simp [FixedKey.evaluate, FixedKey.evaluateCircuit, artifact, hdepth,
    Scheme.evaluateCircuit, hcompile, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.encryptBits, encryptedKey, tagged, evaluatedBit, decryptionCircuits,
    eval_xorCircuit, decode, BitString.ofList]

-- Unused gates do not force a refresh: only the designated output depths determine the schedule.
example : deadWiring.program.depth = 2 ∧ deadWiring.depth = 0 := by decide +kernel
example (ciphertext : List Bool) : FixedKey.evaluate decryptionCircuits 0 artifact.1
    ⟨1, deadWiring⟩ [ciphertext] = pure ciphertext := by
  have hcompile : compile 1 deadWiring.code = ([], [0]) := by decide +kernel
  simp [FixedKey.evaluate, FixedKey.evaluateCircuit, artifact, Scheme.evaluateCircuit,
    hcompile, Scheme.evaluateLayers]

-- Every finite circuit is permitted; there is no hidden depth bound in this client.
example :
    (FixedKey.scheme decryptionCircuits).permitted 0 ⟨2, disjunction⟩ := trivial

-- Decryption reuses the same circuit on well-sized words and rejects malformed widths.
example : (FixedKey.decryptionCircuits decryptionCircuits).circuit 0 = xorCircuit := rfl
example : FixedKey.decrypt decryptionCircuits 0 [] [] = false := by decide +kernel
example : FixedKey.decrypt decryptionCircuits 0 [true] [] = false := by decide +kernel

end CslibFrontierTests.HomomorphicFixedKey

end

section

namespace CslibFrontierTests.HomomorphicLeveled

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.HomomorphicExample Boolean.Layered

private def keys : List (List Bool × List Bool) :=
  [([false], [false]), ([true], [true]), ([true], [true])]

private def links : List (List (List Bool)) := [[[true, false]], [[false, false]]]

private def artifact : List Bool × List Bool := Leveled.keyPair 2 keys links

private theorem chain_supported :
    (keys, links) ∈ (ProbComp.eval (tagged.generateKeyChain 0 2)).support := by
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro key hk
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    all_goals exact (keys_supported 0 _).2 ⟨_, rfl⟩
  · simp [Scheme.ValidLinks, Scheme.FreshInputs, keys, links, tagged]

private theorem artifact_supported :
    artifact ∈ (ProbComp.eval (Leveled.keyGen tagged 0 1)).support := by
  rw [Leveled.keyGen, ProbComp.eval_map, PMF.mem_support_map_iff]
  exact ⟨(keys, links), chain_supported, rfl⟩

private def wiring : Circuit Boolean.signature 1 1 := Circuit.wiring _ ![0]

private def disjunction : Circuit Boolean.signature 2 1 := Circuit.oneGate .or id

private def constant : Circuit Boolean.signature 0 1 := Circuit.oneGate (.const true) Fin.elim0

private def deadWiring : Circuit Boolean.signature 1 1 :=
  (Circuit.ofCode (σ := Boolean.signature) 1 1
    ([(.not, [0]), (.not, [1])], [0])).get (by decide)

private def doubleNegation : Circuit Boolean.signature 1 1 :=
  (Circuit.ofCode (σ := Boolean.signature) 1 1
    ([(.not, [0]), (.not, [1])], [2])).get (by decide)

private theorem eval_augmentedXor (x : Fin 6 → Bool) :
    (augmentNand xorCircuit).eval Boolean.interpretation x 0 =
      !((x 1 ^^ x 0) && (x 4 ^^ x 3)) := by
  rw [augmentNand, Circuit.eval_comp, Boolean.eval_nandCircuit, Circuit.eval_parallel]
  change Bool.not ((xorCircuit.eval Boolean.interpretation (x ∘ Fin.castAdd 3) 0) &&
    (xorCircuit.eval Boolean.interpretation (x ∘ Fin.natAdd 3) 0)) = _
  rw [eval_xorCircuit, eval_xorCircuit]
  rfl

-- The public projection and the two private endpoints come from an actual supported sampler.
example :
    artifact ∈
      (ProbComp.eval ((Leveled.scheme decryptionCircuits (fun _ => 1)).keyGen 0)).support :=
  artifact_supported
example : Leveled.publicKeyDecoder.decode artifact.1 = ([[false], [true], [true]], links) := by
  simp [artifact, Leveled.keyPair, keys]
example : Leveled.secretKeyDecoder.decode artifact.2 = ([false], [true]) := by
  simp [artifact, Leveled.keyPair, keys]

-- Fresh encryption uses the initial false mask and marks the initial endpoint.
example : ProbComp.eval (Leveled.encrypt tagged 0 artifact.1 true) =
    PMF.pure [false, true, false] := by
  simp [Leveled.encrypt, artifact, Leveled.keyPair, keys, tagged]

-- A depth-zero circuit still traverses the full budget. The final mask is true, and the
-- payload now has the base evaluator's tag as well as the wrapper's final-endpoint tag.
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 1 artifact.1
    ⟨1, wiring⟩ [[false, true, false]]) = PMF.pure [true, false, true] := by
  have hcompile : compile 1 wiring.code = ([], [0]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, artifact, Leveled.keyPair, keys,
    hcompile, padTo, identityLayer, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.encryptBits, links, tagged, evaluatedBit, decryptionCircuits, eval_xorCircuit,
    decode, BitString.ofList]

-- The same serialized key also evaluates a depth-one OR, with both compiler microlevels.
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 1 artifact.1
    ⟨2, disjunction⟩ [[false, false, false], [false, true, false]]) =
    PMF.pure [true, false, true] := by
  have hcompile : compile 2 disjunction.code =
      ([[.copy 0, .copy 1, .const false, .nand 0 0, .nand 1 1],
        [.copy 0, .copy 1, .nand 3 4, .const false, .const false]], [2]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, artifact, Leveled.keyPair, keys,
    hcompile, padTo, Scheme.evaluateLayers, Scheme.evaluateLayerStep, OracleComp.iterate,
    Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh, Scheme.refreshNand,
    Scheme.encryptBits, links, tagged, evaluatedBit, decryptionCircuits, eval_augmentedXor,
    eval_xorCircuit, decode, BitString.ofList]

-- Decryption must choose different endpoint secrets for these two representations of true.
example : Leveled.decrypt decryptionCircuits 0 artifact.2 [false, true, false] = true ∧
    Leveled.decrypt decryptionCircuits 0 artifact.2 [true, false, true] = true := by
  simp [Leveled.decrypt, artifact, Leveled.keyPair, keys, decryptionCircuits,
    eval_xorCircuit, BitString.ofList]

-- A constant starts with no encrypted inputs and reaches the same final key.
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 1 artifact.1
    ⟨0, constant⟩ []) = PMF.pure [true, false, true] := by
  have hcompile : compile 0 constant.code =
      ([[.const false, .const true, .const false],
        [.copy 1, .const false, .const false]], [0]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, artifact, Leveled.keyPair, keys,
    hcompile, padTo, Scheme.evaluateLayers, Scheme.evaluateLayerStep, OracleComp.iterate,
    Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh, Scheme.encryptBits, links,
    tagged, evaluatedBit, decryptionCircuits, eval_xorCircuit, decode, BitString.ofList]

-- Dead depth-two gates do not change the circuit's designated-output depth or its budget use.
example : deadWiring.program.depth = 2 ∧ deadWiring.depth = 0 := by decide +kernel
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 1 artifact.1
    ⟨1, deadWiring⟩ [[false, true, false]]) = PMF.pure [true, false, true] := by
  have hcompile : compile 1 deadWiring.code = ([], [0]) := by decide +kernel
  simp [Leveled.evaluate, Leveled.evaluateCircuit, artifact, Leveled.keyPair, keys,
    hcompile, padTo, identityLayer, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.encryptBits, links, tagged, evaluatedBit, decryptionCircuits, eval_xorCircuit,
    decode, BitString.ofList]

private def zeroArtifact : List Bool × List Bool :=
  Leveled.keyPair 0 [([true], [true])] []

private theorem zeroArtifact_supported :
    zeroArtifact ∈ (ProbComp.eval (Leveled.keyGen tagged 0 0)).support := by
  rw [Leveled.keyGen, ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨([([true], [true])], []), ?_, rfl⟩
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, by simp [Scheme.ValidLinks]⟩
  intro key hk
  obtain rfl := List.mem_singleton.mp hk
  exact (keys_supported 0 _).2 ⟨true, rfl⟩

-- At budget zero the endpoints coincide; evaluation changes only the outer tag.
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 0 zeroArtifact.1
    ⟨1, wiring⟩ [[false, false, false]]) = PMF.pure [true, false, false] := by
  have hcompile : compile 1 wiring.code = ([], [0]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, zeroArtifact, Leveled.keyPair,
    hcompile, padTo, Scheme.evaluateLayers]
example : Leveled.decrypt decryptionCircuits 0 zeroArtifact.2 [true, false, false] = true := by
  simp [Leveled.decrypt, zeroArtifact, Leveled.keyPair, decryptionCircuits,
    eval_xorCircuit, BitString.ofList]

private def keysTwo : List (List Bool × List Bool) :=
  [([false], [false]), ([true], [true]), ([false], [false]), ([false], [false]), ([true], [true])]

private def linksTwo : List (List (List Bool)) :=
  [[[true, false]], [[true, false]], [[false, false]], [[true, false]]]

private def artifactTwo : List Bool × List Bool := Leveled.keyPair 4 keysTwo linksTwo

private theorem artifactTwo_supported :
    artifactTwo ∈ (ProbComp.eval (Leveled.keyGen tagged 0 2)).support := by
  rw [Leveled.keyGen, ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨(keysTwo, linksTwo), ?_, rfl⟩
  rw [Scheme.mem_support_generateKeyChain_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro key hk
    simp only [keysTwo, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    all_goals exact (keys_supported 0 _).2 ⟨_, rfl⟩
  · simp [Scheme.ValidLinks, Scheme.FreshInputs, keysTwo, linksTwo, tagged]

-- The budget-two endpoint differs from the keys after two and three transitions, so stopping
-- early at either point would give the wrong payload under the final key.
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 2 artifactTwo.1
    ⟨1, wiring⟩ [[false, true, false]]) = PMF.pure [true, false, true] := by
  have hcompile : compile 1 wiring.code = ([], [0]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, artifactTwo, Leveled.keyPair, keysTwo,
    hcompile, padTo, identityLayer, Scheme.evaluateLayers, Scheme.evaluateLayerStep,
    OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode, Scheme.refresh,
    Scheme.encryptBits, linksTwo, tagged, evaluatedBit, decryptionCircuits, eval_xorCircuit,
    decode, BitString.ofList]

example : wiring.depth = 0 ∧ disjunction.depth = 1 ∧ doubleNegation.depth = 2 := by
  decide +kernel

-- The permission boundary uses designated-output depth and rejects deeper circuits.
example : (Leveled.scheme decryptionCircuits (fun _ => 1)).permitted 0 ⟨1, deadWiring⟩ ∧
    (Leveled.scheme decryptionCircuits (fun _ => 1)).permitted 0 ⟨2, disjunction⟩ ∧
    ¬(Leveled.scheme decryptionCircuits (fun _ => 1)).permitted 0 ⟨1, doubleNegation⟩ := by
  change deadWiring.depth ≤ 1 ∧ disjunction.depth ≤ 1 ∧ ¬doubleNegation.depth ≤ 1
  decide +kernel
example : ¬(Leveled.scheme decryptionCircuits (fun _ => 0)).permitted 0 ⟨0, constant⟩ := by
  change ¬constant.depth ≤ 0
  decide +kernel

-- All inputs and supported evaluation outputs are covered for every circuit through depth two,
-- including the three depths above. Fresh inputs use the initial false mask of this real key.
example {arity : ℕ} (c : Circuit Boolean.signature arity 1) (hdepth : c.depth ≤ 2)
    (bits : List Bool) (hbits : bits.length = arity) (output : List Bool)
    (houtput : output ∈ (ProbComp.eval (Leveled.evaluate decryptionCircuits 0 2 artifactTwo.1
      ⟨arity, c⟩ (bits.map (fun bit => [false, bit, false])))).support) :
    output.length = 3 ∧ Leveled.decrypt decryptionCircuits 0 artifactTwo.2 output =
      c.eval Boolean.interpretation (BitString.ofList arity bits) 0 := by
  apply Leveled.evaluate_spec decryptionCircuits tagged_correct tagged_width
    tagged_bootstrappable (fun _ => 2) 0 artifactTwo artifactTwo_supported
    ⟨arity, c⟩ hdepth bits (bits.map (fun bit => [false, bit, false])) hbits ?_ output houtput
  simp [Scheme.FreshInputs, List.forall₂_map_right_iff, List.forall₂_same, Leveled.scheme,
    Leveled.encrypt, artifactTwo, Leveled.keyPair, keysTwo, tagged]

-- Two-hop evaluation across budget 2 (step₁ = 1, step₂ = 1): hop 1 advances from key 0 ([false])
-- to key 2 ([false]), and hop 2 advances from key 2 ([false]) to the final key 4 ([true]).
example : ProbComp.eval (do
    let mid ← Leveled.evaluateHop decryptionCircuits 0 0 1 artifactTwo.1
      ⟨2, disjunction⟩ [[false, false, false], [false, true, false]]
    Leveled.evaluateHop decryptionCircuits 0 1 1 artifactTwo.1
      ⟨1, wiring⟩ [mid]) = PMF.pure [true, false, true] := by
  have hcompileOr : compile 2 disjunction.code =
      ([[.copy 0, .copy 1, .const false, .nand 0 0, .nand 1 1],
        [.copy 0, .copy 1, .nand 3 4, .const false, .const false]], [2]) := rfl
  have hcompileWire : compile 1 wiring.code = ([], [0]) := rfl
  simp [Leveled.evaluateHop, Leveled.evaluateCircuit, artifactTwo, Leveled.keyPair, keysTwo,
    hcompileOr, hcompileWire, padTo, identityLayer, Scheme.evaluateLayers,
    Scheme.evaluateLayerStep, OracleComp.iterate, Scheme.evaluateLayer, Scheme.evaluateNode,
    Scheme.refresh, Scheme.refreshNand, Scheme.encryptBits, linksTwo, tagged, evaluatedBit,
    decryptionCircuits, eval_augmentedXor, eval_xorCircuit, decode, BitString.ofList]

-- Total decoding and circuit-based decryption cover malformed keys and truncated ciphertexts.
example : Leveled.decrypt decryptionCircuits 0 [] [] = false := by decide +kernel
example : Leveled.decrypt decryptionCircuits 0 artifact.2 [true] = true := by
  simp [Leveled.decrypt, artifact, Leveled.keyPair, keys, decryptionCircuits,
    eval_xorCircuit, BitString.ofList]
example : ProbComp.eval (Leveled.evaluate decryptionCircuits 0 0 [] ⟨1, wiring⟩ []) =
    PMF.pure [true] := by
  have hcompile : compile 1 wiring.code = ([], [0]) := rfl
  simp [Leveled.evaluate, Leveled.evaluateCircuit, hcompile, padTo, Scheme.evaluateLayers]

end CslibFrontierTests.HomomorphicLeveled

end
