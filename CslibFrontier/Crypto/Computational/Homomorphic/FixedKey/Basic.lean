/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Encoding
public import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation

/-!
# Fixed-key homomorphic bootstrapping

Generate one base key and publish encryptions of its secret bits under the same public key.
Every compiled circuit layer reuses this artifact. The private key and ciphertext representation
remain those of the base scheme: no tag, depth budget or key transition is needed.

Evaluation accepts every finite De Morgan circuit, and all algorithms are total on their raw
inputs while enforcing canonical framing and width bounds: `encrypt` and `evaluate` require
canonical `encPublicKey` framing (`validPublicKey`, plus exact input count `inputs.length == c.1`
for `evaluate`), returning `[]` on malformed inputs, and `decrypt` requires exact `secretWidth n`
and `ciphertextWidth n` bit lengths before executing the decryption circuit, returning `false` on
malformed key or ciphertext lengths. The correctness and native runtime theorems are separate; the
self-encrypted secret requires an explicit circular-security assumption in the security
development.

## Main definitions

* `Cslib.Crypto.Homomorphic.FixedKey.keyGen`: sample one key and its self-encrypted secret.
* `Cslib.Crypto.Homomorphic.FixedKey.encrypt`: validate canonical public-key framing and encrypt.
* `Cslib.Crypto.Homomorphic.FixedKey.decrypt`: validate exact secret and ciphertext widths and run
  the decryption circuit.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`: compile and evaluate under the same key.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluate`: validate canonical public-key framing and input
  arity and evaluate a single-output circuit.
* `Cslib.Crypto.Homomorphic.FixedKey.scheme`: the actual construction for every finite circuit.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.mem_support_keyGen_iff`: exact supported key artifacts.
* `Cslib.Crypto.Homomorphic.FixedKey.encrypt_encPublicKey`,
  `Cslib.Crypto.Homomorphic.FixedKey.encrypt_of_validPublicKey_eq_false`: canonical acceptance and
  malformed public-key rejection for `encrypt`.
* `Cslib.Crypto.Homomorphic.FixedKey.decrypt_eq_true_iff`,
  `Cslib.Crypto.Homomorphic.FixedKey.decrypt_eq_false_of_length_ne`: exact acceptance and
  wrong-width rejection for `decrypt`.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluate_encPublicKey_of_length_eq`,
  `Cslib.Crypto.Homomorphic.FixedKey.evaluate_of_invalid`: canonical acceptance and malformed
  rejection for `evaluate`.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, the self-loop
  construction][Gentry2009]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Circuits Circuits.Boolean

/-- Sample one supported key and encrypt every secret bit under its own public key. -/
def keyGen (E : Scheme) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let keys ← E.keyGen n
  let encryptedKey ← E.encryptBits n keys.1 keys.2
  pure (encPublicKey (keys.1, encryptedKey), keys.2)

/-- Validate canonical public-artifact framing and run ordinary base encryption under the decoded
base public key, without adding a tag; malformed public-key words return `[]`. -/
def encrypt (E : Scheme) (n : ℕ) (pk : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  if validPublicKey pk then
    E.encrypt n (publicKeyDecoder.decode pk).1 bit
  else
    pure []

/-- On any canonically serialized public artifact, `encrypt` delegates to base encryption on the
underlying base public key. -/
@[simp] theorem encrypt_encPublicKey (E : Scheme) (n : ℕ) (pk : List Bool)
    (encryptedKey : List (List Bool)) (bit : Bool) :
    encrypt E n (encPublicKey (pk, encryptedKey)) bit = E.encrypt n pk bit := by
  simp [encrypt]

/-- On any non-canonical public-key word, `encrypt` deterministically returns `[]`. -/
theorem encrypt_of_validPublicKey_eq_false (E : Scheme) (n : ℕ) {pk : List Bool}
    (hpk : validPublicKey pk = false) (bit : Bool) :
    encrypt E n pk bit = pure [] := by
  simp [encrypt, hpk]

/-- Every supported serialized artifact comes from one actual key sample and supported
pointwise encryptions of that same key's secret. -/
theorem mem_support_keyGen_iff (E : Scheme) (n : ℕ) (output : List Bool × List Bool) :
    output ∈ (ProbComp.eval (keyGen E n)).support ↔
      ∃ keys encryptedKey, keys ∈ (ProbComp.eval (E.keyGen n)).support ∧
        E.FreshInputs n keys.1 keys.2 encryptedKey ∧
        output = (encPublicKey (keys.1, encryptedKey), keys.2) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, E.mem_support_encryptBits_iff]
  aesop

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Validate exact `secretWidth n` and `ciphertextWidth n` lengths and execute the decryption
circuit on `sk ++ ciphertext`, returning `false` on malformed key or ciphertext lengths. -/
def decrypt (n : ℕ) (sk ciphertext : List Bool) : Bool :=
  (sk.length == secretWidth n) && (ciphertext.length == ciphertextWidth n) &&
    (D.circuit n).eval interpretation
      (BitString.ofList (secretWidth n + ciphertextWidth n) (sk ++ ciphertext)) 0

/-- `decrypt` returns `true` if and only if `sk` and `ciphertext` match `secretWidth n` and
`ciphertextWidth n` and the decryption circuit evaluates to `true`. -/
theorem decrypt_eq_true_iff (n : ℕ) (sk ciphertext : List Bool) :
    decrypt D n sk ciphertext = true ↔
      sk.length = secretWidth n ∧ ciphertext.length = ciphertextWidth n ∧
        (D.circuit n).eval interpretation
          (BitString.ofList (secretWidth n + ciphertextWidth n) (sk ++ ciphertext)) 0 = true := by
  simp only [decrypt, Bool.and_assoc, Bool.and_eq_true, beq_iff_eq]

/-- `decrypt` rejects (`false`) whenever either `sk` or `ciphertext` fails to match its declared
bit width. -/
theorem decrypt_eq_false_of_length_ne (n : ℕ) {sk ciphertext : List Bool}
    (h : sk.length ≠ secretWidth n ∨ ciphertext.length ≠ ciphertextWidth n) :
    decrypt D n sk ciphertext = false := by
  rcases h with hsk | hct
  · simp [decrypt, hsk]
  · simp [decrypt, hct]

/-- Compile arbitrary raw code and reuse the same public key and encrypted secret at each
scheduled layer. The repetition count is computed from the actual code. -/
def evaluateCircuit (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (inputCount : ℕ) (code : List (Op × List ℕ) × List ℕ) : ProbComp (List (List Bool)) :=
  let count := 2 * depthCode inputCount code
  Scheme.evaluateCircuit D n (List.replicate count pk) (List.replicate count encryptedKey)
    inputs inputCount code

/-- Validate canonical public-artifact framing and exact input count `inputs.length == c.1`, then
evaluate a finite single-output circuit under the serialized public artifact; malformed public keys
or mismatched input counts return `[]`. -/
def evaluate (n : ℕ) (pk : List Bool) (c : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) : ProbComp (List Bool) :=
  if validPublicKey pk && (inputs.length == c.1) then
    let artifact := publicKeyDecoder.decode pk
    (fun outputs => outputs.headD []) <$>
      evaluateCircuit D n artifact.1 artifact.2 inputs c.1 c.2.code
  else
    pure []

/-- On a canonically serialized public artifact and an input list matching `c.1`, `evaluate`
executes `evaluateCircuit` and extracts the single output ciphertext. -/
theorem evaluate_encPublicKey_of_length_eq (n : ℕ) (pk : List Bool)
    (encryptedKey : List (List Bool)) (c : Σ m, Circuit signature m 1)
    {inputs : List (List Bool)} (hinputs : inputs.length = c.1) :
    evaluate D n (encPublicKey (pk, encryptedKey)) c inputs =
      (fun outputs => outputs.headD []) <$>
        evaluateCircuit D n pk encryptedKey inputs c.1 c.2.code := by
  simp [evaluate, hinputs]

/-- On a non-canonical public-key word or mismatched input count, `evaluate` returns `[]`. -/
theorem evaluate_of_invalid (n : ℕ) {pk : List Bool} (c : Σ m, Circuit signature m 1)
    {inputs : List (List Bool)} (h : validPublicKey pk = false ∨ inputs.length ≠ c.1) :
    evaluate D n pk c inputs = pure [] := by
  rcases h with hpk | hlen
  · simp [evaluate, hpk]
  · simp [evaluate, hlen]

/-- Fixed-key bootstrapping permits every finite Boolean circuit. Correctness, uniform
efficiency and circular-security hypotheses are not bundled into the algorithms. -/
def scheme : Scheme where
  keyGen := keyGen E
  encrypt := encrypt E
  decrypt := decrypt D
  evaluate := evaluate D
  permitted _ _ := True

end Cslib.Crypto.Homomorphic.FixedKey
