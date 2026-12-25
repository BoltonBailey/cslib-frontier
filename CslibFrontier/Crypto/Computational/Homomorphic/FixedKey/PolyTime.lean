/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.DepthTime.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform native certificates for fixed-key bootstrapping

The actual sampler encrypts one secret key under its own public key. Evaluation repeats that
public artifact across the compiled circuit layers; the key sampler takes no circuit or depth
parameter. The certificates charge the complete keys, encrypted secret, circuit code, ciphertext
inputs and outputs, including canonical public-key framing checks in `encrypt` and `evaluate` and
exact width checks in `decrypt`.

Both unchanged widths and the decryption-circuit size are polynomially bounded as a consequence of
the circuit-generator certificate. Width-checked decryption uses a unary polynomial-time
certificate for `secretWidth` (driving `ciphertextWidth` by subtracting from the emitted circuit
arity), which `computableInPolyTime_secretWidth` derives automatically whenever `E.keyGen` is
uniform strict PPT with fixed supported secret length.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.computableInPolyTime_validPublicKey`: validate canonical
  public-artifact framing in polynomial time.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_keyGen`: generate the fixed public artifact.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_encrypt`: encrypt after canonical framing check.
* `Cslib.Crypto.Homomorphic.FixedKey.computableInPolyTime_secretWidth`,
  `Cslib.Crypto.Homomorphic.FixedKey.computableInPolyTime_ciphertextWidth`: unary polynomial-time
  computability of both unchanged widths.
* `Cslib.Crypto.Homomorphic.FixedKey.computableInPolyTime_decrypt`: execute width-checked
  decryption in polynomial time.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_evaluate`: evaluate the complete circuit uniformly.
* `Cslib.Crypto.Homomorphic.FixedKey.polynomiallyBounded_widths`: bound both unchanged widths.
* `Cslib.Crypto.Homomorphic.FixedKey.polynomiallyBounded_decryptionSize`: bound circuit size.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, the self-loop
  construction][Gentry2009]
-/

public section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Circuits Probability Turing.MultiTapeTM

variable {α : Type} {input : α ↪ List Bool} {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {n : α → ℕ} {pk sk ciphertext : α → List Bool}

/-- Canonical public-artifact framing validation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validPublicKey
    (hpk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun a => validPublicKey (pk a)) input encBool := by
  have hreenc : ComputableInPolyTime (fun w : List Bool => encPublicKey (publicKeyDecoder.decode w))
      encBits encBits := publicKeyDecoder.computableInPolyTime.encoding_comp
  realize_ppt [validPublicKey]

include hkeyGen hencrypt in
/-- Generate one base key, encrypt its entire secret under that key, and serialize the artifact.
The key generator has no circuit-size or depth parameter. -/
@[fun_prop]
theorem isPPTOn_keyGen
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input (encProd encBits encBits) (fun a => keyGen E (n a)) := by
  realize_ppt [keyGen, encPublicKey, Encryption.encCircularPublicKey]

include hencrypt in
/-- Check canonical public-key framing and encrypt under the decoded base public key. -/
@[fun_prop]
theorem isPPTOn_encrypt {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBits (fun a => encrypt E (n a) (pk a) (bit a)) := by
  realize_ppt [encrypt]

variable {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))

include hkeyGen in
/-- When `E.keyGen` is uniform strict PPT and every supported secret key at parameter `n` has
length `secretWidth n`, `secretWidth` is computable in polynomial time in unary by evaluating the
total seeded key generator on the empty coin tape. -/
theorem computableInPolyTime_secretWidth
    (hsecret_len : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
      keys.2.length = secretWidth n) :
    ComputableInPolyTime secretWidth encUnary encUnary := by
  obtain ⟨_, _, evalKey, heval, hmem, _⟩ := hkeyGen.exists_total_seeded_evaluator
  have hsample : ComputableInPolyTime (fun m : ℕ => (evalKey m []).2.length)
      encUnary encUnary := by
    have hzero : ComputableInPolyTime (fun m : ℕ => evalKey m [])
        encUnary (encProd encBits encBits) :=
      heval.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
    realize_ppt
  exact (funext fun m => hsecret_len m (evalKey m []) (hmem m [])) ▸ hsample

include hD in
/-- Given a uniform decryption-circuit generator and a polynomial-time unary secret width, the
ciphertext width is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_ciphertextWidth
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    ComputableInPolyTime ciphertextWidth encUnary encUnary := by
  have hsum : ComputableInPolyTime (fun m => secretWidth m + ciphertextWidth m)
      encUnary encUnary := (Boolean.computableInPolyTime_arity_code 1).fst'.comp hD
  have hsub : ComputableInPolyTime
      (fun m => (secretWidth m + ciphertextWidth m) - secretWidth m)
      encUnary encUnary := by realize_ppt
  simpa only [Nat.add_sub_cancel_left] using hsub

include hD in
/-- Validate exact secret and ciphertext widths and execute the generated decryption circuit in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decrypt
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hsk : ComputableInPolyTime sk input encBits)
    (hc : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime (fun a => decrypt D (n a) (sk a) (ciphertext a))
      input encBool := by
  have hciph := computableInPolyTime_ciphertextWidth D hD hsecret
  have heval := Boolean.computableInPolyTime_evalCircuit (hD.comp hn) (hsk.bitsAppend hc)
  realize_ppt [decrypt]

variable (hevaluate : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))

include hencrypt hevaluate hD in
/-- Compute the actual output depth, repeat the public artifact, and run the compiler and
encrypted evaluator. Both binary indices and all copied artifact data are charged. -/
@[fun_prop]
theorem isPPTOn_evaluateCircuit {inputCount : α → ℕ}
    {encryptedKey inputs : α → List (List Bool)}
    {code : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hcount : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input Boolean.encCode) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateCircuit D (n a) (pk a) (encryptedKey a) (inputs a)
        (inputCount a) (code a)) := by
  realize_ppt [evaluateCircuit]

include hencrypt hevaluate hD in
/-- One uniform native certificate evaluates all finite circuits under the same public artifact.
It charges canonical public-key framing validation, the complete encoded circuit, and inputs
without any correctness or width premise. -/
@[fun_prop]
theorem isPPTOn_evaluate {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits (fun a => evaluate D (n a) (pk a) (c a) (inputs a)) := by
  have hparts := (Boolean.computableInPolyTime_arity_code 1).comp hc
  have _ := hparts.fst'
  have _ := hparts.snd'
  realize_ppt [evaluate]

include hD in
/-- Unary input arity in the emitted decryption circuit bounds both unchanged widths
polynomially in the security parameter. No separate width-computability premise is needed. -/
theorem polynomiallyBounded_widths :
    PolynomiallyBounded secretWidth ∧ PolynomiallyBounded ciphertextWidth := by
  have hview := Boolean.computableInPolyTime_arity_code 1
  have htotal : PolynomiallyBounded (fun n => secretWidth n + ciphertextWidth n) :=
    (hview.fst'.comp hD).polynomiallyBounded
  exact ⟨htotal.mono_of_le (fun n => Nat.le_add_right (secretWidth n) (ciphertextWidth n)),
    htotal.mono_of_le (fun n => Nat.le_add_left (ciphertextWidth n) (secretWidth n))⟩

include hD in
/-- A uniform native circuit generator also bounds the number of decryption gates. -/
theorem polynomiallyBounded_decryptionSize :
    PolynomiallyBounded (fun n => (D.circuit n).size) := by
  have hview := Boolean.computableInPolyTime_arity_code 1
  have hlen : ComputableInPolyTime (fun n => (D.circuit n).code.1.length) encUnary encUnary :=
    (ComputableInPolyTime.length_list Boolean.encGate).comp (hview.snd'.fst'.comp hD)
  exact hlen.polynomiallyBounded.mono_of_le (fun n => (Circuit.length_code_fst (D.circuit n)).ge)

include hkeyGen hencrypt in
/-- The constructed scheme's actual key generator is strict PPT. -/
@[fun_prop]
theorem isPPTOn_scheme_keyGen :
    IsPPTOn encUnary (encProd encBits encBits) (scheme D).keyGen :=
  isPPTOn_keyGen hkeyGen hencrypt (by fun_prop)

include hencrypt in
/-- The constructed scheme's actual encryption algorithm is strict PPT. -/
@[fun_prop]
theorem isPPTOn_scheme_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun (n, pk, bit) => (scheme D).encrypt n pk bit) := by
  apply isPPTOn_encrypt hencrypt <;> fun_prop

include hD in
/-- The constructed scheme's actual decryption algorithm is total polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_scheme_decrypt
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D).decrypt n sk c)
      (encProd encUnary (encProd encBits encBits)) encBool := by
  apply computableInPolyTime_decrypt D hD hsecret <;> fun_prop

include hencrypt hevaluate hD in
/-- The constructed scheme's actual evaluator is strict PPT uniformly in the full circuit. -/
@[fun_prop]
theorem isPPTOn_scheme_evaluate :
    IsPPTOn
      (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) => (scheme D).evaluate n pk C cts) := by
  apply isPPTOn_evaluate hencrypt D hD hevaluate <;> fun_prop

end Cslib.Crypto.Homomorphic.FixedKey
