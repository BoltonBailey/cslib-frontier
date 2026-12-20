/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain
public import CslibFrontier.Crypto.Computational.Homomorphic.Layered

/-!
# Encodings, sizes and construction for depth-budgeted homomorphic encryption

For a depth budget `B`, generate `2 * B + 1` independent base keys and encrypt each secret
under the next public key. Evaluation compiles the circuit and pads its schedule with identity
refresh layers to exactly `2 * B` transitions. All permitted circuits therefore end at the same
final key, including circuits with no gates. Output selection requires no further transition.

The public artifact contains only public keys and encrypted links. The private artifact contains
only the two endpoint secrets. Both use existing framed encodings and total polynomial-time
decoders; `publicKeyLengthBound` bounds the bit length of serialized public artifacts directly in
terms of the chain depth, link width, key length and ciphertext length. A leading ciphertext bit
selects the initial secret for fresh encryptions and the final secret for evaluated ciphertexts.
This adapts Gentry's leveled construction to `Scheme.Correct`, which requires the same decryption
algorithm for both forms. The tag does not claim to hide whether a ciphertext is fresh or
evaluated. There is no encrypted link from the final key back to the initial key.

All algorithms are total. Decryption executes the supplied decryption circuit on a padded or
truncated input, rather than relying on unspecified behavior of the base decryption algorithm
on malformed words. Correctness, native efficiency and security are separate obligations.

The scheme evaluator `(scheme D budget).evaluate` remains single-hop: it starts at the initial
public key and pads to `2 * budget n` transitions. Multi-hop evaluation goes through
`evaluateHop`, which starts at an explicit depth offset `offset` along the public key chain and
evaluates a circuit of depth at most `step`, with the caller tracking the offsets. Only a hop
ending at `offset + step = budget n` produces a ciphertext that `(scheme D budget).decrypt` can
decrypt, because the private artifact retains only the two endpoint secrets (`0` and
`2 * budget n`). A hop ending before `budget n` (including a depth-zero wiring hop at an
intermediate offset) produces a `true`-tagged ciphertext under key `2 * (offset + step)` that
`(scheme D budget).decrypt` cannot decrypt.

This level-indexed hop API is an original adaptation, closest to Gentry's sub-scheme `E^(δ)`
([Gentry2009], Section 2, p. 171). GHV is cited for the multi-hop notion (paraphrase: evaluation
can be applied to its own outputs) [GentryHaleviVaikuntanathan2010]; that notion is not claimed
for the fixed-start scheme evaluator `(scheme D budget).evaluate` itself.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.encPublicKey`: public keys and encrypted links.
* `Cslib.Crypto.Homomorphic.Leveled.publicKeyDecoder`: total public-artifact decoding.
* `Cslib.Crypto.Homomorphic.Leveled.encSecretKey`: the two endpoint secrets.
* `Cslib.Crypto.Homomorphic.Leveled.secretKeyDecoder`: total private-artifact decoding.
* `Cslib.Crypto.Homomorphic.Leveled.encChooseCoinsInput`: seeded message-selection input
  `((1ⁿ, pk), tape)`.
* `Cslib.Crypto.Homomorphic.Leveled.publicKeyLengthBound`: the serialized artifact length bound.
* `Cslib.Crypto.Homomorphic.Leveled.keyPair`: serialize the public and private artifacts.
* `Cslib.Crypto.Homomorphic.Leveled.evaluateCircuit`: pad and evaluate a raw circuit schedule.
* `Cslib.Crypto.Homomorphic.Leveled.evaluateHop`: evaluate one depth-bounded hop starting at an
  offset along the public key chain.
* `Cslib.Crypto.Homomorphic.Leveled.scheme`: the actual depth-budgeted encryption scheme.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.publicKeyLengthBound_mono`: monotonicity of the bound.
* `Cslib.Crypto.Homomorphic.Leveled.length_encPublicKey_le`: the structural length estimate.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2,
  pp. 171--172][Gentry2009]
* [C. Gentry, S. Halevi, and V. Vaikuntanathan, *$i$-Hop Homomorphic Encryption and
  Rerandomizable Yao Circuits*][GentryHaleviVaikuntanathan2010]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-! ### Encodings and serialized sizes -/

/-- Encode every public key and adjacent encrypted link, with no unencrypted secret key. -/
def encPublicKey :
    (List (List Bool) × List (List (List Bool))) ↪ List Bool :=
  encProd (encList encBits) (encList (encList encBits))

/-- Decode every public string; framing errors retain the standard total-decoder behavior. -/
def publicKeyDecoder : Decoder encPublicKey :=
  (Decoder.bits.list).pair (Decoder.bits.list.list)

/-- Encode the initial and final secret, independently of the length of the public key chain. -/
def encSecretKey : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- Decode the two private endpoint secrets from any bit string. -/
def secretKeyDecoder : Decoder encSecretKey := Decoder.bits.pair Decoder.bits

@[simp] theorem publicKeyDecoder_decode_enc (keys : List (List Bool))
    (links : List (List (List Bool))) :
    publicKeyDecoder.decode (encPublicKey (keys, links)) = (keys, links) :=
  publicKeyDecoder.decode_enc _

@[simp] theorem secretKeyDecoder_decode_enc (first last : List Bool) :
    secretKeyDecoder.decode (encSecretKey (first, last)) = (first, last) :=
  secretKeyDecoder.decode_enc _

/-- The private representation charges the framing of its first endpoint. -/
@[simp] theorem length_encSecretKey (first last : List Bool) :
    (encSecretKey (first, last)).length = 2 * first.length + 1 + last.length := by
  simp only [encSecretKey, length_encProd, encBits_apply]

/-- Seeded input `((1ⁿ, pk), tape)` of a message-selection evaluator: the unary security parameter
`n` is framed before the public-key word `pk`, the pair `(1ⁿ, pk)` is framed again, and the raw
coin tape `tape` follows unframed, with no tag bits. -/
abbrev encChooseCoinsInput : (ℕ × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encBits) encBits

/-- Explicit upper bound on the bit length of a serialized leveled public key
`encPublicKey (pks, links)` with `depth + 1` base public keys of length at most `pkBound` and
`depth` encrypted links each consisting of at most `width` base ciphertexts of length at most
`ctBound`. -/
def publicKeyLengthBound (depth width pkBound ctBound : ℕ) : ℕ :=
  2 * ((depth + 1) * (2 * pkBound + 1)) + 1 +
    depth * (2 * (width * (2 * ctBound + 1)) + 1)

/-- `publicKeyLengthBound` is monotone in all four parameters. -/
theorem publicKeyLengthBound_mono {d₁ d₂ w₁ w₂ p₁ p₂ c₁ c₂ : ℕ}
    (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) (hp : p₁ ≤ p₂) (hc : c₁ ≤ c₂) :
    publicKeyLengthBound d₁ w₁ p₁ c₁ ≤ publicKeyLengthBound d₂ w₂ p₂ c₂ :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul (Nat.add_le_add_right hd 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) 1))) 1)
    (Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hw (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1))) 1))

/-- Explicit bit-length bound for `encPublicKey (pks, links)` whenever the key list and link table
satisfy the stated length caps. -/
theorem length_encPublicKey_le (depth width pkBound ctBound : ℕ)
    (pks : List (List Bool)) (links : List (List (List Bool)))
    (hpks_len : pks.length ≤ depth + 1)
    (hpks : ∀ pk ∈ pks, pk.length ≤ pkBound)
    (hlinks_len : links.length ≤ depth)
    (hlinks : ∀ link ∈ links, link.length ≤ width ∧ ∀ ct ∈ link, ct.length ≤ ctBound) :
    (encPublicKey (pks, links)).length ≤ publicKeyLengthBound depth width pkBound ctBound := by
  have hlink (link : List (List Bool)) (hl : link ∈ links) :
      (encList encBits link).length ≤ width * (2 * ctBound + 1) :=
    (length_encList_le encBits link (hlinks link hl).2).trans
      (Nat.mul_le_mul_right _ (hlinks link hl).1)
  rw [encPublicKey, length_encProd, publicKeyLengthBound]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((length_encList_le encBits pks hpks).trans (Nat.mul_le_mul_right _ hpks_len))) 1)
    ((length_encList_le (encList encBits) links hlink).trans (Nat.mul_le_mul_right _ hlinks_len))

/-! ### Depth-budgeted scheme construction -/

/-- Public keys and encrypted links are public; only the endpoint secrets are retained privately.
The intermediate secrets used to construct the links are omitted from both artifacts. -/
def keyPair (depth : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool))) : List Bool × List Bool :=
  (encPublicKey (keys.map Prod.fst, links),
    encSecretKey ((keys.getD 0 ([], [])).2, (keys.getD depth ([], [])).2))

/-- Sample the actual acyclic chain and serialize its public and private projections. -/
def keyGen (E : Scheme) (n budget : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun chain => keyPair (2 * budget) chain.1 chain.2) <$>
    E.generateKeyChain n (2 * budget)

/-- A fresh ciphertext contains a false tag and an encryption under the initial public key. -/
def encrypt (E : Scheme) (n : ℕ) (pk : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  List.cons false <$> E.encrypt n ((publicKeyDecoder.decode pk).1.getD 0 []) bit

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Execute the certified decryption circuit with the endpoint selected by the tag. This
algorithm is independent of the depth budget, including on malformed keys and ciphertexts. -/
def decrypt (n : ℕ) (sk ciphertext : List Bool) : Bool :=
  let endpoints := secretKeyDecoder.decode sk
  let secret := if ciphertext.headD false then endpoints.2 else endpoints.1
  (D.circuit n).eval interpretation
    (BitString.ofList (secretWidth n + ciphertextWidth n) (secret ++ ciphertext.tail)) 0

/-- Compile, pad with identity refreshes, evaluate, and select the original ordered outputs.
`publicKeys` starts with the first target key, omitting the initial input-encryption key.
For an over-budget raw code, `padTo` retains the full compiled schedule; no correctness claim
is made for such inputs. -/
def evaluateCircuit (n budget : ℕ) (publicKeys : List (List Bool))
    (links : List (List (List Bool))) (inputs : List (List Bool))
    (inputCount : ℕ) (code : List (Op × List ℕ) × List ℕ) : ProbComp (List (List Bool)) :=
  let compiled := Layered.compile inputCount code
  let layers := Layered.padTo inputCount (2 * budget) compiled.1
  (fun row => compiled.2.map (row.getD · [])) <$>
    Scheme.evaluateLayers D n publicKeys links inputs layers

/-- Original level-indexed adaptation: strip tags and evaluate a step-bounded circuit starting
at depth offset `offset` along the
public key chain (`2 * offset` layer transitions into the public artifact), and tag the result
with `true`. The scheme evaluator `(scheme D budget).evaluate` remains single-hop; multi-hop
evaluation goes through `evaluateHop`, and the caller tracks the offsets. Only a hop that ends at
`budget n` (`offset + step = budget n`) yields a ciphertext that `(scheme D budget).decrypt` can
decrypt, because the private artifact holds only the two endpoint secrets (`0` and `2 * budget n`).
A hop ending before `budget n` (including a depth-zero wiring hop at an intermediate offset)
produces a `true`-tagged ciphertext under an intermediate key that `(scheme D budget).decrypt`
cannot decrypt. -/
def evaluateHop (n offset step : ℕ) (pk : List Bool) (c : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) : ProbComp (List Bool) :=
  let artifact := publicKeyDecoder.decode pk
  (fun row => true :: row.headD []) <$>
    evaluateCircuit D n step (artifact.1.tail.drop (2 * offset)) (artifact.2.drop (2 * offset))
      (inputs.map List.tail) c.1 c.2.code

/-- Strip fresh tags, evaluate the padded circuit under the public chain, and tag the result
for the final endpoint secret. The correctness contract takes fresh encryptions as inputs. -/
def evaluate (n budget : ℕ) (pk : List Bool) (c : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) : ProbComp (List Bool) :=
  let artifact := publicKeyDecoder.decode pk
  (fun row => true :: row.headD []) <$>
    evaluateCircuit D n budget artifact.1.tail artifact.2 (inputs.map List.tail) c.1 c.2.code

/-- At zero offset, hop evaluation coincides with the single-hop evaluator. -/
@[simp]
theorem evaluateHop_zero (n budget : ℕ) (pk : List Bool) (c : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) :
    evaluateHop D n 0 budget pk c inputs = evaluate D n budget pk c inputs :=
  rfl

/-- The depth-budgeted scheme. Efficiency of the budget family is a separate hypothesis for
the uniform runtime certificates. No correctness or runtime conclusion is bundled as input. -/
def scheme (budget : ℕ → ℕ) : Scheme where
  keyGen n := keyGen E n (budget n)
  encrypt := encrypt E
  decrypt := decrypt D
  evaluate n := evaluate D n (budget n)
  permitted n c := c.2.depth ≤ budget n

end Cslib.Crypto.Homomorphic.Leveled
