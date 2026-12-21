/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Uniform

/-!
# Generated-key dual-Regev IND-CPA security from decision LWE

Serializes `DualRegev` public keys `(A, u)` as the `(m + 1) × n` row-major matrix `[u; A]` and
ciphertexts `(b, c₀)` as the `(m + 1)`-entry row vector `(c₀, b)` modulo `2 ^ w`. This embeds
an `(m + 1)`-sample `DecisionLWE` matrix `M = [B * s + e | B]` directly into a challenge pair
`(pk, c)`: columns `1..n` of `M` supply `(u; A)` and column `0` shifted at coordinate `0` by
`μ * 2 ^ (w - 1)` supplies `(c₀, b)`.

Under `DecisionLWE` with `m + 1` samples and error distribution `LWE.noiseLaw w η`, replacing
the generated public key `(A, eᵀ A)` by a uniform `(A, u)` via `DualRegev.dist_keyGen_uniform_le`
costs at most `sqrt(2 ^ (w * n) / 2 ^ m)` and replacing `(c₀, b)` by uniform costs at most
twice the `DecisionLWE` distinguishing advantage (`DualRegev.advantage_game_le`,
`DualRegev.indCPA_of_decisionLWE`).

## Main definitions

* `DualRegev.serializePublicKey`, `DualRegev.decodePublicKey`: row-major public-key bit codecs.
* `DualRegev.serializeSecret`, `DualRegev.decodeSecret`: binary secret-key bit codecs.
* `DualRegev.serializeCiphertext`, `DualRegev.decodeCiphertext`: fixed-width ciphertext codecs.
* `DualRegev.SerializedKeyInputs`, `DualRegev.encSerializedKeyInputs`,
  `DualRegev.SerializedEncCoins`, `DualRegev.encSerializedEncCoins`: serialized key-input and
  encryption-coin structures with `enc_structure` encodings.
* `DualRegev.keyGenSerialized`, `DualRegev.encryptSerialized`, `DualRegev.decryptResidue`,
  `DualRegev.decryptSerialized`: strict-PPT / polynomial-time bit-word algorithms.
* `DualRegev.lweDistinguisher`: uniform hidden-bit `DecisionLWE` reduction with `m + 1` samples.
* `DualRegev.hidingError`: leftover-hash term `sqrt(2 ^ (w * n) / 2 ^ m)`.

## Main results

* `DualRegev.decodePublicKey_serializePublicKey`, `DualRegev.decodeSecret_serializeSecret`,
  `DualRegev.decodeCiphertext_serializeCiphertext`: exact roundtrips for all dimensions and widths.
* `DualRegev.eval_keyGenSerialized`, `DualRegev.eval_keyGenSerialized_fst`,
  `DualRegev.eval_encryptSerialized`, `DualRegev.eval_encryptSerialized_serializePublicKey`,
  `DualRegev.lweExtractChallenge_toBinary`, `DualRegev.decryptSerialized_eq`,
  `DualRegev.keyGenSerialized_encryptSerialized_correct`: exact distributional and decryption
  bridges and zero-error decryption correctness.
* `DualRegev.isPPTOn_keyGenSerialized`, `DualRegev.isPPTOn_encryptSerialized`,
  `DualRegev.computableInPolyTime_decryptSerialized`, `DualRegev.isPPT_lweDistinguisher`:
  uniform strict PPT / polynomial-time certificates.
* `DualRegev.advantage_game_le`, `DualRegev.indCPA_of_decisionLWE`: concrete bound and IND-CPA
  security under `DecisionLWE` with `m + 1` samples and entropy margin `w * n + 2 * k ≤ m`.

## References

* [C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, Section 7.1][GentryPeikertVaikuntanathan2008]
* [C. Peikert, *A Decade of Lattice Cryptography*, Section 5.2.2][Peikert2016]
-/

@[expose] public section

namespace Cslib.Crypto.DualRegev

open ProbComp Probability BitString Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal Cslib.Probability.PMF Cslib.Crypto.Encryption

/-! ### Serialization and total decoding -/

/-- Canonical public keys stack the syndrome row `u` ahead of the `m` rows of `A`, encoded as an
`(m + 1) × n` binary matrix modulo `2 ^ w`. -/
def serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) : List Bool :=
  Cslib.Matrix.toBinary
    (_root_.Matrix.of
      (Fin.cons (α := fun _ => Fin n → ZMod (2 ^ w)) pk.syndrome (fun r => pk.matrix r)))

/-- Total public-key decoder reading the first `n` entries as `u` and the next `m × n` entries as
`A`, padding absent bits with zero. -/
def decodePublicKey (n m w : ℕ) (word : List Bool) : PublicKey n m w :=
  let M := Cslib.Matrix.ofBinary (m + 1) n w word
  ⟨_root_.Matrix.of (fun i j => M i.succ j), fun j => M 0 j⟩

/-- Canonical public-key words roundtrip through `decodePublicKey`. -/
@[simp] theorem decodePublicKey_serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) :
    decodePublicKey n m w (serializePublicKey pk) = pk := by
  ext i j <;> simp [decodePublicKey, serializePublicKey, Cslib.Matrix.ofBinary_toBinary]

/-- A serialized public key has exact bit length `(m + 1) * n * w`. -/
@[simp] theorem length_serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) :
    (serializePublicKey pk).length = (m + 1) * n * w :=
  Cslib.Matrix.length_toBinary _

/-- Canonical ciphertexts write `c₀` followed by the `m` entries of `b` modulo `2 ^ w`. -/
def serializeCiphertext {m w : ℕ} (c : Ciphertext m w) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c.scalar c.vector)

/-- Total ciphertext decoder reading `c₀` from index `0` and `b` from indices `1..m`. -/
def decodeCiphertext (m w : ℕ) (word : List Bool) : Ciphertext m w :=
  let row := Cslib.Matrix.ofBinary 1 (m + 1) w word 0
  ⟨fun i => row i.succ, row 0⟩

/-- Canonical ciphertext words roundtrip through `decodeCiphertext`. -/
@[simp] theorem decodeCiphertext_serializeCiphertext {m w : ℕ} (c : Ciphertext m w) :
    decodeCiphertext m w (serializeCiphertext c) = c := by
  ext i <;> simp [decodeCiphertext, serializeCiphertext, Cslib.Matrix.ofBinary_toBinary]

/-- A serialized ciphertext has exact bit length `(m + 1) * w`. -/
@[simp] theorem length_serializeCiphertext {m w : ℕ} (c : Ciphertext m w) :
    (serializeCiphertext c).length = (m + 1) * w := by
  dsimp only [serializeCiphertext]
  rw [Cslib.Matrix.length_toBinary, Nat.one_mul]

/-- Canonical binary secret words list the `m` Boolean secret coordinates in order (`0` as `false`,
nonzero as `true`). -/
def serializeSecret {m : ℕ} (e : Fin m → ℤ) : List Bool :=
  List.ofFn fun i => decide (e i ≠ 0)

/-- Total binary secret decoder reading the first `m` bits of `word` as `{0, 1}` integer entries
and padding absent bits with zero. -/
def decodeSecret (m : ℕ) (word : List Bool) : Fin m → ℤ :=
  fun i => (word.getD i.val false).toNat

/-- Canonical binary secret words roundtrip through `decodeSecret`. -/
@[simp] theorem decodeSecret_serializeSecret {m : ℕ} (bits : Fin m → Bool) :
    decodeSecret m (serializeSecret fun i => ((bits i).toNat : ℤ)) =
      fun i => ((bits i).toNat : ℤ) := by
  funext i
  cases h : bits i <;> simp [decodeSecret, serializeSecret, h]

/-- A serialized binary secret has exact bit length `m`. -/
@[simp] theorem length_serializeSecret {m : ℕ} (e : Fin m → ℤ) :
    (serializeSecret e).length = m :=
  List.length_ofFn

/-! ### Serialized key generation -/

/-- Random inputs for serialized dual-Regev key generation: `m` rows of `n` residues and `m`
secret bits. -/
@[ext]
structure SerializedKeyInputs where
  /-- List of public-matrix rows (`m` rows of `n` residue representatives). -/
  publicPart : List (List ℕ)
  /-- List of binary secret bits. -/
  bits : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding for serialized key-generation inputs. -/
enc_structure encSerializedKeyInputs : SerializedKeyInputs where
  publicPart : (encList (encList encNat)), bits : encBits

attribute [fun_prop] encSerializedKeyInputs_publicPart_polyTime
  encSerializedKeyInputs_bits_polyTime encSerializedKeyInputs_mk_polyTime

/-- Independently sample the `m × n` matrix entries and `m` binary secret bits. -/
noncomputable def sampleKeyInputsSerialized (n m w : ℕ) : ProbComp SerializedKeyInputs := do
  let publicPart ← OracleComp.replicate m (OracleComp.replicate n (sampleBinaryNat w))
  let bits ← OracleComp.replicate m (ProbComp.uniform Bool)
  return { publicPart, bits }

/-- Coordinate `j` of the syndrome `eᵀ A` modulo `2 ^ w`. -/
def syndromeEntry (m w : ℕ) (inputs : SerializedKeyInputs) (j : ℕ) : ℕ :=
  ((List.range m).map fun i =>
    if inputs.bits.getD i false then (inputs.publicPart.getD i []).getD j 0 else 0).sum % 2 ^ w

/-- Construct the canonical public-key word `[u; A]` from serialized key inputs. -/
def publicKeySerialized (n m w : ℕ) (inputs : SerializedKeyInputs) : List Bool :=
  (List.range n).flatMap (fun j => lowBits w (syndromeEntry m w inputs j)) ++
    (List.range m).flatMap fun i =>
      (List.range n).flatMap fun j =>
        lowBits w ((inputs.publicPart.getD i []).getD j 0 % 2 ^ w)

/-- Normalize the binary secret list to length `m`. -/
def secretSerialized (m : ℕ) (bits : List Bool) : List Bool :=
  (List.range m).map fun i => bits.getD i false

/-- Executable serialized dual-Regev key generation. -/
noncomputable def keyGenSerialized (n m w : ℕ) : ProbComp (List Bool × List Bool) := do
  let inputs ← sampleKeyInputsSerialized n m w
  return (publicKeySerialized n m w inputs, secretSerialized m inputs.bits)

private def decodeKeyInputs (n m w : ℕ) (inputs : SerializedKeyInputs) :
    _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin m → Bool) :=
  (fun i j => ((inputs.publicPart.getD i.val []).getD j.val 0 : ZMod (2 ^ w)),
    fun i => inputs.bits.getD i.val false)

private theorem syndromeEntry_eq {n m w : ℕ} (inputs : SerializedKeyInputs) (j : Fin n) :
    syndromeEntry m w inputs j.val =
      ((castVector w (fun i => ((decodeKeyInputs n m w inputs).2 i).toNat) ᵥ*
        (decodeKeyInputs n m w inputs).1) j).val := by
  unfold syndromeEntry decodeKeyInputs
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_sum, _root_.Matrix.vecMul, dotProduct, castVector]
  exact Finset.sum_congr rfl fun i _ => by cases inputs.bits.getD i.val false <;> simp

private theorem publicKeySerialized_eq (n m w : ℕ) (inputs : SerializedKeyInputs) :
    publicKeySerialized n m w inputs = serializePublicKey
      (publicKeyOf (decodeKeyInputs n m w inputs).1
        (fun i => ((decodeKeyInputs n m w inputs).2 i).toNat)) := by
  unfold publicKeySerialized serializePublicKey publicKeyOf
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.flatten_cons, _root_.Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ]
  congr 1
  · simp only [List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn, syndromeEntry_eq]
  · simp only [List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn, decodeKeyInputs,
      ZMod.val_natCast]

/-- The joint public/secret law of serialized key generation matches typed `DualRegev.keyGen`. -/
theorem eval_keyGenSerialized (n m w : ℕ) :
    ProbComp.eval (keyGenSerialized n m w) =
      (ProbComp.eval (keyGen n m w)).map
        (fun keys => (serializePublicKey keys.1, serializeSecret keys.2)) := by
  have hbits := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (ProbComp.uniform Bool))).symm m
  unfold keyGenSerialized sampleKeyInputsSerialized keyGen
  simp only [pmf_norm, LWE.eval_sampleMatrix, ProbComp.eval_replicate_replicate_sampleBinaryNat,
    hbits, ProbComp.eval_replicateFin, ProbComp.eval_uniform, PMF.pi_uniformOfFintype,
    publicKeySerialized_eq]
  dsimp only [_root_.Matrix]
  refine congrArg (PMF.bind _) (funext fun A => congrArg (PMF.bind _) (funext fun bits => ?_))
  refine congrArg PMF.pure (Prod.ext (congrArg serializePublicKey ?_) ?_)
  · congr 1 <;> ext <;> simp only [decodeKeyInputs, List.getD_ofFn, ZMod.natCast_zmod_val, id_eq]
  · simp only [secretSerialized, serializeSecret, List.map_range_eq_ofFn, List.getD_ofFn, id_eq]
    congr 1 with i : 1
    change bits i = decide (((bits i).toNat : ℤ) ≠ 0)
    cases bits i <;> rfl

/-- The public-key marginal of serialized key generation matches typed `DualRegev.keyGen`. -/
theorem eval_keyGenSerialized_fst (n m w : ℕ) :
    (ProbComp.eval (keyGenSerialized n m w)).map Prod.fst =
      (ProbComp.eval (keyGen n m w)).map (fun keys => serializePublicKey keys.1) := by
  rw [eval_keyGenSerialized, PMF.map_comp]
  rfl

/-! ### Serialized encryption -/

/-- Coins `(secret, error, scalarError)` for serialized dual-Regev encryption. -/
@[ext]
structure SerializedEncCoins where
  /-- List of binary secret vector representatives `s`. -/
  secret : List ℕ
  /-- List of signed integer vector errors `x`. -/
  error : List ℤ
  /-- Signed integer scalar error `x₀`. -/
  scalarError : ℤ
  deriving DecidableEq, Repr

/-- Framing encoding for serialized encryption coins. -/
enc_structure encSerializedEncCoins : SerializedEncCoins where
  secret : (encList encNat), error : (encList encIntBin), scalarError : encIntBin

attribute [fun_prop] encSerializedEncCoins_secret_polyTime
  encSerializedEncCoins_error_polyTime encSerializedEncCoins_scalarError_polyTime
  encSerializedEncCoins_mk_polyTime

/-- Independently sample the uniform secret `s`, error vector `x`, and scalar error `x₀`. -/
noncomputable def sampleEncCoinsSerialized (n m w η : ℕ) : ProbComp SerializedEncCoins := do
  let secret ← OracleComp.replicate n (sampleBinaryNat w)
  let error ← OracleComp.replicate m (sampleCenteredBinomial η)
  let scalarError ← sampleCenteredBinomial η
  return { secret, error, scalarError }

/-- Coordinate `idx` (`0` for `c₀`, `i + 1` for `b i`) of the ciphertext modulo `2 ^ w`. -/
def encryptEntry (n w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) (idx : ℕ) : ℕ :=
  (((((List.range n).map fun j =>
      Cslib.Matrix.binaryEntry n w publicWord idx j * coins.secret.getD j 0).sum : ℕ) +
    if idx = 0 then coins.scalarError + ((message.toNat : ℤ) * 2 ^ (w - 1))
    else coins.error.getD (idx - 1) 0 : ℤ) % (2 ^ w : ℤ)).toNat

/-- Compute all ciphertext bits from an arbitrary public word, message, and coins. -/
def encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) : List Bool :=
  (List.range (m + 1)).flatMap fun idx => lowBits w (encryptEntry n w publicWord message coins idx)

/-- Executable serialized dual-Regev encryption. -/
noncomputable def encryptSerialized (n m w η : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp (List Bool) := do
  let coins ← sampleEncCoinsSerialized n m w η
  return encryptWithCoinsSerialized n m w publicWord message coins

private def decodeEncSecret (n w : ℕ) (coins : SerializedEncCoins) : Fin n → ZMod (2 ^ w) :=
  fun j => (coins.secret.getD j.val 0 : ZMod (2 ^ w))

private def decodeEncError (m : ℕ) (coins : SerializedEncCoins) : Fin m → ℤ :=
  fun i => coins.error.getD i.val 0

private theorem encryptEntry_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) (idx : Fin (m + 1)) :
    encryptEntry n w publicWord message coins idx.val =
      (Fin.cons (α := fun _ => ZMod (2 ^ w))
        (encryptWithCoins (decodePublicKey n m w publicWord) message
          (decodeEncSecret n w coins) (decodeEncError m coins) coins.scalarError).scalar
        (encryptWithCoins (decodePublicKey n m w publicWord) message
          (decodeEncSecret n w coins) (decodeEncError m coins)
          coins.scalarError).vector idx).val := by
  rcases coins with ⟨s, x, x₀⟩
  unfold encryptEntry decodeEncSecret decodeEncError encryptWithCoins decodePublicKey
  dsimp only
  rw [List.map_range_eq_ofFn, List.sum_ofFn]
  have hcast := congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w)
    (((∑ j : Fin n, Cslib.Matrix.binaryEntry n w publicWord idx.val j.val *
        s.getD j.val 0 : ℕ) : ℤ) +
      if idx.val = 0 then x₀ + (message.toNat : ℤ) * 2 ^ (w - 1)
      else x.getD (idx.val - 1) 0))
  rw [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast]
  congr 1
  simp only [Int.cast_add, Nat.cast_sum, Nat.cast_mul, Cslib.Matrix.ofBinary_apply]
  refine Fin.cases (by simp [dotProduct, LWE.encodeBit, add_assoc])
    (fun _ => by simp [Matrix.mulVec, dotProduct, castVector]) idx

private theorem encryptWithCoinsSerialized_eq (n m w : ℕ) (publicWord : List Bool)
    (message : Bool) (coins : SerializedEncCoins) :
    encryptWithCoinsSerialized n m w publicWord message coins = serializeCiphertext
      (encryptWithCoins (decodePublicKey n m w publicWord) message
        (decodeEncSecret n w coins) (decodeEncError m coins) coins.scalarError) := by
  unfold encryptWithCoinsSerialized serializeCiphertext
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.flatMap_def, List.map_range_eq_ofFn, encryptEntry_eq,
    lowBits_eq_ofFn, _root_.Matrix.of_apply]

/-- Serialized encryption has the typed encryption distribution of the decoded public key. -/
theorem eval_encryptSerialized (n m w η : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp.eval (encryptSerialized n m w η publicWord message) =
      (ProbComp.eval (encrypt η (decodePublicKey n m w publicWord) message)).map
        serializeCiphertext := by
  have hx := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (sampleCenteredBinomial η))).symm m
  simp only [pmf_norm, encryptSerialized, sampleEncCoinsSerialized,
    ProbComp.eval_replicate_sampleBinaryNat, hx, encrypt, LWE.eval_sampleVector,
    Function.comp_def, encryptWithCoinsSerialized_eq]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun x =>
    congrArg (PMF.bind _) (funext fun x₀ => ?_)))
  refine congrArg (PMF.pure ∘ serializeCiphertext) ?_
  congr 1 <;> ext k <;> simp only [decodeEncSecret, decodeEncError, List.getD_ofFn,
    ZMod.natCast_zmod_val, id_eq]

/-- On canonical public-key words, serialized encryption matches typed `DualRegev.encrypt`. -/
theorem eval_encryptSerialized_serializePublicKey {n m w η : ℕ} (pk : PublicKey n m w)
    (message : Bool) :
    ProbComp.eval (encryptSerialized n m w η (serializePublicKey pk) message) =
      (ProbComp.eval (encrypt η pk message)).map serializeCiphertext := by
  rw [eval_encryptSerialized, decodePublicKey_serializePublicKey]

/-! ### Serialized decryption and correctness -/

/-- Compute the canonical residue of `c₀ - ⟨e, b⟩` modulo `2 ^ w` from a binary secret word and
ciphertext word using signed binary subtraction. -/
def decryptResidue (m w : ℕ) (secretWord ciphertextWord : List Bool) : ℕ :=
  (((Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 0 : ℤ) -
    (((List.range m).map fun i =>
      if secretWord.getD i false then
        Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 (i + 1)
      else 0).sum : ℕ)) % (2 ^ w : ℤ)).toNat

/-- At width zero, the dual-Regev decryption residue is zero. -/
@[simp] theorem decryptResidue_zero (m : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue m 0 secretWord ciphertextWord = 0 := by
  simp [decryptResidue]

/-- Decrypt a serialized dual-Regev ciphertext word under a binary secret word by rounding
`decryptResidue` via `LWE.decodeResidue`. -/
def decryptSerialized (m w : ℕ) (secretWord ciphertextWord : List Bool) : Bool :=
  LWE.decodeResidue w (decryptResidue m w secretWord ciphertextWord)

/-- Signed word arithmetic computes the canonical residue of `c₀ - ⟨e, b⟩` on the decoded binary
secret and ciphertext. -/
theorem decryptResidue_eq (m w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue m w secretWord ciphertextWord =
      ((decodeCiphertext m w ciphertextWord).scalar -
        castVector w (decodeSecret m secretWord) ⬝ᵥ
          (decodeCiphertext m w ciphertextWord).vector).val := by
  unfold decryptResidue
  rw [List.map_range_eq_ofFn, List.sum_ofFn]
  have hcast : (((Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 0 : ℤ) -
      ((∑ i : Fin m, if secretWord.getD i.val false then
        Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 (i.val + 1) else 0 : ℕ) : ℤ) : ℤ) :
      ZMod (2 ^ w)) = (decodeCiphertext m w ciphertextWord).scalar -
        castVector w (decodeSecret m secretWord) ⬝ᵥ
          (decodeCiphertext m w ciphertextWord).vector := by
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, Nat.cast_sum, decodeCiphertext,
      decodeSecret, castVector, dotProduct, Cslib.Matrix.ofBinary_apply, Fin.val_zero, Fin.val_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by cases secretWord.getD i.val false <;> simp)
  rw [← hcast]
  simpa only [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    (congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w) _)).symm

/-- Serialized dual-Regev decryption agrees with typed `DualRegev.decrypt` on the decoded binary
secret and ciphertext for all dimensions and widths. -/
theorem decryptSerialized_eq (m w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptSerialized m w secretWord ciphertextWord =
      decrypt (decodeSecret m secretWord) (decodeCiphertext m w ciphertextWord) := by
  simp only [decryptSerialized, decrypt, LWE.decode, decryptResidue_eq]

/-- Canonical binary secret and ciphertext words decrypt identically to their typed counterparts. -/
@[simp] theorem decryptSerialized_serialize {m w : ℕ} (bits : Fin m → Bool)
    (ciphertext : Ciphertext m w) :
    decryptSerialized m w (serializeSecret fun i => ((bits i).toNat : ℤ))
      (serializeCiphertext ciphertext) =
      decrypt (fun i => ((bits i).toNat : ℤ)) ciphertext := by
  rw [decryptSerialized_eq, decodeSecret_serializeSecret, decodeCiphertext_serializeCiphertext]

/-- Every key pair generated by `DualRegev.keyGenSerialized` and every supported ciphertext of
`DualRegev.encryptSerialized` decrypt with zero error when `4 * (m * η + η) < 2 ^ w`. -/
theorem keyGenSerialized_encryptSerialized_correct {n m w η : ℕ} (hw : 0 < w)
    (hmargin : 4 * (m * η + η) < 2 ^ w) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized n m w)).support) (μ : Bool)
    {ciphertext : List Bool}
    (hc : ciphertext ∈ (ProbComp.eval (encryptSerialized n m w η keys.1 μ)).support) :
    decryptSerialized m w keys.2 ciphertext = μ := by
  rw [eval_keyGenSerialized, PMF.mem_support_map_iff] at hkeys
  obtain ⟨⟨pk, e⟩, htypedKeys, rfl⟩ := hkeys
  rw [eval_encryptSerialized_serializePublicKey, PMF.mem_support_map_iff] at hc
  obtain ⟨typedCiphertext, htypedCiphertext, rfl⟩ := hc
  have htypedKeys' := htypedKeys
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at htypedKeys'
  obtain ⟨_, -, bits, -, _, rfl⟩ := htypedKeys'
  rw [decryptSerialized_serialize]
  exact keyGen_encrypt_correct hw hmargin htypedKeys μ htypedCiphertext

/-! ### Uniform polynomial-time certificates for honest algorithms -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool} {n m w η j idx : α → ℕ}

/-- Uniform strict PPT generation of serialized dual-Regev key inputs. -/
@[fun_prop]
theorem isPPTOn_sampleKeyInputsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsPPTOn input encSerializedKeyInputs
      (fun a => sampleKeyInputsSerialized (n a) (m a) (w a)) := by
  have _ := (hw.sampleBinaryNat.replicate hn).replicate hm
  have _ := (isPPTOn_uniform_bool (encProd input (encList (encList encNat)))).replicate_bool
    (hm.comp (ComputableInPolyTime.fst input (encList (encList encNat))))
  fun_prop [sampleKeyInputsSerialized]

/-- Compute one coordinate of the binary syndrome `eᵀ A` modulo `2 ^ w` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_syndromeEntry {inputs : α → SerializedKeyInputs}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => syndromeEntry (m a) (w a) (inputs a) (j a)) input encNat := by
  open ComputableInPolyTime in
  have h1 := fst input encUnary
  have hi := snd input encUnary
  exact binary_mod_two_pow
    (binary_sum.comp' <| mapWithInput (unary_range' hm) <|
      ite (bitsGetDWithInput (encSerializedKeyInputs_bits_polyTime (hinputs.comp' h1)) hi false)
        (listGetDWithInput
          (listGetDWithInput (encSerializedKeyInputs_publicPart_polyTime (hinputs.comp' h1))
            hi [])
          (hj.comp' h1) 0)
        (const 0))
    hw

/-- Construct the serialized dual-Regev public-key word `[u; A]` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_publicKeySerialized {inputs : α → SerializedKeyInputs}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs) :
    ComputableInPolyTime (fun a => publicKeySerialized (n a) (m a) (w a) (inputs a))
      input encBits := by
  open ComputableInPolyTime in
  unfold publicKeySerialized
  have h1 := fst input encUnary
  have h11 := h1.comp' (fst (encProd input encUnary) encUnary)
  exact bitsAppend
    (flatMapToBitsWithInput (unary_range' hn) <| bitsLow (hw.comp' h1)
      (computableInPolyTime_syndromeEntry (hm.comp' h1) (hw.comp' h1) (hinputs.comp' h1)
        (snd input encUnary)))
    (flatMapToBitsWithInput (unary_range' hm) <|
      flatMapToBitsWithInput (unary_range' (hn.comp' h1)) <| bitsLow (hw.comp' h11) <|
        binary_mod_two_pow (listGetDWithInput (listGetDWithInput
          (encSerializedKeyInputs_publicPart_polyTime (hinputs.comp' h11))
          ((snd input encUnary).comp' (fst (encProd input encUnary) encUnary)) []) (snd _ _) 0)
        (hw.comp' h11))

/-- Normalize the binary secret list to length `m` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_secretSerialized {bits : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hbits : ComputableInPolyTime bits input encBits) :
    ComputableInPolyTime (fun a => secretSerialized (m a) (bits a)) input encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hm)
    (ComputableInPolyTime.bitsGetDWithInput
      (hbits.comp' (ComputableInPolyTime.fst input encUnary))
      (ComputableInPolyTime.snd input encUnary) false)

/-- Serialized dual-Regev key generation is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_keyGenSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsPPTOn input (encProd encBits encBits)
      (fun a => keyGenSerialized (n a) (m a) (w a)) := by
  have h1 := ComputableInPolyTime.fst input encSerializedKeyInputs
  have h2 := ComputableInPolyTime.snd input encSerializedKeyInputs
  exact (isPPTOn_sampleKeyInputsSerialized hn hm hw).bind_with <|
    ((computableInPolyTime_publicKeySerialized (hn.comp' h1) (hm.comp' h1) (hw.comp' h1) h2).prod
      (computableInPolyTime_secretSerialized (hm.comp' h1)
        (encSerializedKeyInputs_bits_polyTime h2))).isPPTOn

/-- Uniform strict PPT generation of serialized dual-Regev encryption coins. -/
@[fun_prop]
theorem isPPTOn_sampleEncCoinsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input encSerializedEncCoins
      (fun a => sampleEncCoinsSerialized (n a) (m a) (w a) (η a)) := by
  have _ := hw.sampleBinaryNat.replicate hn
  have _ := (hη.comp (ComputableInPolyTime.fst input (encList encNat)))
    |>.sampleCenteredBinomial.replicate
    (hm.comp (ComputableInPolyTime.fst input (encList encNat)))
  fun_prop [sampleEncCoinsSerialized]

/-- Compute one coordinate of the serialized dual-Regev ciphertext in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encryptEntry
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedEncCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedEncCoins)
    (hidx : ComputableInPolyTime idx input encUnary) :
    ComputableInPolyTime
      (fun a => encryptEntry (n a) (w a) (publicWord a) (message a) (coins a) (idx a))
      input encNat := by
  open ComputableInPolyTime in
  unfold encryptEntry
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  have h1 := fst input encUnary
  exact intBin_emodNat' (intBin_add'
    (intBin_natCast.comp' (binary_sum.comp' (mapWithInput (unary_range' hn) <| binary_mul'
      (matrixBinaryEntry (hn.comp' h1) (hw.comp' h1) (hpublicWord.comp' h1) (hidx.comp' h1)
        (snd input encUnary))
      (listGetDWithInput (encSerializedEncCoins_secret_polyTime (hcoins.comp' h1))
        (snd input encUnary) 0))))
    (ite_decide (decide_eq' hidx (const 0))
      (intBin_add' (encSerializedEncCoins_scalarError_polyTime hcoins)
        (intBin_mul' (intBin_natCast_unary.comp' (bool_toUnary.comp' hmessage))
          (intBin_natCast.comp' (binary_two_pow.comp' (unary_sub' hw (const 1))))))
      (listGetDWithInput (encSerializedEncCoins_error_polyTime hcoins)
        (unary_sub' hidx (const 1)) 0)))
    (binary_two_pow.comp' hw)

/-- Assemble all serialized dual-Regev ciphertext bits deterministically in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encryptWithCoinsSerialized
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedEncCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedEncCoins) :
    ComputableInPolyTime
      (fun a => encryptWithCoinsSerialized (n a) (m a) (w a) (publicWord a) (message a) (coins a))
      input encBits := by
  open ComputableInPolyTime in
  unfold encryptWithCoinsSerialized
  exact flatMapToBitsWithInput (unary_range' (unary_add' hm (const 1))) <|
    bitsLow (hw.comp' (fst input encUnary)) (computableInPolyTime_encryptEntry
      (hn.comp' (fst input encUnary)) (hw.comp' (fst input encUnary))
      (hpublicWord.comp' (fst input encUnary)) (hmessage.comp' (fst input encUnary))
      (hcoins.comp' (fst input encUnary)) (snd input encUnary))

/-- Serialized dual-Regev encryption is uniform strict PPT on arbitrary public-key words. -/
@[fun_prop]
theorem isPPTOn_encryptSerialized
    {publicWord : α → List Bool} {message : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool) :
    IsPPTOn input encBits
      (fun a => encryptSerialized (n a) (m a) (w a) (η a) (publicWord a) (message a)) := by
  fun_prop [encryptSerialized]

/-- Compute the dual-Regev decryption residue `c₀ - ⟨e, b⟩` modulo `2 ^ w` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decryptResidue
    {secretWord ciphertextWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptResidue (m a) (w a) (secretWord a) (ciphertextWord a))
      input encNat := by
  fun_prop [decryptResidue]

/-- Serialized dual-Regev decryption is computable in polynomial time on arbitrary secret and
ciphertext words. -/
@[fun_prop]
theorem computableInPolyTime_decryptSerialized
    {secretWord ciphertextWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptSerialized (m a) (w a) (secretWord a) (ciphertextWord a))
      input encBool := by
  unfold decryptSerialized
  fun_prop

end PolyTime

/-! ### Reduction from `(m + 1)`-sample Decision LWE -/

/-- Extract the `(m + 1) × n` public key `[u; A]` from columns `1..n` of an `(m + 1)`-sample
decision-LWE word. -/
def lweExtractPublicKey (n m w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range (m + 1)).flatMap fun i =>
    (List.range n).flatMap fun j =>
      lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord i (j + 1))

/-- Extract the challenge ciphertext `(b, c₀)` from column `0` of an `(m + 1)`-sample decision-LWE
word, adding `message * 2 ^ (w - 1)` to row `0`. -/
def lweExtractChallenge (m n w : ℕ) (lweWord : List Bool) (message : Bool) : List Bool :=
  lowBits w ((Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 0 +
      message.toNat * 2 ^ (w - 1)) % 2 ^ w) ++
    (List.range m).flatMap fun i =>
      lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord (i + 1) 0)

private theorem lweExtractPublicKey_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    lweExtractPublicKey n m w (Cslib.Matrix.toBinary M) =
      serializePublicKey ⟨fun i j => M i.succ j.succ, fun j => M 0 j.succ⟩ := by
  unfold lweExtractPublicKey
  conv_rhs => unfold serializePublicKey; rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, _root_.Matrix.of_apply]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))))
  rw [← lowBits_val_natCast, ← Fin.val_succ j, Cslib.Matrix.binaryEntry_toBinary M i j.succ,
    lowBits_eq_ofFn]
  refine Fin.cases rfl (fun _ => rfl) i

theorem lweExtractChallenge_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) (message : Bool) :
    lweExtractChallenge m n w (Cslib.Matrix.toBinary M) message =
      serializeCiphertext ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w message⟩ := by
  unfold lweExtractChallenge
  conv_rhs => unfold serializeCiphertext; rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.flatMap_def, List.map_range_eq_ofFn, _root_.Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  · have h0 := Cslib.Matrix.binaryEntry_toBinary M 0 0
    simp only [Fin.val_zero] at h0
    rw [lowBits_mod_two_pow, ← lowBits_val_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, h0, lowBits_eq_ofFn]
    cases message <;> simp [LWE.encodeBit]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    have hi := Cslib.Matrix.binaryEntry_toBinary M i.succ 0
    simp only [Fin.val_zero] at hi
    rw [← lowBits_val_natCast, ← Fin.val_succ i, hi, lowBits_eq_ofFn]

/-- Uniform hidden-bit reduction turning an `(m + 1)`-sample `DecisionLWE` challenge matrix word
into a dual-Regev IND-CPA challenge. -/
noncomputable def lweDistinguisher (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Distinguisher := fun security lweWord => do
  let pkWord := lweExtractPublicKey (n security) (m security) (w security) lweWord
  let choice ← adversary.choose security pkWord
  let bit ← ProbComp.uniform Bool
  let msg := if bit then choice.msg₁ else choice.msg₀
  let ctWord := lweExtractChallenge (m security) (n security) (w security) lweWord msg
  let guess ← adversary.guess security choice.state ctWord
  return guess ^^ bit

section DistinguisherPolyTime

variable {α : Type} {input : α ↪ List Bool} {n m w : α → ℕ}

/-- Extract the serialized dual-Regev public key `[u; A]` from a Decision-LWE word in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lweExtractPublicKey {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlweWord : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => lweExtractPublicKey (n a) (m a) (w a) (lweWord a))
      input encBits := by
  open ComputableInPolyTime in
  unfold lweExtractPublicKey
  have h1 := fst input encUnary
  have h11 := h1.comp' (fst (encProd input encUnary) encUnary)
  exact flatMapToBitsWithInput (unary_range' (unary_add' hm (const 1))) <|
    flatMapToBitsWithInput (unary_range' (hn.comp' h1)) <| bitsLow (hw.comp' h11) <|
      matrixBinaryEntry (unary_add' (hn.comp' h11) (const 1)) (hw.comp' h11) (hlweWord.comp' h11)
        ((snd input encUnary).comp' (fst (encProd input encUnary) encUnary))
        (unary_add' (snd _ _) (const 1))

/-- Extract the serialized dual-Regev challenge ciphertext from column `0` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lweExtractChallenge {lweWord : α → List Bool} {message : α → Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlweWord : ComputableInPolyTime lweWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool) :
    ComputableInPolyTime (fun a => lweExtractChallenge (m a) (n a) (w a) (lweWord a) (message a))
      input encBits := by
  open ComputableInPolyTime in
  unfold lweExtractChallenge
  exact bitsAppend (bitsLow hw <| binary_mod' (binary_add'
      (matrixBinaryEntry (unary_add' hn (const 1)) hw hlweWord (const 0) (const 0))
      (binary_mul' (unary_to_binary.comp' (bool_toUnary.comp' hmessage))
        (binary_two_pow.comp' (unary_sub' hw (const 1)))))
    (binary_two_pow.comp' hw)) (flatMapToBitsWithInput (unary_range' hm) <|
      bitsLow (hw.comp' (fst input encUnary)) <| matrixBinaryEntry
        (unary_add' (hn.comp' (fst input encUnary)) (const 1)) (hw.comp' (fst input encUnary))
        (hlweWord.comp' (fst input encUnary)) (unary_add' (snd input encUnary) (const 1)) (const 0))

end DistinguisherPolyTime

/-- Efficient parameter schedules make `lweDistinguisher` one uniform strict PPT distinguisher. -/
theorem isPPT_lweDistinguisher {n m w : ℕ → ℕ} {adversary : Encryption.Adversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hadversary : adversary.IsPPT) : IsPPT encBool (lweDistinguisher n m w adversary) := by
  unfold lweDistinguisher
  refine IsPPTOn.bind_with
    (IsPPTOn.preprocess hadversary.choose (prepare := fun p : ℕ × List Bool =>
      (p.1, lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2)) (by fun_prop))
    ((isPPTOn_uniform_bool _).bind_with <|
      (IsPPTOn.preprocess hadversary.guess
        (prepare := fun p : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          (p.1.1.1, p.1.2.state, lweExtractChallenge (m p.1.1.1) (n p.1.1.1) (w p.1.1.1) p.1.1.2
            (if p.2 = true then p.1.2.msg₁ else p.1.2.msg₀)))
        (by fun_prop)).bind_with (by fun_prop))

/-! ### Exact game identities and hybrid security proof -/

private noncomputable def uniformPublicKeyWord (n m w : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (PublicKey n m w)).map serializePublicKey

private noncomputable def idealCipherGame (n m w : ℕ) (adversary : Encryption.Adversary)
    (security : ℕ) : Game := do
  let pk ← PMF.uniformOfFintype (PublicKey n m w)
  let choice ← ProbComp.eval (adversary.choose security (serializePublicKey pk))
  let c ← PMF.uniformOfFintype (Ciphertext m w)
  ProbComp.eval (adversary.guess security choice.state
    (serializeCiphertext c))

private theorem distinguishingGame_realEnsemble (n m w η : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweDistinguisher n m w adversary security) =
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        (Encryption.publicKeyGame
          (uniformPublicKeyWord (n security) (m security) (w security))
          (fun k => encryptSerialized (n k) (m k) (w k) (η k))
          adversary bit security).map fun guess => guess ^^ bit) := by
  simp only [distinguishingGame_eq_bind, lweDistinguisher, LWE.realEnsemble, LWE.publicMatrixLaw,
    LWE.publicMatrix, Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
    uniformPublicKeyWord, pmf_norm,
    lweExtractPublicKey_toBinary, lweExtractChallenge_toBinary,
    eval_encryptSerialized_serializePublicKey, encrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    LWE.eval_sampleVector, ProbComp.eval_uniform]
  rw [PMF.pi_fin_succ (m security) (LWE.noiseLaw (w security) (η security)),
    ← LWE.eval_errorVector_mod (m security) (w security) (η security)]
  simp only [LWE.noiseLaw, pmf_norm, Fin.cons_zero, Fin.cons_succ]
  rw [← uniform_split_publicKey (m := m security) (n := n security) (w := w security)]
  simp only [pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool),
    PMF.bind_comm (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))]
  refine congrArg (PMF.bind _) (funext fun B => ?_)
  set μx :=
    ProbComp.eval (OracleComp.replicateFin (m security) (sampleCenteredBinomial (η security)))
  set μx₀ := ProbComp.eval (sampleCenteredBinomial (η security))
  set ch := ProbComp.eval (adversary.choose security
    (serializePublicKey ⟨fun i j => B i.succ j, fun j => B 0 j⟩))
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype Bool) ch, PMF.bind_comm μx ch, PMF.bind_comm μx₀ ch,
    PMF.bind_comm (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security))) ch]
  refine congrArg (PMF.bind ch) (funext fun choice => ?_)
  simp_rw [PMF.bind_comm μx (PMF.uniformOfFintype Bool),
    PMF.bind_comm μx₀ (PMF.uniformOfFintype Bool),
    PMF.bind_comm (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
      (PMF.uniformOfFintype Bool)]
  exact congrArg (PMF.bind _) (funext fun bit =>
    congrArg (PMF.bind _) (funext fun s => PMF.bind_comm μx₀ μx _))

private theorem distinguishingGame_uniformEnsemble (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweDistinguisher n m w adversary security) =
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        (idealCipherGame (n security) (m security) (w security) adversary security).map
          fun guess => guess ^^ bit) := by
  simp only [distinguishingGame_eq_bind, lweDistinguisher, LWE.uniformEnsemble, idealCipherGame,
    pmf_norm, lweExtractPublicKey_toBinary, lweExtractChallenge_toBinary, ProbComp.eval_uniform]
  rw [← uniform_split_lweMatrix]
  simp only [pmf_norm, _root_.Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine congrArg (PMF.bind _) (funext fun pk => ?_)
  let ch := ProbComp.eval (adversary.choose security (serializePublicKey pk))
  rw [PMF.bind_comm (PMF.uniformOfFintype (Ciphertext (m security) (w security))) ch,
    PMF.bind_comm (PMF.uniformOfFintype Bool) ch]
  refine congrArg (PMF.bind ch) (funext fun choice => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (Ciphertext (m security) (w security)))]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  let pad := LWE.encodeBit (w security) (if bit then choice.msg₁ else choice.msg₀)
  exact PMF.uniformOfFintype_bind_equiv
    ({ toFun := fun c => ⟨c.vector, c.scalar + pad⟩, invFun := fun c => ⟨c.vector, c.scalar - pad⟩,
       left_inv := fun _ => by ext <;> simp, right_inv := fun _ => by ext <;> simp } :
      Ciphertext (m security) (w security) ≃ Ciphertext (m security) (w security))
    (fun c => (ProbComp.eval (adversary.guess security choice.state (serializeCiphertext c))).bind
      fun guess => PMF.pure (guess ^^ bit))

/-- The statistical hiding error `sqrt(2 ^ (w * n) / 2 ^ m)` from replacing `(A, eᵀ A)` by uniform
`(A, u)`. -/
noncomputable def hidingError (n m w : ℕ) : ℝ≥0 :=
  NNReal.sqrt ((2 : ℝ≥0) ^ (w * n) / 2 ^ m)

/-- Concrete chosen-message bound for dual-Regev in terms of one uniform hidden-bit `(m + 1)`-sample
decision-LWE distinguisher plus the statistical public-key hiding term. -/
theorem advantage_game_le (n m w η : ℕ → ℕ) (adversary : Encryption.Adversary) (security : ℕ) :
    Encryption.advantage
      (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary) security ≤
      2 * Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweDistinguisher n m w adversary security))
        (distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweDistinguisher n m w adversary security)) +
        hidingError (n security) (m security) (w security) := by
  let enc := fun k => encryptSerialized (n k) (m k) (w k) (η k)
  let realPK := (ProbComp.eval (keyGen (n security) (m security) (w security))).map
    (fun keys => serializePublicKey keys.1)
  let unifPK := uniformPublicKeyWord (n security) (m security) (w security)
  let keyD := Encryption.keyDistinguisher enc adversary security
  have hhop1 : Encryption.advantage
      (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k)) enc adversary) security ≤
      2 * Game.advantage (distinguishingGame realPK keyD) (distinguishingGame unifPK keyD) +
        Game.advantage (Encryption.publicKeyGame unifPK enc adversary false security)
          (Encryption.publicKeyGame unifPK enc adversary true security) := by
    simp only [Encryption.advantage, Encryption.eval_game_eq_publicKeyGame,
      eval_keyGenSerialized_fst]
    exact Encryption.advantage_publicKeyGame_le realPK unifPK enc adversary security
  have hdistPK : (2 : ℝ) * Game.advantage (distinguishingGame realPK keyD)
      (distinguishingGame unifPK keyD) ≤
      (hidingError (n security) (m security) (w security) : ℝ) := by
    simp only [Game.advantage_eq_nnDist, coe_nnDist, hidingError, Real.coe_sqrt, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_ofNat]
    have hd : dist (distinguishingGame realPK keyD) (distinguishingGame unifPK keyD) ≤
        Real.sqrt ((2 : ℝ) ^ (w security * n security) / (2 : ℝ) ^ m security) / 2 := by
      refine le_of_eq_of_le (congr (congrArg dist
          (by simp only [distinguishingGame_eq_bind, realPK, pmf_norm]))
          (by simp only [unifPK, uniformPublicKeyWord, distinguishingGame_eq_bind, pmf_norm]))
        ((Probability.PMF.dist_bind_le _ _
          (fun pk => ProbComp.eval (keyD (serializePublicKey pk)))).trans
          (dist_keyGen_uniform_le (n security) (m security) (w security)))
    linarith
  refine hhop1.trans ((add_comm _ _).le.trans (add_le_add ?_ (by exact_mod_cast hdistPK)))
  rw [distinguishingGame_realEnsemble, distinguishingGame_uniformEnsemble]
  simpa only [Game.advantage_self, add_zero] using Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => Encryption.publicKeyGame unifPK enc adversary bit security)
    (fun _ => idealCipherGame (n security) (m security) (w security) adversary security)

open Filter in
/-- Dual-Regev encryption is IND-CPA secure under decision LWE with `m + 1` samples for
centered-binomial errors `LWE.noiseLaw w η`, whenever `n`, `m`, `w` are uniform polynomial-time
computable and eventually satisfy `w * n + 2 * security ≤ m`. -/
theorem indCPA_of_decisionLWE {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k))) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) := by
  intro adversary hadversary
  have hsource := hLWE.encoded (lweDistinguisher n m w adversary)
    (isPPT_lweDistinguisher hn hm hw hadversary)
  exact negligible_of_le ((hsource.const_mul 2).add (negligible_sqrt_pow_two_div_pow_two hmargin))
    (advantage_game_le n m w η adversary)

end Cslib.Crypto.DualRegev
