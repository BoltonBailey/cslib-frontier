/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Waters (2005) Standard-Model Signatures: Scheme and Algebraic Properties

This module formalizes the algorithms, strict polynomial-time certificates, completeness, and
canonical CDH-extraction identity of Brent Waters' standard-model signature scheme (Waters,
EUROCRYPT 2005) over a symmetric `DecodablePairingGroupFamily` `P` (`P.G₁ = P.G₀.self`) and a
polynomial-time group-description family `description : ℕ → P.G₀.Desc`.

Groups are written additively (`ZMod q`-modules), so `a • g` denotes $g^a$:
* At security parameter `n`, key generation draws `a, b, α', α₀, …, α_{n-1}` via `P.G₀.sampleExp`
  and publishes `pk = (n, g₁ = a • g, g₂ = b • g, u' = α' • g, u = [α_i • g])` alongside secret
  key `sk = (n, (a * b) • g, u', u)`.
* Waters' programmable hash on an `n`-bit message `M` is `H_W(M) = u' + ∑_{M[i]=true} u_i`,
  computed word-by-word via `watersHashWord` with `DecodablePairingGroupFamily.elem₀OrZero` so that
  polynomial-time accumulator length bounds hold unconditionally on all inputs.
* Signing draws `r ← P.G₀.sampleExp n d` and outputs `σ = (sk + r • H_W(M), r • g)`.
* Verification decodes canonical encodings, checks `P.isElem₀` on all key and signature group
  elements and `msg.length == pk.uWords.length`, and checks the pairing identity
  `e(σ₁, g) = e(g₁, g₂) + e(H_W(M), σ₂)` in `P.GT`.

Because `SignatureScheme` fixes the message length at `n` for parameter `n`, `watersSignatureScheme`
is directly a `SignatureScheme`. Wrapping it with any collision-resistant `HashFamily H` via
`HashAndSign.scheme` yields `watersWordScheme : WordSignatureScheme` on unrestricted `List Bool`
messages. In `CslibFrontier/Crypto/Computational/WatersSig/Security.lean`, `SignatureScheme.EUFCMA`
for `watersSignatureScheme` is proved under `P.G₀.CDH` alone (no random
oracle or auxiliary hardness assumptions), whereas `WordSignatureScheme.EUFCMA` for
`watersWordScheme` additionally requires a polynomial-time collision-resistant `hH : HashFamily H`.

## Main definitions

* `Cslib.Crypto.Waters.WatersPK`, `Cslib.Crypto.Waters.WatersSK`,
  `Cslib.Crypto.Waters.WatersSig`: structured public keys, secret keys, and signatures with
  encodings `encWatersPK`, `encWatersSK`, `encWatersSig` and decoders `watersPKDecoder`,
  `watersSKDecoder`, `watersSigDecoder`.
* `Cslib.Crypto.Waters.watersHashElem`, `Cslib.Crypto.Waters.watersHashWord`: typed and
  word-level Waters programmable hash functions.
* `Cslib.Crypto.Waters.watersKeyPairOfExps`, `Cslib.Crypto.Waters.watersKeyGen`,
  `Cslib.Crypto.Waters.watersSign`, `Cslib.Crypto.Waters.watersVerify`: deterministic keypair
  builder, uniform strict-PPT key generation and signing, and polynomial-time canonical
  verification.
* `Cslib.Crypto.Waters.watersSignatureScheme`, `Cslib.Crypto.Waters.watersWordScheme`:
  bundled `SignatureScheme` on `n`-bit messages and `HashAndSign` `WordSignatureScheme` on
  arbitrary `List Bool` messages.

## Main results

* `Cslib.Crypto.Waters.watersHashWord_encode_eq`,
  `Cslib.Crypto.Waters.list_smul_encode_gen`: word-level Waters hash and generator-exponent list
  encoding bridges.
* `Cslib.Crypto.Waters.isPPTOn_watersKeyGen`, `Cslib.Crypto.Waters.isPPTOn_watersSign`,
  `Cslib.Crypto.Waters.computableInPolyTime_watersVerify`: strict-PPT and polynomial-time
  certificates for key generation, signing, and verification.
* `Cslib.Crypto.Waters.watersVerify_sign`: perfect completeness on `n`-bit messages.
* `Cslib.Crypto.Waters.watersVerify_eq_true_iff`,
  `Cslib.Crypto.Waters.cdhExtract_of_watersVerify`: verification characterization and CDH
  extraction `σ₁ - J • σ₂ = (α * β) • g` whenever the Waters exponent vanishes.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign composition, locator not verified; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Key and signature wire structures, encodings, and decoders -/

/-- Public verification key for Waters (2005) signatures, storing the unary parameter `secParam`,
group generators `g1Word = a • g`, `g2Word = b • g`, `uPrimeWord = α' • g`, and message-bit bases
`uWords = [u₀, …, u_{n-1}]` as `P.G₀` word encodings. -/
structure WatersPK where
  /-- Security parameter (matching `uWords.length` for honest keys). -/
  secParam : ℕ
  /-- First DH challenge base `a • g`. -/
  g1Word : List Bool
  /-- Second DH challenge base `b • g`. -/
  g2Word : List Bool
  /-- Constant Waters hash base `u'`. -/
  uPrimeWord : List Bool
  /-- Bit-indexed Waters hash bases `[u₀, …, u_{n-1}]`. -/
  uWords : List (List Bool)
  deriving DecidableEq, Repr

/-- Secret signing key for Waters (2005) signatures. -/
structure WatersSK where
  /-- Security parameter used for `sampleExp`. -/
  secParam : ℕ
  /-- Secret base element `(a * b) • g`. -/
  skElemWord : List Bool
  /-- Constant Waters hash base `u'`. -/
  uPrimeWord : List Bool
  /-- Bit-indexed Waters hash bases `[u₀, …, u_{n-1}]`. -/
  uWords : List (List Bool)
  deriving DecidableEq, Repr

/-- Signature pair `(σ₁, σ₂)` for Waters (2005) signatures. -/
structure WatersSig where
  /-- First group element `sk + r • H_W(M)`. -/
  sig1Word : List Bool
  /-- Randomization element `r • g`. -/
  sig2Word : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `WatersPK`. -/
dec_structure encWatersPK watersPKDecoder : WatersPK where
  secParam : Decoder.unary,
  g1Word : Decoder.bits,
  g2Word : Decoder.bits,
  uPrimeWord : Decoder.bits,
  uWords : (Decoder.list Decoder.bits)

/-- Encoding and total polynomial-time decoder for `WatersSK`. -/
dec_structure encWatersSK watersSKDecoder : WatersSK where
  secParam : Decoder.unary,
  skElemWord : Decoder.bits,
  uPrimeWord : Decoder.bits,
  uWords : (Decoder.list Decoder.bits)

/-- Encoding and total polynomial-time decoder for `WatersSig`. -/
dec_structure encWatersSig watersSigDecoder : WatersSig where
  sig1Word : Decoder.bits,
  sig2Word : Decoder.bits

/-! ### Typed and word-level Waters programmable hash -/

section Hash

variable (P : DecodablePairingGroupFamily)

/-- Typed Waters hash `H_W(M) = u' + ∑_{M[i]=true} u_i` computed by folding over `msg.zip us`. -/
@[expose] def watersHashElem (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) : P.G₀.Carrier d :=
  (msg.zip us).foldl (fun acc p => if p.1 then acc + p.2 else acc) u'

/-- Word-level Waters hash using sanitized group element words so length invariants hold
unconditionally. -/
def watersHashWord (d : P.G₀.Desc) (uPrimeWord : List Bool)
    (uWords : List (List Bool)) (msg : List Bool) : List Bool :=
  (msg.zip uWords).foldl
    (fun acc bitElem => if bitElem.1 then P.G₀.add (d, acc, P.elem₀OrZero d bitElem.2)
      else acc)
    (P.elem₀OrZero d uPrimeWord)

private theorem watersHashWord_aux (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    (msg.zip (us.map (P.G₀.encode d))).foldl
      (fun acc bitElem => if bitElem.1 then P.G₀.add (d, acc, P.elem₀OrZero d bitElem.2)
        else acc)
      (P.G₀.encode d u') =
      P.G₀.encode d (watersHashElem P d u' us msg) := by
  induction msg generalizing u' us with
  | nil => simp [watersHashElem]
  | cons b msg ih =>
    cases us with
    | nil => simp [watersHashElem]
    | cons u us =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, watersHashElem]
      cases b with
      | false => exact ih u' us
      | true =>
        simp only [↓reduceIte, DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.add_encode]
        exact ih (u' + u) us

/-- On encoded group elements, `watersHashWord` agrees with `P.G₀.encode d (watersHashElem ...)`. -/
theorem watersHashWord_encode_eq (d : P.G₀.Desc) (u' : P.G₀.Carrier d)
    (us : List (P.G₀.Carrier d)) (msg : List Bool) :
    watersHashWord P d (P.G₀.encode d u') (us.map (P.G₀.encode d)) msg =
      P.G₀.encode d (watersHashElem P d u' us msg) := by
  simpa only [watersHashWord, DecodablePairingGroupFamily.elem₀OrZero_encode] using
    watersHashWord_aux P d u' us msg

/-- Mapping encoded scalar multiplication of the generator over an exponent list `αs` equals
encoding each `(αi : ZMod (P.G₀.order d)) • P.G₀.generator d`. -/
theorem list_smul_encode_gen (d : P.G₀.Desc) (αs : List ℕ) :
    (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d (P.G₀.generator d))) =
      (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • P.G₀.generator d).map (P.G₀.encode d) := by
  rw [List.map_map]
  exact List.map_congr_left fun αi _ => P.G₀.smul_encode d αi (P.G₀.generator d)

@[fun_prop] theorem computableInPolyTime_watersHashWord {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {uPrimeWord : α → List Bool}
    {uWords : α → List (List Bool)} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu' : ComputableInPolyTime uPrimeWord enc encBits)
    (hus : ComputableInPolyTime uWords enc (encList encBits))
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => watersHashWord P (d a) (uPrimeWord a) (uWords a) (msg a))
      enc encBits := by
  obtain ⟨c, k, hlen⟩ := P.G₀.exists_length_encode_le
  have _ := hd.polyBounded_length
  let step : P.G₀.Desc → List Bool → Bool × List Bool → List Bool := fun d' acc bitElem =>
    if bitElem.1 then P.G₀.add (d', acc, P.elem₀OrZero d' bitElem.2) else acc
  refine ComputableInPolyTime.foldlWith_inv (encA := encProd encBool encBits)
    (encL := encList (encProd encBool encBits)) (par := d)
    (list := fun a => (msg a).zip (uWords a))
    (init := fun a => P.elem₀OrZero (d a) (uPrimeWord a))
    (step := step) hd (by realize_ppt) (by realize_ppt) (by realize_ppt [step])
    (inv := fun a acc => acc ∈ Set.range (P.G₀.encode (d a)))
    (fun a => P.elem₀OrZero_mem_range (d a) (uPrimeWord a)) ?_
    (size := fun a => c * ((P.G₀.encDesc (d a)).length + 1) ^ k) (by growth_poly) ?_
  · rintro a acc ⟨b, w⟩ _ ⟨x, rfl⟩
    dsimp only [step]
    cases b
    · exact ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ := P.elem₀OrZero_mem_range (d a) w
      exact ⟨x + y, by simp only [↓reduceIte, ← hy, P.G₀.add_encode]⟩
  · rintro a acc ⟨x, rfl⟩
    simpa only [encBits_apply] using hlen (d a) x

end Hash

/-! ### Key generation, signing, verification, and bundled schemes -/

section SchemeDefs

variable (P : DecodablePairingGroupFamily)

/-- Deterministically construct encoded Waters `(pk, sk)` pair from sampled natural exponents. -/
@[expose] def watersKeyPairOfExps (n : ℕ) (d : P.G₀.Desc) (a b α' : ℕ) (αs : List ℕ) :
    List Bool × List Bool :=
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let g1Word := P.G₀.smul (d, a, gWord)
  let g2Word := P.G₀.smul (d, b, gWord)
  let uPrimeWord := P.G₀.smul (d, α', gWord)
  let uWords := αs.map fun αi => P.G₀.smul (d, αi, gWord)
  let skElemWord := P.G₀.smul (d, a * b, gWord)
  (encWatersPK ⟨n, g1Word, g2Word, uPrimeWord, uWords⟩,
   encWatersSK ⟨n, skElemWord, uPrimeWord, uWords⟩)

/-- Waters key generation at security parameter `n` for group description `description n`. -/
@[expose] noncomputable def watersKeyGen (description : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d := description n
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let α' ← P.G₀.sampleExp n d
  let αs ← (P.G₀.sampleExp n d).replicate n
  return watersKeyPairOfExps P n d a b α' αs

/-- Waters signing algorithm taking encoded secret key `skWord` and message `msg`. -/
@[expose] noncomputable def watersSign (description : ℕ → P.G₀.Desc) (skWord msg : List Bool) :
    ProbComp (List Bool) :=
  let sk := watersSKDecoder.decode skWord
  if skWord == encWatersSK sk then do
    let d := description sk.secParam
    let r ← P.G₀.sampleExp sk.secParam d
    let gWord := P.G₀.encode d (P.G₀.generator d)
    let hWord := watersHashWord P d sk.uPrimeWord sk.uWords msg
    let σ₁Word := P.G₀.add (d, P.elem₀OrZero d sk.skElemWord, P.G₀.smul (d, r, hWord))
    let σ₂Word := P.G₀.smul (d, r, gWord)
    return encWatersSig ⟨σ₁Word, σ₂Word⟩
  else
    return []

/-- Canonical pairing-based Waters verification on `(pkWord, msg, sigWord)`. -/
def watersVerify (description : ℕ → P.G₀.Desc) (pkWord msg sigWord : List Bool) : Bool :=
  let pk := watersPKDecoder.decode pkWord
  let sig := watersSigDecoder.decode sigWord
  let d := description pk.secParam
  (pkWord == encWatersPK pk) &&
  (sigWord == encWatersSig sig) &&
  (msg.length == pk.uWords.length) &&
  P.isElem₀ (d, pk.g1Word) &&
  P.isElem₀ (d, pk.g2Word) &&
  P.isElem₀ (d, pk.uPrimeWord) &&
  pk.uWords.all (fun w => P.isElem₀ (d, w)) &&
  P.isElem₀ (d, sig.sig1Word) &&
  P.isElem₀ (d, sig.sig2Word) &&
  let gWord := P.G₀.encode d (P.G₀.generator d)
  let hWord := watersHashWord P d pk.uPrimeWord pk.uWords msg
  let lhs := P.pairEncoded (d, sig.sig1Word, gWord)
  let rhs := P.GT.add (d, P.pairEncoded (d, pk.g1Word, pk.g2Word),
    P.pairEncoded (d, hWord, sig.sig2Word))
  lhs == rhs

/-! ### Efficiency certificates -/

theorem isPPTOn_watersKeyGen {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (watersKeyGen P description) := by
  realize_ppt [watersKeyGen, watersKeyPairOfExps]

theorem isPPTOn_watersSign {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => watersSign P description p.1 p.2) := by
  realize_ppt [watersSign]

@[fun_prop] theorem computableInPolyTime_watersVerify {description : ℕ → P.G₀.Desc}
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => watersVerify P description p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  realize_ppt [watersVerify]

/-! ### Completeness and algebraic CDH extraction -/

/-- Verification equivalence on canonical public keys: `watersVerify` succeeds iff `sigWord`
decodes cleanly to `encWatersSig ⟨encode σ₁, encode σ₂⟩` with `msg.length = us.length` and the
bilinear equation holds in `P.GT`. -/
theorem watersVerify_eq_true_iff (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (g₁ g₂ u' : P.G₀.Carrier (description n))
    (us : List (P.G₀.Carrier (description n))) (msg sigWord : List Bool) :
    let pkWord := encWatersPK ⟨n, P.G₀.encode (description n) g₁,
      P.G₀.encode (description n) g₂, P.G₀.encode (description n) u',
      us.map (P.G₀.encode (description n))⟩
    watersVerify P description pkWord msg sigWord = true ↔
      msg.length = us.length ∧
      ∃ σ₁ σ₂ : P.G₀.Carrier (description n),
        sigWord = encWatersSig ⟨P.G₀.encode (description n) σ₁,
          P.G₀.encode (description n) σ₂⟩ ∧
        ∃ sg₁ sg₂ sg₀ : ZMod (P.G₀.order (description n)),
          g₁ = sg₁ • P.G₀.generator (description n) ∧
          g₂ = sg₂ • P.G₀.generator (description n) ∧
          watersHashElem P (description n) u' us msg = sg₀ • P.G₀.generator (description n) ∧
          ∃ s₁ s₂ : ZMod (P.G₀.order (description n)),
            σ₁ = s₁ • P.G₀.generator (description n) ∧
            σ₂ = s₂ • P.G₀.generator (description n) ∧
            s₁ = sg₁ * sg₂ + sg₀ * s₂ := by
  intro pkWord
  have hisElem (x : P.G₀.Carrier (description n)) :
      P.isElem₀ (description n, P.G₀.encode (description n) x) = true :=
    P.toDecodableG₀.isElem_encode (description n) x
  have hall : (us.map (P.G₀.encode (description n))).all
      (fun w => P.isElem₀ (description n, w)) = true :=
    List.all_eq_true.mpr fun _ hw => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      exact hisElem u
  constructor
  · intro hv
    dsimp only [pkWord, watersVerify] at hv
    rw [watersPKDecoder.decode_enc, hall] at hv
    simp only [beq_self_eq_true, Bool.true_and, List.length_map, hisElem,
      Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨hsigCan, hlen⟩, he1⟩, he2⟩, hpair⟩
    obtain ⟨σ₁', _, hσ₁⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he1
    obtain ⟨σ₂', _, hσ₂⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he2
    let σ₁ : P.G₀.Carrier (description n) := σ₁'
    let σ₂ : P.G₀.Carrier (description n) := σ₂'
    change P.G₀.encode (description n) σ₁ = _ at hσ₁
    change P.G₀.encode (description n) σ₂ = _ at hσ₂
    have hsig_eq : sigWord = encWatersSig ⟨P.G₀.encode (description n) σ₁,
        P.G₀.encode (description n) σ₂⟩ := by
      rw [hsigCan, hσ₁, hσ₂]
    obtain ⟨sg₁, hsg₁⟩ := P.G₀.smul_generator_surjective (description n) g₁
    obtain ⟨sg₂, hsg₂⟩ := P.G₀.smul_generator_surjective (description n) g₂
    obtain ⟨sg₀, hsg₀⟩ := P.G₀.smul_generator_surjective (description n)
      (watersHashElem P (description n) u' us msg)
    obtain ⟨s₁, hs₁⟩ := P.G₀.smul_generator_surjective (description n) σ₁
    obtain ⟨s₂, hs₂⟩ := P.G₀.smul_generator_surjective (description n) σ₂
    dsimp only at hsg₁ hsg₂ hsg₀ hs₁ hs₂
    refine ⟨hlen, σ₁, σ₂, hsig_eq, sg₁, sg₂, sg₀, hsg₁.symm, hsg₂.symm, hsg₀.symm,
      s₁, s₂, hs₁.symm, hs₂.symm, ?_⟩
    rw [← hσ₁, ← hσ₂, watersHashWord_encode_eq, ← hsg₀, ← hsg₁, ← hsg₂, ← hs₁, ← hs₂,
      show P.G₀.encode (description n) (P.G₀.generator (description n)) =
        P.G₀.encode (description n)
          ((1 : ZMod (P.G₀.order (description n))) • P.G₀.generator (description n)) by simp,
      P.pairEncoded_smul_smul_self hSym, P.pairEncoded_smul_smul_self hSym,
      P.pairEncoded_smul_smul_self hSym,
      P.GT.add_encode, (P.GT.encode_injective (description n)).eq_iff, ← add_smul] at hpair
    have hinj := P.GT.toFamily.smul_generator_injective (description n) hpair
    simpa only [mul_one] using hinj
  · rintro ⟨hlen, σ₁, σ₂, rfl, sg₁, sg₂, sg₀, rfl, rfl, hh, s₁, s₂, rfl, rfl, heq⟩
    dsimp only [pkWord, watersVerify]
    rw [watersPKDecoder.decode_enc, watersSigDecoder.decode_enc, hall]
    simp only [beq_self_eq_true, Bool.true_and, List.length_map, hlen,
      hisElem, Bool.and_true]
    rw [watersHashWord_encode_eq, hh,
      show P.G₀.encode (description n) (P.G₀.generator (description n)) =
        P.G₀.encode (description n)
          ((1 : ZMod (P.G₀.order (description n))) • P.G₀.generator (description n)) by simp,
      P.pairEncoded_smul_smul_self hSym, P.pairEncoded_smul_smul_self hSym,
      P.pairEncoded_smul_smul_self hSym,
      P.GT.add_encode, beq_iff_eq, (P.GT.encode_injective (description n)).eq_iff, ← add_smul, heq,
      mul_one]

/-- Perfect completeness of Waters signatures on `n`-bit messages under symmetric pairings. -/
theorem watersVerify_sign (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (watersKeyGen P description n)).support)
    (msg : List Bool) (hmsg : msg.length = n)
    (sigWord : List Bool)
    (hsig : sigWord ∈ (ProbComp.eval (watersSign P description keys.2 msg)).support) :
    watersVerify P description keys.1 msg sigWord = true := by
  supp_cases hkeys [watersKeyGen] with ⟨a, _, b, _, α', _, αs, hαs, rfl⟩
  have hlen_αs : αs.length = n := ((ProbComp.mem_support_replicate_iff n _ αs).mp hαs).1
  dsimp only [watersKeyPairOfExps] at hsig ⊢
  let d := description n
  let g := P.G₀.generator d
  let α : ZMod (P.G₀.order d) := (a : ZMod (P.G₀.order d))
  let β : ZMod (P.G₀.order d) := (b : ZMod (P.G₀.order d))
  let u' : P.G₀.Carrier d := (α' : ZMod (P.G₀.order d)) • g
  let us : List (P.G₀.Carrier d) := αs.map fun (αi : ℕ) => (αi : ZMod (P.G₀.order d)) • g
  have hus_enc : (αs.map fun (αi : ℕ) => P.G₀.smul (d, αi, P.G₀.encode d g)) =
      us.map (P.G₀.encode d) := list_smul_encode_gen P d αs
  have hpk_eq :
      encWatersPK ⟨n, P.G₀.smul (d, a, P.G₀.encode d g), P.G₀.smul (d, b, P.G₀.encode d g),
        P.G₀.smul (d, α', P.G₀.encode d g),
        αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)⟩ =
        encWatersPK ⟨n, P.G₀.encode d (α • g), P.G₀.encode d (β • g), P.G₀.encode d u',
          us.map (P.G₀.encode d)⟩ := by
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, hus_enc]
  have hsk_eq :
      encWatersSK ⟨n, P.G₀.smul (d, a * b, P.G₀.encode d g),
        P.G₀.smul (d, α', P.G₀.encode d g),
        αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)⟩ =
        encWatersSK ⟨n, P.G₀.encode d ((α * β) • g), P.G₀.encode d u',
          us.map (P.G₀.encode d)⟩ := by
    rw [P.G₀.smul_encode, Nat.cast_mul, P.G₀.smul_encode, hus_enc]
  rw [hsk_eq] at hsig
  dsimp only [watersSign] at hsig
  rw [watersSKDecoder.decode_enc] at hsig
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  rcases hsig with ⟨r, _, rfl⟩
  obtain ⟨ξ, hξ⟩ := P.G₀.smul_generator_surjective d (watersHashElem P d u' us msg)
  dsimp only at hξ
  let ρ : ZMod (P.G₀.order d) := (r : ZMod (P.G₀.order d))
  have hsig_eq :
      encWatersSig
          ⟨P.G₀.add (d, P.elem₀OrZero d (P.G₀.encode d ((α * β) • g)),
            P.G₀.smul (d, r, watersHashWord P d (P.G₀.encode d u') (us.map (P.G₀.encode d)) msg)),
            P.G₀.smul (d, r, P.G₀.encode d g)⟩ =
        encWatersSig
          ⟨P.G₀.encode d ((α * β + ρ * ξ) • g), P.G₀.encode d (ρ • g)⟩ := by
    rw [watersHashWord_encode_eq, DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode,
      P.G₀.add_encode, P.G₀.smul_encode, ← hξ, smul_smul, ← add_smul]
  rw [hpk_eq, hsig_eq]
  exact (watersVerify_eq_true_iff P hSym description n (α • g) (β • g) u' us msg
    (encWatersSig ⟨P.G₀.encode d ((α * β + ρ * ξ) • g), P.G₀.encode d (ρ • g)⟩)).mpr
    ⟨hmsg.trans (by simp [us, hlen_αs]), (α * β + ρ * ξ) • g, ρ • g, rfl, α, β, ξ, rfl, rfl,
      hξ.symm, α * β + ρ * ξ, ρ, rfl, rfl, by ring⟩

/-- Algebraic CDH extraction from a verifying Waters forgery when the Waters coefficient
`F(M*) = 0` in `ZMod p` (so `H_W(M*) = J * g`). -/
theorem cdhExtract_of_watersVerify (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (n : ℕ) (α β J : ZMod (P.G₀.order (description n)))
    (u' : P.G₀.Carrier (description n)) (us : List (P.G₀.Carrier (description n)))
    (msg sigWord : List Bool)
    (hHash : watersHashElem P (description n) u' us msg = J • P.G₀.generator (description n))
    (hver : watersVerify P description
      (encWatersPK ⟨n, P.G₀.encode (description n) (α • P.G₀.generator (description n)),
        P.G₀.encode (description n) (β • P.G₀.generator (description n)),
        P.G₀.encode (description n) u', us.map (P.G₀.encode (description n))⟩)
      msg sigWord = true) :
    let d := description n
    let sig := watersSigDecoder.decode sigWord
    ∃ σ₁ σ₂ : P.G₀.Carrier d,
      sig = ⟨P.G₀.encode d σ₁, P.G₀.encode d σ₂⟩ ∧
      σ₁ - J • σ₂ = (α * β) • P.G₀.generator d := by
  have heq := (watersVerify_eq_true_iff P hSym description n _ _ u' us msg sigWord).mp hver
  rcases heq with ⟨-, σ₁, σ₂, rfl, sg₁, sg₂, sg₀, hsg₁, hsg₂, hh, s₁, s₂, hs₁, hs₂, heqn⟩
  refine ⟨σ₁, σ₂, watersSigDecoder.decode_enc _, ?_⟩
  have h1 : sg₁ = α := P.G₀.smul_generator_injective _ hsg₁.symm
  have h2 : sg₂ = β := P.G₀.smul_generator_injective _ hsg₂.symm
  have h0 : sg₀ = J := P.G₀.smul_generator_injective _ (hh.symm.trans hHash)
  rw [hs₁, hs₂, smul_smul, ← sub_smul, heqn, h1, h2, h0, add_sub_cancel_right]

/-! ### Bundled `SignatureScheme` and `WordSignatureScheme` -/

/-- Waters (2005) signature scheme packaged as a uniform `SignatureScheme` on `n`-bit messages
at security parameter `n`. -/
@[expose] noncomputable def watersSignatureScheme (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) : SignatureScheme where
  keyGen := watersKeyGen P description
  sign := watersSign P description
  verify := watersVerify P description
  keyGen_ppt := isPPTOn_watersKeyGen P hDesc
  sign_ppt := isPPTOn_watersSign P hDesc
  verify_polyTime := computableInPolyTime_watersVerify P hDesc
  verify_sign n keys hkeys msg hmsg sig hsig :=
    watersVerify_sign P hSym description n keys hkeys msg hmsg sig hsig

/-- Arbitrary-length `WordSignatureScheme` extension of `watersSignatureScheme` via
`HashAndSign.scheme` and any length-preserving collision-resistant `HashFamily H`. -/
@[expose] noncomputable def watersWordScheme (hSym : P.G₁ = P.G₀.self)
    (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) : WordSignatureScheme :=
  HashAndSign.scheme (watersSignatureScheme P hSym description hDesc) H hH hlen

end SchemeDefs

end Cslib.Crypto.Waters
