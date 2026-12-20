/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LinkableRingSig
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen

/-!
# Native word-level LSAG linkable ring signature scheme

This module defines word-level algorithms and polynomial-time / strict oracle-PPT certificates for
Linkable Spontaneous Anonymous Group (LSAG) ring signatures over a `DecodablePrimeOrderGroupFamily`,
bridging directly to the algebraic cyclic challenge chain and linking predicates in
`Cslib.Crypto.Protocols.LinkableRingSig`.

## Honest modeling and scope

* **Unregistered step toward Liu–Wei–Wong (ACISP 2004, tracked in `#5293`, `#640`):** Modeled after
  the Liu–Wei–Wong LSAG construction over prime-order cyclic groups; the paper's BibTeX entry is not
  registered in `references.bib`, and this module makes no bibliographic completeness claim.
* **Honest-ring / fixed-tag-base model (`#5293`, `#640`):** Following
  `Cslib.Crypto.Protocols.LinkableRingSig`, the linkability tag base `h` is sampled once per setup
  (`lsagTagBaseGen`) and shared across signatures rather than hashed per ring as `H₂(ring)`.
* **Canonical group and scalar checking:** `lsagVerifyWord` validates canonical group elements
  (`DecodablePrimeOrderGroupFamily.isElem`) on `h`, `sig.keyImage`, and every ring member, exact
  `m`-bit challenge length on `sig.c0`, and canonical reduced scalar encodings on `sig.resp`.
* **Shared word random oracle:** Queries on channel `true` hash framed `WordLSAGHashQuery` tuples
  via the shared word random oracle; security reductions live in
  `CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability` and
  `CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity`.

## Main definitions

* `Cslib.Crypto.WordLSAGSig`, `WordLSAGHashQuery`, `WordLSAGSignReq`, `WordLSAGForge`,
  `WordLSAGLinkOut`, `WordLSAGPublicInput`: word-level LSAG structures with `enc_structure`
  encodings and total `Decoder`s.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagTagBaseGen`, `lsagKeysGen`, `lsagKeyImage`,
  `lsagLinkWord`, `lsagStepCommitWord`, `lsagHashPointWord`, `lsagSignWord`, `lsagVerifyWord`:
  native LSAG algorithms and predicates.

## Main results

* `isPPTOn_lsagTagBaseGen`, `isPPTOn_lsagKeysGen`, `computableInPolyTime_lsagKeyImage`,
  `computableInPolyTime_lsagLinkWord`, `computableInPolyTime_lsagIsScalarWord`,
  `computableInPolyTime_lsagStepCommitWord`, `computableInPolyTime_lsagHashPointWord`,
  `computableInPolyTime_lsagVerifyFormat`, `isOraclePPTOn_lsagVerifyWord`,
  `computableInPolyTime_lsagSignPrecheck`, `isOraclePPTOn_lsagSignWord`: strict PPT and
  polynomial-time complexity certificates for all native LSAG operations.
* `runWith_lsagVerifyWord_det`, `lsagVerifyWord_lsagSignWord_det`, `lsagLinkWord_lsagSignWord_iff`:
  algebraic bridges to `Cslib.Crypto.Protocols.LinkableRingSig`, deterministic verification
  completeness, and key-image linkability iff same signing key.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.LinkableRingSig Fin.NatCast
open scoped ENNReal NNReal

/-! ### Word structures, encodings, and decoders -/

/-- A word-level LSAG signature: encoded key image `I`, initial challenge word `c₀`, and list of
binary scalar responses `s₀, …, s_{n-1}`. -/
@[ext]
structure WordLSAGSig where
  /-- Encoded key image `I = sk • h`. -/
  keyImage : List Bool
  /-- Initial challenge word `c₀` entering ring position `0`. -/
  c0 : List Bool
  /-- Per-member scalar response words. -/
  resp : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGSig`. -/
enc_structure encWordLSAGSig : WordLSAGSig where
  keyImage : encBits, c0 : encBits, resp : (encList encBits)

/-- Total decoder for `WordLSAGSig`. -/
private def decoderWordLSAGSig : Decoder encWordLSAGSig :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.list Decoder.bits))).map
    (fun (k, c0, r) => ⟨k, c0, r⟩)
    (fun s => (s.keyImage, s.c0, s.resp))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => (encWordLSAGSig_apply _).symm)

/-- Framed input tuple `(ring, I, msg, lhs, rhs)` queried to the random oracle during LSAG
signing and verification. -/
@[ext]
structure WordLSAGHashQuery where
  /-- Encoded public-key ring. -/
  ring : List (List Bool)
  /-- Encoded key image `I`. -/
  keyImage : List Bool
  /-- Message bit word. -/
  msg : List Bool
  /-- Left commitment `s • g + c • pk`. -/
  lhs : List Bool
  /-- Right commitment `s • h + c • I`. -/
  rhs : List Bool
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGHashQuery`. -/
enc_structure encWordLSAGHashQuery : WordLSAGHashQuery where
  ring : (encList encBits), keyImage : encBits, msg : encBits, lhs : encBits, rhs : encBits

/-- A signing oracle request `(ring, msg, signerIdx)` submitted on channel `false`. -/
@[ext]
structure WordLSAGSignReq where
  /-- Encoded public-key ring. -/
  ring : List (List Bool)
  /-- Message bit word to sign. -/
  msg : List Bool
  /-- Index inside `ring` of the honest challenge key to sign with. -/
  signerIdx : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGSignReq`. -/
enc_structure encWordLSAGSignReq : WordLSAGSignReq where
  ring : (encList encBits), msg : encBits, signerIdx : encUnary

/-- Total decoder for `WordLSAGSignReq`. -/
@[expose] def decoderWordLSAGSignReq : Decoder encWordLSAGSignReq :=
  ((Decoder.list Decoder.bits).pair (Decoder.bits.pair Decoder.unary)).map
    (fun (r, m, idx) => ⟨r, m, idx⟩)
    (fun q => (q.ring, q.msg, q.signerIdx))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => (encWordLSAGSignReq_apply _).symm)

/-- Output `(ring, msg, sig)` of an LSAG EUF-CMA adversary. -/
@[ext]
structure WordLSAGForge where
  /-- Encoded public-key ring of the forged signature. -/
  ring : List (List Bool)
  /-- Forged message bit word. -/
  msg : List Bool
  /-- Candidate LSAG signature. -/
  sig : WordLSAGSig
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForge`. -/
enc_structure encWordLSAGForge : WordLSAGForge where
  ring : (encList encBits), msg : encBits, sig : encWordLSAGSig

/-- Total decoder for `WordLSAGForge`. -/
def decoderWordLSAGForge : Decoder encWordLSAGForge :=
  ((Decoder.list Decoder.bits).pair (Decoder.bits.pair decoderWordLSAGSig)).map
    (fun (r, m, s) => ⟨r, m, s⟩)
    (fun f => (f.ring, f.msg, f.sig))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => (encWordLSAGForge_apply _).symm)

/-- Output `(corruptKeys, sigs)` of an LSAG linkability adversary, providing adversarial `(pk, sk)`
witnesses and a list of valid pairwise unlinked signatures. -/
@[ext]
structure WordLSAGLinkOut where
  /-- Corrupted key pairs `(pk, sk)` generated or known by the adversary. -/
  corruptKeys : List (List Bool × List Bool)
  /-- Forged / collected signatures `(ring, msg, sig)` claimed to exceed the corruption budget. -/
  sigs : List WordLSAGForge
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGLinkOut`. -/
enc_structure encWordLSAGLinkOut : WordLSAGLinkOut where
  corruptKeys : (encList (encProd encBits encBits)), sigs : (encList encWordLSAGForge)

/-- Total decoder for `WordLSAGLinkOut`. -/
def decoderWordLSAGLinkOut : Decoder encWordLSAGLinkOut :=
  ((Decoder.list (Decoder.bits.pair Decoder.bits)).pair (Decoder.list decoderWordLSAGForge)).map
    (fun (c, s) => ⟨c, s⟩)
    (fun o => (o.corruptKeys, o.sigs))
    (fun ⟨_, _⟩ => rfl)
    (fun ⟨_, _⟩ => (encWordLSAGLinkOut_apply _).symm)

/-- Public parameters `(d, h, ringKeys)` handed to LSAG adversaries. -/
@[ext]
structure WordLSAGPublicInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group family parameter description. -/
  desc : F.Desc
  /-- Encoded linkability tag base `h`. -/
  tagBase : List Bool
  /-- List of honest challenge public keys `pk₀, …, pk_{L-1}`. -/
  ringKeys : List (List Bool)

/-- Framed word encoding of `WordLSAGPublicInput F`. -/
enc_structure encWordLSAGPublicInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGPublicInput F where
  desc : F.encDesc, tagBase : encBits, ringKeys : (encList encBits)

/-- Input tuple for deterministic challenge-step group commitment evaluation. -/
@[ext]
structure WordLSAGStepInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded tag base `h`. -/
  tagBase : List Bool
  /-- Encoded key image `I`. -/
  keyImage : List Bool
  /-- Encoded public key at the current ring position. -/
  pk : List Bool
  /-- Response scalar word at the current ring position. -/
  respWord : List Bool
  /-- Challenge scalar word entering the current ring position. -/
  chalWord : List Bool

/-- Framed word encoding of `WordLSAGStepInput F`. -/
enc_structure encWordLSAGStepInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGStepInput F where
  desc : F.encDesc, tagBase : encBits, keyImage : encBits,
  pk : encBits, respWord : encBits, chalWord : encBits

/-- Input tuple for `lsagVerifyWord`. -/
@[ext]
structure WordLSAGVerifyInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-width `m`. -/
  chalBits : ℕ
  /-- Encoded tag base `h`. -/
  tagBase : List Bool
  /-- Encoded public-key ring. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool
  /-- Candidate signature. -/
  sig : WordLSAGSig

/-- Framed word encoding of `WordLSAGVerifyInput F`. -/
enc_structure encWordLSAGVerifyInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGVerifyInput F where
  desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  ring : (encList encBits), msg : encBits, sig : encWordLSAGSig

/-- Input tuple for `lsagSignWord`. -/
@[ext]
structure WordLSAGSignInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-width `m`. -/
  chalBits : ℕ
  /-- Encoded tag base `h`. -/
  tagBase : List Bool
  /-- Encoded public-key ring. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool
  /-- Signer index inside `ring`. -/
  signerIdx : ℕ
  /-- Signer secret-key scalar word. -/
  skWord : List Bool

/-- Framed word encoding of `WordLSAGSignInput F`. -/
enc_structure encWordLSAGSignInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGSignInput F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  ring : (encList encBits), msg : encBits, signerIdx : encUnary, skWord : encBits

/-- Canonical parameter triple `(numKeys, secParam, desc)` encoding for `lsagKeysGen`. -/
abbrev encLSAGKeysGenInput (F : DecodablePrimeOrderGroupFamily) :
    ℕ × ℕ × F.Desc ↪ List Bool :=
  encProd encUnary (encProd encUnary F.encDesc)

/-- Canonical encoded `(pk, sk)` pair list encoding for `lsagKeysGen`. -/
abbrev encLSAGKeysGenOutput : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Native algorithms and deterministic helpers -/

/-- Sample the public linkability tag base `h = β • g` from `sampleExp n d`. -/
@[expose] noncomputable def lsagTagBaseGen (n : ℕ) (d : F.Desc) : ProbComp (List Bool) := do
  let β ← F.sampleExp n d
  return F.smul (d, β, F.encode d (F.generator d))

/-- Sample `numKeys` independent `(pk, sk)` pairs via `F.schnorrSigKeyGen`. -/
@[expose] noncomputable def lsagKeysGen (numKeys n : ℕ) (d : F.Desc) :
    ProbComp (List (List Bool × List Bool)) :=
  OracleComp.replicate numKeys (F.schnorrSigKeyGen n d)

/-- Deterministic key-image evaluation `sk • h`. -/
@[expose] def lsagKeyImage (d : F.Desc) (hWord skWord : List Bool) : List Bool :=
  F.smul (d, ofBits skWord, hWord)

/-- Deterministic linkability check between two word LSAG signatures. -/
@[expose] def lsagLinkWord (σ₁ σ₂ : WordLSAGSig) : Bool :=
  σ₁.keyImage == σ₂.keyImage

/-- Canonical reduced scalar word check: `w` equals the canonical binary encoding of
`ofBits w % F.order d`. -/
@[expose] def lsagIsScalarWord (d : F.Desc) (w : List Bool) : Bool :=
  (ofBits w % F.order d).bits == w

/-- Deterministic challenge-step group commitments `(s • g + c • pk, s • h + c • I)`. -/
@[expose] def lsagStepCommitWord (d : F.Desc) (hWord keyImage pkWord sWord cWord : List Bool) :
    List Bool × List Bool :=
  let s := ofBits sWord
  let c := ofBits cWord
  (F.add (d, F.smul (d, s, F.encode d (F.generator d)), F.smul (d, c, pkWord)),
    F.add (d, F.smul (d, s, hWord), F.smul (d, c, keyImage)))

/-- Canonical word encoding of an LSAG random-oracle query point. -/
@[expose] def lsagHashPointWord (ring : List (List Bool))
    (keyImage msg lhs rhs : List Bool) : List Bool :=
  encWordLSAGHashQuery ⟨ring, keyImage, msg, lhs, rhs⟩

/-- Structural and canonical-element validity precheck for `lsagVerifyWord`. -/
@[expose] def lsagVerifyFormat (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (ring : List (List Bool)) (sig : WordLSAGSig) : Bool :=
  F.isElem (d, hWord) &&
    !ring.isEmpty &&
    (ring.length == sig.resp.length) &&
    F.isElem (d, sig.keyImage) &&
    (sig.c0.length == m) &&
    ring.all (fun pk => F.isElem (d, pk)) &&
    sig.resp.all (fun s => F.lsagIsScalarWord d s)

/-- Single step of the cyclic verification loop. -/
@[expose] noncomputable def lsagVerifyStep (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sig : WordLSAGSig) (state : ℕ × List Bool) :
    FunctionOracleComp Bool (ℕ × List Bool) := do
  let commit := F.lsagStepCommitWord d hWord sig.keyImage
    (ring.getD state.1 []) (sig.resp.getD state.1 []) state.2
  let digest ← List.take m <$>
    ProbOracleComp.query (true, lsagHashPointWord ring sig.keyImage msg commit.1 commit.2)
  return (state.1 + 1, digest)

/-- Verify a word LSAG signature against `(d, m, hWord, ring, msg)` using random-oracle queries
on channel `true`. Invalid encodings are rejected immediately with zero oracle queries. -/
@[expose] noncomputable def lsagVerifyWord (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sig : WordLSAGSig) :
    FunctionOracleComp Bool Bool :=
  if F.lsagVerifyFormat d m hWord ring sig then
    (fun final => final.2 == sig.c0) <$>
      OracleComp.iterate ring.length
        (F.lsagVerifyStep d m hWord ring msg sig) (0, sig.c0)
  else
    return false

/-- Precheck for `lsagSignWord`: canonical `h`, nonempty canonical `ring`, and `signerIdx < L`. -/
@[expose] def lsagSignPrecheck (d : F.Desc) (hWord : List Bool)
    (ring : List (List Bool)) (signerIdx : ℕ) : Bool :=
  F.isElem (d, hWord) && !ring.isEmpty && decide (signerIdx < ring.length) &&
    ring.all (fun pk => F.isElem (d, pk))

/-- Sample the signing nonce `u < q` and `k` response scalars modulo `q` as canonical words. -/
@[expose] noncomputable def lsagSignSampleCoins (n : ℕ) (d : F.Desc) (k : ℕ) :
    ProbComp (ℕ × List (List Bool)) := do
  let u ← F.sampleExp n d
  (fun sWords => (u % F.order d, sWords)) <$>
    OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)

/-- Single step of the cyclic signing loop. -/
@[expose] noncomputable def lsagSignStep (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    (state : ℕ × List Bool × List Bool) : FunctionOracleComp Bool (ℕ × List Bool × List Bool) := do
  let (t, c, c0) := state
  let pos := (signerIdx + 1 + t) % ring.length
  let c0Next := if pos == 0 then c else c0
  let commit := F.lsagStepCommitWord d hWord keyImage
    (ring.getD pos []) (sWords.getD pos []) c
  let digest ← List.take m <$>
    ProbOracleComp.query (true, lsagHashPointWord ring keyImage msg commit.1 commit.2)
  return (t + 1, digest, c0Next)

/-- Cyclic signing loop over `ring.length - 1` steps starting at `(signerIdx + 1) % L`. -/
@[expose] noncomputable def lsagSignLoop (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ)
    (sWords : List (List Bool)) (cStart : List Bool) :
    FunctionOracleComp Bool (ℕ × List Bool × List Bool) :=
  let c0Init := if signerIdx + 1 == ring.length then cStart else []
  OracleComp.iterate (ring.length - 1)
    (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords)
    (0, cStart, c0Init)

/-- Word-level LSAG signing algorithm using `sampleExp` randomness and shared-ROM channel `true`
queries. Assumes `signerIdx < ring.length`; returns the empty fallback signature on invalid inputs.
-/
@[expose] noncomputable def lsagSignWord (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ) (skWord : List Bool) :
    FunctionOracleComp Bool WordLSAGSig :=
  if F.lsagSignPrecheck d hWord ring signerIdx then do
    let keyImage := F.lsagKeyImage d hWord skWord
    let coins ← ProbOracleComp.sample (F.lsagSignSampleCoins n d ring.length)
    let u := coins.1
    let sWords := coins.2
    let lhs0 := F.smul (d, u, F.encode d (F.generator d))
    let rhs0 := F.smul (d, u, hWord)
    let cStart ← List.take m <$>
      ProbOracleComp.query (true, lsagHashPointWord ring keyImage msg lhs0 rhs0)
    (fun final =>
      let (_, cPi, c0Rest) := final
      let c0 := if signerIdx == 0 then cPi else c0Rest
      let sPi := ((u + F.order d - (ofBits cPi * ofBits skWord) % F.order d) % F.order d).bits
      ⟨keyImage, c0, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩) <$>
      F.lsagSignLoop d m hWord keyImage ring msg signerIdx sWords cStart
  else
    return ⟨[], [], []⟩

/-! ### Efficiency certificates -/

/-- `lsagTagBaseGen` is uniform strict PPT. -/
theorem isPPTOn_lsagTagBaseGen :
    IsPPTOn (encProd encUnary F.encDesc) encBits (fun x => F.lsagTagBaseGen x.1 x.2) := by
  unfold lsagTagBaseGen
  exact (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with
    (ComputableInPolyTime.isPPTOn (by fun_prop))

/-- `lsagKeysGen` is uniform strict PPT in `(numKeys, n, d)`. -/
theorem isPPTOn_lsagKeysGen :
    IsPPTOn (encLSAGKeysGenInput F) encLSAGKeysGenOutput
      (fun x => F.lsagKeysGen x.1 x.2.1 x.2.2) := by
  unfold lsagKeysGen
  exact IsPPTOn.replicate
    (F.isPPTOn_schnorrSigKeyGen.preprocess (by fun_prop)) (by fun_prop)

/-- `lsagKeyImage` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagKeyImage :
    ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool => F.lsagKeyImage x.1 x.2.1 x.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
  unfold lsagKeyImage
  fun_prop

/-- `lsagLinkWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagLinkWord :
    ComputableInPolyTime (fun x : WordLSAGSig × WordLSAGSig => lsagLinkWord x.1 x.2)
      (encProd encWordLSAGSig encWordLSAGSig) encBool := by
  unfold lsagLinkWord
  fun_prop

/-- `lsagIsScalarWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagIsScalarWord :
    ComputableInPolyTime (fun x : F.Desc × List Bool => F.lsagIsScalarWord x.1 x.2)
      (encProd F.encDesc encBits) encBool := by
  unfold lsagIsScalarWord
  have hmod : ComputableInPolyTime (fun x : F.Desc × List Bool => ofBits x.2 % F.order x.1)
      (encProd F.encDesc encBits) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop)
      (F.computableInPolyTime_order.comp (by fun_prop))
  fun_prop

/-- `lsagStepCommitWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagStepCommitWord :
    ComputableInPolyTime
      (fun x : WordLSAGStepInput F =>
        F.lsagStepCommitWord x.desc x.tagBase x.keyImage x.pk x.respWord x.chalWord)
      (encWordLSAGStepInput F) (encProd encBits encBits) := by
  unfold lsagStepCommitWord
  fun_prop

/-- `lsagHashPointWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagHashPointWord :
    ComputableInPolyTime
      (fun x : WordLSAGHashQuery =>
        lsagHashPointWord x.ring x.keyImage x.msg x.lhs x.rhs)
      encWordLSAGHashQuery encBits := by
  unfold lsagHashPointWord
  fun_prop

/-- `lsagVerifyFormat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagVerifyFormat :
    ComputableInPolyTime
      (fun x : WordLSAGVerifyInput F =>
        F.lsagVerifyFormat x.desc x.chalBits x.tagBase x.ring x.sig)
      (encWordLSAGVerifyInput F) encBool := by
  unfold lsagVerifyFormat
  have h1 : ComputableInPolyTime
      (fun x : WordLSAGVerifyInput F => x.ring.all (fun pk => F.isElem (x.desc, pk)))
      (encWordLSAGVerifyInput F) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun x : WordLSAGVerifyInput F => x.sig.resp.all (fun s => F.lsagIsScalarWord x.desc s))
      (encWordLSAGVerifyInput F) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  fun_prop

private theorem isOraclePPTOn_lsagVerifyStep :
    IsOraclePPTOn (encProd (encWordLSAGVerifyInput F) (encProd encUnary encBits))
      (encProd encUnary encBits)
      (fun p : WordLSAGVerifyInput F × ℕ × List Bool =>
        F.lsagVerifyStep p.1.desc p.1.chalBits p.1.tagBase p.1.ring p.1.msg p.1.sig p.2) := by
  have hmkStep : ComputableInPolyTime
      (fun p : WordLSAGVerifyInput F × ℕ × List Bool =>
        (⟨p.1.desc, p.1.tagBase, p.1.sig.keyImage,
          p.1.ring.getD p.2.1 [], p.1.sig.resp.getD p.2.1 [], p.2.2⟩ : WordLSAGStepInput F))
      (encProd (encWordLSAGVerifyInput F) (encProd encUnary encBits))
      (encWordLSAGStepInput F) := by fun_prop
  have hstepCommit := F.computableInPolyTime_lsagStepCommitWord.comp hmkStep
  have hmkHash : ComputableInPolyTime
      (fun p : WordLSAGVerifyInput F × ℕ × List Bool =>
        let commit := F.lsagStepCommitWord p.1.desc p.1.tagBase p.1.sig.keyImage
          (p.1.ring.getD p.2.1 []) (p.1.sig.resp.getD p.2.1 []) p.2.2
        (⟨p.1.ring, p.1.sig.keyImage, p.1.msg, commit.1, commit.2⟩ : WordLSAGHashQuery))
      (encProd (encWordLSAGVerifyInput F) (encProd encUnary encBits))
      encWordLSAGHashQuery := by fun_prop
  have hpt := computableInPolyTime_lsagHashPointWord.comp hmkHash
  exact (IsOraclePPTOn.query_take true hpt (by fun_prop)).map_with (by fun_prop)

/-- `lsagVerifyWord` is uniform strict oracle PPT in its full inputs. -/
theorem isOraclePPTOn_lsagVerifyWord :
    IsOraclePPTOn (encWordLSAGVerifyInput F) encBool
      (fun x : WordLSAGVerifyInput F =>
        F.lsagVerifyWord x.desc x.chalBits x.tagBase x.ring x.msg x.sig) := by
  unfold lsagVerifyWord
  refine IsOraclePPTOn.cond F.computableInPolyTime_lsagVerifyFormat ?_ (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_spec
    (count := fun x : WordLSAGVerifyInput F => x.ring.length)
    (initial := fun x : WordLSAGVerifyInput F => (0, x.sig.c0))
    (step := fun x state =>
      F.lsagVerifyStep x.desc x.chalBits x.tagBase x.ring x.msg x.sig state)
    (by fun_prop) (by fun_prop) F.isOraclePPTOn_lsagVerifyStep
    (fun x i state => state.1 = i ∧ state.2.length ≤ x.chalBits + x.sig.c0.length)
    (fun _ => ⟨rfl, Nat.le_add_left _ _⟩)
    (fun x i state _ ⟨hi, _⟩ next hnext => by
      simp only [lsagVerifyStep, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff] at hnext
      rcases hnext with ⟨_, ⟨_, _, rfl⟩, hnext⟩
      cases OracleComp.eq_of_mem_supportWith_pure hnext
      exact ⟨by simp [hi], Nat.le_trans (List.length_take_le _ _) (Nat.le_add_right _ _)⟩)
    (size := fun x => 2 * (x.ring.length + 1) + 2 + (x.chalBits + x.sig.c0.length))
    (PolyBounded.of_forall_le 6 1 fun x => by
      have := length_le_length_encList encBits x.ring
      enc_len [pow_one, encWordLSAGVerifyInput_apply, encWordLSAGSig_apply])
    (fun x i state hle ⟨hi, hcl⟩ => by enc_len)
  exact hloop.1.map_with (by fun_prop)

/-- `lsagSignPrecheck` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lsagSignPrecheck :
    ComputableInPolyTime
      (fun x : F.Desc × List Bool × List (List Bool) × ℕ =>
        F.lsagSignPrecheck x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd F.encDesc (encProd encBits (encProd (encList encBits) encUnary))) encBool := by
  unfold lsagSignPrecheck
  have h1 : ComputableInPolyTime
      (fun x : F.Desc × List Bool × List (List Bool) × ℕ =>
        x.2.2.1.all (fun pk => F.isElem (x.1, pk)))
      (encProd F.encDesc (encProd encBits (encProd (encList encBits) encUnary))) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  fun_prop

/-- `lsagSignSampleCoins` is uniform strict PPT. -/
private theorem isPPTOn_lsagSignSampleCoins :
    IsPPTOn (encLSAGKeysGenInput F) (encProd encNat (encList encBits))
      (fun x => F.lsagSignSampleCoins x.2.1 x.2.2 x.1) := by
  unfold lsagSignSampleCoins
  refine (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  refine IsPPTOn.map_with (f := fun (p : (ℕ × ℕ × F.Desc) × ℕ) (sWords : List (List Bool)) =>
      (p.2 % F.order p.1.2.2, sWords)) ?_
    ((ComputableInPolyTime.binary_mod' (by fun_prop)
      (F.computableInPolyTime_order.comp (by fun_prop))).prod (ComputableInPolyTime.snd _ _))
  exact IsPPTOn.replicate
    ((F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).map_with
      (F.computableInPolyTime_mod_order_bits (by fun_prop) (by fun_prop)))
    (by fun_prop)

private structure SignLoopCtx (F : DecodablePrimeOrderGroupFamily) where
  input : WordLSAGSignInput F
  u : ℕ
  sWords : List (List Bool)
  cStart : List Bool

private enc_structure encSignLoopCtx (F : DecodablePrimeOrderGroupFamily) :
    SignLoopCtx F where
  input : (encWordLSAGSignInput F), u : encNat, sWords : (encList encBits), cStart : encBits

private theorem computableInPolyTime_lsagSignStepHashQuery :
    ComputableInPolyTime
      (fun p : SignLoopCtx F × ℕ × List Bool × List Bool =>
        (⟨p.1.input.ring,
          F.lsagKeyImage p.1.input.desc p.1.input.tagBase p.1.input.skWord,
          p.1.input.msg,
          (F.lsagStepCommitWord p.1.input.desc p.1.input.tagBase
            (F.lsagKeyImage p.1.input.desc p.1.input.tagBase p.1.input.skWord)
            (p.1.input.ring.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [])
            (p.1.sWords.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [])
            p.2.2.1).1,
          (F.lsagStepCommitWord p.1.input.desc p.1.input.tagBase
            (F.lsagKeyImage p.1.input.desc p.1.input.tagBase p.1.input.skWord)
            (p.1.input.ring.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [])
            (p.1.sWords.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [])
            p.2.2.1).2⟩ : WordLSAGHashQuery))
      (encProd (encSignLoopCtx F) (encProd encUnary (encProd encBits encBits)))
      encWordLSAGHashQuery := by
  have hmkStep : ComputableInPolyTime
      (fun p : SignLoopCtx F × ℕ × List Bool × List Bool =>
        (⟨p.1.input.desc, p.1.input.tagBase,
          F.lsagKeyImage p.1.input.desc p.1.input.tagBase p.1.input.skWord,
          p.1.input.ring.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [],
          p.1.sWords.getD ((p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length) [],
          p.2.2.1⟩ : WordLSAGStepInput F))
      (encProd (encSignLoopCtx F) (encProd encUnary (encProd encBits encBits)))
      (encWordLSAGStepInput F) := by fun_prop
  have hcommit := F.computableInPolyTime_lsagStepCommitWord.comp hmkStep
  have _ := hcommit.fst'
  have _ := hcommit.snd'
  fun_prop

private theorem isOraclePPTOn_lsagSignStep :
    IsOraclePPTOn (encProd (encSignLoopCtx F) (encProd encUnary (encProd encBits encBits)))
      (encProd encUnary (encProd encBits encBits))
      (fun p : SignLoopCtx F × ℕ × List Bool × List Bool =>
        F.lsagSignStep p.1.input.desc p.1.input.chalBits p.1.input.tagBase
          (F.lsagKeyImage p.1.input.desc p.1.input.tagBase p.1.input.skWord)
          p.1.input.ring p.1.input.msg p.1.input.signerIdx p.1.sWords p.2) := by
  unfold lsagSignStep
  dsimp only
  have hpt :=
    computableInPolyTime_lsagHashPointWord.comp F.computableInPolyTime_lsagSignStepHashQuery
  exact (IsOraclePPTOn.query_take true hpt
    (by fun_prop : ComputableInPolyTime (fun p : SignLoopCtx F × ℕ × List Bool × List Bool =>
      p.1.input.chalBits) _ encUnary)).map_with
    (f := fun p digest => (p.2.1 + 1, digest,
      if (p.1.input.signerIdx + 1 + p.2.1) % p.1.input.ring.length == 0
      then p.2.2.1 else p.2.2.2)) (by fun_prop)

private theorem isOraclePPTOn_lsagSignLoop (F : DecodablePrimeOrderGroupFamily) :
    IsOraclePPTOn (encSignLoopCtx F) (encProd encUnary (encProd encBits encBits))
      (fun ctx : SignLoopCtx F =>
        F.lsagSignLoop ctx.input.desc ctx.input.chalBits ctx.input.tagBase
          (F.lsagKeyImage ctx.input.desc ctx.input.tagBase ctx.input.skWord)
          ctx.input.ring ctx.input.msg ctx.input.signerIdx ctx.sWords ctx.cStart) := by
  unfold lsagSignLoop
  have hloop := IsOraclePPTOn.iterateWith_spec
    (count := fun ctx : SignLoopCtx F => ctx.input.ring.length - 1)
    (initial := fun ctx : SignLoopCtx F =>
      (0, ctx.cStart,
        if ctx.input.signerIdx + 1 == ctx.input.ring.length then ctx.cStart else []))
    (step := fun ctx state =>
      F.lsagSignStep ctx.input.desc ctx.input.chalBits ctx.input.tagBase
        (F.lsagKeyImage ctx.input.desc ctx.input.tagBase ctx.input.skWord)
        ctx.input.ring ctx.input.msg ctx.input.signerIdx ctx.sWords state)
    (by fun_prop) (by fun_prop) F.isOraclePPTOn_lsagSignStep
    (fun ctx i state =>
      state.1 = i ∧ state.2.1.length ≤ ctx.input.chalBits + ctx.cStart.length ∧
        state.2.2.length ≤ ctx.input.chalBits + ctx.cStart.length)
    (fun ctx => ⟨rfl, Nat.le_add_left _ _, by split_ifs <;> simp⟩)
    (fun ctx i state _ ⟨hi, hc, hc0⟩ next hnext => by
      simp only [lsagSignStep, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff] at hnext
      rcases hnext with ⟨_, ⟨_, _, rfl⟩, hnext⟩
      cases OracleComp.eq_of_mem_supportWith_pure hnext
      refine ⟨by simp [hi], Nat.le_trans (List.length_take_le _ _) (Nat.le_add_right _ _), ?_⟩
      split_ifs <;> assumption)
    (size := fun ctx => 2 * ctx.input.ring.length + 6 +
      3 * (ctx.input.chalBits + ctx.cStart.length))
    (PolyBounded.of_forall_le 8 1 fun ctx => by
      have := length_le_length_encList encBits ctx.input.ring
      enc_len [pow_one, encSignLoopCtx_apply, encWordLSAGSignInput_apply])
    (fun ctx i state hle ⟨hi, hc, hc0⟩ => by enc_len)
  exact hloop.1

private theorem computableInPolyTime_lsagSignWordClose :
    ComputableInPolyTime
      (fun p : ((WordLSAGSignInput F × ℕ × List (List Bool)) × List Bool) ×
          (ℕ × List Bool × List Bool) =>
        ((p.1.1.2.1 + F.order p.1.1.1.desc -
          (ofBits p.2.2.1 * ofBits p.1.1.1.skWord) % F.order p.1.1.1.desc) %
          F.order p.1.1.1.desc).bits)
      (encProd (encProd (encProd (encWordLSAGSignInput F) (encProd encNat (encList encBits)))
        encBits) (encProd encUnary (encProd encBits encBits)))
      encBits := by
  exact F.computableInPolyTime_mod_order_bits (by fun_prop)
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (by fun_prop)
        (F.computableInPolyTime_order.comp (by fun_prop)))
      (ComputableInPolyTime.binary_mod' (by fun_prop)
        (F.computableInPolyTime_order.comp (by fun_prop))))

private theorem computableInPolyTime_lsagSignWordPost :
    ComputableInPolyTime
      (fun p : ((WordLSAGSignInput F × ℕ × List (List Bool)) × List Bool) ×
          (ℕ × List Bool × List Bool) =>
        ({ keyImage := F.lsagKeyImage p.1.1.1.desc p.1.1.1.tagBase p.1.1.1.skWord
           c0 := if p.1.1.1.signerIdx == 0 then p.2.2.1 else p.2.2.2
           resp := p.1.1.2.2.take p.1.1.1.signerIdx ++
             ((p.1.1.2.1 + F.order p.1.1.1.desc -
               (ofBits p.2.2.1 * ofBits p.1.1.1.skWord) % F.order p.1.1.1.desc) %
               F.order p.1.1.1.desc).bits ::
             p.1.1.2.2.drop (p.1.1.1.signerIdx + 1) } : WordLSAGSig))
      (encProd (encProd (encProd (encWordLSAGSignInput F) (encProd encNat (encList encBits)))
        encBits) (encProd encUnary (encProd encBits encBits)))
      encWordLSAGSig := by
  exact (by fun_prop : ComputableInPolyTime
    (fun x : List Bool × List Bool × List (List Bool) => (⟨x.1, x.2.1, x.2.2⟩ : WordLSAGSig))
    (encProd encBits (encProd encBits (encList encBits))) encWordLSAGSig).comp
    (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
        ((ComputableInPolyTime.listAppend encBits).comp
          ((ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)).prod
            ((ComputableInPolyTime.cons encBits).comp
              (F.computableInPolyTime_lsagSignWordClose.prod
                (ComputableInPolyTime.listDropWithInput (by fun_prop) (by fun_prop))))))))

/-- `lsagSignWord` is uniform strict oracle PPT in its full inputs. -/
theorem isOraclePPTOn_lsagSignWord :
    IsOraclePPTOn (encWordLSAGSignInput F) encWordLSAGSig
      (fun x : WordLSAGSignInput F =>
        F.lsagSignWord x.secParam x.desc x.chalBits x.tagBase x.ring x.msg
          x.signerIdx x.skWord) := by
  unfold lsagSignWord
  have hmkPre : ComputableInPolyTime
      (fun x : WordLSAGSignInput F => (x.desc, x.tagBase, x.ring, x.signerIdx))
      (encWordLSAGSignInput F)
      (encProd F.encDesc (encProd encBits (encProd (encList encBits) encUnary))) := by fun_prop
  have hpre := F.computableInPolyTime_lsagSignPrecheck.comp hmkPre
  refine IsOraclePPTOn.cond hpre ?_ (by fun_prop)
  refine IsOraclePPTOn.bind_with
    ((F.isPPTOn_lsagSignSampleCoins.preprocess
      (prepare := fun x : WordLSAGSignInput F => (x.ring.length, x.secParam, x.desc))
      (by fun_prop)).isOraclePPTOn) ?_
  have hmkQ : ComputableInPolyTime
      (fun p : WordLSAGSignInput F × ℕ × List (List Bool) =>
        (⟨p.1.ring, F.lsagKeyImage p.1.desc p.1.tagBase p.1.skWord, p.1.msg,
          F.smul (p.1.desc, p.2.1, F.encode p.1.desc (F.generator p.1.desc)),
          F.smul (p.1.desc, p.2.1, p.1.tagBase)⟩ : WordLSAGHashQuery))
      (encProd (encWordLSAGSignInput F) (encProd encNat (encList encBits)))
      encWordLSAGHashQuery := by fun_prop
  have hqpt := computableInPolyTime_lsagHashPointWord.comp hmkQ
  refine IsOraclePPTOn.bind_with (IsOraclePPTOn.query_take true hqpt (by fun_prop)) ?_
  have hprep : ComputableInPolyTime
      (fun p : (WordLSAGSignInput F × ℕ × List (List Bool)) × List Bool =>
        (⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩ : SignLoopCtx F))
      (encProd (encProd (encWordLSAGSignInput F) (encProd encNat (encList encBits))) encBits)
      (encSignLoopCtx F) := by fun_prop
  exact (F.isOraclePPTOn_lsagSignLoop.preprocess hprep).map_with
    F.computableInPolyTime_lsagSignWordPost

/-! ### Statistical closeness and bridges to `Cslib.Crypto.Protocols.LinkableRingSig` -/

/-- `lsagTagBaseGen n d` is within `1 / 2 ^ n` of `β • g` for uniform `β : ZMod (F.order d)`. -/
theorem closeTo_lsagTagBaseGen (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun β => F.encode d (β • F.generator d))
      (ProbComp.eval (F.lsagTagBaseGen n d)) (1 / 2 ^ n : ℝ≥0) := by
  have h := (F.closeTo_uniform_sampleExp n d).map fun β : ZMod (F.order d) =>
    F.encode d (β • F.generator d)
  rw [lsagTagBaseGen, ProbComp.eval_bind]
  have hrhs : ((ProbComp.eval (F.sampleExp n d)).bind fun β =>
      ProbComp.eval (pure (F.smul (d, β, F.encode d (F.generator d))))) =
      ((Nat.cast : ℕ → ZMod (F.order d)) <$> ProbComp.eval (F.sampleExp n d)).map
        fun β : ZMod (F.order d) => F.encode d (β • F.generator d) := by
    change _ = PMF.map (fun β : ZMod (F.order d) => F.encode d (β • F.generator d))
      (PMF.map (Nat.cast : ℕ → ZMod (F.order d)) (ProbComp.eval (F.sampleExp n d)))
    rw [PMF.map_comp]
    simp only [ProbComp.eval_pure, Function.comp_def, F.smul_encode]
    rfl
  rwa [hrhs]

/-- `lsagKeyImage` computes `sk • h` on canonical encodings. -/
@[simp]
theorem lsagKeyImage_encode (d : F.Desc) (h : F.Carrier d) (sk : ZMod (F.order d)) :
    F.lsagKeyImage d (F.encode d h) (F.toPrimeOrderGroupFamily.encScalar d sk) =
      F.encode d (sk • h) := by
  simp only [lsagKeyImage, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ofBits_bits, F.smul_encode, ZMod.natCast_zmod_val]

/-- `lsagIsScalarWord d w = true` iff `w` encodes `encScalar d s` for some scalar `s`. -/
theorem lsagIsScalarWord_eq_true_iff (d : F.Desc) (w : List Bool) :
    F.lsagIsScalarWord d w = true ↔
      ∃ s : ZMod (F.order d), w = F.toPrimeOrderGroupFamily.encScalar d s := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  constructor
  · intro hw
    simp only [lsagIsScalarWord, beq_iff_eq] at hw
    refine ⟨(ofBits w : ZMod (F.order d)), ?_⟩
    simpa only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ZMod.val_natCast] using hw.symm
  · rintro ⟨s, rfl⟩
    simp only [lsagIsScalarWord, beq_iff_eq, PrimeOrderGroupFamily.encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, Nat.mod_eq_of_lt s.val_lt]

/-- Encode a typed `LinkableRingSig.Signature` whose `c0` is an `m`-bit string into a word-level
`WordLSAGSig`. -/
@[expose] def encodeWordLSAGSig (d : F.Desc) {k m : ℕ}
    (I : F.Carrier d) (c0 : BitString m) (s : Fin k → ZMod (F.order d)) : WordLSAGSig :=
  ⟨F.encode d I, List.ofFn c0, List.ofFn fun i => (s i).val.bits⟩

private theorem walk_step_match {d : F.Desc} {k m : ℕ}
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (I : F.Carrier d) (msg : List Bool)
    (s : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d I) msg (F.encode d lhs) (F.encode d rhs)) = List.ofFn (H ring I msg lhs rhs))
    (idx : ℕ) (hidx : idx < k) (cBit : BitString m) :
    let ringW := List.ofFn (F.encode d ∘ ring)
    let cZ := (ofBits (List.ofFn cBit) : ZMod (F.order d))
    let commit := F.lsagStepCommitWord d (F.encode d h) (F.encode d I)
      (ringW.getD idx []) ((s ⟨idx, hidx⟩).val.bits) (List.ofFn cBit)
    (hashWord (lsagHashPointWord ringW (F.encode d I) msg commit.1 commit.2)).take m =
      List.ofFn (H ring I msg
        (s ⟨idx, hidx⟩ • F.generator d + cZ • ring ⟨idx, hidx⟩)
        (s ⟨idx, hidx⟩ • h + cZ • I)) := by
  dsimp only
  have hcm1 : F.lsagStepCommitWord d (F.encode d h) (F.encode d I)
      ((List.ofFn (F.encode d ∘ ring)).getD idx []) ((s ⟨idx, hidx⟩).val.bits) (List.ofFn cBit) =
      (F.encode d (s ⟨idx, hidx⟩ • F.generator d +
          (ofBits (List.ofFn cBit) : ZMod (F.order d)) • ring ⟨idx, hidx⟩),
        F.encode d (s ⟨idx, hidx⟩ • h +
          (ofBits (List.ofFn cBit) : ZMod (F.order d)) • I)) := by
    simp only [lsagStepCommitWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx,
      dite_true, Option.getD_some, Function.comp_apply, ofBits_bits, F.smul_encode, F.add_encode,
      ZMod.natCast_zmod_val]
  rw [hcm1, hHash]
  exact List.take_of_length_le (by simp)

private theorem lsagVerifyLoop_det {d : F.Desc} {k m : ℕ} [NeZero k]
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (I : F.Carrier d) (msg : List Bool)
    (c0 : BitString m) (s : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d I) msg (F.encode d lhs) (F.encode d rhs)) = List.ofFn (H ring I msg lhs rhs))
    {Store : Type} (st : Store) :
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    let sig := F.encodeWordLSAGSig d I c0 s
    ∀ t ≤ k, ∃ out,
      ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
        (OracleComp.iterate t
          (F.lsagVerifyStep d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg sig)
          (0, sig.c0)) st = PMF.pure out ∧
      out.2 = st ∧ out.1.1 = t ∧ ∃ cb : BitString m,
        out.1.2 = List.ofFn cb ∧
        (ofBits (List.ofFn cb) : ZMod (F.order d)) =
          LinkableRingSig.walk (F.generator d) h Hnat ring I msg s 0
            (ofBits (List.ofFn c0) : ZMod (F.order d)) t := by
  intro Hnat sig t ht
  induction t with
  | zero => exact ⟨((0, sig.c0), st), by simp [OracleComp.iterate_zero],
      rfl, rfl, c0, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨⟨⟨idx, cW⟩, st'⟩, hrun, hst', hidx, cb, hcbW, hcbZ⟩ := ih (Nat.le_of_succ_le ht)
    dsimp only at hst' hidx hcbW
    subst hst'
    rw [hidx, hcbW] at hrun
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hrun, PMF.pure_bind]
    simp only [lsagVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
      PMF.pure_bind]
    have hlt : t < k := Nat.lt_of_succ_le ht
    have hresp : sig.resp.getD t [] = (s ⟨t, ht⟩).val.bits := by
      simp [sig, encodeWordLSAGSig, hlt]
    rw [hresp]
    dsimp only [sig, encodeWordLSAGSig]
    rw [walk_step_match F h ring I msg s H hashWord hHash t ht cb]
    refine ⟨_, rfl, rfl, rfl, _, rfl, ?_⟩
    change _ = LinkableRingSig.stepChal (F.generator d) h Hnat ring I msg
      (ring (0 + (t : Fin k))) (s (0 + (t : Fin k))) _
    have hfin : (0 + (t : Fin k)) = ⟨t, ht⟩ := by
      ext; simp [Fin.val_natCast, Nat.mod_eq_of_lt ht]
    rw [hfin, hcbZ]
    rfl

/-- Under any deterministic oracle agreeing with `H` on canonical query points, `lsagVerifyWord`
computes `LinkableRingSig.verify`. -/
theorem runWith_lsagVerifyWord_det {d : F.Desc} {k m : ℕ} [NeZero k] (hm : 2 ^ m ≤ F.order d)
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (I : F.Carrier d) (msg : List Bool)
    (c0 : BitString m) (s : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d I) msg (F.encode d lhs) (F.encode d rhs)) = List.ofFn (H ring I msg lhs rhs))
    {Store : Type} (st : Store) :
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
      (F.lsagVerifyWord d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg
        (F.encodeWordLSAGSig d I c0 s)) st =
      PMF.pure (decide (LinkableRingSig.verify (F.generator d) h Hnat ring msg
        ⟨I, (ofBits (List.ofFn c0) : ZMod (F.order d)), s⟩), st) := by
  dsimp only
  have hfmt : F.lsagVerifyFormat d m (F.encode d h) (List.ofFn (F.encode d ∘ ring))
      (F.encodeWordLSAGSig d I c0 s) = true := by
    suffices ∀ i : Fin k, ∃ s_1, (s i).val.bits = (F.encScalar d) s_1 by
      simpa [lsagVerifyFormat, encodeWordLSAGSig, F.isElem_encode, NeZero.ne k,
        F.lsagIsScalarWord_eq_true_iff]
    exact fun i => ⟨s i, rfl⟩
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map]
  obtain ⟨⟨⟨idx, cW⟩, st'⟩, hrun, hst', _, cb, hcbW, hcbZ⟩ :=
    lsagVerifyLoop_det F h ring I msg c0 s H hashWord hHash st k le_rfl
  dsimp only at hst' hcbW
  subst hst'
  rw [hcbW] at hrun
  rw [List.length_ofFn, hrun, PMF.pure_map]
  dsimp only [Prod.map]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [encodeWordLSAGSig, LinkableRingSig.verify, ← hcbZ, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro heq; rw [heq]
  · intro heq
    have hinj := (F.toPrimeOrderGroupFamily.challengeEmbedding d hm).injective
    have hc : cb = c0 := hinj (by
      dsimp only [PrimeOrderGroupFamily.challengeEmbedding, Function.Embedding.coeFn_mk]
      exact heq)
    rw [hc]

private def lsagSignBitWalk {d : F.Desc} {k m : ℕ} [NeZero k] (ring : Fin k → F.Carrier d)
    (h : F.Carrier d) (I : F.Carrier d) (msg : List Bool) (π : Fin k) (u : ZMod (F.order d))
    (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool →
      F.Carrier d → F.Carrier d → BitString m) :
    ℕ → BitString m
  | 0 => H ring I msg (u • F.generator d) (u • h)
  | t + 1 =>
    let pos : Fin k := π + 1 + (t : Fin k)
    let cPrev : ZMod (F.order d) :=
      ofBits (List.ofFn (lsagSignBitWalk ring h I msg π u sOthers H t))
    H ring I msg (sOthers pos • F.generator d + cPrev • ring pos) (sOthers pos • h + cPrev • I)

private theorem ofBits_lsagSignBitWalk {d : F.Desc} {k m : ℕ} [NeZero k]
    (ring : Fin k → F.Carrier d) (h : F.Carrier d) (I : F.Carrier d) (msg : List Bool)
    (π : Fin k) (u : ZMod (F.order d)) (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool →
      F.Carrier d → F.Carrier d → BitString m) (t : ℕ) :
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    (ofBits (List.ofFn (F.lsagSignBitWalk ring h I msg π u sOthers H t)) : ZMod (F.order d)) =
      LinkableRingSig.walk (F.generator d) h Hnat ring I msg sOthers (π + 1)
        (Hnat ring I msg (u • F.generator d) (u • h)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [lsagSignBitWalk]
    change (ofBits (List.ofFn (H ring I msg _ _)) : ZMod (F.order d)) =
      LinkableRingSig.stepChal (F.generator d) h _ ring I msg
        (ring (π + 1 + (t : Fin k)))
        (sOthers (π + 1 + (t : Fin k))) _
    rw [← ih]
    rfl

private theorem mod_pos_eq_zero_iff {k : ℕ} [NeZero k] (π : Fin k) (t : ℕ) (ht : t < k - 1) :
    (π.val + 1 + t) % k = 0 ↔ t = (0 - (π + 1) : Fin k).val := by
  have hpi : π.val < k := π.isLt
  have hk1 : 1 < k := by omega
  have hone : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hk1]
  have ht0 : (0 - (π + 1) : Fin k).val = (k - (π.val + 1) % k) % k := by
    simp only [Fin.sub_def, Fin.val_zero, Fin.add_def, hone, Nat.add_zero]
  have hm : (π.val + 1 + t) % k = 0 ↔ π.val + 1 + t = k := by
    constructor
    · intro hmod
      have : π.val + 1 + t < 2 * k := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      rcases q with _ | _ | q
      · omega
      · omega
      · have hle : k * 2 ≤ k * (q + 1 + 1) := Nat.mul_le_mul_left k (by omega)
        omega
    · intro heq
      simp only [heq, Nat.mod_self]
  rw [hm, ht0]
  by_cases hp : π.val + 1 = k
  · simp only [hp, Nat.mod_self, Nat.sub_zero]
    omega
  · have hlt1 : π.val + 1 < k := by omega
    have hlt2 : k - (π.val + 1) < k := by omega
    simp only [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    omega

private theorem lsagSignLoop_det_match {d : F.Desc} {k m : ℕ} [NeZero k]
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (sk : ZMod (F.order d))
    (msg : List Bool) (π : Fin k) (u : ZMod (F.order d)) (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d (sk • h)) msg (F.encode d lhs) (F.encode d rhs)) =
      List.ofFn (H ring (sk • h) msg lhs rhs))
    {Store : Type} (st : Store) :
    let ringW := List.ofFn (F.encode d ∘ ring)
    let keyImage := F.encode d (sk • h)
    let sWords := List.ofFn fun i => (sOthers i).val.bits
    let walkBit := F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H
    let t0 := (0 - (π + 1) : Fin k).val
    let c0Init := if π.val + 1 == k then List.ofFn (walkBit 0) else []
    ∀ t ≤ k - 1,
      ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
        (OracleComp.iterate t
          (F.lsagSignStep d m (F.encode d h) keyImage ringW msg π.val sWords)
          (0, List.ofFn (walkBit 0), c0Init)) st =
        PMF.pure ((t, List.ofFn (walkBit t),
          if t0 < t ∨ t0 = 0 then List.ofFn (walkBit t0) else []), st) := by
  intro ringW keyImage sWords walkBit t0 c0Init t ht
  have hpi : π.val < k := π.isLt
  have ht0_zero : (π.val + 1 == k) = decide (t0 = 0) := by
    by_cases hk1 : k = 1
    · subst hk1; have : π.val = 0 := by omega
      simp [t0, Fin.eq_zero]
    · have hone : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      simp only [t0, Fin.sub_def, Fin.val_zero, Fin.add_def, hone]
      by_cases h1 : π.val + 1 = k
      · simp [h1]
      · have hlt1 : π.val + 1 < k := by omega
        have hlt2 : k - (π.val + 1) < k := by omega
        rw [Bool.eq_iff_iff]
        simp [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        omega
  induction t with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, Nat.not_lt_zero, false_or,
      c0Init, ht0_zero]
    split_ifs with h0 <;> simp_all
  | succ t ih =>
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (Nat.le_of_succ_le ht),
      PMF.pure_bind]
    simp only [lsagSignStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
      PMF.pure_bind]
    have hpos_lt : (π.val + 1 + t) % k < k := Nat.mod_lt _ (NeZero.pos k)
    have hpos_fin : (⟨(π.val + 1 + t) % k, hpos_lt⟩ : Fin k) = π + 1 + (t : Fin k) := by
      ext; simp [Fin.add_def, Fin.val_natCast, Nat.add_mod_mod]
    have hcm : F.lsagStepCommitWord d (F.encode d h) keyImage
        (ringW.getD ((π.val + 1 + t) % k) []) (sWords.getD ((π.val + 1 + t) % k) [])
        (List.ofFn (walkBit t)) =
        (F.encode d (sOthers (π + 1 + (t : Fin k)) • F.generator d +
            (ofBits (List.ofFn (walkBit t)) : ZMod (F.order d)) •
              ring (π + 1 + (t : Fin k))),
          F.encode d (sOthers (π + 1 + (t : Fin k)) • h +
            (ofBits (List.ofFn (walkBit t)) : ZMod (F.order d)) • (sk • h))) := by
      simp only [ringW, keyImage, sWords, lsagStepCommitWord, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hpos_lt, dite_true, Option.getD_some, Function.comp_apply,
        ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, hpos_fin]
    have hlen_ring : ringW.length = k := by simp [ringW]
    rw [hlen_ring, hcm, hHash, List.take_of_length_le (by simp)]
    congr 2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have hmod := mod_pos_eq_zero_iff π t (by omega)
    by_cases hc : t0 = t
    · subst hc
      have hpos0 : ((π.val + 1 + t0) % k == 0) = true := beq_iff_eq.mpr (hmod.mpr rfl)
      simp [hpos0]
    · have hposN : ¬((π.val + 1 + t) % k = 0) := by intro h0; exact hc (hmod.mp h0).symm
      simp only [beq_iff_eq, hposN, ↓reduceIte]
      have hlt_iff : t0 < t + 1 ↔ t0 < t := ⟨fun h => by omega, fun h => by omega⟩
      simp [hlt_iff]

private theorem lsagSignSampleCoins_support {n : ℕ} {d : F.Desc} {k : ℕ}
    {uN : ℕ} {sWords : List (List Bool)}
    (hcoins : (uN, sWords) ∈ (ProbComp.eval (F.lsagSignSampleCoins n d k)).support) :
    uN < F.order d ∧ ∃ sOthers : Fin k → ZMod (F.order d),
      sWords = List.ofFn fun i => (sOthers i).val.bits := by
  simp only [lsagSignSampleCoins, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hcoins
  rcases hcoins with ⟨uRaw, _, sWords', hsL, heq⟩
  have hmem := (ProbComp.mem_support_replicate_iff k _ sWords').mp hsL
  cases heq
  have hsLen : sWords.length = k := hmem.1
  have hsEx : ∀ i : Fin k, ∃ s : ZMod (F.order d), sWords[i.val]'(by omega) = s.val.bits := by
    intro i
    have hi := hmem.2 (sWords[i.val]'(by omega)) (List.getElem_mem (by omega))
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hi
    rcases hi with ⟨x, _, hx⟩
    exact ⟨(x : ZMod (F.order d)), by simpa [ZMod.val_natCast] using hx.symm⟩
  choose sOthers hsOthers using hsEx
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine ⟨Nat.mod_lt _ (NeZero.pos (F.order d)), sOthers,
    List.ext_getElem (by simp [hsLen]) fun i hi _ => ?_⟩
  simp only [List.getElem_ofFn]
  exact hsOthers ⟨i, by omega⟩

private theorem val_pi_sub_pi_add_one {k : ℕ} [NeZero k] (π : Fin k) :
    (π - (π + 1) : Fin k).val = k - 1 := by
  by_cases hk1 : k = 1
  · subst hk1; have : π = 0 := Fin.ext (by omega); simp [this]
  · have hpi := π.isLt
    have hone : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [Fin.sub_def, Fin.add_def, hone]
    by_cases hp : π.val + 1 = k
    · rw [hp, Nat.mod_self, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hpi]; omega
    · have hlt : π.val + 1 < k := by omega
      simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : k - (π.val + 1) + π.val < k)]
      omega

private theorem lsagSignClosing_c0 {d : F.Desc} {k m : ℕ} [NeZero k]
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (sk u : ZMod (F.order d)) (π : Fin k)
    (msg : List Bool) (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool →
      F.Carrier d → F.Carrier d → BitString m) :
    let walkBit := F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H
    let cPi := List.ofFn (walkBit (k - 1))
    let t0 := (0 - (π + 1) : Fin k).val
    let c0 := if π.val == 0 then cPi else if t0 < k - 1 ∨ t0 = 0 then List.ofFn (walkBit t0) else []
    c0 = List.ofFn (walkBit t0) := by
  intro walkBit cPi t0 c0
  have hzeroT0 : π.val = 0 → t0 = k - 1 := fun hp0 => by
    have : π = 0 := Fin.ext hp0
    simpa [t0, this] using val_pi_sub_pi_add_one (0 : Fin k)
  by_cases hp : π.val = 0
  · simp [c0, cPi, hp, hzeroT0 hp]
  · have ht0_ne : t0 ≠ k - 1 := fun heq => by
      have heqF : (0 - (π + 1) : Fin k) = (π - (π + 1) : Fin k) := by
        ext; simpa [t0] using heq.trans (val_pi_sub_pi_add_one π).symm
      exact hp (by simp [(sub_left_inj.mp heqF).symm])
    have ht0lt : t0 < k := Fin.isLt _
    have h1 : t0 < k - 1 ∨ t0 = 0 := by omega
    simp [c0, hp, h1]

private theorem lsagSignClosing_resp {d : F.Desc} {k m : ℕ} [NeZero k]
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (sk u : ZMod (F.order d)) (π : Fin k)
    (msg : List Bool) (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool →
      F.Carrier d → F.Carrier d → BitString m) :
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    let cPi := List.ofFn (F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H (k - 1))
    let sPi := ((u.val + F.order d - (ofBits cPi * sk.val) % F.order d) % F.order d).bits
    (List.ofFn fun i => (sOthers i).val.bits).take π.val ++
      sPi :: (List.ofFn fun i => (sOthers i).val.bits).drop (π.val + 1) =
      List.ofFn fun i =>
        ((LinkableRingSig.sign (F.generator d) h Hnat ring msg π sk u sOthers).resp
          i).val.bits := by
  intro Hnat cPi sPi
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpi : π.val < k := π.isLt
  have hsPiVal : (u.val + F.order d - (ofBits cPi * sk.val) % F.order d) % F.order d =
      (u - LinkableRingSig.signChal (F.generator d) h Hnat ring (sk • h)
        msg π u sOthers π * sk).val := by
    have hcPiZ : (ofBits cPi : ZMod (F.order d)) =
        LinkableRingSig.signChal (F.generator d) h Hnat ring (sk • h) msg π u sOthers π := by
      dsimp only [cPi, LinkableRingSig.signChal]
      rw [val_pi_sub_pi_add_one]
      exact ofBits_lsagSignBitWalk F ring h (sk • h) msg π u sOthers H (k - 1)
    rw [← hcPiZ, ← ZMod.val_natCast]
    congr 1
    have hsub := Nat.mod_lt (ofBits cPi * sk.val) (NeZero.pos (F.order d))
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp only [sPi]; rw [hsPiVal]
  have hset : (List.ofFn fun i : Fin k => (sOthers i).val.bits).set π.val
      (u - LinkableRingSig.signChal (F.generator d) h Hnat ring (sk • h)
        msg π u sOthers π * sk).val.bits =
      (List.ofFn fun i => (sOthers i).val.bits).take π.val ++
        (u - LinkableRingSig.signChal (F.generator d) h Hnat ring (sk • h)
          msg π u sOthers π * sk).val.bits ::
          (List.ofFn fun i => (sOthers i).val.bits).drop (π.val + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [π.isLt])]
  rw [← hset]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  by_cases hip : i = π.val <;> simp [LinkableRingSig.sign, hip, Fin.ext_iff, Ne.symm]

private theorem lsagSignWord_det_eq_encode {n : ℕ} {d : F.Desc} {k m : ℕ} [NeZero k]
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (sk : ZMod (F.order d))
    (π : Fin k) (msg : List Bool)
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d (sk • h)) msg (F.encode d lhs) (F.encode d rhs)) =
      List.ofFn (H ring (sk • h) msg lhs rhs))
    {sig : WordLSAGSig} {Store : Type} {st st' : Store}
    (hsig : (sig, st') ∈ (ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
      (F.lsagSignWord n d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg π.val
        (F.toPrimeOrderGroupFamily.encScalar d sk)) st).support) :
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    st' = st ∧ ∃ (u : ZMod (F.order d)) (sOthers : Fin k → ZMod (F.order d)),
      sig = F.encodeWordLSAGSig d (sk • h)
        (F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H (0 - (π + 1) : Fin k).val)
        (LinkableRingSig.sign (F.generator d) h Hnat ring msg π sk u sOthers).resp := by
  have hpre : F.lsagSignPrecheck d (F.encode d h) (List.ofFn (F.encode d ∘ ring)) π.val =
      true := by
    simp [lsagSignPrecheck, F.isElem_encode, NeZero.ne k, π.isLt]
  rw [lsagSignWord, ite_eq_left hpre, ProbOracleComp.runWith_bind] at hsig
  simp only [ProbOracleComp.runWith_sample, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff, Prod.exists] at hsig
  obtain ⟨uN, sWords, _stMid, ⟨u0, sL, hcoins, hpair⟩, hrest⟩ := hsig
  cases hpair
  rw [List.length_ofFn] at hcoins
  rcases lsagSignSampleCoins_support F hcoins with ⟨huLt, sOthers, hsWords⟩
  subst hsWords
  let uZ : ZMod (F.order d) := (uN : ZMod (F.order d))
  have huVal : uZ.val = uN := ZMod.val_natCast_of_lt huLt
  rw [lsagKeyImage_encode] at hrest
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.pure_map, Prod.map_apply] at hrest
  have hcStart : (hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d (sk • h)) msg (F.smul (d, uN, F.encode d (F.generator d)))
      (F.smul (d, uN, F.encode d h)))).take m =
      List.ofFn (F.lsagSignBitWalk ring h (sk • h) msg π uZ sOthers H 0) := by
    simp only [F.smul_encode, lsagSignBitWalk, show (uN : ZMod (F.order d)) = uZ from rfl]
    rw [hHash, List.take_of_length_le (by simp)]
  rw [PMF.mem_support_bind_iff] at hrest
  rcases hrest with ⟨⟨cStart', st1⟩, hcs, hrest⟩
  rw [PMF.mem_support_pure_iff] at hcs
  cases hcs
  dsimp only [lsagSignLoop, id_eq] at hrest
  rw [hcStart, List.length_ofFn] at hrest
  rw [lsagSignLoop_det_match F h ring sk msg π uZ sOthers H hashWord hHash st (k - 1) le_rfl]
    at hrest
  simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hrest
  rcases hrest with ⟨⟨final, st2⟩, hfin, hsigEq⟩
  dsimp only [Prod.map, id_eq] at hsigEq
  cases hfin
  cases hsigEq
  refine ⟨rfl, uZ, sOthers, ?_⟩
  simp only [encodeWordLSAGSig, F.lsagSignClosing_c0 h ring sk uZ π msg sOthers H, ← huVal,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    F.lsagSignClosing_resp h ring sk uZ π msg sOthers H]

private theorem lsagVerifyLoop_bitWalk {d : F.Desc} {k m : ℕ}
    (h : F.Carrier d) (ring : Fin k → F.Carrier d) (sk u : ZMod (F.order d)) (π : Fin k)
    (hsk : ring π = sk • F.generator d) (msg : List Bool) (sOthers : Fin k → ZMod (F.order d))
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d (sk • h)) msg (F.encode d lhs) (F.encode d rhs)) =
      List.ofFn (H ring (sk • h) msg lhs rhs))
    {Store : Type} (st : Store) :
    let _ : NeZero k := ⟨π.pos.ne'⟩
    let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
        ZMod (F.order d) :=
      fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
    let sResp := (LinkableRingSig.sign (F.generator d) h Hnat ring msg π sk u sOthers).resp
    let walkBit := F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H
    let c0 := walkBit (0 - (π + 1) : Fin k).val
    let sig := F.encodeWordLSAGSig d (sk • h) c0 sResp
    ∀ t ≤ k, ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
      (OracleComp.iterate t
        (F.lsagVerifyStep d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg sig)
        (0, sig.c0)) st =
      PMF.pure ((t, List.ofFn (walkBit ((t : Fin k) - (π + 1) : Fin k).val)), st) := by
  have : NeZero k := ⟨π.pos.ne'⟩
  intro _ Hnat sResp walkBit c0 sig t ht
  induction t with
  | zero => simp [OracleComp.iterate_zero, sig, encodeWordLSAGSig, c0]
  | succ t ih =>
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (Nat.le_of_succ_le ht),
      PMF.pure_bind]
    simp only [lsagVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
      PMF.pure_bind]
    have hresp : sig.resp.getD t [] = (sResp ⟨t, ht⟩).val.bits := by
      simp [sig, encodeWordLSAGSig, show t < k by omega]
    rw [hresp]
    dsimp only [sig, encodeWordLSAGSig]
    let tFin : Fin k := ⟨t, ht⟩
    have htFin : (t : Fin k) = tFin := Fin.ext (Nat.mod_eq_of_lt ht)
    have htSucc : ((t + 1 : ℕ) : Fin k) = tFin + 1 := by
      ext; simp [tFin, Fin.add_def, Nat.mod_eq_of_lt (by omega : t < k)]
    rw [walk_step_match F h ring (sk • h) msg sResp H hashWord hHash t ht
      (walkBit ((t : Fin k) - (π + 1) : Fin k).val)]
    congr 2
    refine Prod.ext rfl (congrArg List.ofFn ?_)
    rw [htSucc, htFin]
    by_cases hpi : tFin = π
    · subst hpi
      have hcPi : walkBit (tFin - (tFin + 1) : Fin k).val = walkBit (k - 1) :=
        congrArg walkBit (val_pi_sub_pi_add_one tFin)
      have hsPi : sResp tFin =
          u - (ofBits (List.ofFn (walkBit (k - 1))) : ZMod (F.order d)) * sk := by
        simp only [sResp, LinkableRingSig.sign, Function.update_self, LinkableRingSig.signChal,
          Hnat]
        rw [val_pi_sub_pi_add_one tFin, ofBits_lsagSignBitWalk]
      have hstep (b x : F.Carrier d) (hx : b = sk • x) : sResp ⟨t, ht⟩ • x +
          (ofBits (List.ofFn (walkBit (tFin - (tFin + 1) : Fin k).val)) : ZMod (F.order d)) • b =
          u • x := by
        simpa only [show (⟨t, ht⟩ : Fin k) = tFin from rfl, hsPi, hcPi, hx, sub_smul, mul_smul]
          using sub_add_cancel (u • x)
            (((ofBits (List.ofFn (walkBit (k - 1))) : ZMod (F.order d)) * sk) • x)
      rw [hstep _ _ hsk, hstep _ _ rfl]
      simp [walkBit, lsagSignBitWalk]
    · let dFin : Fin k := tFin - (π + 1)
      have hsOther : sResp ⟨t, ht⟩ = sOthers tFin := Function.update_of_ne hpi _ _
      have htPos : π + 1 + (dFin.val : Fin k) = tFin := by
        rw [Fin.cast_val_eq_self, add_sub_cancel]
      rw [hsOther, show (⟨t, ht⟩ : Fin k) = tFin from rfl, val_sub_add_one hpi]
      change H ring (sk • h) msg
        (sOthers tFin • F.generator d +
          (ofBits (List.ofFn (walkBit dFin.val)) : ZMod (F.order d)) • ring tFin)
        (sOthers tFin • h +
          (ofBits (List.ofFn (walkBit dFin.val)) : ZMod (F.order d)) • (sk • h)) =
        walkBit (dFin.val + 1)
      rw [← htPos]
      rfl

/-- Every supported signature produced by `lsagSignWord` against a deterministic oracle matching `H`
is accepted by `lsagVerifyWord` against the same oracle (`LinkableRingSig.verify_sign`). -/
theorem lsagVerifyWord_lsagSignWord_det {n : ℕ} {d : F.Desc} {k m : ℕ}
    (h : F.Carrier d) (ring : Fin k → F.Carrier d)
    (sk : ZMod (F.order d)) (π : Fin k) (hsk : ring π = sk • F.generator d) (msg : List Bool)
    (H : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d → BitString m)
    (hashWord : List Bool → List Bool)
    (hHash : ∀ lhs rhs, hashWord (lsagHashPointWord (List.ofFn (F.encode d ∘ ring))
      (F.encode d (sk • h)) msg (F.encode d lhs) (F.encode d rhs)) =
      List.ofFn (H ring (sk • h) msg lhs rhs))
    {sig : WordLSAGSig} {Store : Type} {st st' : Store}
    (hsig : (sig, st') ∈ (ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
      (F.lsagSignWord n d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg π.val
        (F.toPrimeOrderGroupFamily.encScalar d sk)) st).support) :
    st' = st ∧
      ProbOracleComp.runWith (fun q s => PMF.pure (hashWord q.2, s))
        (F.lsagVerifyWord d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg sig) st =
        PMF.pure (true, st) := by
  have : NeZero k := ⟨π.pos.ne'⟩
  obtain ⟨rfl, u, sOthers, rfl⟩ :=
    lsagSignWord_det_eq_encode F h ring sk π msg H hashWord hHash hsig
  refine ⟨rfl, ?_⟩
  let Hnat : (Fin k → F.Carrier d) → F.Carrier d → List Bool → F.Carrier d → F.Carrier d →
      ZMod (F.order d) :=
    fun r i m' a b => (ofBits (List.ofFn (H r i m' a b)) : ZMod (F.order d))
  let sResp := (LinkableRingSig.sign (F.generator d) h Hnat ring msg π sk u sOthers).resp
  let walkBit := F.lsagSignBitWalk ring h (sk • h) msg π u sOthers H
  let c0 := walkBit (0 - (π + 1) : Fin k).val
  let sig := F.encodeWordLSAGSig d (sk • h) c0 sResp
  have hfmt : F.lsagVerifyFormat d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) sig =
      true := by
    suffices ∀ i : Fin k, ∃ s_1, (sResp i).val.bits = (F.encScalar d) s_1 by
      simpa [sig, lsagVerifyFormat, encodeWordLSAGSig, F.isElem_encode, NeZero.ne k,
        F.lsagIsScalarWord_eq_true_iff]
    exact fun i => ⟨sResp i, rfl⟩
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map, List.length_ofFn,
    lsagVerifyLoop_bitWalk F h ring sk u π hsk msg sOthers H hashWord hHash st' k le_rfl,
    PMF.pure_map]
  simp [encodeWordLSAGSig]

/-- **Deterministic linkability**: for `h ≠ 0` and any stateful oracle, two honest signatures
generated by `lsagSignWord` are linked iff they used the same secret key
(`LinkableRingSig.link_sign_iff`). -/
theorem lsagLinkWord_lsagSignWord_iff {n₁ n₂ : ℕ} {d : F.Desc} {k₁ k₂ m₁ m₂ : ℕ}
    {h : F.Carrier d} (hh : h ≠ 0)
    (ring₁ : Fin k₁ → F.Carrier d) (ring₂ : Fin k₂ → F.Carrier d)
    (sk₁ sk₂ : ZMod (F.order d)) (π₁ : Fin k₁) (π₂ : Fin k₂) (msg₁ msg₂ : List Bool)
    {Store₁ Store₂ : Type}
    (o₁ : Bool × List Bool → StateT Store₁ PMF (List Bool)) (st₁ st₁' : Store₁)
    (o₂ : Bool × List Bool → StateT Store₂ PMF (List Bool)) (st₂ st₂' : Store₂)
    {sig₁ sig₂ : WordLSAGSig}
    (h₁ : (sig₁, st₁') ∈ (ProbOracleComp.runWith o₁
      (F.lsagSignWord n₁ d m₁ (F.encode d h) (List.ofFn (F.encode d ∘ ring₁)) msg₁ π₁.val
        (F.toPrimeOrderGroupFamily.encScalar d sk₁)) st₁).support)
    (h₂ : (sig₂, st₂') ∈ (ProbOracleComp.runWith o₂
      (F.lsagSignWord n₂ d m₂ (F.encode d h) (List.ofFn (F.encode d ∘ ring₂)) msg₂ π₂.val
        (F.toPrimeOrderGroupFamily.encScalar d sk₂)) st₂).support) :
    lsagLinkWord sig₁ sig₂ = true ↔ sk₁ = sk₂ := by
  have : NeZero k₁ := ⟨π₁.pos.ne'⟩
  have : NeZero k₂ := ⟨π₂.pos.ne'⟩
  have keyImg {n k m : ℕ} [NeZero k] (ring : Fin k → F.Carrier d)
      (sk : ZMod (F.order d)) (π : Fin k) (msg : List Bool) {Store : Type}
      (o : Bool × List Bool → StateT Store PMF (List Bool)) (s s' : Store) {sig : WordLSAGSig}
      (hs : (sig, s') ∈ (ProbOracleComp.runWith o
        (F.lsagSignWord n d m (F.encode d h) (List.ofFn (F.encode d ∘ ring)) msg π.val
          (F.toPrimeOrderGroupFamily.encScalar d sk)) s).support) :
      sig.keyImage = F.encode d (sk • h) := by
    have hpre : F.lsagSignPrecheck d (F.encode d h)
        (List.ofFn (F.encode d ∘ ring)) π.val = true := by
      simp [lsagSignPrecheck, F.isElem_encode, NeZero.ne k, π.isLt]
    rw [lsagSignWord, ite_eq_left hpre] at hs
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨_, _, _, _, _, _, heq⟩
    have hkey := congrArg (fun p : WordLSAGSig × Store => p.1.keyImage) heq
    dsimp only [Prod.map, id_eq] at hkey
    exact hkey.symm.trans (F.lsagKeyImage_encode d h sk)
  have hi₁ := keyImg ring₁ sk₁ π₁ msg₁ o₁ st₁ st₁' h₁
  have hi₂ := keyImg ring₂ sk₂ π₂ msg₂ o₂ st₂ st₂' h₂
  simp only [lsagLinkWord, hi₁, hi₂, beq_iff_eq, (F.encode_injective d).eq_iff]
  let f1 := fun (_ : Fin k₁ → F.Carrier d) (_ : F.Carrier d) (_ : List Bool) (_ _ : F.Carrier d) =>
    (0 : ZMod (F.order d))
  have hl := LinkableRingSig.link_sign_iff (g := F.generator d) hh f1 ring₁ ring₁ msg₁ msg₁
    π₁ π₁ sk₁ sk₂ 0 0 0 0
  simpa [LinkableRingSig.link, LinkableRingSig.sign] using hl

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
