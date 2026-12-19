/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.Signcryption.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.SinglePoint
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.StatisticalDistance.UniformBijOn
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Outsider one-time ROM IND-CPA security of Zheng signcryption

This module formalizes outsider one-time (single-challenge) chosen-plaintext security
(`SigncryptROMOneTimeINDCPA`) for the word-level Zheng signcryption schemes `SDSS1` and `SDSS2`
(`CslibFrontier/Crypto/Computational/Signcryption/Scheme.lean`) in the random oracle model, and
proves security under the standard Computational Diffie–Hellman assumption
(`PrimeOrderGroupFamily.CDH`), with an immediate corollary under `DDH`.

The adversary (`WordSigncryptAdversary`) only queries the random oracles (`SigncryptOp.kdf` and
`SigncryptOp.hash`) and receives a single challenge ciphertext (`signcryptOracleProb`); neither a
signcryption oracle nor an unsigncryption oracle is exposed. Outsider security gives the adversary
`(d, yA, yB)` while keeping both `xA` and `xB` secret; insider confidentiality (exposing `xA`) is
false for `SDSS1`/`SDSS2` because `xA` recovers `k` and `K = k • yB` directly from `(r, s)`.

The reduction follows the algebraic key-simulation technique for Schnorr-like signcryption: given a
CDH challenge `(u = a • g, yB = b • g)`, it samples random `s*, r*, ct*`, sets
`yA := s*⁻¹ • u - r* • g` (`SDSS1`) or `yA := r*⁻¹ • (s*⁻¹ • u - g)` (`SDSS2`), answers `.kdf`
and `.hash` queries consistently using a lazy list cache (`memoize`), and selects a uniform
candidate `K` from the recorded query list using `sampleModIndex`.

Note that these theorems formalize steps toward the full ROM security of Zheng signcryption
(modeled after Zheng, CRYPTO 1997, and Baek–Steinfeld–Zheng, PKC 2002; neither paper nor its
locators are verified or registered in `references.bib`), specifically outsider one-time ROM
confidentiality (without signcryption or unsigncryption oracles) under CDH in our fair-coin
word-level model; multi-challenge IND-CPA (with a signcryption oracle), IND-CCA2 (with
signcryption and unsigncryption oracles), and ROM EUF-CMA unforgeability are left for future work
(tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.Signcryption.SigncryptChoice`, `Cslib.Crypto.Signcryption.SigncryptGuessInput`:
  two-stage one-time ROM IND-CPA challenge and guess records with framed wire encodings.
* `Cslib.Crypto.Signcryption.WordSigncryptAdversary`: two-stage ROM adversary (`choose`, `guess`)
  with random-oracle access only (`SigncryptOp.kdf`, `SigncryptOp.hash`) and its uniform strict
  oracle-PPT predicate `WordSigncryptAdversary.IsPPT`.
* `Cslib.Crypto.Signcryption.signcryptROMGame`,
  `Cslib.Crypto.Signcryption.SigncryptROMOneTimeINDCPA`: outsider one-time ROM IND-CPA experiment
  (single challenge ciphertext, no signcryption/unsigncryption oracle) and asymptotic
  indistinguishability definition.
* `Cslib.Crypto.Signcryption.signcryptChooseInputLen`,
  `Cslib.Crypto.Signcryption.signcryptGuessInputLen`: explicit stage-1/stage-2 input-length
  envelopes for `WordSigncryptAdversary`.
* `Cslib.Crypto.Signcryption.signcryptToWordCDHAdversary`,
  `Cslib.Crypto.Signcryption.signcryptToCDHAdversary`: explicit word-level and typed PPT CDH
  reductions for both `SDSS1` and `SDSS2`.

## Main results

* `Cslib.Crypto.Signcryption.isPPT_signcryptToWordCDHAdversary`,
  `Cslib.Crypto.Signcryption.isPPT_signcryptToCDHAdversary`: uniform strict-PPT certificates for
  `signcryptToWordCDHAdversary` and `signcryptToCDHAdversary`.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_cdhWord_le`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le`: concrete finite-`n` word-CDH and
  typed-CDH advantage bounds.
* `Cslib.Crypto.Signcryption.exists_signcryptQueryBounds_of_isPPT`: stage query envelope
  certificate for uniform strict-PPT `WordSigncryptAdversary` instances.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.signcryptROMOneTimeINDCPA`: outsider one-time
  ROM IND-CPA security of `SDSS1` and `SDSS2` under `CDH` and `DDH` over a
  `DecodablePrimeOrderGroupFamily`.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Two-stage one-time ROM IND-CPA adversary and security experiment -/

/-- Challenge-selection output of a two-stage one-time ROM IND-CPA signcryption adversary. -/
structure SigncryptChoice where
  /-- First challenge message word. -/
  leftMessage : List Bool
  /-- Second challenge message word. -/
  rightMessage : List Bool
  /-- Adversary state passed from `choose` to `guess`. -/
  state : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptChoice`: `leftMessage` (`encBits`, raw bitstring),
`rightMessage` (`encBits`, raw bitstring), followed by `state` (`encBits`, raw bitstring). -/
enc_structure encSigncryptChoice : SigncryptChoice where
  leftMessage : encBits, rightMessage : encBits, state : encBits

/-- Input passed to the second stage `guess` of a two-stage one-time ROM IND-CPA signcryption
adversary. -/
structure SigncryptGuessInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public group description and `(yA, yB)`. -/
  publicKeys : SigncryptPublicKeys F
  /-- Challenge signcryption ciphertext `(ct*, r*, s*)`. -/
  ciphertext : SigncryptCiphertext
  /-- State returned by `choose`. -/
  state : List Bool

/-- Framed wire encoding of `SigncryptGuessInput`: `secParam` (`encUnary`, unary natural),
`publicKeys` (`encSigncryptPublicKeys F`), `ciphertext` (`encSigncryptCiphertext`), followed by
`state` (`encBits`, raw bitstring). -/
enc_structure encSigncryptGuessInput (F : PrimeOrderGroupFamily) : SigncryptGuessInput F where
  secParam : encUnary,
  publicKeys : (encSigncryptPublicKeys F),
  ciphertext : encSigncryptCiphertext,
  state : encBits

/-- A two-stage word-level ROM adversary for outsider one-time signcryption confidentiality
(accesses only the random oracles `.kdf` and `.hash`, with no signcryption or unsigncryption
oracle). -/
structure WordSigncryptAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state using RO queries. -/
  choose : ℕ → SigncryptPublicKeys F → FunctionOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` using RO queries. -/
  guess : SigncryptGuessInput F → FunctionOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptAdversary` are uniform strict oracle PPT. -/
@[expose] def WordSigncryptAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
    (fun x => A.choose x.1 x.2) ∧
  IsOraclePPTOn (encSigncryptGuessInput F) encBool A.guess

/-- Mathematical random-oracle distribution for `.kdf` (`msgLen n`-bit masks) and `.hash`
(uniform residues in `ZMod (F.order d)` encoded with `encNat`). -/
@[expose] noncomputable def romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : SigncryptOp × List Bool → PMF (List Bool)
  | (.kdf, _) => ProbComp.eval (BitString.sampleList (msgLen n))
  | (.hash, _) => (PMF.uniformOfFintype (ZMod (F.order d))).map fun r => encNat r.val

/-- Outsider one-time (single-challenge) ROM IND-CPA experiment for Zheng signcryption (`SDSS1` or
`SDSS2`): honest sender and receiver keypairs are generated with `signcryptKeyGenProb`, and the
single challenge ciphertext is encrypted via `signcryptOracleProb` under a shared lazy random
oracle (`RandomOracle.answer`), with no signcryption or unsigncryption oracle exposed to `A`. -/
@[expose] noncomputable def signcryptROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ←
      ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      let (guessBit, _) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
      return guessBit
    else
      PMF.pure false

/-- Outsider one-time (single-challenge, no signcryption/unsigncryption oracle) IND-CPA security of
Zheng signcryption in the random oracle model. -/
@[expose] def SigncryptROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n)

/-! ### 2. Explicit CDH reduction and uniform strict-PPT certificate -/

/-- Fair-coin oracle reply sampler used inside the PPT reduction: `.kdf` returns `msgLen n`
fair bits, and `.hash` returns `encNat <$> F.sampleExp n d`. -/
private noncomputable def simWordReply (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) : ProbComp (List Bool) :=
  match req.1 with
  | .kdf => BitString.sampleList (msgLen n)
  | .hash => encNat <$> F.sampleExp n d

/-- Word-level simulated sender public key `yA` from CDH left element word `uWord` and scalars
`(s*, r*)`: `s*⁻¹ • u - r* • g` for `SDSS1` and `r*⁻¹ • (s*⁻¹ • u - g)` for `SDSS2`. -/
private def simPubKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (uWord : List Bool) (sStar rStar : ℕ) : List Bool :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let sInvU := F.smul (d, BinaryGcd.modInv (sStar % q) q, uWord)
  match v with
  | .sdss1 => F.wordSub d sInvU (F.smul (d, rStar % q, gWord))
  | .sdss2 => F.smul (d, BinaryGcd.modInv (rStar % q) q, F.wordSub d sInvU gWord)

@[fun_prop] private theorem computableInPolyTime_simPubKeyWord (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool}
    {sStar rStar : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hs : ComputableInPolyTime sStar enc encNat)
    (hr : ComputableInPolyTime rStar enc encNat) :
    ComputableInPolyTime (fun a => simPubKeyWord F v (d a) (uWord a) (sStar a) (rStar a))
      enc encBits := by
  cases v <;> unfold simPubKeyWord <;> realize_ppt

/-- Candidate shared group-element bit-string extracted directly from a recorded `.kdf` or `.hash`
cache entry (falling back to `F.encode d 0` on malformed words) without requiring a polynomial-time
decoder. -/
private def candidateWordOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (SigncryptOp × List Bool) × List Bool → List Bool
  | ((.kdf, w), _) => if F.isElem (d, w) then w else F.encode d 0
  | ((.hash, w), _) => if isHashQuery F d w then undelimit w else F.encode d 0

@[fun_prop] private theorem computableInPolyTime_candidateWordOfEntry
    (F : DecodablePrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {entry : α → (SigncryptOp × List Bool) × List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (he : ComputableInPolyTime entry enc
      (encProd (encProd (encFinEnum SigncryptOp) encBits) encBits)) :
    ComputableInPolyTime (fun a => candidateWordOfEntry F (d a) (entry a)) enc encBits := by
  have hcond : ComputableInPolyTime (fun a =>
      if (entry a).1.1 == .kdf then
        if F.isElem (d a, (entry a).1.2) then (entry a).1.2 else F.encode (d a) 0
      else
        if isHashQuery F (d a) (entry a).1.2 then undelimit (entry a).1.2 else F.encode (d a) 0)
      enc encBits := by
    realize_ppt
  exact hcond.of_enc_eq fun a => by
    rcases entry a with ⟨⟨op, w⟩, _⟩
    cases op <;> simp [candidateWordOfEntry]

/-- Run both stages of `A` against lazy fair-coin `memoize (simWordReply F msgLen n d)` on a
simulated public key and challenge ciphertext `(ct*, r*, s*)`, returning the final query cache. -/
private noncomputable def signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (uWord yBWord : List Bool) (sStar rStar : ℕ) (ctStar : List Bool) :
    ProbComp (List ((SigncryptOp × List Bool) × List Bool)) := do
  let bc ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.choose n ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩)).run []
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.guess ⟨n, ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩,
      ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)).run bc.2

/-- Explicit word-level CDH adversary reducing from outsider one-time ROM IND-CPA of Zheng
signcryption (`SDSS1` or `SDSS2`) over a `DecodablePrimeOrderGroupFamily`. -/
noncomputable def signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) : F.Desc × List Bool × List Bool → ProbComp (List Bool)
  | (d, uWord, yBWord) => do
    let sStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let rStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let ctStar ← BitString.sampleList (msgLen n)
    let cache₂ ← signcryptTwoStageSim F.toPrimeOrderGroupFamily v msgLen A n d uWord yBWord
      sStar rStar ctStar
    let idx ← ProbComp.sampleModIndex (n + cache₂.length) cache₂.length
    return candidateWordOfEntry F d (cache₂.getD idx ((SigncryptOp.kdf, []), []))

/-- Typed CDH adversary wrapper obtained via `F.wordToTypedCDHAdversary`. -/
noncomputable def signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.CDHAdversary :=
  F.wordToTypedCDHAdversary (signcryptToWordCDHAdversary F v msgLen A)

/-! #### Modular strict-PPT certificates for `signcryptToCDHAdversary` -/

private abbrev SimCache : Type := List ((SigncryptOp × List Bool) × List Bool)

private abbrev encSimOp : SigncryptOp × List Bool ↪ List Bool :=
  encProd (encFinEnum SigncryptOp) encBits

private abbrev encSimCache : SimCache ↪ List Bool :=
  encMemoCache encSimOp encBits

private theorem isPPTOn_simWordReply (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {req : γ → SigncryptOp × List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hreq : ComputableInPolyTime req enc encSimOp) :
    IsPPTOn enc encBits (fun a => simWordReply F msgLen (n a) (d a) (req a)) := by
  have hcond : IsPPTOn enc encBits
      (fun a => if (req a).1 == .kdf then BitString.sampleList (msgLen (n a))
        else encNat <$> F.sampleExp (n a) (d a)) := by
    realize_ppt
  exact hcond.congr fun a => by cases h : (req a).1 <;> simp [simWordReply, h]

private theorem simWordReply_length_le (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool)
    {w : List Bool} (hw : w ∈ (ProbComp.eval (simWordReply F msgLen n d req)).support) :
    w.length ≤ msgLen n + (encNat (F.order d)).length := by
  cases h : req.1
  · simp only [simWordReply, h, BitString.eval_sampleList] at hw
    rw [BitString.length_of_mem_support_uniformList hw]
    exact Nat.le_add_right _ _
  · simp only [simWordReply, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact (length_encNat_mono (F.lt_order_of_mem_support_sampleExp hr).le).trans
      (Nat.le_add_left _ _)

private theorem isPPTOn_simCacheHandler (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {Caller : Type} {encC : Caller ↪ List Bool} {n : Caller → ℕ} {d : Caller → F.Desc}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    IsPPTOn (encHandlerCall encC (encFinEnum SigncryptOp) encSimCache)
      (encProd encBits encSimCache)
      (fun ⟨c, req, cache⟩ => memoize (simWordReply F msgLen (n c) (d c)) req cache) :=
  IsPPTOn.memoize
    (compute := fun (x : Caller × (SigncryptOp × List Bool) × SimCache) _ =>
      simWordReply F msgLen (n x.1) (d x.1) x.2.1)
    (isPPTOn_simWordReply F hmsgLen (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (by realize_ppt) (by realize_ppt)

private theorem simCache_preserve (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    {Caller : Type} {encC : Caller ↪ List Bool} (n : Caller → ℕ) (d : Caller → F.Desc)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    ∃ (growth : Caller → List Bool → ℕ),
      PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => growth p.1 p.2) ∧
      ∀ c req cache,
        (∀ e ∈ cache, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) →
        ∀ res ∈ (ProbComp.eval (memoize (simWordReply F msgLen (n c) (d c)) req cache)).support,
          (∀ e ∈ res.2, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) ∧
          (encSimCache res.2).length ≤ (encSimCache cache).length + growth c req.2 := by
  let growth (c : Caller) (w : List Bool) : ℕ :=
    4 * (2 * 8 + w.length + 1) + 2 * (msgLen (n c) + (encNat (F.order (d c))).length) + 3
  have hg : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
      (fun p => growth p.1 p.2) := by
    have hmPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => msgLen (n p.1)) :=
      (by realize_ppt : ComputableInPolyTime (fun p : Caller × List Bool => msgLen (n p.1))
        (encProd encC encBits) encUnary).polyBounded
    have hordPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => (encNat (F.order (d p.1))).length) :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : Caller × List Bool => (encNat (F.order (d p.1))).length)
        (encProd encC encBits) encUnary).polyBounded
    growth_poly
  refine ⟨growth, hg, fun c req cache hinv res hres => ?_⟩
  have hcall := memoize_call_size_le encSimOp encBits
    (fun r => ProbComp.eval (simWordReply F msgLen (n c) (d c) r)) req cache
    (msgLen (n c) + (encNat (F.order (d c))).length) hinv
    (fun _ hw => simWordReply_length_le F msgLen (n c) (d c) req hw)
    res (by simpa only [ProbComp.eval_memoize] using hres)
  have hopLen : (encFinEnum SigncryptOp req.1).length ≤ 8 := by cases req.1 <;> decide
  have hreqLen : (encSimOp req).length ≤ 2 * 8 + req.2.length + 1 := by enc_len [encSimOp]
  refine ⟨hcall.2.1, hcall.2.2.trans ?_⟩
  dsimp only [growth, encSimCache]
  omega

private theorem isPPTOn_runSimStage (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {Caller In Out : Type} {encC : Caller ↪ List Bool} {encIn : In ↪ List Bool}
    {encOut : Out ↪ List Bool} {n : Caller → ℕ} {d : Caller → F.Desc}
    {prepare : Caller → In} {init : Caller → SimCache}
    {prog : In → FunctionOracleComp SigncryptOp Out}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc)
    (hprep : ComputableInPolyTime prepare encC encIn)
    (hinit : ComputableInPolyTime init encC encSimCache)
    (hinv : ∀ a, ∀ e ∈ init a, e.2.length ≤ msgLen (n a) + (encNat (F.order (d a))).length)
    (hprog : IsOraclePPTOn encIn encOut prog) :
    IsPPTOn encC (encProd encOut encSimCache)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen (n a) (d a))))
        (prog (prepare a))).run (init a)) := by
  obtain ⟨growth, hg, hpres⟩ := simCache_preserve F msgLen n d hmsgLen hn hd
  exact (hprog.run_interpret_preprocess_of_bounded_growth
    (prepare := prepare) (handler := fun a => memoize (simWordReply F msgLen (n a) (d a)))
    (operationEncoding := encFinEnum SigncryptOp) (stateEncoding := encSimCache)
    hprep (isPPTOn_simCacheHandler F hmsgLen hn hd) hinit
    (fun a cache => ∀ e ∈ cache, e.2.length ≤ msgLen (n a) + (encNat (F.order (d a))).length)
    hinv hg hpres).congr fun _ => rfl

private abbrev SimCoins : Type := ℕ × ℕ × List Bool

private abbrev encSimCoins : SimCoins ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private abbrev SimCDHIn (F : PrimeOrderGroupFamily) : Type :=
  (ℕ × F.Desc × List Bool × List Bool) × SimCoins

private noncomputable def twoStageChooseStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (p : SimCDHIn F) :
    ProbComp (SigncryptChoice × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.choose p.1.1 ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩)).run []

private noncomputable def twoStageGuessStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (p : SimCDHIn F)
    (bc : SigncryptChoice × SimCache) : ProbComp SimCache :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.guess ⟨p.1.1, ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩, ⟨p.2.2.2, p.2.2.1, p.2.1⟩, bc.1.state⟩)).run
    (bc.2.filter fun e => decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length))

private theorem eval_twoStageStep_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (p : SimCDHIn F) :
    ProbComp.eval (twoStageChooseStep F v msgLen A p >>= twoStageGuessStep F v msgLen A p) =
      ProbComp.eval (signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2.1 p.2.2.2) := by
  let M := msgLen p.1.1 + (encNat (F.order p.1.2.1)).length
  let pks : SigncryptPublicKeys F :=
    ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1, p.1.2.2.2⟩
  rw [twoStageChooseStep, signcryptTwoStageSim, ProbComp.eval_bind, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hmem => ?_
  have hrun : (choice, cache₁) ∈ (ProbOracleComp.runWith
      (memoize fun r => ProbComp.eval (simWordReply F msgLen p.1.1 p.1.2.1 r))
      (A.choose p.1.1 pks) []).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hmem
  have hlen : ∀ e ∈ cache₁, e.2.length ≤ M :=
    ProbOracleComp.runWith_invariant (memoize _) (fun c => ∀ e ∈ c, e.2.length ≤ M)
      (fun req c hc _ _ ha => (RandomOracle.memoize_invariant _ (fun _ w => w.length ≤ M)
        req c hc (fun _ hw => simWordReply_length_le _ _ _ _ _ hw) _ ha).2)
      _ [] (fun _ h => absurd h List.not_mem_nil) choice cache₁ hrun
  dsimp only [twoStageGuessStep]
  rw [List.filter_eq_self.mpr fun e he => decide_eq_true (hlen e he)]

private theorem isPPTOn_signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) (hA : A.IsPPT) :
    IsPPTOn (encProd F.encWordCDHInput encSimCoins) encSimCache
      (fun p : SimCDHIn F =>
        signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2.1 p.2.2.2) := by
  have h1 : IsPPTOn (encProd F.encWordCDHInput encSimCoins)
      (encProd encSigncryptChoice encSimCache) (twoStageChooseStep F v msgLen A) :=
    isPPTOn_runSimStage F hmsgLen (Caller := SimCDHIn F) (n := (·.1.1)) (d := (·.1.2.1))
      (prepare := fun p => (p.1.1, ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
        p.1.2.2.2⟩))
      (init := fun _ => []) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.const []) (fun _ _ h => absurd h List.not_mem_nil) hA.1
  have h2 : IsPPTOn
      (encProd (encProd F.encWordCDHInput encSimCoins) (encProd encSigncryptChoice encSimCache))
      encSimCache (fun q => twoStageGuessStep F v msgLen A q.1 q.2) :=
    ((isPPTOn_runSimStage F hmsgLen (Caller := SimCDHIn F × SigncryptChoice × SimCache)
      (n := (·.1.1.1)) (d := (·.1.1.2.1))
      (prepare := fun q => ⟨q.1.1.1, ⟨q.1.1.2.1,
        simPubKeyWord F v q.1.1.2.1 q.1.1.2.2.1 q.1.2.1 q.1.2.2.1, q.1.1.2.2.2⟩,
        ⟨q.1.2.2.2, q.1.2.2.1, q.1.2.1⟩, q.2.1.state⟩)
      (init := fun q => q.2.2.filter fun e =>
        decide (e.2.length ≤ msgLen q.1.1.1 + (encNat (F.order q.1.1.2.1)).length))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun _ _ he => of_decide_eq_true (List.mem_filter.mp he).2)
      hA.2).map (ComputableInPolyTime.snd _ _)).congr fun _ => rfl
  exact (h1.bind_with h2).congr (eval_twoStageStep_eq F v msgLen A)

/-- `signcryptToWordCDHAdversary` is a uniform strict-PPT word-level CDH adversary whenever
`msgLen` is computable in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => signcryptToWordCDHAdversary F v msgLen A x.1 x.2) := by
  have htwo := isPPTOn_signcryptTwoStageSim F.toPrimeOrderGroupFamily v hmsgLen hA
  unfold signcryptToWordCDHAdversary
  realize_ppt

/-- `signcryptToCDHAdversary` is a uniform strict-PPT CDH adversary whenever `msgLen` is computable
in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    PrimeOrderGroupFamily.CDHAdversary.IsPPT (signcryptToCDHAdversary F v msgLen A) :=
  F.isPPT_wordToTypedCDHAdversary (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)

/-! ### 3. Algebraic key simulation and concrete CDH reduction bound -/

private def signcryptScalarZMod (v : Variant) {q : ℕ} (k r xA : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => k * (r + xA)⁻¹
  | .sdss2 => k * (1 + xA * r)⁻¹

private theorem signcryptScalar_eq_zmod_val (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (k r xA : ℕ) :
    signcryptScalar F v d k r xA =
      (signcryptScalarZMod v (k : ZMod (F.order d)) (r : ZMod (F.order d))
        (xA : ZMod (F.order d))).val := by
  have hcast := congrArg ZMod.val (signcryptScalar_cast_eq F v d k r xA)
  rw [ZMod.val_natCast_of_lt (signcryptScalar_lt F v d k r xA)] at hcast
  exact hcast

private def simZModSecret (v : Variant) {q : ℕ} (a s r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => s⁻¹ * a - r
  | .sdss2 => r⁻¹ * (s⁻¹ * a - 1)

private theorem simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a s r : ZMod (F.order d)) (hs : s ≠ 0) (hr : v = .sdss1 ∨ r ≠ 0) :
    simPubKeyWord F v d (F.encode d (a • F.generator d)) s.val r.val =
      F.encode d (simZModSecret v a s r • F.generator d) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let invOf : ∀ x : ZMod (F.order d), x ≠ 0 →
      ((BinaryGcd.modInv x.val (F.order d) : ℕ) : ZMod (F.order d)) = x⁻¹ := fun x hx => by
    have hxPos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h =>
      hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    simpa [ZMod.natCast_zmod_val] using
      BinaryGcd.natCast_modInv_eq_inv_of_prime hPrime.out hxPos (ZMod.val_lt x)
  have hsInv := invOf s hs
  cases v
  · simp only [simPubKeyWord, Nat.mod_eq_of_lt (ZMod.val_lt s),
      Nat.mod_eq_of_lt (ZMod.val_lt r), F.smul_encode, hsInv, ZMod.natCast_zmod_val,
      F.wordSub_encode, simZModSecret, smul_smul, sub_smul]
  · have hrInv := invOf r (hr.resolve_left (by decide))
    simp only [simPubKeyWord, Nat.mod_eq_of_lt (ZMod.val_lt s),
      Nat.mod_eq_of_lt (ZMod.val_lt r), F.smul_encode, hsInv, hrInv, F.wordSub_encode,
      simZModSecret]
    rw [smul_smul]
    congr 1
    rw [mul_sub, mul_one, sub_smul, smul_sub, smul_smul]

private theorem exists_simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (u : F.Carrier d) (sStar rStar : ℕ) :
    ∃ yA : F.Carrier d, simPubKeyWord F v d (F.encode d u) sStar rStar = F.encode d yA := by
  cases v <;> exact ⟨_, by simp only [simPubKeyWord, F.smul_encode, F.wordSub_encode]; rfl⟩

private def RealGood (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) : Prop :=
  t.2.1 ≠ 0 ∧ match v with
  | .sdss1 => t.2.2 + t.1 ≠ 0
  | .sdss2 => 1 + t.1 * t.2.2 ≠ 0 ∧ t.2.2 ≠ 0

private def realToSim (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (t.2.1, signcryptScalarZMod v t.2.1 t.2.2 t.1, t.2.2)

private def simToReal (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (simZModSecret v t.1 t.2.1 t.2.2, t.1, t.2.2)

private theorem simToReal_realToSim (v : Variant) {q : ℕ} [Fact q.Prime]
    {t : ZMod q × ZMod q × ZMod q} (ht : RealGood v t) : simToReal v (realToSim v t) = t := by
  rcases t with ⟨α, κ, r⟩
  rcases ht with ⟨hκ, hden⟩
  have hinv (x : ZMod q) : (κ * x⁻¹)⁻¹ * κ = x := by
    rw [mul_inv, inv_inv, mul_assoc, mul_comm _ κ, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  cases v <;> simp only [realToSim, simToReal, signcryptScalarZMod, simZModSecret, hinv]
  · ext <;> ring_nf
  · ext <;> try rfl
    have hr' : r ≠ 0 := hden.2
    rw [add_sub_cancel_left, mul_comm α r, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]

private instance instDecidablePredRealGood (v : Variant) (q : ℕ) :
    DecidablePred (RealGood v (q := q)) := fun t => by
  cases v <;> unfold RealGood <;> infer_instance

private theorem card_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t).card ≤ 3 * q ^ 2 := by
  classical
  have hle {P : ZMod q × ZMod q × ZMod q → Prop} [DecidablePred P]
      (f : ZMod q × ZMod q → ZMod q × ZMod q × ZMod q) (h : ∀ t, P t → ∃ p, f p = t) :
      (Finset.univ.filter P).card ≤ q ^ 2 :=
    (Finset.card_le_card_of_surjOn f fun t ht =>
      let ⟨p, hp⟩ := h t (Finset.mem_filter.mp ht).2
      ⟨p, Finset.mem_univ _, hp⟩).trans (by simp [sq])
  have h1 := hle (P := fun t => t.2.1 = 0) (fun p => (p.1, 0, p.2))
    fun t ht => ⟨(t.1, t.2.2), by ext <;> simp [ht]⟩
  cases v
  · have h2 := hle (P := fun t => t.2.2 + t.1 = 0) (fun p => (p.1, p.2, -p.1))
      fun t ht => ⟨(t.1, t.2.1), by ext <;> simp [eq_neg_of_add_eq_zero_left ht]⟩
    have h12 := Finset.card_filter_le_add Finset.univ
      (r := fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood .sdss1 t)
      (p := fun t => t.2.1 = 0) (q := fun t => t.2.2 + t.1 = 0) fun t _ ht => by
        unfold RealGood at ht
        tauto
    omega
  · have h2 := hle (P := fun t => 1 + t.1 * t.2.2 = 0) (fun p => (-p.2⁻¹, p.1, p.2)) fun t ht => by
      have ht2 : t.2.2 ≠ 0 := fun h0 => by simp [h0] at ht
      have ht1 : t.1 = -t.2.2⁻¹ := mul_right_cancel₀ ht2
        ((eq_neg_of_add_eq_zero_right ht).trans (by rw [neg_mul, inv_mul_cancel₀ ht2]))
      exact ⟨(t.2.1, t.2.2), by ext <;> simp [ht1]⟩
    have h3 := hle (P := fun t => t.2.2 = 0) (fun p => (p.1, p.2, 0))
      fun t ht => ⟨(t.1, t.2.1), by ext <;> simp [ht]⟩
    have h23 := Finset.card_filter_le_add Finset.univ
      (r := fun t : ZMod q × ZMod q × ZMod q => 1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0)
      (p := fun t => 1 + t.1 * t.2.2 = 0) (q := fun t => t.2.2 = 0) fun _ _ h => h
    have h123 := Finset.card_filter_le_add Finset.univ
      (r := fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood .sdss2 t)
      (p := fun t => t.2.1 = 0) (q := fun t => 1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0) fun t _ ht => by
        unfold RealGood at ht
        tauto
    omega

private theorem uniform_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).toOuterMeasure {t | ¬ RealGood v t} ≤
      (3 : ℝ≥0∞) / q := by
  refine PMF.toOuterMeasure_uniformOfFintype_le_div (A := 3) (B := q) (Fact.out : q.Prime).pos ?_
  simpa only [Fintype.card_prod, ZMod.card] using
    (Nat.mul_le_mul_left q (card_not_realGood_le v q)).trans_eq (by ring)

private def realTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (t.1 • F.generator d, β • F.generator d, (t.2.1 * β) • F.generator d,
    (signcryptScalarZMod v t.2.1 t.2.2 t.1).val, t.2.2.val)

private def simTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (simZModSecret v t.1 t.2.1 t.2.2 • F.generator d, β • F.generator d,
    (t.1 * β) • F.generator d, t.2.1.val, t.2.2.val)

private theorem closeTo_realTuple_simTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (β : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => realTupleOfZMod F v d t β))
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => simTupleOfZMod F v d t β))
      ((3 : ℝ≥0∞) / F.order d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (closeTo_map_uniform_of_bijOn_good (RealGood v) (realToSim v)
    (fun t => realTupleOfZMod F v d t β) (fun t => simTupleOfZMod F v d t β)
    (fun t₁ ht₁ t₂ ht₂ heq => by
      simpa [simToReal_realToSim v ht₁, simToReal_realToSim v ht₂] using
        congrArg (simToReal v) heq)
    fun t ht => ?_).mono
      (uniform_not_realGood_le v (F.order d))
  rcases t with ⟨α, κ, r⟩
  have hleft : simZModSecret v κ (signcryptScalarZMod v κ r α) r = α := by
    have h := congrArg Prod.fst (simToReal_realToSim v ht)
    simpa [realToSim, simToReal] using h
  simp only [realTupleOfZMod, simTupleOfZMod, realToSim, hleft]

/-! #### Lazy ROM closeness and `IdenticalUntilBad` cache-hit reduction -/

private abbrev ROCache : Type :=
  RandomOracle.Cache (fun _ : SigncryptOp × List Bool => List Bool)

private def CacheHitK (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) : Prop :=
  (c (.kdf, F.encode d K)).isSome ∨
    ∃ m, (c (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩)).isSome

private theorem cache_eq_none_of_not_cacheHitK {F : PrimeOrderGroupFamily} {d : F.Desc}
    {K : F.Carrier d} {c : ROCache} (hmiss : ¬ CacheHitK F d K c) :
    c (.kdf, F.encode d K) = none ∧
      ∀ m, c (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩) = none :=
  ⟨by cases h : c _ <;> simp_all [CacheHitK], fun m => by cases h : c _ <;> simp_all [CacheHitK]⟩

private theorem cacheHitK_update_mono (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) (req : SigncryptOp × List Bool) (v : List Bool) (hc : CacheHitK F d K c) :
    CacheHitK F d K (Function.update c req (some v)) := by
  have hupd (q : SigncryptOp × List Bool) (hq : (c q).isSome) :
      (Function.update c req (some v) q).isSome := by
    by_cases h : q = req <;> simp [h, hq]
  exact hc.imp (hupd _) fun ⟨m, hm⟩ => ⟨m, hupd _ hm⟩

private theorem cacheHitK_of_mem_support_answer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) (c c' : ROCache) (res : List Bool)
    (hres : (res, c') ∈ (RandomOracle.answer dist req c).support) (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  cases hcur : c req with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hcur, PMF.mem_support_map_iff] at hres
    obtain ⟨v, _, h⟩ := hres
    exact (Prod.mk.inj h).2 ▸ cacheHitK_update_mono F d K c req v hc
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hcur, PMF.mem_support_pure_iff] at hres
    exact (Prod.mk.inj hres).2 ▸ hc

private theorem cacheHitK_runWith_answer_mono (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : FunctionOracleComp SigncryptOp α) (c c' : ROCache) (a : α)
    (hmem : (a, c') ∈ (ProbOracleComp.runWith (RandomOracle.answer dist) prog c).support)
    (hc : CacheHitK F d K c) :
    CacheHitK F d K c' :=
  ProbOracleComp.runWith_invariant (RandomOracle.answer dist) (CacheHitK F d K)
    (fun req s hs x s' hq => cacheHitK_of_mem_support_answer F d K dist req s s' x hq hs)
    prog c hc a c' hmem

private theorem closeTo_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) :
    CloseTo (ProbComp.eval (simWordReply F msgLen n d req)) (romDist F msgLen n d req)
      (1 / 2 ^ n) := by
  rcases req with ⟨_ | _, word⟩
  · simp only [simWordReply, BitString.eval_sampleList, romDist]
    exact (CloseTo.refl _).mono zero_le
  · simp only [simWordReply, ProbComp.eval_map, romDist]
    have hEq : (ProbComp.eval (F.sampleExp n d)).map encNat =
        ((ProbComp.eval (F.sampleExp n d)).map (fun k : ℕ => (k : ZMod (F.order d)))).map
          (fun r : ZMod (F.order d) => encNat r.val) := by
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun k hk => ?_
      simp [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hk)]
    rw [hEq]
    exact ((F.closeTo_uniform_sampleExp n d).symm.map _).mono (by simp)

private theorem closeTo_answer_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) (c : ROCache) :
    CloseTo (RandomOracle.answer (fun r => ProbComp.eval (simWordReply F msgLen n d r)) req c)
      (RandomOracle.answer (romDist F msgLen n d) req c) (1 / 2 ^ n) := by
  cases hc : c req with
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc]
    exact (closeTo_simWordReply_romDist F msgLen n d req).map _

private noncomputable def seedCache (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (c : ROCache) : ROCache :=
  Function.update (Function.update c kKey (some pad)) hKey (some rEnc)

private noncomputable def seededDist (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool)) :
    SigncryptOp × List Bool → PMF (List Bool) :=
  Function.update (Function.update dist hKey (PMF.pure rEnc)) kKey (PMF.pure pad)

private theorem runWith_seedCache_eq_seededDist (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : FunctionOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none) (hcH : c hKey = none) :
    (ProbOracleComp.runWith (RandomOracle.answer dist) prog
        (seedCache kKey hKey pad rEnc c)).map Prod.fst =
      (ProbOracleComp.runWith (RandomOracle.answer (seededDist kKey hKey pad rEnc dist))
        prog c).map Prod.fst := by
  rw [seedCache,
    RandomOracle.runWith_answer_update_map_fst dist prog hKey rEnc _
      (by rwa [Function.update_of_ne hne.symm]),
    RandomOracle.runWith_answer_update_map_fst _ prog kKey pad c hcK, seededDist]

private theorem identicalUntilBad_seededDist (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) :
    ProbOracleComp.IdenticalUntilBad
      (RandomOracle.answer (seededDist (.kdf, F.encode d K)
        (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist))
      (RandomOracle.answer dist) (CacheHitK F d K) := by
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨fun req s hs a s' hs' => ?_,
    fun req s hs x hx => cacheHitK_of_mem_support_answer F d K _ req s x.2 x.1 hx hs,
    fun req s hs x hx => cacheHitK_of_mem_support_answer F d K _ req s x.2 x.1 hx hs⟩
  have hzero (d' : SigncryptOp × List Bool → PMF (List Bool))
      (hhit : ∀ v, CacheHitK F d K (Function.update s req (some v))) (hnone : s req = none) :
      RandomOracle.answer d' req s (a, s') = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.mem_support_map_iff] at hmem
    obtain ⟨v, _, h⟩ := hmem
    exact hs' ((Prod.mk.inj h).2 ▸ hhit v)
  obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hs
  by_cases hqk : req = (.kdf, F.encode d K)
  · subst hqk
    rw [hzero _ (fun _ => Or.inl (by simp)) hcK, hzero _ (fun _ => Or.inl (by simp)) hcK]
  · by_cases hqh : req = (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
    · subst hqh
      rw [hzero _ (fun _ => Or.inr ⟨mBit, by simp⟩) (hcH mBit),
        hzero _ (fun _ => Or.inr ⟨mBit, by simp⟩) (hcH mBit)]
    · simp only [RandomOracle.answer, seededDist, Function.update_of_ne hqk,
        Function.update_of_ne hqh]

/-! #### Challenge oracle evaluation, game hops, and CDH extraction -/

private theorem runWith_signcryptOracleWithNonce_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (α β κ : ZMod (F.order d))
    (mBit : List Bool) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (signcryptOracleWithNonce F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit κ.val)
        cache₁ =
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun r =>
          ({ ct := BitString.listXor (msgLen n) [mBit, pad], r := r.val,
              s := (signcryptScalarZMod v κ r α).val },
            seedCache (.kdf, F.encode d ((κ * β) • F.generator d))
              (.hash, encSigncryptHashQuery ⟨F.encode d ((κ * β) • F.generator d), mBit⟩)
              pad (encNat r.val) cache₁) := by
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  have hshared : F.smul (d, κ.val, F.encode d (β • F.generator d)) = F.encode d K := by
    rw [F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hmiss
  have hne : hKey ≠ kKey := by simp [kKey, hKey]
  rw [signcryptOracleWithNonce]
  simp only [hshared, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  rw [RandomOracle.answer_of_none _ _ _ hcK]
  simp only [romDist, BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  have hcH' : Function.update cache₁ kKey (some pad) hKey = none := by
    rw [Function.update_of_ne hne]
    exact hcH mBit
  dsimp only [Function.comp_def, Prod.map, id_eq]
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hpad).le]
  dsimp only [hKey] at hcH'
  rw [RandomOracle.answer_of_none _ _ _ hcH']
  simp only [romDist, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [List.take_of_length_le (Turing.MultiTapeTM.length_encNat_mono (ZMod.val_lt r).le),
    ofBits_encNat, signcryptWithCoinsDet.eq_1, Nat.mod_eq_of_lt (ZMod.val_lt r),
    signcryptScalar_eq_zmod_val]
  simp only [ZMod.natCast_zmod_val, seedCache, kKey, K, Function.comp_def]

private noncomputable def signcryptROMGameD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
  let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
  let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModAfterK (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) : Game := do
  let yAWord := F.encode d (α • F.generator d)
  let yBWord := F.encode d (β • F.generator d)
  let pks : SigncryptPublicKeys F := ⟨d, yAWord, yBWord⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleWithNonce F v msgLen n d yBWord α.val mBit κ.val) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  realZModAfterK F v msgLen A bit n d α β κ

private noncomputable def unmaskedChooseDist (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × SigncryptChoice × ROCache) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
        let pks : SigncryptPublicKeys F :=
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.choose n pks) (fun _ => none)).map fun ⟨ch, c₁⟩ => (α, β, κ, ch, c₁)

private noncomputable def unmaskedRunAfterChoice (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α κ r : ZMod (F.order d)) (ctStar : List Bool) (pks : SigncryptPublicKeys F)
    (choice : SigncryptChoice) (cache₁ : ROCache) : PMF (Bool × ROCache) :=
  let cStar : SigncryptCiphertext :=
    ⟨ctStar, r.val, (signcryptScalarZMod v κ r α).val⟩
  ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (A.guess ⟨n, pks, cStar, choice.state⟩) cache₁

private noncomputable def unmaskedRunWithPost (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (post : ZMod (F.order d) → ZMod (F.order d) → Bool × ROCache → Bool) : Game :=
  (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
            choice cache₁).map (post β κ)
    else PMF.pure false

private noncomputable def unmaskedZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d fun _ _ res => res.1

open Classical in
private noncomputable def unmaskedCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d fun β κ res =>
    decide (@CacheHitK F d ((κ * β) • F.generator d) res.2)

private theorem advantage_signcryptROMGameD_realZModD_le (F : PrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool)
    (n : ℕ) (d : F.Desc) :
    Game.advantage (signcryptROMGameD F v msgLen A bit n d)
      (realZModD F v msgLen A bit n d) ≤ (3 : ℝ≥0) / 2 ^ n := by
  let body : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game :=
    realZModAfterK F v msgLen A bit n d
  have hreal : signcryptROMGameD F v msgLen A bit n d =
      (ProbComp.eval (F.sampleExp n d)).bind fun xA =>
        (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
          (ProbComp.eval (F.sampleExp n d)).bind fun k =>
            body (xA : ZMod (F.order d)) (xB : ZMod (F.order d)) (k : ZMod (F.order d)) := by
    simp only [signcryptROMGameD, signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun xA hxA =>
      PMF.bind_congr_on_support _ _ _ fun xB hxB => ?_
    simp only [F.smul_encode, body, realZModAfterK, pmf_norm]
    conv_rhs => rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
    by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hval, and_self, ↓reduceIte, signcryptOracleProb]
      rw [ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.run_interpret_sample,
        pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      simp [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hxA),
        ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hk)]
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
      simp [PMF.bind_const]
  rw [hreal]
  simpa only [realZModD, body, PMF.monad_bind_eq_bind] using
    F.advantage_bind_sampleExp_triple_le n d body

private theorem unmaskedRun_eq_pad_xor (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α κ : ZMod (F.order d)) (mBit : List Bool)
    (pks : SigncryptPublicKeys F) (choice : SigncryptChoice) (cache₁ : ROCache)
    {β : Type} (f : Bool × ROCache → β) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).map f) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun pad =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r
            (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁).map f) := by
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hxor : PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
      (BitString.uniformList (msgLen n)) = BitString.uniformList (msgLen n) :=
    (PMF.map_congr_on_support _ _ _ fun pad _ => BitString.listXor_pair_comm _ _ _).trans
      (BitString.uniformList_map_listXor (msgLen n) mBit)
  conv_lhs => rw [← hxor, PMF.bind_map]
  rfl

open Classical in
private theorem realGuessHitBound_pt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (prog : FunctionOracleComp SigncryptOp Bool) (cache₁ : ROCache) :
    let seeded := (ProbOracleComp.runWith (RandomOracle.answer (seededDist (.kdf, F.encode d K)
      (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist)) prog cache₁).map
        Prod.fst
    let unmasked := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).map Prod.fst
    let hit := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).map
      fun x => decide (@CacheHitK F d K x.2)
    seeded true ≤ unmasked true + hit true ∧ unmasked true ≤ seeded true + hit true := by
  have hub := identicalUntilBad_seededDist F d K mBit pad rEnc dist
  have hhit := (PMF.map_decide_apply_true
    (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁)
    (fun x => CacheHitK F d K x.2)).symm
  refine ⟨?_, ?_⟩
  · simpa only [PMF.bind_pure_comp, hub.bad_eq prog cache₁, hhit] using
      hub.bind_apply_le prog cache₁ (PMF.pure ∘ Prod.fst) true
  · simpa only [PMF.bind_pure_comp, hhit] using
      hub.symm.bind_apply_le prog cache₁ (PMF.pure ∘ Prod.fst) true

open Classical in
private theorem realGuessHitBound_of_miss (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (mBit : List Bool)
    (choice : SigncryptChoice) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    let pks : SigncryptPublicKeys F :=
      ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
    let dist := romDist F msgLen n d
    let realG : Game :=
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleWithNonce F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
        cache₁).bind fun ⟨cStar, cache₂⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).map Prod.fst
    let unmaskedG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).map Prod.fst
    let hitG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).map
            fun x => decide (@CacheHitK F d ((κ * β) • F.generator d) x.2)
    realG true ≤ unmaskedG true + hitG true ∧ unmaskedG true ≤ realG true + hitG true := by
  classical
  intro pks dist realG unmaskedG hitG
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hmiss
  have hreal : realG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (ProbOracleComp.runWith (RandomOracle.answer (seededDist kKey hKey pad (encNat r.val) dist))
          (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
            (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁).map Prod.fst := by
    dsimp [realG, pks]
    rw [runWith_signcryptOracleWithNonce_eq F v msgLen n d α β κ mBit cache₁ hmiss]
    simp only [pmf_norm]
    rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
    exact PMF.bind_congr_on_support _ _ _ fun r _ =>
      PMF.bind_congr_on_support _ _ _ fun pad _ =>
        runWith_seedCache_eq_seededDist kKey hKey (by simp [kKey, hKey]) pad (encNat r.val) dist
          (A.guess _) cache₁ hcK (hcH mBit)
  dsimp only [unmaskedG, hitG]
  rw [hreal, unmaskedRun_eq_pad_xor F v msgLen A n d α κ mBit pks choice cache₁ Prod.fst,
    unmaskedRun_eq_pad_xor F v msgLen A n d α κ mBit pks choice cache₁
      (fun x => decide (CacheHitK F d K x.2))]
  constructor <;>
  · refine PMF.bind_apply_le_add_on_support _ true fun r _ =>
      PMF.bind_apply_le_add_on_support _ true fun pad _ => ?_
    have hpt := realGuessHitBound_pt F d K mBit pad (encNat r.val) dist
      (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
        (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁
    first | exact hpt.1 | exact hpt.2

open Classical in
private theorem unmaskedHitAfterChoice_eq_one (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (choice : SigncryptChoice) (cache₁ : ROCache)
    (hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun ctStar =>
        (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          choice cache₁).map fun x =>
            decide (@CacheHitK F d ((κ * β) • F.generator d) x.2)) true = 1 := by
  have hinner (r : ZMod (F.order d)) (ctStar : List Bool) :
      (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
        ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
        choice cache₁).map (fun x => decide (@CacheHitK F d ((κ * β) • F.generator d) x.2)) =
        PMF.pure true := by
    rw [← PMF.bind_pure_comp, ← PMF.bind_const _ (PMF.pure true)]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨gb, cache₂⟩ hmem => by
      simp [cacheHitK_runWith_answer_mono F d ((κ * β) • F.generator d)
        (romDist F msgLen n d) (A.guess _) cache₁ cache₂ gb hmem hhit]
  simp only [hinner, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

open Classical in
private theorem advantage_realZModD_unmaskedZModD_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    Game.advantage (realZModD F v msgLen A bit n d) (unmaskedZModD F v msgLen A n d) ≤
      (unmaskedCacheHitD F v msgLen A n d).succProbability := by
  classical
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hμ : realZModD F v msgLen A bit n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          let mBit := if bit then choice.rightMessage else choice.leftMessage
          let pks : SigncryptPublicKeys F :=
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (signcryptOracleWithNonce F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
            cache₁).bind fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
              (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).map Prod.fst
        else PMF.pure false := by
    simp [realZModD, realZModAfterK, unmaskedChooseDist, PMF.map, Function.comp_def,
      PMF.bind_bind, PMF.pure_bind]
  rw [hμ, unmaskedZModD, unmaskedCacheHitD, unmaskedRunWithPost, unmaskedRunWithPost]
  refine Game.advantage_bind_le_succProbability_bind (unmaskedChooseDist F msgLen A n d)
    _ _ _ fun ⟨α, β, κ, choice, cache₁⟩ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    by_cases hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁
    · rw [unmaskedHitAfterChoice_eq_one F v msgLen A n d α β κ choice cache₁ hhit]
      exact ⟨le_trans (PMF.coe_le_one _ _) le_add_self, le_trans (PMF.coe_le_one _ _) le_add_self⟩
    · exact realGuessHitBound_of_miss F v msgLen A n d α β κ
        (if bit then choice.rightMessage else choice.leftMessage) choice cache₁ hhit
  · simp [hval]

private noncomputable def twoStageCache (F : PrimeOrderGroupFamily)
    (A : WordSigncryptAdversary F) (n : ℕ) (pks : SigncryptPublicKeys F)
    (sStar rStar : ℕ) (ctStar : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) : PMF ROCache :=
  (ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)).bind
    fun ⟨choice, cache₁⟩ =>
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd

private def simPks (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) : SigncryptPublicKeys F :=
  ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
    F.encode d (b • F.generator d)⟩

open Classical in
private noncomputable def hitGameOfTuple (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (pks : SigncryptPublicKeys F)
    (K : F.Carrier d) (sStar rStar : ℕ) : Game :=
  (BitString.uniformList (msgLen n)).bind fun ctStar =>
    (twoStageCache F A n pks sStar rStar ctStar (romDist F msgLen n d)).map
      fun cache₂ => decide (@CacheHitK F d K cache₂)

open Classical in
private noncomputable def simIdealCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d
    ⟨d, F.encode d (simZModSecret v a sStar rStar • F.generator d), F.encode d (β • F.generator d)⟩
    ((a * β) • F.generator d) sStar.val rStar.val

open Classical in
private noncomputable def simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d (simPks F v d a β sStar.val rStar.val)
    ((a * β) • F.generator d) sStar.val rStar.val

private noncomputable def simWordExpCacheD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) : PMF SimCache := do
  let sStar ← ProbComp.eval (F.sampleExp n d)
  let rStar ← ProbComp.eval (F.sampleExp n d)
  let ctStar ← BitString.uniformList (msgLen n)
  ProbComp.eval (signcryptTwoStageSim F v msgLen A n d
    (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d)) sStar rStar ctStar)

open Classical in
private noncomputable def simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let cache₂ ← simWordExpCacheD F v msgLen A n d a b
  return decide (@CacheHitK F d ((a * b) • F.generator d) (RandomOracle.ofList cache₂))

private theorem closeTo_apply_true_le {g₁ g₂ : Game} {ε : ℝ≥0∞} (h : CloseTo g₁ g₂ ε) :
    g₁ true ≤ g₂ true + ε := by
  simpa [PMF.toOuterMeasure_apply_singleton] using h {true}

open Classical in
private theorem unmaskedCacheHitD_le_simIdealHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d true ≤
      simIdealCacheHitD F v msgLen A n d true + (3 : ℝ≥0∞) / F.order d := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hstep := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun β _ =>
    (closeTo_realTuple_simTuple F v d β).bind_left fun tup =>
      hitGameOfTuple F msgLen A n d ⟨d, F.encode d tup.1, F.encode d tup.2.1⟩ tup.2.2.1
        tup.2.2.2.1 tup.2.2.2.2
  simp only [PMF.bind_map, Function.comp_def, ← PMF.uniformOfFintype_prod, pmf_norm] at hstep
  refine le_trans ?_ (by simpa only [simIdealCacheHitD, simTupleOfZMod,
    PMF.monad_bind_eq_bind] using closeTo_apply_true_le hstep)
  refine (PMF.bind_apply_mono_on_support (unmaskedChooseDist F msgLen A n d) true
    (g := fun ⟨α, β, κ, choice, cache₁⟩ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
            choice cache₁).map fun res =>
              decide (@CacheHitK F d ((κ * β) • F.generator d) res.2))
    fun _ _ => by
      dsimp only
      split_ifs <;> simp).trans_eq (congrArg (fun p : Game => p true) ?_)
  simp only [unmaskedChooseDist, unmaskedRunAfterChoice, realTupleOfZMod, hitGameOfTuple,
    twoStageCache, pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  peel_binds α β κ r ctStar
  rfl

open Classical in
private theorem card_bad_simPubKey_le (v : Variant) (q : ℕ) [NeZero q] :
    (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0)).card ≤
      2 * q := by
  have h1 : (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0).card ≤ q :=
    (Finset.card_le_card_of_surjOn (fun y : ZMod q => (0, y)) fun p hp =>
      ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩).trans (by simp)
  have h2 : (Finset.univ.filter fun p : ZMod q × ZMod q => p.2 = 0).card ≤ q :=
    (Finset.card_le_card_of_surjOn (fun x : ZMod q => (x, 0)) fun p hp =>
      ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩).trans (by simp)
  exact (Finset.card_filter_le_add Finset.univ
    (r := fun p : ZMod q × ZMod q => p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0))
    (p := fun p => p.1 = 0) (q := fun p => p.2 = 0) fun _ _ h => by tauto).trans
    ((Nat.add_le_add h1 h2).trans_eq (Nat.two_mul q).symm)

open Classical in
private theorem hitGameOfTuple_sim_closeTo_word (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a β : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        hitGameOfTuple F msgLen A n d
          ⟨d, F.encode d (simZModSecret v a p.1 p.2 • F.generator d),
            F.encode d (β • F.generator d)⟩ ((a * β) • F.generator d) p.1.val p.2.val)
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        hitGameOfTuple F msgLen A n d (simPks F v d a β p.1.val p.2.val)
          ((a * β) • F.generator d) p.1.val p.2.val)
      ((2 : ℝ≥0∞) / F.order d) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let bad : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter fun p => p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0)
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
    (fun p => hitGameOfTuple F msgLen A n d
      ⟨d, F.encode d (simZModSecret v a p.1 p.2 • F.generator d), F.encode d (β • F.generator d)⟩
      ((a * β) • F.generator d) p.1.val p.2.val)
    (fun p => hitGameOfTuple F msgLen A n d (simPks F v d a β p.1.val p.2.val)
      ((a * β) • F.generator d) p.1.val p.2.val)
    fun p hp => by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hp
      have hvr : v = .sdss1 ∨ p.2 ≠ 0 := by cases v <;> [exact Or.inl rfl; exact Or.inr (hp.2 rfl)]
      dsimp only [simPks]
      rw [simPubKeyWord_encode F v d a p.1 p.2 hp.1 hvr]
  refine (Game.closeTo_iff_advantage_le.mpr hadv).mono ?_
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqTop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast, Fintype.card_prod, ZMod.card]
  exact (ENNReal.div_le_div_right (b := ((2 * q : ℕ) : ℝ≥0∞))
    (by exact_mod_cast card_bad_simPubKey_le v q) _).trans_eq
    (by
      push_cast
      exact ENNReal.mul_div_mul_right 2 q hq0 hqTop)

open Classical in
private theorem simIdealCacheHitD_le_simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    simIdealCacheHitD F v msgLen A n d true ≤
      simWordZModHitD F v msgLen A n d true + (2 : ℝ≥0∞) / F.order d := by
  refine closeTo_apply_true_le ?_
  simp only [simIdealCacheHitD, simWordZModHitD, PMF.monad_bind_eq_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  peel_binds a β
  simpa only [← PMF.uniformOfFintype_prod, pmf_norm] using
    hitGameOfTuple_sim_closeTo_word F v msgLen A n d a β

private structure SimQueryBounds (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ) : Prop where
  choose_bound : ∀ yA yB : F.Carrier d,
    (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁
  guess_bound : ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
    (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
    sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
    (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
    (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
      ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂

private theorem SimQueryBounds.simPks_choose {F : PrimeOrderGroupFamily} {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F} {n : ℕ} {d : F.Desc} {Q₁ Q₂ : ℕ}
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) (v : Variant) (a b : ZMod (F.order d))
    (sStar rStar : ℕ) :
    (A.choose n (simPks F v d a b sStar rStar)).IsQueryBounded Q₁ := by
  obtain ⟨yA, hyA⟩ := exists_simPubKeyWord_encode F v d (a • F.generator d) sStar rStar
  simpa only [simPks, hyA] using hQ.choose_bound yA (b • F.generator d)

private theorem SimQueryBounds.simPks_guess {F : PrimeOrderGroupFamily} {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F} {n : ℕ} {d : F.Desc} {Q₁ Q₂ : ℕ}
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) (v : Variant) (a b : ZMod (F.order d))
    {sStar rStar : ℕ} {ctStar : List Bool}
    (hsl : sStar < F.order d) (hrl : rStar < F.order d) (hct : ctStar.length = msgLen n)
    (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) (choice : SigncryptChoice)
    (cache₁ : ROCache)
    (hsup : (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
      (A.choose n (simPks F v d a b sStar rStar)) (fun _ => none)).support) :
    (A.guess ⟨n, simPks F v d a b sStar rStar, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded
      Q₂ := by
  obtain ⟨yA, hyA⟩ := exists_simPubKeyWord_encode F v d (a • F.generator d) sStar rStar
  simp only [simPks, hyA] at hsup ⊢
  exact hQ.guess_bound yA (b • F.generator d) sStar rStar ctStar oracle choice cache₁ hsl hrl hct
    hsup

private theorem simTwoStage_eq_runWith (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool) :
    ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
      (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList) =
      twoStageCache F A n (simPks F v d a b sStar rStar) sStar rStar ctStar
        (fun r => ProbComp.eval (simWordReply F msgLen n d r)) := by
  let pks := simPks F v d a b sStar rStar
  rw [signcryptTwoStageSim, ProbComp.eval_bind, PMF.map_bind, twoStageCache]
  have hEv1 := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
    (A.choose n pks) []
  rw [show (fun _ => none) = RandomOracle.ofList ([] : SimCache) from rfl, ← hEv1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
  rw [ProbComp.eval_map, PMF.map_comp]
  simpa [pks, simPks, Function.comp_def, PMF.map_comp] using congrArg (PMF.map Prod.snd)
    (RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
      (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁)

private theorem simTwoStage_closeTo_rom (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) (a b : ZMod (F.order d))
    {sStar rStar : ℕ} {ctStar : List Bool}
    (hsl : sStar < F.order d) (hrl : rStar < F.order d) (hct : ctStar.length = msgLen n) :
    CloseTo
      ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
        (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList)
      (twoStageCache F A n (simPks F v d a b sStar rStar) sStar rStar ctStar
        (romDist F msgLen n d))
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  let pks := simPks F v d a b sStar rStar
  let simDist := fun r => ProbComp.eval (simWordReply F msgLen n d r)
  let mid : PMF ROCache :=
    (ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
      fun ⟨choice, cache₁⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd
  rw [simTwoStage_eq_runWith]
  have hstep := closeTo_answer_simWordReply_romDist F msgLen n d
  have hc1 : CloseTo mid
      (twoStageCache F A n pks sStar rStar ctStar (romDist F msgLen n d))
      ((Q₁ : ℝ≥0∞) / 2 ^ n) :=
    ((ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
      (hQ.simPks_choose v a b sStar rStar) (fun _ => none)).mono (δ := (Q₁ : ℝ≥0∞) / 2 ^ n)
        (by simp [div_eq_mul_inv])).bind_left _
  have hc2 : CloseTo (twoStageCache F A n pks sStar rStar ctStar simDist) mid
      ((Q₂ : ℝ≥0∞) / 2 ^ n) :=
    CloseTo.bind_right _ fun ⟨choice, cache₁⟩ hsup =>
      ((ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
        (hQ.simPks_guess v a b hsl hrl hct _ choice cache₁ hsup) cache₁).mono
          (δ := (Q₂ : ℝ≥0∞) / 2 ^ n) (by simp [div_eq_mul_inv])).map Prod.snd
  refine (hc2.trans hc1).mono (le_of_eq ?_)
  rw [add_comm ((Q₂ : ℝ≥0∞) / _), ← ENNReal.add_div, Nat.cast_add]

open Classical in
private theorem hitGameOfTuple_zmod_closeTo_hitRomFun (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
          hitGameOfTuple F msgLen A n d (simPks F v d a b sStar.val rStar.val)
            ((a * b) • F.generator d) sStar.val rStar.val)
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitGameOfTuple F msgLen A n d (simPks F v d a b sStar rStar)
            ((a * b) • F.generator d) sStar rStar)
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  let k (sStar rStar : ZMod (F.order d)) : Game :=
    hitGameOfTuple F msgLen A n d (simPks F v d a b sStar.val rStar.val)
      ((a * b) • F.generator d) sStar.val rStar.val
  have hadv := F.advantage_bind_sampleExp_pair_le n d k
  rw [PMF.bind_congr_on_support _ _
    (fun sStar => (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
      hitGameOfTuple F msgLen A n d (simPks F v d a b sStar rStar)
        ((a * b) • F.generator d) sStar rStar)
    fun s hs => PMF.bind_congr_on_support _ _ _ fun r hr => by
      dsimp only [k]
      rw [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hs),
        ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hr)]] at hadv
  simpa using (Game.closeTo_iff_advantage_le.mpr hadv).symm

open Classical in
private theorem simWordZModHitD_le_simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) :
    simWordZModHitD F v msgLen A n d true ≤
      simWordExpHitD F v msgLen A n d true + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  refine closeTo_apply_true_le ?_
  dsimp only [simWordZModHitD, simWordExpHitD]
  peel_binds a b
  refine ((hitGameOfTuple_zmod_closeTo_hitRomFun F v msgLen A n d a b).trans
    (δ := ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) ?_).mono (le_of_eq ?_)
  · dsimp only [simWordExpCacheD, hitGameOfTuple]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_bind]
    peel_binds sStar rStar ctStar
    simpa [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind] using
      (simTwoStage_closeTo_rom F v msgLen A n d Q₁ Q₂ hQ a b
        (F.lt_order_of_mem_support_sampleExp sStar_mem)
        (F.lt_order_of_mem_support_sampleExp rStar_mem)
        (BitString.length_of_mem_support_uniformList ctStar_mem)).symm.map
          fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂)
  · rw [add_comm ((2 : ℝ≥0∞) / _), ← ENNReal.add_div]
    push_cast
    rfl

private theorem cacheHitK_lookup_idx {q : SigncryptOp × List Bool} {cache₂ : SimCache}
    (hsome : (RandomOracle.ofList cache₂ q).isSome = true) :
    ∃ idx < cache₂.length, ∃ val, cache₂.getD idx ((.kdf, []), []) = (q, val) := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hsome
  change List.lookup q cache₂ = some val at hval
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hval
  exact ⟨l₁.length, by simp, val, by simp⟩

private theorem cacheHitK_ofList_implies_exists_idx (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (K : F.Carrier d) (cache₂ : SimCache)
    (hhit : CacheHitK F.toPrimeOrderGroupFamily d K (RandomOracle.ofList cache₂)) :
    0 < cache₂.length ∧ ∃ idx < cache₂.length,
      candidateWordOfEntry F d (cache₂.getD idx ((.kdf, []), [])) = F.encode d K := by
  rcases hhit with hk | ⟨m, hh⟩
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hk
    have helem : F.isElem (d, F.encode d K) = true :=
      (F.isElem_eq_true_iff d (F.encode d K)).mpr ⟨K, rfl⟩
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    rw [hget]
    simp [candidateWordOfEntry, helem]
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hh
    have hish : isHashQuery F d (encSigncryptHashQuery ⟨F.encode d K, m⟩) = true := by
      rw [isHashQuery_eq_isSome_decode, decodeHashQuery_eq_some_iff.mpr rfl, Option.isSome_some]
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    rw [hget]
    dsimp only [candidateWordOfEntry]
    rw [hish]
    simp

private theorem simWordExpCacheD_length_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F v msgLen A n d a b).support) :
    c₂.length ≤ Q₁ + Q₂ := by
  supp_cases hc₂ [simWordExpCacheD, signcryptTwoStageSim] with
    ⟨sStar, hs, rStar, hr, ctStar, hct, ⟨choice, c₁⟩, hbc, gRes, hc2, rfl⟩
  let pks := simPks F v d a b sStar rStar
  have hstep {α : Type} (prog : FunctionOracleComp SigncryptOp α) (Q : ℕ)
      (hQb : prog.IsQueryBounded Q) (init : SimCache) {res : α × SimCache}
      (hmem : res ∈ (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m)) (memoize (simWordReply F msgLen n d)))
        prog).run init)).support) : res.2.length ≤ init.length + Q :=
    (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q 0 hQb
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) init res.2 res.1
      (by simpa only [ProbOracleComp.eval_run_interpret_eq_runWith,
        ProbComp.eval_memoize] using hmem)).1
  have hc1Len : c₁.length ≤ Q₁ := by
    simpa using hstep (A.choose n pks) Q₁ (hQ.simPks_choose v a b sStar rStar) [] hbc
  have hsup : (choice, RandomOracle.ofList c₁) ∈ (ProbOracleComp.runWith
      (RandomOracle.answer fun q => ProbComp.eval (simWordReply F msgLen n d q))
      (A.choose n pks) (fun _ => none)).support := by
    have hEv := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
      (A.choose n pks) []
    rw [show (RandomOracle.ofList ([] : SimCache)) = (fun _ => none) from rfl] at hEv
    rw [← hEv, PMF.mem_support_map_iff]
    exact ⟨(choice, c₁), hbc, rfl⟩
  have hc2Len : gRes.2.length ≤ c₁.length + Q₂ :=
    hstep _ Q₂ (hQ.simPks_guess v a b (F.lt_order_of_mem_support_sampleExp hs)
      (F.lt_order_of_mem_support_sampleExp hr) (BitString.length_of_mem_support_uniformList hct)
      _ choice (RandomOracle.ofList c₁) hsup) c₁ hc2
  omega

open Classical in
private theorem simWordExpHitD_pointwise_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b).support) :
    PMF.pure (decide (@CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂))) true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length)
        c₂.length)).bind fun idx => PMF.pure (decide (candidateWordOfEntry F d
          (c₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d)))) true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  by_cases hhit : @CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂)
  · obtain ⟨hpos, idx, hidx, hcand⟩ := cacheHitK_ofList_implies_exists_idx F d _ c₂ hhit
    have hlen := simWordExpCacheD_length_le F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂
      hQ a b hc₂
    have hnat := ProbComp.one_le_mul_eval_sampleModNat_add (w := n + c₂.length) hidx
    rw [← ProbComp.sampleModIndex_eq_sampleModNat (n + c₂.length) hpos] at hnat
    have hle : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx ≤
        ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length)).bind fun i =>
          PMF.pure (decide (candidateWordOfEntry F d (c₂.getD i ((.kdf, []), [])) =
            F.encode d ((a * b) • F.generator d)))) true := by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ idx)
      rw [hcand]
      simp
    simp only [hhit, decide_true, PMF.pure_apply, ↓reduceIte]
    exact hnat.trans (by gcongr <;> norm_num)
  · simp [hhit, PMF.pure_apply]

open Classical in
private theorem simWordExpHitD_le_cdhWord (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind,
    signcryptToWordCDHAdversary, simWordExpHitD, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, BitString.eval_sampleList, PMF.monad_bind_eq_bind, PMF.bind_bind,
    PMF.bind_apply]
  refine (PMF.tsum_mul_mono_support _ fun a _ =>
    PMF.tsum_mul_mono_support _ fun b _ =>
      PMF.tsum_mul_mono_support _ fun c₂ hc₂ =>
        simWordExpHitD_pointwise_le F v msgLen A n d Q₁ Q₂ hQ a b hc₂).trans_eq ?_
  simp only [Cslib.Probability.PMF.tsum_mul_affine]
  simp only [← PMF.bind_apply, simWordExpCacheD, PMF.monad_bind_eq_bind, PMF.bind_bind]

private theorem advantage_signcryptROMGameD_bit_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((2 * (Q₁ + Q₂) + 5 : ℕ) : ℝ≥0∞) / 2 ^ n + (5 : ℝ≥0∞) / F.order d := by
  have htri := (ENNReal.coe_le_coe.mpr (Game.advantage_triangle
    (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d)
    (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)
    (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d))).trans_eq (ENNReal.coe_add _ _)
  have h1 : ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)) ≤ (3 : ℝ≥0∞) / 2 ^ n := by
    simpa [ENNReal.coe_div (pow_ne_zero n two_ne_zero)] using ENNReal.coe_le_coe.mpr
      (advantage_signcryptROMGameD_realZModD_le F.toPrimeOrderGroupFamily v msgLen A bit n d)
  have h2 : ↑((realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) ≤
      unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true := by
    simpa [Game.coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr
      (advantage_realZModD_unmaskedZModD_le F.toPrimeOrderGroupFamily v msgLen A bit n d)
  have h3 := unmaskedCacheHitD_le_simIdealHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h4 := simIdealCacheHitD_le_simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h5 := simWordZModHitD_le_simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂ hQ
  have h6 := simWordExpHitD_le_cdhWord F v msgLen A n d Q₁ Q₂ hQ
  refine (htri.trans <| add_le_add h1 <| h2.trans <| h3.trans <| add_le_add_left
    (h4.trans <| add_le_add_left (h5.trans <| add_le_add_left h6 _) _) _).trans_eq ?_
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem advantage_signcryptROMGameD_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / F.order d := by
  have htri : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
        (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
        (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) +
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d).advantage
        (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) :=
    (ENNReal.coe_le_coe.mpr (by
      game_trans (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)
        using [le_rfl, le_rfl])).trans_eq (ENNReal.coe_add _ _)
  refine (htri.trans (add_le_add
    (advantage_signcryptROMGameD_bit_le F v msgLen A false n d Q₁ Q₂ hQ)
    (advantage_signcryptROMGameD_bit_le F v msgLen A true n d Q₁ Q₂ hQ))).trans_eq ?_
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- **Step toward signcryption confidentiality (`#5293`, concrete word-level CDH outsider
one-time ROM IND-CPA bound):** for Zheng signcryption (`SDSS1` and `SDSS2`), the distinguishing
advantage against `signcryptROMGame` is bounded by `2 * (Q₁ + Q₂)` times the word-level CDH success
probability of `signcryptToWordCDHAdversary`, plus statistical distance terms in `2 ^ (-n)` and the
expected inverse group order `∑' d, setup n d * (F.order d)⁻¹`. -/
theorem advantage_signcryptROMGame_cdhWord_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n).advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have hbnd := Game.coe_advantage_bind_le_affine_tsum (setup n)
    (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d)
    (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d)
    (err := fun d =>
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true + (10 : ℝ≥0∞) / F.order d)
    (b := ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n)
    (c := 1)
    fun d hd =>
      (advantage_signcryptROMGameD_le F v msgLen A n d Q₁ Q₂ ⟨hQ₁ d hd, hQ₂ d hd⟩).trans_eq
        (by simp only [one_mul]; rw [add_right_comm, add_comm])
  simp only [one_mul, mul_add, mul_left_comm _ (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞),
    mul_left_comm _ (10 : ℝ≥0∞), div_eq_mul_inv, tsum_add, ENNReal.tsum_mul_left,
    PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind, PMF.bind_apply] at hbnd ⊢
  refine hbnd.trans_eq ?_
  push_cast
  ring

/-- **Step toward signcryption confidentiality (`#5293`, concrete outsider one-time ROM IND-CPA
bound):** for Zheng signcryption (`SDSS1` and `SDSS2`), the distinguishing advantage against
`signcryptROMGame` (single-challenge outsider setting with no signcryption or unsigncryption oracle
exposed) is bounded by `2 * (Q₁ + Q₂)` times the CDH success probability of
`signcryptToCDHAdversary`, plus statistical distance terms in `2 ^ (-n)` and the expected inverse
group order `∑' d, setup n d * (F.order d)⁻¹`. -/
theorem advantage_signcryptROMGame_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n).advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        (F.toPrimeOrderGroupFamily.cdhGame setup
          (signcryptToCDHAdversary F v msgLen A) n).succProbability +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have hword_le := ENNReal.coe_le_coe.mpr
    (DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame F setup
      (signcryptToWordCDHAdversary F v msgLen A) n)
  rw [Game.coe_succProbability_ennreal] at hword_le
  refine (advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂).trans ?_
  dsimp only [signcryptToCDHAdversary]
  gcongr

/-! ### 4. Asymptotic one-time ROM IND-CPA security under CDH and DDH -/

/-- Explicit encoded input-length envelope for stage 1 (`A.choose`) of a `WordSigncryptAdversary`
given `(secParam, groupDescLen, groupElemLen)`. -/
@[expose] def signcryptChooseInputLen (n descLen elemLen : ℕ) : ℕ :=
  2 * n + 1 + (2 * descLen + 1 + (2 * elemLen + 1 + elemLen))

/-- Explicit encoded input-length envelope for stage 2 (`A.guess`) of a `WordSigncryptAdversary`
given `(secParam, groupDescLen, groupElemLen, orderLen, msgLen, stateLen)`. -/
@[expose] def signcryptGuessInputLen (n descLen elemLen ordLen msgLen stLen : ℕ) : ℕ :=
  let ctLen := 2 * msgLen + 1 + (2 * ordLen + 1 + ordLen)
  2 * n + 1 + (2 * (2 * descLen + 1 + (2 * elemLen + 1 + elemLen)) + 1 + (2 * ctLen + 1 + stLen))

/-- Bound the encoded length of stage-1 (`A.choose`) inputs `(n, ⟨d, yA, yB⟩)` by
`signcryptChooseInputLen`. -/
theorem length_encChooseInput_le {F : PrimeOrderGroupFamily} {n descLen elemLen : ℕ}
    {d : F.Desc} {yA yB : F.Carrier d}
    (hbD : (F.encDesc d).length ≤ descLen)
    (hbA : (F.encode d yA).length ≤ elemLen)
    (hbB : (F.encode d yB).length ≤ elemLen) :
    ((encProd encUnary (encSigncryptPublicKeys F))
      (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤
      signcryptChooseInputLen n descLen elemLen := by
  enc_len [encSigncryptPublicKeys_apply, signcryptChooseInputLen]

/-- Bound the encoded length of stage-2 (`A.guess`) inputs `⟨n, pks, ⟨ct*, r*, s*⟩, st⟩` by
`signcryptGuessInputLen`. -/
theorem length_encGuessInput_le {F : PrimeOrderGroupFamily}
    {n descLen elemLen ordLen mLen stLen : ℕ} {d : F.Desc} {yA yB : F.Carrier d}
    {rStar sStar : ℕ} {ctStar st : List Bool}
    (hbD : (F.encDesc d).length ≤ descLen)
    (hbA : (F.encode d yA).length ≤ elemLen)
    (hbB : (F.encode d yB).length ≤ elemLen)
    (hbO : (encNat (F.order d)).length ≤ ordLen)
    (hr : rStar ≤ F.order d) (hs : sStar ≤ F.order d)
    (hct : ctStar.length ≤ mLen) (hst : st.length ≤ stLen) :
    (encSigncryptGuessInput F ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
      ⟨ctStar, rStar, sStar⟩, st⟩).length ≤
      signcryptGuessInputLen n descLen elemLen ordLen mLen stLen := by
  have hbR := (length_encNat_mono hr).trans hbO
  have hbS := (length_encNat_mono hs).trans hbO
  enc_len [encSigncryptGuessInput_apply, encSigncryptPublicKeys_apply,
    encSigncryptCiphertext_apply, signcryptGuessInputLen]

/-- Bound `choice.state.length` by any upper bound on `(encSigncryptChoice choice).length`. -/
theorem length_state_le_of_encSigncryptChoice_le {choice : SigncryptChoice} {n : ℕ}
    (h : (encSigncryptChoice choice).length ≤ n) : choice.state.length ≤ n := by
  have h' : (encBits choice.leftMessage).length * 2 + 1 +
      ((encBits choice.rightMessage).length * 2 + 1 + (encBits choice.state).length) ≤ n := by
    simpa [encSigncryptChoice_apply, Cslib.Encoding.length_encProd, Nat.mul_comm] using h
  change _ + (_ + choice.state.length) ≤ n at h'
  omega

private theorem exists_signcryptChoose_input_bound (F : PrimeOrderGroupFamily)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B) :
    ∃ E O L₁ : ℕ → ℕ,
      PolynomiallyBounded E ∧ PolynomiallyBounded O ∧ PolynomiallyBounded L₁ ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ x : F.Carrier d, (F.encode d x).length ≤ E n) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → (encNat (F.order d)).length ≤ O n) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
        ((encProd encUnary (encSigncryptPublicKeys F))
          (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤ L₁ n) := by
  obtain ⟨cE, kE, hE⟩ := F.exists_length_encode_le
  obtain ⟨cO, kO, hO⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  let E : ℕ → ℕ := fun n => cE * (B n + 1) ^ kE
  let O : ℕ → ℕ := fun n => cO * (B n + 1) ^ kO
  let L₁ : ℕ → ℕ := fun n => signcryptChooseInputLen n (B n) (E n)
  have hEBnd (n : ℕ) (d : F.Desc) (hd : (F.encDesc d).length ≤ B n) (x : F.Carrier d) :
      (F.encode d x).length ≤ E n := (hE d x).trans (by dsimp only [E]; gcongr)
  have hOBnd (n : ℕ) (d : F.Desc) (hd : (F.encDesc d).length ≤ B n) :
      (encNat (F.order d)).length ≤ O n := (hO d).trans (by dsimp only [O]; gcongr)
  exact ⟨E, O, L₁, by fun_prop, by fun_prop, by dsimp only [L₁, signcryptChooseInputLen]; fun_prop,
    hEBnd, hOBnd, fun n d hd yA yB =>
      length_encChooseInput_le hd (hEBnd n d hd yA) (hEBnd n d hd yB)⟩

private theorem exists_signcryptGuess_input_bound (F : PrimeOrderGroupFamily)
    {msgLen : ℕ → ℕ} (hmsgLen : PolynomiallyBounded msgLen)
    (A : WordSigncryptAdversary F)
    (hA1 : IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
      (fun x => A.choose x.1 x.2))
    {B E O L₁ : ℕ → ℕ} (hBPoly : PolynomiallyBounded B) (hEPoly : PolynomiallyBounded E)
    (hOPoly : PolynomiallyBounded O) (hL₁Poly : PolynomiallyBounded L₁)
    (hE : ∀ n d, (F.encDesc d).length ≤ B n → ∀ x : F.Carrier d, (F.encode d x).length ≤ E n)
    (hO : ∀ n d, (F.encDesc d).length ≤ B n → (encNat (F.order d)).length ≤ O n)
    (hL₁ : ∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
      ((encProd encUnary (encSigncryptPublicKeys F))
        (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤ L₁ n) :
    ∃ L₂ : ℕ → ℕ, PolynomiallyBounded L₂ ∧
      ∀ n d, (F.encDesc d).length ≤ B n → ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
        (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
        choice cache₁,
        sStar ≤ F.order d → rStar ≤ F.order d → ctStar.length = msgLen n →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
        (encSigncryptGuessInput F ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).length ≤ L₂ n := by
  obtain ⟨cM, kM, hM⟩ := Cslib.polynomiallyBounded_iff_le.mp hmsgLen
  obtain ⟨cS, kS, hS⟩ := hA1.length_le
  let M_len : ℕ → ℕ := fun n => cM * (n + 1) ^ kM
  let S_len : ℕ → ℕ := fun n => cS * (L₁ n + 1) ^ kS
  let L₂ : ℕ → ℕ := fun n => signcryptGuessInputLen n (B n) (E n) (O n) (M_len n) (S_len n)
  refine ⟨L₂, by dsimp only [L₂, signcryptGuessInputLen]; fun_prop,
    fun n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup => ?_⟩
  have hch := hS (n, ⟨d, F.encode d yA, F.encode d yB⟩) _ oracle (fun _ => none) cache₁ choice hsup
  have h1 := hL₁ n d hd yA yB
  have hstate : choice.state.length ≤ S_len n :=
    length_state_le_of_encSigncryptChoice_le (hch.trans (by dsimp only [S_len]; gcongr))
  exact length_encGuessInput_le hd (hE n d hd yA) (hE n d hd yB) (hO n d hd) hr hs
    (hct.le.trans (hM n)) hstate

/-- Extract polynomial stage-1 and stage-2 random-oracle query envelopes `(Q₁, Q₂)` for any
uniform strict oracle-PPT adversary `A` whenever `msgLen` is polynomially bounded and group
descriptions have length at most `B n`. -/
theorem exists_signcryptQueryBounds_of_isPPT (F : PrimeOrderGroupFamily)
    {msgLen : ℕ → ℕ} (hmsgLen : PolynomiallyBounded msgLen)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    {A : WordSigncryptAdversary F} (hA : A.IsPPT) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded (Q₁ n)) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
        (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
        choice cache₁,
        sStar ≤ F.order d → rStar ≤ F.order d → ctStar.length = msgLen n →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
        (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded (Q₂ n)) := by
  obtain ⟨E, O, L₁, hEPoly, hOPoly, hL₁Poly, hE, hO, hL₁⟩ :=
    exists_signcryptChoose_input_bound F hBPoly
  obtain ⟨L₂, hL₂Poly, hL₂⟩ := exists_signcryptGuess_input_bound F
    hmsgLen A hA.1 hBPoly hEPoly hOPoly hL₁Poly hE hO hL₁
  obtain ⟨c₁, d₁, hq₁⟩ := hA.1.query_bounds
  obtain ⟨c₂, d₂, hq₂⟩ := hA.2.query_bounds
  refine ⟨fun n => c₁ * (L₁ n + 1) ^ d₁, fun n => c₂ * (L₂ n + 1) ^ d₂,
    by fun_prop, by fun_prop, fun n d hd yA yB => ?_,
    fun n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup => ?_⟩
  · have h := hL₁ n d hd yA yB
    exact (hq₁ (n, _)).1.mono (by dsimp only; gcongr)
  · have h := hL₂ n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
    exact (hq₂ _).1.mono (by dsimp only; gcongr)

private theorem signcryptROMOneTimeINDCPA_of_cdh_bound (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (hCDHAdv : Negligible fun n => Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhGame setup (signcryptToCDHAdversary F v msgLen A) n))
    (Q₁ Q₂ : ℕ → ℕ) (hQ₁Poly : PolynomiallyBounded Q₁) (hQ₂Poly : PolynomiallyBounded Q₂)
    (hInv : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hQ : ∀ n, ∀ d ∈ (setup n).support,
      SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d (Q₁ n) (Q₂ n)) :
    Negligible fun n =>
      Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) := by
  let rhs : ℕ → ℝ≥0 := fun n =>
    ((2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) * (F.toPrimeOrderGroupFamily.cdhGame setup
      (signcryptToCDHAdversary F v msgLen A) n).succProbability +
      ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
      (10 : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hle : ∀ n, Game.advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤ rhs n := fun n => by
    have hconc := advantage_signcryptROMGame_le F v setup msgLen A n (Q₁ n) (Q₂ n)
      (fun d hd => (hQ n d hd).choose_bound) (fun d hd => (hQ n d hd).guess_bound)
    refine ENNReal.coe_le_coe.mp (hconc.trans_eq ?_)
    simp only [rhs, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow,
      ENNReal.coe_toNNReal (F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n))]
    push_cast
    rfl
  negligible [rhs] using hle

end Cslib.Crypto.Signcryption

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Signcryption
open scoped ENNReal NNReal

/-- **Step toward signcryption confidentiality (`#5293`, asymptotic CDH outsider one-time ROM
IND-CPA security):** over any `DecodablePrimeOrderGroupFamily`, if `CDH` is hard relative to
`setup`, `msgLen` is computable in polynomial time in unary, and group descriptions supported by
`setup n` have bit-length bounded by a polynomial `B n`, then `signcryptROMGame` is outsider
one-time ROM IND-CPA secure (`SigncryptROMOneTimeINDCPA`; single-challenge setting with no
signcryption or unsigncryption oracle exposed). -/
theorem DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen := by
  intro A hA
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ := exists_signcryptQueryBounds_of_isPPT
    F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded hBPoly hA
  have hCDHAdv := hCDH (signcryptToCDHAdversary F v msgLen A)
    (isPPT_signcryptToCDHAdversary F v hmsgLen hA)
  exact signcryptROMOneTimeINDCPA_of_cdh_bound F v setup msgLen A hCDHAdv Q₁ Q₂
    hQ₁Poly hQ₂Poly hCDH.negligible_expected_inv_order fun n d hd =>
      ⟨hq₁ n d (hB n d hd),
        fun yA yB s r ct o ch c₁ hs hr => hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le⟩

/-- **Step toward signcryption confidentiality (`#5293`, asymptotic DDH outsider one-time ROM
IND-CPA security):** since `DDH` implies `CDH` (`PrimeOrderGroupFamily.DDH.toCDH`), `DDH`
implies `SigncryptROMOneTimeINDCPA` (single-challenge outsider setting with no signcryption or
unsigncryption oracle exposed) under the same setup hypotheses. -/
theorem DecodablePrimeOrderGroupFamily.DDH.signcryptROMOneTimeINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen :=
  DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA hDDH.toCDH hmsgLen hBPoly hB

end Cslib.Crypto
