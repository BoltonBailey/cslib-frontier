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
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.Linear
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
      cStar.elim (PMF.pure false) fun ct => do
        let (guessBit, _) ←
          ProbOracleComp.runWith (RandomOracle.answer dist)
            (A.guess ⟨n, pks, ct, choice.state⟩) cache₂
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
  if req.1 == .kdf then BitString.sampleList (msgLen n) else encNat <$> F.sampleExp n d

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
private def candidateWordOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (entry : (SigncryptOp × List Bool) × List Bool) : List Bool :=
  if entry.1.1 == .kdf then
    if F.isElem (d, entry.1.2) then entry.1.2 else F.encode d 0
  else
    if isHashQuery F d entry.1.2 then undelimit entry.1.2 else F.encode d 0

@[fun_prop] private theorem computableInPolyTime_candidateWordOfEntry
    (F : DecodablePrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {entry : α → (SigncryptOp × List Bool) × List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (he : ComputableInPolyTime entry enc
      (encProd (encProd (encFinEnum SigncryptOp) encBits) encBits)) :
    ComputableInPolyTime (fun a => candidateWordOfEntry F (d a) (entry a)) enc encBits := by
  realize_ppt [candidateWordOfEntry]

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

private theorem simWordReply_length_le (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool)
    {w : List Bool} (hw : w ∈ (ProbComp.eval (simWordReply F msgLen n d req)).support) :
    w.length ≤ msgLen n + (encNat (F.order d)).length := by
  rcases req with ⟨_ | _, _⟩
  · simp only [simWordReply, beq_self_eq_true, ↓reduceIte, BitString.eval_sampleList] at hw
    exact (BitString.length_of_mem_support_uniformList hw).le.trans (Nat.le_add_right _ _)
  · supp_cases hw [simWordReply, reduceCtorEq, beq_iff_eq] with ⟨r, hr, rfl⟩
    exact (length_encNat_mono (F.lt_order_of_mem_support_sampleExp hr).le).trans
      (Nat.le_add_left _ _)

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
  have hhand : IsPPTOn (encHandlerCall encC (encFinEnum SigncryptOp) encSimCache)
      (encProd encBits encSimCache)
      (fun ⟨c, req, cache⟩ => memoize (simWordReply F msgLen (n c) (d c)) req cache) := by
    realize_ppt [simWordReply]
  have hmPoly := (by realize_ppt : ComputableInPolyTime
    (fun p : Caller × List Bool => msgLen (n p.1))
    (encProd encC encBits) encUnary).polyBounded
  have hordPoly := (by realize_ppt : ComputableInPolyTime
    (fun p : Caller × List Bool => (encNat (F.order (d p.1))).length)
    (encProd encC encBits) encUnary).polyBounded
  refine (hprog.run_interpret_preprocess_of_bounded_growth
    (handler := fun a => memoize (simWordReply F msgLen (n a) (d a)))
    hprep hhand hinit
    (fun a cache => ∀ e ∈ cache, e.2.length ≤ msgLen (n a) + (encNat (F.order (d a))).length) hinv
    (growth := fun c w =>
      4 * (2 * 8 + w.length + 1) + 2 * (msgLen (n c) + (encNat (F.order (d c))).length) + 3)
    (by growth_poly) fun c req cache hinv' res hres => ?_).congr fun _ => rfl
  have hcall := memoize_call_size_le encSimOp encBits _ req cache _ hinv'
    (fun _ hw => simWordReply_length_le F msgLen (n c) (d c) req hw)
    res (by simpa only [ProbComp.eval_memoize] using hres)
  have : (encFinEnum SigncryptOp req.1).length ≤ 8 := by cases req.1 <;> decide
  have : (encSimOp req).length ≤ 2 * 8 + req.2.length + 1 := by enc_len [encSimOp]
  exact ⟨hcall.2.1, hcall.2.2.trans (by dsimp only [encSimCache]; omega)⟩

private abbrev SimCoins : Type := ℕ × ℕ × List Bool

private abbrev encSimCoins : SimCoins ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private abbrev SimCDHIn (F : PrimeOrderGroupFamily) : Type :=
  (ℕ × F.Desc × List Bool × List Bool) × SimCoins

private theorem isPPTOn_signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) (hA : A.IsPPT) :
    IsPPTOn (encProd F.encWordCDHInput encSimCoins) encSimCache
      (fun p : SimCDHIn F =>
        signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2.1 p.2.2.2) := by
  let pub (p : SimCDHIn F) : SigncryptPublicKeys F :=
    ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1, p.1.2.2.2⟩
  let filt (p : SimCDHIn F) (c : SimCache) : SimCache :=
    c.filter fun e => decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length)
  have h1 := isPPTOn_runSimStage F hmsgLen (Caller := SimCDHIn F)
    (encC := encProd F.encWordCDHInput encSimCoins) (n := (·.1.1)) (d := (·.1.2.1))
    (prepare := fun p => (p.1.1, pub p)) (init := fun _ => [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt [pub]) (.const [])
    (fun _ _ h => absurd h List.not_mem_nil) hA.1
  let g (p : SimCDHIn F) (bc : SigncryptChoice × SimCache) : ProbComp SimCache :=
    Prod.snd <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
      (A.guess ⟨p.1.1, pub p, ⟨p.2.2.2, p.2.2.1, p.2.1⟩, bc.1.state⟩)).run (filt p bc.2)
  have h2 : IsPPTOn (encProd (encProd F.encWordCDHInput encSimCoins)
      (encProd encSigncryptChoice encSimCache)) encSimCache (fun q => g q.1 q.2) :=
    ((isPPTOn_runSimStage F hmsgLen (Caller := SimCDHIn F × SigncryptChoice × SimCache)
      (n := (·.1.1.1)) (d := (·.1.1.2.1))
      (prepare := fun q => ⟨q.1.1.1, pub q.1, ⟨q.1.2.2.2, q.1.2.2.1, q.1.2.1⟩, q.2.1.state⟩)
      (init := fun q => filt q.1 q.2.2) (by realize_ppt) (by realize_ppt) (by realize_ppt [pub])
      (by realize_ppt [filt]) (fun _ _ he => of_decide_eq_true (List.mem_filter.mp he).2) hA.2).map
      (ComputableInPolyTime.snd _ _)).congr fun _ => rfl
  refine (h1.bind_with h2).congr fun p => ?_
  rw [signcryptTwoStageSim, ProbComp.eval_bind, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hmem => ?_
  have hlen := ProbOracleComp.runWith_invariant
    (memoize fun r => ProbComp.eval (simWordReply F msgLen p.1.1 p.1.2.1 r)) _
    (fun req c hc _ _ ha => (RandomOracle.memoize_invariant _ (fun _ w => w.length ≤ _)
      req c hc (fun _ hw => simWordReply_length_le _ _ _ _ _ hw) _ ha).2)
    _ [] (fun _ h => absurd h List.not_mem_nil) choice cache₁
    (by simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hmem)
  dsimp only [g, filt, pub]
  rw [List.filter_eq_self.mpr fun e he => decide_eq_true (hlen e he)]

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

private def simZModSecret (v : Variant) {q : ℕ} (a s r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => s⁻¹ * a - r
  | .sdss2 => r⁻¹ * (s⁻¹ * a - 1)

private theorem simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a s r : ZMod (F.order d)) (hs : s ≠ 0) (hr : v = .sdss1 ∨ r ≠ 0) :
    simPubKeyWord F v d (F.encode d (a • F.generator d)) s.val r.val =
      F.encode d (simZModSecret v a s r • F.generator d) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have invOf (x : ZMod (F.order d)) (hx : x ≠ 0) :
      ((BinaryGcd.modInv x.val (F.order d) : ℕ) : ZMod (F.order d)) = x⁻¹ := by
    simpa [ZMod.natCast_zmod_val] using BinaryGcd.natCast_modInv_eq_inv_of_prime hPrime.out
      (Nat.pos_of_ne_zero fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
      (ZMod.val_lt x)
  cases v <;>
    simp only [simPubKeyWord, Nat.mod_eq_of_lt (ZMod.val_lt s), Nat.mod_eq_of_lt (ZMod.val_lt r),
      F.smul_encode, invOf s hs, F.wordSub_encode, simZModSecret, ZMod.natCast_zmod_val, smul_smul,
      sub_smul]
  rw [invOf r (hr.resolve_left (by decide)), mul_sub, mul_one, sub_smul, smul_sub, smul_smul]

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
  have hinv (x : ZMod q) : (κ * x⁻¹)⁻¹ * κ = x := by
    rw [mul_inv, inv_inv, mul_comm κ⁻¹ x, mul_assoc, inv_mul_cancel₀ ht.1, mul_one]
  cases v <;> simp only [realToSim, simToReal, signcryptScalarZMod, simZModSecret, hinv]
  · simp
  · simp [mul_comm α r, inv_mul_cancel_left₀ ht.2.2]

private def simPks (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) : SigncryptPublicKeys F :=
  ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
    F.encode d (b • F.generator d)⟩

private def realTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    SigncryptPublicKeys F × F.Carrier d × ℕ × ℕ :=
  (⟨d, F.encode d (t.1 • F.generator d), F.encode d (β • F.generator d)⟩,
    (t.2.1 * β) • F.generator d, (signcryptScalarZMod v t.2.1 t.2.2 t.1).val, t.2.2.val)

private def simTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    SigncryptPublicKeys F × F.Carrier d × ℕ × ℕ :=
  (simPks F v d t.1 β t.2.1.val t.2.2.val, (t.1 * β) • F.generator d, t.2.1.val, t.2.2.val)

private theorem closeTo_realTuple_simTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ ×
          (ZMod (F.order d))ˣ × ZMod (F.order d))).map
        fun x => realTupleOfZMod F v d (x.1.val, x.2.2.1.val, x.2.2.2) x.2.1.val)
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) ×
          ZMod (F.order d) × ZMod (F.order d))).map
        fun y => simTupleOfZMod F v d (y.1, y.2.2.1, y.2.2.2) y.2.1)
      ((5 : ℝ≥0∞) / F.order d) := by
  classical
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hU {γ : Type} (f : ZMod q → PMF γ) := by
    simpa [PMF.bind_map, Function.comp_def] using
      (closeTo_uniformOfFintype_zmod_units q).symm.bind_left f
  let Good (t : (ZMod q)ˣ × ZMod q × ZMod q) := RealGood v (t.2.1, t.1.val, t.2.2)
  let φ (t : (ZMod q)ˣ × ZMod q × ZMod q) := (t.1, signcryptScalarZMod v t.1.val t.2.2 t.2.1, t.2.2)
  have hcard : (Finset.univ.filter fun t => ¬ Good t).card ≤ 2 * Fintype.card (ZMod q)ˣ * q := by
    refine (Finset.card_le_card (t := Finset.univ.image fun p : Bool × (ZMod q)ˣ × ZMod q =>
        if p.1 then Variant.casesOn v (p.2.1, p.2.2, -p.2.2) (p.2.1, -p.2.2⁻¹, p.2.2)
        else (p.2.1, p.2.2, 0))
      fun ⟨κ, α, r⟩ ht => ?_).trans (Finset.card_image_le.trans
        (by simp [q, Fintype.card_bool, mul_assoc]))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Good] at ht ⊢
    cases v with
    | sdss1 =>
      exact ⟨(true, κ, α), by
        simp [eq_neg_of_add_eq_zero_left (by simpa [RealGood, κ.ne_zero] using ht)]⟩
    | sdss2 =>
      by_cases hr : r = 0
      · exact ⟨(false, κ, α), by simp [hr]⟩
      · exact ⟨(true, κ, r), by simp [mul_right_cancel₀ hr ((eq_neg_of_add_eq_zero_right
          (by simpa [RealGood, κ.ne_zero, hr] using ht)).trans
            (by rw [neg_mul, inv_mul_cancel₀ hr]))]⟩
  have hbij (β : ZMod q) := (closeTo_map_uniform_of_bijOn_good Good φ
      (fun t => realTupleOfZMod F v d (t.2.1, t.1.val, t.2.2) β)
      (fun t => simTupleOfZMod F v d (t.1.val, t.2.1, t.2.2) β)
      (fun ⟨κ₁, α₁, r₁⟩ ht₁ ⟨κ₂, α₂, r₂⟩ ht₂ heq => by
        simp only [φ, Prod.mk.injEq] at heq
        have hback := congrArg (simToReal v)
          (show realToSim v (α₁, κ₁.val, r₁) = realToSim v (α₂, κ₂.val, r₂) from
            Prod.ext (congrArg Units.val heq.1) (Prod.ext heq.2.1 heq.2.2))
        rw [simToReal_realToSim v ht₁, simToReal_realToSim v ht₂] at hback
        exact Prod.ext heq.1 (Prod.ext (congrArg Prod.fst hback : α₁ = α₂) heq.2.2))
      fun ⟨κ, α, r⟩ ht => by
        have hs : signcryptScalarZMod v κ.val r α ≠ 0 := by
          cases v <;> simp only [signcryptScalarZMod, Good, RealGood] at ht ⊢ <;>
            exact mul_ne_zero ht.1 (inv_ne_zero (by first | exact ht.2 | exact ht.2.1))
        simp only [realTupleOfZMod, simTupleOfZMod, φ, simPks,
          simPubKeyWord_encode F v d κ.val _ r hs (by cases v <;> simp_all [Good, RealGood]),
          show simZModSecret v κ.val (signcryptScalarZMod v κ.val r α) r = α by
            simpa [realToSim, simToReal] using congrArg Prod.fst (simToReal_realToSim v ht)]
      ).mono (PMF.toOuterMeasure_uniformOfFintype_le_div (A := 2) (B := q) hPrime.out.pos
        (by simpa only [Fintype.card_prod, ZMod.card] using
          (Nat.mul_le_mul_left q hcard).trans_eq (by ring)))
  let rLaw (α β : ZMod q) := (PMF.uniformOfFintype (ZMod q)ˣ).bind fun κ =>
    (PMF.uniformOfFintype (ZMod q)).map fun r => realTupleOfZMod F v d (α, κ.val, r) β
  have hstep := (hU fun β => (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α => rLaw α.val β).trans <|
    CloseTo.bind_right _ fun β _ => (hU fun α => rLaw α β).trans <| by
      rw [PMF.bind_comm]
      refine CloseTo.trans (ε := (2 : ℝ≥0∞) / q) ?_ (hU fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          (PMF.uniformOfFintype (ZMod q)).map fun r => simTupleOfZMod F v d (a, s, r) β)
      simpa only [← PMF.uniformOfFintype_prod, pmf_norm, Nat.cast_ofNat] using hbij β
  simp only [← PMF.uniformOfFintype_prod, pmf_norm, div_eq_mul_inv, q] at hstep ⊢
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  exact hstep.mono (le_of_eq (by ring))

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

private theorem cacheHitK_of_mem_support_answer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) (c c' : ROCache) (res : List Bool)
    (hres : (res, c') ∈ (RandomOracle.answer dist req c).support) (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  cases hcur : c req with
  | none =>
    supp_cases hres [RandomOracle.answer_of_none _ _ _ hcur] with ⟨v, -, -, rfl⟩
    have hupd (q : SigncryptOp × List Bool) (hq : (c q).isSome) :
        (Function.update c req (some v) q).isSome := by by_cases h : q = req <;> simp [h, hq]
    exact hc.imp (hupd _) fun ⟨m, hm⟩ => ⟨m, hupd _ hm⟩
  | some v =>
    supp_cases hres [RandomOracle.answer_of_some _ _ _ _ hcur]
    exact hc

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
    refine CloseTo.map ?_ _
    rcases req with ⟨_ | _, _⟩
    · simp only [simWordReply, beq_self_eq_true, ↓reduceIte, BitString.eval_sampleList, romDist]
      exact (CloseTo.refl _).mono zero_le
    · simp only [simWordReply, reduceCtorEq, beq_iff_eq, ↓reduceIte, ProbComp.eval_map, romDist]
      rw [PMF.map_congr_on_support (ProbComp.eval (F.sampleExp n d)) encNat
          ((fun r : ZMod (F.order d) => encNat r.val) ∘ Nat.cast) fun k hk => by
            simp [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hk)],
        ← PMF.map_comp]
      exact ((F.closeTo_uniform_sampleExp n d).symm.map _).mono (by simp)

private noncomputable def seedCache (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (c : ROCache) : ROCache :=
  Function.update (Function.update c kKey (some pad)) hKey (some rEnc)

private noncomputable def seededDist (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool)) :
    SigncryptOp × List Bool → PMF (List Bool) :=
  Function.update (Function.update dist hKey (PMF.pure rEnc)) kKey (PMF.pure pad)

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
  have hzero (d' : _) (hhit : ∀ v, CacheHitK F d K (Function.update s req (some v)))
      (hnone : s req = none) : RandomOracle.answer d' req s (a, s') = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
      supp_cases hmem [RandomOracle.answer_of_none _ _ _ hnone] with ⟨v, -, -, rfl⟩
      exact hs' (hhit v)
  obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hs
  by_cases hqk : req = (.kdf, F.encode d K)
  · subst hqk
    simp only [hzero _ (fun _ => Or.inl (by simp)) hcK]
  · by_cases hqh : req = (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
    · subst hqh
      simp only [hzero _ (fun _ => Or.inr ⟨mBit, by simp⟩) (hcH mBit)]
    · simp only [RandomOracle.answer, seededDist, Function.update_of_ne hqk,
        Function.update_of_ne hqh]

/-! #### Challenge oracle evaluation, game hops, and CDH extraction -/

private theorem encode_smul_generator_ne_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    {b : ZMod (F.order d)} (hb : b ≠ 0) :
    F.encode d (b • F.generator d) ≠ F.encode d 0 := fun h =>
  hb (F.smul_generator_injective d (by simpa using F.encode_injective d h))

private theorem runWith_signcryptOracleWithNonce_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (α β κ : (ZMod (F.order d))ˣ)
    (mBit : List Bool) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ.val * β.val) • F.generator d) cache₁) :
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (signcryptOracleWithNonce F v msgLen n d (F.encode d (β.val • F.generator d))
          α.val.val mBit κ.val.val)
        cache₁ =
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun r =>
          (if signcryptDen F v d r.val α.val.val = 0 then none
           else some (SigncryptCiphertext.mk (BitString.listXor (msgLen n) [mBit, pad]) r.val
              (signcryptScalarZMod v κ.val r α.val).val),
            seedCache (.kdf, F.encode d ((κ.val * β.val) • F.generator d))
              (.hash, encSigncryptHashQuery ⟨F.encode d ((κ.val * β.val) • F.generator d), mBit⟩)
              pad (encNat r.val) cache₁) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hvalMod (u : (ZMod (F.order d))ˣ) : u.val.val % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt u.val)]
    exact fun h0 => u.ne_zero (by rw [← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero])
  have hguard : ((F.encode d (β.val • F.generator d) != F.encode d 0) &&
      (α.val.val % F.order d != 0) && (κ.val.val % F.order d != 0)) = true := by
    simp [encode_smul_generator_ne_zero F d β.ne_zero, hvalMod α, hvalMod κ]
  obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hmiss
  rw [signcryptOracleWithNonce, ite_eq_left hguard, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, RandomOracle.answer_of_none _ _ _ hcK, romDist,
    BitString.eval_sampleList, pmf_norm]
  peel_binds pad
  dsimp only [Function.comp_def, Prod.map, id_eq]
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList pad_mem).le,
    RandomOracle.answer_of_none _ _ _ ((Function.update_of_ne (by simp) ..).trans (hcH mBit))]
  simp only [romDist, pmf_norm]
  peel_binds r
  rw [List.take_of_length_le (length_encNat_mono (ZMod.val_lt r).le), ofBits_encNat]
  simp only [signcryptWithCoinsDet, Nat.mod_eq_of_lt (ZMod.val_lt r)]
  rw [← ZMod.val_natCast_of_lt (signcryptScalar_lt F v d _ _ _), signcryptScalar_cast_eq]
  by_cases hden : signcryptDen F v d r.val α.val.val = 0
  · simp [hden, seedCache]
  · cases v <;> simp [hden, hvalMod α, hvalMod κ, seedCache, signcryptScalarZMod]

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
    cStar.elim (PMF.pure false) fun ct => do
      let (guessBit, _) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, ct, choice.state⟩) cache₂
      return guessBit
  else
    PMF.pure false

private noncomputable def realAfterChoice (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β κ : (ZMod (F.order d))ˣ) (choice : SigncryptChoice) (cache₁ : ROCache) : Game :=
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let pks : SigncryptPublicKeys F :=
      ⟨d, F.encode d (α.val • F.generator d), F.encode d (β.val • F.generator d)⟩
    let dist := romDist F msgLen n d
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (signcryptOracleWithNonce F v msgLen n d pks.receiverPublicKey α.val.val mBit κ.val.val)
      cache₁).bind fun ⟨cStar, cache₂⟩ =>
      cStar.elim (PMF.pure false) fun ct =>
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, ct, choice.state⟩) cache₂).map Prod.fst
  else PMF.pure false

private noncomputable def realZModAfterK (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β κ : (ZMod (F.order d))ˣ) : Game :=
  (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (A.choose n ⟨d, F.encode d (α.val • F.generator d), F.encode d (β.val • F.generator d)⟩)
    (fun _ => none)).bind fun ⟨choice, cache₁⟩ =>
      realAfterChoice F v msgLen A bit n d α β κ choice cache₁

private noncomputable def realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let β ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  realZModAfterK F v msgLen A bit n d α β κ

private noncomputable def unmaskedChooseDist (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    PMF ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ ×
      SigncryptChoice × ROCache) :=
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun β =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun κ =>
        let pks : SigncryptPublicKeys F :=
          ⟨d, F.encode d (α.val • F.generator d), F.encode d (β.val • F.generator d)⟩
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

private noncomputable def unmaskedPostStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (gateDen : Bool) (post : ZMod (F.order d) → ZMod (F.order d) → Bool × ROCache → Bool)
    (s : (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ ×
      SigncryptChoice × ROCache) :
    Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
    (BitString.uniformList (msgLen n)).bind fun ctStar =>
      if gateDen ∧ signcryptDen F v d r.val s.1.val.val = 0 then PMF.pure false
      else
        (unmaskedRunAfterChoice F v msgLen A n d s.1.val s.2.2.1.val r ctStar
          ⟨d, F.encode d (s.1.val • F.generator d), F.encode d (s.2.1.val • F.generator d)⟩
          s.2.2.2.1 s.2.2.2.2).map (post s.2.1.val s.2.2.1.val)

private noncomputable def unmaskedRunWithPost (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (gateDen : Bool) (post : ZMod (F.order d) → ZMod (F.order d) → Bool × ROCache → Bool) : Game :=
  (unmaskedChooseDist F msgLen A n d).bind fun s =>
    if s.2.2.2.1.leftMessage.length = msgLen n ∧ s.2.2.2.1.rightMessage.length = msgLen n then
      unmaskedPostStep F v msgLen A n d gateDen post s
    else PMF.pure false

private noncomputable def unmaskedZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d true fun _ _ res => res.1

open Classical in
private noncomputable def unmaskedCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d false fun β κ res =>
    decide (@CacheHitK F d ((κ * β) • F.generator d) res.2)

private theorem advantage_signcryptROMGameD_realZModD_le (F : PrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool)
    (n : ℕ) (d : F.Desc) :
    Game.advantage (signcryptROMGameD F v msgLen A bit n d)
      (realZModD F v msgLen A bit n d) ≤ (3 : ℝ≥0) / 2 ^ n := by
  have h1 := (F.closeTo_sampleNonzeroExpUnit n d).symm
  have h3 := (h1.bind fun a _ => h1.bind fun b _ => h1.bind_left fun c =>
    realZModAfterK F v msgLen A bit n d a b c).mono (δ := (((3 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) (by
      push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ← ENNReal.add_div]
      norm_num)
  refine (congrArg (Game.advantage · _) ?_).trans_le (Game.closeTo_iff_advantage_le.mp h3)
  simp only [signcryptROMGameD, signcryptKeyGenProb, PrimeOrderGroupFamily.sampleNonzeroExpUnit,
    realZModAfterK, realAfterChoice, F.smul_encode, pmf_norm, ← PMF.bind_pure_comp]
  peel_binds xA xB
  have hA := F.mem_support_sampleNonzeroExp n d xA_mem
  have houter : ((F.encode d ((xB : ZMod (F.order d)) • F.generator d) != F.encode d 0) &&
      (xA % F.order d != 0)) = true := by
    simp [encode_smul_generator_ne_zero F d (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d xB_mem),
      Nat.mod_eq_of_lt hA.2, Nat.ne_of_gt hA.1]
  simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d xA_mem,
    F.natCast_ne_zero_of_mem_sampleNonzeroExp n d xB_mem, ↓reduceDIte, Units.val_mk0]
  conv_rhs => rw [PMF.bind_comm]
  peel_binds cc
  by_cases hval : cc.1.leftMessage.length = msgLen n ∧ cc.1.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte, signcryptOracleProb, ite_eq_left houter,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
    peel_binds k
    simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d k_mem, ↓reduceDIte, Units.val_mk0,
      ZMod.val_natCast_of_lt hA.2,
      ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d k_mem).2]
  · simp [hval, PMF.bind_const]

open Classical in
private theorem advantage_realZModD_unmaskedZModD_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    Game.advantage (realZModD F v msgLen A bit n d) (unmaskedZModD F v msgLen A n d) ≤
      (unmaskedCacheHitD F v msgLen A n d).succProbability := by
  classical
  have hbind {α : Type} (μ : PMF α) {f g b : α → Game}
      (h : ∀ a ∈ μ.support, CloseTo (f a) (g a) (b a true)) :
      CloseTo (μ.bind f) (μ.bind g) ((μ.bind b) true) := fun E => by
    simp only [PMF.toOuterMeasure_bind_apply, PMF.bind_apply, ← tsum_add, ← mul_add]
    exact PMF.tsum_mul_mono_support μ fun a ha => h a ha E
  refine Game.closeTo_iff_advantage_le.mp ?_
  rw [Game.coe_succProbability_ennreal, show realZModD F v msgLen A bit n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, ch, c₁⟩ =>
        realAfterChoice F v msgLen A bit n d α β κ ch c₁ by
      simp [realZModD, realZModAfterK, unmaskedChooseDist, pmf_norm, PMF.map]]
  refine hbind (unmaskedChooseDist F msgLen A n d) fun ⟨α, β, κ, choice, cache₁⟩ _ => ?_
  dsimp only [realAfterChoice, unmaskedPostStep]
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte, Bool.false_eq_true, false_and]
    let K := (κ.val * β.val) • F.generator d
    let pks : SigncryptPublicKeys F :=
      ⟨d, F.encode d (α.val • F.generator d), F.encode d (β.val • F.generator d)⟩
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    by_cases hhit : CacheHitK F d K cache₁
    · have hinner (r : ZMod (F.order d)) (ctStar : List Bool) :=
        (PMF.map_congr_on_support
          (unmaskedRunAfterChoice F v msgLen A n d α.val κ.val r ctStar pks choice cache₁)
          (fun x => decide (@CacheHitK F d K x.2)) (fun _ => true) fun ⟨_, _⟩ hmem =>
          decide_eq_true (ProbOracleComp.runWith_invariant (RandomOracle.answer _) (CacheHitK F d K)
            (fun req s hs x s' hq => cacheHitK_of_mem_support_answer F d K _ req s s' x hq hs)
            _ cache₁ hhit _ _ hmem)).trans (PMF.map_const _ _)
      simp only [pks, K, hinner, PMF.bind_const, PMF.pure_apply, ↓reduceIte]
      exact fun E => (PMF.toOuterMeasure_apply _ E).trans_le
        (((tsum_le_tsum fun b => Set.indicator_le_self E _ b).trans_eq (PMF.tsum_coe _)).trans
          le_add_self)
    · obtain ⟨hcK, hcH⟩ := cache_eq_none_of_not_cacheHitK hhit
      rw [runWith_signcryptOracleWithNonce_eq F v msgLen n d α β κ mBit cache₁ hhit]
      simp only [pmf_norm]
      have hpad (f : Bool × ROCache → Bool) (r : ZMod (F.order d)) :=
        congrArg (PMF.bind · fun ct =>
            (unmaskedRunAfterChoice F v msgLen A n d α.val κ.val r ct pks choice cache₁).map f)
          ((PMF.map_congr_on_support _ _ _ fun pad _ =>
            BitString.listXor_pair_comm (msgLen n) mBit pad).trans
            (BitString.uniformList_map_listXor (msgLen n) mBit)).symm
      rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
      refine hbind (PMF.uniformOfFintype (ZMod (F.order d))) fun r _ => ?_
      by_cases hden : signcryptDen F v d r.val α.val.val = 0
      · simp only [hden, true_and, ↓reduceIte, Option.elim_none, PMF.bind_const]
        exact (CloseTo.refl _).mono zero_le
      · simp only [hden, true_and, ↓reduceIte, Option.elim_some]
        rw [hpad Prod.fst r, hpad (fun x => decide (@CacheHitK F d K x.2)) r,
          PMF.bind_map, PMF.bind_map]
        refine hbind (BitString.uniformList (msgLen n)) fun pad _ => ?_
        dsimp only [Function.comp_def]
        rw [seedCache, RandomOracle.runWith_answer_update_map_fst _ _ _ _ _
            ((Function.update_of_ne (by simp) ..).trans (hcH mBit)),
          RandomOracle.runWith_answer_update_map_fst _ _ _ _ cache₁ hcK]
        have hub := (identicalUntilBad_seededDist F d K mBit pad (encNat r.val)
          (romDist F msgLen n d)).symm
        simpa only [← PMF.map_decide_apply_true, unmaskedRunAfterChoice, seededDist, pks, K] using
          (hub.closeTo_run (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
            (signcryptScalarZMod v κ.val r α.val).val⟩, choice.state⟩) cache₁).symm.map Prod.fst
  · simp [hval]

private noncomputable def twoStageCache (F : PrimeOrderGroupFamily)
    (A : WordSigncryptAdversary F) (n : ℕ) (pks : SigncryptPublicKeys F)
    (sStar rStar : ℕ) (ctStar : List Bool)
    (dist₁ dist₂ : SigncryptOp × List Bool → PMF (List Bool)) : PMF ROCache :=
  (ProbOracleComp.runWith (RandomOracle.answer dist₁) (A.choose n pks) (fun _ => none)).bind
    fun ⟨choice, cache₁⟩ =>
      (ProbOracleComp.runWith (RandomOracle.answer dist₂)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd

open Classical in
private noncomputable def hitGameOfTuple (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (pks : SigncryptPublicKeys F)
    (K : F.Carrier d) (sStar rStar : ℕ) : Game :=
  (BitString.uniformList (msgLen n)).bind fun ctStar =>
    (twoStageCache F A n pks sStar rStar ctStar (romDist F msgLen n d) (romDist F msgLen n d)).map
      fun cache₂ => decide (@CacheHitK F d K cache₂)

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

private theorem simTwoStage_closeTo_rom (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) (a b : ZMod (F.order d))
    {sStar rStar : ℕ} {ctStar : List Bool}
    (hsl : sStar < F.order d) (hrl : rStar < F.order d) (hct : ctStar.length = msgLen n) :
    CloseTo
      ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
        (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList)
      (twoStageCache F A n (simPks F v d a b sStar rStar) sStar rStar ctStar
        (romDist F msgLen n d) (romDist F msgLen n d))
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  let simD := fun r => ProbComp.eval (simWordReply F msgLen n d r)
  rw [show (ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
        (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList =
      twoStageCache F A n (simPks F v d a b sStar rStar) sStar rStar ctStar simD simD from by
    rw [signcryptTwoStageSim, ProbComp.eval_bind, PMF.map_bind, twoStageCache,
      show (fun _ => none) = RandomOracle.ofList ([] : SimCache) from rfl,
      ← RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d) _ [], PMF.bind_map]
    dsimp only [simPks]
    peel_binds cc
    simpa [simPks, simD, pmf_norm] using congrArg (PMF.map Prod.snd)
      (RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
        (A.guess ⟨n, simPks F v d a b sStar rStar, ⟨ctStar, rStar, sStar⟩, cc.1.state⟩) cc.2)]
  have hstep := closeTo_answer_simWordReply_romDist F msgLen n d
  refine ((ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
    (hQ.simPks_choose v a b sStar rStar) (fun _ => none)).bind fun ⟨choice, cache₁⟩ hsup =>
      (ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
        (hQ.simPks_guess v a b hsl hrl hct _ choice cache₁ hsup) cache₁).map Prod.snd).mono ?_
  rw [← add_mul, ← Nat.cast_add, mul_one_div]

open Classical in
private theorem simWordZModHitD_le_simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) :
    simWordZModHitD F v msgLen A n d true ≤
      simWordExpHitD F v msgLen A n d true + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  suffices h : CloseTo (simWordZModHitD F v msgLen A n d)
      (simWordExpHitD F v msgLen A n d) (((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) by
    simpa only [PMF.toOuterMeasure_apply_singleton] using h {true}
  dsimp only [simWordZModHitD, simWordExpHitD]
  peel_binds a b
  let mid : Game := (ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
    (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
      hitGameOfTuple F msgLen A n d (simPks F v d a b sStar rStar) ((a * b) • F.generator d)
        sStar rStar
  refine (CloseTo.trans (ν := mid) (ε := ((2 : ℝ≥0) / 2 ^ n : ℝ≥0))
      (δ := (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n)) ?_ ?_).mono ?_
  · convert (Game.closeTo_iff_advantage_le.mpr (F.advantage_bind_sampleExp_pair_le n d fun s r =>
      hitGameOfTuple F msgLen A n d (simPks F v d a b s.val r.val) ((a * b) • F.generator d)
        s.val r.val)).symm using 1
    exact PMF.bind_congr_on_support _ _ _ fun s hs => PMF.bind_congr_on_support _ _ _ fun r hr => by
      rw [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hs),
        ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hr)]
  · simp only [mid, simWordExpCacheD, hitGameOfTuple, pmf_norm]
    peel_binds sStar rStar ctStar
    simpa [pmf_norm, ← PMF.bind_pure_comp] using
      (simTwoStage_closeTo_rom F v msgLen A n d Q₁ Q₂ hQ a b
        (F.lt_order_of_mem_support_sampleExp sStar_mem)
        (F.lt_order_of_mem_support_sampleExp rStar_mem)
        (BitString.length_of_mem_support_uniformList ctStar_mem)).symm.map
          fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂)
  · push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
    rw [← ENNReal.add_div, add_comm]

private theorem cacheHitK_ofList_implies_exists_idx (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (K : F.Carrier d) (cache₂ : SimCache)
    (hhit : CacheHitK F.toPrimeOrderGroupFamily d K (RandomOracle.ofList cache₂)) :
    0 < cache₂.length ∧ ∃ idx < cache₂.length,
      candidateWordOfEntry F d (cache₂.getD idx ((.kdf, []), [])) = F.encode d K := by
  have lookup_idx {q : SigncryptOp × List Bool}
      (hsome : (RandomOracle.ofList cache₂ q).isSome = true) :
      ∃ idx < cache₂.length, ∃ val, cache₂.getD idx ((.kdf, []), []) = (q, val) := by
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨l₁, l₂, rfl, _⟩ :=
      List.lookup_eq_some_iff.mp (show List.lookup q cache₂ = some val from hval)
    exact ⟨l₁.length, by simp, val, by simp⟩
  rcases hhit with hk | ⟨m, hh⟩
  · obtain ⟨idx, hlt, val, hget⟩ := lookup_idx hk
    exact ⟨Nat.zero_lt_of_lt hlt, idx, hlt, by
      rw [hget]
      simp [candidateWordOfEntry, (F.isElem_eq_true_iff d _).mpr ⟨K, rfl⟩]⟩
  · obtain ⟨idx, hlt, val, hget⟩ := lookup_idx hh
    exact ⟨Nat.zero_lt_of_lt hlt, idx, hlt, by
      rw [hget]
      dsimp only [candidateWordOfEntry]
      rw [isHashQuery_eq_isSome_decode, decodeHashQuery_eq_some_iff.mpr rfl]
      simp⟩

private theorem simWordExpCacheD_length_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F v msgLen A n d a b).support) :
    c₂.length ≤ Q₁ + Q₂ := by
  supp_cases hc₂ [simWordExpCacheD, signcryptTwoStageSim] with
    ⟨sStar, hs, rStar, hr, ctStar, hct, ⟨choice, c₁⟩, hbc, gRes, hc2, rfl⟩
  have hstep {α} {prog : FunctionOracleComp SigncryptOp α} {Q init} {res : α × SimCache}
      (hQb : prog.IsQueryBounded Q) (hmem : res ∈ (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen n d))) prog).run init)).support) :=
    (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q 0 hQb
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) init res.2 res.1
      (by simpa only [ProbOracleComp.eval_run_interpret_eq_runWith,
        ProbComp.eval_memoize] using hmem)).1
  have hc1 := hstep (hQ.simPks_choose v a b sStar rStar) hbc
  have hc2Len := hstep (hQ.simPks_guess v a b (F.lt_order_of_mem_support_sampleExp hs)
    (F.lt_order_of_mem_support_sampleExp hr) (BitString.length_of_mem_support_uniformList hct)
    _ choice (RandomOracle.ofList c₁) (by
      rw [show (fun _ => none) = RandomOracle.ofList ([] : SimCache) from rfl,
        ← RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d) _ [],
        PMF.mem_support_map_iff]
      exact ⟨(choice, c₁), hbc, rfl⟩)) hc2
  simp only [List.length_nil, zero_add] at hc1
  change gRes.2.length ≤ c₁.length + Q₂ at hc2Len
  omega

private noncomputable def cdhSampleHit (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (K : F.Carrier d) (c₂ : SimCache) : Game :=
  (ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length)).bind fun idx =>
    PMF.pure (decide (candidateWordOfEntry F d (c₂.getD idx ((.kdf, []), [])) = F.encode d K))

open Classical in
private theorem simWordExpHitD_le_cdhWord (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, signcryptToWordCDHAdversary,
    simWordExpHitD, ProbComp.eval_uniform, BitString.eval_sampleList, pmf_norm, PMF.bind_apply]
  refine (PMF.tsum_mul_mono_support _ fun a _ => PMF.tsum_mul_mono_support _ fun b _ =>
    PMF.tsum_mul_mono_support _ (g := fun c₂ =>
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * cdhSampleHit F n d ((a * b) • F.generator d) c₂ true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) fun c₂ hc₂ => ?_).trans_eq ?_
  · by_cases hhit : @CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
        (RandomOracle.ofList c₂)
    · obtain ⟨hpos, idx, hidx, hcand⟩ := cacheHitK_ofList_implies_exists_idx F d _ c₂ hhit
      have hlen := simWordExpCacheD_length_le _ v msgLen A n d Q₁ Q₂ hQ a b hc₂
      have hnat := ProbComp.one_le_mul_eval_sampleModNat_add (w := n + c₂.length) hidx
      rw [← ProbComp.sampleModIndex_eq_sampleModNat (n + c₂.length) hpos] at hnat
      have hle : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx ≤
          cdhSampleHit F n d ((a * b) • F.generator d) c₂ true := by
        rw [cdhSampleHit, PMF.bind_apply]
        refine le_trans ?_ (le_tsum _ idx)
        rw [hcand, decide_eq_true rfl, PMF.pure_apply_self, mul_one]
      simp only [hhit, decide_true, PMF.pure_apply, ↓reduceIte]
      exact hnat.trans (by gcongr <;> norm_num)
    · simp [hhit, PMF.pure_apply]
  · simp only [PMF.tsum_mul_affine, cdhSampleHit, ← PMF.bind_apply, simWordExpCacheD, pmf_norm]

open Classical in
private theorem advantage_signcryptROMGameD_bit_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((2 * (Q₁ + Q₂) + 5 : ℕ) : ℝ≥0∞) / 2 ^ n + (5 : ℝ≥0∞) / F.order d := by
  have hsim : unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true ≤
      simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d true + (5 : ℝ≥0∞) / F.order d := by
    have hstep := ((closeTo_realTuple_simTuple F.toPrimeOrderGroupFamily v d).bind_left fun tup =>
      hitGameOfTuple _ msgLen A n d tup.1 tup.2.1 tup.2.2.1 tup.2.2.2) {true}
    simp only [← PMF.uniformOfFintype_prod, pmf_norm, simTupleOfZMod,
      PMF.toOuterMeasure_apply_singleton] at hstep
    refine ((PMF.bind_apply_mono_on_support (unmaskedChooseDist _ msgLen A n d) true
      (g := unmaskedPostStep F.toPrimeOrderGroupFamily v msgLen A n d false fun β κ res =>
        decide (@CacheHitK F.toPrimeOrderGroupFamily d ((κ * β) • F.generator d) res.2))
      fun _ _ => by
        dsimp only [unmaskedPostStep]
        split_ifs <;> simp).trans_eq (congrArg (fun p : Game => p true) ?_)).trans
        (by simpa only [simWordZModHitD, PMF.monad_bind_eq_bind] using hstep)
    simp only [unmaskedChooseDist, unmaskedPostStep, unmaskedRunAfterChoice, realTupleOfZMod,
      hitGameOfTuple, twoStageCache, pmf_norm, Bool.false_eq_true, false_and, ↓reduceIte]
    peel_binds α β κ
    rw [PMF.bind_comm (ProbOracleComp.runWith _ _ _)]
    peel_binds r
    exact PMF.bind_comm (ProbOracleComp.runWith _ _ _) _ _
  have h1 := ENNReal.coe_le_coe.mpr (advantage_signcryptROMGameD_realZModD_le _ v msgLen A bit n d)
  have h2 := ENNReal.coe_le_coe.mpr
    (advantage_realZModD_unmaskedZModD_le _ v msgLen A bit n d)
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero)] at h1
  rw [Game.coe_succProbability_ennreal] at h2
  refine ((ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ _ _)).trans_eq
    (ENNReal.coe_add _ _) |>.trans <| add_le_add h1 <| h2.trans <| hsim.trans <|
    add_le_add_left ((simWordZModHitD_le_simWordExpHitD _ v msgLen A n d Q₁ Q₂ hQ).trans <|
      add_le_add_left (simWordExpHitD_le_cdhWord F v msgLen A n d Q₁ Q₂ hQ) _) _).trans_eq ?_
  push_cast [div_eq_mul_inv]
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
    (b := ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n) (c := 1)
    (err := fun d => (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
      F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true + (10 : ℝ≥0∞) / F.order d) fun d hd => by
      have hbit (b : Bool) :=
        advantage_signcryptROMGameD_bit_le F v msgLen A b n d Q₁ Q₂ ⟨hQ₁ d hd, hQ₂ d hd⟩
      refine (((ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ _ _)).trans_eq
        (ENNReal.coe_add _ _)).trans (add_le_add (hbit false)
          (Game.advantage_comm (unmaskedZModD _ v msgLen A n d) _ ▸ hbit true))).trans_eq ?_
      push_cast [div_eq_mul_inv]
      ring
  simp only [one_mul, mul_add, mul_left_comm _ (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞),
    mul_left_comm _ (10 : ℝ≥0∞), div_eq_mul_inv, tsum_add, ENNReal.tsum_mul_left,
    PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind, PMF.bind_apply] at hbnd ⊢
  exact hbnd.trans_eq (by push_cast; ring)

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
  have hword_le := (ENNReal.coe_le_coe.mpr
    (DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame F setup
      (signcryptToWordCDHAdversary F v msgLen A) n))
  rw [Game.coe_succProbability_ennreal] at hword_le
  exact (advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂).trans (by
    dsimp only [signcryptToCDHAdversary]
    gcongr)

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
      ((encBits choice.rightMessage).length * 2 + 1 + choice.state.length) ≤ n := by
    simpa [encSigncryptChoice_apply, Cslib.Encoding.length_encProd, Nat.mul_comm] using h
  omega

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
  obtain ⟨cE, kE, hE⟩ := F.exists_length_encode_le
  obtain ⟨cO, kO, hO⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cM, kM, hM⟩ := Cslib.polynomiallyBounded_iff_le.mp hmsgLen
  obtain ⟨cS, kS, hS⟩ := hA.1.length_le
  obtain ⟨c₁, d₁, hq₁⟩ := hA.1.query_bounds
  obtain ⟨c₂, d₂, hq₂⟩ := hA.2.query_bounds
  let E (n : ℕ) := cE * (B n + 1) ^ kE
  let L₁ (n : ℕ) := signcryptChooseInputLen n (B n) (E n)
  let L₂ (n : ℕ) := signcryptGuessInputLen n (B n) (E n) (cO * (B n + 1) ^ kO)
    (cM * (n + 1) ^ kM) (cS * (L₁ n + 1) ^ kS)
  have hEBnd {n d} (hd : (F.encDesc d).length ≤ B n) (x : F.Carrier d) :
      (F.encode d x).length ≤ E n := (hE d x).trans (by
    dsimp only [E]
    gcongr)
  refine ⟨fun n => c₁ * (L₁ n + 1) ^ d₁, fun n => c₂ * (L₂ n + 1) ^ d₂,
    by
      dsimp only [L₁, signcryptChooseInputLen, E]
      fun_prop,
    by
      dsimp only [L₂, signcryptGuessInputLen, L₁, signcryptChooseInputLen, E]
      fun_prop,
    fun n d hd yA yB => (hq₁ (n, _)).1.mono (by
      have := length_encChooseInput_le (n := n) hd (hEBnd hd yA) (hEBnd hd yB)
      dsimp only
      gcongr),
    fun n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup => (hq₂ _).1.mono ?_⟩
  have h1 := length_encChooseInput_le (n := n) hd (hEBnd hd yA) (hEBnd hd yB)
  have h2 := length_encGuessInput_le (n := n) hd (hEBnd hd yA) (hEBnd hd yB)
    ((hO d).trans (by gcongr) : (encNat (F.order d)).length ≤ cO * (B n + 1) ^ kO)
    hr hs (hct.le.trans (hM n)) (length_state_le_of_encSigncryptChoice_le
      ((hS (n, _) _ oracle (fun _ => none) cache₁ choice hsup).trans (by gcongr) :
        (encSigncryptChoice choice).length ≤ cS * (L₁ n + 1) ^ kS))
  dsimp only [L₂] at h2 ⊢
  gcongr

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
  have hCDHAdv := hCDH _ (isPPT_signcryptToCDHAdversary F v hmsgLen hA)
  have hInv := hCDH.negligible_expected_inv_order
  let rhs (n : ℕ) : ℝ≥0 :=
    ((2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) * (F.toPrimeOrderGroupFamily.cdhGame setup
      (signcryptToCDHAdversary F v msgLen A) n).succProbability +
      ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
      (10 : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hle : ∀ n, Game.advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤ rhs n := fun n =>
    ENNReal.coe_le_coe.mp <|
      (advantage_signcryptROMGame_le F v setup msgLen A n (Q₁ n) (Q₂ n)
        (fun d hd => hq₁ n d (hB n d hd))
        (fun d hd yA yB s r ct o ch c₁ hs hr =>
          hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le)).trans_eq (by
        simp only [rhs, ENNReal.coe_add, ENNReal.coe_mul,
          ENNReal.coe_div (pow_ne_zero n two_ne_zero),
          ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow,
          ENNReal.coe_toNNReal (F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n))]
        push_cast
        rfl)
  negligible [rhs] using hle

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
