/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Scheme
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Selective-ID ROM security step for Sakai–Kasahara IBE under `PairingGroupFamily.QDBDHI`

Original word-level selective-identity Random Oracle Model (`IND-sID-CPA`) security reduction
(`skSelectiveROMGame`, `SKSelectiveROMSecure`, `skSelectiveROMSecure_of_qdbdhi`) for
Sakai–Kasahara identity-based encryption over an asymmetric `P : PairingGroupFamily` directly
under the library-novel asymmetric `q`-DBDHI assumption `PairingGroupFamily.QDBDHI`
(`CslibFrontier/Crypto/Computational/DodisYampolskiyVRF/QDBDHI.lean`), quantified over
polynomially bounded degree schedules. No implication in either direction between
`PairingGroupFamily.QDBDHI` and textbook symmetric `ℓ`-BDHI (Boneh–Boyen 2004 / Chen–Cheng 2005)
is formalized here; accordingly, the results below are presented as original steps under
`PairingGroupFamily.QDBDHI`, not as cited textbook endpoints.

## Adversary model and exponent-encoded message convention

Adversaries are instances of the shared three-stage selective IBE interface
`Cslib.Crypto.Encryption.SelectiveIBEAdversaryOf ℕ Bool` with uniform strict-(oracle)-PPT
predicate `SelectiveIBEAdversaryOf.IsPPT encNat`
(`CslibFrontier/Crypto/Computational/Encryption/IdentityBased.lean`): `target` commits to
`(idStar, st₀)` before setup, and `choose` / `guess` query channel `false` (lazy RO
`H₁ : ID → ZMod q`) and channel `true` (`Extract`, logging whether `idStar` was queried).

Challenge messages are natural-number scalars `(m₀, m₁) : ℕ × ℕ` encoded into the target group
`P.GT` in exponential-ElGamal style via `mNat ↦ mNat • gT` (`skEncrypt` in `Scheme.lean`):
scalars congruent modulo `q = P.G₀.order d` produce identical ciphertext distributions, and
`skDecrypt` recovers the encoded `P.GT` element word `P.GT.encode d ((mNat : ZMod q) • gT)`
rather than the integer `mNat` itself.

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.RealROMState`,
  `Cslib.Crypto.SakaiKasaharaIBE.realLookupOrSample`,
  `Cslib.Crypto.SakaiKasaharaIBE.realROHandler`: lazy random-oracle and extraction handler state
  and transitions for the real selective-ID game.
* `Cslib.Crypto.SakaiKasaharaIBE.skSelectiveROMGame`,
  `Cslib.Crypto.SakaiKasaharaIBE.SKSelectiveROMSecure`: two-world selective-ID ROM security
  experiment (exponent-encoded target-group messages) and asymptotic security predicate against
  `SelectiveIBEAdversaryOf ℕ Bool`.
* `Cslib.Crypto.SakaiKasaharaIBE.qdbdhiAdversary`: uniform strict-PPT `PairingGroupFamily.QDBDHI`
  distinguisher built via `r`-rerandomization and Sakai–Kasahara polynomial simulation.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.isPPT_qdbdhiAdversary`: uniform strict-PPT certificate for
  `qdbdhiAdversary`.
* `Cslib.Crypto.SakaiKasaharaIBE.advantage_skSelectiveROM_le_bounded`: concrete hybrid advantage
  bound against `PairingGroupFamily.qDbdhiRealGame` / `qDbdhiRandomGame` and expected inverse
  group order.
* `Cslib.Crypto.SakaiKasaharaIBE.skSelectiveROMSecure_of_qdbdhi`: asymptotic `SKSelectiveROMSecure`
  step (exponent-encoded target-group messages) under `PairingGroupFamily.QDBDHI` for polynomially
  bounded degrees.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM Encryption
open BonehBoyenSig (polyProd polyDivLinear)
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Selective-ID ROM security game -/

/-- State of the real RO + extraction handler: association-list cache mapping queried identities
to sampled natural tags, together with a flag recording whether `Extract(idStar)` was queried. -/
structure RealROMState where
  /-- Association list mapping queried identities to sampled tags. -/
  cache : List (List Bool × ℕ)
  /-- Whether extraction was queried on the target identity `idStar`. -/
  queriedTarget : Bool

/-- Private bit-string encoding of `RealROMState`. -/
private enc_structure encRealROMState : RealROMState where
  cache : (encList (encProd encBits encNat)),
  queriedTarget : encBool

/-- Lazy RO lookup/sample helper returning a tag `< q` (via `Cslib.memoize` and
`P.G₀.sampleExp`). -/
@[expose] noncomputable def realLookupOrSample (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idWord : List Bool) (cache : List (List Bool × ℕ)) :
    ProbComp (ℕ × List (List Bool × ℕ)) :=
  Cslib.memoize (fun _ : List Bool => P.G₀.sampleExp n d) idWord cache

/-- Real-world combined RO (`false`) and key-extraction (`true`) oracle handler. -/
@[expose] noncomputable def realROHandler (P : PairingGroupFamily) (n : ℕ) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    ProbComp (List Bool × RealROMState) :=
  if req.1 then
    if req.2 == idStar then pure ([], ⟨st.cache, true⟩)
    else do
      let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
      return (skExtract P sk w, ⟨c', st.queriedTarget⟩)
  else do
    let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
    return (encNat w, ⟨c', st.queriedTarget⟩)

/-- Experiment `bit` of selective-ID ROM `IND-sID-CPA` for word-level Sakai–Kasahara IBE with
exponent-encoded target-group messages (`mNat ↦ mNat • gT` in `P.GT`, where `m₀ ≡ m₁ [MOD q]`
induce identical ciphertext distributions and `skDecrypt` recovers the `P.GT` element word)
against `SelectiveIBEAdversaryOf ℕ Bool`. -/
@[expose] noncomputable def skSelectiveROMGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) :
    Game := do
  let d ← setup n
  let (idStar, st₀) ← ProbComp.eval (A.target n)
  let (pk, sk) ← ProbComp.eval (skKeyGen P n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pk))
      (realROHandler P n idStar sk)).run ⟨[], false⟩)
  let (wStar, c₂) ← ProbComp.eval (realLookupOrSample P n d idStar s₁.cache)
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let ct ← ProbComp.eval (skEncrypt P n pk wStar mNat)
  let (b', s₃) ← ProbComp.eval
    ((ProbOracleComp.runState (A.guess n chOut.state (encCiphertextWord ct))
      (realROHandler P n idStar sk)).run ⟨c₂, s₁.queriedTarget⟩)
  return (b' && !s₃.queriedTarget)

/-- Selective-ID Random Oracle Model (`IND-sID-CPA`) security for word-level Sakai–Kasahara IBE
with exponent-encoded target-group messages (`mNat ↦ mNat • gT` in `P.GT`) against uniform
strict-(oracle)-PPT `SelectiveIBEAdversaryOf ℕ Bool` adversaries. -/
@[expose] def SKSelectiveROMSecure (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : SelectiveIBEAdversaryOf ℕ Bool, A.IsPPT encNat →
    Negligible fun n =>
      Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n)

/-! ### Direct strict-PPT `PairingGroupFamily.QDBDHI` reduction -/

/-- Private word-level BDHI base bundle `(desc, g₁Powers, uWord)` independent of the challenge
target element `T`. -/
private structure BdhiWordInput (P : PairingGroupFamily) where
  desc : P.G₀.Desc
  g₁Powers : List (List Bool)
  uWord : List Bool

private enc_structure encBdhiWordInput (P : PairingGroupFamily) : BdhiWordInput P where
  desc : P.G₀.encDesc,
  g₁Powers : (encList encBits),
  uWord : encBits

/-- Private deterministic simulated RO (`false`) and extraction (`true`) handler using
pre-sampled `(wStar, deltas)` and quotient evaluation from `inp.g₁Powers`. -/
private def simROHandler (P : PairingGroupFamily) (cap : ℕ) (inp : BdhiWordInput P)
    (idStar : List Bool) (wStar : ℕ) (deltas f : List ℕ) (deg : ℕ)
    (req : Bool × List Bool) (st : RealROMState) : List Bool × RealROMState :=
  let q := P.G₀.order inp.desc
  if req.2 == idStar then
    if req.1 then ([], ⟨st.cache, true⟩)
    else (encNat (wStar % q), st)
  else
    let reply (Δ : ℕ) : List Bool :=
      if req.1 then P.G₀.evalPowers cap inp.desc (polyDivLinear q Δ f).1 inp.g₁Powers
      else encNat ((wStar % q + Δ) % q)
    match st.cache.lookup req.2 with
    | some Δ => (reply Δ, st)
    | none =>
      if st.cache.length < deg then
        let Δ := deltas.getD st.cache.length 0 % q
        (reply Δ, ⟨(req.2, Δ) :: st.cache, st.queriedTarget⟩)
      else ([], st)

/-- Private deterministic challenge ciphertext constructed from a rerandomized BDHI tuple
`(wWord, candWord)` and polynomial coefficients `f`. -/
private def bdhiChallengeCt (P : PairingGroupFamily) (cap : ℕ) (inp : BdhiWordInput P)
    (wWord candWord : List Bool) (f : List ℕ) (mNat : ℕ) : CiphertextWord :=
  let d := inp.desc
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let tailWord := P.G₀.evalPowers cap d f.tail inp.g₁Powers
  let mask := P.GT.add (d, P.GT.smul (d, f.headD 0, candWord),
    P.pairEncoded (d, tailWord, wWord))
  ⟨wWord, P.GT.add (d, mWord, mask)⟩

/-- Private deterministic simulated master public key
`⟨d, evalPowers ... f, α • g₁ - wStar • g₁⟩`. -/
private def simPublicKey (P : PairingGroupFamily) (cap : ℕ) (inp : BdhiWordInput P)
    (wStar : ℕ) (f : List ℕ) : PublicKey P :=
  let d := inp.desc
  let q := P.G₀.order d
  let g₁Word := P.G₀.evalPowers cap d f inp.g₁Powers
  let negW := P.G₁.smul (d, q - wStar % q, P.G₁.toFamily.encode d (P.G₁.generator d))
  ⟨d, g₁Word, P.G₁.add (d, inp.uWord, negW)⟩

/-- Private Boolean abort guard for the polynomial simulation (`α = 0`, `f(0) = 0`, or
`f(α) = 0`). -/
private def bdhiBadGuard (P : PairingGroupFamily) (inp : BdhiWordInput P)
    (pkSim : PublicKey P) (f : List ℕ) : Bool :=
  inp.uWord == P.G₁.toFamily.encode inp.desc 0 ||
    decide (f.headD 0 % P.G₀.order inp.desc = 0) ||
    pkSim.g₁Word == P.G₀.encode inp.desc 0

/-- Private context passed to `qdbdhiTail` after sampling `(idStar, st₀, r, β, wStar, deltas)`. -/
private structure QdbdhiCtx (P : PairingGroupFamily) where
  secParam : ℕ
  inp : BdhiWordInput P
  wWord : List Bool
  candWord : List Bool
  idStar : List Bool
  st₀ : List Bool
  β : ℕ
  wStar : ℕ
  deltas : List ℕ

private enc_structure encQdbdhiCtx (P : PairingGroupFamily) : QdbdhiCtx P where
  secParam : encUnary,
  inp : (encBdhiWordInput P),
  wWord : encBits,
  candWord : encBits,
  idStar : encBits,
  st₀ : encBits,
  β : encNat,
  wStar : encNat,
  deltas : (encList encNat)

private noncomputable def qdbdhiTail (P : PairingGroupFamily) (deg : ℕ → ℕ) (bit : Bool)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (x : QdbdhiCtx P) : ProbComp Bool :=
  let q := P.G₀.order x.inp.desc
  let cap := P.G₀.elemLenBound x.inp.desc
  let f := polyProd q x.β x.deltas
  let pkSim := simPublicKey P cap x.inp x.wStar f
  if bdhiBadGuard P x.inp pkSim f then
    return false
  else do
    let (chOut, s₁) ← (ProbOracleComp.runState (A.choose x.secParam x.st₀ (encPublicKey P pkSim))
      (fun req st => pure (simROHandler P cap x.inp x.idStar x.wStar x.deltas f
        (deg x.secParam) req st))).run ⟨[], false⟩
    let mNat := if bit then chOut.msg₁ else chOut.msg₀
    let ct := bdhiChallengeCt P cap x.inp x.wWord x.candWord f mNat
    let (b', s₂) ← (ProbOracleComp.runState (A.guess x.secParam chOut.state (encCiphertextWord ct))
      (fun req st => pure (simROHandler P cap x.inp x.idStar x.wStar x.deltas f
        (deg x.secParam) req st))).run s₁
    return (b' && !s₂.queriedTarget)

/-- Direct uniform strict-PPT `PairingGroupFamily.QDBDHI` distinguisher built from `A` and
challenge bit `bit`, using nonzero `r`-rerandomization `(wWord, candWord) := (r • g₁, r • T)`. -/
noncomputable def qdbdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (bit : Bool) (A : SelectiveIBEAdversaryOf ℕ Bool) : P.QDBDHIDistinguisher :=
  fun n d powers₀ u₁ T => do
    let (idStar, st₀) ← A.target n
    let r ← P.G₀.sampleNonzeroExp n d
    let β ← P.G₀.sampleNonzeroExp n d
    let wStar ← P.G₀.sampleExp n d
    let deltas ← OracleComp.replicate (deg n) (P.G₀.sampleExp n d)
    qdbdhiTail P deg bit A
      ⟨n, ⟨d, powers₀.map (P.G₀.encode d), P.G₁.encode d u₁⟩,
        P.G₁.smul (d, r, P.G₁.toFamily.encode d (P.G₁.generator d)),
        P.GT.smul (d, r, P.GT.encode d T), idStar, st₀, β, wStar, deltas⟩

/-! ### Uniform strict-PPT certificate for `qdbdhiAdversary` -/

private structure SimRoPar (P : PairingGroupFamily) where
  inp : BdhiWordInput P
  idStar : List Bool
  wStar : ℕ
  deltas : List ℕ
  f : List ℕ
  deg : ℕ

private enc_structure encSimRoPar (P : PairingGroupFamily) : SimRoPar P where
  inp : (encBdhiWordInput P),
  idStar : encBits,
  wStar : encNat,
  deltas : (encList encNat),
  f : (encList encNat),
  deg : encUnary

private theorem isPPTOn_simRunStage {β : Type} {output : β ↪ List Bool}
    {prog : ℕ × List Bool × List Bool → FunctionOracleComp Bool β}
    (P : PairingGroupFamily) (hprog : IsOraclePPTOn encGuessInput output prog)
    {Caller : Type} {encC : Caller ↪ List Bool}
    (prepare : Caller → ℕ × List Bool × List Bool)
    (hprepare : ComputableInPolyTime prepare encC encGuessInput)
    (parFn : Caller → SimRoPar P) (hpar : ComputableInPolyTime parFn encC (encSimRoPar P))
    (initial : Caller → RealROMState)
    (hinitial : ComputableInPolyTime initial encC encRealROMState) :
    IsPPTOn encC (encProd output encRealROMState) (fun a =>
      let p := parFn a
      ((ProbOracleComp.runState (prog (prepare a)) fun req st =>
        pure (simROHandler P (P.G₀.elemLenBound p.inp.desc) p.inp p.idStar p.wStar
          p.deltas p.f p.deg req st)).run (initial a))) := by
  have _ : ComputableInPolyTime (fun q : SimRoPar P × (Bool × List Bool) × RealROMState =>
      simROHandler P (P.G₀.elemLenBound q.1.inp.desc) q.1.inp q.1.idStar q.1.wStar
        q.1.deltas q.1.f q.1.deg q.2.1 q.2.2)
      (encHandlerCall (encSimRoPar P) encBool encRealROMState)
      (encProd encBits encRealROMState) := by
    realize_ppt [simROHandler, encHandlerCall]
  have hhandler : IsPPTOn (encHandlerCall encC encBool encRealROMState)
      (encProd encBits encRealROMState) (fun ⟨a, req, st⟩ =>
        let p := parFn a
        pure (simROHandler P (P.G₀.elemLenBound p.inp.desc) p.inp p.idStar p.wStar
          p.deltas p.f p.deg req st)) := by
    realize_ppt [encHandlerCall]
  let growth (a : Caller) (w : List Bool) : ℕ :=
    8 * w.length + 4 * (encNat (P.G₀.order (parFn a).inp.desc)).length + 16
  refine hprog.run_interpret_preprocess_of_bounded_growth hprepare hhandler hinitial
    (fun _ _ => True) (fun _ => trivial) (growth := growth) ?_ fun a req st _ res hres => ?_
  · have hordLen : ComputableInPolyTime (fun x : Caller × List Bool =>
        (encNat (P.G₀.order (parFn x.1).inp.desc)).length) (encProd encC encBits) encUnary := by
      realize_ppt
    have hwLen : ComputableInPolyTime (fun x : Caller × List Bool => x.2.length)
        (encProd encC encBits) encUnary := by realize_ppt
    have _ := hordLen.polyBounded
    have _ := hwLen.polyBounded
    dsimp only [growth]
    growth_poly
  · supp_cases hres
    refine ⟨trivial, ?_⟩
    dsimp only [growth, simROHandler]
    by_cases h1 : (req.2 == (parFn a).idStar) = true
    · simp only [h1, ↓reduceIte]
      cases req.1
      · exact Nat.le_add_right _ _
      · simp only [↓reduceIte]
        enc_len [encRealROMState_apply]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases st.cache.lookup req.2 with
      | some _ => exact Nat.le_add_right _ _
      | none =>
        dsimp only
        by_cases hlt : st.cache.length < (parFn a).deg
        · simp only [hlt, ↓reduceIte]
          have hm := length_encNat_mono
            (Nat.mod_lt ((parFn a).deltas.getD st.cache.length 0)
              (P.G₀.prime_order (parFn a).inp.desc).pos).le
          enc_len [encRealROMState_apply]
        · simp only [hlt, ↓reduceIte]
          exact Nat.le_add_right _ _

/-- The reduction `qdbdhiAdversary` is uniform strict-PPT whenever `deg` is computable in
polynomial time in unary and `A` is uniform strict-(oracle)-PPT. -/
theorem isPPT_qdbdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (hA : A.IsPPT encNat) :
    (qdbdhiAdversary P deg bit A).IsPPT := by
  have _ : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      simPublicKey P (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar
        (polyProd (P.G₀.order x.inp.desc) x.β x.deltas))
      (encQdbdhiCtx P) (encPublicKey P) := by realize_ppt [simPublicKey]
  have _ : ComputableInPolyTime (fun x : BdhiWordInput P × List Bool × List Bool × List ℕ × ℕ =>
      bdhiChallengeCt P (P.G₀.elemLenBound x.1.desc) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encProd (encBdhiWordInput P)
        (encProd encBits (encProd encBits (encProd (encList encNat) encNat))))
      encCiphertextWord := by realize_ppt [bdhiChallengeCt]
  have hpar1 : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      (⟨x.inp, x.idStar, x.wStar, x.deltas,
        polyProd (P.G₀.order x.inp.desc) x.β x.deltas, deg x.secParam⟩ : SimRoPar P))
      (encQdbdhiCtx P) (encSimRoPar P) := by realize_ppt
  have hstage1 := isPPTOn_simRunStage P hA.choose
    (fun x : QdbdhiCtx P => (x.secParam, x.st₀, encPublicKey P (simPublicKey P
      (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar
      (polyProd (P.G₀.order x.inp.desc) x.β x.deltas))))
    (by realize_ppt [encGuessInput]) _ hpar1 (fun _ => ⟨[], false⟩) (by realize_ppt)
  have hprep2 : ComputableInPolyTime
      (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState =>
        (p.1.secParam, p.2.1.state, encCiphertextWord (bdhiChallengeCt P
          (P.G₀.elemLenBound p.1.inp.desc) p.1.inp p.1.wWord p.1.candWord
          (polyProd (P.G₀.order p.1.inp.desc) p.1.β p.1.deltas)
          (if bit then p.2.1.msg₁ else p.2.1.msg₀))))
      (encProd (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState)) encGuessInput := by
    have _ : ComputableInPolyTime (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState =>
        if bit then p.2.1.msg₁ else p.2.1.msg₀)
        (encProd (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState)) encNat := by
      cases bit <;> dsimp only [encChoiceOut] <;> realize_ppt
    dsimp only [encGuessInput, encChoiceOut]
    realize_ppt
  have hstage2 := isPPTOn_simRunStage P hA.guess _ hprep2
    (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState =>
      ⟨p.1.inp, p.1.idStar, p.1.wStar, p.1.deltas,
        polyProd (P.G₀.order p.1.inp.desc) p.1.β p.1.deltas, deg p.1.secParam⟩)
    (hpar1.comp (by fun_prop)) (fun p => p.2.2) (by fun_prop)
  have hguard : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      let f := polyProd (P.G₀.order x.inp.desc) x.β x.deltas
      bdhiBadGuard P x.inp (simPublicKey P (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar f) f)
      (encQdbdhiCtx P) encBool := by realize_ppt [bdhiBadGuard]
  have _ : IsPPTOn (encQdbdhiCtx P) encBool (qdbdhiTail P deg bit A) :=
    ((ComputableInPolyTime.const (encIn := encQdbdhiCtx P) false).isPPTOn.cond hguard
      (IsPPTOn.bind_with hstage1 (IsPPTOn.bind_with hstage2 (by realize_ppt))))
  have _ := P.encQDBDHIInput_secParam_polyTime .id'
  have _ := P.encQDBDHIInput_groupParameters_polyTime .id'
  have _ := P.encQDBDHIInput_leftOne_polyTime .id'
  have _ := P.encQDBDHIInput_targetChallenge_polyTime .id'
  have _ := P.encQDBDHIInput_powers₀_bits
  have _ := hA.target
  realize_ppt [PairingGroupFamily.QDBDHIDistinguisher.IsPPT, qdbdhiAdversary]

/-! ### Algebraic lemmas for polynomial simulation -/

/-- Encoded `QDBDHI` power list `[g₀, α • g₀, ..., α^degVal • g₀]`. -/
private noncomputable abbrev qdbdhiPowersWords (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (α : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.ofFn fun i : Fin (degVal + 1) => (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)

/-- Word-level BDHI base bundle constructed from scalar `α`. -/
private noncomputable def mkBdhiInput (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal : ℕ)
    (α : ZMod (P.G₀.order d)) : BdhiWordInput P :=
  ⟨d, qdbdhiPowersWords P d degVal α, P.G₁.encode d (α • P.G₁.generator d)⟩

/-- Unit `∏ m ∈ deltas, (α + m)` in `(ZMod q)ˣ` when no factor vanishes. -/
private noncomputable def deltaUnitProd {q : ℕ} [Fact q.Prime] (α : ZMod q) (deltas : List ℕ)
    (hbad : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0) : (ZMod q)ˣ :=
  Units.mk0 (deltas.map fun m : ℕ => α + (m : ZMod q)).prod
    (List.prod_ne_zero fun h0 => by
      obtain ⟨m, hm, hm0⟩ := List.mem_map.mp h0
      exact hbad m hm hm0)

private theorem evalCoeffList_polyProd_eq_mul_deltaUnitProd {q : ℕ} [Fact q.Prime]
    (uβ : (ZMod q)ˣ) (α : ZMod q) (deltas : List ℕ)
    (hbad : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0) :
    Polynomial.evalCoeffList α ((polyProd q (uβ : ZMod q).val deltas).map Nat.cast) =
      ((uβ * deltaUnitProd α deltas hbad : (ZMod q)ˣ) : ZMod q) := by
  rw [BonehBoyenSig.evalCoeffList_polyProd (Fact.out : q.Prime).pos, Units.val_mul,
    ZMod.natCast_zmod_val]
  rfl

private theorem evalPowers_polyDivLinear_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal β Δ : ℕ) (α : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal)
    (hmem : ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (Δ : ZMod (P.G₀.order d)))
    (hne : α + (Δ : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyDivLinear q Δ f).1
      (qdbdhiPowersWords P d degVal α) =
      P.G₀.encode d (((α + (Δ : ZMod q))⁻¹ * Polynomial.evalCoeffList α (f.map Nat.cast)) •
        P.G₀.generator d) := by
  have hq := (P.G₀.prime_order d).pos
  dsimp only
  rw [P.G₀.evalPowers_ofFn _ d (P.G₀.length_encode_le_elemLenBound d) α _ (degVal + 1) _
    ((BonehBoyenSig.polyDivLinear_quot_length_le _).trans
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1)))]
  congr 2
  rcases hmem with ⟨m, hm, hmEq⟩
  have hev0 := BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq
    (polyProd (P.G₀.order d) β deltas) (-(Δ : ZMod (P.G₀.order d)))
  rw [BonehBoyenSig.evalCoeffList_polyProd hq, neg_add_cancel, zero_mul, zero_add,
    List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, by rw [hmEq, neg_add_cancel]⟩), mul_zero] at hev0
  have hev := BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq
    (polyProd (P.G₀.order d) β deltas) α
  rw [hev, ← hev0, add_zero, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem simPublicKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α wStar : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    simPublicKey P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α) wStar.val f =
      ⟨d, P.G₀.encode d (Polynomial.evalCoeffList α (f.map Nat.cast) • P.G₀.generator d),
        P.G₁.encode d ((α - wStar) • P.G₁.generator d)⟩ := by
  have hwlt : wStar.val < P.G₀.order d := ZMod.val_lt wStar
  dsimp only [simPublicKey, mkBdhiInput]
  congr 1
  · exact P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d) α
      (P.G₀.generator d) (degVal + 1) _
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1))
  · simp only [P.G₁.smul_encode, P.G₁.add_encode, Nat.mod_eq_of_lt hwlt,
      Nat.cast_sub hwlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← add_smul, sub_eq_add_neg]

private theorem bad_guard_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal : ℕ)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (deltas : List ℕ)
    (hlen : deltas.length ≤ degVal)
    (hgood : ¬ (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0) ∨
      (∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0))) :
    let q := P.G₀.order d
    let inp := mkBdhiInput P d degVal α
    let f := polyProd q (uβ : ZMod q).val deltas
    bdhiBadGuard P inp (simPublicKey P (P.G₀.elemLenBound d) inp wStar.val f) f = false := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  let f := polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas
  have hhead0 : (f.headD 0 : ZMod (P.G₀.order d)) ≠ 0 := by
    have hev0 : (f.headD 0 : ZMod (P.G₀.order d)) =
        Polynomial.evalCoeffList (0 : ZMod (P.G₀.order d)) (f.map Nat.cast) := by
      rw [Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
      cases f <;> simp
    rw [hev0, BonehBoyenSig.evalCoeffList_polyProd hqPos, ZMod.natCast_zmod_val]
    refine mul_ne_zero uβ.ne_zero (List.prod_ne_zero fun h0 => ?_)
    obtain ⟨m, hm, hm0⟩ := List.mem_map.mp h0
    exact hgood (Or.inr (Or.inl ⟨m, hm, by simpa using hm0⟩))
  have hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0 :=
    fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
  dsimp only
  rw [bdhiBadGuard, simPublicKey_eq P d degVal _ α wStar deltas hlen,
    evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1]
  dsimp only [mkBdhiInput]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨fun h => hgood (Or.inl ?_), decide_eq_false fun hm =>
      hhead0 ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hm))⟩,
    fun h => (uβ * deltaUnitProd α deltas hbad1).ne_zero ?_⟩
  · exact P.G₁.toFamily.smul_generator_injective d
      ((P.G₁.encode_injective d h).trans (zero_smul (ZMod (P.G₀.order d)) (P.G₁.generator d)).symm)
  · exact P.G₀.smul_generator_injective d
      ((P.G₀.encode_injective d h).trans (zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)).symm)

private theorem bdhiChallengeCt_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β mNat : ℕ)
    (α r cand : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    bdhiChallengeCt P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α)
        (P.G₁.encode d (r • P.G₁.generator d)) (P.GT.encode d (cand • P.GT.generator d)) f mNat =
      ⟨P.G₁.encode d (r • P.G₁.generator d),
        P.GT.encode d (((mNat : ZMod q) + (f.headD 0 : ZMod q) * cand +
          r * Polynomial.evalCoeffList α (f.tail.map Nat.cast)) • P.GT.generator d)⟩ := by
  have hlen' : (polyProd (P.G₀.order d) β deltas).tail.length ≤ degVal + 1 := by
    have := BonehBoyenSig.polyProd_length_le (P.G₀.order d) β deltas
    rw [List.length_tail]
    omega
  unfold bdhiChallengeCt mkBdhiInput
  dsimp only
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d) α
    (P.G₀.generator d) (degVal + 1) _ hlen', P.pairEncoded_encode, P.pair_smul_smul,
    P.pair_generator]
  simp only [P.GT.smul_encode, P.GT.add_encode, smul_smul]
  congr 2
  rw [← add_smul, ← add_smul]
  congr 1
  ring

private theorem skKeyGenPair_encoded (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    let pk := (skKeyGenPair P d β s).1
    pk.desc = d ∧ (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) ∧
      ∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y :=
  ⟨rfl, ⟨(β : ZMod (P.G₀.order d)) • P.G₀.generator d, by simp [skKeyGenPair, P.G₀.smul_encode]⟩,
    ⟨(s : ZMod (P.G₀.order d)) • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩⟩

private theorem skEncryptWord_encoded (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s wStar r' mNat : ℕ) :
    let pk := (skKeyGenPair P d β s).1
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    let ct := skEncryptWord P pk wStar r' mWord
    (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) ∧
      ∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v := by
  have h := skEncryptWord_eq P d (β : ZMod (P.G₀.order d)) (s : ZMod (P.G₀.order d)) wStar r'
    ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d)
  simp only [← P.G₀.smul_encode, ← P.G₁.smul_encode, ← P.GT.smul_encode] at h
  exact ⟨⟨_, by rw [skKeyGenPair, h]⟩, ⟨_, by rw [skKeyGenPair, h]⟩⟩

/-! ### Random-game bit independence (`qDbdhiRandomGame false = qDbdhiRandomGame true`) -/

private theorem qDbdhiRandomGame_false_eq_true (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (n : ℕ) :
    P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg false A) n =
      P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg true A) n := by
  unfold PairingGroupFamily.qDbdhiRandomGame qdbdhiAdversary qdbdhiTail
  simp only [apply_ite ProbComp.eval, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState]
  peel_binds d α
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [show (⟨d, List.map (P.G₀.encode d) (List.ofFn fun i : Fin (deg n + 1) =>
      α ^ i.val • P.G₀.generator d), P.G₁.encode d (α • P.G₁.generator d)⟩ : BdhiWordInput P) =
      mkBdhiInput P d (deg n) α from rfl]
  pmf_hoist (ProbComp.eval (A.target n))
  peel_binds idSt
  pmf_hoist (ProbComp.eval (P.G₀.sampleNonzeroExp n d))
  peel_binds r β
  pmf_hoist (ProbComp.eval (P.G₀.sampleExp n d))
  peel_binds wStar
  pmf_hoist (ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d)))
  peel_binds deltas
  have hr0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d r_mem
  have hdeltas : deltas.length ≤ deg n := by
    rw [ProbComp.eval_replicate_iid] at deltas_mem
    supp_cases deltas_mem with ⟨v, -, rfl⟩
    exact List.length_ofFn.le
  simp only [P.G₁.smul_encode, P.GT.smul_encode, smul_smul]
  set inp := mkBdhiInput P d (deg n) α
  set f := polyProd (P.G₀.order d) β deltas
  set pkSim := simPublicKey P (P.G₀.elemLenBound d) inp wStar f
  by_cases hg : bdhiBadGuard P inp pkSim f = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hc₀ : (f.headD 0 : ZMod (P.G₀.order d)) ≠ 0 := fun h0 => hg (by
      have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      simp only [bdhiBadGuard, inp, mkBdhiInput, hmod, decide_true, Bool.or_true, Bool.true_or])
    conv_lhs => rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    peel_binds chOutS
    let shift : ZMod (P.G₀.order d) :=
      ((f.headD 0 : ZMod (P.G₀.order d)) * (r : ZMod (P.G₀.order d)))⁻¹ *
        ((chOutS.1.msg₀ : ZMod (P.G₀.order d)) - (chOutS.1.msg₁ : ZMod (P.G₀.order d)))
    relabel_uniform (Equiv.addRight shift) with z
    simp only [Equiv.coe_addRight]
    congr 4
    rw [bdhiChallengeCt_eq P d (deg n) β _ α _ _ deltas hdeltas,
      bdhiChallengeCt_eq P d (deg n) β _ α _ _ deltas hdeltas]
    congr 3
    have hlin : (f.headD 0 : ZMod (P.G₀.order d)) * ((r : ZMod (P.G₀.order d)) * shift) =
        (chOutS.1.msg₀ : ZMod (P.G₀.order d)) - (chOutS.1.msg₁ : ZMod (P.G₀.order d)) := by
      rw [← mul_assoc, mul_inv_cancel_left₀ (mul_ne_zero hc₀ hr0)]
    linear_combination -hlin

/-! ### Statistical closeness helpers and Hop 1 (real to ideal list-memoized RO) -/

/-- Canonical `ZMod q` uniform distribution on `ℕ` (via `ZMod.val`). -/
private noncomputable abbrev unifVal (q : ℕ) [NeZero q] : PMF ℕ :=
  (PMF.uniformOfFintype (ZMod q)).map ZMod.val

/-- Uniform i.i.d. list of `m` elements of `ℕ` drawn via `unifVal q`. -/
private noncomputable def iidList (q m : ℕ) [NeZero q] : PMF (List ℕ) :=
  (PMF.iid (unifVal q) m).map List.ofFn

private theorem closeTo_sampleExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hm : ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val =
      ProbComp.eval (F.sampleExp n d) := by
    rw [PMF.map_comp, PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun w hw =>
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw), PMF.map_id]
  simpa only [hm] using (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val

private theorem closeTo_sampleNonzeroExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleNonzeroExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)
      (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hm : ((ProbComp.eval (F.sampleNonzeroExp n d)).map
      (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val = ProbComp.eval (F.sampleNonzeroExp n d) := by
    rw [PMF.map_comp, PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun w hw =>
      ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hw).2, PMF.map_id]
  simpa only [hm, PMF.map_comp, Function.comp_def] using
    (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val

private noncomputable def idealListROHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 && (req.2 == idStar) then PMF.pure ([], ⟨st.cache, true⟩)
  else
    (Cslib.memoize (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache).map fun (w, c') =>
      (if req.1 then skExtract P sk w else encNat w, ⟨c', st.queriedTarget⟩)

private theorem closeTo_realROHandler_idealList (P : PairingGroupFamily) (n : ℕ)
    (idStar : List Bool) (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    CloseTo (ProbComp.eval (realROHandler P n idStar sk req st))
      (idealListROHandler P idStar sk req st) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hmem := closeTo_memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n sk.desc))
    (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache
    (closeTo_sampleExp_uniformVal P.G₀ n sk.desc)
  unfold realROHandler idealListROHandler
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar)
  · simpa only [Bool.false_eq_true, Bool.and_false, ↓reduceIte, realLookupOrSample,
      ProbComp.eval_bind, ProbComp.eval_memoize, ProbComp.eval_pure, PMF.map, Function.comp_def,
      pmf_norm] using hmem.map fun (w, c') => (encNat w, RealROMState.mk c' st.queriedTarget)
  · simpa only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, realLookupOrSample,
      ProbComp.eval_bind, ProbComp.eval_memoize, ProbComp.eval_pure, PMF.map, Function.comp_def,
      pmf_norm] using hmem.map fun (w, c') => (encNat w, RealROMState.mk c' st.queriedTarget)
  · simpa only [Bool.false_eq_true, Bool.and_false, ↓reduceIte, realLookupOrSample,
      ProbComp.eval_bind, ProbComp.eval_memoize, ProbComp.eval_pure, PMF.map, Function.comp_def,
      pmf_norm] using
      hmem.map fun (w, c') => (skExtract P sk w, RealROMState.mk c' st.queriedTarget)
  · simp only [Bool.and_self, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

private def QueryBoundedAt (P : PairingGroupFamily) (A : SelectiveIBEAdversaryOf ℕ Bool)
    (n : ℕ) (d : P.G₀.Desc) (st₀ : List Bool) (deg₁ deg₂ : ℕ) : Prop :=
  ∀ pk : PublicKey P, pk.desc = d →
    (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
    (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
    (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
    ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
      (out₁ : ChoiceOut ℕ) (st₁ : σ),
      (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n st₀ (encPublicKey P pk)) s₀).support →
      ∀ ct : CiphertextWord,
        (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (A.guess n out₁.state (encCiphertextWord ct)).IsQueryBounded deg₂

private noncomputable def skRealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game := do
  let (pk, sk) ← ProbComp.eval (skKeyGen P n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pk))
      (realROHandler P n idStar sk)).run ⟨[], false⟩)
  let (wStar, c₂) ← ProbComp.eval (realLookupOrSample P n d idStar s₁.cache)
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let ct ← ProbComp.eval (skEncrypt P n pk wStar mNat)
  let (b', s₃) ← ProbComp.eval
    ((ProbOracleComp.runState (A.guess n chOut.state (encCiphertextWord ct))
      (realROHandler P n idStar sk)).run ⟨c₂, s₁.queriedTarget⟩)
  return (b' && !s₃.queriedTarget)

private noncomputable def skIdealListInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let β ← (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val
  let s ← unifVal q
  let pk := (skKeyGenPair P d β s).1
  let sk : SecretKey P := ⟨d, β, s⟩
  let (chOut, s₁) ← ProbOracleComp.runWith (idealListROHandler P idStar sk)
    (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩
  let (wStar, c₂) ← Cslib.memoize (fun _ => unifVal q) idStar s₁.cache
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← unifVal q
  let ct := skEncryptWord P pk wStar r' mWord
  let (b', s₃) ← ProbOracleComp.runWith (idealListROHandler P idStar sk)
    (A.guess n chOut.state (encCiphertextWord ct)) ⟨c₂, s₁.queriedTarget⟩
  return (b' && !s₃.queriedTarget)

private theorem closeTo_skRealInner_idealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ : ℕ)
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) :
    CloseTo (skRealInner P A bit n d idStar st₀) (skIdealListInner P A bit n d idStar st₀)
      (((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let ε : ℝ≥0∞ := (1 / 2 ^ n : ℝ≥0)
  unfold skRealInner skIdealListInner skKeyGen skEncrypt
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState]
  have hnorm : ε + (ε + ((deg₁ : ℝ≥0∞) * ε + (ε + (ε + (deg₂ : ℝ≥0∞) * ε)))) =
      ((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ε := by
    simp only [Nat.cast_add, add_mul]
    ring
  refine ((closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).bind fun β _ =>
    (closeTo_sampleExp_uniformVal P.G₀ n d).bind fun s _ => ?_).mono (le_of_eq hnorm)
  let pk := (skKeyGenPair P d β s).1
  let sk : SecretKey P := ⟨d, β, s⟩
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d β s
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (closeTo_realROHandler_idealList P n idStar sk) hq₁ ⟨[], false⟩).bind fun ⟨chOut, s₁⟩ hs₁ => ?_
  have hcLookup : CloseTo (ProbComp.eval (realLookupOrSample P n d idStar s₁.cache))
      (Cslib.memoize (fun _ => unifVal q) idStar s₁.cache) ε := by
    rw [realLookupOrSample, ProbComp.eval_memoize]
    exact closeTo_memoize _ _ idStar s₁.cache (closeTo_sampleExp_uniformVal P.G₀ n d)
  refine hcLookup.bind fun ⟨wStar, c₂⟩ _ =>
    (closeTo_sampleExp_uniformVal P.G₀ n d).bind fun r' _ => ?_
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  have ⟨hu, hv⟩ := skEncryptWord_encoded P d β s wStar r' mNat
  have hqG := hq₂ ⟨[], false⟩ (idealListROHandler P idStar sk) chOut s₁ hs₁
    (skEncryptWord P pk wStar r' mWord) hu hv
  simpa only [ε, pk, sk, skKeyGenPair, PMF.map, Function.comp_def, pmf_norm] using
    (ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (closeTo_realROHandler_idealList P n idStar sk) hqG ⟨c₂, s₁.queriedTarget⟩).map
      fun res => res.1 && !res.2.queriedTarget

/-! ### Hop 2 (lazy list-memoized RO to eager `(wStar, deltas)` via reverse-tape simulation) -/

private def otherCache (idStar : List Bool) (cache : List (List Bool × ℕ)) :
    List (List Bool × ℕ) :=
  cache.filter fun e => !([idStar].contains e.1)

private def rebuildCache (q : ℕ) (deltas : List ℕ) : List (List Bool) → List (List Bool × ℕ)
  | [] => []
  | k :: ks => (k, deltas.getD ks.length 0 % q) :: rebuildCache q deltas ks

private def keysROHandler (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : SecretKey P)
    (wStar : ZMod (P.G₀.order d)) (idStar : List Bool) (deltas : List ℕ) (degVal : ℕ)
    (req : Bool × List Bool) (st : List (List Bool) × Bool) :
    List Bool × (List (List Bool) × Bool) :=
  let q := P.G₀.order d
  if req.2 == idStar then
    if req.1 then ([], (st.1, true))
    else (encNat wStar.val, st)
  else
    let reply (Δ : ℕ) : List Bool :=
      if req.1 then skExtract P sk ((wStar.val + Δ) % q)
      else encNat ((wStar.val + Δ) % q)
    match (rebuildCache q deltas st.1).lookup req.2 with
    | some Δ => (reply Δ, st)
    | none =>
      if st.1.length < degVal then
        (reply (deltas.getD st.1.length 0 % q), (req.2 :: st.1, st.2))
      else ([], st)

private def relTapeRep (idStar : List Bool) (st : RealROMState) : List (List Bool) × Bool :=
  ((otherCache idStar st.cache).map Prod.fst, st.queriedTarget)

private noncomputable def relTapeExp (q : ℕ) [NeZero q] (idStar : List Bool) (degVal : ℕ)
    (st : RealROMState) : PMF (ZMod q × List ℕ) :=
  let other := otherCache idStar st.cache
  let wLaw : PMF (ZMod q) :=
    match st.cache.lookup idStar with
    | some w => PMF.pure (w : ZMod q)
    | none => PMF.uniformOfFintype (ZMod q)
  wLaw.bind fun wStar =>
    (iidList q (degVal - other.length)).map fun rest =>
      (wStar, (other.reverse.map fun e => ((e.2 : ZMod q) - wStar).val) ++ rest)

private theorem relTape_step (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ)
    (idStar : List Bool) (degVal : ℕ) (req : Bool × List Bool) (st : RealROMState)
    (hlen : req.2 ≠ idStar → (otherCache idStar st.cache).length < degVal)
    (hc : ∀ e ∈ st.cache, e.2 < P.G₀.order d) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let sk : SecretKey P := ⟨d, β, s⟩
    ((idealListROHandler P idStar sk req st).bind fun x =>
      (relTapeExp q idStar degVal x.2).map fun k => (k, x.1, relTapeRep idStar x.2)) =
    ((relTapeExp q idStar degVal st).bind fun k =>
      (PMF.pure (keysROHandler P d sk k.1 idStar k.2 degVal req (relTapeRep idStar st))).map
        fun y => (k, y.1, y.2)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  have hreb (wStar : ZMod q) : ∀ (l : List (List Bool × ℕ)) (r : List ℕ),
      rebuildCache q ((l.reverse.map fun e => ((e.2 : ZMod q) - wStar).val) ++ r) (l.map Prod.fst) =
        l.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val) :=
    List.rec (fun _ => rfl) fun _ os ih _ => by
      have hl : (os.reverse.map fun x : List Bool × ℕ => ((x.2 : ZMod q) - wStar).val).length =
          (os.map Prod.fst).length := by simp
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil, List.append_assoc,
        List.singleton_append, rebuildCache, ← hl, List.getD_append_cons_length,
        Nat.mod_eq_of_lt (ZMod.val_lt _), ih]
  have hlt {k w} (h : st.cache.lookup k = some w) : w < q := by
    obtain ⟨_, _, hl, _⟩ := List.lookup_eq_some_iff.mp h
    exact hc (k, w) (by simp [hl])
  unfold idealListROHandler keysROHandler
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases req.1
    · cases hlu : st.cache.lookup req.2 with
      | some w =>
        simp [Cslib.memoize_of_some _ _ _ _ hlu, relTapeExp, relTapeRep, hlu,
          ZMod.val_natCast_of_lt (hlt hlu), PMF.map, Function.comp_def, pmf_norm]
      | none =>
        simp [Cslib.memoize_of_none _ _ _ hlu, relTapeExp, relTapeRep, otherCache, hlu, unifVal,
          PMF.map, Function.comp_def, pmf_norm]
    · simp [relTapeExp, relTapeRep, PMF.map, Function.comp_def, pmf_norm]
  · set o := otherCache idStar st.cache with ho
    have hlen' : o.length < degVal := hlen hEq
    have hflk : o.lookup req.2 = st.cache.lookup req.2 := by
      simpa [ho, otherCache, hEq] using List.lookup_filter_not_contains st.cache [idStar] req.2
    simp only [beq_false_of_ne hEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases hlu : st.cache.lookup req.2 with
    | some w =>
      simp only [Cslib.memoize_of_some _ _ _ _ hlu, relTapeExp, relTapeRep, ← ho, PMF.map,
        Function.comp_def, pmf_norm]
      peel_binds wStar rest
      rw [hreb wStar, List.lookup_map_snd _ (fun x : ℕ => ((x : ZMod q) - wStar).val), hflk, hlu]
      simp only [Option.map_some, ← ZMod.val_add, add_sub_cancel, ZMod.val_natCast_of_lt (hlt hlu)]
    | none =>
      have hoth (w : ℕ) : otherCache idStar ((req.2, w) :: st.cache) = (req.2, w) :: o := by
        simp [ho, otherCache, hEq]
      have hsub : degVal - o.length = degVal - (o.length + 1) + 1 := by omega
      simp only [Cslib.memoize_of_none _ _ _ hlu, relTapeExp, relTapeRep, hoth, ← ho,
        List.length_cons, List.lookup_cons, beq_false_of_ne (Ne.symm hEq), unifVal, PMF.map,
        Function.comp_def, pmf_norm]
      conv_lhs => rw [PMF.bind_comm]
      peel_binds wStar
      conv_rhs => rw [hsub]
      simp only [iidList, PMF.iid, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, unifVal,
        PMF.map, Function.comp_def, pmf_norm]
      relabel_uniform ← (Equiv.addLeft wStar) with Δ
      peel_binds rest
      rw [hreb wStar, List.lookup_map_snd _ (fun x : ℕ => ((x : ZMod q) - wStar).val), hflk, hlu]
      have hget : ((o.reverse.map fun e => ((e.2 : ZMod q) - wStar).val) ++
          Δ.val :: List.ofFn rest).getD o.length 0 = Δ.val := by simp
      simp only [Option.map_none, List.length_map, hlen', ↓reduceIte, Equiv.coe_addLeft,
        ZMod.natCast_zmod_val, add_sub_cancel_left, List.map_cons, List.reverse_cons,
        List.map_append, List.map_nil, List.singleton_append, List.append_assoc]
      rw [hget, Nat.mod_eq_of_lt (ZMod.val_lt Δ), ← ZMod.val_add]

private theorem runWith_relTape (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ)
    (idStar : List Bool) (degVal : ℕ) {α : Type} (prog : FunctionOracleComp Bool α)
    (rem slack : ℕ) (hrem : prog.IsQueryBounded rem) (st : RealROMState)
    (hlen : (otherCache idStar st.cache).length + rem + slack ≤ degVal)
    (hc : ∀ e ∈ st.cache, e.2 < P.G₀.order d) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let sk : SecretKey P := ⟨d, β, s⟩
    ((ProbOracleComp.runWith (idealListROHandler P idStar sk) prog st).bind fun x =>
      (relTapeExp q idStar degVal x.2).map fun k => (k, x.1, relTapeRep idStar x.2)) =
    ((relTapeExp q idStar degVal st).bind fun k =>
      (ProbOracleComp.runWith (fun req s₀ => PMF.pure (keysROHandler P d sk k.1 idStar k.2 degVal
        req s₀)) prog (relTapeRep idStar st)).map fun y => (k, y.1, y.2)) ∧
    ∀ res s',
      (res, s') ∈ (ProbOracleComp.runWith (idealListROHandler P idStar sk) prog st).support →
      (otherCache idStar s'.cache).length + slack ≤ degVal ∧ ∀ e ∈ s'.cache, e.2 < q := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let sk : SecretKey P := ⟨d, β, s⟩
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have h := hrem.run_interpret_bind_comm_of_invariant
    (idealListROHandler P idStar sk)
    (fun k req s₀ => PMF.pure (keysROHandler P d sk k.1 idStar k.2 degVal req s₀))
    (relTapeExp q idStar degVal) (relTapeRep idStar)
    (fun r s₀ => (otherCache idStar s₀.cache).length + r + slack ≤ degVal ∧ ∀ e ∈ s₀.cache, e.2 < q)
    (fun _ _ ⟨hl, hc⟩ => ⟨by omega, hc⟩)
    (fun _ req s₀ ⟨hl, hc⟩ =>
      ⟨relTape_step P d β s idStar degVal req s₀ (fun _ => by omega) hc, fun _ s' hs => by
        unfold idealListROHandler at hs
        by_cases ht : (req.1 && (req.2 == idStar)) = true
        · simp only [ht, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs
          rcases hs with ⟨-, rfl⟩
          dsimp only
          exact ⟨by omega, hc⟩
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
          supp_cases hs with ⟨⟨w, c'⟩, hmem, -, rfl⟩
          cases hlu : s₀.cache.lookup req.2 with
          | some _ =>
            rw [Cslib.memoize_of_some _ _ _ _ hlu] at hmem
            simp only [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨-, rfl⟩
            dsimp only
            exact ⟨by omega, hc⟩
          | none =>
            rw [Cslib.memoize_of_none _ _ _ hlu] at hmem
            simp only [unifVal, pmf_norm] at hmem
            supp_cases hmem with ⟨z, -, -, rfl⟩
            have hstepLen : (otherCache idStar ((req.2, z.val) :: s₀.cache)).length ≤
                (otherCache idStar s₀.cache).length + 1 := by
              simp only [otherCache, List.filter_cons]
              split_ifs <;> simp
            dsimp only
            exact ⟨by omega,
              fun e he => (List.mem_cons.mp he).elim (· ▸ ZMod.val_lt z) (hc e)⟩⟩)
    ⟨hlen, hc⟩
  exact ⟨h.1, fun res s' hs => by simpa only [Nat.add_zero] using h.2 res s' hs⟩

private noncomputable def skEagerDeltaBody (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ)
    (α wStar r' : ZMod (P.G₀.order d)) (deltas : List ℕ) : Game :=
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩
  (ProbOracleComp.runWith (fun req st => PMF.pure
    (keysROHandler P d sk wStar idStar deltas degVal req st))
    (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
    let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
      P.GT.toFamily.encode d (P.GT.generator d))
    let ct := skEncryptWord P pk wStar.val r'.val mWord
    (ProbOracleComp.runWith (fun req st => PMF.pure
      (keysROHandler P d sk wStar idStar deltas degVal req st))
      (A.guess n chOut.state (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
      PMF.pure (b' && !s₃.2)

private noncomputable def skEagerDeltasInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let α ← PMF.uniformOfFintype (ZMod q)
  let deltas ← iidList q degVal
  let r' ← PMF.uniformOfFintype (ZMod q)
  skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar r' deltas

private theorem skEagerWStarInner_eq_eagerDeltas (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) :
    skIdealListInner P A bit n d idStar st₀ =
      skEagerDeltasInner P A bit n d idStar st₀ degVal := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  simp only [skIdealListInner, skEagerDeltasInner, skEagerDeltaBody, unifVal, pmf_norm]
  peel_binds uβ
  conv_rhs =>
    enter [2, wStar]
    rw [← PMF.uniformOfFintype_bind_bijective (Equiv.addRight wStar).bijective fun _ => rfl]
  conv_rhs => rw [PMF.bind_comm]
  peel_binds s
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d (uβ : ZMod q).val s.val
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  obtain ⟨h1, h1_inv⟩ := runWith_relTape P d (uβ : ZMod q).val s.val idStar degVal
    (A.choose n st₀ (encPublicKey P pk)) deg₁ deg₂ hq₁ ⟨[], false⟩
    (by simpa [otherCache] using hdeg) (by simp)
  let gK (k : ZMod q × List ℕ) (chOut : ChoiceOut ℕ) (st : List (List Bool) × Bool) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun r' => (ProbOracleComp.runWith
      (fun req t => PMF.pure (keysROHandler P d sk k.1 idStar k.2 degVal req t))
      (A.guess n chOut.state (encCiphertextWord (skEncryptWord P pk k.1.val r'.val (P.GT.smul
        (d, if bit then chOut.msg₁ else chOut.msg₀, P.GT.encode d (P.GT.generator d)))))) st).bind
      fun x => PMF.pure (x.1 && !x.2.2)
  refine Eq.trans ?_ ((congrArg (·.bind fun (k, chOut, s₁) => gK k chOut s₁) h1).trans ?_)
  · simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
    obtain ⟨hl1, hc1⟩ := h1_inv chOut s₁ hs₁
    have h0 := congrArg (·.bind fun x => gK x.1 chOut x.2.2) (relTape_step P d sk.βNat sk.sNat
      idStar degVal (false, idStar) s₁ (fun h => (h rfl).elim) hc1)
    simp only [idealListROHandler, keysROHandler, Bool.false_and, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm] at h0
    refine (PMF.bind_congr_on_support _ _ _ fun ⟨w₀, c₂⟩ hmc => ?_).trans h0
    have ⟨hw, ho, hc2, hl2⟩ : w₀ < q ∧
        (otherCache idStar c₂).length = (otherCache idStar s₁.cache).length ∧
        (∀ e ∈ c₂, e.2 < q) ∧ c₂.lookup idStar = some w₀ := by
      cases hlu : s₁.cache.lookup idStar with
      | some _ =>
        rw [Cslib.memoize_of_some _ _ _ _ hlu, PMF.monad_pure_eq_pure] at hmc
        supp_cases hmc
        obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
        exact ⟨hc1 (idStar, w₀) (by simp [h]), rfl, hc1, hlu⟩
      | none =>
        simp only [Cslib.memoize_of_none _ _ _ hlu, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq, pmf_norm] at hmc
        rcases hmc with ⟨z, -, rfl, rfl⟩
        exact ⟨ZMod.val_lt z, by simp [otherCache],
          fun e he => (List.mem_cons.mp he).elim (· ▸ ZMod.val_lt z) (hc1 e), by simp⟩
    dsimp only [gK]
    pmf_swap with r'
    have ⟨hu, hv⟩ := skEncryptWord_encoded P d sk.βNat sk.sNat w₀ r'.val
      (if bit then chOut.msg₁ else chOut.msg₀)
    have h2 := (runWith_relTape P d sk.βNat sk.sNat idStar degVal (A.guess n chOut.state
      (encCiphertextWord _)) deg₂ 0 (hq₂ ⟨[], false⟩ (idealListROHandler P idStar sk) chOut s₁ hs₁
      _ hu hv) ⟨c₂, s₁.queriedTarget⟩ (ho.symm ▸ hl1) hc2).1
    simpa only [relTapeRep, pk, sk, relTapeExp, hl2, ZMod.val_natCast_of_lt hw, PMF.map,
      Function.comp_def, PMF.bind_const, pmf_norm] using
      congrArg (PMF.map fun x => x.2.1 && !x.2.2.2) h2
  · simp only [relTapeExp, relTapeRep, otherCache, gK, Equiv.coe_addRight, add_sub_cancel_right,
      List.filter_nil, List.map_nil, List.lookup_nil, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append, pmf_norm]
    pmf_swap

/-! ### Hop 3 (eager `deltas` vs `bdhiIdealInner` via `Bad` event) -/

private theorem eagerDelta_eq_simROHandler_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    (req : Bool × List Bool) (st : List (List Bool) × Bool) (hstLen : st.1.length < degVal) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let f := polyProd q (uβ : ZMod q).val deltas
    let sk : SecretKey P :=
      ⟨d, ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val, (α - wStar).val⟩
    let out := keysROHandler P d sk wStar idStar deltas degVal req st
    (out.1, RealROMState.mk (rebuildCache q deltas out.2.1) out.2.2) =
      simROHandler P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α)
        idStar wStar.val deltas f degVal req ⟨rebuildCache q deltas st.1, st.2⟩ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hlen_reb : ∀ ks : List (List Bool), (rebuildCache q deltas ks).length = ks.length :=
    List.rec rfl fun _ _ ih => congrArg (· + 1) ih
  have hget (i : ℕ) (hi : i < deltas.length) :
      ∃ m ∈ deltas, (m : ZMod q) = ((deltas.getD i 0 % q : ℕ) : ZMod q) :=
    ⟨deltas[i], List.getElem_mem hi, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp [ZMod.natCast_mod]⟩
  have hmem_reb : ∀ (ks : List (List Bool)), ks.length ≤ deltas.length →
      ∀ e ∈ rebuildCache q deltas ks, ∃ m ∈ deltas, (m : ZMod q) = (e.2 : ZMod q) :=
    List.rec (fun _ _ h => nomatch h) fun _ ks ih hkl _ he =>
      (List.mem_cons.mp he).elim (· ▸ hget ks.length hkl) (ih (Nat.le_of_succ_le hkl) _)
  have hExtEq (Δ : ℕ) (hΔ : ∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) :
      P.G₀.evalPowers (P.G₀.elemLenBound d) d
        (polyDivLinear q Δ (polyProd q (uβ : ZMod q).val deltas)).1
        (qdbdhiPowersWords P d degVal α) =
      skExtract P ⟨d, ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val,
        (α - wStar).val⟩ ((wStar.val + Δ) % q) := by
    rcases hΔ with ⟨m, hm, hmEq⟩
    rw [evalPowers_polyDivLinear_eq P d degVal (uβ : ZMod q).val Δ α deltas hlen.le
      ⟨m, hm, hmEq⟩ (hmEq ▸ hbad1 m hm), skExtract_eq_encode]
    simp only [toParams, Params.extractKey, smul_smul,
      evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1,
      ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add]
    congr 3
    ring
  unfold keysROHandler simROHandler mkBdhiInput
  dsimp only
  rw [Nat.mod_eq_of_lt (ZMod.val_lt wStar), hlen_reb]
  by_cases hEq : (req.2 == idStar) = true
  · cases req.1 <;> simp [hEq]
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    cases hlu : (rebuildCache q deltas st.1).lookup req.2 with
    | some Δ =>
      have hmem : (req.2, Δ) ∈ rebuildCache q deltas st.1 := by
        obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
        simp [h]
      cases req.1
      · rfl
      · exact Prod.ext (hExtEq Δ (hmem_reb st.1 (hlen ▸ hstLen.le) _ hmem)).symm rfl
    | none =>
      simp only [hstLen, ↓reduceIte, rebuildCache]
      cases req.1
      · rfl
      · exact Prod.ext (hExtEq _ (hget st.1.length (hlen ▸ hstLen))).symm rfl

private theorem simROHandler_eq_eagerDeltaROHandler_run (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    {β : Type} (prog : FunctionOracleComp Bool β) (rem slack : ℕ) (hrem : prog.IsQueryBounded rem)
    (st : List (List Bool) × Bool) (hc : st.1.length + rem + slack ≤ degVal) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let f := polyProd q (uβ : ZMod q).val deltas
    let sk : SecretKey P :=
      ⟨d, ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val, (α - wStar).val⟩
    let toReal (s : List (List Bool) × Bool) : RealROMState := ⟨rebuildCache q deltas s.1, s.2⟩
    (ProbOracleComp.runWith (fun req s => PMF.pure
        (keysROHandler P d sk wStar idStar deltas degVal req s)) prog st).map
        (fun x => (x.1, toReal x.2)) =
      ProbOracleComp.runWith (fun req s => PMF.pure (simROHandler P (P.G₀.elemLenBound d)
        (mkBdhiInput P d degVal α) idStar wStar.val deltas f degVal req s)) prog (toReal st) ∧
    ∀ res s', (res, s') ∈ (ProbOracleComp.runWith (fun req s => PMF.pure
      (keysROHandler P d sk wStar idStar deltas degVal req s)) prog st).support →
      s'.1.length + slack ≤ degVal := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let f := polyProd q (uβ : ZMod q).val deltas
  let sk : SecretKey P :=
    ⟨d, ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val, (α - wStar).val⟩
  let toReal (s : List (List Bool) × Bool) : RealROMState := ⟨rebuildCache q deltas s.1, s.2⟩
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have h := hrem.run_interpret_bind_comm_of_invariant
    (fun req s => PMF.pure (keysROHandler P d sk wStar idStar deltas degVal req s))
    (fun (_ : Unit) req s => PMF.pure (simROHandler P (P.G₀.elemLenBound d)
      (mkBdhiInput P d degVal α) idStar wStar.val deltas f degVal req s))
    (fun _ => PMF.pure ()) toReal (fun r s => s.1.length + r + slack ≤ degVal)
    (fun _ _ hl => by omega)
    (fun _ req s hl =>
      ⟨by
          have heq := eagerDelta_eq_simROHandler_step P d degVal uβ α wStar idStar deltas hlen
            hbad1 req s (by omega)
          simpa only [PMF.pure_bind, PMF.pure_map, toReal] using
            congrArg (fun p : List Bool × RealROMState => PMF.pure ((), p.1, p.2)) heq,
        fun _ _ hs => by
          rw [← Prod.eta (keysROHandler P d sk wStar idStar deltas degVal req s)] at hs
          supp_cases hs
          have hlen' : (keysROHandler P d sk wStar idStar deltas degVal req s).2.1.length ≤
              s.1.length + 1 := by
            unfold keysROHandler
            by_cases h1 : (req.2 == idStar) = true
            · cases req.1 <;> simp [h1]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              cases (rebuildCache q deltas s.1).lookup req.2 with
              | some _ => exact Nat.le_succ _
              | none =>
                dsimp only
                split_ifs <;> simp
          omega⟩)
    hc
  refine ⟨?_, by simpa only [Nat.add_zero] using h.2⟩
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.mk.eta,
    PMF.bind_pure] using congrArg (PMF.map Prod.snd) h.1

private noncomputable def bdhiSimBody (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) (α r : ZMod (P.G₀.order d)) (β wStar : ℕ)
    (deltas : List ℕ) : Game :=
  let q := P.G₀.order d
  let inp := mkBdhiInput P d degVal α
  let cap := P.G₀.elemLenBound d
  let f := polyProd q β deltas
  let pkSim := simPublicKey P cap inp wStar f
  if bdhiBadGuard P inp pkSim f then PMF.pure false
  else
    (ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar deltas f degVal req st))
      (A.choose n st₀ (encPublicKey P pkSim)) ⟨[], false⟩).bind fun (chOut, s₁) =>
      let mNat := if bit then chOut.msg₁ else chOut.msg₀
      let ct := bdhiChallengeCt P cap inp (P.G₁.encode d (r • P.G₁.generator d))
        (P.GT.encode d ((r * α⁻¹) • P.GT.generator d)) f mNat
      (ProbOracleComp.runWith
        (fun req st => PMF.pure (simROHandler P cap inp idStar wStar deltas f degVal req st))
        (A.guess n chOut.state (encCiphertextWord ct)) s₁).bind fun (b', s₂) =>
        PMF.pure (b' && !s₂.queriedTarget)

private noncomputable def bdhiIdealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let α ← PMF.uniformOfFintype (ZMod q)
  let r ← PMF.uniformOfFintype (ZMod q)
  let β ← (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val
  let wStar ← unifVal q
  let deltas ← iidList q degVal
  bdhiSimBody P A bit n d idStar st₀ degVal α r β wStar deltas

private theorem badEvent_prob_le (q degVal : ℕ) [Fact q.Prime] :
    let law : PMF (ZMod q × List ℕ) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (iidList q degVal).map fun deltas => (α, deltas)
    law.toOuterMeasure {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨
        (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
  intro law
  let μ : PMF (ZMod q × (Fin degVal → ZMod q)) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map (α, ·)
  have hlaw : law = μ.map fun p => (p.1, List.ofFn fun i => (p.2 i).val) := by
    simp [law, μ, iidList, unifVal, PMF.iid_map, pmf_norm]
  have hiid (c : ZMod q) :
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).toOuterMeasure {v | ∃ i, v i = c} ≤
        (degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    rw [← PMF.piFin_const]
    refine (PMF.toOuterMeasure_piFin_exists_le _ fun _ => {c}).trans_eq ?_
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  have hsub : (fun p : ZMod q × (Fin degVal → ZMod q) =>
      (p.1, List.ofFn fun i => (p.2 i).val)) ⁻¹'
      {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ⊆
      Prod.fst ⁻¹' {0} ∪ (Prod.snd ⁻¹' {v | ∃ i, v i = 0} ∪ {p | ∃ i, p.2 i = -p.1}) := by
    rintro ⟨α, v⟩ (h0 | ⟨m, hm, hm0⟩ | ⟨m, hm, hm0⟩)
    · exact Or.inl h0
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact Or.inr (Or.inl ⟨i, by simpa [ZMod.natCast_zmod_val] using hm0⟩)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact Or.inr (Or.inr ⟨i, eq_neg_of_add_eq_zero_right
        (by simpa [ZMod.natCast_zmod_val] using hm0)⟩)
  have h1 : μ.toOuterMeasure (Prod.fst ⁻¹' {0}) = (q : ℝ≥0∞)⁻¹ := by
    have hm : μ.map Prod.fst = PMF.uniformOfFintype (ZMod q) := by
      simp [μ, pmf_norm]
    rw [← PMF.toOuterMeasure_map_apply, hm, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card]
  have h2 : μ.toOuterMeasure (Prod.snd ⁻¹' {v | ∃ i, v i = 0}) ≤
      (degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    have hm : μ.map Prod.snd = PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal := by
      simp [μ, pmf_norm, PMF.bind_const, PMF.map_id]
    rw [← PMF.toOuterMeasure_map_apply, hm]
    exact hiid 0
  have h3 : μ.toOuterMeasure {p | ∃ i, p.2 i = -p.1} ≤ (degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    rw [show μ = (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map (α, ·) from rfl,
      PMF.toOuterMeasure_bind_apply]
    calc ∑' α, _ ≤ ∑' α, (PMF.uniformOfFintype (ZMod q)) α * ((degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun α => mul_le_mul_of_nonneg_left
            (by rw [PMF.toOuterMeasure_map_apply]; exact hiid (-α)) zero_le
      _ = (degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine ((MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1.le
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add h2 h3))))).trans_eq ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

private theorem bdhiChallengeCt_eq_skEncryptWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal mNat : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α r wStar : ZMod (P.G₀.order d))
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0) (hα : α ≠ 0) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let pk := (skKeyGenPair P d
      ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
    let f := polyProd q (uβ : ZMod q).val deltas
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    bdhiChallengeCt P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α)
        (P.G₁.encode d (r • P.G₁.generator d)) (P.GT.encode d ((r * α⁻¹) • P.GT.generator d))
        f mNat =
      skEncryptWord P pk wStar.val (r * α⁻¹).val mWord := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let f := polyProd q (uβ : ZMod q).val deltas
  have hev : Polynomial.evalCoeffList α (f.map Nat.cast) =
      (f.headD 0 : ZMod q) + α * Polynomial.evalCoeffList α (f.tail.map Nat.cast) := by
    rw [Polynomial.evalCoeffList_headD_add_tail]
    cases f <;> simp
  dsimp only [skKeyGenPair]
  rw [bdhiChallengeCt_eq P d degVal (uβ : ZMod q).val mNat α r (r * α⁻¹) deltas hlen.le]
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, P.GT.smul_encode, ZMod.natCast_zmod_val]
  rw [skEncryptWord_eq P d ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q)
    (α - wStar) wStar.val (r * α⁻¹).val ((mNat : ZMod q) • P.GT.generator d)]
  simp only [Params.encrypt, toParams, ZMod.natCast_zmod_val, ← add_smul, sub_add_cancel,
    map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul]
  congr 1
  · congr 2
    rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
  · congr 2
    have hprod := evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1
    have hα' : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    linear_combination -(r * α⁻¹) * (hev - hprod) -
      (r * Polynomial.evalCoeffList α (f.tail.map Nat.cast)) * hα'

private theorem skEagerDeltas_pointwise_eq_bdhiIdeal (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (α r wStar : ZMod (P.G₀.order d)) (uβ : (ZMod (P.G₀.order d))ˣ)
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hgood : ¬ (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0) ∨
      (∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0)))
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) [Fact (P.G₀.order d).Prime] :
    let q := P.G₀.order d
    let hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
      fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
    skEagerDeltaBody P A bit n d idStar st₀ degVal (uβ * deltaUnitProd α deltas hbad1)
      α wStar (r * α⁻¹) deltas =
    bdhiSimBody P A bit n d idStar st₀ degVal α r (uβ : ZMod q).val wStar.val deltas := by
  let q := P.G₀.order d
  have hα : α ≠ 0 := fun h => hgood (Or.inl h)
  have hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
    fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
  let u := uβ * deltaUnitProd α deltas hbad1
  let pk := (skKeyGenPair P d (u : ZMod q).val (α - wStar).val).1
  let inp := mkBdhiInput P d degVal α
  let f := polyProd q (uβ : ZMod q).val deltas
  have hguard := bad_guard_iff P d degVal uβ α wStar deltas hlen.le hgood
  have hpk : simPublicKey P (P.G₀.elemLenBound d) inp wStar.val f = pk := by
    rw [simPublicKey_eq P d degVal (uβ : ZMod q).val α wStar deltas hlen.le,
      evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1]
    simp [pk, u, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode]
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d (u : ZMod q).val (α - wStar).val
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  unfold skEagerDeltaBody bdhiSimBody
  dsimp only [q, hbad1, u, pk, inp, f] at hguard hpk hq₁ hq₂ ⊢
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte, hpk]
  obtain ⟨hrun₁, hinv₁⟩ := simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar idStar
    deltas hlen hbad1 (A.choose n st₀ (encPublicKey P pk)) deg₁ deg₂ hq₁ ([], false)
    (by simpa using hdeg)
  dsimp only [rebuildCache] at hrun₁
  rw [← hrun₁]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  rw [bdhiChallengeCt_eq_skEncryptWord P d degVal mNat uβ α r wStar deltas hlen hbad1 hα]
  have ⟨hu, hv⟩ := skEncryptWord_encoded P d (u : ZMod q).val (α - wStar).val wStar.val
    (r * α⁻¹).val mNat
  have hqG := hq₂ ([], false) _ chOut s₁ hs₁ _ hu hv
  have hs1Len := hinv₁ chOut s₁ hs₁
  have hrun₂ := (simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar idStar deltas hlen
    hbad1 (A.guess n chOut.state (encCiphertextWord _)) deg₂ 0 hqG s₁ (by omega)).1
  simpa only [PMF.map, Function.comp_def, pmf_norm] using
    congrArg (PMF.map fun x : Bool × RealROMState => x.1 && !x.2.queriedTarget) hrun₂

private theorem closeTo_skEagerDeltasInner_bdhiIdealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) :
    CloseTo (skEagerDeltasInner P A bit n d idStar st₀ degVal)
      (bdhiIdealInner P A bit n d idStar st₀ degVal)
      (((2 * degVal + 1 : ℕ) : ℝ≥0∞) / P.G₀.order d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let law : PMF (ZMod q × List ℕ) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (iidList q degVal).map fun deltas => (α, deltas)
  let bad : Set (ZMod q × List ℕ) :=
    {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)}
  have hlhs : skEagerDeltasInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
            skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar r' deltas := by
    unfold skEagerDeltasInner
    simp only [law, pmf_norm]
    pmf_swap
  have hrhs : bdhiIdealInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
            bdhiSimBody P A bit n d idStar st₀ degVal α r (uβ : ZMod q).val wStar.val deltas := by
    unfold bdhiIdealInner
    simp only [law, unifVal, pmf_norm]
    pmf_swap
  rw [hlhs, hrhs]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on law _ _ bad fun ⟨α, deltas⟩ hmem hbad => ?_).mono
    (badEvent_prob_le q degVal)
  have hlen : deltas.length = degVal := by
    simp only [law, iidList] at hmem
    supp_cases hmem with ⟨_, v, ⟨u, -, rfl⟩, -, rfl⟩
    exact List.length_ofFn
  have hα : α ≠ 0 := fun h => hbad (Or.inl h)
  have hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
    fun m hm h => hbad (Or.inr (Or.inr ⟨m, hm, h⟩))
  dsimp only
  relabel_uniform ← (Equiv.mulRight₀ α⁻¹ (inv_ne_zero hα)) with r
  relabel_uniform ← (Equiv.mulRight (deltaUnitProd α deltas hbad1)) with uβ
  peel_binds wStar
  exact skEagerDeltas_pointwise_eq_bdhiIdeal P A bit n d idStar st₀ deg₁ deg₂ degVal hdeg
    α r wStar uβ deltas hlen hbad hq

/-! ### Hop 4 (`bdhiIdealInner` vs `qDbdhiRealGame`) and concrete/asymptotic theorems -/

private noncomputable def qDbdhiRealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (deg : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game := do
  let q := P.G₀.order d
  let α ← PMF.uniformOfFintype (ZMod q)
  let r ← (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod q)
  let β ← ProbComp.eval (P.G₀.sampleNonzeroExp n d)
  let wStar ← ProbComp.eval (P.G₀.sampleExp n d)
  let deltas ← ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))
  bdhiSimBody P A bit n d idStar st₀ (deg n) α r β wStar deltas

private theorem closeTo_bdhiIdealInner_qDbdhiRealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (deg : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) :
    CloseTo (bdhiIdealInner P A bit n d idStar st₀ (deg n))
      (qDbdhiRealInner P A bit deg n d idStar st₀)
      (((deg n + 3 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (P.G₀.order d : ℝ≥0∞)⁻¹) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hq0 : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  unfold bdhiIdealInner qDbdhiRealInner
  simp only [PMF.monad_bind_eq_bind]
  peel_binds α
  generalize bdhiSimBody P A bit n d idStar st₀ (deg n) α = B
  have hR : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      ((P.G₀.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) :=
    (Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => by
      rw [PMF.bind_map]
      exact P.G₀.advantage_bind_sampleNonzeroExp_le n d test).symm
  refine (hR.bind fun r _ =>
    (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).symm.bind fun β _ =>
      (closeTo_sampleExp_uniformVal P.G₀ n d).symm.bind fun wStar _ =>
        (CloseTo.iid_replicate (closeTo_sampleExp_uniformVal P.G₀ n d).symm (deg n)).bind_left
          (B r β wStar)).mono (le_of_eq ?_)
  simp only [ENNReal.coe_add, ENNReal.coe_inv hq0, ENNReal.coe_natCast, Nat.cast_add, add_mul]
  ring

private theorem advantage_skSelectiveROM_bit_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ)
    (deg₁ deg₂ : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (hq : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      QueryBoundedAt P A n d t.2 deg₁ deg₂) :
    Game.advantage (skSelectiveROMGame P setup A bit n)
        (P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg bit A) n) ≤
      ((2 * deg n + 7 : ℕ) : ℝ≥0) / 2 ^ n +
        ((2 * deg n + 2 : ℕ) : ℝ≥0) *
          (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hrealEq : P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg bit A) n =
      (setup n).bind fun d => (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        qDbdhiRealInner P A bit deg n d idStar st₀ := by
    unfold PairingGroupFamily.qDbdhiRealGame qdbdhiAdversary qdbdhiTail qDbdhiRealInner bdhiSimBody
    simp only [apply_ite ProbComp.eval, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, P.G₁.smul_encode, P.GT.smul_encode, smul_smul]
    peel_binds d
    pmf_swap
  rw [show skSelectiveROMGame P setup A bit n = (setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        skRealInner P A bit n d idStar st₀ from rfl, hrealEq]
  refine P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d hd => ?_
  have hq0 : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  peel_binds t
  have h1 := closeTo_skRealInner_idealInner P A bit n d t.1 t.2 deg₁ deg₂ (hq d hd t t_mem)
  rw [skEagerWStarInner_eq_eagerDeltas P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg
    (hq d hd t t_mem)] at h1
  have h2 := closeTo_skEagerDeltasInner_bdhiIdealInner P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg
    (hq d hd t t_mem)
  have h3 := closeTo_bdhiIdealInner_qDbdhiRealInner P A bit deg n d t.1 t.2
  game_trans (bdhiIdealInner P A bit n d t.1 t.2 (deg n)) using [h1.trans h2, h3]
  have hcast : ((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) ≤ ((deg n + 4 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.add_le_add_right hdeg 4
  calc _ ≤ ((deg n + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        ((2 * deg n + 1 : ℕ) : ℝ≥0∞) / P.G₀.order d +
        (((deg n + 3 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (P.G₀.order d : ℝ≥0∞)⁻¹) := by
          gcongr
    _ = _ := by
          simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hq0, ENNReal.coe_natCast,
            ENNReal.coe_ofNat, ENNReal.coe_one, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat]
          ring

/-- Concrete security reduction for selective-ID ROM Sakai–Kasahara IBE against
`PairingGroupFamily.QDBDHI`: for any security parameter `n` at which all `choose`/`guess` queries
of `A` are bounded by `deg₁ + deg₂ ≤ deg n`, the IND-sID-CPA advantage of `A` is bounded by the
two `qdbdhiAdversary` advantages plus the dyadic and expected inverse-order losses. -/
theorem advantage_skSelectiveROM_le_bounded (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (n : ℕ)
    (deg₁ deg₂ : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (hq : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ pk : PublicKey P, pk.desc = d →
        (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
        (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
        (A.choose n t.2 (encPublicKey P pk)).IsQueryBounded deg₁ ∧
        ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
          (out₁ : ChoiceOut ℕ) (st₁ : σ),
          (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
            (A.choose n t.2 (encPublicKey P pk)) s₀).support →
          ∀ ct : CiphertextWord,
            (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
            (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
            (A.guess n out₁.state (encCiphertextWord ct)).IsQueryBounded deg₂) :
    Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n) ≤
      Game.advantage (P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg false A) n)
        (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg false A) n) +
      Game.advantage (P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg true A) n)
        (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg true A) n) +
      ((4 * deg n + 14 : ℕ) : ℝ≥0) / 2 ^ n +
      ((4 * deg n + 4 : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hF := advantage_skSelectiveROM_bit_le P deg setup A false n deg₁ deg₂ hdeg hq
  have hT := advantage_skSelectiveROM_bit_le P deg setup A true n deg₁ deg₂ hdeg hq
  have hrand : Game.advantage
      (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg false A) n)
      (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg true A) n) = 0 := by
    rw [qDbdhiRandomGame_false_eq_true, Game.advantage_self]
  game_trans
    (P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg false A) n),
    (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg false A) n),
    (P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg true A) n),
    (P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg true A) n)
    using [hF, le_rfl, hrand.le, (Game.advantage_comm _ _).le, Game.advantage_comm _ _ ▸ hT]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rfl

/-- Original selective-ID ROM `IND-sID-CPA` security step under the library-novel asymmetric
`PairingGroupFamily.QDBDHI` assumption (quantified over polynomially bounded degree schedules):
for any polynomially sized parameter setup, word-level Sakai–Kasahara IBE with exponent-encoded
target-group messages (`mNat ↦ mNat • gT` in `P.GT`, where `skDecrypt` recovers the `P.GT`
element word `P.GT.encode d ((mNat : ZMod q) • gT)`) satisfies `SKSelectiveROMSecure`. -/
theorem skSelectiveROMSecure_of_qdbdhi (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg → P.QDBDHI deg setup)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    SKSelectiveROMSecure P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetupLen
  obtain ⟨c₀, k₀, h0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, h1⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cT, kT, hT⟩ := P.GT.toFamily.exists_length_encode_le
  let descB (n : ℕ) := c_s * (n + 1) ^ k_s
  let pkLen (n : ℕ) := 2 * descB n + 4 * (c₀ * (descB n + 1) ^ k₀) +
    2 * (c₁ * (descB n + 1) ^ k₁) + 6
  let ctLen (n : ℕ) := 2 * (c₁ * (descB n + 1) ^ k₁) + cT * (descB n + 1) ^ kT + 2
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hbounds⟩ :=
    hA.exists_poly_query_bounds (pkLen := pkLen) (ctLen := ctLen)
      (by dsimp [pkLen, descB]; fun_prop) (by dsimp [ctLen, descB]; fun_prop)
  obtain ⟨c_1, k_1, hc1⟩ := polynomiallyBounded_iff_le.mp hQ₁
  obtain ⟨c_2, k_2, hc2⟩ := polynomiallyBounded_iff_le.mp hQ₂
  let k := max k_1 k_2
  let deg : ℕ → ℕ := fun n => (c_1 + c_2) * (n + 1) ^ k + 1
  have hdeg_poly : PolynomiallyBounded deg := by dsimp [deg]; fun_prop
  have hdeg_pt : ComputableInPolyTime deg encUnary encUnary := by realize_ppt [deg]
  have hdeg_sum (n : ℕ) : Q₁ n + Q₂ n ≤ deg n := by
    have h1' := (hc1 n).trans (Nat.mul_le_mul_left c_1 (Nat.pow_le_pow_right (Nat.succ_pos n)
      (le_max_left k_1 k_2)))
    have h2' := (hc2 n).trans (Nat.mul_le_mul_left c_2 (Nat.pow_le_pow_right (Nat.succ_pos n)
      (le_max_right k_1 k_2)))
    dsimp [deg]
    nlinarith
  have hadvF := hQDBDHI deg hdeg_poly (qdbdhiAdversary P deg false A)
    (isPPT_qdbdhiAdversary P deg hdeg_pt false A hA)
  have hadvT := hQDBDHI deg hdeg_poly (qdbdhiAdversary P deg true A)
    (isPPT_qdbdhiAdversary P deg hdeg_pt true A hA)
  have hinv := (hQDBDHI (fun _ => 0) (by fun_prop)).negligible_expected_inv_order
  have hq (n : ℕ) (d : P.G₀.Desc) (hd : d ∈ (setup n).support) (t : List Bool × List Bool)
      (ht : t ∈ (ProbComp.eval (A.target n)).support) :
      QueryBoundedAt P A n d t.2 (Q₁ n) (Q₂ n) := by
    intro pk hpkd ⟨x, hxg⟩ ⟨y, hyp⟩
    have hdl : (P.G₀.encDesc d).length ≤ descB n := hs n d hd
    have hmono {a c e : ℕ} (h : a ≤ c * ((P.G₀.encDesc d).length + 1) ^ e) :
        a ≤ c * (descB n + 1) ^ e := h.trans (by gcongr)
    have hpkLen : (encPublicKey P pk).length ≤ pkLen n := by
      have : (P.G₀.encode d x).length ≤ c₀ * (descB n + 1) ^ k₀ := hmono (h0 d x)
      have : (P.G₁.encode d y).length ≤ c₁ * (descB n + 1) ^ k₁ := hmono (h1 d y)
      dsimp only [pkLen]
      enc_len [encPublicKey_apply, hpkd, hxg, hyp]
    obtain ⟨hC, hG⟩ := hbounds n n le_rfl t ht (encPublicKey P pk) hpkLen
    refine ⟨hC, fun s₀ oracle out₁ st₁ hout ct ⟨u, hu⟩ ⟨v, hv⟩ => hG s₀ oracle out₁ st₁ hout
      (encCiphertextWord ct) ?_⟩
    have : (P.G₁.encode d u).length ≤ c₁ * (descB n + 1) ^ k₁ := hmono (h1 d u)
    have : (P.GT.encode d v).length ≤ cT * (descB n + 1) ^ kT := hmono (hT d v)
    dsimp only [ctLen]
    enc_len [encCiphertextWord_apply, hu, hv]
  negligible using fun n =>
    advantage_skSelectiveROM_le_bounded P deg setup A n (Q₁ n) (Q₂ n) (hdeg_sum n) (hq n)

end Cslib.Crypto.SakaiKasaharaIBE
