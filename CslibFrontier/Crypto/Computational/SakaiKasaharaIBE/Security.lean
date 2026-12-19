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
import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop.ROReprogram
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

/-- Private word-level `r`-rerandomized BDHI bundle used internally by `qdbdhiAdversary`. -/
private structure BdhiWordInput (P : PairingGroupFamily) where
  desc : P.G₀.Desc
  g₁Powers : List (List Bool)
  uWord : List Bool
  wWord : List Bool
  candWord : List Bool

private enc_structure encBdhiWordInput (P : PairingGroupFamily) : BdhiWordInput P where
  desc : P.G₀.encDesc,
  g₁Powers : (encList encBits),
  uWord : encBits,
  wWord : encBits,
  candWord : encBits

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
    (f : List ℕ) (mNat : ℕ) : CiphertextWord :=
  let d := inp.desc
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let tailWord := P.G₀.evalPowers cap d f.tail inp.g₁Powers
  let mask := P.GT.add (d, P.GT.smul (d, f.headD 0, inp.candWord),
    P.pairEncoded (d, tailWord, inp.wWord))
  ⟨inp.wWord, P.GT.add (d, mWord, mask)⟩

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

/-- Private two-stage simulation tail of `qdbdhiAdversary` after sampling `(idStar, st₀, r, β,
wStar, deltas)`. -/
private structure QdbdhiCtx (P : PairingGroupFamily) where
  secParam : ℕ
  inp : BdhiWordInput P
  idStar : List Bool
  st₀ : List Bool
  β : ℕ
  wStar : ℕ
  deltas : List ℕ

private enc_structure encQdbdhiCtx (P : PairingGroupFamily) : QdbdhiCtx P where
  secParam : encUnary,
  inp : (encBdhiWordInput P),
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
    let ct := bdhiChallengeCt P cap x.inp f mNat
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
    let inp : BdhiWordInput P :=
      ⟨d, powers₀.map (P.G₀.encode d), P.G₁.encode d u₁,
        P.G₁.smul (d, r, P.G₁.toFamily.encode d (P.G₁.generator d)),
        P.GT.smul (d, r, P.GT.encode d T)⟩
    qdbdhiTail P deg bit A ⟨n, inp, idStar, st₀, β, wStar, deltas⟩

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

private theorem computableInPolyTime_simPublicKey (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : QdbdhiCtx P =>
      simPublicKey P (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar
        (polyProd (P.G₀.order x.inp.desc) x.β x.deltas))
      (encQdbdhiCtx P) (encPublicKey P) := by
  realize_ppt [simPublicKey]

private theorem computableInPolyTime_bdhiChallengeCt (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : BdhiWordInput P × List ℕ × ℕ =>
        bdhiChallengeCt P (P.G₀.elemLenBound x.1.desc) x.1 x.2.1 x.2.2)
      (encProd (encBdhiWordInput P) (encProd (encList encNat) encNat)) encCiphertextWord := by
  realize_ppt [bdhiChallengeCt]

private theorem computableInPolyTime_simROHandler (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun q : SimRoPar P × (Bool × List Bool) × RealROMState =>
        simROHandler P (P.G₀.elemLenBound q.1.inp.desc) q.1.inp q.1.idStar q.1.wStar
          q.1.deltas q.1.f q.1.deg q.2.1 q.2.2)
      (encHandlerCall (encSimRoPar P) encBool encRealROMState)
      (encProd encBits encRealROMState) := by
  realize_ppt [simROHandler, encHandlerCall]

private theorem simROHandler_growth (P : PairingGroupFamily) (cap : ℕ) (inp : BdhiWordInput P)
    (idStar : List Bool) (wStar : ℕ) (deltas f : List ℕ) (degVal : ℕ)
    (req : Bool × List Bool) (st : RealROMState) :
    (encRealROMState (simROHandler P cap inp idStar wStar deltas f degVal req st).2).length ≤
      (encRealROMState st).length +
        (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
  have hq : 0 < P.G₀.order inp.desc := (P.G₀.prime_order inp.desc).pos
  have hcons (Δ : ℕ) :
      (encRealROMState ⟨(req.2, Δ % P.G₀.order inp.desc) :: st.cache, st.queriedTarget⟩).length ≤
        (encRealROMState st).length +
          (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
    have hm : (encNat (Δ % P.G₀.order inp.desc)).length ≤ (encNat (P.G₀.order inp.desc)).length :=
      length_encNat_mono (Nat.mod_lt Δ hq).le
    enc_len [encRealROMState_apply]
  have htrue : (encRealROMState ⟨st.cache, true⟩).length ≤
      (encRealROMState st).length +
        (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
    enc_len [encRealROMState_apply]
  unfold simROHandler
  dsimp only
  by_cases h1 : (req.2 == idStar) = true
  · simp only [h1, ↓reduceIte]
    cases req.1
    · exact Nat.le_add_right _ _
    · exact htrue
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases st.cache.lookup req.2 with
    | some _ => exact Nat.le_add_right _ _
    | none =>
      dsimp only
      by_cases hlt : st.cache.length < degVal
      · simp only [hlt, ↓reduceIte]; exact hcons _
      · simp only [hlt, ↓reduceIte]; exact Nat.le_add_right _ _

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
  have hhandler : IsPPTOn (encHandlerCall encC encBool encRealROMState)
      (encProd encBits encRealROMState) (fun ⟨a, req, st⟩ =>
        let p := parFn a
        pure (simROHandler P (P.G₀.elemLenBound p.inp.desc) p.inp p.idStar p.wStar
          p.deltas p.f p.deg req st)) := by
    have _ := computableInPolyTime_simROHandler P
    have _ := hpar
    realize_ppt [encHandlerCall]
  let growth (a : Caller) (w : List Bool) : ℕ :=
    8 * w.length + 4 * (encNat (P.G₀.order (parFn a).inp.desc)).length + 16
  refine hprog.run_interpret_preprocess_of_bounded_growth hprepare hhandler hinitial
    (fun _ _ => True) (fun _ => trivial) (growth := growth) ?_ fun a req st _ res hres => ?_
  · have hordLen : ComputableInPolyTime (fun x : Caller × List Bool =>
        (encNat (P.G₀.order (parFn x.1).inp.desc)).length) (encProd encC encBits) encUnary := by
      have _ := hpar; realize_ppt
    have hwLen : ComputableInPolyTime (fun x : Caller × List Bool => x.2.length)
        (encProd encC encBits) encUnary := by realize_ppt
    have _ := hordLen.polyBounded
    have _ := hwLen.polyBounded
    dsimp only [growth]
    growth_poly
  · supp_cases hres
    exact ⟨trivial, simROHandler_growth P _ _ _ _ _ _ _ req st⟩

private theorem isPPTOn_qdbdhiTail (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (hA : A.IsPPT encNat) :
    IsPPTOn (encQdbdhiCtx P) encBool (qdbdhiTail P deg bit A) := by
  have hpk := computableInPolyTime_simPublicKey P
  have hct := computableInPolyTime_bdhiChallengeCt P
  have hpar1 : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      (⟨x.inp, x.idStar, x.wStar, x.deltas,
        polyProd (P.G₀.order x.inp.desc) x.β x.deltas, deg x.secParam⟩ : SimRoPar P))
      (encQdbdhiCtx P) (encSimRoPar P) := by realize_ppt
  have hstage1 : IsPPTOn (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState) (fun x =>
      let q := P.G₀.order x.inp.desc; let cap := P.G₀.elemLenBound x.inp.desc
      let f := polyProd q x.β x.deltas; let pkSim := simPublicKey P cap x.inp x.wStar f
      (ProbOracleComp.runState (A.choose x.secParam x.st₀ (encPublicKey P pkSim))
        (fun req st => pure (simROHandler P cap x.inp x.idStar x.wStar x.deltas f
          (deg x.secParam) req st))).run ⟨[], false⟩) :=
    isPPTOn_simRunStage P hA.choose
      (fun x => (x.secParam, x.st₀, encPublicKey P (simPublicKey P (P.G₀.elemLenBound x.inp.desc)
        x.inp x.wStar (polyProd (P.G₀.order x.inp.desc) x.β x.deltas))))
      (by realize_ppt [encGuessInput]) _ hpar1 (fun _ => ⟨[], false⟩) (by realize_ppt)
  have hprep2 : ComputableInPolyTime
      (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState =>
        (p.1.secParam, p.2.1.state, encCiphertextWord (bdhiChallengeCt P
          (P.G₀.elemLenBound p.1.inp.desc) p.1.inp
          (polyProd (P.G₀.order p.1.inp.desc) p.1.β p.1.deltas)
          (if bit then p.2.1.msg₁ else p.2.1.msg₀))))
      (encProd (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState)) encGuessInput := by
    have _ : ComputableInPolyTime (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState =>
        if bit then p.2.1.msg₁ else p.2.1.msg₀)
        (encProd (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState)) encNat := by
      cases bit <;> dsimp only [encChoiceOut] <;> realize_ppt
    dsimp only [encGuessInput, encChoiceOut]
    realize_ppt
  have hstage2 : IsPPTOn (encProd (encQdbdhiCtx P) (encProd (encChoiceOut encNat) encRealROMState))
      (encProd encBool encRealROMState) (fun p =>
      let x := p.1; let chOut := p.2.1; let s₁ := p.2.2
      let q := P.G₀.order x.inp.desc; let cap := P.G₀.elemLenBound x.inp.desc
      let f := polyProd q x.β x.deltas
      let ct := bdhiChallengeCt P cap x.inp f (if bit then chOut.msg₁ else chOut.msg₀)
      (ProbOracleComp.runState (A.guess x.secParam chOut.state (encCiphertextWord ct))
        (fun req st => pure (simROHandler P cap x.inp x.idStar x.wStar x.deltas f
          (deg x.secParam) req st))).run s₁) :=
    isPPTOn_simRunStage P hA.guess _ hprep2
      (fun p => ⟨p.1.inp, p.1.idStar, p.1.wStar, p.1.deltas,
        polyProd (P.G₀.order p.1.inp.desc) p.1.β p.1.deltas, deg p.1.secParam⟩)
      (hpar1.comp (by fun_prop)) (fun p => p.2.2) (by fun_prop)
  have hguard : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      let f := polyProd (P.G₀.order x.inp.desc) x.β x.deltas
      bdhiBadGuard P x.inp (simPublicKey P (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar f) f)
      (encQdbdhiCtx P) encBool := by
    realize_ppt [bdhiBadGuard]
  exact ((ComputableInPolyTime.const (encIn := encQdbdhiCtx P) false).isPPTOn.cond hguard
    (IsPPTOn.bind_with hstage1 (IsPPTOn.bind_with hstage2 (by realize_ppt))))

/-- The reduction `qdbdhiAdversary` is uniform strict-PPT whenever `deg` is computable in
polynomial time in unary and `A` is uniform strict-(oracle)-PPT. -/
theorem isPPT_qdbdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (hA : A.IsPPT encNat) :
    (qdbdhiAdversary P deg bit A).IsPPT := by
  have _ := P.encQDBDHIInput_secParam_polyTime .id'
  have _ := P.encQDBDHIInput_groupParameters_polyTime .id'
  have _ := P.encQDBDHIInput_leftOne_polyTime .id'
  have _ := P.encQDBDHIInput_targetChallenge_polyTime .id'
  have _ := P.encQDBDHIInput_powers₀_bits
  have _ := hA.target
  have _ := isPPTOn_qdbdhiTail P deg hdeg bit A hA
  realize_ppt [PairingGroupFamily.QDBDHIDistinguisher.IsPPT, qdbdhiAdversary]

/-! ### Algebraic lemmas for polynomial simulation -/

/-- Encoded `QDBDHI` power list `[g₀, α • g₀, ..., α^degVal • g₀]`. -/
private noncomputable abbrev qdbdhiPowersWords (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (α : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.ofFn fun i : Fin (degVal + 1) => (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)

/-- Word-level rerandomized BDHI bundle constructed from scalars `(α, r, cand)`. -/
private noncomputable def mkBdhiInput (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal : ℕ)
    (α r cand : ZMod (P.G₀.order d)) : BdhiWordInput P :=
  ⟨d, qdbdhiPowersWords P d degVal α, P.G₁.encode d (α • P.G₁.generator d),
    P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d (cand • P.GT.generator d)⟩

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

private theorem polyDivLinear_rem_zmod_eq_zero {q β Δ : ℕ} (hq : 0 < q) (deltas : List ℕ)
    (hmem : ∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) :
    ((polyDivLinear q Δ (polyProd q β deltas)).2 : ZMod q) = 0 := by
  have hev1 := BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq (polyProd q β deltas)
    (-(Δ : ZMod q))
  have hev2 := BonehBoyenSig.evalCoeffList_polyProd (β := β) hq deltas (-(Δ : ZMod q))
  rw [neg_add_cancel, zero_mul, zero_add] at hev1
  rcases hmem with ⟨m, hm, hmEq⟩
  have hprod : (List.map (fun m' : ℕ => -(Δ : ZMod q) + (m' : ZMod q)) deltas).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, by rw [hmEq, neg_add_cancel]⟩)
  rw [← hev1, hev2, hprod, mul_zero]

private theorem evalPowers_polyProd_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyProd (P.G₀.order d) β deltas)
      (qdbdhiPowersWords P d degVal α) =
      P.G₀.encode d (Polynomial.evalCoeffList α
        ((polyProd (P.G₀.order d) β deltas).map Nat.cast) • P.G₀.generator d) :=
  P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d) α
    (P.G₀.generator d) (degVal + 1) _
    ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1))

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
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hlen' : (polyDivLinear (P.G₀.order d) Δ (polyProd (P.G₀.order d) β deltas)).1.length ≤
      degVal + 1 :=
    (BonehBoyenSig.polyDivLinear_quot_length_le _).trans
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1))
  dsimp only
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d) α
    (P.G₀.generator d) (degVal + 1) _ hlen']
  congr 2
  have hev := BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq
    (polyProd (P.G₀.order d) β deltas) α
  rw [polyDivLinear_rem_zmod_eq_zero (β := β) hq deltas hmem, add_zero] at hev
  rw [hev, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem simPublicKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α wStar r cand : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    simPublicKey P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α r cand) wStar.val f =
      ⟨d, P.G₀.encode d (Polynomial.evalCoeffList α (f.map Nat.cast) • P.G₀.generator d),
        P.G₁.encode d ((α - wStar) • P.G₁.generator d)⟩ := by
  have hwlt : wStar.val < P.G₀.order d := ZMod.val_lt wStar
  dsimp only [simPublicKey, mkBdhiInput]
  congr 1
  · exact evalPowers_polyProd_eq P d degVal β α deltas hlen
  · simp only [P.G₁.smul_encode, P.G₁.add_encode, Nat.mod_eq_of_lt hwlt,
      Nat.cast_sub hwlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← add_smul, sub_eq_add_neg]

private theorem bdhiChallengeCt_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β mNat : ℕ)
    (α r cand : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    bdhiChallengeCt P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α r cand) f mNat =
      ⟨P.G₁.encode d (r • P.G₁.generator d),
        P.GT.encode d (((mNat : ZMod q) + (f.headD 0 : ZMod q) * cand +
          r * Polynomial.evalCoeffList α (f.tail.map Nat.cast)) • P.GT.generator d)⟩ := by
  have hlen' : (polyProd (P.G₀.order d) β deltas).tail.length ≤ degVal + 1 := by
    have := BonehBoyenSig.polyProd_length_le (P.G₀.order d) β deltas
    rw [List.length_tail]; omega
  unfold bdhiChallengeCt mkBdhiInput
  dsimp only
  rw [P.G₀.evalPowers_ofFn (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d) α
    (P.G₀.generator d) (degVal + 1) _ hlen', P.pairEncoded_encode, P.pair_smul_smul,
    P.pair_generator]
  simp only [P.GT.smul_encode, P.GT.add_encode, smul_smul]
  congr 2
  rw [← add_smul, ← add_smul]
  congr 1; ring

private theorem bad_guard_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal : ℕ)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
    let inp := mkBdhiInput P d degVal α r cand
    let f := polyProd q (uβ : ZMod q).val deltas
    let pkSim := simPublicKey P (P.G₀.elemLenBound d) inp wStar.val f
    bdhiBadGuard P inp pkSim f = true ↔
      (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod q) = 0) ∨ (∃ m ∈ deltas, α + (m : ZMod q) = 0)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hpk := simPublicKey_eq P d degVal (uβ : ZMod (P.G₀.order d)).val α wStar r cand deltas hlen
  have h0₁ : P.G₁.encode d 0 =
      P.G₁.encode d ((0 : ZMod (P.G₀.order d)) • P.G₁.generator d) := by rw [zero_smul]
  have h0₀ : P.G₀.encode d 0 =
      P.G₀.encode d ((0 : ZMod (P.G₀.order d)) • P.G₀.generator d) := by rw [zero_smul]
  have hhead0 : Polynomial.evalCoeffList (0 : ZMod (P.G₀.order d))
      ((polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas).map Nat.cast) =
      ((polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas).headD 0 :
        ZMod (P.G₀.order d)) := by
    rw [Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
    cases polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas <;> simp
  dsimp only
  rw [bdhiBadGuard, hpk]
  change ((P.G₁.encode d (α • P.G₁.generator d) == P.G₁.encode d 0) ||
    decide ((polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas).headD 0 %
      P.G₀.order d = 0) ||
    (P.G₀.encode d (Polynomial.evalCoeffList α
      ((polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas).map Nat.cast) •
      P.G₀.generator d) == P.G₀.encode d 0)) = true ↔ _
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]
  rw [h0₁, h0₀, (P.G₁.encode_injective d).eq_iff,
    (P.G₁.toFamily.smul_generator_injective d).eq_iff, (P.G₀.encode_injective d).eq_iff,
    (P.G₀.smul_generator_injective d).eq_iff, ← Nat.dvd_iff_mod_eq_zero,
    ← ZMod.natCast_eq_zero_iff, ← hhead0, BonehBoyenSig.evalCoeffList_polyProd hq,
    BonehBoyenSig.evalCoeffList_polyProd hq, ZMod.natCast_zmod_val, mul_eq_zero, mul_eq_zero,
    or_iff_right uβ.ne_zero, or_iff_right uβ.ne_zero, List.prod_eq_zero_iff, List.prod_eq_zero_iff]
  simp

private theorem skEncryptWord_encoded (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s wStar r' : ZMod (P.G₀.order d)) (mNat : ℕ) :
    let pk := (skKeyGenPair P d β.val s.val).1
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    let ct := skEncryptWord P pk wStar.val r'.val mWord
    (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) ∧
      ∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v := by
  refine ⟨⟨r' • (s • P.G₁.generator d + wStar • P.G₁.generator d), ?_⟩,
    ⟨(mNat : ZMod (P.G₀.order d)) • P.GT.generator d + (r' * β) • P.GT.generator d, ?_⟩⟩
  · simp [skEncryptWord, skKeyGenPair, P.G₁.smul_encode, P.G₁.add_encode]
  · simp [skEncryptWord, skKeyGenPair, P.G₀.smul_encode, P.GT.smul_encode, P.GT.add_encode,
      P.pairEncoded_encode, map_smul, P.pair_generator, smul_smul]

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
  let inp0 := mkBdhiInput P d (deg n) α (r : ZMod (P.G₀.order d)) 0
  let f := polyProd (P.G₀.order d) β deltas
  let pkSim := simPublicKey P (P.G₀.elemLenBound d) inp0 wStar f
  let ro := fun req st => PMF.pure (simROHandler P (P.G₀.elemLenBound d) inp0 idSt.1 wStar deltas
    f (deg n) req st)
  let run (b : Bool) (z : ZMod (P.G₀.order d)) : Game :=
    if bdhiBadGuard P inp0 pkSim f then PMF.pure false
    else
      (ProbOracleComp.runWith ro (A.choose n idSt.2 (encPublicKey P pkSim)) ⟨[], false⟩).bind
        fun chOutS => (ProbOracleComp.runWith ro (A.guess n chOutS.1.state (encCiphertextWord
          (bdhiChallengeCt P (P.G₀.elemLenBound d)
            (mkBdhiInput P d (deg n) α (r : ZMod (P.G₀.order d)) ((r : ZMod (P.G₀.order d)) * z))
            f (if b then chOutS.1.msg₁ else chOutS.1.msg₀)))) chOutS.2).bind
          fun res => PMF.pure (res.1 && !res.2.queriedTarget)
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (run false)) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (run true)
  dsimp only [run]
  by_cases hg : bdhiBadGuard P inp0 pkSim f = true
  · simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hc₀ : (f.headD 0 : ZMod (P.G₀.order d)) ≠ 0 := fun h0 => hg (by
      have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      simp only [bdhiBadGuard, inp0, mkBdhiInput, hmod, decide_true, Bool.or_true, Bool.true_or])
    pmf_hoist (ProbOracleComp.runWith ro (A.choose n idSt.2 (encPublicKey P pkSim)) ⟨[], false⟩)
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

/-! ### Statistical closeness helpers and Hop 1 (real to ideal `RandomOracle.answer`) -/

private theorem closeTo_natCast_val {q : ℕ} {μ : PMF ℕ} {ν : PMF (ZMod q)}
    {ε : ℝ≥0∞} (hclose : CloseTo (μ.map (Nat.cast : ℕ → ZMod q)) ν ε)
    (hlt : ∀ w ∈ μ.support, w < q) :
    CloseTo μ (ν.map ZMod.val) ε := by
  have hm : (μ.map (Nat.cast : ℕ → ZMod q)).map ZMod.val = μ := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure μ]
    exact PMF.bind_congr_on_support _ _ _ fun w hw => by
      simp [ZMod.val_natCast_of_lt (hlt w hw)]
  simpa only [hm] using hclose.map ZMod.val

private theorem closeTo_sampleExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) :=
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  closeTo_natCast_val (F.closeTo_uniform_sampleExp n d).symm
    fun _ hw => F.lt_order_of_mem_support_sampleExp hw

private theorem closeTo_sampleNonzeroExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleNonzeroExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)
      (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa only [PMF.map_comp, Function.comp_def] using
    closeTo_natCast_val (F.closeTo_sampleNonzeroExp_units n d)
      fun _ hw => (F.mem_support_sampleNonzeroExp n d hw).2

private theorem closeTo_sampleNonzeroExp_uniform (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
  refine (Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => ?_).symm
  rw [PMF.bind_map]
  exact F.advantage_bind_sampleNonzeroExp_le n d test

/-- Canonical `ZMod q` uniform distribution on `ℕ` (via `ZMod.val`). -/
private noncomputable abbrev unifVal (q : ℕ) [NeZero q] : PMF ℕ :=
  (PMF.uniformOfFintype (ZMod q)).map ZMod.val

/-- State of the mathematical ideal random oracle (`RandomOracle.Cache`) + target-extraction flag.
-/
private abbrev IdealROMState := RandomOracle.Cache (fun _ : List Bool => ℕ) × Bool

private noncomputable def idealROHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : IdealROMState) :
    PMF (List Bool × IdealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 then
    if req.2 == idStar then PMF.pure ([], (st.1, true))
    else
      (RandomOracle.answer (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.1).map
        fun (w, c') => (skExtract P sk w, (c', st.2))
  else
    (RandomOracle.answer (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.1).map
      fun (w, c') => (encNat w, (c', st.2))

private theorem closeTo_bind_map_right {α β γ : Type*} {μ : PMF α} {ν : PMF β} {ε δ : ℝ≥0∞}
    {m : β → α} (h₁ : CloseTo μ (ν.map m) ε) {f : α → PMF γ} {g : β → PMF γ}
    (h₂ : ∀ b ∈ ν.support, CloseTo (f (m b)) (g b) δ) :
    CloseTo (μ.bind f) (ν.bind g) (ε + δ) := by
  have h : CloseTo (μ.bind f) ((ν.map m).bind f) ε := h₁.bind_left f
  rw [PMF.bind_map] at h
  exact h.trans (CloseTo.bind_right ν h₂)

private theorem closeTo_bind_map_left {α β γ : Type*} {μ : PMF α} {ν : PMF β} {ε δ : ℝ≥0∞}
    {m : α → β} (h₁ : CloseTo (μ.map m) ν ε) {f : α → PMF γ} {g : β → PMF γ}
    (h₂ : ∀ a ∈ μ.support, CloseTo (f a) (g (m a)) δ) :
    CloseTo (μ.bind f) (ν.bind g) (δ + ε) := by
  have h : CloseTo ((μ.map m).bind g) (ν.bind g) ε := h₁.bind_left g
  rw [PMF.bind_map] at h
  exact (CloseTo.bind_right μ h₂).trans h

private noncomputable def idealListROHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 then
    if req.2 == idStar then PMF.pure ([], ⟨st.cache, true⟩)
    else
      (Cslib.memoize (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache).map fun (w, c') =>
        (skExtract P sk w, ⟨c', st.queriedTarget⟩)
  else
    (Cslib.memoize (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache).map fun (w, c') =>
      (encNat w, ⟨c', st.queriedTarget⟩)

private theorem closeTo_realROHandler_idealList (P : PairingGroupFamily) (n : ℕ)
    (idStar : List Bool) (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    CloseTo (ProbComp.eval (realROHandler P n idStar sk req st))
      (idealListROHandler P idStar sk req st) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hmem := closeTo_memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n sk.desc))
    (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache
    (closeTo_sampleExp_uniformVal P.G₀ n sk.desc)
  unfold realROHandler idealListROHandler
  split_ifs with h1 h2
  · exact (CloseTo.refl _).mono zero_le
  · have hlhs : ProbComp.eval (do
          let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
          return (skExtract P sk w, (⟨c', st.queriedTarget⟩ : RealROMState))) =
        (Cslib.memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n sk.desc)) req.2 st.cache).map
          fun (w, c') => (skExtract P sk w, (⟨c', st.queriedTarget⟩ : RealROMState)) := by
      rw [realLookupOrSample, ProbComp.eval_bind, ProbComp.eval_memoize]
      simp [PMF.map, ProbComp.eval_pure, Function.comp_def]
    rw [hlhs]
    exact hmem.map fun (w, c') =>
      (skExtract P sk w, RealROMState.mk c' st.queriedTarget)
  · have hlhs : ProbComp.eval (do
          let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
          return (encNat w, (⟨c', st.queriedTarget⟩ : RealROMState))) =
        (Cslib.memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n sk.desc)) req.2 st.cache).map
          fun (w, c') => (encNat w, (⟨c', st.queriedTarget⟩ : RealROMState)) := by
      rw [realLookupOrSample, ProbComp.eval_bind, ProbComp.eval_memoize]
      simp [PMF.map, ProbComp.eval_pure, Function.comp_def]
    rw [hlhs]
    exact hmem.map fun (w, c') =>
      (encNat w, RealROMState.mk c' st.queriedTarget)

private theorem idealListROHandler_map_ofList (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    (idealListROHandler P idStar sk req st).map
        (fun x => (x.1, (RandomOracle.ofList x.2.cache, x.2.queriedTarget))) =
      idealROHandler P idStar sk req (RandomOracle.ofList st.cache, st.queriedTarget) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hm := RandomOracle.memoize_map_ofList (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache
  unfold idealListROHandler idealROHandler
  split_ifs with h1 h2
  · simp [pmf_norm]
  · simp only [← hm, pmf_norm]
  · simp only [← hm, pmf_norm]

private theorem skKeyGenPair_encoded (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d)) :
    let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
    pk.desc = d ∧ (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) ∧
      ∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y :=
  ⟨rfl, ⟨(uβ : ZMod (P.G₀.order d)) • P.G₀.generator d, by simp [skKeyGenPair, P.G₀.smul_encode]⟩,
    ⟨s • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩⟩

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

private noncomputable def skIdealExpInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let uβ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩
  let (chOut, s₁) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
    (A.choose n st₀ (encPublicKey P pk)) (fun _ => none, false)
  let (wStar, c₂) ← RandomOracle.answer (fun _ => unifVal (P.G₀.order d)) idStar s₁.1
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let ct := skEncryptWord P pk wStar r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
    (A.guess n chOut.state (encCiphertextWord ct)) (c₂, s₁.2)
  return (b' && !s₃.2)

private noncomputable def skIdealListInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let uβ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩
  let (chOut, s₁) ← ProbOracleComp.runWith (idealListROHandler P idStar sk)
    (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩
  let (wStar, c₂) ← Cslib.memoize (fun _ => unifVal (P.G₀.order d)) idStar s₁.cache
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let ct := skEncryptWord P pk wStar r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith (idealListROHandler P idStar sk)
    (A.guess n chOut.state (encCiphertextWord ct)) ⟨c₂, s₁.queriedTarget⟩
  return (b' && !s₃.queriedTarget)

private theorem skIdealListInner_eq_idealExpInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) :
    skIdealListInner P A bit n d idStar st₀ = skIdealExpInner P A bit n d idStar st₀ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let toIdeal (st : RealROMState) : IdealROMState :=
    (RandomOracle.ofList st.cache, st.queriedTarget)
  unfold skIdealListInner skIdealExpInner
  peel_binds uβ s
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  have hsim {β : Type} (prog : FunctionOracleComp Bool β) (st : RealROMState) :=
    ProbOracleComp.runWith_map_state (idealListROHandler P idStar sk)
      (idealROHandler P idStar sk) toIdeal (idealListROHandler_map_ofList P idStar sk) prog st
  have h1 := hsim (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩
  rw [show toIdeal ⟨[], false⟩ = (fun _ => none, false) from rfl] at h1
  dsimp only
  rw [← h1]
  simp only [pmf_norm]
  peel_binds chOutS
  rw [← RandomOracle.memoize_map_ofList (fun _ => unifVal q) idStar chOutS.2.cache]
  simp only [pmf_norm]
  peel_binds wc r'
  let mNat := if bit then chOutS.1.msg₁ else chOutS.1.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let ct := skEncryptWord P pk wc.1 r'.val mWord
  have h2 := congrArg (PMF.map fun x : Bool × IdealROMState => x.1 && !x.2.2)
    (hsim (A.guess n chOutS.1.state (encCiphertextWord ct)) ⟨wc.2, chOutS.2.queriedTarget⟩)
  simpa only [toIdeal, PMF.map, Function.comp_def, pmf_norm] using h2

private theorem closeTo_skRealInner_idealInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ : ℕ)
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) :
    CloseTo (skRealInner P A bit n d idStar st₀) (skIdealExpInner P A bit n d idStar st₀)
      (((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  rw [← skIdealListInner_eq_idealExpInner]
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let ε : ℝ≥0∞ := (1 / 2 ^ n : ℝ≥0)
  unfold skRealInner skIdealListInner skKeyGen
  simp only [pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState]
  have hnorm : ε + (ε + ((deg₁ : ℝ≥0∞) * ε + (ε + (ε + (deg₂ : ℝ≥0∞) * ε)))) =
      ((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ε := by simp only [Nat.cast_add, add_mul]; ring
  refine (closeTo_bind_map_right (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d)
    fun uβ _ => closeTo_bind_map_right (closeTo_sampleExp_uniformVal P.G₀ n d) fun s _ => ?_).mono
      (le_of_eq hnorm)
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d uβ s
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  have hc₁ := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (closeTo_realROHandler_idealList P n idStar sk) hq₁ ⟨[], false⟩
  refine hc₁.bind fun ⟨chOut, s₁⟩ hsupp => ?_
  have hcLookup : CloseTo (ProbComp.eval (realLookupOrSample P n d idStar s₁.cache))
      (Cslib.memoize (fun _ => unifVal q) idStar s₁.cache) ε := by
    rw [realLookupOrSample, ProbComp.eval_memoize]
    exact closeTo_memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n d))
      (fun _ => unifVal q) idStar s₁.cache (closeTo_sampleExp_uniformVal P.G₀ n d)
  refine hcLookup.bind fun ⟨wStar, c₂⟩ _ => ?_
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  have hcEnc : CloseTo (ProbComp.eval (skEncrypt P n pk wStar mNat))
      ((PMF.uniformOfFintype (ZMod q)).map fun r' : ZMod q =>
        skEncryptWord P pk wStar r'.val mWord) ε := by
    have h := (closeTo_sampleExp_uniformVal P.G₀ n d).map fun r => skEncryptWord P pk wStar r mWord
    simp only [PMF.map, Function.comp_def, pmf_norm] at h
    unfold skEncrypt
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, pmf_norm]
    exact h
  refine closeTo_bind_map_right hcEnc fun r' _ => ?_
  have ⟨hu, hv⟩ := skEncryptWord_encoded P d uβ s (wStar : ZMod q) r' mNat
  have hct_eq : skEncryptWord P pk (wStar : ZMod q).val r'.val mWord =
      skEncryptWord P pk wStar r'.val mWord := by
    unfold skEncryptWord
    dsimp only [pk, skKeyGenPair]
    simp only [P.G₁.smul_encode, ZMod.natCast_zmod_val]
  rw [hct_eq] at hu hv
  have hqG := hq₂ ⟨[], false⟩ (idealListROHandler P idStar sk) chOut s₁ hsupp
    (skEncryptWord P pk wStar r'.val mWord) hu hv
  have hc₂ := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (closeTo_realROHandler_idealList P n idStar sk) hqG ⟨c₂, s₁.queriedTarget⟩
  have hmap := hc₂.map fun res => res.1 && !res.2.queriedTarget
  simp only [PMF.map, Function.comp_def, pmf_norm] at hmap
  exact hmap

/-! ### Hop 2a (lazy `RandomOracle.answer` to eager `wStar`) -/

private noncomputable def eagerWStarHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc))
    (req : Bool × List Bool) (st : RealROMState) : PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.2 == idStar then
    if req.1 then PMF.pure ([], ⟨st.cache, true⟩)
    else PMF.pure (encNat wStar.val, st)
  else
    (Cslib.memoize (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache).map fun (w, c') =>
      (if req.1 then skExtract P sk w else encNat w, ⟨c', st.queriedTarget⟩)

private noncomputable def preloadWStar (q : ℕ) [NeZero q] (idStar : List Bool)
    (st : IdealROMState) : PMF (ℕ × IdealROMState) :=
  (RandomOracle.answer (fun _ => unifVal q) idStar st.1).map fun (w, c') => (w, (c', st.2))

private theorem preloadWStar_step (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : IdealROMState) :
    let q := P.G₀.order sk.desc
    have : NeZero q := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
    ((idealROHandler P idStar sk req st).bind fun (a, s') =>
      (preloadWStar q idStar s').map fun p => (a, p)) =
    ((preloadWStar q idStar st).bind fun (wStar, t) =>
      (idealROHandler P idStar sk req t).map fun (a, t') => (a, (wStar, t'))) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  let q := P.G₀.order sk.desc
  unfold idealROHandler preloadWStar
  by_cases h1 : req.1 <;> by_cases h2 : req.2 == idStar
  · simp [h1, h2, PMF.map, pmf_norm]
  all_goals
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, pmf_norm]
    ro_reprogram

private def embedWStarState (idStar : List Bool) (wStar : ℕ) (st : RealROMState) : IdealROMState :=
  (Function.update (RandomOracle.ofList st.cache) idStar (some wStar), st.queriedTarget)

private theorem eagerWStarHandler_step_embed (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) (req : Bool × List Bool)
    (st : RealROMState) :
    (eagerWStarHandler P idStar sk wStar req st).map
        (fun x => (x.1, embedWStarState idStar wStar.val x.2)) =
      idealROHandler P idStar sk req (embedWStarState idStar wStar.val st) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  let q := P.G₀.order sk.desc
  unfold eagerWStarHandler idealROHandler embedWStarState
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases req.1 <;> simp [RandomOracle.answer, pmf_norm]
  · have hbeq : (req.2 == idStar) = false := beq_false_of_ne hEq
    have hm := RandomOracle.memoize_map_ofList (fun _ => unifVal q) req.2 st.cache
    have hu := RandomOracle.answer_update_of_ne (fun _ => unifVal q) hEq wStar.val
      (RandomOracle.ofList st.cache)
    dsimp only [q] at hm hu
    cases req.1 <;> simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hu, ← hm, pmf_norm]

private noncomputable def skEagerWStarInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let uβ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩
  let wStar ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let (chOut, s₁) ← ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
    (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let ct := skEncryptWord P pk wStar.val r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
    (A.guess n chOut.state (encCiphertextWord ct)) s₁
  return (b' && !s₃.queriedTarget)

private theorem skIdealExpInner_eq_eagerWStar (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) :
    skIdealExpInner P A bit n d idStar st₀ = skEagerWStarInner P A bit n d idStar st₀ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  unfold skIdealExpInner skEagerWStarInner
  peel_binds uβ s
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  let O' : Bool × List Bool → StateT (ℕ × IdealROMState) PMF (List Bool) :=
    fun req ⟨w, st⟩ => (idealROHandler P idStar sk req st).map fun (a, t') => (a, (w, t'))
  have hpre := ProbOracleComp.runWith_simulation (idealROHandler P idStar sk) O'
    (preloadWStar q idStar) (preloadWStar_step P idStar sk)
    (A.choose n st₀ (encPublicKey P pk)) (fun _ => none, false)
  have hpre0 : preloadWStar q idStar (fun _ => none, false) =
      (PMF.uniformOfFintype (ZMod q)).map fun wStar =>
        (wStar.val, embedWStarState idStar wStar.val ⟨[], false⟩) := by
    simp [preloadWStar, RandomOracle.answer, unifVal, embedWStarState, pmf_norm]
  have hlift (wStar : ZMod q) :=
    (ProbOracleComp.runWith_map_state (eagerWStarHandler P idStar sk wStar) O'
      (fun st => (wStar.val, embedWStarState idStar wStar.val st))
      (fun req st => by
        simp only [O', ← eagerWStarHandler_step_embed P idStar sk wStar req st,
          PMF.map_comp, Function.comp_def])
      (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩).symm
  have hguess (wStar : ZMod q) (chOut : ChoiceOut ℕ) (s₁ : RealROMState) (ct : CiphertextWord) :
      (ProbOracleComp.runWith (idealROHandler P idStar sk)
        (A.guess n chOut.state (encCiphertextWord ct))
        (embedWStarState idStar wStar.val s₁)).map (fun x => x.1 && !x.2.2) =
      (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
        (A.guess n chOut.state (encCiphertextWord ct)) s₁).map
        (fun x => x.1 && !x.2.queriedTarget) := by
    have hsim := ProbOracleComp.runWith_map_state (eagerWStarHandler P idStar sk wStar)
      (idealROHandler P idStar sk) (embedWStarState idStar wStar.val)
      (eagerWStarHandler_step_embed P idStar sk wStar)
      (A.guess n chOut.state (encCiphertextWord ct)) s₁
    simpa only [embedWStarState, PMF.map_comp, Function.comp_def] using
      (congrArg (PMF.map fun x : Bool × IdealROMState => x.1 && !x.2.2) hsim).symm
  trans (((ProbOracleComp.runWith (idealROHandler P idStar sk)
      (A.choose n st₀ (encPublicKey P pk)) (fun _ => none, false)).bind fun x =>
      (preloadWStar q idStar x.2).map (x.1, ·)).bind fun (chOut, wStar, t₁) =>
      let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
        P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        let ct := encCiphertextWord (skEncryptWord P pk wStar r'.val mWord)
        (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.state ct) t₁).map
          fun x => x.1 && !x.2.2)
  · simp only [preloadWStar, PMF.map, Function.comp_def, pmf_norm]
    rfl
  · rw [hpre, hpre0]
    simp only [pmf_norm]
    peel_binds wStar
    rw [hlift wStar]
    simp only [pmf_norm]
    peel_binds chOutS r'
    exact hguess wStar chOutS.1 chOutS.2 _

/-! ### Hop 2b (eager `wStar` to eager `deltas` via reverse-tape simulation) -/

private def eagerDeltaROHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (deltas : List ℕ) (degVal : ℕ) (req : Bool × List Bool) (st : RealROMState) :
    List Bool × RealROMState :=
  let q := P.G₀.order d
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  if req.2 == idStar then
    if req.1 then ([], ⟨st.cache, true⟩)
    else (encNat wStar.val, st)
  else
    let reply (Δ : ℕ) : List Bool :=
      if req.1 then skExtract P sk ((wStar.val + Δ) % q)
      else encNat ((wStar.val + Δ) % q)
    match st.cache.lookup req.2 with
    | some Δ => (reply Δ, st)
    | none =>
      if st.cache.length < degVal then
        let Δ := deltas.getD st.cache.length 0 % q
        (reply Δ, ⟨(req.2, Δ) :: st.cache, st.queriedTarget⟩)
      else ([], st)

private def relTapeRep (q : ℕ) (wStar : ZMod q) (st : RealROMState) : RealROMState :=
  ⟨st.cache.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val), st.queriedTarget⟩

private noncomputable def relTapeExp (q : ℕ) [NeZero q] (wStar : ZMod q) (degVal : ℕ)
    (st : RealROMState) : PMF (List ℕ) :=
  ((PMF.iid (unifVal q) (degVal - st.cache.length)).map List.ofFn).map fun rest =>
    ((relTapeRep q wStar st).cache.reverse.map Prod.snd) ++ rest

private theorem relTape_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) (req : Bool × List Bool) (st : RealROMState)
    (hlen : st.cache.length < degVal) (hc : ∀ e ∈ st.cache, e.2 < P.G₀.order d) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    ((eagerWStarHandler P idStar sk wStar req st).bind fun x =>
      (relTapeExp q wStar degVal x.2).map fun deltas => (deltas, x.1, relTapeRep q wStar x.2)) =
    ((relTapeExp q wStar degVal st).bind fun deltas =>
      (PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req
        (relTapeRep q wStar st))).map fun y => (deltas, y.1, y.2)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  have hsub_add (w : ℕ) (hw : w < P.G₀.order d) :
      (wStar.val + ((w : ZMod (P.G₀.order d)) - wStar).val) % P.G₀.order d = w := by
    rw [← ZMod.val_natCast (n := q), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, add_sub_cancel, ZMod.val_natCast_of_lt hw]
  unfold eagerWStarHandler eagerDeltaROHandler
  by_cases hEq : (req.2 == idStar) = true
  · cases req.1 <;> simp [hEq, relTapeExp, relTapeRep, PMF.map, pmf_norm]
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    have hlk : (relTapeRep (P.G₀.order d) wStar st).cache.lookup req.2 =
        (st.cache.lookup req.2).map fun w : ℕ => ((w : ZMod (P.G₀.order d)) - wStar).val :=
      List.lookup_map_snd st.cache (fun w : ℕ => ((w : ZMod (P.G₀.order d)) - wStar).val) req.2
    cases hlu : st.cache.lookup req.2 with
    | some w =>
      have hmem : (req.2, w) ∈ st.cache := by
        obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
        simp [h]
      simp only [Cslib.memoize_of_some _ _ _ _ hlu, relTapeExp, hlk, hlu, Option.map_some,
        hsub_add w (hc _ hmem), PMF.map, Function.comp_def, pmf_norm]
    | none =>
      have hsub : degVal - st.cache.length = (degVal - (st.cache.length + 1)) + 1 := by omega
      have hsucc : (PMF.iid (unifVal q) ((degVal - (st.cache.length + 1)) + 1)).map List.ofFn =
          (unifVal q).bind fun x =>
            ((PMF.iid (unifVal q) (degVal - (st.cache.length + 1))).map List.ofFn).map
              (x :: ·) := by simp [PMF.iid, pmf_norm, List.ofFn_succ]
      simp only [Cslib.memoize_of_none _ _ _ hlu, relTapeExp]
      conv_rhs => rw [hsub, hsucc]
      simp only [unifVal, pmf_norm]
      relabel_uniform ← (Equiv.addLeft wStar) with Δ
      refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
      have hΔ : ((((wStar + Δ).val : ℕ) : ZMod q) - wStar).val = Δ.val := by simp
      have hget : ((relTapeRep q wStar st).cache.reverse.map Prod.snd ++
          Δ.val :: List.ofFn rest).getD (relTapeRep q wStar st).cache.length 0 % q = Δ.val := by
        rw [← show ((relTapeRep q wStar st).cache.reverse.map Prod.snd).length =
            (relTapeRep q wStar st).cache.length by simp,
          List.getD_append_cons_length, Nat.mod_eq_of_lt (ZMod.val_lt Δ)]
      have hadd : (wStar.val + Δ.val) % q = (wStar + Δ).val := by rw [← ZMod.val_add]
      have hltΔ : (relTapeRep q wStar st).cache.length < degVal := by simpa [relTapeRep] using hlen
      dsimp only [q] at hget hadd hltΔ
      rw [hlk, hlu]
      simp only [Option.map_none, hltΔ, ↓reduceIte, hget, hadd, Equiv.coe_addLeft]
      simp only [relTapeRep, hΔ, List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.singleton_append, List.append_assoc, Function.comp_def]

private theorem eagerWStarHandler_step_inv (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) (req : Bool × List Bool)
    (st : RealROMState) (hc : ∀ e ∈ st.cache, e.2 < P.G₀.order sk.desc)
    {a : List Bool} {s' : RealROMState}
    (hs : (a, s') ∈ (eagerWStarHandler P idStar sk wStar req st).support) :
    s'.cache.length ≤ st.cache.length + 1 ∧ ∀ e ∈ s'.cache, e.2 < P.G₀.order sk.desc := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  unfold eagerWStarHandler at hs
  by_cases hEq : (req.2 == idStar) = true
  · simp only [hEq, ↓reduceIte] at hs
    supp_cases hs <;> exact ⟨Nat.le_succ _, hc⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hs
    supp_cases hs with ⟨⟨w, c'⟩, hmem, -, rfl⟩
    refine ⟨RandomOracle.length_le_of_mem_support_memoize _ _ _ hmem,
      (RandomOracle.memoize_invariant (fun _ => unifVal (P.G₀.order sk.desc))
        (fun _ v => v < P.G₀.order sk.desc) req.2 st.cache (fun e he => hc e he)
        (fun v hv => by supp_cases hv with ⟨z, -, rfl⟩; exact ZMod.val_lt z)
        (w, c') hmem).2⟩

private theorem runWith_relTape (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) {β : Type} (prog : FunctionOracleComp Bool β) (rem slack : ℕ)
    (hrem : prog.IsQueryBounded rem) (st : RealROMState)
    (hlen : st.cache.length + rem + slack ≤ degVal) (hc : ∀ e ∈ st.cache, e.2 < P.G₀.order d) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    ((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar) prog st).bind fun x =>
      (relTapeExp q wStar degVal x.2).map fun deltas => (deltas, x.1, relTapeRep q wStar x.2)) =
    ((relTapeExp q wStar degVal st).bind fun deltas =>
      (ProbOracleComp.runWith (fun req s => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar
        deltas degVal req s)) prog (relTapeRep q wStar st)).map fun y => (deltas, y.1, y.2)) ∧
    ∀ res s', (res, s') ∈ (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
      prog st).support → s'.cache.length + slack ≤ degVal ∧ ∀ e ∈ s'.cache, e.2 < q := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩
  dsimp only
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have h := hrem.run_interpret_bind_comm_of_invariant
    (eagerWStarHandler P idStar sk wStar)
    (fun deltas req s => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req s))
    (relTapeExp (P.G₀.order d) wStar degVal) (relTapeRep (P.G₀.order d) wStar)
    (fun r s => s.cache.length + r + slack ≤ degVal ∧ ∀ e ∈ s.cache, e.2 < P.G₀.order d)
    (fun _ _ ⟨hl, hc⟩ => ⟨by omega, hc⟩)
    (fun _ req s ⟨hl, hc⟩ =>
      ⟨relTape_step P d uβ α wStar idStar degVal req s (by omega) hc,
        fun _ _ hs => let ⟨hl', hc'⟩ := eagerWStarHandler_step_inv P idStar sk wStar req s hc hs
          ⟨by omega, hc'⟩⟩)
    ⟨hlen, hc⟩
  exact ⟨h.1, fun res s' hs => by simpa only [Nat.add_zero] using h.2 res s' hs⟩

private noncomputable def skEagerDeltaBody (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ)
    (α wStar r' : ZMod (P.G₀.order d)) (deltas : List ℕ) : Game :=
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1
  (ProbOracleComp.runWith (fun req st => PMF.pure
    (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
    (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩).bind fun (chOut, s₁) =>
    let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
      P.GT.toFamily.encode d (P.GT.generator d))
    let ct := skEncryptWord P pk wStar.val r'.val mWord
    (ProbOracleComp.runWith (fun req st => PMF.pure
      (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
      (A.guess n chOut.state (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
      PMF.pure (b' && !s₃.queriedTarget)

private noncomputable def skEagerDeltasInner (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let α ← PMF.uniformOfFintype (ZMod q)
  let deltas ← (PMF.iid (unifVal q) degVal).map List.ofFn
  let r' ← PMF.uniformOfFintype (ZMod q)
  skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar r' deltas

private theorem skEagerWStarInner_eq_eagerDeltas (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq : QueryBoundedAt P A n d st₀ deg₁ deg₂) :
    skEagerWStarInner P A bit n d idStar st₀ =
      skEagerDeltasInner P A bit n d idStar st₀ degVal := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  unfold skEagerWStarInner skEagerDeltasInner skEagerDeltaBody
  simp only [pmf_norm]
  peel_binds uβ
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
  peel_binds wStar
  relabel_uniform ← (Equiv.subRight wStar) with α
  let pk := (skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  change ((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
      (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩).bind fun (chOut, s₁) =>
      let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
        P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
          (A.guess n chOut.state (encCiphertextWord (skEncryptWord P pk wStar.val r'.val mWord)))
          s₁).bind fun (b', s₃) => PMF.pure (b' && !s₃.queriedTarget)) = _
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d uβ (α - wStar)
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  obtain ⟨h1, h1_inv⟩ := runWith_relTape P d uβ α wStar idStar degVal
    (A.choose n st₀ (encPublicKey P pk)) deg₁ deg₂ hq₁ ⟨[], false⟩ (by simpa using hdeg) (by simp)
  have hrel0 : relTapeExp q wStar degVal ⟨[], false⟩ =
      (PMF.iid (unifVal q) degVal).map List.ofFn := by
    simp only [relTapeExp, relTapeRep, List.map_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.sub_zero]
    exact PMF.map_id _
  rw [hrel0] at h1
  trans (((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
      (A.choose n st₀ (encPublicKey P pk)) ⟨[], false⟩).bind fun x =>
      (relTapeExp q wStar degVal x.2).map fun deltas => (deltas, x.1, relTapeRep q wStar x.2)).bind
      fun (deltas, chOut, stΔ₁) =>
      let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
        P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar
          idStar deltas degVal req st))
          (A.guess n chOut.state (encCiphertextWord (skEncryptWord P pk wStar.val r'.val mWord)))
          stΔ₁).bind fun (b', s₃) => PMF.pure (b' && !s₃.queriedTarget))
  · simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
    obtain ⟨hl1, hc1⟩ := h1_inv chOut s₁ hs₁
    pmf_swap with r'
    let mNat := if bit then chOut.msg₁ else chOut.msg₀
    let ct := skEncryptWord P pk wStar.val r'.val
      (P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d)))
    have ⟨hu, hv⟩ := skEncryptWord_encoded P d uβ (α - wStar) wStar r' mNat
    have hqG := hq₂ ⟨[], false⟩ (eagerWStarHandler P idStar sk wStar) chOut s₁ hs₁ ct hu hv
    have h2 := (runWith_relTape P d uβ α wStar idStar degVal
      (A.guess n chOut.state (encCiphertextWord ct)) deg₂ 0 hqG s₁ (by omega) hc1).1
    have hpost := congrArg (PMF.map fun x : List ℕ × Bool × RealROMState =>
      x.2.1 && !x.2.2.queriedTarget) h2
    simp only [relTapeRep, PMF.map, Function.comp_def, PMF.bind_const, pmf_norm] at hpost
    exact hpost
  · rw [h1]
    simp only [relTapeRep, List.map_nil, pmf_norm]
    pmf_swap

/-! ### Hop 3 (eager `deltas` vs `bdhiIdealInner` via `Bad` event) -/

private theorem eagerDelta_eq_simROHandler_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    (req : Bool × List Bool) (st : RealROMState) (hstLen : st.cache.length < degVal)
    (hstMem : ∀ e ∈ st.cache,
      ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let f := polyProd q (uβ : ZMod q).val deltas
    simROHandler P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α r cand)
        idStar wStar.val deltas f degVal req st =
      eagerDeltaROHandler P d (uβ * deltaUnitProd α deltas hbad1) α wStar idStar deltas degVal
        req st := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let f := polyProd q (uβ : ZMod q).val deltas
  have hprod_eq := evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1
  have hExtEq (Δ : ℕ) (hΔ : ∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) :
      P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyDivLinear q Δ f).1
        (qdbdhiPowersWords P d degVal α) =
      skExtract P ⟨d, ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val,
        (α - wStar).val⟩ ((wStar.val + Δ) % q) := by
    rcases hΔ with ⟨m, hm, hmEq⟩
    have hne : α + (Δ : ZMod q) ≠ 0 := by rw [← hmEq]; exact hbad1 m hm
    rw [evalPowers_polyDivLinear_eq P d degVal (uβ : ZMod q).val Δ α deltas hlen.le
      ⟨m, hm, hmEq⟩ hne, skExtract_eq_encode]
    have hcast : ((α - wStar).val : ZMod q) + (((wStar.val + Δ) % q : ℕ) : ZMod q) =
        α + (Δ : ZMod q) := by
      simp only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; ring
    simp only [toParams, Params.extractKey, smul_smul]
    rw [hcast]
    simp only [hprod_eq, ZMod.natCast_zmod_val]
  unfold simROHandler eagerDeltaROHandler mkBdhiInput
  dsimp only
  rw [Nat.mod_eq_of_lt (ZMod.val_lt wStar)]
  by_cases hEq : (req.2 == idStar) = true
  · simp only [hEq, ↓reduceIte]
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    cases hlu : st.cache.lookup req.2 with
    | some Δ =>
      cases req.1
      · rfl
      · simp only [↓reduceIte]
        have hmem : (req.2, Δ) ∈ st.cache := by
          obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
          simp [h]
        exact congrArg (·, st) (hExtEq Δ (hstMem (req.2, Δ) hmem))
    | none =>
      have hlt_d : st.cache.length < deltas.length := hlen ▸ hstLen
      have hmem : ∃ m ∈ deltas, (m : ZMod q) = ((deltas.getD st.cache.length 0 % q : ℕ) : ZMod q) :=
        ⟨deltas[st.cache.length], List.getElem_mem hlt_d, by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_d]
          simp [ZMod.natCast_mod]⟩
      simp only [hstLen, ↓reduceIte]
      cases req.1
      · rfl
      · simp only [↓reduceIte]
        exact congrArg
          (·, RealROMState.mk ((req.2, deltas.getD st.cache.length 0 % q) :: st.cache)
            st.queriedTarget)
          (hExtEq (deltas.getD st.cache.length 0 % q) hmem)

private theorem eagerDeltaROHandler_step_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (deltas : List ℕ) (degVal : ℕ) (hlen : deltas.length = degVal) (req : Bool × List Bool)
    (st : RealROMState)
    (hcMem : ∀ e ∈ st.cache,
      ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    let out := eagerDeltaROHandler P d u α wStar idStar deltas degVal req st
    out.2.cache.length ≤ st.cache.length + 1 ∧
      ∀ e ∈ out.2.cache, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d)) := by
  unfold eagerDeltaROHandler
  dsimp only
  by_cases hEq : (req.2 == idStar) = true
  · simp only [hEq, ↓reduceIte]
    cases req.1 <;> exact ⟨Nat.le_succ _, hcMem⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    cases st.cache.lookup req.2 with
    | some _ => exact ⟨Nat.le_succ _, hcMem⟩
    | none =>
      dsimp only
      by_cases hlt : st.cache.length < degVal
      · simp only [hlt, ↓reduceIte]
        refine ⟨by simp, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨deltas[st.cache.length], List.getElem_mem (hlen ▸ hlt), by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hlt)]
            simp [ZMod.natCast_mod]⟩
        · exact hcMem e he
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_succ _, hcMem⟩

private theorem simROHandler_eq_eagerDeltaROHandler_run (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    {β : Type} (prog : FunctionOracleComp Bool β) (rem slack : ℕ) (hrem : prog.IsQueryBounded rem)
    (st : RealROMState) (hc : st.cache.length + rem + slack ≤ degVal)
    (hcMem : ∀ e ∈ st.cache,
      ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let f := polyProd q (uβ : ZMod q).val deltas
    ProbOracleComp.runWith (fun req s => PMF.pure (simROHandler P (P.G₀.elemLenBound d)
        (mkBdhiInput P d degVal α r cand) idStar wStar.val deltas f degVal req s)) prog st =
      ProbOracleComp.runWith (fun req s => PMF.pure (eagerDeltaROHandler P d
        (uβ * deltaUnitProd α deltas hbad1) α wStar idStar deltas degVal req s)) prog st ∧
    ∀ res s', (res, s') ∈ (ProbOracleComp.runWith (fun req s => PMF.pure
      (eagerDeltaROHandler P d (uβ * deltaUnitProd α deltas hbad1) α wStar idStar deltas degVal
        req s)) prog st).support →
      s'.cache.length + slack ≤ degVal ∧
        ∀ e ∈ s'.cache, ∃ m ∈ deltas, (m : ZMod q) = (e.2 : ZMod q) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have h := hrem.run_interpret_bind_comm_of_invariant
    (fun req s => PMF.pure (eagerDeltaROHandler P d (uβ * deltaUnitProd α deltas hbad1) α wStar
      idStar deltas degVal req s))
    (fun (_ : Unit) req s => PMF.pure (simROHandler P (P.G₀.elemLenBound d)
      (mkBdhiInput P d degVal α r cand) idStar wStar.val deltas
      (polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas) degVal req s))
    (fun _ => PMF.pure ()) id
    (fun r s => s.cache.length + r + slack ≤ degVal ∧
      ∀ e ∈ s.cache, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d)))
    (fun _ _ ⟨hl, hm⟩ => ⟨by omega, hm⟩)
    (fun _ req s ⟨hl, hm⟩ =>
      ⟨by simp only [PMF.pure_bind, PMF.pure_map, id_eq,
            eagerDelta_eq_simROHandler_step P d degVal uβ α wStar r cand idStar deltas hlen
              hbad1 req s (by omega) hm],
        fun _ _ hs => by
          rw [← Prod.eta (eagerDeltaROHandler P d _ α wStar idStar deltas degVal req s)] at hs
          supp_cases hs
          obtain ⟨hl', hm'⟩ := eagerDeltaROHandler_step_inv P d _ α wStar idStar deltas degVal
            hlen req s hm
          exact ⟨by omega, hm'⟩⟩)
    ⟨hc, hcMem⟩
  refine ⟨?_, by simpa only [Nat.add_zero] using h.2⟩
  simpa only [PMF.map, Function.comp_def, id_eq, Prod.mk.eta, PMF.bind_pure, pmf_norm] using
    (congrArg (PMF.map Prod.snd) h.1).symm

private noncomputable def bdhiSimBody (P : PairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) (α r : ZMod (P.G₀.order d)) (β wStar : ℕ)
    (deltas : List ℕ) : Game :=
  let q := P.G₀.order d
  let inp := mkBdhiInput P d degVal α r (r * α⁻¹)
  let cap := P.G₀.elemLenBound d
  let f := polyProd q β deltas
  let pkSim := simPublicKey P cap inp wStar f
  if bdhiBadGuard P inp pkSim f then PMF.pure false
  else
    (ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar deltas f degVal req st))
      (A.choose n st₀ (encPublicKey P pkSim)) ⟨[], false⟩).bind fun (chOut, s₁) =>
      let mNat := if bit then chOut.msg₁ else chOut.msg₀
      let ct := bdhiChallengeCt P cap inp f mNat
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
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let deltas ← (PMF.iid (unifVal q) degVal).map List.ofFn
  bdhiSimBody P A bit n d idStar st₀ degVal α r (uβ : ZMod q).val wStar.val deltas

private theorem badEvent_prob_le (q degVal : ℕ) [Fact q.Prime] :
    let law : PMF (ZMod q × List ℕ) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        ((PMF.iid (unifVal q) degVal).map List.ofFn).map fun deltas => (α, deltas)
    law.toOuterMeasure {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨
        (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
  intro law
  have hunif (c : ZMod q) :
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {x | x = c} = (1 : ℝ≥0∞) / q := by
    rw [show {x : ZMod q | x = c} = {c} from rfl, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card, one_div]
  have hiid (c : ZMod q) :
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).toOuterMeasure {v | ∃ i, v i = c} ≤
        (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) := by
    rw [← PMF.piFin_const]
    refine (PMF.toOuterMeasure_piFin_exists_le _ fun _ => {x | x = c}).trans_eq ?_
    simp only [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlaw : law = ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map fun v =>
        (α, List.ofFn fun i => (v i).val)) := by
    simp [law, unifVal, PMF.iid_map, pmf_norm]
  have hcond (α : ZMod q) :
      ((PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map fun v =>
        (α, List.ofFn fun i => (v i).val)).toOuterMeasure
        {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      (if α = 0 then (1 : ℝ≥0∞) else 0) +
        ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q)) := by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte]; exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
    · simp only [hα, ↓reduceIte, zero_add]
      have hsub : (fun v : Fin degVal → ZMod q => (α, List.ofFn fun i => (v i).val)) ⁻¹'
          {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ⊆
          {v | ∃ i, v i = 0} ∪ {v | ∃ i, v i = -α} := by
        rintro v (h0 | ⟨m, hm, hm0⟩ | ⟨m, hm, hm0⟩)
        · exact absurd h0 hα
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
          exact Or.inl ⟨i, by simpa [ZMod.natCast_zmod_val] using hm0⟩
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
          exact Or.inr ⟨i, eq_neg_of_add_eq_zero_right (by simpa [ZMod.natCast_zmod_val] using hm0)⟩
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add (hiid 0) (hiid (-α))))
  rw [hlaw, PMF.toOuterMeasure_bind_apply]
  calc ∑' α, (PMF.uniformOfFintype (ZMod q)) α *
        ((PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map _).toOuterMeasure _
      ≤ ∑' α, ((PMF.uniformOfFintype (ZMod q)) α * (if α = 0 then (1 : ℝ≥0∞) else 0) +
          (PMF.uniformOfFintype (ZMod q)) α *
            ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q))) :=
        tsum_le_tsum fun α => by rw [← mul_add]; gcongr; exact hcond α
    _ = ((1 : ℝ≥0∞) / q) +
        ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q)) := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [← hunif 0, PMF.toOuterMeasure_apply]
        exact tsum_congr fun a => by by_cases ha : a = 0 <;> simp [ha]
    _ = ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]; ring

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
    bdhiChallengeCt P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α r (r * α⁻¹)) f mNat =
      skEncryptWord P pk wStar.val (r * α⁻¹).val mWord := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let f := polyProd q (uβ : ZMod q).val deltas
  have hprod_eq := evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1
  have hev : Polynomial.evalCoeffList α (f.map Nat.cast) =
      (f.headD 0 : ZMod q) + α * Polynomial.evalCoeffList α (f.tail.map Nat.cast) := by
    rw [Polynomial.evalCoeffList_headD_add_tail α (f.map Nat.cast)]
    cases f <;> simp
  dsimp only
  rw [bdhiChallengeCt_eq P d degVal (uβ : ZMod q).val mNat α r (r * α⁻¹) deltas hlen.le]
  have hev' : (f.headD 0 : ZMod q) * (r * α⁻¹) +
      r * Polynomial.evalCoeffList α (f.tail.map Nat.cast) =
      r * α⁻¹ * ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q) := by
    calc (f.headD 0 : ZMod q) * (r * α⁻¹) +
          r * Polynomial.evalCoeffList α (f.tail.map Nat.cast)
        = (f.headD 0 : ZMod q) * (r * α⁻¹) +
            r * (α⁻¹ * α) * Polynomial.evalCoeffList α (f.tail.map Nat.cast) := by
          rw [inv_mul_cancel₀ hα, mul_one]
      _ = r * α⁻¹ * Polynomial.evalCoeffList α (f.map Nat.cast) := by rw [hev]; ring
      _ = r * α⁻¹ * ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q) := by rw [hprod_eq]
  simp only [skEncryptWord, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode,
    P.G₁.add_encode, P.GT.smul_encode, P.GT.add_encode, P.pairEncoded_encode, map_smul,
    LinearMap.smul_apply, P.pair_generator, smul_smul, ZMod.natCast_zmod_val, ← add_smul,
    sub_add_cancel]
  congr 1
  · congr 1; rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
  · rw [add_assoc, hev']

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
  let inp := mkBdhiInput P d degVal α r (r * α⁻¹)
  let cap := P.G₀.elemLenBound d
  let f := polyProd q (uβ : ZMod q).val deltas
  let pkSim := simPublicKey P cap inp wStar.val f
  have hguard : bdhiBadGuard P inp pkSim f = false :=
    Bool.eq_false_iff.mpr
      (mt (bad_guard_iff P d degVal uβ α wStar r (r * α⁻¹) deltas hlen.le).mp hgood)
  have hpk : pkSim = pk := by
    dsimp only [pkSim, cap, inp, f]
    rw [simPublicKey_eq P d degVal (uβ : ZMod q).val α wStar r (r * α⁻¹) deltas hlen.le,
      evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1]
    simp [pk, u, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode]
  have ⟨hpd, hpg, hppk⟩ := skKeyGenPair_encoded P d u (α - wStar)
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  unfold skEagerDeltaBody bdhiSimBody
  dsimp only [q, hbad1, u, pk, inp, cap, f, pkSim] at hguard hpk hq₁ hq₂ ⊢
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hrun₁, hinv₁⟩ := simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar r (r * α⁻¹)
    idStar deltas hlen hbad1 (A.choose n st₀ (encPublicKey P pk)) deg₁ deg₂ hq₁ ⟨[], false⟩
    (by simp; omega) (by simp)
  rw [hpk, hrun₁]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
  obtain ⟨hl1, hm1⟩ := hinv₁ chOut s₁ hs₁
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  rw [bdhiChallengeCt_eq_skEncryptWord P d degVal mNat uβ α r wStar deltas hlen hbad1 hα]
  have ⟨hu, hv⟩ := skEncryptWord_encoded P d u (α - wStar) wStar (r * α⁻¹) mNat
  have hqG := hq₂ ⟨[], false⟩ _ chOut s₁ hs₁ _ hu hv
  rw [(simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar r (r * α⁻¹) idStar deltas hlen
    hbad1 (A.guess n chOut.state (encCiphertextWord _)) deg₂ 0 hqG s₁ (by omega) hm1).1]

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
      ((PMF.iid (unifVal q) degVal).map List.ofFn).map fun deltas => (α, deltas)
  let bad : Set (ZMod q × List ℕ) :=
    {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)}
  have hlhs : skEagerDeltasInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
            skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar r' deltas := by
    unfold skEagerDeltasInner; simp only [law, pmf_norm]; pmf_swap
  have hrhs : bdhiIdealInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
            bdhiSimBody P A bit n d idStar st₀ degVal α r (uβ : ZMod q).val wStar.val deltas := by
    unfold bdhiIdealInner; simp only [law, pmf_norm]; pmf_swap
  rw [hlhs, hrhs]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on law _ _ bad fun ⟨α, deltas⟩ hmem hbad => ?_).mono
    (badEvent_prob_le q degVal)
  have hlen : deltas.length = degVal := by
    simp only [law] at hmem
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
  let r ← ProbComp.eval (P.G₀.sampleNonzeroExp n d)
  let β ← ProbComp.eval (P.G₀.sampleNonzeroExp n d)
  let wStar ← ProbComp.eval (P.G₀.sampleExp n d)
  let deltas ← ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))
  bdhiSimBody P A bit n d idStar st₀ (deg n) α (r : ZMod q) β wStar deltas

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
  have hstep :
      CloseTo
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun uβ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun wStar =>
              ((PMF.iid (unifVal (P.G₀.order d)) (deg n)).map List.ofFn).bind fun deltas =>
                B r (uβ : ZMod (P.G₀.order d)).val wStar.val deltas)
        ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun r =>
          (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun β =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun wStar =>
              (ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))).bind fun deltas =>
                B (r : ZMod (P.G₀.order d)) β wStar deltas)
        ((((P.G₀.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
          ((((deg n : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + 0) +
            ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) := by
    refine closeTo_bind_map_right (closeTo_sampleNonzeroExp_uniform P.G₀ n d) fun r _ => ?_
    refine closeTo_bind_map_left (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).symm fun uβ _ => ?_
    refine closeTo_bind_map_left (closeTo_sampleExp_uniformVal P.G₀ n d).symm fun wStar _ => ?_
    exact (CloseTo.iid_replicate (closeTo_sampleExp_uniformVal P.G₀ n d).symm (deg n)).bind
      fun deltas _ => CloseTo.refl _
  refine hstep.mono (le_of_eq ?_)
  simp only [ENNReal.coe_add, ENNReal.coe_inv hq0, ENNReal.coe_natCast, Nat.cast_add, add_mul]
  ring

private theorem qDbdhiRealGame_eq_bind (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) :
    P.qDbdhiRealGame deg setup (qdbdhiAdversary P deg bit A) n = (setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        qDbdhiRealInner P A bit deg n d idStar st₀ := by
  unfold PairingGroupFamily.qDbdhiRealGame qdbdhiAdversary qdbdhiTail qDbdhiRealInner bdhiSimBody
  simp only [apply_ite ProbComp.eval, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState, P.G₁.smul_encode, P.GT.smul_encode, smul_smul]
  peel_binds d
  pmf_swap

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
  rw [show skSelectiveROMGame P setup A bit n = (setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        skRealInner P A bit n d idStar st₀ from rfl,
    qDbdhiRealGame_eq_bind]
  refine P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d hd => ?_
  have hq0 : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  peel_binds t
  have h1 := closeTo_skRealInner_idealInner P A bit n d t.1 t.2 deg₁ deg₂ (hq d hd t t_mem)
  have h2 := skIdealExpInner_eq_eagerWStar P A bit n d t.1 t.2
  have h3 := skEagerWStarInner_eq_eagerDeltas P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg
    (hq d hd t t_mem)
  have h4 := closeTo_skEagerDeltasInner_bdhiIdealInner P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg
    (hq d hd t t_mem)
  have h5 := closeTo_bdhiIdealInner_qDbdhiRealInner P A bit deg n d t.1 t.2
  rw [h2, h3] at h1
  game_trans (bdhiIdealInner P A bit n d t.1 t.2 (deg n))
    using [h1.trans h4, h5]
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
  ring_nf; rfl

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
    dsimp [deg]; nlinarith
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
    have hpkLen : (encPublicKey P pk).length ≤ pkLen n := by
      have hx' : (P.G₀.encode d x).length ≤ c₀ * (descB n + 1) ^ k₀ :=
        (h0 d x).trans (Nat.mul_le_mul_left c₀
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₀))
      have hy' : (P.G₁.encode d y).length ≤ c₁ * (descB n + 1) ^ k₁ :=
        (h1 d y).trans (Nat.mul_le_mul_left c₁
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₁))
      dsimp only [pkLen]; enc_len [encPublicKey_apply, hpkd, hxg, hyp]
    obtain ⟨hC, hG⟩ := hbounds n n le_rfl t ht (encPublicKey P pk) hpkLen
    refine ⟨hC, fun s₀ oracle out₁ st₁ hout ct ⟨u, hu⟩ ⟨v, hv⟩ => hG s₀ oracle out₁ st₁ hout
      (encCiphertextWord ct) ?_⟩
    have hu' : (P.G₁.encode d u).length ≤ c₁ * (descB n + 1) ^ k₁ :=
      (h1 d u).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₁))
    have hv' : (P.GT.encode d v).length ≤ cT * (descB n + 1) ^ kT :=
      (hT d v).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) kT))
    dsimp only [ctLen]; enc_len [encCiphertextWord_apply, hu, hv]
  negligible using fun n =>
    advantage_skSelectiveROM_le_bounded P deg setup A n (Q₁ n) (Q₂ n) (hdeg_sum n) (hq n)

end Cslib.Crypto.SakaiKasaharaIBE
