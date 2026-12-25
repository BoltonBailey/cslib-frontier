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
Sakai-Kasahara identity-based encryption over an asymmetric `P : BiDecodablePairingGroupFamily`
directly under the library-novel asymmetric `q`-DBDHI assumption `PairingGroupFamily.QDBDHI`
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

/-- Real-world combined RO (`false`) and key-extraction (`true`) oracle handler. Extraction replies
use `encSilentOption encBits` (`[]` on target-identity queries or rejected extractions, `true :: w`
on valid extracted keys). -/
@[expose] noncomputable def realROHandler (P : PairingGroupFamily) (n : ℕ) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    ProbComp (List Bool × RealROMState) :=
  if req.1 then
    if req.2 == idStar then pure ([], ⟨st.cache, true⟩)
    else do
      let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
      return (encSilentOption encBits (skExtract P sk w), ⟨c', st.queriedTarget⟩)
  else do
    let (w, c') ← realLookupOrSample P n sk.desc req.2 st.cache
    return (encNat w, ⟨c', st.queriedTarget⟩)

/-- Experiment `bit` of selective-ID ROM `IND-sID-CPA` for word-level Sakai-Kasahara IBE over a
`BiDecodablePairingGroupFamily` with exponent-encoded target-group messages (`mNat ↦ mNat • gT` in
`P.GT`, where `m₀ ≡ m₁ [MOD q]` induce identical ciphertext distributions and `skDecrypt` recovers
`some (P.GT.encode d ((mNat : ZMod q) • gT))`) against `SelectiveIBEAdversaryOf ℕ Bool`. Aborts
with `false` if challenge encryption returns `none` (at the forbidden identity `s + wStar ≡ 0`). -/
@[expose] noncomputable def skSelectiveROMGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) :
    Game := do
  let d ← setup n
  let (idStar, st₀) ← ProbComp.eval (A.target n)
  let (pk, sk) ← ProbComp.eval (skKeyGen P.toPairingGroupFamily n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk))
      (realROHandler P.toPairingGroupFamily n idStar sk)).run ⟨[], false⟩)
  let (wStar, c₂) ← ProbComp.eval
    (realLookupOrSample P.toPairingGroupFamily n d idStar s₁.cache)
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  match ← ProbComp.eval (skEncrypt P n pk wStar mNat) with
  | none => return false
  | some ct =>
    let (b', s₃) ← ProbComp.eval
      ((ProbOracleComp.runState (A.guess n chOut.state (encCiphertextWord ct))
        (realROHandler P.toPairingGroupFamily n idStar sk)).run ⟨c₂, s₁.queriedTarget⟩)
    return (b' && !s₃.queriedTarget)

/-- Selective-ID Random Oracle Model (`IND-sID-CPA`) security for word-level Sakai-Kasahara IBE over
a `BiDecodablePairingGroupFamily` with exponent-encoded target-group messages (`mNat ↦ mNat • gT`
in `P.GT`) against uniform strict-(oracle)-PPT `SelectiveIBEAdversaryOf ℕ Bool` adversaries. -/
@[expose] def SKSelectiveROMSecure (P : BiDecodablePairingGroupFamily)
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
      if req.1 then
        true :: P.G₀.evalPowers cap inp.desc (polyDivLinear q Δ f).1 inp.g₁Powers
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
  let growth (a : Caller) (w : List Bool) : ℕ :=
    8 * w.length + 4 * (encNat (P.G₀.order (parFn a).inp.desc)).length + 16
  refine hprog.run_interpret_preprocess_of_bounded_growth (operationEncoding := encBool) hprepare
    (by realize_ppt [simROHandler, encHandlerCall]) hinitial (fun _ _ => True) (fun _ => trivial)
    (growth := growth) ?_ fun a req st _ res hres => ?_
  · have := (by realize_ppt : ComputableInPolyTime (fun x : Caller × List Bool =>
        (encNat (P.G₀.order (parFn x.1).inp.desc)).length)
        (encProd encC encBits) encUnary).polyBounded
    have := (by realize_ppt : ComputableInPolyTime (fun x : Caller × List Bool => x.2.length)
        (encProd encC encBits) encUnary).polyBounded
    dsimp only [growth]
    growth_poly
  · supp_cases hres
    refine ⟨trivial, ?_⟩
    dsimp only [growth, simROHandler]
    cases (req.2 == (parFn a).idStar) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases st.cache.lookup req.2 with
      | some _ => exact Nat.le_add_right _ _
      | none =>
        dsimp only
        have := length_encNat_mono (Nat.mod_lt ((parFn a).deltas.getD st.cache.length 0)
          (P.G₀.prime_order (parFn a).inp.desc).pos).le
        by_cases hlen : st.cache.length < (parFn a).deg <;>
          simp only [hlen, ↓reduceIte] <;> enc_len [encRealROMState_apply]
    · split_ifs <;> enc_len [encRealROMState_apply]

/-- The reduction `qdbdhiAdversary` is uniform strict-PPT whenever `deg` is computable in
polynomial time in unary and `A` is uniform strict-(oracle)-PPT. -/
theorem isPPT_qdbdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (hA : A.IsPPT encNat) :
    (qdbdhiAdversary P deg bit A).IsPPT := by
  have hpar1 : ComputableInPolyTime (fun x : QdbdhiCtx P =>
      (⟨x.inp, x.idStar, x.wStar, x.deltas, polyProd (P.G₀.order x.inp.desc) x.β x.deltas,
        deg x.secParam⟩ : SimRoPar P)) (encQdbdhiCtx P) (encSimRoPar P) := by realize_ppt
  have hstage1 := isPPTOn_simRunStage P hA.choose
    (fun x : QdbdhiCtx P => (x.secParam, x.st₀, encPublicKey P (simPublicKey P
      (P.G₀.elemLenBound x.inp.desc) x.inp x.wStar
      (polyProd (P.G₀.order x.inp.desc) x.β x.deltas))))
    (by realize_ppt [encGuessInput, simPublicKey]) _ hpar1 (fun _ => ⟨[], false⟩) (by realize_ppt)
  have hstage2 := isPPTOn_simRunStage P hA.guess
    (fun p : QdbdhiCtx P × ChoiceOut ℕ × RealROMState => (p.1.secParam, p.2.1.state,
      encCiphertextWord (bdhiChallengeCt P (P.G₀.elemLenBound p.1.inp.desc) p.1.inp p.1.wWord
        p.1.candWord (polyProd (P.G₀.order p.1.inp.desc) p.1.β p.1.deltas)
        (if bit then p.2.1.msg₁ else p.2.1.msg₀))))
    (by cases bit <;> realize_ppt [encGuessInput, bdhiChallengeCt])
    _ (hpar1.comp (ComputableInPolyTime.fst' .id')) (fun p => p.2.2) (by fun_prop)
  have : IsPPTOn (encQdbdhiCtx P) encBool (qdbdhiTail P deg bit A) :=
    (ComputableInPolyTime.const false).isPPTOn.cond (by realize_ppt [bdhiBadGuard, simPublicKey])
      (hstage1.bind_with (hstage2.bind_with (by realize_ppt)))
  have := P.encQDBDHIInput_secParam_polyTime .id'
  have := P.encQDBDHIInput_groupParameters_polyTime .id'
  have := P.encQDBDHIInput_leftOne_polyTime .id'
  have := P.encQDBDHIInput_targetChallenge_polyTime .id'
  have := P.encQDBDHIInput_powers₀_bits
  have := hA.target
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
  intro q f
  rw [P.G₀.evalPowers_ofFn _ d (P.G₀.length_encode_le_elemLenBound d) α _ (degVal + 1) _
    ((BonehBoyenSig.polyDivLinear_quot_length_le _).trans
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1)))]
  congr 2
  rcases hmem with ⟨m, hm, hmEq⟩
  have hq := (P.G₀.prime_order d).pos
  have hev0 := BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq f (-(Δ : ZMod q))
  rw [BonehBoyenSig.evalCoeffList_polyProd hq, neg_add_cancel, zero_mul, zero_add,
    List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, by rw [hmEq, neg_add_cancel]⟩), mul_zero] at hev0
  rw [BonehBoyenSig.evalCoeffList_polyDivLinear (m := Δ) hq f α, ← hev0, add_zero,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem simPublicKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α wStar : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    simPublicKey P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α) wStar.val f =
      ⟨d, P.G₀.encode d (Polynomial.evalCoeffList α (f.map Nat.cast) • P.G₀.generator d),
        P.G₁.encode d ((α - wStar) • P.G₁.generator d)⟩ := by
  dsimp only [simPublicKey, mkBdhiInput]
  refine congrArg₂ (PublicKey.mk d)
    (P.G₀.evalPowers_ofFn _ d (P.G₀.length_encode_le_elemLenBound d) α _ (degVal + 1) _
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1))) ?_
  simp only [P.G₁.smul_encode, P.G₁.add_encode, Nat.mod_eq_of_lt (ZMod.val_lt wStar),
    Nat.cast_sub (ZMod.val_lt wStar).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_add,
    ← add_smul, sub_eq_add_neg]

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
  intro q inp f
  have hhead0 : (f.headD 0 : ZMod q) ≠ 0 := by
    have hev := evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ 0 deltas
      fun m hm h => hgood (.inr (.inl ⟨m, hm, by simpa using h⟩))
    rw [Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero] at hev
    have hf : (f.headD 0 : ZMod q) = (f.map Nat.cast).headD 0 := by cases f <;> simp
    exact (hf.trans hev).symm ▸ Units.ne_zero _
  dsimp only [bdhiBadGuard, inp, f]
  rw [simPublicKey_eq P d degVal _ α wStar deltas hlen, evalCoeffList_polyProd_eq_mul_deltaUnitProd
    uβ α deltas fun m hm h => hgood (.inr (.inr ⟨m, hm, h⟩))]
  simp only [mkBdhiInput, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨fun h => hgood (.inl ((smul_eq_zero.mp (P.G₁.encode_injective d h)).resolve_right
      (P.G₁.generator_ne_zero d))),
    decide_eq_false_iff_not.mpr fun hm =>
      hhead0 ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hm))⟩,
    fun h => Units.ne_zero _ ((smul_eq_zero.mp (P.G₀.encode_injective d h)).resolve_right
      (P.G₀.generator_ne_zero d))⟩

private theorem bdhiChallengeCt_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β mNat : ℕ)
    (α r cand : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    bdhiChallengeCt P (P.G₀.elemLenBound d) (mkBdhiInput P d degVal α)
        (P.G₁.encode d (r • P.G₁.generator d)) (P.GT.encode d (cand • P.GT.generator d)) f mNat =
      ⟨P.G₁.encode d (r • P.G₁.generator d),
        P.GT.encode d (((mNat : ZMod q) + (f.headD 0 : ZMod q) * cand +
          r * Polynomial.evalCoeffList α (f.tail.map Nat.cast)) • P.GT.generator d)⟩ := by
  have hlen' : (polyProd (P.G₀.order d) β deltas).tail.length ≤ degVal + 1 :=
    List.length_tail.symm ▸ (Nat.sub_le _ 1).trans
      ((BonehBoyenSig.polyProd_length_le _ _ _).trans (Nat.add_le_add_right hlen 1))
  simp only [bdhiChallengeCt, mkBdhiInput, P.G₀.evalPowers_ofFn _ d
    (P.G₀.length_encode_le_elemLenBound d) α _ (degVal + 1) _ hlen', P.pairEncoded_encode,
    P.pair_smul_smul, P.pair_generator, P.GT.smul_encode, P.GT.add_encode, smul_smul, ← add_smul]
  congr 3
  ring

private theorem skKeyGenPair_encoded (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    let pk := (skKeyGenPair P d β s).1
    pk.desc = d ∧ (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) ∧
      ∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y :=
  ⟨rfl, ⟨(β : ZMod (P.G₀.order d)) • P.G₀.generator d, by simp [skKeyGenPair, P.G₀.smul_encode]⟩,
    ⟨(s : ZMod (P.G₀.order d)) • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩⟩

private theorem skEncryptWord_encoded (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (β s wStar r' mNat : ℕ) {ct : CiphertextWord}
    (hct : skEncryptWord P (skKeyGenPair P.toPairingGroupFamily d β s).1 wStar r'
      (P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))) = some ct) :
    (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) ∧
      ∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v := by
  dsimp only [skEncryptWord, skKeyGenPair] at hct
  split_ifs at hct
  obtain rfl := Option.some.inj hct
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    P.GT.smul_encode, P.GT.add_encode]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ### Random-game bit independence (`qDbdhiRandomGame false = qDbdhiRandomGame true`) -/

private theorem qDbdhiRandomGame_false_eq_true (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (n : ℕ) :
    P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg false A) n =
      P.qDbdhiRandomGame deg setup (qdbdhiAdversary P deg true A) n := by
  unfold PairingGroupFamily.qDbdhiRandomGame qdbdhiAdversary qdbdhiTail
  simp only [apply_ite ProbComp.eval, pmf_norm, ProbOracleComp.eval_runState]
  peel_binds d α
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  peel_binds idSt r β wStar deltas
  simp only [P.G₁.smul_encode, P.GT.smul_encode, smul_smul, Bool.false_eq_true, ↓reduceIte]
  set f := polyProd (P.G₀.order d) β deltas
  split_ifs with hg
  · rfl
  · have hc₀ : (f.headD 0 : ZMod (P.G₀.order d)) ≠ 0 := fun h0 => hg (by
      simp only [bdhiBadGuard, Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0),
        decide_true, Bool.or_true, Bool.true_or])
    simp only [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
    peel_binds chOutS
    relabel_uniform (Equiv.addRight (((f.headD 0 : ZMod (P.G₀.order d)) * r)⁻¹ *
      ((chOutS.1.msg₀ : ZMod (P.G₀.order d)) - chOutS.1.msg₁))) with z
    congr 4
    have hct (mNat cand) := bdhiChallengeCt_eq P d (deg n) β mNat α r cand deltas
      ((ProbComp.mem_support_replicate_iff _ _ _).mp deltas_mem).1.le
    dsimp only [mkBdhiInput] at hct
    rw [hct, hct]
    congr 3
    dsimp only [f, Equiv.coe_addRight] at hc₀ ⊢
    field_simp [hc₀, P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d r_mem]
    ring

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
  simpa only [PMF.map_comp, PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun w hw =>
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw), PMF.map_id] using
    (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val

private theorem closeTo_sampleNonzeroExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleNonzeroExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)
      (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa only [PMF.map_comp, Function.comp_def,
      PMF.map_congr_on_support (ProbComp.eval (F.sampleNonzeroExp n d))
        (fun w => (w : ZMod (F.order d)).val) id fun w hw =>
        ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hw).2, PMF.map_id] using
    (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val

private noncomputable def idealListROHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 && (req.2 == idStar) then PMF.pure ([], ⟨st.cache, true⟩)
  else
    (Cslib.memoize (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache).map fun (w, c') =>
      (if req.1 then encSilentOption encBits (skExtract P sk w) else encNat w,
        ⟨c', st.queriedTarget⟩)

private theorem closeTo_realROHandler_idealList (P : PairingGroupFamily) (n : ℕ)
    (idStar : List Bool) (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    CloseTo (ProbComp.eval (realROHandler P n idStar sk req st))
      (idealListROHandler P idStar sk req st) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hmem := closeTo_memoize (fun _ => ProbComp.eval (P.G₀.sampleExp n sk.desc))
    (fun _ => unifVal (P.G₀.order sk.desc)) req.2 st.cache
    (closeTo_sampleExp_uniformVal P.G₀ n sk.desc)
  unfold realROHandler idealListROHandler
  cases req.1 <;> cases (req.2 == idStar) <;>
    simp only [Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_self, ↓reduceIte,
      realLookupOrSample, ProbComp.eval_memoize, PMF.map, pmf_norm] <;>
    first | exact hmem.map _ | exact (CloseTo.refl _).mono zero_le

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

private noncomputable def skRealInner (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game := do
  let (pk, sk) ← ProbComp.eval (skKeyGen P.toPairingGroupFamily n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk))
      (realROHandler P.toPairingGroupFamily n idStar sk)).run ⟨[], false⟩)
  let (wStar, c₂) ← ProbComp.eval
    (realLookupOrSample P.toPairingGroupFamily n d idStar s₁.cache)
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  match ← ProbComp.eval (skEncrypt P n pk wStar mNat) with
  | none => return false
  | some ct =>
    let (b', s₃) ← ProbComp.eval
      ((ProbOracleComp.runState (A.guess n chOut.state (encCiphertextWord ct))
        (realROHandler P.toPairingGroupFamily n idStar sk)).run ⟨c₂, s₁.queriedTarget⟩)
    return (b' && !s₃.queriedTarget)

private noncomputable def skIdealListInner (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let β ← (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val
  let s ← unifVal q
  let pk := (skKeyGenPair P.toPairingGroupFamily d β s).1
  let sk : SecretKey P.toPairingGroupFamily := ⟨d, β, s⟩
  let (chOut, s₁) ← ProbOracleComp.runWith (idealListROHandler P.toPairingGroupFamily idStar sk)
    (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk)) ⟨[], false⟩
  let (wStar, c₂) ← Cslib.memoize (fun _ => unifVal q) idStar s₁.cache
  let mNat := if bit then chOut.msg₁ else chOut.msg₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val
  match skEncryptWord P pk wStar r' mWord with
  | none => PMF.pure false
  | some ct =>
    let (b', s₃) ← ProbOracleComp.runWith (idealListROHandler P.toPairingGroupFamily idStar sk)
      (A.guess n chOut.state (encCiphertextWord ct)) ⟨c₂, s₁.queriedTarget⟩
    return (b' && !s₃.queriedTarget)

private theorem closeTo_skRealInner_idealInner (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ : ℕ)
    (hq : QueryBoundedAt P.toPairingGroupFamily A n d st₀ deg₁ deg₂) :
    CloseTo (skRealInner P A bit n d idStar st₀) (skIdealListInner P A bit n d idStar st₀)
      (((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold skRealInner skIdealListInner skKeyGen skEncrypt
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, ProbOracleComp.eval_runState, unifVal]
  set e : ℝ≥0∞ := ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)
  refine CloseTo.mono (ε := e + (e + (deg₁ * e + (e + (e + deg₂ * e))))) ?_
    (le_of_eq (by push_cast; ring))
  refine (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).bind fun β _ =>
    (closeTo_sampleExp_uniformVal P.G₀ n d).bind fun s _ => ?_
  have ⟨hq₁, hq₂⟩ := hq _ (skKeyGenPair_encoded P.toPairingGroupFamily d β s).1
    (skKeyGenPair_encoded P.toPairingGroupFamily d β s).2.1
    (skKeyGenPair_encoded P.toPairingGroupFamily d β s).2.2
  have hro := closeTo_realROHandler_idealList P.toPairingGroupFamily n idStar ⟨d, β, s⟩
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded hro hq₁ ⟨[], false⟩).bind
      fun ⟨chOut, s₁⟩ hs₁ =>
    ((by rw [realLookupOrSample, ProbComp.eval_memoize]
         exact closeTo_memoize _ _ idStar s₁.cache (closeTo_sampleExp_uniformVal P.G₀ n d)) :
        CloseTo _ (Cslib.memoize (fun _ => unifVal (P.G₀.order d)) idStar s₁.cache) e).bind
        fun ⟨wStar, c₂⟩ _ =>
      (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).bind fun r' _ => ?_
  dsimp only [skKeyGenPair]
  cases hct : skEncryptWord P
      ⟨d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, s, P.G₁.toFamily.encode d (P.G₁.generator d))⟩ wStar r'
      (P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
        P.GT.toFamily.encode d (P.GT.generator d))) with
  | none =>
    exact (CloseTo.refl _).mono zero_le
  | some ct =>
    have ⟨hu, hv⟩ := skEncryptWord_encoded P d β s wStar r'
      (if bit then chOut.msg₁ else chOut.msg₀) hct
    simpa only [PMF.map, pmf_norm] using
      (ProbOracleComp.closeTo_runWith_of_isQueryBounded hro
        (hq₂ ⟨[], false⟩ _ chOut s₁ hs₁ ct hu hv) ⟨c₂, s₁.queriedTarget⟩).map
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
      if req.1 then encSilentOption encBits (skExtract P sk ((wStar.val + Δ) % q))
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
  intro _ q sk
  have hreb (wStar : ZMod q) : ∀ (l : List (List Bool × ℕ)) (r : List ℕ),
      rebuildCache q ((l.reverse.map fun e => ((e.2 : ZMod q) - wStar).val) ++ r) (l.map Prod.fst) =
        l.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val) :=
    List.rec (fun _ => rfl) fun _ _ ih _ => by
      simp [rebuildCache, List.reverse_cons, List.append_assoc, Nat.mod_eq_of_lt (ZMod.val_lt _),
        -List.map_reverse, ih]
  have hlt {k w} (h : st.cache.lookup k = some w) : w < q :=
    let ⟨_, _, hl, _⟩ := List.lookup_eq_some_iff.mp h; hc (k, w) (by simp [hl])
  unfold idealListROHandler keysROHandler
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases req.1
    · cases hlu : st.cache.lookup req.2 with
      | some w =>
        simp [Cslib.memoize_of_some _ _ _ _ hlu, relTapeExp, relTapeRep, hlu,
          ZMod.val_natCast_of_lt (hlt hlu), PMF.map, pmf_norm]
      | none =>
        simp [Cslib.memoize_of_none _ _ _ hlu, relTapeExp, relTapeRep, otherCache, hlu,
          unifVal, sk, q, PMF.map, pmf_norm]
    · simp [relTapeExp, relTapeRep, PMF.map, pmf_norm]
  · set o := otherCache idStar st.cache with ho
    have hflk : o.lookup req.2 = st.cache.lookup req.2 := by
      simpa [ho, otherCache, hEq] using List.lookup_filter_not_contains st.cache [idStar] req.2
    simp only [beq_false_of_ne hEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases hlu : st.cache.lookup req.2 with
    | some w =>
      simp only [Cslib.memoize_of_some _ _ _ _ hlu, relTapeExp, relTapeRep, ← ho, PMF.map, pmf_norm]
      peel_binds wStar rest
      rw [hreb wStar, List.lookup_map_snd _ (fun x : ℕ => ((x : ZMod q) - wStar).val), hflk, hlu]
      simp only [Option.map_some, ← ZMod.val_add, add_sub_cancel, ZMod.val_natCast_of_lt (hlt hlu)]
    | none =>
      have hoth (w) : otherCache idStar ((req.2, w) :: st.cache) = (req.2, w) :: o := by
        simp [ho, otherCache, hEq]
      simp only [Cslib.memoize_of_none _ _ _ hlu, relTapeExp, relTapeRep, hoth, ← ho,
        List.length_cons, List.lookup_cons, beq_false_of_ne (Ne.symm hEq),
        unifVal, PMF.map, pmf_norm]
      conv_lhs => rw [PMF.bind_comm]
      peel_binds wStar
      rw [show degVal - o.length = degVal - (o.length + 1) + 1 by have := hlen hEq; omega]
      simp only [iidList, PMF.iid, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        unifVal, PMF.map, pmf_norm]
      relabel_uniform ← (Equiv.addLeft wStar) with Δ
      peel_binds rest
      rw [hreb wStar, List.lookup_map_snd _ (fun x : ℕ => ((x : ZMod q) - wStar).val), hflk, hlu]
      simp [hlen hEq, ← ZMod.val_add]

private theorem mem_support_memoize_unifVal {q : ℕ} [NeZero q] (idStar k : List Bool)
    (cache : List (List Bool × ℕ)) (hc : ∀ e ∈ cache, e.2 < q) {w : ℕ} {c' : List (List Bool × ℕ)}
    (hmem : (w, c') ∈ (Cslib.memoize (fun _ => unifVal q) k cache).support) :
    w < q ∧ (∀ e ∈ c', e.2 < q) ∧ c'.lookup k = some w ∧
      (otherCache idStar c').length ≤
        (otherCache idStar cache).length + if k = idStar then 0 else 1 := by
  cases hlu : cache.lookup k with
  | some _ =>
    rw [Cslib.memoize_of_some _ _ _ _ hlu] at hmem
    supp_cases hmem
    obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
    exact ⟨hc (k, w) (by simp [h]), hc, hlu, Nat.le_add_right _ _⟩
  | none =>
    rw [Cslib.memoize_of_none _ _ _ hlu] at hmem
    supp_cases hmem with ⟨_, ⟨z, rfl⟩, rfl, rfl⟩
    refine ⟨ZMod.val_lt z, fun e he => (List.mem_cons.mp he).elim (· ▸ ZMod.val_lt z) (hc e),
      by simp, ?_⟩
    by_cases hk : k = idStar <;> simp [otherCache, hk]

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
  intro _ q sk
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have h := hrem.run_interpret_bind_comm_of_invariant (idealListROHandler P idStar sk)
    (fun k req s₀ => PMF.pure (keysROHandler P d sk k.1 idStar k.2 degVal req s₀))
    (relTapeExp q idStar degVal) (relTapeRep idStar)
    (fun r s₀ => (otherCache idStar s₀.cache).length + r + slack ≤ degVal ∧ ∀ e ∈ s₀.cache, e.2 < q)
    (fun _ _ ⟨hl, hc⟩ => ⟨by omega, hc⟩)
    (fun _ req s₀ ⟨hl, hc⟩ => ⟨relTape_step P d β s idStar degVal req s₀ (fun _ => by omega) hc,
      fun _ s' hs => by
        unfold idealListROHandler at hs
        by_cases h1 : (req.1 && (req.2 == idStar)) = true <;>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
        · supp_cases hs
          exact ⟨by dsimp only; omega, hc⟩
        · supp_cases hs with ⟨⟨w, c'⟩, hmem, -, rfl⟩
          obtain ⟨_, hc', _, hlen'⟩ := mem_support_memoize_unifVal idStar req.2 s₀.cache hc hmem
          exact ⟨by dsimp only; split_ifs at hlen' <;> omega, hc'⟩⟩)
    ⟨hlen, hc⟩
  exact ⟨h.1, fun res s' hs => by simpa only [Nat.add_zero] using h.2 res s' hs⟩

private noncomputable def skEagerDeltaBody (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ)
    (α wStar : ZMod (P.G₀.order d)) (ur' : (ZMod (P.G₀.order d))ˣ) (deltas : List ℕ) : Game :=
  let pk := (skKeyGenPair P.toPairingGroupFamily d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1
  let sk : SecretKey P.toPairingGroupFamily :=
    ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩
  (ProbOracleComp.runWith (fun req st => PMF.pure
    (keysROHandler P.toPairingGroupFamily d sk wStar idStar deltas degVal req st))
    (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk)) ([], false)).bind fun (chOut, s₁) =>
    let mWord := P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
      P.GT.toFamily.encode d (P.GT.generator d))
    match skEncryptWord P pk wStar.val (ur' : ZMod (P.G₀.order d)).val mWord with
    | none => PMF.pure false
    | some ct =>
      (ProbOracleComp.runWith (fun req st => PMF.pure
        (keysROHandler P.toPairingGroupFamily d sk wStar idStar deltas degVal req st))
        (A.guess n chOut.state (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
        PMF.pure (b' && !s₃.2)

private noncomputable def skEagerDeltasInner (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let α ← PMF.uniformOfFintype (ZMod q)
  let deltas ← iidList q degVal
  let ur' ← PMF.uniformOfFintype (ZMod q)ˣ
  skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar ur' deltas

private theorem skEagerWStarInner_eq_eagerDeltas (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq : QueryBoundedAt P.toPairingGroupFamily A n d st₀ deg₁ deg₂) :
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
  let pk := (skKeyGenPair P.toPairingGroupFamily d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P.toPairingGroupFamily := ⟨d, (uβ : ZMod q).val, s.val⟩
  have ⟨hq₁, hq₂⟩ := hq pk (skKeyGenPair_encoded P.toPairingGroupFamily d _ _).1
    (skKeyGenPair_encoded P.toPairingGroupFamily d _ _).2.1
    (skKeyGenPair_encoded P.toPairingGroupFamily d _ _).2.2
  obtain ⟨h1, h1_inv⟩ := runWith_relTape P.toPairingGroupFamily d sk.βNat sk.sNat idStar degVal
    (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk)) deg₁ deg₂ hq₁ ⟨[], false⟩
    (by simpa [otherCache] using hdeg) (by simp)
  let gK (k : ZMod q × List ℕ) (chOut : ChoiceOut ℕ) (st : List (List Bool) × Bool) : Game :=
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun ur' =>
      match skEncryptWord P pk k.1.val (ur' : ZMod q).val
        (P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
          P.GT.encode d (P.GT.generator d))) with
      | none => PMF.pure false
      | some ct =>
        (ProbOracleComp.runWith
          (fun req t => PMF.pure (keysROHandler P.toPairingGroupFamily d sk k.1 idStar k.2 degVal
            req t)) (A.guess n chOut.state (encCiphertextWord ct)) st).bind
          fun x => PMF.pure (x.1 && !x.2.2)
  refine Eq.trans ?_ ((congrArg (·.bind fun (k, chOut, s₁) => gK k chOut s₁) h1).trans ?_)
  · simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
    obtain ⟨hl1, hc1⟩ := h1_inv chOut s₁ hs₁
    refine (PMF.bind_congr_on_support _ _ _ fun ⟨w₀, c₂⟩ hmc => ?_).trans (by
      simpa only [idealListROHandler, keysROHandler, Bool.false_and, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, PMF.map, pmf_norm] using
        congrArg (·.bind fun x => gK x.1 chOut x.2.2)
          (relTape_step P.toPairingGroupFamily d sk.βNat sk.sNat idStar
            degVal (false, idStar) s₁ (fun h => (h rfl).elim) hc1))
    obtain ⟨hw, hc2, hl2, ho⟩ := mem_support_memoize_unifVal idStar idStar s₁.cache hc1 hmc
    dsimp only [gK]
    pmf_swap with ur'
    cases hct : skEncryptWord P pk w₀ (ur' : ZMod q).val
        (P.GT.smul (d, if bit then chOut.msg₁ else chOut.msg₀,
          P.GT.toFamily.encode d (P.GT.generator d))) with
    | none =>
      simp [relTapeExp, hl2, ZMod.val_natCast_of_lt hw, hct, PMF.bind_const, pmf_norm]
    | some ct =>
      have ⟨hu, hv⟩ := skEncryptWord_encoded P d sk.βNat sk.sNat w₀ (ur' : ZMod q).val
        (if bit then chOut.msg₁ else chOut.msg₀) hct
      simpa only [relTapeRep, pk, sk, relTapeExp, hl2, ZMod.val_natCast_of_lt hw, hct, PMF.map,
        PMF.bind_const, pmf_norm] using congrArg (PMF.map fun x => x.2.1 && !x.2.2.2)
        (runWith_relTape P.toPairingGroupFamily d sk.βNat sk.sNat idStar degVal
          (A.guess n chOut.state (encCiphertextWord ct)) deg₂ 0
          (hq₂ ⟨[], false⟩ _ chOut s₁ hs₁ ct hu hv) ⟨c₂, s₁.queriedTarget⟩
          (by simp only [↓reduceIte, add_zero] at ho; dsimp only; omega) hc2).1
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
  intro _ q f sk
  have hlen_reb : ∀ ks : List (List Bool), (rebuildCache q deltas ks).length = ks.length :=
    List.rec rfl fun _ _ ih => congrArg (· + 1) ih
  have hget (i : ℕ) (hi : i < deltas.length) :
      ∃ m ∈ deltas, (m : ZMod q) = ((deltas.getD i 0 % q : ℕ) : ZMod q) :=
    ⟨deltas[i], List.getElem_mem hi, by simp [List.getD_eq_getElem?_getD, hi, ZMod.natCast_mod]⟩
  have hmem_reb : ∀ ks : List (List Bool), ks.length ≤ deltas.length →
      ∀ e ∈ rebuildCache q deltas ks, ∃ m ∈ deltas, (m : ZMod q) = (e.2 : ZMod q) :=
    List.rec (fun _ _ h => nomatch h) fun _ ks ih hkl _ he =>
      (List.mem_cons.mp he).elim (· ▸ hget ks.length hkl) (ih (Nat.le_of_succ_le hkl) _)
  have hExtEq (Δ : ℕ) : (∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) →
      true :: P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyDivLinear q Δ f).1
        (qdbdhiPowersWords P d degVal α) =
        encSilentOption encBits (skExtract P sk ((wStar.val + Δ) % q)) := fun ⟨m, hm, hmEq⟩ => by
    have hβ0 : 0 < sk.βNat :=
      Nat.pos_of_ne_zero fun h => Units.ne_zero _ ((ZMod.val_eq_zero _).mp h)
    have hne : ((sk.sNat + (wStar.val + Δ) % q : ℕ) : ZMod q) ≠ 0 := by
      simp only [sk, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_zmod_val]
      rw [← add_assoc, sub_add_cancel, ← hmEq]
      exact hbad1 m hm
    rw [evalPowers_polyDivLinear_eq P d degVal (uβ : ZMod q).val Δ α deltas hlen.le ⟨m, hm, hmEq⟩
      (hmEq ▸ hbad1 m hm), skExtract_eq_encode P sk _ hβ0 (ZMod.val_lt _) (ZMod.val_lt _)
      (Nat.mod_lt _ (P.G₀.prime_order d).pos) hne, encSilentOption_some]
    simp only [toParams, Params.extractKey, sk, smul_smul,
      evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1,
      ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add]
    congr 4
    ring
  simp only [keysROHandler, simROHandler, mkBdhiInput,
    Nat.mod_eq_of_lt (ZMod.val_lt wStar), hlen_reb]
  cases (req.2 == idStar) <;> cases req.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases (rebuildCache q deltas st.1).lookup req.2 <;> simp [hstLen, rebuildCache, q]
  · cases hlu : (rebuildCache q deltas st.1).lookup req.2 with
    | some Δ =>
      obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
      exact Prod.ext (hExtEq Δ (hmem_reb st.1 (hlen ▸ hstLen.le) (req.2, Δ) (by simp [h]))).symm rfl
    | none =>
      simp only [hstLen, ↓reduceIte, rebuildCache]
      exact Prod.ext (hExtEq _ (hget st.1.length (hlen ▸ hstLen))).symm rfl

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
  intro _ q f sk toReal
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  let kh := keysROHandler P d sk wStar idStar deltas degVal
  have h := hrem.run_interpret_bind_comm_of_invariant (fun req s => PMF.pure (kh req s))
    (fun (_ : Unit) req s => PMF.pure (simROHandler P (P.G₀.elemLenBound d)
      (mkBdhiInput P d degVal α) idStar wStar.val deltas f degVal req s))
    (fun _ => PMF.pure ()) toReal (fun r s => s.1.length + r + slack ≤ degVal)
    (fun _ _ hl => by omega)
    (fun _ req s hl => ⟨by
        simpa only [PMF.pure_bind, PMF.pure_map, toReal, kh] using
          congrArg (fun p : List Bool × RealROMState => PMF.pure ((), p.1, p.2))
            (eagerDelta_eq_simROHandler_step P d degVal uβ α wStar idStar deltas hlen hbad1
              req s (by omega)),
      fun _ _ hs => by
        rw [← Prod.eta (kh req s)] at hs
        supp_cases hs
        dsimp only [kh, keysROHandler]
        cases (req.2 == idStar) <;> cases req.1 <;>
          cases (rebuildCache (P.G₀.order d) deltas s.1).lookup req.2 <;>
          dsimp only <;> split_ifs <;> simp only [List.length_cons] <;> omega⟩) hc
  exact ⟨by simpa only [PMF.map, pmf_norm, Prod.mk.eta] using congrArg (PMF.map Prod.snd) h.1,
    by simpa only [Nat.add_zero] using h.2⟩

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
  let ur ← PMF.uniformOfFintype (ZMod q)ˣ
  let β ← (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val
  let wStar ← unifVal q
  let deltas ← iidList q degVal
  bdhiSimBody P A bit n d idStar st₀ degVal α (ur : ZMod q) β wStar deltas

private theorem badEvent_prob_le (q degVal : ℕ) [Fact q.Prime] :
    let law : PMF (ZMod q × List ℕ) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (iidList q degVal).map fun deltas => (α, deltas)
    law.toOuterMeasure {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨
        (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
  intro law
  set U := PMF.uniformOfFintype (ZMod q)
  refine (MeasureTheory.measure_union_le (s := {p : ZMod q × List ℕ | p.1 = 0})
    (t := {p : ZMod q × List ℕ | (∃ m ∈ p.2, (m : ZMod q) = 0) ∨
      (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)})).trans
    ((add_le_add (b := (q : ℝ≥0∞)⁻¹) (d := (2 * degVal : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) ?_ ?_).trans_eq (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]; ring))
  · exact le_of_eq (by
      rw [show ({p : ZMod q × List ℕ | p.1 = 0} : Set _) = Prod.fst ⁻¹' {0} from rfl,
        ← PMF.toOuterMeasure_map_apply, show law.map Prod.fst = U by simp [law, U, pmf_norm],
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card])
  · rw [show law = U.bind fun α =>
          (PMF.iid U degVal).map fun v => (α, List.ofFn fun i => (v i).val) by
        simp [law, U, iidList, unifVal, PMF.iid_map, pmf_norm], PMF.toOuterMeasure_bind_apply]
    refine (tsum_le_tsum fun α => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    rw [PMF.toOuterMeasure_map_apply, ← PMF.piFin_const]
    refine (MeasureTheory.measure_mono fun v hv => ?_).trans
      ((PMF.toOuterMeasure_piFin_exists_le _ fun _ => ({0} ∪ {-α} : Set (ZMod q))).trans
        ((Finset.sum_le_sum (g := fun _ : Fin degVal => (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹) fun _ _ =>
          (MeasureTheory.measure_union_le _ _).trans_eq
            (by simp [U, PMF.uniformOfFintype_apply, ZMod.card])).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring)))
    rcases hv with ⟨m, hm, hm0⟩ | ⟨m, hm, hm0⟩ <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    · exact ⟨i, .inl (by simpa using hm0)⟩
    · exact ⟨i, .inr (eq_neg_of_add_eq_zero_right (by simpa using hm0))⟩

private theorem bdhiChallengeCt_eq_skEncryptWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (degVal mNat : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ)
    (α wStar : ZMod (P.G₀.order d)) (ur : (ZMod (P.G₀.order d))ˣ)
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0) (hα : α ≠ 0) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let pk := (skKeyGenPair P.toPairingGroupFamily d
      ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
    let f := polyProd q (uβ : ZMod q).val deltas
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    some (bdhiChallengeCt P.toPairingGroupFamily (P.G₀.elemLenBound d)
        (mkBdhiInput P.toPairingGroupFamily d degVal α)
        (P.G₁.encode d ((ur : ZMod q) • P.G₁.generator d))
        (P.GT.encode d (((ur : ZMod q) * α⁻¹) • P.GT.generator d)) f mNat) =
      skEncryptWord P pk wStar.val ((ur : ZMod q) * α⁻¹).val mWord := by
  intro _ q pk f mWord
  have hrne : (ur : ZMod q) * α⁻¹ ≠ 0 := mul_ne_zero (Units.ne_zero ur) (inv_ne_zero hα)
  have hβne : ((uβ * deltaUnitProd α deltas hbad1 : (ZMod q)ˣ) : ZMod q) ≠ 0 := Units.ne_zero _
  have hne : (α - wStar) + (wStar.val : ZMod q) ≠ 0 := by simp [sub_add_cancel, hα]
  have hct := skEncryptWord_eq P d hβne (α - wStar) (ZMod.val_lt wStar)
    (Nat.pos_of_ne_zero fun h => hrne ((ZMod.val_eq_zero _).mp h)) (ZMod.val_lt _)
    ((mNat : ZMod q) • P.GT.generator d) hne
  dsimp only at hct
  rw [bdhiChallengeCt_eq P.toPairingGroupFamily d degVal (uβ : ZMod q).val mNat α (ur : ZMod q)
    ((ur : ZMod q) * α⁻¹) deltas hlen.le]
  simp only [pk, mWord, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode, P.GT.smul_encode,
    ZMod.natCast_zmod_val, hct, Params.encrypt, toParams, ← add_smul, sub_add_cancel,
    map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul, Option.some.injEq]
  refine congrArg₂ CiphertextWord.mk (by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one])
    (congrArg (P.GT.encode d) (congrArg (· • _) ?_))
  have hev := Polynomial.evalCoeffList_headD_add_tail α (f.map Nat.cast)
  rw [show (f.map Nat.cast).headD 0 = (f.headD 0 : ZMod q) by cases f <;> simp,
    ← List.map_tail] at hev
  have hprod := evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1
  linear_combination -((ur : ZMod q) * α⁻¹) * (hev - hprod) -
    ((ur : ZMod q) * Polynomial.evalCoeffList α (f.tail.map Nat.cast)) * mul_inv_cancel₀ hα

private theorem skEagerDeltas_pointwise_eq_bdhiIdeal (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (α wStar : ZMod (P.G₀.order d)) (ur uβ : (ZMod (P.G₀.order d))ˣ)
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hgood : ¬ (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0) ∨
      (∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0)))
    (hq : QueryBoundedAt P.toPairingGroupFamily A n d st₀ deg₁ deg₂) [Fact (P.G₀.order d).Prime] :
    let q := P.G₀.order d
    let hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
      fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
    let uα : (ZMod q)ˣ := Units.mk0 α fun h => hgood (.inl h)
    skEagerDeltaBody P A bit n d idStar st₀ degVal (uβ * deltaUnitProd α deltas hbad1)
      α wStar (ur * uα⁻¹) deltas =
    bdhiSimBody P.toPairingGroupFamily A bit n d idStar st₀ degVal α (ur : ZMod q)
      (uβ : ZMod q).val wStar.val deltas := by
  intro q hbad1 uα
  let u := uβ * deltaUnitProd α deltas hbad1
  let pk := (skKeyGenPair P.toPairingGroupFamily d (u : ZMod q).val (α - wStar).val).1
  have hpk : simPublicKey P.toPairingGroupFamily (P.G₀.elemLenBound d)
      (mkBdhiInput P.toPairingGroupFamily d degVal α) wStar.val
      (polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas) = pk := by
    rw [simPublicKey_eq P.toPairingGroupFamily d degVal _ α wStar deltas hlen.le,
      evalCoeffList_polyProd_eq_mul_deltaUnitProd uβ α deltas hbad1]
    simp [pk, u, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode]
  have ⟨hpd, hpg, hppk⟩ :=
    skKeyGenPair_encoded P.toPairingGroupFamily d (u : ZMod q).val (α - wStar).val
  have ⟨hq₁, hq₂⟩ := hq pk hpd hpg hppk
  unfold skEagerDeltaBody bdhiSimBody
  simp only [bad_guard_iff P.toPairingGroupFamily d degVal uβ α wStar deltas hlen.le hgood,
    Bool.false_eq_true, ↓reduceIte]
  rw [hpk]
  have hsim {β : Type} (prog : FunctionOracleComp Bool β) :=
    simROHandler_eq_eagerDeltaROHandler_run P.toPairingGroupFamily d degVal uβ α wStar idStar
      deltas hlen hbad1 prog
  obtain ⟨hrun₁, hinv₁⟩ := hsim (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk))
    deg₁ deg₂ hq₁ ([], false) (by simpa using hdeg)
  dsimp only [rebuildCache] at hrun₁
  rw [← hrun₁]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
  have hur : ((ur * uα⁻¹ : (ZMod q)ˣ) : ZMod q) = (ur : ZMod q) * α⁻¹ := by
    simp [uα, Units.val_mul]
  have hct := (bdhiChallengeCt_eq_skEncryptWord P d degVal (if bit then chOut.msg₁ else chOut.msg₀)
    uβ α wStar ur deltas hlen hbad1 (fun h => hgood (.inl h))).symm
  rw [hur, hct]
  have ⟨hu, hv⟩ := skEncryptWord_encoded P d (u : ZMod q).val (α - wStar).val wStar.val
    ((ur : ZMod q) * α⁻¹).val (if bit then chOut.msg₁ else chOut.msg₀) hct
  simpa only [PMF.map, pmf_norm] using
    congrArg (PMF.map fun x : Bool × RealROMState => x.1 && !x.2.queriedTarget)
      (hsim (A.guess n chOut.state (encCiphertextWord _)) deg₂ 0
        (hq₂ ([], false) _ chOut s₁ hs₁ _ hu hv) s₁ (by have := hinv₁ chOut s₁ hs₁; omega)).1

private theorem closeTo_skEagerDeltasInner_bdhiIdealInner (P : BiDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq : QueryBoundedAt P.toPairingGroupFamily A n d st₀ deg₁ deg₂) :
    CloseTo (skEagerDeltasInner P A bit n d idStar st₀ degVal)
      (bdhiIdealInner P.toPairingGroupFamily A bit n d idStar st₀ degVal)
      (((2 * degVal + 1 : ℕ) : ℝ≥0∞) / P.G₀.order d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set q := P.G₀.order d
  set U := PMF.uniformOfFintype (ZMod q)
  set Uu := PMF.uniformOfFintype (ZMod q)ˣ
  let law : PMF (ZMod q × List ℕ) := U.bind fun α => (iidList q degVal).map (α, ·)
  rw [show skEagerDeltasInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
        Uu.bind fun ur' => Uu.bind fun uβ => U.bind fun wStar =>
          skEagerDeltaBody P A bit n d idStar st₀ degVal uβ α wStar ur' deltas by
      simp only [skEagerDeltasInner, law, U, Uu, pmf_norm]
      pmf_swap,
    show bdhiIdealInner P.toPairingGroupFamily A bit n d idStar st₀ degVal =
        law.bind fun (α, deltas) =>
        Uu.bind fun ur => Uu.bind fun uβ => U.bind fun wStar =>
          bdhiSimBody P.toPairingGroupFamily A bit n d idStar st₀ degVal α (ur : ZMod q)
            (uβ : ZMod q).val wStar.val deltas by
      simp only [bdhiIdealInner, law, U, Uu, unifVal, pmf_norm]
      pmf_swap]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on law _ _
    {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)}
    fun ⟨α, deltas⟩ hmem hbad => ?_).mono (badEvent_prob_le q degVal)
  simp only [law, U, iidList] at hmem
  supp_cases hmem with ⟨_, v, ⟨u, -, rfl⟩, -, rfl⟩
  dsimp only [U, Uu]
  relabel_uniform ← (Equiv.mulRight (Units.mk0 α fun h => hbad (.inl h))⁻¹) with ur
  relabel_uniform ← (Equiv.mulRight
    (deltaUnitProd α _ fun m hm h => hbad (.inr (.inr ⟨m, hm, h⟩)))) with uβ
  peel_binds wStar
  exact skEagerDeltas_pointwise_eq_bdhiIdeal P A bit n d idStar st₀ deg₁ deg₂ degVal hdeg
    α wStar ur uβ _ List.length_ofFn hbad hq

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
      (((deg n + 3 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold bdhiIdealInner qDbdhiRealInner
  simp only [PMF.monad_bind_eq_bind]
  peel_binds α
  generalize bdhiSimBody P A bit n d idStar st₀ (deg n) α = B
  have h1 := ((P.G₀.closeTo_sampleNonzeroExp_units n d).symm).bind fun r _ =>
    (closeTo_sampleNonzeroExp_uniformVal P.G₀ n d).symm.bind fun β _ =>
      (closeTo_sampleExp_uniformVal P.G₀ n d).symm.bind fun wStar _ =>
        (CloseTo.iid_replicate (closeTo_sampleExp_uniformVal P.G₀ n d).symm (deg n)).bind_left
          (B r β wStar)
  rw [PMF.bind_map] at h1
  exact h1.mono (le_of_eq (by
    simp only [Nat.cast_add, Nat.cast_ofNat, add_mul]
    ring))

private theorem advantage_skSelectiveROM_bit_le (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (bit : Bool) (n : ℕ)
    (deg₁ deg₂ : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (hq : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      QueryBoundedAt P.toPairingGroupFamily A n d t.2 deg₁ deg₂) :
    Game.advantage (skSelectiveROMGame P setup A bit n)
        (P.toPairingGroupFamily.qDbdhiRealGame deg setup
          (qdbdhiAdversary P.toPairingGroupFamily deg bit A) n) ≤
      ((2 * deg n + 7 : ℕ) : ℝ≥0) / 2 ^ n +
        ((2 * deg n + 1 : ℕ) : ℝ≥0) *
          (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  change Game.advantage ((setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        skRealInner P A bit n d idStar st₀) _ ≤ _
  rw [show P.toPairingGroupFamily.qDbdhiRealGame deg setup
        (qdbdhiAdversary P.toPairingGroupFamily deg bit A) n =
      (setup n).bind fun d => (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        qDbdhiRealInner P.toPairingGroupFamily A bit deg n d idStar st₀ by
      unfold PairingGroupFamily.qDbdhiRealGame qdbdhiAdversary qdbdhiTail
        qDbdhiRealInner bdhiSimBody
      simp only [apply_ite ProbComp.eval, pmf_norm, ProbOracleComp.eval_runState, P.G₁.smul_encode,
        P.GT.smul_encode, smul_smul]
      peel_binds d
      pmf_swap]
  refine P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d hd => ?_
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  peel_binds t
  have hqt := hq d hd t t_mem
  game_trans (bdhiIdealInner P.toPairingGroupFamily A bit n d t.1 t.2 (deg n)) using
    [(skEagerWStarInner_eq_eagerDeltas P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg hqt ▸
        closeTo_skRealInner_idealInner P A bit n d t.1 t.2 deg₁ deg₂ hqt).trans
        (closeTo_skEagerDeltasInner_bdhiIdealInner P A bit n d t.1 t.2 deg₁ deg₂ (deg n) hdeg hqt),
      closeTo_bdhiIdealInner_qDbdhiRealInner P.toPairingGroupFamily A bit deg n d t.1 t.2]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add_right hdeg 4)) zero_le) le_rfl) le_rfl).trans_eq (by
    simp only [ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_ofNat, ENNReal.coe_one, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    ring)

/-- Concrete security reduction for selective-ID ROM Sakai-Kasahara IBE over a
`BiDecodablePairingGroupFamily` against `PairingGroupFamily.QDBDHI`: for any security parameter `n`
at which all `choose`/`guess` queries of `A` are bounded by `deg₁ + deg₂ ≤ deg n`, the IND-sID-CPA
advantage of `A` is bounded by the two `qdbdhiAdversary` advantages plus the dyadic and expected
inverse-order losses. -/
theorem advantage_skSelectiveROM_le_bounded (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf ℕ Bool) (n : ℕ)
    (deg₁ deg₂ : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (hq : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ pk : PublicKey P.toPairingGroupFamily, pk.desc = d →
        (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
        (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
        (A.choose n t.2 (encPublicKey P.toPairingGroupFamily pk)).IsQueryBounded deg₁ ∧
        ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
          (out₁ : ChoiceOut ℕ) (st₁ : σ),
          (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
            (A.choose n t.2 (encPublicKey P.toPairingGroupFamily pk)) s₀).support →
          ∀ ct : CiphertextWord,
            (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
            (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
            (A.guess n out₁.state (encCiphertextWord ct)).IsQueryBounded deg₂) :
    Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n) ≤
      Game.advantage
        (P.toPairingGroupFamily.qDbdhiRealGame deg setup
          (qdbdhiAdversary P.toPairingGroupFamily deg false A) n)
        (P.toPairingGroupFamily.qDbdhiRandomGame deg setup
          (qdbdhiAdversary P.toPairingGroupFamily deg false A) n) +
      Game.advantage
        (P.toPairingGroupFamily.qDbdhiRealGame deg setup
          (qdbdhiAdversary P.toPairingGroupFamily deg true A) n)
        (P.toPairingGroupFamily.qDbdhiRandomGame deg setup
          (qdbdhiAdversary P.toPairingGroupFamily deg true A) n) +
      ((4 * deg n + 14 : ℕ) : ℝ≥0) / 2 ^ n +
      ((4 * deg n + 2 : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let R b := P.toPairingGroupFamily.qDbdhiRealGame deg setup
    (qdbdhiAdversary P.toPairingGroupFamily deg b A) n
  let W b := P.toPairingGroupFamily.qDbdhiRandomGame deg setup
    (qdbdhiAdversary P.toPairingGroupFamily deg b A) n
  game_trans [R false, W false, W true, R true] using
    [advantage_skSelectiveROM_bit_le P deg setup A false n deg₁ deg₂ hdeg hq, le_rfl,
     qDbdhiRandomGame_false_eq_true P.toPairingGroupFamily deg setup A n, le_rfl,
     advantage_skSelectiveROM_bit_le P deg setup A true n deg₁ deg₂ hdeg hq]
  rw [Game.advantage_comm (W true)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rfl

/-- Original selective-ID ROM `IND-sID-CPA` security step under the library-novel asymmetric
`PairingGroupFamily.QDBDHI` assumption (quantified over polynomially bounded degree schedules):
for any polynomially sized parameter setup over a `BiDecodablePairingGroupFamily`, word-level
Sakai-Kasahara IBE with exponent-encoded target-group messages (`mNat ↦ mNat • gT` in `P.GT`, where
`skDecrypt` recovers `some (P.GT.encode d ((mNat : ZMod q) • gT))`) satisfies
`SKSelectiveROMSecure`. -/
theorem skSelectiveROMSecure_of_qdbdhi (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg → P.toPairingGroupFamily.QDBDHI deg setup)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    SKSelectiveROMSecure P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetupLen
  obtain ⟨c₀, k₀, h0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, h1⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cT, kT, hT⟩ := P.GT.toFamily.exists_length_encode_le
  let descB n := c_s * (n + 1) ^ k_s
  let E n := c₀ * (descB n + 1) ^ k₀ + c₁ * (descB n + 1) ^ k₁ + cT * (descB n + 1) ^ kT
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hbounds⟩ := hA.exists_poly_query_bounds
    (pkLen := fun n => 2 * descB n + 4 * E n + 6) (ctLen := fun n => 3 * E n + 2)
    (by fun_prop) (by fun_prop)
  obtain ⟨c_1, k_1, hc1⟩ := polynomiallyBounded_iff_le.mp hQ₁
  obtain ⟨c_2, k_2, hc2⟩ := polynomiallyBounded_iff_le.mp hQ₂
  let deg n := c_1 * (n + 1) ^ k_1 + c_2 * (n + 1) ^ k_2
  have hQ := hQDBDHI deg (by fun_prop)
  have := hQ _ (isPPT_qdbdhiAdversary P.toPairingGroupFamily deg (by realize_ppt [deg]) false A hA)
  have := hQ _ (isPPT_qdbdhiAdversary P.toPairingGroupFamily deg (by realize_ppt [deg]) true A hA)
  have := (hQDBDHI (fun _ => 0) (by fun_prop)).negligible_expected_inv_order
  negligible using fun n => advantage_skSelectiveROM_le_bounded P deg setup A n (Q₁ n) (Q₂ n)
    (Nat.add_le_add (hc1 n) (hc2 n)) fun d hd t ht pk hpkd ⟨x, hxg⟩ ⟨y, hyp⟩ => by
      have hdl : (P.G₀.encDesc d).length ≤ descB n := hs n d hd
      have hle {a c e : ℕ} (h : a ≤ c * ((P.G₀.encDesc d).length + 1) ^ e)
          (hE : c * (descB n + 1) ^ e ≤ E n) : a ≤ E n := h.trans ((by gcongr : _ ≤ _).trans hE)
      have : (P.G₀.encode d x).length ≤ E n := hle (h0 d x) (by dsimp only [E]; omega)
      have : (P.G₁.encode d y).length ≤ E n := hle (h1 d y) (by dsimp only [E]; omega)
      obtain ⟨hC, hG⟩ := hbounds n n le_rfl t ht (encPublicKey P.toPairingGroupFamily pk)
        (by enc_len [encPublicKey_apply, hpkd, hxg, hyp])
      refine ⟨hC, fun s₀ oracle out₁ st₁ hout ct ⟨u, hu⟩ ⟨v, hv⟩ => hG s₀ oracle out₁ st₁ hout _ ?_⟩
      have : (P.G₁.encode d u).length ≤ E n := hle (h1 d u) (by dsimp only [E]; omega)
      have : (P.GT.encode d v).length ≤ E n := hle (hT d v) (by dsimp only [E]; omega)
      enc_len [encCiphertextWord_apply, hu, hv]

end Cslib.Crypto.SakaiKasaharaIBE
