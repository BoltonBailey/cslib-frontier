/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Word
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Internal `(q + 1)`-SDH Reduction, PPT Witness, and Algebraic Extraction for BBS+

Internal definitions and algebraic extraction lemmas under `Cslib.Crypto.BBSPlusSig.Internal`
(privately imported by `CslibFrontier/Crypto/Computational/BBSPlusSig/Security.lean` and its
sibling proof submodules, never re-exported on the public `BBSPlusSig.Security` surface).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.Internal.bbsToQSDHAdversaryImpl`: direct uniform strict-PPT reduction
  turning any adaptive BBS+ forger into a `(q + 1)`-SDH solver for a fixed vector arity `r`.
* `Cslib.Crypto.BBSPlusSig.Internal.BBSRedEnv`: bundled challenge, mask, and precomputed polynomial
  state for the reduction handler.

## Main results

* `Cslib.Crypto.BBSPlusSig.Internal.isPPT_bbsToQSDHAdversaryImpl`: strict-PPT witness for
  `bbsToQSDHAdversaryImpl` at each fixed arity `r`.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsRedPost_qsdhWin_of_verify`: algebraic `(q + 1)`-SDH
  extraction from a verifying forgery whenever `x + eStar = 0` or the polynomial-division remainder
  is nonzero.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.Internal

open Cslib.Crypto.BBSPlusSig Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

/-! ### Bounded list, modular polynomial, and SDH helpers -/

/-- `(q + 1)`-SDH winning predicate on a `(c, σWord)` output at descriptor `d` and secret `x`. -/
@[expose] noncomputable def bbsQsdhWin (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : ZMod (P.G₀.order d)) (out : ℕ × List Bool) : Bool :=
  decide (x + (out.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
    out.2 = P.G₀.encode d ((x + (out.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d))

/-- Fixed-group `(qMax + 1)`-SDH experiment evaluated at descriptor `d`. -/
@[expose] noncomputable def qsdhExperimentAt (P : PairingGroupFamily) (d : P.G₀.Desc)
    (qMax : ℕ) (adversary : BonehBoyenSig.QSDHAdversary P) (n : ℕ) : Game :=
  BonehBoyenSig.qsdhGame P (fun _ => qMax + 1) (fun _ => PMF.pure d) adversary n

/-- Erase both `jStar` and `j` (assuming `j ≠ jStar`) from a list of root representatives. -/
@[expose] def omitTwoIdx (jStar j : ℕ) (xs : List ℕ) : List ℕ :=
  let afterStar := xs.eraseIdx jStar
  if j < jStar then afterStar.eraseIdx j else afterStar.eraseIdx (j - 1)

private def addScaledNat (q : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, acc, _, _ => acc % q
  | k + 1, acc, ms, ys =>
    addScaledNat q k ((acc + ms.headD 0 * ys.headD 0) % q) ms.tail ys.tail

private theorem evalCoeffList_neg_eq_rem {q : ℕ} (hq : 0 < q) (m : ℕ) (cs : List ℕ) :
    Polynomial.evalCoeffList (-(m : ZMod q)) (cs.map (Nat.cast : ℕ → ZMod q)) =
      ((BonehBoyenSig.polyDivLinear q m cs).2 : ZMod q) := by
  simpa [neg_add_cancel] using
    BonehBoyenSig.evalCoeffList_polyDivLinear (q := q) (m := m) hq cs (-(m : ZMod q))

@[local fun_prop]
private theorem computableInPolyTime_eraseIdx {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {xs : α → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun x => (xs x).eraseIdx (k x)) enc (encList encNat) := by
  simp_rw [List.eraseIdx_eq_take_drop_succ]
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_omitTwoIdx {α : Type} {enc : α ↪ List Bool}
    {jStar j : α → ℕ} {xs : α → List ℕ}
    (hjStar : ComputableInPolyTime jStar enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun x => omitTwoIdx (jStar x) (j x) (xs x)) enc (encList encNat) := by
  realize_ppt [omitTwoIdx]

@[local fun_prop]
private theorem computableInPolyTime_addScaledNat {α : Type} {enc : α ↪ List Bool}
    {q acc : α → ℕ} {ms ys : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime q enc encNat →
      ComputableInPolyTime acc enc encNat →
      ComputableInPolyTime ms enc (encList encNat) →
      ComputableInPolyTime ys enc (encList encNat) →
      ComputableInPolyTime (fun x => addScaledNat (q x) k (acc x) (ms x) (ys x)) enc encNat
  | 0, hq, hacc, _, _ => by realize_ppt [addScaledNat]
  | k + 1, hq, hacc, hms, hys => by
    unfold addScaledNat
    exact computableInPolyTime_addScaledNat k hq (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-! ### Reduction environment, oracle handler, and `(q + 1)`-SDH solver -/

/-- Base `(q + 1)`-SDH challenge data carried by the BBS+ reduction environment. -/
structure BBSRedBase (P : PairingGroupFamily) where
  /-- Security parameter. -/
  n : ℕ
  /-- Group description. -/
  d : P.G₀.Desc
  /-- Encoded challenge element `g₁^x`. -/
  pk₁Word : List Bool
  /-- Encoded power table `[g₀, g₀^x, …, g₀^{x^{q+1}}]`. -/
  powerWords : List (List Bool)

private enc_structure encBBSRedBase (P : PairingGroupFamily) : BBSRedBase P where
  n : encUnary,
  d : (P.G₀.encDesc),
  pk₁Word : encBits,
  powerWords : (encList encBits)

/-- Scalar linear-mask exponents `(bg, gg, b₀, g₀Exp)` for `g₀` and `h₀`. -/
structure BBSRedMasks where
  /-- Linear `x`-coefficient mask for `g₀`. -/
  bg : ℕ
  /-- Constant-term mask for `g₀`. -/
  gg : ℕ
  /-- Linear `x`-coefficient mask for `h₀`. -/
  b₀ : ℕ
  /-- Constant-term mask for `h₀`. -/
  g₀Exp : ℕ

private enc_structure encBBSRedMasks : BBSRedMasks where
  bg : encNat,
  gg : encNat,
  b₀ : encNat,
  g₀Exp : encNat

/-- Vector linear-mask lists `(bs, gs)`, pre-sampled nonces `es`, and Type-2 guess `jStar`. -/
structure BBSRedVecs where
  /-- Linear `x`-coefficient masks for message generators `h_i`. -/
  bs : List ℕ
  /-- Constant-term masks for message generators `h_i`. -/
  gs : List ℕ
  /-- Pre-sampled signing nonce exponents. -/
  es : List ℕ
  /-- Guessed Type-2 query index. -/
  jStar : ℕ

private enc_structure encBBSRedVecs : BBSRedVecs where
  bs : (encList encNat),
  gs : (encList encNat),
  es : (encList encNat),
  jStar : encUnary

/-- Precomputed mode bit, polynomial root list/coefficients, and encoded public key. -/
structure BBSRedPre where
  /-- Reduction branch bit (`false` for Type-1, `true` for Type-2). -/
  b : Bool
  /-- Polynomial roots included in `f(X)`. -/
  fRoots : List ℕ
  /-- Coefficient list of `f(X) = ∏ (X + e_i)`. -/
  fCoeffs : List ℕ
  /-- Encoded public key word passed to the forger. -/
  pkWord : List Bool

private enc_structure encBBSRedPre : BBSRedPre where
  b : encBool,
  fRoots : (encList encNat),
  fCoeffs : (encList encNat),
  pkWord : encBits

/-- Bundled state prepared once from a `(q + 1)`-SDH challenge before running the BBS+ forger. -/
structure BBSRedEnv (P : PairingGroupFamily) where
  /-- Challenge metadata and power table. -/
  base : BBSRedBase P
  /-- Scalar linear masks for `g₀` and `h₀`. -/
  masks : BBSRedMasks
  /-- Vector linear masks, nonces, and guessed index. -/
  vecs : BBSRedVecs
  /-- Mode bit, precomputed polynomial, and public key. -/
  pre : BBSRedPre

private enc_structure encBBSRedEnv (P : PairingGroupFamily) : BBSRedEnv P where
  base : (encBBSRedBase P),
  masks : encBBSRedMasks,
  vecs : encBBSRedVecs,
  pre : encBBSRedPre

private noncomputable def mkBBSRedHWords (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (fCoeffs : List ℕ) (powerWords : List (List Bool)) :
    ℕ → List ℕ → List ℕ → List (List Bool)
  | 0, _, _ => []
  | k + 1, bs, gs =>
    let bi := bs.headD 0
    let gi := gs.headD 0
    let hW := P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (PrimeOrderGroupFamily.polyMulLinearMod (P.G₀.order d) bi gi fCoeffs) powerWords
    hW :: mkBBSRedHWords P d fCoeffs powerWords k bs.tail gs.tail

@[local fun_prop]
private theorem computableInPolyTime_mkBBSRedHWords (P : BiDecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc}
    {fCoeffs : α → List ℕ} {powerWords : α → List (List Bool)} {bs gs : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime fCoeffs enc (encList encNat) →
      ComputableInPolyTime powerWords enc (encList encBits) →
      ComputableInPolyTime bs enc (encList encNat) →
      ComputableInPolyTime gs enc (encList encNat) →
      ComputableInPolyTime
        (fun x => mkBBSRedHWords P (d x) (fCoeffs x) (powerWords x) k (bs x) (gs x))
        enc (encList encBits)
  | 0, _, _, _, _, _ => by realize_ppt [mkBBSRedHWords]
  | k + 1, hd, hf, hp, hbs, hgs => by
    have _ := computableInPolyTime_mkBBSRedHWords P k hd hf hp
      (bs := fun x => (bs x).tail) (gs := fun x => (gs x).tail)
      (by realize_ppt) (by realize_ppt)
    realize_ppt [mkBBSRedHWords]

/-- Prepare the BBS+ reduction environment from a `(q + 1)`-SDH challenge base, mode bit `b`,
guessed index `jStar`, and sampled exponent list `exps`. -/
noncomputable def bbsRedPrepareEnv (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ)
    (exps : List ℕ) : BBSRedEnv P.toPairingGroupFamily :=
  let q := P.G₀.order base.d
  let bg := exps.headD 0 % q
  let gg := (exps.drop 1).headD 0 % q
  let b₀ := (exps.drop 2).headD 0 % q
  let g₀Exp := (exps.drop 3).headD 0 % q
  let bs := ((exps.drop 4).take r).map (· % q)
  let gs := ((exps.drop (4 + r)).take r).map (· % q)
  let qMax := base.powerWords.length - 2
  let es := ((exps.drop (4 + 2 * r)).take qMax).map (· % q)
  let fRoots := if b && (jStar < qMax) then es.eraseIdx jStar else es
  let fCoeffs := BonehBoyenSig.polyProd q 1 fRoots
  let cap := P.G₀.elemLenBound base.d
  let g₀W := P.G₀.evalPowers cap base.d
    (PrimeOrderGroupFamily.polyMulLinearMod q bg gg fCoeffs) base.powerWords
  let h₀W := P.G₀.evalPowers cap base.d
    (PrimeOrderGroupFamily.polyMulLinearMod q b₀ g₀Exp fCoeffs) base.powerWords
  let hWs := mkBBSRedHWords P base.d fCoeffs base.powerWords r bs gs
  let pkWord := encPKPayloadWord ⟨⟨g₀W, h₀W, hWs⟩, base.pk₁Word⟩
  ⟨base, ⟨bg, gg, b₀, g₀Exp⟩, ⟨bs, gs, es, jStar⟩, ⟨b, fRoots, fCoeffs, pkWord⟩⟩

/-- Deterministic post-sampling step of the reduction's signing oracle handler. -/
noncomputable def bbsRedHandlerPost (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (j : ℕ) (mNats : List ℕ) (sRaw : ℕ)
    (state : List (ℕ × List ℕ)) : List Bool × List (ℕ × List ℕ) :=
  let d := env.base.d
  let q := P.G₀.order d
  let qMax := env.vecs.es.length
  let sNat := sRaw % q
  let B := (env.masks.bg + sNat * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q
  let C := (env.masks.gg + sNat * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q
  let cap := P.G₀.elemLenBound d
  if env.pre.b && (j == env.vecs.jStar) && (env.vecs.jStar < qMax) then
    if B == 0 then ([], (0, mNats) :: state)
    else
      let invB := BinaryGcd.modInv B q
      let eNat := (C * invB) % q
      let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q 0 B env.pre.fCoeffs
      let aWord := P.G₀.evalPowers cap d hCoeffs env.base.powerWords
      (encSigPayloadWord ⟨aWord, eNat, sNat⟩, (eNat, mNats) :: state)
  else
    let eNat := env.vecs.es.getD j 0 % q
    let rootsJ := if env.pre.b && (env.vecs.jStar < qMax) then
      omitTwoIdx env.vecs.jStar j env.vecs.es else env.vecs.es.eraseIdx j
    let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q B C (BonehBoyenSig.polyProd q 1 rootsJ)
    let aWord := P.G₀.evalPowers cap d hCoeffs env.base.powerWords
    (encSigPayloadWord ⟨aWord, eNat, sNat⟩, (eNat, mNats) :: state)

/-- Stateful signing-oracle handler simulated by the `(q + 1)`-SDH reduction. -/
noncomputable def bbsRedHandler (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (state : List (ℕ × List ℕ)) : ProbComp (List Bool × List (ℕ × List ℕ)) :=
  match natListDecoder.decode req.2 with
  | none => pure ([], state)
  | some mNats =>
    let q := P.G₀.order env.base.d
    if (mNats.length == r) && mNats.all (· < q) then do
      let sRaw ← P.G₀.sampleExp env.base.n env.base.d
      return bbsRedHandlerPost P r env state.length mNats sRaw state
    else
      pure ([], state)

/-- Deterministic `(q + 1)`-SDH extraction post-processor applied to a forger output. -/
noncomputable def bbsRedPost (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (out : List Bool × List Bool) :
    ℕ × List Bool :=
  let d := env.base.d
  let q := P.G₀.order d
  if bbsVectorVerify P d r env.pre.pkWord out.1 out.2 then
    match natListDecoder.decode out.1, sigPayloadDecoder.decode out.2 with
    | some mStarNats, some ⟨aStarWord, eStarNat, sStarNat⟩ =>
      let negE := (q - eStarNat % q) % q
      if P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) == env.base.pk₁Word then
        ((eStarNat + 1) % q, P.G₀.encode d (P.G₀.generator d))
      else
        let BStar :=
          (env.masks.bg + sStarNat * env.masks.b₀ + addScaledNat q r 0 mStarNats env.vecs.bs) % q
        let CStar :=
          (env.masks.gg + sStarNat * env.masks.g₀Exp + addScaledNat q r 0 mStarNats env.vecs.gs) % q
        let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q BStar CStar env.pre.fCoeffs
        let divRes := BonehBoyenSig.polyDivLinear q eStarNat hCoeffs
        if divRes.2 == 0 then (0, [])
        else
          let qG₀ := P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 env.base.powerWords
          let diff := P.G₀.add (d, aStarWord, P.G₀.smul (d, q - 1, qG₀))
          let invR := BinaryGcd.modInv divRes.2 q
          (eStarNat % q, P.G₀.smul (d, invR, diff))
    | _, _ => (0, [])
  else
    (0, [])

private noncomputable def bbsRedRunAndPost (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) (env : BBSRedEnv P.toPairingGroupFamily) : ProbComp (ℕ × List Bool) := do
  let (forged, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) (bbsRedHandler P r env))
      (adversary env.base.n
        (encProd P.G₀.encDesc encBits (env.base.d, env.pre.pkWord)))).run []
  return bbsRedPost P r env forged

/-- Internal implementation of the uniform strict-PPT reduction turning any adaptive word-level
BBS+ forger into a `(q + 1)`-SDH solver for a fixed message-vector arity `r`. -/
noncomputable def bbsToQSDHAdversaryImpl (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) : BonehBoyenSig.QSDHAdversary P.toPairingGroupFamily :=
  fun n inp => do
    let d := inp.desc
    let qMax := inp.powers.length - 2
    let b ← ProbComp.uniform Bool
    let jStar ← ProbComp.sampleDyadicIndex qMax
    let exps ← OracleComp.replicate (qMax + 2 * r + 4) (P.G₀.sampleExp n d)
    let env := bbsRedPrepareEnv P r ⟨n, d, inp.uWord, inp.powers⟩ b jStar exps
    bbsRedRunAndPost P r adversary env

/-! ### Uniform strict-PPT certificate for the reduction -/

private abbrev encBBSState : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encProd encNat (encList encNat))

@[local fun_prop]
private theorem computableInPolyTime_bbsRedPrepareEnv (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((BBSRedBase P.toPairingGroupFamily × Bool) × ℕ) × List ℕ =>
        bbsRedPrepareEnv P r p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encBBSRedBase P.toPairingGroupFamily) encBool) encUnary)
        (encList encNat))
      (encBBSRedEnv P.toPairingGroupFamily) := by
  realize_ppt [bbsRedPrepareEnv]

@[local fun_prop]
private theorem computableInPolyTime_bbsRedHandlerPost (P : BiDecodablePairingGroupFamily) (r : ℕ)
    {α : Type} {enc : α ↪ List Bool}
    {env : α → BBSRedEnv P.toPairingGroupFamily}
    {j sRaw : α → ℕ} {mNats : α → List ℕ} {state : α → List (ℕ × List ℕ)}
    (henv : ComputableInPolyTime env enc (encBBSRedEnv P.toPairingGroupFamily))
    (hj : ComputableInPolyTime j enc encUnary)
    (hmNats : ComputableInPolyTime mNats enc (encList encNat))
    (hsRaw : ComputableInPolyTime sRaw enc encNat)
    (hstate : ComputableInPolyTime state enc encBBSState) :
    ComputableInPolyTime
      (fun x => bbsRedHandlerPost P r (env x) (j x) (mNats x) (sRaw x) (state x))
      enc (encProd encBits encBBSState) := by
  realize_ppt [bbsRedHandlerPost]

private theorem isPPTOn_bbsRedHandler (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encHandlerCall (encBBSRedEnv P.toPairingGroupFamily) encUnit encBBSState)
      (encProd encBits encBBSState)
      (fun ⟨env, req, st⟩ => bbsRedHandler P r env req st) := by
  have _ := natListDecoder.computable
  realize_ppt [bbsRedHandler]

private noncomputable def bbsRedHandlerBound (P : PairingGroupFamily)
    (env : BBSRedEnv P) (req : List Bool) : ℕ :=
  2 * P.G₀.elemLenBound env.base.d +
    4 * (encNat (P.G₀.order env.base.d)).length + 2 * req.length + 24

private theorem computableInPolyTime_bbsRedHandlerBound (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BBSRedEnv P × List Bool => bbsRedHandlerBound P p.1 p.2)
      (encProd (encBBSRedEnv P) encBits) encUnary := by
  realize_ppt [bbsRedHandlerBound]

private theorem length_encSigPayloadWord_le {aWord : List Bool} {e s b0 bq : ℕ}
    (ha : aWord.length ≤ b0) (he : (encNat e).length ≤ bq) (hs : (encNat s).length ≤ bq) :
    (encSigPayloadWord ⟨aWord, e, s⟩).length ≤ 2 * b0 + 4 * bq + 6 := by
  rw [encSigPayloadWord_apply]
  enc_len

private theorem bbsRedHandler_support_cases (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) {res : List Bool × List (ℕ × List ℕ)}
    (hres : res ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    res = ([], st) ∨ ∃ mNats sRaw, natListDecoder.decode req.2 = some mNats ∧
      mNats.length = r ∧ mNats.all (· < P.G₀.order env.base.d) = true ∧
      res = bbsRedHandlerPost P r env st.length mNats sRaw st := by
  dsimp only [bbsRedHandler] at hres
  cases hm : natListDecoder.decode req.2 with
  | none =>
    simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    exact Or.inl hres
  | some mNats =>
    rw [hm] at hres
    by_cases hc : ((mNats.length == r) && mNats.all (· < P.G₀.order env.base.d)) = true
    · dsimp only at hres
      rw [ite_eq_left hc] at hres
      supp_cases hres with ⟨sRaw, -, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Or.inr ⟨mNats, sRaw, rfl, hc.1, hc.2, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      exact Or.inl hres

private theorem bbsRedHandler_preserve_step (P : BiDecodablePairingGroupFamily)
    (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) (res : List Bool × List (ℕ × List ℕ))
    (hres : res ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    res.1.length ≤ bbsRedHandlerBound P.toPairingGroupFamily env req.2 ∧
      (encBBSState res.2).length ≤
        (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily env req.2 := by
  rcases bbsRedHandler_support_cases P r env req st hres with rfl | ⟨mNats, sRaw, hm, _, _, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
  · have hqPos : 0 < P.G₀.order env.base.d := (P.G₀.prime_order env.base.d).pos
    have hmL : (encList encNat mNats).length = req.2.length :=
      congrArg List.length ((natListDecoder.decode_eq_some_iff req.2 mNats).mp hm)
    have hstAdd : ∀ eNat ≤ P.G₀.order env.base.d,
        (encBBSState ((eNat, mNats) :: st)).length ≤
          (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily env req.2 :=
      fun eNat he => by
        have := length_encNat_mono he
        dsimp only [encBBSState, bbsRedHandlerBound] at *
        enc_len
    have hsigAdd : ∀ coeffs eNat sNat, eNat ≤ P.G₀.order env.base.d →
        sNat ≤ P.G₀.order env.base.d →
        (encSigPayloadWord ⟨P.G₀.evalPowers (P.G₀.elemLenBound env.base.d) env.base.d
          coeffs env.base.powerWords, eNat, sNat⟩).length ≤
          bbsRedHandlerBound P.toPairingGroupFamily env req.2 := fun coeffs eNat sNat he hs => by
      have haLen := (P.G₀.length_evalPowers_le (P.G₀.elemLenBound env.base.d) env.base.d coeffs
        env.base.powerWords).trans (max_le (P.G₀.length_encode_le_elemLenBound _ _) le_rfl)
      have := length_encSigPayloadWord_le haLen (length_encNat_mono he) (length_encNat_mono hs)
      dsimp only [bbsRedHandlerBound]
      omega
    dsimp only [bbsRedHandlerPost]
    split_ifs
    · exact ⟨Nat.zero_le _, hstAdd 0 (Nat.zero_le _)⟩
    all_goals
      exact ⟨hsigAdd _ _ _ (Nat.mod_lt _ hqPos).le (Nat.mod_lt _ hqPos).le,
        hstAdd _ (Nat.mod_lt _ hqPos).le⟩

private theorem isPPT_bbsRunBody (P : BiDecodablePairingGroupFamily)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encBBSRedEnv P.toPairingGroupFamily)
      (encProd (encProd encBits encBits) encBBSState)
      (fun env : BBSRedEnv P.toPairingGroupFamily =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (bbsRedHandler P r env))
          (adversary env.base.n
            (encProd P.G₀.encDesc encBits (env.base.d, env.pre.pkWord)))).run []) := by
  have hpair : ComputableInPolyTime
      (fun e : BBSRedEnv P.toPairingGroupFamily => (e.base.d, e.pre.pkWord))
      (encBBSRedEnv P.toPairingGroupFamily) (encProd P.G₀.encDesc encBits) := by fun_prop
  exact hadv.run_interpret_preprocess
    ((by fun_prop : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily => e.base.n)
      (encBBSRedEnv P.toPairingGroupFamily) encUnary).prod hpair.encoding_comp)
    (isPPTOn_bbsRedHandler P r) (ComputableInPolyTime.const ([] : List (ℕ × List ℕ)))
    (fun _ _ => True) (fun _ => trivial)
    (computableInPolyTime_bbsRedHandlerBound P.toPairingGroupFamily)
    (fun env req st _ res hres =>
      ⟨trivial, bbsRedHandler_preserve_step P r env req st res hres⟩)

/-- `bbsToQSDHAdversaryImpl` is uniformly strict PPT (for each fixed arity `r`, with polynomial
bounds depending on `r`) whenever the input word forger is uniform oracle PPT. -/
theorem isPPT_bbsToQSDHAdversaryImpl (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    BonehBoyenSig.QSDHAdversary.IsPPT (bbsToQSDHAdversaryImpl P r adversary) := by
  have _ : IsPPTOn (encBBSRedEnv P.toPairingGroupFamily) (encProd encNat encBits)
      (bbsRedRunAndPost P r adversary) := by
    have _ := isPPT_bbsRunBody P r adversary hadv
    have _ : ComputableInPolyTime
        (fun p : BBSRedEnv P.toPairingGroupFamily × ((List Bool × List Bool) × List (ℕ × List ℕ)) =>
          bbsRedPost P r p.1 p.2.1)
        (encProd (encBBSRedEnv P.toPairingGroupFamily)
          (encProd (encProd encBits encBits) encBBSState)) (encProd encNat encBits) := by
      have _ := natListDecoder.computable
      have _ := sigPayloadDecoder.computable
      realize_ppt [bbsRedPost]
    unfold bbsRedRunAndPost
    realize_ppt
  unfold BonehBoyenSig.QSDHAdversary.IsPPT
  realize_ppt [bbsToQSDHAdversaryImpl]

/-! ### Algebraic extraction and reduction evaluation lemmas -/

/-- Affine linear combination `a + s * b + ∑ i, m i * c i` in `ZMod q`. -/
@[expose] def bbsLinComb {q r : ℕ} (a b : ZMod q) (c : Fin r → ZMod q)
    (s : ZMod q) (m : Fin r → ZMod q) : ZMod q :=
  a + s * b + ∑ i : Fin r, m i * c i

/-- Monic linear-root polynomial evaluation `∏ t ∈ roots, (z + t)` in `ZMod q`. -/
@[expose] def rootsProd {q : ℕ} (z : ZMod q) (roots : List ℕ) : ZMod q :=
  (roots.map fun (t : ℕ) => z + (t : ZMod q)).prod

private theorem addScaledNat_zmod_cast {q : ℕ} [NeZero q] :
    ∀ (k acc : ℕ) (ms ys : List ℕ),
      ((addScaledNat q k acc ms ys : ℕ) : ZMod q) =
        (acc : ZMod q) + ∑ i : Fin k, (ms.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q)
  | 0, acc, _, _ => by simp [addScaledNat, ZMod.natCast_mod]
  | k + 1, acc, ms, ys => by
    rw [addScaledNat, addScaledNat_zmod_cast k _ ms.tail ys.tail,
      Fin.sum_univ_succ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    simp only [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_tail,
      Fin.val_zero, Fin.val_succ]
    ring

private theorem mod_addScaledNat_ofFn {q : ℕ} [NeZero q] {r : ℕ}
    (b b₀ s : ZMod q) (m bs : Fin r → ZMod q) :
    (b.val + s.val * b₀.val + addScaledNat q r 0
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => (bs i).val)) % q =
      (bbsLinComb b b₀ bs s m).val := by
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    addScaledNat_zmod_cast, Nat.cast_zero, zero_add]
  simp [bbsLinComb, List.getD_eq_getElem?_getD]

private theorem evalPowers_powerTable_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (coeffs : List ℕ) (hlen : coeffs.length ≤ qMax + 2) :
    P.G₀.evalPowers (P.G₀.elemLenBound d) d coeffs (P.G₀.powerTable d (qMax + 1) x) =
      P.G₀.encode d (Polynomial.evalCoeffList x (coeffs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) •
        P.G₀.generator d) :=
  P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
    coeffs (P.G₀.powerTable d (qMax + 1) x) x (P.G₀.generator d)
    (by rw [PrimeOrderGroupFamily.length_powerTable]; omega)
    fun j hj => P.G₀.getElem_powerTable d (qMax + 1) x _

private theorem evalPowers_polyMulLinearMod (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (a b : ℕ) (roots : List ℕ) (hlen : roots.length ≤ qMax) :
    let q := P.G₀.order d
    P.G₀.evalPowers (P.G₀.elemLenBound d) d
        (PrimeOrderGroupFamily.polyMulLinearMod q a b (BonehBoyenSig.polyProd q 1 roots))
        (P.G₀.powerTable d (qMax + 1) x) =
      P.G₀.encode d
        ((rootsProd x roots * ((a : ZMod q) * x + (b : ZMod q))) • P.G₀.generator d) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  have h1 := PrimeOrderGroupFamily.length_polyMulLinearMod_le (P.G₀.order d) a b
    (BonehBoyenSig.polyProd (P.G₀.order d) 1 roots)
  have h2 := BonehBoyenSig.polyProd_length_le (P.G₀.order d) 1 roots
  dsimp only [rootsProd]
  rw [evalPowers_powerTable_eq P d x _ (by omega),
    PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod, BonehBoyenSig.evalCoeffList_polyProd hq]
  congr 2
  simp only [Nat.cast_one, one_mul]
  ring

private theorem mkBBSRedHWords_eq_ofFn (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (roots : List ℕ) (hlen : roots.length ≤ qMax) :
    ∀ (k : ℕ) (bs gs : List ℕ),
      let q := P.G₀.order d
      mkBBSRedHWords P d (BonehBoyenSig.polyProd q 1 roots) (P.G₀.powerTable d (qMax + 1) x)
          k bs gs =
        List.ofFn fun i : Fin k =>
          P.G₀.encode d ((rootsProd x roots *
            ((bs.getD i.val 0 : ZMod q) * x + (gs.getD i.val 0 : ZMod q))) • P.G₀.generator d)
  | 0, _, _ => by simp [mkBBSRedHWords]
  | k + 1, bs, gs => by
    simp only [mkBBSRedHWords, List.ofFn_succ, List.cons.injEq, List.headD_eq_getD, Fin.val_zero]
    refine ⟨evalPowers_polyMulLinearMod P d x _ _ roots hlen, ?_⟩
    rw [mkBBSRedHWords_eq_ofFn P d x roots hlen k bs.tail gs.tail]
    exact congrArg List.ofFn (funext fun i => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_tail, Fin.val_succ])

/-- Algebraic BBS+ parameters generated by the reduction from mask exponents and `fVal = f(x)`. -/
@[expose] noncomputable def bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P d r ((fVal * (bg * x + gg)) • P.G₀.generator d)
    ((fVal * (b₀ * x + g₀Exp)) • P.G₀.generator d)
    fun i => (fVal * (bs i * x + gs i)) • P.G₀.generator d

/-- Algebraic BBS+ parameters read directly from a reduction environment `env` and `fVal = f(x)`. -/
@[expose] noncomputable def bbsRedEnvParams (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal : ZMod (P.G₀.order d)) (env : BBSRedEnv P) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  bbsRedParamsOf P d r x fVal env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
    (fun i => (env.vecs.bs.getD i.val 0 : ZMod (P.G₀.order d)))
    (fun i => (env.vecs.gs.getD i.val 0 : ZMod (P.G₀.order d)))

private theorem msgCommit_bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d))
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    msgCommit (bbsRedParamsOf P d r x fVal bg gg b₀ g₀Exp bs gs) s m =
      (fVal * (bbsLinComb bg b₀ bs s m * x + bbsLinComb gg g₀Exp gs s m)) •
        P.G₀.generator d := by
  dsimp only [msgCommit, bbsRedParamsOf, toBBSParams, bbsLinComb]
  simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  have hs : (∑ i : Fin r, m i * (fVal * (bs i * x + gs i))) =
      fVal * x * (∑ i : Fin r, m i * bs i) + fVal * (∑ i : Fin r, m i * gs i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

private theorem bbsRedPrepareEnv_fRoots_len_powerTable (P : BiDecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    (bbsRedPrepareEnv P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
      P.G₀.powerTable d (qMax + 1) x⟩ b jStar exps).pre.fRoots.length ≤ qMax := by
  dsimp only [bbsRedPrepareEnv]
  have hesLen : (((exps.drop (4 + 2 * r)).take
      ((P.G₀.powerTable d (qMax + 1) x).length - 2)).map (· % P.G₀.order d)).length ≤ qMax := by
    simp only [List.length_map, List.length_take, PrimeOrderGroupFamily.length_powerTable]
    omega
  split_ifs
  · exact (List.length_eraseIdx_le _ _).trans hesLen
  · exact hesLen

/-- Exact public-key word produced by `bbsRedPrepareEnv` on a `(qMax + 1)`-power table. -/
theorem bbsRedPrepareEnv_pkWord (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, P.G₀.powerTable d (qMax + 1) x⟩ b jStar exps
    let params := bbsRedEnvParams P.toPairingGroupFamily d r x (rootsProd x env.pre.fRoots) env
    env.pre.pkWord = encPKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
      List.ofFn fun i => P.G₀.encode d (params.h i)⟩, pk₁Word⟩ := by
  intro pk₁Word env params
  have hlen := bbsRedPrepareEnv_fRoots_len_powerTable P r n d qMax x b jStar exps
  have hg₀ := evalPowers_polyMulLinearMod P d x env.masks.bg env.masks.gg env.pre.fRoots hlen
  have hh₀ := evalPowers_polyMulLinearMod P d x env.masks.b₀ env.masks.g₀Exp env.pre.fRoots hlen
  have hhW := mkBBSRedHWords_eq_ofFn P d x env.pre.fRoots hlen r env.vecs.bs env.vecs.gs
  dsimp only [env, bbsRedPrepareEnv] at hg₀ hh₀ hhW ⊢
  rw [hg₀, hh₀, hhW]
  rfl

/-- Field-level characterization of `bbsRedPrepareEnv` so downstream modules do not unfold it. -/
theorem bbsRedPrepareEnv_fields (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    let q := P.G₀.order base.d
    let qMax := base.powerWords.length - 2
    let es := ((exps.drop (4 + 2 * r)).take qMax).map (· % q)
    let env := bbsRedPrepareEnv P r base b jStar exps
    env.base = base ∧ env.masks.bg = exps.headD 0 % q ∧
      env.masks.gg = (exps.drop 1).headD 0 % q ∧ env.masks.b₀ = (exps.drop 2).headD 0 % q ∧
      env.masks.g₀Exp = (exps.drop 3).headD 0 % q ∧
      env.vecs.bs = ((exps.drop 4).take r).map (· % q) ∧
      env.vecs.gs = ((exps.drop (4 + r)).take r).map (· % q) ∧
      env.vecs.es = es ∧ env.vecs.jStar = jStar ∧ env.pre.b = b ∧
      env.pre.fRoots = (if b && (jStar < qMax) then es.eraseIdx jStar else es) ∧
      env.pre.fCoeffs = BonehBoyenSig.polyProd q 1 env.pre.fRoots :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Congruence for `bbsRedPrepareEnv` when two exponent lists agree on every reduced slice. -/
theorem bbsRedPrepareEnv_congr (P : BiDecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (e₁ e₂ : List ℕ)
    (hbg : e₁.headD 0 % P.G₀.order base.d = e₂.headD 0 % P.G₀.order base.d)
    (hgg : (e₁.drop 1).headD 0 % P.G₀.order base.d = (e₂.drop 1).headD 0 % P.G₀.order base.d)
    (hb₀ : (e₁.drop 2).headD 0 % P.G₀.order base.d = (e₂.drop 2).headD 0 % P.G₀.order base.d)
    (hg₀ : (e₁.drop 3).headD 0 % P.G₀.order base.d = (e₂.drop 3).headD 0 % P.G₀.order base.d)
    (hbs : ((e₁.drop 4).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop 4).take r).map (· % P.G₀.order base.d))
    (hgs : ((e₁.drop (4 + r)).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + r)).take r).map (· % P.G₀.order base.d))
    (hes : ((e₁.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d)) :
    bbsRedPrepareEnv P r base b jStar e₁ = bbsRedPrepareEnv P r base b jStar e₂ := by
  dsimp only [bbsRedPrepareEnv]
  rw [hbg, hgg, hb₀, hg₀, hbs, hgs, hes]

private theorem bbsRedPost_negE_chk (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x eStar : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let negE := (q - eStar.val % q) % q
    (P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) ==
        P.G₁.encode d (x • P.G₁.generator d)) = decide (x + eStar = 0) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  dsimp only
  rw [P.G₁.smul_encode, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val]
  by_cases hxe : x + eStar = 0
  · rw [show -eStar = x by linear_combination -hxe]
    simp [hxe]
  · rw [beq_false_of_ne fun h => hxe (by
      linear_combination -(P.G₁.toFamily.smul_generator_injective d (P.G₁.encode_injective d h)))]
    simp [hxe]

private theorem bbsRedPost_qsdhWin_of_rem_ne (P : BiDecodablePairingGroupFamily) {r qMax : ℕ}
    (d : P.G₀.Desc) (x : ZMod (P.G₀.order d)) {env : BBSRedEnv P.toPairingGroupFamily}
    (hfCoeffs : env.pre.fCoeffs = BonehBoyenSig.polyProd (P.G₀.order d) 1 env.pre.fRoots)
    (hlenF : env.pre.fRoots.length ≤ qMax) {mStar : Fin r → ZMod (P.G₀.order d)}
    {aStar : P.G₀.Carrier d} {eStar sStar : ZMod (P.G₀.order d)} {BNat CNat : ℕ} :
    let q := P.G₀.order d
    let divRes := BonehBoyenSig.polyDivLinear q eStar.val
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs)
    let params := bbsRedEnvParams P.toPairingGroupFamily d r x (rootsProd x env.pre.fRoots) env
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ → x + eStar ≠ 0 →
    (BNat : ZMod q) = bbsLinComb env.masks.bg env.masks.b₀
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q)) sStar mStar →
    (CNat : ZMod q) = bbsLinComb env.masks.gg env.masks.g₀Exp
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar →
    divRes.2 ≠ 0 →
    bbsQsdhWin P.toPairingGroupFamily d x (eStar.val % q,
      P.G₀.smul (d, BinaryGcd.modInv divRes.2 q,
        P.G₀.add (d, P.G₀.encode d aStar, P.G₀.smul (d, q - 1,
          P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1
            (P.G₀.powerTable d (qMax + 1) x))))) = true := by
  intro q divRes params hver hxe hB hC hremNat
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have : NeZero q := ⟨hqPos.ne'⟩
  have hlenQ : divRes.1.length ≤ qMax + 2 := by
    have := BonehBoyenSig.polyDivLinear_quot_length_le (q := q) (m := eStar.val)
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs)
    have := PrimeOrderGroupFamily.length_polyMulLinearMod_le q BNat CNat env.pre.fCoeffs
    have : env.pre.fCoeffs.length ≤ env.pre.fRoots.length + 1 :=
      hfCoeffs ▸ BonehBoyenSig.polyProd_length_le q 1 env.pre.fRoots
    dsimp only [divRes]
    omega
  have hdivId : Polynomial.evalCoeffList x (divRes.1.map (Nat.cast : ℕ → ZMod q)) * (x + eStar) +
      (divRes.2 : ZMod q) =
      rootsProd x env.pre.fRoots * ((BNat : ZMod q) * x + (CNat : ZMod q)) := by
    have hd := BonehBoyenSig.evalCoeffList_polyDivLinear (q := q) (m := eStar.val) hqPos
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs) x
    rw [ZMod.natCast_zmod_val, mul_comm (x + eStar)] at hd
    rw [← hd, PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod, hfCoeffs,
      BonehBoyenSig.evalCoeffList_polyProd hqPos]
    simp only [rootsProd, Nat.cast_one, one_mul, mul_comm]
  have hdiff : P.G₀.add (d, P.G₀.encode d aStar, P.G₀.smul (d, q - 1,
      P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 (P.G₀.powerTable d (qMax + 1) x))) =
      P.G₀.encode d (((x + eStar)⁻¹ * (divRes.2 : ZMod q)) • P.G₀.generator d) := by
    have haEq : aStar = (x + eStar)⁻¹ • msgCommit params sStar mStar := by
      simpa [signVal] using congrArg Sig.A (eq_signVal_of_verify params
        (fun u hu => P.pair_right_generator_injective d
          (by simpa [params, bbsRedEnvParams, bbsRedParamsOf, toBBSParams] using hu))
        x mStar ⟨aStar, eStar, sStar⟩ hxe hver)
    dsimp only [params, bbsRedEnvParams] at haEq
    rw [evalPowers_powerTable_eq P d x divRes.1 hlenQ, P.G₀.smul_encode, P.G₀.add_encode, haEq,
      msgCommit_bbsRedParamsOf, smul_smul, ZMod.natCast_self_sub_one, smul_smul, ← add_smul]
    congr 1
    rw [← hB, ← hC, ← hdivId, mul_add,
      mul_left_comm _ (Polynomial.evalCoeffList x (divRes.1.map (Nat.cast : ℕ → ZMod q))),
      inv_mul_cancel₀ hxe, mul_one, neg_one_mul, add_right_comm, add_neg_cancel, zero_add]
  have hremLt : divRes.2 < q := BonehBoyenSig.polyDivLinear_rem_lt (q := q) (m := eStar.val) hqPos _
  have hremZ : (divRes.2 : ZMod q) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hremNat) hremLt
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have houtA : ((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) *
      ((x + eStar)⁻¹ * (divRes.2 : ZMod q)) = (x + eStar)⁻¹ := by
    rw [BinaryGcd.natCast_modInv_eq_inv_of_prime hprime.out (Nat.pos_of_ne_zero hremNat) hremLt,
      mul_left_comm, inv_mul_cancel₀ hremZ, mul_one]
  simpa [bbsQsdhWin, hdiff, P.G₀.smul_encode, smul_smul, houtA] using hxe

/-- Algebraic `(q + 1)`-SDH extraction: any verifying forgery under a nonzero secret exponent `x`
causes `bbsRedPost` to satisfy `bbsQsdhWin` whenever `x + eStar = 0` or the linear-division
remainder is nonzero. -/
theorem bbsRedPost_qsdhWin_of_verify (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (hx : x ≠ 0) (b : Bool) (jStar : ℕ)
    (exps : List ℕ) {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)} :
    let q := P.G₀.order d
    let env := bbsRedPrepareEnv P r
      ⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₀.powerTable d (qMax + 1) x⟩ b jStar exps
    let params := bbsRedEnvParams P.toPairingGroupFamily d r x (rootsProd x env.pre.fRoots) env
    let BStar := bbsLinComb env.masks.bg env.masks.b₀
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q)) sStar mStar
    let CStar := bbsLinComb env.masks.gg env.masks.g₀Exp
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ →
    (x + eStar = 0 ∨ (BStar * (-eStar) + CStar) * rootsProd (-eStar) env.pre.fRoots ≠ 0) →
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env
      (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩)) =
      true := by
  intro q env params BStar CStar hver hok
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have : NeZero q := ⟨hqPos.ne'⟩
  have hpkNe : x • P.G₁.generator d ≠ 0 := fun h =>
    hx (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h))
  have hverW : bbsVectorVerify P d r env.pre.pkWord (encodeMsgVector mStar)
      (encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩) = true := by
    rw [bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x b jStar exps]
    exact (bbsVectorVerify_encode_iff P d r params.g₀ params.h₀ params.h
      (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩).mpr ⟨hpkNe, hver⟩
  dsimp only [bbsRedPost]
  rw [show env.base.d = d from rfl,
    show env.base.pk₁Word = P.G₁.encode d (x • P.G₁.generator d) from rfl,
    show env.base.powerWords = P.G₀.powerTable d (qMax + 1) x from rfl, hverW]
  simp only [↓reduceIte, encodeMsgVector, natListDecoder.decode_enc, sigPayloadDecoder.decode_enc,
    bbsRedPost_negE_chk P.toPairingGroupFamily d x eStar]
  by_cases hxe : x + eStar = 0
  · have h1 : x + (((eStar.val + 1) % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) = 1 := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      linear_combination hxe
    simp only [decide_eq_true hxe, ↓reduceIte, bbsQsdhWin, h1, inv_one, one_smul, decide_eq_true_eq]
    exact ⟨one_ne_zero, trivial⟩
  · let mNats := List.ofFn fun i : Fin r => (mStar i).val
    have hlin : ∀ (a c : ℕ) (ys : List ℕ),
        (((a + sStar.val * c + addScaledNat q r 0 mNats ys) % q : ℕ) : ZMod q) =
          bbsLinComb a c (fun i => (ys.getD i.val 0 : ZMod q)) sStar mStar := fun a c ys => by
      simp [bbsLinComb, mNats, ZMod.natCast_mod, addScaledNat_zmod_cast, List.getD_eq_getElem?_getD]
    have hB := hlin env.masks.bg env.masks.b₀ env.vecs.bs
    have hC := hlin env.masks.gg env.masks.g₀Exp env.vecs.gs
    let divRes := BonehBoyenSig.polyDivLinear q eStar.val
      (PrimeOrderGroupFamily.polyMulLinearMod q
        ((env.masks.bg + sStar.val * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q)
        ((env.masks.gg + sStar.val * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q)
        env.pre.fCoeffs)
    have hremNat : divRes.2 ≠ 0 := fun h0 => (hok.resolve_left hxe) (by
      have hcast : (divRes.2 : ZMod q) =
          (BStar * (-eStar) + CStar) * rootsProd (-eStar) env.pre.fRoots := by
        rw [← ZMod.natCast_zmod_val eStar, ← evalCoeffList_neg_eq_rem hqPos eStar.val _,
          ZMod.natCast_zmod_val, PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod,
          hB, hC, show env.pre.fCoeffs = BonehBoyenSig.polyProd q 1 env.pre.fRoots from rfl,
          BonehBoyenSig.evalCoeffList_polyProd hqPos, Nat.cast_one, one_mul]
        rfl
      rw [← hcast, h0, Nat.cast_zero])
    have hrem' := hremNat
    dsimp -zetaDelta only [divRes, mNats, q] at hrem'
    simp only [decide_eq_false hxe, beq_false_of_ne hrem', Bool.false_eq_true, ↓reduceIte]
    exact bbsRedPost_qsdhWin_of_rem_ne P d x rfl
      (bbsRedPrepareEnv_fRoots_len_powerTable P r n d qMax x b jStar exps) hver hxe hB hC hremNat

private theorem decodeMsgVector_eq_some_iff_natList {q r : ℕ} [Fact q.Prime] (w : List Bool)
    (mNats : List ℕ) :
    natListDecoder.decode w = some mNats ∧ mNats.length = r ∧ mNats.all (· < q) = true ↔
      ∃ m : Fin r → ZMod q, decodeMsgVector q r w = some m ∧
        mNats = (List.ofFn fun i => (m i).val) ∧ w = encodeMsgVector m := by
  constructor
  · rintro ⟨hdec, hlen, hall⟩
    have hall' : ∀ v ∈ mNats, v < q := fun v hv =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hall v hv)
    let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
    have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
      List.ext_getElem (by simp [hlen]) fun i hi1 _ => by
        simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt (hall' mNats[i] (List.getElem_mem hi1)),
          List.getD_eq_getElem?_getD, hi1]
    have hw : w = encodeMsgVector m :=
      ((natListDecoder.decode_eq_some_iff w mNats).mp hdec).symm.trans (congrArg _ hmList)
    exact ⟨m, hw ▸ decodeMsgVector_encode m, hmList, hw⟩
  · rintro ⟨m, _, rfl, rfl⟩
    exact ⟨natListDecoder.decode_enc _, List.length_ofFn, list_ofFn_zmodVal_all_lt m⟩

section HandlerEval

variable (P : BiDecodablePairingGroupFamily)

/-- Evaluation of `bbsRedHandler` on an ill-formed signing query. -/
theorem eval_bbsRedHandler_none (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily)
    (req : Unit × List Bool) (st : List (ℕ × List ℕ)) {d : P.G₀.Desc} (hd : env.base.d = d)
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = none) :
    ProbComp.eval (bbsRedHandler P r env req st) = PMF.pure ([], st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  dsimp only [bbsRedHandler]
  rw [hd]
  cases hnat : natListDecoder.decode req.2 with
  | none => simp only [ProbComp.eval_pure]
  | some mNats =>
    dsimp only
    rw [show ((mNats.length == r) && mNats.all (· < P.G₀.order d)) = false from
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases (decodeMsgVector_eq_some_iff_natList req.2 mNats).mp ⟨hnat, h⟩ with ⟨_, hm', _⟩
        exact nomatch hm.symm.trans hm']
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Evaluation of `bbsRedHandler` on a well-formed signing query. -/
theorem eval_bbsRedHandler_some (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily)
    (req : Unit × List Bool) (st : List (ℕ × List ℕ)) {n : ℕ} {d : P.G₀.Desc}
    (hn : env.base.n = n) (hd : env.base.d = d) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = some m) :
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rcases (decodeMsgVector_eq_some_iff_natList req.2 _).mpr
    ⟨m, hm, rfl, encodeMsgVector_eq_of_decode_eq_some hm⟩ with ⟨hnat, hlen, hmall⟩
  dsimp only [bbsRedHandler]
  rw [hnat, hn, hd]
  simp only [hlen, beq_self_eq_true, Bool.true_and, hmall, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure]
  rfl

/-- Each `bbsRedHandler` step increases the query-log length by `0` or `1`. -/
theorem bbsRedHandler_length_bounds (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily)
    (req : Unit × List Bool) (st : List (ℕ × List ℕ)) {a : List Bool} {s' : List (ℕ × List ℕ)}
    (hmem : (a, s') ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    st.length ≤ s'.length ∧ s'.length ≤ st.length + 1 := by
  rcases bbsRedHandler_support_cases P r env req st hmem with h | ⟨mNats, sRaw, _, _, _, hs⟩
  · rw [(Prod.mk.inj h).2]
    exact ⟨le_rfl, Nat.le_succ _⟩
  · dsimp only [bbsRedHandlerPost] at hs
    split_ifs at hs
    all_goals
      rw [(Prod.mk.inj hs).2]
      exact ⟨Nat.le_succ _, le_rfl⟩

end HandlerEval

/-- Witness that `env`'s base, scalar masks, and vector masks match concrete `ZMod q` values. -/
structure BBSRedEnvFields (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) {r qMax : ℕ}
    (x : ZMod (P.G₀.order d)) (env : BBSRedEnv P)
    (bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d)) : Prop where
  /-- Security parameter field matches `n`. -/
  hn : env.base.n = n
  /-- Group description field matches `d`. -/
  hd : env.base.d = d
  /-- Power-table field matches `P.G₀.powerTable d (qMax + 1) x`. -/
  hpw : env.base.powerWords = P.G₀.powerTable d (qMax + 1) x
  /-- Scalar linear mask `bg` matches `bg.val`. -/
  hbg : env.masks.bg = bg.val
  /-- Scalar constant mask `gg` matches `gg.val`. -/
  hgg : env.masks.gg = gg.val
  /-- Scalar linear mask `b₀` matches `b₀.val`. -/
  hb₀ : env.masks.b₀ = b₀.val
  /-- Scalar constant mask `g₀Exp` matches `g₀Exp.val`. -/
  hg₀ : env.masks.g₀Exp = g₀Exp.val
  /-- Vector linear masks `bs` match `List.ofFn fun i => (bs i).val`. -/
  hbs : env.vecs.bs = List.ofFn fun i => (bs i).val
  /-- Vector constant masks `gs` match `List.ofFn fun i => (gs i).val`. -/
  hgs : env.vecs.gs = List.ofFn fun i => (gs i).val

/-- Group-level characterization of the non-special branch of `bbsRedHandlerPost`. -/
theorem bbsRedHandlerPost_nonSpecial_encode (P : BiDecodablePairingGroupFamily) {n : ℕ}
    (d : P.G₀.Desc) {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (env : BBSRedEnv P.toPairingGroupFamily)
    (fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d))
    (hfld : BBSRedEnvFields P.toPairingGroupFamily n d (qMax := qMax) x env bg gg b₀ g₀Exp bs gs)
    (j : ℕ) (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (st : List (ℕ × List ℕ))
    (e : ZMod (P.G₀.order d)) (he : env.vecs.es.getD j 0 = e.val)
    (hcond : (env.pre.b && (j == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = false)
    (hroots :
      let rootsJ := if env.pre.b && (env.vecs.jStar < env.vecs.es.length) then
        omitTwoIdx env.vecs.jStar j env.vecs.es else env.vecs.es.eraseIdx j
      rootsJ.length ≤ qMax ∧ rootsProd x rootsJ = (x + e)⁻¹ * fVal) :
    let q := P.G₀.order d
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg gg b₀ g₀Exp bs gs
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let s : ZMod q := (sRaw : ZMod q)
    bbsRedHandlerPost P r env j mNats sRaw st =
      (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩,
        (e.val, mNats) :: st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q params mNats s
  let rootsJ := if env.pre.b && (env.vecs.jStar < env.vecs.es.length) then
    omitTwoIdx env.vecs.jStar j env.vecs.es else env.vecs.es.eraseIdx j
  have ha : P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (PrimeOrderGroupFamily.polyMulLinearMod q
        ((env.masks.bg + s.val * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q)
        ((env.masks.gg + s.val * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q)
        (BonehBoyenSig.polyProd q 1 rootsJ)) env.base.powerWords =
      P.G₀.encode d (signVal params x m e s).A := by
    rw [hfld.hpw, evalPowers_polyMulLinearMod P d x _ _ rootsJ hroots.1,
      hroots.2, hfld.hbg, hfld.hb₀, hfld.hbs, hfld.hgg, hfld.hg₀, hfld.hgs,
      mod_addScaledNat_ofFn bg b₀ s m bs, mod_addScaledNat_ofFn gg g₀Exp s m gs,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc, ← smul_smul,
      ← msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg gg b₀ g₀Exp bs gs s m]
    rfl
  have hsNat : sRaw % q = s.val := by rw [ZMod.val_natCast]
  dsimp only [bbsRedHandlerPost]
  rw [hfld.hd, hcond, he, hsNat]
  simp only [Nat.mod_eq_of_lt (ZMod.val_lt _), Bool.false_eq_true, ↓reduceIte]
  exact Prod.ext (congrArg (fun aw => encSigPayloadWord ⟨aw, e.val, s.val⟩) ha) rfl

/-- Group-level characterization of the special Type-2 branch of `bbsRedHandlerPost`. -/
theorem bbsRedHandlerPost_special_encode (P : BiDecodablePairingGroupFamily) {n : ℕ} (d : P.G₀.Desc)
    {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (env : BBSRedEnv P.toPairingGroupFamily)
    (fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d))
    (hfld : BBSRedEnvFields P.toPairingGroupFamily n d (qMax := qMax) x env bg gg b₀ g₀Exp bs gs)
    (hfCoeffs : env.pre.fCoeffs = BonehBoyenSig.polyProd (P.G₀.order d) 1 env.pre.fRoots)
    (hlenF : env.pre.fRoots.length ≤ qMax)
    (hfRoots : rootsProd x env.pre.fRoots = fVal)
    (hf : fVal ≠ 0)
    (j : ℕ) (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (st : List (ℕ × List ℕ))
    (e₀ W : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0) (hW : W ≠ 0)
    (hcond : (env.pre.b && (j == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = true)
    (hB : bbsLinComb bg b₀ bs (sRaw : ZMod (P.G₀.order d)) m = fVal⁻¹ * W * (x + e₀)⁻¹)
    (hC : bbsLinComb gg g₀Exp gs (sRaw : ZMod (P.G₀.order d)) m =
      fVal⁻¹ * W - (fVal⁻¹ * W * (x + e₀)⁻¹) * x)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (hmsg : msgCommit params (sRaw : ZMod (P.G₀.order d)) m = W • P.G₀.generator d) :
    let q := P.G₀.order d
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let s : ZMod q := (sRaw : ZMod q)
    bbsRedHandlerPost P r env j mNats sRaw st =
      (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ s).A, e₀.val, s.val⟩,
        (e₀.val, mNats) :: st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro q mNats s
  let B₀ : ZMod q := fVal⁻¹ * W * (x + e₀)⁻¹
  have hB₀_ne : B₀ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hf) hW) (inv_ne_zero hxe₀)
  have hBnat : (env.masks.bg + s.val * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q =
      B₀.val := by rw [hfld.hbg, hfld.hb₀, hfld.hbs, mod_addScaledNat_ofFn bg b₀ s m bs, hB]
  have hBnat_ne : B₀.val ≠ 0 := fun h => hB₀_ne ((ZMod.val_eq_zero B₀).mp h)
  let Cnat := (env.masks.gg + s.val * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q
  have heNat : (Cnat * BinaryGcd.modInv B₀.val q) % q = e₀.val := by
    rw [← Nat.mod_eq_of_lt (Nat.mod_lt _ hq), ← ZMod.val_natCast,
      show (((Cnat * BinaryGcd.modInv B₀.val q) % q : ℕ) : ZMod q) = e₀ by
        dsimp only [Cnat]
        rw [ZMod.natCast_mod, Nat.cast_mul, hfld.hgg, hfld.hg₀, hfld.hgs,
          mod_addScaledNat_ofFn gg g₀Exp s m gs, ZMod.natCast_zmod_val, hC,
          BinaryGcd.natCast_modInv_eq_inv_of_prime hprime.out (Nat.pos_of_ne_zero hBnat_ne)
            (ZMod.val_lt B₀),
          ZMod.natCast_zmod_val]
        dsimp only [B₀]
        field_simp
        ring]
  have haEq : P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (PrimeOrderGroupFamily.polyMulLinearMod q 0 B₀.val env.pre.fCoeffs) env.base.powerWords =
      P.G₀.encode d (signVal params x m e₀ s).A := by
    rw [hfCoeffs, hfld.hpw, evalPowers_polyMulLinearMod P d x 0 B₀.val env.pre.fRoots hlenF,
      hfRoots]
    dsimp only [signVal, B₀]
    rw [hmsg, smul_smul]
    congr 2
    simp only [Nat.cast_zero, zero_mul, zero_add, ZMod.natCast_zmod_val]
    field_simp
  dsimp only [bbsRedHandlerPost]
  rw [hfld.hd, hcond, show sRaw % q = s.val from by rw [ZMod.val_natCast],
    hBnat, beq_false_of_ne hBnat_ne, heNat]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact Prod.ext (congrArg (fun aw => encSigPayloadWord ⟨aw, e₀.val, s.val⟩) haEq) rfl

/-- Unfolding equation for `ProbComp.eval (bbsToQSDHAdversaryImpl P r adversary n inp)` in terms of
`ProbOracleComp.runWith` and `bbsRedPrepareEnv`. -/
theorem eval_bbsToQSDHAdversaryImpl (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (adversary : Forger) (inp : BonehBoyenSig.QSDHInput P.toPairingGroupFamily)
    {qMax : ℕ} (hqMax : inp.powers.length - 2 = qMax) :
    let d := inp.desc
    ProbComp.eval (bbsToQSDHAdversaryImpl P r adversary n inp) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
          (ProbComp.eval (OracleComp.replicate (qMax + 2 * r + 4) (P.G₀.sampleExp n d))).bind
            fun exps =>
              let env := bbsRedPrepareEnv P r ⟨n, d, inp.uWord, inp.powers⟩ b jStar.val exps
              ((ProbOracleComp.runWith
                  (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                  (adversary n (encProd P.G₀.encDesc encBits (d, env.pre.pkWord))) []).map
                Prod.fst).map (bbsRedPost P r env) := by
  subst hqMax
  dsimp only [bbsToQSDHAdversaryImpl, bbsRedRunAndPost]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex,
    ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun jStar =>
    congrArg (PMF.bind _) (funext fun exps => ?_)))
  have hbase :=
    (bbsRedPrepareEnv_fields P r ⟨n, inp.desc, inp.uWord, inp.powers⟩ b jStar.val exps).1
  rw [congrArg BBSRedBase.n hbase, congrArg BBSRedBase.d hbase]
  simp [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

end Cslib.Crypto.BBSPlusSig.Internal
