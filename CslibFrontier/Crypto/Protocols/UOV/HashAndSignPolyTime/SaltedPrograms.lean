/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Uses private `Basic.lean` adapter (`toBoundedTyped`), list-lookup helper, and `PS` replay
-- encoding helpers.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Salted ROM hash-and-sign word reductions and uniform PPT certificates

Defines `saltedPSDistinguisherWord` and `saltedInverterWord` together with their
uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates and typed adapter.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### Section 2A: Salted ROM EUF-CMA word reductions and certificates -/

/-- Stateful bad-query simulator translating word-level salted `ForgerSpec` queries to typed
salted `ForgerSpec` queries while locally sampling malformed random-oracle queries. -/
private noncomputable def saltedBadHandler (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString (sys.targetLen n)))
        (ProbOracleComp
          (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n))))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
  fun q badCache =>
    match q with
    | Sum.inl m => do
      let rx ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inl m)
      pure (encPair encBits (encOption encBits)
        (encBitString (saltLen n) rx.1, rx.2.map Subtype.val), badCache)
    | Sum.inr w =>
      match parseSaltedQuery? (saltLen n) w with
      | some mr => do
        let y ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (BoundedWord bound))
            (BitString (sys.targetLen n))) (Sum.inr mr)
        pure (y, badCache)
      | none =>
        match badCache.lookup w with
        | some y => pure (y, badCache)
        | none => do
          let y ← ProbOracleComp.sample
            (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
              (BitString (saltLen n) × Option (BoundedWord bound))
              (BitString (sys.targetLen n)))
            (ProbComp.uniform (BitString (sys.targetLen n)))
          pure (y, (w, y) :: badCache)

/-- Typed salted output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, rStar, xOpt)`. -/
private noncomputable def wordSaltedDecodeSig (sLen bound : ℕ)
    (msig : List Bool × List Bool) :
    List Bool × (BitString sLen × Option (BoundedWord bound)) :=
  let d := decodeSaltedSig sLen msig.2
  (msig.1, d.1, clipPreimageWord bound d.2)

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordSaltedScheme` to a
probabilistic `ForgerSpec` adversary against `saltedScheme (toBoundedTyped sys n bound)
(BitString (saltLen n))`, routing well-formed hash queries to the external RO and simulating
malformed hash queries locally via lazy sampling. -/
private noncomputable def wordSaltedProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)))
      (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← StateT.run (OracleComp.interpret (saltedBadHandler sys saltLen n bound)
      (A.forge pk coins)) []
    pure (wordSaltedDecodeSig (saltLen n) bound res.1)


private theorem wordSaltedProbForgerToTyped_callBounded (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := by
    have := lt_dyadicSize q_H
    omega
  intro pk
  let specT := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
    (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n))
  have hrun (b : ℕ)
      (costW : ∀ q : List Bool ⊕ List Bool, ℕ)
      (costS : ∀ q : List Bool ⊕ (List Bool × BitString (saltLen n)), ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded (fun q => costW q) (A.forge pk coins) b)
      (hinl : ∀ m, costS (Sum.inl m) ≤ costW (Sum.inl m))
      (hinr : ∀ w mr, parseSaltedQuery? (saltLen n) w = some mr →
        costS (Sum.inr mr) ≤ costW (Sum.inr w)) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => costS q))
        (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler pk) b := by
    dsimp only [wordSaltedProbForgerToTyped, saltedBadHandler]
    simpa only [Nat.zero_add] using OracleComp.IsCostBounded.bind
      (isCostBounded_sample_zero coinSampler) fun coins =>
        (by
          simpa only [Nat.add_zero] using OracleComp.IsCostBounded.bind
            (OracleComp.IsCostBounded.run_interpret
              (cost := fun q => costW q)
              (cost' := Sum.elim (fun _ => 0) (fun q => costS q))
              (fun q st => by
                cases q with
                | inl m =>
                  exact (OracleComp.IsCostBounded.bind
                    (OracleComp.IsCostBounded.query
                      (cost := Sum.elim (fun _ => 0) (fun q => costS q))
                      (Sum.inr (Sum.inl m)))
                    fun rx => OracleComp.IsCostBounded.pure _ 0).mono
                    (by simpa using hinl m)
                | inr w =>
                  dsimp only [saltedBadHandler, StateT.run]
                  cases hq : parseSaltedQuery? (saltLen n) w with
                  | some mr =>
                    exact (OracleComp.IsCostBounded.bind
                      (OracleComp.IsCostBounded.query
                        (cost := Sum.elim (fun _ => 0) (fun q => costS q))
                        (Sum.inr (Sum.inr mr)))
                      fun y => OracleComp.IsCostBounded.pure _ 0).mono
                      (by simpa using hinr w mr hq)
                  | none =>
                    cases hlu : st.lookup w with
                    | some y =>
                      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
                    | none =>
                      exact (OracleComp.IsCostBounded.bind
                        (isCostBounded_sample_zero _)
                        fun y => OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _))
              (hcb coins) [])
            fun _ => OracleComp.IsCostBounded.pure _ 0)
  refine ⟨?_, ?_⟩
  · exact hrun q_S (fun q => ROMSignature.signingCost q) (fun q => ROMSignature.signingCost q)
      (fun coins => (hA pk coins).1) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
  · refine (hrun q_H (fun q => ROMSignature.hashCost q) (fun q => ROMSignature.hashCost q)
      (fun coins => (hA pk coins).2) (fun _ => le_rfl) (fun _ _ _ => le_rfl)).mono hle

/-- Replay output plus `(cache, signed)` state returned by `saltedPSDistinguisherWord`. -/
abbrev SaltedPSReplayOut :=
  (List Bool × List Bool) × (List (List Bool × List Bool) × List (List Bool))

/-- Forged message word from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.msg (r : SaltedPSReplayOut) : List Bool := r.1.1

/-- Forged signature word from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.sig (r : SaltedPSReplayOut) : List Bool := r.1.2

/-- Memoized salted random-oracle table from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.cache (r : SaltedPSReplayOut) :
    List (List Bool × List Bool) := r.2.1

/-- Signed message list recorded by `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.signed (r : SaltedPSReplayOut) : List (List Bool) := r.2.2

/-- State handler for the word-level salted `PS` distinguisher `saltedPSDistinguisherWord`. -/
@[expose] noncomputable def wordSaltedPSHandler (targetLen saltLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool)) :
    WordOracleComp Unit (List Bool × (List (List Bool × List Bool) × List (List Bool))) :=
  if req.1 then
    let yOpt := st.1.lookup req.2
    if yOpt.isSome then return (yOpt.getD [], st)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (targetLen caller.1))
      return (yBits, ((req.2, yBits) :: st.1, st.2))
  else do
    let rBits ← ProbOracleComp.sample (BitString.sampleList (saltLen caller.1))
    let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
    let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
    return (encPair encBits (encOption encBits) (rBits, yx.2),
      ((encPair encBits encBits (req.2, rBits), yx.1) :: st.1, req.2 :: st.2))

/-- Word-level salted `PS` distinguisher corresponding to `UOV.HashAndSign.saltedPSDistinguisher`
for a saved-coin word forger `machine`. -/
@[expose] noncomputable def saltedPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (saltLen psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : SaltedPSReplayOut ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])
    let parsed := parseSaltedSigWord (saltLen n) (SaltedPSReplayOut.sig res)
    let yOpt :=
      (SaltedPSReplayOut.cache res).lookup
        (encPair encBits encBits (SaltedPSReplayOut.msg res, parsed.1))
    let yStarBits ←
      if yOpt.isSome then pure (yOpt.getD [])
      else ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
    return (sys.wordCheck n pk yStarBits parsed.2 &&
      !(SaltedPSReplayOut.signed res).contains (SaltedPSReplayOut.msg res))

/-- State handler for the word-level salted `INV` inverter `saltedInverterWord`. -/
@[expose] noncomputable def wordSaltedInvHandler (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (caller : (ℕ × List Bool) × List Bool × ℕ) (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × ℕ) :
    ProbComp (List Bool × (List (List Bool × List Bool) × ℕ)) :=
  match caller with
  | ((n, pk), yStarWord, jVal) =>
    if req.1 then
      let yOpt := st.1.lookup req.2
      if yOpt.isSome then return (yOpt.getD [], st)
      else
        if isValidSaltedQuery (saltLen n) req.2 then
          if st.2 = jVal then
            return (yStarWord, ((req.2, yStarWord) :: st.1, st.2 + 1))
          else do
            let yBits ← BitString.sampleList (sys.targetLen n)
            return (yBits, ((req.2, yBits) :: st.1, st.2 + 1))
        else do
          let yBits ← BitString.sampleList (sys.targetLen n)
          return (yBits, ((req.2, yBits) :: st.1, st.2))
    else do
      let rBits ← BitString.sampleList (saltLen n)
      let yx ← sys.wordSampleSimPair n pk
      return (encPair encBits (encOption encBits) (rBits, yx.2),
        ((encPair encBits encBits (req.2, rBits), yx.1) :: st.1, st.2))

/-- Word-level salted `INV` reduction corresponding to `UOV.HashAndSign.saltedInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`). -/
@[expose] noncomputable def saltedInverterWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) => do
    let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n)
    let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD n)
    let ((_, sigStarWord), _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordSaltedInvHandler sys saltLen ((n, pk), yStarWord, jVal) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)
    return (parseSaltedSigWord (saltLen n) sigStarWord).2


private abbrev saltedPSStateEnc : List (List Bool × List Bool) × List (List Bool) ↪ List Bool :=
  encPair (encList (encPair encBits encBits)) (encList encBits)

private abbrev saltedPSCallerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
  encPair (encPair encUnary encBits) encBits

private theorem isOraclePPTOn_wordSaltedPSHandler (targetLen saltLen psBound : ℕ → ℕ)
    (htLen : ComputableInPolyTime targetLen encUnary encUnary)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall saltedPSCallerEnc encBool saltedPSStateEnc)
      (encPair encBits saltedPSStateEnc)
      (fun x => wordSaltedPSHandler targetLen saltLen psBound x.1.1 x.2.1 x.2.2) := by
  let stateEnc := saltedPSStateEnc
  let callerEnc := saltedPSCallerEnc
  let handlerEnc := encHandlerCall callerEnc encBool stateEnc
  have hn : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
          (List (List Bool × List Bool) × List (List Bool)) => x.1.1.1)
      handlerEnc encUnary := by
    fun_prop
  have hstLookup : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
          (List (List Bool × List Bool) × List (List Bool)) => x.2.2.1.lookup x.2.1.2)
      handlerEnc (encOption encBits) :=
    computableInPolyTime_listLookup_with encBits encBits (by fun_prop) (by fun_prop)
  have htrueYes : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x => pure ((x.2.2.1.lookup x.2.1.2).getD [], x.2.2)) :=
    ComputableInPolyTime.isOraclePPTOn
      (((ComputableInPolyTime.optionGetD encBits).comp
        (hstLookup.prod (ComputableInPolyTime.const []))).prod (by fun_prop))
  have htrueNo : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x => do
        let yBits ← ProbOracleComp.sample (BitString.sampleList (targetLen x.1.1.1))
        return (yBits, ((x.2.1.2, yBits) :: x.2.2.1, x.2.2.2))) :=
    IsOraclePPTOn.bind_with
      (IsPPTOn.isOraclePPTOn (isPPTOn_sampleList.preprocess (htLen.comp hn)))
      (ComputableInPolyTime.isOraclePPTOn (by fun_prop))
  have htrue : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x =>
        let yOpt := x.2.2.1.lookup x.2.1.2
        if yOpt.isSome then return (yOpt.getD [], x.2.2)
        else do
          let yBits ← ProbOracleComp.sample (BitString.sampleList (targetLen x.1.1.1))
          return (yBits, ((x.2.1.2, yBits) :: x.2.2.1, x.2.2.2))) :=
    IsOraclePPTOn.ite (condition := fun x => (x.2.2.1.lookup x.2.1.2).isSome = true)
      (by
        have hEq : (fun a : ((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
              (List (List Bool × List Bool) × List (List Bool)) =>
            decide ((a.2.2.1.lookup a.2.1.2).isSome = true)) =
            (fun o : Option (List Bool) => o.isSome) ∘ (fun x => x.2.2.1.lookup x.2.1.2) := by
          funext a
          cases h : a.2.2.1.lookup a.2.1.2 <;> simp [h]
        rw [hEq]
        exact (ComputableInDegree.isSome encBits).computableInPolyTime.comp hstLookup)
      htrueYes htrueNo
  have hq : IsOraclePPTOn (Operation := Unit) (encPair handlerEnc encBits) encBits
      (fun p => List.take (psBound p.1.1.1.1) <$>
        ProbOracleComp.query (Query := Unit × List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
      (hpsBound.comp (hn.comp (ComputableInPolyTime.fst handlerEnc encBits)))
  have hfalseRet : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
          (List (List Bool × List Bool) × List (List Bool))) × List Bool) × List Bool =>
        let x := p.1.1
        let rBits := p.1.2
        let yx := decodeWordPSReplyList (targetLen x.1.1.1) p.2
        (encPair encBits (encOption encBits) (rBits, yx.2),
          ((encPair encBits encBits (x.2.1.2, rBits), yx.1) :: x.2.2.1, x.2.1.2 :: x.2.2.2)))
      (encPair (encPair handlerEnc encBits) encBits) (encPair encBits stateEnc) := by
    have hyx : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
            (List (List Bool × List Bool) × List (List Bool))) × List Bool) × List Bool =>
          decodeWordPSReplyList (targetLen p.1.1.1.1.1) p.2)
        (encPair (encPair handlerEnc encBits) encBits) (encPair encBits (encOption encBits)) := by
      fun_prop
    have hencOut : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
            (List (List Bool × List Bool) × List (List Bool))) × List Bool) × List Bool =>
          encPair encBits (encOption encBits)
            (p.1.2, (decodeWordPSReplyList (targetLen p.1.1.1.1.1) p.2).2))
        (encPair (encPair handlerEnc encBits) encBits) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    have hencKey : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
            (List (List Bool × List Bool) × List (List Bool))) × List Bool) × List Bool =>
          encPair encBits encBits (p.1.1.2.1.2, p.1.2))
        (encPair (encPair handlerEnc encBits) encBits) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    fun_prop
  have hfalse : IsOraclePPTOn handlerEnc (encPair encBits stateEnc)
      (fun x => do
        let rBits ← ProbOracleComp.sample (BitString.sampleList (saltLen x.1.1.1))
        let yxWord ← List.take (psBound x.1.1.1) <$> ProbOracleComp.query ((), [])
        let yx := decodeWordPSReplyList (targetLen x.1.1.1) yxWord
        return (encPair encBits (encOption encBits) (rBits, yx.2),
          ((encPair encBits encBits (x.2.1.2, rBits), yx.1) :: x.2.2.1, x.2.1.2 :: x.2.2.2))) :=
    IsOraclePPTOn.bind_with
      (IsPPTOn.isOraclePPTOn (isPPTOn_sampleList.preprocess (hsaltLen.comp hn)))
      (IsOraclePPTOn.bind_with hq (ComputableInPolyTime.isOraclePPTOn hfalseRet))
  unfold wordSaltedPSHandler
  exact IsOraclePPTOn.ite (condition := fun x => x.2.1.1 = true)
    (by simpa [decide_eq_true_iff] using
      (by fun_prop : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Bool × List Bool) ×
            (List (List Bool × List Bool) × List (List Bool)) => x.2.1.1)
        handlerEnc encBool))
    htrue hfalse

theorem isOraclePPT_saltedPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (saltLen psBound : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  let stateEnc := saltedPSStateEnc
  let callerEnc := saltedPSCallerEnc
  have hHandler : IsOraclePPTOn (encHandlerCall callerEnc encBool stateEnc)
      (encPair encBits stateEnc) fun x =>
      match x with
      | (((n, pk), _), req, st) =>
        wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) req st :=
    isOraclePPTOn_wordSaltedPSHandler sys.targetLen saltLen psBound
      sys.targetLen_poly hsaltLen hpsBound
  have hgrowth :
      PolyBounded (fun pair : ((ℕ × List Bool) × List Bool) × List Bool =>
        (encPair callerEnc encBits pair).length)
        fun x => match x with
          | (((n, _), _), w) => 20 * w.length + 12 * sys.targetLen n + 8 * saltLen n + 32 := by
    simpa only using polyBounded_two_unary_bits
      (input := callerEnc) (param := fun a => a.1.1) (f₁ := sys.targetLen) (f₂ := saltLen)
      (kConst := 20) (k₁ := 12) (k₂ := 8) (kBase := 32)
      (fun ⟨⟨n, _⟩, _⟩ => by simp [callerEnc, saltedPSCallerEnc, encUnary_apply]; omega)
      sys.targetLen_poly.polynomiallyBounded hsaltLen.polynomiallyBounded
  have hRun := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (source := ROMSignature.encReplayInput) (input := callerEnc)
    (output := encPair encBits encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc)
    (program := ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
      c d keyC keyD)
    (handler := fun caller req st =>
      wordSaltedPSHandler sys.targetLen saltLen psBound caller.1 req st)
    (prepare := fun x => (x.1.1, x.1.2, x.2))
    (initial := fun _ => ([], []))
    (growth := fun x w =>
      match x with
      | ((n, _), _) => 20 * w.length + 12 * sys.targetLen n + 8 * saltLen n + 32)
    hreplay (by fun_prop) hHandler (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) hgrowth
    (fun ⟨⟨n, pk⟩, coins⟩ req st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases st with ⟨cache, signed⟩
      cases hop : req.1 with
      | false =>
        simp only [wordSaltedPSHandler, hop, Bool.false_eq_true, ↓reduceIte,
          OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
          ProbOracleComp.support_sample, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hres
        obtain ⟨rBits, hr, _, ⟨yxWord, _, rfl⟩, rfl⟩ := hres
        have hrlen : rBits.length = saltLen n := support_sampleList_length hr
        have hylen :
            ((decodeWordPSReplyList (sys.targetLen n) (List.take (psBound n) yxWord)).1).length ≤
              sys.targetLen n := by
          simp [decodeWordPSReplyList, List.length_take]
        simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
          encBits_apply]
        omega
      | true =>
        simp only [wordSaltedPSHandler, hop, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some yBits =>
          simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
            OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          subst hres
          dsimp only
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            OracleComp.support, OracleComp.mem_supportWith_bind_iff,
            ProbOracleComp.support_sample, OracleComp.supportWith_pure,
            Set.mem_singleton_iff] at hres
          obtain ⟨yBits, hy, rfl⟩ := hres
          have hylen : yBits.length = sys.targetLen n := support_sampleList_length hy
          simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
            encBits_apply]
          omega)
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  have hCoins : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p => ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD p.1))) :=
    IsPPTOn.isOraclePPTOn
      (isPPTOn_sampleList.preprocess (hbudget.comp (ComputableInPolyTime.fst encUnary encBits)))
  let outEnc : SaltedPSReplayOut ↪ List Bool :=
    encPair (encPair encBits encBits) stateEnc
  let resEnc : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut ↪ List Bool :=
    encPair callerEnc outEnc
  obtain ⟨hN, hPK0, hMsg, hSig, hCache, hSigned⟩ :=
    computableInPolyTime_wordPSReplayProjs encBits
  have hParsed : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
        parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2))
      resEnc (encPair encBits (encOption encBits)) :=
    computableInPolyTime_parseSaltedSigWord.comp ((hsaltLen.comp hN).prod hSig)
  have hKey : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
        encPair encBits encBits
          (SaltedPSReplayOut.msg q.2,
            (parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2)).1))
      resEnc encBits :=
    ComputableInPolyTime.encoding_comp
      (hMsg.prod ((ComputableInPolyTime.fst encBits (encOption encBits)).comp hParsed))
  have hYOpt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
        (SaltedPSReplayOut.cache q.2).lookup
          (encPair encBits encBits
            (SaltedPSReplayOut.msg q.2,
              (parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2)).1)))
      resEnc (encOption encBits) :=
    computableInPolyTime_listLookup_with encBits encBits hKey hCache
  have hYStarCond : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
        decide (((SaltedPSReplayOut.cache q.2).lookup
          (encPair encBits encBits
            (SaltedPSReplayOut.msg q.2,
              (parseSaltedSigWord (saltLen q.1.1.1)
                (SaltedPSReplayOut.sig q.2)).1))).isSome = true))
      resEnc encBool := by
    have hEq : (fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
        decide (((SaltedPSReplayOut.cache q.2).lookup
          (encPair encBits encBits
            (SaltedPSReplayOut.msg q.2,
              (parseSaltedSigWord (saltLen q.1.1.1)
                (SaltedPSReplayOut.sig q.2)).1))).isSome = true)) =
        (fun o : Option (List Bool) => o.isSome) ∘ (fun q =>
          (SaltedPSReplayOut.cache q.2).lookup
            (encPair encBits encBits
              (SaltedPSReplayOut.msg q.2,
                (parseSaltedSigWord (saltLen q.1.1.1)
                  (SaltedPSReplayOut.sig q.2)).1))) := by
      funext q
      cases h : (SaltedPSReplayOut.cache q.2).lookup
        (encPair encBits encBits
          (SaltedPSReplayOut.msg q.2,
            (parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2)).1)) <;>
        simp only [h, Option.isSome_none, Option.isSome_some, Function.comp_def] <;> decide
    rw [hEq]
    exact (ComputableInDegree.isSome encBits).computableInPolyTime.comp hYOpt
  have hYStarYes : IsOraclePPTOn (Operation := Unit) resEnc encBits
      (fun q => pure (((SaltedPSReplayOut.cache q.2).lookup
        (encPair encBits encBits
          (SaltedPSReplayOut.msg q.2,
            (parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2)).1))).getD [])) :=
    ComputableInPolyTime.isOraclePPTOn
      ((ComputableInPolyTime.optionGetD encBits).comp (hYOpt.prod (ComputableInPolyTime.const [])))
  have hYStarNo : IsOraclePPTOn (Operation := Unit) resEnc encBits
      (fun q => ProbOracleComp.sample (BitString.sampleList (sys.targetLen q.1.1.1))) :=
    IsPPTOn.isOraclePPTOn (isPPTOn_sampleList.preprocess (sys.targetLen_poly.comp hN))
  have hYStar := IsOraclePPTOn.ite
    (condition := fun q : ((ℕ × List Bool) × List Bool) × SaltedPSReplayOut =>
      ((SaltedPSReplayOut.cache q.2).lookup
        (encPair encBits encBits
          (SaltedPSReplayOut.msg q.2,
            (parseSaltedSigWord (saltLen q.1.1.1) (SaltedPSReplayOut.sig q.2)).1))).isSome =
        true)
    hYStarCond hYStarYes hYStarNo
  have hQ : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool => r.1)
      (encPair resEnc encBits) resEnc :=
    ComputableInPolyTime.fst resEnc encBits
  have hYStarBit : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool => r.2)
      (encPair resEnc encBits) encBits :=
    ComputableInPolyTime.snd resEnc encBits
  have hContains : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool =>
        (SaltedPSReplayOut.signed r.1.2).contains (SaltedPSReplayOut.msg r.1.2))
      (encPair resEnc encBits) encBool :=
    ComputableInPolyTime.contains (hSigned.comp hQ) (hMsg.comp hQ)
  have hSigOpt : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool =>
        (parseSaltedSigWord (saltLen r.1.1.1.1) (SaltedPSReplayOut.sig r.1.2)).2)
      (encPair resEnc encBits) (encOption encBits) :=
    (ComputableInPolyTime.snd encBits (encOption encBits)).comp (hParsed.comp hQ)
  have hCheck : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool =>
        sys.wordCheck r.1.1.1.1 r.1.1.1.2 r.2
          (parseSaltedSigWord (saltLen r.1.1.1.1) (SaltedPSReplayOut.sig r.1.2)).2)
      (encPair resEnc encBits) encBool :=
    sys.computableInPolyTime_wordCheck.comp
      (((hN.comp hQ).prod ((hPK0.comp hQ).prod hYStarBit)).prod hSigOpt)
  have hFinal : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × SaltedPSReplayOut) × List Bool =>
        sys.wordCheck r.1.1.1.1 r.1.1.1.2 r.2
          (parseSaltedSigWord (saltLen r.1.1.1.1) (SaltedPSReplayOut.sig r.1.2)).2 &&
          !(SaltedPSReplayOut.signed r.1.2).contains (SaltedPSReplayOut.msg r.1.2))
      (encPair resEnc encBits) encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool × Bool => b.1 && !b.2)).comp
      (hCheck.prod hContains)
  have hFinal' := ComputableInPolyTime.isOraclePPTOn (Operation := Unit) hFinal
  have hPost : IsOraclePPTOn (Operation := Unit) resEnc encBool
      (fun pair =>
        if ((SaltedPSReplayOut.cache pair.2).lookup
            (encPair encBits encBits
              (SaltedPSReplayOut.msg pair.2,
                (parseSaltedSigWord (saltLen pair.1.1.1)
                  (SaltedPSReplayOut.sig pair.2)).1))).isSome = true then do
          let yStarBits ←
            pure (((SaltedPSReplayOut.cache pair.2).lookup
              (encPair encBits encBits
                (SaltedPSReplayOut.msg pair.2,
                  (parseSaltedSigWord (saltLen pair.1.1.1)
                    (SaltedPSReplayOut.sig pair.2)).1))).getD [])
          return (sys.wordCheck pair.1.1.1 pair.1.1.2 yStarBits
            (parseSaltedSigWord (saltLen pair.1.1.1) (SaltedPSReplayOut.sig pair.2)).2 &&
            !(SaltedPSReplayOut.signed pair.2).contains (SaltedPSReplayOut.msg pair.2))
        else do
          let yStarBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen pair.1.1.1))
          return (sys.wordCheck pair.1.1.1 pair.1.1.2 yStarBits
            (parseSaltedSigWord (saltLen pair.1.1.1) (SaltedPSReplayOut.sig pair.2)).2 &&
            !(SaltedPSReplayOut.signed pair.2).contains (SaltedPSReplayOut.msg pair.2))) :=
    IsOraclePPTOn.ite hYStarCond
      (IsOraclePPTOn.bind_with hYStarYes hFinal')
      (IsOraclePPTOn.bind_with hYStarNo hFinal')
  unfold IsOraclePPT saltedPSDistinguisherWord
  dsimp only
  exact IsOraclePPTOn.bind_with hCoins (IsOraclePPTOn.bind_with hRun hPost)

@[program_certificate]
theorem isPPT_saltedInverterWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encOption encBits)
      (fun p => saltedInverterWord sys saltLen keyC keyD c d k Control machine p.1 p.2) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  let stateEnc : List (List Bool × List Bool) × ℕ ↪ List Bool :=
    encPair (encList (encPair encBits encBits)) encUnary
  let callerEnc : ((ℕ × List Bool) × List Bool × ℕ) × List Bool ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) (encPair encBits encUnary)) encBits
  have hHandler : IsPPTOn (encHandlerCall callerEnc encBool stateEnc)
      (encPair encBits stateEnc) fun x =>
      match x with
      | ((((n, pk), yStarWord, jVal), _), req, st) =>
        wordSaltedInvHandler sys saltLen ((n, pk), yStarWord, jVal) req st := by
    have hst : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool × ℕ) × List Bool) × (Bool × List Bool) ×
            (List (List Bool × List Bool) × ℕ) =>
          match x with
          | (_, req, st) => st.1.lookup req.2)
        (encHandlerCall callerEnc encBool stateEnc) (encOption encBits) :=
      computableInPolyTime_listLookup_with encBits encBits (by fun_prop) (by fun_prop)
    have hsmp := sys.isPPTOn_wordSampleSimPair
    have htLen := sys.targetLen_poly
    unfold wordSaltedInvHandler
    ppt
  have hgrowth :
      PolyBounded (fun pair : (((ℕ × List Bool) × List Bool × ℕ) × List Bool) × List Bool =>
        (encPair callerEnc encBits pair).length)
        fun x => match x with
          | ((((n, _), yStarWord, _), _), w) =>
            16 * w.length + 12 * sys.targetLen n + 8 * saltLen n +
              4 * yStarWord.length + 32 := by
    have ht := polyBounded_unary_and_bits
      (input := callerEnc) (param := fun a => a.1.1.1) (f := sys.targetLen)
      (g := fun a => 4 * a.1.2.1.length) (kConst := 16) (kParam := 12) (kBase := 32)
      (fun ⟨⟨⟨n, _⟩, _, _⟩, _⟩ => by simp [callerEnc, encUnary_apply]; omega)
      sys.targetLen_poly.polynomiallyBounded
      (fun ⟨⟨⟨_, _⟩, yStarWord, _⟩, _⟩ => by
        simp only [callerEnc, length_encPair, encBits_apply]
        omega)
    have hs := polyBounded_unary_and_bits
      (input := callerEnc) (param := fun a => a.1.1.1) (f := saltLen)
      (g := fun _ => 0) (kConst := 0) (kParam := 8) (kBase := 0)
      (fun ⟨⟨⟨n, _⟩, _, _⟩, _⟩ => by simp [callerEnc, encUnary_apply]; omega)
      hsaltLen.polynomiallyBounded (fun _ => by omega)
    obtain ⟨bt, hbtPoly, hbt⟩ := ht
    obtain ⟨bs, hbsPoly, hbs⟩ := hs
    refine ⟨fun m => bt m + bs m, hbtPoly.add hbsPoly,
      fun ⟨⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩, w⟩ => ?_⟩
    have h1 := hbt ((((n, pk), yStarWord, jVal), coins), w)
    have h2 := hbs ((((n, pk), yStarWord, jVal), coins), w)
    dsimp only at h1 h2 ⊢
    omega
  have hRun := IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth
    (source := ROMSignature.encReplayInput) (input := callerEnc)
    (output := encPair encBits encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc)
    (program := ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
      c d keyC keyD)
    (handler := fun caller req st =>
      match caller with
      | (((n, pk), yStarWord, jVal), _) =>
        wordSaltedInvHandler sys saltLen ((n, pk), yStarWord, jVal) req st)
    (prepare := fun x => match x with | (((n, pk), _), coins) => (n, pk, coins))
    (initial := fun _ => ([], 0))
    (growth := fun x w =>
      match x with
      | (((n, _), yStarWord, _), _) =>
        16 * w.length + 12 * sys.targetLen n + 8 * saltLen n + 4 * yStarWord.length + 32)
    hreplay (by fun_prop) hHandler (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) hgrowth
    (fun ⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩ req st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases st with ⟨cache, hCount⟩
      cases hop : req.1 with
      | false =>
        simp only [wordSaltedInvHandler, hop, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        obtain ⟨rBits, hr, yx, hyx, rfl⟩ := hres
        have hrlen : rBits.length = saltLen n := support_sampleList_length hr
        have hyx_len : yx.1.length = sys.targetLen n := by
          simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_bind,
            PMF.mem_support_bind_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hyx
          obtain ⟨s, _, heq⟩ := hyx
          rw [heq]
          exact sys.eval_length n pk s
        simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
          encBits_apply]
        omega
      | true =>
        simp only [wordSaltedInvHandler, hop, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some yBits =>
          simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres
          dsimp only
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hv : isValidSaltedQuery (saltLen n) req.2 = true
          · simp only [hv, ↓reduceIte] at hres
            by_cases hj : hCount = jVal
            · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres
              simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
                encBits_apply, encUnary_apply, List.length_replicate]
              omega
            · simp only [hj, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff,
                ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              obtain ⟨yBits, hy, rfl⟩ := hres
              have hylen : yBits.length = sys.targetLen n := support_sampleList_length hy
              simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
                encBits_apply, encUnary_apply, List.length_replicate]
              omega
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
              PMF.mem_support_bind_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            obtain ⟨yBits, hy, rfl⟩ := hres
            have hylen : yBits.length = sys.targetLen n := support_sampleList_length hy
            simp only [stateEnc, length_encPair, encList_cons, List.length_append, length_frame,
              encBits_apply]
            omega)
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  unfold saltedInverterWord
  ppt

end Cslib.Crypto.UOV.HashAndSign
