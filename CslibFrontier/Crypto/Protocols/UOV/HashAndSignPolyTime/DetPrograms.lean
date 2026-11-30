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
# Deterministic unsalted ROM hash-and-sign word reductions and certificates

Defines `detPSDistinguisherWord`, `detPSOneDistinguisherWord`, and `detInverterWord`
together with their uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates
and typed forger adapter.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-- Typed-domain query adapter mapping deterministic word `ForgerSpec` queries to typed
`ForgerSpec` queries. -/
private noncomputable def detAdaptHandler (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      ProbOracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
  fun q =>
    match q with
    | Sum.inl m => do
      let x ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inl m)
      pure (encOption encBits (x.map Subtype.val))
    | Sum.inr w =>
      ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inr w)

/-- Typed deterministic output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, xOpt)`. -/
private noncomputable def wordDetDecodeSig (bound : ℕ) (msig : List Bool × List Bool) :
    List Bool × Option (BoundedWord bound) :=
  (msig.1, clipPreimageWord bound (decodePreimageWord msig.2))

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordDetScheme` to a
probabilistic `ForgerSpec` adversary against `detScheme (toBoundedTyped sys n bound)`. -/
private noncomputable def wordDetProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
      (List Bool × Option (BoundedWord bound)) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← OracleComp.interpret (detAdaptHandler sys n bound) (A.forge pk coins)
    pure (wordDetDecodeSig bound res)

private theorem wordDetProbForgerToTyped_callBounded (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordDetProbForgerToTyped sys n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := by
    have := lt_dyadicSize q_H
    omega
  intro pk
  have hrun (b : ℕ)
      (costW : ∀ q : List Bool ⊕ List Bool, ℕ)
      (costS : ∀ q : List Bool ⊕ List Bool, ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded (fun q => costW q) (A.forge pk coins) b)
      (hinl : ∀ m, costS (Sum.inl m) ≤ costW (Sum.inl m))
      (hinr : ∀ w, costS (Sum.inr w) ≤ costW (Sum.inr w)) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => costS q))
        (wordDetProbForgerToTyped sys n bound A coinSampler pk) b := by
    dsimp only [wordDetProbForgerToTyped, detAdaptHandler]
    simpa only [Nat.zero_add] using OracleComp.IsCostBounded.bind
      (isCostBounded_sample_zero coinSampler) fun coins =>
        (by
          simpa only [Nat.add_zero] using OracleComp.IsCostBounded.bind
            (OracleComp.IsCostBounded.interpret
              (cost := fun q => costW q)
              (cost' := Sum.elim (fun _ => 0) (fun q => costS q))
              (fun q => by
                cases q with
                | inl m =>
                  exact (OracleComp.IsCostBounded.bind
                    (OracleComp.IsCostBounded.query
                      (cost := Sum.elim (fun _ => 0) (fun q => costS q))
                      (Sum.inr (Sum.inl m)))
                    fun _ => OracleComp.IsCostBounded.pure _ 0).mono
                    (by simpa using hinl m)
                | inr w =>
                  exact (OracleComp.IsCostBounded.query
                    (cost := Sum.elim (fun _ => 0) (fun q => costS q))
                    (Sum.inr (Sum.inr w))).mono
                    (by simpa using hinr w))
              (hcb coins))
            fun _ => OracleComp.IsCostBounded.pure _ 0)
  refine ⟨?_, ?_⟩
  · exact hrun q_S (fun q => ROMSignature.signingCost q) (fun q => ROMSignature.signingCost q)
      (fun coins => (hA pk coins).1) (fun _ => le_rfl) (fun _ => le_rfl)
  · refine (hrun q_H (fun q => ROMSignature.hashCost q) (fun q => ROMSignature.hashCost q)
      (fun coins => (hA pk coins).2) (fun _ => le_rfl) (fun _ => le_rfl)).mono hle

/-- Cache entry `(yBits, xOpt)` stored by `wordDetPSHandler`. -/
abbrev DetPSCacheEntry := List Bool × Option (List Bool)

/-- Replay output plus `(cache, signed)` state returned by `detPSDistinguisherWord`. -/
abbrev DetPSReplayOut :=
  (List Bool × List Bool) × (List (List Bool × DetPSCacheEntry) × List (List Bool))

/-- Forged message word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.msg (r : DetPSReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.sig (r : DetPSReplayOut) : List Bool := r.1.2

/-- Memoized deterministic random-oracle table from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.cache (r : DetPSReplayOut) :
    List (List Bool × DetPSCacheEntry) := r.2.1

/-- Signed message list recorded by `DetPSReplayOut`. -/
abbrev DetPSReplayOut.signed (r : DetPSReplayOut) : List (List Bool) := r.2.2

/-- State handler for the word-level deterministic `PS` distinguisher
`detPSDistinguisherWord`. -/
@[expose] noncomputable def wordDetPSHandler (targetLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × DetPSCacheEntry) × List (List Bool)) :
    WordOracleComp Unit (List Bool × (List (List Bool × DetPSCacheEntry) × List (List Bool))) :=
  let yOpt := st.1.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], none)).1, st)
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (yx.1, ((req.2, yx) :: st.1, st.2))
  else
    if yOpt.isSome then
      return (encOption encBits (yOpt.getD ([], none)).2, (st.1, req.2 :: st.2))
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (encOption encBits yx.2, ((req.2, yx) :: st.1, req.2 :: st.2))

/-- Word-level deterministic `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSReplayOut ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordDetPSHandler sys.targetLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])
    let yOpt := (DetPSReplayOut.cache res).lookup (DetPSReplayOut.msg res)
    let yStarBits ←
      if yOpt.isSome then pure (yOpt.getD ([], none)).1
      else ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
    return (sys.wordCheck n pk yStarBits (decodePreimageWord (DetPSReplayOut.sig res)) &&
      !(DetPSReplayOut.signed res).contains (DetPSReplayOut.msg res))

private theorem isOraclePPTOn_wordDetPSHandler (targetLen psBound : ℕ → ℕ)
    (htLen : ComputableInPolyTime targetLen encUnary encUnary)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    {Caller : Type} (callerEnc : Caller ↪ List Bool)
    (toParam : Caller → ℕ × List Bool)
    (hParam : ComputableInPolyTime toParam callerEnc (encPair encUnary encBits)) :
    IsOraclePPTOn
      (encHandlerCall callerEnc encBool
        (encPair (encList (encPair encBits (encPair encBits (encOption encBits))))
          (encList encBits)))
      (encPair encBits
        (encPair (encList (encPair encBits (encPair encBits (encOption encBits))))
          (encList encBits)))
      (fun x => wordDetPSHandler targetLen psBound (toParam x.1) x.2.1 x.2.2) := by
  let entryEnc : DetPSCacheEntry ↪ List Bool := encPair encBits (encOption encBits)
  let stateEnc : List (List Bool × DetPSCacheEntry) × List (List Bool) ↪ List Bool :=
    encPair (encList (encPair encBits entryEnc)) (encList encBits)
  let handlerEnc := encHandlerCall callerEnc encBool stateEnc
  have hn : ComputableInPolyTime
      (fun x : Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool)) => (toParam x.1).1)
      handlerEnc encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (hParam.comp (ComputableInPolyTime.fst callerEnc _))
  have hstLookup : ComputableInPolyTime
      (fun x : Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool)) => x.2.2.1.lookup x.2.1.2)
      handlerEnc (encOption entryEnc) :=
    computableInPolyTime_listLookup_with encBits entryEnc (by fun_prop) (by fun_prop)
  have hIsSome : ComputableInPolyTime
      (fun x : Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool)) =>
        decide ((x.2.2.1.lookup x.2.1.2).isSome = true))
      handlerEnc encBool := by
    have hEq :
        (fun a : Caller × (Bool × List Bool) ×
            (List (List Bool × DetPSCacheEntry) × List (List Bool)) =>
          decide ((a.2.2.1.lookup a.2.1.2).isSome = true)) =
          (fun o : Option DetPSCacheEntry => o.isSome) ∘ (fun x => x.2.2.1.lookup x.2.1.2) := by
      funext a
      cases h : a.2.2.1.lookup a.2.1.2 <;> simp [h]
    rw [hEq]
    exact (ComputableInDegree.isSome entryEnc).computableInPolyTime.comp hstLookup
  have hq : IsOraclePPTOn (Operation := Unit) handlerEnc encBits
      (fun x => List.take (psBound (toParam x.1).1) <$>
        ProbOracleComp.query (Query := Unit × List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const []) (hpsBound.comp hn)
  have hyxComp : ComputableInPolyTime
      (fun p : (Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
        decodeWordPSReplyList (targetLen (toParam p.1.1).1) p.2)
      (encPair handlerEnc encBits) entryEnc := by
    have hn' : ComputableInPolyTime
        (fun p : (Caller × (Bool × List Bool) ×
            (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
          (toParam p.1.1).1)
        (encPair handlerEnc encBits) encUnary :=
      hn.comp (ComputableInPolyTime.fst handlerEnc encBits)
    exact computableInPolyTime_decodeWordPSReplyList.comp
      ((htLen.comp hn').prod (ComputableInPolyTime.snd handlerEnc encBits))
  have htrueYes : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x => pure (((x.2.2.1.lookup x.2.1.2).getD ([], none)).1, x.2.2)) :=
    ComputableInPolyTime.isOraclePPTOn
      (((ComputableInPolyTime.fst encBits (encOption encBits)).comp
        ((ComputableInPolyTime.optionGetD entryEnc).comp
          (hstLookup.prod (ComputableInPolyTime.const ([], none))))).prod (by fun_prop))
  have htrueNoRet : ComputableInPolyTime
      (fun p : (Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
        let yx := decodeWordPSReplyList (targetLen (toParam p.1.1).1) p.2
        (yx.1, ((p.1.2.1.2, yx) :: p.1.2.2.1, p.1.2.2.2)))
      (encPair handlerEnc encBits) (encPair encBits stateEnc) := by
    have h1 : ComputableInPolyTime
        (fun p : (Caller × (Bool × List Bool) ×
            (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
          (decodeWordPSReplyList (targetLen (toParam p.1.1).1) p.2).1)
        (encPair handlerEnc encBits) encBits :=
      (ComputableInPolyTime.fst encBits (encOption encBits)).comp hyxComp
    fun_prop
  have htrueNo : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x => do
        let yxWord ← List.take (psBound (toParam x.1).1) <$> ProbOracleComp.query ((), [])
        let yx := decodeWordPSReplyList (targetLen (toParam x.1).1) yxWord
        return (yx.1, ((x.2.1.2, yx) :: x.2.2.1, x.2.2.2))) :=
    IsOraclePPTOn.bind_with hq (ComputableInPolyTime.isOraclePPTOn htrueNoRet)
  have hfalseYes : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x =>
        pure (encOption encBits ((x.2.2.1.lookup x.2.1.2).getD ([], none)).2,
          (x.2.2.1, x.2.1.2 :: x.2.2.2))) :=
    ComputableInPolyTime.isOraclePPTOn
      ((ComputableInPolyTime.encoding_comp
        ((ComputableInPolyTime.snd encBits (encOption encBits)).comp
          ((ComputableInPolyTime.optionGetD entryEnc).comp
            (hstLookup.prod (ComputableInPolyTime.const ([], none)))))).prod
        (by fun_prop))
  have hfalseNoRet : ComputableInPolyTime
      (fun p : (Caller × (Bool × List Bool) ×
          (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
        let yx := decodeWordPSReplyList (targetLen (toParam p.1.1).1) p.2
        (encOption encBits yx.2, ((p.1.2.1.2, yx) :: p.1.2.2.1, p.1.2.1.2 :: p.1.2.2.2)))
      (encPair handlerEnc encBits) (encPair encBits stateEnc) := by
    have hOut : ComputableInPolyTime
        (fun p : (Caller × (Bool × List Bool) ×
            (List (List Bool × DetPSCacheEntry) × List (List Bool))) × List Bool =>
          encOption encBits (decodeWordPSReplyList (targetLen (toParam p.1.1).1) p.2).2)
        (encPair handlerEnc encBits) encBits :=
      ComputableInPolyTime.encoding_comp
        ((ComputableInPolyTime.snd encBits (encOption encBits)).comp hyxComp)
    fun_prop
  have hfalseNo : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x => do
        let yxWord ← List.take (psBound (toParam x.1).1) <$> ProbOracleComp.query ((), [])
        let yx := decodeWordPSReplyList (targetLen (toParam x.1).1) yxWord
        return (encOption encBits yx.2, ((x.2.1.2, yx) :: x.2.2.1, x.2.1.2 :: x.2.2.2))) :=
    IsOraclePPTOn.bind_with hq (ComputableInPolyTime.isOraclePPTOn hfalseNoRet)
  have htrue : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x =>
        let yOpt := x.2.2.1.lookup x.2.1.2
        if yOpt.isSome then return ((yOpt.getD ([], none)).1, x.2.2)
        else do
          let yxWord ← List.take (psBound (toParam x.1).1) <$> ProbOracleComp.query ((), [])
          let yx := decodeWordPSReplyList (targetLen (toParam x.1).1) yxWord
          return (yx.1, ((x.2.1.2, yx) :: x.2.2.1, x.2.2.2))) :=
    IsOraclePPTOn.ite hIsSome htrueYes htrueNo
  have hfalse : IsOraclePPTOn (Operation := Unit) handlerEnc (encPair encBits stateEnc)
      (fun x =>
        let yOpt := x.2.2.1.lookup x.2.1.2
        if yOpt.isSome then
          return (encOption encBits (yOpt.getD ([], none)).2, (x.2.2.1, x.2.1.2 :: x.2.2.2))
        else do
          let yxWord ← List.take (psBound (toParam x.1).1) <$> ProbOracleComp.query ((), [])
          let yx := decodeWordPSReplyList (targetLen (toParam x.1).1) yxWord
          return (encOption encBits yx.2, ((x.2.1.2, yx) :: x.2.2.1, x.2.1.2 :: x.2.2.2))) :=
    IsOraclePPTOn.ite hIsSome hfalseYes hfalseNo
  unfold wordDetPSHandler
  exact IsOraclePPTOn.ite (condition := fun x => x.2.1.1 = true)
    (by
      have hcond :
          (fun x : Caller × (Bool × List Bool) ×
              (List (List Bool × DetPSCacheEntry) × List (List Bool)) =>
            decide (x.2.1.1 = true)) =
            fun x => x.2.1.1 := by
        funext x
        simp
      rw [hcond]
      fun_prop)
    htrue hfalse

theorem isOraclePPT_detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  let entryEnc : DetPSCacheEntry ↪ List Bool := encPair encBits (encOption encBits)
  let stateEnc : List (List Bool × DetPSCacheEntry) × List (List Bool) ↪ List Bool :=
    encPair (encList (encPair encBits entryEnc)) (encList encBits)
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encPair (encPair encUnary encBits) encBits
  have hHandler : IsOraclePPTOn (encHandlerCall callerEnc encBool stateEnc)
      (encPair encBits stateEnc) fun x =>
      wordDetPSHandler sys.targetLen psBound x.1.1 x.2.1 x.2.2 :=
    isOraclePPTOn_wordDetPSHandler sys.targetLen psBound sys.targetLen_poly hpsBound
      callerEnc Prod.fst (by fun_prop)
  have hgrowth :
      PolyBounded (fun pair : ((ℕ × List Bool) × List Bool) × List Bool =>
        (encPair callerEnc encBits pair).length)
        fun x => 16 * x.2.length + 12 * sys.targetLen x.1.1.1 + 8 * psBound x.1.1.1 + 64 :=
    polyBounded_two_unary_bits
      (input := callerEnc) (param := fun a => a.1.1) (f₁ := sys.targetLen) (f₂ := psBound)
      (kConst := 16) (k₁ := 12) (k₂ := 8) (kBase := 64)
      (fun ⟨⟨n, _⟩, _⟩ => by simp [callerEnc, encUnary_apply]; omega)
      sys.targetLen_poly.polynomiallyBounded hpsBound.polynomiallyBounded
  have hRun := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (source := ROMSignature.encReplayInput) (input := callerEnc)
    (output := encPair encBits encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc)
    (program := ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
      c d keyC keyD)
    (handler := fun caller req st =>
      wordDetPSHandler sys.targetLen psBound caller.1 req st)
    (prepare := fun x => (x.1.1, x.1.2, x.2))
    (initial := fun _ => ([], []))
    (growth := fun x w =>
      16 * w.length + 12 * sys.targetLen x.1.1 + 8 * psBound x.1.1 + 64)
    hreplay (by fun_prop) hHandler (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) hgrowth
    (fun ⟨⟨n, pk⟩, coins⟩ req st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases st with ⟨cache, signed⟩
      have hyxBound : ∀ yxWord : List Bool,
          let yx := decodeWordPSReplyList (sys.targetLen n) (List.take (psBound n) yxWord)
          (encBits yx.1).length ≤ sys.targetLen n ∧
            (encOption encBits yx.2).length ≤ psBound n + 1 := by
        intro yxWord
        dsimp only [decodeWordPSReplyList, encBits_apply]
        have h1 : ((undelimit (List.take (psBound n) yxWord)).take (sys.targetLen n)).length ≤
            sys.targetLen n := by
          simp [List.length_take]
        have h2 := length_encOption_decodePreimageWord_le (dropDelimited
          (List.take (psBound n) yxWord))
        have h3 := length_dropDelimited_le (List.take (psBound n) yxWord)
        have h4 : (List.take (psBound n) yxWord).length ≤ psBound n :=
          List.length_take_le (psBound n) yxWord
        omega
      cases hop : req.1 with
      | true =>
        simp only [wordDetPSHandler, hop, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some yx =>
          simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
            OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          subst hres
          dsimp only
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            OracleComp.support, OracleComp.mem_supportWith_bind_iff,
            OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
            OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          obtain ⟨yxWord, ⟨raw, _, rfl⟩, rfl⟩ := hres
          obtain ⟨h1, h2⟩ := hyxBound raw
          simp only [stateEnc, entryEnc, decodeWordPSReplyList, length_encPair, encList_cons,
            List.length_append, length_frame, encBits_apply] at h1 h2 ⊢
          omega
      | false =>
        simp only [wordDetPSHandler, hop, Bool.false_eq_true, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some yx =>
          simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
            OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          subst hres
          simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
            length_frame, encBits_apply]
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            OracleComp.support, OracleComp.mem_supportWith_bind_iff,
            OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
            OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          obtain ⟨yxWord, ⟨raw, _, rfl⟩, rfl⟩ := hres
          obtain ⟨h1, h2⟩ := hyxBound raw
          simp only [stateEnc, entryEnc, decodeWordPSReplyList, length_encPair, encList_cons,
            List.length_append, length_frame, encBits_apply] at h1 h2 ⊢
          omega)
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  have hCoins : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p => ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD p.1))) :=
    IsPPTOn.isOraclePPTOn
      (isPPTOn_sampleList.preprocess (hbudget.comp (ComputableInPolyTime.fst encUnary encBits)))
  let outEnc : DetPSReplayOut ↪ List Bool := encPair (encPair encBits encBits) stateEnc
  let resEnc : ((ℕ × List Bool) × List Bool) × DetPSReplayOut ↪ List Bool :=
    encPair callerEnc outEnc
  obtain ⟨hN, hPK0, hMsg, hSig, hCache, hSigned⟩ :=
    computableInPolyTime_wordPSReplayProjs entryEnc
  have hYOpt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × DetPSReplayOut =>
        (DetPSReplayOut.cache q.2).lookup (DetPSReplayOut.msg q.2))
      resEnc (encOption entryEnc) :=
    computableInPolyTime_listLookup_with encBits entryEnc hMsg hCache
  have hYStarCond : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × DetPSReplayOut =>
        decide (((DetPSReplayOut.cache q.2).lookup (DetPSReplayOut.msg q.2)).isSome = true))
      resEnc encBool := by
    have hEq :
        (fun q : ((ℕ × List Bool) × List Bool) × DetPSReplayOut =>
          decide (((DetPSReplayOut.cache q.2).lookup (DetPSReplayOut.msg q.2)).isSome = true)) =
          (fun o : Option DetPSCacheEntry => o.isSome) ∘
            (fun q => (DetPSReplayOut.cache q.2).lookup (DetPSReplayOut.msg q.2)) := by
      funext q
      cases h : (DetPSReplayOut.cache q.2).lookup (DetPSReplayOut.msg q.2) <;>
        simp only [h, Option.isSome_none, Option.isSome_some, Function.comp_def] <;> decide
    rw [hEq]
    exact (ComputableInDegree.isSome entryEnc).computableInPolyTime.comp hYOpt
  have hYStarYes : IsOraclePPTOn (Operation := Unit) resEnc encBits
      (fun q => pure (((DetPSReplayOut.cache q.2).lookup
        (DetPSReplayOut.msg q.2)).getD ([], none)).1) :=
    ComputableInPolyTime.isOraclePPTOn
      ((ComputableInPolyTime.fst encBits (encOption encBits)).comp
        ((ComputableInPolyTime.optionGetD entryEnc).comp
          (hYOpt.prod (ComputableInPolyTime.const ([], none)))))
  have hYStarNo : IsOraclePPTOn (Operation := Unit) resEnc encBits
      (fun q => ProbOracleComp.sample (BitString.sampleList (sys.targetLen q.1.1.1))) :=
    IsPPTOn.isOraclePPTOn (isPPTOn_sampleList.preprocess (sys.targetLen_poly.comp hN))
  have hQ : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × DetPSReplayOut) × List Bool => r.1)
      (encPair resEnc encBits) resEnc :=
    ComputableInPolyTime.fst resEnc encBits
  have hYStarBit : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × DetPSReplayOut) × List Bool => r.2)
      (encPair resEnc encBits) encBits :=
    ComputableInPolyTime.snd resEnc encBits
  have hContains : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × DetPSReplayOut) × List Bool =>
        (DetPSReplayOut.signed r.1.2).contains (DetPSReplayOut.msg r.1.2))
      (encPair resEnc encBits) encBool :=
    ComputableInPolyTime.contains (hSigned.comp hQ) (hMsg.comp hQ)
  have hCheck : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × DetPSReplayOut) × List Bool =>
        sys.wordCheck r.1.1.1.1 r.1.1.1.2 r.2 (decodePreimageWord (DetPSReplayOut.sig r.1.2)))
      (encPair resEnc encBits) encBool :=
    sys.computableInPolyTime_wordCheck.comp
      (((hN.comp hQ).prod ((hPK0.comp hQ).prod hYStarBit)).prod
        (computableInPolyTime_decodePreimageWord.comp (hSig.comp hQ)))
  have hFinal : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × DetPSReplayOut) × List Bool =>
        sys.wordCheck r.1.1.1.1 r.1.1.1.2 r.2 (decodePreimageWord (DetPSReplayOut.sig r.1.2)) &&
          !(DetPSReplayOut.signed r.1.2).contains (DetPSReplayOut.msg r.1.2))
      (encPair resEnc encBits) encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool × Bool => b.1 && !b.2)).comp
      (hCheck.prod hContains)
  have hFinal' := ComputableInPolyTime.isOraclePPTOn (Operation := Unit) hFinal
  have hPost : IsOraclePPTOn (Operation := Unit) resEnc encBool
      (fun pair =>
        if ((DetPSReplayOut.cache pair.2).lookup (DetPSReplayOut.msg pair.2)).isSome = true then do
          let yStarBits ←
            pure (((DetPSReplayOut.cache pair.2).lookup
              (DetPSReplayOut.msg pair.2)).getD ([], none)).1
          return (sys.wordCheck pair.1.1.1 pair.1.1.2 yStarBits
            (decodePreimageWord (DetPSReplayOut.sig pair.2)) &&
            !(DetPSReplayOut.signed pair.2).contains (DetPSReplayOut.msg pair.2))
        else do
          let yStarBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen pair.1.1.1))
          return (sys.wordCheck pair.1.1.1 pair.1.1.2 yStarBits
            (decodePreimageWord (DetPSReplayOut.sig pair.2)) &&
            !(DetPSReplayOut.signed pair.2).contains (DetPSReplayOut.msg pair.2))) :=
    IsOraclePPTOn.ite hYStarCond
      (IsOraclePPTOn.bind_with hYStarYes hFinal')
      (IsOraclePPTOn.bind_with hYStarNo hFinal')
  unfold IsOraclePPT detPSDistinguisherWord
  dsimp only
  exact IsOraclePPTOn.bind_with hCoins (IsOraclePPTOn.bind_with hRun hPost)

/-- Caller context `(n, pk, yStarWord, jVal)` for target-embedding deterministic handlers. -/
abbrev DetTargetCaller := (ℕ × List Bool) × (List Bool × ℕ)

/-- Security parameter from `DetTargetCaller`. -/
abbrev DetTargetCaller.n (c : DetTargetCaller) : ℕ := c.1.1

/-- Public key from `DetTargetCaller`. -/
abbrev DetTargetCaller.pk (c : DetTargetCaller) : List Bool := c.1.2

/-- Challenge target bit word from `DetTargetCaller`. -/
abbrev DetTargetCaller.yStarWord (c : DetTargetCaller) : List Bool := c.2.1

/-- Guessed query index from `DetTargetCaller`. -/
abbrev DetTargetCaller.jVal (c : DetTargetCaller) : ℕ := c.2.2

/-- Cache entry `(yBits, isKnown, xOpt, matchedJ)` stored by `wordDetPSOneSimHandler`. -/
abbrev DetPSOneEntry := List Bool × (Bool × (Option (List Bool) × Option Bool))

/-- Target word in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.yBits (e : DetPSOneEntry) : List Bool := e.1

/-- Whether `e` holds a known simulated preimage (`true`) or the embedded challenge (`false`). -/
abbrev DetPSOneEntry.isKnown (e : DetPSOneEntry) : Bool := e.2.1

/-- Simulated preimage slot in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.xOpt (e : DetPSOneEntry) : Option (List Bool) := e.2.2.1

/-- Recorded match bit `some (idx == jVal)` for fresh `.inr` queries in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.matchedJ (e : DetPSOneEntry) : Option Bool := e.2.2.2

/-- State `(cache, signed, hCount)` maintained by `wordDetPSOneSimHandler`. -/
abbrev DetPSOneState := List (List Bool × DetPSOneEntry) × (List (List Bool) × ℕ)

/-- Memoized random-oracle table from `DetPSOneState`. -/
abbrev DetPSOneState.cache (s : DetPSOneState) : List (List Bool × DetPSOneEntry) := s.1

/-- Signed message list from `DetPSOneState`. -/
abbrev DetPSOneState.signed (s : DetPSOneState) : List (List Bool) := s.2.1

/-- Fresh direct hash query counter from `DetPSOneState`. -/
abbrev DetPSOneState.hCount (s : DetPSOneState) : ℕ := s.2.2

/-- Replay output plus `DetPSOneState` returned by `detPSOneDistinguisherWord`. -/
abbrev DetPSOneReplayOut := (List Bool × List Bool) × DetPSOneState

/-- Forged message word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.msg (r : DetPSOneReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.sig (r : DetPSOneReplayOut) : List Bool := r.1.2

/-- Final state from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.state (r : DetPSOneReplayOut) : DetPSOneState := r.2

/-- Stateful `ProbComp` handler for `detPSOneDistinguisherWord`: embeds `caller.yStarWord` at the
`caller.jVal`-th fresh `.inr` query and simulates all other fresh queries with
`sys.wordSampleSimPair`. -/
@[expose] noncomputable def wordDetPSOneSimHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetPSOneState) :
    ProbComp (List Bool × DetPSOneState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], (false, (none, none)))).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ((req.2, (caller.yStarWord, (false, (none, some true)))) :: st.cache,
            (st.signed, st.hCount + 1)))
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1,
          ((req.2, (yx.1, (true, (yx.2, some false)))) :: st.cache,
            (st.signed, st.hCount + 1)))
  else
    if yOpt.isSome then
      return (encOption encBits (yOpt.getD ([], (false, (none, none)))).xOpt,
        (st.cache, (req.2 :: st.signed, st.hCount)))
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encOption encBits yx.2,
        ((req.2, (yx.1, (true, (yx.2, none)))) :: st.cache, (req.2 :: st.signed, st.hCount)))

/-- 1-query word-level `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSOneDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let yxStarWord ← List.take (psBound n) <$> ProbOracleComp.query ((), [])
    let yStarBits := (decodeWordPSReplyList (sys.targetLen n) yxStarWord).1
    let jVal ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n))
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSOneReplayOut ← ProbOracleComp.sample
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetPSOneSimHandler sys ((n, pk), (yStarBits, jVal)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], ([], 0)))
    let st := res.state
    let yOpt := st.cache.lookup res.msg
    if yOpt.isSome then
      let entry := yOpt.getD ([], (false, (none, none)))
      return (sys.wordCheck n pk entry.yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && entry.matchedJ.getD (st.hCount == jVal)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
      return (sys.wordCheck n pk yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && (st.hCount == jVal)

private theorem polyBounded_detTargetCaller_growth (sys : WordTrapdoorPreimageSystem)
    (sc sd : ℕ) :
    let callerEnc : DetTargetCaller × List Bool ↪ List Bool :=
      encPair (encPair (encPair encUnary encBits) (encPair encBits encUnary)) encBits
    PolyBounded (fun pair : (DetTargetCaller × List Bool) × List Bool =>
      (encPair callerEnc encBits pair).length)
      fun x =>
        16 * x.2.length + 16 * sys.targetLen x.1.1.1.1 +
          16 * x.1.1.2.1.length + 16 * (sc * (2 * x.1.1.1.1 + x.1.1.1.2.length + 3) ^ sd) +
          64 := by
  intro callerEnc
  have ht := polyBounded_unary_and_bits
    (input := callerEnc) (param := fun a => a.1.1.1) (f := sys.targetLen)
    (g := fun a => 16 * a.1.2.1.length) (kConst := 16) (kParam := 16) (kBase := 64)
    (fun ⟨⟨⟨n, _⟩, _, _⟩, _⟩ => by simp [callerEnc, encUnary_apply]; omega)
    sys.targetLen_poly.polynomiallyBounded
    (fun ⟨⟨⟨_, _⟩, yStarWord, _⟩, _⟩ => by
      simp only [callerEnc, length_encPair, encBits_apply]
      omega)
  obtain ⟨bt, hbtPoly, hbt⟩ := ht
  refine ⟨fun m => bt m + 16 * (sc * (m + 1) ^ sd), by fun_prop,
    fun ⟨⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩, w⟩ => ?_⟩
  have h1 := hbt ((((n, pk), yStarWord, jVal), coins), w)
  have hpow_le : 2 * n + pk.length + 3 ≤
      (encPair callerEnc encBits ((((n, pk), yStarWord, jVal), coins), w)).length + 1 := by
    simp only [callerEnc, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hs_mono : sc * (2 * n + pk.length + 3) ^ sd ≤
      sc * ((encPair callerEnc encBits ((((n, pk), yStarWord, jVal), coins), w)).length + 1) ^
        sd :=
    Nat.mul_le_mul_left sc (Nat.pow_le_pow_left hpow_le sd)
  dsimp only at h1 ⊢
  omega

private theorem wordSampleSimPair_support_len_bound (sys : WordTrapdoorPreimageSystem)
    (sc sd : ℕ)
    (hsLen : ∀ (x : ℕ × List Bool) s,
      s ∈ (ProbComp.eval (sys.samplePreimage x.1 x.2)).support →
      (encBits s).length ≤ sc * ((encPair encUnary encBits x).length + 1) ^ sd)
    (n : ℕ) (pk : List Bool) {yx : List Bool × Option (List Bool)}
    (hyx : yx ∈ (ProbComp.eval (sys.wordSampleSimPair n pk)).support) :
    yx.1.length = sys.targetLen n ∧
      (encOption encBits yx.2).length ≤ sc * (2 * n + pk.length + 3) ^ sd + 1 := by
  simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_bind,
    PMF.mem_support_bind_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hyx
  obtain ⟨s, hs, rfl⟩ := hyx
  refine ⟨sys.eval_length n pk s, ?_⟩
  simp only [encOption_some, List.length_cons, encBits_apply]
  have hle := hsLen (n, pk) s hs
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hle
  exact Nat.succ_le_succ
    (hle.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd)))

theorem isOraclePPT_detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  let entryEnc : DetPSOneEntry ↪ List Bool :=
    encPair encBits (encPair encBool (encPair (encOption encBits) (encOption encBool)))
  let stateEnc : DetPSOneState ↪ List Bool :=
    encPair (encList (encPair encBits entryEnc)) (encPair (encList encBits) encUnary)
  let callerEnc : DetTargetCaller × List Bool ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) (encPair encBits encUnary)) encBits
  have hHandler : IsPPTOn (encHandlerCall callerEnc encBool stateEnc)
      (encPair encBits stateEnc) fun x =>
      wordDetPSOneSimHandler sys x.1.1 x.2.1 x.2.2 := by
    have hst : ComputableInPolyTime
        (fun x : (DetTargetCaller × List Bool) × (Bool × List Bool) × DetPSOneState =>
          x.2.2.1.lookup x.2.1.2)
        (encHandlerCall callerEnc encBool stateEnc) (encOption entryEnc) :=
      computableInPolyTime_listLookup_with encBits entryEnc (by fun_prop) (by fun_prop)
    have hsmp := sys.isPPTOn_wordSampleSimPair
    have htLen := sys.targetLen_poly
    unfold wordDetPSOneSimHandler
    ppt
  obtain ⟨sc, sd, hsLen⟩ := sys.samplePreimage_ppt.length_le
  have hgrowth :
      PolyBounded (fun pair : (DetTargetCaller × List Bool) × List Bool =>
        (encPair callerEnc encBits pair).length)
        fun x =>
          16 * x.2.length + 16 * sys.targetLen x.1.1.1.1 +
            16 * x.1.1.2.1.length + 16 * (sc * (2 * x.1.1.1.1 + x.1.1.1.2.length + 3) ^ sd) +
            64 :=
    polyBounded_detTargetCaller_growth sys sc sd
  have hRun : IsPPTOn callerEnc (encPair (encPair encBits encBits) stateEnc)
      (fun x => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetPSOneSimHandler sys x.1 req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (x.1.1.1, x.1.1.2, x.2))).run ([], ([], 0))) :=
    IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth
      (source := ROMSignature.encReplayInput) (input := callerEnc)
      (output := encPair encBits encBits) (operationEncoding := encBool)
      (stateEncoding := stateEnc)
      (program := ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD)
      (handler := fun caller req st => wordDetPSOneSimHandler sys caller.1 req st)
      (prepare := fun x => (x.1.1.1, x.1.1.2, x.2))
      (initial := fun _ => ([], ([], 0)))
      (growth := fun x w =>
        16 * w.length + 16 * sys.targetLen x.1.1.1 +
          16 * x.1.2.1.length + 16 * (sc * (2 * x.1.1.1 + x.1.1.2.length + 3) ^ sd) + 64)
      hreplay (by fun_prop) hHandler (by fun_prop)
      (fun _ _ => True) (fun _ => trivial) hgrowth
      (fun ⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩ req st _ res hres => by
        refine ⟨trivial, ?_⟩
        rcases st with ⟨cache, signed, hCount⟩
        cases hop : req.1 with
        | true =>
          simp only [wordDetPSOneSimHandler, hop, ↓reduceIte] at hres
          cases hlu : cache.lookup req.2 with
          | some entry =>
            simp only [hlu, Option.isSome_some, ↓reduceIte,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres
            dsimp only
            omega
          | none =>
            simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
            by_cases hj : hCount = jVal
            · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              subst hres
              simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
                length_frame, encBits_apply, encOption_none, encOption_some, encBool_apply,
                encUnary_apply, List.length_replicate, List.length_cons, List.length_nil,
                DetTargetCaller.yStarWord, DetPSOneState.cache, DetPSOneState.signed,
                DetPSOneState.hCount]
              omega
            · simp only [hj, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff,
                ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
              obtain ⟨yx, hyx, rfl⟩ := hres
              obtain ⟨hylen, hoptLen⟩ :=
                wordSampleSimPair_support_len_bound sys sc sd hsLen n pk hyx
              simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
                length_frame, encBits_apply, encOption_some, encBool_apply, encUnary_apply,
                List.length_replicate, List.length_cons, List.length_nil, DetPSOneState.cache,
                DetPSOneState.signed, DetPSOneState.hCount] at hoptLen ⊢
              omega
        | false =>
          simp only [wordDetPSOneSimHandler, hop, Bool.false_eq_true, ↓reduceIte] at hres
          cases hlu : cache.lookup req.2 with
          | some entry =>
            simp only [hlu, Option.isSome_some, ↓reduceIte,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres
            simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
              length_frame, encBits_apply, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount]
            omega
          | none =>
            simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hres
            obtain ⟨yx, hyx, rfl⟩ := hres
            obtain ⟨hylen, hoptLen⟩ :=
              wordSampleSimPair_support_len_bound sys sc sd hsLen n pk hyx
            simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
              length_frame, encBits_apply, encOption_none, encBool_apply, List.length_cons,
              List.length_nil, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount] at hoptLen ⊢
            omega)
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  let baseEnc : ℕ × List Bool ↪ List Bool := encPair encUnary encBits
  let postYEnc := encPair baseEnc encBits
  let postJEnc := encPair postYEnc encUnary
  let postCEnc := encPair postJEnc encBits
  let outEnc : DetPSOneReplayOut ↪ List Bool := encPair (encPair encBits encBits) stateEnc
  let resEnc : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut ↪
      List Bool :=
    encPair postCEnc outEnc
  have hq0 : IsOraclePPTOn (Operation := Unit) baseEnc encBits
      (fun p => List.take (psBound p.1) <$>
        ProbOracleComp.query (Query := Unit × List Bool) ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
      (hpsBound.comp (ComputableInPolyTime.fst encUnary encBits))
  have hj0 : IsOraclePPTOn (Operation := Unit) postYEnc encUnary
      (fun p => ProbOracleComp.sample
        (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD p.1.1))) :=
    (isPPTOn_sampleDyadicIndex
      (hbudget.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst baseEnc encBits)))).isOraclePPTOn
  have hc0 : IsOraclePPTOn (Operation := Unit) postJEnc encBits
      (fun p => ProbOracleComp.sample
        (BitString.sampleList (savedCoinBudget c d keyC keyD p.1.1.1))) :=
    (isPPTOn_sampleList.preprocess
      (hbudget.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst baseEnc encBits).comp
          (ComputableInPolyTime.fst postYEnc encUnary))))).isOraclePPTOn
  have hRunOracle : IsOraclePPTOn (Operation := Unit) postCEnc outEnc
      (fun p => ProbOracleComp.sample
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (fun req st => wordDetPSOneSimHandler sys
              ((p.1.1.1.1, p.1.1.1.2),
                ((decodeWordPSReplyList (sys.targetLen p.1.1.1.1) p.1.1.2).1, p.1.2))
              req st))
          (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
            c d keyC keyD (p.1.1.1.1, p.1.1.1.2, p.2))).run ([], ([], 0)))) :=
    (hRun.preprocess
      (prepare := fun p : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool =>
        (((p.1.1.1.1, p.1.1.1.2),
          ((decodeWordPSReplyList (sys.targetLen p.1.1.1.1) p.1.1.2).1, p.1.2)), p.2))
      (by
        have htLen := sys.targetLen_poly
        fun_prop)).isOraclePPTOn
  have hPost : IsOraclePPTOn (Operation := Unit) resEnc encBool
      (fun q =>
        let st := q.2.state
        let yOpt := st.cache.lookup q.2.msg
        if yOpt.isSome then
          let entry := yOpt.getD ([], (false, (none, none)))
          return (sys.wordCheck q.1.1.1.1.1 q.1.1.1.1.2 entry.yBits
            (decodePreimageWord q.2.sig) && !st.signed.contains q.2.msg) &&
            entry.matchedJ.getD (st.hCount == q.1.1.2)
        else do
          let yBits ← ProbOracleComp.sample
            (BitString.sampleList (sys.targetLen q.1.1.1.1.1))
          return (sys.wordCheck q.1.1.1.1.1 q.1.1.1.1.2 yBits
            (decodePreimageWord q.2.sig) && !st.signed.contains q.2.msg) &&
            (st.hCount == q.1.1.2)) := by
    have hP : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut => q.1)
        resEnc postCEnc :=
      ComputableInPolyTime.fst postCEnc outEnc
    have hN : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.1.1.1.1.1) resEnc encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst baseEnc encBits).comp
          ((ComputableInPolyTime.fst postYEnc encUnary).comp
            (ComputableInPolyTime.fst postJEnc encBits)))).comp hP
    have hPK0 : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.1.1.1.1.2) resEnc encBits :=
      ((ComputableInPolyTime.snd encUnary encBits).comp
        ((ComputableInPolyTime.fst baseEnc encBits).comp
          ((ComputableInPolyTime.fst postYEnc encUnary).comp
            (ComputableInPolyTime.fst postJEnc encBits)))).comp hP
    have hJ : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.1.1.2) resEnc encUnary :=
      ((ComputableInPolyTime.snd postYEnc encUnary).comp
        (ComputableInPolyTime.fst postJEnc encBits)).comp hP
    have hRes : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut => q.2)
        resEnc outEnc :=
      ComputableInPolyTime.snd postCEnc outEnc
    have hOutPair : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut => q.2.1)
        resEnc (encPair encBits encBits) :=
      (ComputableInPolyTime.fst (encPair encBits encBits) stateEnc).comp hRes
    have hMsg : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.msg)
        resEnc encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp hOutPair
    have hSig : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.sig)
        resEnc encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hOutPair
    have hSt : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state)
        resEnc stateEnc :=
      (ComputableInPolyTime.snd (encPair encBits encBits) stateEnc).comp hRes
    have hCache : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.cache)
        resEnc (encList (encPair encBits entryEnc)) :=
      (ComputableInPolyTime.fst (encList (encPair encBits entryEnc))
        (encPair (encList encBits) encUnary)).comp hSt
    have hStTail : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.2)
        resEnc (encPair (encList encBits) encUnary) :=
      (ComputableInPolyTime.snd (encList (encPair encBits entryEnc))
        (encPair (encList encBits) encUnary)).comp hSt
    have hSigned : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.signed)
        resEnc (encList encBits) :=
      (ComputableInPolyTime.fst (encList encBits) encUnary).comp hStTail
    have hHCount : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.hCount)
        resEnc encUnary :=
      (ComputableInPolyTime.snd (encList encBits) encUnary).comp hStTail
    have hYOpt : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.cache.lookup q.2.msg)
        resEnc (encOption entryEnc) :=
      computableInPolyTime_listLookup_with encBits entryEnc hMsg hCache
    have hCond : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          decide ((q.2.state.cache.lookup q.2.msg).isSome = true))
        resEnc encBool := by
      have hEq :
          (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
            decide ((q.2.state.cache.lookup q.2.msg).isSome = true)) =
            (fun o : Option DetPSOneEntry => o.isSome) ∘
              (fun q => q.2.state.cache.lookup q.2.msg) := by
        funext q
        cases h : q.2.state.cache.lookup q.2.msg <;>
          simp only [h, Option.isSome_none, Option.isSome_some, Function.comp_def] <;> decide
      rw [hEq]
      exact (ComputableInDegree.isSome entryEnc).computableInPolyTime.comp hYOpt
    have hEntry : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          (q.2.state.cache.lookup q.2.msg).getD ([], (false, (none, none))))
        resEnc entryEnc :=
      (ComputableInPolyTime.optionGetD entryEnc).comp
        (hYOpt.prod (ComputableInPolyTime.const ([], (false, (none, none)))))
    have hEntryY : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          ((q.2.state.cache.lookup q.2.msg).getD ([], (false, (none, none)))).yBits)
        resEnc encBits :=
      (ComputableInPolyTime.fst encBits
        (encPair encBool (encPair (encOption encBits) (encOption encBool)))).comp hEntry
    have hEntryMJ : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          ((q.2.state.cache.lookup q.2.msg).getD ([], (false, (none, none)))).matchedJ)
        resEnc (encOption encBool) :=
      (ComputableInPolyTime.snd (encOption encBits) (encOption encBool)).comp
        ((ComputableInPolyTime.snd encBool
          (encPair (encOption encBits) (encOption encBool))).comp
          ((ComputableInPolyTime.snd encBits
            (encPair encBool (encPair (encOption encBits) (encOption encBool)))).comp hEntry))
    have hContains : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.signed.contains q.2.msg)
        resEnc encBool :=
      ComputableInPolyTime.contains hSigned hMsg
    have hHMatch : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          q.2.state.hCount == q.1.1.2)
        resEnc encBool :=
      ComputableInPolyTime.unary_beq hHCount hJ
    have hMatchYes : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          ((q.2.state.cache.lookup q.2.msg).getD ([], (false, (none, none)))).matchedJ.getD
            (q.2.state.hCount == q.1.1.2))
        resEnc encBool :=
      (ComputableInPolyTime.optionGetD encBool).comp (hEntryMJ.prod hHMatch)
    have hYesCheck : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          sys.wordCheck q.1.1.1.1.1 q.1.1.1.1.2
            ((q.2.state.cache.lookup q.2.msg).getD ([], (false, (none, none)))).yBits
            (decodePreimageWord q.2.sig))
        resEnc encBool :=
      sys.computableInPolyTime_wordCheck.comp
        ((hN.prod (hPK0.prod hEntryY)).prod (computableInPolyTime_decodePreimageWord.comp hSig))
    have hYesRet : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut =>
          let st := q.2.state
          let entry := (st.cache.lookup q.2.msg).getD ([], (false, (none, none)))
          (sys.wordCheck q.1.1.1.1.1 q.1.1.1.1.2 entry.yBits (decodePreimageWord q.2.sig) &&
            !st.signed.contains q.2.msg) && entry.matchedJ.getD (st.hCount == q.1.1.2))
        resEnc encBool :=
      (ComputableInPolyTime.of_finite (fun t : (Bool × Bool) × Bool =>
        (t.1.1 && !t.1.2) && t.2)).comp
        ((hYesCheck.prod hContains).prod hMatchYes)
    have hSample : IsOraclePPTOn (Operation := Unit) resEnc encBits
        (fun q => ProbOracleComp.sample (BitString.sampleList (sys.targetLen q.1.1.1.1.1))) :=
      IsPPTOn.isOraclePPTOn (isPPTOn_sampleList.preprocess (sys.targetLen_poly.comp hN))
    have hQ : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut) ×
            List Bool => r.1)
        (encPair resEnc encBits) resEnc :=
      ComputableInPolyTime.fst resEnc encBits
    have hYBits : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut) ×
            List Bool => r.2)
        (encPair resEnc encBits) encBits :=
      ComputableInPolyTime.snd resEnc encBits
    have hNoCheck : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut) ×
            List Bool =>
          sys.wordCheck r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.2 (decodePreimageWord r.1.2.sig))
        (encPair resEnc encBits) encBool :=
      sys.computableInPolyTime_wordCheck.comp
        (((hN.comp hQ).prod ((hPK0.comp hQ).prod hYBits)).prod
          (computableInPolyTime_decodePreimageWord.comp (hSig.comp hQ)))
    have hNoRet : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List Bool) × ℕ) × List Bool) × DetPSOneReplayOut) ×
            List Bool =>
          (sys.wordCheck r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.2 (decodePreimageWord r.1.2.sig) &&
            !r.1.2.state.signed.contains r.1.2.msg) && (r.1.2.state.hCount == r.1.1.1.2))
        (encPair resEnc encBits) encBool :=
      (ComputableInPolyTime.of_finite (fun t : (Bool × Bool) × Bool =>
        (t.1.1 && !t.1.2) && t.2)).comp
        (((hNoCheck.prod (hContains.comp hQ)).prod (hHMatch.comp hQ)))
    exact IsOraclePPTOn.ite hCond (ComputableInPolyTime.isOraclePPTOn hYesRet)
      (IsOraclePPTOn.bind_with hSample (ComputableInPolyTime.isOraclePPTOn hNoRet))
  unfold IsOraclePPT detPSOneDistinguisherWord
  dsimp only
  exact IsOraclePPTOn.bind_with hq0
    (IsOraclePPTOn.bind_with hj0
      (IsOraclePPTOn.bind_with hc0 (IsOraclePPTOn.bind_with hRunOracle hPost)))

/-- Cache entry `(yBits, isKnown, xOpt)` stored by `wordDetInvHandler`. -/
abbrev DetInvEntry := List Bool × (Bool × Option (List Bool))

/-- Target word in `DetInvEntry`. -/
abbrev DetInvEntry.yBits (e : DetInvEntry) : List Bool := e.1

/-- Whether `e` holds a known simulated preimage (`true`) or the embedded challenge (`false`). -/
abbrev DetInvEntry.isKnown (e : DetInvEntry) : Bool := e.2.1

/-- Simulated preimage slot in `DetInvEntry`. -/
abbrev DetInvEntry.xOpt (e : DetInvEntry) : Option (List Bool) := e.2.2

/-- State `(cache, hCount)` maintained by `wordDetInvHandler`. -/
abbrev DetInvState := List (List Bool × DetInvEntry) × ℕ

/-- Memoized random-oracle table from `DetInvState`. -/
abbrev DetInvState.cache (s : DetInvState) : List (List Bool × DetInvEntry) := s.1

/-- Fresh direct hash query counter from `DetInvState`. -/
abbrev DetInvState.hCount (s : DetInvState) : ℕ := s.2

/-- State handler for the word-level deterministic `INV` inverter `detInverterWord`. -/
@[expose] noncomputable def wordDetInvHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetInvState) :
    ProbComp (List Bool × DetInvState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], (false, none))).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ((req.2, (caller.yStarWord, (false, none))) :: st.cache, st.hCount + 1))
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1, ((req.2, (yx.1, (true, yx.2))) :: st.cache, st.hCount + 1))
  else
    if yOpt.isSome then
      return (encOption encBits (yOpt.getD ([], (false, none))).xOpt, st)
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encOption encBits yx.2, ((req.2, (yx.1, (true, yx.2))) :: st.cache, st.hCount))

/-- Word-level deterministic `INV` reduction corresponding to `UOV.HashAndSign.detInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`).
-/
@[expose] noncomputable def detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) => do
    let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n)
    let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD n)
    let ((_, sigStarWord), _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetInvHandler sys ((n, pk), (yStarWord, jVal)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)
    return decodePreimageWord sigStarWord

@[program_certificate]
theorem isPPT_detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encOption encBits)
      (fun p => detInverterWord sys keyC keyD c d k Control machine p.1 p.2) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  let entryEnc : DetInvEntry ↪ List Bool :=
    encPair encBits (encPair encBool (encOption encBits))
  let stateEnc : DetInvState ↪ List Bool :=
    encPair (encList (encPair encBits entryEnc)) encUnary
  let callerEnc : DetTargetCaller × List Bool ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) (encPair encBits encUnary)) encBits
  have hHandler : IsPPTOn (encHandlerCall callerEnc encBool stateEnc)
      (encPair encBits stateEnc) fun x =>
      wordDetInvHandler sys x.1.1 x.2.1 x.2.2 := by
    have hst : ComputableInPolyTime
        (fun x : (DetTargetCaller × List Bool) × (Bool × List Bool) × DetInvState =>
          x.2.2.1.lookup x.2.1.2)
        (encHandlerCall callerEnc encBool stateEnc) (encOption entryEnc) :=
      computableInPolyTime_listLookup_with encBits entryEnc (by fun_prop) (by fun_prop)
    have hsmp := sys.isPPTOn_wordSampleSimPair
    have htLen := sys.targetLen_poly
    unfold wordDetInvHandler
    ppt
  obtain ⟨sc, sd, hsLen⟩ := sys.samplePreimage_ppt.length_le
  have hgrowth :
      PolyBounded (fun pair : (DetTargetCaller × List Bool) × List Bool =>
        (encPair callerEnc encBits pair).length)
        fun x =>
          16 * x.2.length + 16 * sys.targetLen x.1.1.1.1 +
            16 * x.1.1.2.1.length + 16 * (sc * (2 * x.1.1.1.1 + x.1.1.1.2.length + 3) ^ sd) +
            64 :=
    polyBounded_detTargetCaller_growth sys sc sd
  have hRun := IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth
    (source := ROMSignature.encReplayInput) (input := callerEnc)
    (output := encPair encBits encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc)
    (program := ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
      c d keyC keyD)
    (handler := fun caller req st => wordDetInvHandler sys caller.1 req st)
    (prepare := fun x => (x.1.1.1, x.1.1.2, x.2))
    (initial := fun _ => ([], 0))
    (growth := fun x w =>
      16 * w.length + 16 * sys.targetLen x.1.1.1 +
        16 * x.1.2.1.length + 16 * (sc * (2 * x.1.1.1 + x.1.1.2.length + 3) ^ sd) + 64)
    hreplay (by fun_prop) hHandler (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) hgrowth
    (fun ⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩ req st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases st with ⟨cache, hCount⟩
      cases hop : req.1 with
      | true =>
        simp only [wordDetInvHandler, hop, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some entry =>
          simp only [hlu, Option.isSome_some, ↓reduceIte,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres
          dsimp only
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hj : hCount = jVal
          · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            subst hres
            simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
              length_frame, encBits_apply, encOption_none, encBool_apply, encUnary_apply,
              List.length_replicate, List.length_cons, List.length_nil, DetTargetCaller.yStarWord,
              DetInvState.cache, DetInvState.hCount]
            omega
          · simp only [hj, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            obtain ⟨yx, hyx, rfl⟩ := hres
            obtain ⟨hylen, hoptLen⟩ :=
              wordSampleSimPair_support_len_bound sys sc sd hsLen n pk hyx
            simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
              length_frame, encBits_apply, encBool_apply, encUnary_apply,
              List.length_replicate, List.length_cons, List.length_nil, DetInvState.cache,
              DetInvState.hCount] at hoptLen ⊢
            omega
      | false =>
        simp only [wordDetInvHandler, hop, Bool.false_eq_true, ↓reduceIte] at hres
        cases hlu : cache.lookup req.2 with
        | some entry =>
          simp only [hlu, Option.isSome_some, ↓reduceIte,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          subst hres
          dsimp only
          omega
        | none =>
          simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hres
          obtain ⟨yx, hyx, rfl⟩ := hres
          obtain ⟨hylen, hoptLen⟩ :=
            wordSampleSimPair_support_len_bound sys sc sd hsLen n pk hyx
          simp only [stateEnc, entryEnc, length_encPair, encList_cons, List.length_append,
            length_frame, encBits_apply, encBool_apply, List.length_cons, List.length_nil,
            DetInvState.cache, DetInvState.hCount] at hoptLen ⊢
          omega)
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  unfold detInverterWord
  ppt

end Cslib.Crypto.UOV.HashAndSign
