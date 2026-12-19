/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Salted
import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.BindingPrograms
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# End-to-end asymptotic extracted+ROM VOLE-ACT credit conservation for UOV

Equates `detCommitmentBindingReductionWord` and `saltedCommitmentBindingReductionWord`
with `HashAndSign` binding experiments
(`romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord`,
`romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord`, alongside typed
compatibility equalities `eval_detCommitmentBindingReductionWord_eq` and
`eval_saltedCommitmentBindingReductionWord_eq`) and establishes extracted+ROM credit conservation
bounds `romExtractedConservationWordGame_succProbability_le`,
`negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`, and
`negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`
for the promoted word-level schemes `wordDetScheme` and `wordSaltedScheme` (classical
no-retry ROM under novel `WordPreimageSimulatable`, after `[KosugeXagawa2022]`, Figs. 3–4,
Defs. 4 & 7, Thm. 1; typed query-bounded reductions and idealized inversion-table
`detScheme`/`saltedScheme` in `HashAndSign.lean` retain their original scope).
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

private theorem clipPreimageWord_decodePreimageWord_eq {bound : ℕ} {sig : List Bool}
    (hbound : sig.length ≤ bound) :
    (clipPreimageWord bound (decodePreimageWord sig)).map Subtype.val =
      decodePreimageWord sig := by
  apply clipPreimageWord_map_val_eq
  intro s hs
  exact (decodePreimageWord_length_le sig hs).trans hbound

/-- When the lookup projects to a typed lookup paired with the original bad cache, compare
the continuations at each supported word lookup. -/
private theorem bind_congr_of_cache_projection {α Y Good Bad Out : Type}
    {μ : PMF α} {ν : PMF (Y × Good)}
    {projY : α → Y} {projGood : α → Good} {projBad : α → Bad} {bad : Bad}
    (h : μ.map (fun a => (projY a, (projGood a, projBad a))) =
      ν.map (fun yg => (yg.1, (yg.2, bad))))
    {wordStep : α → PMF Out} {typedStep : Y × Good → PMF Out}
    (hstep : ∀ a ∈ μ.support, projBad a = bad →
      wordStep a = typedStep (projY a, projGood a)) :
    μ.bind wordStep = ν.bind typedStep := by
  apply PMF.bind_congr_of_map_eq_map h (fun p => (p.1, p.2.1)) (fun _ => rfl)
  exact fun a ha he => hstep a ha (congrArg (fun p => p.2.2) he)

private abbrev TypedReq (Sig : Type) :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) Sig

private theorem bind_lookupOrSampleWord_congr_of_parse {Q Out : Type} [DecidableEq Q]
    {tLen : ℕ} {parse : List Bool → Option Q} {ro0 : List (List Bool × List Bool)}
    {qL : List Bool} {qR : Q} (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q) (hq : parse qL = some qR)
    (hro0 : WordRoCacheInv tLen ro0)
    {wordStep : List Bool × List (List Bool × List Bool) → PMF Out}
    {typedStep : BitString tLen × List (Q × BitString tLen) → PMF Out}
    (hstep : ∀ y ro', (y, ro') ∈ (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).support →
      y.length = tLen → WordRoCacheInv tLen ro' →
      filterBadCache parse (BitString.ofList tLen) ro' =
        filterBadCache parse (BitString.ofList tLen) ro0 →
      wordStep (y, ro') = typedStep (BitString.ofList tLen y,
        filterGoodWordCache parse tLen ro')) :
    (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).bind wordStep =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) qR
        (filterGoodWordCache parse tLen ro0))).bind typedStep := by
  have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff ro0 qL
  simp only [hq] at hRo
  refine bind_congr_of_cache_projection hRo fun ⟨y, ro'⟩ hy hbad => ?_
  obtain ⟨hyLen, hro'⟩ := lookupOrSampleWord_support_eq hro0 hy
  exact hstep y ro' hy hyLen hro' hbad

private theorem runWith_map_of_queriesSatisfy {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type}
    (h₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (h₂ : (q : Query) → S₂ → PMF (spec q × S₂))
    (Inv : S₁ → Prop) (f : S₁ → S₂) (QPred : Query → Prop)
    (hstep : ∀ q s₁, QPred q → Inv s₁ →
      (h₁ q s₁).map (fun p => (p.1, f p.2)) = h₂ q (f s₁) ∧
      ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → Inv s₁')
    {prog : ProbOracleComp spec α}
    (hQ : prog.QueriesSatisfy QPred)
    {s₁ : S₁} (hs₁ : Inv s₁) :
    (ProbOracleComp.runWith h₁ prog s₁).map (fun p => (p.1, f p.2)) =
      ProbOracleComp.runWith h₂ prog (f s₁) := by
  induction prog using OracleComp.induction generalizing s₁ with
  | pure a =>
    simp [ProbOracleComp.runWith, PMF.pure_map]
  | query_bind q cont ih =>
    rcases OracleComp.QueriesSatisfy.liftBind_iff.mp hQ with ⟨hQq, hcont⟩
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ih a (hcont a) hs₁)
    | inr wq =>
      obtain ⟨hmap, hinv⟩ := hstep wq s₁ hQq hs₁
      simp only [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        PMF.map_bind, ← hmap, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun x hx => ih x.1 (hcont x.1) (hinv x.1 x.2 hx)

/-- Shared word-level commitment-binding reduction bisimulation equating
`bindingHandlerWordOf` with its typed `wordAdversaryToTyped` counterpart. -/
private theorem bindingReductionWord_bisim
    {Q Sig Cache Extra₂ S₂ : Type} [DecidableEq Q]
    {sys : WordTrapdoorPreimageSystem}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {n bound : ℕ} {ck pk sk : List Bool}
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {getRo : Cache → List (List Bool × List Bool)}
    {setRo : Cache → List (List Bool × List Bool) → Cache}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest))}
    {A : WordROMExtractedAdversary} {c₀ : Cache}
    {rhsOuter : (q : TypedReq Sig ⊕ Q) → S₂ →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString (sys.targetLen n)) q × S₂)}
    {s₂₀ : S₂} {getAcc₂ : S₂ → List (TypedReq Sig)}
    (embed : Q ↪ List Bool) (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (repExtra : Cache → Extra₂)
    (mkS₂ : List (Q × BitString (sys.targetLen n)) → List (TypedReq Sig) → Extra₂ → S₂)
    (hs₂₀ : s₂₀ = mkS₂ [] [] (repExtra c₀)) (CacheInv : Cache → Prop)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hRepExtraSet : ∀ c ro, repExtra (setRo c ro) = repExtra c)
    (hGetAcc : ∀ good acc e, getAcc₂ (mkS₂ good acc e) = acc)
    (hCacheRo : ∀ c, CacheInv c → WordRoCacheInv (sys.targetLen n) (getRo c))
    (hSetInv : ∀ c ro, CacheInv c → WordRoCacheInv (sys.targetLen n) ro → CacheInv (setRo c ro))
    (hboundSig : (A n (encWordPair (pk, ck))).QueriesSatisfy fun q =>
      (reqToSpendDefault (Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    (hc₀Ro : getRo c₀ = []) (hc₀Inv : CacheInv c₀)
    (vqR : WordSpendReq → Q) (checkR : BitString (sys.targetLen n) → Sig → Bool)
    (signR : List (Q × BitString (sys.targetLen n)) → List (TypedReq Sig) → Extra₂ →
      WordConservationRequest → PMF (Option Sig × S₂))
    (hHashR : ∀ mr good acc' e,
      rhsOuter (Sum.inr mr) (mkS₂ good acc' e) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n)) mr good)).map
          fun yg => (yg.1, mkS₂ yg.2 acc' e))
    (hIssueR : ∀ ir good acc' e,
      rhsOuter (Sum.inl (.issue ir)) (mkS₂ good acc' e) =
        if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          signR good acc' e (.issue ir)
        else PMF.pure (none, mkS₂ good acc' e))
    (hSpendR : ∀ sr good acc' e,
      rhsOuter (Sum.inl (mapWordRequestSig wordToSig (.spend sr))) (mkS₂ good acc' e) =
        if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc' sr.ctx sr.nullifier then
          (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n))
              (vqR sr) good)).bind fun yg =>
            if checkR yg.1 (wordToSig sr.signature) then signR yg.2 acc' e (.spend sr)
            else PMF.pure (none, mkS₂ yg.2 acc' e)
        else PMF.pure (none, mkS₂ good acc' e))
    (hvq : ∀ sr, parse (verifyQuery n pk
      (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature) =
      some (vqR sr))
    (hCheck : ∀ (sr : WordSpendReq) y, y.length = sys.targetLen n →
      sr.signature.length ≤ bound →
      verifyCheck n pk
        (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature y =
        checkR (BitString.ofList (sys.targetLen n) y) (wordToSig sr.signature))
    (hSign : ∀ c acc req, CacheInv c →
      (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).map (fun x => (x.1,
          (filterBadWordCache parse (sys.targetLen n) (getRo x.2.1),
            mkS₂ (filterGoodWordCache parse (sys.targetLen n) (getRo x.2.1))
              (x.2.2.map (mapWordRequestSig wordToSig)) (repExtra x.2.1)))) =
        (signR (filterGoodWordCache parse (sys.targetLen n) (getRo c))
            (acc.map (mapWordRequestSig wordToSig)) (repExtra c) req).map
          (fun rs => (encSilentOption encBits (rs.1.map sigToWord),
            (filterBadWordCache parse (sys.targetLen n) (getRo c), rs.2))) ∧
      ∀ a s', (a, s') ∈ (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).support →
        CacheInv s'.1) :
    (ProbComp.eval ((A n (encWordPair (pk, ck))).runState
        (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
          ((n, ck), (pk, sk))) (c₀, []))).bind
        (fun res => PMF.pure (romFindBindingCollision (com n ck) res.2.2)) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped (sys.targetLen n) parse sigToWord wordToSig A n ck pk) s₂₀).bind
        (fun res => PMF.pure (romFindBindingCollision (com n ck) (getAcc₂ res.2))) := by
  subst hs₂₀
  let tLen := sys.targetLen n
  let repState (st : Cache × List WordConservationRequest) :=
    (filterBadWordCache parse tLen (getRo st.1), mkS₂ (filterGoodWordCache parse tLen (getRo st.1))
      (st.2.map (mapWordRequestSig wordToSig)) (repExtra st.1))
  set lhsH := bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
    ((n, ck), (pk, sk))
  rw [show ProbComp.eval ((A n (encWordPair (pk, ck))).runState lhsH (c₀, [])) =
      _ from ProbOracleComp.eval_runState _ _ _,
    eval_runWith_wordAdversaryToTyped, PMF.bind_map,
    show ([], mkS₂ [] [] (repExtra c₀)) = repState (c₀, []) from by
      simp only [repState, hc₀Ro, filterBadWordCache, filterGoodWordCache, filterBadCache,
        filterGoodCache, List.map_nil, List.filterMap_nil],
    ← runWith_map_of_queriesSatisfy (h₁ := fun q st => ProbComp.eval (lhsH q st))
      (Inv := fun st => CacheInv st.1) (f := repState) (hQ := hboundSig) (hs₁ := hc₀Inv),
    PMF.bind_map]
  · exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _, acc⟩ _ => by
      simp only [Function.comp_def, repState, hGetAcc,
        romFindBindingCollision_map_mapWordRequestSig]
  · intro ⟨isHash, w⟩ ⟨c, acc⟩ hq hInv
    have hRoInv : WordRoCacheInv tLen (getRo c) := hCacheRo c hInv
    cases isHash
    · simp only [lhsH, bindingHandlerWordOf, Bool.false_eq_true, ↓reduceIte]
      cases hdec : Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        simp only [repState, mapWordRequestSig, hIssueR ir]
        split_ifs
        · exact hSign c acc (.issue ir) hInv
        · simp [pmf_norm, hInv]
      | spend sr =>
        simp only [repState, hSpendR sr, hasSpentNullifier_map_mapWordRequestSig]
        split_ifs
        · simp only [pmf_norm]
          refine ⟨bind_lookupOrSampleWord_congr_of_parse embed hiff (hvq sr) hRoInv
            fun y₁ ro₁ _ hy₁Len hro₁Inv hbad => ?_, fun _ _ hs' => by
            supp_cases hs' with ⟨⟨_, ro₁⟩, hy₁, h⟩
            have hro₁ := hSetInv c ro₁ hInv (lookupOrSampleWord_support_eq hRoInv hy₁).2
            split_ifs at h
            · exact (hSign _ _ _ hro₁).2 _ _ h
            · supp_cases h with ⟨_, rfl⟩
              exact hro₁⟩
          rw [hCheck sr y₁ hy₁Len (by simpa only [hdec, reqToSpendDefault] using hq)]
          split_ifs
          · simpa only [tLen, hGetSet, hRepExtraSet, filterBadWordCache, hbad] using
              (hSign (setRo c ro₁) acc (.spend sr) (hSetInv c ro₁ hInv hro₁Inv)).1
          · simp [pmf_norm, hGetSet, hRepExtraSet, filterBadWordCache, hbad]
        · simp [pmf_norm, hInv]
    · simp only [lhsH, bindingHandlerWordOf, ↓reduceIte, pmf_norm, ← PMF.bind_pure_comp]
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' with ⟨⟨_, ro'⟩, hsupp, _, rfl⟩
        exact hSetInv c ro' hInv (lookupOrSampleWord_support_eq hRoInv hsupp).2⟩
      have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff (getRo c) w
      trans (((ProbComp.eval (lookupOrSampleWord tLen w (getRo c))).map fun yr =>
          (BitString.ofList tLen yr.1,
            (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))).map fun b =>
          (encBitString tLen b.1,
            (b.2.2, mkS₂ b.2.1 (acc.map (mapWordRequestSig wordToSig)) (repExtra c))))
      · rw [PMF.map_comp, ← PMF.bind_pure_comp]
        exact PMF.map_congr_on_support _ _ _ fun ⟨y, ro'⟩ hsupp => by
          simp only [Function.comp_def, repState, hGetSet, hRepExtraSet, encBitString_apply,
            BitString.ofFn_ofList (lookupOrSampleWord_support_eq hRoInv hsupp).1]
      · dsimp only [repState]
        cases hp : parse w <;> simp only [hp] at hRo <;> rw [hRo]
        · cases (filterBadWordCache parse tLen (getRo c)).lookup w <;>
            simp [pmf_norm, ← PMF.bind_pure_comp, tLen]
        · simp [hHashR, pmf_norm, ← PMF.bind_pure_comp, tLen]

private def mapRoCache (tLen : ℕ) (roCache : List (List Bool × List Bool)) :
    List (List Bool × BitString tLen) :=
  roCache.map fun p => (p.1, BitString.ofList tLen p.2)

private theorem eval_lookupOrSampleWord_mapRoCache (tLen : ℕ) (w : List Bool)
    (roCache : List (List Bool × List Bool)) :
    (ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
        (fun yr => (BitString.ofList tLen yr.1, mapRoCache tLen yr.2)) =
      (ROMSignature.oracle (BitString tLen) w).run (mapRoCache tLen roCache) := by
  rw [lookupOrSampleWord, ProbComp.eval_memoize]
  simpa only [ROMSignature.oracle, StateT.run, mapRoCache, Function.Embedding.refl_apply,
    PMF.monad_map_eq_map] using
    (@Cslib.memoize_map (List Bool) (List Bool) PMF _ List.instBEq _ _ (List Bool) (BitString tLen)
      (@instBEqOfDecidableEq (List Bool) inferInstance) _
      (Function.Embedding.refl (List Bool)) (BitString.ofList tLen)
      (fun _ => ProbComp.eval (BitString.sampleList tLen))
      (fun _ => Probability.PMF.uniformOfFintype (BitString tLen))
      (fun _ => by
        rw [PMF.monad_map_eq_map, BitString.eval_sampleList, BitString.uniformList_ofList])
      w roCache)

private theorem bind_lookupOrSampleWord_mapRoCache {Out : Type} {tLen : ℕ} {w : List Bool}
    {roCache : List (List Bool × List Bool)} (hro : WordRoCacheInv tLen roCache)
    {wordStep : List Bool × List (List Bool × List Bool) → PMF Out}
    {roStep : BitString tLen × List (List Bool × BitString tLen) → PMF Out}
    (hstep : ∀ y ro', (y, ro') ∈ (ProbComp.eval (lookupOrSampleWord tLen w roCache)).support →
      y.length = tLen → WordRoCacheInv tLen ro' →
      wordStep (y, ro') = roStep (BitString.ofList tLen y, mapRoCache tLen ro')) :
    (ProbComp.eval (lookupOrSampleWord tLen w roCache)).bind wordStep =
      ((ROMSignature.oracle (BitString tLen) w).run (mapRoCache tLen roCache)).bind roStep := by
  rw [← eval_lookupOrSampleWord_mapRoCache, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
  obtain ⟨hyLen, hro'⟩ := lookupOrSampleWord_support_eq hro hy
  exact hstep y ro' hy hyLen hro'

private theorem eval_invert_clip_map_val (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    {pk sk : List Bool} (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (y : BitString (sys.targetLen n)) :
    ((ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).map
        (clipPreimageWord (sysInvBound sys n))).map (Option.map Subtype.val) =
      ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y)) := by
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  trans (ProbComp.eval (sys.invert n sk (encBitString (sys.targetLen n) y))).bind PMF.pure
  · refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
    dsimp only [Function.comp_def]
    rw [clipPreimageWord_map_val_eq (sysInvBound sys n) fun s hs =>
      sysInvBound_spec sys n hkeys y (hs ▸ hxOpt)]
  · exact PMF.bind_pure _

private def wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
  ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
    AnonymousToken.Conservation.wordTag_injective⟩

private theorem parseWordTag?_iff_wordTagEmbed (w : List Bool) (q : List Bool × ℕ) :
    parseWordTag? w = some q ↔ w = wordTagEmbed q :=
  parseWordTag?_eq_some_iff w q.1 q.2

private noncomputable def detOuterInv (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (sk : List Bool) :
    BitString (sys.targetLen n) →
    StateT (List (BitString (sys.targetLen n) × Option (BoundedWord bound))) PMF
      (Option (BoundedWord bound)) :=
  fun y invCache =>
    match invCache.lookup y with
    | some x => PMF.pure (x, invCache)
    | none =>
      (ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).map fun x =>
        (x, (y, x) :: invCache)

private theorem lazyInvertWord_step_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (invCache : List (List Bool × Option (List Bool)))
    (hInvCacheInv : WordInvCacheInv (sys.targetLen n) bound invCache)
    {yWord : List Bool} (hyLen : yWord.length = sys.targetLen n) :
    ((ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).map fun p =>
        (clipPreimageWord bound p.1,
          p.2.map fun q =>
            (BitString.ofList (sys.targetLen n) q.1, clipPreimageWord bound q.2))) =
      detOuterInv sys n bound sk (BitString.ofList (sys.targetLen n) yWord)
        (invCache.map fun q =>
          (BitString.ofList (sys.targetLen n) q.1, clipPreimageWord bound q.2)) ∧
    ∀ xOpt inv',
      (xOpt, inv') ∈ (ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).support →
      (∀ x, xOpt = some x → x.length ≤ bound) ∧
      WordInvCacheInv (sys.targetLen n) bound inv' := by
  let tLen := sys.targetLen n
  dsimp only [lazyInvertWord, memoize, detOuterInv]
  rw [lookup_map_bitStringInvCache tLen bound invCache hyLen hInvCacheInv]
  cases hlu : invCache.lookup yWord with
  | some xOpt =>
    simp only [Option.map_some, pmf_norm]
    refine ⟨trivial, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨(hInvCacheInv (yWord, xOpt') (List.mem_of_lookup_eq_some hlu)).2, hInvCacheInv⟩
  | none =>
    simp only [Option.map_none, pmf_norm]
    have henc : encBitString tLen (BitString.ofList tLen yWord) = yWord := by
      rw [encBitString_apply, BitString.ofFn_ofList hyLen]
    have hInvEq :
        ProbComp.eval ((toBoundedTyped sys n bound).invert sk (BitString.ofList tLen yWord)) =
          (ProbComp.eval (sys.invert n sk yWord)).map (clipPreimageWord bound) := by
      dsimp only [toBoundedTyped]
      rw [henc, ProbComp.eval_map]
    rw [hInvEq, PMF.map_comp, ← PMF.bind_pure_comp]
    refine ⟨rfl, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨xOpt, hx, rfl, rfl⟩
    have hxBd : ∀ s, xOpt' = some s → s.length ≤ bound := fun s hs =>
      (sysInvBound_spec sys n hkeys (BitString.ofList tLen yWord)
        (by rwa [henc, ← hs])).trans hboundInv
    refine ⟨hxBd, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | heTl
    · exact ⟨hyLen, hxBd⟩
    · exact hInvCacheInv e heTl

/-- Relates `detCommitmentBindingReductionWord` under query-size bounds `hboundInv` and `hboundSig`
to `HashAndSign.detCommitmentBindingReduction` for `toBoundedTyped sys n bound`. -/
theorem eval_detCommitmentBindingReductionWord_eq
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    ProbComp.eval (detCommitmentBindingReductionWord sys com A n ck) =
      ProbComp.eval (detCommitmentBindingReduction (com n ck)
        (toBoundedTyped sys n bound) (detTypedAdversary sys bound A n ck) ()) := by
  let tLen := sys.targetLen n
  let repInv : List (List Bool × Option (List Bool)) →
      List (BitString tLen × Option (BoundedWord bound)) :=
    List.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)
  dsimp only [detCommitmentBindingReductionWord, detCommitmentBindingReduction]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  rw [ProbOracleComp.eval_runState]
  trans ((ProbOracleComp.runWith (detOuterInv sys n bound sk)
      (detBindingProg (com n ck) (toBoundedTyped sys n bound) pk
        (detTypedAdversary sys bound A n ck)) []).bind
    fun a => PMF.pure (romFindBindingCollision (com n ck) a.1))
  swap
  · refine congr (congrArg PMF.bind ?_) rfl
    refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
    funext y invCache
    cases hlu : invCache.lookup y <;>
      simp only [detOuterInv, hlu, pmf_norm, ← PMF.bind_pure_comp]
  dsimp only [detBindingProg, detTypedAdversary, detBindingHandlerWord]
  simp only [runWith_norm, pmf_norm]
  let midStep q (st : (_ × _) × _) :=
    PMF.map (fun p => (p.1.1, p.1.2, p.2))
      (ProbOracleComp.runWith (detOuterInv sys n bound sk)
        ((detBindingProgHandler (com n ck) (toBoundedTyped sys n bound) pk q).run st.1) st.2)
  refine bindingReductionWord_bisim (rhsOuter := midStep) (getAcc₂ := fun s => s.1.2)
    wordTagEmbed parseWordTag?_iff_wordTagEmbed (fun c => repInv c.2)
    (fun good acc e => ((good, acc), e)) rfl
    (fun c => WordRoCacheInv tLen c.1 ∧ WordInvCacheInv tLen bound c.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h.1)
    (fun _ _ hc hro => ⟨hro, hc.2⟩) (hboundSig pk sk hkeys) rfl
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    (fun sr => Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig)
    (fun good acc' inv req =>
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
          (req.signedMessage Prod.mk) good)).bind fun yg =>
        (detOuterInv sys n bound sk yg.1 inv).map fun xi =>
          (some xi.1, ((yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
            clipPreimageWord bound (decodePreimageWord sigWord)) req]), xi.2)))
    (fun mr good acc' inv => by
      simp only [midStep, detBindingProgHandler, StateT.run, runWith_norm, pmf_norm,
        ← PMF.bind_pure_comp])
    (fun ir good acc' inv => by
      dsimp only [midStep, detBindingProgHandler, StateT.run]
      split_ifs <;> simp [runWith_norm, pmf_norm, mapWordRequestSig,
        Conservation.Request.signedMessage, ← PMF.bind_pure_comp, tLen])
    (fun sr good acc' inv => by
      dsimp only [midStep, detBindingProgHandler, StateT.run, mapWordRequestSig]
      split_ifs
      · simp only [runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
        split_ifs <;> simp [runWith_norm, pmf_norm, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, tLen]
      · simp [runWith_norm, pmf_norm])
    (fun sr => by simp only [detVerifyQuery, Credit.target]; grind)
    (fun sr y hy hsig => by
      rw [detVerifyCheck, toBoundedTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy,
        clipPreimageWord_decodePreimageWord_eq hsig])
    (fun ⟨ro0, inv0⟩ acc0 req ⟨hro0, hinv0⟩ => by
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [detBindingSignWord] with
          ⟨⟨yW, ro'⟩, hroSupp, ⟨xOpt, inv'⟩, hinvSupp, _, rfl⟩
        rcases lookupOrSampleWord_support_eq hro0 hroSupp with ⟨hyW, hroInv'⟩
        exact ⟨hroInv', (lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0
          hyW).2 xOpt inv' hinvSupp |>.2⟩⟩
      simp only [detBindingSignWord, pmf_norm]
      refine bind_lookupOrSampleWord_congr_of_parse wordTagEmbed parseWordTag?_iff_wordTagEmbed
        (parseWordTag?_wordTag _ _) hro0 fun yW ro' _ hyLen _ hbad => ?_
      have hStep := lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0 hyLen
      rw [← hStep.1, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvSupp => ?_
      have hxBd := (hStep.2 xOpt inv' hinvSupp).1
      dsimp only [tLen] at hbad ⊢
      simp only [Function.comp_def, Option.map_some, clipPreimageWord_map_val_eq bound hxBd,
        filterBadWordCache, hbad, filterGoodWordCache, repInv, tLen, List.map_append,
        List.map_cons, List.map_nil])

private noncomputable def wordDetBindingProgSign (tLen : ℕ)
    (roCache : List (List Bool × List Bool)) (accepted : List WordConservationRequest)
    (req : WordConservationRequest) :
    ProbOracleComp (fun _ : BitString tLen => Option (List Bool))
      (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) := do
  let target := AnonymousToken.Conservation.Request.signedMessage Prod.mk req
  let (y, roCache') ← ProbOracleComp.sample
    (lookupOrSampleWord tLen (AnonymousToken.Conservation.wordTag target.1 target.2) roCache)
  let x ← ProbOracleComp.query (spec := fun _ : BitString tLen => Option (List Bool))
    (BitString.ofList tLen y)
  return (encSilentOption encBits (some (encSilentOption encBits x)),
    (roCache', accepted ++ [req]))

private noncomputable def wordDetBindingProgHandler
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool) :
    (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × List WordConservationRequest)
        (ProbOracleComp (fun _ : BitString (sys.targetLen n) => Option (List Bool)))
        (List Bool)
  | (true, w) => fun (roCache, accepted) => do
      let (y, roCache') ← ProbOracleComp.sample (lookupOrSampleWord (sys.targetLen n) w roCache)
      return (y, (roCache', accepted))
  | (false, w) => fun (roCache, accepted) =>
      match AnonymousToken.Conservation.wordRequestDecoder.decode w with
      | .issue ir =>
        if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          wordDetBindingProgSign (sys.targetLen n) roCache accepted (.issue ir)
        else
          return (encSilentOption encBits none, (roCache, accepted))
      | .spend sr =>
        if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
          let m₁ := AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
            sr.inputNote sr.oldOpening
          let (y₁, roCache₁) ← ProbOracleComp.sample
            (lookupOrSampleWord (sys.targetLen n) m₁ roCache)
          if sys.wordCheck n pk y₁ (decodePreimageWord sr.signature) then
            wordDetBindingProgSign (sys.targetLen n) roCache₁ accepted (.spend sr)
          else
            return (encSilentOption encBits none, (roCache₁, accepted))
        else
          return (encSilentOption encBits none, (roCache, accepted))

private noncomputable def wordDetBindingProg
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool) (A : WordROMExtractedAdversary) :
    ProbOracleComp (fun _ : BitString (sys.targetLen n) => Option (List Bool))
      (List WordConservationRequest) := do
  let (_, _, accepted) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (wordDetBindingProgHandler sys com n ck pk))
    (A n (AnonymousToken.encWordPair (pk, ck)))).run ([], [])
  return accepted

private noncomputable def evalWordBindingStep {Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (signStep : Cache → List WordConservationRequest → WordConservationRequest →
      PMF (List Bool × (Cache × List WordConservationRequest)))
    (n : ℕ) (ck pk : List Bool) (q : Bool × List Bool)
    (st : Cache × List WordConservationRequest) :
    PMF (List Bool × (Cache × List WordConservationRequest)) :=
  let (cache, accepted) := st
  if q.1 then
    (ProbComp.eval (lookupOrSampleWord (sys.targetLen n) q.2 (getRo cache))).map fun yr =>
      (yr.1, (setRo cache yr.2, accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode q.2 with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
        signStep cache accepted (.issue ir)
      else
        PMF.pure (encSilentOption encBits none, (cache, accepted))
    | .spend sr =>
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
            sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then
        let m₁ := AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
          sr.inputNote sr.oldOpening
        (ProbComp.eval (lookupOrSampleWord (sys.targetLen n)
            (verifyQuery n pk m₁ sr.signature) (getRo cache))).bind fun yr₁ =>
          if verifyCheck n pk m₁ sr.signature yr₁.1 then
            signStep (setRo cache yr₁.2) accepted (.spend sr)
          else
            PMF.pure (encSilentOption encBits none, (setRo cache yr₁.2, accepted))
      else
        PMF.pure (encSilentOption encBits none, (cache, accepted))

private theorem evalWordBindingStep_preserves_roInv {Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (signStep : Cache → List WordConservationRequest → WordConservationRequest →
      PMF (List Bool × (Cache × List WordConservationRequest)))
    (n : ℕ) (ck pk : List Bool)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hSignInv : ∀ c acc req, WordRoCacheInv (sys.targetLen n) (getRo c) →
      ∀ a s', (a, s') ∈ (signStep c acc req).support →
        WordRoCacheInv (sys.targetLen n) (getRo s'.1))
    {q : Bool × List Bool} {st : Cache × List WordConservationRequest}
    (hro : WordRoCacheInv (sys.targetLen n) (getRo st.1))
    {a : List Bool} {s' : Cache × List WordConservationRequest}
    (hs' : (a, s') ∈ (evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck signStep
      n ck pk q st).support) :
    WordRoCacheInv (sys.targetLen n) (getRo s'.1) := by
  rcases q with ⟨isHash, w⟩
  rcases st with ⟨c, acc⟩
  cases isHash
  · cases hdec : Conservation.wordRequestDecoder.decode w <;>
      supp_cases hs' [evalWordBindingStep, hdec]
    · exact hSignInv c acc (.issue _) hro _ _ ‹_›
    · exact hro
    · exact hSignInv (setRo c _) acc (.spend _)
        (by rw [hGetSet]; exact (lookupOrSampleWord_support_eq hro ‹_›).2) _ _ ‹_›
    · rw [hGetSet]
      exact (lookupOrSampleWord_support_eq hro ‹_›).2
    · exact hro
  · supp_cases hs' [evalWordBindingStep] with ⟨⟨y, ro'⟩, hy, _, rfl⟩
    rw [hGetSet]
    exact (lookupOrSampleWord_support_eq hro hy).2

private theorem evalWordBindingStep_congr_sign {Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sign₁ sign₂ : Cache → List WordConservationRequest → WordConservationRequest →
      PMF (List Bool × (Cache × List WordConservationRequest)))
    (n : ℕ) (ck pk : List Bool)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hSign : ∀ c acc req, WordRoCacheInv (sys.targetLen n) (getRo c) →
      sign₁ c acc req = sign₂ c acc req)
    {q : Bool × List Bool} {st : Cache × List WordConservationRequest}
    (hro : WordRoCacheInv (sys.targetLen n) (getRo st.1)) :
    evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck sign₁ n ck pk q st =
      evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck sign₂ n ck pk q st := by
  rcases q with ⟨isHash, w⟩
  rcases st with ⟨c, acc⟩
  cases isHash
  · dsimp only [evalWordBindingStep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases Conservation.wordRequestDecoder.decode w <;> dsimp only
    · split_ifs
      · exact hSign c acc (.issue _) hro
      · rfl
    · split_ifs
      · refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ hy₁ => ?_
        split_ifs
        · exact hSign (setRo c ro₁) acc (.spend _)
            (by rw [hGetSet]; exact (lookupOrSampleWord_support_eq hro hy₁).2)
        · rfl
      · rfl
  · rfl

private theorem eval_bindingHandlerWordOf_eq_step {Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (caller : BindingCaller) (q : Bool × List Bool)
    (st : Cache × List WordConservationRequest) :
    ProbComp.eval
        (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord caller q st) =
      evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck
        (fun c acc req => ProbComp.eval (signWord caller c acc req))
        caller.1.1 caller.1.2 caller.2.1 q st := by
  rcases caller with ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩
  rcases q with ⟨isHash, w⟩
  rcases st with ⟨c, acc⟩
  cases isHash
  · dsimp only [bindingHandlerWordOf, evalWordBindingStep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases Conservation.wordRequestDecoder.decode w <;> dsimp only
    · split_ifs <;> simp [pmf_norm]
    · split_ifs
      · simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
        dsimp only
        split_ifs <;> simp [pmf_norm]
      · simp [pmf_norm]
  · simp [bindingHandlerWordOf, evalWordBindingStep, pmf_norm]

private noncomputable def wordDetBindingStepSign {Extra : Type}
    (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (invH : BitString (sys.targetLen n) → StateT Extra PMF (Option (List Bool)))
    (st : List (List Bool × List Bool) × Extra) (acc : List WordConservationRequest)
    (req : WordConservationRequest) :
    PMF (List Bool × ((List (List Bool × List Bool) × Extra) × List WordConservationRequest)) :=
  let target := AnonymousToken.Conservation.Request.signedMessage Prod.mk req
  (ProbComp.eval (lookupOrSampleWord (sys.targetLen n)
    (AnonymousToken.Conservation.wordTag target.1 target.2) st.1)).bind fun yr =>
    (invH (BitString.ofList (sys.targetLen n) yr.1) st.2).map fun p =>
      (encSilentOption encBits (some (encSilentOption encBits p.1)), ((yr.2, p.2), acc ++ [req]))

private theorem eval_wordDetBindingProgHandler_eq_step {Extra : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool)
    (invH : BitString (sys.targetLen n) → StateT Extra PMF (Option (List Bool)))
    (q : Bool × List Bool)
    (st : (List (List Bool × List Bool) × List WordConservationRequest) × Extra) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) invH)
        ((wordDetBindingProgHandler sys com n ck pk q).run st.1)).run st.2).map
        (fun x => (x.1.1, ((x.1.2.1, x.2), x.1.2.2))) =
      evalWordBindingStep sys com Prod.fst (fun st ro => (ro, st.2))
        detVerifyQuery (detVerifyCheck sys) (wordDetBindingStepSign sys n invH)
        n ck pk q ((st.1.1, st.2), st.1.2) := by
  rcases st with ⟨⟨roCache, acc⟩, inv⟩
  rcases q with ⟨isHash, w⟩
  rw [show (wordDetBindingProgHandler sys com n ck pk (isHash, w)).run (roCache, acc) =
    wordDetBindingProgHandler sys com n ck pk (isHash, w) (roCache, acc) from rfl]
  cases isHash <;>
    dsimp only [wordDetBindingProgHandler, wordDetBindingProgSign, evalWordBindingStep,
      wordDetBindingStepSign, detVerifyQuery, detVerifyCheck]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Conservation.wordRequestDecoder.decode w <;> dsimp only
    · split_ifs <;>
        simp only [interp_norm, pmf_norm, Conservation.Request.signedMessage, ← PMF.bind_pure_comp]
      rfl
    · split_ifs
      · simp only [interp_norm, pmf_norm, Credit.target]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
        dsimp only
        split_ifs with hchk <;>
          simp only [hchk, Bool.false_eq_true, ↓reduceIte, interp_norm, pmf_norm,
            Conservation.Request.signedMessage, ← PMF.bind_pure_comp]
        rfl
      · simp only [interp_norm, pmf_norm]
  · simp only [↓reduceIte, interp_norm, pmf_norm, ← PMF.bind_pure_comp]

private theorem eval_wordDetBindingProg_eq_runWith_step {Extra : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck pk : List Bool)
    (invH : BitString (sys.targetLen n) → StateT Extra PMF (Option (List Bool)))
    (A : WordROMExtractedAdversary) (e₀ : Extra) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) invH)
        (wordDetBindingProg sys com n ck pk A)).run e₀).map Prod.fst =
      (ProbOracleComp.runWith
        (evalWordBindingStep sys com Prod.fst (fun st ro => (ro, st.2))
          detVerifyQuery (detVerifyCheck sys) (wordDetBindingStepSign sys n invH) n ck pk)
        (A n (AnonymousToken.encWordPair (pk, ck))) (([], e₀), [])).map fun r => r.2.2 := by
  let jointHandler (q : Bool × List Bool)
      (st : (List (List Bool × List Bool) × List WordConservationRequest) × Extra) :=
    ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        invH) ((wordDetBindingProgHandler sys com n ck pk q).run st.1)).run st.2).map
      fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
  simp only [wordDetBindingProg, interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm,
    PMF.map_bind]
  refine (PMF.bind_pure_comp _ _).trans ?_
  rw [congrArg (PMF.map fun x => x.1.2.2) (ProbOracleComp.run_interpret_run_interpret
      (wordDetBindingProgHandler sys com n ck pk) invH (A n (encWordPair (pk, ck)))
      ([], []) e₀), PMF.map_comp, ← ProbOracleComp.runWith_eq_run_interpret]
  have hMap := ProbOracleComp.runWith_map_state
    (oracle := jointHandler)
    (oracle' := evalWordBindingStep sys com Prod.fst (fun st ro => (ro, st.2))
      detVerifyQuery (detVerifyCheck sys) (wordDetBindingStepSign sys n invH) n ck pk)
    (represent := fun ((roCache, acc), invCache) => ((roCache, invCache), acc))
    (fun q st => by
      simpa only [jointHandler, PMF.map_comp, Function.comp_def] using
        eval_wordDetBindingProgHandler_eq_step sys com n ck pk invH q st)
    (A n (encWordPair (pk, ck))) (([], []), e₀)
  exact (congrArg (PMF.map fun r => r.2.2) hMap).symm.trans
    (by simp only [PMF.map_comp, Function.comp_def]; rfl) |>.symm

private theorem eval_runWith_evalWordBindingStep_eq_issuer {SK Cache : Type}
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ)
    (scheme : Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (BitString (sys.targetLen n)))
    (keys : List Bool × SK)
    (getRo : Cache → List (List Bool × List Bool))
    (setRo : Cache → List (List Bool × List Bool) → Cache)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (signStep : Cache → List WordConservationRequest → WordConservationRequest →
      PMF (List Bool × (Cache × List WordConservationRequest)))
    (A : WordROMExtractedAdversary) (ck : List Bool) (c₀ : Cache)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hc₀ : getRo c₀ = [])
    (hVerify : ∀ m sig, scheme.verify keys.1 m sig = (do
      let y ← OracleComp.query (verifyQuery n keys.1 m sig)
      pure (verifyCheck n keys.1 m sig (encBitString (sys.targetLen n) y))))
    (hSign : ∀ c acc req, WordRoCacheInv (sys.targetLen n) (getRo c) →
      (signStep c acc req).map
          (fun x => (x.1, (mapRoCache (sys.targetLen n) (getRo x.2.1), x.2.2))) =
        (((pairROMScheme scheme AnonymousToken.Conservation.wordTag).signCoins
            keys.2 (req.signedMessage Prod.mk)).bind fun coins =>
          (OracleComp.interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
            ((pairROMScheme scheme AnonymousToken.Conservation.wordTag).sign
              keys.2 (req.signedMessage Prod.mk) coins)).run
              (mapRoCache (sys.targetLen n) (getRo c)) >>= fun p =>
            PMF.pure (encSilentOption encBits (some p.1), (p.2, acc ++ [req]))) ∧
      ∀ a s', (a, s') ∈ (signStep c acc req).support →
        WordRoCacheInv (sys.targetLen n) (getRo s'.1)) :
    (ProbOracleComp.runWith
        (romExtractedIssuerHandler (com n ck)
          (pairROMScheme scheme AnonymousToken.Conservation.wordTag) keys)
        (A.toTyped (encBitString (sys.targetLen n)) n ck keys.1) ([], [])).map
        (fun res => res.2.2) =
      (ProbOracleComp.runWith
          (evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck signStep n ck keys.1)
          (A n (AnonymousToken.encWordPair (keys.1, ck))) (c₀, [])).map (fun res => res.2.2) := by
  let tLen := sys.targetLen n
  let lhsOuter := romExtractedIssuerHandler (com n ck)
    (pairROMScheme scheme AnonymousToken.Conservation.wordTag) keys
  rw [eval_runWith_toTyped (encBitString tLen) A n ck keys.1 lhsOuter ([], [])]
  have hMap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := evalWordBindingStep sys com getRo setRo verifyQuery verifyCheck signStep
      n ck keys.1)
    (oracle' := fun q st => match q with
      | (true, w) => (lhsOuter (Sum.inr w) st).map fun yd => (encBitString tLen yd.1, yd.2)
      | (false, w) => (lhsOuter (Sum.inl (Conservation.wordRequestDecoder.decode w)) st).map
          fun rs => (encSilentOption encBits rs.1, rs.2))
    (represent := fun (c, acc) => (mapRoCache tLen (getRo c), acc))
    (invariant := fun (c, _) => WordRoCacheInv tLen (getRo c))
    (fun q st hro a s' hs' => evalWordBindingStep_preserves_roInv sys com getRo setRo
      verifyQuery verifyCheck signStep n ck keys.1 hGetSet
      (fun c acc req hc => (hSign c acc req hc).2) hro hs')
    (fun ⟨isHash, w⟩ ⟨c, acc⟩ hro => by
      cases isHash
      · dsimp only [evalWordBindingStep, lhsOuter, romExtractedIssuerHandler]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases Conservation.wordRequestDecoder.decode w with
        | issue ir =>
          dsimp only
          split_ifs
          · simpa only [pmf_norm, Conservation.Request.signedMessage] using
              (hSign c acc (.issue ir) hro).1
          · simp [runWith_norm, pmf_norm]
        | spend sr =>
          dsimp only
          split_ifs
          · simp only [pairROMScheme, hVerify, interp_norm, pmf_norm, Credit.target]
            refine bind_lookupOrSampleWord_mapRoCache hro fun y₁ ro₁ _ hy₁Len hro₁ => ?_
            dsimp only
            rw [encBitString_apply, BitString.ofFn_ofList hy₁Len]
            split_ifs with hchk
            · simpa only [hchk, ↓reduceIte, pairROMScheme, pmf_norm, hGetSet,
                Conservation.Request.signedMessage] using
                (hSign (setRo c ro₁) acc (.spend sr) (by rw [hGetSet]; exact hro₁)).1
            · simp [hchk, hGetSet, pmf_norm]
          · simp [runWith_norm, pmf_norm]
      · dsimp only [evalWordBindingStep, lhsOuter, romExtractedIssuerHandler]
        simp only [↓reduceIte, runWith_norm, pmf_norm]
        refine bind_lookupOrSampleWord_mapRoCache hro fun y ro' _ hyLen _ => ?_
        simp only [encBitString_apply, BitString.ofFn_ofList hyLen, hGetSet, Function.comp_def])
    (A n (encWordPair (keys.1, ck))) (c₀, []) (by dsimp only; rw [hc₀]; intro _ h; cases h)
  have hMapAcc := congrArg (PMF.map fun r => r.2.2) hMap
  simp only [PMF.map_comp, Function.comp_def, hc₀, mapRoCache, List.map_nil] at hMapAcc
  exact hMapAcc.symm

private theorem eval_wordDetBindingProg_eq_wordDetScheme
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck pk sk : List Bool)
    (tbl : BitString (sys.targetLen n) → Option (BoundedWord (sysInvBound sys n))) :
    (ProbOracleComp.runWith
        (romExtractedIssuerHandler (com n ck)
          (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
          (pk, sk, fun w => (tbl (BitString.ofList (sys.targetLen n) w)).map Subtype.val))
        (A.toTyped (encBitString (sys.targetLen n)) n ck pk) ([], [])).map (fun res => res.2.2) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure ((tbl y).map Subtype.val))
        (wordDetBindingProg sys com n ck pk A) := by
  let tLen := sys.targetLen n
  let invH : BitString tLen → StateT PUnit PMF (Option (List Bool)) :=
    fun y => StateT.lift (PMF.pure ((tbl y).map Subtype.val))
  have hStepEq := eval_runWith_evalWordBindingStep_eq_issuer sys com n (wordDetScheme sys n)
    (pk, sk, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val)
    Prod.fst (fun st ro => (ro, st.2)) detVerifyQuery (detVerifyCheck sys)
    (wordDetBindingStepSign sys n invH)
    A ck ([], PUnit.unit) (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun ⟨ro, inv⟩ acc req hro => ⟨by
      simp only [wordDetBindingStepSign, invH, StateT.lift, pairROMScheme, wordDetScheme,
        interp_norm, runWith_norm, pmf_norm, Conservation.Request.signedMessage]
      refine bind_lookupOrSampleWord_mapRoCache hro fun y ro' _ hyLen _ => ?_
      rw [encBitString_apply, BitString.ofFn_ofList hyLen],
      fun _ _ hs' => by
        supp_cases hs' [wordDetBindingStepSign, invH, StateT.lift] with ⟨⟨y, ro'⟩, hy, _, rfl⟩
        exact (lookupOrSampleWord_support_eq hro hy).2⟩)
  have hLift : OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure ((tbl y).map Subtype.val))
      (wordDetBindingProg sys com n ck pk A) =
      ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) invH)
          (wordDetBindingProg sys com n ck pk A)).run PUnit.unit).map Prod.fst := by
    rw [show OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) invH =
        fun q => StateT.lift (OracleComp.sumHandler ProbComp.unifOracle
          (fun y => PMF.pure ((tbl y).map Subtype.val)) q) from by funext q; cases q <;> rfl,
      OracleComp.run_interpret_lift, PMF.monad_map_eq_map, PMF.map_comp,
      show (Prod.fst ∘ fun a : List WordConservationRequest => (a, PUnit.unit)) = id from rfl,
      PMF.map_id]
  rw [hLift, eval_wordDetBindingProg_eq_runWith_step, ← hStepEq]

private theorem eval_wordDetBindingProg_eq_detBindingHandlerWord
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck pk sk : List Bool) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (fun y : BitString (sys.targetLen n) =>
            memoize (fun yWord => ProbComp.eval (sys.invert n sk yWord))
              (encBitString (sys.targetLen n) y)))
        (wordDetBindingProg sys com n ck pk A)).run []).map Prod.fst =
      (ProbComp.eval ((A n (AnonymousToken.encWordPair (pk, ck))).runState
        (detBindingHandlerWord sys com ((n, ck), (pk, sk))) (([], []), []))).map
        fun res => res.2.2 := by
  let tLen := sys.targetLen n
  let invOracle : BitString tLen →
      StateT (List (List Bool × Option (List Bool))) PMF (Option (List Bool)) :=
    fun y => memoize (fun yWord => ProbComp.eval (sys.invert n sk yWord)) (encBitString tLen y)
  have hState := ProbOracleComp.eval_runState (A n (AnonymousToken.encWordPair (pk, ck)))
    (detBindingHandlerWord sys com ((n, ck), (pk, sk))) (([], []), [])
  dsimp only [StateT.run] at hState
  rw [eval_wordDetBindingProg_eq_runWith_step, hState]
  have hMap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := evalWordBindingStep sys com Prod.fst (fun st ro => (ro, st.2))
      detVerifyQuery (detVerifyCheck sys) (wordDetBindingStepSign sys n invOracle) n ck pk)
    (oracle' := fun q st =>
      ProbComp.eval (detBindingHandlerWord sys com ((n, ck), (pk, sk)) q st))
    (represent := id) (invariant := fun ((roCache, _), _) => WordRoCacheInv tLen roCache)
    (fun q st hro a s' hs' => evalWordBindingStep_preserves_roInv sys com Prod.fst
      (fun st ro => (ro, st.2)) _ _ (wordDetBindingStepSign sys n invOracle) n ck pk
      (fun _ _ => rfl) (fun ⟨ro, inv⟩ acc req hc _ _ hsp => by
        supp_cases hsp [wordDetBindingStepSign] with ⟨⟨y, ro'⟩, hy, _, _, _, rfl⟩
        exact (lookupOrSampleWord_support_eq hc hy).2)
      hro hs')
    (fun q ⟨⟨roCache, invCache⟩, acc⟩ hro => by
      rw [show (fun x : List Bool × _ => (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl,
        PMF.map_id, detBindingHandlerWord, eval_bindingHandlerWordOf_eq_step]
      refine evalWordBindingStep_congr_sign sys com Prod.fst (fun st ro => (ro, st.2)) _ _
        (wordDetBindingStepSign sys n invOracle) (fun (ro, inv) acc req => ProbComp.eval
          (detBindingSignWord sys n sk ro inv acc req)) n ck pk (fun _ _ => rfl)
        (fun ⟨ro, inv⟩ acc req hc => by
          simp only [wordDetBindingStepSign, invOracle, detBindingSignWord, pmf_norm,
            Conservation.Request.signedMessage]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
          have henc : encBitString tLen (BitString.ofList (sys.targetLen n) y) = y := by
            rw [encBitString_apply, BitString.ofFn_ofList (lookupOrSampleWord_support_eq hc hy).1]
          simp only [henc, lazyInvertWord, ProbComp.eval_memoize, pmf_norm, ← PMF.bind_pure_comp])
        hro)
    (A n (encWordPair (pk, ck))) (([], []), []) (fun _ h => by cases h)
  simpa only [PMF.map_comp, Function.comp_def, id_eq] using congrArg (PMF.map fun r => r.2.2) hMap

private def saltedWordTagEmbed (sLen : ℕ) : ((List Bool × ℕ) × BitString sLen) ↪ List Bool :=
  ⟨fun p => encProd encBits encBits
      (AnonymousToken.Conservation.wordTag p.1.1 p.1.2, encBitString sLen p.2),
    fun _ _ h => by
      rcases Prod.ext_iff.mp ((encProd encBits encBits).injective h) with ⟨hTag, hSalt⟩
      exact Prod.ext (AnonymousToken.Conservation.wordTag_injective hTag)
        ((encBitString sLen).injective hSalt)⟩

private theorem parseSaltedTagQuery?_iff_saltedWordTagEmbed (sLen : ℕ) (w : List Bool)
    (q : (List Bool × ℕ) × BitString sLen) :
    parseSaltedTagQuery? sLen w = some q ↔ w = saltedWordTagEmbed sLen q :=
  parseSaltedTagQuery?_eq_some_iff sLen w q.1.1 q.1.2 q.2

private theorem parseSaltedTagQuery?_wordTag_encBitString (sLen : ℕ) (c : List Bool) (r : ℕ)
    (s : BitString sLen) :
    parseSaltedTagQuery? sLen
      (encProd encBits encBits (AnonymousToken.Conservation.wordTag c r, encBitString sLen s)) =
      some ((c, r), s) :=
  (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen _ _).mpr rfl

private theorem encBitString_decodeSaltedSig_fst (sLen : ℕ) (sig : List Bool) :
    encBitString sLen (decodeSaltedSig sLen sig).1 = (parseSaltedSigWord sLen sig).1 := by
  rw [decodeSaltedSig_eq_parse]
  simpa only [encBitString_apply] using BitString.ofFn_ofList (parseSaltedSigWord_length sLen sig)

private theorem clipPreimageWord_decodeSaltedSig_eq (sLen bound : ℕ) {sig : List Bool}
    (hbound : sig.length ≤ bound) :
    (clipPreimageWord bound (decodeSaltedSig sLen sig).2).map Subtype.val =
      (decodeSaltedSig sLen sig).2 := by
  apply clipPreimageWord_map_val_eq
  intro s hs
  exact (decodeSaltedSig_snd_length_le sLen sig hs).trans hbound

/-- Relates `saltedCommitmentBindingReductionWord` under query-size bounds `hboundInv` and
`hboundSig` to `HashAndSign.saltedCommitmentBindingReduction` for `toBoundedTyped sys n bound`. -/
theorem eval_saltedCommitmentBindingReductionWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    ProbComp.eval (saltedCommitmentBindingReductionWord sys saltLen com A n ck) =
      ProbComp.eval (saltedCommitmentBindingReduction (com n ck)
        (toBoundedTyped sys n bound) (saltedTypedAdversary sys saltLen bound A n ck) ()) := by
  let tLen := sys.targetLen n
  let sLen := saltLen n
  dsimp only [saltedCommitmentBindingReductionWord, saltedCommitmentBindingReduction]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  rw [ProbOracleComp.eval_runState]
  dsimp only [saltedTypedAdversary, saltedBindingHandlerWord]
  refine bindingReductionWord_bisim (getAcc₂ := Prod.snd) (saltedWordTagEmbed sLen)
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) (fun _ => ())
    (fun good acc _ => (good, acc)) rfl (WordRoCacheInv tLen) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ h => h) (hboundSig pk sk hkeys) rfl
    (fun _ h => by cases h)
    (fun sr => (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening,
      (decodeSaltedSig sLen sr.signature).1))
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig.2)
    (fun good acc' _ req =>
      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
        (ProbComp.eval (lookupOrSampleTarget (req.signedMessage Prod.mk, s) good)).bind fun yg =>
          (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yg.1)).map fun xOpt =>
            (some (s, xOpt), (yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
              ((decodeSaltedSig sLen sigWord).1,
                clipPreimageWord bound (decodeSaltedSig sLen sigWord).2)) req])))
    (fun mr good acc' _ => by
      simp only [saltedBindingHandler, pmf_norm, ← PMF.bind_pure_comp])
    (fun ir good acc' _ => by
      dsimp only [saltedBindingHandler]
      split_ifs <;> simp [pmf_norm, ProbComp.eval_uniform, mapWordRequestSig,
        Conservation.Request.signedMessage, ← PMF.bind_pure_comp, sLen])
    (fun sr good acc' _ => by
      dsimp only [saltedBindingHandler, mapWordRequestSig]
      split_ifs
      · simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
        split_ifs <;> simp [pmf_norm, ProbComp.eval_uniform, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, sLen]
      · simp [pmf_norm])
    (fun sr => by
      dsimp only [saltedVerifyQuery, Credit.target]
      rw [← encBitString_decodeSaltedSig_fst sLen sr.signature,
        parseSaltedTagQuery?_wordTag_encBitString])
    (fun sr y hy hsig => by
      rw [saltedVerifyCheck, toBoundedTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy]
      exact congrArg (sys.wordCheck n pk y)
        (clipPreimageWord_decodeSaltedSig_eq sLen bound hsig).symm)
    (fun ro0 acc0 req hro0 => by
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [saltedBindingSignWord] with ⟨r, _, ⟨y, ro'⟩, hy, xOpt, _, _, rfl⟩
        exact (lookupOrSampleWord_support_eq hro0 hy).2⟩
      simp only [saltedBindingSignWord, pmf_norm, BitString.eval_sampleList, BitString.uniformList]
      refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      refine bind_lookupOrSampleWord_congr_of_parse (saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_wordTag_encBitString sLen
          (req.signedMessage Prod.mk).1 (req.signedMessage Prod.mk).2 s)
        hro0 fun y ro' _ hyLen _ hbad => ?_
      have hyEq : encBitString (sys.targetLen n) (BitString.ofList tLen y) = y := by
        simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
      simp only [toBoundedTyped, pmf_norm, hyEq, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
      have hclip : (clipPreimageWord bound xOpt).map Subtype.val = xOpt :=
        clipPreimageWord_map_val_eq bound fun pre hpre =>
          (sysInvBound_spec sys n hkeys (BitString.ofList tLen y)
            (hyEq.symm ▸ hpre ▸ hxOpt)).trans hboundInv
      dsimp only [id_eq, sLen, tLen] at hbad ⊢
      simp only [Option.map_some, encBitString_apply, hclip, filterBadWordCache, hbad,
        filterGoodWordCache, List.map_append, List.map_cons, List.map_nil])

private theorem eval_saltedBindingSignWord_map
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ)
    {pk sk : List Bool} (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (roCache : List (List Bool × List Bool)) (hro : WordRoCacheInv (sys.targetLen n) roCache)
    (accepted : List WordConservationRequest) (req : WordConservationRequest) :
    (ProbComp.eval (saltedBindingSignWord sys (saltLen n) n sk roCache accepted req)).map
        (fun x => (x.1, (mapRoCache (sys.targetLen n) x.2.1, x.2.2))) =
      ((pairROMScheme (wordSaltedScheme sys saltLen n)
          AnonymousToken.Conservation.wordTag).signCoins
          sk (req.signedMessage Prod.mk)).bind fun coins =>
        (OracleComp.interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
          ((pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag).sign
            sk (req.signedMessage Prod.mk) coins)).run (mapRoCache (sys.targetLen n) roCache) >>=
          fun p => PMF.pure (encSilentOption encBits (some p.1), (p.2, accepted ++ [req])) := by
  let tLen := sys.targetLen n
  let sLen := saltLen n
  simp only [saltedBindingSignWord, pairROMScheme, wordSaltedScheme, interp_norm, pmf_norm,
    BitString.eval_sampleList]
  rw [← BitString.uniformList_ofList sLen, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hrLen := BitString.length_of_mem_support_uniformList hr
  dsimp only [Function.comp_def]
  rw [show encBitString sLen (BitString.ofList sLen r) = r from by
    rw [encBitString_apply, BitString.ofFn_ofList hrLen]]
  rw [PMF.bind_comm (wordInvTable sys n sk), ← eval_lookupOrSampleWord_mapRoCache, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
  have hyLen := (lookupOrSampleWord_support_eq hro hy).1
  dsimp only [Function.comp_def]
  let F : BitString tLen → PMF (Option (BoundedWord (sysInvBound sys n))) := fun y =>
    (ProbComp.eval (sys.invert n sk (encBitString tLen y))).map
      (clipPreimageWord (sysInvBound sys n))
  have hpi : (PMF.pi F).map (fun tbl => (tbl (BitString.ofList tLen y)).map Subtype.val) =
      ProbComp.eval (sys.invert n sk y) := by
    rw [show (fun tbl : ∀ y, Option (BoundedWord (sysInvBound sys n)) =>
        (tbl (BitString.ofList tLen y)).map Subtype.val) =
        Option.map Subtype.val ∘ (fun tbl => tbl (BitString.ofList tLen y)) from rfl,
      ← PMF.map_comp, PMF.pi_map_eval]
    simpa only [F, tLen, encBitString_apply, BitString.ofFn_ofList hyLen] using
      eval_invert_clip_map_val sys n hkeys (BitString.ofList tLen y)
  dsimp only [wordInvTable]
  change _ = ((PMF.pi F).map fun tbl y => (tbl y).map Subtype.val).bind _
  rw [PMF.bind_map, ← hpi, PMF.bind_map]
  rfl

private theorem eval_runWith_saltedBindingHandlerWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) :
    (ProbOracleComp.runWith
        (romExtractedIssuerHandler (com n ck)
          (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag)
          (pk, sk))
        (A.toTyped (encBitString (sys.targetLen n)) n ck pk) ([], [])).map (fun res => res.2.2) =
      (ProbComp.eval ((A n (AnonymousToken.encWordPair (pk, ck))).runState
        (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk))) ([], []))).map
        fun res => res.2.2 := by
  rw [show ProbComp.eval ((A n (AnonymousToken.encWordPair (pk, ck))).runState
        (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk))) ([], [])) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval
        (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk)) q st))
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], []) from
      ProbOracleComp.eval_runState _ _ _,
    show (fun q st => ProbComp.eval
      (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk)) q st)) =
      evalWordBindingStep sys com id (fun _ ro => ro) (saltedVerifyQuery saltLen)
        (saltedVerifyCheck sys saltLen)
        (fun ro acc req => ProbComp.eval (saltedBindingSignWord sys (saltLen n) n sk ro acc req))
        n ck pk from funext fun q => funext fun st =>
      eval_bindingHandlerWordOf_eq_step sys com id (fun _ ro => ro)
        (saltedVerifyQuery saltLen) (saltedVerifyCheck sys saltLen)
        (fun caller ro acc req =>
          saltedBindingSignWord sys (saltLen caller.1.1) caller.1.1 caller.2.2 ro acc req)
        ((n, ck), (pk, sk)) q st]
  exact eval_runWith_evalWordBindingStep_eq_issuer sys com n (wordSaltedScheme sys saltLen n)
    (pk, sk) id (fun _ ro => ro) (saltedVerifyQuery saltLen) (saltedVerifyCheck sys saltLen)
    (fun ro acc req => ProbComp.eval (saltedBindingSignWord sys (saltLen n) n sk ro acc req))
    A ck [] (fun _ _ => rfl) rfl
    (fun m sig => by
      dsimp only [wordSaltedScheme, saltedVerifyQuery, saltedVerifyCheck, decodeSaltedSig]
      rw [encBitString_apply, BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) sig)])
    (fun ro acc req hro =>
      ⟨eval_saltedBindingSignWord_map sys saltLen n hkeys ro hro acc req,
        fun _ _ hs' => by
          supp_cases hs' [saltedBindingSignWord] with ⟨r, _, ⟨y, ro'⟩, hy, _, _, _, rfl⟩
          exact (lookupOrSampleWord_support_eq hro hy).2⟩)

private theorem isCollision_noteCollisionToPair (H : List Bool → List Bool → List Bool)
    (n : ℕ) (ck : List Bool)
    (col : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool))
    (hbind : (wordNoteComScheme H n ck).isBindingCollision () col = true) :
    Crypto.isCollision H (fun _ _ => true) n ck
      (AnonymousToken.Conservation.noteCollisionToPair col).1
      (AnonymousToken.Conservation.noteCollisionToPair col).2 = true := by
  simp only [wordNoteComScheme, Crypto.Commitment.Scheme.isBindingCollision,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  rcases hbind with ⟨⟨hne, hc0⟩, hc1⟩
  simp only [Crypto.isCollision, AnonymousToken.Conservation.noteCollisionToPair,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨fun heq => hne ?_, hc0.trans hc1.symm⟩
  have hinj := AnonymousToken.Conservation.encComInput.injective heq
  exact Prod.ext (congrArg AnonymousToken.Conservation.ComInput.nullifier hinj)
    (Prod.ext (congrArg AnonymousToken.Conservation.ComInput.context hinj)
      (congrArg AnonymousToken.Conservation.ComInput.credit hinj))

private theorem negligible_wordNoteComBinding_of_isPPT
    (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H)
    (red : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hredPPT : IsPPTOn AnonymousToken.encParamInput
      AnonymousToken.Conservation.encWordBindingCollision fun p => red p.1 p.2) :
    Negligible (fun n => Game.succProbability
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck)))) := by
  let collFinder : Crypto.CollisionFinder :=
    fun n ck => AnonymousToken.Conservation.noteCollisionToPair <$> red n ck
  refine negligible_of_le (hCR.negligible collFinder
      (hredPPT.map AnonymousToken.Conservation.computableInPolyTime_noteCollisionToPair).isPPT)
    fun n => ?_
  have hle :
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck))) true ≤
        (ProbComp.eval (Crypto.collisionGame H (fun _ _ => true) collFinder n)) true := by
    rw [Crypto.collisionGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ck _ => ?_
    simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme, collFinder, pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun col _ => ?_
    cases hcol : (wordNoteComScheme H n ck).isBindingCollision () col
    · simp only [wordNoteComScheme] at hcol
      simp [hcol]
    · rw [isCollision_noteCollisionToPair H n ck col hcol]
      simp only [wordNoteComScheme] at hcol
      simp [hcol]
  ennreal_to_nnreal [Game.succProbability] using hle

private theorem exists_wordPreimageOptBound (sys : WordTrapdoorPreimageSystem) :
    ∃ optBound : ℕ → ℕ,
      ComputableInPolyTime optBound encUnary encUnary ∧
      ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ y : BitString (sys.targetLen n),
          ∀ xOpt ∈ (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support,
            (encSilentOption encBits xOpt).length ≤ optBound n := by
  obtain ⟨keyBound, _, hkeyPoly, _, hkeyLen, _, _⟩ := sys.exists_bounds
  obtain ⟨ci, di, hinvLen⟩ := sys.invert_ppt.length_le
  let inBound : ℕ → ℕ := fun n => 2 * n + 1 + (2 * keyBound n + 1 + sys.targetLen n)
  let optBound : ℕ → ℕ := fun n => ci * (inBound n + 1) ^ di
  have htarget := sys.targetLen_poly
  refine ⟨optBound, by dsimp [optBound, inBound]; fun_prop, fun n keys hkeys y xOpt hxOpt => ?_⟩
  have hsk : keys.2.length ≤ keyBound n := (hkeyLen n keys hkeys).2
  have hin :
      (encProd encUnary (encProd encBits encBits)
        (n, keys.2, encBitString (sys.targetLen n) y)).length ≤ inBound n := by
    enc_len [encBitString_apply, List.length_ofFn, inBound]
  exact (hinvLen (n, keys.2, encBitString (sys.targetLen n) y) xOpt hxOpt).trans
    (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) di))

private theorem wordInvTable_support_length_le (sys : WordTrapdoorPreimageSystem)
    {optBound : ℕ → ℕ}
    (hoptLe : ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ y : BitString (sys.targetLen n),
        ∀ xOpt ∈ (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support,
          (encSilentOption encBits xOpt).length ≤ optBound n)
    {n : ℕ} {pk sk : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    {tbl : BitString (sys.targetLen n) → Option (List Bool)}
    (htbl : tbl ∈ (wordInvTable sys n sk).support) (y : BitString (sys.targetLen n)) :
    (encSilentOption encBits (tbl y)).length ≤ optBound n := by
  supp_cases htbl [wordInvTable] with ⟨bTbl, hbTbl, rfl⟩
  have hMem := (Probability.PMF.mem_support_pi_iff _ _).mp hbTbl y
  supp_cases hMem with ⟨xOpt, hxOptSupp, hxOptEq⟩
  dsimp only
  rw [← hxOptEq, clipPreimageWord_map_val_eq (sysInvBound sys n)
    fun _ hs => sysInvBound_spec sys n hkeys y (hs ▸ hxOptSupp)]
  exact hoptLe n (pk, sk) hkeys y xOpt hxOptSupp

private theorem romSignature_query_pure_support {Q D Out : Type} [DecidableEq Q]
    [Fintype D] [Nonempty D] {q : Q} {f : D → Out} {dCache dCache' : List (Q × D)} {out : Out}
    (h : (out, dCache') ∈ ((interpret (ROMSignature.oracle D)
      (OracleComp.query q >>= fun y => pure (f y))).run dCache).support) :
    ∃ y : D, out = f y := by
  supp_cases h [interp_norm] with ⟨⟨y, _⟩, _, rfl, _⟩
  exact ⟨y, rfl⟩

/-- Extract a polynomial-time signature length bound `sigBound` for `wordDetScheme sys`. -/
theorem exists_wordDetScheme_sigBound (sys : WordTrapdoorPreimageSystem) :
    ∃ sigBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
        AnonymousToken.encNatPair encUnary ∧
      ∀ n pk sk, (pk, sk) ∈ (wordDetScheme sys n).keyGen.support →
        ∀ msg coins, coins ∈ ((wordDetScheme sys n).signCoins sk msg).support →
          ∀ (dCache : List (List Bool × BitString (sys.targetLen n))) sig dCache',
            (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
              ((wordDetScheme sys n).sign sk msg coins)).run dCache).support →
            sig.length ≤ sigBound n msg.length := by
  obtain ⟨optBound, hoptPoly, hoptLe⟩ := exists_wordPreimageOptBound sys
  refine ⟨fun n _ => optBound n, by realize_ppt,
    fun n pk sk hkeys msg _ _ dCache sig dCache' hsupp => ?_⟩
  supp_cases hkeys [wordDetScheme] with ⟨⟨pk', sk'⟩, hkeysSupp, tbl, htblSupp, rfl, rfl⟩
  obtain ⟨y, rfl⟩ := romSignature_query_pure_support hsupp
  simpa only [encBitString_apply, BitString.ofList_ofFn] using
    wordInvTable_support_length_le sys hoptLe hkeysSupp htblSupp y

/-- Extract a polynomial-time signature length bound `sigBound` for
`wordSaltedScheme sys saltLen`. -/
theorem exists_wordSaltedScheme_sigBound (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsalt : ComputableInPolyTime saltLen encUnary encUnary) :
    ∃ sigBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
        AnonymousToken.encNatPair encUnary ∧
      ∀ n pk sk, (pk, sk) ∈ (wordSaltedScheme sys saltLen n).keyGen.support →
        ∀ msg coins, coins ∈ ((wordSaltedScheme sys saltLen n).signCoins sk msg).support →
          ∀ (dCache : List (List Bool × BitString (sys.targetLen n))) sig dCache',
            (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
              ((wordSaltedScheme sys saltLen n).sign sk msg coins)).run dCache).support →
            sig.length ≤ sigBound n msg.length := by
  obtain ⟨optBound, hoptPoly, hoptLe⟩ := exists_wordPreimageOptBound sys
  let sigBound : ℕ → ℕ → ℕ := fun n _ => 2 * saltLen n + 1 + optBound n
  refine ⟨sigBound, by realize_ppt [sigBound],
    fun n pk sk hkeys msg coins hcoins _ sig _ hsupp => ?_⟩
  supp_cases hcoins [wordSaltedScheme] with ⟨r, tbl, htblSupp, rfl⟩
  obtain ⟨y, rfl⟩ := romSignature_query_pure_support hsupp
  have hyLen := wordInvTable_support_length_le sys hoptLe hkeys htblSupp y
  enc_len [encWordOptPair, encBitString_apply, List.length_ofFn, sigBound]

/-- Concrete word-level extracted + ROM credit conservation bound for any ROM signature scheme
satisfying the verification/output-length interface (`verifyQuery`, `verifyCheck`, `sigBound`,
`digestBound`), decomposing `romExtractedConservationWordGame` into `wordEufCmaGame` of
`sampledRomTargetForgerWord` plus the sampled-`ck` `romBindingExperiment` probability. -/
theorem romExtractedConservationWordGame_succProbability_le
    {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (n : ℕ)
    (hverify : ∀ pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest n, (digestEncoding n d).length ≤ digestBound n)
    (A : WordROMExtractedAdversary) :
    Game.succProbability (romExtractedConservationWordGame digestEncoding scheme H A n) ≤
      Game.succProbability (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
        (sampledRomTargetForgerWord sigBound digestBound
          (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck A n)) +
      Game.succProbability
        ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
            (wordNoteComScheme H n ck)
            (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
            (A.toTyped (digestEncoding n) n ck)) := by
  have hbound :
      (romExtractedConservationWordGame digestEncoding scheme H A n) true ≤
        (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
          (sampledRomTargetForgerWord sigBound digestBound
            (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck A n)) true +
          ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
            romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
              (wordNoteComScheme H n ck)
              (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
              (A.toTyped (digestEncoding n) n ck)) true := by
    dsimp only [romExtractedConservationWordGame, PMF.monad_bind_eq_bind]
    rw [← eval_wordEufCmaGame_sampledRomTargetForgerWord_eq_worldGame (digestEncoding n)
        (scheme n) (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound
        digestBound n hdigestLen hsigLen hverify A]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun ck _ => ?_
    have hcons := romExtractedConservationExperiment_succProbability_le
      (AnonymousToken.Conservation.wordNoteCom H n ck) (wordNoteComScheme H n ck)
      (fun _ _ _ _ _ _ => rfl) (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
      (A.toTyped (digestEncoding n) n ck)
    ennreal_to_nnreal [Game.succProbability] using hcons
  ennreal_to_nnreal [Game.succProbability, Pi.add_apply] using hbound

/-- Conditional word-level credit conservation step in the extracted + ROM model: given
`ROMSignature.EUFCMA` for a scheme whose verification oracle query and check are efficient,
collision resistance of the note commitment hash `H`, and an efficient binding-collision
extractor `red` matching `romBindingExperiment`, every oracle-PPT adversary has negligible
advantage in `romExtractedConservationWordGame`. -/
private theorem negligible_romExtractedConservationWord_of_eufCma
    {SK : Type} {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (Digest n)}
    (hEuf : Crypto.Protocols.ROMSignature.EUFCMA digestEncoding scheme)
    {H : List Bool → List Bool → List Bool}
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (hverify : ∀ n pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ n pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A)
    (red : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hredPPT : IsPPTOn AnonymousToken.encParamInput
      AnonymousToken.Conservation.encWordBindingCollision fun p => red p.1 p.2)
    (hbind : ∀ n ck, ck ∈ (ProbComp.eval (BitString.sampleList n)).support →
      romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (digestEncoding n) n ck) =
        ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck))) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame digestEncoding scheme H A n)) := by
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hforgeNeg := romTargetForgerWord_eufCma_negligible hEuf hsigBound hdigestBound
    hcom hvq hvc hA
  have hbindNeg := negligible_wordNoteComBinding_of_isPPT H hCR red hredPPT
  negligible using fun n => by
    have hle := romExtractedConservationWordGame_succProbability_le digestEncoding scheme H n
      (hverify n) (hsigLen n) (hdigestLen n) A (sigBound := sigBound) (digestBound := digestBound)
      (verifyQuery := verifyQuery) (verifyCheck := verifyCheck)
    rewrite [PMF.bind_congr_on_support _ _ _ (hbind n)] at hle
    exact hle

/-- Equates the word-level `romBindingExperiment` for deterministic unsalted trapdoor signatures
(`wordDetScheme sys`) with `wordNoteComScheme`'s binding experiment applied to
`detCommitmentBindingReductionWord`. -/
theorem romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (H : List Bool → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => detCommitmentBindingReductionWord sys
          (AnonymousToken.Conservation.wordNoteCom H) A n ck)) := by
  let tLen := sys.targetLen n
  simp only [romBindingExperiment, Crypto.Commitment.Scheme.bindingExperiment,
    runROMExtractedConservation, wordNoteComScheme, detCommitmentBindingReductionWord,
    pairROMScheme, wordDetScheme, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [wordInvTable]
  rw [PMF.bind_map]
  have hEager :
      (PMF.pi fun y : BitString tLen => (ProbComp.eval (sys.invert n sk
          (encBitString tLen y))).map (clipPreimageWord (sysInvBound sys n))).bind
        (fun tbl => (ProbOracleComp.runWith
            (romExtractedIssuerHandler (AnonymousToken.Conservation.wordNoteCom H n ck)
              (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
              (pk, sk, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val))
            (A.toTyped (encBitString tLen) n ck pk) ([], [])).map fun res => res.2.2) =
      (ProbComp.eval ((A n (AnonymousToken.encWordPair (pk, ck))).runState
        (detBindingHandlerWord sys (AnonymousToken.Conservation.wordNoteCom H) ((n, ck), (pk, sk)))
        (([], []), []))).map fun res => res.2.2 := by
    refine (PMF.bind_congr_on_support _ _ _ fun tbl _ =>
      eval_wordDetBindingProg_eq_wordDetScheme sys
        (AnonymousToken.Conservation.wordNoteCom H) A n ck pk sk tbl).trans ?_
    have hEagerMem := Cslib.RandomOracle.interpret_prob_eq_memoize_map (encBitString tLen)
      (Option.map Subtype.val)
      (fun y => (ProbComp.eval (sys.invert n sk (encBitString tLen y))).map
        (clipPreimageWord (sysInvBound sys n)))
      (fun yWord => ProbComp.eval (sys.invert n sk yWord))
      (fun y => (eval_invert_clip_map_val sys n hkeys y).symm)
      (wordDetBindingProg sys (AnonymousToken.Conservation.wordNoteCom H) n ck pk A)
    simp only [PMF.monad_bind_eq_bind] at hEagerMem
    rw [hEagerMem]
    exact eval_wordDetBindingProg_eq_detBindingHandlerWord sys
      (AnonymousToken.Conservation.wordNoteCom H) A n ck pk sk
  have hMap := congrArg (PMF.map fun acc =>
      (wordNoteComScheme H n ck).isBindingCollision ()
        (romFindBindingCollision (AnonymousToken.Conservation.wordNoteCom H n ck) acc)) hEager
  simpa only [wordNoteComScheme, pairROMScheme, wordDetScheme, wordInvTable,
    PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp] using hMap

/-- Extracted + ROM credit conservation step for deterministic unsalted hash-and-sign trapdoor
signatures (`wordDetScheme`): combines `wordDetScheme_eufCma_of_wordPreimageSimulatable` with
collision resistance of `H` to give negligible overspending probability in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordDetScheme sys) H A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordDetScheme_sigBound sys
  have hEuf := wordDetScheme_eufCma_of_wordPreimageSimulatable sys hPR hPS
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hredPPT := isPPT_detCommitmentBindingReductionWord sys hcom hA
  refine negligible_romExtractedConservationWord_of_eufCma hEuf hHPoly hCR
    hsigPoly sys.targetLen_poly computableInPolyTime_detVerifyQuery
    (computableInPolyTime_detVerifyCheck sys)
    (fun _ _ _ _ => rfl) hsigLen
    (fun n d => by simp [encBitString_apply])
    hA (detCommitmentBindingReductionWord sys (AnonymousToken.Conservation.wordNoteCom H) A)
    hredPPT fun n ck _ =>
      romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord sys H A n ck

/-- Equates the word-level `romBindingExperiment` for salted trapdoor signatures
(`wordSaltedScheme sys saltLen`) with `wordNoteComScheme`'s binding experiment applied to
`saltedCommitmentBindingReductionWord`. -/
theorem romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => saltedCommitmentBindingReductionWord sys saltLen
          (AnonymousToken.Conservation.wordNoteCom H) A n ck)) := by
  simp only [romBindingExperiment, Crypto.Commitment.Scheme.bindingExperiment,
    runROMExtractedConservation, wordNoteComScheme, saltedCommitmentBindingReductionWord,
    pairROMScheme, wordSaltedScheme, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  have hAcc := eval_runWith_saltedBindingHandlerWord_eq sys saltLen
    (AnonymousToken.Conservation.wordNoteCom H) A n ck pk sk hkeys
  have hMap := congrArg (PMF.map fun acc =>
      (wordNoteComScheme H n ck).isBindingCollision ()
        (romFindBindingCollision (AnonymousToken.Conservation.wordNoteCom H n ck) acc)) hAcc
  simpa only [wordNoteComScheme, pairROMScheme, wordSaltedScheme, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp] using hMap

/-- Extracted + ROM credit conservation step for salted hash-and-sign trapdoor signatures
(`wordSaltedScheme`): combines `wordSaltedScheme_eufCma_of_wordPreimageSimulatable` with
collision resistance of `H` to give negligible overspending probability in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ saltLen n))
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen) H A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordSaltedScheme_sigBound sys hsaltLen
  have hEuf := wordSaltedScheme_eufCma_of_wordPreimageSimulatable sys saltLen hsaltLen hsaltNeg
    hPR hPS
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hredPPT := isPPT_saltedCommitmentBindingReductionWord sys hsaltLen hcom hA
  refine negligible_romExtractedConservationWord_of_eufCma hEuf hHPoly hCR
    hsigPoly sys.targetLen_poly (computableInPolyTime_saltedVerifyQuery hsaltLen)
    (computableInPolyTime_saltedVerifyCheck sys hsaltLen)
    (fun n pk m sig => by
      dsimp only [wordSaltedScheme, saltedVerifyQuery, saltedVerifyCheck, decodeSaltedSig]
      rw [encBitString_apply, BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) sig)])
    hsigLen (fun n d => by simp [encBitString_apply])
    hA (saltedCommitmentBindingReductionWord sys saltLen
      (AnonymousToken.Conservation.wordNoteCom H) A)
    hredPPT fun n ck _ =>
      romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord sys saltLen H A
        n ck

end Cslib.Crypto.UOV.HashAndSign
