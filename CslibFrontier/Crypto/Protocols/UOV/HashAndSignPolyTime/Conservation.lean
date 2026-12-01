/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Salted
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.BindingPrograms
-- Reads unexposed target-sampling and binding-experiment bodies (`lookupOrSampleTarget`,
-- `detBindingProg`, `saltedBindingHandler`, `romBindingExperiment_detScheme_eq`,
-- `romBindingExperiment_saltedScheme_eq`) from the unmodified `HashAndSign.lean`.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSign
-- Reads internal `Basic.lean` bounded-word, clipping, and inversion-table lemmas.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `BindingPrograms.lean` cache-splitting, adversary-lifting, and binding lemmas
-- (`WordRoCacheInv`, `WordInvCacheInv`, `lookupOrSampleTarget_map_split`,
-- `exists_wordAdv_spendSig_bound`, `eval_runWith_wordAdversaryToTyped`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.BindingPrograms
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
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
# End-to-end asymptotic extracted+ROM VOLE-ACT credit conservation for UOV

Equates `detCommitmentBindingReductionWord` and `saltedCommitmentBindingReductionWord`
with `HashAndSign` binding experiments and establishes extracted+ROM credit
conservation steps
`negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable` and
`negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`.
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

private theorem lookupOrSampleTarget_hashStep_eq {Q : Type} [DecidableEq Q] {tLen : ℕ}
    {Acc Acc' : Type} (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q) (mapAcc : Acc → Acc')
    (roCache : List (List Bool × BitString tLen)) (accepted : Acc) (w : List Bool) :
    PMF.map
        (fun x : BitString tLen × (List (List Bool × BitString tLen) × Acc) =>
          (encBitString tLen x.1,
            (filterBadBitCache parse x.2.1, (filterGoodBitCache parse x.2.1, mapAcc x.2.2))))
        ((ProbComp.eval (lookupOrSampleTarget w roCache)).bind fun yd =>
          PMF.pure (yd.1, yd.2, accepted)) =
      match parse w with
      | some mr =>
        PMF.map
          (fun ys : BitString tLen × (List (Q × BitString tLen) × Acc') =>
            (encBitString tLen ys.1, (filterBadBitCache parse roCache, ys.2)))
          ((ProbComp.eval
              (lookupOrSampleTarget mr (filterGoodBitCache parse roCache))).bind fun yd =>
            PMF.pure (yd.1, yd.2, mapAcc accepted))
      | none =>
        match (filterBadBitCache parse roCache).lookup w with
        | some y =>
          PMF.pure
            (encBitString tLen y,
              (filterBadBitCache parse roCache,
                (filterGoodBitCache parse roCache, mapAcc accepted)))
        | none =>
          (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
            (encBitString tLen y,
              ((w, y) :: filterBadBitCache parse roCache,
                (filterGoodBitCache parse roCache, mapAcc accepted))) := by
  have hRo := lookupOrSampleTarget_map_split tLen parse embed hiff roCache w
  have hL :
      PMF.map
          (fun x : BitString tLen × (List (List Bool × BitString tLen) × Acc) =>
            (encBitString tLen x.1,
              (filterBadBitCache parse x.2.1, (filterGoodBitCache parse x.2.1, mapAcc x.2.2))))
          ((ProbComp.eval (lookupOrSampleTarget w roCache)).bind fun yd =>
            PMF.pure (yd.1, yd.2, accepted)) =
        ((ProbComp.eval (lookupOrSampleTarget w roCache)).map fun yr =>
          (yr.1, (filterGoodBitCache parse yr.2, filterBadBitCache parse yr.2))).map fun b =>
          (encBitString tLen b.1, (b.2.2, (b.2.1, mapAcc accepted))) := by
    simp only [PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    rfl
  rw [hL]
  cases hp : parse w with
  | some mr =>
    rw [hp] at hRo
    dsimp only at hRo
    rw [hRo, PMF.map_comp]
    simp only [Function.comp_def, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl
  | none =>
    rw [hp] at hRo
    dsimp only at hRo
    rw [hRo]
    cases (filterBadBitCache parse roCache).lookup w <;>
      simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]

private theorem eval_detCommitmentBindingReductionWord_eq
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
  let wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
    ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
      AnonymousToken.Conservation.wordTag_injective⟩
  have hiff : ∀ w q, parseWordTag? w = some q ↔ w = wordTagEmbed q :=
    fun w q => parseWordTag?_eq_some_iff w q.1 q.2
  let wordToSig : List Bool → Option (BoundedWord bound) :=
    fun sigWord => clipPreimageWord bound (decodePreimageWord sigWord)
  let sigToWord : Option (BoundedWord bound) → List Bool :=
    fun xOpt => encOption encBits (xOpt.map Subtype.val)
  let repState :
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest) →
      List (List Bool × BitString tLen) ×
        ((List ((List Bool × ℕ) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (Option (BoundedWord bound)))) ×
          List (BitString tLen × Option (BoundedWord bound))) :=
    fun ((roCache, invCache), accepted) =>
      (filterBadWordCache parseWordTag? tLen roCache,
        ((filterGoodWordCache parseWordTag? tLen roCache,
          accepted.map (mapWordRequestSig wordToSig)),
          invCache.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)))
  dsimp only [detCommitmentBindingReductionWord, detCommitmentBindingReduction]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  have hL_run :
      ProbComp.eval
          (((A n (AnonymousToken.encWordPair (pk, ck))).runState
            (detBindingHandlerWord sys com ((n, ck), (pk, sk)))).run (([], []), [])) =
        ProbOracleComp.runWith
          (fun q st => ProbComp.eval (detBindingHandlerWord sys com ((n, ck), (pk, sk)) q st))
          (A n (AnonymousToken.encWordPair (pk, ck))) (([], []), []) :=
    ProbOracleComp.eval_run_interpret_eq_runWith _ _ _
  let outerInv :
      BitString tLen →
      StateT (List (BitString tLen × Option (BoundedWord bound))) PMF
        (Option (BoundedWord bound)) :=
    fun y invCache =>
      match invCache.lookup y with
      | some x => PMF.pure (x, invCache)
      | none =>
        (ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).map fun x =>
          (x, (y, x) :: invCache)
  let midStep :
      (q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool) (Option (BoundedWord bound)) ⊕ (List Bool × ℕ)) →
      (List ((List Bool × ℕ) × BitString tLen) ×
        List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool) (Option (BoundedWord bound)))) ×
        List (BitString tLen × Option (BoundedWord bound)) →
      PMF (((fun _ => Option (Option (BoundedWord bound))) ⊕ₒ
          (fun _ : List Bool × ℕ => BitString tLen)) q ×
        ((List ((List Bool × ℕ) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (Option (BoundedWord bound)))) ×
          List (BitString tLen × Option (BoundedWord bound)))) :=
    fun q st =>
      PMF.map (fun p => (p.1.1, p.1.2, p.2))
        (ProbOracleComp.runWith outerInv
          ((detBindingProgHandler (com n ck) (toBoundedTyped sys n bound) pk q).run st.1)
          st.2)
  have hR_run :
      ProbOracleComp.runWith outerInv
          (detBindingProg (com n ck) (toBoundedTyped sys n bound) pk
            (detTypedAdversary sys bound A n ck)) [] =
        (ProbOracleComp.runWith
          (fun q st =>
            match q with
            | (true, w) =>
              match parseWordTag? w with
              | some mr =>
                (midStep (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
              | none =>
                match st.1.lookup w with
                | some y => PMF.pure (encBitString tLen y, st)
                | none =>
                  (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
                    (encBitString tLen y, ((w, y) :: st.1, st.2))
            | (false, w) =>
              let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
              (midStep (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
                (encOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
          (A n (AnonymousToken.encWordPair (pk, ck))) ([], (([], []), []))).map
          (fun rst => (rst.2.2.1.2, rst.2.2.2)) := by
    dsimp only [detBindingProg]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
    have hDet := eval_runWith_wordAdversaryToTyped tLen parseWordTag? sigToWord wordToSig
      A n ck pk midStep (([], []), [])
    dsimp only [detTypedAdversary]
    rw [hDet, PMF.map_comp, PMF.bind_map]
    simp only [Function.comp_def, ProbOracleComp.runWith_pure]
    rw [← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    refine congr (congrArg PMF.bind ?_) rfl
    refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
    funext ⟨isHash, w⟩ st
    cases isHash with
    | false => rfl
    | true =>
      dsimp only
      cases parseWordTag? w with
      | some _ => rfl
      | none => rfl
  trans ((ProbOracleComp.runWith outerInv
      (detBindingProg (com n ck) (toBoundedTyped sys n bound) pk
        (detTypedAdversary sys bound A n ck)) []).bind
    fun a => PMF.pure (romFindBindingCollision (com n ck) a.1))
  swap
  · dsimp only [ProbOracleComp.runState]
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    refine congr (congrArg PMF.bind ?_) rfl
    refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
    funext y invCache
    cases hlu : invCache.lookup y with
    | some x => simp [outerInv, hlu, ProbComp.eval_pure]
    | none =>
      simp only [outerInv, hlu, ProbComp.eval_bind, ProbComp.eval_pure]
      rw [← PMF.bind_pure_comp]
      rfl
  dsimp only [StateT.run] at hL_run
  rw [hL_run, hR_run]
  have hBisim := runWith_map_of_queriesSatisfy
    (fun q st => ProbComp.eval (detBindingHandlerWord sys com ((n, ck), (pk, sk)) q st))
    (fun q st =>
      match q with
      | (true, w) =>
        match parseWordTag? w with
        | some mr =>
          (midStep (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
        | none =>
          match st.1.lookup w with
          | some y => PMF.pure (encBitString tLen y, st)
          | none =>
            (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
              (encBitString tLen y, ((w, y) :: st.1, st.2))
      | (false, w) =>
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        (midStep (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
          (encOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
    (fun st => WordRoCacheInv tLen st.1.1 ∧ WordInvCacheInv tLen bound st.1.2)
    repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    ?_
    (hboundSig pk sk hkeys)
    (s₁ := (([], []), []))
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · have hBisim' := congrArg (fun p => p.bind fun res =>
        PMF.pure (romFindBindingCollision (com n ck) res.2.2.1.2)) hBisim
    have hrep0 : repState (([], []), []) = ([], ([], []), []) := rfl
    simp only [PMF.bind_map, Function.comp_def, hrep0] at hBisim'
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    rw [← hBisim']
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    rcases x with ⟨_, ⟨⟨roCache, invCache⟩, accepted⟩⟩
    exact congrArg PMF.pure
      (romFindBindingCollision_map_mapWordRequestSig wordToSig (com n ck) accepted).symm
  · intro ⟨isHash, w⟩ ⟨⟨roCache, invCache⟩, accepted⟩ hq hInv
    rcases hInv with ⟨hRoInv, hInvCacheInv⟩
    have hInvStep :
        ∀ (yWord : List Bool) (hyLen : yWord.length = tLen),
          ((ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).map
            fun p => (clipPreimageWord bound p.1,
              p.2.map fun q => (BitString.ofList tLen q.1, clipPreimageWord bound q.2))) =
          (outerInv (BitString.ofList tLen yWord)
            (invCache.map fun q =>
              (BitString.ofList tLen q.1, clipPreimageWord bound q.2))) ∧
          ∀ xOpt inv',
            (xOpt, inv') ∈ (ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).support →
            (∀ x, xOpt = some x → x.length ≤ bound) ∧
            WordInvCacheInv tLen bound inv' := by
      intro yWord hyLen
      dsimp only [lazyInvertWord, outerInv]
      rw [lookup_map_bitStringInvCache tLen bound invCache hyLen hInvCacheInv]
      cases hlu : invCache.lookup yWord with
      | some xOpt =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, Option.map_some,
          ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
        refine ⟨trivial, fun xOpt' inv' ⟨hx, hi⟩ => ?_⟩
        rw [hx, hi]
        have hmem := list_mem_of_lookup_eq_some hlu
        exact ⟨(hInvCacheInv (yWord, xOpt) hmem).2, hInvCacheInv⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        have hInvEq :
            ProbComp.eval ((toBoundedTyped sys n bound).invert sk (BitString.ofList tLen yWord)) =
              (ProbComp.eval (sys.invert n sk yWord)).map (clipPreimageWord bound) := by
          dsimp only [toBoundedTyped]
          have henc : encBitString tLen (BitString.ofList tLen yWord) = yWord := by
            rw [encBitString_apply, BitString.ofFn_ofList hyLen]
          rw [henc, ProbComp.eval_map]
        rw [hInvEq, PMF.map_comp, ← PMF.bind_pure_comp]
        refine ⟨rfl, fun xOpt' inv' hmem => ?_⟩
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨xOpt, hx, hxEq, invEq⟩
        rw [hxEq, invEq]
        have hxBd : ∀ s, xOpt = some s → s.length ≤ bound := by
          intro s hs
          subst hs
          have hsys := sysInvBound_spec sys n hkeys (BitString.ofList tLen yWord) (by
            rwa [encBitString_apply, BitString.ofFn_ofList hyLen])
          exact hsys.trans hboundInv
        refine ⟨hxBd, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | heTl
        · exact ⟨hyLen, hxBd⟩
        · exact hInvCacheInv e heTl
    cases isHash
    · simp only [detBindingHandlerWord, Bool.false_eq_true, ↓reduceIte, repState, midStep]
      cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        dsimp only [mapWordRequestSig]
        by_cases hcom :
            decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) = true
        · simp only [hcom, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            detBindingProgHandler, StateT.run, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
          have hStep :
              ((ProbComp.eval (lookupOrSampleWord tLen
                (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).bind
                fun p => (ProbComp.eval (lazyInvertWord sys n sk p.1 invCache)).map fun q =>
                  (encOption encBits (some (encOption encBits q.1)),
                    (filterBadWordCache parseWordTag? tLen p.2,
                      ((filterGoodWordCache parseWordTag? tLen p.2,
                        accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.issue ir)]),
                        q.2.map fun r =>
                          (BitString.ofList tLen r.1, clipPreimageWord bound r.2))))) =
              (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (ir.commitment, 0) (filterGoodWordCache parseWordTag? tLen roCache))).bind
                fun yg => (outerInv yg.1 (invCache.map fun r =>
                  (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map fun xi =>
                  (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                    (filterBadWordCache parseWordTag? tLen roCache,
                      ((yg.2,
                        accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]), xi.2))) := by
            have hL :
                ((ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).bind fun p =>
                  (ProbComp.eval (lazyInvertWord sys n sk p.1 invCache)).map fun q =>
                    (encOption encBits (some (encOption encBits q.1)),
                      (filterBadWordCache parseWordTag? tLen p.2,
                        ((filterGoodWordCache parseWordTag? tLen p.2,
                          accepted.map (mapWordRequestSig wordToSig) ++
                            [mapWordRequestSig wordToSig (.issue ir)]),
                          q.2.map fun r =>
                            (BitString.ofList tLen r.1, clipPreimageWord bound r.2))))) =
                ((ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).bind fun p =>
                  ((outerInv (BitString.ofList tLen p.1)
                    (invCache.map fun r =>
                      (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map
                    fun xi => (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                      (filterBadWordCache parseWordTag? tLen p.2,
                        ((filterGoodWordCache parseWordTag? tLen p.2,
                          accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]),
                          xi.2))))) := by
              refine PMF.bind_congr_on_support _ _ _ fun ⟨yW, ro'⟩ hsupp => ?_
              rcases lookupOrSampleWord_support_eq hRoInv hsupp with ⟨hyW, _⟩
              rcases hInvStep yW hyW with ⟨hinvEq, _⟩
              rw [← hinvEq, PMF.map_comp]
              refine PMF.map_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvSupp => ?_
              rcases (hInvStep yW hyW).2 xOpt inv' hinvSupp with ⟨hxBd, _⟩
              dsimp only [Function.comp_def]
              rw [clipPreimageWord_map_val_eq bound hxBd]
              rfl
            rw [hL]
            have hRo' := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed hiff
              roCache (AnonymousToken.Conservation.wordTag ir.commitment 0)
            rw [parseWordTag?_wordTag] at hRo'
            dsimp only at hRo'
            have hSub :
                (ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).bind
                  (fun p =>
                    (outerInv (BitString.ofList tLen p.1)
                      (invCache.map fun r =>
                        (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map
                      fun xi =>
                        (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                          (filterBadWordCache parseWordTag? tLen p.2,
                            ((filterGoodWordCache parseWordTag? tLen p.2,
                              accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]),
                              xi.2)))) =
                ((ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).map
                  (fun yr => (BitString.ofList tLen yr.1,
                    (filterGoodWordCache parseWordTag? tLen yr.2,
                      filterBadWordCache parseWordTag? tLen yr.2)))).bind
                  (fun b => (outerInv b.1 (invCache.map fun r =>
                    (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map fun xi =>
                    (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                      (b.2.2,
                        ((b.2.1, accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]),
                          xi.2)))) := by
              rw [PMF.bind_map]
              rfl
            rw [hSub, hRo', PMF.bind_map]
            rfl
          refine ⟨?_, ?_⟩
          · simp only [← PMF.bind_pure_comp, Function.comp_def] at hStep
            simp only [ProbOracleComp.runWith_sample, PMF.bind_map, PMF.pure_map,
              Option.map_some, Function.comp_def, sigToWord, List.map_append, List.map_cons,
              List.map_nil]
            exact hStep
          · intro a s₁' hs₁'
            simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨⟨yW, ro'⟩, hroSupp, ⟨xOpt, inv'⟩, hinvSupp, _, hsEq⟩
            rcases lookupOrSampleWord_support_eq hRoInv hroSupp with ⟨hyW, hroInv'⟩
            rcases (hInvStep yW hyW).2 xOpt inv' hinvSupp with ⟨_, hinvInv'⟩
            cases hsEq
            exact ⟨hroInv', hinvInv'⟩
        · simp only [hcom, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            detBindingProgHandler, StateT.run, ProbOracleComp.runWith_pure]
          refine ⟨?_, fun a s₁' hs₁' => ?_⟩
          · dsimp only [sigToWord]
            rfl
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨_, rfl⟩
            exact ⟨hRoInv, hInvCacheInv⟩
      | spend sr =>
        dsimp only [detBindingProgHandler, StateT.run, mapWordRequestSig]
        have hspend :
            AnonymousToken.Conservation.hasSpentNullifier
                (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier =
              AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier :=
          hasSpentNullifier_map_mapWordRequestSig wordToSig accepted sr.ctx sr.nullifier
        rw [hspend]
        by_cases hguard :
            (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier) = true
        · have hsigClip :
              (clipPreimageWord bound (decodePreimageWord sr.signature)).map Subtype.val =
                decodePreimageWord sr.signature :=
            clipPreimageWord_decodePreimageWord_eq (by simpa [hdec, reqToSpendDefault] using hq)
          have htgtEq :
              AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening =
                (com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit
                  sr.oldOpening, sr.inputNote.refund) := rfl
          simp only [hguard, ↓reduceIte, ProbComp.eval_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
          have hRo1 := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed hiff
            roCache (AnonymousToken.Conservation.wordTag
              (com n ck sr.inputNote.nullifier sr.inputNote.context
                sr.inputNote.credit sr.oldOpening)
              sr.inputNote.refund)
          rw [parseWordTag?_wordTag] at hRo1
          dsimp only at hRo1
          refine ⟨?_, ?_⟩
          · have hL :
                ((ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag
                    (com n ck sr.inputNote.nullifier sr.inputNote.context
                      sr.inputNote.credit sr.oldOpening)
                    sr.inputNote.refund) roCache)).bind fun p =>
                  (if sys.wordCheck n pk p.1 (decodePreimageWord sr.signature) then do
                    let y₂ ← ProbComp.eval (lookupOrSampleWord tLen
                      (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) p.2)
                    (ProbComp.eval (lazyInvertWord sys n sk y₂.1 invCache)).map fun q =>
                      (encOption encBits (some (encOption encBits q.1)),
                        ((y₂.2, q.2), accepted ++ [.spend sr]))
                   else ProbComp.eval
                      (pure (encOption encBits none, ((p.2, invCache), accepted)))).map
                    fun x => (x.1, repState x.2)) =
                ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                  (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
                  (filterGoodWordCache parseWordTag? tLen roCache))).bind fun yg =>
                  (if (toBoundedTyped sys n bound).check pk yg.1 (wordToSig sr.signature) then
                    (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                      (sr.changeCommitment, sr.refund) yg.2)).bind fun yg₂ =>
                      (outerInv yg₂.1 (invCache.map fun r =>
                        (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map fun xi =>
                        (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                          (filterBadWordCache parseWordTag? tLen roCache,
                            ((yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)]), xi.2)))
                   else PMF.pure (encOption encBits none,
                     (filterBadWordCache parseWordTag? tLen roCache,
                       ((yg.2, accepted.map (mapWordRequestSig wordToSig)),
                         invCache.map fun r =>
                           (BitString.ofList tLen r.1, clipPreimageWord bound r.2)))))) := by
              have hStep1 :
                  ((ProbComp.eval (lookupOrSampleWord tLen
                    (AnonymousToken.Conservation.wordTag
                      (com n ck sr.inputNote.nullifier sr.inputNote.context
                        sr.inputNote.credit sr.oldOpening)
                      sr.inputNote.refund) roCache)).bind fun p =>
                    (if sys.wordCheck n pk p.1 (decodePreimageWord sr.signature) then do
                      let y₂ ← ProbComp.eval (lookupOrSampleWord tLen
                        (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) p.2)
                      (ProbComp.eval (lazyInvertWord sys n sk y₂.1 invCache)).map fun q =>
                        (encOption encBits (some (encOption encBits q.1)),
                          ((y₂.2, q.2), accepted ++ [.spend sr]))
                     else ProbComp.eval
                        (pure (encOption encBits none, ((p.2, invCache), accepted)))).map
                      fun x => (x.1, repState x.2)) =
                  ((ProbComp.eval (lookupOrSampleWord tLen
                    (AnonymousToken.Conservation.wordTag
                      (com n ck sr.inputNote.nullifier sr.inputNote.context
                        sr.inputNote.credit sr.oldOpening)
                      sr.inputNote.refund) roCache)).map
                    fun yr => (BitString.ofList tLen yr.1,
                      (filterGoodWordCache parseWordTag? tLen yr.2,
                        filterBadWordCache parseWordTag? tLen yr.2))).bind
                    fun b =>
                      if (toBoundedTyped sys n bound).check pk b.1 (wordToSig sr.signature) then
                        (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                          (sr.changeCommitment, sr.refund) b.2.1)).bind fun yg₂ =>
                          (outerInv yg₂.1 (invCache.map fun r =>
                            (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map fun xi =>
                            (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                              (b.2.2,
                                ((yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                                  [mapWordRequestSig wordToSig (.spend sr)]), xi.2)))
                      else PMF.pure (encOption encBits none,
                        (b.2.2, ((b.2.1, accepted.map (mapWordRequestSig wordToSig)),
                          invCache.map fun r =>
                            (BitString.ofList tLen r.1, clipPreimageWord bound r.2)))) := by
                rw [PMF.bind_map]
                refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁W, ro₁⟩ hsupp1 => ?_
                rcases lookupOrSampleWord_support_eq hRoInv hsupp1 with ⟨hy₁, hro₁Inv⟩
                have henc₁ : encBitString tLen (BitString.ofList tLen y₁W) = y₁W := by
                  rw [encBitString_apply, BitString.ofFn_ofList hy₁]
                have hchk :
                    (toBoundedTyped sys n bound).check pk (BitString.ofList tLen y₁W)
                        (wordToSig sr.signature) =
                      sys.wordCheck n pk y₁W (decodePreimageWord sr.signature) := by
                  dsimp only [wordToSig]
                  rw [toBoundedTyped_check_eq, henc₁, hsigClip]
                dsimp only [Function.comp_def]
                rw [hchk]
                cases sys.wordCheck n pk y₁W (decodePreimageWord sr.signature)
                · simp [ProbComp.eval_pure, PMF.pure_map, repState]
                · simp only [↓reduceIte]
                  have hRo2 := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed hiff
                    ro₁ (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
                  rw [parseWordTag?_wordTag] at hRo2
                  dsimp only at hRo2
                  have hSub2 :
                      ((ProbComp.eval (lookupOrSampleWord tLen
                        (AnonymousToken.Conservation.wordTag
                          sr.changeCommitment sr.refund) ro₁)).bind
                        fun y₂ => PMF.map (fun x => (x.1, repState x.2))
                          ((ProbComp.eval (lazyInvertWord sys n sk y₂.1 invCache)).map fun q =>
                            (encOption encBits (some (encOption encBits q.1)),
                              ((y₂.2, q.2), accepted ++ [.spend sr])))) =
                      ((ProbComp.eval (lookupOrSampleWord tLen
                        (AnonymousToken.Conservation.wordTag
                          sr.changeCommitment sr.refund) ro₁)).map
                        fun yr => (BitString.ofList tLen yr.1,
                          (filterGoodWordCache parseWordTag? tLen yr.2,
                            filterBadWordCache parseWordTag? tLen yr.2))).bind fun yg₂ =>
                        (outerInv yg₂.1 (invCache.map fun r =>
                          (BitString.ofList tLen r.1, clipPreimageWord bound r.2))).map fun xi =>
                          (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                            (yg₂.2.2,
                              ((yg₂.2.1, accepted.map (mapWordRequestSig wordToSig) ++
                                [mapWordRequestSig wordToSig (.spend sr)]), xi.2))) := by
                    rw [PMF.bind_map]
                    refine PMF.bind_congr_on_support _ _ _ fun ⟨y₂W, ro₂⟩ hsupp2 => ?_
                    rcases lookupOrSampleWord_support_eq hro₁Inv hsupp2 with ⟨hy₂, _⟩
                    rcases hInvStep y₂W hy₂ with ⟨hinvEq, _⟩
                    dsimp only [Function.comp_def]
                    rw [PMF.map_comp, ← hinvEq, PMF.map_comp]
                    refine PMF.map_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvSupp => ?_
                    rcases (hInvStep y₂W hy₂).2 xOpt inv' hinvSupp with ⟨hxBd, _⟩
                    dsimp only [Function.comp_def]
                    rw [clipPreimageWord_map_val_eq bound hxBd]
                    simp only [repState, List.map_append, List.map_cons, List.map_nil]
                  rw [PMF.monad_bind_eq_bind, PMF.map_bind, hSub2, hRo2, PMF.bind_map]
                  rfl
              rw [hStep1, hRo1, PMF.bind_map]
              rfl
            have hGoalL :
                ((ProbComp.eval (lookupOrSampleWord (sys.targetLen n)
                  (AnonymousToken.Conservation.wordTag
                    (com n ck sr.inputNote.nullifier sr.inputNote.context
                      sr.inputNote.credit sr.oldOpening)
                    sr.inputNote.refund) roCache)).bind fun a =>
                  PMF.map (fun p => (p.1, repState p.2))
                    (ProbComp.eval
                      (if sys.wordCheck n pk a.1 (decodePreimageWord sr.signature) then do
                        let __x ← lookupOrSampleWord (sys.targetLen n)
                          (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) a.2
                        let __x_1 ← lazyInvertWord sys n sk __x.1 invCache
                        pure (encOption encBits (some (encOption encBits __x_1.1)),
                          ((__x.2, __x_1.2), accepted ++ [.spend sr]))
                       else pure (encOption encBits none, ((a.2, invCache), accepted))))) =
                ((ProbComp.eval (lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag
                    (com n ck sr.inputNote.nullifier sr.inputNote.context
                      sr.inputNote.credit sr.oldOpening)
                    sr.inputNote.refund) roCache)).bind fun p =>
                  PMF.map (fun x => (x.1, repState x.2))
                    (if sys.wordCheck n pk p.1 (decodePreimageWord sr.signature) then
                      (ProbComp.eval (lookupOrSampleWord tLen
                        (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
                        p.2)).bind fun y₂ =>
                        (ProbComp.eval (lazyInvertWord sys n sk y₂.1 invCache)).map fun q =>
                          (encOption encBits (some (encOption encBits q.1)),
                            ((y₂.2, q.2), accepted ++ [.spend sr]))
                     else PMF.pure (encOption encBits none, ((p.2, invCache), accepted)))) := by
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
              dsimp only
              cases sys.wordCheck n pk y₁ (decodePreimageWord sr.signature) with
              | true =>
                simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
                simp only [← PMF.bind_pure_comp, Function.comp_def]
                rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
            rw [PMF.map_bind]
            refine hGoalL.trans (hL.trans ?_)
            dsimp only [AnonymousToken.Credit.target,
              AnonymousToken.Conservation.SpendRequest.inputNote]
            rw [PMF.bind_map]
            simp only [PMF.map_comp, PMF.map_bind, Function.comp_def]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
            dsimp only [Function.comp_def]
            by_cases hchk :
                (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature) = true
            · simp only [hchk, ↓reduceIte, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
                Option.map_some, sigToWord, Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₂, ro₂⟩ _ => ?_
              dsimp only [mapWordRequestSig]
              rw [← PMF.bind_pure_comp]
              rfl
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map, Option.map_none, sigToWord]
          · intro a s₁' hs₁'
            simp only [PMF.mem_support_bind_iff] at hs₁'
            rcases hs₁' with ⟨⟨y₁W, ro₁⟩, hro₁Supp, hrest⟩
            rcases lookupOrSampleWord_support_eq hRoInv hro₁Supp with ⟨_, hro₁Inv⟩
            split_ifs at hrest
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
              rcases hrest with ⟨⟨y₂W, ro₂⟩, hro₂Supp, ⟨xOpt, inv'⟩, hinvSupp, _, hsEq⟩
              rcases lookupOrSampleWord_support_eq hro₁Inv hro₂Supp with ⟨hy₂, hro₂Inv⟩
              rcases (hInvStep y₂W hy₂).2 xOpt inv' hinvSupp with ⟨_, hinvInv'⟩
              cases hsEq
              exact ⟨hro₂Inv, hinvInv'⟩
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
              rcases hrest with ⟨_, hsEq⟩
              cases hsEq
              exact ⟨hro₁Inv, hInvCacheInv⟩
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            ProbOracleComp.runWith_pure]
          refine ⟨?_, fun a s₁' hs₁' => ?_⟩
          · simp [sigToWord]
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨_, rfl⟩
            exact ⟨hRoInv, hInvCacheInv⟩
    · simp only [detBindingHandlerWord, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        repState, midStep]
      have hRo := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed hiff roCache w
      have hL_map :
          ((ProbComp.eval (lookupOrSampleWord (sys.targetLen n) w roCache)).bind fun yr =>
            PMF.pure (yr.1, (filterBadWordCache parseWordTag? tLen yr.2,
              ((filterGoodWordCache parseWordTag? tLen yr.2,
                accepted.map (mapWordRequestSig wordToSig)),
                invCache.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2))))) =
          ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).map fun yr =>
            (BitString.ofList tLen yr.1,
              (filterGoodWordCache parseWordTag? tLen yr.2,
                filterBadWordCache parseWordTag? tLen yr.2))).map fun b =>
            (encBitString tLen b.1, (b.2.2,
              ((b.2.1, accepted.map (mapWordRequestSig wordToSig)),
                invCache.map fun p =>
                  (BitString.ofList tLen p.1, clipPreimageWord bound p.2)))) := by
        have hBindToMap :
            ((ProbComp.eval (lookupOrSampleWord (sys.targetLen n) w roCache)).bind fun yr =>
              PMF.pure (yr.1, (filterBadWordCache parseWordTag? tLen yr.2,
                ((filterGoodWordCache parseWordTag? tLen yr.2,
                  accepted.map (mapWordRequestSig wordToSig)),
                  invCache.map fun p =>
                    (BitString.ofList tLen p.1, clipPreimageWord bound p.2))))) =
            ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).map fun yr =>
              (yr.1, (filterBadWordCache parseWordTag? tLen yr.2,
                ((filterGoodWordCache parseWordTag? tLen yr.2,
                  accepted.map (mapWordRequestSig wordToSig)),
                  invCache.map fun p =>
                    (BitString.ofList tLen p.1, clipPreimageWord bound p.2))))) :=
          PMF.bind_pure_comp _ _
        rw [hBindToMap, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun ⟨yW, ro'⟩ hsupp => ?_
        have hyW : yW.length = tLen := (lookupOrSampleWord_support_eq hRoInv hsupp).1
        simp only [Function.comp_def, encBitString_apply, BitString.ofFn_ofList hyW]
      refine ⟨?_, fun a s₁' hs₁' => ?_⟩
      · rw [PMF.map_bind]
        simp only [PMF.pure_map]
        rw [hL_map]
        cases hp : parseWordTag? w with
        | some mr =>
          rw [hp] at hRo
          dsimp only at hRo
          rw [hRo, PMF.map_comp]
          simp only [detBindingProgHandler, StateT.run, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map,
            PMF.map_bind, PMF.pure_map, Function.comp_def]
          exact (PMF.bind_pure_comp _ _).symm
        | none =>
          rw [hp] at hRo
          dsimp only at hRo
          rw [hRo]
          cases (filterBadWordCache parseWordTag? tLen roCache).lookup w <;>
            simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
        rcases hs₁' with ⟨⟨yW, ro'⟩, hsupp, _, hsEq⟩
        cases hsEq
        exact ⟨(lookupOrSampleWord_support_eq hRoInv hsupp).2, hInvCacheInv⟩

private theorem eval_detBindingWord_eq_romBindingExperiment
    (sys : WordTrapdoorPreimageSystem)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound))
        (detTypedAdversary sys bound A n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => detCommitmentBindingReductionWord sys com A n ck)) := by
  rw [romBindingExperiment_detScheme_eq (com n ck) (wordNoteComScheme H n ck)
    (toBoundedTyped sys n bound) (detTypedAdversary sys bound A n ck)]
  simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [← eval_detCommitmentBindingReductionWord_eq sys com A n bound ck hboundInv hboundSig]

private theorem romBindingExperiment_wordDetScheme_eq_toTyped
    (sys : WordTrapdoorPreimageSystem)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound))
        (detTypedAdversary sys bound A n ck) := by
  let tLen := sys.targetLen n
  let wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
    ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
      AnonymousToken.Conservation.wordTag_injective⟩
  have hiff : ∀ w q, parseWordTag? w = some q ↔ w = wordTagEmbed q :=
    fun w q => parseWordTag?_eq_some_iff w q.1 q.2
  let wordToSig : List Bool → Option (BoundedWord bound) :=
    fun sigWord => clipPreimageWord bound (decodePreimageWord sigWord)
  let sigToWord : Option (BoundedWord bound) → List Bool :=
    fun xOpt => encOption encBits (xOpt.map Subtype.val)
  let repState :
      (List (List Bool × BitString tLen) × List WordConservationRequest) →
      List (List Bool × BitString tLen) ×
        (List ((List Bool × ℕ) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (Option (BoundedWord bound)))) :=
    fun (roCache, accepted) =>
      (filterBadBitCache parseWordTag? roCache,
        (filterGoodBitCache parseWordTag? roCache,
          accepted.map (mapWordRequestSig wordToSig)))
  simp only [romBindingExperiment, runROMExtractedConservation, wordNoteComScheme,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hkg :
      (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag).keyGen =
        ((ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (PMF.pi fun y : BitString tLen =>
            ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map
            fun (tbl : BitString tLen → Option (BoundedWord bound)) =>
              (keys.1, (keys.2, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val))) := by
    dsimp only [pairROMScheme, wordDetScheme]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
    dsimp only [Function.comp_def]
    exact PMF.bind_pure_comp _ _
  have hkgDet :
      (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound)).keyGen =
        ((ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (PMF.pi fun y : BitString tLen =>
            ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map
            fun (tbl : BitString tLen → Option (BoundedWord bound)) =>
              (keys.1, (keys.2, tbl))) := by
    dsimp only [detScheme, toBoundedTyped]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    exact PMF.bind_pure_comp _ _
  rw [hkg, hkgDet]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  refine PMF.bind_congr_on_support _ _ _
    fun (tbl : BitString tLen → Option (BoundedWord bound)) _ => ?_
  dsimp only [Function.comp_def]
  let lhsOuter :=
    romExtractedIssuerHandler (com n ck)
      (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
      (pk, (sk, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val))
  let rhsOuter :=
    romExtractedIssuerHandler (com n ck)
      (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound)) (pk, (sk, tbl))
  change (ProbOracleComp.runWith lhsOuter (A.toTyped (encBitString tLen) n ck pk)
    ([], [])).bind _ =
    (ProbOracleComp.runWith rhsOuter (detTypedAdversary sys bound A n ck pk) ([], [])).bind _
  rw [eval_runWith_toTyped (encBitString tLen) A n ck pk lhsOuter ([], [])]
  have hDet := eval_runWith_wordAdversaryToTyped tLen parseWordTag? sigToWord wordToSig
    A n ck pk rhsOuter ([], [])
  dsimp only [detTypedAdversary]
  rw [hDet]
  let S₁ := List (List Bool × BitString tLen) × List WordConservationRequest
  let S₂ := List (List Bool × BitString tLen) ×
    (List ((List Bool × ℕ) × BitString tLen) ×
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        (Option (BoundedWord bound))))
  have hBisim := runWith_map_of_queriesSatisfy (Query := Bool × List Bool)
    (spec := fun _ => List Bool) (S₁ := S₁) (S₂ := S₂)
    (fun q st =>
      match q with
      | (true, w) => (lhsOuter (Sum.inr w) st).map fun yd => (encBitString tLen yd.1, yd.2)
      | (false, w) =>
        (lhsOuter (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st).map
          fun rs => (encOption encBits rs.1, rs.2))
    (fun q st =>
      match q with
      | (true, w) =>
        match parseWordTag? w with
        | some mr =>
          (rhsOuter (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
        | none =>
          match st.1.lookup w with
          | some y => PMF.pure (encBitString tLen y, st)
          | none =>
            (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
              (encBitString tLen y, ((w, y) :: st.1, st.2))
      | (false, w) =>
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        (rhsOuter (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
          (encOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
    (fun _ => True) repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    ?_ (hboundSig pk sk hkeys) (s₁ := ([], [])) trivial
  · have hBisim' := congrArg (fun p => p.bind fun (res : List Bool × S₂) =>
        PMF.pure ((wordNoteComScheme H n ck).isBindingCollision ()
          (romFindBindingCollision (com n ck) res.2.2.2))) hBisim
    have hrep0 : repState ([], []) = ([], ([], [])) := rfl
    simp only [PMF.bind_map, Function.comp_def, hrep0, wordNoteComScheme] at hBisim'
    simp only [PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
    trans ((ProbOracleComp.runWith
        (fun q st =>
          match q with
          | (true, w) =>
            PMF.map (fun yd => ((encBitString tLen) yd.1, yd.2)) (lhsOuter (Sum.inr w) st)
          | (false, w) =>
            PMF.map (fun rs => ((encOption encBits) rs.1, rs.2))
              (lhsOuter (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st))
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], [])).bind fun __x =>
      PMF.pure ((wordNoteComScheme H n ck).isBindingCollision ()
        (romFindBindingCollision (com n ck) (repState __x.2).2.2)))
    · refine PMF.bind_congr_on_support _ _ _ fun ⟨_, ⟨roCache, accepted⟩⟩ _ => ?_
      simp only [wordNoteComScheme, repState, romFindBindingCollision_map_mapWordRequestSig]
    · dsimp only [wordNoteComScheme]
      refine hBisim'.trans ?_
      refine congr (congrArg PMF.bind ?_) rfl
      refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
      funext ⟨isHash, w⟩ st
      cases isHash with
      | false => rfl
      | true =>
        dsimp only
        cases parseWordTag? w with
        | some _ => rfl
        | none => rfl
  · intro ⟨isHash, w⟩ ⟨roCache, accepted⟩ hq _
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases isHash
    · dsimp only [lhsOuter, rhsOuter, repState]
      cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        dsimp only [romExtractedIssuerHandler, mapWordRequestSig, pairROMScheme, wordDetScheme,
          detScheme]
        by_cases hcom :
            decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) = true
        · simp only [hcom, ↓reduceIte, PMF.pure_bind, interp_norm,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
            ← eval_lookupOrSampleTarget]
          have hRo := lookupOrSampleTarget_map_split tLen parseWordTag? wordTagEmbed hiff
            roCache (AnonymousToken.Conservation.wordTag ir.commitment 0)
          rw [parseWordTag?_wordTag] at hRo
          dsimp only at hRo
          have hStep :
              ((ProbComp.eval (lookupOrSampleTarget
                (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).map
                fun p => (encOption encBits (some (encOption encBits
                  ((tbl (BitString.ofList tLen (encBitString tLen p.1))).map Subtype.val))),
                  (filterBadBitCache parseWordTag? p.2,
                    (filterGoodBitCache parseWordTag? p.2,
                      accepted.map (mapWordRequestSig wordToSig) ++
                        [mapWordRequestSig wordToSig (.issue ir)])))) =
              (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (ir.commitment, 0) (filterGoodBitCache parseWordTag? roCache))).map fun yg =>
                (encOption encBits (some (encOption encBits ((tbl yg.1).map Subtype.val))),
                  (filterBadBitCache parseWordTag? roCache,
                    (yg.2, accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]))) := by
            have hL :
                ((ProbComp.eval (lookupOrSampleTarget
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).map
                  fun p => (encOption encBits (some (encOption encBits
                    ((tbl (BitString.ofList tLen (encBitString tLen p.1))).map Subtype.val))),
                    (filterBadBitCache parseWordTag? p.2,
                      (filterGoodBitCache parseWordTag? p.2,
                        accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.issue ir)])))) =
                ((ProbComp.eval (lookupOrSampleTarget
                  (AnonymousToken.Conservation.wordTag ir.commitment 0) roCache)).map
                  fun yr => (yr.1,
                    (filterGoodBitCache parseWordTag? yr.2,
                      filterBadBitCache parseWordTag? yr.2))).map fun b =>
                  (encOption encBits (some (encOption encBits ((tbl b.1).map Subtype.val))),
                    (b.2.2,
                      (b.2.1, accepted.map (mapWordRequestSig wordToSig) ++ [.issue ir]))) := by
              rw [PMF.map_comp]
              refine PMF.map_congr_on_support _ _ _ fun ⟨y, _⟩ _ => ?_
              rw [encBitString_apply, BitString.ofList_ofFn]
              rfl
            rw [hL, hRo, PMF.map_comp]
            rfl
          have hStep' := hStep
          simp only [← PMF.bind_pure_comp, Function.comp_def] at hStep'
          simpa only [sigToWord, Option.map_some, List.map_append, List.map_cons, List.map_nil,
            PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hStep'
        · simp [hcom, sigToWord, PMF.pure_map]
      | spend sr =>
        dsimp only [romExtractedIssuerHandler, mapWordRequestSig, pairROMScheme, wordDetScheme,
          detScheme]
        have hspend :
            AnonymousToken.Conservation.hasSpentNullifier
                (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier =
              AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier :=
          hasSpentNullifier_map_mapWordRequestSig wordToSig accepted sr.ctx sr.nullifier
        rw [hspend]
        by_cases hguard :
            (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier) = true
        · have hsigClip :
              (clipPreimageWord bound (decodePreimageWord sr.signature)).map Subtype.val =
                decodePreimageWord sr.signature :=
            clipPreimageWord_decodePreimageWord_eq (by simpa [hdec, reqToSpendDefault] using hq)
          have htgtEq :
              AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening =
                (com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit
                  sr.oldOpening, sr.inputNote.refund) := rfl
          simp only [hguard, ↓reduceIte, interp_norm, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, ← eval_lookupOrSampleTarget, PMF.map_bind, PMF.bind_bind,
            PMF.pure_bind]
          have hRo1 := lookupOrSampleTarget_map_split tLen parseWordTag? wordTagEmbed hiff
            roCache (AnonymousToken.Conservation.wordTag
              (com n ck sr.inputNote.nullifier sr.inputNote.context
                sr.inputNote.credit sr.oldOpening)
              sr.inputNote.refund)
          rw [parseWordTag?_wordTag] at hRo1
          dsimp only at hRo1
          have hStep :
              ((ProbComp.eval (lookupOrSampleTarget
                (AnonymousToken.Conservation.wordTag
                  (com n ck sr.inputNote.nullifier sr.inputNote.context
                    sr.inputNote.credit sr.oldOpening)
                  sr.inputNote.refund) roCache)).bind fun p =>
                if sys.wordCheck n pk (encBitString tLen p.1) (decodePreimageWord sr.signature) then
                  (ProbComp.eval (lookupOrSampleTarget
                    (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) p.2)).map
                    fun y₂ =>
                    (encOption encBits (some (encOption encBits
                      ((tbl (BitString.ofList tLen (encBitString tLen y₂.1))).map Subtype.val))),
                      (filterBadBitCache parseWordTag? y₂.2,
                        (filterGoodBitCache parseWordTag? y₂.2,
                          accepted.map (mapWordRequestSig wordToSig) ++
                            [mapWordRequestSig wordToSig (.spend sr)])))
                else PMF.pure (encOption encBits none,
                  (filterBadBitCache parseWordTag? p.2,
                    (filterGoodBitCache parseWordTag? p.2,
                      accepted.map (mapWordRequestSig wordToSig))))) =
              ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
                (filterGoodBitCache parseWordTag? roCache))).bind fun yg =>
                if (toBoundedTyped sys n bound).check pk yg.1 (wordToSig sr.signature) then
                  (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                    (sr.changeCommitment, sr.refund) yg.2)).map fun yg₂ =>
                    (encOption encBits (some (encOption encBits ((tbl yg₂.1).map Subtype.val))),
                      (filterBadBitCache parseWordTag? roCache,
                        (yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.spend sr)])))
                else PMF.pure (encOption encBits none,
                  (filterBadBitCache parseWordTag? roCache,
                    (yg.2, accepted.map (mapWordRequestSig wordToSig))))) := by
            have hL1 :
                ((ProbComp.eval (lookupOrSampleTarget
                  (AnonymousToken.Conservation.wordTag
                    (com n ck sr.inputNote.nullifier sr.inputNote.context
                      sr.inputNote.credit sr.oldOpening)
                    sr.inputNote.refund) roCache)).bind fun p =>
                  if sys.wordCheck n pk (encBitString tLen p.1)
                      (decodePreimageWord sr.signature) then
                    (ProbComp.eval (lookupOrSampleTarget
                      (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) p.2)).map
                      fun y₂ =>
                      (encOption encBits (some (encOption encBits
                        ((tbl (BitString.ofList tLen (encBitString tLen y₂.1))).map Subtype.val))),
                        (filterBadBitCache parseWordTag? y₂.2,
                          (filterGoodBitCache parseWordTag? y₂.2,
                            accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)])))
                  else PMF.pure (encOption encBits none,
                    (filterBadBitCache parseWordTag? p.2,
                      (filterGoodBitCache parseWordTag? p.2,
                        accepted.map (mapWordRequestSig wordToSig))))) =
                ((ProbComp.eval (lookupOrSampleTarget
                  (AnonymousToken.Conservation.wordTag
                    (com n ck sr.inputNote.nullifier sr.inputNote.context
                      sr.inputNote.credit sr.oldOpening)
                    sr.inputNote.refund) roCache)).map
                  fun yr => (yr.1,
                    (filterGoodBitCache parseWordTag? yr.2,
                      filterBadBitCache parseWordTag? yr.2))).bind fun b =>
                  if (toBoundedTyped sys n bound).check pk b.1 (wordToSig sr.signature) then
                    (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                      (sr.changeCommitment, sr.refund) b.2.1)).map fun yg₂ =>
                      (encOption encBits (some (encOption encBits ((tbl yg₂.1).map Subtype.val))),
                        (b.2.2, (yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.spend sr)])))
                  else PMF.pure (encOption encBits none,
                    (b.2.2, (b.2.1, accepted.map (mapWordRequestSig wordToSig)))) := by
              rw [PMF.bind_map]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
              dsimp only [Function.comp_def]
              have hchk :
                  (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature) =
                    sys.wordCheck n pk (encBitString tLen y₁)
                      (decodePreimageWord sr.signature) := by
                dsimp only [wordToSig]
                rw [toBoundedTyped_check_eq, hsigClip]
              rw [hchk]
              cases sys.wordCheck n pk (encBitString tLen y₁) (decodePreimageWord sr.signature)
              · rfl
              · simp only [↓reduceIte]
                have hRo2 := lookupOrSampleTarget_map_split tLen parseWordTag? wordTagEmbed hiff
                  ro₁ (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
                rw [parseWordTag?_wordTag] at hRo2
                dsimp only at hRo2
                have hL2 :
                    ((ProbComp.eval (lookupOrSampleTarget
                      (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) ro₁)).map
                      fun y₂ =>
                      (encOption encBits (some (encOption encBits
                        ((tbl (BitString.ofList tLen (encBitString tLen y₂.1))).map Subtype.val))),
                        (filterBadBitCache parseWordTag? y₂.2,
                          (filterGoodBitCache parseWordTag? y₂.2,
                            accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)])))) =
                    ((ProbComp.eval (lookupOrSampleTarget
                      (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) ro₁)).map
                      fun yr => (yr.1,
                        (filterGoodBitCache parseWordTag? yr.2,
                          filterBadBitCache parseWordTag? yr.2))).map fun yg₂ =>
                      (encOption encBits (some (encOption encBits ((tbl yg₂.1).map Subtype.val))),
                        (yg₂.2.2,
                          (yg₂.2.1,
                            accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)]))) := by
                  rw [PMF.map_comp]
                  refine PMF.map_congr_on_support _ _ _ fun ⟨y₂, _⟩ _ => ?_
                  rw [encBitString_apply, BitString.ofList_ofFn]
                  rfl
                rw [hL2, hRo2, PMF.map_comp]
                rfl
            rw [hL1, hRo1, PMF.bind_map]
            rfl
          have hL_goal :
              ((ProbComp.eval (lookupOrSampleTarget
                (AnonymousToken.Conservation.wordTag
                  (com n ck sr.inputNote.nullifier sr.inputNote.context
                    sr.inputNote.credit sr.oldOpening)
                  sr.inputNote.refund) roCache)).bind fun a =>
                PMF.map (fun (p : List Bool × S₁) => (p.1, repState p.2))
                  (PMF.map (fun (rs : Option (List Bool) × S₁) =>
                    (encOption encBits rs.1, rs.2))
                    (if sys.wordCheck n pk (encBitString tLen a.1)
                        (decodePreimageWord sr.signature) then
                      (ProbComp.eval (lookupOrSampleTarget
                        (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund)
                        a.2)).bind fun a₂ =>
                        PMF.pure (some (encOption encBits
                          ((tbl (BitString.ofList tLen (encBitString tLen a₂.1))).map Subtype.val)),
                          (a₂.2, accepted ++ [.spend sr]))
                    else PMF.pure (none, (a.2, accepted))))) =
              ((ProbComp.eval (lookupOrSampleTarget
                (AnonymousToken.Conservation.wordTag
                  (com n ck sr.inputNote.nullifier sr.inputNote.context
                    sr.inputNote.credit sr.oldOpening)
                  sr.inputNote.refund) roCache)).bind fun p =>
                if sys.wordCheck n pk (encBitString tLen p.1)
                    (decodePreimageWord sr.signature) then
                  (ProbComp.eval (lookupOrSampleTarget
                    (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) p.2)).map
                    fun y₂ =>
                    (encOption encBits (some (encOption encBits
                      ((tbl (BitString.ofList tLen (encBitString tLen y₂.1))).map Subtype.val))),
                      (filterBadBitCache parseWordTag? y₂.2,
                        (filterGoodBitCache parseWordTag? y₂.2,
                          accepted.map (mapWordRequestSig wordToSig) ++
                            [mapWordRequestSig wordToSig (.spend sr)])))
                else PMF.pure (encOption encBits none,
                  (filterBadBitCache parseWordTag? p.2,
                    (filterGoodBitCache parseWordTag? p.2,
                      accepted.map (mapWordRequestSig wordToSig))))) := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
            dsimp only
            cases sys.wordCheck n pk (encBitString tLen y₁) (decodePreimageWord sr.signature)
            · simp [repState, PMF.pure_map]
            · simp only [↓reduceIte, repState, PMF.map_bind, PMF.pure_map,
                encBitString_apply, BitString.ofList_ofFn, Option.map_subtype, Option.map_id_fun',
                id_eq, encOption_some, encBits_apply, List.map_append, List.map_cons,
                List.map_nil]
              exact PMF.bind_pure_comp _ _
          have hR_goal :
              ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
                (filterGoodBitCache parseWordTag? roCache))).bind fun yg =>
                if (toBoundedTyped sys n bound).check pk yg.1 (wordToSig sr.signature) then
                  (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                    (sr.changeCommitment, sr.refund) yg.2)).map fun yg₂ =>
                    (encOption encBits (some (encOption encBits ((tbl yg₂.1).map Subtype.val))),
                      (filterBadBitCache parseWordTag? roCache,
                        (yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.spend sr)])))
                else PMF.pure (encOption encBits none,
                  (filterBadBitCache parseWordTag? roCache,
                    (yg.2, accepted.map (mapWordRequestSig wordToSig))))) =
              ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
                (filterGoodBitCache parseWordTag? roCache))).bind fun a =>
                PMF.map (fun rs => (encOption encBits (rs.1.map sigToWord),
                    (filterBadBitCache parseWordTag? roCache, rs.2)))
                  (if (toBoundedTyped sys n bound).check pk a.1 (wordToSig sr.signature) then
                    (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                      (sr.changeCommitment, sr.refund) a.2)).bind fun a₂ =>
                      PMF.pure (some (tbl a₂.1),
                        (a₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig (.spend sr)]))
                  else PMF.pure (none,
                    (a.2, accepted.map (mapWordRequestSig wordToSig))))) := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
            dsimp only
            cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature)
            · simp [sigToWord, PMF.pure_map]
            · simp only [↓reduceIte, sigToWord, PMF.map_bind, PMF.pure_map, Option.map_subtype,
                Option.map_id_fun', id_eq, encOption_some, encBits_apply]
              exact (PMF.bind_pure_comp _ _).symm
          dsimp only [AnonymousToken.Conservation.SpendRequest.inputNote] at hL_goal hStep hR_goal ⊢
          conv_lhs => dsimp only [AnonymousToken.Credit.target]
          simpa only [repState, sigToWord, mapWordRequestSig, List.map_append,
            List.map_cons, List.map_nil] using hL_goal.trans (hStep.trans hR_goal)
        · simp [hguard, sigToWord, PMF.pure_map]
    · dsimp only [lhsOuter, rhsOuter, romExtractedIssuerHandler, repState,
        ← eval_lookupOrSampleTarget]
      have hStep := lookupOrSampleTarget_hashStep_eq parseWordTag? wordTagEmbed hiff
        (List.map (mapWordRequestSig wordToSig)) roCache accepted w
      simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_comp,
        Function.comp_def, ← eval_lookupOrSampleTarget]
      cases hp : parseWordTag? w with
      | some mr =>
        rw [hp] at hStep
        simpa only [repState] using hStep
      | none =>
        rw [hp] at hStep
        simpa only [repState] using hStep

private theorem saltedTyped_embed_injective (sLen : ℕ) :
    Function.Injective
      (fun p : (List Bool × ℕ) × BitString sLen =>
        encPair encBits encBits
          (AnonymousToken.Conservation.wordTag p.1.1 p.1.2, encBitString sLen p.2)) := by
  intro a b h
  rcases Prod.ext_iff.mp ((encPair encBits encBits).injective h) with ⟨hTag, hSalt⟩
  exact Prod.ext (AnonymousToken.Conservation.wordTag_injective hTag)
    ((encBitString sLen).injective hSalt)

private def saltedWordTagEmbed (sLen : ℕ) : ((List Bool × ℕ) × BitString sLen) ↪ List Bool :=
  ⟨fun p =>
    encPair encBits encBits
      (AnonymousToken.Conservation.wordTag p.1.1 p.1.2, encBitString sLen p.2),
    saltedTyped_embed_injective sLen⟩

private theorem parseSaltedTagQuery?_iff_saltedWordTagEmbed (sLen : ℕ) (w : List Bool)
    (q : (List Bool × ℕ) × BitString sLen) :
    parseSaltedTagQuery? sLen w = some q ↔ w = saltedWordTagEmbed sLen q :=
  parseSaltedTagQuery?_eq_some_iff sLen w q.1.1 q.1.2 q.2

private theorem clipPreimageWord_decodeSaltedSig_eq (sLen bound : ℕ) {sig : List Bool}
    (hbound : sig.length ≤ bound) :
    (clipPreimageWord bound (decodeSaltedSig sLen sig).2).map Subtype.val =
      (decodeSaltedSig sLen sig).2 := by
  apply clipPreimageWord_map_val_eq
  intro s hs
  exact (decodeSaltedSig_snd_length_le sLen sig hs).trans hbound

private theorem eval_saltedCommitmentBindingReductionWord_eq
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
  let saltedTagEmbed := saltedWordTagEmbed sLen
  have hiff := parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen
  let wordToSig : List Bool → BitString sLen × Option (BoundedWord bound) :=
    fun sigWord =>
      let d := decodeSaltedSig sLen sigWord
      (d.1, clipPreimageWord bound d.2)
  let sigToWord : (BitString sLen × Option (BoundedWord bound)) → List Bool :=
    fun sx => encPair encBits (encOption encBits) (encBitString sLen sx.1, sx.2.map Subtype.val)
  let repState :
      (List (List Bool × List Bool) × List WordConservationRequest) →
      List (List Bool × BitString tLen) ×
        (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (BitString sLen × Option (BoundedWord bound)))) :=
    fun (roCache, accepted) =>
      (filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache,
        (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen roCache,
          accepted.map (mapWordRequestSig wordToSig)))
  dsimp only [saltedCommitmentBindingReductionWord, saltedCommitmentBindingReduction]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  have hL_run :
      ProbComp.eval
          (ProbOracleComp.runState (A n (AnonymousToken.encWordPair (pk, ck)))
            (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk))) ([], [])) =
        ProbOracleComp.runWith
          (fun q st =>
            ProbComp.eval (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk)) q st))
          (A n (AnonymousToken.encWordPair (pk, ck))) ([], []) := by
    dsimp only [ProbOracleComp.runState]
    exact ProbOracleComp.eval_run_interpret_eq_runWith _ _ _
  have hR_run :
      ProbComp.eval
          (((saltedTypedAdversary sys saltLen bound A n ck pk).runState
            (saltedBindingHandler (com n ck) (toBoundedTyped sys n bound) (pk, sk))).run
            ([], [])) =
        ProbOracleComp.runWith
          (fun q st =>
            ProbComp.eval
              (saltedBindingHandler (com n ck) (toBoundedTyped sys n bound) (pk, sk) q st))
          (saltedTypedAdversary sys saltLen bound A n ck pk) ([], []) :=
    ProbOracleComp.eval_run_interpret_eq_runWith _ _ _
  rw [hL_run, hR_run]
  unfold saltedTypedAdversary
  rw [eval_runWith_wordAdversaryToTyped]
  let lhsStep : Bool × List Bool →
      (List (List Bool × List Bool) × List WordConservationRequest) →
      PMF (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
    fun q st => ProbComp.eval (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk)) q st)
  let rhsOuter :=
    saltedBindingHandler (Salt := BitString sLen) (com n ck)
      (toBoundedTyped sys n bound) (pk, sk)
  let rhsStep : Bool × List Bool →
      (List (List Bool × BitString tLen) ×
        (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (BitString sLen × Option (BoundedWord bound))))) →
      PMF (List Bool ×
        (List (List Bool × BitString tLen) ×
          (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
            List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (BitString sLen × Option (BoundedWord bound)))))) :=
    fun q st =>
      match q with
      | (true, w) =>
        match parseSaltedTagQuery? sLen w with
        | some mr =>
          (ProbComp.eval (rhsOuter (Sum.inr mr) st.2)).map fun ys =>
            (encBitString tLen ys.1, (st.1, ys.2))
        | none =>
          match st.1.lookup w with
          | some y => PMF.pure (encBitString tLen y, st)
          | none =>
            (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
              (encBitString tLen y, ((w, y) :: st.1, st.2))
      | (false, w) =>
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        (ProbComp.eval (rhsOuter (Sum.inl (mapWordRequestSig wordToSig req)) st.2)).map
          fun rs => (encOption encBits (rs.1.map sigToWord), (st.1, rs.2))
  have hMap :
      (ProbOracleComp.runWith lhsStep (A n (AnonymousToken.encWordPair (pk, ck))) ([], [])).map
          (fun p => (p.1, repState p.2)) =
        ProbOracleComp.runWith rhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
          ([], ([], [])) := by
    refine runWith_map_of_queriesSatisfy lhsStep rhsStep
      (fun (roCache, _) => WordRoCacheInv tLen roCache) repState
      (fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound)
      (fun q ⟨roCache, accepted⟩ hQ hRoInv => ?_)
      (hboundSig pk sk hkeys) (fun _ hmem => False.elim (List.not_mem_nil hmem))
    have hSampleInv :
        ∀ (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
          (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest),
          WordRoCacheInv tLen ro0 →
          ((ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
            (ProbComp.eval (lookupOrSampleWord tLen
              (encPair encBits encBits
                (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r))
              ro0)).bind fun (y, ro') =>
              (ProbComp.eval (sys.invert n sk y)).bind fun xOpt =>
                PMF.pure
                  (encOption encBits
                    (some (encPair encBits (encOption encBits) (r, xOpt))),
                    (ro', acc0 ++ [reqItem]))).map
            (fun p => (p.1, repState p.2)) =
          (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
            (ProbComp.eval (lookupOrSampleTarget (tgt, s)
              (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen ro0))).bind
              fun (yb, good') =>
                (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb)).bind fun xOpt' =>
                  PMF.pure
                    (encOption encBits (some (sigToWord (s, xOpt'))),
                      (filterBadWordCache (parseSaltedTagQuery? sLen) tLen ro0,
                        (good',
                          acc0.map (mapWordRequestSig wordToSig) ++
                            [mapWordRequestSig wordToSig reqItem]))) := by
      intro tgt ro0 acc0 reqItem hro0
      rw [← eval_sampleList_map_ofList sLen, PMF.bind_map, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hrLen : r.length = sLen := by
        rw [BitString.eval_sampleList] at hr
        exact BitString.length_of_mem_support_uniformList hr
      let s : BitString sLen := BitString.ofList sLen r
      have hsEq : encBitString sLen s = r := by
        simpa only [encBitString_apply, s] using BitString.ofFn_ofList hrLen
      let qW :=
        encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r)
      have hq : parseSaltedTagQuery? sLen qW = some (tgt, s) :=
        (hiff qW (tgt, s)).mpr
          (congrArg (fun x =>
            encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, x))
            hsEq.symm)
      have hRo :=
        lookupOrSampleWord_map_ofList tLen (parseSaltedTagQuery? sLen) saltedTagEmbed hiff ro0 qW
      rw [hq] at hRo
      dsimp only at hRo
      have hInvBind :
          ((ProbComp.eval (lookupOrSampleWord tLen qW ro0)).bind fun (y, ro') =>
            (ProbComp.eval (sys.invert n sk y)).bind fun xOpt =>
              PMF.pure
                (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
                  (ro', acc0 ++ [reqItem]))).map (fun p => (p.1, repState p.2)) =
          ((ProbComp.eval (lookupOrSampleWord tLen qW ro0)).map
            (fun yr => (BitString.ofList tLen yr.1,
              (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
                filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))).bind
            fun (yb, good', bad') =>
              (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb)).bind fun xOpt' =>
                PMF.pure
                  (encOption encBits (some (sigToWord (s, xOpt'))),
                    (bad', (good',
                      acc0.map (mapWordRequestSig wordToSig) ++
                        [mapWordRequestSig wordToSig reqItem]))) := by
        simp only [toBoundedTyped, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
        have hyLen : y.length = tLen := (lookupOrSampleWord_support_eq hro0 hy).1
        have hyEq : encBitString tLen (BitString.ofList tLen y) = y := by
          simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
        dsimp only
        rw [hyEq]
        refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
        have hclip : (clipPreimageWord bound xOpt).map Subtype.val = xOpt := by
          cases xOpt with
          | none => rfl
          | some pre =>
            have hpre := (sysInvBound_spec sys n hkeys
              (BitString.ofList tLen y) (hyEq.symm ▸ hxOpt)).trans hboundInv
            simp [clipPreimageWord, hpre]
        simp only [PMF.pure_map, repState, sigToWord, hsEq, hclip, List.map_append,
          List.map_cons, List.map_nil]
      rw [hInvBind, hRo, PMF.bind_map]
      rfl
    have hSampleInvSupp :
        ∀ (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
          (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest),
          WordRoCacheInv tLen ro0 →
          ∀ (a : List Bool) (s₁' : List (List Bool × List Bool) × List WordConservationRequest),
            (a, s₁') ∈
              ((ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
                (ProbComp.eval (lookupOrSampleWord tLen
                  (encPair encBits encBits
                    (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r))
                  ro0)).bind fun (y, ro') =>
                  (ProbComp.eval (sys.invert n sk y)).bind fun xOpt =>
                    PMF.pure
                      (encOption encBits
                        (some (encPair encBits (encOption encBits) (r, xOpt))),
                        (ro', acc0 ++ [reqItem]))).support →
            WordRoCacheInv tLen s₁'.1 := by
      intro tgt ro0 acc0 reqItem hro0 a s₁' hs₁'
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
      rcases hs₁' with ⟨r, _, ⟨y, ro'⟩, hy, xOpt, _, _, hsEq⟩
      cases hsEq
      exact (lookupOrSampleWord_support_eq hro0 hy).2
    rcases q with ⟨isHash, w⟩
    cases isHash
    · constructor
      · dsimp only [lhsStep, rhsStep, rhsOuter, saltedBindingHandlerWord, saltedBindingHandler]
        dsimp only at hQ
        cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
        | issue ir =>
          dsimp only [mapWordRequestSig]
          by_cases hcond : decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening =
              ir.commitment) = true
          · simp only [Bool.false_eq_true, hcond, ↓reduceIte, ProbComp.eval_bind,
              ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
              repState, Option.map_some, List.map_append, List.map_cons, List.map_nil,
              mapWordRequestSig]
            have hS := hSampleInv (ir.commitment, 0) roCache accepted (.issue ir) hRoInv
            simp only [PMF.map_bind, PMF.pure_map, repState, List.map_append, List.map_cons,
              List.map_nil, mapWordRequestSig] at hS
            exact hS
          · simp [hcond, repState, PMF.pure_map]
        | spend sr =>
          dsimp only [mapWordRequestSig]
          have hspent :
              AnonymousToken.Conservation.hasSpentNullifier
                  (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier =
                AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier :=
            hasSpentNullifier_map_mapWordRequestSig wordToSig accepted sr.ctx sr.nullifier
          have hsigLen : sr.signature.length ≤ bound := by
            simpa only [hdec, reqToSpendDefault] using hQ
          by_cases hcond :
              (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                  sr.changeCommitment) &&
                decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier) =
                true
          · have hcond' :
                (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                    sr.changeCommitment) &&
                  decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                  !AnonymousToken.Conservation.hasSpentNullifier
                    (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier) = true := by
              simpa only [hspent] using hcond
            simp only [Bool.false_eq_true, hcond, hcond', ↓reduceIte, ProbComp.eval_bind,
              PMF.map_bind, repState, AnonymousToken.Credit.target,
              AnonymousToken.Conservation.SpendRequest.inputNote]
            have hsaltEq :
                encBitString sLen (decodeSaltedSig sLen sr.signature).1 =
                  (parseSaltedSigWord sLen sr.signature).1 := by
              rw [decodeSaltedSig_eq_parse]
              simpa only [encBitString_apply] using
                BitString.ofFn_ofList (parseSaltedSigWord_length sLen sr.signature)
            have hclipEq :
                (clipPreimageWord bound (decodeSaltedSig sLen sr.signature).2).map Subtype.val =
                  (parseSaltedSigWord sLen sr.signature).2 := by
              rw [parseSaltedSigWord_snd_eq_decode]
              exact clipPreimageWord_decodeSaltedSig_eq sLen bound hsigLen
            let tgt1 := com n ck sr.nullifier sr.ctx sr.oldCredit sr.oldOpening
            let qW1 :=
              encPair encBits encBits
                (AnonymousToken.Conservation.wordTag tgt1 sr.oldRefund,
                  (parseSaltedSigWord sLen sr.signature).1)
            have hq1 :
                parseSaltedTagQuery? sLen qW1 =
                  some ((tgt1, sr.oldRefund), (wordToSig sr.signature).1) :=
              (hiff qW1 ((tgt1, sr.oldRefund), (wordToSig sr.signature).1)).mpr
                (congrArg (fun x =>
                  encPair encBits encBits
                    (AnonymousToken.Conservation.wordTag tgt1 sr.oldRefund, x))
                  hsaltEq.symm)
            have hRo1 :=
              lookupOrSampleWord_map_ofList tLen (parseSaltedTagQuery? sLen) saltedTagEmbed hiff
                roCache qW1
            rw [hq1] at hRo1
            dsimp only at hRo1
            have hL_goal :
                ((ProbComp.eval (lookupOrSampleWord tLen qW1 roCache)).bind fun (y₁, ro₁) =>
                  PMF.map (fun p => (p.1, repState p.2))
                    (ProbComp.eval
                      (if sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2 = true
                      then do
                        let r ← BitString.sampleList sLen
                        let __x ← lookupOrSampleWord tLen
                          (encPair encBits encBits
                            (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund, r))
                          ro₁
                        let xOpt ← sys.invert n sk __x.1
                        pure (encOption encBits
                          (some (encPair encBits (encOption encBits) (r, xOpt))),
                          (__x.2, accepted ++ [.spend sr]))
                      else pure (encOption encBits none, (ro₁, accepted))))) =
                ((ProbComp.eval (lookupOrSampleWord tLen qW1 roCache)).bind fun (y₁, ro₁) =>
                  if sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2 = true then
                    (ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
                      (ProbComp.eval (lookupOrSampleWord tLen
                        (encPair encBits encBits
                          (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund, r))
                        ro₁)).bind fun (y₂, ro₂) =>
                        (ProbComp.eval (sys.invert n sk y₂)).bind fun xOpt =>
                          PMF.pure
                            (encOption encBits
                              (some (encPair encBits (encOption encBits) (r, xOpt))),
                              (ro₂, accepted ++ [.spend sr]))
                  else PMF.pure (encOption encBits none, (ro₁, accepted))).map
                  (fun p => (p.1, repState p.2)) := by
              rw [PMF.map_bind]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
              dsimp only
              cases sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2
              · simp [ProbComp.eval_pure, PMF.pure_map, repState]
              · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
            have hStep1 :
                ((ProbComp.eval (lookupOrSampleWord tLen qW1 roCache)).bind fun (y₁, ro₁) =>
                  if sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2 = true then
                    (ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
                      (ProbComp.eval (lookupOrSampleWord tLen
                        (encPair encBits encBits
                          (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund, r))
                        ro₁)).bind fun (y₂, ro₂) =>
                        (ProbComp.eval (sys.invert n sk y₂)).bind fun xOpt =>
                          PMF.pure
                            (encOption encBits
                              (some (encPair encBits (encOption encBits) (r, xOpt))),
                              (ro₂, accepted ++ [.spend sr]))
                  else PMF.pure (encOption encBits none, (ro₁, accepted))).map
                  (fun p => (p.1, repState p.2)) =
                ((ProbComp.eval (lookupOrSampleWord tLen qW1 roCache)).map
                  (fun yr => (BitString.ofList tLen yr.1,
                    (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
                      filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))).bind
                  fun (yb₁, good₁, bad₁) =>
                    if (toBoundedTyped sys n bound).check pk yb₁ (wordToSig sr.signature).2 =
                        true then
                      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
                        (ProbComp.eval (lookupOrSampleTarget
                          ((sr.changeCommitment, sr.refund), s) good₁)).bind fun (yb₂, good₂) =>
                          (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb₂)).bind
                            fun xOpt' =>
                              PMF.pure
                                (encOption encBits (some (sigToWord (s, xOpt'))),
                                  (bad₁, (good₂,
                                    accepted.map (mapWordRequestSig wordToSig) ++
                                      [mapWordRequestSig wordToSig (.spend sr)])))
                    else
                      PMF.pure (encOption encBits none,
                        (bad₁, (good₁, accepted.map (mapWordRequestSig wordToSig)))) := by
              rw [PMF.map_bind, PMF.bind_map]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ hy₁ => ?_
              have hy₁Supp := lookupOrSampleWord_support_eq hRoInv hy₁
              have hy₁Eq : encBitString tLen (BitString.ofList tLen y₁) = y₁ := by
                simpa only [encBitString_apply] using BitString.ofFn_ofList hy₁Supp.1
              have hChkEq :
                  (toBoundedTyped sys n bound).check pk (BitString.ofList tLen y₁)
                      (wordToSig sr.signature).2 =
                    sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2 := by
                rw [toBoundedTyped_check_eq, hy₁Eq]
                exact congrArg (sys.wordCheck n pk y₁) hclipEq
              dsimp only [Function.comp_def]
              rw [← hChkEq]
              cases (toBoundedTyped sys n bound).check pk (BitString.ofList tLen y₁)
                  (wordToSig sr.signature).2
              · simp [repState, PMF.pure_map]
              · simp only [↓reduceIte, wordToSig, repState]
                exact hSampleInv (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr)
                  hy₁Supp.2
            have hR_goal :
                ((ProbComp.eval (lookupOrSampleWord tLen qW1 roCache)).map
                  (fun yr => (BitString.ofList tLen yr.1,
                    (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
                      filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))).bind
                  (fun (yb₁, good₁, bad₁) =>
                    if (toBoundedTyped sys n bound).check pk yb₁ (wordToSig sr.signature).2 =
                        true then
                      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
                        (ProbComp.eval (lookupOrSampleTarget
                          ((sr.changeCommitment, sr.refund), s) good₁)).bind fun (yb₂, good₂) =>
                          (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb₂)).bind
                            fun xOpt' =>
                              PMF.pure
                                (encOption encBits (some (sigToWord (s, xOpt'))),
                                  (bad₁, (good₂,
                                    accepted.map (mapWordRequestSig wordToSig) ++
                                      [mapWordRequestSig wordToSig (.spend sr)])))
                    else
                      PMF.pure (encOption encBits none,
                        (bad₁, (good₁, accepted.map (mapWordRequestSig wordToSig))))) =
                ((ProbComp.eval (lookupOrSampleTarget
                    ((tgt1, sr.oldRefund), (wordToSig sr.signature).1)
                    (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen roCache))).bind
                  fun (y₁, good₁) =>
                    PMF.map
                      (fun rs => (encOption encBits (rs.1.map sigToWord),
                        (filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache, rs.2)))
                      (ProbComp.eval
                        (if (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 =
                            true then do
                          let s ← $ᵗ BitString sLen
                          let __x ← lookupOrSampleTarget
                            ((sr.changeCommitment, sr.refund), s) good₁
                          let xOpt ← (toBoundedTyped sys n bound).invert sk __x.1
                          pure (some (s, xOpt), __x.2,
                            accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)])
                        else pure (none, good₁,
                          accepted.map (mapWordRequestSig wordToSig))))) := by
              rw [hRo1, PMF.bind_map]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
              dsimp only [Function.comp_def]
              cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2
              · simp [ProbComp.eval_pure, PMF.pure_map]
              · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, Option.map_some]
            dsimp only [repState, mapWordRequestSig, sLen, tLen, tgt1, qW1, wordToSig, sigToWord]
              at hL_goal hStep1 hR_goal ⊢
            exact hL_goal.trans (hStep1.trans hR_goal)
          · have hcond' :
                (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                    sr.changeCommitment) &&
                  decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                  !AnonymousToken.Conservation.hasSpentNullifier
                    (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier) =
                  false := by
              simpa only [hspent] using Bool.eq_false_iff.mpr hcond
            simp [hcond, hcond', repState, PMF.pure_map]
      · intro a s₁' hs₁'
        dsimp only [lhsStep, saltedBindingHandlerWord] at hs₁'
        simp only [Bool.false_eq_true, ↓reduceIte] at hs₁'
        cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w <;>
          simp only [hdec] at hs₁'
        · rename_i ir
          by_cases hcond : decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening =
              ir.commitment) = true
          · simp only [hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hs₁'
            exact hSampleInvSupp (ir.commitment, 0) roCache accepted (.issue ir) hRoInv a s₁' hs₁'
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨_, rfl⟩
            exact hRoInv
        · rename_i sr
          by_cases hcond :
              (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                  sr.changeCommitment) &&
                decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier) =
                true
          · simp only [hcond, ↓reduceIte, ProbComp.eval_bind] at hs₁'
            rw [PMF.mem_support_bind_iff] at hs₁'
            rcases hs₁' with ⟨⟨y₁, ro₁⟩, hy₁, hrem⟩
            have hy₁Inv := (lookupOrSampleWord_support_eq hRoInv hy₁).2
            cases hchk : sys.wordCheck n pk y₁ (parseSaltedSigWord (saltLen n) sr.signature).2
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hrem
              rcases hrem with ⟨_, rfl⟩
              exact hy₁Inv
            · simp only [hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hrem
              exact hSampleInvSupp (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr)
                hy₁Inv a s₁' hrem
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨_, rfl⟩
            exact hRoInv
    · constructor
      · dsimp only [lhsStep, rhsStep, rhsOuter, saltedBindingHandlerWord, saltedBindingHandler,
          repState]
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
        have hRo :=
          lookupOrSampleWord_map_ofList tLen (parseSaltedTagQuery? sLen) saltedTagEmbed hiff
            roCache w
        have hL :
            ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).bind fun yr =>
              PMF.pure (yr.1, (yr.2, accepted))).map (fun p =>
                (p.1,
                  (filterBadWordCache (parseSaltedTagQuery? sLen) tLen p.2.1,
                    (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen p.2.1,
                      p.2.2.map (mapWordRequestSig wordToSig))))) =
            ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
              (fun yr => (BitString.ofList tLen yr.1,
                (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
                  filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))).map
              fun b => (encBitString tLen b.1, (b.2.2, (b.2.1,
                accepted.map (mapWordRequestSig wordToSig)))) := by
          rw [PMF.map_bind, PMF.map_comp]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
          have hyLen := (lookupOrSampleWord_support_eq hRoInv hy).1
          have hyEq : encBitString tLen (BitString.ofList tLen y) = y := by
            simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
          simp only [PMF.pure_map, Function.comp_def, hyEq]
        cases hp : parseSaltedTagQuery? sLen w with
        | some mr =>
          rw [hp] at hRo
          dsimp only at hRo ⊢
          rw [hL, hRo, PMF.map_bind]
          simp only [PMF.pure_map]
          rw [PMF.map_comp, ← PMF.bind_pure_comp]
          rfl
        | none =>
          rw [hp] at hRo
          dsimp only at hRo ⊢
          rw [hL, hRo]
          cases (filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache).lookup w <;>
            simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]
      · intro a s₁' hs₁'
        dsimp only [lhsStep, saltedBindingHandlerWord] at hs₁'
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
        rcases hs₁' with ⟨⟨yW, ro'⟩, hsupp, _, hsEq⟩
        cases hsEq
        exact (lookupOrSampleWord_support_eq hRoInv hsupp).2
  have hMap' := congrArg (fun p => p.bind fun res =>
      PMF.pure (romFindBindingCollision (com n ck) res.2.2.2)) hMap
  simp only [PMF.bind_map, Function.comp_def] at hMap'
  trans ((ProbOracleComp.runWith lhsStep (A n (AnonymousToken.encWordPair (pk, ck)))
      ([], [])).bind fun a =>
    PMF.pure (romFindBindingCollision (com n ck) (repState a.2).2.2))
  · refine PMF.bind_congr_on_support _ _ _ fun ⟨_, ⟨ro', accepted⟩⟩ _ => ?_
    dsimp only [repState]
    exact congrArg PMF.pure
      (romFindBindingCollision_map_mapWordRequestSig wordToSig (com n ck) accepted).symm
  · refine hMap'.trans ?_
    simp only [PMF.bind_map, Function.comp_def]
    refine congr (congrArg PMF.bind ?_) rfl
    refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
    funext ⟨isHash, w⟩ st
    cases isHash with
    | false => rfl
    | true =>
      dsimp only [rhsStep]
      cases parseSaltedTagQuery? sLen w with
      | some _ => rfl
      | none => rfl

private theorem eval_saltedBindingWord_eq_romBindingExperiment
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (saltedScheme (toBoundedTyped sys n bound) (BitString (saltLen n)))
        (saltedTypedAdversary sys saltLen bound A n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => saltedCommitmentBindingReductionWord sys saltLen com A n ck)) := by
  rw [romBindingExperiment_saltedScheme_eq (com n ck) (wordNoteComScheme H n ck)
    (toBoundedTyped sys n bound) (saltedTypedAdversary sys saltLen bound A n ck)]
  simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [← eval_saltedCommitmentBindingReductionWord_eq sys saltLen com A n bound ck
    hboundInv hboundSig]

private theorem romBindingExperiment_wordSaltedScheme_eq_toTyped
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (saltedScheme (toBoundedTyped sys n bound) (BitString (saltLen n)))
        (saltedTypedAdversary sys saltLen bound A n ck) := by
  let tLen := sys.targetLen n
  let sLen := saltLen n
  let saltedTagEmbed := saltedWordTagEmbed sLen
  have hiff := parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen
  let wordToSig : List Bool → BitString sLen × Option (BoundedWord bound) :=
    fun sigWord =>
      let d := decodeSaltedSig sLen sigWord
      (d.1, clipPreimageWord bound d.2)
  let sigToWord : (BitString sLen × Option (BoundedWord bound)) → List Bool :=
    fun sx => encPair encBits (encOption encBits) (encBitString sLen sx.1, sx.2.map Subtype.val)
  let repState :
      (List (List Bool × BitString tLen) × List WordConservationRequest) →
      List (List Bool × BitString tLen) ×
        (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) (BitString sLen × Option (BoundedWord bound)))) :=
    fun (roCache, accepted) =>
      (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
        (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache,
          accepted.map (mapWordRequestSig wordToSig)))
  simp only [romBindingExperiment, runROMExtractedConservation, wordNoteComScheme,
    pairROMScheme, wordSaltedScheme, saltedScheme, toBoundedTyped,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let lhsOuter :=
    romExtractedIssuerHandler (com n ck)
      (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag) (pk, sk)
  let rhsOuter :=
    romExtractedIssuerHandler (com n ck)
      (saltedScheme (toBoundedTyped sys n bound) (BitString sLen)) (pk, sk)
  have hTyped := eval_runWith_toTyped (encBitString tLen) A n ck pk lhsOuter ([], [])
  have hSalted := eval_runWith_wordAdversaryToTyped tLen (parseSaltedTagQuery? sLen)
    sigToWord wordToSig A n ck pk rhsOuter ([], [])
  dsimp only [saltedTypedAdversary]
  change (ProbOracleComp.runWith lhsOuter (A.toTyped (encBitString tLen) n ck pk)
    ([], [])).bind _ =
    (ProbOracleComp.runWith rhsOuter (wordAdversaryToTyped tLen (parseSaltedTagQuery? sLen)
      sigToWord wordToSig A n ck pk) ([], [])).bind _
  rw [hTyped, hSalted]
  let S₁ := List (List Bool × BitString tLen) × List WordConservationRequest
  let S₂ := List (List Bool × BitString tLen) ×
    (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
        (List Bool) (BitString sLen × Option (BoundedWord bound))))
  let lhsBisimStep : Bool × List Bool → S₁ → PMF (List Bool × S₁) :=
    fun q st =>
      match q with
      | (true, w) => (lhsOuter (Sum.inr w) st).map fun yd => (encBitString tLen yd.1, yd.2)
      | (false, w) =>
        (lhsOuter (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st).map
          fun rs => (encOption encBits rs.1, rs.2)
  let rhsBisimStep : Bool × List Bool → S₂ → PMF (List Bool × S₂) :=
    fun q st =>
      match q with
      | (true, w) =>
        match parseSaltedTagQuery? sLen w with
        | some mr =>
          (rhsOuter (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
        | none =>
          match st.1.lookup w with
          | some y => PMF.pure (encBitString tLen y, st)
          | none =>
            (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
              (encBitString tLen y, ((w, y) :: st.1, st.2))
      | (false, w) =>
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        (rhsOuter (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
          (encOption encBits (rs.1.map sigToWord), (st.1, rs.2))
  have hBisim := runWith_map_of_queriesSatisfy (Query := Bool × List Bool)
    (spec := fun _ => List Bool) (S₁ := S₁) (S₂ := S₂) lhsBisimStep rhsBisimStep
    (fun _ => True) repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
        bound)
    (fun q ⟨roCache, accepted⟩ hQ _ => ?_) (hboundSig pk sk hkeys) (s₁ := ([], [])) trivial
  · have hBisim' := congrArg (fun p => p.bind fun (res : List Bool × S₂) =>
        PMF.pure ((wordNoteComScheme H n ck).isBindingCollision ()
          (romFindBindingCollision (com n ck) res.2.2.2))) hBisim
    have hrep0 : repState ([], []) = ([], ([], [])) := rfl
    simp only [PMF.bind_map, Function.comp_def, hrep0, wordNoteComScheme] at hBisim'
    simp only [PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
    trans ((ProbOracleComp.runWith lhsBisimStep (A n (AnonymousToken.encWordPair (pk, ck)))
        ([], [])).bind fun __x =>
      PMF.pure ((wordNoteComScheme H n ck).isBindingCollision ()
        (romFindBindingCollision (com n ck) (repState __x.2).2.2)))
    · refine PMF.bind_congr_on_support _ _ _ fun ⟨_, ⟨ro', accepted⟩⟩ _ => ?_
      simp only [wordNoteComScheme, repState, romFindBindingCollision_map_mapWordRequestSig]
    · dsimp only [wordNoteComScheme]
      refine hBisim'.trans ?_
      refine congr (congrArg PMF.bind ?_) rfl
      refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
      funext ⟨isHash, w⟩ st
      cases isHash with
      | false => rfl
      | true =>
        dsimp only [rhsBisimStep]
        cases parseSaltedTagQuery? sLen w with
        | some _ => rfl
        | none => rfl
  · refine ⟨?_, fun _ _ _ => trivial⟩
    have hSignStep :
        ∀ (tgt : List Bool × ℕ) (ro0 : List (List Bool × BitString tLen))
          (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest),
          PMF.map (fun p => (p.1, repState p.2))
            ((Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
              (wordInvTable sys n sk).bind fun f =>
                (ProbComp.eval (lookupOrSampleTarget
                  (encPair encBits encBits
                    (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, encBitString sLen r))
                  ro0)).bind fun (y, ro') =>
                  PMF.pure
                    (encOption encBits
                      (some (encPair encBits (encOption encBits) (encBitString sLen r, f y))),
                      (ro', acc0 ++ [reqItem]))) =
          (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
            (Probability.PMF.pi fun y : BitString tLen =>
              ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun tbl =>
              (ProbComp.eval (lookupOrSampleTarget (tgt, r)
                (filterGoodBitCache (parseSaltedTagQuery? sLen) ro0))).bind fun (y, good') =>
                PMF.pure
                  (encOption encBits (some (sigToWord (r, tbl y))),
                    (filterBadBitCache (parseSaltedTagQuery? sLen) ro0,
                      (good',
                        acc0.map (mapWordRequestSig wordToSig) ++
                          [mapWordRequestSig wordToSig reqItem]))) := by
      intro tgt ro0 acc0 reqItem
      rw [PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _
        fun (tbl : BitString tLen → Option (BoundedWord bound)) _ => ?_
      dsimp only [Function.comp_def]
      let qW :=
        encPair encBits encBits
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, encBitString sLen r)
      have hq : parseSaltedTagQuery? sLen qW = some (tgt, r) :=
        (hiff qW (tgt, r)).mpr rfl
      have hRo :=
        lookupOrSampleTarget_map_split tLen (parseSaltedTagQuery? sLen) saltedTagEmbed hiff ro0 qW
      rw [hq] at hRo
      dsimp only at hRo
      have hL :
          PMF.map (fun p => (p.1, repState p.2))
            ((ProbComp.eval (lookupOrSampleTarget qW ro0)).bind fun (y, ro') =>
              PMF.pure
                (encOption encBits
                  (some (encPair encBits (encOption encBits)
                    (encBitString sLen r, (tbl y).map Subtype.val))),
                  (ro', acc0 ++ [reqItem]))) =
          ((ProbComp.eval (lookupOrSampleTarget qW ro0)).map fun yr =>
            (yr.1, (filterGoodBitCache (parseSaltedTagQuery? sLen) yr.2,
              filterBadBitCache (parseSaltedTagQuery? sLen) yr.2))).map fun b =>
            (encOption encBits (some (sigToWord (r, tbl b.1))),
              (b.2.2, (b.2.1,
                acc0.map (mapWordRequestSig wordToSig) ++
                  [mapWordRequestSig wordToSig reqItem]))) := by
        simp only [PMF.map_bind, PMF.pure_map, repState, sigToWord, List.map_append, List.map_cons,
          List.map_nil]
        rw [PMF.map_comp]
        exact PMF.bind_pure_comp _ _
      rw [hL, hRo, PMF.map_comp]
      exact (PMF.bind_pure_comp _ _).symm
    rcases q with ⟨isHash, w⟩
    cases isHash
    · dsimp only [lhsBisimStep, rhsBisimStep, lhsOuter, rhsOuter, romExtractedIssuerHandler]
      cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        dsimp only [mapWordRequestSig]
        by_cases hcond : decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening =
            ir.commitment) = true
        · simp only [hcond, ↓reduceIte, interp_norm, pairROMScheme, wordSaltedScheme,
            saltedScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.map_bind, PMF.pure_map, ← eval_lookupOrSampleTarget]
          have hStep := hSignStep (ir.commitment, 0) roCache accepted (.issue ir)
          simp only [PMF.map_bind, PMF.pure_map] at hStep
          exact hStep
        · simp [hcond, repState, PMF.pure_map]
      | spend sr =>
        dsimp only [mapWordRequestSig]
        have hspent :
            AnonymousToken.Conservation.hasSpentNullifier
                (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier =
              AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier :=
          hasSpentNullifier_map_mapWordRequestSig wordToSig accepted sr.ctx sr.nullifier
        have hsigLen : sr.signature.length ≤ bound := by
          simpa only [hdec, reqToSpendDefault] using hQ
        by_cases hcond :
            (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                sr.changeCommitment) &&
              decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
              !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier) =
              true
        · have hcond' :
              (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                  sr.changeCommitment) &&
                decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                !AnonymousToken.Conservation.hasSpentNullifier
                  (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier) = true := by
            simpa only [hspent] using hcond
          have hclipEq :
              (clipPreimageWord bound (decodeSaltedSig sLen sr.signature).2).map Subtype.val =
                (decodeSaltedSig sLen sr.signature).2 :=
            clipPreimageWord_decodeSaltedSig_eq sLen bound hsigLen
          simp only [hcond, hcond', ↓reduceIte, interp_norm, pairROMScheme, wordSaltedScheme,
            saltedScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.map_bind, repState, ← eval_lookupOrSampleTarget,
            AnonymousToken.Credit.target]
          let tgt1 :=
            com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit sr.oldOpening
          let qW1 :=
            encPair encBits encBits
              (AnonymousToken.Conservation.wordTag tgt1 sr.inputNote.refund,
                encBitString sLen (decodeSaltedSig sLen sr.signature).1)
          have hq1 :
              parseSaltedTagQuery? sLen qW1 =
                some ((tgt1, sr.inputNote.refund), (wordToSig sr.signature).1) :=
            (hiff qW1 ((tgt1, sr.inputNote.refund), (wordToSig sr.signature).1)).mpr rfl
          have hRo1 :=
            lookupOrSampleTarget_map_split tLen (parseSaltedTagQuery? sLen) saltedTagEmbed hiff
              roCache qW1
          rw [hq1] at hRo1
          dsimp only at hRo1
          have hL_goal :
              ((ProbComp.eval (lookupOrSampleTarget qW1 roCache)).bind fun (y₁, ro₁) =>
                PMF.map (fun p => (p.1, repState p.2))
                  (PMF.map (fun rs => ((encOption encBits) rs.1, rs.2))
                    (if sys.wordCheck n pk (encBitString tLen y₁)
                        (decodeSaltedSig sLen sr.signature).2 = true then
                      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                        (wordInvTable sys n sk).bind fun f =>
                          (ProbComp.eval (lookupOrSampleTarget
                            (encPair encBits encBits
                              (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund,
                                encBitString sLen r))
                            ro₁)).bind fun (y₂, ro₂) =>
                            PMF.pure
                              (some (encPair encBits (encOption encBits)
                                (encBitString sLen r, f y₂)),
                                (ro₂, accepted ++ [.spend sr]))
                    else PMF.pure (none, (ro₁, accepted))))) =
              ((ProbComp.eval (lookupOrSampleTarget qW1 roCache)).bind fun (y₁, ro₁) =>
                if sys.wordCheck n pk (encBitString tLen y₁)
                    (decodeSaltedSig sLen sr.signature).2 = true then
                  (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                    (wordInvTable sys n sk).bind fun f =>
                      (ProbComp.eval (lookupOrSampleTarget
                        (encPair encBits encBits
                          (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund,
                            encBitString sLen r))
                        ro₁)).bind fun (y₂, ro₂) =>
                        PMF.pure
                          (encOption encBits
                            (some (encPair encBits (encOption encBits)
                              (encBitString sLen r, f y₂))),
                            (ro₂, accepted ++ [.spend sr]))
                else PMF.pure (encOption encBits none, (ro₁, accepted))).map
                (fun p => (p.1, repState p.2)) := by
            rw [PMF.map_bind]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
            dsimp only
            cases sys.wordCheck n pk (encBitString tLen y₁)
                (decodeSaltedSig sLen sr.signature).2
            · simp [repState, PMF.pure_map]
            · simp only [↓reduceIte, PMF.map_bind, PMF.pure_map]
          have hStep1 :
              PMF.map (fun p => (p.1, repState p.2))
                ((ProbComp.eval (lookupOrSampleTarget qW1 roCache)).bind fun (y₁, ro₁) =>
                  if sys.wordCheck n pk (encBitString tLen y₁)
                      (decodeSaltedSig sLen sr.signature).2 = true then
                    (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                      (wordInvTable sys n sk).bind fun f =>
                        (ProbComp.eval (lookupOrSampleTarget
                          (encPair encBits encBits
                            (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund,
                              encBitString sLen r))
                          ro₁)).bind fun (y₂, ro₂) =>
                          PMF.pure
                            (encOption encBits
                              (some (encPair encBits (encOption encBits)
                                (encBitString sLen r, f y₂))),
                              (ro₂, accepted ++ [.spend sr]))
                  else PMF.pure (encOption encBits none, (ro₁, accepted))) =
              (ProbComp.eval (lookupOrSampleTarget ((tgt1, sr.inputNote.refund),
                  (wordToSig sr.signature).1)
                  (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache))).bind fun (y₁, good₁) =>
                if (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 = true then
                  (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                    (Probability.PMF.pi fun y : BitString tLen =>
                      ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun tbl =>
                      (ProbComp.eval (lookupOrSampleTarget
                        ((sr.changeCommitment, sr.refund), r) good₁)).bind fun (y₂, good₂) =>
                        PMF.pure
                          (encOption encBits (some (sigToWord (r, tbl y₂))),
                            (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
                              (good₂,
                                accepted.map (mapWordRequestSig wordToSig) ++
                                  [mapWordRequestSig wordToSig (.spend sr)])))
                else
                  PMF.pure (encOption encBits none,
                    (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
                      (good₁, accepted.map (mapWordRequestSig wordToSig)))) := by
            have hL1 :
                PMF.map (fun p => (p.1, repState p.2))
                  ((ProbComp.eval (lookupOrSampleTarget qW1 roCache)).bind fun (y₁, ro₁) =>
                    if sys.wordCheck n pk (encBitString tLen y₁)
                        (decodeSaltedSig sLen sr.signature).2 = true then
                      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                        (wordInvTable sys n sk).bind fun f =>
                          (ProbComp.eval (lookupOrSampleTarget
                            (encPair encBits encBits
                              (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund,
                                encBitString sLen r))
                            ro₁)).bind fun (y₂, ro₂) =>
                            PMF.pure
                              (encOption encBits
                                (some (encPair encBits (encOption encBits)
                                  (encBitString sLen r, f y₂))),
                                (ro₂, accepted ++ [.spend sr]))
                    else PMF.pure (encOption encBits none, (ro₁, accepted))) =
                ((ProbComp.eval (lookupOrSampleTarget qW1 roCache)).map
                  (fun yr => (yr.1,
                    (filterGoodBitCache (parseSaltedTagQuery? sLen) yr.2,
                      filterBadBitCache (parseSaltedTagQuery? sLen) yr.2)))).bind
                  fun (y₁, good₁, bad₁) =>
                    if (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 =
                        true then
                      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                        (Probability.PMF.pi fun y : BitString tLen =>
                          ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind
                          fun tbl =>
                          (ProbComp.eval (lookupOrSampleTarget
                            ((sr.changeCommitment, sr.refund), r) good₁)).bind fun (y₂, good₂) =>
                            PMF.pure
                              (encOption encBits (some (sigToWord (r, tbl y₂))),
                                (bad₁,
                                  (good₂,
                                    accepted.map (mapWordRequestSig wordToSig) ++
                                      [mapWordRequestSig wordToSig (.spend sr)])))
                    else
                      PMF.pure (encOption encBits none,
                        (bad₁, (good₁, accepted.map (mapWordRequestSig wordToSig)))) := by
              rw [PMF.map_bind, PMF.bind_map]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
              have hChkEq :
                  (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 =
                    sys.wordCheck n pk (encBitString tLen y₁)
                      (decodeSaltedSig sLen sr.signature).2 := by
                rw [toBoundedTyped_check_eq]
                exact congrArg (sys.wordCheck n pk (encBitString tLen y₁)) hclipEq
              dsimp only [Function.comp_def]
              rw [← hChkEq]
              cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2
              · simp [repState, PMF.pure_map]
              · simp only [↓reduceIte, repState]
                exact hSignStep (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr)
            rw [hL1, hRo1, PMF.bind_map]
            rfl
          have hR_goal :
              ((ProbComp.eval (lookupOrSampleTarget ((tgt1, sr.inputNote.refund),
                  (wordToSig sr.signature).1)
                  (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache))).bind fun (y₁, good₁) =>
                if (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 = true then
                  (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                    (Probability.PMF.pi fun y : BitString tLen =>
                      ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun tbl =>
                      (ProbComp.eval (lookupOrSampleTarget
                        ((sr.changeCommitment, sr.refund), r) good₁)).bind fun (y₂, good₂) =>
                        PMF.pure
                          (encOption encBits (some (sigToWord (r, tbl y₂))),
                            (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
                              (good₂,
                                accepted.map (mapWordRequestSig wordToSig) ++
                                  [mapWordRequestSig wordToSig (.spend sr)])))
                else
                  PMF.pure (encOption encBits none,
                    (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
                      (good₁, accepted.map (mapWordRequestSig wordToSig))))) =
              ((ProbComp.eval (lookupOrSampleTarget ((tgt1, sr.inputNote.refund),
                  (wordToSig sr.signature).1)
                  (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache))).bind fun (y₁, good₁) =>
                PMF.map
                  (fun rs => (encOption encBits (rs.1.map sigToWord),
                    (filterBadBitCache (parseSaltedTagQuery? sLen) roCache, rs.2)))
                  (if (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2 =
                      true then
                    (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
                      (Probability.PMF.pi fun y : BitString tLen =>
                        ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun tbl =>
                        (ProbComp.eval (lookupOrSampleTarget
                          ((sr.changeCommitment, sr.refund), r) good₁)).bind fun (y₂, good₂) =>
                          PMF.pure
                            (some (r, tbl y₂),
                              (good₂,
                                accepted.map (mapWordRequestSig wordToSig) ++
                                  [mapWordRequestSig wordToSig (.spend sr)]))
                  else
                    PMF.pure (none, (good₁, accepted.map (mapWordRequestSig wordToSig))))) := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
            dsimp only
            cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2
            · simp [PMF.pure_map]
            · simp only [↓reduceIte, PMF.map_bind, PMF.pure_map, Option.map_some]
          dsimp only [repState, S₂, tgt1, qW1, sLen, tLen, wordToSig, sigToWord,
            AnonymousToken.Conservation.SpendRequest.inputNote, mapWordRequestSig,
            List.map_append, List.map_cons, List.map_nil] at hL_goal hStep1 hR_goal ⊢
          exact hL_goal.trans (hStep1.trans hR_goal)
        · have hcond' :
              (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
                  sr.changeCommitment) &&
                decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
                !AnonymousToken.Conservation.hasSpentNullifier
                  (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier) = false := by
            simpa only [hspent] using Bool.eq_false_iff.mpr hcond
          simp [hcond, hcond', repState, PMF.pure_map]
    · dsimp only [lhsBisimStep, rhsBisimStep, lhsOuter, rhsOuter, romExtractedIssuerHandler,
        repState, ← eval_lookupOrSampleTarget]
      have hStep := lookupOrSampleTarget_hashStep_eq (parseSaltedTagQuery? sLen) saltedTagEmbed hiff
        (List.map (mapWordRequestSig wordToSig)) roCache accepted w
      simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_comp,
        Function.comp_def, ← eval_lookupOrSampleTarget]
      cases hp : parseSaltedTagQuery? sLen w with
      | some mr =>
        rw [hp] at hStep
        simpa only [repState] using hStep
      | none =>
        rw [hp] at hStep
        simpa only [repState] using hStep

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
  have hcollPPT : IsPPT (encPair encBits encBits) collFinder :=
    (hredPPT.map AnonymousToken.Conservation.computableInPolyTime_noteCollisionToPair).isPPT
  have hcollNeg := hCR.negligible collFinder hcollPPT
  refine negligible_of_le hcollNeg fun n => ?_
  have hle :
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck))) true ≤
        (ProbComp.eval (Crypto.collisionGame H (fun _ _ => true) collFinder n)) true := by
    rw [Crypto.collisionGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ck _ => ?_
    simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme, collFinder,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun col _ => ?_
    cases hcol : (wordNoteComScheme H n ck).isBindingCollision () col
    · dsimp only [wordNoteComScheme] at hcol
      simp [hcol]
    · have hcol'' : (wordNoteComScheme H n ck).isBindingCollision () col = true := hcol
      dsimp only [wordNoteComScheme] at hcol''
      rw [isCollision_noteCollisionToPair H n ck col hcol]
      simp [hcol'']
  simpa only [Game.succProbability] using
    ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

private theorem exists_wordPreimageOptBound (sys : WordTrapdoorPreimageSystem) :
    ∃ optBound : ℕ → ℕ,
      ComputableInPolyTime optBound encUnary encUnary ∧
      ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ y : BitString (sys.targetLen n),
          ∀ xOpt ∈ (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support,
            (encOption encBits xOpt).length ≤ optBound n := by
  obtain ⟨keyBound, _, hkeyPoly, _, hkeyLen, _, _⟩ := sys.exists_bounds
  obtain ⟨ci, di, hinvLen⟩ := sys.invert_ppt.length_le
  let inBound : ℕ → ℕ := fun n => 2 * n + 1 + (2 * keyBound n + 1 + sys.targetLen n)
  let optBound : ℕ → ℕ := fun n => ci * (inBound n + 1) ^ di
  have htarget := sys.targetLen_poly
  refine ⟨optBound, by dsimp [optBound, inBound]; fun_prop, fun n keys hkeys y xOpt hxOpt => ?_⟩
  have hsk : keys.2.length ≤ keyBound n := (hkeyLen n keys hkeys).2
  have hin :
      (encPair encUnary (encPair encBits encBits)
        (n, keys.2, encBitString (sys.targetLen n) y)).length ≤ inBound n := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      encBitString_apply, List.length_ofFn, inBound]
    omega
  exact (hinvLen (n, keys.2, encBitString (sys.targetLen n) y) xOpt hxOpt).trans
    (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) di))

private theorem exists_wordDetScheme_sigBound (sys : WordTrapdoorPreimageSystem) :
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
  refine ⟨fun n _ => optBound n,
    hoptPoly.comp (ComputableInPolyTime.fst encUnary encUnary), ?_⟩
  intro n pk sk hkeys msg coins _ dCache sig dCache' hsupp
  dsimp only [wordDetScheme] at hkeys hsupp
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hkeys
  rw [PMF.mem_support_bind_iff] at hkeys
  rcases hkeys with ⟨keys, hkeysSupp, hkeys2⟩
  rw [PMF.mem_support_bind_iff] at hkeys2
  rcases hkeys2 with ⟨tbl, htblSupp, hkeys3⟩
  rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys3
  rcases hkeys3 with ⟨rfl, hskEq⟩
  dsimp only [wordInvTable, PMF.map_apply] at htblSupp
  rw [PMF.mem_support_map_iff] at htblSupp
  rcases htblSupp with ⟨bTbl, hbTblSupp, rfl⟩
  rw [Probability.PMF.mem_support_pi_iff] at hbTblSupp
  change (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
    (OracleComp.query msg >>= fun y =>
      pure (encOption encBits (sk.2 (encBitString (sys.targetLen n) y))))).run dCache).support
    at hsupp
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hsupp
  rw [PMF.mem_support_bind_iff] at hsupp
  rcases hsupp with ⟨⟨y, _⟩, _, hsupp2⟩
  rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp2
  rcases hsupp2 with ⟨hsigEq, _⟩
  dsimp only at hsigEq
  rw [hsigEq, hskEq]
  dsimp only
  have hMem := hbTblSupp (BitString.ofList (sys.targetLen n) (encBitString (sys.targetLen n) y))
  simp only [encBitString_apply, BitString.ofList_ofFn] at hMem ⊢
  change (encOption encBits ((bTbl y).map Subtype.val)).length ≤ optBound n
  rw [PMF.mem_support_map_iff] at hMem
  rcases hMem with ⟨xOpt, hxOptSupp, hxOptEq⟩
  rw [← hxOptEq]
  have hxEq : (clipPreimageWord (sysInvBound sys n) xOpt).map Subtype.val = xOpt := by
    cases xOpt with
    | none => rfl
    | some pre =>
      have hpre := sysInvBound_spec sys n hkeysSupp y hxOptSupp
      simp [clipPreimageWord, hpre]
  rw [hxEq]
  exact hoptLe n keys hkeysSupp y xOpt hxOptSupp

private theorem exists_wordSaltedScheme_sigBound (sys : WordTrapdoorPreimageSystem)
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
  have hsigPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
        AnonymousToken.encNatPair encUnary := by
    have hs := hsalt.comp (ComputableInPolyTime.fst encUnary encUnary)
    have ho := hoptPoly.comp (ComputableInPolyTime.fst encUnary encUnary)
    dsimp only [sigBound]
    fun_prop
  refine ⟨sigBound, hsigPoly, ?_⟩
  intro n pk sk hkeys msg coins hcoins dCache sig dCache' hsupp
  dsimp only [wordSaltedScheme] at hkeys hcoins hsupp
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hcoins
  let coins' : BitString (saltLen n) × (BitString (sys.targetLen n) → Option (List Bool)) := coins
  have hcoins' :
      coins' ∈
        ((Probability.PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
          (wordInvTable sys n sk).bind fun f => PMF.pure (r, f)).support := hcoins
  rw [PMF.mem_support_bind_iff] at hcoins'
  rcases hcoins' with ⟨r, _, hcoins2⟩
  rw [PMF.mem_support_bind_iff] at hcoins2
  rcases hcoins2 with ⟨tbl, htblSupp, hcoins3⟩
  rw [PMF.mem_support_pure_iff] at hcoins3
  have hcoinsEq : (r, tbl) = coins' := hcoins3.symm
  dsimp only [wordInvTable] at htblSupp
  rw [PMF.mem_support_map_iff] at htblSupp
  rcases htblSupp with ⟨bTbl, hbTblSupp, rfl⟩
  rw [Probability.PMF.mem_support_pi_iff] at hbTblSupp
  change (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
    (OracleComp.query (encPair encBits encBits (msg, encBitString (saltLen n) coins.1)) >>=
      fun y =>
        pure (encWordOptPair (encBitString (saltLen n) coins.1, coins.2 y)))).run
      dCache).support at hsupp
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hsupp
  rw [PMF.mem_support_bind_iff] at hsupp
  rcases hsupp with ⟨⟨y, _⟩, _, hsupp2⟩
  rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp2
  rcases hsupp2 with ⟨hsigEq, _⟩
  dsimp only at hsigEq
  have hMem := hbTblSupp y
  rw [PMF.mem_support_map_iff] at hMem
  rcases hMem with ⟨xOpt, hxOptSupp, hxOptEq⟩
  have hxEq : (clipPreimageWord (sysInvBound sys n) xOpt).map Subtype.val = xOpt := by
    cases xOpt with
    | none => rfl
    | some pre =>
      have hpre := sysInvBound_spec sys n hkeys y hxOptSupp
      simp [clipPreimageWord, hpre]
  have hyLen : (encOption encBits (coins'.2 y)).length ≤ optBound n := by
    have hc2 : coins'.2 y = xOpt := by
      rw [← hcoinsEq]
      dsimp only
      rw [← hxOptEq, hxEq]
    rw [hc2]
    exact hoptLe n (pk, sk) hkeys y xOpt hxOptSupp
  dsimp only [coins'] at hyLen
  rw [hsigEq]
  simp only [encWordOptPair, length_encPair, encBits_apply, encBitString_apply, List.length_ofFn,
    sigBound]
  omega

/-- Generic word-level credit conservation step in the extracted + ROM model: for any
`ROMSignature.EUFCMA` scheme whose verification oracle query and check are efficient, any
collision-resistant note commitment hash `H`, and any efficient binding-collision extractor `red`
matching `romBindingExperiment`, every oracle-PPT adversary has negligible advantage in
`romExtractedConservationWordGame`. -/
private theorem negligible_romExtractedConservationWord_of_eufCma
    {SK : Type} {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (Digest n)}
    (hEuf : Crypto.Protocols.ROMSignature.EUFCMA digestEncoding scheme)
    {H : List Bool → List Bool → List Bool}
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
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
  refine negligible_of_le (hforgeNeg.add hbindNeg) fun n => ?_
  have hbound :
      (romExtractedConservationWordGame digestEncoding scheme H A n) true ≤
        (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
          (sampledRomTargetForgerWord sigBound digestBound
            (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck A n)) true +
          ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
            ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
              (fun _ => red n ck))) true := by
    rw [romExtractedConservationWordGame,
      eval_wordEufCmaGame_sampledRomTargetForgerWord_eq (digestEncoding n) (scheme n)
        (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound
        digestBound A n]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun ck hck => ?_
    have hcons := romExtractedConservationExperiment_succProbability_le
      (AnonymousToken.Conservation.wordNoteCom H n ck) (wordNoteComScheme H n ck)
      (fun _ _ _ _ _ _ => rfl)
      (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
      (A.toTyped (digestEncoding n) n ck)
    have hcons' :
        (romExtractedConservationExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
            (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
            (A.toTyped (digestEncoding n) n ck)) true ≤
          (ROMSignature.worldGame (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
            (romTargetForger (AnonymousToken.Conservation.wordNoteCom H n ck)
              (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
              (A.toTyped (digestEncoding n) n ck))
            eufCmaAccept) true +
            (romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
              (wordNoteComScheme H n ck)
              (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
              (A.toTyped (digestEncoding n) n ck)) true := by
      simpa only [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_add,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hcons
    rw [eval_wordEufCmaGame_romTargetForgerWord_eq (digestEncoding n) (scheme n)
        (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound
        digestBound n (hdigestLen n) (hsigLen n) (hverify n) A ck,
      hbind n ck hck] at hcons'
    exact hcons'
  simpa only [Game.succProbability, Pi.add_apply,
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using
    ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hbound

/-- Extracted + ROM credit conservation step for deterministic unsalted hash-and-sign trapdoor
signatures (`wordDetScheme`): combines `wordDetScheme_eufCma_of_wordPreimageSimulatable` with
collision resistance of `H` to give negligible overspending probability in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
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
    hredPPT fun n ck _ => ?_
  obtain ⟨bound, hboundInv, hboundSig⟩ := exists_wordAdv_spendSig_bound sys hA n ck
  rw [romBindingExperiment_wordDetScheme_eq_toTyped sys H
      (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig,
    eval_detBindingWord_eq_romBindingExperiment sys H (AnonymousToken.Conservation.wordNoteCom H)
      A n bound ck hboundInv hboundSig]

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
      (encPair encBits encBits) encBits)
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
    (computableInPolyTime_saltedVerifyCheck sys hsaltLen) ?_ hsigLen
    (fun n d => by simp [encBitString_apply])
    hA (saltedCommitmentBindingReductionWord sys saltLen
      (AnonymousToken.Conservation.wordNoteCom H) A)
    hredPPT fun n ck _ => ?_
  · intro n pk m sig
    dsimp only [wordSaltedScheme, saltedVerifyQuery, saltedVerifyCheck]
    have hsalt :
        encBitString (saltLen n) (decodeSaltedSig (saltLen n) sig).1 =
          (parseSaltedSigWord (saltLen n) sig).1 := by
      rw [decodeSaltedSig_eq_parse]
      simpa only [encBitString_apply] using
        BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) sig)
    have hsnd : (decodeSaltedSig (saltLen n) sig).2 = (parseSaltedSigWord (saltLen n) sig).2 :=
      (parseSaltedSigWord_snd_eq_decode (saltLen n) sig).symm
    simp only [hsalt, hsnd]
  · obtain ⟨bound, hboundInv, hboundSig⟩ := exists_wordAdv_spendSig_bound sys hA n ck
    rw [romBindingExperiment_wordSaltedScheme_eq_toTyped sys saltLen H
        (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig,
      eval_saltedBindingWord_eq_romBindingExperiment sys saltLen H
        (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig]

end Cslib.Crypto.UOV.HashAndSign
