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

private theorem bind_map_ite_eq {α β γ : Type} (μ : PMF α) (f : β → γ)
    (c : α → Bool) (t e : α → PMF β) :
    (μ.bind fun a => (if c a then t a else e a).map f) =
      μ.bind fun a => if c a then (t a).map f else (e a).map f := by
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  cases c a <;> rfl

private theorem bind_map_eval_ite_eq {α β γ : Type} (μ : PMF α) (f : β → γ)
    (c : α → Bool) (t e : α → ProbComp β) :
    (μ.bind fun a => (ProbComp.eval (if c a then t a else e a)).map f) =
      (μ.bind fun a => if c a then ProbComp.eval (t a) else ProbComp.eval (e a)).map f := by
  rw [PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  cases c a <;> rfl

private theorem bind_ite_map_eq_of_proj {tLen : ℕ} {Y₁ RO Good Bad S₁ S₂ Out : Type}
    (μ₁ : PMF (Y₁ × RO)) (μ₂ : PMF (BitString tLen × (Good × Bad)))
    (proj : Y₁ × RO → BitString tLen × (Good × Bad))
    (hμ : μ₁.map proj = μ₂) (rep : S₁ → S₂)
    (chk₁ : Y₁ → Bool) (chk₂ : BitString tLen → Bool)
    (then₁ else₁ : RO → PMF (Out × S₁))
    (then₂ else₂ : Good → Bad → PMF (Out × S₂))
    (hchk : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support → chk₂ (proj (y₁, ro₁)).1 = chk₁ y₁)
    (hthen : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support →
      (then₁ ro₁).map (fun p => (p.1, rep p.2)) =
        then₂ (proj (y₁, ro₁)).2.1 (proj (y₁, ro₁)).2.2)
    (helse : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support →
      (else₁ ro₁).map (fun p => (p.1, rep p.2)) =
        else₂ (proj (y₁, ro₁)).2.1 (proj (y₁, ro₁)).2.2) :
    (μ₁.bind fun p => if chk₁ p.1 then then₁ p.2 else else₁ p.2).map
        (fun q => (q.1, rep q.2)) =
      μ₂.bind fun b => if chk₂ b.1 then then₂ b.2.1 b.2.2 else else₂ b.2.1 b.2.2 := by
  rw [← hμ, PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ hy₁ => ?_
  dsimp only [Function.comp_def]
  rw [← hchk y₁ ro₁ hy₁]
  cases chk₂ (proj (y₁, ro₁)).1
  · exact helse y₁ ro₁ hy₁
  · exact hthen y₁ ro₁ hy₁

private theorem filterBadBitCache_lookupOrSampleTarget_eq {Q : Type} {tLen : ℕ}
    (parse : List Bool → Option Q) {qW : List Bool} {q : Q} (hq : parse qW = some q)
    {roCache ro₁ : List (List Bool × BitString tLen)} {y₁ : BitString tLen}
    (hsupp : (y₁, ro₁) ∈ (ProbComp.eval (lookupOrSampleTarget qW roCache)).support) :
    filterBadBitCache parse ro₁ = filterBadBitCache parse roCache := by
  dsimp only [lookupOrSampleTarget] at hsupp
  have hluEq :
      @List.lookup _ _ (@instBEqOfDecidableEq _ inferInstance) qW roCache = roCache.lookup qW :=
    List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
      List.instBEq qW roCache
  rw [hluEq] at hsupp
  cases hlu : roCache.lookup qW with
  | some y =>
    rw [hlu] at hsupp
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rw [hsupp.2]
  | none =>
    rw [hlu] at hsupp
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨y, _, _, rfl⟩
    simp [filterBadBitCache, filterBadCache, hq]

private theorem bind_ite_map_eq_of_proj' {tLen : ℕ} {Y₁ RO Good Bad S₂ T₁ T₂ Out : Type}
    (μ₁ : PMF (Y₁ × RO)) (μ₂ : PMF (BitString tLen × (Good × Bad)))
    (proj : Y₁ × RO → BitString tLen × (Good × Bad))
    (hμ : μ₁.map proj = μ₂)
    (chk₁ : Y₁ → Bool) (chk₂ : BitString tLen → Bool)
    (f₁ : T₁ → Out × S₂) (f₂ : T₂ → Out × S₂)
    (then₁ else₁ : RO → PMF T₁) (then₂ else₂ : Good → Bad → PMF T₂)
    (hchk : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support → chk₂ (proj (y₁, ro₁)).1 = chk₁ y₁)
    (hthen : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support →
      (then₁ ro₁).map f₁ = (then₂ (proj (y₁, ro₁)).2.1 (proj (y₁, ro₁)).2.2).map f₂)
    (helse : ∀ y₁ ro₁, (y₁, ro₁) ∈ μ₁.support →
      (else₁ ro₁).map f₁ = (else₂ (proj (y₁, ro₁)).2.1 (proj (y₁, ro₁)).2.2).map f₂) :
    (μ₁.bind fun p => if chk₁ p.1 then (then₁ p.2).map f₁ else (else₁ p.2).map f₁) =
      μ₂.bind fun b =>
        if chk₂ b.1 then (then₂ b.2.1 b.2.2).map f₂ else (else₂ b.2.1 b.2.2).map f₂ := by
  rw [← hμ, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ hy₁ => ?_
  dsimp only [Function.comp_def]
  rw [← hchk y₁ ro₁ hy₁]
  cases chk₂ (proj (y₁, ro₁)).1
  · exact helse y₁ ro₁ hy₁
  · exact hthen y₁ ro₁ hy₁

private noncomputable def wordTypedStep {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig)
    (outer :
      ((q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          Sig ⊕ Q) →
        State → PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State))) :
    Bool × List Bool → List (List Bool × BitString tLen) × State →
      PMF (List Bool × (List (List Bool × BitString tLen) × State))
  | (true, w), st =>
    match parse w with
    | some mr =>
      (outer (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
    | none =>
      match st.1.lookup w with
      | some y => PMF.pure (encBitString tLen y, st)
      | none =>
        (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
          (encBitString tLen y, ((w, y) :: st.1, st.2))
  | (false, w), st =>
    let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
    (outer (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
      (encOption encBits (rs.1.map sigToWord), (st.1, rs.2))

private theorem eval_runWith_wordAdversaryToTyped_step {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig) (A : WordROMExtractedAdversary) (n : ℕ) (ck pk : List Bool)
    (outer :
      ((q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          Sig ⊕ Q) →
        State → PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State)))
    (s₀ : State) :
    ProbOracleComp.runWith outer
      (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) s₀ =
    (ProbOracleComp.runWith (wordTypedStep tLen parse sigToWord wordToSig outer)
      (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀)).map
      (fun rst => (rst.1, rst.2.2)) := by
  rw [eval_runWith_wordAdversaryToTyped]
  refine congrArg (PMF.map fun rst => (rst.1, rst.2.2))
    (congrArg (fun h => ProbOracleComp.runWith h
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀))
      (funext fun ⟨isHash, w⟩ => funext fun st => ?_))
  cases isHash
  · rfl
  · dsimp only [wordTypedStep]
    cases parse w <;> rfl

private theorem lookupOrSampleWord_hashStep_eq {Q : Type} [DecidableEq Q] {tLen : ℕ}
    {Acc Acc' S' : Type} (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (mapAcc : Acc → Acc') (mkGood : List (Q × BitString tLen) → Acc' → S')
    (roCache : List (List Bool × List Bool)) (hRoInv : WordRoCacheInv tLen roCache)
    (accepted : Acc) (w : List Bool) :
    PMF.map
        (fun x : List Bool × (List (List Bool × List Bool) × Acc) =>
          (x.1,
            (filterBadWordCache parse tLen x.2.1,
              mkGood (filterGoodWordCache parse tLen x.2.1) (mapAcc x.2.2))))
        ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).bind fun yr =>
          PMF.pure (yr.1, yr.2, accepted)) =
      match parse w with
      | some mr =>
        PMF.map
          (fun ys : BitString tLen × List (Q × BitString tLen) =>
            (encBitString tLen ys.1,
              (filterBadWordCache parse tLen roCache, mkGood ys.2 (mapAcc accepted))))
          (ProbComp.eval (lookupOrSampleTarget mr (filterGoodWordCache parse tLen roCache)))
      | none =>
        match (filterBadWordCache parse tLen roCache).lookup w with
        | some y =>
          PMF.pure
            (encBitString tLen y,
              (filterBadWordCache parse tLen roCache,
                mkGood (filterGoodWordCache parse tLen roCache) (mapAcc accepted)))
        | none =>
          (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
            (encBitString tLen y,
              ((w, y) :: filterBadWordCache parse tLen roCache,
                mkGood (filterGoodWordCache parse tLen roCache) (mapAcc accepted))) := by
  have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff roCache w
  have hL :
      PMF.map
          (fun x : List Bool × (List (List Bool × List Bool) × Acc) =>
            (x.1,
              (filterBadWordCache parse tLen x.2.1,
                mkGood (filterGoodWordCache parse tLen x.2.1) (mapAcc x.2.2))))
          ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).bind fun yr =>
            PMF.pure (yr.1, yr.2, accepted)) =
        ((ProbComp.eval (lookupOrSampleWord tLen w roCache)).map fun yr =>
          (BitString.ofList tLen yr.1,
            (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))).map
          fun b => (encBitString tLen b.1, (b.2.2, mkGood b.2.1 (mapAcc accepted))) := by
    rw [PMF.map_bind, PMF.map_comp]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨yW, ro'⟩ hsupp => ?_
    have hyW := (lookupOrSampleWord_support_eq hRoInv hsupp).1
    simp only [PMF.pure_map, Function.comp_def, encBitString_apply, BitString.ofFn_ofList hyW]
  rw [hL]
  cases hp : parse w with
  | some mr =>
    rw [hp] at hRo
    dsimp only at hRo
    rw [hRo, PMF.map_comp]
    rfl
  | none =>
    rw [hp] at hRo
    dsimp only at hRo
    rw [hRo]
    cases (filterBadWordCache parse tLen roCache).lookup w <;>
      simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]

private def wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
  ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
    AnonymousToken.Conservation.wordTag_injective⟩

private theorem parseWordTag?_iff_wordTagEmbed (w : List Bool) (q : List Bool × ℕ) :
    parseWordTag? w = some q ↔ w = wordTagEmbed q :=
  parseWordTag?_eq_some_iff w q.1 q.2

private noncomputable abbrev detWordToSig (bound : ℕ) (sigWord : List Bool) :
    Option (BoundedWord bound) :=
  clipPreimageWord bound (decodePreimageWord sigWord)

private abbrev detSigToWord (bound : ℕ) (xOpt : Option (BoundedWord bound)) : List Bool :=
  encOption encBits (xOpt.map Subtype.val)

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
  dsimp only [lazyInvertWord, detOuterInv]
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

private theorem detBindingWord_signStep_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
    (inv0 : List (List Bool × Option (List Bool)))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest)
    (hro0 : WordRoCacheInv (sys.targetLen n) ro0)
    (hinv0 : WordInvCacheInv (sys.targetLen n) bound inv0) :
    let tLen := sys.targetLen n
    let repInv : List (List Bool × Option (List Bool)) →
        List (BitString tLen × Option (BoundedWord bound)) :=
      List.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)
    let rep : ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest) →
        List (List Bool × BitString tLen) ×
          ((List ((List Bool × ℕ) × BitString tLen) ×
            List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (Option (BoundedWord bound)))) ×
            List (BitString tLen × Option (BoundedWord bound))) :=
      fun ((ro, inv), acc) =>
        (filterBadWordCache parseWordTag? tLen ro,
          ((filterGoodWordCache parseWordTag? tLen ro,
            acc.map (mapWordRequestSig (detWordToSig bound))),
            repInv inv))
    ((ProbComp.eval (lookupOrSampleWord tLen
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) ro0)).bind fun p =>
        (ProbComp.eval (lazyInvertWord sys n sk p.1 inv0)).map fun q =>
          (encOption encBits (some (encOption encBits q.1)),
            ((p.2, q.2), acc0 ++ [reqItem]))).map (fun x => (x.1, rep x.2)) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) tgt
          (filterGoodWordCache parseWordTag? tLen ro0))).bind fun yg =>
        (detOuterInv sys n bound sk yg.1 (repInv inv0)).map fun xi =>
          (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
            (filterBadWordCache parseWordTag? tLen ro0,
              ((yg.2, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
                [mapWordRequestSig (detWordToSig bound) reqItem]), xi.2))) := by
  intro tLen repInv rep
  have hRo := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed
    parseWordTag?_iff_wordTagEmbed ro0 (AnonymousToken.Conservation.wordTag tgt.1 tgt.2)
  rw [parseWordTag?_wordTag] at hRo
  dsimp only at hRo
  rw [PMF.map_bind]
  have hR :
      ((ProbComp.eval (lookupOrSampleWord tLen
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) ro0)).map
          fun yr => (BitString.ofList tLen yr.1,
            (filterGoodWordCache parseWordTag? tLen yr.2,
              filterBadWordCache parseWordTag? tLen yr.2))).bind
          (fun b =>
            (detOuterInv sys n bound sk b.1 (repInv inv0)).map fun xi =>
              (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                (b.2.2,
                  ((b.2.1, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
                    [mapWordRequestSig (detWordToSig bound) reqItem]), xi.2)))) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) tgt
            (filterGoodWordCache parseWordTag? tLen ro0))).bind fun yg =>
          (detOuterInv sys n bound sk yg.1 (repInv inv0)).map fun xi =>
            (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
              (filterBadWordCache parseWordTag? tLen ro0,
                ((yg.2, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
                  [mapWordRequestSig (detWordToSig bound) reqItem]), xi.2))) := by
    rw [hRo, PMF.bind_map]
    rfl
  refine Eq.trans ?_ hR
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨yW, ro'⟩ hsupp => ?_
  dsimp only [Function.comp_def, repInv]
  rcases lookupOrSampleWord_support_eq hro0 hsupp with ⟨hyW, _⟩
  have hStep := lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0 hyW
  rw [← hStep.1, PMF.map_comp, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvSupp => ?_
  rcases hStep.2 xOpt inv' hinvSupp with ⟨hxBd, _⟩
  dsimp only [Function.comp_def, rep, repInv]
  rw [clipPreimageWord_map_val_eq bound hxBd]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem detBindingWord_signStep_support (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
    (inv0 : List (List Bool × Option (List Bool)))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest)
    (hro0 : WordRoCacheInv (sys.targetLen n) ro0)
    (hinv0 : WordInvCacheInv (sys.targetLen n) bound inv0)
    {a : List Bool}
    {s₁' : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest}
    (hs₁' : (a, s₁') ∈
      ((ProbComp.eval (lookupOrSampleWord (sys.targetLen n)
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) ro0)).bind fun p =>
        (ProbComp.eval (lazyInvertWord sys n sk p.1 inv0)).map fun q =>
          (encOption encBits (some (encOption encBits q.1)),
            ((p.2, q.2), acc0 ++ [reqItem]))).support) :
    WordRoCacheInv (sys.targetLen n) s₁'.1.1 ∧
      WordInvCacheInv (sys.targetLen n) bound s₁'.1.2 := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hs₁'
  rcases hs₁' with ⟨⟨yW, ro'⟩, hroSupp, ⟨xOpt, inv'⟩, hinvSupp, _, hsEq⟩
  rcases lookupOrSampleWord_support_eq hro0 hroSupp with ⟨hyW, hroInv'⟩
  rcases (lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0 hyW).2
    xOpt inv' hinvSupp with ⟨_, hinvInv'⟩
  cases hsEq
  exact ⟨hroInv', hinvInv'⟩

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
  let wordToSig := detWordToSig bound
  let sigToWord := detSigToWord bound
  let repInv : List (List Bool × Option (List Bool)) →
      List (BitString tLen × Option (BoundedWord bound)) :=
    List.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)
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
          accepted.map (mapWordRequestSig wordToSig)), repInv invCache))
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
        (ProbOracleComp.runWith (detOuterInv sys n bound sk)
          ((detBindingProgHandler (com n ck) (toBoundedTyped sys n bound) pk q).run st.1)
          st.2)
  have hR_run :
      ProbOracleComp.runWith (detOuterInv sys n bound sk)
          (detBindingProg (com n ck) (toBoundedTyped sys n bound) pk
            (detTypedAdversary sys bound A n ck)) [] =
        (ProbOracleComp.runWith
          (wordTypedStep tLen parseWordTag? sigToWord wordToSig midStep)
          (A n (AnonymousToken.encWordPair (pk, ck))) ([], (([], []), []))).map
          (fun rst => (rst.2.2.1.2, rst.2.2.2)) := by
    dsimp only [detBindingProg]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
    dsimp only [detTypedAdversary]
    rw [eval_runWith_wordAdversaryToTyped_step tLen parseWordTag? sigToWord wordToSig
      A n ck pk midStep (([], []), []), PMF.map_comp, PMF.bind_map]
    simp only [Function.comp_def, ProbOracleComp.runWith_pure]
    exact (PMF.bind_pure_comp _ _).symm
  trans ((ProbOracleComp.runWith (detOuterInv sys n bound sk)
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
    | some x => simp [detOuterInv, hlu, ProbComp.eval_pure]
    | none =>
      simp only [detOuterInv, hlu, ProbComp.eval_bind, ProbComp.eval_pure]
      rw [← PMF.bind_pure_comp]
      rfl
  dsimp only [StateT.run] at hL_run
  rw [hL_run, hR_run]
  have hBisim := runWith_map_of_queriesSatisfy
    (fun q st => ProbComp.eval (detBindingHandlerWord sys com ((n, ck), (pk, sk)) q st))
    (wordTypedStep tLen parseWordTag? sigToWord wordToSig midStep)
    (fun st => WordRoCacheInv tLen st.1.1 ∧ WordInvCacheInv tLen bound st.1.2)
    repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    ?_ (hboundSig pk sk hkeys) (s₁ := (([], []), []))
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
    cases isHash
    · simp only [detBindingHandlerWord, Bool.false_eq_true, ↓reduceIte, wordTypedStep,
        repState, midStep]
      cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        dsimp only [mapWordRequestSig]
        by_cases hcom :
            decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) = true
        · simp only [hcom, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            detBindingProgHandler, StateT.run, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            ProbOracleComp.runWith_sample, PMF.map_bind, PMF.pure_map, Option.map_some]
          rw [PMF.bind_map]
          dsimp only [Function.comp_def]
          have hStep := detBindingWord_signStep_eq sys n bound pk sk hkeys hboundInv
            (ir.commitment, 0) roCache invCache accepted (.issue ir) hRoInv hInvCacheInv
          dsimp only at hStep
          rw [PMF.map_bind] at hStep
          simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def] at hStep
          refine ⟨?_, fun a s₁' hs₁' =>
            detBindingWord_signStep_support sys n bound pk sk hkeys hboundInv
              (ir.commitment, 0) roCache invCache accepted (.issue ir) hRoInv hInvCacheInv hs₁'⟩
          simpa only [sigToWord, wordToSig, repInv, mapWordRequestSig, List.map_append,
            List.map_cons, List.map_nil] using hStep
        · simp only [hcom, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            detBindingProgHandler, StateT.run, ProbOracleComp.runWith_pure]
          refine ⟨rfl, fun a s₁' hs₁' => ?_⟩
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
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
          have hRo1 := lookupOrSampleWord_map_ofList tLen parseWordTag? wordTagEmbed
            parseWordTag?_iff_wordTagEmbed roCache
            (AnonymousToken.Conservation.wordTag
              (com n ck sr.inputNote.nullifier sr.inputNote.context
                sr.inputNote.credit sr.oldOpening)
              sr.inputNote.refund)
          rw [parseWordTag?_wordTag] at hRo1
          simp only [hguard, ↓reduceIte, ProbComp.eval_bind, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, Function.comp_def]
          refine ⟨?_, ?_⟩
          · rw [bind_map_eval_ite_eq]
            have hMain := bind_ite_map_eq_of_proj (tLen := tLen)
              (ProbComp.eval (lookupOrSampleWord tLen
                (AnonymousToken.Conservation.wordTag
                  (com n ck sr.inputNote.nullifier sr.inputNote.context
                    sr.inputNote.credit sr.oldOpening)
                  sr.inputNote.refund) roCache))
              ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
                (filterGoodWordCache parseWordTag? tLen roCache))).map fun yg =>
                (yg.1, (yg.2, filterBadWordCache parseWordTag? tLen roCache)))
              (fun yr => (BitString.ofList tLen yr.1,
                (filterGoodWordCache parseWordTag? tLen yr.2,
                  filterBadWordCache parseWordTag? tLen yr.2)))
              hRo1 repState
              (fun y₁W => sys.wordCheck n pk y₁W (decodePreimageWord sr.signature))
              (fun y₁ => (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature))
              (fun ro₁ => ProbComp.eval (do
                let __x ← lookupOrSampleWord tLen
                  (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) ro₁
                let __x_1 ← lazyInvertWord sys n sk __x.1 invCache
                pure (encOption encBits (some (encOption encBits __x_1.1)),
                  ((__x.2, __x_1.2), accepted ++ [.spend sr]))))
              (fun ro₁ => ProbComp.eval
                (pure (encOption encBits none, ((ro₁, invCache), accepted))))
              (fun good₁ bad₁ =>
                (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                  (sr.changeCommitment, sr.refund) good₁)).bind fun yg₂ =>
                  (detOuterInv sys n bound sk yg₂.1 (repInv invCache)).map fun xi =>
                    (encOption encBits (some (encOption encBits (xi.1.map Subtype.val))),
                      (bad₁, ((yg₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                        [mapWordRequestSig wordToSig (.spend sr)]), xi.2))))
              (fun good₁ bad₁ =>
                PMF.pure (encOption encBits none,
                  (bad₁, ((good₁, accepted.map (mapWordRequestSig wordToSig)), repInv invCache))))
              (fun y₁W ro₁ hsupp1 => by
                have hy₁ := (lookupOrSampleWord_support_eq hRoInv hsupp1).1
                have henc₁ : encBitString tLen (BitString.ofList tLen y₁W) = y₁W := by
                  rw [encBitString_apply, BitString.ofFn_ofList hy₁]
                dsimp only [wordToSig]
                rw [toBoundedTyped_check_eq, henc₁, hsigClip])
              (fun _ ro₁ hsupp1 => by
                have hro₁Inv := (lookupOrSampleWord_support_eq hRoInv hsupp1).2
                have hS := detBindingWord_signStep_eq sys n bound pk sk hkeys hboundInv
                  (sr.changeCommitment, sr.refund) ro₁ invCache accepted (.spend sr)
                  hro₁Inv hInvCacheInv
                dsimp only [repState, repInv, wordToSig]
                simp only [ProbComp.eval_bind, ProbComp.eval_pure]
                refine Eq.trans ?_ hS
                refine congrArg (PMF.map _)
                  (PMF.bind_congr_on_support _ _ _ fun ⟨y₂, ro₂⟩ _ => ?_)
                exact PMF.bind_pure_comp _ _)
              (fun _ _ _ => by simp only [ProbComp.eval_pure, PMF.pure_map, repState])
            refine hMain.trans ?_
            rw [PMF.bind_map]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
            dsimp only [Function.comp_def, AnonymousToken.Credit.target,
              AnonymousToken.Conservation.SpendRequest.inputNote]
            cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map, Option.map_none, sigToWord]
            | true =>
              simp only [↓reduceIte, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
                PMF.bind_map, PMF.pure_map, Option.map_some, sigToWord, Function.comp_def,
                mapWordRequestSig]
              refine PMF.bind_congr_on_support _ _ _ fun ⟨y₂, good₂⟩ _ => ?_
              rw [← PMF.bind_pure_comp]
              rfl
          · intro a s₁' hs₁'
            simp only [PMF.mem_support_bind_iff] at hs₁'
            rcases hs₁' with ⟨⟨y₁W, ro₁⟩, hro₁Supp, hrest⟩
            have hro₁Inv := (lookupOrSampleWord_support_eq hRoInv hro₁Supp).2
            split_ifs at hrest
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hrest
              exact detBindingWord_signStep_support sys n bound pk sk hkeys hboundInv
                (sr.changeCommitment, sr.refund) ro₁ invCache accepted (.spend sr)
                hro₁Inv hInvCacheInv hrest
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
              rcases hrest with ⟨_, rfl⟩
              exact ⟨hro₁Inv, hInvCacheInv⟩
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            ProbOracleComp.runWith_pure]
          refine ⟨by simp [sigToWord], fun a s₁' hs₁' => ?_⟩
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
          rcases hs₁' with ⟨_, rfl⟩
          exact ⟨hRoInv, hInvCacheInv⟩
    · simp only [detBindingHandlerWord, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        wordTypedStep, repState, midStep]
      have hStep := lookupOrSampleWord_hashStep_eq parseWordTag? wordTagEmbed
        parseWordTag?_iff_wordTagEmbed
        (fun (inv, acc) => (acc.map (mapWordRequestSig wordToSig), repInv inv))
        (fun good (acc', inv') => ((good, acc'), inv')) roCache hRoInv (invCache, accepted) w
      simp only [PMF.map_bind, PMF.pure_map] at hStep ⊢
      rw [hStep]
      cases parseWordTag? w with
      | some mr =>
        simp only [detBindingProgHandler, StateT.run, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map,
          PMF.map_bind, PMF.pure_map, Function.comp_def]
        exact ⟨(PMF.bind_pure_comp _ _).symm, fun a s₁' hs₁' => by
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
          rcases hs₁' with ⟨⟨yW, ro'⟩, hsupp, _, hsEq⟩
          cases hsEq
          exact ⟨(lookupOrSampleWord_support_eq hRoInv hsupp).2, hInvCacheInv⟩⟩
      | none =>
        refine ⟨?_, fun a s₁' hs₁' => ?_⟩
        · cases (filterBadWordCache parseWordTag? tLen roCache).lookup w <;> rfl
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

private theorem romExtracted_runWith_toTyped_eq
    {tLen : ℕ} {Q Sig SK₁ SK₂ : Type} [DecidableEq Q]
    (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (wordToSig : List Bool → Sig) (sigToWord : Sig → List Bool)
    (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (CS : Crypto.Commitment.Scheme Unit (List Bool × List Bool × ℕ) (List Bool) (List Bool))
    (wordScheme : Crypto.Protocols.ROMSignature.Scheme (List Bool) SK₁ (List Bool) (List Bool)
      (List Bool) (BitString tLen))
    (typedScheme : Crypto.Protocols.ROMSignature.Scheme (List Bool) SK₂ (List Bool × ℕ) Sig Q
      (BitString tLen))
    (keys₁ : List Bool × SK₁) (keys₂ : List Bool × SK₂)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck pk : List Bool) (bound : ℕ)
    (hboundSig : (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    (hreq : ∀ (roCache : List (List Bool × BitString tLen))
      (accepted : List WordConservationRequest) (w : List Bool),
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode w)).signature.length ≤ bound →
      let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
      let lhsOuter := romExtractedIssuerHandler com
        (pairROMScheme wordScheme AnonymousToken.Conservation.wordTag) keys₁
      let rhsOuter := romExtractedIssuerHandler com typedScheme keys₂
      (lhsOuter (Sum.inl req) (roCache, accepted)).map
        (fun rs => (encOption encBits rs.1,
          (filterBadBitCache parse rs.2.1,
            (filterGoodBitCache parse rs.2.1,
              rs.2.2.map (mapWordRequestSig wordToSig))))) =
      (rhsOuter (Sum.inl (mapWordRequestSig wordToSig req))
        (filterGoodBitCache parse roCache,
          accepted.map (mapWordRequestSig wordToSig))).map
        (fun rs => (encOption encBits (rs.1.map sigToWord),
          (filterBadBitCache parse roCache, rs.2)))) :
    let lhsOuter := romExtractedIssuerHandler com
      (pairROMScheme wordScheme AnonymousToken.Conservation.wordTag) keys₁
    let rhsOuter := romExtractedIssuerHandler com typedScheme keys₂
    (ProbOracleComp.runWith lhsOuter (A.toTyped (encBitString tLen) n ck pk) ([], [])).bind
        (fun res => PMF.pure (CS.isBindingCollision () (romFindBindingCollision com res.2.2))) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) ([], [])).bind
        (fun res => PMF.pure (CS.isBindingCollision ()
          (romFindBindingCollision com res.2.2))) := by
  intro lhsOuter rhsOuter
  let repState :
      (List (List Bool × BitString tLen) × List WordConservationRequest) →
      List (List Bool × BitString tLen) ×
        (List (Q × BitString tLen) ×
          List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
            (List Bool) Sig)) :=
    fun (roCache, accepted) =>
      (filterBadBitCache parse roCache,
        (filterGoodBitCache parse roCache, accepted.map (mapWordRequestSig wordToSig)))
  let S₁ := List (List Bool × BitString tLen) × List WordConservationRequest
  let S₂ := List (List Bool × BitString tLen) ×
    (List (Q × BitString tLen) ×
      List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
        (List Bool) Sig))
  let lhsStep : Bool × List Bool → S₁ → PMF (List Bool × S₁) :=
    fun q st =>
      match q with
      | (true, w) => (lhsOuter (Sum.inr w) st).map fun yd => (encBitString tLen yd.1, yd.2)
      | (false, w) =>
        (lhsOuter (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st).map
          fun rs => (encOption encBits rs.1, rs.2)
  rw [eval_runWith_toTyped (encBitString tLen) A n ck pk lhsOuter ([], []),
    eval_runWith_wordAdversaryToTyped_step tLen parse sigToWord wordToSig A n ck pk rhsOuter
      ([], [])]
  have hBisim := runWith_map_of_queriesSatisfy (Query := Bool × List Bool)
    (spec := fun _ => List Bool) (S₁ := S₁) (S₂ := S₂) lhsStep
    (wordTypedStep tLen parse sigToWord wordToSig rhsOuter)
    (fun _ => True) repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    ?_ hboundSig (s₁ := ([], [])) trivial
  · have hBisim' := congrArg (fun p => p.bind fun (res : List Bool × S₂) =>
        PMF.pure (CS.isBindingCollision () (romFindBindingCollision com res.2.2.2))) hBisim
    have hrep0 : repState ([], []) = ([], ([], [])) := rfl
    simp only [PMF.bind_map, Function.comp_def, hrep0] at hBisim'
    simp only [PMF.bind_map, Function.comp_def]
    refine Eq.trans ?_ hBisim'
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, ⟨roCache, accepted⟩⟩ _ => ?_
    simp only [repState, romFindBindingCollision_map_mapWordRequestSig]
  · intro ⟨isHash, w⟩ ⟨roCache, accepted⟩ hq _
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases isHash
    · dsimp only [lhsStep, wordTypedStep, repState]
      simpa only [repState, PMF.map_comp, Function.comp_def] using hreq roCache accepted w hq
    · dsimp only [lhsStep, wordTypedStep, lhsOuter, rhsOuter, romExtractedIssuerHandler,
        repState, ← eval_lookupOrSampleTarget]
      have hStep := lookupOrSampleTarget_hashStep_eq parse embed hiff
        (List.map (mapWordRequestSig wordToSig)) roCache accepted w
      simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_comp,
        Function.comp_def, ← eval_lookupOrSampleTarget]
      cases hp : parse w <;> (rw [hp] at hStep; simpa only [repState] using hStep)

private theorem detTyped_signStep_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (tbl : BitString (sys.targetLen n) → Option (BoundedWord bound))
    (tgt : List Bool × ℕ) (ro0 : List (List Bool × BitString (sys.targetLen n)))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest) :
    let tLen := sys.targetLen n
    let rep : (List (List Bool × BitString tLen) × List WordConservationRequest) →
        List (List Bool × BitString tLen) ×
          (List ((List Bool × ℕ) × BitString tLen) ×
            List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (Option (BoundedWord bound)))) :=
      fun (ro, acc) =>
        (filterBadBitCache parseWordTag? ro,
          (filterGoodBitCache parseWordTag? ro,
            acc.map (mapWordRequestSig (detWordToSig bound))))
    ((ProbComp.eval (lookupOrSampleTarget
          (AnonymousToken.Conservation.wordTag tgt.1 tgt.2) ro0)).map fun p =>
        (encOption encBits (some (encOption encBits
          ((tbl (BitString.ofList tLen (encBitString tLen p.1))).map Subtype.val))),
          rep (p.2, acc0 ++ [reqItem]))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) tgt
          (filterGoodBitCache parseWordTag? ro0))).map fun yg =>
        (encOption encBits (some (detSigToWord bound (tbl yg.1))),
          (filterBadBitCache parseWordTag? ro0,
            (yg.2, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
              [mapWordRequestSig (detWordToSig bound) reqItem]))) := by
  intro tLen rep
  rcases tgt with ⟨tgtC, tgtR⟩
  have hRo := lookupOrSampleTarget_map_split tLen parseWordTag? wordTagEmbed
    parseWordTag?_iff_wordTagEmbed ro0 (AnonymousToken.Conservation.wordTag tgtC tgtR)
  rw [parseWordTag?_wordTag] at hRo
  dsimp only at hRo
  have hR :
      ((ProbComp.eval (lookupOrSampleTarget
          (AnonymousToken.Conservation.wordTag tgtC tgtR) ro0)).map fun yr =>
          (yr.1, (filterGoodBitCache parseWordTag? yr.2, filterBadBitCache parseWordTag? yr.2))).map
          (fun b =>
            (encOption encBits (some (detSigToWord bound (tbl b.1))),
              (b.2.2,
                (b.2.1, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
                  [mapWordRequestSig (detWordToSig bound) reqItem])))) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) (tgtC, tgtR)
            (filterGoodBitCache parseWordTag? ro0))).map fun yg =>
          (encOption encBits (some (detSigToWord bound (tbl yg.1))),
            (filterBadBitCache parseWordTag? ro0,
              (yg.2, acc0.map (mapWordRequestSig (detWordToSig bound)) ++
                [mapWordRequestSig (detWordToSig bound) reqItem]))) := by
    rw [hRo, PMF.map_comp]
    rfl
  refine Eq.trans ?_ hR
  rw [PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨y, _⟩ _ => ?_
  dsimp only [Function.comp_def, rep, detSigToWord]
  rw [encBitString_apply, BitString.ofList_ofFn]
  simp only [List.map_append, List.map_cons, List.map_nil]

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
  let wordToSig := detWordToSig bound
  let sigToWord := detSigToWord bound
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
  dsimp only [Function.comp_def, detTypedAdversary]
  refine romExtracted_runWith_toTyped_eq parseWordTag? wordTagEmbed parseWordTag?_iff_wordTagEmbed
    wordToSig sigToWord (com n ck) (wordNoteComScheme H n ck) (wordDetScheme sys n)
    (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound))
    (pk, (sk, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val)) (pk, (sk, tbl))
    A n ck pk bound (hboundSig pk sk hkeys) fun roCache accepted w hq => ?_
  cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
  | issue ir =>
    dsimp only [romExtractedIssuerHandler, mapWordRequestSig, pairROMScheme, wordDetScheme,
      detScheme]
    by_cases hcom :
        decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) = true
    · simp only [hcom, ↓reduceIte, PMF.pure_bind, interp_norm, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, ← eval_lookupOrSampleTarget]
      have hStep := detTyped_signStep_eq sys n bound tbl (ir.commitment, 0) roCache accepted
        (.issue ir)
      simp only [← PMF.bind_pure_comp, Function.comp_def] at hStep
      simpa only [sigToWord, wordToSig, mapWordRequestSig, Option.map_some, List.map_append,
        List.map_cons, List.map_nil, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hStep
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
      have hRo1 := lookupOrSampleTarget_map_split tLen parseWordTag? wordTagEmbed
        parseWordTag?_iff_wordTagEmbed roCache
        (AnonymousToken.Conservation.wordTag
          (com n ck sr.inputNote.nullifier sr.inputNote.context
            sr.inputNote.credit sr.oldOpening)
          sr.inputNote.refund)
      rw [parseWordTag?_wordTag] at hRo1
      dsimp only at hRo1
      simp only [hguard, ↓reduceIte, interp_norm, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ← eval_lookupOrSampleTarget, PMF.map_bind, PMF.bind_bind,
        PMF.pure_bind]
      have hMain := bind_ite_map_eq_of_proj' (tLen := tLen)
        (ProbComp.eval (lookupOrSampleTarget
          (AnonymousToken.Conservation.wordTag
            (com n ck sr.inputNote.nullifier sr.inputNote.context
              sr.inputNote.credit sr.oldOpening)
            sr.inputNote.refund) roCache))
        ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
          (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
          (filterGoodBitCache parseWordTag? roCache))).map fun yg =>
          (yg.1, (yg.2, filterBadBitCache parseWordTag? roCache)))
        (fun yr => (yr.1,
          (filterGoodBitCache parseWordTag? yr.2, filterBadBitCache parseWordTag? yr.2)))
        hRo1
        (fun y₁ => sys.wordCheck n pk (encBitString tLen y₁) (decodePreimageWord sr.signature))
        (fun y₁ => (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature))
        (fun rs => (encOption encBits rs.1,
          (filterBadBitCache parseWordTag? rs.2.1,
            (filterGoodBitCache parseWordTag? rs.2.1,
              rs.2.2.map (mapWordRequestSig wordToSig)))))
        (fun rs => (encOption encBits (rs.1.map sigToWord),
          (filterBadBitCache parseWordTag? roCache, rs.2)))
        (fun ro₁ =>
          (ProbComp.eval (lookupOrSampleTarget
            (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund) ro₁)).bind
            fun a₂ => PMF.pure (some (encOption encBits
              ((tbl (BitString.ofList tLen (encBitString tLen a₂.1))).map Subtype.val)),
              (a₂.2, accepted ++ [.spend sr])))
        (fun ro₁ => PMF.pure (none, (ro₁, accepted)))
        (fun good₁ _ =>
          (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
            (sr.changeCommitment, sr.refund) good₁)).bind fun a₂ =>
            PMF.pure (some (tbl a₂.1),
              (a₂.2, accepted.map (mapWordRequestSig wordToSig) ++
                [mapWordRequestSig wordToSig (.spend sr)])))
        (fun good₁ _ => PMF.pure (none, (good₁, accepted.map (mapWordRequestSig wordToSig))))
        (fun y₁ _ _ => by
          dsimp only [wordToSig]
          rw [toBoundedTyped_check_eq, hsigClip])
        (fun _ ro₁ hy₁ => by
          have hbad := filterBadBitCache_lookupOrSampleTarget_eq parseWordTag?
            (parseWordTag?_wordTag _ _) hy₁
          have hS := detTyped_signStep_eq sys n bound tbl (sr.changeCommitment, sr.refund) ro₁
            accepted (.spend sr)
          simp only [← PMF.bind_pure_comp, Function.comp_def] at hS
          simpa only [hbad, PMF.map_bind, PMF.pure_map, wordToSig, sigToWord, Option.map_some,
            List.map_append, List.map_cons, List.map_nil, PMF.bind_bind, PMF.pure_bind] using hS)
        (fun _ _ hy₁ => by
          have hbad := filterBadBitCache_lookupOrSampleTarget_eq parseWordTag?
            (parseWordTag?_wordTag _ _) hy₁
          simp only [hbad, PMF.pure_map, sigToWord, Option.map_none])
      rw [PMF.bind_map] at hMain
      rw [bind_map_ite_eq, bind_map_ite_eq]
      simpa only [Function.comp_def, AnonymousToken.Credit.target,
        AnonymousToken.Conservation.SpendRequest.inputNote, mapWordRequestSig] using hMain
    · simp [hguard, sigToWord, PMF.pure_map]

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

private noncomputable abbrev saltedWordToSig (sLen bound : ℕ) (sigWord : List Bool) :
    BitString sLen × Option (BoundedWord bound) :=
  let d := decodeSaltedSig sLen sigWord
  (d.1, clipPreimageWord bound d.2)

private noncomputable abbrev saltedSigToWord (sLen bound : ℕ)
    (sx : BitString sLen × Option (BoundedWord bound)) : List Bool :=
  encPair encBits (encOption encBits) (encBitString sLen sx.1, sx.2.map Subtype.val)

private theorem saltedBindingWord_signStep_eq (sys : WordTrapdoorPreimageSystem)
    (sLen n bound : ℕ) (pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest)
    (hro0 : WordRoCacheInv (sys.targetLen n) ro0) :
    let tLen := sys.targetLen n
    let rep : (List (List Bool × List Bool) × List WordConservationRequest) →
        List (List Bool × BitString tLen) ×
          (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
            List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (BitString sLen × Option (BoundedWord bound)))) :=
      fun (roCache, accepted) =>
        (filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache,
          (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen roCache,
            accepted.map (mapWordRequestSig (saltedWordToSig sLen bound))))
    ((ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
      (ProbComp.eval (lookupOrSampleWord tLen
        (encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r))
        ro0)).bind fun (y, ro') =>
        (ProbComp.eval (sys.invert n sk y)).bind fun xOpt =>
          PMF.pure
            (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
              (ro', acc0 ++ [reqItem]))).map (fun p => (p.1, rep p.2)) =
      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
        (ProbComp.eval (lookupOrSampleTarget (tgt, s)
          (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen ro0))).bind
          fun (yb, good') =>
            (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb)).bind fun xOpt' =>
              PMF.pure
                (encOption encBits (some (saltedSigToWord sLen bound (s, xOpt'))),
                  (filterBadWordCache (parseSaltedTagQuery? sLen) tLen ro0,
                    (good',
                      acc0.map (mapWordRequestSig (saltedWordToSig sLen bound)) ++
                        [mapWordRequestSig (saltedWordToSig sLen bound) reqItem]))) := by
  intro tLen rep
  rw [← eval_sampleList_map_ofList sLen, PMF.bind_map, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hrLen : r.length = sLen := by
    rw [BitString.eval_sampleList] at hr
    exact BitString.length_of_mem_support_uniformList hr
  let s : BitString sLen := BitString.ofList sLen r
  have hsEq : encBitString sLen s = r := by
    simpa only [encBitString_apply, s] using BitString.ofFn_ofList hrLen
  let qW := encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r)
  have hq : parseSaltedTagQuery? sLen qW = some (tgt, s) :=
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen qW (tgt, s)).mpr
      (congrArg (fun x =>
        encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, x))
        hsEq.symm)
  have hRo := lookupOrSampleWord_map_ofList tLen (parseSaltedTagQuery? sLen)
    (saltedWordTagEmbed sLen) (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) ro0 qW
  rw [hq] at hRo
  dsimp only at hRo
  rw [PMF.map_bind]
  have hR :
      ((ProbComp.eval (lookupOrSampleWord tLen qW ro0)).map
          (fun yr => (BitString.ofList tLen yr.1,
            (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
              filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))).bind
          (fun (yb, good', bad') =>
            (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb)).bind fun xOpt' =>
              PMF.pure
                (encOption encBits (some (saltedSigToWord sLen bound (s, xOpt'))),
                  (bad', (good',
                    acc0.map (mapWordRequestSig (saltedWordToSig sLen bound)) ++
                      [mapWordRequestSig (saltedWordToSig sLen bound) reqItem])))) =
        (ProbComp.eval (lookupOrSampleTarget (tgt, s)
            (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen ro0))).bind
          fun (yb, good') =>
            (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb)).bind fun xOpt' =>
              PMF.pure
                (encOption encBits (some (saltedSigToWord sLen bound (s, xOpt'))),
                  (filterBadWordCache (parseSaltedTagQuery? sLen) tLen ro0,
                    (good',
                      acc0.map (mapWordRequestSig (saltedWordToSig sLen bound)) ++
                        [mapWordRequestSig (saltedWordToSig sLen bound) reqItem]))) := by
    rw [hRo, PMF.bind_map]
    rfl
  refine Eq.trans ?_ hR
  rw [PMF.bind_map]
  simp only [toBoundedTyped, ProbComp.eval_map, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨y, ro'⟩ hy => ?_
  have hyLen : y.length = tLen := (lookupOrSampleWord_support_eq hro0 hy).1
  have hyEq : encBitString tLen (BitString.ofList tLen y) = y := by
    simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
  dsimp only
  rw [hyEq]
  refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
  have hclip : (clipPreimageWord bound xOpt).map Subtype.val = xOpt :=
    clipPreimageWord_map_val_eq bound fun pre hpre =>
      (sysInvBound_spec sys n hkeys (BitString.ofList tLen y)
        (hyEq.symm ▸ hpre ▸ hxOpt)).trans hboundInv
  simp only [PMF.pure_map, rep, saltedSigToWord, hsEq, hclip, List.map_append,
    List.map_cons, List.map_nil]

private theorem saltedBindingWord_signStep_support (sys : WordTrapdoorPreimageSystem)
    (sLen n : ℕ) (sk : List Bool) (tgt : List Bool × ℕ) (ro0 : List (List Bool × List Bool))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest)
    (hro0 : WordRoCacheInv (sys.targetLen n) ro0)
    {a : List Bool} {s₁' : List (List Bool × List Bool) × List WordConservationRequest}
    (hs₁' : (a, s₁') ∈
      ((ProbComp.eval (BitString.sampleList sLen)).bind fun r =>
        (ProbComp.eval (lookupOrSampleWord (sys.targetLen n)
          (encPair encBits encBits (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, r))
          ro0)).bind fun (y, ro') =>
          (ProbComp.eval (sys.invert n sk y)).bind fun xOpt =>
            PMF.pure
              (encOption encBits (some (encPair encBits (encOption encBits) (r, xOpt))),
                (ro', acc0 ++ [reqItem]))).support) :
    WordRoCacheInv (sys.targetLen n) s₁'.1 := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
  rcases hs₁' with ⟨r, _, ⟨y, ro'⟩, hy, xOpt, _, _, hsEq⟩
  cases hsEq
  exact (lookupOrSampleWord_support_eq hro0 hy).2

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
  let wordToSig := saltedWordToSig sLen bound
  let sigToWord := saltedSigToWord sLen bound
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
  let lhsStep : Bool × List Bool →
      (List (List Bool × List Bool) × List WordConservationRequest) →
      PMF (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
    fun q st => ProbComp.eval (saltedBindingHandlerWord sys saltLen com ((n, ck), (pk, sk)) q st)
  let rhsOuter :=
    saltedBindingHandler (Salt := BitString sLen) (com n ck)
      (toBoundedTyped sys n bound) (pk, sk)
  rw [eval_runWith_wordAdversaryToTyped_step tLen (parseSaltedTagQuery? sLen) sigToWord wordToSig
    A n ck pk (fun q st => ProbComp.eval (rhsOuter q st)) ([], [])]
  have hMap := runWith_map_of_queriesSatisfy lhsStep
    (wordTypedStep tLen (parseSaltedTagQuery? sLen) sigToWord wordToSig
      (fun q st => ProbComp.eval (rhsOuter q st)))
    (fun (roCache, _) => WordRoCacheInv tLen roCache) repState
    (fun q =>
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    ?_ (hboundSig pk sk hkeys) (s₁ := ([], [])) (fun _ hmem => False.elim (List.not_mem_nil hmem))
  · have hMap' := congrArg (fun p => p.bind fun res =>
        PMF.pure (romFindBindingCollision (com n ck) res.2.2.2)) hMap
    simp only [PMF.bind_map, Function.comp_def] at hMap'
    rw [PMF.bind_map]
    refine Eq.trans ?_ hMap'
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, ⟨ro', accepted⟩⟩ _ => ?_
    dsimp only [repState]
    exact congrArg PMF.pure
      (romFindBindingCollision_map_mapWordRequestSig wordToSig (com n ck) accepted).symm
  · intro ⟨isHash, w⟩ ⟨roCache, accepted⟩ hQ hRoInv
    cases isHash
    · constructor
      · dsimp only [lhsStep, wordTypedStep, rhsOuter, saltedBindingHandlerWord,
          saltedBindingHandler]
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
            have hS := saltedBindingWord_signStep_eq sys sLen n bound pk sk hkeys hboundInv
              (ir.commitment, 0) roCache accepted (.issue ir) hRoInv
            simp only [PMF.map_bind, PMF.pure_map, List.map_append, List.map_cons,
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
            have hsaltEq := encBitString_decodeSaltedSig_fst sLen sr.signature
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
              (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen qW1
                ((tgt1, sr.oldRefund), (wordToSig sr.signature).1)).mpr
                (congrArg (fun x =>
                  encPair encBits encBits
                    (AnonymousToken.Conservation.wordTag tgt1 sr.oldRefund, x))
                  hsaltEq.symm)
            have hRo1 := lookupOrSampleWord_map_ofList tLen (parseSaltedTagQuery? sLen)
              (saltedWordTagEmbed sLen) (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
              roCache qW1
            rw [hq1] at hRo1
            dsimp only at hRo1
            rw [bind_map_eval_ite_eq]
            have hMain := bind_ite_map_eq_of_proj (tLen := tLen)
              (ProbComp.eval (lookupOrSampleWord tLen qW1 roCache))
              ((ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
                ((tgt1, sr.oldRefund), (wordToSig sr.signature).1)
                (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen roCache))).map fun yg =>
                (yg.1, (yg.2, filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache)))
              (fun yr => (BitString.ofList tLen yr.1,
                (filterGoodWordCache (parseSaltedTagQuery? sLen) tLen yr.2,
                  filterBadWordCache (parseSaltedTagQuery? sLen) tLen yr.2)))
              hRo1 repState
              (fun y₁ => sys.wordCheck n pk y₁ (parseSaltedSigWord sLen sr.signature).2)
              (fun yb₁ => (toBoundedTyped sys n bound).check pk yb₁ (wordToSig sr.signature).2)
              (fun ro₁ => ProbComp.eval (do
                let r ← BitString.sampleList sLen
                let __x ← lookupOrSampleWord tLen
                  (encPair encBits encBits
                    (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund, r))
                  ro₁
                let xOpt ← sys.invert n sk __x.1
                pure (encOption encBits
                  (some (encPair encBits (encOption encBits) (r, xOpt))),
                  (__x.2, accepted ++ [.spend sr]))))
              (fun ro₁ => ProbComp.eval (pure (encOption encBits none, (ro₁, accepted))))
              (fun good₁ bad₁ =>
                (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
                  (ProbComp.eval (lookupOrSampleTarget
                    ((sr.changeCommitment, sr.refund), s) good₁)).bind fun (yb₂, good₂) =>
                    (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yb₂)).bind fun xOpt' =>
                      PMF.pure
                        (encOption encBits (some (sigToWord (s, xOpt'))),
                          (bad₁, (good₂,
                            accepted.map (mapWordRequestSig wordToSig) ++
                              [mapWordRequestSig wordToSig (.spend sr)]))))
              (fun good₁ bad₁ =>
                PMF.pure (encOption encBits none,
                  (bad₁, (good₁, accepted.map (mapWordRequestSig wordToSig)))))
              (fun y₁ _ hy₁ => by
                have hy₁Len := (lookupOrSampleWord_support_eq hRoInv hy₁).1
                have hy₁Eq : encBitString tLen (BitString.ofList tLen y₁) = y₁ := by
                  simpa only [encBitString_apply] using BitString.ofFn_ofList hy₁Len
                dsimp only [wordToSig]
                rw [toBoundedTyped_check_eq, hy₁Eq]
                exact congrArg (sys.wordCheck n pk y₁) hclipEq)
              (fun _ ro₁ hy₁ => by
                have hro₁Inv := (lookupOrSampleWord_support_eq hRoInv hy₁).2
                simpa only [ProbComp.eval_bind, ProbComp.eval_pure, repState, wordToSig,
                  sigToWord] using
                  saltedBindingWord_signStep_eq sys sLen n bound pk sk hkeys hboundInv
                    (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr) hro₁Inv)
              (fun _ _ _ => by simp only [ProbComp.eval_pure, PMF.pure_map, repState])
            refine hMain.trans ?_
            rw [PMF.bind_map]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
            dsimp only [Function.comp_def]
            cases (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2
            · simp [sigToWord, ProbComp.eval_pure, PMF.pure_map]
            · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, Option.map_some,
                sigToWord, wordToSig, mapWordRequestSig]
              rfl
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
            exact saltedBindingWord_signStep_support sys sLen n sk (ir.commitment, 0)
              roCache accepted (.issue ir) hRoInv hs₁'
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
              exact saltedBindingWord_signStep_support sys sLen n sk
                (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr) hy₁Inv hrem
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
            rcases hs₁' with ⟨_, rfl⟩
            exact hRoInv
    · constructor
      · dsimp only [lhsStep, wordTypedStep, rhsOuter, saltedBindingHandlerWord,
          saltedBindingHandler, repState]
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
        have hStep := lookupOrSampleWord_hashStep_eq (parseSaltedTagQuery? sLen)
          (saltedWordTagEmbed sLen) (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
          (List.map (mapWordRequestSig wordToSig)) Prod.mk roCache hRoInv accepted w
        rw [hStep]
        cases parseSaltedTagQuery? sLen w with
        | some mr =>
          simp only [PMF.map_bind, PMF.pure_map]
          rfl
        | none =>
          cases (filterBadWordCache (parseSaltedTagQuery? sLen) tLen roCache).lookup w <;> rfl
      · intro a s₁' hs₁'
        dsimp only [lhsStep, saltedBindingHandlerWord] at hs₁'
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hs₁'
        rcases hs₁' with ⟨⟨yW, ro'⟩, hsupp, _, hsEq⟩
        cases hsEq
        exact (lookupOrSampleWord_support_eq hRoInv hsupp).2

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

private theorem saltedTyped_signStep_eq (sys : WordTrapdoorPreimageSystem)
    (sLen n bound : ℕ) (pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (tgt : List Bool × ℕ) (ro0 : List (List Bool × BitString (sys.targetLen n)))
    (acc0 : List WordConservationRequest) (reqItem : WordConservationRequest) :
    let tLen := sys.targetLen n
    let rep : (List (List Bool × BitString tLen) × List WordConservationRequest) →
        List (List Bool × BitString tLen) ×
          (List (((List Bool × ℕ) × BitString sLen) × BitString tLen) ×
            List (AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
              (List Bool) (BitString sLen × Option (BoundedWord bound)))) :=
      fun (roCache, accepted) =>
        (filterBadBitCache (parseSaltedTagQuery? sLen) roCache,
          (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache,
            accepted.map (mapWordRequestSig (saltedWordToSig sLen bound))))
    PMF.map (fun p => (p.1, rep p.2))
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
              (encOption encBits (some (saltedSigToWord sLen bound (r, tbl y))),
                (filterBadBitCache (parseSaltedTagQuery? sLen) ro0,
                  (good',
                    acc0.map (mapWordRequestSig (saltedWordToSig sLen bound)) ++
                      [mapWordRequestSig (saltedWordToSig sLen bound) reqItem]))) := by
  intro tLen rep
  rw [PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _
    fun (tbl : BitString tLen → Option (BoundedWord bound)) _ => ?_
  dsimp only [Function.comp_def]
  let qW := encPair encBits encBits
    (AnonymousToken.Conservation.wordTag tgt.1 tgt.2, encBitString sLen r)
  have hq : parseSaltedTagQuery? sLen qW = some (tgt, r) :=
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen qW (tgt, r)).mpr rfl
  have hRo := lookupOrSampleTarget_map_split tLen (parseSaltedTagQuery? sLen)
    (saltedWordTagEmbed sLen) (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) ro0 qW
  rw [hq] at hRo
  dsimp only at hRo
  have hL :
      PMF.map (fun p => (p.1, rep p.2))
        ((ProbComp.eval (lookupOrSampleTarget qW ro0)).bind fun (y, ro') =>
          PMF.pure
            (encOption encBits
              (some (encPair encBits (encOption encBits)
                (encBitString sLen r, (tbl y).map Subtype.val))),
              (ro', acc0 ++ [reqItem]))) =
      ((ProbComp.eval (lookupOrSampleTarget qW ro0)).map fun yr =>
        (yr.1, (filterGoodBitCache (parseSaltedTagQuery? sLen) yr.2,
          filterBadBitCache (parseSaltedTagQuery? sLen) yr.2))).map fun b =>
        (encOption encBits (some (saltedSigToWord sLen bound (r, tbl b.1))),
          (b.2.2, (b.2.1,
            acc0.map (mapWordRequestSig (saltedWordToSig sLen bound)) ++
              [mapWordRequestSig (saltedWordToSig sLen bound) reqItem]))) := by
    simp only [PMF.map_bind, PMF.pure_map, rep, saltedSigToWord, List.map_append, List.map_cons,
      List.map_nil]
    rw [PMF.map_comp]
    exact PMF.bind_pure_comp _ _
  rw [hL, hRo, PMF.map_comp]
  exact (PMF.bind_pure_comp _ _).symm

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
  let wordToSig := saltedWordToSig sLen bound
  let sigToWord := saltedSigToWord sLen bound
  simp only [romBindingExperiment, runROMExtractedConservation, wordNoteComScheme,
    pairROMScheme, wordSaltedScheme, saltedScheme, toBoundedTyped,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [saltedTypedAdversary]
  refine romExtracted_runWith_toTyped_eq (parseSaltedTagQuery? sLen) (saltedWordTagEmbed sLen)
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) wordToSig sigToWord (com n ck)
    (wordNoteComScheme H n ck) (wordSaltedScheme sys saltLen n)
    (saltedScheme (toBoundedTyped sys n bound) (BitString sLen))
    (pk, sk) (pk, sk) A n ck pk bound (hboundSig pk sk hkeys)
    fun roCache accepted w hQ => ?_
  cases hdec : AnonymousToken.Conservation.wordRequestDecoder.decode w with
  | issue ir =>
    dsimp only [romExtractedIssuerHandler, mapWordRequestSig, pairROMScheme, wordSaltedScheme,
      saltedScheme]
    by_cases hcond : decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening =
        ir.commitment) = true
    · simp only [hcond, ↓reduceIte, interp_norm, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
        ← eval_lookupOrSampleTarget]
      have hStep := saltedTyped_signStep_eq sys sLen n bound pk sk hkeys hboundInv
        (ir.commitment, 0) roCache accepted (.issue ir)
      simp only [PMF.map_bind, PMF.pure_map] at hStep
      simpa only [wordToSig, sigToWord, mapWordRequestSig, Option.map_some, List.map_append,
        List.map_cons, List.map_nil] using hStep
    · simp [hcond, sigToWord, PMF.pure_map]
  | spend sr =>
    dsimp only [romExtractedIssuerHandler, mapWordRequestSig, pairROMScheme, wordSaltedScheme,
      saltedScheme]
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
      simp only [hcond, hcond', ↓reduceIte, interp_norm, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
        ← eval_lookupOrSampleTarget, AnonymousToken.Credit.target]
      let tgt1 :=
        com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit sr.oldOpening
      let qW1 :=
        encPair encBits encBits
          (AnonymousToken.Conservation.wordTag tgt1 sr.inputNote.refund,
            encBitString sLen (decodeSaltedSig sLen sr.signature).1)
      have hq1 :
          parseSaltedTagQuery? sLen qW1 =
            some ((tgt1, sr.inputNote.refund), (wordToSig sr.signature).1) :=
        (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen qW1
          ((tgt1, sr.inputNote.refund), (wordToSig sr.signature).1)).mpr rfl
      have hRo1 := lookupOrSampleTarget_map_split tLen (parseSaltedTagQuery? sLen)
        (saltedWordTagEmbed sLen) (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
        roCache qW1
      rw [hq1] at hRo1
      dsimp only at hRo1
      have hMain := bind_ite_map_eq_of_proj' (tLen := tLen)
        (ProbComp.eval (lookupOrSampleTarget qW1 roCache))
        ((ProbComp.eval (lookupOrSampleTarget ((tgt1, sr.inputNote.refund),
          (wordToSig sr.signature).1)
          (filterGoodBitCache (parseSaltedTagQuery? sLen) roCache))).map fun yg =>
          (yg.1, (yg.2, filterBadBitCache (parseSaltedTagQuery? sLen) roCache)))
        (fun yr => (yr.1,
          (filterGoodBitCache (parseSaltedTagQuery? sLen) yr.2,
            filterBadBitCache (parseSaltedTagQuery? sLen) yr.2)))
        hRo1
        (fun y₁ => sys.wordCheck n pk (encBitString tLen y₁)
          (decodeSaltedSig sLen sr.signature).2)
        (fun y₁ => (toBoundedTyped sys n bound).check pk y₁ (wordToSig sr.signature).2)
        (fun rs => (encOption encBits rs.1,
          (filterBadBitCache (parseSaltedTagQuery? sLen) rs.2.1,
            (filterGoodBitCache (parseSaltedTagQuery? sLen) rs.2.1,
              rs.2.2.map (mapWordRequestSig wordToSig)))))
        (fun rs => (encOption encBits (rs.1.map sigToWord),
          (filterBadBitCache (parseSaltedTagQuery? sLen) roCache, rs.2)))
        (fun ro₁ =>
          (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
            (wordInvTable sys n sk).bind fun f =>
              (ProbComp.eval (lookupOrSampleTarget
                (encPair encBits encBits
                  (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund,
                    encBitString sLen r))
                ro₁)).bind fun (y₂, ro₂) =>
                PMF.pure (some (encPair encBits (encOption encBits) (encBitString sLen r, f y₂)),
                  (ro₂, accepted ++ [.spend sr])))
        (fun ro₁ => PMF.pure (none, (ro₁, accepted)))
        (fun good₁ _ =>
          (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun r =>
            (Probability.PMF.pi fun y : BitString tLen =>
              ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun tbl =>
              (ProbComp.eval (lookupOrSampleTarget
                ((sr.changeCommitment, sr.refund), r) good₁)).bind fun (y₂, good₂) =>
                PMF.pure (some (r, tbl y₂),
                  (good₂, accepted.map (mapWordRequestSig wordToSig) ++
                    [mapWordRequestSig wordToSig (.spend sr)])))
        (fun good₁ _ => PMF.pure (none, (good₁, accepted.map (mapWordRequestSig wordToSig))))
        (fun y₁ _ _ => by
          dsimp only [wordToSig]
          rw [toBoundedTyped_check_eq]
          exact congrArg (sys.wordCheck n pk (encBitString tLen y₁)) hclipEq)
        (fun _ ro₁ hy₁ => by
          have hbad := filterBadBitCache_lookupOrSampleTarget_eq (parseSaltedTagQuery? sLen)
            hq1 hy₁
          have hS := saltedTyped_signStep_eq sys sLen n bound pk sk hkeys hboundInv
            (sr.changeCommitment, sr.refund) ro₁ accepted (.spend sr)
          simp only [PMF.map_bind, PMF.pure_map] at hS
          simpa only [hbad, PMF.map_bind, PMF.pure_map, wordToSig, sigToWord, Option.map_some,
            List.map_append, List.map_cons, List.map_nil] using hS)
        (fun _ _ hy₁ => by
          have hbad := filterBadBitCache_lookupOrSampleTarget_eq (parseSaltedTagQuery? sLen)
            hq1 hy₁
          simp only [hbad, PMF.pure_map, sigToWord, Option.map_none])
      rw [PMF.bind_map] at hMain
      rw [bind_map_ite_eq, bind_map_ite_eq]
      dsimp only [tgt1, qW1] at hMain
      simpa only [Function.comp_def, AnonymousToken.Conservation.SpendRequest.inputNote,
        mapWordRequestSig] using hMain
    · have hcond' :
          (decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !AnonymousToken.Conservation.hasSpentNullifier
              (accepted.map (mapWordRequestSig wordToSig)) sr.ctx sr.nullifier) = false := by
        simpa only [hspent] using Bool.eq_false_iff.mpr hcond
      simp [hcond, hcond', sigToWord, PMF.pure_map]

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
    have hsalt := encBitString_decodeSaltedSig_fst (saltLen n) sig
    have hsnd : (decodeSaltedSig (saltLen n) sig).2 = (parseSaltedSigWord (saltLen n) sig).2 :=
      (parseSaltedSigWord_snd_eq_decode (saltLen n) sig).symm
    simp only [hsalt, hsnd]
  · obtain ⟨bound, hboundInv, hboundSig⟩ := exists_wordAdv_spendSig_bound sys hA n ck
    rw [romBindingExperiment_wordSaltedScheme_eq_toTyped sys saltLen H
        (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig,
      eval_saltedBindingWord_eq_romBindingExperiment sys saltLen H
        (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig]

end Cslib.Crypto.UOV.HashAndSign
