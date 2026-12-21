/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Defs
import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness and completeness of the delegated word GKR verifier

Bridges `verifierWithLineCheck` to `LayeredCircuit.protocol`, bounds delegated line-check error,
and proves `acceptProb_verifierWithLineCheck_sound` and `exists_complete_sound_uniformVerifier`.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec Cslib.Interactive.GKR.Verifier
open Sumcheck (WordState)
open Polynomial (evalCoeffListMod)
open scoped ENNReal

/-! ### Error accumulated by delegated line checks -/

private theorem runWith_iterate_congr {State A : Type}
    (r₁ r₂ : Unit × List Bool → StateT State PMF (List Bool))
    (f g : A → FunctionOracleComp Unit A)
    (h : ∀ a s, ProbOracleComp.runWith r₁ (f a) s = ProbOracleComp.runWith r₂ (g a) s)
    (m : ℕ) (a : A) (s : State) :
    ProbOracleComp.runWith r₁ (OracleComp.iterate m f a) s =
      ProbOracleComp.runWith r₂ (OracleComp.iterate m g a) s := by
  induction m generalizing a s with
  | zero => rfl
  | succ m ih => simp only [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, h, ih]

private theorem runWith_verifierWithLineCheck_congr {I State : Type} (C : I → LayeredCircuit)
    (f g : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (r₁ r₂ : Unit × List Bool → StateT State PMF (List Bool))
    (hn : ∀ (n : ℕ) (s : State), r₁ ((), encNat n) s = r₂ ((), encNat n) s)
    (hl : ∀ (ns : List ℕ) (s : State), r₁ ((), encNatList ns) s = r₂ ((), encNatList ns) s)
    (hc : ∀ q s, ProbOracleComp.runWith r₁ (f q) s = ProbOracleComp.runWith r₂ (g q) s)
    (s : State) :
    ProbOracleComp.runWith r₁ (verifierWithLineCheck C f inst) s =
      ProbOracleComp.runWith r₂ (verifierWithLineCheck C g inst) s := by
  have hnil : ∀ s, r₁ ((), []) s = r₂ ((), []) s := hn 0
  have hsc (cw : ℕ) (st : WordState) (s' : State) :
      ProbOracleComp.runWith r₁ (sumcheckStep inst.modulus cw st) s' =
        ProbOracleComp.runWith r₂ (sumcheckStep inst.modulus cw st) s' := by
    simp only [sumcheckStep, runWith_norm, hnil, hn]
  have hstep (cw : ℕ) (st : LayerState) (s' : State) :
      ProbOracleComp.runWith r₁ (layerExecWith C f inst cw st) s' =
        ProbOracleComp.runWith r₂ (layerExecWith C g inst cw st) s' := by
    simp only [layerExecWith, lineStepExecWith, runWith_norm,
      runWith_iterate_congr r₁ r₂ _ _ (hsc cw), hnil, hn, hc]
  by_cases hmin : minModulus (C inst.index) ≤ inst.modulus
  · simp only [verifierWithLineCheck_of_le_minModulus C _ hmin, outputPrefix, runWith_norm, hl,
      runWith_iterate_congr r₁ r₂ _ _ (hstep _)]
  · simp only [verifierWithLineCheck_of_lt_minModulus C _ (not_le.mp hmin), runWith_norm]

private theorem closeTo_run_verifierWithLineCheck {I : Type} (C : I → LayeredCircuit)
    (check actual : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (P : Complexity.Prover Unit) {δ : ℝ≥0∞}
    (hcheck : ∀ q, q.index = inst.index → ∀ s : P.State,
      CloseTo (P.run (check q) s) (P.run (actual q) s) δ) :
    CloseTo (P.run (verifierWithLineCheck C check inst) P.init)
      (P.run (verifierWithLineCheck C actual inst) P.init) ((C inst.index).depth * δ) := by
  have hlayer (cw : ℕ) (st : LayerState) (s : P.State) :
      CloseTo (P.run (layerExecWith C check inst cw st) s)
        (P.run (layerExecWith C actual inst cw st) s) δ := by
    simp only [Complexity.Prover.run, layerExecWith, lineStepExecWith, ProbOracleComp.runWith_bind]
    repeat refine CloseTo.bind_right _ fun _ _ => ?_
    simpa only [ProbOracleComp.runWith_map, Complexity.Prover.run] using (hcheck _ rfl _).map _
  have hloop (cw m : ℕ) (st : LayerState) (s : P.State) :
      CloseTo (P.run (OracleComp.iterate m (layerExecWith C check inst cw) st) s)
        (P.run (OracleComp.iterate m (layerExecWith C actual inst cw) st) s) (m * δ) := by
    induction m generalizing st s with
    | zero => simp [CloseTo.refl]
    | succ m ih =>
      simp only [OracleComp.iterate_succ_bind, Complexity.Prover.run, ProbOracleComp.runWith_bind,
        Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact (hlayer cw st s).bind fun a _ => ih a.1 a.2
  by_cases h : minModulus (C inst.index) ≤ inst.modulus
  · simp only [verifierWithLineCheck_of_le_minModulus C _ h, Complexity.Prover.run,
      ProbOracleComp.runWith_bind]
    exact CloseTo.bind_right _ fun _ _ => by
      simpa only [ProbOracleComp.runWith_map, Complexity.Prover.run] using (hloop _ _ _ _).map _
  · simp only [verifierWithLineCheck_of_lt_minModulus C _ (not_le.mp h)]
    exact (CloseTo.refl _).mono bot_le

open Classical in
private noncomputable def LineEquation.guardCheck {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (q : LineEquation I) :
    FunctionOracleComp Unit Bool :=
  (fun ok => ok && decide (q.Correct C)) <$> check q

open Classical in
private noncomputable def exactLineCheck {I : Type} (C : I → LayeredCircuit)
    (q : LineEquation I) : Bool :=
  decide (q.Correct C)

private theorem acceptProb_verifierWithLineCheck_le_guarded {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (hsound : ∀ q, ¬ q.Correct C → ∀ P, acceptProb (check q) P ≤
      (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹)
    (inst : Instance I) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck C check inst) P ≤
      acceptProb (verifierWithLineCheck C (LineEquation.guardCheck C check) inst) P + 1 / 100 := by
  classical
  let d := (C inst.index).depth
  let δ : ℝ≥0∞ := (100 * max 1 d : ℝ≥0∞)⁻¹
  have hloc (q : LineEquation I) (hq : q.index = inst.index) (s : P.State) :
      CloseTo (P.run (check q) s) (P.run (LineEquation.guardCheck C check q) s) δ := by
    by_cases heq : q.Correct C
    · simpa only [LineEquation.guardCheck, heq, decide_true, Bool.and_true, id_map'] using
        (CloseTo.refl (P.run (check q) s)).mono bot_le
    · intro event
      simp only [LineEquation.guardCheck, heq, decide_false, Bool.and_false,
        Complexity.Prover.run, runWith_norm, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono fun ⟨b, _⟩ h => match b with
          | false => Or.inl h | true => Or.inr rfl).trans
        ((MeasureTheory.measure_union_le _ {a | a.1 = true}).trans (add_le_add_right ?_ _))
      simpa only [acceptProb, Probability.PMF.map_apply_eq_toOuterMeasure, Complexity.Prover.run,
        hq, δ, d] using hsound q heq { P with init := s }
  refine le_trans (by simpa only [acceptProb, PMF.toOuterMeasure_apply_singleton] using
      (closeTo_run_verifierWithLineCheck C check _ inst P hloc).map Prod.fst {true})
    (add_le_add_right ((mul_le_mul_left
      (show (d : ℝ≥0∞) ≤ max 1 d by exact_mod_cast le_max_right 1 d) δ).trans_eq ?_) _)
  dsimp only [δ]
  rw [ENNReal.mul_inv (by norm_num) (by norm_num), mul_comm (100 : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul, one_div]

open Classical in
private theorem guarded_layer_le_exact {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (cw : ℕ) (st : LayerState) (P : Complexity.Prover Unit) (s : P.State)
    (G : Set LayerState) (hG : ∀ r ∈ G, r.ok = true) :
    (P.run (layerExecWith C (LineEquation.guardCheck C check) inst cw st) s).toOuterMeasure
        {r | r.1 ∈ G} ≤
      (P.run (layerExecWith C (fun q => pure (exactLineCheck C q)) inst cw st) s).toOuterMeasure
        {r | r.1 ∈ G} := by
  simp only [Complexity.Prover.run, layerExecWith, lineStepExecWith, ProbOracleComp.runWith_bind,
    PMF.toOuterMeasure_bind_apply]
  repeat refine tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [LineEquation.guardCheck, exactLineCheck, runWith_norm,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
  split_ifs with hgood
  · exact Probability.PMF.toOuterMeasure_le_one _ _
  · refine (MeasureTheory.measure_mono (t := ∅) fun ⟨b, _⟩ h => ?_).trans (by simp)
    cases b
    · simpa using hG _ h
    · exact hgood (by simpa [Prod.map] using h)

/-! ### Word-level bridge, exact simulation, and statistical closeness -/

section Bridge

variable (C : LayeredCircuit) (p : ℕ) [Fact p.Prime]

private noncomputable def vecChallengeCodec (p k : ℕ) : ChallengeCodec (Fin k → ZMod p) where
  encode v := encNatList (List.ofFn fun j => (v j).val)
  decode w := vecOfList p k ((Decoder.list Decoder.nat).decode w)

private theorem vecChallengeCodec_lawful {p k : ℕ} [NeZero p] :
    (vecChallengeCodec p k).Lawful := fun v => by
  simp [vecChallengeCodec, (Decoder.list Decoder.nat).decode_enc, vecOfList_ofFn]

private noncomputable def layerCodecs (i : ℕ) : RoundCodecs (C.layerSpec (F := ZMod p) i) :=
  roundCodecsAppend _ (sumcheckCodecs p (C.sumcheckVars i))
    (polyProverCodec p (C.width i), fieldChallengeCodec p, ())

private noncomputable def layerSamplersApprox (ℓ i : ℕ) :
    PerChallenge ProbComp (C.layerSpec (F := ZMod p) i) :=
  PerChallenge.append _ _ (sumcheckSamplersApprox p ℓ (C.sumcheckVars i))
    (Nat.cast <$> sampleModNat ℓ p, ())

private noncomputable def descendCodecs : (m : ℕ) → RoundCodecs (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => roundCodecsAppend _ (layerCodecs C p m) (descendCodecs m)

private noncomputable def descendSamplersApprox (ℓ : ℕ) :
    (m : ℕ) → PerChallenge ProbComp (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => PerChallenge.append _ _ (layerSamplersApprox C p ℓ m) (descendSamplersApprox ℓ m)

private noncomputable def gkrCodecs :
    RoundCodecs (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) :=
  roundCodecsAppend _ (vecChallengeCodec p (C.width C.depth), ()) (descendCodecs C p C.depth)

private noncomputable def gkrSamplers (ℓ : ℕ) :
    PerChallenge ProbComp (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) :=
  PerChallenge.append _ _
    (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat ℓ p), ())
    (descendSamplersApprox C p ℓ C.depth)

private noncomputable def layerCloseErrors (ε : ℝ≥0∞) (i : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (C.layerSpec (F := ZMod p) i) :=
  PerChallenge.append _ _
    (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p)) (fun _ => (ε, ()))
      (C.sumcheckVars i)) (ε, ())

private noncomputable def descendCloseErrors (ε : ℝ≥0∞) :
    (m : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => PerChallenge.append _ _ (layerCloseErrors C p ε m) (descendCloseErrors ε m)

private def Verifier.LayerState.toClaim? (C : LayeredCircuit) (p m : ℕ) (st : LayerState) :
    Option (LayerClaim C (ZMod p) m) :=
  if st.ok then some (.ofPoint (vecOfList p (C.width m) st.point) (st.value : ZMod p)) else none

private def Verifier.LayerState.trueClaim (x : (Fin (C.width 0) → Bool) → ZMod p) (i : ℕ)
    (st : LayerState) : Prop :=
  ∃ y ∈ C.layerLang i (C.value x i), st.toClaim? C p i = some y

private theorem final_test_true_iff (xs : List ℕ) (st : LayerState) :
    (st.ok && decide (evalTableMLEMod p (C.width 0) xs st.point = st.value % p)) = true ↔
      st.trueClaim C p (tableFn p (C.width 0) xs) 0 := by
  cases hok : st.ok <;>
    simp [LayerState.trueClaim, LayerState.toClaim?, hok, LayeredCircuit.layerLang,
      LayeredCircuit.value, LayerClaim.ofPoint, LayerClaim.value, LayerClaim.point,
      evalTableMLEMod_eq_mod_iff]

private theorem sum_descendCloseErrors (ε : ℝ≥0∞) :
    ∀ m, PerChallenge.sum (C.descendSpec (F := ZMod p) m) (descendCloseErrors C p ε m) =
      ((∑ i ∈ Finset.range m, (2 * C.width i + 1) : ℕ) : ℝ≥0∞) * ε
  | 0 => by simp [descendCloseErrors, LayeredCircuit.descendSpec, PerChallenge.sum]
  | m + 1 => by
      dsimp only [LayeredCircuit.descendSpec, descendCloseErrors, layerCloseErrors]
      rw [PerChallenge.sum_append, PerChallenge.sum_append, PerChallenge.sum_iterate,
        sum_descendCloseErrors ε m, Finset.sum_range_succ]
      simp only [PerChallenge.sum, LayeredCircuit.sumcheckVars, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem closeTo_layerSamplers {cw : ℕ} (x : (Fin (C.width 0) → Bool) → ZMod p) (m : ℕ) :
    PerChallenge.CloseTo (C.layerSpec (F := ZMod p) m) (C.layer x m).verifier.samplers
      (layerSamplersApprox C p cw m)
      (layerCloseErrors C p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m) :=
  closeTo_perChallenge_append (closeTo_sumcheckSamplers (C.sumcheckVars m))
    ⟨closeTo_uniform_sampleModNat p cw, trivial⟩

private theorem runWith_bind_sim {α β γ δ State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool))
    (p₁ : FunctionOracleComp Unit α) (q₁ : FunctionOracleComp Unit β) (f : α → β)
    (p₂ : α → FunctionOracleComp Unit γ) (q₂ : β → FunctionOracleComp Unit δ) (g : γ → δ)
    (s : State)
    (h₁ : (ProbOracleComp.runWith respond p₁ s).map (Prod.map f id) =
      ProbOracleComp.runWith respond q₁ s)
    (h₂ : ∀ a ∈ OracleComp.support p₁, ∀ s',
      (ProbOracleComp.runWith respond (p₂ a) s').map (Prod.map g id) =
        ProbOracleComp.runWith respond (q₂ (f a)) s') :
    (ProbOracleComp.runWith respond (p₁ >>= p₂) s).map (Prod.map g id) =
      ProbOracleComp.runWith respond (q₁ >>= q₂) s := by
  simpa only [Prod.map_id, PMF.map_id] using
    runWith_map_bind_eq respond p₁ q₁ f p₂ q₂ g id s h₁ fun a ha s' => by
      simpa only [Prod.map_id, PMF.map_id] using h₂ a ha s'

private theorem runWith_outputPrefix {State : Type} (cw : ℕ) (claimedOutput : List ℕ)
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (outputPrefix C p cw claimedOutput) s).map
        (Prod.map (LayerState.toClaim? C p C.depth) id) =
      ProbOracleComp.runWith respond
        (runWordState (C.outputStep (F := ZMod p)).verifier
          (vecChallengeCodec p (C.width C.depth), ())
          (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat cw p), ())
          (some (tableFn p (C.width C.depth) claimedOutput))) s := by
  simp only [outputPrefix, ← OracleComp.map_ofFn_replicateFin, runWordState, runWordRounds,
    runWith_norm, pmf_norm, ProbComp.eval_replicateFin_map_coords]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
  rw [show (vecChallengeCodec p (C.width C.depth)).encode (fun j => (u j : ZMod p)) =
      encNatList (List.ofFn u) from congrArg (encNatList ∘ List.ofFn) <| funext fun j =>
      ZMod.val_natCast_of_lt (lt_of_mem_support_sampleModNat (Nat.Prime.pos Fact.out)
        ((ProbComp.mem_support_replicateFin_iff _ _ _).mp hu j))]
  congr 1 with ⟨_, s₁⟩ : 1
  simp [LayerState.toClaim?, LayeredCircuit.outputStep_outputOn, LayerClaim.ofPoint,
    natCast_evalTableMLEMod, show vecOfList p (C.width C.depth) (List.ofFn u) =
      fun j => (u j : ZMod p) from funext fun j => by simp [vecOfList, List.getD_eq_getElem?_getD]]

private theorem challengeCodecsLawful_gkrCodecs : RoundCodecs.ChallengesLawful (gkrCodecs C p) := by
  let rec hdesc : ∀ m, RoundCodecs.ChallengesLawful (descendCodecs C p m)
    | 0 => trivial
    | m + 1 => challengeCodecsLawful_append
        (challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p (C.sumcheckVars m))
          ⟨fieldChallengeCodec_lawful, trivial⟩) (hdesc m)
  exact challengeCodecsLawful_append ⟨vecChallengeCodec_lawful, trivial⟩ (hdesc C.depth)

private theorem suppSub_gkrSamplers {cw : ℕ} (x : (Fin (C.width 0) → Bool) → ZMod p) :
    PerChallenge.SuppSub (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
      (gkrSamplers C p cw) (C.protocol x).verifier.samplers := by
  have hU {α : Type} [Fintype α] [Nonempty α] (c : ProbComp α) :
      (ProbComp.eval c).support ⊆ (ProbComp.eval (ProbComp.uniform α)).support :=
    fun _ _ => by simp [ProbComp.eval_uniform]
  let rec hdesc : ∀ m, PerChallenge.SuppSub (C.descendSpec (F := ZMod p) m)
      (descendSamplersApprox C p cw m) (C.descend x m).verifier.samplers
    | 0 => trivial
    | m + 1 => suppSub_perChallenge_append
        (suppSub_perChallenge_append (suppSub_sumcheckSamplers (C.sumcheckVars m))
          ⟨hU _, trivial⟩) (hdesc m)
  exact suppSub_perChallenge_append ⟨hU _, trivial⟩ (hdesc C.depth)

private theorem validStrat_protocol (x : (Fin (C.width 0) → Bool) → ZMod p)
    (D : (Fin (C.width C.depth) → Bool) → ZMod p) :
    ∀ st ∈ OracleComp.support ((C.protocol x).prover D ()),
      ProverStrategy.ValidForCodecs (fun _ => True)
        (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
        (gkrCodecs C p) st := by
  let rec hDesc : ∀ m (claim : LayerClaim C (ZMod p) m) st,
        st ∈ OracleComp.support ((C.descend x m).prover claim ()) →
      ProverStrategy.ValidForCodecs (fun _ => True) (C.descendSpec (F := ZMod p) m)
        (descendCodecs C p m) st
    | 0, _, _, _ => trivial
    | m + 1, claim, st, hst => by
        supp_cases hst [LayeredCircuit.descend, Reduction.append] with ⟨st₁, hst₁, hst'⟩
        refine validStrat_append (Q := fun _ => True) _ (layerCodecs C p m) (descendCodecs C p m)
          st₁ _ ?_ (fun xw _ st₂ hst₂ => hDesc m xw.1 st₂ hst₂) st hst'
        supp_cases hst₁ [LayeredCircuit.layer, Reduction.append] with ⟨st₂, hst₂, hst''⟩
        refine validStrat_append _ (sumcheckCodecs p (C.sumcheckVars m)) _ st₂ _
          (validStrat_bundleRounds (C.summand m (C.value x m))
            (C.degreeOf_summand_le m (C.value x m)) le_rfl claim st₂ hst₂)
          (fun _ _ st₃ hst₃ => ?_) st₁ hst''
        supp_cases hst₃ [LayeredCircuit.lineStep]
        intro q st₄ hq
        supp_cases hq
        exact ⟨congrArg some (decodePoly_take_encodePoly (natDegree_restrictLine_le _ _ _)),
          fun _ _ _ => trivial⟩
  intro st hst
  supp_cases hst [LayeredCircuit.protocol, Reduction.append] with ⟨st₁, hst₁, hst'⟩
  supp_cases hst₁ [LayeredCircuit.outputStep]
  exact validStrat_append (Q := fun _ => True) (C.outputSpec (F := ZMod p))
    (vecChallengeCodec p (C.width C.depth), ()) (descendCodecs C p C.depth) _ _
    (fun _ _ hst₂ => by supp_cases hst₂; trivial)
    (fun xw _ st₂ hst₂ => hDesc C.depth xw.1 st₂ hst₂) st hst'

end Bridge

section InstanceBridge

variable {I : Type} (circuit : I → LayeredCircuit) (inst : Instance I) [Fact inst.modulus.Prime]

private theorem runWith_lineStep_eq (cw i : ℕ) (hi : i < (circuit inst.index).depth)
    (W : (Fin ((circuit inst.index).width i) → Bool) → ZMod inst.modulus)
    (st : LayerState) (hrem : st.remaining = i + 1) (sc : WordState)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond
      (lineStepExecWith circuit (fun q => pure (exactLineCheck circuit q)) inst cw st sc) s).map
        (Prod.map (LayerState.toClaim? (circuit inst.index) inst.modulus i) id) =
      ProbOracleComp.runWith respond
        (runWordState ((circuit inst.index).lineStep i W).verifier
          (polyProverCodec inst.modulus ((circuit inst.index).width i),
            fieldChallengeCodec inst.modulus, ())
          (Nat.cast <$> sampleModNat cw inst.modulus, ())
          ((toSumcheckClaim? inst.modulus ((circuit inst.index).sumcheckVars i) sc).map
            (fun c => (⟨vecOfList inst.modulus ((circuit inst.index).width (i + 1)) st.point, c⟩ :
              SumcheckEnd (circuit inst.index) (ZMod inst.modulus) i)))) s := by
  let p := inst.modulus
  have hp : 0 < p := Nat.Prime.pos Fact.out
  simp only [lineStepExecWith, map_pure, hrem, Nat.add_sub_cancel, runWordState, runWordRounds,
    runWith_norm, pmf_norm, fieldChallengeCodec]
  congr 1 with ⟨raw, s₁⟩ : 1
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [val_natCast_of_mem_sampleModNat hp ht]
  congr 1 with ⟨_, s₂⟩ : 1
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  by_cases hok : sc.ok
  · simp only [hok, ↓reduceIte, Option.map_some, Option.bind_some, LayerState.toClaim?,
      Bool.true_and]
    rw [LayeredCircuit.lineStep_outputOn]
    refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
    · simp only [exactLineCheck, decide_eq_true_eq, LineEquation.Correct, hi, hp, true_and,
        LayeredCircuit.lineAccepts, natDegree_decodePoly_le, LayeredCircuit.combine,
        SumcheckEnd.point, SumcheckEnd.left, SumcheckEnd.right, LayeredCircuit.sumcheckVars,
        ← Nat.cast_zero (R := ZMod p), ← Nat.cast_one (R := ZMod p), eval_decodePoly, p]
      rw [vecOfList_drop_natAdd, vecOfList_take_castAdd]
    · simp only [LayeredCircuit.lineClaim, SumcheckEnd.left, SumcheckEnd.right,
        LayeredCircuit.sumcheckVars, vecOfList_lineMod, eval_decodePoly]
      rw [vecOfList_drop_natAdd, vecOfList_take_castAdd]
  · simp [hok, LayerState.toClaim?]

private theorem runWith_layerExec_eq (cw i : ℕ) (hi : i < (circuit inst.index).depth)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (st : LayerState) (hrem : st.remaining = i + 1)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond
      (layerExecWith circuit (fun q => pure (exactLineCheck circuit q)) inst cw st) s).map
        (Prod.map (LayerState.toClaim? (circuit inst.index) inst.modulus i) id) =
      ProbOracleComp.runWith respond
        (runWordState ((circuit inst.index).layer x i).verifier
          (layerCodecs (circuit inst.index) inst.modulus i)
          (layerSamplersApprox (circuit inst.index) inst.modulus cw i)
          (st.toClaim? (circuit inst.index) inst.modulus (i + 1))) s := by
  let C := circuit inst.index
  let p := inst.modulus
  let W := C.value x i
  let z := vecOfList p (C.width (i + 1)) st.point
  dsimp only [LayeredCircuit.layer, Reduction.append, layerCodecs, layerSamplersApprox,
    layerExecWith]
  rw [runWordState_append, hrem, Nat.add_sub_cancel, two_mul]
  have hStart : st.toClaim? C p (i + 1) =
      (toSumcheckClaim? p 0 ⟨[], st.value, st.ok⟩).map (Sigma.mk z) := by
    cases hok : st.ok <;>
      simp [LayerState.toClaim?, toSumcheckClaim?, hok, z,
        Subsingleton.elim Fin.elim0 (vecOfList p 0 [])]
  exact runWith_bind_sim respond _ _ _ _ _ (LayerState.toClaim? C p i) s
    (hStart.symm ▸ runWith_sumcheckStage_eq (C.summand i W) z _ rfl (C.sumcheckVars i) respond s)
    fun sc _ s' => runWith_lineStep_eq circuit inst cw i hi W st hrem sc respond s'

private noncomputable def Verifier.LayerState.toInput?
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus) (st : LayerState) :
    Option Unit :=
  (st.toClaim? (circuit inst.index) inst.modulus 0).bind
    fun y => ((circuit inst.index).inputStep x).verifier.outputOn y ()

private theorem runWith_descend_eq (cw : ℕ)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus) :
    ∀ (m : ℕ), m ≤ (circuit inst.index).depth → ∀ (st : LayerState), st.remaining = m →
      ∀ {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate m
        (layerExecWith circuit (fun q => pure (exactLineCheck circuit q)) inst cw) st) s).map
          (Prod.map (LayerState.toInput? circuit inst x) id) =
        ProbOracleComp.runWith respond
          (runWordState ((circuit inst.index).descend x m).verifier
            (descendCodecs (circuit inst.index) inst.modulus m)
            (descendSamplersApprox (circuit inst.index) inst.modulus cw m)
            (st.toClaim? (circuit inst.index) inst.modulus m)) s
  | 0, _, st, _, _, respond, s => by
      simp only [OracleComp.iterate_zero, LayeredCircuit.descend, LayeredCircuit.descendSpec,
        descendCodecs, descendSamplersApprox, runWordState, runWordRounds, runWith_norm, pmf_norm,
        LayerState.toInput?, ↓reduceIte]
  | m + 1, hm, st, hrem, _, respond, s => by
      dsimp only [LayeredCircuit.descend, LayeredCircuit.descendSpec, Reduction.append,
        descendCodecs, descendSamplersApprox]
      rw [OracleComp.iterate_succ_bind, runWordState_append]
      exact runWith_bind_sim respond _ _ (LayerState.toClaim? (circuit inst.index) inst.modulus m)
        _ _ (LayerState.toInput? circuit inst x) s
        (runWith_layerExec_eq circuit inst cw m (by omega) x st hrem respond s)
        fun next hnext s' => runWith_descend_eq cw x m (by omega) next
          ((layerExecWith_support_bounds _ _ _ _ _ _ hnext).1.trans (congrArg (· - 1) hrem))
          respond s'

private theorem runWith_exactVerifier (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith respond
        (verifierWithLineCheck circuit (fun q => pure (exactLineCheck circuit q)) inst) s =
      ProbOracleComp.runWith respond
        (((circuit inst.index).protocol (tableFn inst.modulus
            ((circuit inst.index).width 0) inst.input)).verifier.wordVerifierWith
          (gkrCodecs (circuit inst.index) inst.modulus)
          (gkrSamplers (circuit inst.index) inst.modulus
            (coinBits inst.modulus (challengeCount (circuit inst.index))))
          (tableFn inst.modulus ((circuit inst.index).width (circuit inst.index).depth)
            inst.claimedOutput)) s := by
  let C := circuit inst.index
  let p := inst.modulus
  let cw := coinBits p (challengeCount C)
  let x := tableFn p (C.width 0) inst.input
  rw [wordVerifierWith_eq_runWordState, verifierWithLineCheck_of_le_minModulus circuit _ hmin]
  dsimp only [LayeredCircuit.protocol, Reduction.append, gkrCodecs, gkrSamplers]
  rw [runWordState_append, ProbOracleComp.runWith_map]
  have hOutEq (final : LayerState) :
      (final.ok && decide (evalTableMLEMod p (C.width 0) inst.input final.point =
        final.value % p)) = (LayerState.toInput? circuit inst x final).isSome := by
    cases hok : final.ok
    · simp [LayerState.toInput?, LayerState.toClaim?, hok]
    · simp only [LayerState.toInput?, LayerState.toClaim?, hok, ↓reduceIte, Bool.true_and,
        Option.bind_some, LayeredCircuit.inputStep, _root_.Cslib.Interactive.Verifier.outputOn,
        LayerClaim.ofPoint, LayerClaim.point, LayerClaim.value, evalTableMLEMod_eq_mod_iff, x]
      split_ifs with h <;> simp only [h, decide_true, decide_false, C, p] <;> rfl
  simpa only [PMF.map_id, Prod.map_id, ProbOracleComp.runWith_map] using
    runWith_map_bind_eq respond (outputPrefix C p cw inst.claimedOutput) _
      (LayerState.toClaim? C p C.depth) _ _ id Option.isSome s
      (runWith_outputPrefix C p cw inst.claimedOutput respond s) fun init hinit s' => by
        simpa only [Prod.map_id, PMF.map_id, ProbOracleComp.runWith_map, PMF.map_comp,
          Function.comp_def, Prod.map, id_eq, hOutEq, C, p, cw] using
          congrArg (PMF.map (Prod.map Option.isSome id))
            (runWith_descend_eq circuit inst cw x C.depth le_rfl init
              (remaining_of_mem_outputPrefix C p cw inst.claimedOutput init hinit) respond s')

private theorem toOuterMeasure_trueClaim_le_of_sim {α : Type} {State : Type}
    (μ : PMF (LayerState × State)) (ν : PMF (Option α × State))
    (f : LayerState → Option α) (L : Set α) {B : ℝ≥0∞}
    (hsim : μ.map (Prod.map f id) = ν)
    (hbound : ν.toOuterMeasure {r | ∃ y ∈ L, r.1 = some y} ≤ B) :
    μ.toOuterMeasure {r | ∃ y ∈ L, f r.1 = some y} ≤ B :=
  (PMF.toOuterMeasure_map_apply _ _ _).symm.trans_le (hsim ▸ hbound)

open Classical in
private theorem guarded_descend_sound
    (check : LineEquation I → FunctionOracleComp Unit Bool) (cw : ℕ)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (P : Complexity.Prover Unit) (m : ℕ) (hm : m ≤ (circuit inst.index).depth)
    (st : LayerState) (hrem : st.remaining = m)
    (hbad : ¬ st.trueClaim (circuit inst.index) inst.modulus x m) (s : P.State) :
    (P.run (OracleComp.iterate m
      (layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw) st) s).toOuterMeasure
        {r | r.1.trueClaim (circuit inst.index) inst.modulus x 0} ≤
      PerChallenge.sum _ ((circuit inst.index).descendError (F := ZMod inst.modulus) m) +
        PerChallenge.sum _
          (descendCloseErrors (circuit inst.index) inst.modulus
            (ENNReal.ofReal ((inst.modulus : ℝ) / 2 ^ cw)) m) := by
  let C := circuit inst.index
  let p := inst.modulus
  induction m generalizing st s with
  | zero =>
    simp [OracleComp.iterate_zero, Complexity.Prover.run_pure, PMF.toOuterMeasure_pure_apply, hbad]
  | succ m ih =>
    let layer := layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw
    have hb := (guarded_layer_le_exact circuit check inst cw st P s {r | r.trueClaim C p x m}
      fun r ⟨_, _, hy⟩ => by_contra fun h => by simp [LayerState.toClaim?, h] at hy).trans
      (toOuterMeasure_trueClaim_le_of_sim _ _ _ _
        (runWith_layerExec_eq circuit inst cw m hm x st hrem P.respond s)
        (runWordState_sound _ _ (closeTo_layerSamplers C p x m)
          (C.layer_rbrSound x m).sound _ (fun y hy hK => hbad ⟨y, hK, hy⟩) P s))
    rw [OracleComp.iterate_succ_bind, Complexity.Prover.run_eq_runWith, ProbOracleComp.runWith_bind]
    refine (Probability.PMF.toOuterMeasure_bind_le_add (P.run (layer st) s)
      (fun a => P.run (OracleComp.iterate m layer a.1) a.2) {a | a.1.trueClaim C p x m}
      {a | a.1.trueClaim C p x 0} _ fun a ha hag => ih (by omega) a.1
        ((layerExecWith_support_bounds _ _ _ _ _ _
          (ProbOracleComp.mem_support_of_mem P.respond ha)).1.trans (congrArg (· - 1) hrem))
        hag a.2).trans ((add_le_add_left hb _).trans_eq ?_)
    dsimp only [LayeredCircuit.descendError, LayeredCircuit.descendSpec, descendCloseErrors]
    simp only [PerChallenge.sum_append, C, p, add_assoc, add_left_comm, add_comm]

private theorem guarded_verifier_sound
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hbad : ¬ inst.CorrectOutputFor circuit) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck circuit (LineEquation.guardCheck circuit check) inst) P ≤
      (layerCost (circuit inst.index) : ℝ≥0∞) / inst.modulus := by
  let C := circuit inst.index
  let p := inst.modulus
  let cw := coinBits p (challengeCount C)
  let ε : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
  let x := tableFn p (C.width 0) inst.input
  have hinit := toOuterMeasure_trueClaim_le_of_sim _ _ _ _
    (runWith_outputPrefix C p cw inst.claimedOutput P.respond P.init) (by
      simpa only [Complexity.Prover.run_eq_runWith, PerChallenge.sum, add_zero] using
        runWordState_sound (C.outputStep (F := ZMod p)).verifier
          (vecChallengeCodec p (C.width C.depth), ())
          (δ := ((C.width C.depth : ℝ≥0∞) * ε, ()))
          ⟨by simpa only [ProbComp.eval_uniform, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast] using
              (closeTo_of_dist_le_ofReal
                (dist_replicateFin_sampleModNat_le (C.width C.depth) cw p)).symm, trivial⟩
          (C.outputStep_rbrSound x).sound (some (tableFn p (C.width C.depth) inst.claimedOutput))
          (fun y hy => (Option.some.inj hy).symm ▸ hbad) P P.init)
  rw [acceptProb, Probability.PMF.map_apply_eq_toOuterMeasure,
    verifierWithLineCheck_of_le_minModulus circuit _ hmin, Complexity.Prover.run_eq_runWith,
    ProbOracleComp.runWith_bind]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun a ha hag => by
      simpa only [Complexity.Prover.run_eq_runWith, ProbOracleComp.runWith_map,
        PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, Prod.map_fst, final_test_true_iff,
        C, p, cw, ε, x] using
        guarded_descend_sound circuit inst check cw x P C.depth le_rfl a.1
          (remaining_of_mem_outputPrefix C p cw inst.claimedOutput a.1
            (ProbOracleComp.mem_support_of_mem P.respond ha)) hag a.2).trans
    ((add_le_add_left hinit _).trans ?_)
  rw [add_add_add_comm, sum_descendCloseErrors, ← add_mul, ← Nat.cast_add,
    ← List.sum_map_range_eq_sum_range, ← challengeCount,
    C.outputError_add_sum_descendError (F := ZMod p), ZMod.card]
  refine (add_le_add_right (mul_div_coinBits_le (Nat.Prime.pos Fact.out)) _).trans_eq ?_
  simp only [← ENNReal.add_div, add_comm, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
    ← Nat.add_assoc, layerCost, List.sum_map_range_eq_sum_range, C, p]

end InstanceBridge

/-! ### Main soundness and completeness theorems -/

/-- Soundness of the word GKR loop with delegated wiring checks against an arbitrary stateful
prover. On an incorrect output, the algebraic reductions and finite-coin sampling contribute
`layerCost / modulus`. Amplified line checks cost at most a further `1 / 100` in total. -/
theorem acceptProb_verifierWithLineCheck_sound {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (hsound : ∀ q, ¬ q.Correct circuit → ∀ P, acceptProb (check q) P ≤
      (100 * max 1 ((circuit q.index).depth) : ℝ≥0∞)⁻¹)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hbad : ¬ inst.CorrectOutputFor circuit) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck circuit check inst) P ≤
      (layerCost (circuit inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  by_cases hmin : minModulus (circuit inst.index) ≤ inst.modulus
  · have : Fact inst.modulus.Prime := ⟨hp⟩
    exact (acceptProb_verifierWithLineCheck_le_guarded circuit check hsound inst P).trans
      (add_le_add_left (guarded_verifier_sound circuit inst check hmin hbad P) _)
  · simp [acceptProb, verifierWithLineCheck_of_lt_minModulus circuit check (not_le.mp hmin),
      Prover.run_pure]

/-- A `PSPACE` line-equation language with poly-time binary depth yields an oracle-PPT delegated
line checker giving perfect completeness and `layerCost / modulus + 1 / 100` soundness for
`verifierWithLineCheck`. -/
theorem Verifier.exists_complete_sound_of_lineLanguage {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hline : {q : LineEquation I | q.Correct C} ∈ PSPACE (encLineEquation I encI)) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C →
        ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  classical
  obtain ⟨V, answer, limit, hV, hl, hb, hc, hs⟩ := exists_statelessLineVerifier hd hline
  let check := LineEquation.withMessages encI V limit
  refine ⟨check, LineEquation.isOraclePPTOn_withMessages encI hV hl, fun inst hp hmin hcorr => ?_,
    acceptProb_verifierWithLineCheck_sound C check
      (fun q hq P => LineEquation.withMessages_sound encI limit q _ (hs q hq) P)⟩
  have : Fact inst.modulus.Prime := ⟨hp⟩
  let P := honestWordProver (gkrCodecs (C inst.index) inst.modulus)
    (((C inst.index).protocol (tableFn inst.modulus ((C inst.index).width 0) inst.input)).prover
      (tableFn inst.modulus ((C inst.index).width (C inst.index).depth) inst.claimedOutput) ())
  refine ⟨LineEquation.combinedProver encI C answer P, ?_⟩
  rw [acceptProb, Prover.run_eq_runWith,
    runWith_verifierWithLineCheck_congr C check (fun q => pure (exactLineCheck C q)) inst _
      P.respond
      (fun n => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inl ⟨n, rfl⟩))
      (fun ns => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inr ⟨ns, rfl⟩))
      (LineEquation.combinedProver_withMessages encI C V answer limit hb hc P),
    runWith_exactVerifier C inst hmin]
  exact acceptProb_wordVerifierWith_honestWordProver ((C inst.index).protocol_complete _)
    (challengeCodecsLawful_gkrCodecs _ _) (suppSub_gkrSamplers _ _ _) hcorr
    (validStrat_protocol _ _ _ _)

/-- A log-space-uniform Boolean wiring predicate suffices for the native word GKR loop on
prime moduli. When the prime meets `minModulus`, a stateful honest prover is accepted with
certainty on each correct output. For incorrect outputs the error is at most
`layerCost / modulus + 1 / 100`. The checker has a strict native polynomial clock on each line
equation. The honest prover is computationally unbounded. -/
theorem exists_complete_sound_uniformVerifier {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C →
        ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 :=
  exists_complete_sound_of_lineLanguage
    (ComputableInPolyTime.unary_to_binary.comp hu.depth_polyTime) (lineEquation_mem_PSPACE hu)

end Cslib.Interactive.GKR
