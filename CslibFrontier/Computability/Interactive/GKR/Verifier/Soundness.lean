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
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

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
    simp only [sumcheckStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hnil, hn,
      ProbOracleComp.runWith_pure]
  have hstep (cw : ℕ) (st : LayerState) (s' : State) :
      ProbOracleComp.runWith r₁ (layerExecWith C f inst cw st) s' =
        ProbOracleComp.runWith r₂ (layerExecWith C g inst cw st) s' := by
    simp only [layerExecWith, ProbOracleComp.runWith_bind,
      runWith_iterate_congr r₁ r₂ _ _ (hsc cw), lineStepExecWith, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, hnil, hn, ProbOracleComp.runWith_sample, hc]
  by_cases hmin : minModulus (C inst.index) ≤ inst.modulus
  · rw [verifierWithLineCheck_of_le_minModulus C f hmin,
      verifierWithLineCheck_of_le_minModulus C g hmin]
    simp only [outputPrefix, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hl,
      runWith_iterate_congr r₁ r₂ _ _ (hstep _)]
  · rw [verifierWithLineCheck_of_lt_minModulus C f (not_le.mp hmin),
      verifierWithLineCheck_of_lt_minModulus C g (not_le.mp hmin)]
    simp only [ProbOracleComp.runWith_pure]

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
    refine CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
      CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ => ?_
    simpa only [ProbOracleComp.runWith_map, Complexity.Prover.run] using (hcheck _ rfl _).map _
  have hloop (cw m : ℕ) (st : LayerState) (s : P.State) :
      CloseTo (P.run (OracleComp.iterate m (layerExecWith C check inst cw) st) s)
        (P.run (OracleComp.iterate m (layerExecWith C actual inst cw) st) s) (m * δ) := by
    induction m generalizing st s with
    | zero => simpa only [OracleComp.iterate_zero, Nat.cast_zero, zero_mul] using CloseTo.refl _
    | succ m ih =>
      simp only [OracleComp.iterate_succ_bind, Complexity.Prover.run, ProbOracleComp.runWith_bind,
        Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact (hlayer cw st s).bind fun a _ => ih a.1 a.2
  by_cases h : minModulus (C inst.index) ≤ inst.modulus
  · rw [verifierWithLineCheck_of_le_minModulus C check h,
      verifierWithLineCheck_of_le_minModulus C actual h]
    simp only [Complexity.Prover.run, ProbOracleComp.runWith_bind]
    exact CloseTo.bind_right _ fun _ _ => by
      simpa only [ProbOracleComp.runWith_map, Complexity.Prover.run] using (hloop _ _ _ _).map _
  · rw [verifierWithLineCheck_of_lt_minModulus C check (not_le.mp h),
      verifierWithLineCheck_of_lt_minModulus C actual (not_le.mp h)]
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
    · have hb : (P.run (check q) s).toOuterMeasure {a | a.1 = true} ≤ δ := by
        simpa only [acceptProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
          Set.preimage, Set.mem_singleton_iff, hq, δ, d, Complexity.Prover.run] using
          hsound q heq { P with init := s }
      intro event
      simp only [LineEquation.guardCheck, heq, decide_false, Bool.and_false,
        Complexity.Prover.run, ProbOracleComp.runWith_map, PMF.toOuterMeasure_map_apply]
      exact (MeasureTheory.measure_mono (s := event) (t :=
          ((fun a : Bool × P.State => (false, a.2)) ⁻¹' event) ∪ {a | a.1 = true}) fun ⟨b, _⟩ h =>
          match b with | false => Or.inl h | true => Or.inr rfl).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add_right hb _))
  have h := (closeTo_run_verifierWithLineCheck C check _ inst P hloc).map Prod.fst {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  refine h.trans (add_le_add_right ((mul_le_mul_left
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
  refine tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left (tsum_le_tsum fun _ =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le) zero_le
  simp only [LineEquation.guardCheck, exactLineCheck, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_pure, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
  split_ifs with hgood
  · exact Probability.PMF.toOuterMeasure_le_one _ _
  · refine (MeasureTheory.measure_mono (t := ∅) fun ⟨b, _⟩ h => ?_).trans (by simp)
    match b with
    | false => simpa using hG _ h
    | true => exact hgood (by simpa [Prod.map] using h)

/-! ### Word-level bridge, exact simulation, and statistical closeness -/

section Bridge

variable (C : LayeredCircuit) (p : ℕ) [Fact p.Prime]

private noncomputable def vecChallengeCodec (p k : ℕ) : ChallengeCodec (Fin k → ZMod p) where
  encode v := encNatList (List.ofFn fun j => (v j).val)
  decode w := vecOfList p k ((Decoder.list Decoder.nat).decode w)

private theorem vecChallengeCodec_lawful {p k : ℕ} [NeZero p] :
    (vecChallengeCodec p k).Lawful := fun v => by
  change vecOfList p k ((Decoder.list Decoder.nat).decode
      (encNatList (List.ofFn fun j : Fin k => (v j).val))) = v
  rw [(Decoder.list Decoder.nat).decode_enc, vecOfList_ofFn]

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
  have hEq := evalTableMLEMod_eq_mod_iff p (C.width 0) xs st.point st.value
  by_cases hok : st.ok
  · simp [LayerState.trueClaim, LayerState.toClaim?, hok, LayeredCircuit.layerLang,
      LayeredCircuit.value, LayerClaim.ofPoint, LayerClaim.value, LayerClaim.point, hEq]
  · simp [LayerState.trueClaim, LayerState.toClaim?, hok]

private theorem sum_descendCloseErrors (ε : ℝ≥0∞) :
    ∀ m, PerChallenge.sum (C.descendSpec (F := ZMod p) m) (descendCloseErrors C p ε m) =
      ((∑ i ∈ Finset.range m, (2 * C.width i + 1) : ℕ) : ℝ≥0∞) * ε
  | 0 => by simp [descendCloseErrors, LayeredCircuit.descendSpec, PerChallenge.sum]
  | m + 1 => by
      change PerChallenge.sum (C.layerSpec (F := ZMod p) m ++ C.descendSpec (F := ZMod p) m)
        (PerChallenge.append _ _ (layerCloseErrors C p ε m) (descendCloseErrors C p ε m)) = _
      rw [PerChallenge.sum_append, layerCloseErrors, PerChallenge.sum_append,
        PerChallenge.sum_iterate, sum_descendCloseErrors ε m, Finset.sum_range_succ]
      simp only [PerChallenge.sum, LayeredCircuit.sumcheckVars, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul]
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
  dsimp only [outputPrefix]
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, ProbComp.eval_map,
    ProbComp.eval_replicateFin_map_coords, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
  have henc : (vecChallengeCodec p (C.width C.depth)).encode (fun j => (u j : ZMod p)) =
      encNatList (List.ofFn u) :=
    congrArg encNatList (List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.getElem_ofFn, ZMod.val_natCast_of_lt (lt_of_mem_support_sampleModNat
        (Nat.Prime.pos Fact.out) ((ProbComp.mem_support_replicateFin_iff _ _ _).mp hu
          ⟨j, by simpa using hj⟩))])
  rw [henc]
  congr 1 with ⟨_, s₁⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 1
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
      (ProbComp.eval c).support ⊆ (ProbComp.eval (ProbComp.uniform α)).support := fun y _ => by
    rw [ProbComp.eval_uniform]
    exact PMF.mem_support_uniformOfFintype y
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
  have hLayer (i : ℕ) (claim : LayerClaim C (ZMod p) (i + 1)) st
      (hst : st ∈ OracleComp.support ((C.layer x i).prover claim ())) :
      ProverStrategy.ValidForCodecs (fun _ => True) (C.layerSpec (F := ZMod p) i)
        (layerCodecs C p i) st := by
    obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
    refine validStrat_append _ (sumcheckCodecs p (C.sumcheckVars i)) _ st₁ _
      (validStrat_bundleRounds (C.summand i (C.value x i))
        (C.degreeOf_summand_le i (C.value x i)) le_rfl claim st₁ hst₁)
      (fun _ _ st₂ hst₂ => ?_) st hst'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hst₂
    intro q st₃ hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hq)
    exact ⟨congrArg some (decodePoly_take_encodePoly (natDegree_restrictLine_le _ _ _)),
      fun _ _ _ => trivial⟩
  let rec hDesc : ∀ m (claim : LayerClaim C (ZMod p) m) st,
        st ∈ OracleComp.support ((C.descend x m).prover claim ()) →
      ProverStrategy.ValidForCodecs (fun _ => True) (C.descendSpec (F := ZMod p) m)
        (descendCodecs C p m) st
    | 0, _, _, _ => trivial
    | m + 1, claim, st, hst => by
        obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
        exact validStrat_append _ (layerCodecs C p m) (descendCodecs C p m) st₁ _
          (hLayer m claim st₁ hst₁) (fun ⟨c, _⟩ _ st₂ hst₂ => hDesc m c st₂ hst₂) st hst'
  intro st hst
  obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hst₁
  exact validStrat_append (Q := fun _ : LayerClaim C (ZMod p) C.depth × Unit => True)
    (R := fun _ : Unit × Unit => True) (C.outputSpec (F := ZMod p))
    (vecChallengeCodec p (C.width C.depth), ()) (descendCodecs C p C.depth) _ _
    (fun _ _ hst₂ => (OracleComp.eq_of_mem_supportWith_pure hst₂).symm ▸ trivial)
    (fun ⟨c, _⟩ _ st₂ hst₂ => hDesc C.depth c st₂ hst₂) st hst'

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
  let C := circuit inst.index
  let p := inst.modulus
  have hp : 0 < p := Nat.Prime.pos Fact.out
  simp only [lineStepExecWith, map_pure, hrem, Nat.add_sub_cancel, runWordState, runWordRounds,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
    ProbOracleComp.runWith_pure, Function.comp_def, Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [val_natCast_of_mem_sampleModNat hp ht]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  by_cases hok : sc.ok
  · simp only [hok, ↓reduceIte, Option.map_some, Option.bind_some]
    rw [LayeredCircuit.lineStep_outputOn]
    let xEnd : SumcheckEnd C (ZMod p) i :=
      ⟨vecOfList p (C.width (i + 1)) st.point,
        ⟨vecOfList p (C.sumcheckVars i) sc.challenges, (sc.claim : ZMod p)⟩⟩
    have hy : xEnd.left = vecOfList p (C.width i) (sc.challenges.take (C.width i)) :=
      (vecOfList_take_castAdd sc.challenges).symm
    have hw : xEnd.right =
        vecOfList p (C.width i) ((sc.challenges.drop (C.width i)).take (C.width i)) :=
      (vecOfList_drop_natAdd sc.challenges).symm
    let raw' := raw.take (polyLimit p (C.width i))
    let rs := decodeResidues p (C.width i) raw'
    have hcomb : exactLineCheck circuit
          ⟨inst.index, i, p, st.point, sc.challenges.take (C.width i),
            (sc.challenges.drop (C.width i)).take (C.width i), sc.claim,
            evalCoeffListMod p 0 rs, evalCoeffListMod p 1 rs⟩ =
        true ↔ C.lineAccepts i xEnd (decodePoly p (C.width i) raw') := by
      have hq0 : (decodePoly p (C.width i) raw').eval 0 =
          ((evalCoeffListMod p 0 rs : ℕ) : ZMod p) := by
        simpa only [Nat.cast_zero] using eval_decodePoly (p := p) (C.width i) raw' 0
      have hq1 : (decodePoly p (C.width i) raw').eval 1 =
          ((evalCoeffListMod p 1 rs : ℕ) : ZMod p) := by
        simpa only [Nat.cast_one] using eval_decodePoly (p := p) (C.width i) raw' 1
      simp only [exactLineCheck, decide_eq_true_eq, LineEquation.Correct, hi, hp, true_and,
        LayeredCircuit.lineAccepts, natDegree_decodePoly_le, LayeredCircuit.combine,
        hq0, hq1, hy, hw]
      with_unfolding_all rfl
    simp only [LayerState.toClaim?, Bool.true_and]
    split_ifs with h1 h2 h3
    · simp only [LayeredCircuit.lineClaim]
      rw [vecOfList_lineMod, ← hy, ← hw, ← eval_decodePoly (C.width i) _ t]
    · exact absurd (hcomb.mp h1) h2
    · exact absurd (hcomb.mpr h3) h1
    · rfl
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
  let sc₀ : WordState := ⟨[], st.value, st.ok⟩
  have hLayerDef : (C.layer x i).verifier =
      (C.sumcheckStage i W).verifier.append (C.lineStep i W).verifier := rfl
  rw [hLayerDef, layerCodecs, layerSamplersApprox, runWordState_append]
  dsimp only [layerExecWith]
  rw [hrem, Nat.add_sub_cancel, two_mul]
  have hStart : st.toClaim? C p (i + 1) = (toSumcheckClaim? p 0 sc₀).map (Sigma.mk z) := by
    have hel : Fin.elim0 = vecOfList p 0 [] := funext fun j => j.elim0
    by_cases hok : st.ok
    · simp [LayerState.toClaim?, toSumcheckClaim?, sc₀, hok, z, hel]
    · simp [LayerState.toClaim?, toSumcheckClaim?, sc₀, hok]
  exact runWith_bind_sim respond _ _ _ _ _ (LayerState.toClaim? C p i) s
    (hStart.symm ▸ runWith_sumcheckStage_eq (C.summand i W) z sc₀ rfl (C.sumcheckVars i) respond s)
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
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, LayeredCircuit.descend, LayeredCircuit.descendSpec, descendCodecs,
        descendSamplersApprox, runWordState, runWordRounds, ProbOracleComp.runWith_map,
        LayerState.toInput?, ↓reduceIte]
  | m + 1, hm, st, hrem, _, respond, s => by
      dsimp only [LayeredCircuit.descend, LayeredCircuit.descendSpec, descendCodecs,
        descendSamplersApprox]
      rw [OracleComp.iterate_succ_bind, show (((circuit inst.index).layer x m).append
          ((circuit inst.index).descend x m)).verifier =
        ((circuit inst.index).layer x m).verifier.append
          ((circuit inst.index).descend x m).verifier from rfl, runWordState_append]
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
  rw [wordVerifierWith_eq_runWordState, show (C.protocol x).verifier =
      (C.outputStep (F := ZMod p)).verifier.append (C.descend x C.depth).verifier from rfl,
    gkrCodecs, gkrSamplers, runWordState_append, ProbOracleComp.runWith_map,
    verifierWithLineCheck_of_le_minModulus circuit _ hmin]
  have hOutEq (final : LayerState) :
      (final.ok &&
        decide (evalTableMLEMod p (C.width 0) inst.input final.point = final.value % p)) =
        (LayerState.toInput? circuit inst x final).isSome := by
    rw [Bool.eq_iff_iff, final_test_true_iff]
    cases hok : final.ok
    · simp [LayerState.trueClaim, LayerState.toInput?, LayerState.toClaim?, hok]
    · simp only [LayerState.trueClaim, LayerState.toInput?, LayerState.toClaim?, hok, ↓reduceIte,
        Option.bind_some, LayeredCircuit.inputStep, _root_.Cslib.Interactive.Verifier.outputOn,
        LayeredCircuit.layerLang, LayeredCircuit.value, LayerClaim.ofPoint, Set.mem_ofPred_eq,
        Option.some.injEq, exists_eq_right']
      split_ifs with h
      · exact ⟨fun _ => rfl, fun _ => h⟩
      · exact ⟨fun h' => absurd h' h, fun h' => by cases h'⟩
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
    μ.toOuterMeasure {r | ∃ y ∈ L, f r.1 = some y} ≤ B := by
  have heq := congrArg (fun m => m.toOuterMeasure {r | ∃ y ∈ L, r.1 = some y}) hsim
  rw [PMF.toOuterMeasure_map_apply] at heq
  exact heq.le.trans hbound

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
  let ε := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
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
    dsimp only [LayeredCircuit.descendError, LayeredCircuit.descendSpec, descendCloseErrors,
      C, p, ε]
    rw [PerChallenge.sum_append, PerChallenge.sum_append]
    simp only [add_assoc, add_left_comm, add_comm]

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
  have hclose : PerChallenge.CloseTo (C.outputSpec (F := ZMod p))
      (C.outputStep (F := ZMod p)).verifier.samplers
      (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat cw p), ())
      ((C.width C.depth : ℝ≥0∞) * ε, ()) := ⟨by
        rw [ProbComp.eval_uniform]
        simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
          (closeTo_of_dist_le_ofReal
            (dist_replicateFin_sampleModNat_le (C.width C.depth) cw p)).symm, trivial⟩
  have hinit := toOuterMeasure_trueClaim_le_of_sim _ _ _ _
    (runWith_outputPrefix C p cw inst.claimedOutput P.respond P.init) (by
      simpa only [Complexity.Prover.run_eq_runWith, PerChallenge.sum, add_zero] using
        runWordState_sound _ (vecChallengeCodec p (C.width C.depth), ()) hclose
          (C.outputStep_rbrSound x).sound (some (tableFn p (C.width C.depth) inst.claimedOutput))
          (fun y hy => (Option.some.inj hy).symm ▸ hbad) P P.init)
  rw [acceptProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ ((add_le_add_left hinit
      (PerChallenge.sum _ (C.descendError (F := ZMod p) C.depth) +
        PerChallenge.sum _ (descendCloseErrors C p ε C.depth))).trans ?_)
  · rw [verifierWithLineCheck_of_le_minModulus circuit _ hmin, Complexity.Prover.run_eq_runWith,
      ProbOracleComp.runWith_bind]
    refine Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun a ha hag => ?_
    rw [ProbOracleComp.runWith_map, PMF.toOuterMeasure_map_apply]
    convert guarded_descend_sound circuit inst check cw x P C.depth le_rfl a.1
      (remaining_of_mem_outputPrefix C p cw inst.claimedOutput a.1
        (ProbOracleComp.mem_support_of_mem P.respond ha)) hag a.2 using 1
    congr 1
    ext r
    exact final_test_true_iff C p inst.input r.1
  · have hsum : (C.width C.depth : ℝ≥0∞) * ε +
        PerChallenge.sum _ (descendCloseErrors C p ε C.depth) ≤ 1 / (p : ℝ≥0∞) := by
      rw [sum_descendCloseErrors, ← add_mul, ← Nat.cast_add,
        ← show challengeCount C = C.width C.depth + ∑ i ∈ Finset.range C.depth, (2 * C.width i + 1)
          by rw [challengeCount, List.sum_map_range_eq_sum_range]]
      exact mul_div_coinBits_le (Nat.Prime.pos Fact.out)
    rw [add_add_add_comm, C.outputError_add_sum_descendError (F := ZMod p), ZMod.card]
    refine (add_le_add_right hsum _).trans_eq ?_
    rw [← ENNReal.add_div, add_comm, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
      ← Nat.add_assoc, ← show layerCost C = 1 + C.width C.depth +
        ∑ i ∈ Finset.range C.depth, 5 * C.width i by
          rw [layerCost, List.sum_map_range_eq_sum_range]]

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
  · rw [Complexity.acceptProb_eq_zero P (by
      rw [verifierWithLineCheck_of_lt_minModulus circuit check (not_le.mp hmin)]
      simp [Complexity.Prover.run_pure])]
    exact zero_le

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
  let C₀ := C inst.index
  let p := inst.modulus
  let x := tableFn p (C₀.width 0) inst.input
  let D := tableFn p (C₀.width C₀.depth) inst.claimedOutput
  let P : Cslib.Complexity.Prover Unit :=
    honestWordProver (gkrCodecs C₀ p) ((C₀.protocol x).prover D ())
  have hP :
      acceptProb (verifierWithLineCheck C (fun q => pure (exactLineCheck C q)) inst) P = 1 := by
    rw [acceptProb, Complexity.Prover.run_eq_runWith, runWith_exactVerifier C inst hmin]
    exact acceptProb_wordVerifierWith_honestWordProver (C₀.protocol_complete x)
      (challengeCodecsLawful_gkrCodecs C₀ p)
      (suppSub_gkrSamplers (cw := coinBits p (challengeCount C₀)) C₀ p x)
      (show D = C₀.output x by simpa [Instance.CorrectOutputFor, C₀, p, x, D] using hcorr)
      (validStrat_protocol C₀ p x D)
  refine ⟨LineEquation.combinedProver encI C answer P, ?_⟩
  simpa only [acceptProb, Prover.run_eq_runWith] using
    (congrArg (fun μ => μ.map Prod.fst true)
      (runWith_verifierWithLineCheck_congr C check (fun q => pure (exactLineCheck C q)) inst
        (LineEquation.combinedProver encI C answer P).respond P.respond
        (fun n => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inl ⟨n, rfl⟩))
        (fun ns => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inr ⟨ns, rfl⟩))
        (fun q s => LineEquation.combinedProver_withMessages encI C V answer limit hb hc P q s)
        P.init)).trans hP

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
