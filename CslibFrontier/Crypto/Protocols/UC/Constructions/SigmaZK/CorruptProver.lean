/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Corrupt-Prover Indistinguishability Proofs for UC Sigma Zero-Knowledge

Internal proof module for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`
proving the two corrupt-prover cases (`0 ∈ C`):

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_C01`: both parties corrupted
  (`C = {0, 1}`), exact `0` advantage.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_C0`: corrupted prover with honest
  verifier (`C = {0}`), advantage at most `α κ` via lazy-challenge sampling (`MidC0State`),
  `IdenticalUntilBad`, 2-special soundness, and a private one-shot bad-event bound.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Case 1: Both parties corrupted (`C = {0, 1}`, exact `0` error) -/

private def invC01 {κ : ℕ} : RealState cfg κ → Prop
  | ((p, v), _) => p = .idle ∧ v = .idle

private def repC01 {κ : ℕ} : RealState cfg κ → IdealState X T E Z
  | ((_, _), fc) => ({ fcom := fc }, { corrupt0 := true })

public section

/-- Dummy-adversary distinguishing bound when both parties are corrupted (`C = {0, 1}`): exact `0`.
-/
theorem advantage_sigmaZK_C01 [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} (κ : ℕ)
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) ({0, 1} : Finset (Fin 2)) Env κ z = 0 := by
  have hsim : ∀ q s, invC01 cfg s →
      (∀ x ∈ (realStep cfg κ {0, 1} q s).support, invC01 cfg x.2) ∧
      (realStep cfg κ {0, 1} q s).map (Prod.map id (repC01 cfg)) =
        idealStep cfg simComp κ {0, 1} q (repC01 cfg s) := by
    rintro q ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl⟩
    rcases q with ⟨i, _⟩ | ⟨_, _⟩ | oq | _
    · have hi : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
      simp [sigma_zk_simps, hi, invC01, repC01]
    · simp [sigma_zk_simps, invC01, repC01]
    · cases oq <;> simp [sigma_zk_simps, invC01, repC01]
    · simp [sigma_zk_simps, invC01, repC01]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := realStep cfg κ {0, 1}) (oracle' := idealStep cfg simComp κ {0, 1})
    (represent := repC01 cfg) (invariant := invC01 cfg)
    (fun q s hs a s' h => (hsim q s hs).1 (a, s') h) (fun q s hs => (hsim q s hs).2)
    (Env κ z) ((.idle, .idle), .idle) ⟨rfl, rfl⟩
  unfold advantage
  rw [exec_real_eq_runWith, exec_ideal_eq_runWith]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, decide_true]
  rw [show (ProbOracleComp.runWith (realStep cfg κ {0, 1}) (Env κ z) ((.idle, .idle), .idle)).map
      Prod.fst = _ from by
        simpa [PMF.map_comp, Function.comp_def, repC01] using congrArg (PMF.map Prod.fst) hmap,
    Game.advantage_self]

end

/-! ### Private one-shot bad-event helpers -/

private theorem toOuterMeasure_subsingleton_le {α : Type} (μ : PMF α) {S : Set α}
    (hsub : S.Subsingleton) {c : ℝ≥0∞} (hμ : ∀ a, μ a ≤ c) : μ.toOuterMeasure S ≤ c := by
  rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · exact le_of_eq_of_le μ.toOuterMeasure.empty zero_le
  · simpa only [PMF.toOuterMeasure_apply_singleton] using hμ a

private theorem oneShotBad_aux {Query : Type} {spec : Query → Type} {S α : Type}
    (step : (q : Query) → S → PMF (spec q × (S × Bool))) (good : S → Prop) (armed : S → Bool)
    (ε : ℝ≥0∞)
    (hstep : ∀ q s, good s →
      (∀ y ∈ (step q s).support,
        let (_, (s', b)) := y
        b = false ∧ good s' ∧ (armed s' = true → armed s = true)) ∨
      (armed s = true ∧
        (∀ y ∈ (step q s).support,
          let (_, (s', b)) := y
          b = false → good s' ∧ armed s' = false) ∧
        (step q s).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ ε))
    (prog : ProbOracleComp spec α) (s : S) (b : Bool) (hs : b = false → good s) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag step) prog (s, b)).toOuterMeasure
      {x | OracleComp.FlagBad x.2} ≤
      if b then 1 else if armed s then ε else 0 := by
  induction prog using ProbOracleComp.induction generalizing s b with
  | pure _ => cases b <;> simp [OracleComp.FlagBad]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
    exact Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun i => ih i s b hs
  | query_bind q cont ih =>
    cases b with
    | true => exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, OracleComp.withBadFlag_false]
      rcases hstep q s (hs rfl) with hsafe | ⟨harm, hdisarm, hbad⟩
      · have h := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (step q s)
          (fun x => ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2)
          ∅ {y | OracleComp.FlagBad y.2} (if armed s then ε else 0) fun ⟨a, s', bf⟩ hmem _ => by
            obtain ⟨rfl, hgs', hmon⟩ := hsafe (a, (s', bf)) hmem
            refine (ih a s' false (fun _ => hgs')).trans ?_
            cases h1 : armed s' <;> cases h2 : armed s <;> simp_all
        simpa using h
      · simp only [harm, ↓reduceIte]
        have h := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (step q s)
          (fun x => ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2)
          {y | OracleComp.FlagBad y.2} {y | OracleComp.FlagBad y.2} 0
          fun ⟨a, s', bf⟩ hmem hnb => by
            cases bf
            · obtain ⟨hgs', hna⟩ := hdisarm (a, (s', false)) hmem rfl
              simpa [hna] using ih a s' false (fun _ => hgs')
            · exact (hnb rfl).elim
        rw [add_zero] at h
        exact h.trans hbad

private theorem pureSafeStep {α S : Type} {good : S → Prop} {armed : S → Bool}
    {a : α} {s s' : S} (hs' : good s') (harm : armed s' = true → armed s = true) :
    ∀ y ∈ (PMF.pure (a, (s', false))).support,
      let (_, (s'', b)) := y
      b = false ∧ good s'' ∧ (armed s'' = true → armed s = true) := fun _ hy =>
  (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨rfl, hs', harm⟩

/-! ### Case 4: Corrupted prover (`C = {0}`, 3 hops via `MidC0`, error `≤ α κ`) -/

private inductive MidC0State (X T E : Type) : Type
  | idle
  | pending (recDel : Bool)
  | opened (e : E) (x : X) (t : T) (recDel opDel : Bool)
  | done (e : E) (out : Option X) (recDel opDel : Bool)

private def midC0StepRouted {X T E : Type}
    (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) (s : MidC0State X T E) :
    RoutedNetR (ValComOutput E) (Option (ValComOutput E)) × MidC0State X T E :=
  match rq with
  | .inl (i, cx) =>
    if i = 0 then
      match cx, s with
      | .query, .pending rd => (.inl (if rd then some .receipt else none), .pending rd)
      | .query, .opened e x t rd od =>
        (.inl (if od then some (.opened e) else if rd then some .receipt else none),
          .opened e x t rd od)
      | .query, .done e out rd od =>
        (.inl (if od then some (.opened e) else if rd then some .receipt else none),
          .done e out rd od)
      | _, _ => (.inl none, s)
    else (.inl none, s)
  | .inr bq =>
    match bq, s with
    | .query, .idle => (.inr none, .idle)
    | .query, .pending rd => (.inr (some .receipt), .pending rd)
    | .query, .opened e x t rd od => (.inr (some (.opened e)), .opened e x t rd od)
    | .query, .done e out rd od => (.inr (some (.opened e)), .done e out rd od)
    | .deliverCommit, .pending _ => (.inr none, .pending true)
    | .deliverCommit, .opened e x t _ od => (.inr none, .opened e x t true od)
    | .deliverCommit, .done e out _ od => (.inr none, .done e out true od)
    | .deliverOpen, .opened e x t rd od =>
      (.inr none, .opened e x t rd (if rd then true else od))
    | .deliverOpen, .done e out rd od =>
      (.inr none, .done e out rd (if rd then true else od))
    | _, _ => (.inr none, s)

private noncomputable def midC0Step (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) : PMF (ExecSpec W X T E Z q × MidC0State X T E) :=
  match q with
  | .inl (i, inp) =>
    if i = 1 then
      match inp, s with
      | .query, .done _ (some x) _ _ =>
        let r : Option (ZKOutput X) :=
          if isIdeal then
            (if Classical.propDecidable (∃ w, cfg.rel w x) |>.decide then some (.verified x)
             else none)
          else some (.verified x)
        PMF.pure (r, s)
      | _, _ => PMF.pure (none, s)
    else PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    match s with
    | .idle => PMF.pure (.inr (.inl .ack), .pending false)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) => PMF.pure (.inr (.inl (.commitMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    match s with
    | .pending recDel =>
      (cfg.sampleChallenge κ).eval.map fun e => (.inr (.inl .ack), .opened e x t recDel false)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) => PMF.pure (.inr (.inl (.respMsg none)), s)
  | .inr (.inr (.inl (.deliverResp z))) =>
    match s with
    | .opened e x t recDel opDel =>
      let out := if (cfg.proto κ).verify x t e z then some x else none
      PMF.pure (.inr (.inl .ack), .done e out recDel opDel)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr rq)) =>
    let res := midC0StepRouted rq s
    PMF.pure (.inr (.inr res.1), res.2)

private def midC0WrapReal (κ : ℕ) (v : ZKVerifierState X T E) (fc : ValComState E) :
    RealState cfg κ :=
  ((.idle, v), fc)

private noncomputable def midC0WrapIdeal (v : ZKVerifierState X T E) (fc : ValComState E) :
    IdealState X T E Z :=
  let sf : ZKState X := match v with
    | .done (some x) =>
      if (Classical.propDecidable (∃ w, cfg.rel w x)).decide then
        { corrupt0 := true, stmt := some x, delivered := true }
      else { corrupt0 := true }
    | _ => { corrupt0 := true }
  ({ fcom := fc, verifier := v }, sf)

private noncomputable def midC0Relate {S : Type} (κ : ℕ)
    (wrap : ZKVerifierState X T E → ValComState E → S) : MidC0State X T E → PMF S
  | .idle => PMF.pure (wrap .idle .idle)
  | .pending recDel => (cfg.sampleChallenge κ).eval.map fun e =>
      wrap (.committed e) (.active e ⟨false, recDel, false⟩)
  | .opened e x t recDel opDel =>
      PMF.pure (wrap (.opened e x t) (.active e ⟨true, recDel, opDel⟩))
  | .done e out recDel opDel =>
      PMF.pure (wrap (.done out) (.active e ⟨true, recDel, opDel⟩))

private theorem runWith_midC0_dispatch {S : Type} (κ : ℕ) (isIdeal : Bool)
    (o' : (q : ExecQ W X T E Z) → S → PMF (ExecSpec W X T E Z q × S))
    (wrap : ZKVerifierState X T E → ValComState E → S)
    (hInl : ∀ i inp v fc, o' (.inl (i, inp)) (wrap v fc) =
      let r : Option (ZKOutput X) :=
        if i = 1 then
          match inp, v with
          | .query, .done (some x) =>
            if isIdeal then
              if (Classical.propDecidable (∃ w, cfg.rel w x)).decide then some (.verified x)
              else none
            else some (.verified x)
          | _, _ => none
        else none
      PMF.pure (r, wrap v fc))
    (hInrInl : ∀ p v fc, o' (.inr (.inl p)) (wrap v fc) = PMF.pure (.inl none, wrap v fc))
    (hOuter : ∀ oq v fc, o' (.inr (.inr (.inl oq))) (wrap v fc) =
      match oq with
      | .initChallenge =>
        match v with
        | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
            (.inr (.inl .ack), wrap (.committed e) (ValComState.stepInput 1 1 (.commit e) fc).2)
        | _ => PMF.pure (.inr (.inl .ack), wrap v fc)
      | .readCommit => PMF.pure (.inr (.inl (.commitMsg none)), wrap v fc)
      | .deliverCommit x t =>
        match v with
        | .committed e =>
          PMF.pure (.inr (.inl .ack), wrap (.opened e x t) (ValComState.applyOpen fc))
        | _ => PMF.pure (.inr (.inl .ack), wrap v fc)
      | .readResp => PMF.pure (.inr (.inl (.respMsg none)), wrap v fc)
      | .deliverResp z =>
        match v with
        | .opened e x t =>
          let out := if (cfg.proto κ).verify x t e z then some x else none
          PMF.pure (.inr (.inl .ack), wrap (.done out) fc)
        | _ => PMF.pure (.inr (.inl .ack), wrap v fc))
    (hRouted : ∀ rq v fc, o' (.inr (.inr (.inr rq))) (wrap v fc) =
      let res := ValComState.stepRouted 1 {0} rq fc
      PMF.pure (.inr (.inr res.1), wrap v res.2))
    (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (midC0Step cfg κ isIdeal) prog .idle).map Prod.fst =
      (ProbOracleComp.runWith o' prog (wrap .idle .idle)).map Prod.fst := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hsim := ProbOracleComp.runWith_simulation
    (oracle := midC0Step cfg κ isIdeal) (oracle' := o')
    (relate := midC0Relate cfg κ wrap) ?_ prog .idle
  · have hfst := congrArg (PMF.map Prod.fst) hsim
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_const, PMF.map,
      midC0Relate] using hfst
  · intro q s
    have hnoop : ∀ (r : ExecSpec W X T E Z q), midC0Step cfg κ isIdeal q s = PMF.pure (r, s) →
        (∀ v fc, o' q (wrap v fc) = PMF.pure (r, wrap v fc)) →
        (midC0Step cfg κ isIdeal q s).bind (fun p => (midC0Relate cfg κ wrap p.2).map (p.1, ·)) =
          (midC0Relate cfg κ wrap s).bind (o' q) := fun r h1 h2 => by
      rw [h1, PMF.pure_bind]
      cases s <;> simp only [midC0Relate, h2, PMF.pure_bind, PMF.bind_bind, PMF.map,
        Function.comp_def]
    rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | ⟨i, cx⟩ | bq
    · fin_cases i
      · exact hnoop none (by simp [midC0Step]) (fun _ _ => by simp [hInl])
      · cases inp with
        | prove _ _ => exact hnoop none (by simp [midC0Step]) (fun _ _ => by simp [hInl])
        | query =>
          cases s with
          | done _ ox _ _ =>
            cases ox <;> simp [midC0Step, midC0Relate, hInl, PMF.map, Function.comp_def]
          | _ => simp [midC0Step, midC0Relate, hInl, PMF.map, Function.comp_def]
    · exact hnoop (.inl none) rfl (hInrInl _)
    · cases oq with
      | readCommit => exact hnoop (.inr (.inl (.commitMsg none))) rfl (hOuter _)
      | readResp => exact hnoop (.inr (.inl (.respMsg none))) rfl (hOuter _)
      | _ =>
        cases s <;> simp [midC0Step, midC0Relate, hOuter, ValComState.stepInput,
          ValComState.committed, ValComState.applyOpen, PMF.map, Function.comp_def]
    · fin_cases i
      · cases cx <;> cases s <;>
          simp [midC0Step, midC0StepRouted, midC0Relate, hRouted, ValComState.stepRouted, h0,
            ValComState.stepInput, ValComState.receiverView, PMF.map, Function.comp_def]
      · exact hnoop (.inr (.inr (.inl none))) (by simp [midC0Step, midC0StepRouted])
          (fun _ _ => by simp [hRouted, ValComState.stepRouted, h1])
    · cases bq with
      | deliverOpen =>
        cases s with
        | opened _ _ _ rd _ | done _ _ rd _ =>
          cases rd <;> simp [midC0Step, midC0StepRouted, midC0Relate, hRouted,
            ValComState.stepRouted, ValComState.stepBackdoor, ValComState.applyDeliverOpen,
            PMF.map, Function.comp_def]
        | _ =>
          simp [midC0Step, midC0StepRouted, midC0Relate, hRouted, ValComState.stepRouted,
            ValComState.stepBackdoor, ValComState.applyDeliverOpen, PMF.map, Function.comp_def]
      | _ =>
        cases s <;> simp [midC0Step, midC0StepRouted, midC0Relate, hRouted,
          ValComState.stepRouted, ValComState.stepBackdoor, ValComState.backdoorView,
          ValComState.applyDeliverCommit, PMF.map, Function.comp_def]

private theorem runWith_midC0_real [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (midC0Step cfg κ false) prog .idle).map Prod.fst =
      (ProbOracleComp.runWith (realStep cfg κ {0}) prog ((.idle, .idle), .idle)).map Prod.fst
    := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  refine runWith_midC0_dispatch cfg κ false (realStep cfg κ {0}) (midC0WrapReal cfg κ)
    ?_ (fun _ _ _ => rfl) ?_ (fun _ _ _ => rfl) prog
  · intro i inp v _
    fin_cases i
    · simp [sigma_zk_simps, midC0WrapReal, h0]
    · cases inp with
      | prove _ _ => simp [sigma_zk_simps, midC0WrapReal, h1]
      | query =>
        cases v with
        | done ox => cases ox <;> simp [sigma_zk_simps, midC0WrapReal, h1]
        | _ => simp [sigma_zk_simps, midC0WrapReal, h1]
  · intro oq v _
    cases oq <;> cases v <;> simp [sigma_zk_simps, midC0WrapReal, h0, h1]

private theorem runWith_midC0_ideal [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} (κ : ℕ)
    (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (midC0Step cfg κ true) prog .idle).map Prod.fst =
      (ProbOracleComp.runWith (idealStep cfg simComp κ {0}) prog ({}, { corrupt0 := true })).map
        Prod.fst := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  refine runWith_midC0_dispatch cfg κ true (idealStep cfg simComp κ {0}) (midC0WrapIdeal cfg)
    ?_ (fun _ _ _ => rfl) ?_ (fun _ _ _ => rfl) prog
  · intro i inp v _
    fin_cases i
    · simp [sigma_zk_simps, midC0WrapIdeal, h0]
    · cases inp with
      | prove _ _ => simp [sigma_zk_simps, midC0WrapIdeal, h1]
      | query =>
        cases v with
        | done ox =>
          cases ox with
          | none => simp [sigma_zk_simps, midC0WrapIdeal, h1]
          | some x =>
            classical
            by_cases hex : ∃ w, cfg.rel w x <;> simp [sigma_zk_simps, midC0WrapIdeal, h1, hex]
        | _ => simp [sigma_zk_simps, midC0WrapIdeal, h1]
  · intro oq v _
    cases oq with
    | deliverResp z =>
      cases v with
      | opened e x t =>
        by_cases hvf : (cfg.proto κ).verify x t e z = true
        · classical
          by_cases hex : ∃ w, cfg.rel w x <;>
            simp [sigma_zk_simps, midC0WrapIdeal, h0, h1, hvf, hex, fzkMembershipStepCorruptProve,
              fzkMembershipStepDeliver]
        · simp [sigma_zk_simps, midC0WrapIdeal, h0, h1, hvf]
      | _ => simp [sigma_zk_simps, midC0WrapIdeal, h1]
    | _ => cases v <;> simp [sigma_zk_simps, midC0WrapIdeal, h0, h1]

private noncomputable def midC0FlagStep (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) : PMF (ExecSpec W X T E Z q × (MidC0State X T E × Bool)) :=
  match q, s with
  | .inr (.inr (.inl (.deliverCommit x t))), .pending recDel =>
    (cfg.sampleChallenge κ).eval.map fun e =>
      let bad : Bool :=
        (Classical.propDecidable ((¬ ∃ w, cfg.rel w x) ∧ ∃ z, (cfg.proto κ).Accepts x t e z)).decide
      (.inr (.inl .ack), (.opened e x t recDel false, bad))
  | .inl (1, .query), .done e (some x) recDel opDel =>
    let r : Option (ZKOutput X) :=
      if isIdeal then
        (if (Classical.propDecidable (∃ w, cfg.rel w x)).decide then some (.verified x) else none)
      else some (.verified x)
    let bad : Bool := (Classical.propDecidable (¬ ∃ w, cfg.rel w x)).decide
    PMF.pure (r, (.done e (some x) recDel opDel, bad))
  | q, s => (midC0Step cfg κ isIdeal q s).map fun x => (x.1, (x.2, false))

private theorem midC0FlagStep_map_fst (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) :
    (midC0FlagStep cfg κ isIdeal q s).map (Prod.map id Prod.fst) =
      midC0Step cfg κ isIdeal q s := by
  have hdef {α : Type} (μ : PMF (α × MidC0State X T E)) :
      (μ.map fun x => (x.1, (x.2, false))).map (Prod.map id Prod.fst) = μ :=
    (PMF.map_comp _ _ _).trans (PMF.map_id _)
  rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | _ <;> try exact hdef _
  · fin_cases i <;> try exact hdef _
    cases inp <;> try exact hdef _
    rcases s with _ | _ | ⟨_, _, _, _, _⟩ | ⟨_, _ | _, _, _⟩ <;> try exact hdef _
    simp only [Fin.mk_one, Fin.isValue, midC0FlagStep, midC0Step, ↓reduceIte, PMF.pure_map]
    rfl
  · cases oq <;> try exact hdef _
    cases s <;> try exact hdef _
    simp only [midC0FlagStep, midC0Step, PMF.map_comp]
    rfl

private def goodC0 (κ : ℕ) : MidC0State X T E → Prop
  | .idle | .pending _ => True
  | .opened e x t _ _ => (∃ w, cfg.rel w x) ∨ ¬ ∃ z, (cfg.proto κ).Accepts x t e z
  | .done _ (some x) _ _ => ∃ w, cfg.rel w x
  | .done _ none _ _ => True

private def armedC0 {X T E : Type} : MidC0State X T E → Bool
  | .idle | .pending _ => true
  | .opened _ _ _ _ _ | .done _ _ _ _ => false

private theorem midC0StepRouted_preserves (κ : ℕ)
    (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) (s : MidC0State X T E)
    (hs : goodC0 cfg κ s) :
    goodC0 cfg κ (midC0StepRouted rq s).2 ∧ armedC0 (midC0StepRouted rq s).2 = armedC0 s := by
  rcases rq with ⟨i, cx⟩ | bq
  · by_cases hi : i = 0 <;> simp only [midC0StepRouted, hi, ↓reduceIte]
    · cases cx <;> cases s <;> exact ⟨hs, rfl⟩
    · exact ⟨hs, trivial⟩
  · cases bq <;> rcases s with _ | _ | ⟨_, _, _, _, _⟩ | ⟨_, _ | _, _, _⟩ <;> exact ⟨hs, rfl⟩

public section

/-- Dummy-adversary distinguishing bound for corrupted prover (`C = {0}`): error at most `α κ`. -/
theorem advantage_sigmaZK_C0 [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {α : ℕ → ℝ≥0} (κ : ℕ)
    (hsound : ∃ extract : X → T → E → Z → E → Z → W,
      (cfg.proto κ).SpecialSoundness cfg.rel extract)
    (hatom : ∀ e, (cfg.sampleChallenge κ).eval e ≤ (α κ : ℝ≥0∞))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) ({0} : Finset (Fin 2)) Env κ z ≤ α κ := by
  have hiub : ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (midC0FlagStep cfg κ false))
      (OracleComp.withBadFlag (midC0FlagStep cfg κ true)) OracleComp.FlagBad := by
    apply ProbOracleComp.identicalUntilBad_withBadFlag
    intro q s _ _
    rcases q with ⟨i, inp⟩ | _ | oq | _ <;> try rfl
    · fin_cases i <;> try rfl
      cases inp <;> try rfl
      rcases s with _ | _ | ⟨_, _, _, _, _⟩ | ⟨_, _ | x, _, _⟩ <;> try rfl
      classical
      by_cases hex : ∃ w, cfg.rel w x <;> simp [midC0FlagStep, hex]
    · cases oq <;> try rfl
      cases s <;> rfl
  have hbad : (ProbOracleComp.runWith (OracleComp.withBadFlag (midC0FlagStep cfg κ false))
      (Env κ z) (.idle, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ (α κ : ℝ≥0∞) := by
    have h := oneShotBad_aux (step := midC0FlagStep cfg κ false) (good := goodC0 cfg κ)
      (armed := armedC0) (ε := (α κ : ℝ≥0∞)) ?_ (Env κ z) .idle false (fun _ => trivial)
    · simpa [armedC0] using h
    · intro q s hs
      have hstay {r} {P : Prop} (h : midC0FlagStep cfg κ false q s = PMF.pure (r, (s, false))) :
          (∀ y ∈ (midC0FlagStep cfg κ false q s).support,
            let (_, (s', b)) := y
            b = false ∧ goodC0 cfg κ s' ∧ (armedC0 s' = true → armedC0 s = true)) ∨ P :=
        Or.inl (h ▸ pureSafeStep hs id)
      rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | rq
      · fin_cases i
        · exact hstay (r := none) (by simp [midC0FlagStep, midC0Step, PMF.pure_map])
        · cases inp with
          | prove _ _ => exact hstay (r := none) (by simp [midC0FlagStep, midC0Step, PMF.pure_map])
          | query =>
            cases s with
            | done _ ox _ _ =>
              cases ox with
              | none => exact hstay (r := none) (by simp [midC0FlagStep, midC0Step, PMF.pure_map])
              | some x =>
                exact hstay (r := some (.verified x))
                  (by simp [midC0FlagStep, show ∃ w, cfg.rel w x from hs])
            | _ => exact hstay (r := none) (by simp [midC0FlagStep, midC0Step, PMF.pure_map])
      · exact hstay (PMF.pure_map _ _)
      · cases oq with
        | initChallenge =>
          cases s <;> try exact hstay (PMF.pure_map _ _)
          exact Or.inl (by
            simp only [midC0FlagStep, midC0Step, PMF.pure_map]
            exact pureSafeStep trivial fun _ => rfl)
        | deliverCommit x t =>
          cases s <;> try exact hstay (PMF.pure_map _ _)
          refine Or.inr ⟨rfl, fun y hy hb => ?_, ?_⟩
          · simp only [midC0FlagStep, PMF.mem_support_map_iff] at hy
            rcases hy with ⟨_, _, rfl⟩
            simp only [decide_eq_false_iff_not, not_and] at hb
            exact ⟨or_iff_not_imp_left.mpr hb, rfl⟩
          · simp only [midC0FlagStep, PMF.toOuterMeasure_map_apply]
            refine toOuterMeasure_subsingleton_le (cfg.sampleChallenge κ).eval ?_ hatom
            intro e₁ he₁ e₂ he₂
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, OracleComp.FlagBad,
              decide_eq_true_eq] at he₁ he₂
            by_contra hne
            obtain ⟨_, hss⟩ := hsound
            exact he₁.1 (hss.exists_witness hne he₁.2.choose_spec he₂.2.choose_spec)
        | deliverResp z =>
          cases s <;> try exact hstay (PMF.pure_map _ _)
          left
          simp only [midC0FlagStep, midC0Step, PMF.pure_map]
          refine pureSafeStep ?_ fun h => (Bool.false_ne_true h).elim
          split_ifs with hvf
          · exact hs.elim id fun hno => (hno ⟨z, hvf⟩).elim
          · trivial
        | _ => exact hstay (PMF.pure_map _ _)
      · obtain ⟨hg, ha⟩ := midC0StepRouted_preserves cfg κ rq s hs
        exact Or.inl (by
          simp only [midC0FlagStep, midC0Step, PMF.pure_map]
          exact pureSafeStep hg (ha ▸ id))
  have hmarg (isIdeal : Bool) :
      (ProbOracleComp.runWith (OracleComp.withBadFlag (midC0FlagStep cfg κ isIdeal))
        (Env κ z) (.idle, false)).map Prod.fst =
      (ProbOracleComp.runWith (midC0Step cfg κ isIdeal) (Env κ z) .idle).map Prod.fst := by
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_withBadFlag_map_fst (midC0FlagStep cfg κ isIdeal)
        (midC0Step cfg κ isIdeal) (midC0FlagStep_map_fst cfg κ isIdeal) (Env κ z) .idle false)
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le, exec_real_eq_runWith, exec_ideal_eq_runWith]
  simp only [Finset.mem_singleton, decide_true]
  rw [← runWith_midC0_real cfg κ, ← runWith_midC0_ideal cfg κ, ← hmarg false, ← hmarg true]
  exact ((hiub.closeTo_run (Env κ z) (.idle, false)).mono hbad).map Prod.fst

end

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
