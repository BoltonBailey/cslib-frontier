/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Primitives.UHF.PairwiseUnpredictability
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Tactic.ENNRealToReal

/-!
# One-time authentication from pairwise unpredictability

[BonehShoup2023], Section 7.6, uses the fresh-pair MAC game with one signing response. A keyed
hash defines a deterministic MAC by using its digest as the tag and checking equality at
verification. For this MAC, a valid fresh pair necessarily has a fresh message. Thus an adversary
can forge precisely when it can predict a second digest after seeing the first.

We prove security in both presentations of the one-time MAC experiment:
* `oneTimeForgeExperiment_hash_le`: for two-stage adversaries that always make one signing query
  before outputting their candidate pair (`oneTimeForgeExperiment`).
* `forgeExperiment_hash_freshPair_le`: for arbitrary oracle adversaries
  `A : Unit → ProbOracleComp (fun _ : M => T) (M × T)` interacting with
  `(Signer.ofSign (fun k m => pure (H k m))).oneTime` in `forgeExperiment` (including `0`-query
  adversaries) whenever `[Nontrivial M]` holds. The `[Nontrivial M]` assumption is necessary: when
  `|M| = 1`, `UHF.IsPairwiseUnpredictable H 0` holds vacuously (`guess.message ≠ m` is `False`)
  while a `0`-query adversary can still guess the single message's tag in `forgeExperiment`.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

variable {K M T σ : Type}

/-- **Theorem 7.12** ([BonehShoup2023], v0.6, Section 7.6.3, printed p. 276).
For a private uniform key, using an `ε`-PUF's digest as the tag gives success probability at
most `ε` for every fresh-pair forger after one signing response. The two-stage adversary can
use arbitrary private state and has no runtime restriction. -/
theorem oneTimeForgeExperiment_hash_le [Fintype K] [Nonempty K] [DecidableEq M] [DecidableEq T]
    {H : K → M → T} {ε : ℝ≥0} (h : UHF.IsPairwiseUnpredictable H ε)
    (A : TwoStage Unit M T (M × T) σ) :
    Pr[oneTimeForgeExperiment (ProbComp.uniform K) (fun k m => pure (H k m))
      (fun k m t => decide (H k m = t)) (A.choose ()) A.guess] ≤ ε := by
  let B : UHF.PredictionAdversary M T σ :=
    ⟨A.choose, fun state t => (fun p => ⟨p.1, p.2⟩) <$> A.guess state t⟩
  have sameLaw : ProbComp.eval
      (oneTimeForgeExperiment (ProbComp.uniform K) (fun k m => pure (H k m))
        (fun k m t => decide (H k m = t)) (A.choose ()) A.guess) =
      ProbComp.eval (UHF.predictionExperiment H B) := by
    simp only [oneTimeForgeExperiment, UHF.predictionExperiment, B, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    congr 1 with k : 1
    congr 1 with ⟨m, state⟩ : 1
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    congr 1 with ⟨m', t'⟩ : 1
    rcases eq_or_ne (H k m') t' with rfl | ht
    · by_cases hm : m' = m <;> simp [freshPair, hm]
    · simp [ht]
  rw [sameLaw]
  ennreal_to_real using h σ B

/-- Split an oracle program at its first external `M`-query, drawing private coins until it either
terminates without querying (`Sum.inl a`) or pauses at its first query (`Sum.inr (m₀, cont)`). -/
private def peelFirstQuery {M T α : Type} :
    ProbOracleComp (fun _ : M => T) α →
      ProbComp (α ⊕ (M × (T → ProbOracleComp (fun _ : M => T) α)))
  | .pure a => pure (.inl a)
  | .liftBind (.inl n) cont => ProbComp.unifFin n >>= fun x => peelFirstQuery (cont x)
  | .liftBind (.inr m₀) cont => pure (.inr (m₀, cont))

private theorem eval_runState_oneTime_cons [Inhabited T] {α : Type} (H : K → M → T) (k : K)
    (p : M × T) (log : List (M × T)) (P : ProbOracleComp (fun _ : M => T) α) :
    ProbComp.eval ((P.runState (ProbOracleComp.logOracle
      ((Signer.ofSign (fun k m => pure (H k m))).oneTime k))).run (p :: log)) =
      ProbComp.eval ((·, p :: log) <$> P.run (fun _ => pure default)) := by
  induction P with
  | pure a =>
    simp [ProbOracleComp.runState, ProbOracleComp.run]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      change ProbComp.eval
          ((ProbOracleComp.runState (spec := fun _ : M => T)
            (OracleComp.query (Sum.inl n) >>= cont)
            (ProbOracleComp.logOracle ((Signer.ofSign (fun k m => pure (H k m))).oneTime k))).run
            (p :: log)) =
        ProbComp.eval ((·, p :: log) <$>
          ProbOracleComp.run (spec := fun _ : M => T)
            (OracleComp.query (Sum.inl n) >>= cont) (fun _ => pure default))
      simp only [ProbOracleComp.runState, ProbOracleComp.run, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine congrArg (ProbComp.eval (ProbComp.unifFin n)).bind (funext fun x => ?_)
      simpa only [ProbOracleComp.runState, ProbOracleComp.run, ProbComp.eval_map] using ih x
    | inr m =>
      change ProbComp.eval
          ((ProbOracleComp.runState (spec := fun _ : M => T)
            (OracleComp.query (Sum.inr m) >>= cont)
            (ProbOracleComp.logOracle ((Signer.ofSign (fun k m => pure (H k m))).oneTime k))).run
            (p :: log)) =
        ProbComp.eval ((·, p :: log) <$>
          ProbOracleComp.run (spec := fun _ : M => T)
            (OracleComp.query (Sum.inr m) >>= cont) (fun _ => pure default))
      simp only [ProbOracleComp.runState, ProbOracleComp.run, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, ProbOracleComp.logOracle_run,
        Signer.oneTime_cons, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, ProbComp.eval_map]
      simpa only [ProbOracleComp.runState, ProbOracleComp.run, ProbComp.eval_map] using ih default

private theorem eval_runLogWith_oneTime [Inhabited T] {α : Type} (H : K → M → T) (k : K)
    (P : ProbOracleComp (fun _ : M => T) α) :
    ProbComp.eval (P.runLogWith ((Signer.ofSign (fun k m => pure (H k m))).oneTime k)) =
      ProbComp.eval (peelFirstQuery P >>= fun
        | .inl a => pure (a, [])
        | .inr (m₀, cont) =>
            (·, [(m₀, H k m₀)]) <$> (cont (H k m₀)).run (fun _ => pure default)) := by
  induction P with
  | pure a =>
    simp [ProbOracleComp.runLogWith, ProbOracleComp.runState, peelFirstQuery]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      change ProbComp.eval
          ((ProbOracleComp.runState (spec := fun _ : M => T)
            (OracleComp.query (Sum.inl n) >>= cont)
            (ProbOracleComp.logOracle ((Signer.ofSign (fun k m => pure (H k m))).oneTime k))).run
            []) = _
      simp only [peelFirstQuery, bind_assoc, ProbOracleComp.runState, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine congrArg (ProbComp.eval (ProbComp.unifFin n)).bind (funext fun x => ?_)
      simpa only [ProbOracleComp.runLogWith, ProbOracleComp.runState, ProbComp.eval_bind] using ih x
    | inr m₀ =>
      change ProbComp.eval
          ((ProbOracleComp.runState (spec := fun _ : M => T)
            (OracleComp.query (Sum.inr m₀) >>= cont)
            (ProbOracleComp.logOracle ((Signer.ofSign (fun k m => pure (H k m))).oneTime k))).run
            []) = _
      simp only [peelFirstQuery, pure_bind, ProbOracleComp.runState, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, ProbOracleComp.logOracle_run,
        Signer.oneTime_nil, Signer.ofSign_apply, StateT.run_bind, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, List.nil_append]
      simpa only [ProbOracleComp.runState, ProbComp.eval_map] using
        eval_runState_oneTime_cons H k (m₀, H k m₀) [] (cont (H k m₀))

/-- **Theorem 7.12 in `forgeExperiment` (strong one-time unforgeability)**
([BonehShoup2023], v0.6, Section 7.6.3, printed p. 276).
Over any nontrivial message space `[Nontrivial M]`, every oracle adversary `A` (including `0`-query
and multi-query adversaries against `Signer.oneTime`) succeeds in the strong fresh-pair one-time MAC
experiment with probability at most `ε`. -/
theorem forgeExperiment_hash_freshPair_le [Fintype K] [Nonempty K] [DecidableEq M] [Nontrivial M]
    [DecidableEq T] [Inhabited T] {H : K → M → T} {ε : ℝ≥0}
    (h : UHF.IsPairwiseUnpredictable H ε)
    (A : Unit → ProbOracleComp (fun _ : M => T) (M × T)) :
    Pr[forgeExperiment (((), ·) <$> ProbComp.uniform K)
      (Signer.ofSign (fun k m => pure (H k m))).oneTime
      (fun _ k m t => decide (H k m = t)) freshPair A] ≤ ε := by
  let B : TwoStage Unit M T (M × T) ((M × T) ⊕ (T → ProbOracleComp (fun _ : M => T) (M × T))) :=
    { choose := fun _ =>
        peelFirstQuery (A ()) >>= fun
          | .inl p => pure (Classical.choose (exists_ne p.1), .inl p)
          | .inr (m₀, cont) => pure (m₀, .inr cont)
      guess := fun state tag =>
        match state with
        | .inl p => pure p
        | .inr cont => (cont tag).run (fun _ => pure default) }
  have sameLaw :
      ProbComp.eval
          (forgeExperiment (((), ·) <$> ProbComp.uniform K)
            (Signer.ofSign (fun k m => pure (H k m))).oneTime
            (fun _ k m t => decide (H k m = t)) freshPair A) =
        ProbComp.eval
          (oneTimeForgeExperiment (ProbComp.uniform K) (fun k m => pure (H k m))
            (fun k m t => decide (H k m = t)) (B.choose ()) B.guess) := by
    rw [eval_forgeExperiment_eq]
    simp only [oneTimeForgeExperiment, B, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map,
      Function.comp_def, ProbComp.eval_pure, PMF.pure_bind]
    congr 1 with k : 1
    rw [eval_runLogWith_oneTime H k (A ())]
    simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
    refine congrArg (ProbComp.eval (peelFirstQuery (A ()))).bind (funext fun step => ?_)
    cases step with
    | inl p =>
      rcases p with ⟨m', t'⟩
      have hne : m' ≠ Classical.choose (exists_ne m') := (Classical.choose_spec (exists_ne m')).symm
      simp [freshPair, hne]
    | inr q =>
      rcases q with ⟨m₀, cont⟩
      simp only [ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def]
      congr 1
      funext ⟨m', t'⟩
      exact Bool.and_comm _ _
  rw [sameLaw]
  exact oneTimeForgeExperiment_hash_le h B

end Cslib.Crypto
