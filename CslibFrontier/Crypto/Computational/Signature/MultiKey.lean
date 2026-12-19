/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Multi-key public-key signature unforgeability

`N`-user existential unforgeability under chosen-message attack (`multiKeyEufCmaExperiment`) for a
public-key `Cslib.Crypto.Signature.Scheme`, together with the explicit single-key slot-guessing
reduction `singleKeyOfMultiKeyForger`. The reduction is an explicit finite-query `ProbOracleComp`
program (no running-time claims), preserves external signing-query budgets, and incurs a
factor `(n + 1)` loss to `Scheme.eufCmaExperiment`.

## Main definitions

* `Cslib.Crypto.Signature.MultiKeySignQuery`: signing query targeting slot `slot : Fin N`.
* `Cslib.Crypto.Signature.MultiKeyForgery`: forgery candidate `(slot, msg, sig)`.
* `Cslib.Crypto.Signature.MultiKeyForger`: adaptive `N`-key EUF-CMA forger.
* `Cslib.Crypto.Signature.multiKeyEufCmaExperiment`: `N`-key public-key EUF-CMA experiment.
* `Cslib.Crypto.Signature.slotSignHandler`: stateless signing-oracle handler forwarding slot
  `guess` and simulating all other slots locally.
* `Cslib.Crypto.Signature.singleKeyOfMultiKeyForger`: explicit single-key guessing reduction.

## Main results

* `Cslib.Crypto.Signature.singleKeyOfMultiKeyForger_queryBound`: query-budget preservation.
* `Cslib.Crypto.Signature.multiKeyEufCma_succProbability_le`: `(n + 1)`-loss upper bound to
  `Scheme.eufCmaExperiment`.
-/

public section

namespace Cslib.Crypto.Signature

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

variable {PK SK M Sig : Type}

/-- Multi-key EUF-CMA signing query targeting honest signer slot `slot : Fin N`. -/
structure MultiKeySignQuery (N : ℕ) (M : Type) where
  /-- Honest signer slot index. -/
  slot : Fin N
  /-- Message to sign under slot `slot`. -/
  msg : M
  deriving DecidableEq

/-- Multi-key EUF-CMA forgery candidate `(slot, msg, sig)`. -/
structure MultiKeyForgery (N : ℕ) (M Sig : Type) where
  /-- Target honest signer slot index. -/
  slot : Fin N
  /-- Forged message. -/
  msg : M
  /-- Candidate signature under `pks slot`. -/
  sig : Sig

/-- Adaptive multi-key EUF-CMA forger receiving `N` honest public keys. -/
abbrev MultiKeyForger (N : ℕ) (PK M Sig : Type) :=
  (Fin N → PK) → ProbOracleComp (fun _ : MultiKeySignQuery N M => Sig) (MultiKeyForgery N M Sig)

variable (S : Scheme PK SK M Sig)

/-- `N`-key public-key EUF-CMA experiment via `OracleComp.replicateFin N S.keyGen`: accepts when
`S.verify (pks out.slot) out.msg out.sig = true` and `⟨out.slot, out.msg⟩` was never signed. -/
@[expose] def multiKeyEufCmaExperiment [DecidableEq M] (N : ℕ) (A : MultiKeyForger N PK M Sig) :
    Experiment := do
  let keys ← OracleComp.replicateFin N S.keyGen
  let (out, log) ← (A fun k => (keys k).1).runLog fun q => S.sign (keys q.slot).2 q.msg
  return S.verify (keys out.slot).1 out.msg out.sig &&
    decide (⟨out.slot, out.msg⟩ ∉ log.map Prod.fst)

/-- Stateless signing-oracle handler for `singleKeyOfMultiKeyForger`: forwards slot `guess` to the
external single-key signing oracle and answers every other slot using `otherKeys`. -/
@[expose] def slotSignHandler {n : ℕ} (guess : Fin (n + 1)) (otherKeys : Fin n → PK × SK)
    (q : MultiKeySignQuery (n + 1) M) : ProbOracleComp (fun _ : M => Sig) Sig :=
  guess.insertNth (α := fun _ => ProbOracleComp (fun _ : M => Sig) Sig) (ProbOracleComp.query q.msg)
    (fun j => ProbOracleComp.sample (S.sign (otherKeys j).2 q.msg)) q.slot

/-- Explicit single-key EUF-CMA reduction from an `(n + 1)`-key forger: guesses uniform `guess`,
embeds challenge `pk` at `guess`, simulates local keys on other slots, forwards slot-`guess`
signing queries, and returns `(out.msg, out.sig)`. -/
@[expose] def singleKeyOfMultiKeyForger (n : ℕ) (A : MultiKeyForger (n + 1) PK M Sig) :
    Forger PK M Sig :=
  fun pk => do
    let guess ← ProbOracleComp.sample (ProbComp.unifFin n)
    let otherKeys ← ProbOracleComp.sample (OracleComp.replicateFin n S.keyGen)
    let out ← ProbOracleComp.simulate (slotSignHandler S guess otherKeys)
      (A (guess.insertNth pk fun j => (otherKeys j).1))
    return (out.msg, out.sig)

/-- `singleKeyOfMultiKeyForger` preserves external signing-query budgets. -/
theorem singleKeyOfMultiKeyForger_queryBound (n : ℕ) (A : MultiKeyForger (n + 1) PK M Sig)
    {q : ℕ} (hA : ∀ pks, (A pks).IsQueryBounded q) (pk : PK) :
    (singleKeyOfMultiKeyForger S n A pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun guess =>
    ProbOracleComp.isCostBounded_sample_bind fun otherKeys =>
      ((hA _).simulate fun query => ?_).bind_pure
  rcases guess.eq_self_or_eq_succAbove query.slot with hself | ⟨j, hsucc⟩
  · rw [slotSignHandler, ← hself, Fin.insertNth_apply_same]
    exact ProbOracleComp.IsQueryBounded.query query.msg
  · rw [slotSignHandler, hsucc, Fin.insertNth_apply_succAbove]
    exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)

private def projectMultiKeyLog {n : ℕ} (guess : Fin (n + 1))
    (log : List (MultiKeySignQuery (n + 1) M × Sig)) : List (M × Sig) :=
  log.filterMap fun p => if p.1.slot = guess then some (p.1.msg, p.2) else none

private lemma mem_map_projectMultiKeyLog_iff {n : ℕ} (guess : Fin (n + 1))
    (log : List (MultiKeySignQuery (n + 1) M × Sig)) (m : M) :
    m ∈ (projectMultiKeyLog guess log).map Prod.fst ↔ ⟨guess, m⟩ ∈ log.map Prod.fst := by
  simp only [projectMultiKeyLog, List.mem_map, List.mem_filterMap]
  refine ⟨fun ⟨⟨_, _⟩, ⟨⟨⟨s, m''⟩, σ'⟩, hmem, hflt⟩, rfl⟩ => ?_, fun ⟨⟨_, σ⟩, hmem, hq⟩ => ?_⟩
  · by_cases hs : s = guess
    · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hflt
      rcases hflt with ⟨rfl, rfl⟩
      exact ⟨(⟨s, m''⟩, σ'), hmem, congrArg (MultiKeySignQuery.mk · m'') hs⟩
    · simp only [hs, ↓reduceIte, reduceCtorEq] at hflt
  · subst hq
    exact ⟨(m, σ), ⟨(⟨guess, m⟩, σ), hmem, by simp only [↓reduceIte]⟩, rfl⟩

private def singleKeySlotExp [DecidableEq M] {n : ℕ} (A : MultiKeyForger (n + 1) PK M Sig)
    (guess : Fin (n + 1)) : Experiment := do
  let (pk, sk) ← S.keyGen
  let otherKeys ← OracleComp.replicateFin n S.keyGen
  let (out, log) ← (ProbOracleComp.simulate (slotSignHandler S guess otherKeys)
    (A (guess.insertNth pk fun j => (otherKeys j).1))).runLog (S.sign sk)
  return S.verify pk out.msg out.sig && freshMessage out.msg out.sig log

/-- `(n + 1)`-loss upper bound from `(n + 1)`-key public-key EUF-CMA to single-key EUF-CMA. -/
theorem multiKeyEufCma_succProbability_le [DecidableEq M] [Inhabited Sig]
    (n : ℕ) (A : MultiKeyForger (n + 1) PK M Sig) :
    Experiment.succProbability (multiKeyEufCmaExperiment S (n + 1) A) ≤
      ((n + 1 : ℕ) : ℝ≥0) *
        Experiment.succProbability (S.eufCmaExperiment (singleKeyOfMultiKeyForger S n A)) := by
  let multiRun : ProbComp (Bool × Fin (n + 1)) := OracleComp.replicateFin (n + 1) S.keyGen >>=
    fun ks => ((A fun k => (ks k).1).runLog fun q => S.sign (ks q.slot).2 q.msg) >>= fun (o, l) =>
      pure (S.verify (ks o.slot).1 o.msg o.sig && decide (⟨o.slot, o.msg⟩ ∉ l.map Prod.fst), o.slot)
  have hguess := Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess multiRun.eval
  rw [show multiRun.eval.map Prod.fst = (multiKeyEufCmaExperiment S (n + 1) A).eval by
    simp only [multiKeyEufCmaExperiment, multiRun, pmf_norm], Fintype.card_fin] at hguess
  have hslot (guess : Fin (n + 1)) :
      (multiRun.eval.map fun p => p.1 && decide (p.2 = guess)) true ≤
        (singleKeySlotExp S A guess).eval true := by
    simp only [multiRun, singleKeySlotExp, ProbComp.eval_replicateFin_insertNth guess, pmf_norm]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ =>
      PMF.bind_apply_mono_on_support _ true fun otherKeys _ => ?_
    let keys : Fin (n + 1) → PK × SK := guess.insertNth (pk, sk) otherKeys
    let pks : Fin (n + 1) → PK := guess.insertNth pk (fun j => (otherKeys j).1)
    rw [show (fun k => (keys k).1) = pks from funext fun k => by
      rcases guess.eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩ <;>
        simp only [keys, pks, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]]
    let step {ι} (p : ProbComp Sig) (x : ι) l := p.eval.bind fun r => PMF.pure (r, l ++ [(x, r)])
    have hsim := ProbOracleComp.runWith_map_state (projectMultiKeyLog guess)
      (oracle := fun (q : MultiKeySignQuery (n + 1) M) => step (S.sign (keys q.slot).2 q.msg) q)
      (oracle' := fun q => ProbOracleComp.runWith (fun m => step (S.sign sk m) m)
        (slotSignHandler S guess otherKeys q)) (fun q log => by
        rcases guess.eq_self_or_eq_succAbove q.slot with hself | ⟨j, hsucc⟩
        · simp only [← hself, keys, slotSignHandler, step, Fin.insertNth_apply_same,
            ProbOracleComp.runWith_query, projectMultiKeyLog, List.filterMap_append,
            List.filterMap_cons, ↓reduceIte, List.filterMap_nil, PMF.map_bind, PMF.pure_map]
        · simp only [hsucc, keys, slotSignHandler, step, Fin.insertNth_apply_succAbove,
            ProbOracleComp.runWith_sample, projectMultiKeyLog, pmf_norm, List.filterMap_append,
            List.filterMap_cons, Fin.succAbove_ne, ↓reduceIte, List.filterMap_nil, List.append_nil]
          exact (PMF.bind_pure_comp _ _).symm) (A pks) []
    simp only [ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
      ProbComp.eval_map, ← PMF.bind_pure_comp, Function.comp_def]
    change (PMF.map _ _ : PMF Bool) true ≤
      (PMF.map _ (ProbOracleComp.runWith _ _ (projectMultiKeyLog guess []))) true
    rw [← hsim, PMF.map_comp]
    refine PMF.map_true_mono _ fun ⟨out, log⟩ _ hwin => ?_
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at hwin ⊢
    rcases hwin with ⟨⟨hver, hfresh⟩, rfl⟩
    exact ⟨by simpa only [Fin.insertNth_apply_same] using hver,
      by simpa only [freshMessage, decide_eq_true_eq, mem_map_projectMultiKeyLog_iff]⟩
  have hsingle : (S.eufCmaExperiment (singleKeyOfMultiKeyForger S n A)).eval =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun g => (singleKeySlotExp S A g).eval := by
    simp only [Scheme.eufCmaExperiment, forgeExperiment, singleKeyOfMultiKeyForger,
      singleKeySlotExp, show ∀ sk : SK, Signer.ofSign S.sign sk = fun _ m => some (S.sign sk m)
        from fun _ => rfl, ProbOracleComp.runLogWith_some, ProbOracleComp.runLog,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm, ProbComp.eval_unifFin]
    pmf_swap with g
    rfl
  have hmass : (multiKeyEufCmaExperiment S (n + 1) A).eval true ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
      (S.eufCmaExperiment (singleKeyOfMultiKeyForger S n A)).eval true := by
    rw [hguess, hsingle]
    exact mul_le_mul_of_nonneg_left
      (PMF.bind_apply_mono_on_support _ true fun g _ => hslot g) zero_le
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hmass

private example :
    let S : Scheme (Fin 3) (Fin 3) Bool (Fin 3) :=
      ⟨(fun k => (k, k)) <$> ProbComp.unifFin 2, fun sk _ => pure sk,
        fun pk m σ => decide (m = true ∧ σ = pk)⟩
    let ACross : MultiKeyForger 2 (Fin 3) Bool (Fin 3) := fun _ => do
      let _ ← ProbOracleComp.query (⟨1, true⟩ : MultiKeySignQuery 2 Bool)
      return ⟨0, true, 0⟩
    let AReplay : MultiKeyForger 2 (Fin 3) Bool (Fin 3) := fun _ => do
      let σ ← ProbOracleComp.query (⟨0, true⟩ : MultiKeySignQuery 2 Bool)
      return ⟨0, true, σ⟩
    (∀ pk, (singleKeyOfMultiKeyForger S 1 ACross pk).IsQueryBounded 1) ∧
    (multiKeyEufCmaExperiment S 2 ACross).succProbability ≤
      ((2 : ℕ) : ℝ≥0) *
        (S.eufCmaExperiment (singleKeyOfMultiKeyForger S 1 ACross)).succProbability ∧
    (multiKeyEufCmaExperiment S 2 ACross).succProbability = 1 / 3 ∧
    (multiKeyEufCmaExperiment S 2 AReplay).succProbability = 0 := by
  intro S ACross AReplay
  refine ⟨fun pk => singleKeyOfMultiKeyForger_queryBound S 1 ACross
      (fun _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure) pk,
    multiKeyEufCma_succProbability_le S 1 ACross, NNReal.eq ?_, NNReal.eq ?_⟩
  · have heval : (multiKeyEufCmaExperiment S 2 ACross).eval =
        (PMF.uniformOfFintype (Fin 3)).map fun k => decide (k = 0) := by
      simp only [multiKeyEufCmaExperiment, S, ACross, OracleComp.replicateFin_succ,
        OracleComp.replicateFin_zero, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, pmf_norm, ProbComp.eval_unifFin, Fin.cons_zero, Fin.cons_one]
      refine congrArg _ (funext fun k => ?_)
      simp only [StateT.run, pmf_norm, List.nil_append, List.map_cons, List.map_nil,
        List.mem_singleton, show ¬ (({ slot := 0, msg := true } : MultiKeySignQuery 2 Bool) =
          { slot := 1, msg := true }) by decide, not_false_eq_true, decide_true, Bool.and_true,
        PMF.bind_const]
      fin_cases k <;> rfl
    simp only [Experiment.succProbability, Game.succProbability, heval,
      Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    norm_num
  · have hzero : (multiKeyEufCmaExperiment S 2 AReplay).eval = PMF.pure false := by
      simp only [multiKeyEufCmaExperiment, S, AReplay, OracleComp.replicateFin_succ,
        OracleComp.replicateFin_zero, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, pmf_norm, ProbComp.eval_unifFin, Fin.cons_zero]
      simp only [StateT.run, pmf_norm, List.nil_append, List.map_cons, List.map_nil,
        List.mem_singleton, not_true_eq_false, decide_false, Bool.and_false, PMF.bind_const]
    simp only [Experiment.succProbability, Game.succProbability, hzero, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero]

end Cslib.Crypto.Signature
