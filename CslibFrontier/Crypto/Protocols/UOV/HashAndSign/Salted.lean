/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Basic
import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.EmbedTrack
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Classical ROM EUF-CMA for salted hash-and-sign trapdoor signatures

Formalizes the finite classical random-oracle-model (ROM) EUF-CMA reduction for `saltedScheme`
after `[KosugeXagawa2022]` (Theorem 1, classical-ROM specialization on p. 18, and Figure 4 /
Definition 7, without preimage retry so `q'_sign = q_sign`), giving `(q_H + 1)` preimage-inversion
(`INV`) loss, `q_S`-query preimage-simulatability (`PS`) advantage, and explicit salt-collision
slack `(q_S * q_H + q_S.choose 2) / |Salt|`.

## Main definitions

* `saltedPSHandler`, `saltedPSDistinguisher`: explicit `q_S`-query `PS` distinguisher for
  `saltedScheme`.
* `saltedInvHandler`, `saltedInverter`: explicit `(q_H + 1)`-guessing `INV` reduction for
  `saltedScheme`.

## Main results

* `saltedPSDistinguisher_queryBound`: exact `q_S` query budget for `saltedPSDistinguisher`.
* `saltedRomWorldEufCma_succProbability_le`, `eufCmaGame_saltedScheme_succProbability_le`:
  classical ROM EUF-CMA bounds for `saltedScheme` in `ProbOracleComp` and `ROMSignature.Forger`
  form.

## References

* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359, Figure 4, Definition 7, and Theorem 1][KosugeXagawa2022].
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols
open scoped ENNReal NNReal

section SaltedReduction

variable {PK SK M Target Preimage : Type}

/-- Stateful handler of `saltedPSDistinguisher`: signing draws a uniform salt, queries the `PS`
oracle once for `(y, x)`, and overwrites `((m, r), y)` in the cache; hashing lazily draws uniform
targets. -/
@[expose] noncomputable def saltedPSHandler {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target] :
    (q : M ⊕ (M × Salt)) →
      StateT (List ((M × Salt) × Target) × List M)
        (ProbOracleComp (fun _ : Unit => Target × Option Preimage))
        (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target q)
  | .inl m => fun (cache, signed) => do
      let r ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let yx ← ProbOracleComp.query ()
      return ((r, yx.2), (((m, r), yx.1) :: cache, m :: signed))
  | .inr q => fun (cache, signed) =>
      match cache.lookup q with
      | some y => pure (y, (cache, signed))
      | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform Target)
          return (y, ((q, y) :: cache, signed))

/-- Explicit `q_S`-query preimage-simulatability (`PS`) distinguisher for `saltedScheme`: runs
`forger` against `saltedPSHandler`, verifies the output against the resulting cache (drawing a
fresh uniform target if unqueried), and accepts iff the forgery verifies on an unsigned message. -/
@[expose] noncomputable def saltedPSDistinguisher [DecidableEq M]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let ((mStar, (rStar, sigStar)), (cache, signed)) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (saltedPSHandler (M := M) (Salt := Salt) (Target := Target) (Preimage := Preimage)))
    (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup (mStar, rStar) with
    | some y => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- `saltedPSDistinguisher` makes at most `q_S` queries to the `PS` oracle whenever `forger` makes
at most `q_S` signing queries (independent of `q_H`). -/
theorem saltedPSDistinguisher_queryBound {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (saltedPSDistinguisher sys Salt forger pk).IsQueryBounded q_S := by
  dsimp only [saltedPSDistinguisher]
  refine (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_) (hforger pk).1
    ([], [])).bind_zero_right fun ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩ => ?_
  · rcases q with m | hq <;> simp only [ROMSignature.signingCost, StateT.run, saltedPSHandler]
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query ()).bind_pure
    · cases st.1.lookup hq with
      | some _ => exact .pure _ 0
      | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · dsimp only
    cases cache.lookup (mStar, rStar) with
    | some y => exact (OracleComp.IsCostBounded.pure y 0).bind_pure
    | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful handler of `saltedInverter`: signing simulates `(y, x) ← sampleSimPair pk` and
overwrites the cache without advancing `hCount`; the `jStar`-th fresh direct hash query embeds
the challenge target `yStar`. -/
@[expose] noncomputable def saltedInvHandler {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (jStar : ℕ) (yStar : Target) :
    (q : M ⊕ (M × Salt)) →
      StateT (List ((M × Salt) × Target) × ℕ) ProbComp
        (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target q)
  | .inl m => fun (cache, hCount) => do
      let r ← ProbComp.uniform Salt
      let yx ← sys.sampleSimPair pk
      return ((r, yx.2), (((m, r), yx.1) :: cache, hCount))
  | .inr q => fun (cache, hCount) =>
      match cache.lookup q with
      | some y => pure (y, (cache, hCount))
      | none => do
          let y ← if hCount = jStar then pure yStar else ProbComp.uniform Target
          return (y, ((q, y) :: cache, hCount + 1))

/-- Explicit preimage inverter (`INV` reduction) for `saltedScheme`: guesses the forgery's fresh
direct-hash (or unqueried verification) index `jStar ← Fin (q_H + 1)`, embeds the challenge target
`yStar` there, simulates all signing queries via `sampleSimPair pk`, and outputs the candidate
preimage. -/
@[expose] noncomputable def saltedInverter [DecidableEq M]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    (pk : PK) (yStar : Target) : ProbComp (Option Preimage) := do
  let jStar ← ProbComp.unifFin q_H
  let ((_, (_, sigStar)), _) ←
    ((forger pk).runState (saltedInvHandler sys pk jStar.val yStar)).run ([], 0)
  return sigStar

/-! #### Proof of classical ROM EUF-CMA for `saltedScheme` -/

private noncomputable def saltedSamplePre {Salt : Type} [Fintype Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (_ : M) :
    PMF (Salt × (Target → Option Preimage)) := do
  let r ← PMF.uniformOfFintype Salt
  let f ← PMF.pi fun y => ProbComp.eval (sys.invert sk y)
  return (r, f)

private theorem saltedSamplePre_minEnt {Salt : Type} [Fintype Target]
    [Finite Preimage] [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (m : M) (q : M × Salt) :
    ((saltedSamplePre sys sk m).map (fun coins => (m, coins.1))) q ≤
      (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  have hmap : (saltedSamplePre sys sk m).map (fun coins => (m, coins.1)) =
      (PMF.uniformOfFintype Salt).map ((m, ·) ∘ id) := by
    simp [saltedSamplePre, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, Function.comp_def]
  rw [hmap]
  exact RandomOracle.map_comp_apply_le_of_injective (fun _ _ h => (Prod.mk.inj h).2)
    (fun r => by simpa only [PMF.map_id] using (PMF.uniformOfFintype_apply r).le) q

private theorem saltedWorldEufCma_eq_lazyProgram {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept =
      (ProbComp.eval sys.keyGen).bind fun keys =>
        (ProbOracleComp.runWith
          (RandomOracle.lazyProgramHandler
            (PMF.uniformOfFintype Target) (fun _ : M => true)
            (fun _ h => absurd h (by decide))
            (saltedSamplePre sys keys.2) (fun m coins => (m, coins.1))
            (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
          (forger keys.1) ([], [])).bind fun ((mStar, (rStar, sigStar)), (cache, signed)) =>
            ((ROMSignature.oracle Target (mStar, rStar)).run cache).map fun (yStar, _) =>
              sys.check keys.1 yStar sigStar && !signed.contains mStar := by
  unfold ROMSignature.worldGame
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [eval_world_eufCmaAccept]
  congr 1
  · congr 1
    funext q ⟨cache, signed⟩
    cases q <;> simp only [ROMSignature.handler, saltedScheme, RandomOracle.lazyProgramHandler,
      saltedSamplePre, ROMSignature.oracle, interp_norm, pmf_norm, ↓reduceDIte] <;> rfl
  · funext ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩
    simp only [saltedScheme, interp_norm, pmf_norm, PMF.map]

private theorem saltedOverwrite_eq_psExperimentReal {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    (ProbComp.eval sys.keyGen).bind (fun keys =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler
          (PMF.uniformOfFintype Target) (fun _ : M => true)
          (fun _ h => absurd h (by decide))
          (saltedSamplePre sys keys.2) (fun m coins => (m, coins.1))
          (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
        (forger keys.1) ([], [])).bind fun ((mStar, (rStar, sigStar)), (cache, signed)) =>
          ((ROMSignature.oracle Target (mStar, rStar)).run cache).map fun (yStar, _) =>
            sys.check keys.1 yStar sigStar && !signed.contains mStar) =
      ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger)) := by
  simp only [psExperimentReal, saltedPSDistinguisher, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hrun :
      ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler
          (PMF.uniformOfFintype Target) (fun _ : M => true)
          (fun _ h => absurd h (by decide))
          (saltedSamplePre sys sk) (fun m coins => (m, coins.1))
          (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
        (forger pk) ([], []) =
      ProbOracleComp.runWith
        (fun q state => OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            ProbComp.eval (sys.sampleRealPair sk))
          ((saltedPSHandler (M := M) (Salt := Salt) (Target := Target)
            (Preimage := Preimage) q).run state))
        (forger pk) ([], []) := by
    congr 1
    funext q ⟨cache, signed⟩
    rcases q with m | hq
    · simp only [RandomOracle.overwriteProgramHandler, saltedSamplePre, saltedPSHandler,
        TrapdoorPreimageSystem.sampleRealPair, ↓reduceDIte, StateT.run, runWith_norm, pmf_norm,
        ProbComp.eval_uniform]
      pmf_swap with r y
      rw [← PMF.pi_map_eval (fun t => ProbComp.eval (sys.invert sk t)) y, PMF.bind_map]
      rfl
    · simp only [RandomOracle.overwriteProgramHandler, saltedPSHandler, memoize, StateT.run]
      cases cache.lookup hq <;> simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]
  rw [hrun]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩ _ => ?_
  cases hlu : cache.lookup (mStar, rStar) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some hlu]
    simp only [runWith_norm, pmf_norm]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none hlu]
    simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]

private noncomputable def saltedSignStep {Salt : Type} [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (m : M) (cache : List ((M × Salt) × (Target × Unit × Option ℕ))) (signed : List M) :
    PMF ((Salt × Option Preimage) × List ((M × Salt) × (Target × Unit × Option ℕ)) × List M) := do
  let r ← PMF.uniformOfFintype Salt
  let yx ← ProbComp.eval (sys.sampleSimPair pk)
  return ((r, yx.2), ((m, r), (yx.1, (), none)) :: cache, m :: signed)

private theorem saltedSignStep_preserves {Salt : Type} [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    SignStepPreserves (M := M) (Query := M × Salt) (Target := Target) (Payload := Unit)
      Prod.fst (saltedSignStep sys pk) := by
  intro m cache signed sig cache' signed' hsupp
  supp_cases hsupp [saltedSignStep] with ⟨r, yx, -, rfl, rfl, rfl⟩
  refine ⟨fun hsign => cache_cons_unindexed (keyMsg := Prod.fst) (m, r) yx.1 () hsign,
    fun q y p k hm => by grind⟩

private theorem saltedSim_le_mul_targetExperiment {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentSim sys (saltedPSDistinguisher sys Salt forger)) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability (Signature.targetExperiment sys.toRawScheme
          (fun _ => ProbComp.uniform Target) (saltedInverter sys Salt q_H forger)) := by
  refine psExperimentSim_succProbability_le_mul sys _ _ fun ⟨pk, _⟩ => ?_
  conv_lhs => simp only [Experiment.succProbability, saltedPSDistinguisher, runWith_norm, pmf_norm]
  conv_rhs =>
    simp only [Experiment.succProbability, TrapdoorPreimageSystem.toRawScheme, saltedInverter,
      pmf_norm, ProbComp.eval_uniform, ProbComp.eval_unifFin]
  rw [runWith_uniform_guess_stateHitCheck (q_H := q_H) (sys.check pk) (fun m s => (m, s.1)) Prod.snd
      id (fun v => v.1) (fun _ => rfl) (forger pk) _
      (fun j => embedTrackHandler (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
        ((PMF.uniformOfFintype Target).map (·, ())) j (PMF.uniformOfFintype Target))
      ⟨[], [], 0, none⟩ (fun st => (st.cache, st.signed, st.hCount))
      (embedViewHandler (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
        ((PMF.uniformOfFintype Target).map (·, ())) 0 (PMF.uniformOfFintype Target))
      ⟨rfl, rfl⟩
      (fun j => embedTrackHandler_step_map_view_indep
        (saltedSignStep (M := M) (Salt := Salt) sys pk) () (PMF.uniformOfFintype Target) j.val)
      (fun q st => by
        rcases q with m | hq
        · simp only [embedTrackHandler, saltedSignStep, saltedPSHandler, StateT.run,
            runWith_norm, pmf_norm, ProbComp.eval_uniform]
          exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm
        · dsimp only [embedTrackHandler, saltedPSHandler, StateT.run]
          rw [List.lookup_map_snd (f := Prod.fst)]
          cases st.cache.lookup hq with
          | some _ => simp only [Option.map_some, runWith_norm, pmf_norm]
          | none =>
            by_cases h0 : st.hCount = 0 <;>
              simp only [Option.map_none, h0, ↓reduceIte, runWith_norm, pmf_norm,
                ProbComp.eval_uniform] <;>
              exact (PMF.bind_pure_comp _ _).symm)
      _ (fun mStar sig cache signed => by
        cases cache.lookup (mStar, sig.1) <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform])]
  refine mul_le_mul_of_nonneg_left
    (embedTrack_uniform_guess_le_targetInv (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
      ((PMF.uniformOfFintype Target).map (·, ())) sys pk (forger pk) (hforger pk).2
      Prod.fst (fun m s => (m, s.1)) Prod.snd (fun _ _ => rfl) (saltedSignStep_preserves sys pk)
      (saltedInvHandler sys pk) (fun st => (st.cache.map fun e => (e.1, e.2.1), st.hCount))
      fun jStar yStar q st => by
        rcases q with m | hq
        · simp only [embedTrackHandler, saltedSignStep, saltedInvHandler, pmf_norm,
            ProbComp.eval_uniform]
          exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm
        · dsimp only [embedTrackHandler, saltedInvHandler]
          rw [List.lookup_map_snd (f := Prod.fst)]
          cases st.cache.lookup hq with
          | some _ => simp only [Option.map_some, pmf_norm]
          | none =>
            by_cases heq : st.hCount = jStar
            · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
            · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, ProbComp.eval_uniform,
                List.map_cons]
              exact (PMF.bind_pure_comp _ _).symm)
    zero_le

/-- **Classical ROM EUF-CMA reduction for salted hash-and-sign (`ProbOracleComp` form)**,
after `[KosugeXagawa2022]`, Theorem 1 (classical-ROM specialization, p. 18) and Figure 4, adapted
for finite classical adversaries with explicit `Option Preimage` failure (no retry, so `q'_sign =
q_sign`) and concrete salt-collision slack: for any probabilistic ROM forger making at most `q_S`
signing queries and `q_H` direct hash queries,
`Pr[EUF-CMA] ≤ (q_H + 1) * Pr[INV(saltedInverter)] + Adv^PS(saltedPSDistinguisher) +`
`(q_S * q_H + q_S.choose 2) / |Salt|`.
Every reduction is an explicit finite program with query bounds (no runtime certificate claimed;
tracked in #7068). -/
theorem saltedRomWorldEufCma_succProbability_le {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.succProbability
        (ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys Salt q_H forger)) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys Salt forger))
        (psExperimentSim sys (saltedPSDistinguisher sys Salt forger)) +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
  have h01 :
      Game.advantage
        (ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept)
        (ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger))) ≤
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
    rw [saltedWorldEufCma_eq_lazyProgram, ← saltedOverwrite_eq_psExperimentReal]
    peel_binds keys
    have hcard_ne : (Fintype.card Salt : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ro_reprogram using [
      (hforger keys.1).1.of_le fun q => by rcases q with _ | _ | _ <;> rfl,
      (hforger keys.1).2.of_le fun q => by rcases q with _ | _ | _ <;> rfl]
    intro m _ q
    simpa only [ENNReal.coe_inv hcard_ne, ENNReal.coe_natCast] using
      saltedSamplePre_minEnt sys keys.2 m q
  game_trans
    [ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger)),
     ProbComp.eval (psExperimentSim sys (saltedPSDistinguisher sys Salt forger))]
    using [h01, le_rfl, saltedSim_le_mul_targetExperiment sys forger hforger]

/-- **Classical ROM EUF-CMA reduction for salted hash-and-sign (`ROMSignature.eufCmaGame` form)**,
after `[KosugeXagawa2022]`, Theorem 1 (classical-ROM specialization, p. 18), without retry.
Applies to `ROMSignature.Forger` adversaries whose coin distribution `A.coins` is realized by a
finite `ProbComp A.Coins` sampler (`hcoins : A.coins = ProbComp.eval coinSampler`). -/
theorem eufCmaGame_saltedScheme_succProbability_le {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMSignature.Forger PK M (Salt × Option Preimage) (M × Salt) Target)
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability (ROMSignature.eufCmaGame (saltedScheme sys Salt) A) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys Salt q_H (liftForger A coinSampler))) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys Salt (liftForger A coinSampler)))
        (psExperimentSim sys (saltedPSDistinguisher sys Salt (liftForger A coinSampler))) +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
  rw [eufCmaGame_eq_worldGame_liftForger (saltedScheme sys Salt) A coinSampler hcoins]
  exact saltedRomWorldEufCma_succProbability_le sys (liftForger A coinSampler)
    (probForgerCallBounded_liftForger coinSampler hA)

end SaltedReduction

end Cslib.Crypto.UOV.HashAndSign
