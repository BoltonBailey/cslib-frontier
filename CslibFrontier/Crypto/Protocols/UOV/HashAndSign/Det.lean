/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Basic
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.EmbedTrack
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Classical ROM EUF-CMA for deterministic unsalted hash-and-sign trapdoor signatures

Formalizes the finite classical random-oracle-model (ROM) EUF-CMA reduction for deterministic
unsalted hash-and-sign (`detScheme`, original to this library, adapting the `(q_H + 1)`
programming argument after `[KosugeXagawa2022]`), giving `(q_H + 1)` loss on `INV + PS_1`,
`(q_S + q_H)`-query `PS` advantage, and `(q_S + q_H).choose 2 / |Target|` target birthday slack.

## Main definitions

* `detPSHandler`, `detPSDistinguisher`: explicit `(q_S + q_H)`-query `PS` distinguisher for
  `detScheme`.
* `detPSOneSimHandler`, `detPSOneDistinguisher`: explicit `1`-query `PS` distinguisher for
  `detScheme`.
* `detInvHandler`, `detInverter`: explicit `(q_H + 1)`-guessing `INV` reduction for `detScheme`.

## Main results

* `detPSDistinguisher_queryBound`, `detPSOneDistinguisher_queryBound`: exact query budgets for
  the `PS` distinguishers.
* `detRomWorldEufCma_succProbability_le`, `eufCmaGame_detScheme_succProbability_le`: classical
  ROM EUF-CMA bounds for `detScheme` in `ProbOracleComp` and `ROMSignature.Forger` form.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Parameters / Tag and Spending.
* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359, Figure 4 and Theorem 1][KosugeXagawa2022].
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols
open scoped ENNReal NNReal

section DetReduction

variable {PK SK M Target Preimage : Type}

/-- Stateful `PS`-oracle handler simulating `detScheme` for `detPSDistinguisher`. Every fresh
message `m` (whether queried via `Sign` or `H`) draws one `(y, x)` pair from the `PS` oracle and
caches `(m, (y, x))` for consistent replay across both oracles. -/
@[expose] def detPSHandler [DecidableEq M] :
    (q : M ⊕ M) →
      StateT (List (M × (Target × Option Preimage)) × List M)
        (ProbOracleComp (fun _ : Unit => Target × Option Preimage))
        (ROMSignature.ForgerSpec M M (Option Preimage) Target q)
  | .inl m => fun (cache, signed) =>
    match cache.lookup m with
    | some (_, x) => pure (x, (cache, m :: signed))
    | none => do
        let yx ← ProbOracleComp.query ()
        pure (yx.2, ((m, yx) :: cache, m :: signed))
  | .inr m => fun (cache, signed) =>
    match cache.lookup m with
    | some (y, _) => pure (y, (cache, signed))
    | none => do
        let yx ← ProbOracleComp.query ()
        pure (yx.1, ((m, yx) :: cache, signed))

/-- Multi-query `PS` distinguisher (`D_ps`) for deterministic unsalted hash-and-sign: runs the
forger using `detPSHandler` (at most `q_S + q_H` `PS` queries) and returns whether the forgery
verifies on an unsigned message. -/
@[expose] noncomputable def detPSDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let ((mStar, sigStar), (cache, signed)) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (detPSHandler (M := M) (Target := Target) (Preimage := Preimage)))
      (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup mStar with
    | some (y, _) => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- `detPSDistinguisher` makes at most `q_S + q_H` queries to the `PS` oracle. -/
theorem detPSDistinguisher_queryBound [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (detPSDistinguisher sys forger pk).IsQueryBounded (q_S + q_H) := by
  dsimp only [detPSDistinguisher]
  refine (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_)
    (hforger.isQueryBounded pk) ([], [])).bind_zero_right
    fun ⟨⟨mStar, sigStar⟩, cache, signed⟩ => ?_
  · rcases q with m | m <;> dsimp only [detPSHandler, StateT.run] <;>
      cases st.1.lookup m with
      | some _ => exact .pure _ 1
      | none => exact (ProbOracleComp.IsQueryBounded.query ()).bind_pure
  · dsimp only
    cases cache.lookup mStar with
    | some yx => exact (OracleComp.IsCostBounded.pure yx.1 0).bind_pure
    | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful handler for `detPSOneDistinguisher`: embeds a pre-drawn target `yStar` at the
`jStar`-th fresh direct hash query (storing `none` as its preimage slot so a later `Sign` on that
message returns `none`), while answering all other fresh queries with `sys.sampleSimPair pk`. -/
@[expose] def detPSOneSimHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) (yStar : Target)
    (q : M ⊕ M)
    (st : List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M × ℕ) :
    ProbComp ((ROMSignature.ForgerSpec M M (Option Preimage) Target q) ×
      (List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M × ℕ)) :=
  let (cache, signed, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, some x, _) => pure (x, (cache, m :: signed, hCount))
    | some (_, none, _) => pure (none, (cache, m :: signed, hCount))
    | none => do
        let yx ← sys.sampleSimPair pk
        pure (yx.2, ((m, (yx.1, some yx.2, none)) :: cache, m :: signed, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _, _) => pure (y, (cache, signed, hCount))
    | none =>
        if hCount = jStar then
          pure (yStar, ((m, (yStar, none, some hCount)) :: cache, signed, hCount + 1))
        else do
          let yx ← sys.sampleSimPair pk
          pure (yx.1, ((m, (yx.1, some yx.2, some hCount)) :: cache, signed, hCount + 1))

/-- 1-query `PS` distinguisher (`D_ps,1`) for deterministic unsalted hash-and-sign: queries the
`PS` oracle once upfront, uses only its target component `yStar`, guesses `jStar ← Fin (q_H + 1)`,
embeds `yStar` at the `jStar`-th fresh direct hash query (returning `none` if `Sign` is later
called on that message), and outputs whether the forgery succeeds at index `jStar`. -/
@[expose] noncomputable def detPSOneDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let yxStar ← ProbOracleComp.query ()
  let jStar ← ProbOracleComp.sample (ProbComp.uniform (Fin (q_H + 1)))
  let ((mStar, sigStar), (cache, signed, hCount)) ←
    ProbOracleComp.sample (((forger pk).runState
      (detPSOneSimHandler sys pk jStar.val yxStar.1)).run ([], [], 0))
  match cache.lookup mStar with
  | some (y, _, idxOpt) =>
    return (sys.check pk y sigStar && !signed.contains mStar) &&
      decide (Fin.ofNat (q_H + 1) (idxOpt.getD hCount) = jStar)
  | none =>
    let y ← ProbOracleComp.sample (ProbComp.uniform Target)
    return (sys.check pk y sigStar && !signed.contains mStar) &&
      decide (Fin.ofNat (q_H + 1) hCount = jStar)

/-- `detPSOneDistinguisher` makes at most `1` query to the `PS` oracle. -/
theorem detPSOneDistinguisher_queryBound [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) (pk : PK) :
    (detPSOneDistinguisher sys q_H forger pk).IsQueryBounded 1 := by
  dsimp only [detPSOneDistinguisher]
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun ⟨⟨mStar, _⟩, cache, _, _⟩ => ?_
  cases cache.lookup mStar with
  | some _ => exact .pure _ 0
  | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful inverter handler for deterministic unsalted hash-and-sign: embeds the challenge
target `yStar` at the `jStar`-th fresh direct hash query (returning `none` if `Sign` is later
called on that message), and simulates all other fresh queries with `sys.sampleSimPair pk`. -/
@[expose] def detInvHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) (yStar : Target)
    (q : M ⊕ M) (st : List (M × (Target × Option (Option Preimage))) × ℕ) :
    ProbComp ((ROMSignature.ForgerSpec M M (Option Preimage) Target q) ×
      (List (M × (Target × Option (Option Preimage))) × ℕ)) :=
  let (cache, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, some x) => pure (x, (cache, hCount))
    | some (_, none) => pure (none, (cache, hCount))
    | none => do
        let yx ← sys.sampleSimPair pk
        pure (yx.2, ((m, (yx.1, some yx.2)) :: cache, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _) => pure (y, (cache, hCount))
    | none =>
        if hCount = jStar then
          pure (yStar, ((m, (yStar, none)) :: cache, hCount + 1))
        else do
          let yx ← sys.sampleSimPair pk
          pure (yx.1, ((m, (yx.1, some yx.2)) :: cache, hCount + 1))

/-- Explicit target inverter (`B_inv`) for deterministic unsalted hash-and-sign: guesses
`jStar ← Fin (q_H + 1)`, embeds `yStar` at the `jStar`-th fresh direct hash query, and outputs the
forger's candidate preimage `sigStar`. -/
@[expose] noncomputable def detInverter [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    (pk : PK) (yStar : Target) : ProbComp (Option Preimage) := do
  let jStar ← ProbComp.unifFin q_H
  let ((_, sigStar), _) ←
    ((forger pk).runState (detInvHandler sys pk jStar.val yStar)).run ([], 0)
  return sigStar

/-! #### Hop 0→1: Eager inversion table to independent `sampleRealPair` (birthday slack) -/

private def detReply :
    (q : M ⊕ M) → Target → Option Preimage →
      ROMSignature.ForgerSpec M M (Option Preimage) Target q
  | .inl _, _, x => x
  | .inr _, y, _ => y

private noncomputable def detEagerHandler [DecidableEq M] [Fintype Target] [Nonempty Target] :
    (q : M ⊕ M) →
      StateT (List (M × (Target × Option Preimage)) × List M)
        (ProbOracleComp (fun _ : Target => Option Preimage))
        (ROMSignature.ForgerSpec M M (Option Preimage) Target q) :=
  fun q (cache, signed) =>
    let m := q.elim id id
    let signed' := q.elim (· :: signed) (fun _ => signed)
    match cache.lookup m with
    | some (y, x) => pure (detReply q y x, (cache, signed'))
    | none => do
        let y ← ProbOracleComp.sample (ProbComp.uniform Target)
        let x ← ProbOracleComp.query y
        pure (detReply q y x, ((m, (y, x)) :: cache, signed'))

private noncomputable def detEagerProg [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    ProbOracleComp (fun _ : Target => Option Preimage) Bool := do
  let ((mStar, sigStar), (cache, signed)) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (detEagerHandler (M := M) (Target := Target) (Preimage := Preimage)))
      (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup mStar with
    | some (y, _) => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

private abbrev DetInvState (M Target Preimage : Type) :=
  List (M × (Target × Option Preimage)) × List M × List (Target × Option Preimage)

private noncomputable def detInvStep [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (reuse : Bool)
    (q : M ⊕ M) (st : DetInvState M Target Preimage) :
    PMF (ROMSignature.ForgerSpec M M (Option Preimage) Target q ×
      (DetInvState M Target Preimage × Bool)) :=
  let (cache, signed, invCache) := st
  let m := q.elim id id
  let signed' := q.elim (· :: signed) (fun _ => signed)
  match cache.lookup m with
  | some (y, x) => PMF.pure (detReply q y x, ((cache, signed', invCache), false))
  | none =>
    (PMF.uniformOfFintype Target).bind fun y =>
      match reuse, invCache.lookup y with
      | true, some x =>
        PMF.pure (detReply q y x, (((m, (y, x)) :: cache, signed', invCache), true))
      | _, hit =>
        (ProbComp.eval (sys.invert sk y)).map fun x =>
          (detReply q y x, (((m, (y, x)) :: cache, signed', (y, x) :: invCache), hit.isSome))

private noncomputable def detPostCheck [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    (M × Option Preimage) × (DetInvState M Target Preimage × Bool) → PMF Bool
  | ((mStar, sigStar), ((cache, signed, _), _)) =>
    match cache.lookup mStar with
    | some (y, _) => PMF.pure (sys.check pk y sigStar && !signed.contains mStar)
    | none =>
      (PMF.uniformOfFintype Target).map fun y =>
        sys.check pk y sigStar && !signed.contains mStar

private theorem detInvStep_identicalUntilBad [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk true))
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk false))
      OracleComp.FlagBad :=
  ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨cache, signed, invCache⟩ a s' => by
    cases hlu : cache.lookup (q.elim id id) <;> simp only [detInvStep, hlu, PMF.bind_apply]
    refine tsum_congr fun y => congrArg (_ * ·) ?_
    cases invCache.lookup y <;> simp [PMF.pure_apply, PMF.map_apply]

private theorem detInvStep_bad_step_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK)
    (q : M ⊕ M) (st : DetInvState M Target Preimage × Bool) (hb : ¬OracleComp.FlagBad st) :
    (OracleComp.withBadFlag (detInvStep (M := M) sys sk false) q st).toOuterMeasure
      {p | OracleComp.FlagBad p.2} ≤
      (st.1.2.2.length : ℝ≥0∞) * (Fintype.card Target : ℝ≥0∞)⁻¹ := by
  rcases st with ⟨⟨cache, signed, invCache⟩, b⟩
  obtain rfl := Bool.eq_false_iff.mpr hb
  cases hlu : cache.lookup (q.elim id id) with
  | some _ =>
    simp [OracleComp.withBadFlag_false, detInvStep, hlu, PMF.toOuterMeasure_pure_apply,
      OracleComp.FlagBad]
  | none =>
    refine (le_of_eq ?_).trans
      (PMF.toOuterMeasure_lookup_isSome_le (PMF.uniformOfFintype Target) id
        (fun k => by simp [PMF.uniformOfFintype_apply]) invCache)
    rw [OracleComp.withBadFlag_false]
    dsimp only [detInvStep]
    rw [hlu, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    rw [PMF.toOuterMeasure_map_apply]
    cases hy : (invCache.lookup y).isSome <;>
      simp [OracleComp.FlagBad, hy, Set.indicator, PMF.toOuterMeasure_apply, PMF.tsum_coe]

private theorem detWorld_advantage_detPSReal_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.advantage
      (ROMSignature.worldGame (detScheme sys) forger eufCmaAccept)
      (ProbComp.eval (psExperimentReal sys (detPSDistinguisher sys forger))) ≤
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  unfold ROMSignature.worldGame psExperimentReal
  conv_lhs =>
    arg 1
    arg 1
    dsimp only [detScheme]
  simp only [pmf_norm]
  refine Game.advantage_bind_le_of_support (ProbComp.eval sys.keyGen) _ _ fun ⟨pk, sk⟩ _ => ?_
  have heager (invTable : Target → Option Preimage) :
      Interactive.World.eval (ROMSignature.world (detScheme sys) (sk, invTable))
        (ROMSignature.worldRealize (detScheme sys) pk (forger pk) eufCmaAccept) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
        (detEagerProg sys pk forger) := by
    simp only [eval_world_eufCmaAccept, ← OracleComp.evalWith_eq_interpret, detEagerProg,
      runWith_norm, pmf_norm]
    let eagerH q st := OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
      ((detEagerHandler (M := M) (Target := Target) (Preimage := Preimage) q).run st)
    have hproj := ProbOracleComp.runWith_map_state_of_invariant eagerH
      (ROMSignature.handler (detScheme sys) (sk, invTable))
      (fun st => (st.1.map fun e => (e.1, e.2.1), st.2))
      (fun st => ∀ m y x, (m, (y, x)) ∈ st.1 → x = invTable y)
      (fun q ⟨cache, signed⟩ hinv a ⟨cache', signed'⟩ hstep => by
        cases hlu : cache.lookup (q.elim id id) <;>
          supp_cases hstep [eagerH, detEagerHandler, StateT.run, hlu, runWith_norm, pmf_norm,
            ProbComp.eval_uniform] <;> grind)
      (fun q ⟨cache, signed⟩ hinv => by
        rcases q with m | m <;>
          simp only [eagerH, ROMSignature.handler, detScheme, interp_norm, pmf_norm] <;>
          simp only [ROMSignature.oracle, StateT.run, detEagerHandler, detReply, memoize,
            List.lookup_map_snd (f := Prod.fst)] <;>
          cases hlu : cache.lookup m with
          | some yx => simp [hlu, hinv m yx.1 yx.2 (List.mem_of_lookup_eq_some hlu),
              runWith_norm, pmf_norm, PMF.map]
          | none => simp [hlu, runWith_norm, pmf_norm, ProbComp.eval_uniform, PMF.map])
      (forger pk) ([], []) (by simp)
    rw [List.map_nil] at hproj
    rw [← hproj, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, cache, signed⟩ _ => ?_
    simp only [Function.comp_def, detScheme, interp_norm, pmf_norm]
    simp only [ROMSignature.oracle, StateT.run, memoize, List.lookup_map_snd (f := Prod.fst)]
    cases cache.lookup mStar <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform, PMF.map]
  rw [(PMF.bind_congr_on_support _ _ _ fun invTable _ => heager invTable).trans
    (RandomOracle.interpret_prob_eq_memoize _ (detEagerProg sys pk forger))]
  have hlazy_eq :
      (ProbOracleComp.runWith (memoize fun y => ProbComp.eval (sys.invert sk y))
        (detEagerProg sys pk forger) []).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (detInvStep sys sk true)) (forger pk)
        (([], [], []), false)).bind (detPostCheck sys pk) := by
    let lazyH (q : M ⊕ M) st := (detInvStep sys sk true q st).map fun (a, s, _) => (a, s)
    have hreassoc := ProbOracleComp.runWith_run_interpret_map detEagerHandler
      (memoize fun y => ProbComp.eval (sys.invert sk y)) lazyH
      (fun (cache, signed, _) => (cache, signed)) (fun st => st.2.2)
      (prog := forger pk) (s₁ := ([], [], [])) (fun q ⟨cache, signed, invCache⟩ => by
        cases hlu : cache.lookup (q.elim id id) <;>
          simp only [detEagerHandler, lazyH, detInvStep, StateT.run, hlu, runWith_norm, pmf_norm,
            ProbComp.eval_uniform, memoize]
        refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
        cases invCache.lookup y <;> simp only [pmf_norm]
        exact PMF.bind_pure_comp _ _)
    rw [detEagerProg, ProbOracleComp.runWith_bind, hreassoc, PMF.map_bind, PMF.bind_map,
      ← ProbOracleComp.runWith_withBadFlag_map_fst (detInvStep sys sk true) lazyH (fun _ _ => rfl)
        (forger pk) ([], [], []) false, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, ⟨⟨cache, signed, _⟩, _⟩⟩ _ => ?_
    cases hlu : cache.lookup mStar <;>
      simp [detPostCheck, hlu, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  have hfresh_eq :
      ProbComp.eval ((detPSDistinguisher sys forger pk).run fun _ => sys.sampleRealPair sk) =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (detInvStep sys sk false)) (forger pk)
        (([], [], []), false)).bind (detPostCheck sys pk) := by
    simp only [detPSDistinguisher, runWith_norm, pmf_norm]
    rw [← ProbOracleComp.runWith_map_state
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk false))
      (fun q state => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun _ => ProbComp.eval (sys.sampleRealPair sk))
        ((detPSHandler (M := M) (Target := Target) (Preimage := Preimage) q).run state))
      (fun (st : DetInvState M Target Preimage × Bool) => (st.1.1, st.1.2.1))
      (fun q ⟨⟨cache, signed, invCache⟩, b⟩ => by
        rcases q with m | m <;> cases hlu : cache.lookup m <;>
          simp only [OracleComp.withBadFlag, detInvStep, detReply, detPSHandler, StateT.run,
            TrapdoorPreimageSystem.sampleRealPair, hlu, Sum.elim, id, runWith_norm, pmf_norm,
            ProbComp.eval_uniform]
        all_goals exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm)
      (forger pk) (([], [], []), false), PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, ⟨⟨cache, signed, _⟩, _⟩⟩ _ => ?_
    cases hlu : cache.lookup mStar <;>
      simp [detPostCheck, hlu, runWith_norm, pmf_norm, ProbComp.eval_uniform, PMF.map]
  rw [hlazy_eq, hfresh_eq]
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := OracleComp.withBadFlag (detInvStep sys sk false))
    (bad := OracleComp.FlagBad) (size := fun ((_, _, invCache), _) => invCache.length)
    (δ := (Fintype.card Target : ℝ≥0∞)⁻¹) (hstep := detInvStep_bad_step_le sys sk)
    (hgrow := fun q ⟨⟨cache, signed, invCache⟩, b⟩ hb x hx _ => by
      obtain rfl := Bool.eq_false_iff.mpr hb
      cases hlu : cache.lookup (q.elim id id) <;>
        supp_cases hx [OracleComp.withBadFlag_false, detInvStep, hlu] <;> simp)
    (hforger.isQueryBounded pk) (s := (([], [], []), false)) (by simp [OracleComp.FlagBad])
  until_bad using (detInvStep_identicalUntilBad (M := M) sys sk).symm
  simpa only [List.length_nil, mul_zero, zero_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] using hbad

/-! #### Hops 2→3→4: Guessing, zero-loss abort, 1-query `PS`, and target inversion -/

private abbrev DetTrackState (M Target Preimage : Type) :=
  List (M × (Target × Option Preimage × Option ℕ)) × List M × ℕ

private def detTrackBad {M Target Preimage : Type} (jStar : ℕ)
    (st : DetTrackState M Target Preimage) : Prop :=
  ∃ m y x, (m, (y, x, some jStar)) ∈ st.1 ∧ m ∈ st.2.1

private noncomputable def detTrackHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (abortAt : Option ℕ)
    (q : M ⊕ M) (st : DetTrackState M Target Preimage) :
    PMF (ROMSignature.ForgerSpec M M (Option Preimage) Target q ×
      DetTrackState M Target Preimage) :=
  let (cache, signed, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, x, idxOpt) =>
      PMF.pure (if abortAt.isSome && (idxOpt == abortAt) then none else x,
        (cache, m :: signed, hCount))
    | none =>
      (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
        (yx.2, ((m, (yx.1, yx.2, none)) :: cache, m :: signed, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _, _) => PMF.pure (y, (cache, signed, hCount))
    | none =>
      (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
        (yx.1, ((m, (yx.1, yx.2, some hCount)) :: cache, signed, hCount + 1))

private def DetTrackInv {M Target Preimage : Type} (jStar : ℕ)
    (st : DetTrackState M Target Preimage) : Prop :=
  (∀ m y x, (m, (y, x, none)) ∈ st.1 → m ∈ st.2.1) ∧
  (∀ m y x k, (m, (y, x, some k)) ∈ st.1 → k < st.2.2) ∧
  (∀ m₁ y₁ x₁ m₂ y₂ x₂, (m₁, (y₁, x₁, some jStar)) ∈ st.1 →
    (m₂, (y₂, x₂, some jStar)) ∈ st.1 → m₁ = m₂)

private theorem detTrackInv_step [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) :
    ∀ q (st : DetTrackState M Target Preimage), DetTrackInv jStar st →
      ∀ a st', (a, st') ∈ (detTrackHandler sys pk none q st).support →
        DetTrackInv jStar st' := by
  rintro (m | m) ⟨cache, signed, hCount⟩ ⟨hsign, hlt, huniq⟩ a st' hstep <;>
    cases hlu : cache.lookup m <;> supp_cases hstep [detTrackHandler, hlu]
  · exact ⟨cache_cons_unindexed (keyMsg := id) m _ _ hsign, by grind, by grind⟩
  · exact ⟨fun _ _ _ hm' => List.mem_cons_of_mem _ (hsign _ _ _ hm'), hlt, huniq⟩
  · obtain ⟨hsign', hlt'⟩ := cache_cons_indexed (keyMsg := id) m _ _ hsign hlt
    refine ⟨hsign', hlt', ?_⟩
    rintro m₁ y₁ x₁ m₂ y₂ x₂ (_ | ⟨_, htl₁⟩) (_ | ⟨_, htl₂⟩)
    · rfl
    · exact absurd (hlt _ _ _ _ htl₂) (Nat.lt_irrefl _)
    · exact absurd (hlt _ _ _ _ htl₁) (Nat.lt_irrefl _)
    · exact huniq m₁ y₁ x₁ m₂ y₂ x₂ htl₁ htl₂
  · exact ⟨hsign, hlt, huniq⟩

private theorem detTrack_identicalUntilBad_detAbort [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) :
    ProbOracleComp.IdenticalUntilBad
      (detTrackHandler (M := M) sys pk none)
      (detTrackHandler (M := M) sys pk (some jStar))
      (detTrackBad jStar) := by
  have habsorb : ∀ (abortAt : Option ℕ) q (st : DetTrackState M Target Preimage),
      detTrackBad jStar st →
      ∀ x ∈ (detTrackHandler sys pk abortAt q st).support, detTrackBad jStar x.2 := by
    rintro abortAt (m | m) ⟨cache, signed, hCount⟩ ⟨m₀, y₀, x₀, hm₀, hs₀⟩ x hx <;>
      dsimp only [detTrackHandler] at hx <;>
      cases hlu : cache.lookup m <;> supp_cases hx [hlu] <;>
      exact ⟨m₀, y₀, x₀, by grind, by grind⟩
  refine OracleComp.IdenticalUntilBad.probOracleComp
    { agree := by
        rintro (m | m) ⟨cache, signed, hCount⟩ _ a st' hst'
        · dsimp only [detTrackHandler]
          cases hlu : cache.lookup m with
          | none => rfl
          | some yxk =>
            rcases yxk with ⟨y, x, idxOpt⟩
            by_cases hidx : idxOpt = some jStar
            · subst hidx
              simp only [Option.isSome_none, Option.isSome_some, beq_self_eq_true, Bool.and_true,
                Bool.false_and, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply]
              have hne : ∀ b, (a, st') ≠ (b, (cache, m :: signed, hCount)) := by
                rintro b ⟨⟩
                exact hst' ⟨m, y, x, List.mem_of_lookup_eq_some hlu, List.mem_cons_self⟩
              simp [hne]
            · simp [beq_false_of_ne hidx]
        · rfl
      absorb_first := habsorb none
      absorb_second := habsorb (some jStar) }

private noncomputable def detOneSignStep [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (m : M) (cache : List (M × (Target × Option (Option Preimage) × Option ℕ)))
    (signed : List M) :
    PMF (Option Preimage ×
      List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M) :=
  match cache.lookup m with
  | some (_, some x, _) => PMF.pure (x, cache, m :: signed)
  | some (_, none, _) => PMF.pure (none, cache, m :: signed)
  | none =>
    (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
      (yx.2, (m, (yx.1, some yx.2, none)) :: cache, m :: signed)

private noncomputable def detOneOtherHash
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    PMF (Target × Option (Option Preimage)) :=
  (ProbComp.eval (sys.sampleSimPair pk)).map fun yx => (yx.1, some yx.2)

private theorem detOneSignStep_preserves [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    SignStepPreserves (M := M) (Query := M) (Target := Target) (Payload := Option (Option Preimage))
      id (detOneSignStep sys pk) := by
  intro m cache signed sig cache' signed' hsupp
  cases hlu : cache.lookup m with
  | some yxk =>
    rcases yxk with ⟨y, xOpt, idxOpt⟩
    cases xOpt <;>
    · supp_cases hsupp [detOneSignStep, hlu]
      exact ⟨fun hsign q y' p hm => List.mem_cons_of_mem _ (hsign q y' p hm), fun _ _ _ _ h => h⟩
  | none =>
    supp_cases hsupp [detOneSignStep, hlu] with ⟨yx, -, rfl, rfl, rfl⟩
    exact ⟨fun hsign => cache_cons_unindexed (keyMsg := id) m yx.1 (some yx.2) hsign,
      fun q y' p k hm => by grind⟩

private theorem detOneTrack_map_eq_bind_detPSOneSim [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ)
    (μStar : PMF Target)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    (ProbOracleComp.runWith
      (embedTrackHandler (detOneSignStep sys pk) none (detOneOtherHash sys pk) jStar μStar)
      (forger pk) ⟨[], [], 0, none⟩).map
      (fun (out, st) => (out, (st.cache, st.signed, st.hCount))) =
    μStar.bind fun yStar =>
      ProbComp.eval (((forger pk).runState
        (detPSOneSimHandler sys pk jStar yStar)).run ([], [], 0)) := by
  refine embedTrack_map_eq_bind_runState (detOneSignStep sys pk) none (detOneOtherHash sys pk)
    id (detOneSignStep_preserves sys pk) jStar μStar (detPSOneSimHandler sys pk jStar)
    (fun yStar q st => ?_) (forger pk)
  rcases q with m | m <;>
    dsimp only [embedTrackHandler, detOneSignStep, detOneOtherHash, detPSOneSimHandler]
  · rcases st.cache.lookup m with _ | ⟨_, _ | _, _⟩ <;> simp only [pmf_norm, ← PMF.bind_pure_comp]
  · cases st.cache.lookup m with
    | some _ => simp only [pmf_norm]
    | none => split_ifs <;> simp only [pmf_norm, ← PMF.bind_pure_comp]

private theorem eval_detPSOneDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    (pk : PK) (pairComp : ProbComp (Target × Option Preimage)) :
    ProbComp.eval ((detPSOneDistinguisher sys q_H forger pk).run fun _ => pairComp) =
    (PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
      ((ProbComp.eval pairComp).map Prod.fst).bind fun yStar =>
        (ProbComp.eval (((forger pk).runState
          (detPSOneSimHandler sys pk jStar.val yStar)).run ([], [], 0))).bind
          fun ((mStar, sigStar), (cache, signed, hCount)) =>
            stateHitCheck (sys.check pk) q_H jStar mStar mStar sigStar cache signed hCount := by
  simp only [detPSOneDistinguisher, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with jStar yxStar res
  rcases res with ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩
  dsimp only [stateHitCheck, checkWithHashIndex]
  cases cache.lookup mStar with
  | some _ => simp only [Option.map_some, runWith_norm, pmf_norm]
  | none =>
    simp only [Option.map_none, runWith_norm, pmf_norm, ProbComp.eval_uniform]
    exact (PMF.bind_pure_comp _ _).symm

private theorem detSim_le_mul_detPSOneSim [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentSim sys (detPSDistinguisher sys forger)) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) := by
  refine psExperimentSim_succProbability_le_mul sys _ _ fun ⟨pk, _⟩ => ?_
  simp only [Experiment.succProbability, eval_detPSOneDistinguisher, detPSDistinguisher,
    runWith_norm, pmf_norm]
  rw [runWith_uniform_guess_stateHitCheck (q_H := q_H) (sys.check pk) (fun m _ => m) (fun x => x)
      Prod.fst (fun v : Target × Option Preimage × Option ℕ => (v.1, v.2.1)) (fun _ => rfl)
      (forger pk) _ (fun _ => detTrackHandler sys pk none) ([], [], 0) id
      (detTrackHandler sys pk none) ⟨rfl, rfl⟩ (fun _ _ _ => PMF.map_id _)
      (fun q ⟨cache, signed, hCount⟩ => by
        rcases q with m | m <;> dsimp only [detTrackHandler, detPSHandler, StateT.run, id] <;>
          rw [List.lookup_map_snd
            (f := fun v : Target × Option Preimage × Option ℕ => (v.1, v.2.1))] <;>
          cases cache.lookup m <;> simp [runWith_norm, pmf_norm, PMF.map])
      _ (fun mStar sig cache signed => by
        cases cache.lookup mStar <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform])]
  refine mul_le_mul_of_nonneg_left
    (Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun jStar _ => ?_)) zero_le
  let winCheck : (M × Option Preimage) × DetTrackState M Target Preimage → PMF Bool :=
    fun ((mStar, sigStar), (cache, signed, hCount)) =>
      stateHitCheck (sys.check pk) q_H jStar mStar mStar sigStar cache signed hCount
  refine le_trans (b := ((ProbOracleComp.runWith (detTrackHandler sys pk (some jStar.val))
      (forger pk) ([], [], 0)).bind winCheck) true) ?_ (le_of_eq ?_)
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩ => ?_
    by_cases hmem : ((mStar, sigStar), (cache, signed, hCount)) ∈
        (ProbOracleComp.runWith (detTrackHandler sys pk none) (forger pk) ([], [], 0)).support
    · by_cases hbad : detTrackBad jStar.val (cache, signed, hCount)
      · obtain ⟨m₀, y₀, x₀, hm₀, hs₀⟩ := hbad
        have hcount_le : hCount ≤ q_H := by
          simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hforger pk).2 _
            (fun st => st.2.2)
            (fun q ⟨c, s, h⟩ a s' hx => by
              rcases q with m | m <;>
                dsimp only [detTrackHandler, ROMSignature.hashCost] at hx ⊢ <;>
                cases hlu : c.lookup m <;> supp_cases hx [hlu] <;> simp) hmem
        obtain ⟨hsign, hlt, huniq⟩ := ProbOracleComp.runWith_invariant _
          (DetTrackInv jStar.val) (detTrackInv_step sys pk jStar.val) (forger pk)
          ([], [], 0) (by simp [DetTrackInv]) (mStar, sigStar) (cache, signed, hCount) hmem
        have hzero := Game.succProbability_le_iff_apply_true_le.mp
          (stateHitCheck_le (sys.check pk) jStar mStar mStar sigStar cache signed hCount 0
            hcount_le (hsign mStar) (hlt mStar)
            (fun y x hm hns _ => absurd (huniq mStar y x m₀ y₀ x₀ hm hm₀ ▸ hs₀) hns)
            (fun heq => absurd (heq ▸ hlt m₀ y₀ x₀ jStar.val hm₀) (Nat.lt_irrefl _)))
        simp [nonpos_iff_eq_zero.mp hzero]
      · rw [(detTrack_identicalUntilBad_detAbort sys pk jStar.val).run_apply (forger pk)
          ([], [], 0) (mStar, sigStar) (cache, signed, hCount) hbad]
        exact le_rfl
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  · let μSim : PMF Target := (ProbComp.eval (sys.sampleSimPair pk)).map Prod.fst
    let eraseVal (v : Target × Option Preimage × Option ℕ) :
        Target × Option (Option Preimage) × Option ℕ :=
      (v.1, if v.2.2 = some jStar.val then none else some v.2.1, v.2.2)
    let erase (st : DetTrackState M Target Preimage) :=
      (st.1.map fun e => (e.1, eraseVal e.2), st.2.1, st.2.2)
    have herase := ProbOracleComp.runWith_map_state (detTrackHandler sys pk (some jStar.val))
      (embedViewHandler (detOneSignStep sys pk) none (detOneOtherHash sys pk) jStar.val μSim)
      erase (fun q ⟨cache, signed, hCount⟩ => by
        rcases q with m | m <;>
          dsimp only [detTrackHandler, embedViewHandler, embedTrackHandler, detOneSignStep,
            detOneOtherHash, erase] <;>
          rw [List.lookup_map_snd (f := eraseVal)]
        · cases cache.lookup m with
          | some yxk => by_cases hidx : yxk.2.2 = some jStar.val <;> simp [eraseVal, hidx, pmf_norm]
          | none => simp [eraseVal, pmf_norm]
        · cases cache.lookup m with
          | some _ => simp [eraseVal, pmf_norm]
          | none => by_cases hcnt : hCount = jStar.val <;> simp [eraseVal, hcnt, μSim, pmf_norm])
      (forger pk) ([], [], 0)
    simp only [erase, List.map_nil] at herase
    have hstep2 := (ProbOracleComp.runWith_map_state _ _
      (fun st : EmbedTrackState M M Target (Option (Option Preimage)) =>
        (st.cache, st.signed, st.hCount))
      (embedTrackHandler_step_map_view (detOneSignStep sys pk) none (detOneOtherHash sys pk)
        jStar.val μSim)
      (forger pk) ⟨[], [], 0, none⟩).symm.trans
      (detOneTrack_map_eq_bind_detPSOneSim sys pk jStar.val μSim forger)
    simp only [μSim, PMF.bind_map, Function.comp_def] at hstep2
    rw [← PMF.bind_bind, ← hstep2, ← herase, PMF.bind_map]
    congr 1
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩ _ => ?_
    dsimp only [winCheck, stateHitCheck, erase, Function.comp_def]
    rw [List.lookup_map_snd (f := eraseVal)]
    cases cache.lookup mStar <;> rfl

private theorem detPSOneReal_le_targetExperiment [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentReal sys (detPSOneDistinguisher sys q_H forger)) ≤
      Experiment.succProbability (Signature.targetExperiment sys.toRawScheme
        (fun _ => ProbComp.uniform Target) (detInverter sys q_H forger)) := by
  refine Game.succProbability_mono ?_
  unfold psExperimentReal Signature.targetExperiment
  dsimp only [TrapdoorPreimageSystem.toRawScheme]
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [eval_detPSOneDistinguisher]
  simp only [TrapdoorPreimageSystem.eval_sampleRealPair_map_fst]
  conv_lhs =>
    rw [PMF.bind_congr_on_support _ _ _ fun jStar _ => by
      rw [← PMF.bind_bind, ← detOneTrack_map_eq_bind_detPSOneSim, PMF.bind_map]]
  conv_rhs => simp only [detInverter, pmf_norm, ProbComp.eval_uniform, ProbComp.eval_unifFin]
  have hle := embedTrack_uniform_guess_le_targetInv (detOneSignStep sys pk) none
    (detOneOtherHash sys pk) sys pk (forger pk) (hforger pk).2 id (fun m _ => m) id
    (fun _ _ => rfl) (detOneSignStep_preserves sys pk) (detInvHandler sys pk)
    (fun st => (st.cache.map fun e => (e.1, (e.2.1, e.2.2.1)), st.hCount))
    fun jStar yStar q st => by
      rcases q with m | m <;>
        dsimp only [embedTrackHandler, detOneSignStep, detOneOtherHash, detInvHandler] <;>
        rw [List.lookup_map_snd (f := fun v : Target × Option (Option Preimage) × Option ℕ =>
          (v.1, v.2.1))]
      · rcases st.cache.lookup m with _ | ⟨_, xOpt, _⟩
        · simp only [Option.map_none, pmf_norm]
          exact (PMF.bind_pure_comp _ _).symm
        · cases xOpt <;> simp only [Option.map_some, pmf_norm]
      · cases st.cache.lookup m with
        | some _ => simp only [Option.map_some, pmf_norm]
        | none =>
          by_cases heq : st.hCount = jStar
          · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
          · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
            exact (PMF.bind_pure_comp _ _).symm
  simpa only [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal,
    Function.comp_def, List.map_nil, id] using hle

/-- **Classical ROM EUF-CMA reduction for deterministic unsalted hash-and-sign
(`ProbOracleComp` form)**, original to this library (adapting the `(q_H + 1)` programming
argument after `[KosugeXagawa2022]` to unsalted `detScheme`): for any probabilistic ROM forger
making at most `q_S` signing queries and `q_H` direct hash queries,
`Pr[EUF-CMA] ≤ (q_H + 1) * (Pr[INV(detInverter)] + Adv^PS(detPSOneDistinguisher)) +`
`Adv^PS(detPSDistinguisher) + (q_S + q_H).choose 2 / |Target|`.
Every reduction is an explicit finite program with proved query bounds (`detPSDistinguisher`
makes at most `q_S + q_H` `PS` queries, `detPSOneDistinguisher` makes at most `1` `PS` query;
no runtime certificate claimed, tracked in #7068). -/
theorem detRomWorldEufCma_succProbability_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.succProbability
        (ROMSignature.worldGame (detScheme sys) forger eufCmaAccept) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys q_H forger)) +
        Experiment.advantage
          (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
          (psExperimentSim sys (detPSOneDistinguisher sys q_H forger))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys forger))
        (psExperimentSim sys (detPSDistinguisher sys forger)) +
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  have h24 :
      Experiment.succProbability (psExperimentSim sys (detPSDistinguisher sys forger)) ≤
        (q_H + 1 : ℝ≥0) *
          (Experiment.succProbability
            (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
              (detInverter sys q_H forger)) +
          Experiment.advantage
            (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
            (psExperimentSim sys (detPSOneDistinguisher sys q_H forger))) := by
    have h3 :
        Experiment.succProbability (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) ≤
          Experiment.succProbability (psExperimentReal sys (detPSOneDistinguisher sys q_H forger)) +
          Experiment.advantage
            (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
            (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) := by
      game_trans using le_rfl
    exact (detSim_le_mul_detPSOneSim sys forger hforger).trans
      (mul_le_mul_of_nonneg_left
        (h3.trans (add_le_add (detPSOneReal_le_targetExperiment sys forger hforger) le_rfl))
        zero_le)
  game_trans
    [ProbComp.eval (psExperimentReal sys (detPSDistinguisher sys forger)),
     ProbComp.eval (psExperimentSim sys (detPSDistinguisher sys forger))]
    using [detWorld_advantage_detPSReal_le sys forger hforger, le_rfl, h24]

/-- **Classical ROM EUF-CMA reduction for deterministic unsalted hash-and-sign
(`ROMSignature.eufCmaGame` form)**, original to this library. Applies to `ROMSignature.Forger`
adversaries whose coin distribution `A.coins` is realized by a finite `ProbComp A.Coins` sampler
(`hcoins : A.coins = ProbComp.eval coinSampler`). -/
theorem eufCmaGame_detScheme_succProbability_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMSignature.Forger PK M (Option Preimage) M Target)
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability (ROMSignature.eufCmaGame (detScheme sys) A) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys q_H (liftForger A coinSampler))) +
        Experiment.advantage
          (psExperimentReal sys (detPSOneDistinguisher sys q_H (liftForger A coinSampler)))
          (psExperimentSim sys (detPSOneDistinguisher sys q_H (liftForger A coinSampler)))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys (liftForger A coinSampler)))
        (psExperimentSim sys (detPSDistinguisher sys (liftForger A coinSampler))) +
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  rw [eufCmaGame_eq_worldGame_liftForger (detScheme sys) A coinSampler hcoins]
  exact detRomWorldEufCma_succProbability_le sys (liftForger A coinSampler)
    (probForgerCallBounded_liftForger coinSampler hA)

end DetReduction

end Cslib.Crypto.UOV.HashAndSign
