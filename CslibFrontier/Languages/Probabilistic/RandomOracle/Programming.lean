/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday -- shake: keep
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases

/-!
# Random-oracle min-entropy programming bounds

An oracle handler (such as a Fiat–Shamir signer or NIZK simulator) samples pre-challenge coins
`ts` whose hash query `point req ts` has guessing probability at most `δ`, and programs
`(point req ts) ↦ c` with a fresh `c ← dist` instead of querying the lazy random oracle
`memoize (fun _ => dist)`. By `withBadFlag` and the two-cost triangular union bound
`OracleComp.toOuterMeasure_bad_choose_two_cost_le`, an adaptive program making at most `q_S`
programming calls and `q_H` direct random-oracle calls hits an already-cached point during
programming with probability at most `(q_S * cache.length + q_S * q_H + q_S.choose 2) * δ` (hence
`(q_S * q_H + q_S.choose 2) * δ ≤ q_S * (q_S + q_H) * δ` from an empty cache), bounding the
`CloseTo` distance between lazy and programmed executions for both `OracleComp` and
`ProbOracleComp.runWith`.

Output-collision birthday bounds (`HasOutputCollision`) are in
`CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday` (re-exported here).

## Main definitions

* `Cslib.RandomOracle.lazyProgramHandler`, `Cslib.RandomOracle.overwriteProgramHandler`,
  `Cslib.RandomOracle.flaggedLazyProgramHandler`,
  `Cslib.RandomOracle.flaggedOverwriteProgramHandler`: two-channel lazy vs. fresh-overwrite
  random-oracle programming handlers and their monotone-flag collision wrappers.

## Main results

* `Cslib.RandomOracle.toOuterMeasure_exists_mem_fst_eq_le`,
  `Cslib.RandomOracle.map_comp_apply_le_of_injective`: min-entropy list-key collision bound and
  injective key-embedding preservation.
* `Cslib.RandomOracle.flaggedLazyProgramHandler_apply_inl`,
  `Cslib.RandomOracle.flaggedLazyProgramHandler_apply_inr`,
  `Cslib.RandomOracle.identicalUntilBad_flaggedProgramHandlers`,
  `Cslib.RandomOracle.run_flaggedLazyProgramHandler_map_fst`,
  `Cslib.RandomOracle.run_flaggedOverwriteProgramHandler_map_fst`: flagged programming
  transition equations, `IdenticalUntilBad`, and marginal-projection laws.
* `Cslib.RandomOracle.toOuterMeasure_bad_flaggedLazyProgramHandler_choose_two_le`,
  `Cslib.RandomOracle.toOuterMeasure_bad_flaggedLazyProgramHandler_le`,
  `Cslib.RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two`,
  `Cslib.RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler`,
  `Cslib.RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded`,
  `Cslib.RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two`,
  `Cslib.RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler`: adaptive
  random-oracle programming collision and `CloseTo` bounds for `OracleComp` and `ProbOracleComp`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7, Section 19.6.1, and Section 20.3.5.
-/

public section

namespace Cslib.RandomOracle

open Probability OracleComp
open scoped ENNReal

/-! ### Min-entropy cache-lookup bounds -/

section MinEntropyLookup

/-- **Min-entropy list-key collision bound**: if every value of `f` occurs under `μ` with
probability at most `δ` (`∀ q, (μ.map f) q ≤ δ`), then `f a` matches the key of some entry in
`cache` with probability at most `cache.length * δ`. -/
theorem toOuterMeasure_exists_mem_fst_eq_le {α Query Value : Type*}
    {μ : PMF α} {f : α → Query} {δ : ℝ≥0∞}
    (hμ : ∀ q, (μ.map f) q ≤ δ) (cache : List (Query × Value)) :
    μ.toOuterMeasure {a | ∃ e ∈ cache, e.1 = f a} ≤ cache.length * δ := by
  simpa only [Set.ofPred_mem_eq, List.mem_map, List.length_map] using
    PMF.toOuterMeasure_mem_list_le μ f
      (fun q => (Cslib.Probability.PMF.map_apply_eq_toOuterMeasure μ f q).symm.trans_le (hμ q))
      (cache.map Prod.fst)

private theorem toOuterMeasure_lookup_isSome_le_aux {α Query Value : Type*}
    [BEq Query] [LawfulBEq Query] {μ : PMF α} {f : α → Query} {δ : ℝ≥0∞}
    (hμ : ∀ q, (μ.map f) q ≤ δ) (cache : List (Query × Value)) :
    μ.toOuterMeasure {a | (cache.lookup (f a)).isSome} ≤ cache.length * δ :=
  (μ.toOuterMeasure.mono fun _ ha =>
    let ⟨e, he, hbeq⟩ := List.lookup_isSome_iff.mp ha
    ⟨e, he, (eq_of_beq hbeq).symm⟩).trans (toOuterMeasure_exists_mem_fst_eq_le hμ cache)

/-- Composing `g : α → β` with an injective map `emb : β → Query` preserves any pointwise
probability upper bound `∀ b, (μ.map g) b ≤ δ`. -/
theorem map_comp_apply_le_of_injective {α β Query : Type*} {μ : PMF α}
    {g : α → β} {emb : β → Query} (hemb : Function.Injective emb) {δ : ℝ≥0∞}
    (hμ : ∀ b, (μ.map g) b ≤ δ) (q : Query) :
    (μ.map (emb ∘ g)) q ≤ δ := by
  rw [← PMF.map_comp, Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
  by_cases hq : ∃ b, emb b = q
  · obtain ⟨b, rfl⟩ := hq
    simpa only [show {x | emb x = emb b} = {b} from Set.ext fun _ => hemb.eq_iff,
      PMF.toOuterMeasure_apply_singleton] using hμ b
  · simp [not_exists.mp hq]

end MinEntropyLookup

/-! ### Adaptive random-oracle programming hop -/

section Programming

variable {Req Query Digest Log α : Type} {Reply : Req → Type} {Coins : Req → Type}

/-- Two-channel handler on `List (Query × Digest) × Log` whose active `.inl req` calls sample
`ts ← samplePre req`, query the lazy random oracle `memoize (fun _ => dist)` at `point req ts` for
`c`, and return `finish req ts c`; `.inr q` calls query `memoize (fun _ => dist) q`. -/
@[expose] noncomputable def lazyProgramHandler [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    (q : Req ⊕ Query) → StateT (List (Query × Digest) × Log) PMF
      ((Reply ⊕ₒ fun _ : Query => Digest) q)
  | .inl req => fun (cache, log) =>
    if h : active req = true then do
      let ts ← samplePre req
      let (c, cache') ← memoize (fun _ => dist) (point req ts) cache
      let (reply, log') := finish req ts c log
      return (reply, (cache', log'))
    else
      (inactive req (Bool.eq_false_iff.mpr h) log).map fun (reply, log') =>
        (reply, (cache, log'))
  | .inr q => fun (cache, log) =>
    (memoize (fun _ => dist) q cache).map fun (c, cache') => (c, (cache', log))

/-- Two-channel programmable-ROM handler matching `lazyProgramHandler` except that active `.inl req`
calls draw a fresh `c ← dist` and overwrite `(point req ts, c)` at the front of `cache` without
checking for an existing entry. -/
@[expose] noncomputable def overwriteProgramHandler
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    [BEq Query] :
    (q : Req ⊕ Query) → StateT (List (Query × Digest) × Log) PMF
      ((Reply ⊕ₒ fun _ : Query => Digest) q)
  | .inl req => fun (cache, log) =>
    if h : active req = true then do
      let ts ← samplePre req
      let c ← dist
      let (reply, log') := finish req ts c log
      return (reply, ((point req ts, c) :: cache, log'))
    else
      (inactive req (Bool.eq_false_iff.mpr h) log).map fun (reply, log') =>
        (reply, (cache, log'))
  | .inr q => fun (cache, log) =>
    (memoize (fun _ => dist) q cache).map fun (c, cache') => (c, (cache', log))

private noncomputable def lazyProgramStep [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    (q : Req ⊕ Query) → List (Query × Digest) × Log →
      PMF (((Reply ⊕ₒ fun _ : Query => Digest) q) × ((List (Query × Digest) × Log) × Bool))
  | .inl req => fun (cache, log) =>
    if h : active req = true then
      (samplePre req).bind fun ts =>
        (memoize (fun _ => dist) (point req ts) cache).map fun res =>
          ((finish req ts res.1 log).1, ((res.2, (finish req ts res.1 log).2),
            (cache.lookup (point req ts)).isSome))
    else
      (inactive req (Bool.eq_false_iff.mpr h) log).map fun res =>
        (res.1, ((cache, res.2), false))
  | .inr q => fun (cache, log) =>
    (memoize (fun _ => dist) q cache).map fun res => (res.1, ((res.2, log), false))

private noncomputable def overwriteProgramStep [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    (q : Req ⊕ Query) → List (Query × Digest) × Log →
      PMF (((Reply ⊕ₒ fun _ : Query => Digest) q) × ((List (Query × Digest) × Log) × Bool))
  | .inl req => fun (cache, log) =>
    if h : active req = true then
      (samplePre req).bind fun ts =>
        dist.map fun c =>
          ((finish req ts c log).1, (((point req ts, c) :: cache, (finish req ts c log).2),
            (cache.lookup (point req ts)).isSome))
    else
      (inactive req (Bool.eq_false_iff.mpr h) log).map fun res =>
        (res.1, ((cache, res.2), false))
  | .inr q => fun (cache, log) =>
    (memoize (fun _ => dist) q cache).map fun res => (res.1, ((res.2, log), false))

/-- Flagged version of `lazyProgramHandler` latching `FlagBad` whenever an active `.inl req` call
samples a point `point req ts` already present in `cache`. -/
noncomputable def flaggedLazyProgramHandler [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    (q : Req ⊕ Query) → StateT ((List (Query × Digest) × Log) × Bool) PMF
      ((Reply ⊕ₒ fun _ : Query => Digest) q) :=
  withBadFlag (lazyProgramStep dist active inactive samplePre point finish)

/-- Flagged version of `overwriteProgramHandler` latching `FlagBad` whenever an active `.inl req`
call overwrites a point `point req ts` already present in `cache`. -/
noncomputable def flaggedOverwriteProgramHandler [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    (q : Req ⊕ Query) → StateT ((List (Query × Digest) × Log) × Bool) PMF
      ((Reply ⊕ₒ fun _ : Query => Digest) q) :=
  withBadFlag (overwriteProgramStep dist active inactive samplePre point finish)

/-- Explicit `.inl` transition equation for `flaggedLazyProgramHandler`. -/
theorem flaggedLazyProgramHandler_apply_inl [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    (req : Req) (cache : List (Query × Digest)) (log : Log) (b : Bool) :
    flaggedLazyProgramHandler dist active inactive samplePre point finish (.inl req)
        ((cache, log), b) =
      if h : active req = true then
        (samplePre req).bind fun ts =>
          (memoize (fun _ => dist) (point req ts) cache).map fun res =>
            ((finish req ts res.1 log).1, ((res.2, (finish req ts res.1 log).2),
              b || (cache.lookup (point req ts)).isSome))
      else
        (inactive req (Bool.eq_false_iff.mpr h) log).map fun res =>
          (res.1, ((cache, res.2), b)) := by
  dsimp only [flaggedLazyProgramHandler, withBadFlag, lazyProgramStep]
  split_ifs with h <;>
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map, id_eq, Bool.or_false]

/-- Explicit `.inr` transition equation for `flaggedLazyProgramHandler`. -/
theorem flaggedLazyProgramHandler_apply_inr [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    (q : Query) (cache : List (Query × Digest)) (log : Log) (b : Bool) :
    flaggedLazyProgramHandler dist active inactive samplePre point finish (.inr q)
        ((cache, log), b) =
      (memoize (fun _ => dist) q cache).map fun res => (res.1, ((res.2, log), b)) := by
  simp only [flaggedLazyProgramHandler, withBadFlag, lazyProgramStep, PMF.map_comp,
    Function.comp_def, Prod.map, id_eq, Bool.or_false]

private theorem lazyProgramStep_map_fst [BEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    (q : Req ⊕ Query) (st : List (Query × Digest) × Log) :
    (lazyProgramStep dist active inactive samplePre point finish q st).map
        (Prod.map id Prod.fst) =
      lazyProgramHandler dist active inactive samplePre point finish q st := by
  rcases q, st with ⟨req | q, cache, log⟩
  · dsimp only [lazyProgramStep, lazyProgramHandler]
    split_ifs with h
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.map_comp]
      exact congrArg (PMF.bind _) (funext fun _ => (PMF.bind_pure_comp _ _).symm)
    · exact PMF.map_comp _ _ _
  · exact PMF.map_comp _ _ _

private theorem overwriteProgramStep_map_fst [BEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    (q : Req ⊕ Query) (st : List (Query × Digest) × Log) :
    (overwriteProgramStep dist active inactive samplePre point finish q st).map
        (Prod.map id Prod.fst) =
      overwriteProgramHandler dist active inactive samplePre point finish q st := by
  rcases q, st with ⟨req | q, cache, log⟩
  · dsimp only [overwriteProgramStep, overwriteProgramHandler]
    split_ifs with h
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.map_comp]
      exact congrArg (PMF.bind _) (funext fun _ => (PMF.bind_pure_comp _ _).symm)
    · exact PMF.map_comp _ _ _
  · exact PMF.map_comp _ _ _

private theorem lazyProgramStep_agree_overwriteProgramStep [BEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    (q : Req ⊕ Query) (st : List (Query × Digest) × Log)
    (a : (Reply ⊕ₒ fun _ : Query => Digest) q) (st' : List (Query × Digest) × Log) :
    lazyProgramStep dist active inactive samplePre point finish q st (a, (st', false)) =
      overwriteProgramStep dist active inactive samplePre point finish q st (a, (st', false)) := by
  rcases q, st with ⟨req | q, cache, log⟩
  · dsimp only [lazyProgramStep, overwriteProgramStep]
    split_ifs with h
    · simp only [PMF.bind_apply]
      refine tsum_congr fun ts => congrArg (_ * ·) ?_
      cases hlookup : cache.lookup (point req ts) with
      | some c₀ =>
        refine ((PMF.apply_eq_zero_iff ..).mpr fun hx => ?_).trans
          ((PMF.apply_eq_zero_iff ..).mpr fun hx => ?_).symm <;>
        · obtain ⟨_, -, heq⟩ := (PMF.mem_support_map_iff ..).mp hx
          exact absurd (congrArg (·.2.2) heq) (by simp)
      | none =>
        rw [memoize_of_none _ _ _ hlookup]
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
        exact DFunLike.congr_fun (PMF.bind_pure_comp _ dist) _
    · rfl
  · rfl

/-- `flaggedLazyProgramHandler` and `flaggedOverwriteProgramHandler` agree until `FlagBad`. -/
theorem identicalUntilBad_flaggedProgramHandlers [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log) :
    IdenticalUntilBad
      (flaggedLazyProgramHandler dist active inactive samplePre point finish)
      (flaggedOverwriteProgramHandler dist active inactive samplePre point finish)
      FlagBad :=
  OracleComp.identicalUntilBad_withBadFlag _ _ lazyProgramStep_agree_overwriteProgramStep

/-- Dropping `FlagBad` on `flaggedLazyProgramHandler` recovers `lazyProgramHandler`. -/
theorem run_flaggedLazyProgramHandler_map_fst [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    (program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α)
    (st : List (Query × Digest) × Log) (b : Bool) :
    ((interpret (flaggedLazyProgramHandler dist active inactive samplePre point finish)
      program).run (st, b)).map (Prod.map id Prod.fst) =
      (interpret (lazyProgramHandler dist active inactive samplePre point finish) program).run st :=
  run_interpret_withBadFlag_map_fst _ _ lazyProgramStep_map_fst program st b

/-- Dropping `FlagBad` on `flaggedOverwriteProgramHandler` recovers `overwriteProgramHandler`. -/
theorem run_flaggedOverwriteProgramHandler_map_fst [BEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    (program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α)
    (st : List (Query × Digest) × Log) (b : Bool) :
    ((interpret (flaggedOverwriteProgramHandler dist active inactive samplePre point finish)
      program).run (st, b)).map (Prod.map id Prod.fst) =
      (interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run st :=
  run_interpret_withBadFlag_map_fst _ _ overwriteProgramStep_map_fst program st b

private theorem step_bad_flaggedLazyProgramHandler_le [BEq Query] [LawfulBEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    (q : Req ⊕ Query) (st : (List (Query × Digest) × Log) × Bool) (hst : ¬FlagBad st) :
    (flaggedLazyProgramHandler dist active inactive samplePre point finish q st).toOuterMeasure
      {x | FlagBad x.2} ≤
      (Sum.elim (fun _ : Req => 1) (fun _ : Query => 0) q * st.1.1.length : ℕ) * δ := by
  rcases st with ⟨⟨cache, log⟩, b⟩
  obtain rfl := Bool.eq_false_iff.mpr hst
  rcases q with req | q
  · simp only [flaggedLazyProgramHandler, withBadFlag_false, Sum.elim_inl, one_mul, lazyProgramStep]
    split_ifs with h
    · rw [PMF.toOuterMeasure_bind_apply]
      refine (tsum_le_tsum fun ts => mul_le_mul_of_nonneg_left (show _ ≤
          ({ts | (cache.lookup (point req ts)).isSome} : Set _).indicator 1 ts by
        by_cases hts : (cache.lookup (point req ts)).isSome = true
        · rw [Set.indicator_of_mem hts, Pi.one_apply]
          exact PMF.toOuterMeasure_le_one _ _
        · simp [PMF.toOuterMeasure_map_apply, FlagBad, hts]) zero_le).trans ?_
      rw [← PMF.toOuterMeasure_eq_tsum_mul_indicator]
      exact toOuterMeasure_lookup_isSome_le_aux (hminEnt req h) cache
    · simp [PMF.toOuterMeasure_map_apply, FlagBad]
  · simp [flaggedLazyProgramHandler, lazyProgramStep, PMF.toOuterMeasure_map_apply, FlagBad]

private theorem length_cache_flaggedLazyProgramHandler_le [BEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    (q : Req ⊕ Query) (st : (List (Query × Digest) × Log) × Bool)
    (x : ((Reply ⊕ₒ fun _ : Query => Digest) q) × ((List (Query × Digest) × Log) × Bool))
    (hx : x ∈
      (flaggedLazyProgramHandler dist active inactive samplePre point finish q st).support) :
    x.2.1.1.length ≤ st.1.1.length + 1 := by
  rcases st with ⟨⟨cache, log⟩, b⟩
  supp_cases hx [flaggedLazyProgramHandler, withBadFlag] with ⟨⟨_, ⟨_, _⟩, _⟩, hmem, rfl⟩
  rcases q with req | q
  · supp_cases hmem [lazyProgramStep] with
      ⟨_, _, -, _, hm, -, ⟨rfl, -⟩, -⟩ | ⟨_, _, -, -, ⟨rfl, -⟩, -⟩
    · exact length_le_of_mem_support_memoize _ _ cache hm
    · exact Nat.le_succ _
  · supp_cases hmem [lazyProgramStep] with ⟨_, hm, -, ⟨rfl, -⟩, -⟩
    exact length_le_of_mem_support_memoize _ q cache hm

/-- **Sharpened adaptive RO programming collision bound (`OracleComp`)**: for a program making at
most `q_S` `.inl` calls and `q_H` `.inr` random-oracle calls from `(cache, log)`, the probability
that an active `.inl` call hits an already-cached point is at most
`(q_S * cache.length + q_S * q_H + q_S.choose 2) * δ`. -/
theorem toOuterMeasure_bad_flaggedLazyProgramHandler_choose_two_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    ((interpret (flaggedLazyProgramHandler dist active inactive samplePre point finish)
      program).run ((cache, log), false)).toOuterMeasure {x | FlagBad x.2} ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ :=
  OracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := flaggedLazyProgramHandler dist active inactive samplePre point finish)
    (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 1))
    (fun st => st.1.1.length) δ
    (fun q st hst => (step_bad_flaggedLazyProgramHandler_le hminEnt q st hst).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le))
    (fun q st _ x hx _ => by
      cases q <;> simpa using length_cache_flaggedLazyProgramHandler_le _ st x hx)
    hqS hqH Bool.false_ne_true

private theorem choose_two_bound_le_mul (q_S len q_H : ℕ) (δ : ℝ≥0∞) :
    ((q_S * len + q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0∞) * δ ≤
      (q_S * (len + q_S + q_H) : ℕ) * δ := by
  have : q_S.choose 2 ≤ q_S * q_S :=
    Nat.choose_two_right q_S ▸ Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le q_S 1])
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by nlinarith)) zero_le

/-- **Rectangular adaptive RO programming collision bound (`OracleComp`)**: corollary of
`toOuterMeasure_bad_flaggedLazyProgramHandler_choose_two_le` bounding the collision probability from
`(cache, log)` by `(q_S * (cache.length + q_S + q_H)) * δ`. -/
theorem toOuterMeasure_bad_flaggedLazyProgramHandler_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    ((interpret (flaggedLazyProgramHandler dist active inactive samplePre point finish)
      program).run ((cache, log), false)).toOuterMeasure {x | FlagBad x.2} ≤
      (q_S * (cache.length + q_S + q_H) : ℕ) * δ :=
  (toOuterMeasure_bad_flaggedLazyProgramHandler_choose_two_le _ _ _ _ _ _ hminEnt hqS hqH
    cache log).trans (choose_two_bound_le_mul q_S cache.length q_H δ)

private theorem closeTo_run_lazyProgramHandler_overwriteProgramHandler_raw
    [BEq Query]
    {dist : PMF Digest} {active : Req → Bool}
    {inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log)}
    {samplePre : (req : Req) → PMF (Coins req)}
    {point : (req : Req) → Coins req → Query}
    {finish : (req : Req) → Coins req → Digest → Log → Reply req × Log}
    (program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      ((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      (((interpret (flaggedLazyProgramHandler dist active inactive samplePre point finish)
        program).run ((cache, log), false)).toOuterMeasure {x | FlagBad x.2}) := by
  rw [← run_flaggedLazyProgramHandler_map_fst (b := false),
    ← run_flaggedOverwriteProgramHandler_map_fst (b := false)]
  exact ((identicalUntilBad_flaggedProgramHandlers ..).closeTo_run program
    ((cache, log), false)).map (Prod.map id Prod.fst)

/-- **Sharpened adaptive RO programming `CloseTo` hop (`OracleComp`)**: replacing lazy oracle reads
at `point req ts` with fresh overwrites changes the joint `(α × (List (Query × Digest) × Log))`
distribution by at most `(q_S * cache.length + q_S * q_H + q_S.choose 2) * δ`. -/
theorem closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      ((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ) :=
  (closeTo_run_lazyProgramHandler_overwriteProgramHandler_raw program cache log).mono
    (toOuterMeasure_bad_flaggedLazyProgramHandler_choose_two_le _ _ _ _ _ _ hminEnt hqS hqH
      cache log)

/-- **Rectangular adaptive RO programming `CloseTo` hop (`OracleComp`)**: replacing lazy oracle
reads with fresh overwrites from `(cache, log)` changes the joint result-and-state distribution by
at most `(q_S * (cache.length + q_S + q_H)) * δ`. -/
theorem closeTo_run_lazyProgramHandler_overwriteProgramHandler
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      ((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((q_S * (cache.length + q_S + q_H) : ℕ) * δ) :=
  (closeTo_run_lazyProgramHandler_overwriteProgramHandler_raw program cache log).mono
    (toOuterMeasure_bad_flaggedLazyProgramHandler_le _ _ _ _ _ _ hminEnt hqS hqH cache log)

/-- **Total-query adaptive RO programming `CloseTo` hop (`OracleComp`)**: when a program makes at
most `q_S` `.inl` calls and `Q` calls in total (`IsQueryBounded program Q`), lazy and
fresh-overwrite executions from `(cache, log)` are within `(q_S * (cache.length + Q)) * δ`. -/
theorem closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S Q : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hQ : IsQueryBounded program Q)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      ((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log))
      ((q_S * (cache.length + Q) : ℕ) * δ) := by
  refine (closeTo_run_lazyProgramHandler_overwriteProgramHandler_raw program cache log).mono <|
    (OracleComp.toOuterMeasure_bad_le
      (handler := flaggedLazyProgramHandler dist active inactive samplePre point finish)
      (bad := FlagBad) (Sum.elim (fun _ => 1) (fun _ => 0))
      (fun st : (List (Query × Digest) × Log) × Bool => (st.1.1.length : ℝ≥0∞) * δ) δ
      (fun q st hst => by
        simpa only [Nat.cast_mul, mul_assoc] using
          step_bad_flaggedLazyProgramHandler_le hminEnt q st hst)
      (fun q st _ x hx _ => by
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (length_cache_flaggedLazyProgramHandler_le q st x hx))
          (zero_le (a := δ)))
      hQ hqS (s := ((cache, log), false)) Bool.false_ne_true).trans_eq ?_
  simp only [Nat.cast_mul, Nat.cast_add]
  ring

/-- **Sharpened adaptive RO programming `CloseTo` hop (`ProbOracleComp.runWith`)**: lifts
`closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two` to adversaries with private
randomness. -/
theorem closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      (ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) program (cache, log))
      (ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) program (cache, log))
      ((q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ) := by
  rw [← ProbOracleComp.runWith_withBadFlag_map_fst _ _ lazyProgramStep_map_fst _ _ false,
    ← ProbOracleComp.runWith_withBadFlag_map_fst _ _ overwriteProgramStep_map_fst _ _ false]
  exact (((ProbOracleComp.identicalUntilBad_withBadFlag _ _
    lazyProgramStep_agree_overwriteProgramStep).closeTo_run program
      ((cache, log), false)).map (Prod.map id Prod.fst)).mono <|
    ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
      (handler := flaggedLazyProgramHandler dist active inactive samplePre point finish)
      (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun st => st.1.1.length) δ
      (fun q st hst => (step_bad_flaggedLazyProgramHandler_le hminEnt q st hst).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le))
      (fun q st _ x hx _ => by
        cases q <;> simpa using length_cache_flaggedLazyProgramHandler_le _ st x hx)
      hqS hqH Bool.false_ne_true

/-- **Rectangular adaptive RO programming `CloseTo` hop (`ProbOracleComp.runWith`)**: corollary
giving the `(q_S * (cache.length + q_S + q_H)) * δ` bound. -/
theorem closeTo_runWith_lazyProgramHandler_overwriteProgramHandler
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log) :
    CloseTo
      (ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) program (cache, log))
      (ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) program (cache, log))
      ((q_S * (cache.length + q_S + q_H) : ℕ) * δ) :=
  (closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two _ _ _ _ _ _ hminEnt
    hqS hqH cache log).mono (choose_two_bound_le_mul q_S cache.length q_H δ)

end Programming

end Cslib.RandomOracle
