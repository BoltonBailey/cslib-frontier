/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-point lazy random-oracle programming

Programming one point `point ↦ key` into the distribution passed to `Cslib.RandomOracle.answer`
differs from starting with `Function.update (fun _ => none) point (some key)` only in whether
the random oracle is ever evaluated at `point`. This module provides the shared concrete
`toOuterMeasure` difference bounds for deterministic-oracle (`programmed_bounds`) and
private-randomness (`programmed_bounds_prob`) programs.

## Main results

* `Cslib.RandomOracle.runWith_answer_update_map_fst`: pre-seeding an unassigned point in the cache
  of `RandomOracle.answer dist` yields the same output distribution as lazily programming that point
  in `dist`.
* `Cslib.RandomOracle.runWith_answer_between_eq_prepopulated`: pre-populating a single point
  upfront before a two-stage `ProbOracleComp` run yields the same distribution as sampling it
  between stages.
* `Cslib.RandomOracle.programmed_bounds`: concrete single-point programming bound for
  `OracleComp` under `RandomOracle.answer`.
* `Cslib.RandomOracle.programmed_bounds_prob`: concrete single-point programming bound for
  `ProbOracleComp` under `RandomOracle.answer`.
-/

public section

namespace Cslib.RandomOracle

open Probability OracleComp

private theorem answer_support {Q V : Type} [DecidableEq Q] {law : Q → PMF V} {q : Q}
    {s : Cache (fun _ : Q => V)} {r : V × Cache (fun _ : Q => V)}
    (hr : r ∈ (answer law q s).support) :
    r.2 q = some r.1 ∧ ∀ z, s z ≠ none → r.2 z ≠ none := by
  cases hs : s q with
  | some v =>
    rw [answer_of_some law s q v hs, PMF.mem_support_pure_iff] at hr
    exact hr ▸ ⟨hs, fun _ hz => hz⟩
  | none =>
    rw [answer_of_none law s q hs, PMF.support_map] at hr
    obtain ⟨v, -, rfl⟩ := hr
    refine ⟨by simp only [Function.update_self], fun z hz => ?_⟩
    rcases eq_or_ne z q with rfl | hzq
    · simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    · simpa only [ne_eq, Function.update_of_ne hzq] using hz

/-- Record `key` at `point` unless the cache already assigns a value to `point`. -/
private def programCache {Q V : Type} [DecidableEq Q] (point : Q) (key : V)
    (cache : Cache (fun _ : Q => V)) : Cache (fun _ : Q => V) :=
  if cache point = none then Function.update cache point (some key) else cache

private theorem programCache_step {Q V : Type} [DecidableEq Q] (dist : Q → PMF V) (point : Q)
    (key : V) (q : Q) (s : Cache (fun _ : Q => V)) :
    (answer (Function.update dist point (PMF.pure key)) q s).map
        (fun (a, s') => (a, programCache point key s')) =
      answer dist q (programCache point key s) := by
  by_cases hs : s point = none
  · rw [show programCache point key s = Function.update s point (some key) from by
      simp only [programCache, hs, ↓reduceIte]]
    by_cases hq : q = point
    · subst hq
      rw [answer_of_none _ s q hs, answer_of_some dist _ q key
        (by simp only [Function.update_self])]
      simp only [Function.update_self, programCache, PMF.pure_map, reduceCtorEq, ↓reduceIte]
    · have hsq' : Function.update s point (some key) q = s q := Function.update_of_ne hq _ _
      cases hsq : s q with
      | some v =>
        rw [answer_of_some _ s q v hsq, answer_of_some dist _ q v (hsq'.trans hsq), PMF.pure_map]
        simp only [programCache, hs, ↓reduceIte]
      | none =>
        rw [answer_of_none _ s q hsq, answer_of_none dist _ q (hsq'.trans hsq), PMF.map_comp,
          Function.update_of_ne hq]
        exact congrArg _ (funext fun v => by
          simp only [Function.comp_def, programCache, Function.update_of_ne (Ne.symm hq), hs,
            ↓reduceIte, Function.update_comm hq])
  · have hans : answer (Function.update dist point (PMF.pure key)) q s = answer dist q s := by
      by_cases hq : q = point
      · subst hq
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hs
        rw [answer_of_some _ _ _ v hv, answer_of_some _ _ _ v hv]
      · simp only [answer, Function.update_of_ne hq]
    rw [hans, show programCache point key s = s from by simp only [programCache, hs, ↓reduceIte]]
    exact (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
      simp only [Function.comp_def, programCache, (answer_support hr).2 point hs, ↓reduceIte,
        id_eq]).trans (PMF.map_id _)

private theorem identicalUntilBad_programmedLaw {Q V : Type} [DecidableEq Q] (dist : Q → PMF V)
    (point : Q) (key : V) :
    IdenticalUntilBad (answer (Function.update dist point (PMF.pure key))) (answer dist)
      (fun s => s point ≠ none) where
  agree q s _ a s' hs' := by
    by_cases hq : q = point
    · subst hq
      have hzero (law' : Q → PMF V) : answer law' q s (a, s') = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h =>
          hs' (by
            have hsq : s' q = some a := (answer_support h).1
            rw [hsq]
            exact Option.some_ne_none a)
      rw [hzero, hzero]
    · simp only [answer, Function.update_of_ne hq]
  absorb_first _ _ hs _ hr := (answer_support hr).2 _ hs
  absorb_second _ _ hs _ hr := (answer_support hr).2 _ hs

private theorem programmed_bounds_of_identicalUntilBad {ι Q V α : Type} [DecidableEq Q]
    {spec : ι → Type}
    {first second : (i : ι) → StateT (Cache (fun _ : Q => V)) PMF (spec i)}
    (program : OracleComp spec α) (point : Q) (key : V) (a : α)
    (hrep : ((interpret first program).run fun _ => none).map
        (fun (x, s') => (x, programCache point key s')) =
      (interpret second program).run (Function.update (fun _ => none) point (some key)))
    (hU : IdenticalUntilBad first second (fun s => s point ≠ none)) :
    let bad := ((interpret second program).run fun _ => none).toOuterMeasure
      {r | r.2 point ≠ none}
    let real := ((interpret second program).run
      (Function.update (fun _ => none) point (some key))).map Prod.fst
    let ideal := ((interpret second program).run fun _ => none).map Prod.fst
    real a ≤ ideal a + bad ∧ ideal a ≤ real a + bad := by
  intro bad real ideal
  have hreal : real = ((interpret first program).run fun _ => none).map Prod.fst := by
    simp only [real, ← hrep, PMF.map_comp]
    rfl
  refine ⟨?_, hreal ▸ hU.symm.bind_apply_le program (fun _ => none) (PMF.pure ∘ Prod.fst) a⟩
  rw [hreal]
  dsimp only [bad]
  rw [← hU.bad_eq program (fun _ => none)]
  exact hU.bind_apply_le program (fun _ => none) (PMF.pure ∘ Prod.fst) a

/-- For a `ProbOracleComp` program starting from a cache `c` unassigned at `point`, pre-seeding
`c` with `point ↦ some key` under `RandomOracle.answer dist` yields the same output distribution
as lazily programming `point ↦ PMF.pure key` in `dist`. -/
theorem runWith_answer_update_map_fst {Q V α : Type} [DecidableEq Q] (dist : Q → PMF V)
    (program : ProbOracleComp (fun _ : Q => V) α) (point : Q) (key : V)
    (c : Cache (fun _ : Q => V)) (hc : c point = none) :
    (ProbOracleComp.runWith (answer dist) program
      (Function.update c point (some key))).map Prod.fst =
    (ProbOracleComp.runWith (answer (Function.update dist point (PMF.pure key)))
      program c).map Prod.fst := by
  have hrep := ProbOracleComp.run_interpret_map_state
    (answer (Function.update dist point (PMF.pure key))) (answer dist)
    (programCache point key) (programCache_step dist point key) program c
  simp only [← ProbOracleComp.runWith_eq_run_interpret, programCache, hc, ↓reduceIte] at hrep
  rw [← hrep, PMF.map_comp]
  rfl

/-- For an `OracleComp` program, pre-populating `point ↦ key` in `RandomOracle.answer` changes
the probability of returning `a` by at most the probability that an unprogrammed run queries
`point`. -/
theorem programmed_bounds {Q V α : Type} [DecidableEq Q] (law : PMF V)
    (program : OracleComp (fun _ : Q => V) α) (point : Q) (key : V) (a : α) :
    let bad := ((interpret (answer fun _ => law) program).run
      fun _ => none).toOuterMeasure {r | r.2 point ≠ none}
    let real := ((interpret (answer fun _ => law) program).run
      (Function.update (fun _ => none) point (some key))).map Prod.fst
    let ideal := ((interpret (answer fun _ => law) program).run
      fun _ => none).map Prod.fst
    real a ≤ ideal a + bad ∧ ideal a ≤ real a + bad := by
  have hrep := run_interpret_map_state _ _ (programCache point key)
    (programCache_step (fun _ => law) point key) program fun _ => none
  rw [show programCache point key (fun _ => none) =
    Function.update (fun _ => none) point (some key) from by
    simp only [programCache, ↓reduceIte]] at hrep
  exact programmed_bounds_of_identicalUntilBad program point key a hrep
    (identicalUntilBad_programmedLaw (fun _ => law) point key)

/-- For a `ProbOracleComp` program, pre-populating `point ↦ key` in `RandomOracle.answer` changes
the probability of returning `a` by at most the probability that an unprogrammed run queries
`point`. -/
theorem programmed_bounds_prob {Q V α : Type} [DecidableEq Q] (law : PMF V)
    (program : ProbOracleComp (fun _ : Q => V) α) (point : Q) (key : V) (a : α) :
    let bad := (ProbOracleComp.runWith (answer fun _ => law) program
      fun _ => none).toOuterMeasure {r | r.2 point ≠ none}
    let real := (ProbOracleComp.runWith (answer fun _ => law) program
      (Function.update (fun _ => none) point (some key))).map Prod.fst
    let ideal := (ProbOracleComp.runWith (answer fun _ => law) program
      fun _ => none).map Prod.fst
    real a ≤ ideal a + bad ∧ ideal a ≤ real a + bad := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  have hrep := ProbOracleComp.run_interpret_map_state
    (answer (Function.update (fun _ => law) point (PMF.pure key))) (answer fun _ => law)
    (programCache point key) (programCache_step (fun _ => law) point key) program (fun _ => none)
  rw [show programCache point key (fun _ => none) =
    Function.update (fun _ => none) point (some key) from by
    simp only [programCache, ↓reduceIte]] at hrep
  exact programmed_bounds_of_identicalUntilBad program point key a hrep
    (identicalUntilBad_programmedLaw (fun _ => law) point key).probOracleComp

/-- Pre-populating `qStar` from `law` before running `p1` and then `p2` yields the same output
distribution as evaluating `answer (fun _ => law) qStar` between `p1` and `p2`. -/
theorem runWith_answer_between_eq_prepopulated {Q V α β : Type} [DecidableEq Q]
    (law : PMF V) (qStar : Q) (p1 : ProbOracleComp (fun _ : Q => V) α)
    (p2 : α → V → ProbOracleComp (fun _ : Q => V) β) :
    ((ProbOracleComp.runWith (answer fun _ => law) p1 (fun _ => none)).bind
      fun (st, c₁) => (answer (fun _ => law) qStar c₁).bind fun (kStar, c₂) =>
        (ProbOracleComp.runWith (answer fun _ => law) (p2 st kStar) c₂).map Prod.fst) =
    law.bind fun kStar =>
      (ProbOracleComp.runWith (answer fun _ => law) (p1 >>= fun st => p2 st kStar)
        (Function.update (fun _ => none) qStar (some kStar))).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_simulation
    (answer fun _ => law)
    (fun q (st : V × Cache (fun _ : Q => V)) =>
      (answer (fun _ => law) q st.2).map fun (v, c') => (v, (st.1, c')))
    (fun c => answer (fun _ => law) qStar c)
    (fun q c => by
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun ((v, kStar), c') => (v, (kStar, c')))
          (answer_comm (fun _ => law) q qStar c))
    p1 (fun _ => none)
  have hRhs : ∀ kStar,
      (ProbOracleComp.runWith
          (fun q (st : V × Cache (fun _ : Q => V)) =>
            (answer (fun _ => law) q st.2).map fun (v, c') => (v, (st.1, c')))
          p1 (kStar, Function.update (fun _ => none) qStar (some kStar))) =
        (ProbOracleComp.runWith (answer fun _ => law) p1
          (Function.update (fun _ => none) qStar (some kStar))).map
          fun (st, c') => (st, (kStar, c')) := fun kStar =>
    (ProbOracleComp.runWith_map_state (answer fun _ => law)
      (fun q (st : V × Cache (fun _ : Q => V)) =>
        (answer (fun _ => law) q st.2).map fun (v, c') => (v, (st.1, c')))
      (fun c => (kStar, c)) (fun q c => by simp)
      p1 (Function.update (fun _ => none) qStar (some kStar))).symm
  have hinit : answer (fun _ => law) qStar (fun _ => none) =
      law.map fun kStar => (kStar, Function.update (fun _ => none) qStar (some kStar)) := rfl
  rw [hinit, PMF.bind_map] at hsim
  have hbind := congrArg (fun μ => μ.bind fun (st, kStar, c₂) =>
    (ProbOracleComp.runWith (answer fun _ => law) (p2 st kStar) c₂).map Prod.fst) hsim
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def, hRhs,
    ProbOracleComp.runWith_bind, PMF.map_bind] using hbind

end Cslib.RandomOracle
