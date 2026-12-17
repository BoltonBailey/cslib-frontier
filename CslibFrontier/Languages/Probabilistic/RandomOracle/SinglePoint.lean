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

/-- The query distribution equal to `PMF.pure key` at `point` and `law` elsewhere. -/
private noncomputable def programmedLaw {Q V : Type} [DecidableEq Q] (law : PMF V)
    (point : Q) (key : V) (z : Q) : PMF V :=
  if z = point then PMF.pure key else law

/-- Record `key` at `point` unless the cache already assigns a value to `point`. -/
private def programCache {Q V : Type} [DecidableEq Q] (point : Q) (key : V)
    (cache : Cache (fun _ : Q => V)) : Cache (fun _ : Q => V) :=
  if cache point = none then Function.update cache point (some key) else cache

private theorem programCache_step {Q V : Type} [DecidableEq Q] (law : PMF V) (point : Q)
    (key : V) (q : Q) (s : Cache (fun _ : Q => V)) :
    (answer (programmedLaw law point key) q s).map
        (fun (a, s') => (a, programCache point key s')) =
      answer (fun _ => law) q (programCache point key s) := by
  by_cases hs : s point = none
  · rw [show programCache point key s = Function.update s point (some key) from by
      simp only [programCache, hs, ↓reduceIte]]
    by_cases hq : q = point
    · subst hq
      rw [answer_of_none _ s q hs, answer_of_some (fun _ => law) _ q key
        (by simp only [Function.update_self])]
      simp only [programmedLaw, ↓reduceIte, programCache, Function.update_self, PMF.pure_map,
        reduceCtorEq]
    · cases hsq : s q with
      | some v =>
        rw [answer_of_some _ s q v hsq,
          answer_of_some (fun _ => law) _ q v (by rwa [Function.update_of_ne hq]), PMF.pure_map]
        simp only [programCache, hs, ↓reduceIte]
      | none =>
        rw [answer_of_none _ s q hsq,
          answer_of_none (fun _ => law) _ q (by rwa [Function.update_of_ne hq]), PMF.map_comp]
        simp only [programmedLaw, hq, ↓reduceIte]
        exact congrArg _ (funext fun v => by
          simp only [Function.comp_def, programCache, Function.update_of_ne (Ne.symm hq), hs,
            ↓reduceIte, Function.update_comm hq])
  · have hans : answer (programmedLaw law point key) q s = answer (fun _ => law) q s := by
      by_cases hq : q = point
      · subst hq
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hs
        rw [answer_of_some _ _ _ v hv, answer_of_some _ _ _ v hv]
      · simp only [answer, programmedLaw, ite_eq_right hq]
    rw [hans, show programCache point key s = s from by simp only [programCache, hs, ↓reduceIte]]
    exact (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
      simp only [Function.comp_def, programCache, (answer_support hr).2 point hs, ↓reduceIte,
        id_eq]).trans (PMF.map_id _)

private theorem identicalUntilBad_programmedLaw {Q V : Type} [DecidableEq Q] (law : PMF V)
    (point : Q) (key : V) :
    IdenticalUntilBad (answer (programmedLaw law point key)) (answer fun _ => law)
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
    · simp only [answer, programmedLaw, ite_eq_right hq]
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
    (programCache_step law point key) program fun _ => none
  rw [show programCache point key (fun _ => none) =
    Function.update (fun _ => none) point (some key) from by
    simp only [programCache, ↓reduceIte]] at hrep
  exact programmed_bounds_of_identicalUntilBad program point key a hrep
    (identicalUntilBad_programmedLaw law point key)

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
    (answer (programmedLaw law point key)) (answer fun _ => law) (programCache point key)
    (programCache_step law point key) program (fun _ => none)
  rw [show programCache point key (fun _ => none) =
    Function.update (fun _ => none) point (some key) from by
    simp only [programCache, ↓reduceIte]] at hrep
  exact programmed_bounds_of_identicalUntilBad program point key a hrep
    (identicalUntilBad_programmedLaw law point key).probOracleComp

end Cslib.RandomOracle
