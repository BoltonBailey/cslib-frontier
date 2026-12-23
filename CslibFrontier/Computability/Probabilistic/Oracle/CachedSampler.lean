/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Guarded association-list sampler caches for function-oracle simulations

Runs a single-channel `FunctionOracleComp` against an association-list cache (`memoize`) that draws
independent replies from a word sampler on valid queries (`valid query = true`) and answers invalid
queries with `[]` without modifying the cache.

## Main definitions

* `Cslib.Probability.cachedSamplerOracle`: closed stateful function-oracle handler memoizing a
  `ProbComp (List Bool)` sampler on valid queries and returning `[]` on invalid queries.
* `Cslib.Probability.cachedDistOracle`: distribution-level (`PMF`) counterpart of
  `cachedSamplerOracle`.

## Main results

* `Cslib.Probability.eval_cachedSamplerOracle`: `ProbComp.eval` identifies `cachedSamplerOracle`
  with `cachedDistOracle`.
* `Cslib.Probability.cachedSamplerOracle_cache_of_mem_support`,
  `Cslib.Probability.cachedSamplerOracle_support`: per-call cache characterization (hit/invalid
  retention or fresh-query prepend), length growth (`≤ +1`), and key-validity preservation.
* `Cslib.Probability.length_le_of_mem_runState_cachedSamplerOracle`: the final cache length is
  bounded by the query budget for a run from an empty cache.
* `Cslib.Probability.valid_of_mem_runState_cachedSamplerOracle`: every key stored in the final
  cache of a run from `[]` satisfies `valid`.
* `Cslib.Probability.isPPTOn_cachedSamplerOracle`,
  `Cslib.Probability.isPPTOn_runState_cachedSamplerOracle_from`,
  `Cslib.Probability.isPPTOn_runState_cachedSamplerOracle`: per-call (`@[fun_prop]`) and whole-run
  uniform strict-PPT certificates for `cachedSamplerOracle` (from arbitrary or empty initial cache).
* `Cslib.Probability.closeTo_cachedDistOracle`: per-call statistical distance preservation for
  `cachedDistOracle`.
-/

public section

open Cslib Turing.MultiTapeTM
open scoped ENNReal

namespace Cslib.Probability

/-- Memoize independent draws from `sampleReply` on valid word queries, rejecting malformed words
with `[]` without modifying the cache. -/
@[expose] noncomputable def cachedSamplerOracle (valid : List Bool → Bool)
    (sampleReply : ProbComp (List Bool)) (query : List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) := fun cache =>
  if valid query then memoize (fun _ => sampleReply) query cache
  else pure ([], cache)

/-- Guards that agree on every reachable request give the same run with the shared sampler. -/
theorem runState_cachedSamplerOracle_congr {α : Type} {A : FunctionOracleComp Unit α}
    {valid valid' : List Bool → Bool} (sampleReply : ProbComp (List Bool))
    (h : A.QueriesSatisfy (fun q => valid q.2 = valid' q.2)) :
    A.runState (fun q => cachedSamplerOracle valid sampleReply q.2) =
      A.runState (fun q => cachedSamplerOracle valid' sampleReply q.2) := by
  simp only [ProbOracleComp.runState]
  refine OracleComp.QueriesSatisfy.interpret_congr h fun q hq => ?_
  cases q with
  | inl _ => rfl
  | inr request =>
    change valid request.2 = valid' request.2 at hq
    simp only [OracleComp.sumHandler]
    funext cache
    simp [cachedSamplerOracle, hq]

/-- Distribution-level (`PMF`) counterpart of `cachedSamplerOracle`. -/
@[expose] noncomputable def cachedDistOracle (valid : List Bool → Bool) (dist : PMF (List Bool))
    (query : List Bool) : StateT (List (List Bool × List Bool)) PMF (List Bool) := fun cache =>
  if valid query then memoize (fun _ => dist) query cache
  else PMF.pure ([], cache)

/-- Evaluating `cachedSamplerOracle` yields `cachedDistOracle` on `ProbComp.eval sampleReply`. -/
theorem eval_cachedSamplerOracle (valid : List Bool → Bool)
    (sampleReply : ProbComp (List Bool)) (q : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp.eval (cachedSamplerOracle valid sampleReply q cache) =
      cachedDistOracle valid (ProbComp.eval sampleReply) q cache := by
  by_cases hv : valid q = true <;>
    simp [cachedSamplerOracle, cachedDistOracle, hv, ProbComp.eval_memoize, ProbComp.eval_pure]

/-- A call to `cachedSamplerOracle` either leaves the cache untouched or prepends the reply to a
fresh valid query. -/
theorem cachedSamplerOracle_cache_of_mem_support {valid : List Bool → Bool}
    {sampleReply : ProbComp (List Bool)} {query : List Bool}
    {cache : List (List Bool × List Bool)} {result : List Bool × List (List Bool × List Bool)}
    (hresult : result ∈
      (ProbComp.eval (cachedSamplerOracle valid sampleReply query cache)).support) :
    result.2 = cache ∨
      valid query = true ∧ cache.lookup query = none ∧ result.2 = (query, result.1) :: cache := by
  by_cases hvalid : valid query = true
  · simp only [cachedSamplerOracle, ite_eq_left hvalid, ProbComp.eval_memoize] at hresult
    exact ((RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult).imp And.right
      fun ⟨hfresh, _, hnew⟩ => ⟨hvalid, hfresh, hnew⟩
  · simp only [cachedSamplerOracle, ite_eq_right hvalid, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hresult
    exact Or.inl (congrArg Prod.snd hresult)

/-- A call to `cachedSamplerOracle` adds at most one entry and preserves validity of cached keys. -/
theorem cachedSamplerOracle_support {valid : List Bool → Bool}
    {sampleReply : ProbComp (List Bool)} {q : List Bool}
    {cache : List (List Bool × List Bool)} {res : List Bool × List (List Bool × List Bool)}
    (hres : res ∈ (ProbComp.eval (cachedSamplerOracle valid sampleReply q cache)).support) :
    res.2.length ≤ cache.length + 1 ∧
      ((∀ entry ∈ cache, valid entry.1 = true) → ∀ entry ∈ res.2, valid entry.1 = true) := by
  rcases cachedSamplerOracle_cache_of_mem_support hres with hsame | ⟨hvalid, _, hnext⟩
  · exact hsame ▸ ⟨Nat.le_succ _, id⟩
  · exact hnext ▸ ⟨by simp, fun hcache _ h => (List.mem_cons.mp h).elim (· ▸ hvalid) (hcache _)⟩

/-- Starting with an empty cache, a supported run against `cachedSamplerOracle` records at most
as many entries as the program's query budget. -/
theorem length_le_of_mem_runState_cachedSamplerOracle {α : Type}
    {valid : List Bool → Bool} {sampleReply : ProbComp (List Bool)}
    {program : FunctionOracleComp Unit α} {Q : ℕ} (hQ : program.IsQueryBounded Q)
    {result : α × List (List Bool × List Bool)}
    (hresult : result ∈ (ProbComp.eval ((program.runState fun req =>
      cachedSamplerOracle valid sampleReply req.2).run [])).support) :
    result.2.length ≤ Q := by
  simpa only [List.length_nil, Nat.zero_add] using
    ProbOracleComp.measure_runState_le (cost := fun _ => 1) hQ
      (fun req => cachedSamplerOracle valid sampleReply req.2) List.length
      (fun _ _ _ hreply => (cachedSamplerOracle_support hreply).1) [] result hresult

/-- Every key recorded in the final cache of a `runState` execution against `cachedSamplerOracle`
from `[]` satisfies `valid`. -/
theorem valid_of_mem_runState_cachedSamplerOracle {α : Type}
    (valid : List Bool → Bool) (sampleReply : ProbComp (List Bool))
    (P : FunctionOracleComp Unit α) {res : α × List (List Bool × List Bool)}
    (hres : res ∈ (ProbComp.eval
      ((P.runState fun req => cachedSamplerOracle valid sampleReply req.2).run [])).support) :
    ∀ entry ∈ res.2, valid entry.1 = true := by
  rw [ProbOracleComp.eval_runState] at hres
  exact ProbOracleComp.runWith_invariant
    (State := List (List Bool × List Bool))
    (fun (req : Unit × List Bool) (cache : List (List Bool × List Bool)) =>
      ProbComp.eval (cachedSamplerOracle valid sampleReply req.2 cache))
    (fun cache => ∀ entry ∈ cache, valid entry.1 = true)
    (fun _ cache hcache _ _ hstep => (cachedSamplerOracle_support hstep).2 hcache)
    P [] (by simp) res.1 res.2 hres

/-- Each call to `cachedSamplerOracle` charges the validity test, sampling, query and complete
input/output cache. -/
@[fun_prop]
theorem isPPTOn_cachedSamplerOracle {α : Type} {input : α ↪ List Bool}
    {valid : α → List Bool → Bool} {sampleReply : α → ProbComp (List Bool)}
    {query : α → List Bool} {cache : α → List (List Bool × List Bool)}
    (hvalid : ComputableInPolyTime (fun a => valid a (query a)) input encBool)
    (hsample : IsPPTOn input encBits sampleReply)
    (hquery : ComputableInPolyTime query input encBits)
    (hcache : ComputableInPolyTime cache input (encMemoCache encBits encBits)) :
    IsPPTOn input (encProd encBits (encMemoCache encBits encBits))
      (fun a => cachedSamplerOracle (valid a) (sampleReply a) (query a) (cache a)) := by
  unfold cachedSamplerOracle
  exact IsPPTOn.cond hvalid
    (IsPPTOn.memoize (compute := fun a _ => sampleReply a) hsample hquery hcache)
    (((ComputableInPolyTime.const ([] : List Bool)).prod hcache).isPPTOn)

/-- Running a strict oracle-PPT word program against `cachedSamplerOracle` from an arbitrary
polynomial-time initial cache is uniform strict PPT when `prepare`, `valid`, and `initial` are
computable in polynomial time and `sampleReply` is uniform strict PPT. -/
theorem isPPTOn_runState_cachedSamplerOracle_from {Caller α β : Type}
    {input : Caller ↪ List Bool} {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α}
    {valid : Caller → List Bool → Bool} {sampleReply : Caller → ProbComp (List Bool)}
    {initial : Caller → List (List Bool × List Bool)}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hvalid : ComputableInPolyTime (fun p : Caller × List Bool => valid p.1 p.2)
      (encProd input encBits) encBool)
    (hsample : IsPPTOn input encBits sampleReply)
    (hinitial : ComputableInPolyTime initial input (encMemoCache encBits encBits)) :
    IsPPTOn input (encProd output (encMemoCache encBits encBits)) (fun a =>
      ((program (prepare a)).runState fun req =>
        cachedSamplerOracle (valid a) (sampleReply a) req.2).run (initial a)) := by
  obtain ⟨cS, dS, hlenS⟩ := hsample.length_le
  refine hprogram.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (entryBound := fun a query => 2 * query.length + cS * ((input a).length + 1) ^ dS + 1)
    hprepare ?_ hinitial (by growth_poly) ?_
  · exact isPPTOn_cachedSamplerOracle
      (valid := fun p : Caller × (Unit × List Bool) × List (List Bool × List Bool) => valid p.1)
      (sampleReply := fun p => sampleReply p.1)
      (hvalid.comp (by polytime : ComputableInPolyTime
        (fun p : Caller × (Unit × List Bool) × List (List Bool × List Bool) => (p.1, p.2.1.2))
        _ _))
      (hsample.preprocess (prepare := Prod.fst) (by polytime)) (by polytime) (by polytime)
  · intro a request cache result hresult
    by_cases hquery : valid a request.2 = true
    · simp only [cachedSamplerOracle, ite_eq_left hquery, ProbComp.eval_memoize] at hresult
      rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with
        ⟨_, heq⟩ | ⟨_, hval, heq⟩
      · exact Or.inl heq
      · have hlen := hlenS a result.1 hval
        exact Or.inr ⟨(request.2, result.1), heq, by enc_len at hlen ⊢⟩
    · simp only [cachedSamplerOracle, ite_eq_right hquery, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hresult
      exact Or.inl (congrArg Prod.snd hresult)

/-- Running a strict oracle-PPT word program against `cachedSamplerOracle` from `[]` is uniform
strict PPT when `prepare` and `valid` are computable in polynomial time and `sampleReply` is
uniform strict PPT. -/
theorem isPPTOn_runState_cachedSamplerOracle {Caller α β : Type}
    {input : Caller ↪ List Bool} {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α}
    {valid : Caller → List Bool → Bool} {sampleReply : Caller → ProbComp (List Bool)}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hvalid : ComputableInPolyTime (fun p : Caller × List Bool => valid p.1 p.2)
      (encProd input encBits) encBool)
    (hsample : IsPPTOn input encBits sampleReply) :
    IsPPTOn input (encProd output (encMemoCache encBits encBits)) (fun a =>
      ((program (prepare a)).runState fun req =>
        cachedSamplerOracle (valid a) (sampleReply a) req.2).run []) :=
  isPPTOn_runState_cachedSamplerOracle_from hprogram hprepare hvalid hsample (.const [])

/-- If `CloseTo μ ν ε`, one call to `cachedDistOracle` preserves `CloseTo` with error `ε`. -/
theorem closeTo_cachedDistOracle (valid : List Bool → Bool) {μ ν : PMF (List Bool)}
    {ε : ℝ≥0∞} (hclose : CloseTo μ ν ε) (q : List Bool) (cache : List (List Bool × List Bool)) :
    CloseTo (cachedDistOracle valid μ q cache) (cachedDistOracle valid ν q cache) ε := by
  unfold cachedDistOracle Cslib.memoize
  split_ifs with hv
  · cases cache.lookup q
    · exact hclose.map fun v => (v, (q, v) :: cache)
    · exact (CloseTo.refl _).mono zero_le
  · exact (CloseTo.refl _).mono zero_le

end Cslib.Probability
