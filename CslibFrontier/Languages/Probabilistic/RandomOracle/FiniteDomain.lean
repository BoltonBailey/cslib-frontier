/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Finite-domain lazy-to-eager random-oracle equivalence

Any `OracleComp` over a finite digest type reaches only finitely many query points across all
execution paths (`OracleComp.queryFinset`, `OracleComp.queriesSatisfy_queryFinset`). Restricting
the program to any finite superset `dom : Finset Query` and applying
`RandomOracle.interpret_eq_memoize_map` along the subtype inclusion `dom ↪ Query` equates running
the program against the list-memoized lazy uniform random oracle (`Cslib.memoize`) with drawing a
single uniform function `f : dom → Digest` eagerly and running `OracleComp.evalPure`
(`RandomOracle.map_fst_runWith_memoize_eq_uniform_fun`).

## Main definitions

* `Cslib.OracleComp.queryFinset`: finite set of all oracle queries reachable by an `OracleComp`
  over a finite digest type.

## Main results

* `Cslib.OracleComp.queriesSatisfy_queryFinset`: every query made by `prog` belongs to
  `queryFinset prog`.
* `Cslib.RandomOracle.map_fst_runWith_memoize_eq_uniform_fun`: lazy memoized uniform random-oracle
  evaluation on an empty cache equals eager uniform function sampling on any finite domain covering
  the program's queries.
* `Cslib.RandomOracle.bind_map_fst_runWith_memoize_eq_uniform_fun`: dependent-bind version lifting
  `map_fst_runWith_memoize_eq_uniform_fun` across a distribution `μ : PMF S` and swapping the eager
  uniform random-oracle draw outside `μ`.
-/

public section

namespace Cslib

namespace OracleComp

/-- Finite set of all oracle queries reachable by an `OracleComp` over a finite digest type. -/
@[expose] def queryFinset {Query Digest α : Type} [DecidableEq Query] [Fintype Digest] :
    OracleComp (fun _ : Query => Digest) α → Finset Query
  | .pure _ => ∅
  | .liftBind q cont => insert q (Finset.univ.biUnion fun d => queryFinset (cont d))

/-- Every query made by `prog` belongs to `queryFinset prog`. -/
theorem queriesSatisfy_queryFinset {Query Digest α : Type} [DecidableEq Query] [Fintype Digest] :
    ∀ prog : OracleComp (fun _ : Query => Digest) α, prog.QueriesSatisfy (· ∈ queryFinset prog)
  | .pure a => QueriesSatisfy.pure a
  | .liftBind _ cont =>
    QueriesSatisfy.liftBind_iff.mpr
      ⟨Finset.mem_insert_self _ _, fun d =>
        (queriesSatisfy_queryFinset (cont d)).mono fun _ hx =>
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, hx⟩)⟩

end OracleComp

namespace RandomOracle

open OracleComp Probability

private def restrictQueries {Query Digest α : Type} (dom : Finset Query) :
    (prog : OracleComp (fun _ : Query => Digest) α) →
    prog.QueriesSatisfy (· ∈ dom) →
    OracleComp (fun _ : dom => Digest) α
  | .pure a, _ => .pure a
  | .liftBind q cont, hdom =>
    let h := QueriesSatisfy.liftBind_iff.mp hdom
    .liftBind ⟨q, h.1⟩ fun d => restrictQueries dom (cont d) (h.2 d)

private theorem interpret_memoize_restrictQueries {Query Digest α : Type}
    [BEq Query] (dom : Finset Query) (dist : Query → PMF Digest)
    (prog : OracleComp (fun _ : Query => Digest) α) (hdom : prog.QueriesSatisfy (· ∈ dom)) :
    OracleComp.interpret (fun k : dom => memoize dist k.val) (restrictQueries dom prog hdom) =
      OracleComp.interpret (memoize dist) prog := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    have h := QueriesSatisfy.liftBind_iff.mp hdom
    change OracleComp.interpret _
      (OracleComp.query (spec := fun _ : dom => Digest) ⟨q, h.1⟩ >>= _) =
      OracleComp.interpret _ (OracleComp.query (spec := fun _ : Query => Digest) q >>= cont)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact congrArg (Bind.bind _) (funext fun d => ih d (h.2 d))

private theorem interpret_pure_restrictQueries {Query Digest α : Type} [DecidableEq Query]
    (dom : Finset Query) (f : dom → Digest) (default : Digest)
    (prog : OracleComp (fun _ : Query => Digest) α) (hdom : prog.QueriesSatisfy (· ∈ dom)) :
    OracleComp.interpret (fun k : dom => PMF.pure (f k)) (restrictQueries dom prog hdom) =
      PMF.pure (evalPure (fun q => if hq : q ∈ dom then f ⟨q, hq⟩ else default) prog) := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    have h := QueriesSatisfy.liftBind_iff.mp hdom
    change OracleComp.interpret _
      (OracleComp.query (spec := fun _ : dom => Digest) ⟨q, h.1⟩ >>= _) =
      PMF.pure (evalPure _ (OracleComp.query (spec := fun _ : Query => Digest) q >>= cont))
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, evalPure_bind, evalPure_query,
      h.1, ↓reduceDIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact ih (f ⟨q, h.1⟩) (h.2 (f ⟨q, h.1⟩))

/-- **Finite-domain lazy-to-eager random-oracle equivalence**: running `prog` against the
list-memoized lazy uniform random oracle from an empty cache produces the same output distribution
as drawing a uniform function `f : dom → Digest` eagerly and running `OracleComp.evalPure`,
provided every query of `prog` lies in `dom`. -/
theorem map_fst_runWith_memoize_eq_uniform_fun {Query Digest α : Type}
    [DecidableEq Query] [BEq Query] [LawfulBEq Query] [Fintype Digest] [Nonempty Digest]
    (dom : Finset Query) (prog : OracleComp (fun _ : Query => Digest) α)
    (hdom : prog.QueriesSatisfy (· ∈ dom)) (default : Digest) :
    (OracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype Digest) prog []).map
        Prod.fst =
      (PMF.uniformOfFintype (dom → Digest)).map fun f =>
        evalPure (fun q => if hq : q ∈ dom then f ⟨q, hq⟩ else default) prog := by
  have h := interpret_eq_memoize_map
    (Function.Embedding.subtype (· ∈ dom)) id
    (fun _ : dom => PMF.uniformOfFintype Digest)
    (fun _ : Query => PMF.uniformOfFintype Digest)
    (fun _ => (PMF.map_id _).symm)
    (restrictQueries dom prog hdom)
  simp only [Function.Embedding.coe_subtype, id_eq] at h
  rw [interpret_memoize_restrictQueries] at h
  rw [OracleComp.runWith_eq_run_interpret, ← h, Probability.PMF.pi_uniformOfFintype]
  simp only [PMF.monad_bind_eq_bind, interpret_pure_restrictQueries dom _ default prog hdom,
    ← PMF.bind_pure_comp, Function.comp_def]

/-- **Dependent finite-domain lazy-to-eager random-oracle equivalence**: sampling `x` from `μ` and
running `prog x` against the list-memoized lazy uniform random oracle from an empty cache produces
the same distribution as drawing a uniform function `f : dom → Digest` eagerly and then sampling `x`
from `μ` to evaluate `OracleComp.evalPure`, provided every query of `prog x` for `x ∈ μ.support`
lies in `dom`. -/
theorem bind_map_fst_runWith_memoize_eq_uniform_fun {S Query Digest α : Type}
    [DecidableEq Query] [BEq Query] [LawfulBEq Query] [Fintype Digest] [Nonempty Digest]
    (μ : PMF S) (dom : Finset Query) (default : Digest)
    (prog : S → OracleComp (fun _ : Query => Digest) α)
    (hdom : ∀ x ∈ μ.support, (prog x).QueriesSatisfy (· ∈ dom)) :
    μ.bind (fun x =>
      (OracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype Digest)
        (prog x) []).map Prod.fst) =
      (PMF.uniformOfFintype (dom → Digest)).bind fun f =>
        μ.map fun x =>
          evalPure (fun q => if hq : q ∈ dom then f ⟨q, hq⟩ else default) (prog x) := by
  rw [Probability.PMF.bind_congr_on_support μ _ _ fun x hx =>
    map_fst_runWith_memoize_eq_uniform_fun dom (prog x) (hdom x hx) default]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]

end RandomOracle

end Cslib
