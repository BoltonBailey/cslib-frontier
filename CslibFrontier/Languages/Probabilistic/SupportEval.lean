/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Evaluation Support Inclusion and Finiteness

Connects positive-probability outcomes under `OracleComp.evalWith` to `OracleComp.support`
across independent query, reply, and output universes, and establishes support finiteness for
closed finite-branching `ProbComp` programs.

## Main results

* `Cslib.OracleComp.mem_support_of_mem_support_evalWith`: every outcome with positive probability
  under `OracleComp.evalWith h p` belongs to `p.support`.
* `Cslib.ProbComp.support_finite`: every closed probabilistic program has finite support.
* `Cslib.ProbComp.eval_support_finite`: the evaluated `PMF` of every closed probabilistic program
  has finite support.
-/

public section

namespace Cslib.OracleComp

universe u v w

/-- Every outcome with positive probability under `evalWith h` lies in `p.support`. -/
theorem mem_support_of_mem_support_evalWith {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {α : Type w} {h : (q : ι) → PMF (spec q)} {p : OracleComp spec α} {a : α}
    (ha : a ∈ (evalWith h p).support) : a ∈ p.support :=
  supportWith_mono (fun _ => Set.subset_univ _) p (support_evalWith h p ▸ ha)

end Cslib.OracleComp

namespace Cslib.ProbComp

universe u

/-- Every closed finite-branching probabilistic computation has finite support. -/
theorem support_finite {α : Type u} (p : ProbComp α) : p.support.Finite := by
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind _ _ ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- Every closed finite-branching probabilistic computation has finite evaluation support. -/
theorem eval_support_finite {α : Type u} (p : ProbComp α) : (ProbComp.eval p).support.Finite :=
  (support_eval p).symm ▸ support_finite p

end Cslib.ProbComp
