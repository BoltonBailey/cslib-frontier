/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-!
# Single-Oracle Projections for Two-Oracle Lazy Random Oracles

Extends `CslibFrontier.Languages.Probabilistic.RandomOracle.Sum` with single-oracle projections
(`projLeft`, `projRight`) for adaptive randomized programs
`ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α` interacting with two independent
association-list random oracles (`memoizeSum`).

Each projection forwards calls on one side of the sum interface while lazily memoizing calls on
the complementary side in private `ProbComp` coins via `Cslib.memoize`. Both projections preserve
per-side external cost budgets (`projLeft_isCostBounded`, `projRight_isCostBounded`) and overall
external query budgets (`projLeft_isQueryBounded`, `projRight_isQueryBounded`), and induce the
exact same output marginal as joint `memoizeSum` execution (`runWith_projLeft_eq_memoizeSum`,
`runWith_projRight_eq_memoizeSum`). `CslibFrontier.Crypto.Game.OracleDistinguish` lifts these
projections to adaptive distinguishing games and `Game.OracleAdvBound`.

## Main definitions

* `Cslib.RandomOracle.projLeft`, `Cslib.RandomOracle.projRight`: single-oracle projections
  simulating the complementary lazy random oracle inside private `ProbComp` coins.

## Main results

* `Cslib.RandomOracle.projLeft_isCostBounded`, `Cslib.RandomOracle.projRight_isCostBounded`,
  `Cslib.RandomOracle.projLeft_isQueryBounded`, `Cslib.RandomOracle.projRight_isQueryBounded`:
  external cost-budget and query-budget preservation under single-oracle projection.
* `Cslib.RandomOracle.runWith_projLeft_eq_memoizeSum`,
  `Cslib.RandomOracle.runWith_projRight_eq_memoizeSum`: exact output-marginal equivalence between
  projected single-oracle execution and joint `memoizeSum` execution.
-/

public section

namespace Cslib.RandomOracle

open OracleComp Probability
open scoped Cslib

section Projections

variable {ι₁ ι₂ R₁ R₂ : Type}

/-- External handler projecting `(fun _ => R₁) ⊕ₒ (fun _ => R₂)` onto the left oracle
`fun _ : ι₁ => R₁` while lazily memoizing right calls in `List (ι₂ × R₂)` using `compute₂`. -/
private def projLeftHandler [BEq ι₂] (compute₂ : ι₂ → ProbComp R₂) :
    (q : ι₁ ⊕ ι₂) → StateT (List (ι₂ × R₂)) (ProbOracleComp (fun _ : ι₁ => R₁))
      (((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) q) :=
  sumHandler
    (fun q₁ => StateT.lift (ProbOracleComp.query q₁))
    (fun q₂ tr₂ => ProbOracleComp.sample (Cslib.memoize compute₂ q₂ tr₂))

/-- External handler projecting `(fun _ => R₁) ⊕ₒ (fun _ => R₂)` onto the right oracle
`fun _ : ι₂ => R₂` while lazily memoizing left calls in `List (ι₁ × R₁)` using `compute₁`. -/
private def projRightHandler [BEq ι₁] (compute₁ : ι₁ → ProbComp R₁) :
    (q : ι₁ ⊕ ι₂) → StateT (List (ι₁ × R₁)) (ProbOracleComp (fun _ : ι₂ => R₂))
      (((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) q) :=
  sumHandler
    (fun q₁ tr₁ => ProbOracleComp.sample (Cslib.memoize compute₁ q₁ tr₁))
    (fun q₂ => StateT.lift (ProbOracleComp.query q₂))

/-- Project a two-oracle `ProbOracleComp` onto the left oracle `fun _ : ι₁ => R₁`, simulating the
right oracle lazily from initial cache `tr₂` using private `ProbComp` coins. -/
def projLeft [BEq ι₂] (compute₂ : ι₂ → ProbComp R₂) {α : Type}
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α)
    (tr₂ : List (ι₂ × R₂)) : ProbOracleComp (fun _ : ι₁ => R₁) α :=
  Prod.fst <$>
    ((OracleComp.interpret
      (sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (projLeftHandler compute₂))
      prog).run tr₂)

/-- Project a two-oracle `ProbOracleComp` onto the right oracle `fun _ : ι₂ => R₂`, simulating the
left oracle lazily from initial cache `tr₁` using private `ProbComp` coins. -/
def projRight [BEq ι₁] (compute₁ : ι₁ → ProbComp R₁) {α : Type}
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α)
    (tr₁ : List (ι₁ × R₁)) : ProbOracleComp (fun _ : ι₂ => R₂) α :=
  Prod.fst <$>
    ((OracleComp.interpret
      (sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (projRightHandler compute₁))
      prog).run tr₁)

/-- `projLeft` preserves any left-side external cost budget (right-side calls are simulated via
private `ProbComp` samples and incur zero left-oracle cost). -/
theorem projLeft_isCostBounded [BEq ι₂] (compute₂ : ι₂ → ProbComp R₂) (cost₁ : ι₁ → ℕ) {α : Type}
    {prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α} {k : ℕ}
    (h : prog.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim cost₁ (fun _ => 0))) k)
    (tr₂ : List (ι₂ × R₂)) :
    (projLeft compute₂ prog tr₂).IsCostBounded (Sum.elim (fun _ => 0) cost₁) k := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q st => ?_) h tr₂
  rcases q with q₁ | q₂
  · simpa [projLeftHandler, sumHandler, StateT.run_lift] using
      (ProbOracleComp.isCostBounded_query cost₁ q₁).bind_pure (f := fun a => (a, st))
  · exact ProbOracleComp.isCostBounded_sample cost₁ (Cslib.memoize compute₂ q₂ st)

/-- `projRight` preserves any right-side external cost budget (left-side calls are simulated via
private `ProbComp` samples and incur zero right-oracle cost). -/
theorem projRight_isCostBounded [BEq ι₁] (compute₁ : ι₁ → ProbComp R₁) (cost₂ : ι₂ → ℕ) {α : Type}
    {prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α} {k : ℕ}
    (h : prog.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) cost₂)) k)
    (tr₁ : List (ι₁ × R₁)) :
    (projRight compute₁ prog tr₁).IsCostBounded (Sum.elim (fun _ => 0) cost₂) k := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q st => ?_) h tr₁
  rcases q with q₁ | q₂
  · exact ProbOracleComp.isCostBounded_sample cost₂ (Cslib.memoize compute₁ q₁ st)
  · simpa [projRightHandler, sumHandler, StateT.run_lift] using
      (ProbOracleComp.isCostBounded_query cost₂ q₂).bind_pure (f := fun a => (a, st))

/-- `projLeft` preserves external query budgets (`IsQueryBounded k`). -/
theorem projLeft_isQueryBounded [BEq ι₂] (compute₂ : ι₂ → ProbComp R₂) {α : Type}
    {prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α} {k : ℕ}
    (h : prog.IsQueryBounded k) (tr₂ : List (ι₂ × R₂)) :
    (projLeft compute₂ prog tr₂).IsQueryBounded k :=
  projLeft_isCostBounded compute₂ (fun _ => 1)
    (h.of_le fun q => by rcases q with _ | _ | _ <;> simp) tr₂

/-- `projRight` preserves external query budgets (`IsQueryBounded k`). -/
theorem projRight_isQueryBounded [BEq ι₁] (compute₁ : ι₁ → ProbComp R₁) {α : Type}
    {prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α} {k : ℕ}
    (h : prog.IsQueryBounded k) (tr₁ : List (ι₁ × R₁)) :
    (projRight compute₁ prog tr₁).IsQueryBounded k :=
  projRight_isCostBounded compute₁ (fun _ => 1)
    (h.of_le fun q => by rcases q with _ | _ | _ <;> simp) tr₁

/-- Exact output-marginal equivalence between executing `projLeft compute₂ prog tr₂` against
`Cslib.memoize dist₁` from `tr₁` and executing `prog` against `memoizeSum` from `(tr₁, tr₂)`. -/
theorem runWith_projLeft_eq_memoizeSum [BEq ι₁] [BEq ι₂]
    (dist₁ : ι₁ → PMF R₁) (compute₂ : ι₂ → ProbComp R₂) {α : Type}
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α)
    (tr₁ : List (ι₁ × R₁)) (tr₂ : List (ι₂ × R₂)) :
    (ProbOracleComp.runWith (Cslib.memoize dist₁) (projLeft compute₂ prog tr₂) tr₁).map Prod.fst =
      (ProbOracleComp.runWith
        (memoizeSum dist₁ (fun q => ProbComp.eval (compute₂ q))) prog (tr₁, tr₂)).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) <|
    ProbOracleComp.runWith_run_interpret_map_state
      (projLeftHandler compute₂) (Cslib.memoize dist₁)
      (memoizeSum dist₁ (fun q => ProbComp.eval (compute₂ q)))
      (fun tr₂ tr₁ => (tr₁, tr₂)) (fun q s₂ s₁ => by
        rcases q with q₁ | q₂
        · simp [projLeftHandler, sumHandler, StateT.run_lift, memoizeSum_inl,
            ProbOracleComp.runWith_query, pmf_norm]
        · simp [projLeftHandler, sumHandler, StateT.run, memoizeSum_inr,
            ProbOracleComp.runWith_sample, ProbComp.eval_memoize, pmf_norm])
      prog tr₂ tr₁
  simpa only [projLeft, ProbOracleComp.runWith_map, Prod.map, pmf_norm] using h

/-- Exact output-marginal equivalence between executing `projRight compute₁ prog tr₁` against
`Cslib.memoize dist₂` from `tr₂` and executing `prog` against `memoizeSum` from `(tr₁, tr₂)`. -/
theorem runWith_projRight_eq_memoizeSum [BEq ι₁] [BEq ι₂]
    (compute₁ : ι₁ → ProbComp R₁) (dist₂ : ι₂ → PMF R₂) {α : Type}
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) α)
    (tr₁ : List (ι₁ × R₁)) (tr₂ : List (ι₂ × R₂)) :
    (ProbOracleComp.runWith (Cslib.memoize dist₂) (projRight compute₁ prog tr₁) tr₂).map Prod.fst =
      (ProbOracleComp.runWith
        (memoizeSum (fun q => ProbComp.eval (compute₁ q)) dist₂) prog (tr₁, tr₂)).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) <|
    ProbOracleComp.runWith_run_interpret_map_state
      (projRightHandler compute₁) (Cslib.memoize dist₂)
      (memoizeSum (fun q => ProbComp.eval (compute₁ q)) dist₂)
      Prod.mk (fun q s₁ s₂ => by
        rcases q with q₁ | q₂
        · simp [projRightHandler, sumHandler, StateT.run, memoizeSum_inl,
            ProbOracleComp.runWith_sample, ProbComp.eval_memoize, pmf_norm]
        · simp [projRightHandler, sumHandler, StateT.run_lift, memoizeSum_inr,
            ProbOracleComp.runWith_query, pmf_norm])
      prog tr₁ tr₂
  simpa only [projRight, ProbOracleComp.runWith_map, Prod.map, pmf_norm] using h

end Projections

section Witness

/-- Concrete witness exercising `projLeft`, `projRight`, `projLeft_isCostBounded`,
`projRight_isCostBounded`, `projLeft_isQueryBounded`, `projRight_isQueryBounded`,
`runWith_projLeft_eq_memoizeSum`, and `runWith_projRight_eq_memoizeSum` on a 2-query program
reading both sides of a sum oracle. -/
private example :
    let prog : ProbOracleComp ((fun _ : Unit => Bool) ⊕ₒ (fun _ : Unit => Bool)) Bool := do
      let a ← ProbOracleComp.query (Sum.inl ())
      let b ← ProbOracleComp.query (Sum.inr ())
      return (a && b)
    let c : Unit → ProbComp Bool := fun _ => ProbComp.uniform Bool
    (projLeft c prog [((), true)]).IsQueryBounded 1 ∧
      (projRight c prog [((), true)]).IsQueryBounded 1 ∧
      (projLeft c prog [((), true)]).IsQueryBounded 2 ∧
      (projRight c prog [((), true)]).IsQueryBounded 2 ∧
      (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype Bool)
        (projLeft c prog [((), true)]) [((), false)]).map Prod.fst = PMF.pure false ∧
      (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype Bool)
        (projRight c prog [((), true)]) [((), true)]).map Prod.fst = PMF.pure true := by
  intro prog c
  have hQ : prog.IsQueryBounded 2 :=
    ((ProbOracleComp.IsQueryBounded.query (Sum.inl ())).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query (Sum.inr ())).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hL1 : prog.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) 1 :=
    ((ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inl ())).bind
      fun _ =>
      (ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr ())).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hR1 : prog.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) 1 :=
    ((ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl ())).bind
      fun _ =>
      (ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr ())).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  refine ⟨projLeft_isCostBounded c (fun _ => 1) hL1 [((), true)],
    projRight_isCostBounded c (fun _ => 1) hR1 [((), true)],
    projLeft_isQueryBounded c hQ [((), true)],
    projRight_isQueryBounded c hQ [((), true)], ?_, ?_⟩
  · rw [runWith_projLeft_eq_memoizeSum]
    simp [prog, memoizeSum_inl, memoizeSum_inr, memoize, pmf_norm]
  · rw [runWith_projRight_eq_memoizeSum]
    simp [prog, memoizeSum_inl, memoizeSum_inr, memoize, pmf_norm]

end Witness

end Cslib.RandomOracle
