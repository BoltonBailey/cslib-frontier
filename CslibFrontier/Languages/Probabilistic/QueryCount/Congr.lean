/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Oracles that agree on the calls a program makes

If every call of a program satisfies `p` (`OracleComp.QueriesSatisfy`), two handlers that agree on
the calls satisfying `p` interpret the program identically. For programs with private coins, the
predicate constrains only the external requests, and the output laws of two runs agree when the
two oracles have the same law on every request satisfying `p`.

## Main results

* `Cslib.OracleComp.QueriesSatisfy.interpret_congr`: equal interpretations.
* `Cslib.ProbOracleComp.QueriesSatisfy.eval_run_congr`: equal output laws of runs.
* `Cslib.ProbOracleComp.QueriesSatisfy.runWith_congr`: equal stateful `runWith` laws.
-/

public section

namespace Cslib

namespace OracleComp

universe u v w

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v} {m : Type v → Type w} [Monad m]
  [LawfulMonad m]

/-- Handlers that agree on every call satisfying `p` interpret a program whose calls all satisfy
`p` identically. -/
theorem QueriesSatisfy.interpret_congr {p : ι → Prop} {program : OracleComp spec α}
    (h : QueriesSatisfy p program) {handler handler' : (q : ι) → m (spec q)}
    (hagree : ∀ q, p q → handler q = handler' q) :
    interpret handler program = interpret handler' program := by
  induction program with
  | pure a => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := QueriesSatisfy.liftBind_iff.mp h
    change interpret handler (OracleComp.query q >>= cont) =
      interpret handler' (OracleComp.query q >>= cont)
    rw [OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_query, hagree q hq]
    exact congrArg _ (funext fun a => ih a (hcont a))

end OracleComp

namespace ProbOracleComp

universe uQuery

/-- A zero external-query budget excludes all external requests, including on paths with
private samples. -/
theorem IsQueryBounded.queriesSatisfy_false {Query : Type uQuery} {α : Type}
    {spec : Query → Type} {program : ProbOracleComp spec α}
    (h : program.IsQueryBounded 0) : program.QueriesSatisfy (fun _ => False) := by
  unfold QueriesSatisfy OracleComp.QueriesSatisfy
  refine h.of_le ?_
  rintro (_ | _) <;> simp

variable {Query α : Type} {spec : Query → Type}

/-- Runs of a program whose external requests all satisfy `p` have the same output law under two
oracles with the same law on every request satisfying `p`. -/
theorem QueriesSatisfy.eval_run_congr {p : Query → Prop} {program : ProbOracleComp spec α}
    (h : program.QueriesSatisfy p) {oracle oracle' : (q : Query) → ProbComp (spec q)}
    (hagree : ∀ q, p q → ProbComp.eval (oracle q) = ProbComp.eval (oracle' q)) :
    ProbComp.eval (program.run oracle) = ProbComp.eval (program.run oracle') := by
  rw [eval_run, eval_run]
  refine OracleComp.QueriesSatisfy.interpret_congr h fun q hq => ?_
  cases q with
  | inl _ => rfl
  | inr q => exact hagree q hq

/-- With no external queries, every oracle gives the same output law, including private samples. -/
theorem IsQueryBounded.eval_run_eq_of_zero {program : ProbOracleComp spec α}
    (h : program.IsQueryBounded 0) (oracle oracle' : (q : Query) → ProbComp (spec q)) :
    ProbComp.eval (program.run oracle) = ProbComp.eval (program.run oracle') :=
  h.queriesSatisfy_false.eval_run_congr fun _ impossible => impossible.elim

/-- Stateful `runWith` runs of a program whose external requests all satisfy `p` agree when the two
stateful oracles agree on every request satisfying `p`. -/
theorem QueriesSatisfy.runWith_congr {State : Type} {p : Query → Prop}
    {program : ProbOracleComp spec α} (h : program.QueriesSatisfy p)
    {oracle oracle' : (q : Query) → StateT State PMF (spec q)}
    (hagree : ∀ q s, p q → oracle q s = oracle' q s) (s : State) :
    runWith oracle program s = runWith oracle' program s := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact congrFun (OracleComp.QueriesSatisfy.interpret_congr (m := StateT State PMF) h
    fun q hq => by
      cases q with
      | inl _ => rfl
      | inr q =>
        funext st
        exact hagree q st hq) s

end ProbOracleComp

end Cslib
