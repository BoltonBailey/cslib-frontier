/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Devon Tuma
-/

module
-- upstream: submitted #1129 @dbe22c640c85b2e9fbcb2ec16cd3d14ccb37c4e8

public import CslibFrontier.Languages.Probabilistic.OracleComp
public import CslibFrontier.Probability.PMF

/-!
# Probabilistic programs with oracles

Distribution semantics (`OracleComp.evalWith`) and closed finite-uniform probabilistic programs
(`ProbComp`) built on the PMF-free typed oracle-program syntax in
`Languages.Probabilistic.OracleComp` (publicly re-exported here).

Randomness is not a separate effect. `unifSpec` is the interface answering `n` with a uniform
element of `Fin (n + 1)`, and `ProbComp` is `OracleComp unifSpec`. Any other distribution is
reached by evaluating an interface with that distribution, so the base language has no
primitive beyond uniform choice from a finite range.

The distribution semantics `evalWith` is a heterogeneous PMF fold so the result universe stays
independent of the response universe; raw state semantics is defined in
`Languages.Probabilistic.Semantics`.

Neither termination nor a bound on the number of queries asserts computational efficiency.
Computational efficiency requires a separate machine-realizability predicate. Unbounded loops and
nontermination are outside this language; bounded iteration uses Lean recursion.

## Main definitions

* `Cslib.OracleComp.evalWith`: heterogeneous PMF fold assigning output distributions to oracle
  programs.
* `Cslib.unifSpec`, `Cslib.ProbComp`: uniform finite-range sampling interface and closed
  finite-uniform probabilistic programs.
* `Cslib.ProbComp.unifFin`, `Cslib.ProbComp.uniform`, `Cslib.ProbComp.unifOracle`: uniform
  sampling primitives and the uniform oracle handler.
* `Cslib.ProbComp.eval`: output distribution of a closed probabilistic program.

## Main results

* `Cslib.OracleComp.evalWith_freeMBind`, `Cslib.OracleComp.evalWith_bind`,
  `Cslib.OracleComp.evalWith_freeMMap`, `Cslib.OracleComp.evalWith_map`,
  `Cslib.OracleComp.evalWith_query`: distribution semantics commutes with sequencing,
  postprocessing, and single queries.
* `Cslib.OracleComp.evalWith_eq_interpret`: on a shared universe, `evalWith` agrees with generic
  monadic interpretation into `PMF`.
* `Cslib.ProbComp.eval_uniform`: uniform sampling through an enumeration denotes
  `PMF.uniformOfFintype`.

## References

This is the design of Devon Tuma, Quang Dao, and collaborators'
[VCVio](https://github.com/Verified-zkEVM/VCVio): `OracleSpec`, `OracleComp`, and `unifSpec`
are their definitions, and `OracleComp.interpret` is their `simulateQ`.
-/

@[expose] public section

namespace Cslib

open Probability

universe u v w w'

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-! ### Distribution semantics -/

/-- The output distribution of `program` when each call `q` is answered by an independent sample
of `oracle q`. Unlike generic monadic interpretation, PMF bind relates different carrier
universes, so the result universe is independent of the response universe. -/
noncomputable def evalWith {α : Type w} (oracle : (q : ι) → PMF (spec q))
    (program : OracleComp spec α) : PMF α :=
  PFunctor.FreeM.foldFreeM PMF.pure (fun q cont => (oracle q).bind cont) program

/-- A returned value has a point distribution. -/
@[simp] theorem evalWith_pure {α : Type w} (oracle : (q : ι) → PMF (spec q)) (a : α) :
    evalWith oracle (pure a : OracleComp spec α) = PMF.pure a := rfl

/-- Evaluating a heterogeneous sequence binds the first output distribution to the continuation
semantics. -/
@[simp] theorem evalWith_freeMBind {α : Type w} {β : Type w'}
    (oracle : (q : ι) → PMF (spec q)) (program : OracleComp spec α)
    (next : α → OracleComp spec β) :
    evalWith oracle (PFunctor.FreeM.bind program next) =
      (evalWith oracle program).bind fun a => evalWith oracle (next a) := by
  induction program with
  | pure a =>
    change evalWith oracle (next a) = (PMF.pure a).bind fun a => evalWith oracle (next a)
    rw [PMF.pure_bind]
  | liftBind q cont ih =>
    simp only [PFunctor.FreeM.bind, evalWith, PFunctor.FreeM.foldFreeM, PMF.bind_bind]
    exact congrArg (PMF.bind (oracle q)) (funext ih)

/-- Evaluating an ordinary same-universe sequence binds the first output distribution to the
continuation semantics. -/
@[simp] theorem evalWith_bind {α β : Type w}
    (oracle : (q : ι) → PMF (spec q)) (program : OracleComp spec α)
    (next : α → OracleComp spec β) :
    evalWith oracle (program >>= next) =
      (evalWith oracle program).bind fun a => evalWith oracle (next a) := by
  simpa only [PFunctor.FreeM.bind_eq_bind] using evalWith_freeMBind oracle program next

/-- Heterogeneous postprocessing maps the output distribution. -/
@[simp] theorem evalWith_freeMMap {α : Type w} {β : Type w'}
    (oracle : (q : ι) → PMF (spec q))
    (f : α → β) (program : OracleComp spec α) :
    evalWith oracle (PFunctor.FreeM.map f program) = (evalWith oracle program).map f := by
  rw [← PFunctor.FreeM.bind_pure_comp, evalWith_freeMBind]
  rfl

/-- Ordinary same-universe postprocessing maps the output distribution. -/
@[simp] theorem evalWith_map {α β : Type w} (oracle : (q : ι) → PMF (spec q))
    (f : α → β) (program : OracleComp spec α) :
    evalWith oracle (f <$> program) = (evalWith oracle program).map f := by
  simpa only [PFunctor.FreeM.map_eq_map] using evalWith_freeMMap oracle f program

/-- A single call has the distribution of its answer. -/
@[simp] theorem evalWith_query (oracle : (q : ι) → PMF (spec q)) (q : ι) :
    evalWith oracle (query (spec := spec) q) = oracle q := by
  simp only [evalWith, query, PFunctor.FreeM.lift, PFunctor.FreeM.foldFreeM,
    PFunctor.FreeM.foldFreeM_pure, PMF.bind_pure]

/-- On one object universe, distribution semantics agrees with generic interpretation into
`PMF`. -/
theorem evalWith_eq_interpret (oracle : (q : ι) → PMF (spec q)) {γ : Type v}
    (program : OracleComp spec γ) : evalWith oracle program = interpret oracle program := by
  induction program using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [evalWith_freeMBind, evalWith_query]
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query,
      Probability.PMF.monad_bind_eq_bind]
    exact congrArg (PMF.bind (oracle q)) (funext ih)

end OracleComp

/-! ### Closed finite-uniform programs -/

/-- The uniform sampling interface: the query `n` is answered by a uniform element of
`Fin (n + 1)`. -/
abbrev unifSpec : OracleSpec ℕ := fun n => Fin (n + 1)

/-- Probabilistic programs whose only randomness is uniform choice from a finite range. -/
abbrev ProbComp (α : Type w) := OracleComp unifSpec α

namespace ProbComp

variable {α : Type w} {β : Type w'}

/-- Draw a uniform element of `Fin (n + 1)`. -/
def unifFin (n : ℕ) : ProbComp (Fin (n + 1)) := OracleComp.query (spec := unifSpec) n

/-- Uniform sampling from a nonempty finite type, through an enumeration of it. -/
noncomputable def uniform (α : Type w) [Fintype α] [Nonempty α] : ProbComp α :=
  PFunctor.FreeM.map
    (fun i => (Fintype.equivFin α).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i))
    (unifFin (Fintype.card α - 1))

/-- The oracle answering each query uniformly. -/
noncomputable def unifOracle (n : ℕ) : PMF (Fin (n + 1)) := PMF.uniformOfFintype (Fin (n + 1))

/-- The distribution denoted by a closed probabilistic program. -/
noncomputable def eval (program : ProbComp α) : PMF α :=
  OracleComp.evalWith unifOracle program

/-- A returned value denotes the point distribution `PMF.pure a`. -/
@[simp] theorem eval_pure (a : α) : eval (pure a) = PMF.pure a := rfl

/-- Evaluating a heterogeneous sequence binds the first output distribution to the continuation. -/
@[simp] theorem eval_freeMBind (program : ProbComp α) (next : α → ProbComp β) :
    eval (PFunctor.FreeM.bind program next) =
      (eval program).bind (fun a => eval (next a)) := by
  exact OracleComp.evalWith_freeMBind _ _ _

/-- Evaluating a same-universe sequence binds the first output distribution to the continuation. -/
@[simp] theorem eval_bind {α β : Type w} (program : ProbComp α) (next : α → ProbComp β) :
    eval (program >>= next) = (eval program).bind (fun a => eval (next a)) := by
  simpa only [PFunctor.FreeM.bind_eq_bind] using eval_freeMBind program next

/-- Heterogeneous postprocessing maps the output distribution of a closed program. -/
@[simp] theorem eval_freeMMap (f : α → β) (program : ProbComp α) :
    eval (PFunctor.FreeM.map f program) = (eval program).map f := by
  exact OracleComp.evalWith_freeMMap _ _ _

/-- Same-universe postprocessing maps the output distribution of a closed program. -/
@[simp] theorem eval_map {α β : Type w} (f : α → β) (program : ProbComp α) :
    eval (f <$> program) = (eval program).map f := by
  simpa only [PFunctor.FreeM.map_eq_map] using eval_freeMMap f program

/-- Drawing from `unifFin n` denotes the uniform distribution on `Fin (n + 1)`. -/
@[simp] theorem eval_unifFin (n : ℕ) :
    eval (unifFin n) = PMF.uniformOfFintype (Fin (n + 1)) := by
  exact OracleComp.evalWith_query _ _

/-- Sampling through an enumeration is uniform on the type. -/
@[simp] theorem eval_uniform (α : Type w) [Fintype α] [Nonempty α] :
    eval (uniform α) = PMF.uniformOfFintype α := by
  rw [uniform, eval_freeMMap, eval_unifFin]
  exact PMF.uniformOfFintype_map_equiv
    ((finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin α).symm)

end ProbComp

end Cslib
