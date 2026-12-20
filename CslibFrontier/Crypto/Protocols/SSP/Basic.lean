/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# State-separating proofs: parallel sessions and distinguishing advantage

State-separating proofs organize a game-based security argument as an algebra of *packages*:
stateful programs with an exported and an imported interface, which are composed sequentially and
placed side by side. Here a package is an interactive machine `Cslib.Crypto.Protocols.UC.Machine`:
sequential composition is `Machine.comp`, and its linking laws (`Machine.link_comp`,
`Machine.run_comp`) are the associativity laws of the package algebra. This file adds

* `parFin M`, the `m` packages `M j` run side by side as independent sessions, each on its own
  state, with the queries of the exported interface tagged by their session (`sessionSpec m E`);
* `par M₁ M₂`, two packages run side by side behind the sum of their interfaces;
* `advantage A M₀ M₁`, the advantage of the adversary `A` in distinguishing two closed packages,
  with the reduction law `advantage_comp` and the hybrid bound `advantage_le_sum_range`;
* `eval_run_eq_of_represent`, the state-simulation principle: two closed packages give every
  adversary the same output distribution when each state of the first is represented by a state of
  the second, compatibly with initialization and with every activation.

## Main definitions

* `Cslib.Crypto.Protocols.SSP.sessionSpec`, `Cslib.Crypto.Protocols.SSP.depSessionSpec`: the
  interfaces of `m` uniform and heterogeneous tagged sessions.
* `Cslib.Crypto.Protocols.SSP.parFin`, `Cslib.Crypto.Protocols.SSP.parFinDep`: `m` uniform and
  heterogeneous packages run side by side.
* `Cslib.Crypto.Protocols.SSP.sessionToDepProg`, `Cslib.Crypto.Protocols.SSP.prodOfDep`:
  relabeling between the uniform (`Fin m × ιE`) and dependent (`(j : Fin m) × ιE`) session
  interfaces (with caller specialization `eval_run_parFin_eq_dep`).
* `Cslib.Crypto.Protocols.SSP.par`: two packages run side by side.
* `Cslib.Crypto.Protocols.SSP.advantage`: the distinguishing advantage between closed packages.

## Main results

* `Cslib.Crypto.Protocols.SSP.eval_run_prodOfDep`: running `prodOfDep M` agrees in output
  distribution with running `M` on `sessionToDepProg`.
* `Cslib.Crypto.Protocols.SSP.advantage_comp`: a reduction package moves into the adversary.
* `Cslib.Crypto.Protocols.SSP.advantage_le_sum_range`: the hybrid bound along a sequence of
  closed packages.
* `Cslib.Crypto.Protocols.SSP.eval_run_eq_of_represent`: state simulation between closed packages.
* `Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith`: a run against a closed package evaluated via
  `ProbOracleComp.runWith`.
* `Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith_of_pure_init`: the same evaluation from a fixed
  initial state, for a closed package whose initialization is deterministic.

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open UC
open OracleComp (sumHandler)
open scoped NNReal

variable {ιI ιJ ιE ιE₁ ιE₂ : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type} {α : Type}

/-! ### Packages side by side -/

/-- The interface of `m` sessions of the interface `E`: a query is a session index together with a
query of `E`, and it is answered as in `E`. -/
abbrev sessionSpec (m : ℕ) (E : ιE → Type) : Fin m × ιE → Type := fun q => E q.2

/-- The interface of `m` heterogeneous sessions: a query is a session index `j : Fin m` together
with a query of `E j`, and it is answered in `E j`. -/
abbrev depSessionSpec {m : ℕ} {ι : Fin m → Type} (E : (j : Fin m) → ι j → Type) :
    (j : Fin m) × ι j → Type := fun q => E q.1 q.2

/-- The heterogeneous packages `M j` run side by side as `m` independent sessions: the state is
the tuple of the session states, initialized session by session, and the query `⟨j, q⟩` runs the
activation of the `j`-th package on its own state. -/
@[expose] def parFinDep {m : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    (M : (j : Fin m) → Machine I (E j)) : Machine I (depSessionSpec E) where
  State := (j : Fin m) → (M j).State
  init := OracleComp.pi fun j => (M j).init
  handle q s := (fun x => (x.1, Function.update s q.1 x.2)) <$> ((M q.1).handle q.2).run (s q.1)

/-- On the session `j`, `parFinDep M` runs an activation of `M j` on the state of that session. -/
theorem parFinDep_handle {m : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    (M : (j : Fin m) → Machine I (E j)) (j : Fin m) (e : ι j)
    (s : (parFinDep M).State) :
    ((parFinDep M).handle ⟨j, e⟩).run s =
      (fun x => ((x.1, Function.update s j x.2) :
        depSessionSpec E ⟨j, e⟩ × (parFinDep M).State)) <$> ((M j).handle e).run (s j) :=
  rfl

/-- Running `m` heterogeneous packages side by side, each with initialization call budget `t` and
per-activation call budget `t`, gives a package with initialization and per-activation call budget
`m * t`. -/
theorem isBounded_parFinDep {m : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → Machine I (E j)} {t : ℕ}
    (hM : ∀ j, (M j).IsBounded t) : (parFinDep M).IsBounded (m * t) := by
  refine ⟨OracleComp.isCostBounded_pi fun j => (hM j).1, fun q s => ?_⟩
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr ((hM q.1).2 q.2 (s q.1))).mono
    (Nat.le_mul_of_pos_left t q.1.pos)

/-- Wrap a dependent-interface machine (`(j : Fin m) × ιE`) as a uniform-interface
machine (`Fin m × ιE`). -/
@[expose] def prodOfDep {m : ℕ} {ιE : Type} {E : ιE → Type}
    (M : Machine I (depSessionSpec fun _ : Fin m => E)) :
    Machine I (sessionSpec m E) where
  State := M.State
  init := M.init
  handle q := M.handle ⟨q.1, q.2⟩

/-- Wrapping a dependent-interface machine with call budget `t` preserves its call budget `t`. -/
theorem isBounded_prodOfDep {m : ℕ} {ιE : Type} {E : ιE → Type}
    {M : Machine I (depSessionSpec fun _ : Fin m => E)} {t : ℕ}
    (hM : M.IsBounded t) : (prodOfDep M).IsBounded t :=
  ⟨hM.1, fun q s => hM.2 ⟨q.1, q.2⟩ s⟩

/-- The packages `M j` run side by side as `m` independent sessions: the state is the tuple of the
session states, initialized session by session, and the query `(j, q)` runs the activation of the
`j`-th package on its own state, leaving the other sessions untouched. -/
@[expose] def parFin {m : ℕ} (M : Fin m → Machine I E) : Machine I (sessionSpec m E) :=
  prodOfDep (parFinDep (E := fun _ => E) M)

/-- On the session `j`, `parFin M` runs an activation of `M j` on the state of that session. -/
theorem parFin_handle {m : ℕ} (M : Fin m → Machine I E) (j : Fin m) (e : ιE)
    (s : (parFin M).State) :
    ((parFin M).handle (j, e)).run s =
      (fun x => ((x.1, Function.update s j x.2) : sessionSpec m E (j, e) × (parFin M).State)) <$>
        ((M j).handle e).run (s j) :=
  rfl

/-- Running `m` packages with per-activation call budget `t` side by side gives a package with
call budget `m * t`. -/
theorem isBounded_parFin {m : ℕ} {M : Fin m → Machine I E} {t : ℕ}
    (hM : ∀ j, (M j).IsBounded t) : (parFin M).IsBounded (m * t) :=
  isBounded_prodOfDep (isBounded_parFinDep hM)

/-- Relabel a uniform-interface `m`-session program (`Fin m × ιE`) to the dependent-interface
program (`(j : Fin m) × ιE`). -/
@[expose] def sessionToDepProg {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (program : ProbOracleComp (sessionSpec m E) α) :
    ProbOracleComp (depSessionSpec fun _ : Fin m => E) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (depSessionSpec fun _ : Fin m => E))
        (Sum.inl k))
      fun (q : Fin m × ιE) =>
        OracleComp.query (spec := probOracleSpec (depSessionSpec fun _ : Fin m => E))
          (Sum.inr ⟨q.1, q.2⟩))
    program

/-- `sessionToDepProg` leaves pure values unchanged. -/
@[simp] theorem sessionToDepProg_pure {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type} (a : α) :
    sessionToDepProg (E := E) (m := m) (pure a) = pure a := rfl

/-- `sessionToDepProg` commutes with monadic bind. -/
theorem sessionToDepProg_bind {m : ℕ} {ιE : Type} {E : ιE → Type} {α β : Type}
    (p : ProbOracleComp (sessionSpec m E) α) (k : α → ProbOracleComp (sessionSpec m E) β) :
    sessionToDepProg (p >>= k) = sessionToDepProg p >>= fun a => sessionToDepProg (k a) :=
  OracleComp.interpret_bind _ p k

/-- `sessionToDepProg` commutes with `Functor.map`. -/
theorem sessionToDepProg_map {m : ℕ} {ιE : Type} {E : ιE → Type} {α β : Type}
    (f : α → β) (p : ProbOracleComp (sessionSpec m E) α) :
    sessionToDepProg (f <$> p) = f <$> sessionToDepProg p :=
  OracleComp.interpret_map _ f p

/-- `sessionToDepProg` preserves private sampling. -/
theorem sessionToDepProg_sample {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type} (p : ProbComp α) :
    sessionToDepProg (E := E) (m := m) (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  rw [sessionToDepProg, ProbOracleComp.interpret_sample, ← OracleComp.substitute_eq_interpret]
  rfl

/-- `sessionToDepProg` preserves random-coin queries `.inl k`. -/
theorem sessionToDepProg_query_inl {m : ℕ} {ιE : Type} {E : ιE → Type} (k : ℕ) :
    sessionToDepProg
      (OracleComp.query (spec := probOracleSpec (sessionSpec m E)) (.inl k)) =
      OracleComp.query (spec := probOracleSpec (depSessionSpec fun _ : Fin m => E)) (.inl k) :=
  OracleComp.interpret_query _ _

/-- `sessionToDepProg` maps `.inr (j, q)` to `.inr ⟨j, q⟩`. -/
theorem sessionToDepProg_query_inr {m : ℕ} {ιE : Type} {E : ιE → Type} (q : Fin m × ιE) :
    sessionToDepProg
      (OracleComp.query (spec := probOracleSpec (sessionSpec m E)) (.inr q)) =
      OracleComp.query (spec := probOracleSpec (depSessionSpec fun _ : Fin m => E))
        (.inr ⟨q.1, q.2⟩) :=
  OracleComp.interpret_query _ _

/-- Two packages importing the same interface, run side by side behind the sum of their exported
interfaces: each query is answered by the corresponding package, on its own state. -/
@[expose] def par (M₁ : Machine I E₁) (M₂ : Machine I E₂) : Machine I (E₁ ⊕ₒ E₂) where
  State := M₁.State × M₂.State
  init := do
    let s₁ ← M₁.init
    let s₂ ← M₂.init
    return (s₁, s₂)
  handle
    | .inl q, s => (fun x => (x.1, (x.2, s.2))) <$> (M₁.handle q).run s.1
    | .inr q, s => (fun x => (x.1, (s.1, x.2))) <$> (M₂.handle q).run s.2

/-- On the left interface, `par M₁ M₂` runs an activation of `M₁` on its own state. -/
theorem par_handle_inl (M₁ : Machine I E₁) (M₂ : Machine I E₂) (q : ιE₁)
    (s : (par M₁ M₂).State) :
    ((par M₁ M₂).handle (.inl q)).run s =
      (fun x => ((x.1, (x.2, s.2)) : (E₁ ⊕ₒ E₂) (.inl q) × (par M₁ M₂).State)) <$>
        (M₁.handle q).run s.1 :=
  rfl

/-- On the right interface, `par M₁ M₂` runs an activation of `M₂` on its own state. -/
theorem par_handle_inr (M₁ : Machine I E₁) (M₂ : Machine I E₂) (q : ιE₂)
    (s : (par M₁ M₂).State) :
    ((par M₁ M₂).handle (.inr q)).run s =
      (fun x => ((x.1, (s.1, x.2)) : (E₁ ⊕ₒ E₂) (.inr q) × (par M₁ M₂).State)) <$>
        (M₂.handle q).run s.2 :=
  rfl

/-! ### Distinguishing advantage -/

section Advantage

/-- The advantage of the adversary `A` in distinguishing the closed packages `M₀` and `M₁`: the
advantage between the experiments of running `A` against each of them. -/
@[expose] noncomputable def advantage (A : ProbOracleComp E Bool)
    (M₀ M₁ : Machine OracleSpec.empty E) : ℝ≥0 :=
  Experiment.advantage (M₀.run A) (M₁.run A)

@[simp] theorem advantage_self (A : ProbOracleComp E Bool) (M : Machine OracleSpec.empty E) :
    advantage A M M = 0 :=
  Game.advantage_self _

theorem advantage_comm (A : ProbOracleComp E Bool) (M₀ M₁ : Machine OracleSpec.empty E) :
    advantage A M₀ M₁ = advantage A M₁ M₀ :=
  Game.advantage_comm _ _

theorem advantage_le_one (A : ProbOracleComp E Bool) (M₀ M₁ : Machine OracleSpec.empty E) :
    advantage A M₀ M₁ ≤ 1 :=
  Game.advantage_le_one _ _

theorem advantage_triangle (A : ProbOracleComp E Bool) (M₀ M₁ M₂ : Machine OracleSpec.empty E) :
    advantage A M₀ M₂ ≤ advantage A M₀ M₁ + advantage A M₁ M₂ :=
  Game.advantage_triangle _ _ _

/-- The advantage depends on the two packages only through the output distributions that they give
the adversary. -/
theorem advantage_congr {A : ProbOracleComp E Bool} {M₀ M₀' M₁ M₁' : Machine OracleSpec.empty E}
    (h₀ : (M₀.run A).eval = (M₀'.run A).eval) (h₁ : (M₁.run A).eval = (M₁'.run A).eval) :
    advantage A M₀ M₁ = advantage A M₀' M₁' := by
  simp only [advantage, Experiment.advantage, h₀, h₁]

/-- **Reduction.** Distinguishing `R.comp M₀` from `R.comp M₁` is distinguishing `M₀` from `M₁`
by the adversary `R.link A`, which runs `A` against the reduction package `R`. -/
theorem advantage_comp (A : ProbOracleComp E Bool) (R : Machine J E)
    (M₀ M₁ : Machine OracleSpec.empty J) :
    advantage A (R.comp M₀) (R.comp M₁) = advantage (R.link A) M₀ M₁ := by
  simp only [advantage, Machine.run_comp]

/-- **Hybrid argument.** The advantage between the first and the last of a sequence of closed
packages is at most the sum of the advantages between consecutive ones. -/
theorem advantage_le_sum_range (A : ProbOracleComp E Bool) (H : ℕ → Machine OracleSpec.empty E)
    (n : ℕ) :
    advantage A (H 0) (H n) ≤ ∑ i ∈ Finset.range n, advantage A (H i) (H (i + 1)) :=
  Game.advantage_hybrid_le_sum (fun i => ((H i).run A).eval) n

end Advantage

/-! ### State simulation -/

section Simulation

/-- The output distribution of a program run against a closed package: sample the initial state,
then interpret the program with each activation read as a distribution. -/
theorem eval_run (N : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    (N.run program).eval = N.init.eval.bind fun s =>
      ((OracleComp.interpret (m := StateT N.State PMF)
        (fun q state => (Machine.closeProgram (N.handler q state)).eval) program).run s).map
          Prod.fst := by
  rw [Machine.eval_run_eq_bind_closeEval]
  simp only [Machine.closeEval_runFrom_eq_interpret]

/-- Running a wrapped dependent-interface machine `prodOfDep M` on `A` has the same output
distribution as running `M` on `sessionToDepProg A`. -/
theorem eval_run_prodOfDep {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty (depSessionSpec fun _ : Fin m => E))
    (A : ProbOracleComp (sessionSpec m E) α) :
    ((prodOfDep M).run A).eval = (M.run (sessionToDepProg A)).eval := by
  rw [eval_run (prodOfDep M) A, eval_run M (sessionToDepProg A)]
  refine congrArg M.init.eval.bind (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  rw [sessionToDepProg, OracleComp.interpret_interpret]
  refine congrArg (fun h => (OracleComp.interpret (m := StateT M.State PMF) h A).run s)
    (funext fun q => ?_)
  cases q <;>
    · simp only [sumHandler, OracleComp.interpret_query]
      rfl

/-- Running `parFin G` on `A` has the same output distribution as running `parFinDep G` on
`sessionToDepProg A`. -/
theorem eval_run_parFin_eq_dep {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (G : Fin m → Machine OracleSpec.empty E) (A : ProbOracleComp (sessionSpec m E) α) :
    ((parFin G).run A).eval = ((parFinDep (E := fun _ => E) G).run (sessionToDepProg A)).eval :=
  eval_run_prodOfDep (parFinDep (E := fun _ => E) G) A

/-- The output distribution of a program run against a closed package, written with
`ProbOracleComp.runWith`: sample the initial state, then run against the closed activation kernels
`fun q s => Machine.closeEval ((N.handle q).run s)`. -/
theorem eval_run_eq_runWith (N : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    (N.run program).eval = N.init.eval.bind fun s =>
      (ProbOracleComp.runWith (fun q s => Machine.closeEval ((N.handle q).run s)) program s).map
        Prod.fst := by
  rw [Machine.eval_run_eq_bind_closeEval]
  simp only [Machine.closeEval_runFrom]

/-- The output distribution of a program run against a closed package whose initialization returns
`s₀` with probability one: run against the closed activation kernels from `s₀`. -/
theorem eval_run_eq_runWith_of_pure_init (M : Machine OracleSpec.empty E) (s₀ : M.State)
    (hinit : M.init.eval = PMF.pure s₀) (program : ProbOracleComp E α) :
    (M.run program).eval =
      (ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) program
        s₀).map Prod.fst := by
  rw [eval_run_eq_runWith, hinit, PMF.pure_bind]

/-- **State simulation.** Let every state of the closed package `M` be represented by a state of
the closed package `M'`, so that the initial distribution of `M` maps to that of `M'`, and every
activation of `M` maps to the activation of `M'` from the represented state. Then every program has
the same output distribution against `M` and against `M'`. -/
theorem eval_run_eq_of_represent (M M' : Machine OracleSpec.empty E)
    (represent : M.State → M'.State) (init : M.init.eval.map represent = M'.init.eval)
    (step : ∀ q s, (Machine.closeProgram ((M.handle q).run s)).eval.map
        (fun (a, s') => (a, represent s')) =
      (Machine.closeProgram ((M'.handle q).run (represent s))).eval)
    (program : ProbOracleComp E α) : (M.run program).eval = (M'.run program).eval := by
  rw [eval_run_eq_runWith M, eval_run_eq_runWith M', ← init, PMF.bind_map]
  refine congrArg M.init.eval.bind (funext fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [← ProbOracleComp.runWith_map_state _ _ represent step program s, PMF.map_comp]
  rfl

end Simulation

end Cslib.Crypto.Protocols.SSP
