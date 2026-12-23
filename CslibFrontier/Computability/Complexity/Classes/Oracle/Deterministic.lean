/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic

/-!
# Deterministic machines behind polynomial time relative to an oracle

Bridges the deterministic oracle polynomial-time certificates of
`CslibFrontier.Computability.Complexity.Classes.Oracle` (`Cslib.Complexity.IsOraclePolyTimeOn`,
built directly on `Turing.MultiTapeMachine ... Id`) to probabilistic oracle PPT certificates
(`Cslib.Probability.IsOraclePPTOn`, built on `Turing.MultiTapePTM`).

* **Deterministic to probabilistic (`Cslib.Complexity.IsOraclePolyTimeOn.isOraclePPTOn`):** a
  deterministic oracle machine lifts to a fair-coin machine ignoring its coin bit, preserving the
  joint stateful law against every stateful probabilistic oracle.
* **Probabilistic to deterministic (`Cslib.Probability.IsOraclePPTOn.isOraclePolyTimeOn`):** a
  fair-coin machine reproducing a deterministic `WordQueryComp` program against every stateful
  oracle fixes all coins to `false` (`Turing.MultiTapePTM.withCoin`) to obtain a deterministic
  oracle machine agreeing with the program against every deterministic stateful oracle
  (`Cslib.Probability.IsOraclePPTOn.exists_run_pure_false_stateM`), hence equal to it as an
  `OracleComp` tree (`Cslib.OracleComp.eq_of_interpret_stateM_eq`).

Relabelling the finite control states to `Fin m` (`Turing.MultiTapePTM.relabel`,
`Turing.MultiTapePTM.runFrom_relabel`) shows that the deterministic runs behind all certificates
come from countably many machines with control `Fin m`
(`Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false`,
`Cslib.Complexity.IsOraclePolyTimeOn.exists_fin_run_pure_false`), as oracle diagonalizations need.

## Main results

* `Cslib.Complexity.IsOraclePolyTimeOn.isOraclePPTOn`,
  `Cslib.Probability.IsOraclePPTOn.isOraclePolyTimeOn`,
  `Cslib.Complexity.isOraclePolyTimeOn_iff_isOraclePPTOn`: exact equivalence between deterministic
  and probabilistic oracle polynomial-time certificates for deterministic `WordQueryComp` programs.
* `Cslib.Complexity.computableInPolyTimeWithOracle_iff_isOraclePPTOn`,
  `Cslib.Complexity.polyTimeOracleProgram_iff_isOraclePPTOn`: characterizations of
  `ComputableInPolyTimeWithOracle` and `PolyTimeOracleProgram` through `IsOraclePPTOn`.
* `Cslib.Probability.IsOraclePPTOn.exists_run_pure_false_stateM`,
  `Cslib.Probability.IsOraclePPTOn.exists_run_pure_false`,
  `Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false`,
  `Cslib.Complexity.IsOraclePolyTimeOn.exists_fin_run_pure_false`: certificates of deterministic
  programs are deterministic runs of finite machines with a polynomial clock.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.polyBounded_length`: encoded outputs of
  polynomial-time oracle computations have polynomially bounded length.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 3.4
  (oracle Turing machines).
-/

public section

namespace Turing

open Cslib

namespace MultiTapeMachine

variable {k : ℕ} {Symbol State Oracle : Type} {input : List Symbol}

/-- View a deterministic oracle machine as a fair-coin oracle machine that ignores its coin bit. -/
private def toPTM (machine : MultiTapeMachine k Symbol State Oracle Id) :
    MultiTapePTM k Symbol State Oracle where
  initial := machine.initial
  tr state symbol work answer _ := machine.tr state symbol work answer

/-- Ignoring a fresh fair coin on each live step preserves the joint stateful law of a clocked
deterministic oracle machine against every stateful probabilistic oracle. -/
private theorem runWith_runConfigFrom_toPTM {OracleState : Type} [DecidableEq Oracle]
    (machine : MultiTapeMachine k Symbol State Oracle Id)
    (oracle : Oracle × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) (s : OracleState) :
    ProbOracleComp.runWith oracle
        ((toPTM machine).runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op word => ProbOracleComp.query (op, word)) fuel cfg) s =
      ProbOracleComp.runWith oracle
        (OracleComp.interpret ProbOracleComp.query
          (machine.runConfigFrom pure (fun op word => OracleComp.query (op, word))
            fuel cfg)) s := by
  induction fuel generalizing cfg s with
  | zero => rfl
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none => simp [MultiTapePTM.runConfigFrom, runConfigFrom, hs]
    | some state =>
      simp only [MultiTapePTM.runConfigFrom, runConfigFrom, hs, toPTM, bind_map_left, pure_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
        PMF.bind_map, PMF.bind_const, Function.comp_def]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
      | step action symbol move => exact ih _ s
      | query op next =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        exact congrArg (PMF.bind (oracle (op, (cfg.channels op).queryBuffer) s))
          (funext fun res => ih _ res.2)

/-- Running `toPTM machine` as an oracle PTM has the exact stateful law of lifting the
deterministic oracle run into `ProbOracleComp`. -/
private theorem runWith_runOracle_toPTM {OracleState : Type} [DecidableEq Oracle]
    (machine : MultiTapeMachine k Symbol State Oracle Id)
    (oracle : Oracle × List Symbol → StateT OracleState PMF (List Symbol))
    (fuel : ℕ) (input : List Symbol) (s : OracleState) :
    ProbOracleComp.runWith oracle ((toPTM machine).runOracle fuel input) s =
      ProbOracleComp.runWith oracle
        (OracleComp.interpret ProbOracleComp.query
          (machine.run pure (fun op word => OracleComp.query (op, word)) fuel input)) s := by
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom, run, runFrom,
    initialConfig, toPTM, OracleComp.interpret_map, ProbOracleComp.runWith_map]
  exact congrArg (PMF.map (Prod.map (fun final => final.tapes.output) id))
    (runWith_runConfigFrom_toPTM machine oracle fuel (machine.initialConfig input) s)

end MultiTapeMachine

end Turing

namespace Cslib.Probability.IsOraclePPTOn

open Turing Complexity

variable {Operation α β : Type} [DecidableEq Operation] {input : α ↪ List Bool}
  {output : β ↪ List Bool}

omit [DecidableEq Operation] in
/-- A deterministic program against a deterministic stateful oracle returns a point mass. -/
private theorem run_interpret_interpret_query_stateM {σ : Type}
    (step : Operation × List Bool → σ → List Bool × σ)
    (program : WordQueryComp Operation β) (s : σ) :
    (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q s => PMF.pure (step q s)))
      (OracleComp.interpret ProbOracleComp.query program)).run s =
      PMF.pure ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
        program).run s) := by
  rw [OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  induction program using PFunctor.FreeM.induction generalizing s with
  | pure b => rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    exact (PMF.pure_bind _ _).trans (ih _ _)

/-- **Clock-parameterized certificates are deterministic runs, against stateful oracles.** If one
finite machine under a clock `T` reproduces a deterministic program against every stateful oracle,
then fixing all coins to `false` reproduces its `StateM` run against every deterministic stateful
oracle. -/
private theorem exists_run_pure_false_stateM_of_clock {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Operation) {T : α → ℕ}
    {program : α → WordQueryComp Operation β}
    (h : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> OracleComp.interpret ProbOracleComp.query
        (program a)) s =
      ProbOracleComp.runWith oracle (machine.runOracle (T a) (input a)) s) :
    ∀ a (σ : Type) (step : Operation × List Bool → σ → List Bool × σ) (s : σ),
      (OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
          (machine.run (pure false) (fun op word => OracleComp.query (op, word)) (T a)
            (input a))).run s =
        Prod.map output id
          ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
            (program a)).run s) := by
  intro a σ step s
  have hcert := h a σ (fun q s => PMF.pure (step q s)) s
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, StateT.run_map, run_interpret_interpret_query_stateM,
    PMF.monad_map_eq_map, PMF.pure_map] at hcert
  have hmem := MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine false step s
    (T a) (machine.initialConfig (input a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  rw [← PMF.mem_support_pure_iff, Prod.map_def]
  dsimp only [id]
  rw [hcert]
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨_, hmem, rfl⟩

/-- **Clock-parameterized certificates are deterministic runs of countably many machines.** If one
finite machine under any clock `T` reproduces a deterministic oracle program against every stateful
oracle, then relabelling its control states to `Fin m` and fixing all coins to `false` reproduces
the program's `Id` run against every answer function. -/
theorem exists_fin_run_pure_false_of_clock {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Operation) {T : α → ℕ}
    {program : α → WordQueryComp Operation β}
    (h : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> OracleComp.interpret ProbOracleComp.query
        (program a)) s =
      ProbOracleComp.runWith oracle (machine.runOracle (T a) (input a)) s) :
    ∃ (m : ℕ) (finMachine : MultiTapePTM k Bool (Fin m) Operation),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (finMachine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (T a) (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  have := Fintype.ofFinite Control
  refine ⟨Fintype.card Control, machine.relabel (Fintype.equivFin Control), fun a answer => ?_⟩
  rw [MultiTapePTM.run, MultiTapePTM.initialConfig_relabel, MultiTapePTM.runFrom_relabel,
    ← MultiTapePTM.run]
  have hst := congrArg Prod.fst
    (exists_run_pure_false_stateM_of_clock machine h a Unit (fun q s => (answer q, s)) ())
  have e {γ} (p : WordQueryComp Operation γ) : (OracleComp.interpret (m := StateM Unit)
      (fun q => ((fun s => (answer q, s)) : StateM Unit _)) p).run () =
      (OracleComp.interpret (m := Id) answer p, ()) :=
    OracleComp.run_interpret_stateless (m := Id) answer p ()
  rwa [e, e] at hst

/-- **Certificates are deterministic runs, against stateful oracles.** A certificate for a
deterministic program yields a finite machine and a polynomial clock whose run with every coin
fixed to `false` returns, against every deterministic stateful oracle, the encoded result of the
program and the same final state. -/
theorem exists_run_pure_false_stateM {program : α → WordQueryComp Operation β}
    (h : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Operation) (c d : ℕ),
      ∀ a (σ : Type) (step : Operation × List Bool → σ → List Bool × σ) (s : σ),
        (OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
            (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c * ((input a).length + 1) ^ d)
            (input a))).run s =
          Prod.map output id
            ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
              (program a)).run s) := by
  obtain ⟨k, Control, hfinite, machine, c, d, h⟩ := h.exists_halting_polyClock
  exact ⟨k, Control, hfinite, machine, c, d,
    exists_run_pure_false_stateM_of_clock machine fun a State oracle s => by
      simpa only [ProbOracleComp.runWith_map] using (h a State oracle s).1⟩

/-- **Certificates are deterministic runs.** A certificate for a deterministic program yields a
finite machine and a polynomial clock whose run with every coin fixed to `false` returns, against
every answer function, the encoded result of the program. -/
theorem exists_run_pure_false {program : α → WordQueryComp Operation β}
    (h : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Operation) (c d : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c * ((input a).length + 1) ^ d)
            (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨k, Control, hfinite, machine, c, d, h⟩ := exists_run_pure_false_stateM h
  refine ⟨k, Control, hfinite, machine, c, d, fun a answer => ?_⟩
  have h := congrArg Prod.fst (h a Unit (fun q s => (answer q, s)) ())
  have e {γ} (p : WordQueryComp Operation γ) : (OracleComp.interpret (m := StateM Unit)
      (fun q => ((fun s => (answer q, s)) : StateM Unit _)) p).run () =
      (OracleComp.interpret (m := Id) answer p, ()) :=
    OracleComp.run_interpret_stateless (m := Id) answer p ()
  rwa [e, e] at h

/-- **Certificates are deterministic runs of countably many machines.** As
`exists_run_pure_false`, with control states `Fin m`. -/
theorem exists_fin_run_pure_false {program : α → WordQueryComp Operation β}
    (h : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k m : ℕ) (machine : MultiTapePTM k Bool (Fin m) Operation) (c d : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c * ((input a).length + 1) ^ d)
            (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨k, Control, hfinite, machine, c, d, h⟩ := h.exists_halting_polyClock
  obtain ⟨m, finMachine, hrun⟩ :=
    exists_fin_run_pure_false_of_clock machine fun a State oracle s => by
      simpa only [ProbOracleComp.runWith_map] using (h a State oracle s).1
  exact ⟨k, m, finMachine, c, d, hrun⟩

/-- **Probabilistic certificates for deterministic programs yield deterministic certificates.**
Fixing all coins of the fair-coin machine to `false` yields a deterministic oracle machine whose
`OracleComp` tree equals `output <$> program a`. -/
theorem isOraclePolyTimeOn {program : α → WordQueryComp Operation β}
    (h : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    IsOraclePolyTimeOn input output program := by
  have hops := h.finite_operations
  obtain ⟨k, Control, hfinite, machine, c, d, hrun⟩ := exists_run_pure_false_stateM h
  refine ⟨hops, k, Control, hfinite, machine.withCoin false, c, d, fun a => ?_⟩
  refine OracleComp.eq_of_interpret_stateM_eq fun σ step s => ?_
  rw [OracleComp.interpret_map, StateT.run_map, MultiTapePTM.run_withCoin]
  exact (hrun a σ step s).symm

end Cslib.Probability.IsOraclePPTOn

namespace Cslib.Complexity

open Probability Turing Turing.MultiTapeTM

variable {Operation α β : Type} [DecidableEq Operation] {input : α ↪ List Bool}
  {output : β ↪ List Bool}

/-- **Deterministic oracle polynomial-time certificates lift to strict oracle PPT certificates**,
by viewing the deterministic oracle machine as a fair-coin machine that ignores its coins. -/
theorem IsOraclePolyTimeOn.isOraclePPTOn {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyTimeOn input output program) :
    IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a)) := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, hrun⟩ := h
  let _ := hops
  let _ := hfinite
  refine IsOraclePPTOn.of_polyClock machine.toPTM c d fun a State oracle s => ?_
  rw [← ProbOracleComp.runWith_map, ← OracleComp.interpret_map, hrun a,
    MultiTapeMachine.runWith_runOracle_toPTM]

/-- **Deterministic certificates yield fixed-coin `Fin m`-state `MultiTapePTM` runs.** -/
theorem IsOraclePolyTimeOn.exists_fin_run_pure_false {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyTimeOn input output program) :
    ∃ (k m : ℕ) (machine : MultiTapePTM k Bool (Fin m) Operation) (c d : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c * ((input a).length + 1) ^ d)
            (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) :=
  h.isOraclePPTOn.exists_fin_run_pure_false

/-- **Deterministic and probabilistic oracle polynomial-time certificates coincide** on
deterministic `WordQueryComp` programs. -/
theorem isOraclePolyTimeOn_iff_isOraclePPTOn {program : α → WordQueryComp Operation β} :
    IsOraclePolyTimeOn input output program ↔
      IsOraclePPTOn input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) :=
  ⟨IsOraclePolyTimeOn.isOraclePPTOn, IsOraclePPTOn.isOraclePolyTimeOn⟩

/-- `ComputableInPolyTimeWithOracle` is equivalent to the `IsOraclePPTOn` characterization. -/
theorem computableInPolyTimeWithOracle_iff_isOraclePPTOn {A : Set (List Bool)} {f : α → β} :
    ComputableInPolyTimeWithOracle A f input output ↔
      ∃ program : α → WordQueryComp Unit (List Bool),
        IsOraclePPTOn input encBits
          (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
        ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = output (f a) :=
  ⟨fun ⟨p, hc, he⟩ => ⟨p, hc.isOraclePPTOn, he⟩,
   fun ⟨p, hc, he⟩ => ⟨p, hc.isOraclePolyTimeOn, he⟩⟩

/-- `PolyTimeOracleProgram` is equivalent to the `IsOraclePPTOn` characterization. -/
theorem polyTimeOracleProgram_iff_isOraclePPTOn {Admissible : Set (List Bool) → Prop}
    {Spec : (α → β) → Prop} :
    PolyTimeOracleProgram input output Admissible Spec ↔
      ∃ program : α → WordQueryComp Unit (List Bool),
        IsOraclePPTOn input encBits
          (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
        ∀ A : Set (List Bool), Admissible A →
          ∃ g : α → β,
            (∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = output (g a)) ∧
            Spec g :=
  exists_congr fun _ => and_congr_left fun _ => isOraclePolyTimeOn_iff_isOraclePPTOn

/-- A deterministic polynomial-time oracle computation has polynomially bounded encoded output
length. The bound follows from its strict machine certificate, not from an extra promise. -/
theorem ComputableInPolyTimeWithOracle.polyBounded_length {α β : Type}
    {A : Set (List Bool)} {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolyTimeWithOracle A f input output) :
    PolyBounded (fun a => (input a).length) (fun a => (output (f a)).length) := by
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨c, d, hbound⟩ := hcert.length_le
  exact PolyBounded.of_forall_le c d fun a => by
    simpa only [coe_encBits, id_eq, hprogram a] using hbound a (languageOracle A)

end Cslib.Complexity
