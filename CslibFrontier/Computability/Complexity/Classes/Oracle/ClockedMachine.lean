/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic

/-!
# Clocked deterministic oracle machines

Oracle diagonalizations (Baker, Gill and Solovay [BakerGillSolovay1975]; Arora and Barak,
Theorem 3.7 [AroraBarak09]) enumerate the polynomial-time oracle machines and defeat each in turn.
A `Cslib.Complexity.ClockedOracleMachine` is one entry of that enumeration: a fair-coin table with
one oracle channel and control states `Fin m`, together with the constants of its clock
`c * (n + 1) ^ d`. Its run on a word `x` (`Cslib.Complexity.ClockedOracleMachine.run`) fixes every
coin to `false` and stops after `c * (|x| + 1) ^ d` instructions.

There are countably many such machines, and a run makes at most one request per instruction and
writes at most one symbol of a request per instruction, so the number of requests and the length of
each are at most the clock. The enumeration is complete: every certified deterministic oracle
program is reproduced by one machine against every answer function at once
(`Cslib.Complexity.ClockedOracleMachine.exists_run_eq`), so every function computable in polynomial
time relative to an oracle is the output of some machine's run against that oracle.

## Main definitions

* `Cslib.Complexity.ClockedOracleMachine`: a fair-coin oracle machine with control `Fin m` and a
  polynomial clock.
* `Cslib.Complexity.ClockedOracleMachine.clock`, `Cslib.Complexity.ClockedOracleMachine.run`,
  `Cslib.Complexity.ClockedOracleMachine.accept`: its clock, its run on a word with all coins
  `false`, and whether that run outputs the single symbol `true`.
* `Cslib.Complexity.ClockedOracleMachine.acceptsWith`: whether it accepts a word when run against
  the oracle language `A`.

## Main results

* `Cslib.Complexity.ClockedOracleMachine.length_queriesWith_run_le`,
  `Cslib.Complexity.ClockedOracleMachine.length_le_of_mem_queriesWith_run`: a run makes at most
  as many requests as its clock, each of at most that many symbols.
* `Cslib.Complexity.ClockedOracleMachine.monotone_clock`: the clock is monotone in the length of
  the input.
* `Cslib.Complexity.ClockedOracleMachine.interpret_run_congr_of_agree`,
  `Cslib.Complexity.ClockedOracleMachine.interpret_accept_congr_of_agree`: locality of a run, and of
  an accepting run: languages that agree on the words of length at most the clock give the same
  result.
* `Cslib.Complexity.ClockedOracleMachine.exists_run_eq`: every certified deterministic oracle
  program is the run of a clocked machine, against every answer function.
* `Cslib.Complexity.ClockedOracleMachine.exists_interpret_run_eq`,
  `Cslib.Complexity.ClockedOracleMachine.exists_interpret_accept_eq`: every function, and every
  decider, computable in polynomial time relative to `B` is a clocked machine run against `B`.

## References

* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing Encoding Probability

/-- A clocked deterministic oracle machine: a fair-coin table with `tapes` work tapes, control
states `Fin states` and one oracle channel, together with the constants of its clock
`clockCoeff * (n + 1) ^ clockDegree` on inputs of length `n`. Its runs fix every coin to `false`.
The polynomial-time oracle machines of diagonalization arguments are enumerated by this type. -/
structure ClockedOracleMachine where
  /-- The number of work tapes. -/
  tapes : ℕ
  /-- The number of control states. -/
  states : ℕ
  /-- The transition table, with control `Fin states` and a single oracle channel. -/
  machine : MultiTapePTM tapes Bool (Fin states) Unit
  /-- The coefficient `c` of the clock `c * (n + 1) ^ d`. -/
  clockCoeff : ℕ
  /-- The exponent `d` of the clock `c * (n + 1) ^ d`. -/
  clockDegree : ℕ

namespace ClockedOracleMachine

/-- Clocked oracle machines as a Σ-type of their components. -/
private def equivSigma : ClockedOracleMachine ≃
    Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ where
  toFun M := ⟨M.tapes, M.states, M.machine, M.clockCoeff, M.clockDegree⟩
  invFun := fun ⟨k, m, machine, c, d⟩ => ⟨k, m, machine, c, d⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are countably many clocked oracle machines, so oracles can diagonalize against all of
them. -/
instance : Countable ClockedOracleMachine :=
  Countable.of_equiv _ equivSigma.symm

/-- The clock `c * (n + 1) ^ d` of a machine on inputs of length `n`. -/
@[expose] def clock (M : ClockedOracleMachine) (n : ℕ) : ℕ :=
  M.clockCoeff * (n + 1) ^ M.clockDegree

/-- The clock is polynomially bounded. -/
@[fun_prop] theorem polynomiallyBounded_clock (M : ClockedOracleMachine) :
    PolynomiallyBounded M.clock :=
  PolynomiallyBounded.of_forall_le _ _ fun _ => le_rfl

/-- The run of a machine on the word `x` with every coin `false`, for `M.clock x.length`
instructions; its result is the output word. -/
@[expose] def run (M : ClockedOracleMachine) (x : List Bool) : WordQueryComp Unit (List Bool) :=
  M.machine.run (pure false) (fun op word => OracleComp.query (op, word)) (M.clock x.length) x

/-- Whether the run of a machine on the word `x` outputs the single symbol `true`. -/
@[expose] def accept (M : ClockedOracleMachine) (x : List Bool) : WordQueryComp Unit Bool :=
  (fun out => decide (out = [true])) <$> M.run x

/-- Whether the clocked oracle machine accepts the word `u`, run against the oracle language
`A`. -/
@[expose] noncomputable def acceptsWith (N : ClockedOracleMachine) (A : Set (List Bool))
    (u : List Bool) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle A) (N.accept u)

/-- Testing the output makes no request: an accepting run asks what the run asks. -/
@[simp] theorem queriesWith_accept (M : ClockedOracleMachine) (x : List Bool)
    (answer : Unit × List Bool → List Bool) :
    OracleComp.queriesWith answer (M.accept x) = OracleComp.queriesWith answer (M.run x) :=
  OracleComp.queriesWith_map ..

/-- **A run makes at most one request per instruction**, against every answer function. -/
theorem length_queriesWith_run_le (M : ClockedOracleMachine) (x : List Bool)
    (answer : Unit × List Bool → List Bool) :
    (OracleComp.queriesWith answer (M.run x)).length ≤ M.clock x.length := by
  simp only [run, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact MultiTapeMachine.length_queriesWith_runConfigFrom_le M.machine
    (fun choices => choices false) _ _ _

/-- **A run writes at most one symbol of a request per instruction**, so every word it requests
has at most as many symbols as its clock, against every answer function. -/
theorem length_le_of_mem_queriesWith_run (M : ClockedOracleMachine) (x : List Bool)
    (answer : Unit × List Bool → List Bool) (q : Unit × List Bool)
    (hq : q ∈ OracleComp.queriesWith answer (M.run x)) :
    q.2.length ≤ M.clock x.length := by
  simp only [run, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map] at hq
  simpa using MultiTapeMachine.length_le_of_mem_queriesWith_runConfigFrom M.machine
    (fun choices => choices false) _ _ _ 0 (by simp [MultiTapeMachine.initialConfig]) q hq

/-- The clock of a machine is monotone in the length of the input. -/
theorem monotone_clock (M : ClockedOracleMachine) : Monotone M.clock := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- **Locality of a run.** Languages that agree on the words of length at most the clock of a
machine give the same run of the machine on a word. -/
theorem interpret_run_congr_of_agree (M : ClockedOracleMachine) (x : List Bool)
    {A B : Set (List Bool)} (h : ∀ w : List Bool, w.length ≤ M.clock x.length → (w ∈ B ↔ w ∈ A)) :
    OracleComp.interpret (m := Id) (languageOracle B) (M.run x) =
      OracleComp.interpret (m := Id) (languageOracle A) (M.run x) :=
  (interpret_languageOracle_congr (M.run x) fun q hq =>
    h q.2 (M.length_le_of_mem_queriesWith_run x _ q hq)).1

/-- **Locality of an accepting run**: see `ClockedOracleMachine.interpret_run_congr_of_agree`. -/
theorem interpret_accept_congr_of_agree (M : ClockedOracleMachine) (x : List Bool)
    {A B : Set (List Bool)} (h : ∀ w : List Bool, w.length ≤ M.clock x.length → (w ∈ B ↔ w ∈ A)) :
    OracleComp.interpret (m := Id) (languageOracle B) (M.accept x) =
      OracleComp.interpret (m := Id) (languageOracle A) (M.accept x) := by
  rw [accept, OracleComp.interpret_map, OracleComp.interpret_map,
    interpret_run_congr_of_agree M x h]

/-- **Every certified deterministic oracle program is a clocked machine.** For a program whose
fair-coin interpretation has a strict polynomial-time certificate, some clocked machine, run on
the input word of any argument, returns the encoded result of the program against every answer
function. -/
theorem exists_run_eq {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Unit β}
    (h : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ M : ClockedOracleMachine, ∀ a (answer : Unit × List Bool → List Bool),
      OracleComp.interpret (m := Id) answer (M.run (input a)) =
        output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨k, m, machine, c, d, hrun⟩ := h.exists_fin_run_pure_false
  exact ⟨⟨k, m, machine, c, d⟩, hrun⟩

/-- **A function computable relative to `B` is a clocked machine**: some clocked machine, run
against `B` on the input word of any argument, returns the encoding of the value there. -/
theorem exists_interpret_run_eq {α β : Type} {input : α ↪ List Bool} {enc : β ↪ List Bool}
    {B : Set (List Bool)} {f : α → β} (hf : ComputableInPolyTimeWithOracle B f input enc) :
    ∃ M : ClockedOracleMachine, ∀ a,
      OracleComp.interpret (m := Id) (languageOracle B) (M.run (input a)) = enc (f a) := by
  obtain ⟨program, hcertificate, hprogram⟩ := hf
  obtain ⟨M, hM⟩ := exists_run_eq hcertificate.isOraclePPTOn
  exact ⟨M, fun a => (hM a _).trans (hprogram a)⟩

/-- **A decider relative to `B` is a clocked machine**: some clocked machine, run against `B` on
the input word of any argument, accepts exactly when the function is `true` there. -/
theorem exists_interpret_accept_eq {α : Type} {input : α ↪ List Bool} {B : Set (List Bool)}
    {f : α → Bool} (hf : ComputableInPolyTimeWithOracle B f input encBool) :
    ∃ M : ClockedOracleMachine, ∀ a,
      OracleComp.interpret (m := Id) (languageOracle B) (M.accept (input a)) = f a := by
  obtain ⟨M, h⟩ := exists_interpret_run_eq hf
  refine ⟨M, fun a => ?_⟩
  rw [accept, OracleComp.interpret_map, h a]
  change decide (encBool (f a) = [true]) = f a
  cases f a <;> rfl

end ClockedOracleMachine

end Cslib.Complexity
