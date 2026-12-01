/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.WireNumber
public import CslibFrontier.Logics.RealArithmetic.Basic
import CslibFrontier.Computability.Circuit.Program

/-!
# Gate equations for shared real arithmetic circuits

Each gate contributes one equation relating its value to its argument wires.
The coordinates are the program inputs followed by the gates in program order.
The equations uniquely determine the gate values once the input coordinates
are fixed. Their terms refer directly to shared wires.

This adapts the gate equations and trace correctness of
`LeanCanny.CountingHierarchy.RealCircuit` at
`970f28a5ecefc1327402ade16c068aa4b1b2c183` to the CSLib circuit API.
-/

public section

namespace Cslib.Circuits.Program

open Cslib.Logic.RealArithmetic

variable {n g : ℕ}

private def realLineTerm (line : Line (arithSignature ℤ) n g) : Term (n + g) :=
  match line with
  | ⟨.add, wires⟩ => .add (.var (Wire.equivFin n g (wires 0))) (.var (Wire.equivFin n g (wires 1)))
  | ⟨.mul, wires⟩ => .mul (.var (Wire.equivFin n g (wires 0))) (.var (Wire.equivFin n g (wires 1)))
  | ⟨.const c, _⟩ => .const c

private theorem eval_realLineTerm (line : Line (arithSignature ℤ) n g)
    (point : Fin (n + g) → ℝ) :
    (realLineTerm line).eval point =
      arithInterpretationWith ℤ (Int.cast : ℤ → ℝ) line.op
        (point ∘ Wire.equivFin n g ∘ line.wires) := by
  obtain ⟨op, wires⟩ := line
  cases op <;> rfl

/-- The gate coordinate minus its operation on its immediate argument wires. -/
def realGateEquation (program : Program (arithSignature ℤ) n g) (gate : Fin g) : Term (n + g) :=
  .add (.var (Fin.natAdd n gate)) (.mul (.const (-1)) (realLineTerm (program.lines gate)))

private theorem eval_realGateEquation_eq_zero_iff (program : Program (arithSignature ℤ) n g)
    (point : Fin (n + g) → ℝ) (gate : Fin g) :
    (program.realGateEquation gate).eval point = 0 ↔
      (point ∘ Wire.equivFin n g) (.gate gate) =
        arithInterpretationWith ℤ (Int.cast : ℤ → ℝ) (program.lines gate).op
          (point ∘ Wire.equivFin n g ∘ (program.lines gate).wires) := by
  change point (Fin.natAdd n gate) + ((-1 : ℤ) : ℝ) *
      (realLineTerm (program.lines gate)).eval point = 0 ↔ _
  rw [eval_realLineTerm]
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero,
    Function.comp_apply, Wire.equivFin_gate]

/-- The simultaneous zeros of the shallow gate equations are exactly the program traces
with the indicated input coordinates. -/
theorem forall_eval_realGateEquation_eq_zero_iff (program : Program (arithSignature ℤ) n g)
    (point : Fin (n + g) → ℝ) :
    (∀ gate, (program.realGateEquation gate).eval point = 0) ↔
      point ∘ Wire.equivFin n g =
        program.trace (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (point ∘ Fin.castAdd g) := by
  constructor
  · intro h
    exact eq_trace_of_forall_gate (fun _ => rfl)
      fun gate => (eval_realGateEquation_eq_zero_iff program point gate).mp (h gate)
  · intro h gate
    rw [eval_realGateEquation_eq_zero_iff, ← Function.comp_assoc, h]
    exact program.trace_gate _ _ gate

/-- Conjoin one shallow equation per gate, in program order. -/
@[expose] def realGateGuard (program : Program (arithSignature ℤ) n g) : Formula (n + g) :=
  (List.finRange g).foldr (fun gate rest => .and (.eqZero (program.realGateEquation gate)) rest)
    (.not .false)

private theorem mem_realGateGuard_iff_trace (program : Program (arithSignature ℤ) n g)
    (point : Fin (n + g) → ℝ) :
    point ∈ program.realGateGuard.solutionSet ↔
      point ∘ Wire.equivFin n g =
        program.trace (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (point ∘ Fin.castAdd g) := by
  rw [← program.forall_eval_realGateEquation_eq_zero_iff]
  have h (gates : List (Fin g)) :
      point ∈ (gates.foldr (fun gate rest =>
        Formula.and (.eqZero (program.realGateEquation gate)) rest)
        (Formula.not .false)).solutionSet ↔
        ∀ gate ∈ gates, (program.realGateEquation gate).eval point = 0 := by
    induction gates with
    | nil => simp [Formula.solutionSet]
    | cons gate rest ih =>
      simp only [List.foldr_cons, Formula.solutionSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [ih, List.forall_mem_cons]
  simp only [realGateGuard, h, List.mem_finRange, true_implies]

/-- With the inputs fixed, the unique extension satisfying the gate guard is the
program's real evaluation. -/
theorem append_mem_realGateGuard_iff (program : Program (arithSignature ℤ) n g)
    (input : Fin n → ℝ) (values : Fin g → ℝ) :
    Fin.append input values ∈ program.realGateGuard.solutionSet ↔
      values = program.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) input := by
  rw [mem_realGateGuard_iff_trace]
  have hinput : Fin.append input values ∘ Fin.castAdd g = input := by
    funext i
    simp
  rw [hinput]
  constructor
  · intro h
    funext j
    simpa only [Function.comp_apply, Wire.equivFin_gate, Fin.append_right, trace_gateWire,
      gateFunction] using congrFun h (.gate j)
  · intro h
    subst values
    funext wire
    cases wire <;> simp [Program.trace, Wire.elim]

/-- A matrix is satisfiable on the circuit's real executions exactly when it is
satisfiable together with the gate guard. -/
theorem exists_append_eval_mem_iff (program : Program (arithSignature ℤ) n g)
    (matrix : Formula (n + g)) :
    (∃ input : Fin n → ℝ,
      Fin.append input (program.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) input) ∈
        matrix.solutionSet) ↔ (Formula.and program.realGateGuard matrix).solutionSet.Nonempty := by
  constructor
  · rintro ⟨input, h⟩
    exact ⟨_, (program.append_mem_realGateGuard_iff input _).mpr rfl, h⟩
  · rintro ⟨point, hguard, hmatrix⟩
    let input := point ∘ Fin.castAdd g
    let values := point ∘ Fin.natAdd n
    have hp : Fin.append input values = point := Fin.append_castAdd_natAdd
    have hv := (program.append_mem_realGateGuard_iff input values).mp (hp.symm ▸ hguard)
    exact ⟨input, hv ▸ (hp.symm ▸ hmatrix)⟩

/-- Quantify the circuit's gate values under the gate guard. The existential
coordinates stay first and all gate coordinates join the universal block. -/
@[expose] def realUniversalMatrix {r s : ℕ} (program : Program (arithSignature ℤ) (r + s) g)
    (matrix : Formula ((r + s) + g)) : Formula (r + (s + g)) :=
  (Formula.or (.not program.realGateGuard) matrix).rename (Fin.cast (Nat.add_assoc r s g))

/-- On every fixed existential assignment, the guarded matrix is true for all
universal and gate coordinates exactly when the matrix holds on every real execution. -/
theorem mem_realUniversalMatrix_iff {r s : ℕ} (program : Program (arithSignature ℤ) (r + s) g)
    (matrix : Formula ((r + s) + g)) (x : Fin r → ℝ) :
    x ∈ (program.realUniversalMatrix matrix).existsForallSolutionSet ↔
      ∀ y : Fin s → ℝ, Fin.append (Fin.append x y)
        (program.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (Fin.append x y)) ∈
          matrix.solutionSet := by
  have hguard (z : Fin (s + g) → ℝ) :
      Fin.append x z ∈ (program.realUniversalMatrix matrix).solutionSet ↔
      let input := Fin.append x (z ∘ Fin.castAdd g)
      let values := z ∘ Fin.natAdd s
      values = program.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) input →
        Fin.append input values ∈ matrix.solutionSet := by
    let input := Fin.append x (z ∘ Fin.castAdd g)
    let values := z ∘ Fin.natAdd s
    have hp : Fin.append input values = Fin.append x z ∘ Fin.cast (Nat.add_assoc r s g) := by
      rw [Fin.append_assoc]
      simp only [values, Function.comp_def, Fin.append_castAdd_natAdd]
    rw [realUniversalMatrix, Formula.solutionSet_rename, Set.mem_preimage, ← hp]
    change (¬ Fin.append input values ∈ program.realGateGuard.solutionSet ∨
      Fin.append input values ∈ matrix.solutionSet) ↔ _
    rw [program.append_mem_realGateGuard_iff]
    tauto
  constructor
  · intro h y
    let values := program.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (Fin.append x y)
    have hz := (hguard (Fin.append y values)).mp (h (Fin.append y values))
    have hleft : Fin.append y values ∘ Fin.castAdd g = y := by
      funext i
      simp
    have hright : Fin.append y values ∘ Fin.natAdd s = values := by
      funext i
      simp
    simpa only [hleft, hright, values, true_implies] using hz
  · intro h z
    apply (hguard z).mpr
    dsimp only
    intro hz
    rw [hz]
    exact h (z ∘ Fin.castAdd g)

end Cslib.Circuits.Program
