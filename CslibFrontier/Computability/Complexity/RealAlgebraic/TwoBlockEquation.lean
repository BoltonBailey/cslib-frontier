/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
public import CslibFrontier.Computability.Complexity.RealAlgebraic.Controlled
public import CslibFrontier.Logics.RealArithmetic.FormulaEquation
import CslibFrontier.Computability.Complexity.RealAlgebraic.ControlledCoordinateLift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Logics.RealArithmetic.TokenEvaluationPolyTime

/-!
# Counterexample equations for two-block real sentences

Place the universal coordinates and the equation witnesses before the existential
coordinates, as required by the controlled two-block zero test. For each fixed
existential assignment, the equation has a zero exactly when the matrix fails on
some universal assignment. The padding in the decoded matrix may include unused
existential coordinates, so witnesses are placed by their role, independently of
the length of the original matrix word.
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Cslib.Logic.RealArithmetic MvPolynomial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def matrixEquationCoordinate (r : ℕ) (word : List Bool) :
    Fin (formulaEquationArity word) → Fin (formulaEquationArity word + r) :=
  Fin.addCases
    (Fin.addCases (Fin.natAdd (formulaEquationArity word)) (Fin.castAdd r ∘ Fin.castAdd _) ∘
      Fin.castLE (Nat.le_add_left word.length r))
    (Fin.castAdd r ∘ Fin.natAdd word.length)

/-- The equation for a false matrix, with its universal and witness coordinates first
and its `r` existential coordinates last. -/
noncomputable def twoBlockMatrixPolynomial (r : ℕ) (word : List Bool) :
    MvPolynomial (Fin (formulaEquationArity word + r)) ℤ :=
  rename (matrixEquationCoordinate r word) (formulaWordEquation false word).toPolynomial

private theorem matrixEquationPoint_input {r : ℕ} {word : List Bool} (x : Fin r → ℝ)
    (z : Fin (formulaEquationArity word) → ℝ) :
    (Fin.addCases z x ∘ matrixEquationCoordinate r word) ∘ Fin.castAdd _ =
      Fin.addCases x (z ∘ Fin.castAdd _) ∘ Fin.castLE (Nat.le_add_left word.length r) := by
  funext i
  simp only [Function.comp_apply, matrixEquationCoordinate, Fin.addCases_left]
  generalize Fin.castLE (Nat.le_add_left word.length r) i = j
  refine Fin.addCases ?_ ?_ j <;> intro index
  · simp
  · simp [Function.comp_def]

/-- A fixed existential assignment makes the matrix true for all universal assignments
exactly when the equation has no zero over the universal and witness coordinates. -/
theorem mem_existsForallWordMatrix_iff_forall_ne_zero {r : ℕ} {word : List Bool}
    (x : Fin r → ℝ) :
    x ∈ (existsForallWordMatrix r word).existsForallSolutionSet ↔
      ∀ z : Fin (formulaEquationArity word) → ℝ,
        eval₂ (Int.castRingHom ℝ) (Fin.addCases z x) (twoBlockMatrixPolynomial r word) ≠ 0 := by
  simp only [existsForallWordMatrix, Formula.existsForallSolutionSet, Set.mem_ofPred_eq,
    Formula.solutionSet_rename, Set.mem_preimage, twoBlockMatrixPolynomial, eval₂_rename,
    Term.eval_toPolynomial]
  constructor
  · intro hx z hzero
    have h := (formulaWordEquation_eval_zero_iff false word _).mp ⟨_, rfl, hzero⟩
    exact h (matrixEquationPoint_input x z ▸ hx (z ∘ Fin.castAdd _))
  · intro hz u
    by_contra hu
    obtain ⟨y, hy, hzero⟩ := (formulaWordEquation_eval_zero_iff false word _).mpr hu
    let z : Fin (formulaEquationArity word) → ℝ := Fin.addCases u (y ∘ Fin.natAdd word.length)
    have hrestrict : z ∘ Fin.castAdd _ = u := by
      funext i
      simp [z]
    have hpoint : Fin.addCases z x ∘ matrixEquationCoordinate r word = y := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro j
      · have hleft := matrixEquationPoint_input x z
        rw [hrestrict] at hleft
        exact congrFun (hleft.trans hy.symm) j
      · simp [matrixEquationCoordinate, Function.comp_def, z]
    exact hz z (hpoint.symm ▸ hzero)

private noncomputable def falseEquationWord (word : List Bool) : List Bool :=
  encTerm _ (formulaWordEquation false word)

private noncomputable def falseEquationControlled :
    Controlled (fun word => (formulaWordEquation false word).toPolynomial) encBits 0 where
  arity_computable := formulaEquationArity_polyTime
  degreeBound word := (falseEquationWord word).length
  degree_computable :=
    unary_to_binary.comp (length_bits.comp (formulaWordEquation_polyTime false))
  degree_le word := (formulaWordEquation false word).toPolynomial_bounds.1
  massExponent word := (falseEquationWord word).length
  mass_computable :=
    unary_to_binary.comp (length_bits.comp (formulaWordEquation_polyTime false))
  mass_le word := (formulaWordEquation false word).toPolynomial_bounds.2
  cutoff := fun _ => 0
  cutoff_computable := .const 0
  evaluate q := (Term.evalTermWord (max q.2.1 1) q.2.2 (falseEquationWord q.1)).getD 0
  evaluate_mem := by
    let data := encPair encNat (encList encNat)
    have hword := (formulaWordEquation_polyTime false).comp (fst encBits data)
    have hargs := snd encBits data
    have hmod := binary_max' ((fst encNat (encList encNat)).comp hargs) (.const 1)
    have hpoint := (snd encNat (encList encNat)).comp hargs
    exact CountingFunction.of_polyTime (optionGetDWithInput
      (Term.evalTermWord_polyTime hmod (fun _ => by positivity) hpoint hword) (.const 0))
  evaluate_eq word p point hp _ := by
    rw [max_eq_left hp.one_lt.le, falseEquationWord, Term.evalTermWord_encTerm, Option.getD_some,
      Term.evalResidue_eq hp.pos, evaluation]

private def matrixAddress (r n arity i : ℕ) : ℕ :=
  if i < n then
    if i < r then arity + i else i - r
  else i

private theorem matrixAddress_coordinate (r : ℕ) (word : List Bool)
    (i : Fin (formulaEquationArity word)) :
    matrixAddress r word.length (formulaEquationArity word) i.val =
      (matrixEquationCoordinate r word i).val := by
  refine Fin.addCases ?_ ?_ i <;> intro j
  · simp only [matrixAddress, Fin.val_castAdd, j.isLt, ite_true, matrixEquationCoordinate,
      Fin.addCases_left, Function.comp_apply]
    set k := Fin.castLE (Nat.le_add_left word.length r) j
    change (if k.val < r then _ + k.val else k.val - r) = _
    clear_value k
    refine Fin.addCases ?_ ?_ k <;> intro index
    · simp [index.isLt]
    · simp [Nat.not_lt.mpr (Nat.le_add_right _ _), Function.comp_def]
  · simp [matrixAddress, matrixEquationCoordinate, Function.comp_def]

/-- The decoded matrix polynomial has uniformly polynomial-time modular evaluation
and polynomial-time arity, degree and coefficient mass bounds. -/
noncomputable def twoBlockMatrixControlled :
    Controlled (fun q : ℕ × List Bool => twoBlockMatrixPolynomial q.1 q.2)
      (encPair encUnary encBits) 0 := by
  let enc := encPair encUnary encBits
  have hr := fst encUnary encBits
  have hw := snd encUnary encBits
  have ha := formulaEquationArity_polyTime.comp hw
  have hq := fst enc encUnary
  have hi := unary_to_binary.comp (snd enc encUnary)
  have hr' := unary_to_binary.comp (hr.comp hq)
  have hn' := unary_to_binary.comp (length_bits.comp (hw.comp hq))
  have ha' := unary_to_binary.comp (ha.comp hq)
  have haddress : ComputableInPolyTime
      (fun (q, i) => matrixAddress q.1 q.2.length (formulaEquationArity q.2) i)
      (encPair enc encUnary) encNat :=
    ite_decide (binary_lt' hi hn')
      (ite_decide (binary_lt' hi hr') (binary_add' ha' hi) (binary_sub' hi hr'))
      hi
  exact (falseEquationControlled.preprocess Prod.snd hw).renameByAddress (unary_add' ha hr)
    (fun q => matrixEquationCoordinate q.1 q.2) _ haddress
    (fun q => matrixAddress_coordinate q.1 q.2)

end Cslib.Complexity.RealAlgebraic
