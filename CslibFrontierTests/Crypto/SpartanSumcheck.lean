/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Spartan R1CS-to-Sumcheck Polynomial IOP

External-module tests for `CslibFrontier.Crypto.Protocols.SpartanSumcheck` (compiled without
`import all`):

* `mleDirectPCS`: transparent multilinear `PolyCommitScheme` over `MvPolynomial (Fin s) F`
  satisfying `EvalComplete`, `OpenValueCorrect`, and `EvaluationBinding`.
* `spartanExampleR1CS`, `spartanExampleSatWitness`, `spartanExampleUnsatWitness`: concrete
  4-constraint cubic R1CS instance over `ZMod 17` (`s = 2`) with checked satisfiability
  (`spartanExample_sat`), non-satisfiability (`spartanExample_unsat`), perfect completeness
  (`spartanExample_complete`), and explicit `13 / 17` soundness bound (`spartanExample_sound_le`).
-/

public section

namespace CslibFrontierTests.Crypto.SpartanSumcheck

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.Spartan

/-- Transparent multilinear polynomial commitment scheme over `MvPolynomial (Fin s) F`. -/
noncomputable def mleDirectPCS (F : Type) [CommRing F] (s : ℕ) :
    PolyCommitScheme (MvPolynomial (Fin s) F) Unit (Fin s → F) F (MvPolynomial (Fin s) F) Unit
    where
  eval p z := MvPolynomial.eval z p
  ValidPoly p := ∀ i : Fin s, p.degreeOf i ≤ 1
  commit p _ := p
  openEval p _ z := { value := MvPolynomial.eval z p, proof := () }
  verifyEval c z y _ :=
    letI := Classical.propDecidable ((∀ i : Fin s, c.degreeOf i ≤ 1) ∧ MvPolynomial.eval z c = y)
    decide ((∀ i : Fin s, c.degreeOf i ≤ 1) ∧ MvPolynomial.eval z c = y)

private lemma mleDirectPCS_evalComplete (F : Type) [CommRing F] (s : ℕ) :
    (mleDirectPCS F s).EvalComplete := by
  intro p _ z hp
  refine ⟨rfl, ?_⟩
  simp only [mleDirectPCS, decide_eq_true_eq]
  exact ⟨hp, trivial⟩

private lemma mleDirectPCS_openValueCorrect (F : Type) [CommRing F] (s : ℕ) :
    (mleDirectPCS F s).OpenValueCorrect :=
  fun _ _ _ _ => rfl

private lemma mleDirectPCS_evaluationBinding (F : Type) [CommRing F] (s : ℕ) :
    (mleDirectPCS F s).EvaluationBinding := by
  intro c z y₁ π₁ y₂ π₂ hv₁ hv₂
  simp only [mleDirectPCS, decide_eq_true_eq] at hv₁ hv₂
  exact hv₁.2.symm.trans hv₂.2

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete 4-constraint cubic R1CS instance over `ZMod 17` (`s = 2`). -/
def spartanExampleR1CS : SpartanR1CS (ZMod 17) 2 where
  A x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  false, true  => 1
    | true,  false, true,  false => 1
    | true,  true,  true,  true  => 1
    | true,  true,  false, true  => 1
    | _,     _,     _,     _     => 0
  B x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  false, true  => 1
    | true,  false, false, true  => 1
    | true,  true,  false, false => 1
    | _,     _,     _,     _     => 0
  C x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  true,  false => 1
    | true,  false, true,  true  => 1
    | true,  true,  false, false => 13
    | _,     _,     _,     _     => 0

/-- Satisfying witness `(1, 3, 9, 10)` for `spartanExampleR1CS`. -/
def spartanExampleSatWitness : (Fin 2 → Bool) → ZMod 17 :=
  fun y => match y 0, y 1 with
    | false, false => 1
    | false, true  => 3
    | true,  false => 9
    | true,  true  => 10

/-- Unsatisfying witness `(1, 3, 9, 11)` for `spartanExampleR1CS`. -/
def spartanExampleUnsatWitness : (Fin 2 → Bool) → ZMod 17 :=
  fun y => match y 0, y 1 with
    | false, false => 1
    | false, true  => 3
    | true,  false => 9
    | true,  true  => 11

theorem spartanExample_sat : spartanExampleR1CS.Sat spartanExampleSatWitness := by
  have h : ∀ x : Fin 2 → Bool,
      matVec spartanExampleR1CS.A spartanExampleSatWitness x *
        matVec spartanExampleR1CS.B spartanExampleSatWitness x =
      matVec spartanExampleR1CS.C spartanExampleSatWitness x := by
    decide
  exact h

theorem spartanExample_unsat : ¬ spartanExampleR1CS.Sat spartanExampleUnsatWitness := by
  intro h
  have h2 := h ![true, false]
  revert h2
  decide

theorem spartanExample_complete :
    (spartanIOP (mleDirectPCS (ZMod 17) 2) spartanExampleR1CS spartanExampleSatWitness ()).Complete
      World.plain (fun _ _ => spartanExampleR1CS.Sat spartanExampleSatWitness) Accept 0 := by
  exact spartanIOP_complete (mleDirectPCS (ZMod 17) 2) (fun _ _ => rfl)
    (mleDirectPCS_evalComplete (ZMod 17) 2) (mleDirectPCS_openValueCorrect (ZMod 17) 2)
    spartanExampleR1CS spartanExampleSatWitness () (degreeOf_multilinearExtension_le_one _)

theorem spartanExample_sound_le {α : Type} :
    ∀ P : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec (ZMod 17) Unit 2) α),
      ((World.plain.eval
          ((spartanVerifier (mleDirectPCS (ZMod 17) 2) spartanExampleR1CS
              ((mleDirectPCS (ZMod 17) 2).commit
                (multilinearExtension spartanExampleUnsatWitness) ())).execute ()
            P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
        (13 : ℝ) / 17 := by
  intro P
  have h := spartanIOP_sound_le (mleDirectPCS (ZMod 17) 2) (fun _ _ => rfl)
    (mleDirectPCS_evalComplete (ZMod 17) 2) (mleDirectPCS_evaluationBinding (ZMod 17) 2)
    spartanExampleR1CS spartanExampleUnsatWitness ()
    (degreeOf_multilinearExtension_le_one _)
    spartanExample_unsat P
  refine h.trans_eq ?_
  rw [ZMod.card 17]
  norm_num

end CslibFrontierTests.Crypto.SpartanSumcheck
