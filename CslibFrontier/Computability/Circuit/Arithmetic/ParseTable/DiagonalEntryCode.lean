/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EffectiveColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ColumnResources

/-!
# An entry circuit for a diagonal seed

The parameter numbering fixes the variables of the graph evaluator. A single
projected circuit works for every row, column, exponent vector and guess.
The same size assumptions bound the evaluation field and the encoded circuit.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent
open CartierRow

/-- Encoded size bound for the projected torus circuit, including its outputs. -/
@[expose] noncomputable def graphTorusCodeBound (k : Type*) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (u S n s h b : ℕ) : ℕ :=
  let E := EvaluationField k p ((p ^ u - 1) * S)
  let W := Nat.clog 2 (Nat.card E)
  let m := n * 2
  let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
  let T := 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (p ^ u - 1)).size + (h + 1) * (4 * W + 4)
  let G := T * (b * (1 + 4 * b ^ 2))
  let X := Nat.clog 2 (((h + 1) * (W + 1) + 1) * b + G + 1)
  let P := Nat.clog 2 p + 2
  2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1)

namespace NativeBoundary

attribute [local instance] degreeIndexFintype

/-- Compile the entry test at a prescribed Frobenius exponent. This keeps the exponent
and graph of the diagonal seed while supplying the dimension and code bounds used to budget
the Cartier stage. The same circuit handles every row, target, exponent vector and guess. -/
theorem exists_diagonal_entry_code {F : Type} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] {n s h a D u S H : ℕ}
    (param : Param (n * 2) s n ≃ Fin h) (B : Module.Basis (Fin a) (ZMod p) F)
    (e : GraphEvaluatorAdvice (Param (n * 2) s n) F)
    (hgrid : Nat.card F ≤ p * max D 1)
    (hu : p ^ u ≤ Nat.card F * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S))) :
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (2 * n + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    let E := EvaluationField F p ((p ^ u - 1) * S)
    let W := Nat.clog 2 (Nat.card E)
    let g := e.equations
    ∃ (axes : Option (Param (n * 2) s n) ≃ Fin (h + 1))
      (b : ℕ) (V' : Module.Basis (Fin b) (ZMod p) E)
      (code : List (ArithOp ℕ × List ℕ) × List ℕ),
      p ^ u ≤ 2 ^ V ∧ b ≤ K + V + Nat.clog 2 (S + 1) ∧
      W ≤ K + V + Nat.clog 2 (S + 1) ∧
      (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) code).length ≤
        graphTorusCodeBound F p u S n s h b ∧
      ∀ (i j : Index (Param (n * 2) s n) (Fin a) H) μ z guess,
        (rawTorusEntryOfIndices axes B u S H W V' i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z) := by
  intro K V E W g
  obtain ⟨hV, hC⟩ := column_grid_power_widths D h (2 * n) H S u hgrid hu
  let : Module.Finite (ZMod p) E := Module.Finite.of_finite
  let b := Module.finrank (ZMod p) E
  let V' := Module.finBasis (ZMod p) E
  have he : Nat.card E = p ^ b := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  have hb : b ≤ K + V + Nat.clog 2 (S + 1) := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <|
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le b).trans (he ▸ hC)
  have hW : Nat.card Eˣ < 2 ^ W := by
    rw [Nat.card_units]
    exact (Nat.sub_lt (Finite.card_pos (α := E)) (by decide)).trans_le
      (Nat.le_pow_clog Nat.one_lt_two _)
  let axes := (Equiv.optionCongr param).trans (finSuccEquiv h).symm
  obtain ⟨M, hM, code, hcode, hc⟩ :=
    exists_raw_graph_torus_entry_code axes B u S H W e.rows e.chart e.displacement V' hW
  have hcard := (Fintype.card_congr param).trans (Fintype.card_fin h)
  simp only [hcard] at hM
  refine ⟨axes, b, V', code, hV, hb, (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hC,
    hcode.trans ?_, hc⟩
  dsimp [graphTorusCodeBound]
  gcongr

end NativeBoundary

end Cslib.Circuits.Arithmetic.ParseTable
