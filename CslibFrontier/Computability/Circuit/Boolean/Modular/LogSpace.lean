/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract
public import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.FinCases

/-!
# Linear-space code certificates for modular Boolean arithmetic and matrix combinators

This module certifies `Circuit.LinearSpaceCode` for the existing De Morgan carry-save,
carry-lookahead, and modular arithmetic circuits (`csa3to2`, `csa4to2`, `reducePairs`,
`carryLookahead`, `Modular.partialProduct`, `Modular.subtract`), and composes them into single-tree
modular arithmetic, matrix, and binary-exponentiation combinators:

* `Cslib.Circuits.Boolean.zeroOne`: constant `[false, true]` bit-pair circuit.
* `Cslib.Circuits.Boolean.Modular.sumWords`: sum of `k` `w`-bit words modulo `2 ^ w`.
* `Cslib.Circuits.Boolean.Modular.dotProduct`: single-tree inner product of two `k`-word vectors
  modulo `2 ^ w` via `Modular.partialProduct` and balanced carry-save reduction. This parallel
  construction sits alongside the two-stage `Cslib.Circuits.Boolean.Modular.innerProduct`
  (`CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct`, which multiplies word-by-word
  via `Modular.multiply` and then sums):
  flattening all `k * w` partial products into one `csa4to2` tree and one `carryLookahead` yields
  sharper depth (`12 * Nat.clog 2 (k * w) + 2 * Nat.size w + 8` vs
  `17 + 16 * Nat.clog 2 (w + 1) + 12 * Nat.clog 2 k`) and size (`72 * k * w ^ 2` vs
  `105 * (k + 1) * (w + 1) ^ 2`) constants required by `IntegerMatrixPowering`'s preserved bounds.
* `Cslib.Circuits.Boolean.Modular.negWord`: two's-complement negation modulo `2 ^ w` via
  `Modular.subtract w`.
* `Cslib.Circuits.Boolean.Modular.vecMatMul`: row-vector times `m × m` matrix product modulo
  `2 ^ w` via `Circuit.appendFamily` over `Modular.dotProduct m w`.
* `Cslib.Circuits.Boolean.Modular.matMul`: `m × m` matrix multiplication modulo `2 ^ w` via
  `Circuit.appendFamily` over `Modular.dotProduct m w`.
* `Cslib.Circuits.Boolean.Modular.idMatSel` and `Cslib.Circuits.Boolean.Modular.binPowStep`:
  identity-matrix wire selector and generic binary-exponentiation stage updating `(0, 1, acc, P)`
  to `(0, 1, mulLeft (acc, if bit s of exp then P else I), P * P)`.

Every combinator composes directly over `Circuit.LinearSpaceCodeOn` so downstream `L`-uniform `NC²`
developments (Berkowitz determinant, integer matrix powering, `BPL`, `GapL`) reuse the verified
carry-save, carry-lookahead, and modular circuits without duplicating gate-array compilers.

## Main definitions

* `Cslib.Circuits.Boolean.zeroOne`: constant `[false, true]` pair circuit.
* `Cslib.Circuits.Boolean.Modular.sumWords`: `k`-word modular addition circuit.
* `Cslib.Circuits.Boolean.Modular.dotProduct`: single-tree modular inner-product circuit.
* `Cslib.Circuits.Boolean.Modular.negWord`: modular negation circuit on `w`-bit words.
* `Cslib.Circuits.Boolean.Modular.vecMatMul`: modular vector-matrix product circuit.
* `Cslib.Circuits.Boolean.Modular.matMul`: modular square matrix multiplication circuit.
* `Cslib.Circuits.Boolean.Modular.idMatSel`, `Cslib.Circuits.Boolean.Modular.binPowStep`:
  identity-matrix selector and generic binary-exponentiation stage.

## Main results

* `Cslib.Circuits.Boolean.Modular.val_eval_sumWords`,
  `Cslib.Circuits.Boolean.Modular.val_eval_dotProduct`,
  `Cslib.Circuits.Boolean.Modular.val_eval_negWord`,
  `Cslib.Circuits.Boolean.Modular.val_block_eval_vecMatMul`,
  `Cslib.Circuits.Boolean.Modular.val_block_eval_matMul`,
  `Cslib.Circuits.Boolean.Modular.eval_binPowStep`, and their depth, size, and
  `LinearSpaceCodeOn` certificates.
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Circuits.Circuit

/-! ### `Nat.clog 2` in binary space and formula helpers -/

private theorem natClog_two_inSpace :
    ComputableInSpaceWithOutput (Nat.clog 2) encNat encNat fun n => (encNat n).length :=
  (budget_comp_linear natSize (budget_natPred (of_inO ComputableInDegree.id'.inO_one))).of_enc_eq
    fun n => congrArg encNat (Nat.clog_two_eq_size_pred n)

private theorem twoPow_min_size_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => 2 ^ min p.2 p.1.size)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  budget_twoPow (by space) (.of_le fun p => by
    have h1 : min p.2 p.1.size ≤ p.1.size := Nat.min_le_right _ _
    have h2 : p.1.size = (encNat p.1).length := (length_encNat_eq_size p.1).symm
    have h3 : (encNat p.1).length ≤ (encProd encNat encNat p).length := by enc_len
    omega)

/-- Constant two-output circuit producing `![false, true]` from `inLen` inputs. -/
def zeroOne (inLen : ℕ) : Circuit signature inLen 2 :=
  (Circuit.oneGate (Op.const false) Fin.elim0).append (Circuit.oneGate (Op.const true) Fin.elim0)

/-- `zeroOne inLen` has 2 gates. -/
@[simp] theorem size_zeroOne (inLen : ℕ) : (zeroOne inLen).size = 2 := by
  simp [zeroOne]

/-- `zeroOne inLen` evaluates to `![false, true]`. -/
@[simp] theorem eval_zeroOne {inLen : ℕ} (x : BitString inLen) :
    (zeroOne inLen).eval interpretation x = ![false, true] := by
  funext j; fin_cases j <;> simp [zeroOne, Fin.append, Fin.addCases, interpretation]

/-- `zeroOne inLen` has depth at most `1`. -/
@[circuit_bound] theorem depth_zeroOne_le (inLen : ℕ) : (zeroOne inLen).depth ≤ 1 :=
  (depth_append_le _ _).trans (max_le (by rw [depth_oneGate]) (by rw [depth_oneGate]))

/-- Every output wire of `zeroOne inLen` is produced by a gate. -/
theorem gateOutputs_zeroOne (inLen : ℕ) : (zeroOne inLen).GateOutputs :=
  GateOutputs.append (GateOutputs.oneGate _ _) (GateOutputs.oneGate _ _)

/-- `zeroOne` preserves `LinearSpaceCodeOn`. -/
theorem linearSpaceCodeOn_zeroOne {α : Type} {enc : α ↪ List Bool} {P : α → Prop}
    {inLen : α → ℕ} (hin : ComputableInSpaceWithOutput inLen enc encNat fun a => (enc a).length) :
    LinearSpaceCodeOn P (fun a _ => zeroOne (inLen a)) enc encOp :=
  LinearSpaceCodeOn.append arity_le_two
    (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
      hin Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0))
    (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const true) (fun _ _ => Fin.elim0)
      hin Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0))

section FormulaHelpers

variable {α : Type} {enc : α ↪ List Bool} {P : α → Prop} {n : α → ℕ}

private theorem bInput (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (w : (a : α) → P a → Fin (n a))
    (f : α → ℕ) (hf : ComputableInSpaceWithOutput f enc encNat fun a => (enc a).length)
    (hfeq : ∀ a (h : P a), f a = (w a h).val) :
    LinearSpaceCodeOn P (fun a h => (Formula.input (σ := signature) (w a h)).toCircuit)
      enc encOp :=
  LinearSpaceCodeOn.formula_input w hn f hf hfeq

private theorem bXor {f g : (a : α) → P a → Formula signature (n a)}
    (hf : LinearSpaceCodeOn P (fun a h => (f a h).toCircuit) enc encOp)
    (hg : LinearSpaceCodeOn P (fun a h => (g a h).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.xor (f a h) (g a h)).toCircuit) enc encOp :=
  (hf.formula_and hg.formula_not).formula_or (hf.formula_not.formula_and hg)

private theorem bGate2 (op : Op) (har : signature.Arity op = 2)
    (w₀ w₁ : (a : α) → P a → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (f₀ f₁ : α → ℕ)
    (hf₀ : ComputableInSpaceWithOutput f₀ enc encNat fun a => (enc a).length)
    (hf₁ : ComputableInSpaceWithOutput f₁ enc encNat fun a => (enc a).length)
    (heq₀ : ∀ a (h : P a), f₀ a = (w₀ a h).val)
    (heq₁ : ∀ a (h : P a), f₁ a = (w₁ a h).val) :
    LinearSpaceCodeOn P
      (fun a h => Circuit.oneGate (σ := signature) op (fun j => ![w₀ a h, w₁ a h] (j.cast har)))
      enc encOp :=
  LinearSpaceCodeOn.oneGate (σ := signature) op (fun a h j => ![w₀ a h, w₁ a h] (j.cast har)) hn
    (fun j => ![f₀, f₁] (j.cast har))
    (fun j => by
      rcases (show j.cast har = 0 ∨ j.cast har = 1 by
        have := (j.cast har).isLt; rw [Fin.ext_iff, Fin.ext_iff]; omega) with h | h <;> rw [h]
      · exact hf₀
      · exact hf₁)
    (fun a ha j => by
      rcases (show j.cast har = 0 ∨ j.cast har = 1 by
        have := (j.cast har).isLt; rw [Fin.ext_iff, Fin.ext_iff]; omega) with hj | hj <;> rw [hj]
      · exact heq₀ a ha
      · exact heq₁ a ha)

end FormulaHelpers

/-! ### Carry-save arithmetic (`csa3to2`, `csa4to2`, `reducePairs`, `sumReducedPairs`) -/

private theorem linearSpaceCode_csa3to2 : LinearSpaceCode csa3to2 encNat encOp := by
  have hn2 : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 + (p.1 + p.1))
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by space
  have hsum := LinearSpaceCodeOn.pi_uniform
    (cs := fun w (_ : True) j => (csaSumFormula w j).toCircuit) arity_le_two
    (of_inO ComputableInDegree.id'.inO_one)
    (bXor
      (bXor
        (bInput hn2 (fun p h => Fin.castAdd (p.1 + p.1) ⟨p.2, h.2⟩) (fun p => p.2) (by space)
          (fun _ _ => rfl))
        (bInput hn2 (fun p h => Fin.natAdd p.1 (Fin.castAdd p.1 ⟨p.2, h.2⟩))
          (fun p => p.1 + p.2) (by space) (fun _ _ => rfl)))
      (bInput hn2 (fun p h => Fin.natAdd p.1 (Fin.natAdd p.1 ⟨p.2, h.2⟩))
        (fun p => p.1 + (p.1 + p.2)) (by space) (fun _ _ => rfl)))
    (fun _ _ _ _ => by simp only [Formula.size_toCircuit, size_csaSumFormula])
  have hcarry_leaf : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1)
      (fun p h => (csaCarryFormula p.1 ⟨p.2, h.2⟩).toCircuit) (encProd encNat encNat) encOp := by
    let Q := fun p : ℕ × ℕ => (True ∧ p.2 < p.1) ∧ decide (0 < p.2) = true
    have ha := bInput (P := Q) hn2
      (fun p h => Fin.castAdd (p.1 + p.1) ⟨p.2 - 1, by have := h.1.2; omega⟩)
      (fun p => p.2 - 1) (by space) (fun _ _ => rfl)
    have hb := bInput (P := Q) hn2
      (fun p h => Fin.natAdd p.1 (Fin.castAdd p.1 ⟨p.2 - 1, by have := h.1.2; omega⟩))
      (fun p => p.1 + (p.2 - 1)) (by space) (fun _ _ => rfl)
    have hc := bInput (P := Q) hn2
      (fun p h => Fin.natAdd p.1 (Fin.natAdd p.1 ⟨p.2 - 1, by have := h.1.2; omega⟩))
      (fun p => p.1 + (p.1 + (p.2 - 1))) (by space) (fun _ _ => rfl)
    refine (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
        (fun p : ℕ × ℕ => decide (0 < p.2)) (encProd encNat encNat) encBool
        fun p => (encProd encNat encNat p).length)
      ((ha.formula_and hb).formula_or ((ha.formula_and hc).formula_or (hb.formula_and hc)))
      (LinearSpaceCodeOn.formula_const
        (P := fun p : ℕ × ℕ => (True ∧ p.2 < p.1) ∧ decide (0 < p.2) = false)
        false hn2)).of_code_eq fun p _ => by
        simp only [csaCarryFormula, maj3Formula]; by_cases hp : 0 < p.2 <;> simp [hp]
  have hcarry := LinearSpaceCodeOn.pi_of_prefix
    (cs := fun w (_ : True) j => (csaCarryFormula w j).toCircuit) arity_le_two
    (of_inO ComputableInDegree.id'.inO_one) hcarry_leaf
    (fun p => if p.2 = 0 then 0 else 1 + 5 * (p.2 - 1))
    (fun p => if p.2 = 0 then 0 else 1 + (p.2 - 1) / 5)
    (by space) (by space) (fun _ _ => rfl)
    (fun _ _ j _ => by
      simp only [Formula.size_toCircuit, csaCarryFormula]
      rcases j with _ | j
      · simp
      · simp [size_maj3Formula]; omega)
    (fun w _ i hi => by
      rcases w with _ | w; · simp at hi
      rcases i with _ | i; · simp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hi ⊢; omega)
  exact LinearSpaceCodeOn.append arity_le_two hsum hcarry

private theorem gateOutputs_csa4to2 (w : ℕ) : (csa4to2 w).GateOutputs := by
  refine GateOutputs.comp (GateOutputs.append
    (GateOutputs.pi fun _ => by
      dsimp only [csaSumFormula, Formula.xor, Formula.or]
      exact GateOutputs.formula_gate (σ := signature) Op.or _)
    (GateOutputs.pi fun _ => by
      simp only [csaCarryFormula]; split_ifs
      · dsimp only [maj3Formula, Formula.or]
        exact GateOutputs.formula_gate (σ := signature) Op.or _
      · dsimp only [Formula.const]
        exact GateOutputs.formula_gate (σ := signature) (Op.const false) _))

private theorem linearSpaceCode_csa4to2 : LinearSpaceCode csa4to2 encNat encOp := by
  have h1 := LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
    (P := fun _ => True) (fun w _ => csa4to2FirstIn w) (by space) (by space)
    (fun p => if p.2 < p.1 then p.2
      else if p.2 < p.1 + p.1 then p.1 + (p.2 - p.1)
      else p.1 + p.1 + (p.2 - (p.1 + p.1))) (by space)
    (fun w _ i => by
      refine Fin.addCases (fun a => by simp [csa4to2FirstIn])
        (fun bc => Fin.addCases (fun b => ?_) (fun c => ?_) bc) i <;>
        (simp only [csa4to2FirstIn, Fin.append_right, Fin.append_left, Fin.val_natAdd,
          Fin.val_castAdd, Function.comp_apply]; split_ifs <;> omega))
  have h2 := LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
    (P := fun _ => True) (n := fun w => (w + w) + (w + w)) (m := fun w => w)
    (fun w _ => (Fin.natAdd (w + w) : Fin (w + w) → Fin ((w + w) + (w + w))) ∘ Fin.natAdd w)
    (by space) (by space) (fun p => (p.1 + p.1) + (p.1 + p.2)) (by space) (fun _ _ _ => rfl)
  exact LinearSpaceCodeOn.comp arity_le_two linearSpaceCode_csa3to2
    (LinearSpaceCodeOn.append arity_le_two h2
      (LinearSpaceCodeOn.comp arity_le_two linearSpaceCode_csa3to2 h1))

private theorem linearSpaceCode_zeroPairCircuit :
    LinearSpaceCode (fun p : ℕ × ℕ => zeroPairCircuit p.1 p.2) (encProd encNat encNat) encOp :=
  LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.wiring (fun _ _ _ => 0) (budget_const 1) (by space)
      (fun _ => 0) (budget_const 0) (fun _ _ _ => rfl))
    (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
      (fst encNat encNat) Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0))

private theorem linearSpaceCodeOn_pairWithZero {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {n w : α → ℕ} {C : (a : α) → P a → Circuit signature (n a) (w a)}
    (hC : LinearSpaceCodeOn P C enc encOp) :
    LinearSpaceCodeOn P (fun a h => pairWithZero (C a h)) enc encOp :=
  LinearSpaceCodeOn.append arity_le_two hC
    (LinearSpaceCodeOn.comp arity_le_two
      (LinearSpaceCodeOn.wiring (fun _ _ _ => 0) (budget_const 1) hC.outputCount_inSpace
        (fun _ => 0) (budget_const 0) (fun _ _ _ => rfl))
      (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
        hC.input_inSpace Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0)))

private theorem linearSpaceCodeOn_reducePairs {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {k n w : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    (hw : ComputableInSpaceWithOutput w enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit signature (n a) (w a + w a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P
      (fun a h => reducePairs (n a) (w a) (List.ofFn (cs a h))) enc encOp :=
  have hn := budget_comp_linear hcs.input_inSpace
    (budget_prod (of_inO ComputableInDegree.id'.inO_one) (budget_const 0))
  LinearSpaceCodeOn.balanced arity_le_two hk
    (linearSpaceCode_csa4to2.comp_param hw (fun _ _ => trivial))
    (linearSpaceCode_zeroPairCircuit.comp_param (budget_prod hn hw) (fun _ _ => trivial))
    hcs hsize (fun a _ => gateOutputs_csa4to2 (w a))

/-! ### Carry-lookahead addition and single-tree pair summation -/

private theorem linearSpaceCode_carryLookahead_step :
    LinearSpaceCode (fun p : ℕ × ℕ => CarryLookahead.step p.1 p.2)
      (encProd encNat encNat) encOp := by
  have hn3 : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => q.1.1 + q.1.1)
      (encProd (encProd encNat encNat) encNat) encNat
      fun q => (encProd (encProd encNat encNat) encNat q).length := by space
  have hgen : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => (CarryLookahead.generateFormula q.1.1 q.1.2 ⟨q.2, h.2⟩).toCircuit)
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.formula_or
      (bInput hn3 (fun q h => Fin.castAdd q.1.1 ⟨q.2, h.2⟩) (fun q => q.2) (by space)
        (fun _ _ => rfl))
      (LinearSpaceCodeOn.formula_and
        (bInput hn3 (fun q h => Fin.natAdd q.1.1 ⟨q.2, h.2⟩) (fun q => q.1.1 + q.2) (by space)
          (fun _ _ => rfl))
        (bInput hn3 (fun q h => Fin.castAdd q.1.1 (CarryLookahead.neighbour q.1.1 q.1.2 ⟨q.2, h.2⟩))
          (fun q => if q.2 + q.1.2 < q.1.1 then q.2 + q.1.2 else q.2) (by space)
          (fun _ _ => by simp [CarryLookahead.neighbour]; split_ifs <;> rfl)))
  have hprop : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => (CarryLookahead.propagateFormula q.1.1 q.1.2 ⟨q.2, h.2⟩).toCircuit)
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.formula_and
      (bInput hn3 (fun q h => Fin.natAdd q.1.1 ⟨q.2, h.2⟩) (fun q => q.1.1 + q.2) (by space)
        (fun _ _ => rfl))
      (bInput hn3 (fun q h => Fin.natAdd q.1.1 (CarryLookahead.neighbour q.1.1 q.1.2 ⟨q.2, h.2⟩))
        (fun q => q.1.1 + if q.2 + q.1.2 < q.1.1 then q.2 + q.1.2 else q.2) (by space)
        (fun _ _ => by simp only [CarryLookahead.neighbour, Fin.val_natAdd]; split_ifs <;> simp))
  exact LinearSpaceCodeOn.append arity_le_two
    (LinearSpaceCodeOn.pi_uniform arity_le_two (fst _ _) hgen
      (fun _ _ _ _ => by simp [Formula.size_toCircuit, CarryLookahead.generateFormula]))
    (LinearSpaceCodeOn.pi_uniform arity_le_two (fst _ _) hprop
      (fun _ _ _ _ => by simp [Formula.size_toCircuit, CarryLookahead.propagateFormula]))

private theorem linearSpaceCode_carryLookahead_initial :
    LinearSpaceCode CarryLookahead.initial encNat encOp := by
  have hn2 :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 + p.1 + 1) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length := by space
  have hcond : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encProd encNat encNat) encBool fun p => (encProd encNat encNat p).length := by space
  let Qt := fun p : ℕ × ℕ => (True ∧ p.2 < p.1 + 1) ∧ decide (p.2 < p.1) = true
  let Qf := fun p : ℕ × ℕ => (True ∧ p.2 < p.1 + 1) ∧ decide (p.2 < p.1) = false
  have hpair (op : Op) (har : signature.Arity op = 2) :=
    bGate2 (P := Qt) op har
      (fun p h => CarryLookahead.leftInput p.1
        ⟨p.1 - 1 - p.2, by have := of_decide_eq_true h.2; omega⟩)
      (fun p h => CarryLookahead.rightInput p.1
        ⟨p.1 - 1 - p.2, by have := of_decide_eq_true h.2; omega⟩)
      hn2 (fun p => p.1 - 1 - p.2) (fun p => p.1 + (p.1 - 1 - p.2))
      (by space) (by space) (fun _ _ => rfl) (fun _ _ => rfl)
  have hgen_leaf : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1 + 1)
      (fun p h => CarryLookahead.initialGenerate p.1 ⟨p.2, h.2⟩) (encProd encNat encNat) encOp :=
    (LinearSpaceCodeOn.dite hcond (hpair Op.and rfl)
      (bGate2 (P := Qf) Op.or rfl (fun p _ => Fin.last (p.1 + p.1))
        (fun p _ => Fin.last (p.1 + p.1)) hn2 (fun p => p.1 + p.1) (fun p => p.1 + p.1)
        (by space) (by space) (fun _ _ => rfl) (fun _ _ => rfl))).of_code_eq fun p _ => by
      simp only [CarryLookahead.initialGenerate]; by_cases hlt : p.2 < p.1 <;> simp [hlt]
  have hprop_leaf : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1 + 1)
      (fun p h => CarryLookahead.initialPropagate p.1 ⟨p.2, h.2⟩) (encProd encNat encNat) encOp :=
    (LinearSpaceCodeOn.dite hcond (hpair Op.or rfl)
      (LinearSpaceCodeOn.oneGate (σ := signature) (P := Qf) (Op.const false)
        (fun _ _ => Fin.elim0) hn2 Fin.elim0 (fun j => j.elim0)
        (fun _ _ j => j.elim0))).of_code_eq fun p _ => by
      simp only [CarryLookahead.initialPropagate]; by_cases hlt : p.2 < p.1 <;> simp [hlt]
  exact LinearSpaceCodeOn.append arity_le_two
    (LinearSpaceCodeOn.pi_uniform arity_le_two (by space) hgen_leaf
      (fun _ _ _ _ => by simp only [CarryLookahead.size_initialGenerate]))
    (LinearSpaceCodeOn.pi_uniform arity_le_two (by space) hprop_leaf
      (fun _ _ _ _ => by simp only [CarryLookahead.size_initialPropagate]))

private theorem linearSpaceCode_carryLookahead_carries :
    LinearSpaceCode CarryLookahead.carries encNat encOp := by
  have hscan_eq : ∀ (k t : ℕ),
      CarryLookahead.scan k t = Circuit.stepChain (fun s => CarryLookahead.step k (2 ^ s)) t := by
    intro k t
    induction t with
    | zero => rfl
    | succ t ih => rw [CarryLookahead.scan, Circuit.stepChain, ih]
  have hstep_clamped : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < Nat.clog 2 (p.1 + 1))
      (fun p _ => CarryLookahead.step (p.1 + 1) (2 ^ p.2)) (encProd encNat encNat) encOp :=
    (linearSpaceCode_carryLookahead_step.comp_param
      (f := fun p : ℕ × ℕ => (p.1 + 1, 2 ^ min p.2 p.1.size))
      (budget_prod (by space) twoPow_min_size_inSpace) (fun _ _ => trivial)).of_code_eq
      fun p h => by
        have hlt : p.2 < p.1.size := by simpa [Nat.clog_two_eq_size_pred] using h.2
        rw [Nat.min_eq_left hlt.le]
  have hscan : LinearSpaceCode (fun w => CarryLookahead.scan (w + 1) (Nat.clog 2 (w + 1)))
      encNat encOp :=
    (LinearSpaceCodeOn.stepChain (step := fun w _ s => CarryLookahead.step (w + 1) (2 ^ s))
      arity_le_two
      (budget_comp_linear natClog_two_inSpace (by space :
        ComputableInSpaceWithOutput (fun w : ℕ => w + 1) encNat encNat fun w => (encNat w).length))
      hstep_clamped
      (fun _ _ _ _ => by simp only [CarryLookahead.size_step])
      (fun _ _ _ _ => GateOutputs.append
        (GateOutputs.pi fun _ => by
          dsimp only [CarryLookahead.generateFormula, Formula.or]
          exact GateOutputs.formula_gate (σ := signature) Op.or _)
        (GateOutputs.pi fun _ => by
          dsimp only [CarryLookahead.propagateFormula, Formula.and]
          exact GateOutputs.formula_gate (σ := signature) Op.and _))).of_code_eq
      fun w _ => by
        dsimp only
        rw [hscan_eq]
  exact LinearSpaceCodeOn.comp arity_le_two hscan linearSpaceCode_carryLookahead_initial

private theorem linearSpaceCode_carryLookahead_finish :
    LinearSpaceCode CarryLookahead.finish encNat encOp := by
  have hn :
    ComputableInSpaceWithOutput (fun w : ℕ => (w + w + 1) + ((w + 1) + (w + 1))) encNat encNat
      fun w => (encNat w).length := by space
  have hn2 :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (p.1 + p.1 + 1) + ((p.1 + 1) + (p.1 + 1)))
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by space
  have hleaf : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1)
      (fun p h => (CarryLookahead.sumFormula p.1 ⟨p.2, h.2⟩).toCircuit)
      (encProd encNat encNat) encOp :=
    bXor
      (bXor
        (bInput hn2 (fun p h => Fin.castAdd ((p.1 + 1) + (p.1 + 1))
          (CarryLookahead.leftInput p.1 ⟨p.2, h.2⟩)) (fun p => p.2) (by space) (fun _ _ => rfl))
        (bInput hn2 (fun p h => Fin.castAdd ((p.1 + 1) + (p.1 + 1))
          (CarryLookahead.rightInput p.1 ⟨p.2, h.2⟩)) (fun p => p.1 + p.2) (by space)
          (fun _ _ => rfl)))
      (bInput hn2 (fun p _ => Fin.natAdd (p.1 + p.1 + 1) ⟨p.1 - p.2, by omega⟩)
        (fun p => (p.1 + p.1 + 1) + (p.1 - p.2)) (by space) (fun _ _ => rfl))
  exact LinearSpaceCodeOn.append arity_le_two
    (LinearSpaceCodeOn.pi_uniform arity_le_two (of_inO ComputableInDegree.id'.inO_one)
      hleaf (fun _ _ _ _ => by simp only [Formula.size_toCircuit, CarryLookahead.size_sumFormula]))
    (LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
      (P := fun _ => True) (fun w _ _ => Fin.natAdd (w + w + 1) ⟨0, by omega⟩)
      hn (budget_const 1) (fun p => p.1 + p.1 + 1) (by space) (fun _ _ _ => rfl))

private theorem linearSpaceCode_carryLookahead : LinearSpaceCode carryLookahead encNat encOp :=
  LinearSpaceCodeOn.comp arity_le_two linearSpaceCode_carryLookahead_finish
    (LinearSpaceCodeOn.append arity_le_two (LinearSpaceCodeOn.id (by space))
      linearSpaceCode_carryLookahead_carries)

private theorem size_carryLookahead_le_quad (w : ℕ) :
    (carryLookahead w).size ≤ 20 * w ^ 2 + 5 * w + 2 := by
  have hsz : Nat.clog 2 (w + 1) ≤ w := by
    rw [Nat.clog_two_eq_size_pred, Nat.add_sub_cancel]; exact Nat.size_le_self w
  have hw2 : w ≤ w ^ 2 := Nat.le_self_pow (by decide) w
  rw [size_carryLookahead]
  nlinarith [Nat.mul_le_mul_left (3 * (w + 1)) hsz]

private theorem gateOutputs_carryLookahead_castSucc (w : ℕ) (i : Fin w) :
    w + w + 1 ≤ ((carryLookahead w).outputs i.castSucc).toNat := by
  have hpi : (Circuit.pi fun j : Fin w => (CarryLookahead.sumFormula w j).toCircuit).GateOutputs :=
    GateOutputs.pi fun _ => by
      dsimp only [CarryLookahead.sumFormula, Formula.xor, Formula.or]
      exact GateOutputs.formula_gate (σ := signature) Op.or _
  have hfin : (w + w + 1) + ((w + 1) + (w + 1)) ≤
      ((CarryLookahead.finish w).outputs i.castSucc).toNat := by
    have h1 := hpi i
    dsimp only [CarryLookahead.finish, Circuit.append, Fin.castSucc]
    rw [Fin.append_left]; simpa [Wire.toNat_castAdd] using h1
  rw [carryLookahead, Circuit.comp]
  simp only [Function.comp_apply, Program.appendedWire_toNat, Program.appendWireCode]
  split_ifs <;> omega

private def sumReducedPairs (n w : ℕ) (cs : List (Circuit signature n (w + w))) :
    Circuit signature n w :=
  (Circuit.wiring signature Fin.castSucc).comp
    ((carryLookahead w).comp
      ((reducePairs n w cs).append (Circuit.oneGate (Op.const false) Fin.elim0)))

private theorem val_eval_sumReducedPairs {n w : ℕ} (cs : List (Circuit signature n (w + w)))
    (x : BitString n) :
    (BitString.equivFin w ((sumReducedPairs n w cs).eval interpretation x) : ℕ) =
      (cs.map fun C => pairVal (C.eval interpretation x) % 2 ^ w).sum % 2 ^ w := by
  have hev : (sumReducedPairs n w cs).eval interpretation x =
      (carryLookaheadAdd w).eval interpretation ((reducePairs n w cs).eval interpretation x) := by
    simp only [sumReducedPairs, carryLookaheadAdd, eval_comp, eval_wiring, eval_append]; rfl
  rw [hev, val_eval_carryLookaheadAdd_pair, pairVal_eval_reducePairs_mod]

private theorem depth_sumReducedPairs_le {n w D : ℕ}
    (cs : List (Circuit signature n (w + w))) (hD : ∀ C ∈ cs, C.depth ≤ D) :
    (sumReducedPairs n w cs).depth ≤
      7 + 2 * Nat.size w + max D 1 + 12 * Nat.clog 2 cs.length := by
  have hred := depth_reducePairs_le cs hD
  have hcla := depth_carryLookahead_le w
  rw [Nat.clog_two_eq_size_pred (w + 1), Nat.add_sub_cancel] at hcla
  have happ : ((reducePairs n w cs).append (Circuit.oneGate (Op.const false) Fin.elim0)).depth ≤
      max D 1 + 12 * Nat.clog 2 cs.length :=
    (depth_append_le _ _).trans (max_le hred (by rw [depth_oneGate]; omega))
  refine (depth_comp_le _ _).trans ?_
  rw [depth_wiring, Nat.zero_add]
  exact (depth_comp_le _ _).trans (by omega)

private theorem size_sumReducedPairs_le {n w : ℕ} (cs : List (Circuit signature n (w + w))) :
    (sumReducedPairs n w cs).size ≤
      (carryLookahead w).size + 2 + (cs.map Circuit.size).sum + cs.length * (40 * w) := by
  have hred := size_reducePairs_le cs
  simp only [sumReducedPairs, size_comp, size_wiring, size_append, size_oneGate]; omega

private theorem gateOutputs_sumReducedPairs (n w : ℕ) (cs : List (Circuit signature n (w + w))) :
    (sumReducedPairs n w cs).GateOutputs := fun i => by
  have hcla := gateOutputs_carryLookahead_castSucc w i
  have hmid : n ≤ (((carryLookahead w).comp
      ((reducePairs n w cs).append
        (Circuit.oneGate (Op.const false) Fin.elim0))).outputs i.castSucc).toNat := by
    simp only [Circuit.comp, Function.comp_apply, Program.appendedWire_toNat,
      Program.appendWireCode]
    split_ifs <;> omega
  simpa [sumReducedPairs, Circuit.comp, Circuit.wiring, Program.appendedWire_toNat,
    Program.appendWireCode] using hmid

private theorem linearSpaceCodeOn_sumReducedPairs {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {k n w : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    (hw : ComputableInSpaceWithOutput w enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit signature (n a) (w a + w a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P
      (fun a h => sumReducedPairs (n a) (w a) (List.ofFn (cs a h))) enc encOp :=
  have hred := linearSpaceCodeOn_reducePairs hk hw hcs hsize
  LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.wiring (fun _ _ i => i.castSucc) (budget_natSucc hw) hw
      (fun p => p.2) (snd _ _) (fun _ _ _ => rfl))
    (LinearSpaceCodeOn.comp arity_le_two
      (linearSpaceCode_carryLookahead.comp_param hw (fun _ _ => trivial))
      (LinearSpaceCodeOn.append arity_le_two hred
        (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
          hred.input_inSpace Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0))))

/-! ### Modular arithmetic (`sumWords`, `dotProduct`, `negWord`, `vecMatMul`, `matMul`) -/

namespace Modular

private theorem linearSpaceCode_subtract : LinearSpaceCode subtract encNat encOp := by
  have hn2 : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 + p.1) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length := by space
  have hsubIn : LinearSpaceCode subtractInputs encNat encOp :=
    LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.append arity_le_two
        (LinearSpaceCodeOn.wiring (fun w _ => Fin.castAdd w) (by space)
          (of_inO ComputableInDegree.id'.inO_one) (fun p => p.2) (by space) (fun _ _ _ => rfl))
        (LinearSpaceCodeOn.pi_uniform arity_le_two (of_inO ComputableInDegree.id'.inO_one)
          (LinearSpaceCodeOn.formula_not
            (bInput hn2 (fun p h => Fin.natAdd p.1 ⟨p.2, h.2⟩) (fun p => p.1 + p.2)
              (by space) (fun _ _ => rfl)))
          (fun _ _ _ _ => rfl)))
      (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const true) (fun _ _ => Fin.elim0)
        (by space) Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0))
  exact LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.wiring (fun _ _ i => i.castSucc) (by space)
      (of_inO ComputableInDegree.id'.inO_one) (fun p => p.2) (by space) (fun _ _ _ => rfl))
    (LinearSpaceCodeOn.comp arity_le_two linearSpaceCode_carryLookahead hsubIn)

/-- Sum of `k` `w`-bit unsigned words modulo `2 ^ w`. -/
def sumWords (k w : ℕ) : Circuit signature (k * w) w :=
  sumReducedPairs (k * w) w
    (List.ofFn fun j : Fin k =>
      pairWithZero (Circuit.wiring signature fun l : Fin w => finProdFinEquiv (j, l)))

/-- Exact modular sum computed by `sumWords k w`. -/
theorem val_eval_sumWords {k w : ℕ} (x : BitString (k * w)) :
    (BitString.equivFin w ((sumWords k w).eval interpretation x) : ℕ) =
      (∑ j : Fin k, (BitString.equivFin w (BitString.block x j) : ℕ)) % 2 ^ w := by
  rw [sumWords, val_eval_sumReducedPairs]
  simp only [List.map_ofFn, Function.comp_def, pairVal_eval_pairWithZero, eval_wiring,
    List.sum_ofFn, ← Finset.sum_nat_mod]
  rfl

/-- Depth bound for `sumWords k w`. -/
@[circuit_bound] theorem depth_sumWords_le (k w : ℕ) :
    (sumWords k w).depth ≤ 12 * Nat.clog 2 k + 2 * Nat.size w + 8 := by
  have h := depth_sumReducedPairs_le (w := w) (D := 1)
    (List.ofFn fun j : Fin k =>
      pairWithZero (Circuit.wiring signature fun l : Fin w => finProdFinEquiv (j, l)))
    (fun C hC => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
      exact (depth_pairWithZero_le _).trans (by rw [depth_wiring]; omega))
  simp only [List.length_ofFn] at h
  dsimp only [sumWords]
  omega

/-- Size bound for `sumWords k w` when `1 ≤ w`. -/
theorem size_sumWords_le {k w : ℕ} (hw : 1 ≤ w) :
    (sumWords k w).size ≤ 41 * k * w + 29 * w ^ 2 := by
  have h := size_sumReducedPairs_le (w := w)
    (List.ofFn fun j : Fin k =>
      pairWithZero (Circuit.wiring signature fun l : Fin w => finProdFinEquiv (j, l)))
  have hcla := size_carryLookahead_le_quad w
  have hkw : k ≤ k * w := Nat.le_mul_of_pos_right k hw
  have hw2 : w ≤ w ^ 2 := Nat.le_self_pow (by decide) w
  have h1w2 : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w hw
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    size_pairWithZero, size_wiring, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  dsimp only [sumWords]; nlinarith

/-- Every output wire of `sumWords k w` is produced by a gate. -/
theorem gateOutputs_sumWords (k w : ℕ) : (sumWords k w).GateOutputs :=
  gateOutputs_sumReducedPairs _ _ _

/-- `sumWords` has a linear-space code specification. -/
theorem linearSpaceCode_sumWords :
    LinearSpaceCode (fun p : ℕ × ℕ => sumWords p.1 p.2) (encProd encNat encNat) encOp := by
  have hword : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => Circuit.wiring signature fun l : Fin q.1.2 =>
        finProdFinEquiv (⟨q.2, h.2⟩, l))
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd (encProd encNat encNat) encNat)
      (encOp := encOp) (fun q h l => finProdFinEquiv (⟨q.2, h.2⟩, l)) (by space) (by space)
      (fun r => r.1.2 * r.1.1.2 + r.2) (by space)
      (fun _ _ _ => by simp only [finProdFinEquiv]; dsimp; ring)
  exact linearSpaceCodeOn_sumReducedPairs (fst _ _) (snd _ _)
    (linearSpaceCodeOn_pairWithZero hword) (fun _ _ _ _ => by simp [size_pairWithZero])

/-- Single-tree modular inner product of two `k`-word vectors of `w`-bit words, reducing all
`k * w` shifted partial products in one balanced `csa4to2` tree and one `carryLookahead`.

Exists alongside the two-stage `Cslib.Circuits.Boolean.Modular.innerProduct`
(`CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct`, which multiplies each pair via
`Modular.multiply` before summing)
because flattening into a single carry-save tree gives sharper depth
(`12 * Nat.clog 2 (k * w) + 2 * Nat.size w + 8` vs
`17 + 16 * Nat.clog 2 (w + 1) + 12 * Nat.clog 2 k`) and size (`72 * k * w ^ 2` vs
`105 * (k + 1) * (w + 1) ^ 2`) constants required by `IntegerMatrixPowering`'s preserved bounds. -/
def dotProduct (k w : ℕ) : Circuit signature (k * w + k * w) w :=
  sumReducedPairs (k * w + k * w) w
    (List.ofFn fun idx : Fin (k * w) =>
      let jb := finProdFinEquiv.symm idx
      pairWithZero ((partialProduct w jb.2).comp
        (Circuit.wiring signature (innerProductInputs k w jb.1))))

/-- Exact modular inner product computed by `dotProduct k w`. -/
theorem val_eval_dotProduct {k w : ℕ} (a b : BitString (k * w)) :
    (BitString.equivFin w ((dotProduct k w).eval interpretation (Fin.append a b)) : ℕ) =
      (∑ j : Fin k, (BitString.equivFin w (BitString.block a j) : ℕ) *
        (BitString.equivFin w (BitString.block b j) : ℕ)) % 2 ^ w := by
  have hin (j : Fin k) :
      (fun x => Fin.append a b (innerProductInputs k w j x)) =
        Fin.append (BitString.block a j) (BitString.block b j) := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [innerProductInputs, BitString.block, -Fin.natAdd_eq_addNat]
  rw [dotProduct, val_eval_sumReducedPairs]
  simp only [List.map_ofFn, Function.comp_def, pairVal_eval_pairWithZero, eval_comp, eval_wiring,
    List.sum_ofFn, ← Finset.sum_nat_mod]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_equivFin_eq_sum (BitString.block b j), Finset.mul_sum, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply, hin, val_eval_partialProduct]
  cases BitString.block b j i
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, one_mul, Nat.mod_mod]

/-- Depth bound for `dotProduct k w`: `12 * Nat.clog 2 (k * w) + 2 * Nat.size w + 8`. -/
@[circuit_bound] theorem depth_dotProduct_le (k w : ℕ) :
    (dotProduct k w).depth ≤ 12 * Nat.clog 2 (k * w) + 2 * Nat.size w + 8 := by
  have h := depth_sumReducedPairs_le (w := w) (D := 1)
    (List.ofFn fun idx : Fin (k * w) =>
      let jb := finProdFinEquiv.symm idx
      pairWithZero ((partialProduct w jb.2).comp
        (Circuit.wiring signature (innerProductInputs k w jb.1))))
    (fun C hC => by
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hC
      refine (depth_pairWithZero_le _).trans ?_
      have h1 : ((partialProduct w (finProdFinEquiv.symm idx).2).comp
          (Circuit.wiring signature (innerProductInputs k w (finProdFinEquiv.symm idx).1))).depth
            ≤ 1 :=
        (depth_comp_le _ _).trans
          (by rw [depth_wiring, Nat.add_zero]; exact depth_partialProduct_le _)
      omega)
  simp only [List.length_ofFn] at h
  dsimp only [dotProduct]
  omega

/-- Size bound for `dotProduct k w` when `1 ≤ k` and `1 ≤ w`. -/
theorem size_dotProduct_le {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    (dotProduct k w).size ≤ 72 * k * w ^ 2 := by
  have h := size_sumReducedPairs_le (w := w)
    (List.ofFn fun idx : Fin (k * w) =>
      let jb := finProdFinEquiv.symm idx
      pairWithZero ((partialProduct w jb.2).comp
        (Circuit.wiring signature (innerProductInputs k w jb.1))))
  have hcla := size_carryLookahead_le_quad w
  have hw2 : w ≤ w ^ 2 := Nat.le_self_pow (by decide) w
  have h1w2 : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w hw
  have hkw2 : w ^ 2 ≤ k * w ^ 2 := Nat.le_mul_of_pos_left (w ^ 2) hk
  have hkw : k * w ≤ k * w ^ 2 := Nat.mul_le_mul_left k hw2
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    size_pairWithZero, size_comp, size_wiring, size_partialProduct, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  dsimp only [dotProduct]; nlinarith

private theorem gateOutputs_dotProduct (k w : ℕ) : (dotProduct k w).GateOutputs :=
  gateOutputs_sumReducedPairs _ _ _

/-- `dotProduct` has a linear-space code specification. -/
theorem linearSpaceCode_dotProduct :
    LinearSpaceCode (fun p : ℕ × ℕ => dotProduct p.1 p.2) (encProd encNat encNat) encOp := by
  have hn3 : ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => q.1.1 + q.1.1)
      (encProd (encProd encNat encNat) encNat) encNat
      fun q => (encProd (encProd encNat encNat) encNat q).length := by space
  let Qt := fun q : (ℕ × ℕ) × ℕ =>
    ((True ∧ q.1.2 < q.1.1) ∧ q.2 < q.1.1) ∧ decide (q.1.2 ≤ q.2) = true
  have hbit : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => (True ∧ q.1.2 < q.1.1) ∧ q.2 < q.1.1)
      (fun q h => (partialProductBit q.1.1 ⟨q.1.2, h.1.2⟩ ⟨q.2, h.2⟩).toCircuit)
      (encProd (encProd encNat encNat) encNat) encOp :=
    (LinearSpaceCodeOn.dite (by space : ComputableInSpaceWithOutput
        (fun q : (ℕ × ℕ) × ℕ => decide (q.1.2 ≤ q.2)) (encProd (encProd encNat encNat) encNat)
        encBool fun q => (encProd (encProd encNat encNat) encNat q).length)
      (LinearSpaceCodeOn.formula_and
        (bInput (P := Qt) hn3 (fun q h => Fin.castAdd q.1.1 ⟨q.2 - q.1.2, by have := h.1.2; omega⟩)
          (fun q => q.2 - q.1.2) (by space) (fun _ _ => rfl))
        (bInput (P := Qt) hn3 (fun q h => Fin.natAdd q.1.1 ⟨q.1.2, h.1.1.2⟩)
          (fun q => q.1.1 + q.1.2) (by space) (fun _ _ => rfl)))
      (LinearSpaceCodeOn.formula_const (P := fun q : (ℕ × ℕ) × ℕ =>
          ((True ∧ q.1.2 < q.1.1) ∧ q.2 < q.1.1) ∧ decide (q.1.2 ≤ q.2) = false)
        false hn3)).of_code_eq fun q _ => by
        simp only [partialProductBit]; by_cases hle : q.1.2 ≤ q.2 <;> simp [hle]
  have hpp : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1)
      (fun p h => partialProduct p.1 ⟨p.2, h.2⟩) (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.pi_uniform arity_le_two (fst _ _) hbit
      (fun _ _ _ _ => by simp only [Formula.size_toCircuit, partialProductBit]; split_ifs <;> rfl)
  have hleaf : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1 * q.1.2)
      (fun q h =>
        let jb := finProdFinEquiv.symm (⟨q.2, h.2⟩ : Fin (q.1.1 * q.1.2))
        (partialProduct q.1.2 jb.2).comp
          (Circuit.wiring signature (innerProductInputs q.1.1 q.1.2 jb.1)))
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (hpp.comp_param (f := fun q : (ℕ × ℕ) × ℕ => (q.1.2, q.2 % q.1.2)) (by space)
        (fun q h => ⟨trivial, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by simp [hz] at h)⟩))
      (LinearSpaceCodeOn.wiring (σ := signature)
        (enc := encProd (encProd encNat encNat) encNat) (encOp := encOp)
        (fun q h => innerProductInputs q.1.1 q.1.2
          (finProdFinEquiv.symm (⟨q.2, h.2⟩ : Fin (q.1.1 * q.1.2))).1)
        (by space) (by space)
        (fun r =>
          let j := r.1.2 / r.1.1.2
          if r.2 < r.1.1.2 then j * r.1.1.2 + r.2
          else r.1.1.1 * r.1.1.2 + (j * r.1.1.2 + (r.2 - r.1.1.2)))
        (by space)
        (fun q h i => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [innerProductInputs, Fin.addCases_left, Fin.val_castAdd, finProdFinEquiv,
              Equiv.coe_fn_symm_mk, Fin.isLt, ↓reduceIte]; dsimp; ring
          · simp only [innerProductInputs, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv,
              Equiv.coe_fn_symm_mk]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
            dsimp; ring))
  exact linearSpaceCodeOn_sumReducedPairs (by space) (snd _ _)
    (linearSpaceCodeOn_pairWithZero hleaf) (fun _ _ _ _ => by simp [size_pairWithZero])

/-- Two's-complement negation modulo `2 ^ w`, computed as `0 - x` via `Modular.subtract w`. -/
def negWord (w : ℕ) : Circuit signature w w :=
  (subtract w).comp
    (((Circuit.wiring signature fun _ : Fin w => (0 : Fin 1)).comp
      (Circuit.oneGate (Op.const false) Fin.elim0)).append (Circuit.id signature w))

/-- `negWord w` computes `(2 ^ w - val a) % 2 ^ w`. -/
theorem val_eval_negWord {w : ℕ} (a : BitString w) :
    (BitString.equivFin w ((negWord w).eval interpretation a) : ℕ) =
      (2 ^ w - (BitString.equivFin w a : ℕ)) % 2 ^ w := by
  have hev : (negWord w).eval interpretation a =
      (subtract w).eval interpretation (Fin.append (fun _ : Fin w => false) a) := by
    simp only [negWord, eval_comp, eval_append, eval_wiring]
    rfl
  rw [hev, val_eval_subtract, val_equivFin_false, Nat.add_zero]

/-- Exact size of `negWord w`. -/
@[simp] theorem size_negWord (w : ℕ) : (negWord w).size = (subtract w).size + 1 := by
  simp [negWord, Nat.add_comm]

/-- Depth bound for `negWord w`. -/
@[circuit_bound] theorem depth_negWord_le (w : ℕ) :
    (negWord w).depth ≤ 9 + 2 * Nat.clog 2 (w + 1) := by
  have := depth_subtract_le w
  have h1 : (((Circuit.wiring signature fun _ : Fin w => (0 : Fin 1)).comp
      (Circuit.oneGate (Op.const false) Fin.elim0)).append (Circuit.id signature w)).depth ≤ 1 := by
    circuit_bound
  exact (depth_comp_le _ _).trans (by omega)

/-- `negWord` has a linear-space code specification. -/
theorem linearSpaceCode_negWord : LinearSpaceCode negWord encNat encOp :=
  LinearSpaceCodeOn.comp arity_le_two linearSpaceCode_subtract
    (LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.comp arity_le_two
        (LinearSpaceCodeOn.wiring (fun _ _ _ => 0) (budget_const 1)
          (of_inO ComputableInDegree.id'.inO_one) (fun _ => 0) (budget_const 0) (fun _ _ _ => rfl))
        (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
          (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0)
          (fun _ _ j => j.elim0)))
      (LinearSpaceCodeOn.id (of_inO ComputableInDegree.id'.inO_one)))

private def vecMatMulInputs (m w : ℕ) (c : Fin m) :
    Fin (m * w + m * w) → Fin (m * w + m * m * w) :=
  Fin.addCases (fun t => Fin.castAdd (m * m * w) t)
    (fun t =>
      let kl := finProdFinEquiv.symm t
      Fin.natAdd (m * w) (finProdFinEquiv (finProdFinEquiv (kl.1, c), kl.2)))

/-- Row-vector times `m × m` matrix multiplication modulo `2 ^ w`. -/
def vecMatMul (m w : ℕ) : Circuit signature (m * w + m * m * w) (m * w) :=
  Circuit.appendFamily fun c : Fin m =>
    (dotProduct m w).comp (Circuit.wiring signature (vecMatMulInputs m w c))

/-- Exact modular entry value of `vecMatMul m w`. -/
theorem val_block_eval_vecMatMul {m w : ℕ} (v : BitString (m * w)) (M : BitString (m * m * w))
    (c : Fin m) :
    (BitString.equivFin w
      (BitString.block ((vecMatMul m w).eval interpretation (Fin.append v M)) c) : ℕ) =
      (∑ k : Fin m, (BitString.equivFin w (BitString.block v k) : ℕ) *
        (BitString.equivFin w (BitString.block M (finProdFinEquiv (k, c))) : ℕ)) % 2 ^ w := by
  rw [vecMatMul, block_eval_appendFamily, eval_comp, eval_wiring]
  let col : BitString (m * w) := fun t =>
    let kl := finProdFinEquiv.symm t
    M (finProdFinEquiv (finProdFinEquiv (kl.1, c), kl.2))
  have hin : Fin.append v M ∘ vecMatMulInputs m w c = Fin.append v col := by
    funext t
    refine Fin.addCases (fun a => ?_) (fun b => ?_) t
    · simp only [Function.comp_apply, vecMatMulInputs, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, vecMatMulInputs, Fin.addCases_right, Fin.append_right, col]
  rw [hin, val_eval_dotProduct]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hcol : BitString.block col k = BitString.block M (finProdFinEquiv (k, c)) := by
    funext l; simp only [BitString.block_apply, col, Equiv.symm_apply_apply]
  rw [hcol]

/-- Exact gate count of `vecMatMul m w`. -/
@[simp] theorem size_vecMatMul (m w : ℕ) :
    (vecMatMul m w).size = m * (dotProduct m w).size :=
  size_appendFamily_uniform _ (fun _ => by simp)

/-- Depth bound for `vecMatMul m w`. -/
@[circuit_bound] theorem depth_vecMatMul_le (m w : ℕ) :
    (vecMatMul m w).depth ≤ 12 * Nat.clog 2 (m * w) + 2 * Nat.size w + 8 :=
  depth_appendFamily_le _ fun _ =>
    (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero]; exact depth_dotProduct_le m w)

/-- Every output wire of `vecMatMul m w` is produced by a gate. -/
theorem gateOutputs_vecMatMul (m w : ℕ) : (vecMatMul m w).GateOutputs :=
  GateOutputs.appendFamily fun _ => GateOutputs.comp (gateOutputs_dotProduct m w)

/-- `vecMatMul` has a linear-space code specification. -/
theorem linearSpaceCode_vecMatMul :
    LinearSpaceCode (fun p : ℕ × ℕ => vecMatMul p.1 p.2) (encProd encNat encNat) encOp := by
  have hcol : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => (dotProduct q.1.1 q.1.2).comp
        (Circuit.wiring signature (vecMatMulInputs q.1.1 q.1.2 ⟨q.2, h.2⟩)))
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (linearSpaceCode_dotProduct.comp_param (fst _ _) (fun _ _ => trivial))
      (LinearSpaceCodeOn.wiring (σ := signature)
        (enc := encProd (encProd encNat encNat) encNat) (encOp := encOp)
        (fun q h => vecMatMulInputs q.1.1 q.1.2 ⟨q.2, h.2⟩) (by space) (by space)
        (fun r =>
          if r.2 < r.1.1.1 * r.1.1.2 then r.2
          else
            let t := r.2 - r.1.1.1 * r.1.1.2
            let k := t / r.1.1.2
            let l := t % r.1.1.2
            r.1.1.1 * r.1.1.2 + ((k * r.1.1.1 + r.1.2) * r.1.1.2 + l))
        (by space)
        (fun q h i => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [vecMatMulInputs]
          · simp only [vecMatMulInputs, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv,
              Equiv.coe_fn_symm_mk]
            rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
            dsimp; ring))
  exact LinearSpaceCodeOn.appendFamily arity_le_two (fst _ _) hcol (fun _ _ _ _ => by simp)

private def matMulInputs (m w : ℕ) (idx : Fin (m * m)) :
    Fin (m * w + m * w) → Fin (m * m * w + m * m * w) :=
  let rc := finProdFinEquiv.symm idx
  Fin.addCases
    (fun t =>
      let kl := finProdFinEquiv.symm t
      Fin.castAdd (m * m * w) (finProdFinEquiv (finProdFinEquiv (rc.1, kl.1), kl.2)))
    (fun t =>
      let kl := finProdFinEquiv.symm t
      Fin.natAdd (m * m * w) (finProdFinEquiv (finProdFinEquiv (kl.1, rc.2), kl.2)))

/-- `m × m` matrix multiplication modulo `2 ^ w` via `Circuit.appendFamily` over `dotProduct`. -/
def matMul (m w : ℕ) : Circuit signature (m * m * w + m * m * w) (m * m * w) :=
  Circuit.appendFamily fun idx : Fin (m * m) =>
    (dotProduct m w).comp (Circuit.wiring signature (matMulInputs m w idx))

/-- Exact modular entry value of `matMul m w`. -/
theorem val_block_eval_matMul {m w : ℕ} (a b : BitString (m * m * w)) (r c : Fin m) :
    (BitString.equivFin w
      (BitString.block ((matMul m w).eval interpretation (Fin.append a b))
        (finProdFinEquiv (r, c))) : ℕ) =
      (∑ k : Fin m, (BitString.equivFin w (BitString.block a (finProdFinEquiv (r, k))) : ℕ) *
        (BitString.equivFin w (BitString.block b (finProdFinEquiv (k, c))) : ℕ)) % 2 ^ w := by
  rw [matMul, block_eval_appendFamily, eval_comp, eval_wiring]
  let row : BitString (m * w) := fun t =>
    let kl := finProdFinEquiv.symm t
    a (finProdFinEquiv (finProdFinEquiv (r, kl.1), kl.2))
  let col : BitString (m * w) := fun t =>
    let kl := finProdFinEquiv.symm t
    b (finProdFinEquiv (finProdFinEquiv (kl.1, c), kl.2))
  have hin : Fin.append a b ∘ matMulInputs m w (finProdFinEquiv (r, c)) = Fin.append row col := by
    funext t
    refine Fin.addCases (fun u => ?_) (fun v => ?_) t
    · simp only [Function.comp_apply, matMulInputs, Equiv.symm_apply_apply, Fin.addCases_left,
        Fin.append_left, row]
    · simp only [Function.comp_apply, matMulInputs, Equiv.symm_apply_apply, Fin.addCases_right,
        Fin.append_right, col]
  rw [hin, val_eval_dotProduct]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hr : BitString.block row k = BitString.block a (finProdFinEquiv (r, k)) := by
    funext l; simp only [BitString.block_apply, row, Equiv.symm_apply_apply]
  have hc : BitString.block col k = BitString.block b (finProdFinEquiv (k, c)) := by
    funext l; simp only [BitString.block_apply, col, Equiv.symm_apply_apply]
  rw [hr, hc]

/-- Exact gate count of `matMul m w`. -/
@[simp] theorem size_matMul (m w : ℕ) :
    (matMul m w).size = m * m * (dotProduct m w).size :=
  size_appendFamily_uniform _ (fun _ => by simp)

/-- Depth bound for `matMul m w`. -/
@[circuit_bound] theorem depth_matMul_le (m w : ℕ) :
    (matMul m w).depth ≤ 12 * Nat.clog 2 (m * w) + 2 * Nat.size w + 8 :=
  depth_appendFamily_le _ fun _ =>
    (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero]; exact depth_dotProduct_le m w)

/-- Every output wire of `matMul m w` is produced by a gate. -/
theorem gateOutputs_matMul (m w : ℕ) : (matMul m w).GateOutputs :=
  GateOutputs.appendFamily fun _ => GateOutputs.comp (gateOutputs_dotProduct m w)

/-- `matMul` has a linear-space code specification. -/
theorem linearSpaceCode_matMul :
    LinearSpaceCode (fun p : ℕ × ℕ => matMul p.1 p.2) (encProd encNat encNat) encOp := by
  have hentry : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1 * q.1.1)
      (fun q h => (dotProduct q.1.1 q.1.2).comp
        (Circuit.wiring signature (matMulInputs q.1.1 q.1.2 ⟨q.2, h.2⟩)))
      (encProd (encProd encNat encNat) encNat) encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (linearSpaceCode_dotProduct.comp_param (fst _ _) (fun _ _ => trivial))
      (LinearSpaceCodeOn.wiring (σ := signature)
        (enc := encProd (encProd encNat encNat) encNat) (encOp := encOp)
        (fun q h => matMulInputs q.1.1 q.1.2 ⟨q.2, h.2⟩) (by space) (by space)
        (fun r =>
          let m := r.1.1.1
          let w := r.1.1.2
          let row := r.1.2 / m
          let col := r.1.2 % m
          if r.2 < m * w then
            let k := r.2 / w
            let l := r.2 % w
            (row * m + k) * w + l
          else
            let t := r.2 - m * w
            let k := t / w
            let l := t % w
            m * m * w + ((k * m + col) * w + l))
        (by space)
        (fun q h i => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [matMulInputs, Fin.addCases_left, Fin.val_castAdd, finProdFinEquiv,
              Equiv.coe_fn_symm_mk, Fin.isLt, ↓reduceIte]
            dsimp; ring
          · simp only [matMulInputs, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv,
              Equiv.coe_fn_symm_mk]
            rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
            dsimp; ring))
  exact LinearSpaceCodeOn.appendFamily arity_le_two (by space) hentry (fun _ _ _ _ => by simp)

/-! ### Identity-matrix wiring and generic binary-exponentiation stage -/

private def bitAt (m s : ℕ) : Bool :=
  decide (m / 2 ^ min s m.size % 2 = 1)

private theorem bitAt_eq (m s : ℕ) : bitAt m s = decide (m / 2 ^ s % 2 = 1) := by
  dsimp only [bitAt]
  by_cases hs : s ≤ m.size
  · rw [Nat.min_eq_left hs]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hs)]
    have h1 : m < 2 ^ m.size := Nat.lt_size_self m
    rw [Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt (h1.trans (Nat.pow_lt_pow_right one_lt_two (by omega)))]

private theorem bitAt_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => bitAt p.1 p.2) (encProd encNat encNat) encBool
      fun p => (encProd encNat encNat p).length := by
  have := twoPow_min_size_inSpace
  space [bitAt]

/-- Wire selector projecting `![false, true]` to the `m × m` identity matrix of `W`-bit unsigned
words (`1` on the diagonal, `0` off-diagonal). -/
@[expose] def idMatSel (m W : ℕ) (idx : Fin (m * m * W)) : Fin 2 :=
  let uvl := finProdFinEquiv.symm idx
  let uv := finProdFinEquiv.symm uvl.1
  if uv.1 = uv.2 ∧ uvl.2.val = 0 then 1 else 0

/-- Unsigned value of block `(r, c)` of `![false, true] ∘ idMatSel m W` when `1 ≤ W`. -/
theorem val_block_idMat {m W : ℕ} (hW : 1 ≤ W) (r c : Fin m) :
    (BitString.equivFin W
      (BitString.block (![false, true] ∘ idMatSel m W) (finProdFinEquiv (r, c))) : ℕ) =
      if r = c then 1 else 0 := by
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left rfl, BitString.val_equivFin_eq_sum, Finset.sum_eq_single ⟨0, hW⟩]
    · simp [BitString.block_apply, idMatSel]
    · intro l _ hne
      simp [BitString.block_apply, idMatSel, show l.val ≠ 0 from fun h => hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hrc,
      show BitString.block (![false, true] ∘ idMatSel m W) (finProdFinEquiv (r, c)) =
          fun _ : Fin W => false from
        funext fun l => by simp [BitString.block_apply, idMatSel, hrc],
      BitString.val_equivFin_false]

private def binPowLeftSel (m W L : ℕ) (useP : Bool) :
    Fin (L + m * m * W) → Fin (2 + (L + m * m * W)) :=
  Fin.addCases (fun t => Fin.natAdd 2 (Fin.castAdd (m * m * W) t))
    (fun t => if useP then Fin.natAdd 2 (Fin.natAdd L t)
      else Fin.castAdd (L + m * m * W) (idMatSel m W t))

private def binPowRightSel (m W L : ℕ) :
    Fin (m * m * W + m * m * W) → Fin (2 + (L + m * m * W)) :=
  Fin.addCases (fun t => Fin.natAdd 2 (Fin.natAdd L t))
    (fun t => Fin.natAdd 2 (Fin.natAdd L t))

/-- One binary-exponentiation stage on `(zero, one, acc, P)` of width `2 + (L + m * m * W)`,
updating `acc` via `mulLeft (acc, if bit s of exp then P else I)` and squaring `P` via
`matMul m W (P, P)`. -/
def binPowStep (m W L : ℕ) (mulLeft : Circuit signature (L + m * m * W) L)
    (exp s : ℕ) : Circuit signature (2 + (L + m * m * W)) (2 + (L + m * m * W)) :=
  (zeroOne _).append
    ((mulLeft.comp (Circuit.wiring signature (binPowLeftSel m W L (bitAt exp s)))).append
      ((matMul m W).comp (Circuit.wiring signature (binPowRightSel m W L))))

/-- Exact gate count of `binPowStep`. -/
@[simp] theorem size_binPowStep (m W L : ℕ) (mulLeft : Circuit signature (L + m * m * W) L)
    (exp s : ℕ) :
    (binPowStep m W L mulLeft exp s).size = 2 + mulLeft.size + (matMul m W).size := by
  simp [binPowStep, zeroOne, Nat.add_assoc]

/-- Depth bound for `binPowStep`. -/
@[circuit_bound] theorem depth_binPowStep_le {m W L D : ℕ}
    (mulLeft : Circuit signature (L + m * m * W) L) (exp s : ℕ)
    (hL : mulLeft.depth ≤ D) (hM : (matMul m W).depth ≤ D) (h1 : 1 ≤ D) :
    (binPowStep m W L mulLeft exp s).depth ≤ D := by
  have h1' : (mulLeft.comp (Circuit.wiring signature (binPowLeftSel m W L (bitAt exp s)))).depth ≤
      D := (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero]; exact hL)
  have h2' : ((matMul m W).comp (Circuit.wiring signature (binPowRightSel m W L))).depth ≤ D :=
    (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero]; exact hM)
  exact (depth_append_le _ _).trans
    (max_le ((depth_zeroOne_le _).trans h1) ((depth_append_le _ _).trans (max_le h1' h2')))

/-- Evaluation of one `binPowStep` stage on `(![false, true], acc, P)`. -/
theorem eval_binPowStep {m W L : ℕ} (mulLeft : Circuit signature (L + m * m * W) L)
    (exp s : ℕ) (acc : BitString L) (P : BitString (m * m * W)) :
    (binPowStep m W L mulLeft exp s).eval interpretation
        (Fin.append ![false, true] (Fin.append acc P)) =
      Fin.append ![false, true]
        (Fin.append
          (mulLeft.eval interpretation
            (Fin.append acc
              (if exp / 2 ^ s % 2 = 1 then P else ![false, true] ∘ idMatSel m W)))
          ((matMul m W).eval interpretation (Fin.append P P))) := by
  rw [binPowStep, eval_append, eval_zeroOne, eval_append, eval_comp, eval_wiring, eval_comp,
    eval_wiring]
  have hleft : Fin.append ![false, true] (Fin.append acc P) ∘
      binPowLeftSel m W L (bitAt exp s) =
      Fin.append acc (if exp / 2 ^ s % 2 = 1 then P else ![false, true] ∘ idMatSel m W) := by
    funext t
    refine Fin.addCases (fun a => by simp [binPowLeftSel, -Fin.natAdd_eq_addNat]) (fun b => ?_) t
    simp only [Function.comp_apply, binPowLeftSel, Fin.addCases_right, Fin.append_right, bitAt_eq]
    by_cases h : exp / 2 ^ s % 2 = 1 <;> simp [h, -Fin.natAdd_eq_addNat]
  have hright : Fin.append ![false, true] (Fin.append acc P) ∘ binPowRightSel m W L =
      Fin.append P P := by
    funext t; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) t <;>
      simp [binPowRightSel, -Fin.natAdd_eq_addNat]
  rw [hleft, hright]

/-- `Circuit.stepChain` of `binPowStep` preserves `LinearSpaceCodeOn`. -/
theorem linearSpaceCodeOn_binPowChain {α : Type} {enc : α ↪ List Bool} {P : α → Prop}
    {m W L exp steps : α → ℕ}
    (hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length)
    (hW : ComputableInSpaceWithOutput W enc encNat fun a => (enc a).length)
    (hexp : ComputableInSpaceWithOutput exp enc encNat fun a => (enc a).length)
    (hsteps : ComputableInSpaceWithOutput steps enc encNat fun a => (enc a).length)
    {mulLeft : (a : α) → P a → Circuit signature (L a + m a * m a * W a) (L a)}
    (hmul : LinearSpaceCodeOn P mulLeft enc encOp)
    (hmul_gate : ∀ a (h : P a), (mulLeft a h).GateOutputs) :
    LinearSpaceCodeOn P
      (fun a h => Circuit.stepChain (binPowStep (m a) (W a) (L a) (mulLeft a h) (exp a))
        (steps a))
      enc encOp := by
  let encR := encProd enc encNat
  have hL : ComputableInSpaceWithOutput L enc encNat fun a => (enc a).length :=
    hmul.outputCount_inSpace
  have hbit : ComputableInSpaceWithOutput (fun r : α × ℕ => bitAt (exp r.1) r.2) encR encBool
      fun r => (encR r).length :=
    budget_comp_linear bitAt_inSpace (budget_prod (budget_comp_linear hexp (fst _ _)) (snd _ _))
  have hbit1 := budget_comp_linear hbit (fst encR encNat)
  have hleftSel := LinearSpaceCodeOn.wiring (σ := signature) (enc := encR) (encOp := encOp)
    (P := fun r => P r.1 ∧ r.2 < steps r.1)
    (fun r _ => binPowLeftSel (m r.1) (W r.1) (L r.1) (bitAt (exp r.1) r.2)) (by space) (by space)
    (fun q =>
      let m' := m q.1.1
      let W' := W q.1.1
      let L' := L q.1.1
      if q.2 < L' then 2 + q.2
      else if bitAt (exp q.1.1) q.1.2 then 2 + L' + (q.2 - L')
      else
        let t := q.2 - L'
        let uv := t / W'
        if uv / m' = uv % m' ∧ t % W' = 0 then 1 else 0)
    (by space)
    (fun r _ i => by
      refine Fin.addCases (fun a => by simp [binPowLeftSel]) (fun b => ?_) i
      simp only [binPowLeftSel, Fin.addCases_right, Fin.val_natAdd,
        ite_eq_right (show ¬ L r.1 + b.val < L r.1 by omega), Nat.add_sub_cancel_left]
      cases bitAt (exp r.1) r.2
      · simp only [Bool.false_eq_true, ↓reduceIte, idMatSel, Fin.val_castAdd, Fin.ext_iff]
        change (if (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).1.val =
            (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).2.val ∧
            (finProdFinEquiv.symm b).2.val = 0 then 1 else 0) = _
        split_ifs <;> rfl
      · simp only [↓reduceIte, Fin.val_natAdd]
        omega)
  have hrightSel := LinearSpaceCodeOn.wiring (σ := signature) (enc := encR) (encOp := encOp)
    (P := fun r => P r.1 ∧ r.2 < steps r.1)
    (fun r _ => binPowRightSel (m r.1) (W r.1) (L r.1)) (by space) (by space)
    (fun q =>
      let m' := m q.1.1
      let W' := W q.1.1
      let L' := L q.1.1
      if q.2 < m' * m' * W' then 2 + L' + q.2 else 2 + L' + (q.2 - m' * m' * W'))
    (by space)
    (fun r _ i => by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
        simp [binPowRightSel, -Fin.natAdd_eq_addNat] <;> omega)
  have hstep : LinearSpaceCodeOn (fun r : α × ℕ => P r.1 ∧ r.2 < steps r.1)
      (fun r h => binPowStep (m r.1) (W r.1) (L r.1) (mulLeft r.1 h.1) (exp r.1) r.2)
      encR encOp :=
    LinearSpaceCodeOn.append arity_le_two (linearSpaceCodeOn_zeroOne (by space))
      (LinearSpaceCodeOn.append arity_le_two
        (LinearSpaceCodeOn.comp arity_le_two (hmul.comp_param (fst _ _) fun _ h => h.1) hleftSel)
        (LinearSpaceCodeOn.comp arity_le_two
          (linearSpaceCode_matMul.comp_param (f := fun r : α × ℕ => (m r.1, W r.1))
            (by space) (fun _ _ => trivial)) hrightSel))
  exact LinearSpaceCodeOn.stepChain arity_le_two hsteps hstep
    (fun _ _ _ _ => by simp only [size_binPowStep])
    (fun a h _ _ => GateOutputs.append (gateOutputs_zeroOne _)
      (GateOutputs.append (GateOutputs.comp (hmul_gate a h))
        (GateOutputs.comp (gateOutputs_matMul _ _))))

end Modular

end Cslib.Circuits.Boolean
