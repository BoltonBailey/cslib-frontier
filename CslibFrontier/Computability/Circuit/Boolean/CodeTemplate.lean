/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.Formula
import Mathlib.Tactic.FinCases

/-!
# Uniform instantiation of fixed De Morgan formula templates

Specializes `Cslib.Circuits.Circuit.formulaCode` and the typed formula `(·.toCircuit.code)` rules
from `CslibFrontier.Computability.Circuit.Encoding.Combinators` to De Morgan formulas.

## Main definitions

* `Cslib.Circuits.Boolean.formulaCode`: the actual code of a fixed De Morgan formula at selected
  wires.

## Main results

* `Cslib.Circuits.Boolean.formulaCode_eq_code`: exact agreement with typed instantiation.
* `Cslib.Circuits.Boolean.computableInPolyTime_formulaCode`: instantiate a fixed formula
  at efficiently computed input wires.
* `Cslib.Circuits.Boolean.computableInPolyTime_code_input_toCircuit`,
  `computableInPolyTime_code_const_toCircuit`, `computableInPolyTime_code_not_toCircuit`,
  `computableInPolyTime_code_and_toCircuit`, `computableInPolyTime_code_or_toCircuit`,
  `computableInPolyTime_code_ite_toCircuit`: typed polynomial-time code rules for De Morgan
  formulas.
* `Cslib.Circuits.Boolean.and_toCircuit_eq` and `Cslib.Circuits.Boolean.andList_toCircuit_eq`
  identify the binary and balanced conjunctions. The rule
  `computableInPolyTime_code_andList_toCircuit` emits its code from a list of codes.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- Instantiate a De Morgan formula at raw wire numbers. -/
abbrev formulaCode {m : ℕ} (n : ℕ) (F : Formula signature m) (wires : Fin m → ℕ) :
    List (Op × List ℕ) × List ℕ :=
  Circuit.formulaCode n F wires

/-- Instantiating valid input wires constructs the renamed formula's circuit code. -/
theorem formulaCode_eq_code {n m : ℕ} (F : Formula signature m) (wires : Fin m → Fin n) :
    formulaCode n F (fun i => (wires i).val) = (F.rename wires).toCircuit.code :=
  Circuit.formulaCode_eq_code F wires

/-- A fixed formula's instantiated code is polynomial-time in the target input count and
selected binary wire numbers. -/
theorem computableInPolyTime_formulaCode {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {m : ℕ} (F : Formula signature m) {wires : α → Fin m → ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hwires : ∀ i, ComputableInPolyTime (fun a => wires a i) enc encNat) :
    ComputableInPolyTime (fun a => formulaCode (n a) F (wires a)) enc encCode :=
  Circuit.computableInPolyTime_formulaCode F hn hwires

/-- Emit the circuit code of a De Morgan input leaf `(Formula.input (w a)).toCircuit`. -/
theorem computableInPolyTime_code_input_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : (a : α) → Fin (n a)}
    (hw : ComputableInPolyTime (fun a => (w a).val) enc encNat) :
    ComputableInPolyTime (fun a => (Formula.input (σ := signature) (w a)).toCircuit.code)
      enc encCode :=
  Formula.computableInPolyTime_code_input_toCircuit (σ := signature) (encOp := encOp) hw

/-- Emit the circuit code of a De Morgan constant leaf `(Formula.const b).toCircuit`. -/
theorem computableInPolyTime_code_const_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (b : Bool) (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun a => (Formula.const (n := n a) b).toCircuit.code) enc encCode :=
  Formula.computableInPolyTime_code_gate_toCircuit (σ := signature) (encOp := encOp)
    (.const b) hn fun j => Fin.elim0 j

/-- Emit the circuit code of a negated De Morgan formula `(F a).not.toCircuit`. -/
theorem computableInPolyTime_code_not_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {F : (a : α) → Formula signature (n a)}
    (hn : ComputableInPolyTime n enc encNat)
    (hF : ComputableInPolyTime (fun a => (F a).toCircuit.code) enc encCode) :
    ComputableInPolyTime (fun a => (F a).not.toCircuit.code) enc encCode :=
  Formula.computableInPolyTime_code_gate_toCircuit (σ := signature) (encOp := encOp)
    .not hn fun j => by
      fin_cases j
      exact hF

/-- Emit the circuit code of a conjunction `((F a).and (G a)).toCircuit`. -/
theorem computableInPolyTime_code_and_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {F G : (a : α) → Formula signature (n a)}
    (hn : ComputableInPolyTime n enc encNat)
    (hF : ComputableInPolyTime (fun a => (F a).toCircuit.code) enc encCode)
    (hG : ComputableInPolyTime (fun a => (G a).toCircuit.code) enc encCode) :
    ComputableInPolyTime (fun a => ((F a).and (G a)).toCircuit.code) enc encCode :=
  Formula.computableInPolyTime_code_gate_toCircuit (σ := signature) (encOp := encOp)
    .and hn fun j => by
      fin_cases j
      · exact hF
      · exact hG

/-- Emit the circuit code of a disjunction `((F a).or (G a)).toCircuit`. -/
theorem computableInPolyTime_code_or_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {F G : (a : α) → Formula signature (n a)}
    (hn : ComputableInPolyTime n enc encNat)
    (hF : ComputableInPolyTime (fun a => (F a).toCircuit.code) enc encCode)
    (hG : ComputableInPolyTime (fun a => (G a).toCircuit.code) enc encCode) :
    ComputableInPolyTime (fun a => ((F a).or (G a)).toCircuit.code) enc encCode :=
  Formula.computableInPolyTime_code_gate_toCircuit (σ := signature) (encOp := encOp)
    .or hn fun j => by
      fin_cases j
      · exact hF
      · exact hG

/-- Emit the circuit code of a conditional choice of De Morgan formulas. -/
theorem computableInPolyTime_code_ite_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {p : α → Prop} [∀ a, Decidable (p a)]
    {t e : (a : α) → Formula signature (n a)}
    (hp : ComputableInPolyTime (fun a => decide (p a)) enc encBool)
    (ht : ComputableInPolyTime (fun a => (t a).toCircuit.code) enc encCode)
    (he : ComputableInPolyTime (fun a => (e a).toCircuit.code) enc encCode) :
    ComputableInPolyTime (fun a => (if p a then t a else e a).toCircuit.code) enc encCode :=
  Formula.computableInPolyTime_code_ite_toCircuit (σ := signature) (encOp := encOp) hp ht he

/-- A compiled conjunction is one AND gate composed after its two operands run side by side. -/
theorem and_toCircuit_eq {n : ℕ} (f g : Formula signature n) :
    (f.and g).toCircuit =
      (Circuit.oneGate (σ := signature) .and id).comp (f.toCircuit.append g.toCircuit) := by
  apply Circuit.code_injective
  simp only [Formula.and, Formula.toCircuit, Circuit.code_comp, Circuit.code_append,
    Circuit.code_pi, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  congr 1
  have hs : Circuit.shiftCodeWire n 0 = id := by funext i; simp [Circuit.shiftCodeWire]
  simp [Circuit.appendCodes, Circuit.appendCode, hs]

/-- Compilation of a formula conjunction uses a balanced circuit of binary AND gates. -/
theorem andList_toCircuit_eq {n : ℕ} (fs : List (Formula signature n)) :
    (Formula.andList fs).toCircuit =
      Circuit.balanced (Circuit.oneGate (σ := signature) .and id) (Formula.const true).toCircuit
        (fs.map Formula.toCircuit) := by
  unfold Formula.andList Formula.balanced Circuit.balanced
  change (fs.balancedFold Formula.and (Formula.const true) id).toCircuit = _
  rw [List.balancedFold_hom Formula.toCircuit
    (op' := fun a b => (Circuit.oneGate (σ := signature) .and id).comp (a.append b))
    and_toCircuit_eq]
  induction fs using List.balancedFold.induct with
  | case1 => simp only [List.map_nil, List.balancedFold_nil]
  | case2 f => simp only [List.map_cons, List.map_nil, List.balancedFold_singleton,
      Function.comp_apply, id_eq]
  | case3 f g fs ihl ihr =>
    rw [List.balancedFold_of_two_le (l := f :: g :: fs) (by simp),
      List.balancedFold_of_two_le (l := (f :: g :: fs).map Formula.toCircuit) (by simp)]
    simp only [List.length_map, ← List.map_take, ← List.map_drop]
    rw [ihl, ihr]

/-- Emit the exact balanced conjunction of a list of scalar formula codes. -/
theorem computableInPolyTime_code_andList_toCircuit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {fs : (a : α) → List (Formula signature (n a))}
    (hn : ComputableInPolyTime n enc encNat)
    (hf : ComputableInPolyTime (fun a => (fs a).map (fun f => f.toCircuit.code))
      enc (encList encCode)) :
    ComputableInPolyTime (fun a => (Formula.andList (fs a)).toCircuit.code) enc encCode := by
  simp only [andList_toCircuit_eq]
  exact Circuit.computableInPolyTime_code_balanced hn (ComputableInPolyTime.const _)
    (computableInPolyTime_code_const_toCircuit true hn)
    (by simpa only [List.map_map, Function.comp_def] using hf)

end Cslib.Circuits.Boolean
