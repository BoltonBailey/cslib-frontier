/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.Atom
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Variable-count-aware DAG compilation of finite-variable first-order logic

The formula-based model-checking compiler in
`CslibFrontier/Computability/Circuit/Boolean/FirstOrder.lean` expands every quantifier into a
fresh subformula copy, yielding tree-like formulas of size `foSize φ * (n + 2) ^ foSize φ`. That
exponent depends on the syntax size of the formula rather than on its number of variables.

For the `v`-variable fragment `FO^v` (`Cslib.Logic.FO.FiniteVariable.Formula L v`), every
subformula depends only on the `n ^ v` assignments `Fin v → Fin n`. Compiling bottom-up into a
straight-line **DAG circuit** over the unbounded fan-in basis (`Circuit Unbounded.signature`)
computes all `n ^ v` truth values of each subformula once and fans them out to its parents:

* each atomic formula (`falsum`, `equal`, `rel`) contributes at most `n ^ v` gates and depth `1`,
* each implication `φ → ψ` combines the two `n ^ v`-wire bundles side by side and adds one
  negation and one binary disjunction per assignment (`2 * n ^ v` gates, `n ^ v` AND/OR gates,
  `+ 2` total depth, `+ 1` AND/OR depth),
* each existential quantifier `∃ xᵢ, φ` reads the `n ^ v` wires of `φ` and adds one `n`-ary
  disjunction per assignment (`n ^ v` gates, `+ 1` depth and `+ 1` AND/OR depth).

Thus every `v`-variable formula `φ` compiles to an unbounded fan-in DAG circuit of:
* total size at most `2 * formulaSize φ * n ^ v`,
* AND/OR gate count at most `formulaSize φ * n ^ v`,
* unweighted depth at most `formulaDepth φ` (independent of `n`), and
* AND/OR depth (`depthWith Unbounded.andOrCost`) at most `andOrDepth φ` (independent of `n`).

The core compiler `toCircuitAll` / `toCircuit` is parameterized by an atom specification
`spec : Atom L n → Fin N ⊕ Bool`, mapping each atomic fact on `Fin n` either to a circuit input
wire (`.inl i`) or to a hard-wired Boolean constant (`.inr b`). This single mechanism uniformly
covers:
1. pure relational structures (`exists_circuit_realize_structure`),
2. arbitrary built-in numerical relations `FO^v[arb]` via sum languages `L_in.sum L_num`
   (`exists_circuit_sum_arb`),
3. graph formulas with arbitrary numerical relations (`GraphExpansion`,
   `exists_circuit_graphExpansion_computes`), producing circuits directly on `edgeCount n` inputs
   (`Fin (BitString.Graph.edgeCount n)`).

As an immediate upper-bound application, the `k`-clique sentence `cliqueFormula k` in `FO^k`
compiles to constant-depth circuits with `n ^ k` variable-exponent size scaling
(`exists_circuit_computes_clique`). Combining `exists_circuit_graphExpansion_computes` with the
`AC⁰` lower bound for `k`-clique in
`CslibFrontier/Computability/Circuit/Boolean/RossmanClique/LowerBound.lean` yields the strict
`FO^v[arb]` hierarchy separation in
`CslibFrontier/Computability/Circuit/Boolean/RossmanClique/FirstOrderHierarchy.lean`.

## Main definitions

* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.formulaSize`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.formulaDepth`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.andOrDepth`: syntax size, circuit depth,
  and AND/OR depth measures for `GenFormula`.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.SpecMatches`: agreement between an atom
  specification `Atom L n → Fin N ⊕ Bool`, an input word, and an `L.Structure (Fin n)`.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.toCircuitAll`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.toCircuit`: multi-assignment and
  single-assignment DAG compilers into `Circuit Unbounded.signature`.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.GraphExpansion`: expansion of an arbitrary
  numerical `L`-structure on `Fin n` by a simple graph on a designated binary relation symbol `E`.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.cliqueFormula`: computable `k`-variable
  `FO^k` sentence defining `k`-clique on simple graphs.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.eval_toCircuitAll`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.eval_toCircuit`: semantic correctness.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.size_toCircuit_le`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.cost_andOrCost_toCircuit_le`:
  variable-exponent `O_φ(n ^ v)` gate-count bounds.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.depth_toCircuit_le`,
  `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.depthWith_andOrCost_toCircuit_le`:
  `n`-independent depth and AND/OR-depth bounds.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_realize_structure`: pure
  relational `FO^v` model checking on arbitrary `n`-element structures.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_sum_arb`: `FO^v[arb]`
  compilation for sum languages `L_in.sum L_num`.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_graphExpansion_computes`:
  `FO^v[arb]` compilation for graph properties on `edgeCount n` inputs.
* `Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_computes_clique`:
  constant-depth circuits with `n ^ k` variable-exponent size scaling for `k`-clique via
  `cliqueFormula k`.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
-/

public section

namespace Cslib.Circuits.Boolean.ModelChecking.FiniteVariable

open FirstOrder FirstOrder.Language
open Cslib.Logic.FO (Atom Model atomsOf equivModel)
open Cslib.Logic.FO.FiniteVariable (GenFormula ExistentialQuant)
open Cslib.BitString.Graph (Edge edgeCount edgeEquiv edge graph graph_adj)

/-! ### Formula size and depth measures -/

section Measures

variable {Q : Type} {L : Language} {v : ℕ}

/-- The number of syntactic nodes of a finite-variable formula. -/
@[expose] def formulaSize : GenFormula Q L v → ℕ
  | .falsum => 1
  | .equal _ _ => 1
  | .rel _ _ => 1
  | .imp φ ψ => formulaSize φ + formulaSize ψ + 1
  | .quant _ _ φ => formulaSize φ + 1

@[simp] theorem formulaSize_falsum : formulaSize (GenFormula.falsum : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaSize_equal (i j : Fin v) :
    formulaSize (GenFormula.equal i j : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaSize_rel {l : ℕ} (R : L.Relations l) (f : Fin l → Fin v) :
    formulaSize (GenFormula.rel R f : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaSize_imp (φ ψ : GenFormula Q L v) :
    formulaSize (GenFormula.imp φ ψ) = formulaSize φ + formulaSize ψ + 1 := rfl

@[simp] theorem formulaSize_quant (q : Q) (i : Fin v) (φ : GenFormula Q L v) :
    formulaSize (GenFormula.quant q i φ) = formulaSize φ + 1 := rfl

/-- Unweighted circuit-depth bound for a finite-variable formula: atomic formulas have depth `1`,
implications add `2` (negation plus binary disjunction), and quantifiers add `1`. -/
@[expose] def formulaDepth : GenFormula Q L v → ℕ
  | .falsum => 1
  | .equal _ _ => 1
  | .rel _ _ => 1
  | .imp φ ψ => max (formulaDepth φ) (formulaDepth ψ) + 2
  | .quant _ _ φ => formulaDepth φ + 1

@[simp] theorem formulaDepth_falsum :
    formulaDepth (GenFormula.falsum : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaDepth_equal (i j : Fin v) :
    formulaDepth (GenFormula.equal i j : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaDepth_rel {l : ℕ} (R : L.Relations l) (f : Fin l → Fin v) :
    formulaDepth (GenFormula.rel R f : GenFormula Q L v) = 1 := rfl

@[simp] theorem formulaDepth_imp (φ ψ : GenFormula Q L v) :
    formulaDepth (GenFormula.imp φ ψ) = max (formulaDepth φ) (formulaDepth ψ) + 2 := rfl

@[simp] theorem formulaDepth_quant (q : Q) (i : Fin v) (φ : GenFormula Q L v) :
    formulaDepth (GenFormula.quant q i φ) = formulaDepth φ + 1 := rfl

/-- AND/OR circuit-depth bound (`depthWith Unbounded.andOrCost`) for a finite-variable formula:
negations are free, so both implications and quantifiers add `1`. -/
@[expose] def andOrDepth : GenFormula Q L v → ℕ
  | .falsum => 1
  | .equal _ _ => 1
  | .rel _ _ => 1
  | .imp φ ψ => max (andOrDepth φ) (andOrDepth ψ) + 1
  | .quant _ _ φ => andOrDepth φ + 1

@[simp] theorem andOrDepth_falsum :
    andOrDepth (GenFormula.falsum : GenFormula Q L v) = 1 := rfl

@[simp] theorem andOrDepth_equal (i j : Fin v) :
    andOrDepth (GenFormula.equal i j : GenFormula Q L v) = 1 := rfl

@[simp] theorem andOrDepth_rel {l : ℕ} (R : L.Relations l) (f : Fin l → Fin v) :
    andOrDepth (GenFormula.rel R f : GenFormula Q L v) = 1 := rfl

@[simp] theorem andOrDepth_imp (φ ψ : GenFormula Q L v) :
    andOrDepth (GenFormula.imp φ ψ) = max (andOrDepth φ) (andOrDepth ψ) + 1 := rfl

@[simp] theorem andOrDepth_quant (q : Q) (i : Fin v) (φ : GenFormula Q L v) :
    andOrDepth (GenFormula.quant q i φ) = andOrDepth φ + 1 := rfl

end Measures

/-! ### Basic unbounded-fan-in DAG building blocks -/

/-- Reindexing outputs does not increase weighted circuit depth. -/
private theorem depthWith_comapOutputs_le {σ : Signature} (cost : σ.Op → ℕ) {n m p : ℕ}
    (c : Circuit σ n m) (f : Fin p → Fin m) :
    (c.comapOutputs f).depthWith cost ≤ c.depthWith cost :=
  (Circuit.depthWith_le_iff cost _).2 fun j => c.wireDepthsWith_outputs_le_depthWith cost (f j)

/-- Reindexing outputs does not increase unweighted circuit depth. -/
private theorem depth_comapOutputs_le {σ : Signature} {n m p : ℕ} (c : Circuit σ n m)
    (f : Fin p → Fin m) : (c.comapOutputs f).depth ≤ c.depth := by
  simpa only [Circuit.depthWith_one] using depthWith_comapOutputs_le 1 c f

/-- A constant Boolean gate on `N` inputs (`and 0` for `true`, `or 0` for `false`). -/
private def constGate (N : ℕ) : Bool → Circuit Unbounded.signature N 1
  | true => Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  | false => Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0

private theorem eval_constGate (N : ℕ) (b : Bool) (x : Fin N → Bool) (j : Fin 1) :
    (constGate N b).eval Unbounded.interpretation x j = b := by
  cases b <;> simp [constGate]

private theorem size_constGate (N : ℕ) (b : Bool) : (constGate N b).size = 1 := by
  cases b <;> rfl

private theorem cost_program_constGate_andOrCost (N : ℕ) (b : Bool) :
    (constGate N b).program.cost Unbounded.andOrCost = 1 := by
  cases b <;> simp only [constGate, Circuit.cost_program_oneGate, Unbounded.andOrCost]

private theorem depth_constGate (N : ℕ) (b : Bool) : (constGate N b).depth = 1 := by
  cases b <;> exact Circuit.depth_oneGate _ _

private theorem depthWith_andOrCost_constGate (N : ℕ) (b : Bool) :
    (constGate N b).depthWith Unbounded.andOrCost = 1 := by
  cases b <;> simp only [constGate, Circuit.depthWith_oneGate, Unbounded.andOrCost]

/-- Compile a single atom specification: an input wire (zero gates) or a hard-wired constant
(one gate). -/
private def atomGate (N : ℕ) : Fin N ⊕ Bool → Circuit Unbounded.signature N 1
  | .inl i => Circuit.wiring Unbounded.signature fun _ => i
  | .inr b => constGate N b

private theorem eval_atomGate (N : ℕ) (s : Fin N ⊕ Bool) (x : Fin N → Bool) (j : Fin 1) :
    (atomGate N s).eval Unbounded.interpretation x j =
      match s with | .inl i => x i | .inr b => b := by
  cases s with
  | inl i => rfl
  | inr b => exact eval_constGate N b x j

private theorem size_atomGate_le (N : ℕ) (s : Fin N ⊕ Bool) : (atomGate N s).size ≤ 1 := by
  cases s with
  | inl _ => simp only [atomGate, Circuit.size_wiring, Nat.zero_le]
  | inr b => simp only [atomGate, size_constGate, le_refl]

private theorem cost_program_atomGate_andOrCost_le (N : ℕ) (s : Fin N ⊕ Bool) :
    (atomGate N s).program.cost Unbounded.andOrCost ≤ 1 := by
  cases s with
  | inl _ => simp only [atomGate, Circuit.cost_program_wiring, Nat.zero_le]
  | inr b => simp only [atomGate, cost_program_constGate_andOrCost, le_refl]

private theorem depth_atomGate_le (N : ℕ) (s : Fin N ⊕ Bool) : (atomGate N s).depth ≤ 1 := by
  cases s with
  | inl _ => simp only [atomGate, Circuit.depth_wiring, Nat.zero_le]
  | inr b => simp only [atomGate, depth_constGate, le_refl]

private theorem depthWith_andOrCost_atomGate_le (N : ℕ) (s : Fin N ⊕ Bool) :
    (atomGate N s).depthWith Unbounded.andOrCost ≤ 1 := by
  cases s with
  | inl _ => simp only [atomGate, Circuit.depthWith_wiring, Nat.zero_le]
  | inr b => simp only [atomGate, depthWith_andOrCost_constGate, le_refl]

/-- Implication gadget for coordinate `idx` of a pair of `M`-bit bundles: computes
`¬x_left(idx) ∨ x_right(idx)` using one negation gate and one binary disjunction gate. -/
private def impOne (M : ℕ) (idx : Fin M) : Circuit Unbounded.signature (M + M) 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or 2) id).comp
    ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => Fin.castAdd M idx).append
      (Circuit.wiring Unbounded.signature fun _ : Fin 1 => Fin.natAdd M idx))

private theorem eval_impOne_eq_true_iff (M : ℕ) (idx : Fin M) (x : Fin (M + M) → Bool) :
    (impOne M idx).eval Unbounded.interpretation x 0 = true ↔
      (x (Fin.castAdd M idx) = true → x (Fin.natAdd M idx) = true) := by
  simp only [impOne, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
    decide_eq_true_iff, Fin.exists_fin_two, id_eq, Circuit.eval_append]
  have h0 : Fin.append
      ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => Fin.castAdd M idx).eval
        Unbounded.interpretation x)
      ((Circuit.wiring Unbounded.signature fun _ : Fin 1 => Fin.natAdd M idx).eval
        Unbounded.interpretation x) 0 = !x (Fin.castAdd M idx) :=
    Fin.append_left _ _ (0 : Fin 1)
  have h1 : Fin.append
      ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => Fin.castAdd M idx).eval
        Unbounded.interpretation x)
      ((Circuit.wiring Unbounded.signature fun _ : Fin 1 => Fin.natAdd M idx).eval
        Unbounded.interpretation x) 1 = x (Fin.natAdd M idx) :=
    Fin.append_right _ _ (0 : Fin 1)
  rw [h0, h1, Bool.not_eq_true', Bool.eq_false_iff, imp_iff_not_or]

private theorem size_impOne (M : ℕ) (idx : Fin M) : (impOne M idx).size = 2 := by
  simp only [circuit_simps, impOne]

private theorem cost_program_impOne_andOrCost (M : ℕ) (idx : Fin M) :
    (impOne M idx).program.cost Unbounded.andOrCost = 1 := by
  simp only [impOne, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_oneGate, Circuit.cost_program_wiring, Unbounded.andOrCost]

private theorem depth_impOne_le (M : ℕ) (idx : Fin M) : (impOne M idx).depth ≤ 2 := by
  circuit_bound [impOne]

private theorem depthWith_andOrCost_impOne_le (M : ℕ) (idx : Fin M) :
    (impOne M idx).depthWith Unbounded.andOrCost ≤ 1 := by
  refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
    Unbounded.andOrCost _ _).trans ?_
  have h1 : ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => Fin.castAdd M idx).append
      (Circuit.wiring Unbounded.signature fun _ : Fin 1 => Fin.natAdd M idx)).depthWith
        Unbounded.andOrCost ≤ 0 := by
    refine (Circuit.depthWith_append_le (σ := Unbounded.signature)
      Unbounded.andOrCost _ _).trans ?_
    simp only [Circuit.depthWith_oneGate, Unbounded.andOrCost_not,
      Circuit.depthWith_wiring, max_self, le_refl]
  simp only [Circuit.depthWith_oneGate, Unbounded.andOrCost_or]
  exact Nat.add_le_add_left h1 1

/-- Parallel layer applying pointwise implication to two `M`-bit wire bundles. -/
private def impLayer (M : ℕ) : Circuit Unbounded.signature (M + M) M :=
  Circuit.pi (impOne M)

private theorem eval_impLayer_eq_true_iff (M : ℕ) (u v : Fin M → Bool) (idx : Fin M) :
    (impLayer M).eval Unbounded.interpretation (Fin.append u v) idx = true ↔
      (u idx = true → v idx = true) := by
  simp only [impLayer, Circuit.eval_pi]
  rw [eval_impOne_eq_true_iff, Fin.append_left, Fin.append_right]

private theorem size_impLayer (M : ℕ) : (impLayer M).size = 2 * M := by
  simp only [impLayer, Circuit.size_pi, size_impOne, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

private theorem cost_program_impLayer_andOrCost (M : ℕ) :
    (impLayer M).program.cost Unbounded.andOrCost = M := by
  simp only [impLayer, Circuit.cost_program_pi, cost_program_impOne_andOrCost, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem depth_impLayer_le (M : ℕ) : (impLayer M).depth ≤ 2 :=
  Circuit.depth_pi_le _ fun idx => depth_impOne_le M idx

private theorem depthWith_andOrCost_impLayer_le (M : ℕ) :
    (impLayer M).depthWith Unbounded.andOrCost ≤ 1 :=
  Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _
    fun idx => depthWith_andOrCost_impOne_le M idx

/-- Existential-quantifier gate for assignment index `idx`: an `n`-ary disjunction over all
updates of variable `i` to elements `c : Fin n`. -/
private def exOne (v n : ℕ) (i : Fin v) (idx : Fin (n ^ v)) :
    Circuit Unbounded.signature (n ^ v) 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.or n) fun c : Fin n =>
    finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm idx) i c)

/-- Parallel layer computing existential quantification of variable `i` simultaneously for all
`n ^ v` assignments, sharing the subformula's `n ^ v` output wires. -/
private def exLayer (v n : ℕ) (i : Fin v) : Circuit Unbounded.signature (n ^ v) (n ^ v) :=
  Circuit.pi (exOne v n i)

private theorem eval_exLayer_eq_true_iff (v n : ℕ) (i : Fin v) (x : Fin (n ^ v) → Bool)
    (idx : Fin (n ^ v)) :
    (exLayer v n i).eval Unbounded.interpretation x idx = true ↔
      ∃ c : Fin n,
        x (finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm idx) i c)) = true := by
  simp only [exLayer, exOne, Circuit.eval_pi, Circuit.eval_oneGate, Unbounded.interpretation_or,
    decide_eq_true_iff]

private theorem size_exLayer (v n : ℕ) (i : Fin v) : (exLayer v n i).size = n ^ v := by
  simp only [exLayer, exOne, Circuit.size_pi, Circuit.size_oneGate, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem cost_program_exLayer_andOrCost (v n : ℕ) (i : Fin v) :
    (exLayer v n i).program.cost Unbounded.andOrCost = n ^ v := by
  simp only [exLayer, exOne, Circuit.cost_program_pi, Circuit.cost_program_oneGate,
    Unbounded.andOrCost_or, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

private theorem depth_exLayer_le (v n : ℕ) (i : Fin v) : (exLayer v n i).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp only [exOne, Circuit.depth_oneGate, le_refl]

private theorem depthWith_andOrCost_exLayer_le (v n : ℕ) (i : Fin v) :
    (exLayer v n i).depthWith Unbounded.andOrCost ≤ 1 :=
  Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _ fun _ => by
    simp only [exOne, Circuit.depthWith_oneGate, Unbounded.andOrCost_or, le_refl]

/-! ### Core DAG circuit compiler -/

section CoreCompiler

variable {L : Language} {v n N : ℕ}

/-- Agreement between an atom specification `spec : Atom L n → Fin N ⊕ Bool`, a circuit input
`x : Fin N → Bool`, and an `L`-structure on `Fin n`: every atomic fact `R(t)` holds in the
structure iff its wire reads `true` (for input atoms `.inl i`) or its constant is `true`
(for hard-wired atoms `.inr b`). -/
@[expose] def SpecMatches (spec : Atom L n → Fin N ⊕ Bool) (x : Fin N → Bool)
    [L.Structure (Fin n)] : Prop :=
  ∀ {l : ℕ} (R : L.Relations l) (t : Fin l → Fin n),
    Structure.RelMap R t ↔ (match spec ⟨⟨l, R⟩, t⟩ with | .inl i => x i | .inr b => b) = true

/-- Compile a `v`-variable formula into an unbounded fan-in DAG circuit with `n ^ v` outputs,
one for every assignment `a : Fin v → Fin n` (indexed through `finFunctionFinEquiv`). Repeated
subformulas and quantified bodies are evaluated once and shared across all assignments. -/
def toCircuitAll (spec : Atom L n → Fin N ⊕ Bool) :
    Cslib.Logic.FO.FiniteVariable.Formula L v → Circuit Unbounded.signature N (n ^ v)
  | .falsum => Circuit.pi fun _ : Fin (n ^ v) => constGate N false
  | .equal i j => Circuit.pi fun idx : Fin (n ^ v) =>
      constGate N (decide (finFunctionFinEquiv.symm idx i = finFunctionFinEquiv.symm idx j))
  | .rel R f => Circuit.pi fun idx : Fin (n ^ v) =>
      atomGate N (spec ⟨⟨_, R⟩, finFunctionFinEquiv.symm idx ∘ f⟩)
  | .imp φ ψ => (impLayer (n ^ v)).comp ((toCircuitAll spec φ).append (toCircuitAll spec ψ))
  | .quant .ex i φ => (exLayer v n i).comp (toCircuitAll spec φ)

/-- Compile a `v`-variable formula at a chosen assignment `a : Fin v → Fin n` into a single-output
unbounded fan-in DAG circuit by selecting coordinate `finFunctionFinEquiv a` of `toCircuitAll`. -/
def toCircuit (spec : Atom L n → Fin N ⊕ Bool) (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (a : Fin v → Fin n) : Circuit Unbounded.signature N 1 :=
  (toCircuitAll spec φ).comapOutputs fun _ => finFunctionFinEquiv a

/-- Multi-assignment correctness indexed by `Fin (n ^ v)`. -/
private theorem eval_toCircuitAll_symm [L.Structure (Fin n)] {spec : Atom L n → Fin N ⊕ Bool}
    {x : Fin N → Bool} (hspec : SpecMatches spec x)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (idx : Fin (n ^ v)) :
    (toCircuitAll spec φ).eval Unbounded.interpretation x idx = true ↔
      φ.Realize (finFunctionFinEquiv.symm idx) := by
  induction φ generalizing idx with
  | falsum =>
    simp only [toCircuitAll, Circuit.eval_pi, eval_constGate, Bool.false_eq_true,
      GenFormula.realize_falsum]
  | equal i j =>
    simp only [toCircuitAll, Circuit.eval_pi, eval_constGate, decide_eq_true_iff,
      GenFormula.realize_equal]
  | rel R f =>
    simp only [toCircuitAll, Circuit.eval_pi, eval_atomGate, GenFormula.realize_rel]
    exact (hspec R (finFunctionFinEquiv.symm idx ∘ f)).symm
  | imp φ ψ ihφ ihψ =>
    simp only [toCircuitAll, Circuit.eval_comp, Circuit.eval_append, GenFormula.realize_imp]
    rw [eval_impLayer_eq_true_iff, ihφ, ihψ]
  | quant q i φ ih =>
    cases q
    simp only [toCircuitAll, Circuit.eval_comp, GenFormula.realize_quant,
      Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
    rw [eval_exLayer_eq_true_iff]
    refine exists_congr fun c => ?_
    rw [ih, Equiv.symm_apply_apply]

/-- **Correctness of the multi-assignment DAG compiler** indexed directly by assignments `a`. -/
theorem eval_toCircuitAll [L.Structure (Fin n)] {spec : Atom L n → Fin N ⊕ Bool}
    {x : Fin N → Bool} (hspec : SpecMatches spec x)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuitAll spec φ).eval Unbounded.interpretation x (finFunctionFinEquiv a) = true ↔
      φ.Realize a := by
  simpa only [Equiv.symm_apply_apply] using eval_toCircuitAll_symm hspec φ (finFunctionFinEquiv a)

/-- **Correctness of the single-output DAG compiler**: `toCircuit spec φ a` decides `φ.Realize a`
on every `L`-structure on `Fin n` matching `spec` at `x`. -/
theorem eval_toCircuit [L.Structure (Fin n)] {spec : Atom L n → Fin N ⊕ Bool}
    {x : Fin N → Bool} (hspec : SpecMatches spec x)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit spec φ a).eval Unbounded.interpretation x 0 = true ↔ φ.Realize a := by
  simpa only [toCircuit, Circuit.eval_comapOutputs, Function.comp_apply] using
    eval_toCircuitAll hspec φ a

/-- **Variable-exponent total gate-count bound**: `toCircuitAll spec φ` has at most
`2 * formulaSize φ * n ^ v` gates, with exponent `v` independent of `formulaSize φ`. -/
theorem size_toCircuitAll_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    (toCircuitAll spec φ).size ≤ 2 * formulaSize φ * n ^ v := by
  induction φ with
  | falsum =>
    simp only [toCircuitAll, Circuit.size_pi, size_constGate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, formulaSize_falsum]
    omega
  | equal i j =>
    simp only [toCircuitAll, Circuit.size_pi, size_constGate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, formulaSize_equal]
    omega
  | rel R f =>
    simp only [toCircuitAll, Circuit.size_pi, formulaSize_rel, mul_one]
    have hsum : (∑ idx : Fin (n ^ v),
        (atomGate N (spec ⟨⟨_, R⟩, finFunctionFinEquiv.symm idx ∘ f⟩)).size) ≤
        ∑ _idx : Fin (n ^ v), 1 :=
      Finset.sum_le_sum fun idx _ => size_atomGate_le N _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  | imp φ ψ ihφ ihψ =>
    simp only [toCircuitAll, Circuit.size_comp, Circuit.size_append, size_impLayer, formulaSize_imp]
    calc (toCircuitAll spec φ).size + (toCircuitAll spec ψ).size + 2 * n ^ v
        ≤ 2 * formulaSize φ * n ^ v + 2 * formulaSize ψ * n ^ v + 2 * n ^ v :=
          Nat.add_le_add_right (Nat.add_le_add ihφ ihψ) _
      _ = 2 * (formulaSize φ + formulaSize ψ + 1) * n ^ v := by ring
  | quant q i φ ih =>
    cases q
    simp only [toCircuitAll, Circuit.size_comp, size_exLayer, formulaSize_quant]
    calc (toCircuitAll spec φ).size + n ^ v
        ≤ 2 * formulaSize φ * n ^ v + n ^ v := Nat.add_le_add_right ih _
      _ ≤ 2 * formulaSize φ * n ^ v + 2 * n ^ v := Nat.add_le_add_left (by omega) _
      _ = 2 * (formulaSize φ + 1) * n ^ v := by ring

/-- **Variable-exponent total gate-count bound** for the single-output circuit `toCircuit`. -/
theorem size_toCircuit_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit spec φ a).size ≤ 2 * formulaSize φ * n ^ v :=
  size_toCircuitAll_le spec φ

/-- **Variable-exponent AND/OR gate-count bound**: `toCircuitAll spec φ` uses at most
`formulaSize φ * n ^ v` AND/OR gates (at most one per `(subformula, assignment)` pair). -/
theorem cost_andOrCost_toCircuitAll_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    (toCircuitAll spec φ).program.cost Unbounded.andOrCost ≤ formulaSize φ * n ^ v := by
  induction φ with
  | falsum =>
    simp only [toCircuitAll, Circuit.cost_program_pi, cost_program_constGate_andOrCost,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      formulaSize_falsum, one_mul, le_refl]
  | equal i j =>
    simp only [toCircuitAll, Circuit.cost_program_pi, cost_program_constGate_andOrCost,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      formulaSize_equal, one_mul, le_refl]
  | rel R f =>
    simp only [toCircuitAll, Circuit.cost_program_pi, formulaSize_rel, one_mul]
    calc ∑ idx : Fin (n ^ v),
          (atomGate N (spec ⟨⟨_, R⟩, finFunctionFinEquiv.symm idx ∘ f⟩)).program.cost
            Unbounded.andOrCost
        ≤ ∑ _idx : Fin (n ^ v), 1 :=
          Finset.sum_le_sum fun idx _ => cost_program_atomGate_andOrCost_le N _
      _ = n ^ v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  | imp φ ψ ihφ ihψ =>
    simp only [toCircuitAll, Circuit.cost_program_comp, Circuit.cost_program_append,
      cost_program_impLayer_andOrCost, formulaSize_imp]
    calc (toCircuitAll spec φ).program.cost Unbounded.andOrCost +
            (toCircuitAll spec ψ).program.cost Unbounded.andOrCost + n ^ v
        ≤ formulaSize φ * n ^ v + formulaSize ψ * n ^ v + n ^ v :=
          Nat.add_le_add_right (Nat.add_le_add ihφ ihψ) _
      _ = (formulaSize φ + formulaSize ψ + 1) * n ^ v := by ring
  | quant q i φ ih =>
    cases q
    simp only [toCircuitAll, Circuit.cost_program_comp, cost_program_exLayer_andOrCost,
      formulaSize_quant]
    calc (toCircuitAll spec φ).program.cost Unbounded.andOrCost + n ^ v
        ≤ formulaSize φ * n ^ v + n ^ v := Nat.add_le_add_right ih _
      _ = (formulaSize φ + 1) * n ^ v := by ring

/-- **Variable-exponent AND/OR gate-count bound** for the single-output circuit `toCircuit`. -/
theorem cost_andOrCost_toCircuit_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit spec φ a).program.cost Unbounded.andOrCost ≤ formulaSize φ * n ^ v :=
  cost_andOrCost_toCircuitAll_le spec φ

/-- **Constant unweighted depth bound**: `(toCircuitAll spec φ).depth` is bounded by
`formulaDepth φ`, independently of `n`. -/
theorem depth_toCircuitAll_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    (toCircuitAll spec φ).depth ≤ formulaDepth φ := by
  induction φ with
  | falsum =>
    exact Circuit.depth_pi_le _ fun _ => (depth_constGate N false).le
  | equal i j =>
    exact Circuit.depth_pi_le _ fun _ => (depth_constGate N _).le
  | rel R f =>
    exact Circuit.depth_pi_le _ fun _ => depth_atomGate_le N _
  | imp φ ψ ihφ ihψ =>
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer := depth_impLayer_le (n ^ v)
    have happ := (Circuit.depth_append_le (toCircuitAll spec φ) (toCircuitAll spec ψ)).trans
      (max_le_max ihφ ihψ)
    simp only [formulaDepth_imp]
    omega
  | quant q i φ ih =>
    cases q
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer := depth_exLayer_le v n i
    simp only [formulaDepth_quant]
    omega

/-- **Constant unweighted depth bound** for the single-output circuit `toCircuit`. -/
theorem depth_toCircuit_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit spec φ a).depth ≤ formulaDepth φ :=
  (depth_comapOutputs_le _ _).trans (depth_toCircuitAll_le spec φ)

/-- **Constant AND/OR depth bound**: `(toCircuitAll spec φ).depthWith Unbounded.andOrCost` is
bounded by `andOrDepth φ`, independently of `n`. -/
theorem depthWith_andOrCost_toCircuitAll_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    (toCircuitAll spec φ).depthWith Unbounded.andOrCost ≤ andOrDepth φ := by
  induction φ with
  | falsum =>
    exact Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _ fun _ =>
      (depthWith_andOrCost_constGate N false).le
  | equal i j =>
    exact Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _ fun _ =>
      (depthWith_andOrCost_constGate N _).le
  | rel R f =>
    exact Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _ fun _ =>
      depthWith_andOrCost_atomGate_le N _
  | imp φ ψ ihφ ihψ =>
    refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
      Unbounded.andOrCost _ _).trans ?_
    have hlayer := depthWith_andOrCost_impLayer_le (n ^ v)
    have happ := (Circuit.depthWith_append_le (σ := Unbounded.signature) Unbounded.andOrCost
      (toCircuitAll spec φ) (toCircuitAll spec ψ)).trans (max_le_max ihφ ihψ)
    simp only [andOrDepth_imp]
    omega
  | quant q i φ ih =>
    cases q
    refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
      Unbounded.andOrCost _ _).trans ?_
    have hlayer := depthWith_andOrCost_exLayer_le v n i
    simp only [andOrDepth_quant]
    omega

/-- **Constant AND/OR depth bound** for the single-output circuit `toCircuit`. -/
theorem depthWith_andOrCost_toCircuit_le (spec : Atom L n → Fin N ⊕ Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit spec φ a).depthWith Unbounded.andOrCost ≤ andOrDepth φ :=
  (depthWith_comapOutputs_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans
    (depthWith_andOrCost_toCircuitAll_le spec φ)

end CoreCompiler

/-! ### Pure relational structures -/

section PureRelational

variable {L : Language} [L.IsRelational] {v n N : ℕ}

private def relationalSpec (e : Atom L n ≃ Fin N) : Atom L n → Fin N ⊕ Bool :=
  fun a => .inl (e a)

private theorem specMatches_relationalSpec_model (e : Atom L n ≃ Fin N) (x : Atom L n → Bool) :
    @SpecMatches L n N (relationalSpec e) (x ∘ e.symm)
      (inferInstanceAs (L.Structure (Model x))) := by
  intro l R t
  let α : Atom L n := ⟨⟨l, R⟩, t⟩
  change x α = true ↔ (x ∘ e.symm) (e α) = true
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

private theorem eval_toCircuit_model (e : Atom L n ≃ Fin N) (x : Atom L n → Bool)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → Fin n) :
    (toCircuit (relationalSpec e) φ a).eval Unbounded.interpretation (x ∘ e.symm) 0 = true ↔
      φ.Realize (M := Model x) a :=
  @eval_toCircuit L v n N (inferInstanceAs (L.Structure (Model x)))
    (relationalSpec e) (x ∘ e.symm) (specMatches_relationalSpec_model e x) φ a

private theorem realize_iff_atomsOf {M : Type*} [L.Structure M] (eM : M ≃ Fin n)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → M) :
    φ.Realize a ↔ φ.Realize (M := Model (atomsOf (L := L) eM)) (eM ∘ a) := by
  rw [← Cslib.Logic.FO.FiniteVariable.Formula.realize_toFormula,
    ← Cslib.Logic.FO.FiniteVariable.Formula.realize_toFormula]
  exact (StrongHomClass.realize_formula (equivModel (L := L) eM) φ.toFormula).symm

/-- On arbitrary `n`-element structures (`0 < n`), a `v`-variable sentence (`φ.freeVars = ∅`) is
decided through its atomic facts by a single constant-depth, `O_φ(n ^ v)`-size DAG circuit. -/
theorem exists_circuit_realize_structure (e : Atom L n ≃ Fin N)
    {φ : Cslib.Logic.FO.FiniteVariable.Formula L v} (hfree : φ.freeVars = ∅) (hn : 0 < n) :
    ∃ C : Circuit Unbounded.signature N 1,
      (∀ (M : Type) [L.Structure M] (eM : M ≃ Fin n) (a : Fin v → M),
        C.eval Unbounded.interpretation (atomsOf (L := L) eM ∘ e.symm) 0 = true ↔ φ.Realize a) ∧
      C.depth ≤ formulaDepth φ ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth φ ∧
      C.size ≤ 2 * formulaSize φ * n ^ v := by
  let a₀ : Fin v → Fin n := fun _ => ⟨0, hn⟩
  refine ⟨toCircuit (relationalSpec e) φ a₀, fun M _ eM a => ?_,
    depth_toCircuit_le _ φ a₀,
    depthWith_andOrCost_toCircuit_le _ φ a₀,
    size_toCircuit_le _ φ a₀⟩
  refine (eval_toCircuit_model e (atomsOf (L := L) eM) φ a₀).trans ?_
  refine (GenFormula.realize_congr (M := Model (atomsOf (L := L) eM)) (a' := eM ∘ a)
    fun i hi => ?_).trans (realize_iff_atomsOf eM φ a).symm
  rw [hfree] at hi
  exact absurd hi (Finset.notMem_empty i)

end PureRelational

/-! ### `FO^v[arb]`: arbitrary built-in numerical relations via sum languages -/

section SumArb

variable {L_in L_num : Language} {v n N : ℕ}

private def sumSpec (e : Atom L_in n ≃ Fin N) (numStruct : L_num.Structure (Fin n))
    [∀ l (R : L_num.Relations l) t, Decidable (numStruct.RelMap R t)] :
    Atom (L_in.sum L_num) n → Fin N ⊕ Bool
  | ⟨⟨l, .inl R⟩, t⟩ => .inl (e ⟨⟨l, R⟩, t⟩)
  | ⟨⟨_, .inr R⟩, t⟩ => .inr (decide (numStruct.RelMap R t))

private theorem specMatches_sumSpec (e : Atom L_in n ≃ Fin N) (s : L_in.Structure (Fin n))
    (numStruct : L_num.Structure (Fin n))
    [∀ l (R : L_num.Relations l) t, Decidable (numStruct.RelMap R t)] :
    letI : L_in.Structure (Fin n) := s
    letI : L_num.Structure (Fin n) := numStruct
    SpecMatches (sumSpec e numStruct) (atomsOf (L := L_in) (Equiv.refl _) ∘ e.symm) := by
  classical
  let : L_in.Structure (Fin n) := s
  let : L_num.Structure (Fin n) := numStruct
  intro l R t
  cases R with
  | inl R =>
    let α : Atom L_in n := ⟨⟨l, R⟩, t⟩
    change s.RelMap R t ↔ atomsOf (L := L_in) (Equiv.refl _) (e.symm (e α)) = true
    rw [Equiv.symm_apply_apply]
    simp only [α, atomsOf, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
    exact decide_eq_true_iff.symm
  | inr R =>
    simp only [sumSpec, decide_eq_true_eq]
    rfl

private theorem eval_toCircuit_sum (e : Atom L_in n ≃ Fin N) (s : L_in.Structure (Fin n))
    (numStruct : L_num.Structure (Fin n))
    [∀ l (R : L_num.Relations l) t, Decidable (numStruct.RelMap R t)]
    (φ : Cslib.Logic.FO.FiniteVariable.Formula (L_in.sum L_num) v) (a : Fin v → Fin n) :
    letI : L_in.Structure (Fin n) := s
    letI : L_num.Structure (Fin n) := numStruct
    (toCircuit (sumSpec e numStruct) φ a).eval Unbounded.interpretation
        (atomsOf (L := L_in) (Equiv.refl _) ∘ e.symm) 0 = true ↔
      φ.Realize a := by
  let : L_in.Structure (Fin n) := s
  let : L_num.Structure (Fin n) := numStruct
  exact eval_toCircuit (specMatches_sumSpec e s numStruct) φ a

/-- **`FO^v[arb]` sum-language compilation theorem**: for every `v`-variable formula over
`L_in.sum L_num` and every arbitrary built-in numerical structure
`numStruct : L_num.Structure (Fin n)`, there is a constant-depth DAG circuit of size
`≤ 2 * formulaSize φ * n ^ v` (and AND/OR gate count `≤ formulaSize φ * n ^ v`) reading only the
`L_in`-atoms that decides `φ` on every input structure `s : L_in.Structure (Fin n)`. -/
theorem exists_circuit_sum_arb (e : Atom L_in n ≃ Fin N)
    (numStruct : L_num.Structure (Fin n))
    (φ : Cslib.Logic.FO.FiniteVariable.Formula (L_in.sum L_num) v) (a : Fin v → Fin n) :
    ∃ C : Circuit Unbounded.signature N 1,
      (∀ s : L_in.Structure (Fin n),
        letI : L_in.Structure (Fin n) := s
        letI : L_num.Structure (Fin n) := numStruct
        C.eval Unbounded.interpretation (atomsOf (L := L_in) (Equiv.refl _) ∘ e.symm) 0 = true ↔
          φ.Realize a) ∧
      C.depth ≤ formulaDepth φ ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth φ ∧
      C.size ≤ 2 * formulaSize φ * n ^ v ∧
      C.program.cost Unbounded.andOrCost ≤ formulaSize φ * n ^ v := by
  classical
  exact ⟨toCircuit (sumSpec e numStruct) φ a,
    fun s => eval_toCircuit_sum e s numStruct φ a,
    depth_toCircuit_le _ φ a,
    depthWith_andOrCost_toCircuit_le _ φ a,
    size_toCircuit_le _ φ a,
    cost_andOrCost_toCircuit_le _ φ a⟩

end SumArb

/-! ### `FO^v[arb]` on simple graphs (`edgeCount n` input bits) -/

section GraphArb

variable {L : Language} {v n : ℕ}

/-- The universe `Fin n` equipped with the `L`-structure interpreting the binary relation symbol
`E` as adjacency in `G` and every other relation symbol as in the arbitrary numerical structure
`numStruct`. This is the graph counterpart of `ModelChecking.Expansion`. -/
@[expose, nolint unusedArguments]
def GraphExpansion (_E : L.Relations 2) (_numStruct : L.Structure (Fin n))
    (_G : SimpleGraph (Fin n)) : Type :=
  Fin n

namespace GraphExpansion

variable {E : L.Relations 2} {numStruct : L.Structure (Fin n)} {G : SimpleGraph (Fin n)}

/-- The `L`-structure on `GraphExpansion E numStruct G` interpreting `E` as `G.Adj` and all other
relations (and any functions) as in `numStruct`. -/
instance : L.Structure (GraphExpansion E numStruct G) where
  funMap f t := numStruct.funMap f t
  RelMap {l} R t :=
    (∃ h : l = 2, h ▸ R = E ∧ G.Adj (t (h ▸ (0 : Fin 2))) (t (h ▸ (1 : Fin 2)))) ∨
      ((⟨l, R⟩ : Σ l, L.Relations l) ≠ ⟨2, E⟩ ∧ numStruct.RelMap R t)

/-- On `GraphExpansion E numStruct G`, the edge symbol `E` holds of `t` iff
`G.Adj (t 0) (t 1)`. -/
@[simp] theorem relMap_self (t : Fin 2 → GraphExpansion E numStruct G) :
    Structure.RelMap E t ↔ G.Adj (t 0) (t 1) := by
  change ((∃ h : (2 : ℕ) = 2, h ▸ E = E ∧ G.Adj (t (h ▸ (0 : Fin 2))) (t (h ▸ (1 : Fin 2)))) ∨
    ((⟨2, E⟩ : Σ l, L.Relations l) ≠ ⟨2, E⟩ ∧ numStruct.RelMap E t)) ↔ G.Adj (t 0) (t 1)
  simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]

/-- Every relation symbol other than `⟨2, E⟩` keeps its interpretation from `numStruct`. -/
theorem relMap_of_ne {l : ℕ} {R : L.Relations l}
    (h : (⟨l, R⟩ : Σ l, L.Relations l) ≠ ⟨2, E⟩)
    (t : Fin l → GraphExpansion E numStruct G) :
    Structure.RelMap R t ↔ numStruct.RelMap R t :=
  ⟨fun
    | .inl ⟨hl, hR, _⟩ => by
        subst hl
        subst hR
        exact (h rfl).elim
    | .inr ⟨_, hr⟩ => hr,
   fun hr => .inr ⟨h, hr⟩⟩

end GraphExpansion

/-- Canonical undirected edge-atom specification: maps distinct vertices to their edge input wire
via `edgeEquiv n` and diagonal pairs to the hard-wired constant `false`. -/
private noncomputable def edgeAtomSpec (t : Fin 2 → Fin n) : Fin (edgeCount n) ⊕ Bool :=
  if h : t 0 = t 1 then .inr false else .inl (edgeEquiv n (edge h))

private theorem adj_graph_iff_edgeAtomSpec (x : Fin (edgeCount n) → Bool) (t : Fin 2 → Fin n) :
    (graph x).Adj (t 0) (t 1) ↔ Sum.elim x id (edgeAtomSpec t) = true := by
  by_cases h : t 0 = t 1
  · simp only [edgeAtomSpec, h, ↓reduceDIte, Sum.elim_inr, id_eq, Bool.false_eq_true, iff_false]
    exact (graph x).loopless.irrefl (t 1)
  · simp only [edgeAtomSpec, h, ↓reduceDIte, Sum.elim_inl]
    exact graph_adj h

private noncomputable def graphExpansionSpec (E : L.Relations 2)
    (numStruct : L.Structure (Fin n))
    [DecidableEq (L.Relations 2)] [∀ l (R : L.Relations l) t, Decidable (numStruct.RelMap R t)] :
    Atom L n → Fin (edgeCount n) ⊕ Bool
  | ⟨⟨l, R⟩, t⟩ =>
      if h : l = 2 then
        if h ▸ R = E then edgeAtomSpec (h ▸ t)
        else .inr (decide (numStruct.RelMap R t))
      else .inr (decide (numStruct.RelMap R t))

private theorem specMatches_graphExpansionSpec (E : L.Relations 2)
    (numStruct : L.Structure (Fin n)) (x : Fin (edgeCount n) → Bool)
    [DecidableEq (L.Relations 2)] [∀ l (R : L.Relations l) t, Decidable (numStruct.RelMap R t)] :
    @SpecMatches L n (edgeCount n) (graphExpansionSpec E numStruct) x
      (inferInstanceAs (L.Structure (GraphExpansion E numStruct (graph x)))) := by
  intro l R t
  by_cases hl : l = 2
  · subst hl
    by_cases hRE : R = E
    · subst hRE
      refine (GraphExpansion.relMap_self t).trans ((adj_graph_iff_edgeAtomSpec x t).trans ?_)
      simp only [graphExpansionSpec, ↓reduceDIte, ↓reduceIte]
      cases edgeAtomSpec t <;> rfl
    · have hne : (⟨2, R⟩ : Σ l, L.Relations l) ≠ ⟨2, E⟩ := fun h => by
        cases h
        exact hRE rfl
      refine (GraphExpansion.relMap_of_ne hne t).trans ?_
      simp only [graphExpansionSpec, ↓reduceDIte, hRE, ↓reduceIte, decide_eq_true_eq]
  · have hne : (⟨l, R⟩ : Σ l, L.Relations l) ≠ ⟨2, E⟩ := fun h => hl (congrArg Sigma.fst h)
    refine (GraphExpansion.relMap_of_ne hne t).trans ?_
    simp only [graphExpansionSpec, hl, ↓reduceDIte, decide_eq_true_eq]

private theorem eval_toCircuit_graphExpansion (E : L.Relations 2)
    (numStruct : L.Structure (Fin n))
    [DecidableEq (L.Relations 2)] [∀ l (R : L.Relations l) t, Decidable (numStruct.RelMap R t)]
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (a : Fin v → Fin n) (x : Fin (edgeCount n) → Bool) :
    (toCircuit (graphExpansionSpec E numStruct) φ a).eval Unbounded.interpretation x 0 = true ↔
      φ.Realize (M := GraphExpansion E numStruct (graph x)) a :=
  @eval_toCircuit L v n (edgeCount n)
    (inferInstanceAs (L.Structure (GraphExpansion E numStruct (graph x))))
    (graphExpansionSpec E numStruct) x (specMatches_graphExpansionSpec E numStruct x) φ a

/-- **`FO^v[arb]` graph compilation (`GraphExpansion`)**: if a `v`-variable formula over `L` with
edge symbol `E` and arbitrary numerical structure `numStruct` computes
`f : BooleanFunction (edgeCount n)`, then `f` is computed by an unbounded fan-in DAG circuit of
depth `≤ formulaDepth φ`, AND/OR depth `≤ andOrDepth φ`, size `≤ 2 * formulaSize φ * n ^ v`, and
AND/OR gate count `≤ formulaSize φ * n ^ v`. -/
theorem exists_circuit_graphExpansion_computes (E : L.Relations 2)
    (numStruct : L.Structure (Fin n)) (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (a : Fin v → Fin n) {f : BooleanFunction (edgeCount n)}
    (hf : ∀ x : Fin (edgeCount n) → Bool,
      φ.Realize (M := GraphExpansion E numStruct (graph x)) a ↔ f x = true) :
    ∃ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.Computes Unbounded.interpretation (single f) ∧
      C.depth ≤ formulaDepth φ ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth φ ∧
      C.size ≤ 2 * formulaSize φ * n ^ v ∧
      C.program.cost Unbounded.andOrCost ≤ formulaSize φ * n ^ v := by
  classical
  refine ⟨toCircuit (graphExpansionSpec E numStruct) φ a, fun x => funext fun j => ?_,
    depth_toCircuit_le _ φ a,
    depthWith_andOrCost_toCircuit_le _ φ a,
    size_toCircuit_le _ φ a,
    cost_andOrCost_toCircuit_le _ φ a⟩
  rw [Subsingleton.elim j 0, single_apply, Bool.eq_iff_iff]
  exact (eval_toCircuit_graphExpansion E numStruct φ a x).trans (hf x)

end GraphArb

/-! ### `k`-Clique in `FO^k` and its `n ^ k`-exponent constant-depth circuit upper bound -/

section CliqueUpperBound

/-- Computable `k`-variable `FO^k` sentence asserting the existence of a `k`-clique, built directly
from primitive `GenFormula` constructors via `Fin.foldr` so syntax measures reduce transparently. -/
@[expose] def cliqueFormula (k : ℕ) : Cslib.Logic.FO.FiniteVariable.Formula Language.graph k :=
  Fin.foldr k (fun i acc => .quant .ex i acc)
    (Fin.foldr k (fun i acc =>
      .imp (.imp
        (Fin.foldr k (fun j inner =>
          .imp (.imp (if i < j then .rel Language.adj ![i, j] else .imp .falsum .falsum)
            (.imp inner .falsum)) .falsum)
          (.imp .falsum .falsum))
        (.imp acc .falsum)) .falsum)
      (.imp .falsum .falsum))

private theorem realize_finFoldr_and {L : Language} {v : ℕ} {M : Type*} [L.Structure M] :
    ∀ (m : ℕ) (f : Fin m → Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → M),
      (Fin.foldr m
        (fun i acc => GenFormula.imp (GenFormula.imp (f i) (GenFormula.imp acc .falsum)) .falsum)
        (GenFormula.imp .falsum .falsum)).Realize a ↔ ∀ i : Fin m, (f i).Realize a
  | 0, _, a => by
    simp only [Fin.foldr_zero, GenFormula.realize_imp, GenFormula.realize_falsum, imp_self,
      IsEmpty.forall_iff]
  | m + 1, f, a => by
    rw [Fin.foldr_succ]
    simp only [GenFormula.realize_imp, GenFormula.realize_falsum, imp_false, not_imp, not_not,
      realize_finFoldr_and m (fun i => f i.succ) a, Fin.forall_fin_succ]

private theorem realize_finFoldr_ex {L : Language} {v : ℕ} {M : Type*} [L.Structure M] :
    ∀ (m : ℕ) (f : Fin m → Fin v) (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → M),
      (Fin.foldr m (fun i acc => GenFormula.quant .ex (f i) acc) φ).Realize a ↔
        ∃ b : Fin v → M, (∀ j : Fin v, j ∉ Set.range f → b j = a j) ∧ φ.Realize b
  | 0, _, φ, a => by
    simp only [Fin.foldr_zero, Set.range_eq_empty, Set.notMem_empty, not_false_eq_true,
      forall_const]
    exact ⟨fun h => ⟨a, fun _ => rfl, h⟩,
      fun ⟨b, hb, hφ⟩ => by rwa [show b = a from funext hb] at hφ⟩
  | m + 1, f, φ, a => by
    rw [Fin.foldr_succ, GenFormula.realize_quant,
      Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨b, hb, hφ⟩ := (realize_finFoldr_ex m (f ∘ Fin.succ) φ _).1 hc
      refine ⟨b, fun j hj => ?_, hφ⟩
      have hne : j ≠ f 0 := fun hEq => hj ⟨0, hEq.symm⟩
      have hnot : j ∉ Set.range (f ∘ Fin.succ) := fun ⟨i, hi⟩ => hj ⟨i.succ, hi⟩
      rw [hb j hnot, Function.update_of_ne hne]
    · rintro ⟨b, hb, hφ⟩
      refine ⟨b (f 0), (realize_finFoldr_ex m (f ∘ Fin.succ) φ _).2 ⟨b, fun j hj => ?_, hφ⟩⟩
      by_cases hEq : j = f 0
      · subst hEq
        simp only [Function.update_self]
      · have hnot : j ∉ Set.range f := by
          rintro ⟨i, rfl⟩
          cases i using Fin.cases with
          | zero => exact hEq rfl
          | succ i' => exact hj ⟨i', rfl⟩
        rw [Function.update_of_ne hEq, hb j hnot]

/-- On a finite simple graph `G` on `Fin n`, `cliqueFormula k` holds iff `G` has a `k`-clique. -/
theorem realize_cliqueFormula_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (a : Fin k → Fin n) :
    (letI := G.structure; (cliqueFormula k).Realize a) ↔
      ∃ s : Finset (Fin n), G.IsNClique k s := by
  let := G.structure
  rw [cliqueFormula, realize_finFoldr_ex k (fun i => i)]
  have hbody (b : Fin k → Fin n) :
      (Fin.foldr k (fun i acc =>
        GenFormula.imp (GenFormula.imp
          (Fin.foldr k (fun j inner =>
            GenFormula.imp (GenFormula.imp
              (if i < j then .rel Language.adj ![i, j] else GenFormula.imp .falsum .falsum)
              (GenFormula.imp inner .falsum)) .falsum)
            (GenFormula.imp .falsum .falsum))
          (GenFormula.imp acc .falsum)) .falsum)
        (GenFormula.imp .falsum .falsum) :
          Cslib.Logic.FO.FiniteVariable.Formula Language.graph k).Realize b ↔
        ∀ i j : Fin k, i < j → G.Adj (b i) (b j) := by
    rw [realize_finFoldr_and]
    refine forall_congr' fun i => (realize_finFoldr_and k _ b).trans (forall_congr' fun j => ?_)
    by_cases h : i < j
    · simp only [h, ↓reduceIte, GenFormula.realize_rel, true_implies]
      rfl
    · simp only [h, ↓reduceIte, GenFormula.realize_imp, GenFormula.realize_falsum, imp_self,
        IsEmpty.forall_iff]
  constructor
  · rintro ⟨b, -, hb⟩
    have hadj : ∀ i j : Fin k, i < j → G.Adj (b i) (b j) := (hbody b).1 hb
    have hinj : Function.Injective b := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (hij ▸ hadj i j hlt) (G.loopless.irrefl _)
      · rfl
      · exact absurd (hij ▸ hadj j i hgt) (G.loopless.irrefl _)
    refine ⟨Finset.univ.image b, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hadj i j hlt
      · exact absurd rfl huv
      · exact (hadj j i hgt).symm
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨s, hclique, hcard⟩
    let e : Fin k ≃ s := (s.equivFinOfCardEq hcard).symm
    let b : Fin k → Fin n := fun i => (e i).val
    refine ⟨b, fun j hj => absurd ⟨j, rfl⟩ hj, (hbody b).2 fun i j hij => ?_⟩
    have hne : b i ≠ b j := fun hEq =>
      (ne_of_lt hij) (e.injective (Subtype.ext hEq))
    exact hclique (e i).property (e j).property hne

/-- Realization in `GraphExpansion Language.adj numStruct G` over the pure graph language
agrees with realization in `G.structure`. -/
theorem realize_graphExpansion_graph_iff {v n : ℕ}
    (numStruct : Language.graph.Structure (Fin n)) (G : SimpleGraph (Fin n))
    (φ : Cslib.Logic.FO.FiniteVariable.Formula Language.graph v) (a : Fin v → Fin n) :
    φ.Realize (M := GraphExpansion Language.adj numStruct G) a ↔
      (letI := G.structure; φ.Realize a) := by
  let M := GraphExpansion Language.adj numStruct G
  let := G.structure
  let e : M ≃[Language.graph] Fin n :=
    { toEquiv := Equiv.refl (Fin n)
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun {l} R t => by
        cases R
        exact (GraphExpansion.relMap_self t).symm }
  let aM : Fin v → M := a
  change φ.Realize (M := M) aM ↔ φ.Realize (M := Fin n) (e ∘ aM)
  rw [← Cslib.Logic.FO.FiniteVariable.Formula.realize_toFormula (M := M),
    ← Cslib.Logic.FO.FiniteVariable.Formula.realize_toFormula (M := Fin n)]
  exact (StrongHomClass.realize_formula e φ.toFormula).symm

/-- **`k`-Clique has constant-depth DAG circuits with exponent `k`**: for `0 < n`, `clique n k` is
computed by an unbounded fan-in DAG circuit of depth `≤ formulaDepth (cliqueFormula k)`, AND/OR
depth `≤ andOrDepth (cliqueFormula k)`, size `≤ 2 * formulaSize (cliqueFormula k) * n ^ k`, and
AND/OR gate count `≤ formulaSize (cliqueFormula k) * n ^ k`. -/
theorem exists_circuit_computes_clique (n k : ℕ) (hn : 0 < n) :
    ∃ C : Circuit Unbounded.signature (edgeCount n) 1,
      C.Computes Unbounded.interpretation (single (clique n k)) ∧
      C.depth ≤ formulaDepth (cliqueFormula k) ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth (cliqueFormula k) ∧
      C.size ≤ 2 * formulaSize (cliqueFormula k) * n ^ k ∧
      C.program.cost Unbounded.andOrCost ≤ formulaSize (cliqueFormula k) * n ^ k :=
  exists_circuit_graphExpansion_computes Language.adj (⊥ : SimpleGraph (Fin n)).structure
    (cliqueFormula k) (fun _ => ⟨0, hn⟩) fun x =>
      (realize_graphExpansion_graph_iff _ (graph x) (cliqueFormula k) _).trans
        ((realize_cliqueFormula_iff (graph x) k _).trans clique_eq_true_iff.symm)

end CliqueUpperBound

end Cslib.Circuits.Boolean.ModelChecking.FiniteVariable
