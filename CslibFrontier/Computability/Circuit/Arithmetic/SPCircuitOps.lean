/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.Polynomial.HasseDeriv
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot

/-!
# Unbounded-Fan-In Circuit Combinators, Interpolation, and Formula Translations

This module provides DAG composition combinators, an unconditional wire-size degree bound,
arbitrary-node Lagrange interpolation operators for unbounded-fan-in arithmetic circuits
(`SPCircuit`), and linear-size translations between binary arithmetic formulas
(`Formula (arithSignature K)`) and unbounded-fan-in formulas (`SPFormula K`):

1. **Unconditional wire-size degree bound
   (`SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth`)**: without requiring
   `SPCircuit.IsSimple`, every `SPCircuit` computes a polynomial of total degree at most
   `C.wireSize ^ C.productDepth`.
2. **DAG combinators (`namespace Cslib.Circuits.Arithmetic.SPCircuit`)**: direct `SPCircuit`
   constructors (`const`, `input`, `add`, `mul`, `sumOn`, `prodOn`, `substCircuit`, `affineInput`)
   preserving DAG sharing, together with exact polynomial, product-depth, circuit-depth, and
   `wireSize` bounds.
3. **General-node `SPCircuit` interpolation (`SPCircuit.interpScalar`, `SPCircuit.coeffLastNodes`,
   `SPCircuit.hasseDerivLastNodes`, `SPCircuit.subsetLowPartNodes`)**: parallel to
   `CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation` for `SPFormula`, preserving
   DAG structure without tree unfolding [ChouKumarSolomon2019].
4. **Linear-size formula translations (`arithFormulaToSPFormula`, `spFormulaToArithFormula`)**:
   compiling any `SPFormula` to a binary `Formula (arithSignature K)` in at most `5 * F.nodeCount`
   nodes independent of depth.

## Main definitions

* `Cslib.Circuits.Arithmetic.SPCircuit.const`, `Cslib.Circuits.Arithmetic.SPCircuit.input`,
  `Cslib.Circuits.Arithmetic.SPCircuit.add`, `Cslib.Circuits.Arithmetic.SPCircuit.mul`,
  `Cslib.Circuits.Arithmetic.SPCircuit.sumOn`, `Cslib.Circuits.Arithmetic.SPCircuit.prodOn`,
  `Cslib.Circuits.Arithmetic.SPCircuit.substCircuit`,
  `Cslib.Circuits.Arithmetic.SPCircuit.affineInput`: DAG combinators on `SPCircuit`.
* `Cslib.Circuits.Arithmetic.SPCircuit.interpScalar`,
  `Cslib.Circuits.Arithmetic.SPCircuit.coeffLastNodes`,
  `Cslib.Circuits.Arithmetic.SPCircuit.hasseDerivLastNodes`,
  `Cslib.Circuits.Arithmetic.SPCircuit.subsetLowPartNodes`: general-node `SPCircuit` interpolation,
  Hasse differentiation, and variable-subset low-degree truncation.
* `Cslib.Circuits.Arithmetic.arithFormulaToSPFormula`,
  `Cslib.Circuits.Arithmetic.spFormulaToArithFormula`: binary-vs-unbounded formula translations.

## Main results

* `Cslib.Circuits.Arithmetic.SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth`: total
  degree of `C.polynomial` is at most `C.wireSize ^ C.productDepth`.
* `Cslib.Circuits.Arithmetic.SPCircuit.lastVariableEquiv_hasseDerivLastNodes`: Hasse derivative in
  the last variable under the sharp bound `C.polynomial.degreeOf (Fin.last n) ≤ r`.
* `Cslib.Circuits.Arithmetic.SPCircuit.polynomial_subsetLowPartNodes`: variable-subset low-degree
  truncation on `SPCircuit`s.
* `Cslib.Circuits.Arithmetic.nodeCount_spFormulaToArithFormula_le`: translating an `SPFormula`
  to a binary `Formula (arithSignature K)` uses at most `5 * F.nodeCount` nodes.

## References

* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [N. Limaye, S. Srinivasan, and S. Tavenas, *Superpolynomial lower bounds against low-depth
  algebraic circuits*][LimayeSrinivasanTavenas2021].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits

/-! ### Unbounded-fan-in `SPCircuit` combinators and wire-size degree bounds -/

namespace SPCircuit

section Combinators

variable {K : Type*} {n m : ℕ}

/-- `wireCount` equals the program cost weighted by gate arity. -/
theorem wireCount_eq_cost_arity (C : SPCircuit K n) :
    C.wireCount = C.program.cost SigmaPiOp.arity :=
  (C.program.cost_eq_sum SigmaPiOp.arity).symm

/-- **Total-degree bound for `SPCircuit`s.** Every wire of `C` computes a polynomial of total
degree at most `C.wireSize ^ C.productDepth`, without requiring `SPCircuit.IsSimple`. -/
theorem totalDegree_polynomial_le_wireSize_pow_productDepth [CommSemiring K]
    (C : SPCircuit K n) :
    C.polynomial.totalDegree ≤ C.wireSize ^ C.productDepth := by
  refine (C.program.wire_induction
    (P := fun w => (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) X w).totalDegree ≤
      C.wireSize ^ C.program.wireDepthsWith SigmaPiOp.mulCost w)
    (fun i => by simpa using totalDegree_X_le i) (fun k ih => ?_) (C.outputs 0)).trans
    (Nat.pow_le_pow_right C.wireSize_pos (C.wireDepthsWith_outputs_le_depthWith _ 0))
  have hdk := C.program.wireDepthsWith_lines_add_le SigmaPiOp.mulCost k
  have harity : (C.program.lines k).op.arity ≤ C.wireSize :=
    (single_le_sum (f := fun j : Fin C.size => (C.program.lines j).op.arity)
      (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (by simp only [wireSize, wireCount]; omega)
  rw [Program.trace_gate]
  generalize C.program.lines k = line at ih hdk harity
  rcases line with ⟨⟨r, c⟩ | (_ | r) | a, wires⟩
  · exact totalDegree_finsetSum_le fun j _ => (totalDegree_C_mul_le _ _).trans <|
      (ih j).trans <| Nat.pow_le_pow_right C.wireSize_pos (by simpa using hdk j)
  · simp [sigmaPiInterpretationWith]
  · refine (totalDegree_finsetProd_le_card_mul fun j _ => (ih j).trans <|
      Nat.pow_le_pow_right C.wireSize_pos (Nat.le_sub_one_of_lt (hdk j))).trans ?_
    simpa using (Nat.mul_le_mul_right _ harity).trans_eq <|
      mul_pow_sub_one (Nat.ne_of_gt <| (Nat.zero_le _).trans_lt (hdk 0)) _
  · simp [sigmaPiInterpretationWith]

/-- Single-gate constant `SPCircuit`. -/
def const (a : K) : SPCircuit K n :=
  Circuit.oneGate (σ := sigmaPiSignature K) (.const a) Fin.elim0

/-- Zero-gate input projection `SPCircuit`. -/
def input (i : Fin n) : SPCircuit K n :=
  Circuit.wiring (sigmaPiSignature K) fun _ => i

/-- Linear-combination gate `∑ j, c j * G j` on `SPCircuit`s sharing `n` inputs. -/
def add {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.add r c) id).comp (Circuit.pi G)

/-- Product gate `∏ j, G j` on `SPCircuit`s sharing `n` inputs. -/
def mul {r : ℕ} (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.mul r) id).comp (Circuit.pi G)

/-- Finite-set linear combination `∑ i ∈ s, c i * G i` of `SPCircuit`s. -/
noncomputable def sumOn {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  add (fun j => c (s.equivFin.symm j)) fun j => G (s.equivFin.symm j)

/-- Finite-set product `∏ i ∈ s, G i` of `SPCircuit`s. -/
noncomputable def prodOn {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  mul fun j => G (s.equivFin.symm j)

/-- DAG composition substituting `G i` for input `i` of `C` without unfolding `C`. -/
def substCircuit (G : Fin n → SPCircuit K m) (C : SPCircuit K n) : SPCircuit K m :=
  C.comp (Circuit.pi G)

/-- Input-or-constant substitution family for `SPCircuit`. -/
private def constInput (ρ : Fin n → Fin m ⊕ K) (i : Fin n) : SPCircuit K m :=
  (ρ i).elim input const

/-- Affine substitution family `a i * x_{ρ i} + b i` for `SPCircuit`. -/
def affineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    SPCircuit K m :=
  add ![a i, b i] ![input (ρ i), const 1]

@[simp] theorem polynomial_const [CommSemiring K] (a : K) :
    (const a : SPCircuit K n).polynomial = C a := by
  rfl

@[simp] theorem polynomial_input [CommSemiring K] (i : Fin n) :
    (input i : SPCircuit K n).polynomial = X i := by
  rfl

@[simp] theorem polynomial_add [CommSemiring K] {r : ℕ} (c : Fin r → K)
    (G : Fin r → SPCircuit K n) :
    (add c G).polynomial = ∑ j, C (c j) * (G j).polynomial := by
  simp [add, SPCircuit.polynomial]

@[simp] theorem polynomial_mul [CommSemiring K] {r : ℕ} (G : Fin r → SPCircuit K n) :
    (mul G).polynomial = ∏ j, (G j).polynomial := by
  simp [mul, SPCircuit.polynomial]

theorem polynomial_sumOn [CommSemiring K] {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    (sumOn s c G).polynomial = ∑ i ∈ s, C (c i) * (G i).polynomial := by
  simpa only [sumOn, polynomial_add, ← sum_coe_sort s] using
    s.equivFin.symm.sum_comp fun i : s => C (c i) * (G i).polynomial

theorem polynomial_prodOn [CommSemiring K] {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) :
    (prodOn s G).polynomial = ∏ i ∈ s, (G i).polynomial := by
  simpa only [prodOn, polynomial_mul, ← prod_coe_sort s] using
    s.equivFin.symm.prod_comp fun i : s => (G i).polynomial

theorem polynomial_substCircuit [CommSemiring K] (G : Fin n → SPCircuit K m)
    (C : SPCircuit K n) :
    (substCircuit G C).polynomial = aeval (fun i => (G i).polynomial) C.polynomial := by
  simpa [substCircuit, SPCircuit.polynomial, circuit_simps, Function.comp_def] using
    (congrFun (C.map_eval ⟨aeval fun i => (G i).polynomial,
      fun op _ => by cases op <;> simp [sigmaPiInterpretationWith]⟩ X) 0).symm

@[simp] theorem polynomial_affineInput [CommSemiring K] (ρ : Fin n → Fin m)
    (a b : Fin n → K) (i : Fin n) :
    (affineInput ρ a b i).polynomial = C (a i) * X (ρ i) + C (b i) := by
  simp [affineInput, Fin.sum_univ_two]

@[simp] theorem productDepth_const (a : K) :
    (const a : SPCircuit K n).productDepth = 0 := by
  simp [const, SPCircuit.productDepth]

@[simp] theorem productDepth_input (i : Fin n) :
    (input i : SPCircuit K n).productDepth = 0 := by
  simp [input, SPCircuit.productDepth]

theorem productDepth_add_le {r Δ : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (add c G).productDepth ≤ Δ :=
  (Circuit.depthWith_comp_le _ _ _).trans <| by
    simpa [Circuit.depthWith_oneGate] using Circuit.depthWith_pi_le _ G hG

theorem productDepth_mul_le {r Δ : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (mul G).productDepth ≤ Δ + 1 :=
  (Circuit.depthWith_comp_le _ _ _).trans <| by
    simpa [Circuit.depthWith_oneGate, Nat.add_comm] using
      Nat.add_le_add_left (Circuit.depthWith_pi_le _ G hG) 1

theorem productDepth_sumOn_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (sumOn s c G).productDepth ≤ Δ :=
  productDepth_add_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_prodOn_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (prodOn s G).productDepth ≤ Δ + 1 :=
  productDepth_mul_le _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_substCircuit_le {G : Fin n → SPCircuit K m} {B : ℕ}
    (hG : ∀ i, (G i).productDepth ≤ B) (C : SPCircuit K n) :
    (substCircuit G C).productDepth ≤ C.productDepth + B :=
  (C.depthWith_comp_le _ _).trans <| Nat.add_le_add_left (Circuit.depthWith_pi_le _ G hG) _

@[simp] theorem productDepth_affineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : (affineInput ρ a b i).productDepth = 0 :=
  Nat.eq_zero_of_le_zero <| productDepth_add_le _ _ fun j => by fin_cases j <;> simp

theorem depth_const (a : K) : (const a : SPCircuit K n).depth = 1 :=
  Circuit.depth_oneGate _ _

theorem depth_input (i : Fin n) : (input i : SPCircuit K n).depth = 0 :=
  Circuit.depth_wiring _

theorem depth_add_le {r D : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (add c G).depth ≤ D + 1 := by
  circuit_bound [add]

theorem depth_mul_le {r D : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (mul G).depth ≤ D + 1 := by
  circuit_bound [mul]

theorem depth_sumOn_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (sumOn s c G).depth ≤ D + 1 :=
  depth_add_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_prodOn_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (prodOn s G).depth ≤ D + 1 :=
  depth_mul_le _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_substCircuit_le {G : Fin n → SPCircuit K m} {D : ℕ}
    (hG : ∀ i, (G i).depth ≤ D) (C : SPCircuit K n) :
    (substCircuit G C).depth ≤ C.depth + D := by
  circuit_bound [substCircuit]

theorem depth_affineInput_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    (affineInput ρ a b i).depth ≤ 2 :=
  depth_add_le _ _ fun j => by fin_cases j <;> simp [depth_input, depth_const]

theorem wireSize_const (a : K) : (const a : SPCircuit K n).wireSize = n + 1 := by
  simp only [wireSize, wireCount_eq_cost_arity, const, circuit_simps, SigmaPiOp.arity]; omega

theorem wireSize_input (i : Fin n) : (input i : SPCircuit K n).wireSize = n := by
  simp only [wireSize, wireCount_eq_cost_arity, input, circuit_simps]; omega

theorem wireSize_add_le {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) :
    (add c G).wireSize ≤ (∑ j, (G j).wireSize) + r + n + 1 := by
  simp only [wireSize, wireCount_eq_cost_arity, add, circuit_simps, SigmaPiOp.arity,
    sum_add_distrib]
  omega

theorem wireSize_mul_le {r : ℕ} (G : Fin r → SPCircuit K n) :
    (mul G).wireSize ≤ (∑ j, (G j).wireSize) + r + n + 1 := by
  simp only [wireSize, wireCount_eq_cost_arity, mul, circuit_simps, SigmaPiOp.arity,
    sum_add_distrib]
  omega

theorem wireSize_sumOn_le {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    (sumOn s c G).wireSize ≤ (∑ i ∈ s, (G i).wireSize) + #s + n + 1 := by
  simpa only [sumOn, ← sum_coe_sort s, s.equivFin.symm.sum_comp (fun i : s => (G i).wireSize)] using
    wireSize_add_le (fun j => c (s.equivFin.symm j)) fun j => G (s.equivFin.symm j)

theorem wireSize_prodOn_le {ι : Type*} (s : Finset ι) (G : ι → SPCircuit K n) :
    (prodOn s G).wireSize ≤ (∑ i ∈ s, (G i).wireSize) + #s + n + 1 := by
  simpa only [prodOn, ← sum_coe_sort s,
    s.equivFin.symm.sum_comp (fun i : s => (G i).wireSize)] using
    wireSize_mul_le fun j => G (s.equivFin.symm j)

theorem wireSize_substCircuit_le (G : Fin n → SPCircuit K m) (C : SPCircuit K n) :
    (substCircuit G C).wireSize ≤ (∑ i, (G i).wireSize) + C.wireSize + m := by
  simp only [wireSize, wireCount_eq_cost_arity, substCircuit, circuit_simps, sum_add_distrib]; omega

theorem wireSize_affineInput_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : (affineInput ρ a b i).wireSize ≤ 3 * m + 4 :=
  (wireSize_add_le _ _).trans (by simp [Fin.sum_univ_two, wireSize_input, wireSize_const]; omega)

theorem wireSize_toCircuit_le (F : SPFormula K n) :
    SPCircuit.wireSize F.toCircuit ≤ 2 * F.nodeCount + n := by
  have hc : F.cost SigmaPiOp.arity + 1 = F.nodeCount := by
    induction F with
    | input _ => simp
    | gate _ _ ih =>
      simp only [Formula.nodeCount_gate, ← ih, sum_add_distrib, circuit_simps, sigmaPiSignature]
      omega
  simp only [wireSize, wireCount_eq_cost_arity, circuit_simps, Formula.nodeCount] at hc ⊢; omega

end Combinators

/-! ### General-node interpolation, Hasse derivatives, and subset truncation on `SPCircuit` -/

section Interpolation

variable {K : Type*} [Field K] {n r D : ℕ}

/-- Interpolate the `i`-th coefficient of a univariate polynomial over `MvPolynomial (Fin n) K`
from `D + 1` circuits `evalAt j` computing its values at distinct scalars
`nodes : Fin (D + 1) ↪ K`. -/
noncomputable def interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    (evalAt : Fin (D + 1) → SPCircuit K n) : SPCircuit K n :=
  sumOn univ (fun j : Fin (D + 1) => (Lagrange.basis univ nodes j).coeff i) evalAt

/-- **`SPCircuit.interpScalar` computes `Q.coeff i`** when `Q.natDegree ≤ D` and `evalAt j`
computes `Q.eval (C (nodes j))` at the `D + 1` interpolation nodes. -/
theorem polynomial_interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {Q : Polynomial (MvPolynomial (Fin n) K)}
    (hQdeg : Q.natDegree ≤ D)
    (heval : ∀ j : Fin (D + 1), (evalAt j).polynomial = Q.eval (C (nodes j))) :
    (interpScalar nodes i evalAt).polynomial = Q.coeff i := by
  rw [interpScalar, polynomial_sumOn, Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ)
    nodes.injective.injOn (by simpa [Nat.lt_succ_iff] using hQdeg) i]
  exact sum_congr rfl fun j _ => by simp [heval, smul_eq_C_mul]

theorem productDepth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {Δ : ℕ}
    (hΔ : ∀ j : Fin (D + 1), (evalAt j).productDepth ≤ Δ) :
    (interpScalar nodes i evalAt).productDepth ≤ Δ :=
  productDepth_sumOn_le _ fun j _ => hΔ j

theorem depth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {B : ℕ}
    (hB : ∀ j : Fin (D + 1), (evalAt j).depth ≤ B) :
    (interpScalar nodes i evalAt).depth ≤ B + 1 :=
  depth_sumOn_le _ fun j _ => hB j

theorem wireSize_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {S : ℕ}
    (hS : ∀ j : Fin (D + 1), (evalAt j).wireSize ≤ S) :
    (interpScalar nodes i evalAt).wireSize ≤ (D + 1) * S + (D + 1) + n + 1 := by
  have hsum := sum_le_card_nsmul (univ : Finset (Fin (D + 1))) _ S fun j _ => hS j
  exact (wireSize_sumOn_le _ _ _).trans (by simp only [circuit_simps] at hsum ⊢; omega)

/-- Extract the coefficient of `y ^ i` in the last variable of an `SPCircuit` using pairwise
distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def coeffLastNodes (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K n :=
  interpScalar nodes i fun j => substCircuit (constInput (Fin.lastCases (.inr (nodes j)) .inl)) C

theorem polynomial_coeffLastNodes (nodes : Fin (r + 1) ↪ K) {C : SPCircuit K (n + 1)}
    (hr : C.polynomial.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    (coeffLastNodes nodes i C).polynomial = (lastVariableEquiv K n C.polynomial).coeff i :=
  polynomial_interpScalar nodes i (Q := lastVariableEquiv K n C.polynomial)
    (by rwa [natDegree_lastVariableEquiv]) fun j => (polynomial_substCircuit _ C).trans <|
      (congrArg (aeval · C.polynomial) <| funext <|
        Fin.lastCases (by simp [constInput]) fun _ => by simp [constInput]).trans
      (eval_lastVariableEquiv _ _).symm

theorem productDepth_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).productDepth ≤ C.productDepth :=
  productDepth_interpScalar_le nodes i fun _ => (productDepth_substCircuit_le (B := 0)
    (Fin.lastCases (by simp [constInput]) fun _ => by simp [constInput]) C).trans_eq (add_zero _)

theorem depth_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).depth ≤ C.depth + 2 :=
  depth_interpScalar_le nodes i fun _ => depth_substCircuit_le (D := 1)
    (Fin.lastCases (by simp [constInput, depth_const]) fun _ => by simp [constInput, depth_input]) C

theorem wireSize_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).wireSize ≤
      (r + 1) * (C.wireSize + (n + 1) ^ 2 + n) + (r + 1) + n + 1 := by
  refine wireSize_interpScalar_le nodes i fun j => (wireSize_substCircuit_le _ C).trans ?_
  have hc := sum_le_card_nsmul (univ : Finset (Fin (n + 1)))
    (fun k => (constInput (Fin.lastCases (.inr (nodes j)) .inl) k).wireSize) (n + 1)
    fun k _ => Fin.lastCases (by simp [constInput, wireSize_const])
      (fun _ => by simp [constInput, wireSize_input]) k
  simp only [circuit_simps] at hc; nlinarith

/-- Input substitution `(x, y) ↦ (x, y + z)` for Hasse differentiation on `SPCircuit`. -/
private def addLastVar : Fin (n + 1) → SPCircuit K (n + 2) :=
  Fin.lastCases
    (add ![1, 1] ![input (Fin.last n).castSucc, input (Fin.last (n + 1))])
    fun k => input k.castSucc.castSucc

/-- `j`-th Hasse derivative in the last variable of an `SPCircuit`, valid in arbitrary
characteristic via `[z ^ j] C(x, y + z)`. -/
noncomputable def hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  coeffLastNodes nodes j (substCircuit addLastVar C)

/-- **`SPCircuit.hasseDerivLastNodes` computes the `j`-th Hasse derivative in the last variable**
under the sharp degree bound `C.polynomial.degreeOf (Fin.last n) ≤ r`. -/
theorem lastVariableEquiv_hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    {C : SPCircuit K (n + 1)} (hr : C.polynomial.degreeOf (Fin.last n) ≤ r) :
    lastVariableEquiv K n (hasseDerivLastNodes nodes j C).polynomial =
      Polynomial.hasseDeriv j (lastVariableEquiv K n C.polynomial) := by
  have hlast : (addLastVar (K := K) (n := n) (Fin.last n)).polynomial =
      X (Fin.last n).castSucc + X (Fin.last (n + 1)) := by simp [addLastVar, Fin.sum_univ_two]
  have hcast : ∀ k : Fin n, (addLastVar (K := K) (n := n) k.castSucc).polynomial =
      X k.castSucc.castSucc := fun _ => by simp [addLastVar]
  rw [hasseDerivLastNodes, polynomial_coeffLastNodes nodes (polynomial_substCircuit addLastVar C ▸
      (degreeOf_last_aeval_addLast_le hlast hcast C.polynomial).trans hr),
    polynomial_substCircuit]
  exact lastVariableEquiv_coeff_of_addLast hlast hcast j C.polynomial

theorem productDepth_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).productDepth ≤ C.productDepth := by
  refine (productDepth_coeffLastNodes_le nodes j _).trans <|
    (productDepth_substCircuit_le (B := 0) (fun i => Fin.lastCases ?_
      (fun _ => by simp [addLastVar]) i) C).trans_eq (add_zero _)
  rw [addLastVar, Fin.lastCases_last]
  exact productDepth_add_le _ _ fun a => by fin_cases a <;> simp

theorem depth_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).depth ≤ C.depth + 3 := by
  refine (depth_coeffLastNodes_le nodes j _).trans <| Nat.add_le_add_right
    (depth_substCircuit_le (D := 1) (fun i => Fin.lastCases ?_
      (fun _ => by simp [addLastVar, depth_input]) i) C) 2
  rw [addLastVar, Fin.lastCases_last]
  exact depth_add_le _ _ fun a => by fin_cases a <;> simp [depth_input]

theorem wireSize_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).wireSize ≤
      (r + 1) * (C.wireSize + 6 * (n + 2) ^ 2) + (r + 1) + n + 2 := by
  refine (wireSize_coeffLastNodes_le nodes j _).trans ?_
  have hadd := sum_le_card_nsmul (univ : Finset (Fin (n + 1)))
    (fun k => (addLastVar (K := K) k).wireSize) (3 * n + 9) fun k _ => by
      refine Fin.lastCases ?_ (fun _ => by simp [addLastVar, wireSize_input]; omega) k
      rw [addLastVar, Fin.lastCases_last]
      exact (wireSize_add_le _ _).trans (by simp [Fin.sum_univ_two, wireSize_input]; omega)
  simp only [circuit_simps] at hadd
  nlinarith [show (substCircuit addLastVar C).wireSize + (n + 1 + 1) ^ 2 + (n + 1) ≤
    C.wireSize + 6 * (n + 2) ^ 2 by nlinarith [wireSize_substCircuit_le (addLastVar (K := K)) C]]

/-- Extract the monomials of `S`-degree at most `d` from an `SPCircuit` of `S`-degree at most `r`,
using distinct scaling nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) : SPCircuit K n :=
  sumOn univ (fun j : Fin (r + 1) => ∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i)
    fun j => substCircuit (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) C

theorem polynomial_subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {C : SPCircuit K n} (hr : ∀ s ∈ C.polynomial.support, subsetDegree S s ≤ r) (d : ℕ) :
    (subsetLowPartNodes nodes S d C).polynomial = subsetLowPart S d C.polynomial := by
  rw [subsetLowPartNodes, polynomial_sumOn, subsetLowPart_eq_sum_lagrange_scale nodes S hr d]
  exact sum_congr rfl fun j _ => by simp [polynomial_substCircuit, polynomial_affineInput]

theorem productDepth_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).productDepth ≤ C.productDepth :=
  productDepth_sumOn_le _ fun _ _ => (productDepth_substCircuit_le (B := 0)
    (fun k => (productDepth_affineInput _ _ _ k).le) C).trans_eq (add_zero _)

theorem depth_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).depth ≤ C.depth + 3 :=
  depth_sumOn_le _ fun _ _ => depth_substCircuit_le (fun k => depth_affineInput_le _ _ _ k) C

theorem wireSize_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K)
    (S : Finset (Fin n)) (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).wireSize ≤
      (r + 1) * (C.wireSize + 4 * (n + 1) ^ 2) + (r + 1) + n + 1 := by
  refine (wireSize_sumOn_le _ _ _).trans ?_
  have hsum := sum_le_card_nsmul (univ : Finset (Fin (r + 1)))
    (fun j => (substCircuit (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) C).wireSize)
    (C.wireSize + 4 * (n + 1) ^ 2) fun j _ => (wireSize_substCircuit_le _ C).trans <| by
      have haff := sum_le_card_nsmul (univ : Finset (Fin n)) _ (3 * n + 4) fun k _ =>
        wireSize_affineInput_le id (fun k => if k ∈ S then nodes j else 1) 0 k
      simp only [circuit_simps] at haff; nlinarith
  simp only [circuit_simps] at hsum ⊢; omega

end Interpolation

end SPCircuit

/-! ### Binary `Formula (arithSignature K)` and `SPFormula K` translations -/

section FormulaTranslation

variable {K : Type*} {n : ℕ}

/-- View a binary-gate arithmetic formula as an unbounded-fan-in `SPFormula` of the same node
count. -/
def arithFormulaToSPFormula [One K] : Formula (arithSignature K) n → SPFormula K n
  | .input i => .input i
  | .gate .add args => SPFormula.add ![1, 1] fun j => arithFormulaToSPFormula (args j)
  | .gate .mul args => SPFormula.mul fun j => arithFormulaToSPFormula (args j)
  | .gate (.const a) _ => SPFormula.const a

theorem polynomial_arithFormulaToSPFormula [CommSemiring K] (F : Formula (arithSignature K) n) :
    (arithFormulaToSPFormula F).polynomial = F.arithPoly := by
  induction F with
  | input _ => rfl
  | gate op _ ih =>
    cases op <;> simp [arithFormulaToSPFormula, Fin.sum_univ_two, Fin.prod_univ_two, ih]

theorem nodeCount_arithFormulaToSPFormula [One K] (F : Formula (arithSignature K) n) :
    (arithFormulaToSPFormula F).nodeCount = F.nodeCount := by
  induction F with
  | input _ => rfl
  | gate op _ ih => cases op <;> simp [arithFormulaToSPFormula, Formula.nodeCount_gate, ih]

/-- Compile an unbounded-fan-in `SPFormula` into a binary-gate `Formula (arithSignature K)` with
at most `5 * F.nodeCount` nodes (independent of depth). -/
def spFormulaToArithFormula [Zero K] [One K] : SPFormula K n → Formula (arithSignature K) n
  | .input i => .input i
  | .gate (.const a) _ => .gate (.const a) Fin.elim0
  | .gate (.add r c) args =>
      Fin.foldl r
        (fun acc j =>
          .gate .add ![acc,
            .gate .mul ![.gate (.const (c j)) Fin.elim0, spFormulaToArithFormula (args j)]])
        (.gate (.const 0) Fin.elim0)
  | .gate (.mul r) args =>
      Fin.foldl r
        (fun acc j => .gate .mul ![acc, spFormulaToArithFormula (args j)])
        (.gate (.const 1) Fin.elim0)

theorem arithPoly_spFormulaToArithFormula [CommSemiring K] (F : SPFormula K n) :
    (spFormulaToArithFormula F).arithPoly = F.polynomial := by
  have hadd {r} (c : Fin r → K) (G : Fin r → Formula (arithSignature K) n)
      (init : Formula (arithSignature K) n) :
      (Fin.foldl r (fun a j => .gate .add ![a, .gate .mul ![.gate (.const (c j)) Fin.elim0, G j]])
        init).arithPoly = init.arithPoly + ∑ j, C (c j) * (G j).arithPoly := by
    induction r generalizing init with
    | zero => simp
    | succ r ih => simp [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]; ring
  have hmul {r} (G : Fin r → Formula (arithSignature K) n) (init : Formula (arithSignature K) n) :
      (Fin.foldl r (fun a j => .gate .mul ![a, G j]) init).arithPoly =
        init.arithPoly * ∏ j, (G j).arithPoly := by
    induction r generalizing init with
    | zero => simp
    | succ r ih => simp [Fin.foldl_succ_last, Fin.prod_univ_castSucc, ih]; ring
  induction F with
  | input _ => rfl
  | gate op _ ih =>
    cases op <;> simp [spFormulaToArithFormula, SPFormula.polynomial, hadd, hmul, ih]

theorem nodeCount_spFormulaToArithFormula_le [Zero K] [One K] (F : SPFormula K n) :
    (spFormulaToArithFormula F).nodeCount ≤ 5 * F.nodeCount := by
  have hfold {r} (step : Formula (arithSignature K) n → Fin r → Formula (arithSignature K) n)
      (g : Fin r → ℕ) (init : Formula (arithSignature K) n)
      (hstep : ∀ acc j, (step acc j).nodeCount ≤ acc.nodeCount + 5 * g j) :
      (Fin.foldl r step init).nodeCount ≤ init.nodeCount + 5 * ∑ j, g j := by
    induction r generalizing init with
    | zero => simp
    | succ r ih =>
      simp only [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      linarith [ih (step · ·.castSucc) (g ·.castSucc) init fun a j => hstep a j.castSucc,
        hstep (Fin.foldl r (step · ·.castSucc) init) (Fin.last r)]
  suffices (spFormulaToArithFormula F).nodeCount + 4 ≤ 5 * F.nodeCount by omega
  induction F with
  | input _ => simp [spFormulaToArithFormula]
  | gate op args ih =>
    cases op <;> simp only [spFormulaToArithFormula, Formula.nodeCount_gate, circuit_simps,
      sigmaPiSignature, SigmaPiOp.arity]
    case const => omega
    all_goals
      refine (Nat.add_le_add_right (hfold _ (fun j => (args j).nodeCount) _ fun _ j => by
        simp only [Formula.nodeCount_gate, circuit_simps]; linarith [ih j]) 4).trans ?_
      simp only [Formula.nodeCount_gate, circuit_simps, sigmaPiSignature, SigmaPiOp.arity]; omega

end FormulaTranslation

/-- Concrete non-vacuity checks for the `SPCircuit` degree bound on `x_0 * x_1` and the sharp
`degreeOf (Fin.last 1) ≤ 1` bound for `hasseDerivLastNodes` on `x_0 ^ 2 * x_1` (total degree `3`,
`x_1`-degree `1`). -/
private example :
    let C : SPCircuit ℚ 2 := SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 1]
    C.polynomial = X 0 * X 1 ∧ C.polynomial.totalDegree ≤ C.wireSize ^ C.productDepth :=
  ⟨by simp [Fin.prod_univ_two], SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth _⟩

private example (nodes : Fin 2 ↪ ℚ) :
    let C : SPCircuit ℚ 2 :=
      SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 0, SPCircuit.input 1]
    lastVariableEquiv ℚ 1 (SPCircuit.hasseDerivLastNodes nodes 1 C).polynomial =
      Polynomial.hasseDeriv 1 (lastVariableEquiv ℚ 1 C.polynomial) := by
  refine SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodes 1 ?_
  have hC : (SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 0, SPCircuit.input 1] :
      SPCircuit ℚ 2).polynomial = X 0 * X 0 * X 1 := by simp [Fin.prod_univ_three, mul_assoc]
  rw [hC]
  exact (degreeOf_mul_le _ _ _).trans <| Nat.add_le_add (b := 0) (d := 1)
    ((degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])) (by simp)

end Cslib.Circuits.Arithmetic
