/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.FactorClosure
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import CslibFrontier.Tactic.CircuitBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Restricted Ideal Proof Systems, Functional Lower Bounds, and the Multiples Method

This module extends the canonical Ideal Proof System (`Cslib.Logic.PL.IPS`,
`CslibFrontier.Logics.Propositional.Algebraic.IPS`) with restricted circuit-class certificates
(`SPCertificate` for unbounded-fan-in constant-depth `SPCircuit`s and `FormulaCertificate` for
binary arithmetic formulas, together with `Certificate.IsSyntacticallyMultilinear`) and formalizes
the two principal lower-bound reduction methods of Forbes, Shpilka, Tzameret, and Wigderson
[ForbesShpilkaTzameretWigderson2021] together with the small-image cube-inverse lemmas used by
Behera, Hansen, Limaye, and Srinivasan [BeheraHansenLimayeSrinivasan2026]:

1. **Constant-depth and formula `IPS` certificates**:
   * `Cslib.Logic.PL.IPS.SPCertificate` wraps canonical `Cslib.Circuits.Arithmetic.SPCircuit`
     with wire-size and product-depth measures, budget predicates
     `RefutableInSPWireSizeAndProductDepth` and `RefutableInLinearSPWireSizeAndProductDepth`,
     and soundness over commutative semirings and the Boolean cube
     (`SPCertificate.IsProof.eval_eq_zero`, `SPCertificate.IsRefutation.not_exists_common_zero`,
     `SPCertificate.IsRefutation.not_isBoolSolution`).
   * `Cslib.Logic.PL.IPS.FormulaCertificate` wraps canonical `Cslib.Circuits.Formula` over
     `arithSignature R` with `FormulaCertificate.toCertificate` embedding directly into
     `IPS.Certificate`, preserving formal polynomial and syntactic multilinearity
     (`FormulaCertificate.isSyntacticallyMultilinear_iff_toCertificate`), together with the
     refutability budget `RefutableInMultilinearFormulaSize`.
2. **Functional lower-bound method** [ForbesShpilkaTzameretWigderson2021]:
   * `Cslib.Logic.PL.IPS.IsLinearInFirstAxiom` captures `IPS_LIN'` (linear in the main axiom
     placeholder after zeroing the remaining placeholders); it is implied both by `IsLinearInAxioms`
     (`IPS_LIN`) and—automatically, without any linearity hypothesis—by multilinearity together with
     `substZero P = 0` (`isLinearInFirstAxiom_of_mem_restrictDegree`).
   * `linearCoeff P 0` (setting the main axiom placeholder to `1` and all other placeholders to `0`,
     defined in `CslibFrontier.Logics.Propositional.Algebraic.IPS`) computes a cube inverse of `f`
     on `{0, 1}^V` (`eval_mul_linearCoeff_zero_eq_one`, `eval_linearCoeff_zero_bitPoint_eq_inv`),
     and equals `multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` whenever `P` is
     multilinear (`linearCoeff_zero_eq_multilinearExtension`).
   * Circuit-class transfers extract syntactically multilinear formulas
     (`exists_syntacticallyMultilinear_formula_of_refutation`,
     `exists_syntacticallyMultilinear_formula_of_refutableInMultilinearFormulaSize`), syntactically
     multilinear circuits (`exists_syntacticallyMultilinear_circuit_of_refutation`), general
     circuits (`computedWithin_cubeInverse_of_isLinearInFirstAxiom`), and constant-depth
     `SPCircuit`s (`exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom`,
     `exists_spCircuit_cubeInverse_of_refutableInLinearSP`) for the cube inverse of `f`.
3. **Universal multiples lower-bound method and constant-depth factor extraction**
   [ForbesShpilkaTzameretWigderson2021]:
   * For **arbitrary** (possibly nonlinear) `IPS` refutation polynomials `P` of `f :: G`,
     `multiplesPoly G P := 1 - aeval (Sum.elim X (Fin.cons 0 G.get)) P` is formally divisible by
     `f` (`dvd_multiplesPoly`) and evaluates to `1` at every common zero of `G`
     (`eval_multiplesPoly_eq_one`, `multiplesPoly_ne_zero`).
   * For constant-depth `SPCertificate` refutations of `f :: boolAxioms (Fin n) K`, substituting
     `0` for the main placeholder and `xᵢ² - xᵢ` for each Boolean placeholder produces an
     `SPCircuit` for `multiplesPoly` at product-depth `+ 1`
     (`exists_spCircuit_multiple_of_spCertificate_refutation`). Composing with constant-depth
     factor closure (`Cslib.Circuits.Arithmetic.exists_spCircuit_of_dvd`) extracts an `SPCircuit`
     for **`f` itself** of product-depth `≤ C.productDepth + 9` and wire-size bounded by
     `factorClosureCircuitCost D n * W` (`exists_spCircuit_of_spCertificate_refutation`,
     `exists_spCircuit_of_refutableInSPWireSizeAndProductDepth`).
4. **Small-image cube inverses** [BeheraHansenLimayeSrinivasan2026]:
   * Any polynomial `f` whose Boolean-cube image lies in a finite set `S` with `0 ∉ S` admits a
     univariate cube inverse of degree `< #S` via `Lagrange.interpolate`
     (`exists_univariate_cubeInverse_of_image_subset`).
   * For `{0, 1}`-valued polynomials `g`, `2 * g - 1` is self-inverse on the cube
     (`two_mul_sub_one_cubeInverse`).

## Scope and attribution note

This module formalizes the intermediate lower-bound reduction methods (certificate models,
functional cube-inverse extraction, universal multiples extraction, constant-depth factor
extraction, and small-image cube inverses) rather than the end-to-end proof-complexity separations
of [ForbesShpilkaTzameretWigderson2021] or [BeheraHansenLimayeSrinivasan2026]; internal theorem
and section locators were not verified against the primary texts. The explicit overhead bounds
(`5 * C.size`, `C.productDepth + 9`, and `factorClosureCircuitCost D n * W` with
`D = W ^ (C.productDepth + 1)`, polynomial in `W` for fixed `C.productDepth`) are library-specific
bounds derived from the repository's canonical `ComputedWithin`, `SPCircuitOps`, and
`FactorClosure` interfaces.

## Main definitions

* `Cslib.Logic.PL.IPS.SPCertificate`, `Cslib.Logic.PL.IPS.RefutableInSPWireSizeAndProductDepth`,
  `Cslib.Logic.PL.IPS.RefutableInLinearSPWireSizeAndProductDepth`: constant-depth unbounded-fan-in
  `IPS` certificates and refutability budgets.
* `Cslib.Logic.PL.IPS.Certificate.IsSyntacticallyMultilinear`,
  `Cslib.Logic.PL.IPS.FormulaCertificate`, `Cslib.Logic.PL.IPS.RefutableInMultilinearFormulaSize`:
  syntactically multilinear circuit and formula `IPS` certificates.
* `Cslib.Logic.PL.IPS.IsLinearInFirstAxiom`: `IPS_LIN'` linearity predicate for the first axiom
  placeholder.
* `Cslib.Logic.PL.IPS.multiplesPoly`: nonzero formal multiple of the main axiom extracted from an
  arbitrary `IPS` refutation.

## Main results

* `Cslib.Logic.PL.IPS.SPCertificate.IsProof.eval_eq_zero`,
  `Cslib.Logic.PL.IPS.SPCertificate.IsRefutation.not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.RefutableInSPWireSizeAndProductDepth.not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.FormulaCertificate.IsRefutation.not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.RefutableInMultilinearFormulaSize.not_isBoolSolution`: soundness of
  constant-depth and formula `IPS`.
* `Cslib.Logic.PL.IPS.isLinearInFirstAxiom_of_mem_restrictDegree`,
  `Cslib.Logic.PL.IPS.linearCoeff_mem_restrictDegree`,
  `Cslib.Logic.PL.IPS.eval_mul_linearCoeff_zero_eq_one`,
  `Cslib.Logic.PL.IPS.linearCoeff_zero_eq_multilinearExtension`: polynomial-level functional method.
* `Cslib.Logic.PL.IPS.exists_syntacticallyMultilinear_formula_of_refutation`,
  `Cslib.Logic.PL.IPS.exists_syntacticallyMultilinear_formula_of_refutableInMultilinearFormulaSize`,
  `Cslib.Logic.PL.IPS.exists_syntacticallyMultilinear_circuit_of_refutation`,
  `Cslib.Logic.PL.IPS.computedWithin_cubeInverse_of_isLinearInFirstAxiom`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_cubeInverse_of_refutableInLinearSP`: circuit-class
  functional lower-bound reductions.
* `Cslib.Logic.PL.IPS.dvd_multiplesPoly`, `Cslib.Logic.PL.IPS.eval_multiplesPoly_eq_one`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_multiple_of_spCertificate_refutation`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_of_spCertificate_refutation`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_of_refutableInSPWireSizeAndProductDepth`: universal multiples
  method and constant-depth factor extraction.
* `Cslib.Logic.PL.IPS.exists_univariate_cubeInverse_of_image_subset`,
  `Cslib.Logic.PL.IPS.two_mul_sub_one_cubeInverse`: small-image cube-inverse lemmas.

## References

* [M. A. Forbes, A. Shpilka, I. Tzameret, A. Wigderson, *Proof Complexity Lower Bounds from
  Algebraic Circuit Complexity*][ForbesShpilkaTzameretWigderson2021]
* [A. R. Behera, M. R. D. Hansen, N. Limaye, S. Srinivasan, *Separation Results for Constant-Depth
  and Multilinear Ideal Proof Systems*][BeheraHansenLimayeSrinivasan2026]
-/

public section

namespace Cslib.Logic.PL.IPS

open Finset MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Section 1: Constant-depth unbounded-fan-in `IPS` (`SPCertificate`) -/

section ConstantDepthIPS

/-- A **constant-depth unbounded-fan-in `IPS` certificate** over input variables `V`, `m` axiom
placeholders `Fin m`, and coefficient semiring `K`: an unbounded-fan-in `SPCircuit K inputCount`
whose input wires read variables from `V ⊕ Fin m`. -/
structure SPCertificate (V K : Type*) (m : ℕ) where
  /-- Number of input wires read by the `SPCircuit`. -/
  inputCount : ℕ
  /-- Input variable or axiom placeholder read by each input wire. -/
  wireVar : Fin inputCount → V ⊕ Fin m
  /-- Underlying unbounded-fan-in sum-product arithmetic circuit. -/
  circuit : SPCircuit K inputCount

variable {V K : Type*}

/-- The formal polynomial in `MvPolynomial (V ⊕ Fin m) K` computed by an `SPCertificate`. -/
@[expose] noncomputable def SPCertificate.poly [CommSemiring K] {m : ℕ}
    (C : SPCertificate V K m) : MvPolynomial (V ⊕ Fin m) K :=
  MvPolynomial.rename C.wireVar C.circuit.polynomial

/-- Wire-size complexity `C.circuit.wireSize` (gates + wires + input wires) of `C`. -/
@[expose] def SPCertificate.wireSize {m : ℕ} (C : SPCertificate V K m) : ℕ :=
  C.circuit.wireSize

/-- The number of input wires of an `SPCertificate` is at most its wire-size. -/
theorem SPCertificate.inputCount_le_wireSize {m : ℕ} (C : SPCertificate V K m) :
    C.inputCount ≤ C.wireSize :=
  Nat.le_add_left C.inputCount _

/-- Product-depth `C.circuit.productDepth` of an `SPCertificate`. -/
@[expose] def SPCertificate.productDepth {m : ℕ} (C : SPCertificate V K m) : ℕ :=
  C.circuit.productDepth

/-- An `SPCertificate` proof of `q` from `F`: `C(x, 0) = 0` and `C(x, F(x)) = q`. -/
@[expose] def SPCertificate.IsProof [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) (q : MvPolynomial V K) : Prop :=
  substZero C.poly = 0 ∧ substAxioms F C.poly = q

/-- An `SPCertificate` refutation of `F` (proof of `1`). -/
@[expose] def SPCertificate.IsRefutation [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) : Prop :=
  C.IsProof F 1

/-- A linear-in-axioms (`IPS_LIN`) `SPCertificate` refutation of `F`. -/
@[expose] def SPCertificate.IsLinearRefutation [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) : Prop :=
  C.IsRefutation F ∧ IsLinearInAxioms C.poly

/-- `F` admits a constant-depth `SPCircuit`-`IPS` refutation of wire-size `≤ s` and product-depth
`≤ Δ`. -/
@[expose] def RefutableInSPWireSizeAndProductDepth [CommSemiring K] (F : List (MvPolynomial V K))
    (s Δ : ℕ) : Prop :=
  ∃ C : SPCertificate V K F.length, C.IsRefutation F ∧ C.wireSize ≤ s ∧ C.productDepth ≤ Δ

/-- `F` admits a linear-in-axioms constant-depth `SPCircuit`-`IPS_LIN` refutation of wire-size
`≤ s` and product-depth `≤ Δ`. -/
@[expose] def RefutableInLinearSPWireSizeAndProductDepth [CommSemiring K]
    (F : List (MvPolynomial V K)) (s Δ : ℕ) : Prop :=
  ∃ C : SPCertificate V K F.length, C.IsLinearRefutation F ∧ C.wireSize ≤ s ∧ C.productDepth ≤ Δ

/-- Monotonicity of `RefutableInSPWireSizeAndProductDepth` in size and product-depth. -/
theorem RefutableInSPWireSizeAndProductDepth.mono [CommSemiring K] {F : List (MvPolynomial V K)}
    {s s' Δ Δ' : ℕ} (h : RefutableInSPWireSizeAndProductDepth F s Δ) (hs : s ≤ s')
    (hΔ : Δ ≤ Δ') : RefutableInSPWireSizeAndProductDepth F s' Δ' :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC, hCs.trans hs, hCΔ.trans hΔ⟩

/-- Monotonicity of `RefutableInLinearSPWireSizeAndProductDepth` in size and product-depth. -/
theorem RefutableInLinearSPWireSizeAndProductDepth.mono [CommSemiring K]
    {F : List (MvPolynomial V K)} {s s' Δ Δ' : ℕ}
    (h : RefutableInLinearSPWireSizeAndProductDepth F s Δ) (hs : s ≤ s') (hΔ : Δ ≤ Δ') :
    RefutableInLinearSPWireSizeAndProductDepth F s' Δ' :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC, hCs.trans hs, hCΔ.trans hΔ⟩

/-- Every linear-in-axioms constant-depth `IPS` refutation is a general constant-depth `IPS`
refutation within the same size and product-depth budgets. -/
theorem RefutableInLinearSPWireSizeAndProductDepth.general [CommSemiring K]
    {F : List (MvPolynomial V K)} {s Δ : ℕ}
    (h : RefutableInLinearSPWireSizeAndProductDepth F s Δ) :
    RefutableInSPWireSizeAndProductDepth F s Δ :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC.1, hCs, hCΔ⟩

/-- **Soundness of constant-depth `IPS`**: every common zero of `F` is a zero of `q`. -/
theorem SPCertificate.IsProof.eval_eq_zero [CommSemiring K] {F : List (MvPolynomial V K)}
    {C : SPCertificate V K F.length} {q : MvPolynomial V K} (h : C.IsProof F q) {x : V → K}
    (hx : ∀ f ∈ F, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 :=
  eval_eq_zero_of_substZero_substAxioms h.1 h.2 hx

/-- Over a nontrivial commutative semiring, a constant-depth `IPS` refutation rules out common
zeros of `F`. -/
theorem SPCertificate.IsRefutation.not_exists_common_zero [CommSemiring K] [Nontrivial K]
    {F : List (MvPolynomial V K)} {C : SPCertificate V K F.length} (h : C.IsRefutation F) :
    ¬ ∃ x : V → K, ∀ f ∈ F, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have h1 := h.eval_eq_zero hx
  rw [map_one] at h1
  exact one_ne_zero h1

/-- **Boolean-cube soundness of constant-depth `IPS`**: a constant-depth `IPS` refutation of
`F ++ boolAxioms V K` rules out Boolean solutions of `F`. -/
theorem SPCertificate.IsRefutation.not_isBoolSolution [CommRing K] [Nontrivial K] [Fintype V]
    {F : List (MvPolynomial V K)} {C : SPCertificate V K (F ++ boolAxioms V K).length}
    (h : C.IsRefutation (F ++ boolAxioms V K)) (x : V → Bool) : ¬ IsBoolSolution F x :=
  fun hx => h.not_exists_common_zero
    ⟨bitPoint x, fun f hf => (isBoolSolution_append_boolAxioms F x).2 hx f hf⟩

/-- Over a nontrivial commutative semiring, `RefutableInSPWireSizeAndProductDepth` rules out common
zeros of `F`. -/
theorem RefutableInSPWireSizeAndProductDepth.not_exists_common_zero [CommSemiring K] [Nontrivial K]
    {F : List (MvPolynomial V K)} {s Δ : ℕ} (h : RefutableInSPWireSizeAndProductDepth F s Δ) :
    ¬ ∃ x : V → K, ∀ f ∈ F, MvPolynomial.eval x f = 0 :=
  let ⟨_, hC, _, _⟩ := h
  hC.not_exists_common_zero

/-- Boolean-cube soundness for `RefutableInSPWireSizeAndProductDepth`. -/
theorem RefutableInSPWireSizeAndProductDepth.not_isBoolSolution [CommRing K] [Nontrivial K]
    [Fintype V] {F : List (MvPolynomial V K)} {s Δ : ℕ}
    (h : RefutableInSPWireSizeAndProductDepth (F ++ boolAxioms V K) s Δ) (x : V → Bool) :
    ¬ IsBoolSolution F x :=
  let ⟨_, hC, _, _⟩ := h
  hC.not_isBoolSolution x

end ConstantDepthIPS

/-! ### Section 2: Syntactically multilinear circuits and `FormulaCertificate` -/

section MultilinearIPS

variable {V R : Type*}

/-- An `IPS.Certificate` is **syntactically multilinear** when its underlying arithmetic circuit
is syntactically multilinear (`Circuit.IsSyntacticallyMultilinear`) and its wire-variable labeling
is injective (so distinct circuit inputs never alias the same variable or placeholder). -/
@[expose] def Certificate.IsSyntacticallyMultilinear {m : ℕ} (C : Certificate V R m) : Prop :=
  C.circuit.IsSyntacticallyMultilinear ∧ Function.Injective C.wireVar

/-- Every syntactically multilinear `IPS.Certificate` computes a multilinear polynomial in
`MvPolynomial (V ⊕ Fin m) R`. -/
theorem Certificate.IsSyntacticallyMultilinear.poly_mem_restrictDegree [CommSemiring R] {m : ℕ}
    {C : Certificate V R m} (hC : C.IsSyntacticallyMultilinear) :
    C.poly ∈ MvPolynomial.restrictDegree (V ⊕ Fin m) R 1 := by
  classical
  have hren : C.poly = C.circuit.eval (arithInterpretationWith R MvPolynomial.C)
      (X ∘ C.wireVar) 0 :=
    Circuit.rename_polynomial C.circuit C.wireVar 0
  rw [hren]
  exact C.circuit.program.trace_mem_restrictDegree hC.1 id (X ∘ C.wireVar)
    (fun i => {C.wireVar i}) (fun i j hij => Finset.disjoint_singleton.mpr (hC.2.ne hij))
    (fun _ => vars_X_subset) (fun i => MvPolynomial.X_mem_restrictDegree le_rfl (C.wireVar i))
    (C.circuit.outputs 0)

/-- A **formula `IPS` certificate** over input variables `V`, `m` axiom placeholders `Fin m`, and
coefficient semiring `R`: a binary arithmetic `Formula (arithSignature R) inputCount` whose input
leaves read variables from `V ⊕ Fin m`. -/
structure FormulaCertificate (V R : Type*) (m : ℕ) where
  /-- Number of distinct input leaf labels read by the formula. -/
  inputCount : ℕ
  /-- Input variable or axiom placeholder read by each input label. -/
  wireVar : Fin inputCount → V ⊕ Fin m
  /-- Underlying binary arithmetic formula over `arithSignature R`. -/
  formula : Formula (arithSignature R) inputCount

/-- The formal polynomial in `MvPolynomial (V ⊕ Fin m) R` computed by `F`. -/
@[expose] noncomputable def FormulaCertificate.poly [CommSemiring R] {m : ℕ}
    (F : FormulaCertificate V R m) : MvPolynomial (V ⊕ Fin m) R :=
  MvPolynomial.rename F.wireVar F.formula.arithPoly

/-- Gate count `F.formula.size` of a formula `IPS` certificate. -/
@[expose] def FormulaCertificate.size {m : ℕ} (F : FormulaCertificate V R m) : ℕ :=
  F.formula.size

/-- Depth `F.formula.depth` of a formula `IPS` certificate. -/
@[expose] def FormulaCertificate.depth {m : ℕ} (F : FormulaCertificate V R m) : ℕ :=
  F.formula.depth

/-- Compile a `FormulaCertificate` into a circuit `IPS.Certificate` via `Formula.toCircuit`. -/
@[expose] def FormulaCertificate.toCertificate {m : ℕ} (F : FormulaCertificate V R m) :
    Certificate V R m where
  inputCount := F.inputCount
  wireVar := F.wireVar
  circuit := F.formula.toCircuit

/-- Compiling a `FormulaCertificate` preserves its formal polynomial. -/
@[simp] theorem FormulaCertificate.poly_toCertificate [CommSemiring R] {m : ℕ}
    (F : FormulaCertificate V R m) : F.toCertificate.poly = F.poly := by
  simp only [toCertificate, Certificate.poly, FormulaCertificate.poly]
  congr 1
  exact F.formula.eval_toCircuit (arithInterpretationWith R MvPolynomial.C) X 0

/-- A `FormulaCertificate` proof of `q` from `F_sys`. -/
@[expose] def FormulaCertificate.IsProof [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (F : FormulaCertificate V R F_sys.length) (q : MvPolynomial V R) : Prop :=
  substZero F.poly = 0 ∧ substAxioms F_sys F.poly = q

/-- A `FormulaCertificate` refutation of `F_sys` (proof of `1`). -/
@[expose] def FormulaCertificate.IsRefutation [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (F : FormulaCertificate V R F_sys.length) : Prop :=
  F.IsProof F_sys 1

/-- A `FormulaCertificate` is **syntactically multilinear** when its underlying formula is
syntactically multilinear and its wire-variable labeling is injective. -/
@[expose] def FormulaCertificate.IsSyntacticallyMultilinear {m : ℕ}
    (F : FormulaCertificate V R m) : Prop :=
  F.formula.IsSyntacticallyMultilinear ∧ Function.Injective F.wireVar

private theorem formula_isSM_of_toCircuit {n : ℕ} (G : Formula (arithSignature R) n)
    (hc : G.toCircuit.IsSyntacticallyMultilinear) : G.IsSyntacticallyMultilinear := by
  induction G with
  | input _ => trivial
  | gate op args ih =>
    dsimp only [Circuit.IsSyntacticallyMultilinear, Formula.toCircuit] at hc
    rw [Program.isDecomposableAt_iff_decomposesOver, Circuit.decomposesOver_comp,
      Circuit.decomposesOver_pi, Circuit.decomposesOver_oneGate] at hc
    refine ⟨fun hop a b hab => ?_, fun a => ih a ((Program.isDecomposableAt_iff_decomposesOver
      _ _).2 (hc.1 a))⟩
    have hdisj := hc.2 hop hab
    dsimp only at hdisj
    have hsupp (u : Fin ((arithSignature R).Arity op)) :
        ((Circuit.pi fun j => (args j).toCircuit).program.wireSupport
          ((Circuit.pi fun j => (args j).toCircuit).outputs (id u))).biUnion
          (fun i => {i}) = (args u).varSupport := by
      rw [← Program.trace_supportInterpretation]
      change (Circuit.pi fun j => (args j).toCircuit).eval
        (supportInterpretation (arithSignature R) n) (fun i => {i}) u = _
      rw [Circuit.eval_pi]
      exact (args u).eval_toCircuit _ _ 0
    rwa [hsupp a, hsupp b] at hdisj

/-- Compiling a `FormulaCertificate` preserves syntactic multilinearity. -/
theorem FormulaCertificate.isSyntacticallyMultilinear_iff_toCertificate {m : ℕ}
    (F : FormulaCertificate V R m) :
    F.IsSyntacticallyMultilinear ↔ F.toCertificate.IsSyntacticallyMultilinear :=
  and_congr
    ⟨Formula.DecomposesOver.isDecomposableAt_toCircuit, formula_isSM_of_toCircuit F.formula⟩
    Iff.rfl

/-- Every syntactically multilinear `FormulaCertificate` computes a multilinear polynomial. -/
theorem FormulaCertificate.IsSyntacticallyMultilinear.poly_mem_restrictDegree [CommSemiring R]
    {m : ℕ} {F : FormulaCertificate V R m} (hF : F.IsSyntacticallyMultilinear) :
    F.poly ∈ MvPolynomial.restrictDegree (V ⊕ Fin m) R 1 := by
  rw [← F.poly_toCertificate]
  exact (F.isSyntacticallyMultilinear_iff_toCertificate.1 hF).poly_mem_restrictDegree

/-- Soundness of `FormulaCertificate` proofs over any commutative semiring. -/
theorem FormulaCertificate.IsProof.eval_eq_zero [CommSemiring R] {F_sys : List (MvPolynomial V R)}
    {F : FormulaCertificate V R F_sys.length} {q : MvPolynomial V R} (h : F.IsProof F_sys q)
    {x : V → R} (hx : ∀ f ∈ F_sys, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 :=
  eval_eq_zero_of_substZero_substAxioms h.1 h.2 hx

/-- Over a nontrivial commutative semiring, a `FormulaCertificate` refutation rules out common
zeros. -/
theorem FormulaCertificate.IsRefutation.not_exists_common_zero [CommSemiring R] [Nontrivial R]
    {F_sys : List (MvPolynomial V R)} {F : FormulaCertificate V R F_sys.length}
    (h : F.IsRefutation F_sys) : ¬ ∃ x : V → R, ∀ f ∈ F_sys, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have h1 := h.eval_eq_zero hx
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Boolean-cube soundness of `FormulaCertificate` refutations. -/
theorem FormulaCertificate.IsRefutation.not_isBoolSolution [CommRing R] [Nontrivial R] [Fintype V]
    {F_sys : List (MvPolynomial V R)}
    {F : FormulaCertificate V R (F_sys ++ boolAxioms V R).length}
    (h : F.IsRefutation (F_sys ++ boolAxioms V R)) (x : V → Bool) : ¬ IsBoolSolution F_sys x :=
  fun hx => h.not_exists_common_zero
    ⟨bitPoint x, fun f hf => (isBoolSolution_append_boolAxioms F_sys x).2 hx f hf⟩

/-- `F_sys` admits a syntactically multilinear formula `IPS` refutation of gate size at most `s`. -/
@[expose] def RefutableInMultilinearFormulaSize [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (s : ℕ) : Prop :=
  ∃ F : FormulaCertificate V R F_sys.length,
    F.IsRefutation F_sys ∧ F.IsSyntacticallyMultilinear ∧ F.size ≤ s

/-- Monotonicity of `RefutableInMultilinearFormulaSize` in gate size. -/
theorem RefutableInMultilinearFormulaSize.mono [CommSemiring R] {F_sys : List (MvPolynomial V R)}
    {s s' : ℕ} (h : RefutableInMultilinearFormulaSize F_sys s) (hs : s ≤ s') :
    RefutableInMultilinearFormulaSize F_sys s' :=
  let ⟨F, hF, hml, hFs⟩ := h
  ⟨F, hF, hml, hFs.trans hs⟩

/-- Over a nontrivial commutative semiring, `RefutableInMultilinearFormulaSize` rules out common
zeros of `F_sys`. -/
theorem RefutableInMultilinearFormulaSize.not_exists_common_zero [CommSemiring R] [Nontrivial R]
    {F_sys : List (MvPolynomial V R)} {s : ℕ} (h : RefutableInMultilinearFormulaSize F_sys s) :
    ¬ ∃ x : V → R, ∀ f ∈ F_sys, MvPolynomial.eval x f = 0 :=
  let ⟨_, hF, _, _⟩ := h
  hF.not_exists_common_zero

/-- Boolean-cube soundness for `RefutableInMultilinearFormulaSize`. -/
theorem RefutableInMultilinearFormulaSize.not_isBoolSolution [CommRing R] [Nontrivial R]
    [Fintype V] {F_sys : List (MvPolynomial V R)} {s : ℕ}
    (h : RefutableInMultilinearFormulaSize (F_sys ++ boolAxioms V R) s) (x : V → Bool) :
    ¬ IsBoolSolution F_sys x :=
  let ⟨_, hF, _, _⟩ := h
  hF.not_isBoolSolution x

end MultilinearIPS

/-! ### Section 3: Polynomial-level functional lower-bound method (`IPS_LIN'` & multilinear) -/

section FunctionalMethodPoly

variable {V R : Type*}

/-- A polynomial `P : MvPolynomial (V ⊕ Fin (k + 1)) R` is **linear in the first axiom placeholder
(`IPS_LIN'`)** when every supported monomial that is independent of the trailing placeholders
`Sum.inr j.succ` has exact degree `1` in the first placeholder `Sum.inr 0`
[ForbesShpilkaTzameretWigderson2021]. -/
@[expose] def IsLinearInFirstAxiom [CommSemiring R] {k : ℕ}
    (P : MvPolynomial (V ⊕ Fin (k + 1)) R) : Prop :=
  ∀ d ∈ P.support, (∀ j : Fin k, d (Sum.inr j.succ) = 0) → d (Sum.inr 0) = 1

/-- Every polynomial linear in all axiom placeholders (`IPS_LIN`) is linear in the first axiom
placeholder (`IPS_LIN'`). -/
theorem IsLinearInAxioms.isLinearInFirstAxiom [CommSemiring R] {k : ℕ}
    {P : MvPolynomial (V ⊕ Fin (k + 1)) R} (hP : IsLinearInAxioms P) :
    IsLinearInFirstAxiom P := fun d hd htrail => by
  have hsum := hP d hd
  rw [Fin.sum_univ_succ] at hsum
  have h0 : (∑ j : Fin k, d (Sum.inr j.succ)) = 0 := Finset.sum_eq_zero fun j _ => htrail j
  omega

/-- **Automatic `IPS_LIN'` for multilinear `IPS`**: any multilinear polynomial
`P ∈ restrictDegree (V ⊕ Fin (k + 1)) R 1` satisfying `substZero P = 0` is automatically linear in
the first axiom placeholder (without any linearity assumption on the trailing placeholders). -/
theorem isLinearInFirstAxiom_of_mem_restrictDegree [CommSemiring R] {k : ℕ}
    {P : MvPolynomial (V ⊕ Fin (k + 1)) R}
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin (k + 1)) R 1) (h0 : substZero P = 0) :
    IsLinearInFirstAxiom P := by
  classical
  intro d hd htrail
  have hle : d (Sum.inr 0) ≤ 1 := (mem_restrictDegree _ _ _).1 hml d hd (Sum.inr 0)
  by_contra hne
  have hall : ∀ i : Fin (k + 1), d (Sum.inr i) = 0 := Fin.cases (by omega) htrail
  let dV : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
  have hmap : Finsupp.mapDomain (Sum.inl : V → V ⊕ Fin (k + 1)) dV = d := by
    ext u
    cases u with
    | inl v => exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective dV v
    | inr i =>
      rw [hall i]
      exact Finsupp.mapDomain_of_notMem_range dV (Sum.inr i) fun ⟨_, h⟩ => nomatch h
  have hkill : substZero P = P.killCompl Sum.inl_injective := by
    rw [substZero, killCompl]
    refine congrArg (fun g => aeval g P) (funext fun u => ?_)
    cases u with
    | inl v => simp
    | inr i => simp
  have hcoeff := MvPolynomial.coeff_killCompl Sum.inl_injective (p := P) (s := dV)
  rw [← hkill, h0, hmap] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (mem_support_iff.1 hd) hcoeff.symm

/-- `linearCoeff P i` preserves multilinearity (`restrictDegree _ _ 1`). -/
theorem linearCoeff_mem_restrictDegree [CommSemiring R] {m : ℕ}
    {P : MvPolynomial (V ⊕ Fin m) R} (i : Fin m)
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin m) R 1) :
    linearCoeff P i ∈ MvPolynomial.restrictDegree V R 1 := by
  classical
  rw [P.as_sum, linearCoeff, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  by_cases hother : ∀ j : Fin m, j ≠ i → d (Sum.inr j) = 0
  · let dV : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
    have hprod : (∏ u ∈ d.support,
        (Sum.elim (X : V → MvPolynomial V R) (Pi.single i 1) u) ^ d u) = monomial dV (1 : R) := by
      have hsub : d.support ⊆ insert (Sum.inr i) (dV.support.image Sum.inl) := by
        intro u hu
        cases u with
        | inl v =>
          have hv : d (Sum.inl v) ≠ 0 := Finsupp.mem_support_iff.1 hu
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨v, Finsupp.mem_support_iff.2 hv, rfl⟩)
        | inr j =>
          by_cases hji : j = i
          · exact hji ▸ Finset.mem_insert_self _ _
          · exact absurd (hother j hji) (Finsupp.mem_support_iff.1 hu)
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_insert (by simp), Sum.elim_inr, Pi.single_eq_same, one_pow, one_mul,
          Finset.prod_image (fun _ _ _ _ hab => Sum.inl_injective hab),
          monomial_eq, map_one, one_mul, Finsupp.prod]
        exact Finset.prod_congr rfl fun v _ => by simp [dV]
      · intro u _ hnot
        rw [Finsupp.notMem_support_iff.1 hnot, pow_zero]
    rw [hprod, C_mul_monomial, mul_one, mem_restrictDegree]
    intro e he v
    rw [Finset.mem_singleton.1 (support_monomial_subset he)]
    exact (mem_restrictDegree _ _ _).1 hml d hd (Sum.inl v)
  · push Not at hother
    obtain ⟨j, hji, hj⟩ := hother
    have hzero : (∏ u ∈ d.support,
        (Sum.elim (X : V → MvPolynomial V R) (Pi.single i 1) u) ^ d u) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj)
        (by simp [Pi.single_eq_of_ne hji, zero_pow hj])
    rw [hzero, mul_zero]
    exact Submodule.zero_mem _

/-- **Polynomial-level functional lower-bound identity** [ForbesShpilkaTzameretWigderson2021]:
if `P` is linear in the first axiom placeholder (`IsLinearInFirstAxiom P`) and
`substAxioms (f :: G) P = 1`, then at every common zero `x` of `G`,
`eval x f * eval x (linearCoeff P 0) = 1`. -/
theorem eval_mul_linearCoeff_zero_eq_one [CommSemiring R] {f : MvPolynomial V R}
    {G : List (MvPolynomial V R)} {P : MvPolynomial (V ⊕ Fin (f :: G).length) R}
    (hlin : IsLinearInFirstAxiom (k := G.length) P)
    (href : substAxioms (f :: G) P = 1) {x : V → R}
    (hx : ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    MvPolynomial.eval x f * MvPolynomial.eval x (linearCoeff P 0) = 1 := by
  classical
  have h1 : MvPolynomial.eval x (substAxioms (f :: G) P) = 1 := by rw [href, map_one]
  rw [eval_substAxioms, P.as_sum, map_sum] at h1
  rw [eval_linearCoeff, P.as_sum, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [eval_monomial, Finsupp.prod]
  let φ₁ : V ⊕ Fin (G.length + 1) → R := Sum.elim x (Pi.single 0 1)
  let φ₂ : V ⊕ Fin (G.length + 1) → R :=
    Sum.elim x (fun i : Fin (f :: G).length => eval x ((f :: G).get i))
  change eval x f * (P.coeff d * ∏ u ∈ d.support, φ₁ u ^ d u) =
    P.coeff d * ∏ u ∈ d.support, φ₂ u ^ d u
  by_cases htrail : ∀ j : Fin G.length, d (Sum.inr j.succ) = 0
  · have hd0 : d (Sum.inr 0) = 1 := hlin d hd htrail
    have hmem0 : (Sum.inr 0 : V ⊕ Fin (G.length + 1)) ∈ d.support :=
      Finsupp.mem_support_iff.2 (by omega)
    rw [← Finset.mul_prod_erase d.support (fun u => φ₁ u ^ d u) hmem0,
      ← Finset.mul_prod_erase d.support (fun u => φ₂ u ^ d u) hmem0]
    have hφ₁0 : φ₁ (Sum.inr 0) ^ d (Sum.inr 0) = 1 := by simp [φ₁, hd0]
    have hφ₂0 : φ₂ (Sum.inr 0) ^ d (Sum.inr 0) = eval x f := by simp [φ₂, hd0]
    have hrest : (∏ u ∈ d.support.erase (Sum.inr 0), φ₁ u ^ d u) =
        ∏ u ∈ d.support.erase (Sum.inr 0), φ₂ u ^ d u := by
      refine Finset.prod_congr rfl fun u hu => ?_
      cases u with
      | inl _ => rfl
      | inr i =>
        revert hu
        refine Fin.cases (fun h0 => absurd rfl (Finset.ne_of_mem_erase h0)) (fun j hj => ?_) i
        exact absurd (htrail j) (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hj))
    rw [hφ₁0, hφ₂0, hrest]
    ring
  · push Not at htrail
    obtain ⟨j, hj⟩ := htrail
    have hmem : (Sum.inr j.succ : V ⊕ Fin (G.length + 1)) ∈ d.support :=
      Finsupp.mem_support_iff.2 hj
    have hL : (∏ u ∈ d.support, φ₁ u ^ d u) = 0 :=
      Finset.prod_eq_zero hmem (by simp [φ₁, zero_pow hj])
    have hR : (∏ u ∈ d.support, φ₂ u ^ d u) = 0 :=
      Finset.prod_eq_zero hmem (by rw [show φ₂ (Sum.inr j.succ) = 0 from hx _ (List.get_mem G j),
        zero_pow hj])
    rw [hL, hR, mul_zero, mul_zero]

/-- **Cube-inverse evaluation identity** [ForbesShpilkaTzameretWigderson2021]: over a field `K`,
for any `IPS_LIN'` refutation polynomial `P` of `f :: boolAxioms V K`, `linearCoeff P 0` agrees
with `(eval (bitPoint a) f)⁻¹` at every point `a : V → Bool` of the Boolean cube. -/
theorem eval_linearCoeff_zero_bitPoint_eq_inv {K : Type*} [Field K] [Fintype V]
    {f : MvPolynomial V K} {P : MvPolynomial (V ⊕ Fin (f :: boolAxioms V K).length) K}
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms V K).length) P)
    (href : substAxioms (f :: boolAxioms V K) P = 1) (a : V → Bool) :
    MvPolynomial.eval (bitPoint a) (linearCoeff P 0) = (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  have hmul := eval_mul_linearCoeff_zero_eq_one hlin href (x := bitPoint a)
    fun g hg => by
      obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hg
      exact eval_boolAxiom a i
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Exact multilinear functional inverse** [ForbesShpilkaTzameretWigderson2021]: over a field `K`,
for **any** multilinear `IPS` refutation polynomial `P` of `f :: boolAxioms V K` (with no linearity
hypothesis), `linearCoeff P 0` equals the unique multilinear extension of `a ↦ (eval (bitPoint a)
f)⁻¹` on `{0, 1}^V`. -/
theorem linearCoeff_zero_eq_multilinearExtension {K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V K} {P : MvPolynomial (V ⊕ Fin (f :: boolAxioms V K).length) K}
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin (f :: boolAxioms V K).length) K 1)
    (h0 : substZero P = 0) (h1 : substAxioms (f :: boolAxioms V K) P = 1) :
    linearCoeff P 0 =
      multilinearExtension fun a : V → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  have hlin := isLinearInFirstAxiom_of_mem_restrictDegree (k := (boolAxioms V K).length) hml h0
  rw [eq_multilinearExtension_of_mem_restrictDegree (linearCoeff_mem_restrictDegree 0 hml)]
  congr 1
  funext a
  exact eval_linearCoeff_zero_bitPoint_eq_inv hlin h1 a

end FunctionalMethodPoly

/-! ### Section 4: Circuit-class functional lower-bound reductions -/

section FunctionalMethodCircuits

private def formulaFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : Formula (arithSignature K) n :=
  match wireVar i with
  | .inl v => .input v
  | .inr j => .gate (.const (if j = 0 then 1 else 0)) Fin.elim0

private theorem varSupport_formulaFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (formulaFirstOneSub (K := K) wireVar i).varSupport =
      Sum.elim (fun v => ({v} : Finset (Fin n))) (fun _ => ∅) (wireVar i) := by
  unfold formulaFirstOneSub
  cases wireVar i with
  | inl _ => rfl
  | inr _ => simp [Formula.varSupport, supportInterpretation]

private theorem arithPoly_formulaFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (formulaFirstOneSub (K := K) wireVar i).arithPoly =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Pi.single 0 1) (wireVar i) := by
  unfold formulaFirstOneSub
  cases wireVar i with
  | inl _ => rfl
  | inr j => simp only [Sum.elim_inr, Pi.single_apply, Formula.arithPoly_const]; split_ifs <;> simp

private theorem isSyntacticallyMultilinear_bind {K : Type*} {m n : ℕ}
    {F : Formula (arithSignature K) m} (hF : F.IsSyntacticallyMultilinear)
    {s : Fin m → Formula (arithSignature K) n}
    (hs_sm : ∀ i, (s i).IsSyntacticallyMultilinear)
    (hs_disj : Pairwise fun i j => Disjoint (s i).varSupport (s j).varSupport) :
    (F.bind s).IsSyntacticallyMultilinear := by
  have hbi (G : Formula (arithSignature K) m) :
      (G.bind s).varSupport = G.varSupport.biUnion (fun i => (s i).varSupport) := by
    rw [Formula.varSupport, Formula.eval_bind]
    induction G with
    | input _ => simp [Formula.varSupport]
    | gate _ _ ih =>
      simp only [Formula.varSupport, Formula.eval_gate, supportInterpretation,
        Finset.biUnion_biUnion]
      exact Finset.biUnion_congr rfl fun j _ => ih j
  induction F with
  | input i => exact hs_sm i
  | gate op args ih =>
    refine ⟨fun h a b hab => ?_, fun a => ih a (hF.2 a)⟩
    change Disjoint ((args a).bind s).varSupport ((args b).bind s).varSupport
    rw [hbi (args a), hbi (args b), Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj => hs_disj fun hij => Finset.disjoint_left.mp (hF.1 h hab) hi (hij ▸ hj)

private theorem arithPoly_bind {K : Type*} [CommSemiring K] {m n : ℕ}
    (F : Formula (arithSignature K) m) (s : Fin m → Formula (arithSignature K) n) :
    (F.bind s).arithPoly = aeval (fun i => (s i).arithPoly) F.arithPoly := by
  induction F with
  | input _ => simp [Formula.arithPoly]
  | gate op _ ih =>
    cases op with
    | const _ => simp [Formula.arithPoly]
    | add =>
      rw [Formula.gate_bind, Formula.arithPoly_add, Formula.arithPoly_add, map_add, ih 0, ih 1]
    | mul =>
      rw [Formula.gate_bind, Formula.arithPoly_mul, Formula.arithPoly_mul, map_mul, ih 0, ih 1]

/-- **Functional lower-bound reduction for syntactically multilinear formula `IPS`**
[ForbesShpilkaTzameretWigderson2021], [BeheraHansenLimayeSrinivasan2026]:
any syntactically multilinear `FormulaCertificate` refutation `F` of `f :: boolAxioms (Fin n) K`
over a field `K` yields a syntactically multilinear `Formula (arithSignature K) n` computing the
unique multilinear cube inverse `multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` with
gate size at most `F.formula.size + F.formula.leafSize`, leaf size at most `F.formula.leafSize`,
and depth at most `F.depth + 1`. -/
theorem exists_syntacticallyMultilinear_formula_of_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {F : FormulaCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : F.IsRefutation (f :: boolAxioms (Fin n) K))
    (hml : F.IsSyntacticallyMultilinear) :
    ∃ G : Formula (arithSignature K) n,
      G.IsSyntacticallyMultilinear ∧
      G.arithPoly =
        multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.size ≤ F.formula.size + F.formula.leafSize ∧
      G.leafSize ≤ F.formula.leafSize ∧
      G.depth ≤ F.depth + 1 := by
  let s : Fin F.inputCount → Formula (arithSignature K) n :=
    formulaFirstOneSub (k := (boolAxioms (Fin n) K).length) F.wireVar
  have hs_props : ∀ i,
      (s i).IsSyntacticallyMultilinear ∧ (s i).size ≤ 1 ∧ (s i).leafSize ≤ 1 ∧ (s i).depth ≤ 1 :=
    fun i => by
      dsimp only [s, formulaFirstOneSub]
      cases F.wireVar i with
      | inl _ => simp [Formula.IsSyntacticallyMultilinear, Formula.DecomposesOver]
      | inr _ => exact ⟨⟨fun h => (by cases h), fun a => Fin.elim0 a⟩, by simp, by simp, by simp⟩
  have hs_disj : Pairwise fun i j => Disjoint (s i).varSupport (s j).varSupport := by
    intro i j hij
    rw [varSupport_formulaFirstOneSub, varSupport_formulaFirstOneSub]
    cases hi : F.wireVar i with
    | inl vi =>
      cases hj : F.wireVar j with
      | inl vj => exact Finset.disjoint_singleton.mpr fun h => hij (hml.2 (by rw [hi, hj, h]))
      | inr _ => exact Finset.disjoint_empty_right _
    | inr _ => exact Finset.disjoint_empty_left _
  refine ⟨F.formula.bind s, isSyntacticallyMultilinear_bind hml.1 (fun i => (hs_props i).1) hs_disj,
    ?_, ?_, Formula.leafSize_bind_le (fun i => (hs_props i).2.2.1) F.formula,
    Formula.depth_bind_le (fun i => (hs_props i).2.2.2) F.formula⟩
  · rw [arithPoly_bind, ← linearCoeff_zero_eq_multilinearExtension hml.poly_mem_restrictDegree
      href.1 href.2, linearCoeff, FormulaCertificate.poly, aeval_rename]
    exact congrArg (fun g => aeval g F.formula.arithPoly) (funext fun i =>
      arithPoly_formulaFirstOneSub (k := (boolAxioms (Fin n) K).length) F.wireVar i)
  · simpa only [mul_one] using Formula.size_bind_le (fun i => (hs_props i).2.1) F.formula

/-- Budgeted functional lower-bound reduction for `RefutableInMultilinearFormulaSize`. -/
theorem exists_syntacticallyMultilinear_formula_of_refutableInMultilinearFormulaSize {K : Type*}
    [Field K] {n s : ℕ} {f : MvPolynomial (Fin n) K}
    (h : RefutableInMultilinearFormulaSize (f :: boolAxioms (Fin n) K) s) :
    ∃ G : Formula (arithSignature K) n,
      G.IsSyntacticallyMultilinear ∧
      G.arithPoly =
        multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.size ≤ 2 * s + 1 ∧
      G.leafSize ≤ s + 1 := by
  obtain ⟨F, href, hml, hFs⟩ := h
  obtain ⟨G, hGsm, hGpoly, hGsize, hGleaf, -⟩ :=
    exists_syntacticallyMultilinear_formula_of_refutation href hml
  have hleaf : F.formula.leafSize ≤ F.formula.size + 1 := by
    have har : ∀ op : (arithSignature K).Op, (arithSignature K).Arity op ≤ 2 := by
      intro op; cases op <;> simp
    simpa only [Nat.reduceSub, one_mul] using Formula.leafSize_le har F.formula
  exact ⟨G, hGsm, hGpoly, by unfold FormulaCertificate.size at hFs; omega,
    hGleaf.trans (by unfold FormulaCertificate.size at hFs; omega)⟩

private def circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : Circuit (arithSignature K) n 1 :=
  match wireVar i with
  | .inl v => Circuit.wiring (arithSignature K) fun _ => v
  | .inr j => Circuit.oneGate (.const (if j = 0 then 1 else 0)) Fin.elim0

private theorem polynomial_circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (circuitFirstOneSub (K := K) wireVar i).polynomial 0 =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Pi.single 0 1) (wireVar i) := by
  unfold circuitFirstOneSub
  cases wireVar i with
  | inl _ => rfl
  | inr j =>
    simp only [Sum.elim_inr, Pi.single_apply, Circuit.polynomial, Circuit.eval_oneGate,
      arithInterpretationWith]
    split_ifs <;> simp

private theorem wireSupport_circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (circuitFirstOneSub (K := K) wireVar i).program.wireSupport
        ((circuitFirstOneSub (K := K) wireVar i).outputs 0) =
      Sum.elim (fun v => ({v} : Finset (Fin n))) (fun _ => ∅) (wireVar i) := by
  unfold circuitFirstOneSub
  cases wireVar i with
  | inl _ => rfl
  | inr j =>
    dsimp only
    exact Program.wireSupport_gate_last_of_arity_eq_zero (σ := arithSignature K)
      Program.empty ⟨ArithOp.const (if j = 0 then 1 else 0), Fin.elim0⟩ rfl

/-- **Functional lower-bound reduction for syntactically multilinear circuit `IPS`**
[ForbesShpilkaTzameretWigderson2021], [BeheraHansenLimayeSrinivasan2026]:
any syntactically multilinear `IPS.Certificate` refutation `C` of `f :: boolAxioms (Fin n) K` over
a field `K` yields a syntactically multilinear `Circuit (arithSignature K) n 1` computing
`multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` with gate size at most `C.size` and
depth at most `C.circuit.depth + 1`. -/
theorem exists_syntacticallyMultilinear_circuit_of_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : Certificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : IsRefutation (f :: boolAxioms (Fin n) K) C)
    (hml : C.IsSyntacticallyMultilinear) :
    ∃ c : Circuit (arithSignature K) n 1,
      c.IsSyntacticallyMultilinear ∧
      c.polynomial 0 =
        multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      c.size ≤ C.size ∧
      c.depth ≤ C.circuit.depth + 1 := by
  let G : Fin C.inputCount → Circuit (arithSignature K) n 1 :=
    circuitFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar
  let c : Circuit (arithSignature K) n 1 := C.circuit.comp (Circuit.pi G)
  have hG_props : ∀ i,
      (G i).program.DecomposesOver (· = .mul) (fun v => {v}) ∧
        (G i).size ≤ 1 ∧ (G i).depth ≤ 1 := fun i => by
    dsimp only [G, circuitFirstOneSub]
    cases C.wireVar i with
    | inl _ => exact ⟨Program.decomposesOver_empty _ _, by simp [Circuit.size_wiring],
        by simp [Circuit.depth_wiring]⟩
    | inr _ =>
      exact ⟨(Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => (by cases h),
        by simp [Circuit.size_oneGate], by simp [Circuit.depth_oneGate]⟩
  have hG_supp (i : Fin C.inputCount) :
      ((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs i)).biUnion (fun v => {v}) =
        Sum.elim (fun v => ({v} : Finset (Fin n))) (fun _ => ∅) (C.wireVar i) := by
    rw [← Program.trace_supportInterpretation]
    change (Circuit.pi G).eval (supportInterpretation (arithSignature K) n) (fun v => {v}) i = _
    rw [Circuit.eval_pi]
    change (G i).program.trace (supportInterpretation (arithSignature K) n) (fun v => {v})
      ((G i).outputs 0) = _
    rw [Program.trace_supportInterpretation, Finset.biUnion_singleton_eq_self]
    exact wireSupport_circuitFirstOneSub (K := K) (k := (boolAxioms (Fin n) K).length) C.wireVar i
  have hc_sm : c.IsSyntacticallyMultilinear := by
    rw [Circuit.IsSyntacticallyMultilinear, Program.isDecomposableAt_iff_decomposesOver,
      Circuit.decomposesOver_comp, Circuit.decomposesOver_pi]
    refine ⟨fun i => (hG_props i).1, hml.1.decomposesOver fun i j hij => ?_⟩
    change Disjoint (((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs i)).biUnion
        fun v => {v})
      (((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs j)).biUnion fun v => {v})
    rw [hG_supp i, hG_supp j]
    cases hi : C.wireVar i with
    | inl vi =>
      cases hj : C.wireVar j with
      | inl vj => exact Finset.disjoint_singleton.mpr fun h => hij (hml.2 (by rw [hi, hj, h]))
      | inr _ => exact Finset.disjoint_empty_right _
    | inr _ => exact Finset.disjoint_empty_left _
  have hc_poly : c.polynomial 0 =
      multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) := by
    rw [← linearCoeff_zero_eq_multilinearExtension hml.poly_mem_restrictDegree href.1 href.2,
      linearCoeff, Certificate.poly, aeval_rename]
    change (C.circuit.comp (Circuit.pi G)).eval (arithInterpretationWith K MvPolynomial.C) X 0 = _
    rw [Circuit.eval_comp, Circuit.eval_pi, ← Circuit.aeval_polynomial_mvPolynomial]
    exact congrArg (fun g => aeval g (C.circuit.polynomial 0)) (funext fun i =>
      polynomial_circuitFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar i)
  have hG_depth : ∀ i, (G i).depth ≤ 1 := fun i => (hG_props i).2.2
  have hc_size : c.size ≤ C.size := by
    change (C.circuit.comp (Circuit.pi G)).size ≤ C.inputCount + C.circuit.size
    rw [Circuit.size_comp, Circuit.size_pi]
    have hsum : (∑ i : Fin C.inputCount, (G i).size) ≤ C.inputCount :=
      (Finset.sum_le_sum fun i _ => (hG_props i).2.1).trans (by simp)
    omega
  exact ⟨c, hc_sm, hc_poly, hc_size,
    by change (C.circuit.comp (Circuit.pi G)).depth ≤ _; circuit_bound⟩

/-- **Functional lower-bound reduction for general `IPS_LIN'`**
[ForbesShpilkaTzameretWigderson2021]: any `IPS.Certificate` refutation `C` of
`f :: boolAxioms V K` satisfying `IsLinearInFirstAxiom C.poly` yields `linearCoeff C.poly 0`
computed within `5 * C.size` arithmetic gates and agreeing with `(eval (bitPoint a) f)⁻¹` on
`{0, 1}^V`. -/
theorem computedWithin_cubeInverse_of_isLinearInFirstAxiom {V K : Type*} [Field K]
    [Fintype V] {f : MvPolynomial V K}
    {C : Certificate V K (f :: boolAxioms V K).length}
    (href : IsRefutation (f :: boolAxioms V K) C)
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms V K).length) C.poly) :
    ComputedWithin (linearCoeff C.poly 0) (5 * C.size) ∧
      ∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) (linearCoeff C.poly 0) =
          (MvPolynomial.eval (bitPoint a) f)⁻¹ :=
  ⟨computedWithin_linearCoeff
      ((exists_certificate_iff_computedWithin C.poly C.size).1 ⟨C, rfl, le_rfl⟩) 0,
    eval_linearCoeff_zero_bitPoint_eq_inv hlin href.2⟩

private def spFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : SPCircuit K n :=
  match wireVar i with
  | .inl v => SPCircuit.input v
  | .inr j => SPCircuit.const (if j = 0 then 1 else 0)

private theorem polynomial_spFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (spFirstOneSub (K := K) wireVar i).polynomial =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Pi.single 0 1) (wireVar i) := by
  unfold spFirstOneSub
  cases wireVar i with
  | inl _ => simp
  | inr j =>
    simp only [Sum.elim_inr, Pi.single_apply, SPCircuit.polynomial_const]
    split_ifs <;> simp

/-- **Functional lower-bound reduction for constant-depth `SPCircuit`-`IPS_LIN'`**
[ForbesShpilkaTzameretWigderson2021]: any `SPCertificate` refutation `C` of
`f :: boolAxioms (Fin n) K` satisfying `IsLinearInFirstAxiom C.poly` yields an `SPCircuit K n`
computing `linearCoeff C.poly 0` (which agrees with `(eval (bitPoint a) f)⁻¹` on `{0, 1}^n`) with
no increase in product-depth and wire-size at most `C.inputCount * (n + 1) + C.wireSize + n`. -/
theorem exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K))
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms (Fin n) K).length) C.poly) :
    ∃ G : SPCircuit K n,
      G.polynomial = linearCoeff C.poly 0 ∧
      (∀ a : Fin n → Bool,
        MvPolynomial.eval (bitPoint a) G.polynomial = (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.productDepth ≤ C.productDepth ∧
      G.wireSize ≤ C.inputCount * (n + 1) + C.wireSize + n := by
  let sub : Fin C.inputCount → SPCircuit K n :=
    spFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar
  have hpoly : (SPCircuit.substCircuit sub C.circuit).polynomial = linearCoeff C.poly 0 := by
    rw [SPCircuit.polynomial_substCircuit, linearCoeff, SPCertificate.poly, aeval_rename]
    exact congrArg (fun g => aeval g C.circuit.polynomial) (funext fun i =>
      polynomial_spFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar i)
  refine ⟨SPCircuit.substCircuit sub C.circuit, hpoly, fun a => by
      rw [hpoly]; exact eval_linearCoeff_zero_bitPoint_eq_inv hlin href.2 a, ?_, ?_⟩
  · unfold SPCertificate.productDepth
    simpa only [add_zero] using SPCircuit.productDepth_substCircuit_le (B := 0) (fun i => by
      dsimp only [sub, spFirstOneSub]
      cases C.wireVar i with
      | inl _ => simp
      | inr _ => simp) C.circuit
  · unfold SPCertificate.wireSize
    refine (SPCircuit.wireSize_substCircuit_le sub C.circuit).trans ?_
    have hsub_ws : ∀ i : Fin C.inputCount, (sub i).wireSize ≤ n + 1 := fun i => by
      dsimp only [sub, spFirstOneSub]
      cases C.wireVar i with
      | inl _ => rw [SPCircuit.wireSize_input]; omega
      | inr _ => simp [SPCircuit.wireSize_const]
    have hsum : (∑ i : Fin C.inputCount, (sub i).wireSize) ≤ C.inputCount * (n + 1) :=
      (Finset.sum_le_sum fun i _ => hsub_ws i).trans (by simp)
    omega

/-- Budgeted functional lower-bound reduction for `RefutableInLinearSPWireSizeAndProductDepth`. -/
theorem exists_spCircuit_cubeInverse_of_refutableInLinearSP {K : Type*} [Field K] {n s Δ : ℕ}
    {f : MvPolynomial (Fin n) K}
    (h : RefutableInLinearSPWireSizeAndProductDepth (f :: boolAxioms (Fin n) K) s Δ) :
    ∃ G : SPCircuit K n,
      (∀ a : Fin n → Bool,
        MvPolynomial.eval (bitPoint a) G.polynomial = (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.productDepth ≤ Δ ∧
      G.wireSize ≤ s * (n + 1) + s + n := by
  obtain ⟨C, ⟨href, hlin⟩, hws, hpd⟩ := h
  obtain ⟨G, -, hinv, hGpd, hGws⟩ :=
    exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom href hlin.isLinearInFirstAxiom
  have hmul : C.inputCount * (n + 1) ≤ s * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (C.inputCount_le_wireSize.trans hws)
  exact ⟨G, hinv, hGpd.trans hpd, by omega⟩

end FunctionalMethodCircuits

/-! ### Section 5: Universal multiples method & constant-depth factor extraction -/

section MultiplesMethod

variable {V R : Type*}

/-- The **multiples polynomial** `1 - P(x, 0, G(x))` extracted from an arbitrary `IPS` refutation
polynomial `P` of `f :: G` [ForbesShpilkaTzameretWigderson2021]. -/
@[expose] noncomputable def multiplesPoly [CommRing R] (G : List (MvPolynomial V R))
    (P : MvPolynomial (V ⊕ Fin (G.length + 1)) R) : MvPolynomial V R :=
  1 - MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons 0 G.get)) P

private theorem dvd_aeval_cons_sub_zero [CommRing R] {k : ℕ} (f : MvPolynomial V R)
    (g : Fin k → MvPolynomial V R) (P : MvPolynomial (V ⊕ Fin (k + 1)) R) :
    f ∣ MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons f g)) P -
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons 0 g)) P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [aeval_C, sub_self, dvd_zero]
  | add p q ihp ihq =>
    have heq : aeval (Sum.elim X (Fin.cons f g)) (p + q) -
        aeval (Sum.elim X (Fin.cons 0 g)) (p + q) =
        (aeval (Sum.elim X (Fin.cons f g)) p - aeval (Sum.elim X (Fin.cons 0 g)) p) +
        (aeval (Sum.elim X (Fin.cons f g)) q - aeval (Sum.elim X (Fin.cons 0 g)) q) := by
      simp only [map_add]; ring
    rw [heq]
    exact dvd_add ihp ihq
  | mul_X p u ih =>
    have heq : aeval (Sum.elim X (Fin.cons f g)) (p * X u) -
        aeval (Sum.elim X (Fin.cons 0 g)) (p * X u) =
        (aeval (Sum.elim X (Fin.cons f g)) p - aeval (Sum.elim X (Fin.cons 0 g)) p) *
          Sum.elim X (Fin.cons f g) u +
        aeval (Sum.elim X (Fin.cons 0 g)) p *
          (Sum.elim X (Fin.cons f g) u - Sum.elim X (Fin.cons 0 g) u) := by
      simp only [map_mul, aeval_X]; ring
    rw [heq]
    refine dvd_add (dvd_mul_of_dvd_left ih _) ?_
    cases u with
    | inl _ => simp
    | inr i => exact Fin.cases (by simp) (fun _ => by simp) i

/-- **Universal multiples divisibility theorem** [ForbesShpilkaTzameretWigderson2021]: for **any**
polynomial `P` satisfying `substAxioms (f :: G) P = 1` (with no linearity or multilinearity
assumption), `f` formally divides `multiplesPoly G P` in `MvPolynomial V R`. -/
theorem dvd_multiplesPoly [CommRing R] {f : MvPolynomial V R} {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (f :: G).length) R} (h1 : substAxioms (f :: G) P = 1) :
    f ∣ multiplesPoly G P := by
  have hcons : (f :: G).get = Fin.cons f G.get := funext (Fin.cases rfl fun _ => rfl)
  have hdvd := dvd_aeval_cons_sub_zero f G.get P
  rw [← hcons] at hdvd
  change f ∣ substAxioms (f :: G) P - aeval (Sum.elim X (Fin.cons 0 G.get)) P at hdvd
  rwa [h1] at hdvd

/-- At every common zero `x` of `G`, if `substZero P = 0` then `multiplesPoly G P` evaluates to
`1`. -/
theorem eval_multiplesPoly_eq_one [CommRing R] {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (G.length + 1)) R} (h0 : substZero P = 0) {x : V → R}
    (hx : ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    MvPolynomial.eval x (multiplesPoly G P) = 1 := by
  rw [multiplesPoly, map_sub, map_one, eval_aeval_sum]
  have hpt :
      (Sum.elim x fun i =>
        MvPolynomial.eval x (Fin.cons (α := fun _ => MvPolynomial V R) 0 G.get i)) =
      Sum.elim x 0 := by
    ext u
    cases u with
    | inl _ => rfl
    | inr i =>
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa only [Sum.elim_inr, Fin.cons_succ, Pi.zero_apply] using hx _ (List.get_mem G j)
  rw [hpt, ← eval_substZero, h0, map_zero, sub_zero]

/-- Over a nontrivial commutative ring, if `G` admits a common zero and `substZero P = 0`, then
`multiplesPoly G P` is nonzero. -/
theorem multiplesPoly_ne_zero [CommRing R] [Nontrivial R] {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (G.length + 1)) R} (h0 : substZero P = 0)
    (hG : ∃ x : V → R, ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    multiplesPoly G P ≠ 0 := by
  obtain ⟨x, hx⟩ := hG
  intro hzero
  have h1 := eval_multiplesPoly_eq_one h0 hx
  rw [hzero, map_zero] at h1
  exact zero_ne_one h1

/-- For `G = boolAxioms V R`, `multiplesPoly (boolAxioms V R) P` evaluates to `1` on the entire
Boolean cube `{0, 1}^V` and is therefore nonzero over any nontrivial commutative ring. -/
theorem multiplesPoly_boolAxioms_ne_zero [CommRing R] [Nontrivial R] [Fintype V]
    {P : MvPolynomial (V ⊕ Fin ((boolAxioms V R).length + 1)) R} (h0 : substZero P = 0) :
    multiplesPoly (boolAxioms V R) P ≠ 0 :=
  multiplesPoly_ne_zero h0 ⟨bitPoint (fun _ : V => false), fun g hg => by
    obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hg
    exact eval_boolAxiom _ i⟩

private def boolAxiomSPCircuit {K : Type*} [Ring K] {n : ℕ} (v : Fin n) : SPCircuit K n :=
  SPCircuit.add ![1, -1] ![SPCircuit.mul ![SPCircuit.input v, SPCircuit.input v], SPCircuit.input v]

private theorem polynomial_boolAxiomSPCircuit {K : Type*} [CommRing K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).polynomial = boolAxiom v := by
  simp only [boolAxiomSPCircuit, SPCircuit.polynomial_add, SPCircuit.polynomial_mul,
    SPCircuit.polynomial_input, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul, map_neg, neg_mul, boolAxiom, sq]
  ring

private theorem productDepth_boolAxiomSPCircuit_le {K : Type*} [Ring K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).productDepth ≤ 1 := by
  refine SPCircuit.productDepth_add_le _ _ fun j => ?_
  fin_cases j
  · exact SPCircuit.productDepth_mul_le (Δ := 0) _ fun a => by fin_cases a <;> simp
  · simp

private theorem wireSize_boolAxiomSPCircuit_le {K : Type*} [Ring K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).wireSize ≤ 5 * n + 6 := by
  refine (SPCircuit.wireSize_add_le _ _).trans ?_
  have hmul : (SPCircuit.mul ![SPCircuit.input v, SPCircuit.input v] : SPCircuit K n).wireSize ≤
      3 * n + 3 := by
    refine (SPCircuit.wireSize_mul_le _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_input]
    omega
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    SPCircuit.wireSize_input]
  omega

/-- **Constant-depth `SPCircuit` multiples extraction** [ForbesShpilkaTzameretWigderson2021]:
any (possibly nonlinear!) constant-depth `SPCertificate` refutation `C` of
`f :: boolAxioms (Fin n) K` yields an `SPCircuit K n` computing the nonzero formal multiple
`multiplesPoly (boolAxioms (Fin n) K) C.poly` of `f`, at product-depth `≤ C.productDepth + 1` and
wire-size `≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4`. -/
theorem exists_spCircuit_multiple_of_spCertificate_refutation {K : Type*} [CommRing K]
    [Nontrivial K] {n : ℕ} {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K)) :
    ∃ M : SPCircuit K n,
      M.polynomial = multiplesPoly (boolAxioms (Fin n) K) C.poly ∧
      f ∣ M.polynomial ∧
      M.polynomial ≠ 0 ∧
      M.productDepth ≤ C.productDepth + 1 ∧
      M.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4 := by
  classical
  let boolVar (j : Fin (boolAxioms (Fin n) K).length) : Fin n :=
    (mem_boolAxioms.1 (List.get_mem (boolAxioms (Fin n) K) j)).choose
  have hboolVar (j : Fin (boolAxioms (Fin n) K).length) :
      boolAxiom (boolVar j) = (boolAxioms (Fin n) K).get j :=
    (mem_boolAxioms.1 (List.get_mem (boolAxioms (Fin n) K) j)).choose_spec
  let sub : Fin C.inputCount → SPCircuit K n := fun i =>
    match C.wireVar i with
    | .inl v => SPCircuit.input v
    | .inr j => Fin.cases (SPCircuit.const 0) (fun j' => boolAxiomSPCircuit (boolVar j')) j
  let S : SPCircuit K n := SPCircuit.substCircuit sub C.circuit
  let M : SPCircuit K n := SPCircuit.add ![1, -1] ![SPCircuit.const 1, S]
  have hsub_poly : (fun i => (sub i).polynomial) =
      Sum.elim X (Fin.cons 0 (boolAxioms (Fin n) K).get) ∘ C.wireVar := funext fun i => by
    dsimp only [sub, Function.comp_apply]
    cases C.wireVar i with
    | inl _ => simp
    | inr j =>
      exact Fin.cases (by simp)
        (fun j' => by simp only [Fin.cases_succ, Sum.elim_inr, Fin.cons_succ,
          polynomial_boolAxiomSPCircuit, hboolVar j']) j
  have hM_poly : M.polynomial = multiplesPoly (boolAxioms (Fin n) K) C.poly := by
    simp only [M, S, SPCircuit.polynomial_add, SPCircuit.polynomial_const,
      SPCircuit.polynomial_substCircuit, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul, map_neg, neg_mul,
      multiplesPoly, SPCertificate.poly, aeval_rename, hsub_poly]
    ring
  have hsub_pd (i : Fin C.inputCount) : (sub i).productDepth ≤ 1 := by
    dsimp only [sub]
    cases C.wireVar i with
    | inl _ => simp
    | inr j => exact Fin.cases (by simp) (fun _ => productDepth_boolAxiomSPCircuit_le _) j
  have hM_pd : M.productDepth ≤ C.productDepth + 1 :=
    SPCircuit.productDepth_add_le _ _ fun a => by
      fin_cases a
      · simp
      · exact SPCircuit.productDepth_substCircuit_le hsub_pd C.circuit
  have hsub_ws (i : Fin C.inputCount) : (sub i).wireSize ≤ 5 * n + 6 := by
    dsimp only [sub]
    cases C.wireVar i with
    | inl _ => rw [SPCircuit.wireSize_input]; omega
    | inr j =>
      exact Fin.cases (by simp only [Fin.cases_zero, SPCircuit.wireSize_const]; omega)
        (fun _ => wireSize_boolAxiomSPCircuit_le _) j
  have hS_ws : S.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + n := by
    refine (SPCircuit.wireSize_substCircuit_le sub C.circuit).trans ?_
    have hsum : (∑ i : Fin C.inputCount, (sub i).wireSize) ≤ C.inputCount * (5 * n + 6) :=
      (Finset.sum_le_card_nsmul _ _ _ fun i _ => hsub_ws i).trans (by simp)
    unfold SPCertificate.wireSize; omega
  have hM_ws : M.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4 := by
    refine (SPCircuit.wireSize_add_le _ _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_const]
    omega
  exact ⟨M, hM_poly, hM_poly ▸ dvd_multiplesPoly href.2,
    hM_poly ▸ multiplesPoly_boolAxioms_ne_zero href.1, hM_pd, hM_ws⟩

/-- **Constant-depth `SPCircuit`-`IPS` factor extraction** [ForbesShpilkaTzameretWigderson2021],
[BeheraHansenLimayeSrinivasan2026]: over any field `K` of zero or large characteristic
(`CharZeroOrGt K ((D + 2) ^ 5)`, where `D = W ^ (C.productDepth + 1)` bounds the formal degree of
the extracted multiple and `W = C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4`), **any**
(possibly nonlinear) `SPCertificate` refutation `C` of `f :: boolAxioms (Fin n) K` yields an
`SPCircuit K n` computing `f` itself with product-depth at most `C.productDepth + 9` and
wire-size at most `factorClosureCircuitCost D n * W`. -/
theorem exists_spCircuit_of_spCertificate_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K))
    (hchar : CharZeroOrGt K
      (((C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4) ^ (C.productDepth + 1) + 2) ^ 5)) :
    let W := C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4
    let D := W ^ (C.productDepth + 1)
    ∃ G : SPCircuit K n,
      G.polynomial = f ∧
      G.productDepth ≤ C.productDepth + 9 ∧
      G.wireSize ≤ factorClosureCircuitCost D n * W := by
  intro W D
  obtain ⟨M, -, hdvd, hne, hpd, hws⟩ := exists_spCircuit_multiple_of_spCertificate_refutation href
  have hdeg : M.polynomial.totalDegree ≤ D := by
    refine (SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth M).trans ?_
    exact (Nat.pow_le_pow_left hws _).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ W) hpd)
  obtain ⟨G, hGpoly, hGpd, -, hGws⟩ := exists_spCircuit_of_dvd hchar M hne hdeg hdvd
  exact ⟨G, hGpoly, by omega, hGws.trans (Nat.mul_le_mul_left _ hws)⟩

/-- Budgeted constant-depth `SPCircuit`-`IPS` factor extraction for
`RefutableInSPWireSizeAndProductDepth`. -/
theorem exists_spCircuit_of_refutableInSPWireSizeAndProductDepth {K : Type*} [Field K]
    {n s Δ : ℕ} {f : MvPolynomial (Fin n) K}
    (h : RefutableInSPWireSizeAndProductDepth (f :: boolAxioms (Fin n) K) s Δ)
    (hchar : CharZeroOrGt K (((s * (5 * n + 6) + s + 3 * n + 4) ^ (Δ + 1) + 2) ^ 5)) :
    let W := s * (5 * n + 6) + s + 3 * n + 4
    let D := W ^ (Δ + 1)
    ∃ G : SPCircuit K n,
      G.polynomial = f ∧
      G.productDepth ≤ Δ + 9 ∧
      G.wireSize ≤ factorClosureCircuitCost D n * W := by
  intro W D
  obtain ⟨C, href, hws, hpd⟩ := h
  have hW : C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4 ≤ W := by
    have hmul := Nat.mul_le_mul_right (5 * n + 6) (C.inputCount_le_wireSize.trans hws)
    dsimp only [W]; omega
  have hD : (C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4) ^ (C.productDepth + 1) ≤ D :=
    (Nat.pow_le_pow_left hW _).trans (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hpd))
  have hcharC := hchar.mono (Nat.pow_le_pow_left (Nat.add_le_add_right hD 2) 5)
  obtain ⟨G, hGpoly, hGpd, hGws⟩ := exists_spCircuit_of_spCertificate_refutation href hcharC
  have hfc : factorClosureCircuitCost
      ((C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4) ^ (C.productDepth + 1)) n ≤
      factorClosureCircuitCost D n :=
    Nat.pow_le_pow_left (by omega) 94
  exact ⟨G, hGpoly, hGpd.trans (by omega), hGws.trans (Nat.mul_le_mul hfc hW)⟩

end MultiplesMethod

/-! ### Section 6: Small-image cube inverses -/

section SmallImage

variable {V K : Type*}

/-- **Small-image univariate cube inverse** [BeheraHansenLimayeSrinivasan2026]: over a field `K`,
if the Boolean-cube image of `f : MvPolynomial V K` lies in a finite set `S : Finset K` with
`0 ∉ S`, then Lagrange interpolation on `S` produces a univariate polynomial `L : Polynomial K`
of degree `< #S` such that `Polynomial.aeval f L` is a multiplicative inverse of `f` on the
entire Boolean cube `{0, 1}^V`. -/
theorem exists_univariate_cubeInverse_of_image_subset [Field K]
    {S : Finset K} (h0 : (0 : K) ∉ S) {f : MvPolynomial V K}
    (him : ∀ a : V → Bool, MvPolynomial.eval (bitPoint a) f ∈ S) :
    ∃ L : Polynomial K,
      L.natDegree < S.card ∧
      (∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) f * MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
          1) ∧
      ∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
          (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  classical
  have hS : S.Nonempty := ⟨_, him fun _ => false⟩
  let L : Polynomial K := Lagrange.interpolate S id (fun α : K => α⁻¹)
  have hev_L (a : V → Bool) :
      MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
        (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
    have hcomp : MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
        L.eval (MvPolynomial.eval (bitPoint a) f) := by
      have hring : (MvPolynomial.eval (bitPoint a)).comp
          (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial V K)) f) =
          Polynomial.evalRingHom (MvPolynomial.eval (bitPoint a) f) := by
        ext <;> simp
      exact congrArg (fun h => h L) hring
    rw [hcomp]
    exact Lagrange.eval_interpolate_at_node (fun α : K => α⁻¹) (Set.injOn_id _) (him a)
  refine ⟨L, ?_, fun a => ?_, hev_L⟩
  · have hdeg := Lagrange.degree_interpolate_lt (s := S) (fun α : K => α⁻¹) (Set.injOn_id _)
    by_cases hL : L = 0
    · rw [hL, Polynomial.natDegree_zero]
      exact hS.card_pos
    · rw [Polynomial.degree_eq_natDegree hL] at hdeg
      exact WithBot.coe_lt_coe.1 hdeg
  · rw [hev_L a]
    exact mul_inv_cancel₀ fun hz => h0 (hz ▸ him a)

/-- **Self-inverse `{0, 1}`-to-`{-1, 1}` transform** [BeheraHansenLimayeSrinivasan2026]: over any
field `K`, if `g` takes only values `0` and `1` on `{0, 1}^V`, then `2 * g - 1` never vanishes on
`{0, 1}^V` and is its own inverse on `{0, 1}^V`; when `g` is multilinear, the unique multilinear
cube inverse of `2 * g - 1` is `2 * g - 1` itself. -/
theorem two_mul_sub_one_cubeInverse [Field K] [Fintype V] [DecidableEq V]
    {g : MvPolynomial V K}
    (hg : ∀ a : V → Bool,
      MvPolynomial.eval (bitPoint a) g = 0 ∨ MvPolynomial.eval (bitPoint a) g = 1) :
    (∀ a : V → Bool, MvPolynomial.eval (bitPoint a) (2 * g - 1) ≠ 0) ∧
    (∀ a : V → Bool,
      (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹ =
        MvPolynomial.eval (bitPoint a) (2 * g - 1)) ∧
    (g ∈ MvPolynomial.restrictDegree V K 1 →
      multilinearExtension
        (fun a : V → Bool => (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹) = 2 * g - 1) := by
  have hsq (a : V → Bool) :
      MvPolynomial.eval (bitPoint a) (2 * g - 1) * MvPolynomial.eval (bitPoint a) (2 * g - 1) =
        1 := by
    simp only [map_sub, map_mul, map_ofNat, map_one]
    rcases hg a with ha | ha <;> rw [ha] <;> ring
  have hne (a : V → Bool) : MvPolynomial.eval (bitPoint a) (2 * g - 1) ≠ 0 := fun hz => by
    have h := hsq a
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hinv (a : V → Bool) :
      (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹ =
        MvPolynomial.eval (bitPoint a) (2 * g - 1) :=
    (eq_inv_of_mul_eq_one_right (hsq a)).symm
  refine ⟨hne, hinv, fun hml => ?_⟩
  have h2g : (2 * g : MvPolynomial V K) ∈ MvPolynomial.restrictDegree V K 1 := by
    rw [two_mul]
    exact add_mem hml hml
  have h1 : (1 : MvPolynomial V K) ∈ MvPolynomial.restrictDegree V K 1 := by
    simpa only [map_one] using MvPolynomial.C_mem_restrictDegree (σ := V) 1 (1 : K)
  have hext := eq_multilinearExtension_of_mem_restrictDegree (sub_mem h2g h1)
  conv_rhs => rw [hext]
  exact congrArg multilinearExtension (funext hinv)

end SmallImage

end Cslib.Logic.PL.IPS
