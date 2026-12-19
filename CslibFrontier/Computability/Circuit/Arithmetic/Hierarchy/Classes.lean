/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Labelled
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Valiant's arithmetic complexity classes `VF ⊆ VBP ⊆ VP ⊂ VNP`

This module defines Valiant's classes `VF` (polynomially bounded arithmetic formulas) and `VBP`
(polynomially bounded affine algebraic branching programs) directly on the canonical
`CslibFrontier` models:

* `VF K` uses `Cslib.Circuits.Formula (arithSignature K) n` and `Formula.arithPoly`
  (from `CslibFrontier.Computability.Circuit.Arithmetic.Formula`) on canonical
  `Cslib.Circuits.Arithmetic.PolynomialFamily K`.
* `VBP K` uses `Cslib.BranchingPrograms.LabelledBP` with affine-linear edge labels
  (`AffineLabel K n`, `AffineABP K n m`) on canonical `PolynomialFamily K`.
* `VP K` and `VNP K` are the canonical classes from
  `CslibFrontier.Computability.Circuit.Arithmetic.{VP,VNP}`.

Over every commutative semiring `K`, series-parallel compilation proves `VF K ⊆ VBP K`
(`VF_subset_VBP`) and simultaneous circuit synthesis (`Cslib.Circuits.Synthesis`) proves
`VBP K ⊆ VP K` (`VBP_subset_VP`), giving `VF K ⊆ VBP K ∧ VBP K ⊆ VP K ∧ VP K ⊆ VNP K`
(`valiant_inclusions`). Over every field `F`, combining these inclusions with the unconditional
separation `Cslib.Circuits.Arithmetic.VP_ssubset_VNP` gives
`VF F ⊆ VBP F ∧ VBP F ⊆ VP F ∧ VP F ⊂ VNP F` (`valiant_hierarchy_with_VP_ssubset_VNP`).

## Main definitions

* `Cslib.Circuits.Arithmetic.Hierarchy.VF`: polynomial-size arithmetic formula families.
* `Cslib.Circuits.Arithmetic.Hierarchy.AffineLabel`, `AffineABP`, `VBP`: affine algebraic
  branching programs on `Cslib.BranchingPrograms.LabelledBP` and the class `VBP`.

## Main results

* `Cslib.Circuits.Arithmetic.Hierarchy.Formula.exists_affineABP`, `VF_subset_VBP`:
  series-parallel compilation from arithmetic formulas to affine ABPs (`VF K ⊆ VBP K`).
* `Cslib.Circuits.Arithmetic.Hierarchy.AffineABP.exists_circuit`, `VBP_subset_VP`:
  simultaneous synthesis simulation of affine ABPs by arithmetic circuits (`VBP K ⊆ VP K`).
* `Cslib.Circuits.Arithmetic.Hierarchy.valiant_inclusions`:
  unconditional chain `VF K ⊆ VBP K ∧ VBP K ⊆ VP K ∧ VP K ⊆ VNP K` over every commutative semiring.
* `Cslib.Circuits.Arithmetic.Hierarchy.valiant_hierarchy_with_VP_ssubset_VNP`:
  unconditional chain `VF F ⊆ VBP F ∧ VBP F ⊆ VP F ∧ VP F ⊂ VNP F` over every field.
* `Cslib.Circuits.Arithmetic.Hierarchy.valiant_strict_inclusions_of_witnesses`:
  lifting `VBP \ VF` and `VP \ VBP` witnesses to the full strict chain
  `VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F`.

## References

* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy],
  source revision `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Hierarchy.{Models,Classes,
  FormulaToABP,ABPCircuit,Inclusions,ValiantSeparation}`)
* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic.Hierarchy

open Cslib.Circuits Cslib.BranchingPrograms MvPolynomial
open scoped BigOperators

universe u v

/-! ### Arithmetic formulas and the class `VF` -/

section Formulas

variable {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] {n m : ℕ}

/-- Mapping scalar constants of an arithmetic formula along a ring homomorphism `f : K →+* L` via
`Formula.mapOp (ArithOp.map f)` commutes with `Formula.arithPoly`. -/
@[simp, scoped grind =] theorem arithPoly_mapOp_ringHom (f : K →+* L)
    (F : Formula (arithSignature K) n) :
    (F.mapOp (ArithOp.map f)).arithPoly = MvPolynomial.map f F.arithPoly := by
  induction F with
  | input i => simp [Formula.arithPoly]
  | gate op args ih =>
    cases op with
    | add =>
      simp only [Formula.mapOp_gate, ArithOp.map, Formula.arithPoly_add, map_add]
      exact congrArg₂ (· + ·) (ih 0) (ih 1)
    | mul =>
      simp only [Formula.mapOp_gate, ArithOp.map, Formula.arithPoly_mul, map_mul]
      exact congrArg₂ (· * ·) (ih 0) (ih 1)
    | const c =>
      simp only [Formula.mapOp_gate, Formula.arithPoly_const, MvPolynomial.map_C]
      rfl

/-- Valiant's class `VF` over `K`: p-families computed formally by polynomial-size arithmetic
formulas over `Cslib.Circuits.arithSignature K`. -/
@[expose] def VF (K : Type u) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧ ∃ F : ∀ n, Formula (arithSignature K) (f.vars n),
    PolynomiallyBounded (fun n => (F n).size) ∧ ∀ n, (F n).arithPoly = f.poly n}

/-- Every family in `VF` is a p-family. -/
theorem VF.isPFamily {f : PolynomialFamily K} (hf : f ∈ VF K) : f.IsPFamily :=
  hf.1

/-- `VF` is closed under p-projections when the target variable count is polynomially bounded. -/
theorem VF.of_isPProjection {f g : PolynomialFamily K} (hg : g ∈ VF K)
    (hfg : f.IsPProjection g) (hvars : PolynomiallyBounded f.vars) : f ∈ VF K := by
  obtain ⟨⟨_, hgdeg⟩, G, hGsize, hGpoly⟩ := hg
  obtain ⟨t, ht, hproj⟩ := hfg
  choose ρ hρ using hproj
  let sub (n : ℕ) (i : Fin (g.vars (t n))) : Formula (arithSignature K) (f.vars n) :=
    Sum.elim Formula.input (fun a => Formula.gate (.const a) Fin.elim0) (ρ n i)
  have hsub_size (n : ℕ) (i : Fin (g.vars (t n))) : (sub n i).size ≤ 1 := by
    cases h : ρ n i <;> simp [sub, h]
  have hbind_poly (n : ℕ) (F : Formula (arithSignature K) (g.vars (t n))) :
      (F.bind (sub n)).arithPoly = projection (ρ n) F.arithPoly := by
    induction F with
    | input i =>
      cases h : ρ n i <;> simp [sub, h, Formula.arithPoly]
    | gate op args ih =>
      cases op with
      | add =>
        simp only [Formula.gate_bind, Formula.arithPoly, Formula.eval_gate,
          arithInterpretationWith_add, map_add]
        exact congrArg₂ (· + ·) (ih 0) (ih 1)
      | mul =>
        simp only [Formula.gate_bind, Formula.arithPoly, Formula.eval_gate,
          arithInterpretationWith_mul, map_mul]
        exact congrArg₂ (· * ·) (ih 0) (ih 1)
      | const c =>
        simp [Formula.arithPoly]
  refine ⟨⟨hvars, (hgdeg.comp ht).mono_of_le fun n => hρ n ▸ totalDegree_projection_le _ _⟩,
    fun n => (G (t n)).bind (sub n), ?_, fun n => ?_⟩
  · have hbound : PolynomiallyBounded (fun n => (G (t n)).size + ((G (t n)).size + 1)) := by
      have h1 : PolynomiallyBounded (fun n => (G (t n)).size) := hGsize.comp ht
      fun_prop
    refine hbound.mono_of_le fun n => ?_
    dsimp only
    have h1 : ((G (t n)).bind (sub n)).size ≤ (G (t n)).size + (G (t n)).leafSize := by
      simpa using Formula.size_bind_le (hsub_size n) (G (t n))
    have h2 : (G (t n)).leafSize ≤ (G (t n)).size + 1 := by
      simpa using Formula.leafSize_le (r := 2) (fun op => by cases op <;> simp)
        (G (t n))
    omega
  · rw [hbind_poly, hGpoly, hρ]

end Formulas

/-! ### Affine algebraic branching programs and the class `VBP` -/

section AffineABP

/-- An affine-linear edge label `const + ∑ i, coeff i * X i` on `n` variables over `K`. -/
structure AffineLabel (K : Type u) (n : ℕ) where
  /-- Constant term of the affine form. -/
  const : K
  /-- Linear coefficients for the `n` variables. -/
  coeff : Fin n → K

namespace AffineLabel

variable {K : Type u} {L : Type v} {n m : ℕ}

/-- Formal polynomial `C const + ∑ i, C (coeff i) * X i` of an affine edge label. -/
@[expose] noncomputable def polynomial [CommSemiring K] (l : AffineLabel K n) :
    MvPolynomial (Fin n) K :=
  C l.const + ∑ i, C (l.coeff i) * X i

/-- Evaluate an affine edge label at a vector `x` in any commutative `K`-algebra. -/
@[expose] def eval [CommSemiring K] {R : Type*} [CommSemiring R] [Algebra K R]
    (x : Fin n → R) (l : AffineLabel K n) : R :=
  algebraMap K R l.const + ∑ i, algebraMap K R (l.coeff i) * x i

/-- Evaluating `l.polynomial` at `x` agrees with `l.eval x`. -/
@[simp, scoped grind =] theorem aeval_polynomial [CommSemiring K] {R : Type*} [CommSemiring R]
    [Algebra K R] (x : Fin n → R) (l : AffineLabel K n) :
    aeval x l.polynomial = l.eval x := by
  simp [polynomial, eval]

/-- Evaluating `l` at the formal variables `X` yields `l.polynomial`. -/
@[simp, scoped grind =] theorem eval_X [CommSemiring K] (l : AffineLabel K n) :
    l.eval (X : Fin n → MvPolynomial (Fin n) K) = l.polynomial := by
  simp [eval, polynomial, algebraMap_eq]

/-- Constant scalar affine label `c`. -/
@[expose] def ofScalar [Zero K] (c : K) : AffineLabel K n :=
  ⟨c, fun _ => 0⟩

/-- Single-variable affine label `X j`. -/
@[expose] def ofVar [Zero K] [One K] (j : Fin n) : AffineLabel K n :=
  ⟨0, fun i => if i = j then 1 else 0⟩

/-- Map the scalar coefficients of an affine label along a ring homomorphism `f : K →+* L`. -/
@[expose] def map [CommSemiring K] [CommSemiring L] (f : K →+* L) (l : AffineLabel K n) :
    AffineLabel L n :=
  ⟨f l.const, fun i => f (l.coeff i)⟩

/-- The polynomial of a scalar label is `C c`. -/
@[simp, scoped grind =] theorem polynomial_ofScalar [CommSemiring K] (c : K) :
    (ofScalar (n := n) c).polynomial = C c := by
  simp [polynomial, ofScalar]

/-- The polynomial of a variable label is `X j`. -/
@[simp, scoped grind =] theorem polynomial_ofVar [CommSemiring K] (j : Fin n) :
    (ofVar (K := K) j).polynomial = X j := by
  simp [polynomial, ofVar, apply_ite, ite_mul]

/-- Mapping coefficients along `f` commutes with `AffineLabel.polynomial`. -/
@[simp, scoped grind =] theorem polynomial_map [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (l : AffineLabel K n) :
    (l.map f).polynomial = MvPolynomial.map f l.polynomial := by
  simp [polynomial, map]

end AffineLabel

/-- An *affine algebraic branching program* over `K` on `n` variables with `m` vertices in
topological order: a `Cslib.BranchingPrograms.LabelledBP` with `AffineLabel K n` edge labels. -/
abbrev AffineABP (K : Type u) (n m : ℕ) : Type u :=
  LabelledBP (AffineLabel K n) m

namespace AffineABP

variable {K : Type u} {L : Type v} {n k m : ℕ}

/-- Total size of an affine ABP: vertices plus edges. -/
@[expose] def size (P : AffineABP K n m) : ℕ :=
  m + P.edgeCount

/-- Formal polynomial computed by an affine ABP: the path sum from its source to its target. -/
@[expose] noncomputable def polynomial [CommSemiring K] (P : AffineABP K n m) :
    MvPolynomial (Fin n) K :=
  P.value AffineLabel.polynomial

/-- Map all scalar coefficients of an affine ABP along a ring homomorphism `f : K →+* L`. -/
@[expose] def map [CommSemiring K] [CommSemiring L] (f : K →+* L) :
    {m : ℕ} → AffineABP K n m → AffineABP L n m
  | _, .target => .target
  | _, .node P edges => .node (map f P) (edges.map fun e => (e.1.map f, e.2))

/-- Mapping scalar coefficients preserves the edge count. -/
@[simp, scoped grind =] theorem edgeCount_map [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (P : AffineABP K n m) : (map f P).edgeCount = P.edgeCount := by
  induction P with
  | target => rfl
  | node P edges ih => simp [map, LabelledBP.edgeCount, ih]

/-- Mapping scalar coefficients preserves total ABP size. -/
@[simp, scoped grind =] theorem size_map [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (P : AffineABP K n m) : (map f P).size = P.size := by
  simp [size]

/-- Mapping scalar coefficients commutes with node path sums. -/
@[simp, scoped grind =] theorem sums_map [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (P : AffineABP K n m) (v : Fin m) :
    (map f P).sums AffineLabel.polynomial v =
      MvPolynomial.map f (P.sums AffineLabel.polynomial v) := by
  induction P with
  | target => simp [map]
  | node P edges ih =>
    induction v using Fin.lastCases with
    | last =>
      simp only [map, LabelledBP.sums_node_last, List.map_map, map_list_sum]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp [ih]
    | cast v =>
      simp [map, ih]

/-- Mapping scalar coefficients commutes with the computed polynomial. -/
@[simp, scoped grind =] theorem polynomial_map [CommSemiring K] [CommSemiring L] (f : K →+* L)
    (P : AffineABP K n m) :
    (map f P).polynomial = MvPolynomial.map f P.polynomial := by
  cases P with
  | target => simp [polynomial, map, LabelledBP.value, LabelledBP.source]
  | node P edges =>
    simpa [polynomial, LabelledBP.value, LabelledBP.source, map] using
      sums_map f (.node P edges) (Fin.last _)

/-- Appending a layer of `b` new nodes via `LabelledBP.addLayer`, each with `a` incoming affine
edges from `prev`, adds at most `b * (a + 1)` to total ABP size. -/
theorem exists_layer [CommSemiring K] {a b : ℕ} (P : AffineABP K n m)
    (prev : Fin a → Fin m) (edges : Fin a → Fin b → AffineLabel K n) :
    ∃ (m' : ℕ) (Q : AffineABP K n m') (out : Fin b → Fin m'),
      (∀ j, Q.sums AffineLabel.polynomial (out j) =
        ∑ i, P.sums AffineLabel.polynomial (prev i) * (edges i j).polynomial) ∧
      Q.size ≤ P.size + b * (a + 1) := by
  let layer : Fin b → List (AffineLabel K n × Fin m) :=
    fun j => List.ofFn fun i => (edges i j, prev i)
  refine ⟨m + b, P.addLayer layer, Fin.natAdd m, fun j => ?_, ?_⟩
  · simp only [LabelledBP.sums_addLayer_natAdd, layer, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, mul_comm]
  · have hlen : (P.addLayer layer).edgeCount ≤ P.edgeCount + b * a :=
      P.edgeCount_addLayer_le layer fun _ => by simp [layer]
    change m + b + (P.addLayer layer).edgeCount ≤ m + P.edgeCount + b * (a + 1)
    rw [Nat.mul_succ]
    omega

end AffineABP

/-- Valiant's class `VBP` over `K`: p-families computed formally by polynomial-size affine
algebraic branching programs (`AffineABP`). -/
@[expose] def VBP (K : Type u) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧ ∃ (m : ℕ → ℕ) (P : ∀ n, AffineABP K (f.vars n) (m n)),
    PolynomiallyBounded (fun n => (P n).size) ∧ ∀ n, (P n).polynomial = f.poly n}

/-- Every family in `VBP` is a p-family. -/
theorem VBP.isPFamily {K : Type u} [CommSemiring K] {f : PolynomialFamily K} (hf : f ∈ VBP K) :
    f.IsPFamily :=
  hf.1

end AffineABP

/-! ### Series-parallel compilation `VF ⊆ VBP` -/

section FormulaToABP

variable {K : Type u} [CommSemiring K] {n : ℕ}

private def CanExtendABP (p : MvPolynomial (Fin n) K) (budget : ℕ) : Prop :=
  ∀ (m : ℕ) (P : AffineABP K n m) (v : Fin m),
    ∃ (m' : ℕ) (h : m ≤ m') (Q : AffineABP K n m') (sink : Fin m'),
      (∀ i : Fin m, Q.sums AffineLabel.polynomial (i.castLE h) =
        P.sums AffineLabel.polynomial i) ∧
      Q.sums AffineLabel.polynomial sink = P.sums AffineLabel.polynomial v * p ∧
      Q.size ≤ P.size + budget

private theorem CanExtendABP.mono {p : MvPolynomial (Fin n) K} {b c : ℕ}
    (h : CanExtendABP p b) (hbc : b ≤ c) : CanExtendABP p c := by
  intro m P v
  obtain ⟨m', le, Q, sink, hkeep, hval, hsize⟩ := h m P v
  exact ⟨m', le, Q, sink, hkeep, hval, by omega⟩

private theorem extendABP_label (l : AffineLabel K n) : CanExtendABP l.polynomial 2 := by
  intro m P v
  refine ⟨m + 1, Nat.le_succ _, P.node [(l, v)], Fin.last m,
    fun i => LabelledBP.sums_node_castSucc _ P [(l, v)] i, ?_, ?_⟩
  · simp [mul_comm]
  · change m + 1 + (P.edgeCount + 1) ≤ m + P.edgeCount + 2
    omega

private theorem extendABP_add {p q : MvPolynomial (Fin n) K} {b c : ℕ}
    (hp : CanExtendABP p b) (hq : CanExtendABP q c) : CanExtendABP (p + q) (b + c + 3) := by
  intro m P v
  obtain ⟨m₁, h₁, Q₁, l, keep₁, val₁, size₁⟩ := hp m P v
  obtain ⟨m₂, h₂, Q₂, r, keep₂, val₂, size₂⟩ := hq m₁ Q₁ (v.castLE h₁)
  let edges : List (AffineLabel K n × Fin m₂) :=
    [(AffineLabel.ofScalar 1, l.castLE h₂), (AffineLabel.ofScalar 1, r)]
  refine ⟨m₂ + 1, (h₁.trans h₂).trans (Nat.le_succ _), Q₂.node edges, Fin.last m₂, ?_, ?_, ?_⟩
  · intro i
    exact (LabelledBP.sums_node_castSucc _ Q₂ edges ((i.castLE h₁).castLE h₂)).trans
      ((keep₂ (i.castLE h₁)).trans (keep₁ i))
  · simp only [LabelledBP.sums_node_last, edges, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, AffineLabel.polynomial_ofScalar, map_one, one_mul, add_zero, keep₂, val₁,
      val₂, keep₁, mul_add]
  · change m₂ + 1 + (Q₂.edgeCount + 2) ≤ m + P.edgeCount + (b + c + 3)
    unfold AffineABP.size at size₁ size₂
    omega

private theorem extendABP_mul {p q : MvPolynomial (Fin n) K} {b c : ℕ}
    (hp : CanExtendABP p b) (hq : CanExtendABP q c) : CanExtendABP (p * q) (b + c) := by
  intro m P v
  obtain ⟨m₁, h₁, Q₁, l, keep₁, val₁, size₁⟩ := hp m P v
  obtain ⟨m₂, h₂, Q₂, r, keep₂, val₂, size₂⟩ := hq m₁ Q₁ l
  refine ⟨m₂, h₁.trans h₂, Q₂, r, fun i => (keep₂ (i.castLE h₁)).trans (keep₁ i), ?_, ?_⟩
  · rw [val₂, val₁, mul_assoc]
  · unfold AffineABP.size at size₁ size₂ ⊢
    omega

private theorem extendABP_formula (F : Formula (arithSignature K) n) :
    CanExtendABP F.arithPoly (5 * F.size + 2) := by
  induction F with
  | input i =>
    have h := extendABP_label (AffineLabel.ofVar (K := K) i)
    simpa only [Formula.arithPoly, Formula.eval_input, Formula.size_input,
      AffineLabel.polynomial_ofVar, Nat.mul_zero, Nat.zero_add] using h
  | gate op args ih =>
    cases op with
    | const c =>
      have h := CanExtendABP.mono (extendABP_label (AffineLabel.ofScalar (n := n) c))
        (Nat.le_add_left 2 (5 * (Formula.gate (σ := arithSignature K) (.const c) args).size))
      simpa only [Formula.arithPoly, Formula.eval_gate, arithInterpretationWith_const,
        AffineLabel.polynomial_ofScalar] using h
    | add =>
      have hsz : (Formula.gate (σ := arithSignature K) .add args).size =
          (args 0).size + (args 1).size + 1 := by
        simp only [Formula.size_gate, arithSignature, Fin.sum_univ_two]
      have hjoin := CanExtendABP.mono (extendABP_add (ih 0) (ih 1))
        (show 5 * (args 0).size + 2 + (5 * (args 1).size + 2) + 3 ≤
          5 * (Formula.gate (σ := arithSignature K) .add args).size + 2 by omega)
      simpa only [Formula.arithPoly, Formula.eval_gate, arithInterpretationWith_add] using hjoin
    | mul =>
      have hsz : (Formula.gate (σ := arithSignature K) .mul args).size =
          (args 0).size + (args 1).size + 1 := by
        simp only [Formula.size_gate, arithSignature, Fin.sum_univ_two]
      have hjoin := CanExtendABP.mono (extendABP_mul (ih 0) (ih 1))
        (show 5 * (args 0).size + 2 + (5 * (args 1).size + 2) ≤
          5 * (Formula.gate (σ := arithSignature K) .mul args).size + 2 by omega)
      simpa only [Formula.arithPoly, Formula.eval_gate, arithInterpretationWith_mul] using hjoin

/-- Every arithmetic formula `F` over `K` compiles to an `AffineABP` of size at most
`5 * F.size + 5` computing `F.arithPoly`. -/
theorem Formula.exists_affineABP (F : Formula (arithSignature K) n) :
    ∃ (m : ℕ) (P : AffineABP K n m), P.polynomial = F.arithPoly ∧ P.size ≤ 5 * F.size + 5 := by
  obtain ⟨m, _, Q, sink, _, hval, hsize⟩ :=
    extendABP_formula F 1 (LabelledBP.target : AffineABP K n 1) 0
  refine ⟨m + 1, Q.node [(AffineLabel.ofScalar 1, sink)], ?_, ?_⟩
  · simp only [AffineABP.polynomial, LabelledBP.value, LabelledBP.source,
      LabelledBP.sums_node_last, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      AffineLabel.polynomial_ofScalar, map_one, one_mul, add_zero, hval, LabelledBP.sums_target]
  · change m + 1 + (Q.edgeCount + 1) ≤ _
    change m + Q.edgeCount ≤ 1 + 0 + (5 * F.size + 2) at hsize
    omega

/-- **Formula-to-ABP inclusion (`VF ⊆ VBP`)**: over every commutative semiring `K`, polynomial-size
arithmetic formulas can be simulated by polynomial-size affine algebraic branching programs. -/
theorem VF_subset_VBP : VF K ⊆ VBP K := by
  intro f ⟨hpf, F, hFsize, hFpoly⟩
  choose m P hPpoly hPsize using fun n => Formula.exists_affineABP (F n)
  refine ⟨hpf, m, P, ?_, fun n => (hPpoly n).trans (hFpoly n)⟩
  exact (show PolynomiallyBounded (fun n => 5 * (F n).size + 5) by fun_prop).mono_of_le hPsize

end FormulaToABP

/-! ### Simultaneous circuit synthesis `VBP ⊆ VP` -/

section ABPToCircuit

variable {K : Type u} [CommSemiring K] {n : ℕ}

private theorem synthesis_affineLabel
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hin : inputs n ⊆ s) (hzero : (fun _ => (0 : MvPolynomial (Fin n) K)) ∈ s)
    (l : AffineLabel K n) :
    Synthesis (arithInterpretationWith K C) s {fun x => l.eval x} (3 * n + 2) := by
  have hsum : Synthesis (arithInterpretationWith K C) s
      {fun x => ∑ i : Fin n, C (l.coeff i) * x i} (3 * n) := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Synthesis.arith_sum Finset.univ (fun i x => C (l.coeff i) * x i) (fun _ => 2) hzero
        fun i _ => ((Synthesis.arith_const (l.coeff i)).combine (Synthesis.of_mem (hin ⟨i, rfl⟩))
          (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
  have hfull := (Synthesis.arith_const l.const).combine hsum
    (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  refine hfull.mono Set.Subset.rfl ?_ (by omega)
  simp only [Set.singleton_subset_iff, Set.mem_singleton_iff]
  funext x
  simp [AffineLabel.eval, algebraMap_eq]

private theorem synthesis_affineABP_aux {m : ℕ} (P : AffineABP K n m) :
    Synthesis (arithInterpretationWith K C)
      (inputs n ∪ {fun _ => (0 : MvPolynomial (Fin n) K), fun _ => 1})
      (Set.range fun v x => P.sums (AffineLabel.eval x) v)
      (P.edgeCount * (3 * n + 4)) := by
  induction P with
  | target =>
    simp only [LabelledBP.edgeCount, Nat.zero_mul]
    exact Synthesis.of_subset fun _ ⟨_, h⟩ =>
      h ▸ Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)
  | @node m P edges ih =>
    let S₀ : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
      inputs n ∪ {fun _ => 0, fun _ => 1}
    let prevSet := Set.range fun (v : Fin m) (x : Fin n → MvPolynomial (Fin n) K) =>
      P.sums (AffineLabel.eval x) v
    have hstep : Synthesis (arithInterpretationWith K C) (S₀ ∪ prevSet)
        {fun x => (edges.map fun e => e.1.eval x * P.sums (AffineLabel.eval x) e.2).sum}
        (edges.length * (3 * n + 4)) := by
      have hfold := Synthesis.foldr (I := arithInterpretationWith K C) (s := S₀ ∪ prevSet)
        (cost := fun _ => 3 * n + 3) (· + ·) 1
        (fun _ _ => Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
        edges (Synthesis.of_mem (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert _ _))))
        fun e _ => ((synthesis_affineLabel (s := S₀ ∪ prevSet)
          (Set.subset_union_left.trans Set.subset_union_left)
          (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert _ _))) e.1).combine
          (Synthesis.of_mem (Set.mem_union_right _ ⟨e.2, rfl⟩))
          (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
      refine hfold.mono Set.Subset.rfl ?_ (by simp [List.map_const'])
      simp only [Set.singleton_subset_iff, Set.mem_singleton_iff]
      funext x
      rw [List.sum_eq_foldr, List.foldr_map]
    refine (ih.comp hstep).mono Set.Subset.rfl ?_ (by rw [LabelledBP.edgeCount, Nat.add_mul])
    rintro _ ⟨v, rfl⟩
    induction v using Fin.lastCases with
    | last => exact Set.mem_union_right _ (by simp [LabelledBP.sums_node_last])
    | cast v =>
      exact Set.mem_union_left _
        ⟨v, funext fun x => (LabelledBP.sums_node_castSucc _ P edges v).symm⟩

/-- Every `AffineABP K n m` is simulated formally by an arithmetic circuit of size at most
`P.edgeCount * (3 * n + 4) + 2`. -/
theorem AffineABP.exists_circuit {m : ℕ} (P : AffineABP K n m) :
    ∃ c : Circuit (arithSignature K) n 1,
      c.polynomial 0 = P.polynomial ∧ c.size ≤ P.edgeCount * (3 * n + 4) + 2 := by
  let cK : K → MvPolynomial (Fin n) K := C
  have hconsts : Synthesis (arithInterpretationWith K C) (inputs n)
      {fun _ => (0 : MvPolynomial (Fin n) K), fun _ => 1} 2 := by
    simpa [cK, Set.union_singleton, Set.pair_comm] using
      (Synthesis.arith_const (K := K) (n := n) (constant := cK) (s := inputs n) (0 : K)).union
        (Synthesis.arith_const (K := K) (n := n) (constant := cK) (s := inputs n) (1 : K))
  obtain ⟨c, hc, hsize⟩ := ((hconsts.trans (synthesis_affineABP_aux P)).mono
    (b := P.edgeCount * (3 * n + 4) + 2) Set.Subset.rfl
    (Set.singleton_subset_iff.mpr ⟨P.source, rfl⟩) (by omega)).exists_circuit_polynomial
  exact ⟨c, hc.trans (congrArg (fun w => P.sums w P.source) (funext AffineLabel.eval_X)), hsize⟩

/-- **ABP-to-circuit inclusion (`VBP ⊆ VP`)**: over every commutative semiring `K`, polynomial-size
affine algebraic branching programs can be simulated by polynomial-size arithmetic circuits. -/
theorem VBP_subset_VP : VBP K ⊆ VP K := by
  intro f ⟨hpf, m, P, hPsize, hPpoly⟩
  choose c hcpoly hcsize using fun n => (P n).exists_circuit
  refine ⟨hpf, c, ?_, fun n => (hcpoly n).trans (hPpoly n)⟩
  have hvars : PolynomiallyBounded f.vars := hpf.1
  have hbound : PolynomiallyBounded (fun n => (P n).size * (3 * f.vars n + 4) + 2) := by
    fun_prop
  refine hbound.mono_of_le fun n => (hcsize n).trans ?_
  have hedge : (P n).edgeCount ≤ (P n).size := Nat.le_add_left _ _
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hedge) 2

end ABPToCircuit

/-! ### Valiant's hierarchy inclusions and bridging to `VP ⊂ VNP` -/

/-- **Unconditional Valiant hierarchy inclusions**: `VF ⊆ VBP ⊆ VP ⊆ VNP` over every commutative
semiring `K`. -/
theorem valiant_inclusions (K : Type u) [CommSemiring K] :
    VF K ⊆ VBP K ∧ VBP K ⊆ VP K ∧ VP K ⊆ VNP K :=
  ⟨VF_subset_VBP, VBP_subset_VP, VP_subset_VNP⟩

/-- **Unconditional Valiant hierarchy with `VP ⊂ VNP`**: over every field `F`,
`VF F ⊆ VBP F ⊆ VP F ⊂ VNP F`, combining `VF_subset_VBP`, `VBP_subset_VP`, and
`Cslib.Circuits.Arithmetic.VP_ssubset_VNP`. -/
theorem valiant_hierarchy_with_VP_ssubset_VNP (F : Type u) [Field F] :
    VF F ⊆ VBP F ∧ VBP F ⊆ VP F ∧ VP F ⊂ VNP F :=
  ⟨VF_subset_VBP, VBP_subset_VP, VP_ssubset_VNP F⟩

/-- Combining any `VBP \ VF` witness and any `VP \ VBP` witness with `VF_subset_VBP`,
`VBP_subset_VP`, and `VP_ssubset_VNP` establishes the full strict Valiant arithmetic hierarchy
`VF F ⊂ VBP F ⊂ VP F ⊂ VNP F` over `F`. -/
theorem valiant_strict_inclusions_of_witnesses (F : Type u) [Field F]
    (hPath : ∃ f ∈ VBP F, f ∉ VF F) (hTree : ∃ f ∈ VP F, f ∉ VBP F) :
    VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F :=
  ⟨Set.ssubset_iff_exists.mpr ⟨VF_subset_VBP, hPath⟩,
    Set.ssubset_iff_exists.mpr ⟨VBP_subset_VP, hTree⟩,
    VP_ssubset_VNP F⟩

/-! ### Non-vacuity witness for `VF` -/

/-- The input-reading family `n ↦ X 0` in `n + 1` variables lies in `VF K` (and hence also in
`VBP K`, `VP K`, and `VNP K`). -/
private example (K : Type u) [CommSemiring K] :
    (⟨fun n => n + 1, fun n => X (0 : Fin (n + 1))⟩ : PolynomialFamily K) ∈ VF K := by
  refine ⟨⟨by fun_prop, (show PolynomiallyBounded (fun _ : ℕ => 1) by fun_prop).mono_of_le
      fun _ => by
        simpa [MvPolynomial.X] using
          MvPolynomial.totalDegree_monomial_le (Finsupp.single (0 : Fin (_ + 1)) 1) (1 : K)⟩,
    fun _ => Formula.input 0,
    by simpa [Formula.size_input] using (show PolynomiallyBounded (fun _ : ℕ => 0) by fun_prop),
    fun _ => rfl⟩

end Cslib.Circuits.Arithmetic.Hierarchy
