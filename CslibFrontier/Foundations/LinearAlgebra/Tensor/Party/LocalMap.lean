/-
Copyright (c) 2026 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi

/-!
# Local linear programs on tensor entries

A shape `X` assigns a basis to each party. A tensor of that shape is a function
`(∀ p, X p) → K`. A local program can mix the basis labels at each party independently.
Its matrices have input columns and output rows. Only the input bases need to be finite
to evaluate a program. Only the intermediate bases need to be finite to compose two.

`LocalMap.Computes` specifies the result on a given tensor. The restriction order on
`PartyTensor` forgets which program computed it. The coordinate proofs of the evaluation
laws adapt [AnthropicVPVNP2026], modules `Ov.Core.Tensor` and `Ov.Core.Basic`.
-/

public section

namespace Cslib.PartyTensor

/-- One linear map per party, from shape `X` to shape `Y`. -/
structure LocalMap (K : Type*) {I : Type} (X Y : I → Type) where
  /-- Rows index output labels and columns index input labels. -/
  matrix : ∀ p, Matrix (Y p) (X p) K

namespace LocalMap

variable {K : Type*} {I J : Type} {X Y Z X' Y' : I → Type}

/-- Run `f` first, then `g`. -/
@[expose] def comp [Mul K] [AddCommMonoid K] [∀ p, Fintype (Y p)]
    (g : LocalMap K Y Z) (f : LocalMap K X Y) : LocalMap K X Z :=
  ⟨fun p => g.matrix p * f.matrix p⟩

/-- Run two independent programs on paired labels at each party. -/
@[expose] def parallel [Mul K] (f : LocalMap K X Y) (g : LocalMap K X' Y') :
    LocalMap K (fun p => X p × X' p) (fun p => Y p × Y' p) :=
  -- Definitionally the Kronecker product, without importing determinants into restriction.
  ⟨fun p => Matrix.of fun y x => f.matrix p y.1 x.1 * g.matrix p y.2 x.2⟩

/-- Run a finite family of programs on tuples of labels. -/
@[expose] def prod [CommMonoid K] {ι : Type} [Fintype ι] {A B : ι → I → Type}
    (f : ∀ i, LocalMap K (A i) (B i)) :
    LocalMap K (fun p => ∀ i, A i p) (fun p => ∀ i, B i p) :=
  ⟨fun p => Matrix.of fun y x => ∏ i, (f i).matrix p (y i) (x i)⟩

/-- Group the programs of all parties assigned to the same site. -/
@[expose] def push [CommMonoid K] [DecidableEq J] [Fintype I] (π : I → J) (f : LocalMap K X Y) :
    LocalMap K (fun q => ∀ i : {i // π i = q}, X i.val)
      (fun q => ∀ i : {i // π i = q}, Y i.val) :=
  ⟨fun q => Matrix.of fun y x => ∏ i : {i // π i = q}, f.matrix i.val (y i) (x i)⟩

/-- Leave every label unchanged. -/
def id (K : Type*) [Zero K] [One K] (X : I → Type) [∀ p, DecidableEq (X p)] :
    LocalMap K X X := ⟨fun _ => 1⟩

/-- Each output label reads and scales one input label. -/
@[expose] def select [Zero K] [∀ p, DecidableEq (X p)] (w : ∀ p, Y p → K) (g : ∀ p, Y p → X p) :
    LocalMap K X Y :=
  ⟨fun p => Matrix.of fun y x => if x = g p y then w p y else 0⟩

/-- Apply a scalar function to every local matrix, preserving the program's shape. -/
@[expose] def map {L : Type*} (φ : K → L) (f : LocalMap K X Y) : LocalMap L X Y :=
  ⟨fun p => (f.matrix p).map φ⟩

variable [CommSemiring K] [Fintype I] [DecidableEq I] [∀ p, Fintype (X p)]

/-- Apply the local matrices to a tensor with input shape `X`. -/
@[expose] def eval (f : LocalMap K X Y) (t : (∀ p, X p) → K) (y : ∀ p, Y p) : K :=
  ∑ x, (∏ p, f.matrix p (y p) (x p)) * t x

/-- On input `t` this program produces exactly `s`. -/
@[expose] def Computes (f : LocalMap K X Y) (t : (∀ p, X p) → K) (s : (∀ p, Y p) → K) : Prop :=
  f.eval t = s

/-- Evaluation commutes with a change of coefficients. -/
@[simp] theorem eval_map {L : Type*} [CommSemiring L] (φ : K →+* L) (f : LocalMap K X Y)
    (t : (∀ p, X p) → K) (y : ∀ p, Y p) :
    (f.map φ).eval (fun x => φ (t x)) y = φ (f.eval t y) := by
  simp only [eval, map, Matrix.map_apply, map_sum, map_mul, map_prod]

@[simp] theorem eval_comp [∀ p, Fintype (Y p)] (g : LocalMap K Y Z) (f : LocalMap K X Y)
    (t : (∀ p, X p) → K) : (g.comp f).eval t = g.eval (f.eval t) := by
  funext z
  simp only [eval, comp, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum, Finset.sum_mul]
  simp only [Finset.prod_mul_distrib, mul_assoc]

/-- A program producing the required intermediate tensor can feed the next program. -/
theorem Computes.comp [∀ p, Fintype (Y p)] {f : LocalMap K X Y} {g : LocalMap K Y Z}
    {t s r} (hf : f.Computes t s) (hg : g.Computes s r) : (g.comp f).Computes t r := by
  rw [Computes, eval_comp, hf, hg]

theorem eval_sum {κ : Type*} [Fintype κ] (f : LocalMap K X Y)
    (t : κ → (∀ p, X p) → K) (y : ∀ p, Y p) :
    f.eval (fun x => ∑ k, t k x) y = ∑ k, f.eval (t k) y := by
  simp only [eval, Finset.mul_sum]
  exact Finset.sum_comm

theorem eval_parallel [∀ p, Fintype (X' p)] (f : LocalMap K X Y) (g : LocalMap K X' Y')
    (s : (∀ p, X p) → K) (t : (∀ p, X' p) → K) (y : ∀ p, Y p × Y' p) :
    (f.parallel g).eval (fun x => s (fun p => (x p).1) * t (fun p => (x p).2)) y =
      f.eval s (fun p => (y p).1) * g.eval t (fun p => (y p).2) := by
  simp only [eval, parallel, Matrix.of_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I X X') _ _ fun x => ?_
  simp only [Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

theorem eval_prod {κ : Type} [Fintype κ] [DecidableEq κ] {A B : κ → I → Type}
    [∀ k p, Fintype (A k p)] (f : ∀ k, LocalMap K (A k) (B k)) (t : ∀ k, (∀ p, A k p) → K)
    (y : ∀ p k, B k p) :
    (prod f).eval (fun x => ∏ k, t k (fun p => x p k)) y =
      ∏ k, (f k).eval (t k) (fun p => y p k) := by
  simp only [eval, prod, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun x => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

theorem eval_push [Fintype J] [DecidableEq J] (π : I → J) (f : LocalMap K X Y)
    (t : (∀ i, X i) → K) (y : ∀ q, ∀ i : {i // π i = q}, Y i.val) :
    (f.push π).eval (fun x => t (fun i => x (π i) ⟨i, rfl⟩)) y =
      f.eval t (fun i => y (π i) ⟨i, rfl⟩) := by
  simp only [eval, push, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.piCongrFiberwise (f := π) fun _ => Equiv.refl _).symm _ _
    fun x => ?_
  congr 1
  rw [← Fintype.prod_fiberwise π]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
  subst hi
  rfl

@[simp] theorem eval_select [∀ p, DecidableEq (X p)]
    (w : ∀ p, Y p → K) (g : ∀ p, Y p → X p) (t : (∀ p, X p) → K) (y : ∀ p, Y p) :
    (select w g).eval t y = (∏ p, w p (y p)) * t (fun p => g p (y p)) := by
  rw [eval, Finset.sum_eq_single (fun p => g p (y p))]
  · simp [select]
  · intro x _ hx
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (show (select w g).matrix p (y p) (x p) = 0
      from ite_eq_right hp), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

@[simp] theorem eval_id [∀ p, DecidableEq (X p)] (t : (∀ p, X p) → K) :
    (id K X).eval t = t := by
  funext y
  simp [eval, id, Matrix.one_apply, Finset.prod_ite_zero, funext_iff.symm]

end LocalMap

end Cslib.PartyTensor
