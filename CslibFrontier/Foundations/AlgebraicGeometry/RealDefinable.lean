/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.Semialgebraic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.PiNat

/-!
# First-order real-definable sets and functions

A subset `A ⊆ (α → ℝ)` is **real-definable** (`Cslib.IsRealDefinable A`) if it is defined by a
first-order formula (`Cslib.RealFormula α`) over the ordered field `(ℝ, +, ×, <)` with arbitrary
real parameters: polynomial sign atoms `0 < p(x)` and `p(x) = 0`, Boolean connectives, and
existential quantification over real coordinates.

By construction, `Cslib.IsRealDefinable` is closed under Boolean operations, polynomial preimages,
and existential/universal projections over any finite coordinate block — property `(S1)` of
semialgebraic geometry ([BochnakCosteRoy1998], Chapter 2; [Coste2002], §2.2). Every quantifier-free
semialgebraic set (`Cslib.IsSemialgebraic`) is real-definable (`IsSemialgebraic.isRealDefinable`);
the converse is the Tarski–Seidenberg quantifier-elimination theorem (not proved here).

We also establish unconditional first-order definability of topological operations (`closure`,
`interior`, `frontier`), metric balls and squared Euclidean distance (`sqDist`), slice suprema and
infima (`sSup`, `sInf`), right-hand limits at `0⁺`, continuity loci, partial derivatives, Fréchet
derivatives (`fderiv`), and critical-value sets.

## Main definitions

* `Cslib.RealFormula α`: syntax of first-order formulas over `(ℝ, +, ×, <)` with real parameters
  and free variables indexed by `α`.
* `Cslib.RealFormula.Eval`: satisfaction of a `RealFormula` at `x : α → ℝ`.
* `Cslib.IsRealDefinable A`: `A ⊆ (α → ℝ)` is defined by a `RealFormula α`.
* `Cslib.IsRealDefinableFunOn D g`: `g : (α → ℝ) → (β → ℝ)` has real-definable domain `D` and
  graph `{(x, g x) | x ∈ D} ⊆ (α ⊕ β → ℝ)`.
* `Cslib.IsRealDefinableOn D g`: scalar specialization for `g : (α → ℝ) → ℝ` with graph in
  `Option α → ℝ`.
* `Cslib.sqDist x y`: squared Euclidean distance `∑ i, (x i - y i) ^ 2` on `α → ℝ`.

## Main results

* `Cslib.IsSemialgebraic.isRealDefinable`: bridge from quantifier-free `IsSemialgebraic`.
* `Cslib.IsRealDefinable.exists_sum`, `Cslib.IsRealDefinable.forall_sum`: unconditional closure
  under finite-block existential and universal quantification `(S1)`.
* `Cslib.IsRealDefinable.closure`, `Cslib.IsRealDefinable.interior`,
  `Cslib.IsRealDefinable.frontier`: closure under topological operations.
* `Cslib.IsRealDefinable.sSup_option`, `Cslib.IsRealDefinable.sInf_option`: definability of slice
  suprema and infima.
* `Cslib.IsRealDefinableFunOn.setOf_continuousWithinAt`,
  `Cslib.IsRealDefinableFunOn.setOf_differentiableAt`,
  `Cslib.IsRealDefinableFunOn.criticalValues`: unconditional definability of continuity,
  differentiability, and critical-value loci.

## References

* [J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998]
* [M. Coste, *An Introduction to Semialgebraic Geometry*][Coste2002]
-/

public section

namespace Cslib

open MvPolynomial Filter Topology

universe u v w

private theorem option_elim'_comp_some {α : Type u} {γ : Type*} (y : γ) (x : α → γ) :
    Option.elim' y x ∘ some = x := rfl

/-! ### First-order formulas over `(ℝ, +, ×, <)` with real parameters -/

/-- A first-order formula over `(ℝ, +, ×, <)` with arbitrary real parameters and free variables
indexed by `α`. -/
inductive RealFormula : Type u → Type (u + 1)
  /-- Strict positivity atom `0 < p(x)`. -/
  | pos {α : Type u} (p : MvPolynomial α ℝ) : RealFormula α
  /-- Vanishing atom `p(x) = 0`. -/
  | zero {α : Type u} (p : MvPolynomial α ℝ) : RealFormula α
  /-- Logical negation. -/
  | not {α : Type u} (φ : RealFormula α) : RealFormula α
  /-- Logical conjunction. -/
  | and {α : Type u} (φ ψ : RealFormula α) : RealFormula α
  /-- Existential quantification over one fresh real coordinate (`Option.none`). -/
  | ex {α : Type u} (φ : RealFormula (Option α)) : RealFormula α

namespace RealFormula

/-- Semantics of a `RealFormula` at an assignment `x : α → ℝ`. -/
def Eval : {α : Type u} → RealFormula α → (α → ℝ) → Prop
  | _, .pos p, x => 0 < MvPolynomial.eval x p
  | _, .zero p, x => MvPolynomial.eval x p = 0
  | _, .not φ, x => ¬ φ.Eval x
  | _, .and φ ψ, x => φ.Eval x ∧ ψ.Eval x
  | _, .ex φ, x => ∃ y : ℝ, φ.Eval (Option.elim' y x)

@[simp, scoped grind =] theorem eval_pos {α : Type u} (p : MvPolynomial α ℝ) (x : α → ℝ) :
    (RealFormula.pos p).Eval x ↔ 0 < MvPolynomial.eval x p := Iff.rfl

@[simp, scoped grind =] theorem eval_zero {α : Type u} (p : MvPolynomial α ℝ) (x : α → ℝ) :
    (RealFormula.zero p).Eval x ↔ MvPolynomial.eval x p = 0 := Iff.rfl

@[simp, scoped grind =] theorem eval_not {α : Type u} (φ : RealFormula α) (x : α → ℝ) :
    (RealFormula.not φ).Eval x ↔ ¬ φ.Eval x := Iff.rfl

@[simp, scoped grind =] theorem eval_and {α : Type u} (φ ψ : RealFormula α) (x : α → ℝ) :
    (RealFormula.and φ ψ).Eval x ↔ φ.Eval x ∧ ψ.Eval x := Iff.rfl

@[simp, scoped grind =] theorem eval_ex {α : Type u} (φ : RealFormula (Option α)) (x : α → ℝ) :
    (RealFormula.ex φ).Eval x ↔ ∃ y : ℝ, φ.Eval (Option.elim' y x) := Iff.rfl

/-- Substitute multivariate polynomials `σ : β → MvPolynomial α ℝ` for the free variables of `φ`. -/
noncomputable def bind {β : Type v} :
    RealFormula β → ∀ {α : Type u}, (β → MvPolynomial α ℝ) → RealFormula α
  | .pos p, _, σ => .pos (MvPolynomial.aeval σ p)
  | .zero p, _, σ => .zero (MvPolynomial.aeval σ p)
  | .not φ, _, σ => .not (φ.bind σ)
  | .and φ ψ, _, σ => .and (φ.bind σ) (ψ.bind σ)
  | .ex φ, _, σ =>
    .ex (φ.bind (Option.elim' (MvPolynomial.X none)
      fun b => MvPolynomial.rename Option.some (σ b)))

@[simp, scoped grind =] theorem eval_bind {β : Type v} (φ : RealFormula β) {α : Type u}
    (σ : β → MvPolynomial α ℝ) (x : α → ℝ) :
    (φ.bind σ).Eval x ↔ φ.Eval (fun b => MvPolynomial.eval x (σ b)) := by
  induction φ generalizing α with
  | pos p =>
    simp only [bind, eval_pos, show MvPolynomial.eval x (MvPolynomial.aeval σ p) =
      MvPolynomial.eval (fun b => MvPolynomial.eval x (σ b)) p from
      MvPolynomial.comp_aeval_apply σ (MvPolynomial.aeval x) p]
  | zero p =>
    simp only [bind, eval_zero, show MvPolynomial.eval x (MvPolynomial.aeval σ p) =
      MvPolynomial.eval (fun b => MvPolynomial.eval x (σ b)) p from
      MvPolynomial.comp_aeval_apply σ (MvPolynomial.aeval x) p]
  | not _ ih => simp only [bind, eval_not, ih]
  | and _ _ ihφ ihψ => simp only [bind, eval_and, ihφ, ihψ]
  | ex φ ih =>
    simp only [bind, eval_ex]
    refine exists_congr fun y => (ih _ _).trans ?_
    exact iff_of_eq (congrArg φ.Eval (funext fun b => by
      cases b <;> simp only [Option.elim'_none, Option.elim'_some, MvPolynomial.eval_X,
        MvPolynomial.eval_rename, Function.comp_def]))

/-- Rename the free variables of a formula along `f : β → α`. -/
noncomputable def rename {β : Type v} {α : Type u} (f : β → α) (φ : RealFormula β) :
    RealFormula α :=
  φ.bind fun b => MvPolynomial.X (f b)

@[simp, scoped grind =] theorem eval_rename {β : Type v} {α : Type u} (f : β → α)
    (φ : RealFormula β) (x : α → ℝ) :
    (φ.rename f).Eval x ↔ φ.Eval (x ∘ f) := by
  simp [rename, Function.comp_def]

end RealFormula

/-! ### First-order real-definable sets -/

/-- A subset `A ⊆ (α → ℝ)` is **real-definable** if it is the truth set of a first-order formula
over `(ℝ, +, ×, <)` with real parameters ([BochnakCosteRoy1998], §2.2; [Coste2002], §2.2). -/
def IsRealDefinable {α : Type u} (A : Set (α → ℝ)) : Prop :=
  ∃ φ : RealFormula α, ∀ x, x ∈ A ↔ φ.Eval x

theorem isRealDefinable_iff {α : Type u} {A : Set (α → ℝ)} :
    IsRealDefinable A ↔ ∃ φ : RealFormula α, ∀ x, x ∈ A ↔ φ.Eval x := Iff.rfl

theorem RealFormula.isRealDefinable {α : Type u} (φ : RealFormula α) :
    IsRealDefinable {x : α → ℝ | φ.Eval x} :=
  ⟨φ, fun _ => Iff.rfl⟩

namespace IsRealDefinable

open scoped RealFormula

variable {α : Type u} {β : Type v} {γ : Type w}

theorem congr {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (h : ∀ x, x ∈ A ↔ x ∈ B) :
    IsRealDefinable B :=
  Set.ext h ▸ hA

/-- The strict positivity set `{x | 0 < p(x)}` of a real polynomial is real-definable. -/
theorem setOf_pos (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | 0 < MvPolynomial.eval x p} :=
  ⟨.pos p, fun _ => Iff.rfl⟩

/-- The zero locus `{x | p(x) = 0}` of a real polynomial is real-definable. -/
theorem setOf_eq_zero (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p = 0} :=
  ⟨.zero p, fun _ => Iff.rfl⟩

/-- The complement of a real-definable set is real-definable. -/
theorem compl {A : Set (α → ℝ)} (hA : IsRealDefinable A) : IsRealDefinable Aᶜ :=
  let ⟨φ, hφ⟩ := hA
  ⟨.not φ, fun x => by grind⟩

@[scoped grind =]
theorem compl_iff {A : Set (α → ℝ)} : IsRealDefinable Aᶜ ↔ IsRealDefinable A :=
  ⟨fun h => by simpa only [compl_compl] using h.compl, compl⟩

/-- The intersection of two real-definable sets is real-definable. -/
theorem inter {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A ∩ B) :=
  let ⟨φ, hφ⟩ := hA
  let ⟨ψ, hψ⟩ := hB
  ⟨.and φ ψ, fun x => by grind⟩

/-- The union of two real-definable sets is real-definable. -/
theorem union {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A ∪ B) :=
  (hA.compl.inter hB.compl).compl.congr fun x => by grind

/-- The set difference of two real-definable sets is real-definable. -/
theorem diff {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable (A \ B) :=
  hA.inter hB.compl

/-- The empty set is real-definable. -/
theorem empty : IsRealDefinable (∅ : Set (α → ℝ)) :=
  (setOf_pos (0 : MvPolynomial α ℝ)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_zero, lt_self_iff_false, Set.mem_empty_iff_false]

/-- The whole space `α → ℝ` is real-definable. -/
theorem univ : IsRealDefinable (Set.univ : Set (α → ℝ)) :=
  (empty (α := α)).compl.congr fun x => by simp only [Set.compl_empty]

/-- Any constant proposition defines a real-definable set (either `univ` or `∅`). -/
theorem const (P : Prop) : IsRealDefinable { _x : α → ℝ | P } := by
  by_cases hP : P
  · exact (univ (α := α)).congr fun _ => by simp only [Set.mem_univ, Set.mem_ofPred_eq, hP]
  · exact (empty (α := α)).congr fun _ => by
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, hP]

/-- Implication between two real-definable predicates is real-definable. -/
theorem imp {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ A → x ∈ B} :=
  (hA.compl.union hB).congr fun x => by
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]

/-- Bi-implication between two real-definable predicates is real-definable. -/
theorem iff {A B : Set (α → ℝ)} (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ A ↔ x ∈ B} :=
  ((hA.imp hB).inter (hB.imp hA)).congr fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iff_iff_implies_and_implies]

/-- Finite indexed unions of real-definable sets are real-definable. -/
theorem biUnion {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)}
    (h : ∀ i ∈ I, IsRealDefinable (s i)) : IsRealDefinable (⋃ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using empty
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i I)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite indexed intersections of real-definable sets are real-definable. -/
theorem biInter {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)}
    (h : ∀ i ∈ I, IsRealDefinable (s i)) : IsRealDefinable (⋂ i ∈ I, s i) := by
  have hU := biUnion fun i hi => (h i hi).compl
  rw [← Set.compl_iInter₂] at hU
  grind

/-- Unions over a `Finite` index type preserve real-definability. -/
theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set (α → ℝ)}
    (h : ∀ i, IsRealDefinable (s i)) : IsRealDefinable (⋃ i, s i) := by
  have := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iUnion_true] using biUnion (I := Finset.univ) fun i _ => h i

/-- Intersections over a `Finite` index type preserve real-definability. -/
theorem iInter {ι : Type*} [Finite ι] {s : ι → Set (α → ℝ)}
    (h : ∀ i, IsRealDefinable (s i)) : IsRealDefinable (⋂ i, s i) := by
  have := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iInter_true] using biInter (I := Finset.univ) fun i _ => h i

theorem setOf_nonneg (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | 0 ≤ MvPolynomial.eval x p} :=
  (setOf_pos (-p)).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, map_neg, neg_pos, not_lt]

theorem setOf_nonpos (p : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≤ 0} :=
  (setOf_pos p).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

theorem setOf_lt (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p < MvPolynomial.eval x q} :=
  (setOf_pos (q - p)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_pos]

theorem setOf_le (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≤ MvPolynomial.eval x q} :=
  (setOf_nonneg (q - p)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_nonneg]

theorem setOf_eq (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p = MvPolynomial.eval x q} :=
  (setOf_eq_zero (p - q)).congr fun x => by
    simp only [Set.mem_ofPred_eq, map_sub, sub_eq_zero]

theorem setOf_ne (p q : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ | MvPolynomial.eval x p ≠ MvPolynomial.eval x q} :=
  (setOf_eq p q).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- Preimage of a real-definable set under a polynomial map `x ↦ (eval x (σ b))_b`. -/
theorem preimage_eval {A : Set (β → ℝ)} (hA : IsRealDefinable A)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinable ((fun x b => MvPolynomial.eval x (σ b)) ⁻¹' A) :=
  let ⟨φ, hφ⟩ := hA
  ⟨φ.bind σ, fun x => by grind⟩

/-- Preimage of a real-definable set under coordinate reindexing `x ↦ x ∘ f`. -/
theorem preimage_comp {A : Set (β → ℝ)} (hA : IsRealDefinable A) (f : β → α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ f) ⁻¹' A) :=
  let ⟨φ, hφ⟩ := hA
  ⟨φ.rename f, fun x => by grind⟩

/-- Real-definability is invariant under coordinate equivalences `β ≃ α`. -/
theorem comp_equiv_iff {A : Set (β → ℝ)} (e : β ≃ α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ e) ⁻¹' A) ↔ IsRealDefinable A :=
  ⟨fun h => (h.preimage_comp e.symm).congr fun x => by
    simp only [Set.mem_preimage, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id],
    fun h => h.preimage_comp e⟩

/-- Cartesian product (on `α ⊕ β → ℝ`) of two real-definable sets. -/
theorem prod_sum {A : Set (α → ℝ)} {B : Set (β → ℝ)}
    (hA : IsRealDefinable A) (hB : IsRealDefinable B) :
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ A ∧ z ∘ Sum.inr ∈ B} :=
  (hA.preimage_comp Sum.inl).inter (hB.preimage_comp Sum.inr)

/-- Fixing the `β`-coordinates in a real-definable set on `α ⊕ β → ℝ`. -/
theorem slice_right {E : Set (α ⊕ β → ℝ)} (hE : IsRealDefinable E) (y : β → ℝ) :
    IsRealDefinable {x : α → ℝ | Sum.elim x y ∈ E} :=
  (hE.preimage_eval (Sum.elim X (fun b => C (y b)))).congr fun x =>
    iff_of_eq (congrArg (· ∈ E) (funext fun ab => by
      cases ab <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_X, eval_C]))

/-- Fixing the `α`-coordinates in a real-definable set on `α ⊕ β → ℝ`. -/
theorem slice_left {E : Set (α ⊕ β → ℝ)} (hE : IsRealDefinable E) (x : α → ℝ) :
    IsRealDefinable {y : β → ℝ | Sum.elim x y ∈ E} :=
  (hE.preimage_eval (Sum.elim (fun a => C (x a)) X)).congr fun y =>
    iff_of_eq (congrArg (· ∈ E) (funext fun ab => by
      cases ab <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_X, eval_C]))

/-- Fixing the `none` coordinate in a real-definable set on `Option α → ℝ`. -/
theorem slice_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) (y : ℝ) :
    IsRealDefinable {x : α → ℝ | Option.elim' y x ∈ E} :=
  (hE.preimage_eval (Option.elim' (MvPolynomial.C y) MvPolynomial.X)).congr fun x =>
    iff_of_eq (congrArg (· ∈ E) (funext fun o => by
      cases o <;> simp only [Option.elim'_none, Option.elim'_some,
        MvPolynomial.eval_X, MvPolynomial.eval_C]))

/-- Fixing the `some` coordinates in a real-definable set on `Option α → ℝ`. -/
theorem fiber_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) (x : α → ℝ) :
    IsRealDefinable {y : Unit → ℝ | Option.elim' (y ()) x ∈ E} :=
  (hE.preimage_eval
    (Option.elim' (MvPolynomial.X ()) (fun a => MvPolynomial.C (x a)))).congr fun y =>
    iff_of_eq (congrArg (· ∈ E) (funext fun o => by
      cases o <;> simp only [Option.elim'_none, Option.elim'_some,
        MvPolynomial.eval_X, MvPolynomial.eval_C]))

/-! ### Quantifier closure `(S1)` -/

/-- Existential projection of one real coordinate (`Option.none`). -/
theorem exists_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∃ y : ℝ, Option.elim' y x ∈ E} :=
  let ⟨φ, hφ⟩ := hE
  ⟨.ex φ, fun x => by grind⟩

/-- Universal projection of one real coordinate (`Option.none`). -/
theorem forall_option {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∀ y : ℝ, Option.elim' y x ∈ E} :=
  (exists_option hE.compl).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not]

/-- Existential projection of any finite coordinate block `β` — property `(S1)` unconditionally. -/
theorem exists_sum {E : Set (α ⊕ β → ℝ)} [Finite β] (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ E} := by
  have : Fintype β := Fintype.ofFinite β
  refine @Fintype.induction_empty_option
    (fun β => ∀ {α : Type u} {E : Set (α ⊕ β → ℝ)},
      IsRealDefinable E → IsRealDefinable {x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ E})
    ?_ ?_ ?_ β this α E hE
  · intro β₁ β₂ _ e ih α' E' hE'
    refine (ih (hE'.preimage_comp (Sum.map id e.symm))).congr fun x => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_comp_map, Function.comp_id]
    exact ⟨fun ⟨y, hy⟩ => ⟨y ∘ e.symm, hy⟩,
      fun ⟨y, hy⟩ => ⟨y ∘ e, by simpa only [Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id] using hy⟩⟩
  · intro α' E' hE'
    exact (hE'.slice_right PEmpty.elim).congr fun x =>
      ⟨fun hx => ⟨PEmpty.elim, hx⟩,
        fun ⟨y, hy⟩ => (funext fun b => b.elim : y = PEmpty.elim) ▸ hy⟩
  · intro β' _ ih α' E' hE'
    let f : α' ⊕ Option β' → Option α' ⊕ β' :=
      Sum.elim (fun a => Sum.inl (some a)) (Option.elim' (Sum.inl none) Sum.inr)
    have hf (x : α' → ℝ) (y₀ : ℝ) (y' : β' → ℝ) :
        Sum.elim (Option.elim' y₀ x) y' ∘ f = Sum.elim x (Option.elim' y₀ y') := by
      funext ab
      rcases ab with a | (_ | b) <;> rfl
    refine (exists_option (ih (hE'.preimage_comp f))).congr fun x => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hf]
    exact ⟨fun ⟨y₀, y', hy⟩ => ⟨Option.elim' y₀ y', hy⟩,
      fun ⟨y, hy⟩ => ⟨y none, y ∘ some, by
        simpa only [show Option.elim' (y none) (y ∘ some) = y from
          funext fun o => by cases o <;> rfl] using hy⟩⟩

/-- Universal projection of any finite coordinate block `β`. -/
theorem forall_sum {E : Set (α ⊕ β → ℝ)} [Finite β] (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∀ y : β → ℝ, Sum.elim x y ∈ E} :=
  (exists_sum hE.compl).compl.congr fun x => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not]

private theorem exists_pos {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∃ ε : ℝ, 0 < ε ∧ Option.elim' ε x ∈ E} :=
  (exists_option ((setOf_pos (MvPolynomial.X none)).inter hE)).congr fun x => by
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Option.elim'_none, MvPolynomial.eval_X]

private theorem forall_pos {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | ∀ ε : ℝ, 0 < ε → Option.elim' ε x ∈ E} :=
  (forall_option ((setOf_pos (MvPolynomial.X none)).imp hE)).congr fun x => by
    simp only [Set.mem_ofPred_eq, Option.elim'_none, MvPolynomial.eval_X]

private theorem forall_pos_exists_pos {E : Set (Option (Option α) → ℝ)}
    (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ |
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Option.elim' δ (Option.elim' ε x) ∈ E} :=
  forall_pos (exists_pos hE)

private theorem setOf_forall_eval_eq {ι : Type*} [Finite ι]
    (p q : ι → MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ |
      (fun i => MvPolynomial.eval x (p i)) = fun i => MvPolynomial.eval x (q i)} :=
  (iInter fun i => setOf_eq (p i) (q i)).congr fun x => by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]

private theorem setOf_abs_sub_lt (p q r : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ |
      dist (MvPolynomial.eval x p) (MvPolynomial.eval x q) < MvPolynomial.eval x r} :=
  ((setOf_lt (-r) (p - q)).inter (setOf_lt (p - q) r)).congr fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_neg, map_sub, Real.dist_eq, abs_lt]

private theorem setOf_dist_lt {ι : Type*} [Fintype ι]
    (p q : ι → MvPolynomial α ℝ) (r : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ |
      dist (fun i => MvPolynomial.eval x (p i)) (fun i => MvPolynomial.eval x (q i)) <
        MvPolynomial.eval x r} := by
  refine ((setOf_pos r).inter (iInter fun i => setOf_abs_sub_lt (p i) (q i) r)).congr fun x => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  exact ⟨fun ⟨hr, hi⟩ => (dist_pi_lt_iff hr).mpr hi,
    fun h => ⟨lt_of_le_of_lt dist_nonneg h,
      (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg h)).mp h⟩⟩

private theorem setOf_dist_le {ι : Type*} [Fintype ι]
    (p q : ι → MvPolynomial α ℝ) (r : MvPolynomial α ℝ) :
    IsRealDefinable {x : α → ℝ |
      dist (fun i => MvPolynomial.eval x (p i)) (fun i => MvPolynomial.eval x (q i)) ≤
        MvPolynomial.eval x r} := by
  have hcoord (i : ι) := (setOf_le (-r) (p i - q i)).inter (setOf_le (p i - q i) r)
  refine ((setOf_nonneg r).inter (iInter hcoord)).congr fun x => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, map_neg, map_sub,
    ← abs_le, ← Real.dist_eq]
  exact ⟨fun ⟨hr, hi⟩ => (dist_pi_le_iff hr).mpr hi,
    fun h => ⟨le_trans dist_nonneg h, (dist_pi_le_iff (le_trans dist_nonneg h)).mp h⟩⟩

/-- Image of a real-definable set under a polynomial map between finite-dimensional spaces. -/
theorem image_eval [Finite α] [Finite β] {A : Set (α → ℝ)} (hA : IsRealDefinable A)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinable ((fun x b => MvPolynomial.eval x (σ b)) '' A) := by
  have h2 := setOf_forall_eval_eq (fun b => MvPolynomial.rename Sum.inr (σ b))
    (fun b => MvPolynomial.X (Sum.inl b : β ⊕ α))
  refine (exists_sum ((hA.preimage_comp Sum.inr).inter h2)).congr fun y => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image,
    Sum.elim_comp_inr, Sum.elim_inl, MvPolynomial.eval_rename, MvPolynomial.eval_X]

/-- Image of a real-definable set under coordinate projection `x ↦ x ∘ f`. -/
theorem image_comp [Finite α] [Finite β] {A : Set (α → ℝ)} (hA : IsRealDefinable A) (f : β → α) :
    IsRealDefinable ((fun x : α → ℝ => x ∘ f) '' A) := by
  simpa only [MvPolynomial.eval_X, Function.comp_def] using
    hA.image_eval (fun b => MvPolynomial.X (f b))

end IsRealDefinable

/-- Bridge from `Cslib.IsSemialgebraic`: every quantifier-free semialgebraic subset of `α → ℝ` is
first-order real-definable. (The converse for finite `α` is Tarski–Seidenberg.) -/
theorem IsSemialgebraic.isRealDefinable {α : Type u} {A : Set (α → ℝ)}
    (h : IsSemialgebraic A) : IsRealDefinable A := by
  induction h with
  | setOf_pos f => exact IsRealDefinable.setOf_pos f
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | compl _ ih => exact ih.compl

/-! ### First-order real-definable functions -/

/-- A function `g : (α → ℝ) → (β → ℝ)` is **real-definable on `D`** if its domain `D` and graph
`{(x, g x) | x ∈ D} ⊆ (α ⊕ β → ℝ)` are real-definable. -/
def IsRealDefinableFunOn {α : Type u} {β : Type v}
    (D : Set (α → ℝ)) (g : (α → ℝ) → (β → ℝ)) : Prop :=
  IsRealDefinable D ∧
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr}

/-- A scalar function `g : (α → ℝ) → ℝ` is **real-definable on `D`** if its domain `D` and graph
`{(x, g x) | x ∈ D} ⊆ (Option α → ℝ)` are real-definable. -/
def IsRealDefinableOn {α : Type u} (D : Set (α → ℝ)) (g : (α → ℝ) → ℝ) : Prop :=
  IsRealDefinable D ∧
    IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none}

theorem isRealDefinableFunOn_iff {α : Type u} {β : Type v}
    {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} :
    IsRealDefinableFunOn D g ↔
      IsRealDefinable D ∧
        IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr} :=
  Iff.rfl

theorem isRealDefinableOn_iff {α : Type u} {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} :
    IsRealDefinableOn D g ↔
      IsRealDefinable D ∧
        IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none} :=
  Iff.rfl

/-- Scalar real-definability is equivalent to vector-valued real-definability into `Unit → ℝ`. -/
theorem isRealDefinableOn_iff_funOn {α : Type u} {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} :
    IsRealDefinableOn D g ↔ IsRealDefinableFunOn D (fun x (_ : Unit) => g x) := by
  let e : Option α ≃ α ⊕ Unit :=
    { toFun := Option.elim' (Sum.inr ()) Sum.inl
      invFun := Sum.elim some (fun _ => none)
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by rcases s with a | ⟨⟩ <;> rfl }
  refine and_congr_right fun _ => ?_
  rw [← IsRealDefinable.comp_equiv_iff e]
  have hiff (z : α ⊕ Unit → ℝ) :
      z ∈ (fun x => x ∘ e) ⁻¹' {w | w ∘ some ∈ D ∧ g (w ∘ some) = w none} ↔
      z ∈ {w | w ∘ Sum.inl ∈ D ∧ (fun (_ : Unit) => g (w ∘ Sum.inl)) = w ∘ Sum.inr} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun ⟨⟩ => h, fun h => congrFun h ()⟩
  exact ⟨fun h => h.congr hiff, fun h => h.congr fun z => (hiff z).symm⟩

namespace IsRealDefinableFunOn

variable {α : Type u} {β : Type v} {γ : Type w}

theorem dom {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable D := hg.1

theorem graph {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ D ∧ g (z ∘ Sum.inl) = z ∘ Sum.inr} := hg.2

theorem mono {D D' : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hD' : IsRealDefinable D') (hsub : D' ⊆ D) :
    IsRealDefinableFunOn D' g :=
  ⟨hD', ((hD'.preimage_comp Sum.inl).inter hg.2).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsub h1, h3⟩⟩⟩

theorem congr {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g₁) (heq : ∀ x ∈ D, g₁ x = g₂ x) :
    IsRealDefinableFunOn D g₂ :=
  ⟨hg.1, hg.2.congr fun z => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hz => by rw [heq _ hz]⟩

/-- Vector-valued real-definability into a finite coordinate type `β` is equivalent to
coordinatewise scalar real-definability. -/
theorem iff_forall_coord [Finite β] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} :
    IsRealDefinableFunOn D g ↔
      IsRealDefinable D ∧ ∀ b : β, IsRealDefinableOn D (fun x => g x b) := by
  constructor
  · intro hg
    refine ⟨hg.1, fun b => ⟨hg.1, ?_⟩⟩
    have hE := (hg.2.preimage_comp (Sum.map some id : α ⊕ β → Option α ⊕ β)).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X (Sum.inr b)) (MvPolynomial.X (Sum.inl none)))
    refine (IsRealDefinable.exists_sum hE).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, MvPolynomial.eval_X,
      Sum.elim_comp_map, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr,
      Function.comp_id]
    exact ⟨fun ⟨_, ⟨hw, hy⟩, hby⟩ => ⟨hw, by rw [hy, hby]⟩,
      fun ⟨hw, hgb⟩ => ⟨g (w ∘ some), ⟨hw, rfl⟩, hgb⟩⟩
  · rintro ⟨hD, hcoords⟩
    refine ⟨hD, ?_⟩
    have h_all := IsRealDefinable.iInter fun b : β =>
      (hcoords b).2.preimage_comp (Option.elim' (Sum.inr b) Sum.inl : Option α → α ⊕ β)
    refine ((hD.preimage_comp Sum.inl).inter h_all).congr fun z => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz, hall⟩ => ⟨hz, funext fun b => (hall b).2⟩,
      fun ⟨hz, hfun⟩ => ⟨hz, fun b => ⟨hz, congrFun hfun b⟩⟩⟩

/-- Image of a real-definable subset under a real-definable map. -/
theorem image [Finite α] {D A : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hA : IsRealDefinable A) (hsub : A ⊆ D) :
    IsRealDefinable (g '' A) := by
  have hE := (hA.preimage_comp (Sum.inr : α → β ⊕ α)).inter
    (hg.2.preimage_comp (Sum.swap : α ⊕ β → β ⊕ α))
  refine (IsRealDefinable.exists_sum hE).congr fun y => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image,
    Sum.elim_comp_inr]
  exact exists_congr fun x =>
    ⟨fun ⟨hx, _, hgx⟩ => ⟨hx, hgx⟩, fun ⟨hx, hgx⟩ => ⟨hx, hsub hx, hgx⟩⟩

/-- Preimage of a real-definable set (intersected with `D`) under a real-definable map. -/
theorem preimage [Finite β] {D : Set (α → ℝ)} {B : Set (β → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hB : IsRealDefinable B) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g x ∈ B} := by
  refine (IsRealDefinable.exists_sum (hg.2.inter (hB.preimage_comp Sum.inr))).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨_, ⟨hx, hgx⟩, hy⟩ => ⟨hx, hgx ▸ hy⟩, fun ⟨hx, hgx⟩ => ⟨g x, ⟨hx, rfl⟩, hgx⟩⟩

/-- Composition of two real-definable functions. -/
theorem comp [Finite β] {D : Set (α → ℝ)} {E : Set (β → ℝ)}
    {g : (α → ℝ) → (β → ℝ)} {h : (β → ℝ) → (γ → ℝ)}
    (hh : IsRealDefinableFunOn E h) (hg : IsRealDefinableFunOn D g)
    (hmaps : ∀ x ∈ D, g x ∈ E) :
    IsRealDefinableFunOn D (h ∘ g) := by
  refine ⟨hg.1, ?_⟩
  have h1 := hg.2.preimage_comp (Sum.map Sum.inl id : α ⊕ β → (α ⊕ γ) ⊕ β)
  have h2 := hh.2.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : β ⊕ γ → (α ⊕ γ) ⊕ β)
  refine (IsRealDefinable.exists_sum (h1.inter h2)).congr fun w => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨hw, hgw⟩, _, hhy⟩ => ⟨hw, hgw.symm ▸ hhy⟩,
    fun ⟨hw, hhgw⟩ => ⟨g (w ∘ Sum.inl), ⟨hw, rfl⟩, hmaps _ hw, hhgw⟩⟩

/-- The identity map on a real-definable domain `D` is real-definable. -/
theorem id [Finite α] {D : Set (α → ℝ)} (hD : IsRealDefinable D) :
    IsRealDefinableFunOn D _root_.id :=
  ⟨hD, ((hD.preimage_comp Sum.inl).inter
    (IsRealDefinable.setOf_forall_eval_eq (fun a => MvPolynomial.X (Sum.inl a))
      (fun a => MvPolynomial.X (Sum.inr a)))).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_X,
      id_eq, Function.comp_def]⟩

/-- A constant map on a real-definable domain is real-definable. -/
theorem const [Finite β] {D : Set (α → ℝ)} (hD : IsRealDefinable D) (c : β → ℝ) :
    IsRealDefinableFunOn D (fun _ => c) :=
  ⟨hD, ((hD.preimage_comp Sum.inl).inter
    (IsRealDefinable.setOf_forall_eval_eq (fun b => MvPolynomial.C (c b))
      (fun b => MvPolynomial.X (Sum.inr b)))).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Function.comp_def]⟩

/-- A polynomial map `x ↦ (eval x (σ b))_b` is real-definable on any real-definable domain `D`. -/
theorem eval_mvPolynomial [Finite β] {D : Set (α → ℝ)} (hD : IsRealDefinable D)
    (σ : β → MvPolynomial α ℝ) :
    IsRealDefinableFunOn D (fun x b => MvPolynomial.eval x (σ b)) :=
  ⟨hD, ((hD.preimage_comp Sum.inl).inter
    (IsRealDefinable.setOf_forall_eval_eq (fun b => MvPolynomial.rename Sum.inl (σ b))
      (fun b => MvPolynomial.X (Sum.inr b)))).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_rename,
      MvPolynomial.eval_X, Function.comp_def]⟩

/-- If `g` is real-definable and injective on `D`, then its inverse on `g '' D` is
real-definable. -/
theorem exists_inv_of_injOn [Finite α] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) (hinj : Set.InjOn g D) :
    ∃ h : (β → ℝ) → (α → ℝ),
      IsRealDefinableFunOn (g '' D) h ∧
      (∀ x ∈ D, h (g x) = x) ∧
      (∀ y ∈ g '' D, h y ∈ D ∧ g (h y) = y) := by
  classical
  let h : (β → ℝ) → (α → ℝ) := fun y => if hy : y ∈ g '' D then hy.choose else 0
  have hh_spec : ∀ y (hy : y ∈ g '' D), h y ∈ D ∧ g (h y) = y := fun y hy => by
    simpa only [h, hy, ↓reduceDIte] using hy.choose_spec
  have hleft : ∀ x ∈ D, h (g x) = x := fun x hx =>
    hinj (hh_spec _ ⟨x, hx, rfl⟩).1 hx (hh_spec _ ⟨x, hx, rfl⟩).2
  refine ⟨h, ⟨hg.image hg.1 subset_rfl, ?_⟩, hleft, hh_spec⟩
  refine (hg.2.preimage_comp (Sum.swap : α ⊕ β → β ⊕ α)).congr fun z => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, hgx⟩ => ⟨⟨z ∘ Sum.inr, hx, hgx⟩, hgx ▸ hleft _ hx⟩,
    fun ⟨hy, hhy⟩ => hhy ▸ hh_spec _ hy⟩

end IsRealDefinableFunOn

namespace IsRealDefinableOn

variable {α : Type u} {β : Type v}

theorem dom {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable D := hg.1

theorem graph {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable {z : Option α → ℝ | z ∘ some ∈ D ∧ g (z ∘ some) = z none} := hg.2

theorem mono {D D' : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g) (hD' : IsRealDefinable D') (hsub : D' ⊆ D) :
    IsRealDefinableOn D' g :=
  ⟨hD', ((hD'.preimage_comp some).inter hg.2).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsub h1, h3⟩⟩⟩

theorem congr {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g₁) (heq : ∀ x ∈ D, g₁ x = g₂ x) :
    IsRealDefinableOn D g₂ :=
  ⟨hg.1, hg.2.congr fun z => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hz => by rw [heq _ hz]⟩

theorem eval_mvPolynomial {D : Set (α → ℝ)} (hD : IsRealDefinable D) (p : MvPolynomial α ℝ) :
    IsRealDefinableOn D (fun x => MvPolynomial.eval x p) :=
  ⟨hD, ((hD.preimage_comp some).inter
    (IsRealDefinable.setOf_eq (MvPolynomial.rename some p) (MvPolynomial.X none))).congr fun z => by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      MvPolynomial.eval_rename, MvPolynomial.eval_X]⟩

theorem const {D : Set (α → ℝ)} (hD : IsRealDefinable D) (c : ℝ) :
    IsRealDefinableOn D (fun _ => c) := by
  simpa only [MvPolynomial.eval_C] using eval_mvPolynomial hD (MvPolynomial.C c)

theorem coord {D : Set (α → ℝ)} (hD : IsRealDefinable D) (i : α) :
    IsRealDefinableOn D (fun x => x i) := by
  simpa only [MvPolynomial.eval_X] using eval_mvPolynomial hD (MvPolynomial.X i)

theorem comp_fun [Finite β] {D : Set (α → ℝ)} {E : Set (β → ℝ)}
    {f : (α → ℝ) → (β → ℝ)} {g : (β → ℝ) → ℝ}
    (hg : IsRealDefinableOn E g) (hf : IsRealDefinableFunOn D f)
    (hmaps : ∀ x ∈ D, f x ∈ E) :
    IsRealDefinableOn D (g ∘ f) := by
  rw [isRealDefinableOn_iff_funOn] at hg ⊢
  exact hg.comp hf hmaps

/-- Binary combinator for scalar real-definable functions given a definable relation `R ⊆ Fin 3 → ℝ`
characterizing the output coordinate `2` in terms of inputs `0` and `1`. -/
private theorem binary_op {D : Set (α → ℝ)} {g₁ g₂ h : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂)
    {R : Set (Fin 3 → ℝ)} (hR : IsRealDefinable R)
    (hspec : ∀ x ∈ D, ∀ y : ℝ, h x = y ↔ ![g₁ x, g₂ x, y] ∈ R) :
    IsRealDefinableOn D h := by
  refine ⟨hg₁.1, ?_⟩
  let lift₁ : Option α → Option (Option (Option α)) :=
    Option.elim' (some none) (fun a => some (some (some a)))
  let lift₂ : Option α → Option (Option (Option α)) :=
    Option.elim' none (fun a => some (some (some a)))
  let relMap : Fin 3 → Option (Option (Option α)) := ![some none, none, some (some none)]
  have hl₁ (u₁ u₂ : ℝ) (w : Option α → ℝ) :
      Option.elim' u₂ (Option.elim' u₁ w) ∘ lift₁ = Option.elim' u₁ (w ∘ some) :=
    funext fun o => by cases o <;> rfl
  have hl₂ (u₁ u₂ : ℝ) (w : Option α → ℝ) :
      Option.elim' u₂ (Option.elim' u₁ w) ∘ lift₂ = Option.elim' u₂ (w ∘ some) :=
    funext fun o => by cases o <;> rfl
  have hvec (u₁ u₂ : ℝ) (w : Option α → ℝ) :
      Option.elim' u₂ (Option.elim' u₁ w) ∘ relMap = ![u₁, u₂, w none] := by
    funext i
    match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  have hex := IsRealDefinable.exists_option (IsRealDefinable.exists_option
    (((hg₁.2.preimage_comp lift₁).inter (hg₂.2.preimage_comp lift₂)).inter
      (hR.preimage_comp relMap)))
  refine hex.congr fun w => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hl₁, hl₂, hvec,
    option_elim'_comp_some, Option.elim'_none]
  exact ⟨fun ⟨_, _, ⟨⟨hw, hu₁⟩, ⟨_, hu₂⟩⟩, hr⟩ =>
    ⟨hw, (hspec _ hw (w none)).mpr (by simpa only [← hu₁, ← hu₂] using hr)⟩,
    fun ⟨hw, hhy⟩ =>
    ⟨g₁ (w ∘ some), g₂ (w ∘ some), ⟨⟨hw, rfl⟩, ⟨hw, rfl⟩⟩, (hspec _ hw (w none)).mp hhy⟩⟩

theorem add {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x + g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_add, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem sub {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x - g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem neg {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => -g x) := by
  simpa only [zero_sub] using (const hg.1 0).sub hg

theorem mul {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x * g₂ x) :=
  binary_op hg₁ hg₂
    (IsRealDefinable.setOf_eq (MvPolynomial.X 0 * MvPolynomial.X 1) (MvPolynomial.X 2))
    fun _ _ _ => by
      simp only [Set.mem_ofPred_eq, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Quotient of two real-definable scalar functions (using Lean's `x / 0 = 0` convention). -/
theorem div {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinableOn D (fun x => g₁ x / g₂ x) := by
  have hR := ((IsRealDefinable.setOf_eq_zero (MvPolynomial.X (1 : Fin 3))).inter
    (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (2 : Fin 3)))).union
    ((IsRealDefinable.setOf_ne (MvPolynomial.X (1 : Fin 3)) 0).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2 * MvPolynomial.X 1) (MvPolynomial.X 0)))
  refine binary_op hg₁ hg₂ hR fun x _ y => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul, map_zero,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h0 : g₂ x = 0
  · simp only [h0, div_zero, true_and, ne_eq, not_true_eq_false, false_and, or_false, eq_comm]
  · simp only [h0, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact ⟨fun h => by rw [← h, div_mul_cancel₀ _ h0], fun h => (div_eq_iff h0).mpr h.symm⟩

/-- Absolute value of a real-definable scalar function. -/
theorem abs {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => |g x|) := by
  have hR := ((IsRealDefinable.setOf_nonneg (MvPolynomial.X (0 : Fin 3))).inter
    (IsRealDefinable.setOf_eq (MvPolynomial.X 2) (MvPolynomial.X 0))).union
    ((IsRealDefinable.setOf_lt (MvPolynomial.X (0 : Fin 3)) 0).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2) (-MvPolynomial.X 0)))
  refine binary_op hg hg hR fun x _ y => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_zero, map_neg,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val]
  by_cases h0 : 0 ≤ g x
  · rw [abs_of_nonneg h0]
    simp only [h0, true_and, not_lt.mpr h0, false_and, or_false, eq_comm]
  · have hlt : g x < 0 := lt_of_not_ge h0
    rw [abs_of_neg hlt]
    simp only [h0, false_and, hlt, true_and, false_or, eq_comm]

/-- Square root of a real-definable scalar function (using Lean's `Real.sqrt u = 0` for
`u ≤ 0`). -/
theorem sqrt {D : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinableOn D (fun x => Real.sqrt (g x)) := by
  have hR := ((IsRealDefinable.setOf_nonpos (MvPolynomial.X (0 : Fin 3))).inter
    (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (2 : Fin 3)))).union
    (((IsRealDefinable.setOf_pos (MvPolynomial.X (0 : Fin 3))).inter
      (IsRealDefinable.setOf_nonneg (MvPolynomial.X (2 : Fin 3)))).inter
      (IsRealDefinable.setOf_eq (MvPolynomial.X 2 * MvPolynomial.X 2) (MvPolynomial.X 0)))
  refine binary_op hg hg hR fun x _ y => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val, and_assoc]
  by_cases h0 : g x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos h0]
    simp only [h0, true_and, not_lt.mpr h0, false_and, or_false, eq_comm]
  · have hpos : 0 < g x := lt_of_not_ge h0
    simp only [h0, false_and, hpos, true_and, false_or]
    exact ⟨fun h => h ▸ ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt hpos.le⟩,
      fun ⟨hy, hsq⟩ => hsq ▸ Real.sqrt_mul_self hy⟩

theorem setOf_lt {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x < g₂ x} :=
  (IsRealDefinable.exists_pos (hg₂.sub hg₁).2).congr fun x => by
    simp only [Set.mem_ofPred_eq, option_elim'_comp_some, Option.elim'_none]
    exact ⟨fun ⟨_, hpos, hx, hy⟩ => ⟨hx, sub_pos.mp (hy.symm ▸ hpos)⟩,
      fun ⟨hx, hlt⟩ => ⟨g₂ x - g₁ x, sub_pos.mpr hlt, hx, rfl⟩⟩

theorem setOf_le {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x ≤ g₂ x} :=
  (IsRealDefinable.exists_option ((hg₂.sub hg₁).2.inter
    (IsRealDefinable.setOf_nonneg (MvPolynomial.X none)))).congr fun x => by
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, option_elim'_comp_some, Option.elim'_none,
      MvPolynomial.eval_X]
    exact ⟨fun ⟨_, ⟨hx, hy⟩, hnn⟩ => ⟨hx, sub_nonneg.mp (hy.symm ▸ hnn)⟩,
      fun ⟨hx, hle⟩ => ⟨g₂ x - g₁ x, ⟨hx, rfl⟩, sub_nonneg.mpr hle⟩⟩

theorem setOf_eq {D : Set (α → ℝ)} {g₁ g₂ : (α → ℝ) → ℝ}
    (hg₁ : IsRealDefinableOn D g₁) (hg₂ : IsRealDefinableOn D g₂) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ g₁ x = g₂ x} :=
  ((hg₁.setOf_le hg₂).inter (hg₂.setOf_le hg₁)).congr fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, le_antisymm h1 h2⟩,
      fun ⟨hx, heq⟩ => ⟨⟨hx, heq.le⟩, ⟨hx, heq.ge⟩⟩⟩

end IsRealDefinableOn

/-! ### Squared Euclidean distance, metric balls, norm, and topological closure -/

/-- Squared Euclidean distance `∑ i, (x i - y i) ^ 2` between vectors in `α → ℝ`. -/
def sqDist {α : Type u} [Fintype α] (x y : α → ℝ) : ℝ :=
  ∑ i : α, (x i - y i) ^ 2

theorem sqDist_apply {α : Type u} [Fintype α] (x y : α → ℝ) :
    sqDist x y = ∑ i : α, (x i - y i) ^ 2 := by
  unfold sqDist; rfl

theorem sqDist_nonneg {α : Type u} [Fintype α] (x y : α → ℝ) : 0 ≤ sqDist x y := by
  rw [sqDist_apply]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

scoped grind_pattern sqDist_nonneg => sqDist x y

theorem sqDist_eq_zero_iff {α : Type u} [Fintype α] {x y : α → ℝ} :
    sqDist x y = 0 ↔ x = y := by
  rw [sqDist_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff]

theorem sqDist_comm {α : Type u} [Fintype α] (x y : α → ℝ) : sqDist x y = sqDist y x := by
  sum_ring [sqDist_apply]

theorem isRealDefinableOn_sqDist {α : Type u} [Fintype α] :
    IsRealDefinableOn Set.univ (fun z : α ⊕ α → ℝ => sqDist (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  let p : MvPolynomial (α ⊕ α) ℝ :=
    ∑ i : α, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2
  refine (IsRealDefinableOn.eval_mvPolynomial IsRealDefinable.univ p).congr fun z _ => ?_
  simp only [p, map_sum, map_pow, map_sub, MvPolynomial.eval_X, sqDist_apply, Function.comp_apply]

theorem isRealDefinable_setOf_sqDist_lt {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable {x : α → ℝ | sqDist x c < r} := by
  let p : MvPolynomial α ℝ := ∑ i : α, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ 2
  refine (IsRealDefinable.setOf_lt p (MvPolynomial.C r)).congr fun x => ?_
  simp only [p, Set.mem_ofPred_eq, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sqDist_apply]

theorem isRealDefinable_setOf_sqDist_le {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable {x : α → ℝ | sqDist x c ≤ r} := by
  let p : MvPolynomial α ℝ := ∑ i : α, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ 2
  refine (IsRealDefinable.setOf_le p (MvPolynomial.C r)).congr fun x => ?_
  simp only [p, Set.mem_ofPred_eq, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sqDist_apply]

/-- Every open sup-norm ball `Metric.ball c r` in `α → ℝ` (`[Fintype α]`) is real-definable. -/
theorem isRealDefinable_ball {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable (Metric.ball c r) :=
  (IsRealDefinable.setOf_dist_lt MvPolynomial.X (fun i => MvPolynomial.C (c i))
    (MvPolynomial.C r)).congr fun x => by
    simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C, Metric.mem_ball]

/-- Every closed sup-norm ball `Metric.closedBall c r` in `α → ℝ` (`[Fintype α]`) is
real-definable. -/
theorem isRealDefinable_closedBall {α : Type u} [Fintype α] (c : α → ℝ) (r : ℝ) :
    IsRealDefinable (Metric.closedBall c r) :=
  (IsRealDefinable.setOf_dist_le MvPolynomial.X (fun i => MvPolynomial.C (c i))
    (MvPolynomial.C r)).congr fun x => by
    simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C, Metric.mem_closedBall]

private theorem pi_norm_eq_zero_or_exists {α : Type u} [Fintype α] (x : α → ℝ) :
    ‖x‖ = 0 ∨ ∃ i : α, ‖x‖ = |x i| := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact Or.inl (norm_eq_zero.mpr (Subsingleton.elim x 0))
  · obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun i : α => ‖x i‖) Finset.univ_nonempty
    refine Or.inr ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_) ?_⟩
    · simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- The sup-norm `x ↦ ‖x‖` on `α → ℝ` (`[Fintype α]`) is globally real-definable. -/
theorem isRealDefinableOn_norm {α : Type u} [Fintype α] :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => ‖x‖) := by
  refine ⟨IsRealDefinable.univ, ?_⟩
  have hle := IsRealDefinable.setOf_dist_le
    (fun i : α => MvPolynomial.X (some i : Option α)) (fun _ => 0) (MvPolynomial.X none)
  have hatt := (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (none : Option α))).union
    (IsRealDefinable.iUnion fun i : α =>
      (IsRealDefinable.setOf_eq (MvPolynomial.X (some i))
        (MvPolynomial.X (none : Option α))).union
      (IsRealDefinable.setOf_eq (-MvPolynomial.X (some i))
        (MvPolynomial.X (none : Option α))))
  refine (hle.inter hatt).congr fun z => ?_
  have hdist : dist (fun i => z (some i)) (fun _ : α => (0 : ℝ)) = ‖z ∘ some‖ :=
    dist_zero_right (z ∘ some)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
    Set.mem_univ, true_and, map_zero, map_neg, MvPolynomial.eval_X, hdist]
  constructor
  · rintro ⟨hnorm_le, hrzero | ⟨i, hi | hi⟩⟩
    · exact le_antisymm (hrzero ▸ hnorm_le) (hrzero ▸ norm_nonneg _)
    · have hle' : |z (some i)| ≤ ‖z ∘ some‖ := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_le_pi_norm (z ∘ some) i
      exact le_antisymm hnorm_le (hi ▸ (le_abs_self _).trans hle')
    · have hle' : |z (some i)| ≤ ‖z ∘ some‖ := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_le_pi_norm (z ∘ some) i
      exact le_antisymm hnorm_le (hi ▸ (neg_le_abs _).trans hle')
  · intro heq
    rw [← heq]
    refine ⟨le_rfl, ?_⟩
    rcases pi_norm_eq_zero_or_exists (z ∘ some) with h0 | ⟨i, hi⟩
    · exact Or.inl h0
    · refine Or.inr ⟨i, ?_⟩
      rcases le_or_gt 0 (z (some i)) with hnn | hneg
      · exact Or.inl (by rw [hi, Function.comp_apply, abs_of_nonneg hnn])
      · exact Or.inr (by rw [hi, Function.comp_apply, abs_of_neg hneg])

namespace IsRealDefinable

/-- The topological closure of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem closure {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.closure A) := by
  have := Fintype.ofFinite α
  have h := forall_pos (exists_sum ((hA.preimage_comp Sum.inr).inter
    (setOf_dist_lt (fun i => MvPolynomial.X (Sum.inl (some i)))
      (fun i => MvPolynomial.X (Sum.inr i)) (MvPolynomial.X (Sum.inl none)))))
  exact h.congr fun x => by
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
      Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some, MvPolynomial.eval_X,
      Metric.mem_closure_iff]

/-- The topological interior of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem interior {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.interior A) := by
  rw [interior_eq_compl_closure_compl]
  exact hA.compl.closure.compl

/-- The topological frontier of a real-definable set in `α → ℝ` (`[Finite α]`) is
real-definable. -/
theorem frontier {α : Type u} [Finite α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinable (_root_.frontier A) :=
  hA.closure.diff hA.interior

/-! ### Slice suprema, slice infima, and squared distance to a set -/

/-- The fiberwise supremum `x ↦ sSup {t : ℝ | Option.elim' t x ∈ E}` of a real-definable set
`E ⊆ (Option α → ℝ)` is globally real-definable (following Lean's `Real.sSup` convention returning
`0` on empty or unbounded-above slices). -/
theorem sSup_option {α : Type u} {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sSup {t : ℝ | Option.elim' t x ∈ E}) := by
  refine ⟨univ, ?_⟩
  let drop1 : Option α → Option (Option α) := Option.elim' none (fun a => some (some a))
  let drop2 : Option α → Option (Option (Option α)) :=
    Option.elim' none (fun a => some (some (some a)))
  have hNonempty := (exists_option hE).preimage_comp (some : α → Option α)
  have hUpper : IsRealDefinable {w : Option α → ℝ |
      ∀ t : ℝ, Option.elim' t (w ∘ some) ∈ E → t ≤ w none} := by
    refine (forall_option ((hE.preimage_comp drop1).imp
      (setOf_le (MvPolynomial.X none) (MvPolynomial.X (some none))))).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MvPolynomial.eval_X,
      Option.elim'_none, Option.elim'_some]
    refine forall_congr' fun t => imp_congr_left ?_
    exact iff_of_eq (congrArg (· ∈ E) (funext fun o => by cases o <;> rfl))
  have hBdd := (exists_option hUpper).preimage_comp (some : α → Option α)
  have hTight : IsRealDefinable {w : Option α → ℝ |
      ∀ u : ℝ, u < w none → ∃ t : ℝ, Option.elim' t (w ∘ some) ∈ E ∧ u < t} := by
    have h_ex := exists_option ((hE.preimage_comp drop2).inter
      (setOf_lt (MvPolynomial.X (some none)) (MvPolynomial.X none)))
    refine (forall_option ((setOf_lt (MvPolynomial.X none)
      (MvPolynomial.X (some none))).imp h_ex)).congr fun w => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, MvPolynomial.eval_X,
      Option.elim'_none, Option.elim'_some]
    refine forall_congr' fun u => imp_congr_right fun _ => exists_congr fun t =>
      and_congr_left fun _ =>
        iff_of_eq (congrArg (· ∈ E) (funext fun o => by cases o <;> rfl))
  have hGood := (hNonempty.inter hBdd).inter (hUpper.inter hTight)
  have hBad := (hNonempty.inter hBdd).compl.inter (setOf_eq_zero (MvPolynomial.X (none : Option α)))
  refine (hGood.union hBad).congr fun w => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
    Set.mem_ofPred_eq, Set.mem_univ, true_and, MvPolynomial.eval_X,
    Option.elim'_none, option_elim'_comp_some]
  set S : Set ℝ := {t : ℝ | Option.elim' t (w ∘ some) ∈ E}
  by_cases hNB : S.Nonempty ∧ BddAbove S
  · have hNB' : (∃ t, Option.elim' t (w ∘ some) ∈ E) ∧
        (∃ M, ∀ t, Option.elim' t (w ∘ some) ∈ E → t ≤ M) := hNB
    simp only [hNB', true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun ⟨hup, ht⟩ => le_antisymm (csSup_le hNB.1 hup) (le_of_not_gt fun hlt => by
      obtain ⟨t, htS, hgt⟩ := ht (sSup S) hlt
      exact not_lt_of_ge (le_csSup hNB.2 htS) hgt),
      fun heq => heq ▸ ⟨fun _ => le_csSup hNB.2, fun _ => exists_lt_of_lt_csSup hNB.1⟩⟩
  · have hNB' : ¬ ((∃ t, Option.elim' t (w ∘ some) ∈ E) ∧
        (∃ M, ∀ t, Option.elim' t (w ∘ some) ∈ E → t ≤ M)) := hNB
    simp only [hNB', false_and, not_false_eq_true, true_and, false_or,
      Real.sSup_def, dite_eq_right hNB, eq_comm]

/-- The fiberwise infimum `x ↦ sInf {t : ℝ | Option.elim' t x ∈ E}` of a real-definable set
`E ⊆ (Option α → ℝ)` is globally real-definable. -/
theorem sInf_option {α : Type u} {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sInf {t : ℝ | Option.elim' t x ∈ E}) := by
  have hnegE : IsRealDefinable {z : Option α → ℝ | Option.elim' (-z none) (z ∘ some) ∈ E} :=
    (hE.preimage_eval
      (Option.elim' (-MvPolynomial.X none) (fun a => MvPolynomial.X (some a)))).congr fun z =>
      iff_of_eq (congrArg (· ∈ E) (funext fun o => by
        cases o <;> simp only [Option.elim'_none, Option.elim'_some, map_neg,
          MvPolynomial.eval_X, Function.comp_apply]))
  refine (sSup_option hnegE).neg.congr fun x _ => ?_
  rw [Real.sInf_def]
  congr 1

/-- Squared Euclidean distance from `x : α → ℝ` to a real-definable set `A ⊆ (α → ℝ)` is globally
real-definable. -/
theorem infSqDist {α : Type u} [Fintype α] {A : Set (α → ℝ)} (hA : IsRealDefinable A) :
    IsRealDefinableOn Set.univ (fun x : α → ℝ => sInf ((sqDist x) '' A)) := by
  let p : MvPolynomial (Option α ⊕ α) ℝ :=
    ∑ i : α, (MvPolynomial.X (Sum.inl (some i)) - MvPolynomial.X (Sum.inr i)) ^ 2
  have hE : IsRealDefinable {z : Option α → ℝ |
      ∃ y : α → ℝ, y ∈ A ∧ sqDist (z ∘ some) y = z none} :=
    (exists_sum ((hA.preimage_comp Sum.inr).inter (setOf_eq p (X (Sum.inl none))))).congr
      fun z => by
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
          p, map_sum, map_pow, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr,
          sqDist_apply, Function.comp_apply]
  exact (sInf_option hE).congr fun _ _ => congrArg sInf rfl

end IsRealDefinable

/-! ### Right-hand limits, continuity loci, derivatives, and critical values -/

/-- The graph of right-hand limits at `0⁺` of a scalar real-definable function `g` on `D`. -/
theorem IsRealDefinableOn.tendsto_nhdsWithin_Ioi_graph {α : Type u}
    {D : Set (Option α → ℝ)} {g : (Option α → ℝ) → ℝ} (hg : IsRealDefinableOn D g) :
    IsRealDefinable {w : Option α → ℝ |
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Option.elim' ε (w ∘ some) ∈ D) ∧
      Filter.Tendsto (fun ε : ℝ => g (Option.elim' ε (w ∘ some)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (w none))} := by
  let projD : Option α → Option (Option (Option α)) :=
    Option.elim' none (fun a => some (some (some a)))
  let graphMap : Option (Option α) → Option (Option (Option (Option (Option α)))) :=
    Option.elim' none (Option.elim' (some none) (fun a => some (some (some (some (some a))))))
  have hprojD (w : Option α → ℝ) (δ ε : ℝ) :
      Option.elim' ε (Option.elim' δ w) ∘ projD = Option.elim' ε (w ∘ some) :=
    funext fun o => by cases o <;> rfl
  have hgraphMap (w : Option α → ℝ) (η δ ε v : ℝ) :
      Option.elim' v (Option.elim' ε (Option.elim' δ (Option.elim' η w))) ∘ graphMap =
        Option.elim' v (Option.elim' ε (w ∘ some)) :=
    funext fun o => by rcases o with _ | (_ | a) <;> rfl
  have hdom := IsRealDefinable.exists_pos (IsRealDefinable.forall_option
    (((IsRealDefinable.setOf_pos (X (none : Option (Option (Option α))))).inter
      (IsRealDefinable.setOf_lt (X none) (X (some none)))).imp (hg.1.preimage_comp projD)))
  have hex_v := IsRealDefinable.exists_option ((hg.2.preimage_comp graphMap).inter
    (IsRealDefinable.setOf_abs_sub_lt (X none)
      (X (some (some (some (some none))))) (X (some (some (some none))))))
  have htend := IsRealDefinable.forall_pos_exists_pos (IsRealDefinable.forall_option
    (((IsRealDefinable.setOf_pos (X (none : Option (Option (Option (Option α)))))).inter
      (IsRealDefinable.setOf_lt (X none) (X (some none)))).imp hex_v))
  refine (hdom.inter htend).congr fun w => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hprojD, hgraphMap,
    option_elim'_comp_some, Option.elim'_none, Option.elim'_some, MvPolynomial.eval_X, and_imp]
  refine and_congr_right fun ⟨δ₀, hδ₀, hD₀⟩ => ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun h η hη => ?_, fun h η hη => ?_⟩
  · obtain ⟨δ, hδ, hbody⟩ := h η hη
    refine ⟨δ, hδ, fun ε hε hlt => ?_⟩
    rw [Set.mem_Ioi] at hε
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hlt
    obtain ⟨v, ⟨_, hv⟩, hdist⟩ := hbody ε hε hlt
    exact hv ▸ hdist
  · obtain ⟨δ, hδ, hbody⟩ := h η hη
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun ε hε hlt => ?_⟩
    refine ⟨g (Option.elim' ε (w ∘ some)),
      ⟨hD₀ ε hε (lt_of_lt_of_le hlt (min_le_right _ _)), rfl⟩, hbody hε ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact lt_of_lt_of_le hlt (min_le_left _ _)

/-- If `g : (Option α → ℝ) → ℝ` is real-definable on `D` and converges as `ε → 0⁺` to `L x` for
every `x` in a real-definable set `V` (with `(x, ε) ∈ D` for sufficiently small `ε > 0`), then `L`
is real-definable on `V`. -/
theorem IsRealDefinableOn.lim_nhdsWithin_Ioi {α : Type u}
    {D : Set (Option α → ℝ)} {g : (Option α → ℝ) → ℝ} {V : Set (α → ℝ)} {L : (α → ℝ) → ℝ}
    (hg : IsRealDefinableOn D g) (hV : IsRealDefinable V)
    (hdom : ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Option.elim' ε x ∈ D)
    (hlim : ∀ x ∈ V, Filter.Tendsto (fun ε : ℝ => g (Option.elim' ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) :
    IsRealDefinableOn V L := by
  refine ⟨hV, ((hV.preimage_comp some).inter hg.tendsto_nhdsWithin_Ioi_graph).congr fun w => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hw, _, htend⟩ => ⟨hw, tendsto_nhds_unique (hlim _ hw) htend⟩,
    fun ⟨hw, hLw⟩ => ⟨hw, hdom _ hw, hLw ▸ hlim _ hw⟩⟩

/-- The set of points in `D` where a real-definable map `g : (α → ℝ) → (β → ℝ)` is continuous
within `D` is real-definable. -/
theorem IsRealDefinableFunOn.setOf_continuousWithinAt {α : Type u} {β : Type v}
    [Finite α] [Finite β] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hg : IsRealDefinableFunOn D g) :
    IsRealDefinable {x : α → ℝ | x ∈ D ∧ ContinuousWithinAt g D x} := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let V := (Option (Option (α ⊕ β)) ⊕ α) ⊕ β
  let gMap : α ⊕ β → V := Sum.elim (fun a => Sum.inl (Sum.inr a)) Sum.inr
  have hcomp (p : α ⊕ β → ℝ) (ε δ : ℝ) (y : α → ℝ) (vy : β → ℝ) :
      Sum.elim (Sum.elim (Option.elim' δ (Option.elim' ε p)) y) vy ∘ gMap = Sum.elim y vy :=
    funext fun ab => by cases ab <;> rfl
  have hex_vy := IsRealDefinable.exists_sum ((hg.2.preimage_comp gMap).inter
    (IsRealDefinable.setOf_dist_lt
      (fun j : β => MvPolynomial.X (Sum.inr j : V))
      (fun j : β => MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inr j))))))
      (MvPolynomial.X (Sum.inl (Sum.inl (some none))))))
  have hclose_y := IsRealDefinable.setOf_dist_lt
    (fun i : α => MvPolynomial.X (Sum.inr i : Option (Option (α ⊕ β)) ⊕ α))
    (fun i : α => MvPolynomial.X (Sum.inl (some (some (Sum.inl i)))))
    (MvPolynomial.X (Sum.inl none))
  have hfor_ε := IsRealDefinable.forall_pos_exists_pos (IsRealDefinable.forall_sum
    (((hg.1.preimage_comp Sum.inr).inter hclose_y).imp hex_vy))
  refine (IsRealDefinable.exists_sum (hg.2.inter hfor_ε)).congr fun x => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hcomp, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some,
    MvPolynomial.eval_X, and_imp]
  refine ⟨fun ⟨vx, ⟨hx, hgx⟩, hcont⟩ => ⟨hx, Metric.continuousWithinAt_iff.mpr fun ε hε => ?_⟩,
    fun ⟨hx, hcont⟩ => ⟨g x, ⟨hx, rfl⟩, fun ε hε => ?_⟩⟩
  · obtain ⟨δ, hδ, hbody⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hyD hdy => ?_⟩
    obtain ⟨vy, ⟨_, hgy⟩, hvy⟩ := hbody y hyD hdy
    rwa [hgy, hgx]
  · obtain ⟨δ, hδ, hbody⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    exact ⟨δ, hδ, fun y hyD hdy => ⟨g y, ⟨hyD, rfl⟩, hbody hyD hdy⟩⟩

/-- On an open real-definable set `O`, the locus where a real-definable map is continuous is
real-definable. -/
theorem IsRealDefinableFunOn.setOf_continuousAt_of_isOpen {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hg : IsRealDefinableFunOn O g) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ ContinuousAt g x} :=
  hg.setOf_continuousWithinAt.congr fun x => by
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hx => continuousWithinAt_iff_continuousAt (hO.mem_nhds hx)

/-! ### Fréchet derivatives and critical values -/

/-- Continuous linear map `(α → ℝ) →L[ℝ] (β → ℝ)` represented by a matrix `M : β × α → ℝ`. -/
private noncomputable def matrixToCLM {α : Type u} {β : Type v} [Fintype α]
    (M : β × α → ℝ) : (α → ℝ) →L[ℝ] (β → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v j => ∑ i : α, M (j, i) * v i
      map_add' := fun u v => by
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext j
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

private theorem matrixToCLM_apply {α : Type u} {β : Type v} [Fintype α]
    (M : β × α → ℝ) (v : α → ℝ) (j : β) :
    matrixToCLM M v j = ∑ i : α, M (j, i) * v i := rfl

private theorem clm_eq_matrixToCLM {α : Type u} {β : Type v} [Fintype α]
    [DecidableEq α] (L : (α → ℝ) →L[ℝ] (β → ℝ)) :
    L = matrixToCLM (fun p : β × α => L (Pi.single p.2 1) p.1) := by
  ext v j
  rw [matrixToCLM_apply]
  have hv : v = ∑ i : α, v i • Pi.single i (1 : ℝ) := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem pi_norm_le_mul_pi_norm_iff {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {ε : ℝ} (hε : 0 < ε) (v : β → ℝ) (h : α → ℝ) :
    ‖v‖ ≤ ε * ‖h‖ ↔ ∀ j : β, v j = 0 ∨ ∃ i : α, (v j) ^ 2 ≤ ε ^ 2 * (h i) ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg h))]
  refine forall_congr' fun j => ?_
  simp only [Real.norm_eq_abs, ← mul_pow, sq_le_sq, abs_mul, abs_of_pos hε]
  constructor
  · intro hv
    rcases pi_norm_eq_zero_or_exists h with h0 | ⟨i, hi⟩
    · exact Or.inl (abs_eq_zero.mp (le_antisymm (by simpa only [h0, mul_zero] using hv)
        (abs_nonneg _)))
    · exact Or.inr ⟨i, hi ▸ hv⟩
  · rintro (hv0 | ⟨i, hi⟩)
    · rw [hv0, abs_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    · exact hi.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h i) hε.le)

/-- For an open real-definable set `O ⊆ (α → ℝ)` and a real-definable map `Φ : (α → ℝ) → (β → ℝ)`,
the graph of its Fréchet derivative matrix
`{(x, M) | x ∈ O ∧ HasFDerivAt Φ (matrixToCLM M) x}` is real-definable. -/
private theorem hasFDerivAt_matrix_graph {α : Type u} {β : Type v} [Fintype α] [Finite β]
    {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {p : α ⊕ (β × α) → ℝ |
      p ∘ Sum.inl ∈ O ∧ HasFDerivAt Φ (matrixToCLM (p ∘ Sum.inr)) (p ∘ Sum.inl)} := by
  have := Fintype.ofFinite β
  let Q := (α ⊕ (β × α)) ⊕ β
  let W := (Option (Option Q) ⊕ α) ⊕ β
  let shiftEval : α ⊕ β → MvPolynomial W ℝ :=
    Sum.elim
      (fun a => MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inl (Sum.inl a)))))) +
        MvPolynomial.X (Sum.inl (Sum.inr a)))
      (fun b => MvPolynomial.X (Sum.inr b))
  let diffPoly (j : β) : MvPolynomial W ℝ :=
    MvPolynomial.X (Sum.inr j) -
      MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inr j))))) -
      ∑ i : α, MvPolynomial.X (Sum.inl (Sum.inl (some (some (Sum.inl (Sum.inr (j, i))))))) *
        MvPolynomial.X (Sum.inl (Sum.inr i))
  have hbound_vy := IsRealDefinable.iInter fun j : β =>
    (IsRealDefinable.setOf_eq_zero (diffPoly j)).union
      (IsRealDefinable.iUnion fun i : α =>
        IsRealDefinable.setOf_le ((diffPoly j) ^ 2)
          ((MvPolynomial.X (Sum.inl (Sum.inl (some none)))) ^ 2 *
            (MvPolynomial.X (Sum.inl (Sum.inr i))) ^ 2))
  have hex_vy := IsRealDefinable.exists_sum ((hΦ.2.preimage_eval shiftEval).inter hbound_vy)
  have hh_small := IsRealDefinable.setOf_dist_lt
    (fun i : α => MvPolynomial.X (Sum.inr i : Option (Option Q) ⊕ α))
    (fun _ => 0) (MvPolynomial.X (Sum.inl none))
  have hfor_ε := IsRealDefinable.forall_pos_exists_pos
    (IsRealDefinable.forall_sum (hh_small.imp hex_vy))
  have hshift (p : α ⊕ (β × α) → ℝ) (vx : β → ℝ) (ε δ : ℝ) (h : α → ℝ) (vy : β → ℝ) :
      (fun ab => MvPolynomial.eval
        (Sum.elim (Sum.elim (Option.elim' δ (Option.elim' ε (Sum.elim p vx))) h) vy)
        (shiftEval ab)) = Sum.elim (p ∘ Sum.inl + h) vy := funext fun ab => by
    cases ab <;> simp only [shiftEval, Sum.elim_inl, Sum.elim_inr, map_add,
      MvPolynomial.eval_X, Option.elim'_some, Pi.add_apply, Function.comp_apply]
  refine (IsRealDefinable.exists_sum
    ((hΦ.2.preimage_comp (Sum.map Sum.inl id : α ⊕ β → Q)).inter hfor_ε)).congr fun p => ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
    Set.mem_union, Set.mem_iUnion, diffPoly, Sum.elim_inl, Sum.elim_inr, Option.elim'_none,
    MvPolynomial.eval_X, map_sub, map_sum, map_pow, map_mul, map_zero]
  refine ⟨fun ⟨vx, ⟨hpO, hΦx⟩, hderiv⟩ => ⟨hpO, ?_⟩,
    fun ⟨hpO, hfd⟩ => ⟨Φ (p ∘ Sum.inl), ⟨hpO, rfl⟩, ?_⟩⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbody⟩ := hderiv ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hh => ?_⟩
    obtain ⟨vy, ⟨_, hΦxh⟩, hvy⟩ := hbody h hh
    have hΦxh' : Φ (p ∘ Sum.inl + h) = vy := by
      simpa only [hshift, Sum.elim_comp_inl, Sum.elim_comp_inr] using hΦxh
    have hΦx' : Φ (p ∘ Sum.inl) = vx := hΦx
    rw [pi_norm_le_mul_pi_norm_iff hε]
    intro j
    simpa only [W, Q, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Option.elim'_none,
      Option.elim'_some, Pi.sub_apply, matrixToCLM_apply, hΦxh', hΦx', Function.comp_apply]
      using hvy j
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
    obtain ⟨δ₀, hδ₀, hballO⟩ := Metric.isOpen_iff.mp hO (p ∘ Sum.inl) hpO
    intro ε hε
    obtain ⟨δ₁, hδ₁, hbody⟩ := Metric.eventually_nhds_iff.mp (hfd hε)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun h hh => ?_⟩
    have hxhO : p ∘ Sum.inl + h ∈ O := hballO (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      exact lt_of_lt_of_le hh (min_le_left _ _))
    have hle := (pi_norm_le_mul_pi_norm_iff hε _ _).mp
      (hbody (lt_of_lt_of_le hh (min_le_right _ _)))
    refine ⟨Φ (p ∘ Sum.inl + h), ?_, fun j => ?_⟩
    · rw [hshift, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hxhO, rfl⟩
    · simpa only [W, Q, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Option.elim'_none,
        Option.elim'_some, Pi.sub_apply, matrixToCLM_apply, Function.comp_apply] using hle j

/-- On an open real-definable set `O`, the locus where a real-definable map `Φ : (α → ℝ) → (β → ℝ)`
is Fréchet differentiable is real-definable. -/
theorem IsRealDefinableFunOn.setOf_differentiableAt {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ DifferentiableAt ℝ Φ x} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine (IsRealDefinable.exists_sum (hasFDerivAt_matrix_graph hO hΦ)).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨_, hxO, hfd⟩ => ⟨hxO, hfd.differentiableAt⟩,
    fun ⟨hxO, L, hL⟩ => ⟨fun p => L (Pi.single p.2 1) p.1, hxO, clm_eq_matrixToCLM L ▸ hL⟩⟩

/-- On an open real-definable set `O`, the Fréchet derivative matrix
`x ↦ (fderiv ℝ Φ x (Pi.single i 1) j)` of a real-definable map `Φ : (α → ℝ) → (β → ℝ)` is
real-definable on `O` (following Mathlib's `fderiv = 0` convention at non-differentiable points). -/
theorem IsRealDefinableFunOn.fderivMatrix {α : Type u} {β : Type v}
    [Finite α] [Finite β] [DecidableEq α] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinableFunOn O (fun x (p : β × α) => fderiv ℝ Φ x (Pi.single p.2 1) p.1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine ⟨hΦ.1, ?_⟩
  have hndiff := ((hΦ.1.diff (hΦ.setOf_differentiableAt hO)).preimage_comp Sum.inl).inter
    (IsRealDefinable.setOf_forall_eval_eq (fun p : β × α => MvPolynomial.X (Sum.inr p))
      (fun _ => 0))
  refine ((hasFDerivAt_matrix_graph hO hΦ).union hndiff).congr fun z => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq,
    MvPolynomial.eval_X, map_zero, not_and]
  constructor
  · rintro (⟨hzO, hfd⟩ | ⟨⟨hzO, hnd⟩, hz0⟩)
    · refine ⟨hzO, funext fun p => ?_⟩
      rw [hfd.fderiv, matrixToCLM_apply, Finset.sum_eq_single p.2]
      · simp only [Pi.single_eq_same, mul_one, Function.comp_apply]
      · intro i _ hi
        simp only [Pi.single_eq_of_ne hi, mul_zero]
      · exact fun h => absurd (Finset.mem_univ p.2) h
    · refine ⟨hzO, ?_⟩
      rw [fderiv_zero_of_not_differentiableAt (hnd hzO)]
      exact hz0.symm
  · rintro ⟨hzO, heq⟩
    by_cases hd : DifferentiableAt ℝ Φ (z ∘ Sum.inl)
    · exact Or.inl ⟨hzO, by
        have hfd := hd.hasFDerivAt
        rwa [clm_eq_matrixToCLM (fderiv ℝ Φ (z ∘ Sum.inl)), heq] at hfd⟩
    · exact Or.inr ⟨⟨hzO, fun _ => hd⟩, funext fun p => by
        change (z ∘ Sum.inr) p = 0
        rw [← congrFun heq p, fderiv_zero_of_not_differentiableAt hd]
        rfl⟩

/-- On an open real-definable set `O`, the directional partial derivative
`x ↦ fderiv ℝ g x (Pi.single i 1)` of a scalar real-definable function `g : (α → ℝ) → ℝ` is
real-definable on `O`. -/
theorem IsRealDefinableOn.fderiv_single {α : Type u} [Finite α] [DecidableEq α]
    {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hO : IsOpen O) (hg : IsRealDefinableOn O g) (i : α) :
    IsRealDefinableOn O (fun x => fderiv ℝ g x (Pi.single i 1)) := by
  have := Fintype.ofFinite α
  have hf := (isRealDefinableOn_iff_funOn.mp hg).fderivMatrix hO
  have hmat := (IsRealDefinableFunOn.iff_forall_coord.mp hf).2 ((), i)
  refine hmat.congr fun x _ => ?_
  by_cases hd : DifferentiableAt ℝ (fun y (_ : Unit) => g y) x
  · have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (Pi.single i 1)) hfd).symm
  · have hnd : ¬ DifferentiableAt ℝ g x := fun h => hd (differentiableAt_pi.mpr fun _ => h)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    rfl

/-- On an open real-definable set `O`, the partial derivative
`x ↦ deriv (fun t => g (Function.update x i t)) (x i)` of a scalar real-definable function
`g : (α → ℝ) → ℝ` is real-definable on `O`. -/
theorem IsRealDefinableOn.partialDeriv {α : Type u} [Finite α] [DecidableEq α]
    {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ} (hO : IsOpen O) (hg : IsRealDefinableOn O g) (i : α) :
    IsRealDefinableOn O (fun x => deriv (fun t => g (Function.update x i t)) (x i)) := by
  have := Fintype.ofFinite α
  have hLim (s : ℝ) : IsRealDefinable {w : Option α → ℝ |
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        w ∘ some ∈ O ∧ Function.update (w ∘ some) i (w (some i) + s * ε) ∈ O) ∧
      Filter.Tendsto (fun ε : ℝ =>
        (g (Function.update (w ∘ some) i (w (some i) + s * ε)) - g (w ∘ some)) / (s * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (w none))} := by
    let shift : α → MvPolynomial (Option α) ℝ := fun a =>
      if a = i then MvPolynomial.X (some i) + MvPolynomial.C s * MvPolynomial.X none
      else MvPolynomial.X (some a)
    have hshift (z : Option α → ℝ) :
        (fun a => MvPolynomial.eval z (shift a)) =
          Function.update (z ∘ some) i (z (some i) + s * z none) := funext fun a => by
      simp only [shift, Function.update]
      split_ifs with ha
      · subst ha
        simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      · simp only [MvPolynomial.eval_X, Function.comp_apply]
    let Ds : Set (Option α → ℝ) :=
      {z | z ∘ some ∈ O ∧ Function.update (z ∘ some) i (z (some i) + s * z none) ∈ O}
    have hDs : IsRealDefinable Ds :=
      ((hg.1.preimage_comp some).inter (hg.1.preimage_eval shift)).congr fun z => by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hshift, Ds]
    have hg1 : IsRealDefinableOn Ds
        (fun z => g (Function.update (z ∘ some) i (z (some i) + s * z none))) :=
      (hg.comp_fun (IsRealDefinableFunOn.eval_mvPolynomial hDs shift) fun z hz => by
        simpa only [hshift] using hz.2).congr fun z _ => by simp only [Function.comp_apply, hshift]
    have hg0 : IsRealDefinableOn Ds (fun z => g (z ∘ some)) :=
      (hg.comp_fun (IsRealDefinableFunOn.eval_mvPolynomial hDs fun a => X (some a))
        fun z hz => by simpa only [eval_X, Function.comp_def] using hz.1).congr
        fun z _ => by simp only [Function.comp_apply, eval_X, Function.comp_def]
    have hq := (hg1.sub hg0).div
      ((IsRealDefinableOn.const hDs s).mul (IsRealDefinableOn.coord hDs none))
    exact hq.tendsto_nhdsWithin_Ioi_graph.congr fun w => by
      simp only [Set.mem_ofPred_eq, Ds, option_elim'_comp_some, Option.elim'_none,
        Option.elim'_some, Function.comp_apply]
  have hHasDeriv : IsRealDefinable {w : Option α → ℝ |
      w ∘ some ∈ O ∧
      HasDerivAt (fun t => g (Function.update (w ∘ some) i t)) (w none) (w (some i))} := by
    refine (((hg.1.preimage_comp some).inter (hLim 1)).inter (hLim (-1))).congr fun w => ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hneg (s t : Set ℝ) (hst : ∀ x ∈ s, -x ∈ t) :
        Filter.Tendsto (Neg.neg : ℝ → ℝ) (nhdsWithin 0 s) (nhdsWithin 0 t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((show Filter.Tendsto (Neg.neg : ℝ → ℝ) (nhds 0) (nhds 0) by
          simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hst)
    have hdom (hwO : w ∘ some ∈ O) (s : ℝ) (hs : |s| = 1) :
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
          w ∘ some ∈ O ∧ Function.update (w ∘ some) i (w (some i) + s * ε) ∈ O := by
      obtain ⟨δ₀, hδ₀, hballO⟩ := Metric.isOpen_iff.mp hO (w ∘ some) hwO
      refine ⟨δ₀, hδ₀, fun ε hε hlt => ⟨hwO, hballO (by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
        intro j
        by_cases hj : j = i
        · subst hj
          simpa only [Function.update_self, Real.dist_eq, Function.comp_apply,
            add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_pos hε] using hlt
        · simpa only [Function.update_of_ne hj, dist_self] using hδ₀)⟩⟩
    let f (t : ℝ) : ℝ := g (Function.update (w ∘ some) i t)
    have hf0 : f (w (some i)) = g (w ∘ some) := congrArg g (Function.update_eq_self i (w ∘ some))
    have hiff : HasDerivAt f (w none) (w (some i)) ↔
        Filter.Tendsto (fun ε : ℝ => (f (w (some i) + 1 * ε) - g (w ∘ some)) / (1 * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (w none)) ∧
        Filter.Tendsto (fun ε : ℝ => (f (w (some i) + (-1) * ε) - g (w ∘ some)) / ((-1) * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (w none)) := by
      rw [hasDerivAt_iff_tendsto_slope_zero, ← Set.Iio_union_Ioi, nhdsWithin_union,
        Filter.tendsto_sup, and_comm]
      simp only [smul_eq_mul, inv_mul_eq_div, one_mul, neg_one_mul, hf0]
      exact and_congr_right fun _ =>
        ⟨fun h => h.comp (hneg (Set.Ioi 0) (Set.Iio 0) fun _ hx =>
            Set.mem_Iio.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hx))),
          fun h => by
            simpa only [Function.comp_def, neg_neg] using
              Filter.Tendsto.comp h (hneg (Set.Iio 0) (Set.Ioi 0) fun _ hx =>
                Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx)))⟩
    exact ⟨fun ⟨⟨hwO, _, h1⟩, _, h2⟩ => ⟨hwO, hiff.mpr ⟨h1, h2⟩⟩,
      fun ⟨hwO, hd⟩ =>
        let ⟨h1, h2⟩ := hiff.mp hd
        ⟨⟨hwO, hdom hwO 1 (by norm_num), h1⟩, hdom hwO (-1) (by norm_num), h2⟩⟩
  refine ⟨hg.1, ?_⟩
  have hdiffAt : IsRealDefinable {x : α → ℝ |
      x ∈ O ∧ DifferentiableAt ℝ (fun t => g (Function.update x i t)) (x i)} :=
    (IsRealDefinable.exists_option hHasDeriv).congr fun x => by
      simp only [Set.mem_ofPred_eq, option_elim'_comp_some, Option.elim'_none, Option.elim'_some]
      exact ⟨fun ⟨_, hO, hL⟩ => ⟨hO, hL.differentiableAt⟩, fun ⟨hO, hd⟩ => ⟨_, hO, hd.hasDerivAt⟩⟩
  have hndiff := ((hg.1.diff hdiffAt).preimage_comp some).inter
    (IsRealDefinable.setOf_eq_zero (MvPolynomial.X (none : Option α)))
  refine (hHasDeriv.union hndiff).congr fun w => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq,
    MvPolynomial.eval_X, Function.comp_apply, not_and]
  constructor
  · rintro (⟨hwO, hL⟩ | ⟨⟨hwO, hnd⟩, hw0⟩)
    · exact ⟨hwO, hL.deriv⟩
    · exact ⟨hwO, by rw [deriv_zero_of_not_differentiableAt (hnd hwO), hw0]⟩
  · rintro ⟨hwO, heq⟩
    by_cases hd : DifferentiableAt ℝ (fun t => g (Function.update (w ∘ some) i t)) (w (some i))
    · exact Or.inl ⟨hwO, heq ▸ hd.hasDerivAt⟩
    · exact Or.inr ⟨⟨hwO, fun _ => hd⟩, by rw [← heq, deriv_zero_of_not_differentiableAt hd]⟩

/-- On an open real-definable set `O`, the critical-point set
`{x ∈ O | ¬ Function.Surjective (fderiv ℝ Φ x)}` of a real-definable map `Φ : (α → ℝ) → (β → ℝ)`
is unconditionally real-definable. -/
theorem IsRealDefinableFunOn.setOf_not_surjective_fderiv {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {x : α → ℝ | x ∈ O ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hNotSurjMat : IsRealDefinable {M : β × α → ℝ | ¬ Function.Surjective (matrixToCLM M)} := by
    let P (j : β) : MvPolynomial (((β × α) ⊕ β) ⊕ α) ℝ :=
      ∑ i : α, MvPolynomial.X (Sum.inl (Sum.inl (j, i))) * MvPolynomial.X (Sum.inr i)
    have hneq := IsRealDefinable.iUnion fun j : β =>
      IsRealDefinable.setOf_ne (P j) (MvPolynomial.X (Sum.inl (Sum.inr j)))
    refine (IsRealDefinable.exists_sum (IsRealDefinable.forall_sum hneq)).congr fun M => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sum.elim_inl, Sum.elim_inr,
      P, map_sum, map_mul, MvPolynomial.eval_X, Function.Surjective, not_forall, not_exists,
      ne_eq, funext_iff]
    rfl
  refine ((hΦ.fderivMatrix hO).preimage hNotSurjMat).congr fun x => ?_
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ => by rw [← clm_eq_matrixToCLM (fderiv ℝ Φ x)]

/-- On an open real-definable set `O`, the critical-value set
`{y : β → ℝ | ∃ x ∈ O, Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)}` of a real-definable map
`Φ : (α → ℝ) → (β → ℝ)` is unconditionally real-definable.

Consequently, `RealDefinableFacts.sard` needs to assume only the classical empty-interior
conclusion (Sard's theorem), not real-definability of the critical-value set. -/
theorem IsRealDefinableFunOn.criticalValues {α : Type u} {β : Type v}
    [Finite α] [Finite β] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hΦ : IsRealDefinableFunOn O Φ) :
    IsRealDefinable {y : β → ℝ | ∃ x ∈ O, Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} := by
  refine (hΦ.image (hΦ.setOf_not_surjective_fderiv hO) fun _ hx => hx.1).congr fun y => ?_
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun _ => by grind

end Cslib
