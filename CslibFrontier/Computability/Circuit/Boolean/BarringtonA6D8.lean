/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Ring

/-!
# Decoupled `D₈ ≤ A₆` central-commutator engine and alternating NNF compilation

This module formalizes the zero-table width-6 alternating-group engine and alternating formula
compiler over the double-transposition involution conjugacy class `C_{2,2}` (`|C_{2,2}| = 45`) of
`A₆ = alternatingGroup (Fin 6)` (building on `Cslib.BranchingPrograms.MonoidProgram` and
`Cslib.Circuits.Formula` [Barrington1989]):

1. **Abstract `D₈ ≤ G` decoupled `4 × 8` central-commutator master lemma (`DihedralEightData`):**
   In any group `G` containing involutions `g₀, h₀` with `(g₀ * h₀) ^ 4 = 1` and
   `(g₀ * h₀) ^ 2 ≠ 1`, let `a = ⁅g₀, h₀⁆ = (g₀ * h₀) ^ 2`. Partitioning
   `L₀ = {1, a}`, `L₁ = {g₀, g₀ * a}`, `R₀ = L₀ ∪ L₁`, and `R₁ = h₀ • R₀` gives
   `⁅x, y⁆ = a` when `x ∈ L₁` and `y ∈ R₁`, and `⁅x, y⁆ = 1` for all other pairs in
   `(L₀ ∪ L₁) × (R₀ ∪ R₁)`. Left multiplication by `g₀` swaps `L₀ ↔ L₁`, and left multiplication
   by `h₀` swaps `R₀ ↔ R₁`.
2. **Exact `A₆` instantiation inside `C_{2,2}` (`card_doubleTransposition_a6`, `ChannelSpec`):**
   `A₆` is the smallest alternating group containing `D₈` (since `8 ∤ 60 = |A₅|`, proved in
   `not_exists_dihedralEightData_a5`). Seven explicit involutions `a₆, g₀, h₀, c₁, c₂, d₁, d₂` in
   the single 45-element `A₆`-conjugacy class `C_{2,2}` give two independent channels (Left and
   Right), each supporting five zero-overhead computable constructors (`chanVar`, `chanAnd2`,
   `chanOr2`, `chanAndOr2`, `chanOrAnd2`) on arbitrary **non-empty** input programs. Combining
   two channels by `[u_L, u_R]` yields all `5 × 5 = 25` two-sided gadgets of exact length
   `2 * |u_L| + 2 * |u_R|`, including unit length-12 `AND₄` (with every non-identity branch letter
   in `C_{2,2}`) and unit length-20 `gadgetAnd2Or2Or2` for
   `x₀ && (y₁ || y₂) && (x₁ && (z₁ || z₂))`. Note that general `or`-channel gadgets use `mulLeft`,
   which keeps every instruction in `A₆` (for example `h₀ * d₁` has cycle type `{4, 2}`).
3. **Zero-table alternating NNF bound (`exists_a6_program_of_isConstFreeAltNNF`):**
   Every constant-free alternating NNF De Morgan formula of binary-gate depth `d` (no `and` has
   an `and` child and no `or` has an `or` child, balanced or unbalanced) compiles computably to a
   non-empty `A₆`-program `σ`-computing it (for any `σ ∈ C_{2,2}`) with length obeying the pure
   integer recurrence inequality `rd ^ d * |P| ≤ 2 * rn ^ d` whenever `3 * rd ≤ rn` and
   `4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3`. In particular, for `(rn, rd) = (3043, 1000)`
   (approximating the unique positive root `r₆ ≈ 3.0428` of `r₆ ^ 3 = 4 * r₆ + 16`),
   `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. Balanced alternating
   formulas of depths `0, 1, 2, 3, 4, 5` achieve exact lengths `1, 4, 12, 32, 112, 320`.
4. **One-way `{NAND}`-only inclusion and equal-depth caveat (`NandFormula`):**
   Every constant-free `{NAND}`-only formula of depth `d` converts to a constant-free alternating
   NNF formula of exact depth `d`, inheriting the `1000 ^ d * |P| ≤ 2 * 3043 ^ d` bound. The
   reverse equal-depth inclusion for positive-leaf `{NAND}` formulas fails (`x₀ && x₁` is not
   computed by any depth-`≤ 1` positive-leaf `NandFormula 2`). Standalone constants `false` and
   `true` trivially compile to lengths `0` and `1` (the latter requiring `[NeZero n]`);
   constant-folding arbitrary formulas can break strict alternation.

## Background and attribution

This development is an original formalization of a decoupled `D₈ ≤ A₆` central-commutator
compiler over `C_{2,2}`, building on the permutation branching-program framework of
[Barrington1989] and the bounded-width algebraic/formula-simulation lineage of
[Cleve1991] and [BenOrCleve1992].

## Main definitions

* `Cslib.Circuits.Boolean.BarringtonA6D8.DihedralEightData`: dihedral-8 generators in any group.
* `Cslib.Circuits.Boolean.BarringtonA6D8.IsDoubleTransposition`: cycle type `{2, 2}` in `S₆`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.ChannelSpec`: Left/Right `D₈ ≤ A₆` channel parameters.
* `Cslib.Circuits.Boolean.BarringtonA6D8.IsConstFreeAltNNF`: constant-free alternating NNF
  predicate on canonical `Cslib.Circuits.Formula Boolean.signature n`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.compileAltNNF`: computable alternating NNF compiler.
* `Cslib.Circuits.Boolean.BarringtonA6D8.NandFormula`: constant-free positive-leaf `{NAND}`
  formulas.

## Main results

* `Cslib.Circuits.Boolean.BarringtonA6D8.DihedralEightData.commutator_eq_ite`:
  the decoupled `4 × 8` central-commutator master lemma.
* `Cslib.Circuits.Boolean.BarringtonA6D8.card_doubleTransposition_a6`: `|C_{2,2}| = 45`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.not_exists_dihedralEightData_a5`: `A₅` contains no `D₈`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_a6_program_of_isConstFreeAltNNF`:
  `1000 ^ d * |P| ≤ 2 * 3043 ^ d` for every target `σ ∈ C_{2,2}` in `A₆`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_perm6_program_of_isConstFreeAltNNF`:
  width-6 `Equiv.Perm (Fin 6)` corollary.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_a6_program_of_nandFormula`:
  forward depth-preserving compilation for constant-free `{NAND}`-only formulas.
* `Cslib.Circuits.Boolean.BarringtonA6D8.not_exists_nandFormula_depth_le_one_and2`:
  equal-depth converse caveat for positive-leaf `{NAND}` formulas.

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of
  Registers*][BenOrCleve1992]
* [R. Cleve, *Towards optimal simulations of formulas by bounded-width programs*][Cleve1991]
-/

public section

namespace Cslib.Circuits.Boolean.BarringtonA6D8

open Equiv Equiv.Perm Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open scoped commutatorElement

/-! ### Section 1: Abstract `D₈ ≤ G` decoupled `4 × 8` central-commutator master lemma -/

/-- Involutory generators `g₀, h₀` of a dihedral subgroup of order `8` inside any group `G`:
`g₀² = h₀² = (g₀ h₀)⁴ = 1` and `(g₀ h₀)² ≠ 1`. -/
structure DihedralEightData (G : Type*) [Group G] where
  /-- First involution generator (left channel swap). -/
  g₀ : G
  /-- Second involution generator (right channel swap). -/
  h₀ : G
  /-- `g₀` has order dividing `2`. -/
  g₀_mul_self : g₀ * g₀ = 1
  /-- `h₀` has order dividing `2`. -/
  h₀_mul_self : h₀ * h₀ = 1
  /-- `g₀ * h₀` has order dividing `4`. -/
  gh_pow_four : (g₀ * h₀) ^ 4 = 1
  /-- `(g₀ * h₀)² ≠ 1`, ensuring exact order `8` for `⟨g₀, h₀⟩`. -/
  gh_sq_ne_one : (g₀ * h₀) ^ 2 ≠ 1

namespace DihedralEightData

variable {G : Type*} [Group G] (D : DihedralEightData G)

/-- The non-identity central involution `a = ⁅g₀, h₀⁆` of `D₈`. -/
@[expose] def center : G :=
  ⁅D.g₀, D.h₀⁆

private theorem g₀_inv : D.g₀⁻¹ = D.g₀ :=
  inv_eq_of_mul_eq_one_right D.g₀_mul_self

private theorem h₀_inv : D.h₀⁻¹ = D.h₀ :=
  inv_eq_of_mul_eq_one_right D.h₀_mul_self

private theorem center_eq_sq : D.center = (D.g₀ * D.h₀) ^ 2 := by
  rw [center, commutatorElement_def, D.g₀_inv, D.h₀_inv, sq, mul_assoc]

/-- The central element `a` is not `1`. -/
theorem center_ne_one : D.center ≠ 1 :=
  D.center_eq_sq ▸ D.gh_sq_ne_one

/-- `a * a = 1`. -/
theorem center_mul_self : D.center * D.center = 1 := by
  rw [D.center_eq_sq, ← pow_add]
  exact D.gh_pow_four

private theorem center_inv : D.center⁻¹ = D.center :=
  inv_eq_of_mul_eq_one_right D.center_mul_self

private theorem center_eq_hg_sq : D.center = (D.h₀ * D.g₀) ^ 2 := by
  rw [← D.center_inv, D.center_eq_sq, ← inv_pow, mul_inv_rev, D.g₀_inv, D.h₀_inv]

private theorem center_mul_g₀ : D.center * D.g₀ = D.g₀ * D.center := by
  conv_lhs => rw [D.center_eq_sq, sq]
  conv_rhs => rw [D.center_eq_hg_sq, sq]
  simp only [mul_assoc]

private theorem center_mul_h₀ : D.center * D.h₀ = D.h₀ * D.center := by
  conv_lhs => rw [D.center_eq_hg_sq, sq]
  conv_rhs => rw [D.center_eq_sq, sq]
  simp only [mul_assoc]

private theorem g₀_mul_h₀ : D.g₀ * D.h₀ = D.h₀ * (D.g₀ * D.center) := by
  rw [D.center_eq_sq, sq, ← mul_assoc D.g₀, ← mul_assoc D.g₀, D.g₀_mul_self, one_mul,
    ← mul_assoc, D.h₀_mul_self, one_mul]

/-- Left false region `L₀ = {1, a} = Z(D₈)`. -/
@[expose] def leftZero : Set G :=
  {1, D.center}

/-- Left true region `L₁ = {g₀, g₀ * a}`. -/
@[expose] def leftOne : Set G :=
  {D.g₀, D.g₀ * D.center}

/-- Right false region `R₀ = L₀ ∪ L₁ = {1, a, g₀, g₀ * a} ≅ V₄`. -/
@[expose] def rightZero : Set G :=
  D.leftZero ∪ D.leftOne

/-- Right true region `R₁ = h₀ • R₀ = {h₀, h₀ * a, h₀ * g₀, h₀ * g₀ * a}`. -/
@[expose] def rightOne : Set G :=
  {D.h₀, D.h₀ * D.center, D.h₀ * D.g₀, D.h₀ * D.g₀ * D.center}

private def elem (bH bG bA : Bool) : G :=
  (if bH then D.h₀ else 1) * ((if bG then D.g₀ else 1) * (if bA then D.center else 1))

private theorem h₀_mul_elem (bH bG bA : Bool) :
    D.h₀ * D.elem bH bG bA = D.elem (!bH) bG bA := by
  cases bH <;> simp [elem, ← mul_assoc, D.h₀_mul_self]

private theorem center_mul_elem (bH bG bA : Bool) :
    D.center * D.elem bH bG bA = D.elem bH bG (!bA) := by
  have hH : D.center * (if bH then D.h₀ else 1) = (if bH then D.h₀ else 1) * D.center := by
    cases bH <;> simp [D.center_mul_h₀]
  have hG : D.center * (if bG then D.g₀ else 1) = (if bG then D.g₀ else 1) * D.center := by
    cases bG <;> simp [D.center_mul_g₀]
  have hA : D.center * (if bA then D.center else 1) = if !bA then D.center else 1 := by
    cases bA <;> simp [D.center_mul_self]
  rw [elem, elem, ← mul_assoc, hH, mul_assoc, ← mul_assoc D.center, hG, mul_assoc, hA]

private theorem g₀_mul_elem (bH bG bA : Bool) :
    D.g₀ * D.elem bH bG bA = D.elem bH (!bG) (bA ^^ bH) := by
  cases bH
  · cases bG <;> simp [elem, ← mul_assoc, D.g₀_mul_self]
  · simp only [elem, ↓reduceIte]
    rw [← mul_assoc, D.g₀_mul_h₀, mul_assoc, mul_assoc]
    have h1 := D.center_mul_elem false bG bA
    simp only [elem, Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    rw [h1]
    congr 1
    cases bG <;> simp [← mul_assoc, D.g₀_mul_self]

private theorem elem_mul (h1 g1 a1 h2 g2 a2 : Bool) :
    D.elem h1 g1 a1 * D.elem h2 g2 a2 =
      D.elem (h1 ^^ h2) (g1 ^^ g2) (a1 ^^ a2 ^^ (g1 && h2)) := by
  conv_lhs => rw [elem]
  cases h1 <;> cases g1 <;> cases a1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_assoc,
      D.h₀_mul_elem, D.g₀_mul_elem, D.center_mul_elem] <;>
    cases h2 <;> cases g2 <;> cases a2 <;> rfl

private theorem elem_inv (bH bG bA : Bool) :
    (D.elem bH bG bA)⁻¹ = D.elem bH bG (bA ^^ (bG && bH)) :=
  inv_eq_of_mul_eq_one_right (by
    rw [D.elem_mul]
    cases bH <;> cases bG <;> cases bA <;> simp [elem])

private theorem commutator_elem (h1 g1 a1 h2 g2 a2 : Bool) :
    ⁅D.elem h1 g1 a1, D.elem h2 g2 a2⁆ =
      if (g1 && h2) ^^ (h1 && g2) then D.center else 1 := by
  rw [commutatorElement_def, D.elem_inv, D.elem_inv, D.elem_mul, D.elem_mul, D.elem_mul]
  have h : ∀ h1 g1 a1 h2 g2 a2 : Bool,
      (h1 ^^ h2 ^^ h1 ^^ h2) = false ∧ (g1 ^^ g2 ^^ g1 ^^ g2) = false ∧
      (a1 ^^ a2 ^^ (g1 && h2) ^^ (a1 ^^ (g1 && h1)) ^^ ((g1 ^^ g2) && h1) ^^
        (a2 ^^ (g2 && h2)) ^^ ((g1 ^^ g2 ^^ g1) && h2)) = ((g1 && h2) ^^ (h1 && g2)) := by decide
  obtain ⟨e1, e2, e3⟩ := h h1 g1 a1 h2 g2 a2
  rw [e1, e2, e3]
  simp [elem]

private theorem elem_eq_one_iff {bH bG bA : Bool} :
    D.elem bH bG bA = 1 ↔ bH = false ∧ bG = false ∧ bA = false := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by simp [elem, h1, h2, h3]⟩
  have hgh : (D.g₀ * D.h₀) ^ 2 = (D.elem true true true * D.elem bH bG bA) ^ 2 := by
    rw [h, mul_one, D.g₀_mul_h₀]
    simp [elem]
  conv_rhs at hgh => rw [D.elem_mul, sq, D.elem_mul]
  cases bH <;> cases bG <;> cases bA
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd (by simpa [elem] using h) D.center_ne_one
  all_goals exact absurd (by simpa [elem] using hgh) D.gh_sq_ne_one

private theorem elem_injective {h1 g1 a1 h2 g2 a2 : Bool}
    (heq : D.elem h1 g1 a1 = D.elem h2 g2 a2) : h1 = h2 ∧ g1 = g2 ∧ a1 = a2 := by
  have heq' : D.elem h1 g1 a1 * (D.elem h2 g2 a2)⁻¹ = 1 := by rw [heq, mul_inv_cancel]
  rw [D.elem_inv, D.elem_mul, D.elem_eq_one_iff] at heq'
  exact (by decide : ∀ h1 g1 a1 h2 g2 a2 : Bool,
    ((h1 ^^ h2) = false ∧ (g1 ^^ g2) = false ∧
      (a1 ^^ (a2 ^^ (g2 && h2)) ^^ (g1 && h2)) = false) →
    h1 = h2 ∧ g1 = g2 ∧ a1 = a2) h1 g1 a1 h2 g2 a2 heq'

private theorem mem_leftZero_iff {x : G} : x ∈ D.leftZero ↔ ∃ a, x = D.elem false false a := by
  simp only [leftZero, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.exists_bool, elem,
    Bool.false_eq_true, ↓reduceIte, one_mul]

private theorem mem_leftOne_iff {x : G} : x ∈ D.leftOne ↔ ∃ a, x = D.elem false true a := by
  simp only [leftOne, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.exists_bool, elem,
    Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]

private theorem mem_rightZero_iff {x : G} : x ∈ D.rightZero ↔ ∃ g a, x = D.elem false g a := by
  simp only [rightZero, Set.mem_union, D.mem_leftZero_iff, D.mem_leftOne_iff, Bool.exists_bool]

private theorem mem_rightOne_iff {x : G} : x ∈ D.rightOne ↔ ∃ g a, x = D.elem true g a := by
  simp only [rightOne, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.exists_bool, elem,
    Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_assoc, or_assoc]

/-- `L₀` and `L₁` are disjoint. -/
theorem disjoint_leftZero_leftOne : Disjoint D.leftZero D.leftOne :=
  Set.disjoint_left.2 fun _ hx0 hx1 => by
    obtain ⟨a1, rfl⟩ := D.mem_leftZero_iff.mp hx0
    obtain ⟨a2, h⟩ := D.mem_leftOne_iff.mp hx1
    exact Bool.false_ne_true (D.elem_injective h).2.1

/-- `R₀` and `R₁` are disjoint. -/
theorem disjoint_rightZero_rightOne : Disjoint D.rightZero D.rightOne :=
  Set.disjoint_left.2 fun _ hx0 hx1 => by
    obtain ⟨g1, a1, rfl⟩ := D.mem_rightZero_iff.mp hx0
    obtain ⟨g2, a2, h⟩ := D.mem_rightOne_iff.mp hx1
    exact Bool.false_ne_true (D.elem_injective h).1

/-- Left multiplication by `g₀` maps `L₀` into `L₁`. -/
theorem mul_left_g₀_mem_leftOne {x : G} (hx : x ∈ D.leftZero) : D.g₀ * x ∈ D.leftOne := by
  obtain ⟨a, rfl⟩ := D.mem_leftZero_iff.mp hx
  exact D.mem_leftOne_iff.mpr ⟨a, by simp [D.g₀_mul_elem]⟩

/-- Left multiplication by `g₀` maps `L₁` into `L₀`. -/
theorem mul_left_g₀_mem_leftZero {x : G} (hx : x ∈ D.leftOne) : D.g₀ * x ∈ D.leftZero := by
  obtain ⟨a, rfl⟩ := D.mem_leftOne_iff.mp hx
  exact D.mem_leftZero_iff.mpr ⟨a, by simp [D.g₀_mul_elem]⟩

/-- Left multiplication by `h₀` maps `R₀` into `R₁`. -/
theorem mul_left_h₀_mem_rightOne {y : G} (hy : y ∈ D.rightZero) : D.h₀ * y ∈ D.rightOne := by
  obtain ⟨g, a, rfl⟩ := D.mem_rightZero_iff.mp hy
  exact D.mem_rightOne_iff.mpr ⟨g, a, by simp [D.h₀_mul_elem]⟩

/-- Left multiplication by `h₀` maps `R₁` into `R₀`. -/
theorem mul_left_h₀_mem_rightZero {y : G} (hy : y ∈ D.rightOne) : D.h₀ * y ∈ D.rightZero := by
  obtain ⟨g, a, rfl⟩ := D.mem_rightOne_iff.mp hy
  exact D.mem_rightZero_iff.mpr ⟨g, a, by simp [D.h₀_mul_elem]⟩

/-- Exact subgroup order: `⟨g₀, h₀⟩` has cardinality `8`. -/
theorem card_closure_eq_eight :
    Nat.card (Subgroup.closure ({D.g₀, D.h₀} : Set G)) = 8 := by
  have hg : D.g₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := Subgroup.subset_closure (by simp)
  have hh : D.h₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := Subgroup.subset_closure (by simp)
  have ha : D.center ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := by
    rw [D.center_eq_sq, sq]
    exact mul_mem (mul_mem hg hh) (mul_mem hg hh)
  let f : Bool × Bool × Bool → Subgroup.closure ({D.g₀, D.h₀} : Set G) := fun ⟨bH, bG, bA⟩ =>
    ⟨D.elem bH bG bA, mul_mem (by cases bH <;> simp [one_mem, hh])
      (mul_mem (by cases bG <;> simp [one_mem, hg]) (by cases bA <;> simp [one_mem, ha]))⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := D.elem_injective (congrArg Subtype.val h)
      rfl
    · have ⟨p, hp⟩ : ∃ p : Bool × Bool × Bool, D.elem p.1 p.2.1 p.2.2 = x := by
        refine Subgroup.closure_induction ?_ ⟨(false, false, false), by simp [elem]⟩
          (fun _ _ _ _ ⟨⟨h1, g1, a1⟩, e1⟩ ⟨⟨h2, g2, a2⟩, e2⟩ =>
            ⟨(h1 ^^ h2, g1 ^^ g2, a1 ^^ a2 ^^ (g1 && h2)),
              e1 ▸ e2 ▸ (D.elem_mul h1 g1 a1 h2 g2 a2).symm⟩)
          (fun _ _ ⟨⟨h1, g1, a1⟩, e1⟩ =>
            ⟨(h1, g1, a1 ^^ (g1 && h1)), e1 ▸ (D.elem_inv h1 g1 a1).symm⟩) hx
        rintro y (rfl | rfl)
        · exact ⟨(false, true, false), by simp [elem]⟩
        · exact ⟨(true, false, false), by simp [elem]⟩
      exact ⟨p, Subtype.ext hp⟩
  rw [← Nat.card_eq_of_bijective f hbij]
  simp

/-- `L₀` is central in `D₈`, so `⁅x, y⁆ = 1` for `x ∈ L₀` and `y ∈ R₀ ∪ R₁`. -/
theorem commutator_eq_one_of_mem_leftZero {x y : G} (hx : x ∈ D.leftZero)
    (hy : y ∈ D.rightZero ∪ D.rightOne) : ⁅x, y⁆ = 1 := by
  obtain ⟨a, rfl⟩ := D.mem_leftZero_iff.mp hx
  rcases hy with hy | hy
  · obtain ⟨g, b, rfl⟩ := D.mem_rightZero_iff.mp hy
    simp [D.commutator_elem]
  · obtain ⟨g, b, rfl⟩ := D.mem_rightOne_iff.mp hy
    simp [D.commutator_elem]

/-- `R₀ = L₀ ∪ L₁` is abelian, so `⁅x, y⁆ = 1` for `x ∈ L₁` and `y ∈ R₀`. -/
theorem commutator_eq_one_of_mem_rightZero {x y : G} (hx : x ∈ D.leftOne) (hy : y ∈ D.rightZero) :
    ⁅x, y⁆ = 1 := by
  obtain ⟨a, rfl⟩ := D.mem_leftOne_iff.mp hx
  obtain ⟨g, b, rfl⟩ := D.mem_rightZero_iff.mp hy
  simp [D.commutator_elem]

/-- For every `x ∈ L₁` and `y ∈ R₁`, `⁅x, y⁆ = a`. -/
theorem commutator_eq_center_of_mem_leftOne_rightOne {x y : G} (hx : x ∈ D.leftOne)
    (hy : y ∈ D.rightOne) : ⁅x, y⁆ = D.center := by
  obtain ⟨a, rfl⟩ := D.mem_leftOne_iff.mp hx
  obtain ⟨g, b, rfl⟩ := D.mem_rightOne_iff.mp hy
  simp [D.commutator_elem]

/-- **Decoupled `4 × 8` central-commutator master lemma:** for every `x ∈ L₀ ∪ L₁` and
`y ∈ R₀ ∪ R₁`, `⁅x, y⁆ = a` if `x ∈ L₁ ∧ y ∈ R₁` and `⁅x, y⁆ = 1` otherwise. -/
theorem commutator_eq_ite {x y : G} [Decidable (x ∈ D.leftOne ∧ y ∈ D.rightOne)]
    (hx : x ∈ D.leftZero ∪ D.leftOne) (hy : y ∈ D.rightZero ∪ D.rightOne) :
    ⁅x, y⁆ = if x ∈ D.leftOne ∧ y ∈ D.rightOne then D.center else 1 := by
  split_ifs with h
  · exact D.commutator_eq_center_of_mem_leftOne_rightOne h.1 h.2
  · rcases hx with hx0 | hx1
    · exact D.commutator_eq_one_of_mem_leftZero hx0 hy
    · rcases hy with hy0 | hy1
      · exact D.commutator_eq_one_of_mem_rightZero hx1 hy0
      · exact absurd ⟨hx1, hy1⟩ h

end DihedralEightData

/-- `A₅` (`|A₅| = 60`) contains no dihedral subgroup of order `8` (`8 ∤ 60`). -/
theorem not_exists_dihedralEightData_a5 : IsEmpty (DihedralEightData (alternatingGroup (Fin 5))) :=
  ⟨fun D => by
    have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.closure ({D.g₀, D.h₀} : Set _))
    rw [D.card_closure_eq_eight, nat_card_alternatingGroup, Nat.card_fin] at hdvd
    exact absurd hdvd (by decide)⟩

/-! ### Section 2: Exact `A₆` instantiation inside `C_{2,2}` (`|C_{2,2}| = 45`) -/

/-- A permutation of `Fin 6` lies in the double-transposition class `C_{2,2}` iff its cycle type
is `{2, 2}`. -/
@[expose] def IsDoubleTransposition (σ : Perm (Fin 6)) : Prop :=
  σ.cycleType = {2, 2}

/-- Every double transposition in `S₆` is even (`∈ A₆`). -/
theorem IsDoubleTransposition.mem_alternatingGroup {σ : Perm (Fin 6)}
    (h : IsDoubleTransposition σ) : σ ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, h]
  rfl

/-- Every double transposition is an involution (`σ * σ = 1`). -/
theorem IsDoubleTransposition.mul_self {σ : Perm (Fin 6)} (h : IsDoubleTransposition σ) :
    σ * σ = 1 := by
  have hord : orderOf σ = 2 := by
    rw [← lcm_cycleType, h]
    decide
  rw [← sq, ← hord, pow_orderOf_eq_one]

/-- Every double transposition is non-identity. -/
theorem IsDoubleTransposition.ne_one {σ : Perm (Fin 6)} (h : IsDoubleTransposition σ) :
    σ ≠ 1 := by
  rintro rfl
  simp [IsDoubleTransposition] at h

private theorem mem_alt_two_swaps {σ : Perm (Fin 6)} (i j k l : Fin 6)
    (heq : σ = Equiv.swap i j * Equiv.swap k l := by decide)
    (h1 : i ≠ j := by decide) (h2 : k ≠ l := by decide) :
    σ ∈ alternatingGroup (Fin 6) := by
  rw [heq, Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h1,
    Equiv.Perm.sign_swap h2]
  rfl

private def mkA6Four (f g : Fin 6 → Fin 6) (a b c d e f' g' h : Fin 6)
    (hl : Function.LeftInverse g f := by decide) (hr : Function.RightInverse g f := by decide)
    (heq : (⟨f, g, hl, hr⟩ : Perm (Fin 6)) =
      Equiv.swap a b * Equiv.swap c d * Equiv.swap e f' * Equiv.swap g' h := by decide)
    (h1 : a ≠ b := by decide) (h2 : c ≠ d := by decide)
    (h3 : e ≠ f' := by decide) (h4 : g' ≠ h := by decide) : alternatingGroup (Fin 6) :=
  ⟨⟨f, g, hl, hr⟩, by
    rw [heq, Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2,
      Equiv.Perm.sign_swap h3, Equiv.Perm.sign_swap h4]
    rfl⟩

/-- Shorthand for the alternating group `A₆`. -/
abbrev A6 : Type := alternatingGroup (Fin 6)

/-- Reference double transposition `a₆ = (0 1)(2 3) = ![1, 0, 3, 2, 4, 5]` in `A₆`. -/
@[expose] def a6 : A6 :=
  ⟨⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩,
    by exact mem_alt_two_swaps 0 1 2 3⟩

/-- Left swap involution `g₀ = (2 3)(4 5) = ![0, 1, 3, 2, 5, 4]` in `A₆`. -/
@[expose] def g0 : A6 :=
  ⟨⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩,
    by exact mem_alt_two_swaps 2 3 4 5⟩

/-- Right swap involution `h₀ = (0 2)(1 3) = ![2, 3, 0, 1, 4, 5]` in `A₆`. -/
@[expose] def h0 : A6 :=
  ⟨⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩,
    by exact mem_alt_two_swaps 0 2 1 3⟩

/-- Left conjugator `c₁ = (2 4)(3 5) = ![0, 1, 4, 5, 2, 3]` in `A₆`. -/
@[expose] def c1 : A6 :=
  ⟨⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩,
    by exact mem_alt_two_swaps 2 4 3 5⟩

/-- Left conjugator `c₂ = (0 4)(1 5) = ![4, 5, 2, 3, 0, 1]` in `A₆`. -/
@[expose] def c2 : A6 :=
  ⟨⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩,
    by exact mem_alt_two_swaps 0 4 1 5⟩

/-- Right conjugator `d₁ = (1 2)(4 5) = ![0, 2, 1, 3, 5, 4]` in `A₆`. -/
@[expose] def d1 : A6 :=
  ⟨⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩,
    by exact mem_alt_two_swaps 1 2 4 5⟩

/-- Right conjugator `d₂ = (1 3)(4 5) = ![0, 3, 2, 1, 5, 4]` in `A₆`. -/
@[expose] def d2 : A6 :=
  ⟨⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩,
    by exact mem_alt_two_swaps 1 3 4 5⟩

/-- `a₆` belongs to `C_{2,2}`. -/
theorem isDoubleTransposition_a6 : IsDoubleTransposition (a6 : Perm (Fin 6)) := by
  rw [IsDoubleTransposition, show (a6 : Perm (Fin 6)) = Equiv.swap 0 1 * Equiv.swap 2 3 by decide]
  exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

private theorem isDoubleTransposition_of_conj {x c : A6} (h : c * a6 * c⁻¹ = x) :
    IsDoubleTransposition (x : Perm (Fin 6)) := by
  rw [IsDoubleTransposition, ← congrArg Subtype.val h, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, cycleType_conj]
  exact isDoubleTransposition_a6

private theorem a6_mul_self : a6 * a6 = 1 := by decide

/-- `C_{2,2}` forms a single conjugacy class in `A₆` (it does not split from `S₆` because the
odd transposition `swap 4 5` commutes with `a₆`). -/
theorem exists_conj_a6_eq {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ c : A6, c * a6 * c⁻¹ = σ := by
  obtain ⟨u, hu⟩ :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (isDoubleTransposition_a6.trans hσ.symm)
  have hmul : (u : Perm (Fin 6)) * (a6 : Perm (Fin 6)) * (u : Perm (Fin 6))⁻¹ =
      (σ : Perm (Fin 6)) := mul_inv_eq_of_eq_mul hu
  rcases Int.units_eq_one_or (Perm.sign (u : Perm (Fin 6))) with hs | hs
  · exact ⟨⟨u, hs⟩, Subtype.ext hmul⟩
  · have ht_comm : Equiv.swap (4 : Fin 6) 5 * (a6 : Perm (Fin 6)) *
        (Equiv.swap (4 : Fin 6) 5)⁻¹ = (a6 : Perm (Fin 6)) := by decide
    refine ⟨⟨(u : Perm (Fin 6)) * Equiv.swap 4 5, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hs, Perm.sign_swap (by decide)]
      rfl⟩, Subtype.ext ?_⟩
    change ((u : Perm (Fin 6)) * Equiv.swap 4 5) * (a6 : Perm (Fin 6)) *
      ((u : Perm (Fin 6)) * Equiv.swap 4 5)⁻¹ = (σ : Perm (Fin 6))
    rw [mul_inv_rev, mul_assoc (u : Perm (Fin 6)), mul_assoc (u : Perm (Fin 6)),
      ← mul_assoc (Equiv.swap (4 : Fin 6) 5 * (a6 : Perm (Fin 6))), ht_comm, ← mul_assoc, hmul]

/-- Exact size of the double-transposition class in `A₆`: `|C_{2,2}| = 45`. -/
theorem card_doubleTransposition_a6 :
    Nat.card {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} = 45 := by
  classical
  let e : {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} ≃
      ({σ : Perm (Fin 6) | σ.cycleType = {2, 2}} : Finset (Perm (Fin 6))) :=
    { toFun := fun ⟨⟨σ, _⟩, hσ⟩ => ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨⟨σ, IsDoubleTransposition.mem_alternatingGroup
        (Finset.mem_filter.1 hσ).2⟩, (Finset.mem_filter.1 hσ).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Equiv.Perm.card_of_cycleType (Fin 6) ({2, 2} : Multiset ℕ)]
  have hcond : ({2, 2} : Multiset ℕ).sum ≤ Fintype.card (Fin 6) ∧
      ∀ a ∈ ({2, 2} : Multiset ℕ), 2 ≤ a := by decide
  simp only [hcond]
  decide

/-- Concrete `D₈ ≤ A₆` instance generated by `g₀ = (2 3)(4 5)` and `h₀ = (0 2)(1 3)`. -/
@[expose] def a6Dihedral : DihedralEightData A6 where
  g₀ := g0
  h₀ := h0
  g₀_mul_self := by decide
  h₀_mul_self := by decide
  gh_pow_four := by decide
  gh_sq_ne_one := by decide

/-- The central involution of `a6Dihedral` is `a₆ = (0 1)(2 3)`. -/
theorem a6Dihedral_center : a6Dihedral.center = a6 := by decide

/-! ### Section 3: Zero-overhead `MonoidProgram` operators and unified channel constructors -/

private theorem toList_eq_nil_iff {ι α M : Type*} (P : MonoidProgram ι α M) :
    P.toList = [] ↔ P.toList.length = 0 :=
  List.length_eq_zero_iff.symm

local grind_pattern toList_eq_nil_iff => P.toList

private def mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M) (P : MonoidProgram ι α M) :
    MonoidProgram ι α M :=
  match P.toList with
  | [] => 1
  | I :: l => FreeMonoid.ofList (I.map (g * ·) :: l)

@[local grind =] private theorem length_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    (P : MonoidProgram ι α M) : (mulLeftNonempty g P).toList.length = P.toList.length := by
  unfold mulLeftNonempty
  cases P.toList <;> simp

private theorem eval_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) (x : ι → α) :
    (mulLeftNonempty g P).eval x = g * P.eval x := by
  unfold mulLeftNonempty
  cases h : P.toList with
  | nil => exact absurd h hP
  | cons I l => simp [MonoidProgram.eval_eq_prod, h, mul_assoc]

private def negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty a6 P

@[local grind =] private theorem length_negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) :
    (negateA6 P).toList.length = P.toList.length :=
  length_mulLeftNonempty a6 P

private theorem computes_negateA6 {ι : Type*} {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    (hPne : P.toList ≠ []) (hP : P.Computes a6 f) :
    (negateA6 P).Computes a6 (fun x => !f x) := fun x => by
  rw [negateA6, eval_mulLeftNonempty a6 hPne, hP x]
  cases hf : f x <;> simp [hf, a6_mul_self]

private theorem computes_conj {ι : Type*} {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    {c e : A6} (hc : c * a6 * c⁻¹ = e) (hP : P.Computes a6 f) :
    (P.map (MulAut.conj c).toMonoidHom).Computes e f := by
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc] using
    hP.map (MulAut.conj c).toMonoidHom

/-- A program *channel-computes* `f` into `(S₀, S₁)` if it evaluates inside `S₁` when `f x = true`
and inside `S₀` when `f x = false`. -/
@[expose] def ChannelComputes {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G)
    (S₀ S₁ : Set G) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, if f x then P.eval x ∈ S₁ else P.eval x ∈ S₀

/-- Parameters for a Left or Right channel of the `D₈ ≤ A₆` decoupled engine. -/
structure ChannelSpec where
  /-- False output region (`L₀` or `R₀`). -/
  zeroSet : Set A6
  /-- True output region (`L₁` or `R₁`). -/
  oneSet : Set A6
  /-- Involution swapping `zeroSet ↔ oneSet` (`g₀` or `h₀`). -/
  sw : A6
  /-- First channel conjugator element (`c₁` or `d₁`). -/
  e1 : A6
  /-- Second channel conjugator element (`c₂` or `d₂`). -/
  e2 : A6
  /-- Explicit `A₆` element conjugating `a₆` to `sw`. -/
  cSw : A6
  /-- Explicit `A₆` element conjugating `a₆` to `e1`. -/
  cE1 : A6
  /-- Explicit `A₆` element conjugating `a₆` to `e2`. -/
  cE2 : A6
  /-- Proof that `cSw` conjugates `a₆` to `sw`. -/
  cSw_spec : cSw * a6 * cSw⁻¹ = sw
  /-- Proof that `cE1` conjugates `a₆` to `e1`. -/
  cE1_spec : cE1 * a6 * cE1⁻¹ = e1
  /-- Proof that `cE2` conjugates `a₆` to `e2`. -/
  cE2_spec : cE2 * a6 * cE2⁻¹ = e2
  /-- `1 ∈ zeroSet`. -/
  one_mem_zero : (1 : A6) ∈ zeroSet
  /-- `a₆ ∈ zeroSet`. -/
  a6_mem_zero : a6 ∈ zeroSet
  /-- `sw ∈ oneSet`. -/
  sw_mem_one : sw ∈ oneSet
  /-- `e₁ * a₆ * e₁⁻¹ ∈ oneSet`. -/
  conj_e1_mem_one : e1 * a6 * e1⁻¹ ∈ oneSet
  /-- `e₂ * a₆ * e₂⁻¹ ∈ oneSet`. -/
  conj_e2_mem_one : e2 * a6 * e2⁻¹ ∈ oneSet
  /-- `(e₁ * e₂) * a₆ * (e₁ * e₂)⁻¹ ∈ oneSet`. -/
  conj_e1e2_mem_one : (e1 * e2) * a6 * (e1 * e2)⁻¹ ∈ oneSet
  /-- Left multiplication by `sw` maps `zeroSet` into `oneSet`. -/
  sw_zero_to_one : ∀ {x}, x ∈ zeroSet → sw * x ∈ oneSet
  /-- Left multiplication by `sw` maps `oneSet` into `zeroSet`. -/
  sw_one_to_zero : ∀ {x}, x ∈ oneSet → sw * x ∈ zeroSet

/-- Left channel `(L₀, L₁)` with `(sw, e₁, e₂) = (g₀, c₁, c₂)`. -/
def leftChannel : ChannelSpec where
  zeroSet := a6Dihedral.leftZero
  oneSet := a6Dihedral.leftOne
  sw := g0
  e1 := c1
  e2 := c2
  cSw := mkA6Four ![2, 3, 4, 5, 0, 1] ![4, 5, 0, 1, 2, 3] 0 4 0 2 1 5 1 3
  cE1 := mkA6Four ![2, 4, 3, 5, 1, 0] ![5, 4, 0, 2, 1, 3] 0 5 0 3 0 2 1 4
  cE2 := mkA6Four ![0, 4, 1, 5, 3, 2] ![0, 2, 5, 4, 1, 3] 1 2 1 5 1 3 1 4
  cSw_spec := by decide
  cE1_spec := by decide
  cE2_spec := by decide
  one_mem_zero := Or.inl rfl
  a6_mem_zero := Or.inr a6Dihedral_center.symm
  sw_mem_one := Or.inl rfl
  conj_e1_mem_one := Or.inr (a6Dihedral_center.symm ▸ (by decide : c1 * a6 * c1⁻¹ = g0 * a6))
  conj_e2_mem_one := Or.inl (by decide)
  conj_e1e2_mem_one := Or.inl (by decide)
  sw_zero_to_one hx := a6Dihedral.mul_left_g₀_mem_leftOne hx
  sw_one_to_zero hx := a6Dihedral.mul_left_g₀_mem_leftZero hx

/-- Right channel `(R₀, R₁)` with `(sw, e₁, e₂) = (h₀, d₁, d₂)`. -/
def rightChannel : ChannelSpec where
  zeroSet := a6Dihedral.rightZero
  oneSet := a6Dihedral.rightOne
  sw := h0
  e1 := d1
  e2 := d2
  cSw := d1
  cE1 := mkA6Four ![1, 2, 4, 5, 0, 3] ![4, 0, 1, 5, 2, 3] 0 4 0 2 0 1 3 5
  cE2 := mkA6Four ![1, 3, 4, 5, 2, 0] ![5, 0, 4, 1, 2, 3] 0 5 0 3 0 1 2 4
  cSw_spec := by decide
  cE1_spec := by decide
  cE2_spec := by decide
  one_mem_zero := Or.inl (Or.inl rfl)
  a6_mem_zero := Or.inl (Or.inr a6Dihedral_center.symm)
  sw_mem_one := Or.inl rfl
  conj_e1_mem_one := Or.inl (by decide)
  conj_e2_mem_one := Or.inr (Or.inl (a6Dihedral_center.symm ▸
    (by decide : d2 * a6 * d2⁻¹ = h0 * a6)))
  conj_e1e2_mem_one := Or.inr (Or.inl (a6Dihedral_center.symm ▸
    (by decide : d1 * d2 * a6 * (d1 * d2)⁻¹ = h0 * a6)))
  sw_zero_to_one hy := a6Dihedral.mul_left_h₀_mem_rightOne hy
  sw_one_to_zero hy := a6Dihedral.mul_left_h₀_mem_rightZero hy

/-- All seven engine generators lie in the single involution conjugacy class `C_{2,2}`. -/
theorem isDoubleTransposition_generators :
    IsDoubleTransposition (a6 : Perm (Fin 6)) ∧
    IsDoubleTransposition (g0 : Perm (Fin 6)) ∧
    IsDoubleTransposition (h0 : Perm (Fin 6)) ∧
    IsDoubleTransposition (c1 : Perm (Fin 6)) ∧
    IsDoubleTransposition (c2 : Perm (Fin 6)) ∧
    IsDoubleTransposition (d1 : Perm (Fin 6)) ∧
    IsDoubleTransposition (d2 : Perm (Fin 6)) :=
  ⟨isDoubleTransposition_a6,
    isDoubleTransposition_of_conj leftChannel.cSw_spec,
    isDoubleTransposition_of_conj rightChannel.cSw_spec,
    isDoubleTransposition_of_conj leftChannel.cE1_spec,
    isDoubleTransposition_of_conj leftChannel.cE2_spec,
    isDoubleTransposition_of_conj rightChannel.cE1_spec,
    isDoubleTransposition_of_conj rightChannel.cE2_spec⟩

namespace ChannelSpec

variable {ι : Type*} (ch : ChannelSpec)

private def chanNot (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty ch.sw P

@[local grind =] private theorem length_chanNot (P : MonoidProgram ι Bool A6) :
    (ch.chanNot P).toList.length = P.toList.length :=
  length_mulLeftNonempty ch.sw P

private theorem channelComputes_chanNot {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    (hPne : P.toList ≠ []) (hP : ChannelComputes P ch.zeroSet ch.oneSet f) :
    ChannelComputes (ch.chanNot P) ch.zeroSet ch.oneSet (fun x => !f x) := fun x => by
  have hx := hP x
  rw [chanNot, eval_mulLeftNonempty ch.sw hPne]
  cases hf : f x <;>
    simp only [hf, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hx ⊢
  · exact ch.sw_zero_to_one hx
  · exact ch.sw_one_to_zero hx

/-- Constructor 1 (`chan_var`): retargets `P_x` to `sw` (length `|P_x|`). -/
def chanVar (Px : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  Px.map (MulAut.conj ch.cSw).toMonoidHom

@[simp, scoped grind =] theorem length_chanVar (Px : MonoidProgram ι Bool A6) :
    (ch.chanVar Px).toList.length = Px.toList.length :=
  MonoidProgram.length_map _ Px

theorem channelComputes_chanVar {Px : MonoidProgram ι Bool A6} {fx : (ι → Bool) → Bool}
    (hPx : Px.Computes a6 fx) :
    ChannelComputes (ch.chanVar Px) ch.zeroSet ch.oneSet fx := fun x => by
  rw [chanVar, computes_conj ch.cSw_spec hPx x]
  cases fx x <;> simp [ch.one_mem_zero, ch.sw_mem_one]

/-- Constructor 2 (`chan_and2`): `e₁^y * a₆^x * e₁^{-y}` (length `|P_x| + 2 * |P_y|`). -/
def chanAnd2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  let Qy := Py.map (MulAut.conj ch.cE1).toMonoidHom
  Qy * Px * Qy.inv

@[simp, scoped grind =] theorem length_chanAnd2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanAnd2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  simp only [chanAnd2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    MonoidProgram.length_map]
  omega

theorem channelComputes_chanAnd2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanAnd2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x && fy x) := fun x => by
  simp only [chanAnd2, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
    computes_conj ch.cE1_spec hPy x, hPx x]
  cases fx x <;> cases fy x <;> simp [ch.one_mem_zero, ch.a6_mem_zero, ch.conj_e1_mem_one]

/-- Constructor 3 (`chan_or2`): `sw * chan_and2(¬P_x, ¬P_y)` (length `|P_x| + 2 * |P_y|`). -/
def chanOr2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAnd2 (negateA6 Px) (negateA6 Py))

@[simp, scoped grind =] theorem length_chanOr2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanOr2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  grind [chanOr2]

theorem channelComputes_chanOr2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (hPxne : Px.toList ≠ []) (hPyne : Py.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanOr2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x || fy x) := fun x => by
  simpa only [chanOr2, Bool.not_and, Bool.not_not] using ch.channelComputes_chanNot
    (by grind) (ch.channelComputes_chanAnd2 (computes_negateA6 hPxne hPx)
      (computes_negateA6 hPyne hPy)) x

/-- Constructor 4 (`chan_and_or2`): `e₁^{y₁} e₂^{y₂} a₆^x e₂^{-y₂} e₁^{-y₁}`
(length `|P_x| + 2 * |P_{y₁}| + 2 * |P_{y₂}|`). -/
def chanAndOr2 (Px Py1 Py2 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  let Q1 := Py1.map (MulAut.conj ch.cE1).toMonoidHom
  let Q2 := Py2.map (MulAut.conj ch.cE2).toMonoidHom
  Q1 * Q2 * Px * Q2.inv * Q1.inv

@[simp, scoped grind =] theorem length_chanAndOr2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanAndOr2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  simp only [chanAndOr2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    MonoidProgram.length_map]
  omega

theorem channelComputes_chanAndOr2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanAndOr2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x && (f1 x || f2 x)) := fun x => by
  simp only [chanAndOr2, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
    computes_conj ch.cE1_spec hP1 x, computes_conj ch.cE2_spec hP2 x, hPx x]
  cases fx x <;> cases f1 x <;> cases f2 x <;>
    simp [ch.one_mem_zero, ch.a6_mem_zero, ch.conj_e1_mem_one, ch.conj_e2_mem_one]
  simpa only [mul_inv_rev, ← mul_assoc] using ch.conj_e1e2_mem_one

/-- Constructor 5 (`chan_or_and2`): `sw * chan_and_or2(¬P_x, ¬P_{y₁}, ¬P_{y₂})`
(length `|P_x| + 2 * |P_{y₁}| + 2 * |P_{y₂}|`). -/
def chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAndOr2 (negateA6 Px) (negateA6 Py1) (negateA6 Py2))

@[simp, scoped grind =] theorem length_chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanOrAnd2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  grind [chanOrAnd2]

theorem channelComputes_chanOrAnd2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (hPxne : Px.toList ≠ []) (hP1ne : Py1.toList ≠ []) (hP2ne : Py2.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanOrAnd2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x || (f1 x && f2 x)) := fun x => by
  simpa only [chanOrAnd2, Bool.not_and, Bool.not_or, Bool.not_not] using ch.channelComputes_chanNot
    (by grind) (ch.channelComputes_chanAndOr2 (computes_negateA6 hPxne hPx)
      (computes_negateA6 hP1ne hP1) (computes_negateA6 hP2ne hP2)) x

end ChannelSpec

open scoped ChannelSpec
attribute [local grind =] ChannelSpec.length_chanNot

/-- Combine a Left-channel program and a Right-channel program by their group commutator
`u_L * u_R * u_L.inv * u_R.inv`, yielding all `5 × 5 = 25` two-sided gadgets of exact length
`2 * |u_L| + 2 * |u_R|`. -/
def combineChannels {ι : Type*} (uL uR : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  uL * uR * uL.inv * uR.inv

@[simp, scoped grind =] theorem length_combineChannels {ι : Type*}
    (uL uR : MonoidProgram ι Bool A6) :
    (combineChannels uL uR).toList.length = 2 * uL.toList.length + 2 * uR.toList.length := by
  simp only [combineChannels, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
  omega

/-- **Two-sided channel combination:** combining any Left-channel program for `fL` with any
Right-channel program for `fR` produces a program that `a₆`-computes `fL && fR`. -/
theorem computes_combineChannels {ι : Type*} {uL uR : MonoidProgram ι Bool A6}
    {fL fR : (ι → Bool) → Bool}
    (hL : ChannelComputes uL leftChannel.zeroSet leftChannel.oneSet fL)
    (hR : ChannelComputes uR rightChannel.zeroSet rightChannel.oneSet fR) :
    (combineChannels uL uR).Computes a6 (fun x => fL x && fR x) := fun x => by
  have hxL := hL x
  have hxR := hR x
  simp only [combineChannels, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
    ← commutatorElement_def]
  by_cases hfL : fL x = true <;> by_cases hfR : fR x = true <;>
    simp only [hfL, hfR, Bool.and_eq_true, and_self, ↓reduceIte] at hxL hxR ⊢
  · exact a6Dihedral_center ▸ a6Dihedral.commutator_eq_center_of_mem_leftOne_rightOne hxL hxR
  · exact a6Dihedral.commutator_eq_one_of_mem_rightZero hxL hxR
  · exact a6Dihedral.commutator_eq_one_of_mem_leftZero hxL (Or.inr hxR)
  · exact a6Dihedral.commutator_eq_one_of_mem_leftZero hxL (Or.inl hxR)

/-- Named `AND₄` gadget `[chan_and2(P₀, P₁), chan_and2(P₂, P₃)]` of exact length
`2|P₀| + 4|P₁| + 2|P₂| + 4|P₃|` (unit length `12`). -/
def gadgetAnd4 {ι : Type*} (P0 P1 P2 P3 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  combineChannels (leftChannel.chanAnd2 P0 P1) (rightChannel.chanAnd2 P2 P3)

theorem length_gadgetAnd4 {ι : Type*} (P0 P1 P2 P3 : MonoidProgram ι Bool A6) :
    (gadgetAnd4 P0 P1 P2 P3).toList.length =
      2 * P0.toList.length + 4 * P1.toList.length +
        2 * P2.toList.length + 4 * P3.toList.length := by
  grind [gadgetAnd4]

theorem computes_gadgetAnd4 {ι : Type*} {P0 P1 P2 P3 : MonoidProgram ι Bool A6}
    {f0 f1 f2 f3 : (ι → Bool) → Bool}
    (h0 : P0.Computes a6 f0) (h1 : P1.Computes a6 f1)
    (h2 : P2.Computes a6 f2) (h3 : P3.Computes a6 f3) :
    (gadgetAnd4 P0 P1 P2 P3).Computes a6 (fun x => (f0 x && f1 x) && (f2 x && f3 x)) :=
  computes_combineChannels (leftChannel.channelComputes_chanAnd2 h0 h1)
    (rightChannel.channelComputes_chanAnd2 h2 h3)

/-- Named 6-input gadget `G_{and2,or2,or2}` computing `(f₀ && (y₁ || y₂)) && (f₁ && (z₁ || z₂))`
with exact length `2|P₀| + 4|Py₁| + 4|Py₂| + 2|P₁| + 4|Pz₁| + 4|Pz₂|` (unit length `20`). -/
def gadgetAnd2Or2Or2 {ι : Type*} (Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6) :
    MonoidProgram ι Bool A6 :=
  combineChannels (leftChannel.chanAndOr2 Px0 Py1 Py2) (rightChannel.chanAndOr2 Px1 Pz1 Pz2)

theorem length_gadgetAnd2Or2Or2 {ι : Type*}
    (Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6) :
    (gadgetAnd2Or2Or2 Px0 Py1 Py2 Px1 Pz1 Pz2).toList.length =
      2 * Px0.toList.length + 4 * Py1.toList.length + 4 * Py2.toList.length +
        2 * Px1.toList.length + 4 * Pz1.toList.length + 4 * Pz2.toList.length := by
  grind [gadgetAnd2Or2Or2]

theorem computes_gadgetAnd2Or2Or2 {ι : Type*}
    {Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6}
    {fx0 fy1 fy2 fx1 fz1 fz2 : (ι → Bool) → Bool}
    (hx0 : Px0.Computes a6 fx0) (hy1 : Py1.Computes a6 fy1) (hy2 : Py2.Computes a6 fy2)
    (hx1 : Px1.Computes a6 fx1) (hz1 : Pz1.Computes a6 fz1) (hz2 : Pz2.Computes a6 fz2) :
    (gadgetAnd2Or2Or2 Px0 Py1 Py2 Px1 Pz1 Pz2).Computes a6
      (fun x => (fx0 x && (fy1 x || fy2 x)) && (fx1 x && (fz1 x || fz2 x))) :=
  computes_combineChannels (leftChannel.channelComputes_chanAndOr2 hx0 hy1 hy2)
    (rightChannel.channelComputes_chanAndOr2 hx1 hz1 hz2)

private def litProg {ι : Type*} (neg : Bool) (i : ι) : MonoidProgram ι Bool A6 :=
  FreeMonoid.of (Instruction.cond i (if neg then 1 else a6) (if neg then a6 else 1))

@[local grind =] private theorem length_litProg {ι : Type*} (neg : Bool) (i : ι) :
    (litProg neg i).toList.length = 1 := rfl

private theorem computes_litProg {ι : Type*} (neg : Bool) (i : ι) :
    (litProg neg i).Computes a6 (fun x => if neg then !x i else x i) := fun x => by
  cases neg <;> cases hx : x i <;> simp [litProg, hx]

/-- Unit-length `AND₄` program of length `12` in `A₆`, where every non-identity branch letter
lies in the single double-transposition class `C_{2,2}`. -/
def a6And4UnitProg : MonoidProgram (Fin 4) Bool A6 :=
  gadgetAnd4 (litProg false 0) (litProg false 1) (litProg false 2) (litProg false 3)

theorem length_a6And4UnitProg : a6And4UnitProg.toList.length = 12 := by
  grind [a6And4UnitProg, length_gadgetAnd4]

theorem computes_a6And4UnitProg :
    a6And4UnitProg.Computes a6 (fun x => decide (∀ i : Fin 4, x i = true)) := fun x => by
  rw [a6And4UnitProg, computes_gadgetAnd4 (computes_litProg false (0 : Fin 4))
    (computes_litProg false 1) (computes_litProg false 2) (computes_litProg false 3) x]
  exact if_congr (by simp [Fin.forall_fin_succ, Bool.and_assoc]) rfl rfl

/-- Every instruction in `a6And4UnitProg` selects `1` or an element of `C_{2,2}`. -/
theorem a6And4UnitProg_letters_in_doubleTransposition :
    ∀ I ∈ a6And4UnitProg.toList, ∀ b : Bool,
      I.select b = 1 ∨ IsDoubleTransposition (I.select b : Perm (Fin 6)) := by
  have hinv : c1⁻¹ = c1 ∧ d1⁻¹ = d1 ∧ a6⁻¹ = a6 := by decide
  have hc1_conj : leftChannel.cE1 * a6 * leftChannel.cE1⁻¹ = c1 := leftChannel.cE1_spec
  have hd1_conj : rightChannel.cE1 * a6 * rightChannel.cE1⁻¹ = d1 := rightChannel.cE1_spec
  obtain ⟨ha, _, _, hc, _, hd, _⟩ := isDoubleTransposition_generators
  intro I hI b
  simp only [a6And4UnitProg, gadgetAnd4, combineChannels, ChannelSpec.chanAnd2, litProg,
    MonoidProgram.toList_inv, MonoidProgram.map, FreeMonoid.toList_mul, FreeMonoid.toList_map,
    FreeMonoid.toList_of, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;>
    simp only [Instruction.map_select, Instruction.cond_select, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Bool.cond_true, Bool.cond_false,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_inv_cancel, inv_one,
      hc1_conj, hd1_conj, hinv.1, hinv.2.1, hinv.2.2]
  all_goals first | exact Or.inl (by simp) | exact Or.inr ha | exact Or.inr hc | exact Or.inr hd

/-- Unit-length `G_{and2,or2,or2}` program of exact length `20` in `A₆`. -/
def a6And2Or2Or2UnitProg : MonoidProgram (Fin 6) Bool A6 :=
  gadgetAnd2Or2Or2 (litProg false 0) (litProg false 1) (litProg false 2)
    (litProg false 3) (litProg false 4) (litProg false 5)

theorem length_a6And2Or2Or2UnitProg : a6And2Or2Or2UnitProg.toList.length = 20 := by
  grind [a6And2Or2Or2UnitProg, length_gadgetAnd2Or2Or2]

/-- `a6And2Or2Or2UnitProg` `a₆`-computes `(x₀ && (x₁ || x₂)) && (x₃ && (x₄ || x₅))`. -/
theorem computes_a6And2Or2Or2UnitProg :
    a6And2Or2Or2UnitProg.Computes a6
      (fun x => (x 0 && (x 1 || x 2)) && (x 3 && (x 4 || x 5))) :=
  computes_gadgetAnd2Or2Or2 (computes_litProg false 0) (computes_litProg false 1)
    (computes_litProg false 2) (computes_litProg false 3) (computes_litProg false 4)
    (computes_litProg false 5)

/-! ### Section 4: Zero-table alternating NNF compilation (`3043 / 1000`) -/

/-- Whether a De Morgan formula has `and` as its root gate. -/
@[expose] def isAndRoot {n : ℕ} : Formula signature n → Prop
  | .gate .and _ => True
  | _ => False

/-- Whether a De Morgan formula has `or` as its root gate. -/
@[expose] def isOrRoot {n : ℕ} : Formula signature n → Prop
  | .gate .or _ => True
  | _ => False

/-- A canonical De Morgan formula `F : Formula signature n` is a *constant-free alternating NNF
formula* if negations appear only directly on inputs, no constant gates occur, no `and` has an
`and` child, and no `or` has an `or` child (balanced or unbalanced). -/
inductive IsConstFreeAltNNF {n : ℕ} : Formula signature n → Prop
  /-- Positive input literal `xᵢ`. -/
  | input (i : Fin n) : IsConstFreeAltNNF (.input i)
  /-- Negated input literal `¬xᵢ`. -/
  | not_input (i : Fin n) : IsConstFreeAltNNF (Formula.input i).not
  /-- Conjunction of two non-`and` constant-free alternating NNF formulas. -/
  | and {F G : Formula signature n} :
      IsConstFreeAltNNF F → IsConstFreeAltNNF G →
      ¬isAndRoot F → ¬isAndRoot G → IsConstFreeAltNNF (F.and G)
  /-- Disjunction of two non-`or` constant-free alternating NNF formulas. -/
  | or {F G : Formula signature n} :
      IsConstFreeAltNNF F → IsConstFreeAltNNF G →
      ¬isOrRoot F → ¬isOrRoot G → IsConstFreeAltNNF (F.or G)

/-- Every constant-free alternating NNF formula is in canonical negation normal form. -/
theorem IsConstFreeAltNNF.isNNF {n : ℕ} {F : Formula signature n} (h : IsConstFreeAltNNF F) :
    F.IsNNF := by
  induction h with
  | input i => exact .input i
  | not_input i => exact .not_input i
  | and _ _ _ _ ihF ihG => exact .and ihF ihG
  | or _ _ _ _ ihF ihG => exact .or ihF ihG

private theorem size_arg_lt_gate {n : ℕ} (op : signature.Op)
    (args : Fin (signature.Arity op) → Formula signature n) (j : Fin (signature.Arity op)) :
    (args j).size < (Formula.gate op args).size :=
  Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => (args i).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

private def matchBin {n : ℕ} (op : Boolean.Op) :
    Formula signature n → Option (Formula signature n × Formula signature n)
  | .gate .and a => if op = .and then some (a 0, a 1) else none
  | .gate .or a => if op = .or then some (a 0, a 1) else none
  | _ => none

private theorem size_lt_of_matchBin {n : ℕ} {op : Boolean.Op} {F F0 F1 : Formula signature n}
    (h : matchBin op F = some (F0, F1)) : F0.size < F.size ∧ F1.size < F.size := by
  cases F with
  | input _ => simp [matchBin] at h
  | gate op' a =>
    cases op' <;> simp only [matchBin, reduceCtorEq] at h
    all_goals split_ifs at h
    all_goals obtain ⟨rfl, rfl⟩ := Option.some.inj h
    all_goals exact ⟨size_arg_lt_gate _ a 0, size_arg_lt_gate _ a 1⟩

private def altComb2 {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (p0 p1 : MonoidProgram (Fin n) Bool A6) : MonoidProgram (Fin n) Bool A6 :=
  if neg then ch.chanNot (ch.chanAnd2 p0 p1) else ch.chanOr2 p0 p1

private def altComb3 {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (pB p0 p1 : MonoidProgram (Fin n) Bool A6) : MonoidProgram (Fin n) Bool A6 :=
  if neg then ch.chanNot (ch.chanAndOr2 pB p0 p1) else ch.chanOrAnd2 pB p0 p1

private def compileAltSide {n k : ℕ}
    (rec : ∀ H : Formula signature n, H.size < k → MonoidProgram (Fin n) Bool A6)
    (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n) (hsub : sub.size < k) :
    MonoidProgram (Fin n) Bool A6 :=
  let outerOp : Boolean.Op := if neg then .and else .or
  let innerOp : Boolean.Op := if neg then .or else .and
  match sub with
  | .input i => ch.chanVar (litProg neg i)
  | .gate .not u => match u 0 with | .input i => ch.chanVar (litProg (!neg) i) | _ => 1
  | F =>
    match hF : matchBin outerOp F with
    | none => 1
    | some (c0, c1) =>
      have hc := size_lt_of_matchBin hF
      match h1 : matchBin innerOp c1 with
      | some (a0, a1) =>
        have ha := size_lt_of_matchBin h1
        altComb3 neg ch (rec c0 (hc.1.trans hsub))
          (rec a0 (ha.1.trans (hc.2.trans hsub))) (rec a1 (ha.2.trans (hc.2.trans hsub)))
      | none =>
        match h0 : matchBin innerOp c0 with
        | some (a0, a1) =>
          have ha := size_lt_of_matchBin h0
          altComb3 neg ch (rec c1 (hc.2.trans hsub))
            (rec a0 (ha.1.trans (hc.1.trans hsub))) (rec a1 (ha.2.trans (hc.1.trans hsub)))
        | none => altComb2 neg ch (rec c0 (hc.1.trans hsub)) (rec c1 (hc.2.trans hsub))

private theorem compileAltSide_congr {n k₁ k₂ : ℕ}
    (f : Formula signature n → MonoidProgram (Fin n) Bool A6)
    (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n)
    (h₁ : sub.size < k₁) (h₂ : sub.size < k₂) :
    compileAltSide (fun H _ => f H) neg ch sub h₁ =
      compileAltSide (fun H _ => f H) neg ch sub h₂ := by
  cases sub with
  | input _ => rfl
  | gate op _ => cases op <;> rfl

/-- Computable zero-table alternating NNF compiler over `A₆` (returns an `a₆`-computing program
on every `IsConstFreeAltNNF` formula; non-NNF fallback branches return `1`). -/
def compileAltNNF {n : ℕ} : Formula signature n → MonoidProgram (Fin n) Bool A6
  | .input i => litProg false i
  | .gate Boolean.Op.not args => match args 0 with | .input i => litProg true i | _ => 1
  | .gate (Boolean.Op.const _) _ => 1
  | .gate Boolean.Op.and args =>
    let f H (_hH : H.size < (@Formula.gate signature n Boolean.Op.and args).size) := compileAltNNF H
    combineChannels
      (compileAltSide f false leftChannel (args 0) (size_arg_lt_gate Boolean.Op.and args 0))
      (compileAltSide f false rightChannel (args 1) (size_arg_lt_gate Boolean.Op.and args 1))
  | .gate Boolean.Op.or args =>
    let f H (_hH : H.size < (@Formula.gate signature n Boolean.Op.or args).size) := compileAltNNF H
    negateA6 (combineChannels
      (compileAltSide f true leftChannel (args 0) (size_arg_lt_gate Boolean.Op.or args 0))
      (compileAltSide f true rightChannel (args 1) (size_arg_lt_gate Boolean.Op.or args 1)))
termination_by F => F.size
decreasing_by all_goals exact _hH

private def compileAltChild {n : ℕ} (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n) :
    MonoidProgram (Fin n) Bool A6 :=
  compileAltSide (fun H _ => compileAltNNF H) neg ch sub (Nat.lt_succ_self _)

private theorem compileAltNNF_input {n : ℕ} (i : Fin n) :
    compileAltNNF (.input i) = litProg false i := by rw [compileAltNNF]

private theorem compileAltNNF_not_input {n : ℕ} (i : Fin n) :
    compileAltNNF (Formula.input i).not = litProg true i := by
  rw [Formula.not, compileAltNNF]
  rfl

private theorem compileAltNNF_and {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.and G) =
      combineChannels (compileAltChild false leftChannel F)
        (compileAltChild false rightChannel G) := by
  rw [Formula.and, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, compileAltChild]
  rw [compileAltSide_congr compileAltNNF false leftChannel F,
    compileAltSide_congr compileAltNNF false rightChannel G]

private theorem compileAltNNF_or {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.or G) =
      negateA6 (combineChannels (compileAltChild true leftChannel F)
        (compileAltChild true rightChannel G)) := by
  rw [Formula.or, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, compileAltChild]
  rw [compileAltSide_congr compileAltNNF true leftChannel F,
    compileAltSide_congr compileAltNNF true rightChannel G]

private theorem bound_lift {rd rn a b len : ℕ} (hle : rd ≤ rn) (hab : a ≤ b)
    (h : rd ^ a * len ≤ 2 * rn ^ a) : rd ^ b * len ≤ 2 * rn ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add]
  calc rd ^ a * rd ^ k * len = rd ^ k * (rd ^ a * len) := by ring
    _ ≤ rn ^ k * (2 * rn ^ a) := Nat.mul_le_mul (Nat.pow_le_pow_left hle k) h
    _ = 2 * (rn ^ a * rn ^ k) := by ring

private def SideLenBound (rn rd d len : ℕ) : Prop :=
  (d = 1 → len = 1) ∧
  (d = 2 → len ≤ 3) ∧
  (∀ k, d = k + 3 → rd ^ (k + 1) * len ≤ 2 * rn ^ (k + 1) + 8 * rd * rn ^ k)

private theorem sideLenBound_one {rn rd d : ℕ} (hle : rd ≤ rn) : SideLenBound rn rd d 1 :=
  ⟨fun _ => rfl, fun _ => by decide, fun k _ => by
    have := Nat.pow_le_pow_left hle (k + 1)
    omega⟩

private theorem sideLenBound_three {rn rd d : ℕ} (hr3 : 3 * rd ≤ rn) (hd2 : 2 ≤ d) :
    SideLenBound rn rd d 3 :=
  ⟨fun _ => by omega, fun _ => le_rfl, fun k _ => by
    have h := Nat.mul_le_mul hr3 (Nat.pow_le_pow_left (show rd ≤ rn by omega) k)
    have h1 : 3 * rd * rd ^ k = rd ^ (k + 1) * 3 := by ring
    have h2 : rn * rn ^ k = rn ^ (k + 1) := by ring
    omega⟩

private theorem sideLenBound_bin3 {rn rd d lenB lenA0 lenA1 : ℕ} (hd3 : 3 ≤ d)
    (hB : ∀ k, d = k + 3 → rd ^ (k + 1) * lenB ≤ 2 * rn ^ (k + 1))
    (hA0 : ∀ k, d = k + 3 → rd ^ k * lenA0 ≤ 2 * rn ^ k)
    (hA1 : ∀ k, d = k + 3 → rd ^ k * lenA1 ≤ 2 * rn ^ k) :
    SideLenBound rn rd d (lenB + 2 * lenA0 + 2 * lenA1) := by
  refine ⟨fun _ => by omega, fun _ => by omega, fun k hdk => ?_⟩
  have hmul {len : ℕ} (h : rd ^ k * len ≤ 2 * rn ^ k) :
      rd ^ (k + 1) * (2 * len) ≤ 4 * rd * rn ^ k := by
    calc rd ^ (k + 1) * (2 * len) = 2 * rd * (rd ^ k * len) := by ring
      _ ≤ 2 * rd * (2 * rn ^ k) := Nat.mul_le_mul_left _ h
      _ = 4 * rd * rn ^ k := by ring
  rw [Nat.mul_add, Nat.mul_add]
  exact (Nat.add_le_add (Nat.add_le_add (hB k hdk) (hmul (hA0 k hdk)))
    (hmul (hA1 k hdk))).trans_eq (by ring)

private theorem combine_sideLenBound {rn rd d uL uR : ℕ} (hr3 : 3 * rd ≤ rn)
    (hcubic : 4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3) (hdpos : 1 ≤ d)
    (hL : SideLenBound rn rd d uL) (hR : SideLenBound rn rd d uR) :
    rd ^ d * (2 * uL + 2 * uR) ≤ 2 * rn ^ d := by
  match d with
  | 0 => omega
  | 1 =>
    rw [hL.1 rfl, hR.1 rfl, pow_one, pow_one]
    omega
  | 2 =>
    have hsum : 2 * uL + 2 * uR ≤ 18 := by
      have := hL.2.1 rfl
      have := hR.2.1 rfl
      omega
    calc rd ^ 2 * (2 * uL + 2 * uR) ≤ rd ^ 2 * 18 := Nat.mul_le_mul_left _ hsum
      _ = 2 * (3 * rd) ^ 2 := by ring
      _ ≤ 2 * rn ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr3 2)
  | k + 3 =>
    calc rd ^ (k + 3) * (2 * uL + 2 * uR)
        = 2 * rd ^ 2 * (rd ^ (k + 1) * uL + rd ^ (k + 1) * uR) := by ring
      _ ≤ 2 * rd ^ 2 * ((2 * rn ^ (k + 1) + 8 * rd * rn ^ k) +
            (2 * rn ^ (k + 1) + 8 * rd * rn ^ k)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (hL.2.2 k rfl) (hR.2.2 k rfl))
      _ = 2 * (4 * rn * rd ^ 2 + 16 * rd ^ 3) * rn ^ k := by ring
      _ ≤ 2 * rn ^ 3 * rn ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcubic)
      _ = 2 * rn ^ (k + 3) := by ring

private def ChildSpec {n : ℕ} (rn rd d : ℕ) (ch : ChannelSpec)
    (P : MonoidProgram (Fin n) Bool A6) (f : (Fin n → Bool) → Bool) : Prop :=
  P.toList ≠ [] ∧ ChannelComputes P ch.zeroSet ch.oneSet f ∧ SideLenBound rn rd d P.toList.length

@[local grind =] private theorem altComb2_length {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (p0 p1 : MonoidProgram (Fin n) Bool A6) :
    (altComb2 neg ch p0 p1).toList.length = p0.toList.length + 2 * p1.toList.length := by
  cases neg <;> grind [altComb2]

@[local grind =] private theorem altComb3_length {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (pB p0 p1 : MonoidProgram (Fin n) Bool A6) :
    (altComb3 neg ch pB p0 p1).toList.length =
      pB.toList.length + 2 * p0.toList.length + 2 * p1.toList.length := by
  cases neg <;> grind [altComb3]

private theorem altComb2_channelComputes {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {p0 p1 : MonoidProgram (Fin n) Bool A6} {f0 f1 : (Fin n → Bool) → Bool}
    (h0ne : p0.toList ≠ []) (h1ne : p1.toList ≠ [])
    (h0 : p0.Computes a6 f0) (h1 : p1.Computes a6 f1) :
    ChannelComputes (altComb2 neg ch p0 p1) ch.zeroSet ch.oneSet
      (fun x => (if neg then f0 x && f1 x else f0 x || f1 x) ^^ neg) := by
  cases neg
  · simpa [altComb2] using ch.channelComputes_chanOr2 h0ne h1ne h0 h1
  · simpa [altComb2] using ch.channelComputes_chanNot (by grind) (ch.channelComputes_chanAnd2 h0 h1)

private theorem altComb3_channelComputes {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {pB p0 p1 : MonoidProgram (Fin n) Bool A6} {fB f0 f1 : (Fin n → Bool) → Bool}
    (hBne : pB.toList ≠ []) (h0ne : p0.toList ≠ []) (h1ne : p1.toList ≠ [])
    (hB : pB.Computes a6 fB) (h0 : p0.Computes a6 f0) (h1 : p1.Computes a6 f1) :
    ChannelComputes (altComb3 neg ch pB p0 p1) ch.zeroSet ch.oneSet
      (fun x => (if neg then fB x && (f0 x || f1 x) else fB x || (f0 x && f1 x)) ^^ neg) := by
  cases neg
  · simpa [altComb3] using ch.channelComputes_chanOrAnd2 hBne h0ne h1ne hB h0 h1
  · simpa [altComb3] using ch.channelComputes_chanNot (by grind)
      (ch.channelComputes_chanAndOr2 hB h0 h1)

private theorem isConstFreeAltNNF_of_matchBin {n : ℕ} (neg : Bool) {F A0 A1 : Formula signature n}
    (hF : IsConstFreeAltNNF F) (hm : matchBin (if neg then .or else .and) F = some (A0, A1)) :
    IsConstFreeAltNNF A0 ∧ IsConstFreeAltNNF A1 ∧
    F.depthWith binaryCost = max (A0.depthWith binaryCost) (A1.depthWith binaryCost) + 1 ∧
    ∀ x, F.eval interpretation x =
      if neg then A0.eval interpretation x || A1.eval interpretation x
      else A0.eval interpretation x && A1.eval interpretation x := by
  cases hF with
  | input _ | not_input _ => cases neg <;> simp [Formula.not, matchBin] at hm
  | and h0 h1 _ _ | or h0 h1 _ _ =>
    cases neg <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Formula.and, Formula.or, matchBin,
        Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨h0, h1, by simp, fun _ => by simp⟩

private theorem length_compileAltNNF_of_matchBin_none {n : ℕ} (neg : Bool)
    {F : Formula signature n} (hF : IsConstFreeAltNNF F)
    (hno : if neg then ¬isAndRoot F else ¬isOrRoot F)
    (hm : matchBin (if neg then .or else .and) F = none) :
    (compileAltNNF F).toList.length = 1 := by
  cases hF with
  | input _ => simp [compileAltNNF_input, length_litProg]
  | not_input _ => simp [compileAltNNF_not_input, length_litProg]
  | and _ _ _ _ => cases neg <;> simp [Formula.and, matchBin, isAndRoot] at hm hno
  | or _ _ _ _ => cases neg <;> simp [Formula.or, matchBin, isOrRoot] at hm hno

private theorem compileAltChild_bin_eq {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {sub C0 C1 : Formula signature n}
    (hmatch : matchBin (if neg then .and else .or) sub = some (C0, C1)) :
    compileAltChild neg ch sub =
      match matchBin (if neg then .or else .and) C1 with
      | some (a0, a1) => altComb3 neg ch (compileAltNNF C0) (compileAltNNF a0) (compileAltNNF a1)
      | none => match matchBin (if neg then .or else .and) C0 with
        | some (a0, a1) => altComb3 neg ch (compileAltNNF C1) (compileAltNNF a0) (compileAltNNF a1)
        | none => altComb2 neg ch (compileAltNNF C0) (compileAltNNF C1) := by
  cases sub with
  | input _ => simp [matchBin] at hmatch
  | gate op _ =>
    cases op with
    | const _ | not => simp [matchBin] at hmatch
    | and | or =>
      unfold compileAltChild compileAltSide
      dsimp only
      split <;> rename_i heq
      · exact absurd (hmatch.symm.trans heq) (Option.some_ne_none _)
      · obtain ⟨rfl, rfl⟩ := Option.some.inj (hmatch.symm.trans heq)
        split <;> rename_i h1 <;> simp only [h1]
        split <;> rename_i h0 <;> simp only [h0]

private theorem compileAltChild_bin_spec {n rn rd d : ℕ} (hr3 : 3 * rd ≤ rn)
    (ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H → H.depthWith binaryCost < d →
      (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
      ∀ m, H.depthWith binaryCost ≤ m → rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m)
    (neg : Bool) (ch : ChannelSpec) {C0 C1 : Formula signature n}
    (hC0 : IsConstFreeAltNNF C0) (hC1 : IsConstFreeAltNNF C1)
    (hC0no : if neg then ¬isAndRoot C0 else ¬isOrRoot C0)
    (hC1no : if neg then ¬isAndRoot C1 else ¬isOrRoot C1)
    (hdep : max (C0.depthWith binaryCost) (C1.depthWith binaryCost) + 2 ≤ d) :
    ChildSpec rn rd d ch (compileAltChild neg ch (if neg then C0.and C1 else C0.or C1))
      (fun x => (if neg then C0.and C1 else C0.or C1).eval interpretation x ^^ neg) := by
  let sub := if neg then C0.and C1 else C0.or C1
  change ChildSpec rn rd d ch (compileAltChild neg ch sub)
    (fun x => sub.eval interpretation x ^^ neg)
  have heval (x : Fin n → Bool) : sub.eval interpretation x =
      if neg then C0.eval interpretation x && C1.eval interpretation x
      else C0.eval interpretation x || C1.eval interpretation x := by
    cases neg <;> simp [sub]
  have hSome {B X a0 a1 : Formula signature n} (hB : IsConstFreeAltNNF B)
      (hX : IsConstFreeAltNNF X) (hm : matchBin (if neg then .or else .and) X = some (a0, a1))
      (hBd : B.depthWith binaryCost + 2 ≤ d) (hXd : X.depthWith binaryCost + 2 ≤ d)
      (hcomm : ∀ x, sub.eval interpretation x =
        if neg then B.eval interpretation x && X.eval interpretation x
        else B.eval interpretation x || X.eval interpretation x) :
      ChildSpec rn rd d ch (altComb3 neg ch (compileAltNNF B) (compileAltNNF a0) (compileAltNNF a1))
        (fun x => sub.eval interpretation x ^^ neg) := by
    obtain ⟨ha0, ha1, hdX, heX⟩ := isConstFreeAltNNF_of_matchBin neg hX hm
    obtain ⟨hBne, hBcomp, hBlen⟩ := ih_le hB (by omega)
    obtain ⟨hA0ne, hA0comp, hA0len⟩ := ih_le ha0 (by omega)
    obtain ⟨hA1ne, hA1comp, hA1len⟩ := ih_le ha1 (by omega)
    refine ⟨by grind, fun x => ?_, ?_⟩
    · have he : sub.eval interpretation x =
          if neg then B.eval interpretation x &&
            (a0.eval interpretation x || a1.eval interpretation x)
          else B.eval interpretation x ||
            (a0.eval interpretation x && a1.eval interpretation x) := by
        rw [hcomm x, heX x]
        cases neg <;> rfl
      simpa only [he] using
        altComb3_channelComputes neg ch hBne hA0ne hA1ne hBcomp hA0comp hA1comp x
    · rw [altComb3_length]
      exact sideLenBound_bin3 (by omega) (fun k _ => hBlen (k + 1) (by omega))
        (fun k _ => hA0len k (by omega)) (fun k _ => hA1len k (by omega))
  have hmatch : matchBin (if neg then .and else .or) sub = some (C0, C1) := by
    cases neg <;> simp [sub, Formula.and, Formula.or, matchBin]
  rw [compileAltChild_bin_eq neg ch hmatch]
  cases hm1 : matchBin (if neg then .or else .and) C1 with
  | some p => exact hSome hC0 hC1 hm1 (by omega) (by omega) heval
  | none =>
    cases hm0 : matchBin (if neg then .or else .and) C0 with
    | some p =>
      exact hSome hC1 hC0 hm0 (by omega) (by omega) fun x => by
        rw [heval x]
        cases neg <;> simp [Bool.and_comm, Bool.or_comm]
    | none =>
      obtain ⟨h0ne, h0comp, _⟩ := ih_le hC0 (by omega)
      obtain ⟨h1ne, h1comp, _⟩ := ih_le hC1 (by omega)
      have h0l := length_compileAltNNF_of_matchBin_none neg hC0 hC0no hm0
      have h1l := length_compileAltNNF_of_matchBin_none neg hC1 hC1no hm1
      refine ⟨by grind, fun x => ?_,
        by simpa only [altComb2_length, h0l, h1l] using sideLenBound_three hr3 (by omega)⟩
      simpa only [heval x] using altComb2_channelComputes neg ch h0ne h1ne h0comp h1comp x

private theorem compileAltChild_spec {n rn rd d : ℕ} (hr3 : 3 * rd ≤ rn)
    (ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H → H.depthWith binaryCost < d →
      (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
      ∀ m, H.depthWith binaryCost ≤ m → rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m)
    (neg : Bool) (ch : ChannelSpec) {sub : Formula signature n}
    (hsub : IsConstFreeAltNNF sub)
    (hroot : if neg then ¬isOrRoot sub else ¬isAndRoot sub)
    (hdep : sub.depthWith binaryCost + 1 ≤ d) :
    ChildSpec rn rd d ch (compileAltChild neg ch sub)
      (fun x => sub.eval interpretation x ^^ neg) := by
  have hr_le : rd ≤ rn := by omega
  cases hsub with
  | input i =>
    have hch : compileAltChild neg ch (.input i) = ch.chanVar (litProg neg i) := rfl
    refine ⟨by grind, fun x => ?_, sideLenBound_one hr_le⟩
    have hx := ch.channelComputes_chanVar (computes_litProg neg i) x
    rw [hch]
    cases neg <;> simpa using hx
  | not_input i =>
    have hch : compileAltChild neg ch (Formula.input i).not = ch.chanVar (litProg (!neg) i) := rfl
    refine ⟨by grind, fun x => ?_, sideLenBound_one hr_le⟩
    have hx := ch.channelComputes_chanVar (computes_litProg (!neg) i) x
    rw [hch]
    cases neg <;> simpa using hx
  | @and C0 C1 hC0 hC1 hC0na hC1na =>
    cases neg
    · exact absurd trivial hroot
    · exact compileAltChild_bin_spec hr3 ih_le true ch hC0 hC1 hC0na hC1na
        (by simpa only [Formula.depthWith_and, binaryCost_and] using hdep)
  | @or C0 C1 hC0 hC1 hC0no hC1no =>
    cases neg
    · exact compileAltChild_bin_spec hr3 ih_le false ch hC0 hC1 hC0no hC1no
        (by simpa only [Formula.depthWith_or, binaryCost_or] using hdep)
    · exact absurd trivial hroot

/-- Parametric soundness and pure-integer exponential length bound for `compileAltNNF`:
for any natural numbers `rn, rd` with `3 * rd ≤ rn` and `4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3`,
every constant-free alternating NNF formula `F` of binary-gate depth `d` compiles to a non-empty
`A₆`-program `a₆`-computing `F` with `rd ^ d * |P| ≤ 2 * rn ^ d`. -/
theorem compileAltNNF_spec_parametric {n rn rd : ℕ} (hr3 : 3 * rd ≤ rn)
    (hcubic : 4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3) :
    ∀ (d : ℕ) (F : Formula signature n),
      IsConstFreeAltNNF F → F.depthWith binaryCost = d →
      (compileAltNNF F).toList ≠ [] ∧
      (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
      rd ^ d * (compileAltNNF F).toList.length ≤ 2 * rn ^ d := by
  have hr_le : rd ≤ rn := by omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H →
        H.depthWith binaryCost < d →
        (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
        ∀ m, H.depthWith binaryCost ≤ m →
          rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m := fun hH hlt => by
      obtain ⟨hne, hcomp, hlen⟩ := ih _ hlt _ hH rfl
      exact ⟨hne, hcomp, fun m hm => bound_lift hr_le hm hlen⟩
    have hBinStep (neg : Bool) {F0 F1 : Formula signature n}
        (hF0 : IsConstFreeAltNNF F0) (hF1 : IsConstFreeAltNNF F1)
        (h0r : if neg then ¬isOrRoot F0 else ¬isAndRoot F0)
        (h1r : if neg then ¬isOrRoot F1 else ¬isAndRoot F1)
        (hmax : max (F0.depthWith binaryCost) (F1.depthWith binaryCost) + 1 = d) :
        let P := combineChannels (compileAltChild neg leftChannel F0)
          (compileAltChild neg rightChannel F1)
        P.toList ≠ [] ∧ P.Computes a6 (fun x =>
          (F0.eval interpretation x ^^ neg) && (F1.eval interpretation x ^^ neg)) ∧
        rd ^ d * P.toList.length ≤ 2 * rn ^ d := by
      obtain ⟨hLne, hLcomp, hLb⟩ :=
        compileAltChild_spec hr3 ih_le neg leftChannel hF0 h0r (by omega)
      obtain ⟨_, hRcomp, hRb⟩ := compileAltChild_spec hr3 ih_le neg rightChannel hF1 h1r (by omega)
      exact ⟨by grind, computes_combineChannels hLcomp hRcomp, by
        rw [length_combineChannels]
        exact combine_sideLenBound hr3 hcubic (by omega) hLb hRb⟩
    intro F hF hdep
    cases hF with
    | input i =>
      obtain rfl : d = 0 := by simpa using hdep.symm
      rw [compileAltNNF_input]
      exact ⟨by grind, computes_litProg false i, by simp [length_litProg]⟩
    | not_input i =>
      obtain rfl : d = 0 := by simpa using hdep.symm
      rw [compileAltNNF_not_input]
      exact ⟨by grind, computes_litProg true i, by simp [length_litProg]⟩
    | @and F0 F1 hF0 hF1 hF0na hF1na =>
      obtain ⟨hne, hcomp, hlen⟩ := hBinStep false hF0 hF1 hF0na hF1na
        (by simpa only [Formula.depthWith_and, binaryCost_and] using hdep)
      rw [compileAltNNF_and]
      exact ⟨hne, fun x => (hcomp x).trans (if_congr (by simp) rfl rfl), hlen⟩
    | @or F0 F1 hF0 hF1 hF0no hF1no =>
      obtain ⟨hne, hcomp, hlen⟩ := hBinStep true hF0 hF1 hF0no hF1no
        (by simpa only [Formula.depthWith_or, binaryCost_or] using hdep)
      rw [compileAltNNF_or]
      exact ⟨by grind,
        fun x => (computes_negateA6 hne hcomp x).trans (if_congr (by simp) rfl rfl),
        (length_negateA6 _).symm ▸ hlen⟩

/-- **Computable `a₆`-target bound:** every constant-free alternating NNF formula `F` of
binary-gate depth `d` compiles via `compileAltNNF` to a non-empty `A₆`-program `a₆`-computing `F`
with `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem compileAltNNF_spec {n : ℕ} {F : Formula signature n} (hF : IsConstFreeAltNNF F) :
    (compileAltNNF F).toList ≠ [] ∧
    (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
    1000 ^ F.depthWith binaryCost * (compileAltNNF F).toList.length ≤
      2 * 3043 ^ F.depthWith binaryCost :=
  compileAltNNF_spec_parametric (by decide) (by decide) _ F hF rfl

/-- **`A₆` compilation for arbitrary target `σ ∈ C_{2,2}`:** for every constant-free alternating
NNF formula `F` of binary-gate depth `d` and every double transposition `σ ∈ C_{2,2}` of `A₆`,
there exists a non-empty `A₆`-program `P` that `σ`-computes `F` and satisfies
`1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem exists_a6_program_of_isConstFreeAltNNF {n : ℕ} {F : Formula signature n}
    (hF : IsConstFreeAltNNF F) {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList ≠ [] ∧
      P.Computes σ (F.eval interpretation) ∧
      1000 ^ F.depthWith binaryCost * P.toList.length ≤ 2 * 3043 ^ F.depthWith binaryCost := by
  obtain ⟨c, hc⟩ := exists_conj_a6_eq hσ
  obtain ⟨hne, hcomp, hlen⟩ := compileAltNNF_spec hF
  exact ⟨(compileAltNNF F).map (MulAut.conj c).toMonoidHom,
    by grind [MonoidProgram.length_map], computes_conj hc hcomp,
    by simpa only [MonoidProgram.length_map] using hlen⟩

/-- **Width-6 permutation branching-program bound (`Equiv.Perm (Fin 6)`):** mapping the
`A₆`-program into `S₆` gives a width-6 permutation branching program obeying the exact same
`1000 ^ d * |P| ≤ 2 * 3043 ^ d` bound. -/
theorem exists_perm6_program_of_isConstFreeAltNNF {n : ℕ} {F : Formula signature n}
    (hF : IsConstFreeAltNNF F) {σ : Perm (Fin 6)} (hσ : IsDoubleTransposition σ) :
    ∃ P : MonoidProgram (Fin n) Bool (Perm (Fin 6)),
      P.toList ≠ [] ∧
      P.Computes σ (F.eval interpretation) ∧
      1000 ^ F.depthWith binaryCost * P.toList.length ≤ 2 * 3043 ^ F.depthWith binaryCost := by
  obtain ⟨P, hne, hcomp, hlen⟩ :=
    exists_a6_program_of_isConstFreeAltNNF hF (σ := ⟨σ, hσ.mem_alternatingGroup⟩) hσ
  exact ⟨P.map (alternatingGroup (Fin 6)).subtype, by grind [MonoidProgram.length_map],
    hcomp.map _, by simpa only [MonoidProgram.length_map] using hlen⟩

/-! ### Section 5: Balanced alternating lengths `d = 0..5` (`1, 4, 12, 32, 112, 320`) -/

/-- Exact balanced alternating formula family on `n` variables (`[NeZero n]`) indexed by root
connective (`isAnd = true` for `and`-rooted, `false` for `or`-rooted). -/
@[expose] def balancedAltFormula {n : ℕ} [NeZero n] : ℕ → Bool → Formula signature n
  | 0, _ => .input 0
  | d + 1, true => (balancedAltFormula d false).and (balancedAltFormula d false)
  | d + 1, false => (balancedAltFormula d true).or (balancedAltFormula d true)

theorem isConstFreeAltNNF_balancedAltFormula {n : ℕ} [NeZero n] :
    ∀ d b, IsConstFreeAltNNF (balancedAltFormula (n := n) d b)
  | 0, _ => .input 0
  | d + 1, true =>
    .and (isConstFreeAltNNF_balancedAltFormula d false)
      (isConstFreeAltNNF_balancedAltFormula d false)
      (by cases d <;> simp [balancedAltFormula, isAndRoot, Formula.or])
      (by cases d <;> simp [balancedAltFormula, isAndRoot, Formula.or])
  | d + 1, false =>
    .or (isConstFreeAltNNF_balancedAltFormula d true)
      (isConstFreeAltNNF_balancedAltFormula d true)
      (by cases d <;> simp [balancedAltFormula, isOrRoot, Formula.and])
      (by cases d <;> simp [balancedAltFormula, isOrRoot, Formula.and])

theorem depthWith_balancedAltFormula {n : ℕ} [NeZero n] :
    ∀ d b, (balancedAltFormula (n := n) d b).depthWith binaryCost = d
  | 0, _ => by simp [balancedAltFormula]
  | d + 1, true => by simp [balancedAltFormula, depthWith_balancedAltFormula d false]
  | d + 1, false => by simp [balancedAltFormula, depthWith_balancedAltFormula d true]

private theorem compileAltChild_balanced1 {n : ℕ} [NeZero n] (neg : Bool) (ch : ChannelSpec) :
    compileAltChild neg ch (balancedAltFormula (n := n) 1 neg) =
      altComb2 neg ch (litProg false 0) (litProg false 0) := by
  have h0 := compileAltNNF_input (0 : Fin n)
  cases neg
  · exact congrArg₂ (altComb2 false ch) h0 h0
  · exact congrArg₂ (altComb2 true ch) h0 h0

/-- Exact recurrence `L(d + 3) = 4 * L(d + 1) + 16 * L(d)` for balanced alternating formulas. -/
theorem length_compileAltNNF_balanced_recurrence {n : ℕ} [NeZero n] (d : ℕ) :
    (compileAltNNF (balancedAltFormula (n := n) (d + 3) true)).toList.length =
      4 * (compileAltNNF (balancedAltFormula (n := n) (d + 1) true)).toList.length +
        16 * (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length := by
  have hch (ch : ChannelSpec) :
      compileAltChild false ch (balancedAltFormula (n := n) (d + 2) false) =
        altComb3 false ch (compileAltNNF (balancedAltFormula (n := n) (d + 1) true))
          (compileAltNNF (balancedAltFormula (n := n) d false))
          (compileAltNNF (balancedAltFormula (n := n) d false)) := rfl
  rw [balancedAltFormula, compileAltNNF_and, hch leftChannel, hch rightChannel]
  grind

/-- Dual balanced recurrence for `or`-rooted formulas. -/
theorem length_compileAltNNF_balanced_false_eq_true {n : ℕ} [NeZero n] :
    ∀ d, (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length =
      (compileAltNNF (balancedAltFormula (n := n) d true)).toList.length
  | 0 => rfl
  | 1 => by
    simp only [balancedAltFormula, compileAltNNF_or, compileAltNNF_and, compileAltChild,
      compileAltSide]
    grind
  | 2 => by
    conv_lhs => rw [balancedAltFormula, compileAltNNF_or]
    conv_rhs => rw [balancedAltFormula, compileAltNNF_and]
    grind [compileAltChild_balanced1]
  | d + 3 => by
    have h1 := length_compileAltNNF_balanced_false_eq_true (n := n) (d + 1)
    have h0 := length_compileAltNNF_balanced_false_eq_true (n := n) d
    have hch (ch : ChannelSpec) :
        compileAltChild true ch (balancedAltFormula (n := n) (d + 2) true) =
          altComb3 true ch (compileAltNNF (balancedAltFormula (n := n) (d + 1) false))
            (compileAltNNF (balancedAltFormula (n := n) d true))
            (compileAltNNF (balancedAltFormula (n := n) d true)) := rfl
    rw [length_compileAltNNF_balanced_recurrence (n := n) d]
    conv_lhs => rw [balancedAltFormula, compileAltNNF_or, hch leftChannel, hch rightChannel]
    grind

/-- Exact balanced compiled lengths for `d = 0, 1, 2, 3, 4, 5`: `1, 4, 12, 32, 112, 320`. -/
theorem length_compileAltNNF_balanced_0_to_5 {n : ℕ} [NeZero n] :
    (compileAltNNF (balancedAltFormula (n := n) 0 true)).toList.length = 1 ∧
    (compileAltNNF (balancedAltFormula (n := n) 1 true)).toList.length = 4 ∧
    (compileAltNNF (balancedAltFormula (n := n) 2 true)).toList.length = 12 ∧
    (compileAltNNF (balancedAltFormula (n := n) 3 true)).toList.length = 32 ∧
    (compileAltNNF (balancedAltFormula (n := n) 4 true)).toList.length = 112 ∧
    (compileAltNNF (balancedAltFormula (n := n) 5 true)).toList.length = 320 := by
  have h0 : (compileAltNNF (balancedAltFormula (n := n) 0 true)).toList.length = 1 := by
    simp [balancedAltFormula, compileAltNNF_input, length_litProg]
  have h1 : (compileAltNNF (balancedAltFormula (n := n) 1 true)).toList.length = 4 := by
    simp only [balancedAltFormula, compileAltNNF_and, compileAltChild, compileAltSide]
    grind
  have h2 : (compileAltNNF (balancedAltFormula (n := n) 2 true)).toList.length = 12 := by
    rw [balancedAltFormula, compileAltNNF_and]
    grind [compileAltChild_balanced1]
  have hstep (k : ℕ) : (compileAltNNF (balancedAltFormula (n := n) (k + 3) true)).toList.length =
      4 * (compileAltNNF (balancedAltFormula (n := n) (k + 1) true)).toList.length +
        16 * (compileAltNNF (balancedAltFormula (n := n) k true)).toList.length := by
    rw [length_compileAltNNF_balanced_recurrence, length_compileAltNNF_balanced_false_eq_true]
  exact ⟨h0, h1, h2, by rw [hstep 0, h1, h0], by rw [hstep 1, h2, h1],
    by rw [hstep 2, hstep 0, h2, h1, h0]⟩

/-! ### Section 6: Constant-free `{NAND}`-only formulas (forward inclusion & equal-depth caveat) -/

/-- A constant-free positive-leaf `{NAND}`-only formula on `n` Boolean inputs. -/
inductive NandFormula (n : ℕ) : Type
  /-- Positive input variable `xᵢ`. -/
  | input (i : Fin n)
  /-- Binary NAND gate `¬(left ∧ right)`. -/
  | nand (left right : NandFormula n)

namespace NandFormula

/-- Evaluate a `{NAND}`-only formula on a bitstring. -/
@[expose] def eval {n : ℕ} : NandFormula n → BitString n → Bool
  | .input i, x => x i
  | .nand l r, x => !(l.eval x && r.eval x)

/-- Gate depth of a `{NAND}`-only formula. -/
@[expose] def depth {n : ℕ} : NandFormula n → ℕ
  | .input _ => 0
  | .nand l r => max l.depth r.depth + 1

/-- Convert a `{NAND}`-only formula (or its negation when `neg = true`) to a constant-free
alternating NNF De Morgan formula of the exact same binary-gate depth. -/
@[expose] def toDeMorgan {n : ℕ} : NandFormula n → Bool → Formula signature n
  | .input i, false => .input i
  | .input i, true => (Formula.input i).not
  | .nand l r, false => (l.toDeMorgan true).or (r.toDeMorgan true)
  | .nand l r, true => (l.toDeMorgan false).and (r.toDeMorgan false)

theorem eval_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) (x : BitString n) :
    (F.toDeMorgan neg).eval interpretation x = (F.eval x ^^ neg) := by
  induction F generalizing neg with
  | input i => cases neg <;> simp [toDeMorgan, eval]
  | nand l r ihl ihr =>
    cases neg <;> simp only [toDeMorgan, Formula.eval_or, Formula.eval_and, eval, ihl, ihr] <;>
      cases l.eval x <;> cases r.eval x <;> rfl

theorem depthWith_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) :
    (F.toDeMorgan neg).depthWith binaryCost = F.depth := by
  induction F generalizing neg with
  | input _ => cases neg <;> simp [toDeMorgan, depth]
  | nand _ _ ihl ihr => cases neg <;> simp [toDeMorgan, depth, ihl, ihr]

theorem isConstFreeAltNNF_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) :
    IsConstFreeAltNNF (F.toDeMorgan neg) := by
  induction F generalizing neg with
  | input i => exact match neg with | false => .input i | true => .not_input i
  | nand l r ihl ihr =>
    cases neg
    · exact .or (ihl true) (ihr true)
        (by cases l <;> simp [toDeMorgan, isOrRoot, Formula.not, Formula.and])
        (by cases r <;> simp [toDeMorgan, isOrRoot, Formula.not, Formula.and])
    · exact .and (ihl false) (ihr false)
        (by cases l <;> simp [toDeMorgan, isAndRoot, Formula.or])
        (by cases r <;> simp [toDeMorgan, isAndRoot, Formula.or])

end NandFormula

/-- **Forward `{NAND}`-only compilation bound:** every constant-free `{NAND}`-only formula of depth
`d` is `σ`-computed (for every `σ ∈ C_{2,2}`) by a non-empty `A₆`-program obeying
`1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem exists_a6_program_of_nandFormula {n : ℕ} (F : NandFormula n)
    {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList ≠ [] ∧
      P.Computes σ F.eval ∧
      1000 ^ F.depth * P.toList.length ≤ 2 * 3043 ^ F.depth := by
  obtain ⟨P, hne, hcomp, hlen⟩ :=
    exists_a6_program_of_isConstFreeAltNNF (F.isConstFreeAltNNF_toDeMorgan false) hσ
  rw [F.depthWith_toDeMorgan false] at hlen
  exact ⟨P, hne, fun x => by rw [hcomp x, F.eval_toDeMorgan false x, Bool.xor_false], hlen⟩

/-- **Equal-depth converse caveat:** the constant-free alternating NNF formula `x₀ ∧ x₁` has
binary-gate depth `1`, yet no positive-leaf `{NAND}`-only formula of depth `≤ 1` computes
`x₀ && x₁` (the reverse conversion at equal depth requires negated leaves and an optional root
negation). -/
theorem not_exists_nandFormula_depth_le_one_and2 :
    ¬∃ F : NandFormula 2, F.depth ≤ 1 ∧ ∀ x : BitString 2, F.eval x = (x 0 && x 1) := by
  rintro ⟨F, hdep, heval⟩
  cases F with
  | input i =>
    have h1 := heval ![true, false]
    have h2 := heval ![false, true]
    fin_cases i <;> simp [NandFormula.eval] at h1 h2
  | nand l r =>
    cases l <;> cases r
    · have h0 := heval (fun _ => false)
      simp [NandFormula.eval] at h0
    all_goals simp [NandFormula.depth] at hdep

end Cslib.Circuits.Boolean.BarringtonA6D8
