/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Branch-and-Bound Trees, Hardness Measures, and Affine Reductions

This module develops the abstract model of general branch-and-bound (BB) certificate trees over
`ℝⁿ` branching on arbitrary integral split disjunctions `(π ⬝ᵥ x ≤ π₀) ∨ (π ⬝ᵥ x ≥ π₀ + 1)` with
`π ∈ ℤⁿ` and `π₀ ∈ ℤ`, following [DeyDubeyMolinaro2023, §§2–4, pp. 6–11]. It formalizes the tree
complexity measures, the rank-to-hardness lower bound (Lemma 1), monotonicity and integral affine
transfer reductions (Lemmas 4–6 and Corollaries 2–4), and the Helly-based infeasibility lower
bound (Lemma 7, the Generalized Dadush–Tiwari Lemma). Results are generalized from polytopes to
arbitrary bounded sets (or finite intersections of convex sets); the paper's downstream exponential
lower-bound instances (packing, set-cover, cross-polytope, smoothed cross-polytope, and TSP in
§§4.1–7) are not formalized here.

## Main definitions

* `Cslib.Algorithms.BranchAndBound.IsIntegerPoint`, `Cslib.Algorithms.BranchAndBound.integerHull`:
  integer vectors in `ℝⁿ` and the integer hull `conv(P ∩ ℤⁿ)`.
* `Cslib.Algorithms.BranchAndBound.BBTree`: general branch-and-bound trees, leaf constraint
  regions, leaf evaluation `BBTree.eval`, point separation `BBTree.Separates`, infeasibility
  certification `BBTree.CertifiesInfeas`, and optimization certification `BBTree.Solves`.
* `Cslib.Algorithms.BranchAndBound.BBdepth`, `Cslib.Algorithms.BranchAndBound.BBrank`,
  `Cslib.Algorithms.BranchAndBound.BBminSize`, `Cslib.Algorithms.BranchAndBound.BBhardness`:
  tree-size complexity measures for separation and optimization over bounded sets.
* `Cslib.Algorithms.BranchAndBound.IntegralAffineMap`,
  `Cslib.Algorithms.BranchAndBound.BBTree.pullback`:
  integral affine transformations `x ↦ C x + d` and tree pullback simulation.

## Main results

* `Cslib.Algorithms.BranchAndBound.BBTree.exists_universal_grid_bbTree`: every bounded set `P`
  admits a finite BB tree whose non-empty leaf atoms are integer singletons.
* `Cslib.Algorithms.BranchAndBound.isPolytope_integerHull`: the integer hull of a bounded set
  is a compact convex polytope.
* `Cslib.Algorithms.BranchAndBound.BBrank_le_BBhardness`: `BBrank P ≤ BBhardness P` for bounded
  sets `P` ([DeyDubeyMolinaro2023, Lemma 1, §2, p. 7]).
* `Cslib.Algorithms.BranchAndBound.affine_simulation`,
  `Cslib.Algorithms.BranchAndBound.BBrank_affine_le`,
  `Cslib.Algorithms.BranchAndBound.BBhardness_affine_le`: hardness transfer under integral
  affine maps ([DeyDubeyMolinaro2023, §3, pp. 8–10]).
* `Cslib.Algorithms.BranchAndBound.helly_infeas_leaf_lower_bound`: Helly-based lower bound on
  BB trees certifying integer-infeasibility of an intersection of convex constraints
  ([DeyDubeyMolinaro2023, Lemma 7, §4, p. 11]).

## References

* [DeyDubeyMolinaro2023] (arXiv:2103.09807v2, 19 January 2022): abstract BB trees and
  complexity measures (§2, Definitions 1–3, pp. 6–7), BB rank vs. BB hardness (§2, Lemma 1, p. 7),
  monotonicity and integral affine transfer (§3, Lemmas 4–6 and Corollaries 2–4, pp. 8–10), and
  the Generalized Dadush–Tiwari Lemma (§4, Lemma 7, p. 11).
* [DadushTiwari2020]: original Helly-based leaf lower bound for branching proofs generalized in
  `helly_infeas_leaf_lower_bound` (see [DeyDubeyMolinaro2023, §4, Lemma 7, p. 11]).
-/

public section

namespace Cslib.Algorithms.BranchAndBound

open Set Finset

/-! ### Integer points and integer hull -/

/-- A point in `Fin n → ℝ` is integral if every coordinate is an integer. -/
@[expose] def IsIntegerPoint {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∃ k : ℤ, x i = k

theorem isIntegerPoint_iff_exists_intVec {n : ℕ} (x : Fin n → ℝ) :
    IsIntegerPoint x ↔ ∃ z : Fin n → ℤ, x = fun i => (z i : ℝ) := by
  constructor
  · intro hx
    choose z hz using hx
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩

/-- The integer hull `P_I = conv(P ∩ ℤⁿ)` of a set `P ⊆ ℝⁿ`. -/
@[expose] def integerHull {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ {x ∈ P | IsIntegerPoint x}

theorem integerHull_subset_of_convex {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) :
    integerHull P ⊆ P :=
  convexHull_min (fun _ hx => hx.1) hP

theorem integerHull_mono {n : ℕ} {Q P : Set (Fin n → ℝ)} (hQP : Q ⊆ P) :
    integerHull Q ⊆ integerHull P :=
  convexHull_mono fun _ hx => ⟨hQP hx.1, hx.2⟩

theorem isIntegerPoint_cast {n : ℕ} (z : Fin n → ℤ) :
    IsIntegerPoint (fun i => (z i : ℝ)) :=
  fun i => ⟨z i, rfl⟩

theorem mem_integerHull_of_mem_isInteger {n : ℕ} {P : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hxP : x ∈ P) (hxZ : IsIntegerPoint x) : x ∈ integerHull P :=
  subset_convexHull ℝ _ ⟨hxP, hxZ⟩

/-! ### Abstract branch-and-bound trees -/

/-- An abstract general branch-and-bound (BB) tree over `ℝⁿ`
([DeyDubeyMolinaro2023, §2, Definition 1, p. 6]). Each internal node splits on an integral
disjunction `(π ⬝ᵥ x ≤ π₀) ∨ (π ⬝ᵥ x ≥ π₀ + 1)` with `π : Fin n → ℤ` and `π₀ : ℤ`. -/
inductive BBTree (n : ℕ) : Type
  | leaf : BBTree n
  | branch (π : Fin n → ℤ) (π₀ : ℤ) (left right : BBTree n) : BBTree n
  deriving DecidableEq

namespace BBTree

/-- Number of leaf nodes in a BB tree. -/
@[expose] def numLeaves {n : ℕ} : BBTree n → ℕ
  | leaf => 1
  | branch _ _ l r => l.numLeaves + r.numLeaves

/-- Total number of nodes in a BB tree. -/
@[expose] def size {n : ℕ} : BBTree n → ℕ
  | leaf => 1
  | branch _ _ l r => 1 + l.size + r.size

theorem numLeaves_pos {n : ℕ} (t : BBTree n) : 0 < t.numLeaves := by
  induction t with
  | leaf => exact Nat.one_pos
  | branch _ _ l r _ _ => simp only [numLeaves]; omega

theorem size_pos {n : ℕ} (t : BBTree n) : 0 < t.size := by
  induction t with
  | leaf => exact Nat.one_pos
  | branch _ _ l r _ _ => simp only [size]; omega

theorem size_eq_two_mul_numLeaves_sub_one {n : ℕ} (t : BBTree n) :
    t.size = 2 * t.numLeaves - 1 := by
  induction t with
  | leaf => rfl
  | branch _ _ l r ihl ihr =>
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    simp only [size, numLeaves]
    omega

/-- Cast an integer vector `π : Fin n → ℤ` to `Fin n → ℝ`. -/
@[expose] def castIntVec {n : ℕ} (π : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (π i : ℝ)

/-- List of branching-constraint regions across all leaves of `t`. -/
@[expose] def leafConstraintSets {n : ℕ} : BBTree n → List (Set (Fin n → ℝ))
  | leaf => [Set.univ]
  | branch π π₀ l r =>
    let leSet : Set (Fin n → ℝ) := {x | castIntVec π ⬝ᵥ x ≤ (π₀ : ℝ)}
    let geSet : Set (Fin n → ℝ) := {x | (π₀ : ℝ) + 1 ≤ castIntVec π ⬝ᵥ x}
    (l.leafConstraintSets.map (· ∩ leSet)) ++ (r.leafConstraintSets.map (· ∩ geSet))

theorem length_leafConstraintSets {n : ℕ} (t : BBTree n) :
    t.leafConstraintSets.length = t.numLeaves := by
  induction t with
  | leaf => rfl
  | branch _ _ l r ihl ihr =>
    simp [leafConstraintSets, numLeaves, ihl, ihr]

theorem leafConstraintSets_convex {n : ℕ} (t : BBTree n) :
    ∀ C ∈ t.leafConstraintSets, Convex ℝ C := by
  induction t with
  | leaf =>
    intro C hC
    simp only [leafConstraintSets, List.mem_singleton] at hC
    rw [hC]
    exact convex_univ
  | branch π π₀ l r ihl ihr =>
    intro C hC
    simp only [leafConstraintSets, List.mem_append, List.mem_map] at hC
    have hle : Convex ℝ {x : Fin n → ℝ | castIntVec π ⬝ᵥ x ≤ (π₀ : ℝ)} := by
      intro x hx y hy a b ha hb hab
      change castIntVec π ⬝ᵥ (a • x + b • y) ≤ (π₀ : ℝ)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (castIntVec π ⬝ᵥ x) + b * (castIntVec π ⬝ᵥ y)
          ≤ a * (π₀ : ℝ) + b * (π₀ : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * (π₀ : ℝ) := by ring
        _ = (π₀ : ℝ) := by rw [hab, one_mul]
    have hge : Convex ℝ {x : Fin n → ℝ | (π₀ : ℝ) + 1 ≤ castIntVec π ⬝ᵥ x} := by
      intro x hx y hy a b ha hb hab
      change (π₀ : ℝ) + 1 ≤ castIntVec π ⬝ᵥ (a • x + b • y)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc (π₀ : ℝ) + 1
          = (a + b) * ((π₀ : ℝ) + 1) := by rw [hab, one_mul]
        _ = a * ((π₀ : ℝ) + 1) + b * ((π₀ : ℝ) + 1) := by ring
        _ ≤ a * (castIntVec π ⬝ᵥ x) + b * (castIntVec π ⬝ᵥ y) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    rcases hC with ⟨C', hC', rfl⟩ | ⟨C', hC', rfl⟩
    · exact (ihl C' hC').inter hle
    · exact (ihr C' hC').inter hge

/-- Every integer point satisfies the branching constraints of at least one leaf. -/
theorem exists_leafConstraintSet_mem_of_isInteger {n : ℕ} (t : BBTree n) {x : Fin n → ℝ}
    (hx : IsIntegerPoint x) : ∃ C ∈ t.leafConstraintSets, x ∈ C := by
  rcases (isIntegerPoint_iff_exists_intVec x).1 hx with ⟨z, rfl⟩
  induction t with
  | leaf => exact ⟨Set.univ, by simp [leafConstraintSets], Set.mem_univ _⟩
  | branch π π₀ l r ihl ihr =>
    have hdot : castIntVec π ⬝ᵥ (fun i => (z i : ℝ)) = ((π ⬝ᵥ z : ℤ) : ℝ) := by
      simp [castIntVec, dotProduct]
    by_cases h : π ⬝ᵥ z ≤ π₀
    · obtain ⟨C, hC, hxC⟩ := ihl
      refine ⟨C ∩ {x | castIntVec π ⬝ᵥ x ≤ (π₀ : ℝ)}, ?_, hxC, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨C, hC, rfl⟩)
      · change castIntVec π ⬝ᵥ (fun i => (z i : ℝ)) ≤ (π₀ : ℝ)
        rw [hdot]
        exact_mod_cast h
    · have hge : π₀ + 1 ≤ π ⬝ᵥ z := by omega
      obtain ⟨C, hC, hxC⟩ := ihr
      refine ⟨C ∩ {x | (π₀ : ℝ) + 1 ≤ castIntVec π ⬝ᵥ x}, ?_, hxC, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.2 ⟨C, hC, rfl⟩)
      · change (π₀ : ℝ) + 1 ≤ castIntVec π ⬝ᵥ (fun i => (z i : ℝ))
        rw [hdot]
        exact_mod_cast hge

/-- Union `t.eval P` of all leaf atoms of `t` on `P`
([DeyDubeyMolinaro2023, Definition 1, §2, p. 6]). -/
@[expose] def eval {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ C ∈ t.leafConstraintSets, P ∩ C

theorem mem_eval_iff {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ t.eval P ↔ x ∈ P ∧ ∃ C ∈ t.leafConstraintSets, x ∈ C := by
  simp [eval]

theorem eval_subset {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) : t.eval P ⊆ P := by
  intro x hx
  exact ((t.mem_eval_iff P x).1 hx).1

/-- Monotonicity of leaf evaluation: `Q ⊆ P` implies `t.eval Q ⊆ t.eval P`
([DeyDubeyMolinaro2023, Lemma 4, §3, p. 8], generalized from polytopes to arbitrary sets
`Q ⊆ P ⊆ ℝⁿ`). -/
theorem eval_mono {n : ℕ} (t : BBTree n) {Q P : Set (Fin n → ℝ)} (hQP : Q ⊆ P) :
    t.eval Q ⊆ t.eval P := by
  intro x hx
  rcases (t.mem_eval_iff Q x).1 hx with ⟨hxQ, C, hC, hxC⟩
  exact (t.mem_eval_iff P x).2 ⟨hQP hxQ, C, hC, hxC⟩

theorem integer_subset_eval {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) :
    {x ∈ P | IsIntegerPoint x} ⊆ t.eval P := by
  intro x ⟨hxP, hxZ⟩
  obtain ⟨C, hC, hxC⟩ := t.exists_leafConstraintSet_mem_of_isInteger hxZ
  exact (t.mem_eval_iff P x).2 ⟨hxP, C, hC, hxC⟩

/-- `t` separates `x` from `P` if `x ∉ convexHull ℝ (t.eval P)`
([DeyDubeyMolinaro2023, Definition 1, §2, p. 6]). -/
@[expose] def Separates {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  x ∉ convexHull ℝ (t.eval P)

/-- `t` certifies integer-infeasibility of `P` if `t.eval P = ∅`
([DeyDubeyMolinaro2023, Definition 1, §2, p. 6]). -/
@[expose] def CertifiesInfeas {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) : Prop :=
  t.eval P = ∅

/-- `t` solves `max_{x ∈ P ∩ ℤⁿ} ⟨c, x⟩` if every leaf atom `P ∩ C` is either empty or has its
objective values bounded above by the objective value at some point in `integerHull P`.

On bounded sets `P`, this two-clause condition matches the three-clause LP pruning definition
(i)–(iii) in [DeyDubeyMolinaro2023, Definition 1, §2, p. 6]:
* Clause (i) (empty atom) is `P ∩ C = ∅`.
* When `P ∩ ℤⁿ` is nonempty and `P` is bounded, `P ∩ ℤⁿ` is finite
  (`finite_isIntegerPoint_of_isBounded`), so `c` attains its maximum over `integerHull P` at an
  integer point `z* ∈ P ∩ ℤⁿ`. By `exists_leafConstraintSet_mem_of_isInteger`, `z*` lies in some
  leaf atom `P ∩ C*`; when `t.Solves P c` holds, every `x ∈ P ∩ C*` satisfies `c ⬝ᵥ x ≤ c ⬝ᵥ z*`,
  so `z*` is an integral optimal solution of that leaf (clause (ii)), and every other nonempty
  leaf atom is bounded above by `c ⬝ᵥ z*` (clause (iii)). Conversely, any integer point
  `y ∈ P ∩ ℤⁿ` witnessing clause (ii) or (iii) belongs to `integerHull P`
  (`mem_integerHull_of_mem_isInteger`).
* When `P ∩ ℤⁿ = ∅`, `integerHull P = ∅` and `Solves` is equivalent to `CertifiesInfeas`
  (`solves_iff_certifiesInfeas_of_infeas`), matching Definition 1's infeasibility case. -/
@[expose] def Solves {n : ℕ} (t : BBTree n) (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) : Prop :=
  ∀ C ∈ t.leafConstraintSets,
    (P ∩ C = ∅) ∨ ∃ y ∈ integerHull P, ∀ x ∈ P ∩ C, c ⬝ᵥ x ≤ c ⬝ᵥ y

theorem solves_iff_certifiesInfeas_of_infeas {n : ℕ} (t : BBTree n) {P : Set (Fin n → ℝ)}
    (hinf : {x ∈ P | IsIntegerPoint x} = ∅) (c : Fin n → ℝ) :
    t.Solves P c ↔ t.CertifiesInfeas P := by
  have hPI : integerHull P = ∅ := by simp [integerHull, hinf]
  constructor
  · intro hsol
    ext x
    simp only [mem_eval_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hxP C hC hxC
    rcases hsol C hC with hEmp | ⟨y, hy, _⟩
    · have : x ∈ P ∩ C := ⟨hxP, hxC⟩
      rw [hEmp] at this
      exact this
    · rw [hPI] at hy
      exact hy
  · intro hcert C _
    left
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro ⟨hxP, hxC⟩
    have hx : x ∈ t.eval P := (t.mem_eval_iff P x).2 ⟨hxP, C, ‹_›, hxC⟩
    rw [hcert] at hx
    exact hx

/-! ### Grafting and universal grid BB trees for bounded sets -/

/-- Replace every leaf of `t₁` with a copy of `t₂`. -/
@[expose] def append {n : ℕ} : BBTree n → BBTree n → BBTree n
  | leaf, t₂ => t₂
  | branch π π₀ l r, t₂ => branch π π₀ (l.append t₂) (r.append t₂)

theorem mem_leafConstraintSets_append {n : ℕ} (t₁ t₂ : BBTree n) (C : Set (Fin n → ℝ)) :
    C ∈ (t₁.append t₂).leafConstraintSets ↔
      ∃ C₁ ∈ t₁.leafConstraintSets, ∃ C₂ ∈ t₂.leafConstraintSets, C = C₁ ∩ C₂ := by
  induction t₁ generalizing C with
  | leaf =>
    simp only [append, leafConstraintSets, List.mem_singleton, exists_eq_left, Set.univ_inter]
    exact ⟨fun h => ⟨C, h, rfl⟩, fun ⟨C₂, hC₂, hEq⟩ => hEq ▸ hC₂⟩
  | branch π π₀ l r ihl ihr =>
    simp only [append, leafConstraintSets, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩)
      · obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (ihl D).1 hD
        exact ⟨_, Or.inl ⟨C₁, hC₁, rfl⟩, C₂, hC₂, by
          ext x; simp only [Set.mem_inter_iff]; tauto⟩
      · obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (ihr D).1 hD
        exact ⟨_, Or.inr ⟨C₁, hC₁, rfl⟩, C₂, hC₂, by
          ext x; simp only [Set.mem_inter_iff]; tauto⟩
    · rintro ⟨_, (⟨C₁, hC₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩), C₂, hC₂, rfl⟩
      · left
        exact ⟨C₁ ∩ C₂, (ihl (C₁ ∩ C₂)).2 ⟨C₁, hC₁, C₂, hC₂, rfl⟩,
          by ext x; simp only [Set.mem_inter_iff]; tauto⟩
      · right
        exact ⟨C₁ ∩ C₂, (ihr (C₁ ∩ C₂)).2 ⟨C₁, hC₁, C₂, hC₂, rfl⟩,
          by ext x; simp only [Set.mem_inter_iff]; tauto⟩

private def intUnitVec {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

private lemma castIntVec_intUnitVec_dot {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    castIntVec (intUnitVec i) ⬝ᵥ x = x i := by
  simp [castIntVec, intUnitVec, dotProduct]

private def coordStair {n : ℕ} (i : Fin n) : ℤ → ℕ → BBTree n
  | _, 0 => leaf
  | z₀, k + 1 => branch (intUnitVec i) (z₀ - 1) (coordStair i (z₀ - 1) k) leaf

private lemma coordStair_spec {n : ℕ} (i : Fin n) (z₀ : ℤ) (k : ℕ) :
    ∀ C ∈ (coordStair i z₀ k).leafConstraintSets,
      (∀ x ∈ C, x i ≤ (z₀ : ℝ) → x i ≤ ((z₀ - (k : ℤ) : ℤ) : ℝ)) ∨
        (∃ z : ℤ, ∀ x ∈ C, x i ≤ (z₀ : ℝ) → x i = (z : ℝ)) := by
  induction k generalizing z₀ with
  | zero =>
    intro C hC
    simp only [coordStair, leafConstraintSets, List.mem_singleton] at hC
    subst hC
    left
    intro x _ hx
    simpa using hx
  | succ k ih =>
    intro C hC
    simp only [coordStair, leafConstraintSets, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C', hC', rfl⟩ | ⟨C', _, rfl⟩
    · rcases ih (z₀ - 1) C' hC' with hleft | ⟨z, hz⟩
      · left
        intro x ⟨hxC', hxle⟩ _
        dsimp only [Set.mem_ofPred_eq] at hxle
        rw [castIntVec_intUnitVec_dot] at hxle
        have hxle' : x i ≤ ((z₀ - 1 : ℤ) : ℝ) := by push_cast at hxle ⊢; linarith
        have hres := hleft x hxC' hxle'
        push_cast at hres ⊢
        linarith
      · right
        refine ⟨z, fun x ⟨hxC', hxle⟩ _ => ?_⟩
        dsimp only [Set.mem_ofPred_eq] at hxle
        rw [castIntVec_intUnitVec_dot] at hxle
        have hxle' : x i ≤ ((z₀ - 1 : ℤ) : ℝ) := by push_cast at hxle ⊢; linarith
        exact hz x hxC' hxle'
    · right
      refine ⟨z₀, fun x ⟨_, hxge⟩ hxle => ?_⟩
      dsimp only [Set.mem_ofPred_eq] at hxge
      rw [castIntVec_intUnitVec_dot] at hxge
      push_cast at hxge
      linarith

private def coordGridTree {n : ℕ} (i : Fin n) (B : ℕ) : BBTree n :=
  branch (intUnitVec i) (B : ℤ) (coordStair i (B : ℤ) (2 * B + 1)) leaf

private lemma coordGridTree_spec {n : ℕ} (i : Fin n) (B : ℕ) :
    ∀ C ∈ (coordGridTree i B).leafConstraintSets,
      (∀ x ∈ C, (B : ℝ) + 1 ≤ x i) ∨
        (∀ x ∈ C, x i ≤ -((B : ℝ) + 1)) ∨
        (∃ z : ℤ, ∀ x ∈ C, x i = (z : ℝ)) := by
  intro C hC
  simp only [coordGridTree, leafConstraintSets, List.mem_append, List.mem_map,
    List.mem_singleton] at hC
  rcases hC with ⟨C', hC', rfl⟩ | ⟨_, rfl, rfl⟩
  · rcases coordStair_spec i (B : ℤ) (2 * B + 1) C' hC' with hlow | ⟨z, hz⟩
    · right; left
      intro x ⟨hxC', hxB⟩
      dsimp only [Set.mem_ofPred_eq] at hxB
      rw [castIntVec_intUnitVec_dot] at hxB
      have hres := hlow x hxC' (by simpa using hxB)
      push_cast at hres
      linarith
    · right; right
      refine ⟨z, fun x ⟨hxC', hxB⟩ => ?_⟩
      dsimp only [Set.mem_ofPred_eq] at hxB
      rw [castIntVec_intUnitVec_dot] at hxB
      exact hz x hxC' (by simpa using hxB)
  · left
    intro x ⟨_, hxge⟩
    dsimp only [Set.mem_ofPred_eq] at hxge
    rw [castIntVec_intUnitVec_dot] at hxge
    simpa using hxge

private def prefixGridTree {n : ℕ} (B : ℕ) : ∀ m : ℕ, m ≤ n → BBTree n
  | 0, _ => leaf
  | m + 1, hm =>
    (prefixGridTree B m (Nat.le_of_succ_le hm)).append (coordGridTree ⟨m, hm⟩ B)

private lemma prefixGridTree_spec {n : ℕ} (B : ℕ) (m : ℕ) (hm : m ≤ n) :
    ∀ C ∈ (prefixGridTree B m hm).leafConstraintSets,
      (∀ x ∈ C, ∃ i : Fin n, i.val < m ∧ (B : ℝ) < |x i|) ∨
        (∀ i : Fin n, i.val < m → ∃ z : ℤ, ∀ x ∈ C, x i = (z : ℝ)) := by
  induction m with
  | zero =>
    intro C _
    right
    intro i hi
    omega
  | succ m ih =>
    intro C hC
    simp only [prefixGridTree, mem_leafConstraintSets_append] at hC
    rcases hC with ⟨C₁, hC₁, C₂, hC₂, rfl⟩
    rcases ih (Nat.le_of_succ_le hm) C₁ hC₁ with h1 | h1
    · left
      intro x hx
      obtain ⟨i, hi, hbi⟩ := h1 x hx.1
      exact ⟨i, Nat.lt_succ_of_lt hi, hbi⟩
    · rcases coordGridTree_spec ⟨m, hm⟩ B C₂ hC₂ with hup | hlow | ⟨zm, hzm⟩
      · left
        intro x hx
        refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, ?_⟩
        have hxm := hup x hx.2
        have habs : x ⟨m, hm⟩ ≤ |x ⟨m, hm⟩| := le_abs_self _
        linarith
      · left
        intro x hx
        refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, ?_⟩
        have hxm := hlow x hx.2
        have habs : -x ⟨m, hm⟩ ≤ |x ⟨m, hm⟩| := neg_le_abs _
        linarith
      · right
        intro i hi
        by_cases him : i.val = m
        · have hieq : i = ⟨m, hm⟩ := Fin.ext him
          subst hieq
          exact ⟨zm, fun x hx => hzm x hx.2⟩
        · obtain ⟨zi, hzi⟩ := h1 i (by omega)
          exact ⟨zi, fun x hx => hzi x hx.1⟩

/-- Every bounded set `P` admits a single finite BB tree whose non-empty leaf atoms are all
integer singletons, so it simultaneously separates every `x ∈ P \ integerHull P` and solves
every linear objective `c`. -/
theorem exists_universal_grid_bbTree {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ t : BBTree n,
      (∀ C ∈ t.leafConstraintSets, P ∩ C = ∅ ∨
        ∃ z : Fin n → ℤ, ∀ x ∈ P ∩ C, x = fun i => (z i : ℝ)) ∧
      (∀ x ∈ P, x ∉ integerHull P → t.Separates P x) ∧
      (∀ c : Fin n → ℝ, t.Solves P c) := by
  obtain ⟨R, hR⟩ := hP.subset_closedBall (0 : Fin n → ℝ)
  obtain ⟨B, hB⟩ := exists_nat_gt R
  let t : BBTree n := prefixGridTree B n le_rfl
  have hPart : ∀ C ∈ t.leafConstraintSets, P ∩ C = ∅ ∨
      ∃ z : Fin n → ℤ, ∀ x ∈ P ∩ C, x = fun i => (z i : ℝ) := by
    intro C hC
    rcases prefixGridTree_spec B n le_rfl C hC with hOut | hInt
    · left
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro ⟨hxP, hxC⟩
      obtain ⟨i, _, hi⟩ := hOut x hxC
      have hxnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hxP
      have hcoord : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      linarith
    · right
      choose z hz using (fun i => hInt i i.isLt)
      exact ⟨z, fun x ⟨_, hxC⟩ => funext fun i => hz i x hxC⟩
  refine ⟨t, hPart, ?_, ?_⟩
  · intro x _ hxPI hsep
    have hsub : t.eval P ⊆ integerHull P := by
      intro y hy
      rcases (t.mem_eval_iff P y).1 hy with ⟨hyP, C, hC, hyC⟩
      rcases hPart C hC with hEmp | ⟨z, hz⟩
      · exfalso
        have : y ∈ P ∩ C := ⟨hyP, hyC⟩
        rw [hEmp] at this
        exact this
      · exact mem_integerHull_of_mem_isInteger hyP ((hz y ⟨hyP, hyC⟩) ▸ isIntegerPoint_cast z)
    exact hxPI (convexHull_min hsub (convex_convexHull ℝ _) hsep)
  · intro c C hC
    rcases hPart C hC with hEmp | ⟨z, hz⟩
    · exact Or.inl hEmp
    · by_cases hne : (P ∩ C).Nonempty
      · right
        obtain ⟨y, hyP, hyC⟩ := hne
        have hyEq : y = fun i => (z i : ℝ) := hz y ⟨hyP, hyC⟩
        have hyZ : IsIntegerPoint y := hyEq ▸ isIntegerPoint_cast z
        refine ⟨y, mem_integerHull_of_mem_isInteger hyP hyZ, fun x hx => ?_⟩
        rw [hz x hx, ← hyEq]
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

end BBTree

/-! ### Depth, rank, and hardness measures -/

/-- Minimum total node count (`BBTree.size`) of a BB certificate tree separating `x` from `P`
([DeyDubeyMolinaro2023, Definition 2, §2, p. 7], generalized from polytopes to arbitrary sets
`P ⊆ ℝⁿ`). Because `sInf` on `ℕ` falls back to `0` on the empty set while every actual tree has
`t.size ≥ 1`, `BBdepth x P = 0` indicates that no finite split-disjunction tree separates `x` from
`P`. In particular, by `BBTree.integer_subset_eval`, no finite tree separates any
`x ∈ integerHull P`, so `BBdepth x P = 0` for all `x ∈ integerHull P` even when `P` is bounded;
existence of a separating tree (and hence the minimum-size interpretation, with `BBdepth x P ≥ 1`)
is guaranteed for `x ∈ P \ integerHull P` when `P` is bounded by
`BBTree.exists_universal_grid_bbTree`. -/
@[expose] noncomputable def BBdepth {n : ℕ} (x : Fin n → ℝ) (P : Set (Fin n → ℝ)) : ℕ :=
  sInf {k : ℕ | ∃ t : BBTree n, t.Separates P x ∧ t.size = k}

/-- Minimum total node count (`BBTree.size`) of a BB certificate tree solving
`max_{x ∈ P ∩ ℤⁿ} ⟨c, x⟩` ([DeyDubeyMolinaro2023, §2, p. 6], generalized from polytopes to
arbitrary sets `P ⊆ ℝⁿ`). Because `sInf` on `ℕ` falls back to `0` on the empty set while every
actual tree has `t.size ≥ 1`, `BBminSize P c = 0` indicates that no finite split-disjunction
certificate tree solves `(P, c)` (for example, `P = Set.univ` with `c = ![1]`); the minimum-size
interpretation applies under an existence hypothesis (guaranteed for bounded `P` by
`BBTree.exists_universal_grid_bbTree`). -/
@[expose] noncomputable def BBminSize {n : ℕ} (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ t : BBTree n, t.Solves P c ∧ t.size = k}

/-- `BBrank P = sup_{x ∈ P \ integerHull P} BBdepth x P`
([DeyDubeyMolinaro2023, Definition 3, §2, p. 7], generalized from polytopes to arbitrary sets
`P ⊆ ℝⁿ`), using `ℕ`-valued `sSup` (which is `0` when `P \ integerHull P` is empty or the set of
depths is unbounded). For bounded `P`, the depths are bounded above (`BBrank_bddAbove`) and the
supremum is attained whenever `P \ integerHull P` is nonempty (`exists_attains_BBrank`). -/
@[expose] noncomputable def BBrank {n : ℕ} (P : Set (Fin n → ℝ)) : ℕ :=
  sSup (Set.image (fun x => BBdepth x P) (P \ integerHull P))

/-- `BBhardness P = sup_{c ∈ ℝⁿ} BBminSize P c` ([DeyDubeyMolinaro2023, §2, p. 6], generalized
from polytopes to arbitrary sets `P ⊆ ℝⁿ`), using `ℕ`-valued `sSup` (which is `0` when the set of
minimum sizes is unbounded). On unbounded `P` (such as `P = Set.univ`), objectives `c` with no
finite solving tree yield `BBminSize P c = 0`, which is absorbed by `sSup` (for instance,
`BBhardness Set.univ = 1` from `c = 0`, even though `c = ![1]` admits no finite solving tree).
The intended worst-case hardness interpretation holds for bounded `P`, where every objective admits
a finite solving tree by `BBTree.exists_universal_grid_bbTree`. -/
@[expose] noncomputable def BBhardness {n : ℕ} (P : Set (Fin n → ℝ)) : ℕ :=
  sSup (Set.range (fun c : Fin n → ℝ => BBminSize P c))

theorem BBdepth_le_of_separates {n : ℕ} {x : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {t : BBTree n} (ht : t.Separates P x) : BBdepth x P ≤ t.size :=
  Nat.sInf_le ⟨t, ht, rfl⟩

theorem le_BBdepth_of_forall_separates {n : ℕ} {x : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    {k : ℕ} (hk : ∀ t : BBTree n, t.Separates P x → k ≤ t.size)
    (hne : ∃ t : BBTree n, t.Separates P x) : k ≤ BBdepth x P := by
  obtain ⟨t₀, ht₀⟩ := hne
  exact le_csInf ⟨t₀.size, t₀, ht₀, rfl⟩ (fun _ ⟨t, ht, hEq⟩ => hEq ▸ hk t ht)

theorem BBminSize_le_of_solves {n : ℕ} {P : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {t : BBTree n} (ht : t.Solves P c) : BBminSize P c ≤ t.size :=
  Nat.sInf_le ⟨t, ht, rfl⟩

theorem le_BBminSize_of_forall_solves {n : ℕ} {P : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {k : ℕ} (hk : ∀ t : BBTree n, t.Solves P c → k ≤ t.size)
    (hne : ∃ t : BBTree n, t.Solves P c) : k ≤ BBminSize P c := by
  obtain ⟨t₀, ht₀⟩ := hne
  exact le_csInf ⟨t₀.size, t₀, ht₀, rfl⟩ (fun _ ⟨t, ht, hEq⟩ => hEq ▸ hk t ht)

theorem BBminSize_le_BBhardness {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (c : Fin n → ℝ) :
    BBminSize P c ≤ BBhardness P := by
  obtain ⟨t₀, _, _, hsol⟩ := BBTree.exists_universal_grid_bbTree hP
  refine le_csSup ⟨t₀.size, ?_⟩ ⟨c, rfl⟩
  rintro _ ⟨c', rfl⟩
  exact BBminSize_le_of_solves (hsol c')

theorem BBdepth_le_BBrank {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) {x : Fin n → ℝ} (hxP : x ∈ P) (hxPI : x ∉ integerHull P) :
    BBdepth x P ≤ BBrank P := by
  obtain ⟨t₀, _, hsep, _⟩ := BBTree.exists_universal_grid_bbTree hP
  refine le_csSup ⟨t₀.size, ?_⟩ ⟨x, ⟨hxP, hxPI⟩, rfl⟩
  rintro _ ⟨y, ⟨hyP, hyPI⟩, rfl⟩
  exact BBdepth_le_of_separates (hsep y hyP hyPI)

theorem le_BBhardness_of_infeas {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (hinf : {x ∈ P | IsIntegerPoint x} = ∅) {k : ℕ}
    (hk : ∀ t : BBTree n, t.CertifiesInfeas P → k ≤ t.size) :
    k ≤ BBhardness P := by
  obtain ⟨t₀, _, _, hsol⟩ := BBTree.exists_universal_grid_bbTree hP
  refine le_trans ?_ (BBminSize_le_BBhardness hP 0)
  refine le_BBminSize_of_forall_solves ?_ ⟨t₀, hsol 0⟩
  intro t ht
  exact hk t ((t.solves_iff_certifiesInfeas_of_infeas hinf 0).1 ht)

theorem BBhardness_le_of_infeas {n : ℕ} {P : Set (Fin n → ℝ)}
    (hinf : {x ∈ P | IsIntegerPoint x} = ∅) {t : BBTree n} (ht : t.CertifiesInfeas P) :
    BBhardness P ≤ t.size := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  exact BBminSize_le_of_solves ((t.solves_iff_certifiesInfeas_of_infeas hinf c).2 ht)

theorem BBrank_bddAbove {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Bornology.IsBounded P) :
    BddAbove (Set.image (fun x => BBdepth x P) (P \ integerHull P)) := by
  obtain ⟨t₀, _, hsep, _⟩ := BBTree.exists_universal_grid_bbTree hP
  refine ⟨t₀.size, ?_⟩
  rintro _ ⟨y, ⟨hyP, hyPI⟩, rfl⟩
  exact BBdepth_le_of_separates (hsep y hyP hyPI)

theorem exists_attains_BBrank {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Bornology.IsBounded P)
    (hne : (P \ integerHull P).Nonempty) :
    ∃ x ∈ P \ integerHull P, BBdepth x P = BBrank P := by
  have hImgNe : (Set.image (fun x => BBdepth x P) (P \ integerHull P)).Nonempty :=
    hne.image _
  obtain ⟨y, hy, hEq⟩ := Nat.sSup_mem hImgNe (BBrank_bddAbove hP)
  exact ⟨y, hy, hEq⟩

/-- The set of integer points in a bounded set `P ⊆ ℝⁿ` is finite. -/
theorem finite_isIntegerPoint_of_isBounded {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) : {x ∈ P | IsIntegerPoint x}.Finite := by
  obtain ⟨R, hR⟩ := hP.subset_closedBall (0 : Fin n → ℝ)
  obtain ⟨B, hB⟩ := exists_nat_gt R
  let box : Set (Fin n → ℤ) := Set.univ.pi fun _ => Set.Icc (-(B : ℤ)) (B : ℤ)
  have hbox : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have himg : ((fun (z : Fin n → ℤ) (i : Fin n) => (z i : ℝ)) '' box).Finite := hbox.image _
  refine himg.subset ?_
  rintro x ⟨hxP, hxZ⟩
  rcases (isIntegerPoint_iff_exists_intVec x).1 hxZ with ⟨z, rfl⟩
  refine ⟨z, fun i _ => ?_, rfl⟩
  have hnorm : ‖fun j => (z j : ℝ)‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR hxP
  have hcoord' : |(z i : ℝ)| ≤ ‖fun j => (z j : ℝ)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j => (z j : ℝ)) i
  have hcoord : |(z i : ℝ)| ≤ R := hcoord'.trans hnorm
  have hlt : |(z i : ℝ)| < (B : ℝ) := hcoord.trans_lt hB
  rcases abs_lt.1 hlt with ⟨h1, h2⟩
  exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩

/-- The integer hull `integerHull P` of a bounded set `P ⊆ ℝⁿ` is a V-polytope. -/
theorem isPolytope_integerHull {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) : Cslib.Polyhedra.IsPolytope (integerHull P) :=
  Cslib.Polyhedra.isPolytope_convexHull (finite_isIntegerPoint_of_isBounded hP)

/-- BB rank lower bounds BB hardness ([DeyDubeyMolinaro2023, Lemma 1, §2, p. 7], generalized from
polytopes to arbitrary bounded sets `P ⊆ ℝⁿ`): there is a linear objective `c : Fin n → ℝ` with
`BBrank P ≤ BBminSize P c` and hence `BBrank P ≤ BBhardness P`. -/
theorem BBrank_le_BBhardness {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) :
    ∃ c : Fin n → ℝ, BBrank P ≤ BBminSize P c ∧ BBrank P ≤ BBhardness P := by
  by_cases hne : (P \ integerHull P).Nonempty
  · obtain ⟨x, ⟨hxP, hxPI⟩, hrank⟩ := exists_attains_BBrank hP hne
    have hPI_poly := isPolytope_integerHull hP
    by_cases hPI_ne : (integerHull P).Nonempty
    · obtain ⟨f, u, hfPI, hfx⟩ :=
        geometric_hahn_banach_closed_point hPI_poly.convex hPI_poly.isClosed hxPI
      let c : Fin n → ℝ := fun i => f (Pi.single i 1)
      have hf_eq (z : Fin n → ℝ) : f z = c ⬝ᵥ z := by
        have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        calc f z = f (∑ i : Fin n, z i • Pi.single i (1 : ℝ)) := by nth_rw 1 [hz]
          _ = ∑ i : Fin n, z i * f (Pi.single i 1) := by
            simp only [map_sum, map_smul, smul_eq_mul]
          _ = c ⬝ᵥ z := by
            simp only [c, dotProduct]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hsep_all : ∀ t : BBTree n, t.Solves P c → t.Separates P x := by
        intro t ht
        have heval : t.eval P ⊆ {y | c ⬝ᵥ y < c ⬝ᵥ x} := by
          intro y hy
          rcases (t.mem_eval_iff P y).1 hy with ⟨hyP, C, hC, hyC⟩
          rcases ht C hC with hEmp | ⟨z, hzPI, hzmax⟩
          · exfalso
            have : y ∈ P ∩ C := ⟨hyP, hyC⟩
            rw [hEmp] at this
            exact this
          · have hcyz : c ⬝ᵥ y ≤ c ⬝ᵥ z := hzmax y ⟨hyP, hyC⟩
            have hczu : c ⬝ᵥ z < u := by rw [← hf_eq z]; exact hfPI z hzPI
            have hux : u < c ⬝ᵥ x := by rw [← hf_eq x]; exact hfx
            change c ⬝ᵥ y < c ⬝ᵥ x
            linarith
        have hconv_sub : convexHull ℝ (t.eval P) ⊆ {y | c ⬝ᵥ y < c ⬝ᵥ x} := by
          refine convexHull_min heval ?_
          intro a ha b hb s₁ s₂ hs₁ hs₂ hsum
          change c ⬝ᵥ (s₁ • a + s₂ • b) < c ⬝ᵥ x
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have ha' : c ⬝ᵥ a < c ⬝ᵥ x := ha
          have hb' : c ⬝ᵥ b < c ⬝ᵥ x := hb
          rcases lt_or_eq_of_le hs₁ with hs₁_pos | rfl
          · have h1 : s₁ * (c ⬝ᵥ a) < s₁ * (c ⬝ᵥ x) := mul_lt_mul_of_pos_left ha' hs₁_pos
            have h2 : s₂ * (c ⬝ᵥ b) ≤ s₂ * (c ⬝ᵥ x) := mul_le_mul_of_nonneg_left hb'.le hs₂
            calc s₁ * (c ⬝ᵥ a) + s₂ * (c ⬝ᵥ b)
                < s₁ * (c ⬝ᵥ x) + s₂ * (c ⬝ᵥ x) := add_lt_add_of_lt_of_le h1 h2
              _ = (s₁ + s₂) * (c ⬝ᵥ x) := by ring
              _ = c ⬝ᵥ x := by rw [hsum, one_mul]
          · have hs₂_one : s₂ = 1 := by linarith
            subst hs₂_one
            simpa using hb'
        intro hmem
        exact lt_irrefl (c ⬝ᵥ x) (hconv_sub hmem)
      obtain ⟨t₀, _, _, hsol₀⟩ := BBTree.exists_universal_grid_bbTree hP
      have hmin : BBrank P ≤ BBminSize P c := by
        rw [← hrank]
        refine le_BBminSize_of_forall_solves ?_ ⟨t₀, hsol₀ c⟩
        intro t ht
        exact BBdepth_le_of_separates (hsep_all t ht)
      exact ⟨c, hmin, hmin.trans (BBminSize_le_BBhardness hP c)⟩
    · have hinf : {y ∈ P | IsIntegerPoint y} = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        intro hy
        exact hPI_ne ⟨y, subset_convexHull ℝ _ hy⟩
      obtain ⟨t₀, _, _, hsol₀⟩ := BBTree.exists_universal_grid_bbTree hP
      have hmin : BBrank P ≤ BBminSize P 0 := by
        rw [← hrank]
        refine le_BBminSize_of_forall_solves ?_ ⟨t₀, hsol₀ 0⟩
        intro t ht
        have hcert := (t.solves_iff_certifiesInfeas_of_infeas hinf 0).1 ht
        apply BBdepth_le_of_separates
        intro hmem
        rw [BBTree.CertifiesInfeas] at hcert
        rw [hcert, convexHull_empty] at hmem
        exact hmem
      exact ⟨0, hmin, hmin.trans (BBminSize_le_BBhardness hP 0)⟩
  · have hrank0 : BBrank P = 0 := by
      have hmt : P \ integerHull P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      simp [BBrank, hmt]
    rw [hrank0]
    exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩

/-! ### Monotonicity and integral affine pullback simulation -/

/-- Monotonicity of BB depth under set inclusion ([DeyDubeyMolinaro2023, Corollary 2, §3, p. 8],
generalized from polytopes to arbitrary `Q ⊆ P ⊆ ℝⁿ` with `P` bounded): for every
`x ∈ Q \ integerHull P`, `BBdepth x Q ≤ BBdepth x P`. -/
theorem BBdepth_mono {n : ℕ} {Q P : Set (Fin n → ℝ)} (hQP : Q ⊆ P)
    (hP : Bornology.IsBounded P) {x : Fin n → ℝ} (hxQ : x ∈ Q) (hxPI : x ∉ integerHull P) :
    BBdepth x Q ≤ BBdepth x P := by
  have hSep_mono : ∀ t : BBTree n, t.Separates P x → t.Separates Q x := by
    intro t ht hmem
    exact ht (convexHull_mono (t.eval_mono hQP) hmem)
  obtain ⟨t₀, _, hsep₀, _⟩ := BBTree.exists_universal_grid_bbTree hP
  exact le_BBdepth_of_forall_separates (fun t ht =>
    BBdepth_le_of_separates (hSep_mono t ht)) ⟨t₀, hsep₀ x (hQP hxQ) hxPI⟩

/-- An integral affine map `f : ℝⁿ → ℝᵐ` given by `f(x) = C x + d` with integer matrix `C`
and integer translation `d` ([DeyDubeyMolinaro2023, §3, p. 8]). -/
structure IntegralAffineMap (n m : ℕ) where
  /-- The `m × n` integer linear part of the affine map. -/
  mat : Matrix (Fin m) (Fin n) ℤ
  /-- The `m`-dimensional integer translation vector of the affine map. -/
  shift : Fin m → ℤ

namespace IntegralAffineMap

/-- Cast the integer matrix of `f` to a real matrix. -/
@[expose] def realMat {n m : ℕ} (f : IntegralAffineMap n m) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (f.mat i j : ℝ)

/-- Cast the integer shift of `f` to a real vector. -/
@[expose] def realShift {n m : ℕ} (f : IntegralAffineMap n m) : Fin m → ℝ :=
  fun i => (f.shift i : ℝ)

/-- Underlying function `f(x) = C x + d` on `Fin n → ℝ`. -/
@[expose] def eval {n m : ℕ} (f : IntegralAffineMap n m) (x : Fin n → ℝ) : Fin m → ℝ :=
  f.realMat.mulVec x + f.realShift

/-- `AffineMap ℝ (Fin n → ℝ) (Fin m → ℝ)` corresponding to `f`. -/
@[expose] def toAffineMap {n m : ℕ} (f : IntegralAffineMap n m) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) where
  toFun := f.eval
  linear := f.realMat.mulVecLin
  map_vadd' _ _ := by
    ext i
    simp [eval, Matrix.mulVec_add, add_assoc, add_left_comm, add_comm]

@[simp] theorem toAffineMap_apply {n m : ℕ} (f : IntegralAffineMap n m) (x : Fin n → ℝ) :
    f.toAffineMap x = f.eval x := rfl

theorem isIntegerPoint_eval {n m : ℕ} (f : IntegralAffineMap n m) {x : Fin n → ℝ}
    (hx : IsIntegerPoint x) : IsIntegerPoint (f.eval x) := by
  rcases (isIntegerPoint_iff_exists_intVec x).1 hx with ⟨z, rfl⟩
  intro i
  refine ⟨(f.mat.mulVec z + f.shift) i, ?_⟩
  simp [eval, realMat, realShift, Matrix.mulVec, dotProduct]

/-- Composition of two integral affine maps. -/
@[expose] def comp {n m k : ℕ} (g : IntegralAffineMap m k) (f : IntegralAffineMap n m) :
    IntegralAffineMap n k where
  mat := g.mat * f.mat
  shift := g.mat.mulVec f.shift + g.shift

theorem eval_comp {n m k : ℕ} (g : IntegralAffineMap m k) (f : IntegralAffineMap n m)
    (x : Fin n → ℝ) : (g.comp f).eval x = g.eval (f.eval x) := by
  ext i
  simp only [comp, eval, realMat, realShift, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Int.cast_add]
  have h1 :
      ∑ j : Fin n, (∑ r : Fin m, (g.mat i r : ℝ) * (f.mat r j : ℝ)) * x j =
        ∑ r : Fin m, (g.mat i r : ℝ) * ∑ j : Fin n, (f.mat r j : ℝ) * x j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have h2 :
      ∑ r : Fin m, (g.mat i r : ℝ) * ((∑ j : Fin n, (f.mat r j : ℝ) * x j) + (f.shift r : ℝ)) =
        (∑ r : Fin m, (g.mat i r : ℝ) * ∑ j : Fin n, (f.mat r j : ℝ) * x j) +
          ∑ r : Fin m, (g.mat i r : ℝ) * (f.shift r : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

end IntegralAffineMap

namespace BBTree

/-- Pull back a BB tree `tHat` on `ℝᵐ` along an integral affine map `f(x) = C x + d`. -/
@[expose] def pullback {n m : ℕ} (f : IntegralAffineMap n m) : BBTree m → BBTree n
  | leaf => leaf
  | branch a b l r =>
    branch (f.mat.transpose.mulVec a) (b - a ⬝ᵥ f.shift) (l.pullback f) (r.pullback f)

theorem pullback_size {n m : ℕ} (f : IntegralAffineMap n m) (t : BBTree m) :
    (t.pullback f).size = t.size := by
  induction t with
  | leaf => rfl
  | branch _ _ l r ihl ihr => simp [pullback, size, ihl, ihr]

private lemma cast_dot_pullback {n m : ℕ} (f : IntegralAffineMap n m)
    (a : Fin m → ℤ) (x : Fin n → ℝ) :
    castIntVec (f.mat.transpose.mulVec a) ⬝ᵥ x + ((a ⬝ᵥ f.shift : ℤ) : ℝ) =
      castIntVec a ⬝ᵥ f.eval x := by
  simp only [castIntVec, IntegralAffineMap.eval, IntegralAffineMap.realMat,
    IntegralAffineMap.realShift, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Pi.add_apply, Int.cast_sum, Int.cast_mul]
  have h1 :
      ∑ j : Fin n, (∑ i : Fin m, (f.mat i j : ℝ) * (a i : ℝ)) * x j =
        ∑ i : Fin m, (a i : ℝ) * ∑ j : Fin n, (f.mat i j : ℝ) * x j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      ∑ i : Fin m, (a i : ℝ) * ((∑ j : Fin n, (f.mat i j : ℝ) * x j) + (f.shift i : ℝ)) =
        (∑ i : Fin m, (a i : ℝ) * ∑ j : Fin n, (f.mat i j : ℝ) * x j) +
          ∑ i : Fin m, (a i : ℝ) * (f.shift i : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]

theorem pullback_constraintSets {n m : ℕ} (f : IntegralAffineMap n m) (t : BBTree m) :
    ∀ C ∈ (t.pullback f).leafConstraintSets,
      ∃ C' ∈ t.leafConstraintSets, ∀ x ∈ C, f.eval x ∈ C' := by
  induction t with
  | leaf =>
    intro C hC
    simp only [pullback, leafConstraintSets, List.mem_singleton] at hC
    subst hC
    exact ⟨Set.univ, by simp [leafConstraintSets], fun _ _ => Set.mem_univ _⟩
  | branch a b l r ihl ihr =>
    intro C hC
    simp only [pullback, leafConstraintSets, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C₁, hC₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩
    · obtain ⟨C', hC', hmap⟩ := ihl C₁ hC₁
      refine ⟨C' ∩ {y | castIntVec a ⬝ᵥ y ≤ (b : ℝ)},
        List.mem_append_left _ (List.mem_map.2 ⟨C', hC', rfl⟩), fun x ⟨hx₁, hxle⟩ => ?_⟩
      refine ⟨hmap x hx₁, ?_⟩
      change castIntVec a ⬝ᵥ f.eval x ≤ (b : ℝ)
      have hxle' : castIntVec (f.mat.transpose.mulVec a) ⬝ᵥ x ≤ ((b - a ⬝ᵥ f.shift : ℤ) : ℝ) :=
        hxle
      rw [← cast_dot_pullback f a x]
      push_cast at hxle'
      linarith
    · obtain ⟨C', hC', hmap⟩ := ihr C₁ hC₁
      refine ⟨C' ∩ {y | (b : ℝ) + 1 ≤ castIntVec a ⬝ᵥ y},
        List.mem_append_right _ (List.mem_map.2 ⟨C', hC', rfl⟩), fun x ⟨hx₁, hxge⟩ => ?_⟩
      refine ⟨hmap x hx₁, ?_⟩
      change (b : ℝ) + 1 ≤ castIntVec a ⬝ᵥ f.eval x
      have hxge' : ((b - a ⬝ᵥ f.shift : ℤ) : ℝ) + 1 ≤
          castIntVec (f.mat.transpose.mulVec a) ⬝ᵥ x := hxge
      rw [← cast_dot_pullback f a x]
      push_cast at hxge'
      linarith

end BBTree

theorem isBounded_integralAffine_image {n m : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (f : IntegralAffineMap n m) :
    Bornology.IsBounded (f.eval '' P) := by
  obtain ⟨R, hR⟩ := hP.subset_closedBall (0 : Fin n → ℝ)
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    { toLinearMap := f.realMat.mulVecLin
      cont := LinearMap.continuous_of_finiteDimensional _ }
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)).2
    ⟨‖L‖ * max R 0 + ‖f.realShift‖, ?_⟩
  rintro _ ⟨x, hxP, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 (hR hxP)).trans (le_max_left R 0)
  rw [mem_closedBall_zero_iff]
  calc ‖f.eval x‖ = ‖L x + f.realShift‖ := rfl
    _ ≤ ‖L x‖ + ‖f.realShift‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖x‖ + ‖f.realShift‖ := add_le_add (L.le_opNorm x) le_rfl
    _ ≤ ‖L‖ * max R 0 + ‖f.realShift‖ := by gcongr

/-- Simulation of a BB tree under an integral affine map
([DeyDubeyMolinaro2023, Lemma 5, §3, pp. 8–9], generalized from polytopes to arbitrary sets
`P ⊆ ℝⁿ` without requiring boundedness): pulling back `tHat` along `f` yields a tree `t` of the
same size with `f.eval '' t.eval P ⊆ tHat.eval (f.eval '' P)`. -/
theorem affine_simulation {n m : ℕ} {P : Set (Fin n → ℝ)}
    (f : IntegralAffineMap n m) (tHat : BBTree m) :
    ∃ t : BBTree n, t.size = tHat.size ∧ f.eval '' t.eval P ⊆ tHat.eval (f.eval '' P) := by
  refine ⟨tHat.pullback f, tHat.pullback_size f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases (BBTree.mem_eval_iff _ P x).1 hx with ⟨hxP, C, hC, hxC⟩
  obtain ⟨C', hC', hmap⟩ := BBTree.pullback_constraintSets f tHat C hC
  exact (tHat.mem_eval_iff (f.eval '' P) (f.eval x)).2
    ⟨⟨x, hxP, rfl⟩, C', hC', hmap x hxC⟩

/-- BB hardness transfer for integer-infeasible sets under an integral affine map
([DeyDubeyMolinaro2023, Corollary 3, §3, p. 9], generalized from polytopes to bounded sets
`P ⊆ ℝⁿ`): if both `P` and `f.eval '' P` are integer-infeasible, then
`BBhardness P ≤ BBhardness (f.eval '' P)`. (As in the source, `hPinf` is stated explicitly
although it follows from `hQinf` and `f.isIntegerPoint_eval`.) -/
theorem BBhardness_affine_le {n m : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (f : IntegralAffineMap n m)
    (hPinf : {x ∈ P | IsIntegerPoint x} = ∅)
    (hQinf : {y ∈ f.eval '' P | IsIntegerPoint y} = ∅) :
    BBhardness P ≤ BBhardness (f.eval '' P) := by
  let Q := f.eval '' P
  have hQbdd : Bornology.IsBounded Q := isBounded_integralAffine_image hP f
  refine le_BBhardness_of_infeas hQbdd hQinf fun tHat htHat => ?_
  obtain ⟨t, htsize, hsim⟩ := affine_simulation f tHat
  have ht_cert : t.CertifiesInfeas P := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have hfx : f.eval x ∈ tHat.eval Q := hsim ⟨x, hx, rfl⟩
    rw [htHat] at hfx
    exact hfx
  rw [← htsize]
  exact BBhardness_le_of_infeas hPinf ht_cert

/-- BB depth transfer under an integral affine map ([DeyDubeyMolinaro2023, Corollary 4, §3, p. 9],
generalized from polytopes to bounded sets `P ⊆ ℝⁿ`): for `x ∈ P` with
`f.eval x ∉ integerHull (f.eval '' P)`, `BBdepth x P ≤ BBdepth (f.eval x) (f.eval '' P)`.
(The hypothesis `x ∈ P` ensures `f.eval x ∈ f.eval '' P` so a finite separating tree exists via
`BBTree.exists_universal_grid_bbTree`; `x ∉ integerHull P` is omitted because it follows from
`hfxPI`.) -/
theorem BBdepth_affine_le {n m : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (f : IntegralAffineMap n m)
    {x : Fin n → ℝ} (hxP : x ∈ P)
    (hfxPI : f.eval x ∉ integerHull (f.eval '' P)) :
    BBdepth x P ≤ BBdepth (f.eval x) (f.eval '' P) := by
  let Q := f.eval '' P
  have hQbdd : Bornology.IsBounded Q := isBounded_integralAffine_image hP f
  obtain ⟨t₀, _, hsep₀, _⟩ := BBTree.exists_universal_grid_bbTree hQbdd
  refine le_BBdepth_of_forall_separates (fun tHat htHat => ?_)
    ⟨t₀, hsep₀ (f.eval x) ⟨x, hxP, rfl⟩ hfxPI⟩
  obtain ⟨t, htsize, hsim⟩ := affine_simulation (P := P) f tHat
  have ht_sep : t.Separates P x := by
    intro hmem
    have h1 : f.eval x ∈ f.toAffineMap '' convexHull ℝ (t.eval P) := ⟨x, hmem, rfl⟩
    rw [f.toAffineMap.image_convexHull] at h1
    have h2 : convexHull ℝ (f.eval '' t.eval P) ⊆ convexHull ℝ (tHat.eval Q) :=
      convexHull_mono hsim
    exact htHat (h2 h1)
  rw [← htsize]
  exact BBdepth_le_of_separates ht_sep

/-- Hardness lemma for BB rank under an injective integral affine embedding
([DeyDubeyMolinaro2023, Lemma 6, §3, pp. 9–10], generalized from polytopes to bounded sets
`P ⊆ ℝⁿ` and `T ⊆ ℝᵐ`): if `f` is injective, `f.eval '' P ⊆ T`, and every integer point of `T` is
the image of an integer point of `P`, then `BBrank P ≤ BBrank T`. -/
theorem BBrank_affine_le {n m : ℕ} {P : Set (Fin n → ℝ)} {T : Set (Fin m → ℝ)}
    (hP : Bornology.IsBounded P) (hT : Bornology.IsBounded T)
    (f : IntegralAffineMap n m) (hf_inj : Function.Injective f.eval)
    (hf_img : f.eval '' P ⊆ T)
    (hf_int : {y ∈ T | IsIntegerPoint y} ⊆ f.eval '' {x ∈ P | IsIntegerPoint x}) :
    BBrank P ≤ BBrank T := by
  by_cases hne : (P \ integerHull P).Nonempty
  · obtain ⟨x, ⟨hxP, hxPI⟩, hrank⟩ := exists_attains_BBrank hP hne
    have hfx_notTI : f.eval x ∉ integerHull T := by
      intro hmem
      have hT_sub : {y ∈ T | IsIntegerPoint y} ⊆ f.toAffineMap '' integerHull P := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hf_int hy
        exact ⟨z, subset_convexHull ℝ _ hz, rfl⟩
      have hTI_sub : integerHull T ⊆ f.toAffineMap '' integerHull P :=
        convexHull_min hT_sub ((convex_convexHull ℝ _).affine_image f.toAffineMap)
      obtain ⟨z, hzPI, hfz⟩ := hTI_sub hmem
      exact hxPI (hf_inj hfz ▸ hzPI)
    have hfx_notfPI : f.eval x ∉ integerHull (f.eval '' P) :=
      fun h => hfx_notTI (integerHull_mono hf_img h)
    have h1 : BBrank P ≤ BBdepth (f.eval x) (f.eval '' P) := by
      rw [← hrank]
      exact BBdepth_affine_le hP f hxP hfx_notfPI
    have h2 : BBdepth (f.eval x) (f.eval '' P) ≤ BBdepth (f.eval x) T :=
      BBdepth_mono hf_img hT ⟨x, hxP, rfl⟩ hfx_notTI
    have h3 : BBdepth (f.eval x) T ≤ BBrank T :=
      BBdepth_le_BBrank hT (hf_img ⟨x, hxP, rfl⟩) hfx_notTI
    exact h1.trans (h2.trans h3)
  · have hrank0 : BBrank P = 0 := by
      have hmt : P \ integerHull P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      simp [BBrank, hmt]
    rw [hrank0]
    exact Nat.zero_le _

/-! ### Helly-based infeasibility lower bound -/

/-- Generalized Dadush–Tiwari Lemma ([DeyDubeyMolinaro2023, Lemma 7, §4, p. 11], generalizing the
Helly-based branching lower bound of [DadushTiwari2020] from polytopes to finite intersections of
arbitrary convex sets): if `P = ⋂₀ C_P` is a non-empty, integer-infeasible intersection of convex
constraints and dropping any single member of a critical subfamily `D ⊆ C_P` restores integer
feasibility, then `0 < n` and every BB tree certifying integer-infeasibility of `P` satisfies
`D.card ≤ n * t.numLeaves` and `2 * D.card / n - 1 ≤ t.size`. (The hypothesis `hD : D ⊆ C_P` is
stated explicitly to match the source statement, though it follows from `hcrit` and `hPinf`.) -/
theorem helly_infeas_leaf_lower_bound {n : ℕ}
    (C_P D : Finset (Set (Fin n → ℝ)))
    (hconv : ∀ c ∈ C_P, Convex ℝ c)
    (hD : D ⊆ C_P)
    (hPne : (⋂₀ (C_P : Set (Set (Fin n → ℝ)))).Nonempty)
    (hPinf : {x ∈ (⋂₀ (C_P : Set (Set (Fin n → ℝ)))) | IsIntegerPoint x} = ∅)
    (hcrit : ∀ C ⊆ C_P, ¬ (D ⊆ C) →
      ∃ z : Fin n → ℝ, IsIntegerPoint z ∧ ∀ c ∈ C, z ∈ c)
    {t : BBTree n}
    (ht : t.CertifiesInfeas (⋂₀ (C_P : Set (Set (Fin n → ℝ))))) :
    0 < n ∧ D.card ≤ n * t.numLeaves ∧
      2 * (D.card : ℝ) / (n : ℝ) - 1 ≤ (t.size : ℝ) := by
  let P : Set (Fin n → ℝ) := ⋂₀ (C_P : Set (Set (Fin n → ℝ)))
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    obtain ⟨x, hxP⟩ := hPne
    have hxZ : IsIntegerPoint x := fun i => Fin.elim0 i
    have hxmem : x ∈ {x ∈ P | IsIntegerPoint x} := ⟨hxP, hxZ⟩
    rw [hPinf] at hxmem
    exact hxmem
  have hleaf_bound : ∀ C_v ∈ t.leafConstraintSets, Convex ℝ C_v →
      ∃ K_v : Finset (Set (Fin n → ℝ)),
        K_v ⊆ C_P ∧ K_v.card ≤ n ∧ (C_v ∩ ⋂₀ (K_v : Set (Set (Fin n → ℝ))) = ∅) := by
    intro C_v hC_v hC_v_conv
    have hEmp : (⋂₀ ((insert C_v C_P : Finset (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ)))) =
        ∅ := by
      ext x
      simp only [mem_sInter, Finset.mem_coe, Finset.mem_insert, forall_eq_or_imp,
        mem_empty_iff_false, iff_false]
      rintro ⟨hxCv, hxCP⟩
      have hxP : x ∈ P := fun c hc => hxCP c hc
      have hxeval : x ∈ t.eval P := (t.mem_eval_iff P x).2 ⟨hxP, C_v, hC_v, hxCv⟩
      rw [ht] at hxeval
      exact hxeval
    have h_helly_contra : ¬ (∀ G ⊆ insert C_v C_P,
        G.card ≤ Module.finrank ℝ (Fin n → ℝ) + 1 →
        (⋂₀ (G : Set (Set (Fin n → ℝ)))).Nonempty) := by
      intro h_all
      have hne := Convex.helly_theorem_set' (𝕜 := ℝ) (F := insert C_v C_P) (fun X hX => by
        rcases Finset.mem_insert.1 hX with rfl | hXCP
        · exact hC_v_conv
        · exact hconv X hXCP) h_all
      rw [hEmp] at hne
      exact hne.ne_empty rfl
    push Not at h_helly_contra
    obtain ⟨G, hG_sub, hG_card, hG_emp⟩ := h_helly_contra
    rw [Module.finrank_fin_fun] at hG_card
    have hCv_in : C_v ∈ G := by
      by_contra hnot
      have hGCP : G ⊆ C_P := by
        intro X hXG
        rcases Finset.mem_insert.1 (hG_sub hXG) with rfl | hXCP
        · exact (hnot hXG).elim
        · exact hXCP
      obtain ⟨x₀, hx₀⟩ := hPne
      have hx₀G : x₀ ∈ ⋂₀ (G : Set (Set (Fin n → ℝ))) := fun X hX => hx₀ X (hGCP hX)
      rw [hG_emp] at hx₀G
      exact hx₀G
    refine ⟨G.erase C_v, ?_, ?_, ?_⟩
    · intro X hXG
      have h1 := Finset.mem_erase.1 hXG
      rcases Finset.mem_insert.1 (hG_sub h1.2) with rfl | hXCP
      · exact (h1.1 rfl).elim
      · exact hXCP
    · have hc := Finset.card_erase_add_one hCv_in
      omega
    · ext x
      simp only [Set.mem_inter_iff, mem_sInter, Finset.mem_coe, Finset.mem_erase,
        mem_empty_iff_false, iff_false]
      rintro ⟨hxCv, hxGe⟩
      have hxG : x ∈ ⋂₀ (G : Set (Set (Fin n → ℝ))) := by
        intro X hXG
        by_cases hX : X = C_v
        · exact hX ▸ hxCv
        · exact hxGe X ⟨hX, hXG⟩
      rw [hG_emp] at hxG
      exact hxG
  have hD_le : D.card ≤ n * t.numLeaves := by
    by_contra h_lt
    push Not at h_lt
    let S_leaves : Finset (Set (Fin n → ℝ)) := t.leafConstraintSets.toFinset
    have h_exist : ∀ C_v : S_leaves, ∃ K_v : Finset (Set (Fin n → ℝ)),
        K_v ⊆ C_P ∧ K_v.card ≤ n ∧ (C_v.val ∩ ⋂₀ (K_v : Set (Set (Fin n → ℝ))) = ∅) := by
      intro ⟨C_v, hC_v⟩
      have hC_v_mem : C_v ∈ t.leafConstraintSets := List.mem_toFinset.1 hC_v
      exact hleaf_bound C_v hC_v_mem (t.leafConstraintSets_convex C_v hC_v_mem)
    choose K_v hK_sub hK_card hK_emp using h_exist
    let C_tilde : Finset (Set (Fin n → ℝ)) := S_leaves.attach.biUnion K_v
    have hC_tilde_sub : C_tilde ⊆ C_P :=
      Finset.biUnion_subset.2 fun C_v _ => hK_sub C_v
    have hC_tilde_card : C_tilde.card ≤ n * t.numLeaves := by
      calc C_tilde.card ≤ ∑ C_v ∈ S_leaves.attach, (K_v C_v).card := Finset.card_biUnion_le
        _ ≤ ∑ _C_v ∈ S_leaves.attach, n := Finset.sum_le_sum fun C_v _ => hK_card C_v
        _ = S_leaves.attach.card * n := by simp
        _ = S_leaves.card * n := by rw [Finset.card_attach]
        _ ≤ t.leafConstraintSets.length * n :=
            Nat.mul_le_mul_right n (List.toFinset_card_le t.leafConstraintSets)
        _ = n * t.numLeaves := by rw [t.length_leafConstraintSets, Nat.mul_comm]
    have h_not_sub : ¬ (D ⊆ C_tilde) := by
      intro hDC
      have := Finset.card_le_card hDC
      omega
    obtain ⟨z, hzZ, hz_mem⟩ := hcrit C_tilde hC_tilde_sub h_not_sub
    obtain ⟨C_u, hC_u, hzCu⟩ := t.exists_leafConstraintSet_mem_of_isInteger hzZ
    let C_u' : S_leaves := ⟨C_u, List.mem_toFinset.2 hC_u⟩
    have hzK : z ∈ ⋂₀ ((K_v C_u' : Finset (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ))) :=
      fun X hX => hz_mem X (Finset.mem_biUnion.2 ⟨C_u', Finset.mem_attach _ _, hX⟩)
    have hz_in : z ∈ C_u'.val ∩
        ⋂₀ ((K_v C_u' : Finset (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ))) :=
      ⟨hzCu, hzK⟩
    rw [hK_emp C_u'] at hz_in
    exact hz_in
  refine ⟨hn_pos, hD_le, ?_⟩
  have hts : t.size = 2 * t.numLeaves - 1 := t.size_eq_two_mul_numLeaves_sub_one
  have hnl : 0 < t.numLeaves := t.numLeaves_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have h1 : (2 * D.card : ℝ) ≤ (n : ℝ) * (2 * t.numLeaves : ℝ) := by
    exact_mod_cast (show 2 * D.card ≤ n * (2 * t.numLeaves) by linarith)
  have h2 : (2 * D.card : ℝ) / (n : ℝ) ≤ 2 * (t.numLeaves : ℝ) := by
    rw [div_le_iff₀ hn_r]
    linarith
  have h3 : (t.size : ℝ) = 2 * (t.numLeaves : ℝ) - 1 := by
    have : t.size + 1 = 2 * t.numLeaves := by omega
    have : (t.size : ℝ) + 1 = 2 * (t.numLeaves : ℝ) := by exact_mod_cast this
    linarith
  linarith

end Cslib.Algorithms.BranchAndBound
