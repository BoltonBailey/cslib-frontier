/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Combinatorics.Bregman
import CslibFrontier.Foundations.Data.Matrix.Permanent.ZeroOne
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The Kahn–Lovász / Alon–Friedland bound for perfect matchings

For any finite simple graph `G` with vertex degrees `d v`, the number of perfect matchings of `G`
is at most `∏ v, (d v)! ^ (1 / (2 * d v))` ([AlonFriedland2008], attributing the bound to Kahn and
Lovász).

The proof identifies each perfect matching with a fixed-point-free involution `τ` of `V` along the
edges of `G`, and constructs an injection from ordered pairs `(τ₁, τ₂)` of perfect matchings into
the permutations `σ` supported on `G`'s adjacency matrix (cycle covers of `G`): on each
`⟨τ₁, τ₂⟩`-orbit `O`, fixing a linear order on `V` and taking `m = min O`, the vertices at even
alternating distance from `m` (the `τ₂ ∘ τ₁`-orbit of `m`) are sent along `τ₁` and the remaining
vertices along `τ₂`. Because `τ₁` and `τ₂` are fixed-point-free involutions, the two halves are
disjoint and `O` coincides with the `σ`-orbit of `m`, so `m`, the parity partition, and both `τ₁`
and `τ₂` are uniquely recovered from `σ`. This yields `M(G)² ≤ per(A_G)`, after which Brégman's
theorem (`Matrix.permanent_le_prod_factorial_rpow` [Bregman1973]) and taking square roots gives
the bound.

A vertex of degree `0` contributes the factor `0! ^ (1 / 0) = 1` with Mathlib's `Real.rpow`
convention; such a graph has no perfect matching, so the inequality holds without positivity
hypotheses.

## Main definitions

* `SimpleGraph.isPerfectMatchingEquivInvolution`: equivalence between perfect matchings of `G` and
  fixed-point-free involutions of `V` along the edges of `G` (characterized by
  `SimpleGraph.isPerfectMatchingEquivInvolution_apply_eq_iff`).

## Main results

* `SimpleGraph.sq_card_isPerfectMatching_le_permanent_adjMatrix`: the square of the number of
  perfect matchings of `G` is at most the permanent of its adjacency matrix.
* `SimpleGraph.card_isPerfectMatching_le_prod_factorial_rpow`: the Kahn–Lovász / Alon–Friedland
  upper bound `M(G) ≤ ∏ v, (G.degree v)! ^ (1 / (2 * G.degree v))`.

## References

* [N. Alon and S. Friedland, *The maximum number of perfect matchings in graphs with a given degree
  sequence*][AlonFriedland2008]
* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
-/

public section

open Equiv Finset

namespace SimpleGraph

variable {V : Type*}

/-- Equivalence between perfect matchings of `G` and involutions of `V` moving every vertex to a
neighbour. -/
noncomputable def isPerfectMatchingEquivInvolution (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃
      {τ : Perm V // (∀ v, τ (τ v) = v) ∧ ∀ v, G.Adj v (τ v)} where
  toFun M := by
    have hM : ∀ v, ∃! w, M.val.Adj v w := Subgraph.isPerfectMatching_iff.1 M.property
    let f : V → V := fun v => (hM v).choose
    have hf_adj : ∀ v, M.val.Adj v (f v) := fun v => (hM v).choose_spec.1
    have hf_inv : Function.Involutive f := fun v =>
      ((hM (f v)).choose_spec.2 v (hf_adj v).symm).symm
    exact ⟨hf_inv.toPerm, hf_inv, fun v => M.val.adj_sub (hf_adj v)⟩
  invFun τ :=
    ⟨{ verts := Set.univ
       Adj := fun v w => τ.val v = w
       adj_sub := fun h => h ▸ τ.property.2 _
       edge_vert := fun _ => Set.mem_univ _
       symm := ⟨fun v w (h : τ.val v = w) => by rw [← h, τ.property.1 v]⟩ },
     Subgraph.isPerfectMatching_iff.2 fun v =>
       ⟨τ.val v, rfl, fun w (hw : τ.val v = w) => hw.symm⟩⟩
  left_inv M := by
    refine Subtype.ext (Subgraph.ext ?_ ?_)
    · exact (Set.eq_univ_of_forall M.property.2).symm
    · funext v w
      have hM : ∀ x, ∃! y, M.val.Adj x y := Subgraph.isPerfectMatching_iff.1 M.property
      exact propext ⟨fun h => h ▸ (hM v).choose_spec.1, fun h => ((hM v).choose_spec.2 w h).symm⟩
  right_inv τ := by
    refine Subtype.ext (Equiv.ext fun v => ?_)
    let M : G.Subgraph :=
      { verts := Set.univ
        Adj := fun v w => τ.val v = w
        adj_sub := fun h => h ▸ τ.property.2 _
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun v w (h : τ.val v = w) => by rw [← h, τ.property.1 v]⟩ }
    have hM : M.IsPerfectMatching :=
      Subgraph.isPerfectMatching_iff.2 fun u => ⟨τ.val u, rfl, fun w (hw : τ.val u = w) => hw.symm⟩
    have hspec : τ.val v = (Subgraph.isPerfectMatching_iff.1 hM v).choose :=
      (Subgraph.isPerfectMatching_iff.1 hM v).choose_spec.1
    exact hspec.symm

/-- The involution associated with a perfect matching `M` sends `v` to `w` if and only if
`M.Adj v w`. -/
@[simp]
theorem isPerfectMatchingEquivInvolution_apply_eq_iff (G : SimpleGraph V)
    (M : {M : G.Subgraph // M.IsPerfectMatching}) (v w : V) :
    (isPerfectMatchingEquivInvolution G M).val v = w ↔ M.val.Adj v w := by
  have hM : ∀ x, ∃! y, M.val.Adj x y := Subgraph.isPerfectMatching_iff.1 M.property
  constructor
  · rintro rfl
    exact (hM v).choose_spec.1
  · intro hvw
    exact ((hM v).choose_spec.2 w hvw).symm

/-- For two involutions `τ₁, τ₂` with `ρ = τ₂ * τ₁`, `τ₁` conjugates `ρ` to `ρ⁻¹`. -/
private theorem inv_conj_zpow {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) (k : ℤ) (v : V) :
    τ₁ (((τ₂ * τ₁) ^ k) v) = ((τ₂ * τ₁) ^ (-k)) (τ₁ v) := by
  have h1inv : τ₁⁻¹ = τ₁ := Perm.ext fun x => by
    rw [Perm.inv_eq_iff_eq]; exact (h₁ x).symm
  have h2inv : τ₂⁻¹ = τ₂ := Perm.ext fun x => by
    rw [Perm.inv_eq_iff_eq]; exact (h₂ x).symm
  have hconj : τ₁ * (τ₂ * τ₁) * τ₁⁻¹ = (τ₂ * τ₁)⁻¹ := by
    rw [mul_inv_rev, h1inv, h2inv]
    ext x
    simp [Perm.mul_apply, h₁]
  have hpow : τ₁ * (τ₂ * τ₁) ^ k * τ₁⁻¹ = (τ₂ * τ₁) ^ (-k) := by
    rw [← conj_zpow, hconj, inv_zpow, ← zpow_neg]
  have := congrArg (fun p : Perm V => p (τ₁ v)) hpow
  simpa [Perm.mul_apply, h1inv, h₁] using this

/-- If `τ₁, τ₂` are fixed-point-free involutions and `ρ = τ₂ * τ₁`, then `τ₁ v` is never in the
`ρ`-cycle of `v`. -/
private theorem not_sameCycle_apply_of_involutive {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) (v : V) :
    ¬ (τ₂ * τ₁).SameCycle v (τ₁ v) := by
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj : ((τ₂ * τ₁) ^ j) v = τ₁ (((τ₂ * τ₁) ^ j) v) := by
      have hsub := congrArg ((τ₂ * τ₁) ^ (-j)) hk
      rw [← Perm.mul_apply, ← zpow_add, show -j + (j + j) = j by omega] at hsub
      rw [inv_conj_zpow h₁ h₂ j v]
      exact hsub
    exact hfix₁ (((τ₂ * τ₁) ^ j) v) hj.symm
  · have hj : ((τ₂ * τ₁) ^ (1 + j)) v = τ₁ (((τ₂ * τ₁) ^ j) v) := by
      have hsub := congrArg ((τ₂ * τ₁) ^ (-j)) hk
      rw [← Perm.mul_apply, ← zpow_add, show -j + (2 * j + 1) = 1 + j by omega] at hsub
      rw [inv_conj_zpow h₁ h₂ j v]
      exact hsub
    rw [zpow_add, zpow_one, Perm.mul_apply, Perm.mul_apply] at hj
    exact hfix₂ (τ₁ (((τ₂ * τ₁) ^ j) v)) hj

section Pairing

variable [Fintype V]

/-- The `⟨τ₁, τ₂⟩`-orbit of a vertex `v` as a nonempty finset, where `ρ = τ₂ * τ₁`. -/
private noncomputable def dihedralOrbit (τ₁ τ₂ : Perm V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w =>
    (τ₂ * τ₁).SameCycle v w ∨ (τ₂ * τ₁).SameCycle v (τ₁ w)

private theorem mem_dihedralOrbit {τ₁ τ₂ : Perm V} {v w : V} :
    w ∈ dihedralOrbit τ₁ τ₂ v ↔ (τ₂ * τ₁).SameCycle v w ∨ (τ₂ * τ₁).SameCycle v (τ₁ w) := by
  classical
  simp [dihedralOrbit]

private theorem self_mem_dihedralOrbit (τ₁ τ₂ : Perm V) (v : V) :
    v ∈ dihedralOrbit τ₁ τ₂ v :=
  mem_dihedralOrbit.2 (Or.inl Perm.SameCycle.rfl)

private theorem dihedralOrbit_eq_of_mem {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) {u v : V} (hv : v ∈ dihedralOrbit τ₁ τ₂ u) :
    dihedralOrbit τ₁ τ₂ v = dihedralOrbit τ₁ τ₂ u := by
  have hconj : ∀ {x y}, (τ₂ * τ₁).SameCycle x y → (τ₂ * τ₁).SameCycle (τ₁ x) (τ₁ y) := by
    rintro x y ⟨k, rfl⟩
    exact ⟨-k, (inv_conj_zpow h₁ h₂ k x).symm⟩
  ext w
  simp only [mem_dihedralOrbit] at hv ⊢
  rcases hv with hvu | hvu
  · constructor <;> rintro (h | h)
    · exact Or.inl (hvu.trans h)
    · exact Or.inr (hvu.trans h)
    · exact Or.inl (hvu.symm.trans h)
    · exact Or.inr (hvu.symm.trans h)
  · constructor <;> rintro (h | h)
    · exact Or.inr (hvu.trans (hconj h))
    · exact Or.inl (hvu.trans (by simpa [h₁] using hconj h))
    · exact Or.inr (by simpa [h₁] using hconj (hvu.symm.trans h))
    · exact Or.inl (by simpa [h₁] using hconj (hvu.symm.trans h))

private theorem dihedralOrbit_apply_left {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) (v : V) :
    dihedralOrbit τ₁ τ₂ (τ₁ v) = dihedralOrbit τ₁ τ₂ v :=
  dihedralOrbit_eq_of_mem h₁ h₂
    (mem_dihedralOrbit.2 (Or.inr (by simpa [h₁] using Perm.SameCycle.rfl)))

private theorem dihedralOrbit_apply_right {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) (v : V) :
    dihedralOrbit τ₁ τ₂ (τ₂ v) = dihedralOrbit τ₁ τ₂ v := by
  apply dihedralOrbit_eq_of_mem h₁ h₂
  rw [mem_dihedralOrbit]
  right
  refine ⟨-1, ?_⟩
  have hinv : (τ₂ * τ₁)⁻¹ = τ₁ * τ₂ := by
    ext x
    rw [Perm.inv_eq_iff_eq]
    simp [Perm.mul_apply, h₁, h₂]
  simp [hinv, Perm.mul_apply]

variable [LinearOrder V]

/-- Minimum element of the `⟨τ₁, τ₂⟩`-orbit of `v`. -/
private noncomputable def orbitMin (τ₁ τ₂ : Perm V) (v : V) : V :=
  (dihedralOrbit τ₁ τ₂ v).min' ⟨v, self_mem_dihedralOrbit τ₁ τ₂ v⟩

private theorem orbitMin_eq_of_mem {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) {u v : V} (hv : v ∈ dihedralOrbit τ₁ τ₂ u) :
    orbitMin τ₁ τ₂ v = orbitMin τ₁ τ₂ u := by
  simp only [orbitMin, dihedralOrbit_eq_of_mem h₁ h₂ hv]

private theorem orbitMin_apply_left {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) (v : V) :
    orbitMin τ₁ τ₂ (τ₁ v) = orbitMin τ₁ τ₂ v := by
  simp only [orbitMin, dihedralOrbit_apply_left h₁ h₂]

private theorem orbitMin_apply_right {τ₁ τ₂ : Perm V} (h₁ : ∀ v, τ₁ (τ₁ v) = v)
    (h₂ : ∀ v, τ₂ (τ₂ v) = v) (v : V) :
    orbitMin τ₁ τ₂ (τ₂ v) = orbitMin τ₁ τ₂ v := by
  simp only [orbitMin, dihedralOrbit_apply_right h₁ h₂]

/-- Even-side predicate: `v` lies in the `(τ₂ * τ₁)`-cycle of the minimum element of its
`⟨τ₁, τ₂⟩`-orbit. -/
private def IsEvenSide (τ₁ τ₂ : Perm V) (v : V) : Prop :=
  (τ₂ * τ₁).SameCycle (orbitMin τ₁ τ₂ v) v

private theorem isEvenSide_apply_left_iff {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) (v : V) :
    IsEvenSide τ₁ τ₂ (τ₁ v) ↔ ¬ IsEvenSide τ₁ τ₂ v := by
  have hm : orbitMin τ₁ τ₂ (τ₁ v) = orbitMin τ₁ τ₂ v := orbitMin_apply_left h₁ h₂ v
  have hmem : v ∈ dihedralOrbit τ₁ τ₂ (orbitMin τ₁ τ₂ v) := by
    have hmin : orbitMin τ₁ τ₂ v ∈ dihedralOrbit τ₁ τ₂ v := Finset.min'_mem _ _
    rw [dihedralOrbit_eq_of_mem h₁ h₂ hmin]
    exact self_mem_dihedralOrbit τ₁ τ₂ v
  simp only [IsEvenSide, hm]
  constructor
  · intro h1 h2
    exact not_sameCycle_apply_of_involutive h₁ h₂ hfix₁ hfix₂ v (h2.symm.trans h1)
  · intro hnot
    exact (mem_dihedralOrbit.1 hmem).resolve_left hnot

private theorem isEvenSide_apply_right_iff {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) (v : V) :
    IsEvenSide τ₁ τ₂ (τ₂ v) ↔ ¬ IsEvenSide τ₁ τ₂ v := by
  have hsame : (τ₂ * τ₁).SameCycle (τ₁ v) (τ₂ v) :=
    ⟨1, by simp [Perm.mul_apply, h₁]⟩
  have hm1 : orbitMin τ₁ τ₂ (τ₁ v) = orbitMin τ₁ τ₂ v := orbitMin_apply_left h₁ h₂ v
  have hm2 : orbitMin τ₁ τ₂ (τ₂ v) = orbitMin τ₁ τ₂ v := orbitMin_apply_right h₁ h₂ v
  rw [← isEvenSide_apply_left_iff h₁ h₂ hfix₁ hfix₂ v]
  simp only [IsEvenSide, hm1, hm2]
  exact ⟨fun h => h.trans hsame.symm, fun h => h.trans hsame⟩

/-- Combine two fixed-point-free involutions into a single permutation by taking `τ₁` on the even
side of each dihedral orbit and `τ₂` on the odd side. -/
private noncomputable def pairPerm (τ₁ τ₂ : Perm V)
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) : Perm V := by
  classical
  exact
    { toFun := fun v => if IsEvenSide τ₁ τ₂ v then τ₁ v else τ₂ v
      invFun := fun v => if IsEvenSide τ₁ τ₂ v then τ₂ v else τ₁ v
      left_inv := fun v => by
        by_cases hv : IsEvenSide τ₁ τ₂ v
        · have hnot : ¬ IsEvenSide τ₁ τ₂ (τ₁ v) :=
            (isEvenSide_apply_left_iff h₁ h₂ hfix₁ hfix₂ v).1.mt (not_not.2 hv)
          simp only [hv, ↓reduceIte, hnot, h₁]
        · have hyes : IsEvenSide τ₁ τ₂ (τ₂ v) :=
            (isEvenSide_apply_right_iff h₁ h₂ hfix₁ hfix₂ v).2 hv
          simp only [hv, ↓reduceIte, hyes, h₂]
      right_inv := fun v => by
        by_cases hv : IsEvenSide τ₁ τ₂ v
        · have hnot : ¬ IsEvenSide τ₁ τ₂ (τ₂ v) :=
            (isEvenSide_apply_right_iff h₁ h₂ hfix₁ hfix₂ v).1.mt (not_not.2 hv)
          simp only [hv, ↓reduceIte, hnot, h₂]
        · have hyes : IsEvenSide τ₁ τ₂ (τ₁ v) :=
            (isEvenSide_apply_left_iff h₁ h₂ hfix₁ hfix₂ v).2 hv
          simp only [hv, ↓reduceIte, hyes, h₁] }

private theorem pairPerm_apply {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) [DecidablePred (IsEvenSide τ₁ τ₂)] (v : V) :
    pairPerm τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ v = if IsEvenSide τ₁ τ₂ v then τ₁ v else τ₂ v := by
  classical
  dsimp only [pairPerm, Equiv.coe_fn_mk]
  by_cases hv : IsEvenSide τ₁ τ₂ v <;> simp [hv]

private theorem pairPerm_inv_apply {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) [DecidablePred (IsEvenSide τ₁ τ₂)] (v : V) :
    (pairPerm τ₁ τ₂ h₁ h₂ hfix₁ hfix₂)⁻¹ v = if IsEvenSide τ₁ τ₂ v then τ₂ v else τ₁ v := by
  classical
  dsimp only [pairPerm, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
  by_cases hv : IsEvenSide τ₁ τ₂ v <;> simp [hv]

/-- Even powers of `pairPerm τ₁ τ₂` act as powers of `τ₂ * τ₁` on the even side. -/
private theorem pairPerm_zpow_two_mul {τ₁ τ₂ : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v) {v : V} (hv : IsEvenSide τ₁ τ₂ v) (k : ℤ) :
    ((pairPerm τ₁ τ₂ h₁ h₂ hfix₁ hfix₂) ^ (2 * k)) v = ((τ₂ * τ₁) ^ k) v := by
  classical
  set σ := pairPerm τ₁ τ₂ h₁ h₂ hfix₁ hfix₂
  have hstep_pos : ∀ x, IsEvenSide τ₁ τ₂ x → (σ ^ (2 : ℤ)) x = (τ₂ * τ₁) x := by
    intro x hx
    have hnot : ¬ IsEvenSide τ₁ τ₂ (τ₁ x) :=
      (isEvenSide_apply_left_iff h₁ h₂ hfix₁ hfix₂ x).1.mt (not_not.2 hx)
    change σ (σ x) = τ₂ (τ₁ x)
    simp only [σ, pairPerm_apply, hx, ↓reduceIte, hnot]
  have hstep_neg : ∀ x, IsEvenSide τ₁ τ₂ x → (σ ^ (-2 : ℤ)) x = ((τ₂ * τ₁) ^ (-1 : ℤ)) x := by
    intro x hx
    have hnot : ¬ IsEvenSide τ₁ τ₂ (τ₂ x) :=
      (isEvenSide_apply_right_iff h₁ h₂ hfix₁ hfix₂ x).1.mt (not_not.2 hx)
    have hinv : (τ₂ * τ₁)⁻¹ = τ₁ * τ₂ := by
      ext y; rw [Perm.inv_eq_iff_eq]; simp [Perm.mul_apply, h₁, h₂]
    change (σ⁻¹ * σ⁻¹) x = ((τ₂ * τ₁)⁻¹) x
    simp only [Perm.mul_apply, σ, pairPerm_inv_apply, hx, ↓reduceIte, hnot, hinv]
  have heven_pow : ∀ m : ℤ, IsEvenSide τ₁ τ₂ (((τ₂ * τ₁) ^ m) v) := by
    intro m
    have hm : orbitMin τ₁ τ₂ (((τ₂ * τ₁) ^ m) v) = orbitMin τ₁ τ₂ v :=
      orbitMin_eq_of_mem h₁ h₂ (mem_dihedralOrbit.2 (Or.inl ⟨m, rfl⟩))
    simp only [IsEvenSide, hm]
    exact hv.trans ⟨m, rfl⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n : ℤ) + 1) = 2 + 2 * (n : ℤ) by ring, zpow_add, Perm.mul_apply, ih,
      hstep_pos _ (heven_pow n), show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one,
      Perm.mul_apply]
    rfl
  | pred n ih =>
    rw [show 2 * (-(n : ℤ) - 1) = -2 + 2 * (-(n : ℤ)) by ring, zpow_add, Perm.mul_apply, ih,
      hstep_neg _ (heven_pow (-n)), show -(n : ℤ) - 1 = -1 + (-(n : ℤ)) by ring, zpow_add,
      Perm.mul_apply]

/-- The `pairPerm` map is injective on pairs of fixed-point-free involutions. -/
private theorem pairPerm_injective {τ₁ τ₂ τ₁' τ₂' : Perm V}
    (h₁ : ∀ v, τ₁ (τ₁ v) = v) (h₂ : ∀ v, τ₂ (τ₂ v) = v)
    (hfix₁ : ∀ v, τ₁ v ≠ v) (hfix₂ : ∀ v, τ₂ v ≠ v)
    (h₁' : ∀ v, τ₁' (τ₁' v) = v) (h₂' : ∀ v, τ₂' (τ₂' v) = v)
    (hfix₁' : ∀ v, τ₁' v ≠ v) (hfix₂' : ∀ v, τ₂' v ≠ v)
    (heq : pairPerm τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ = pairPerm τ₁' τ₂' h₁' h₂' hfix₁' hfix₂') :
    τ₁ = τ₁' ∧ τ₂ = τ₂' := by
  classical
  have horb : ∀ (a b : Perm V) (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
      (hfa : ∀ v, a v ≠ v) (hfb : ∀ v, b v ≠ v) (v : V),
      dihedralOrbit a b v =
        Finset.univ.filter fun w => (pairPerm a b ha hb hfa hfb).SameCycle v w := by
    intro a b ha hb hfa hfb v
    set π := pairPerm a b ha hb hfa hfb
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      set m := orbitMin a b v
      have hm_mem : m ∈ dihedralOrbit a b v := Finset.min'_mem _ _
      have hm_even : IsEvenSide a b m := by
        simp only [IsEvenSide, orbitMin_eq_of_mem ha hb hm_mem]
        exact Perm.SameCycle.rfl
      have hreach : ∀ x ∈ dihedralOrbit a b m, π.SameCycle m x := by
        intro x hx
        rcases mem_dihedralOrbit.1 hx with ⟨k, rfl⟩ | ⟨k, hk⟩
        · exact ⟨2 * k, pairPerm_zpow_two_mul ha hb hfa hfb hm_even k⟩
        · have hx' : x = a (((b * a) ^ k) m) := by rw [hk, ha]
          have hev : IsEvenSide a b (((b * a) ^ k) m) := by
            have hmo : orbitMin a b (((b * a) ^ k) m) = m := by
              rw [orbitMin_eq_of_mem ha hb (mem_dihedralOrbit.2 (Or.inl ⟨k, rfl⟩)),
                orbitMin_eq_of_mem ha hb hm_mem]
            simp only [IsEvenSide, hmo]
            exact ⟨k, rfl⟩
          refine ⟨1 + 2 * k, ?_⟩
          rw [zpow_add, zpow_one, Perm.mul_apply, pairPerm_zpow_two_mul ha hb hfa hfb hm_even k,
            pairPerm_apply, ite_eq_left hev, hx']
      have hmv : π.SameCycle m v :=
        hreach v (by rw [dihedralOrbit_eq_of_mem ha hb hm_mem]; exact self_mem_dihedralOrbit a b v)
      have hmw : π.SameCycle m w :=
        hreach w (by rw [dihedralOrbit_eq_of_mem ha hb hm_mem]; exact hw)
      exact hmv.symm.trans hmw
    · rintro ⟨k, rfl⟩
      have hstep : ∀ x, dihedralOrbit a b (π x) = dihedralOrbit a b x := by
        intro x
        rw [pairPerm_apply]
        split_ifs
        · exact dihedralOrbit_apply_left ha hb x
        · exact dihedralOrbit_apply_right ha hb x
      have hstep_inv : ∀ x, dihedralOrbit a b (π⁻¹ x) = dihedralOrbit a b x := fun x => by
        have := hstep (π⁻¹ x)
        rw [Perm.inv_def, π.apply_symm_apply] at this
        exact this.symm
      have hpow : ∀ n : ℤ, dihedralOrbit a b ((π ^ n) v) = dihedralOrbit a b v := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hstep, ih]
        | pred m ih =>
          rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
            hstep_inv, ih]
      rw [← hpow k]
      exact self_mem_dihedralOrbit a b _
  have hmin_eq : ∀ v, orbitMin τ₁ τ₂ v = orbitMin τ₁' τ₂' v := by
    intro v
    simp only [orbitMin, horb τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ v, horb τ₁' τ₂' h₁' h₂' hfix₁' hfix₂' v, heq]
  have heven_char : ∀ (a b : Perm V) (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
      (hfa : ∀ v, a v ≠ v) (hfb : ∀ v, b v ≠ v) (v : V),
      IsEvenSide a b v ↔
        ∃ k : ℤ, ((pairPerm a b ha hb hfa hfb) ^ (2 * k)) (orbitMin a b v) = v := by
    intro a b ha hb hfa hfb v
    set m := orbitMin a b v
    have hm_mem : m ∈ dihedralOrbit a b v := Finset.min'_mem _ _
    have hm_even : IsEvenSide a b m := by
      simp only [IsEvenSide, orbitMin_eq_of_mem ha hb hm_mem]
      exact Perm.SameCycle.rfl
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, (pairPerm_zpow_two_mul ha hb hfa hfb hm_even k).trans hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, (pairPerm_zpow_two_mul ha hb hfa hfb hm_even k).symm.trans hk⟩
  have heven_iff : ∀ v, IsEvenSide τ₁ τ₂ v ↔ IsEvenSide τ₁' τ₂' v := by
    intro v
    rw [heven_char τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ v, heven_char τ₁' τ₂' h₁' h₂' hfix₁' hfix₂' v,
      hmin_eq v, heq]
  have hrec : ∀ (a b : Perm V) (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
      (hfa : ∀ v, a v ≠ v) (hfb : ∀ v, b v ≠ v) (v : V),
      a v = (if IsEvenSide a b v then (pairPerm a b ha hb hfa hfb) v
              else (pairPerm a b ha hb hfa hfb)⁻¹ v) ∧
      b v = (if IsEvenSide a b v then (pairPerm a b ha hb hfa hfb)⁻¹ v
              else (pairPerm a b ha hb hfa hfb) v) := by
    intro a b ha hb hfa hfb v
    by_cases hv : IsEvenSide a b v
    · simp [pairPerm_apply, pairPerm_inv_apply, hv]
    · simp [pairPerm_apply, pairPerm_inv_apply, hv]
  constructor <;> ext v
  · rw [(hrec τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ v).1, (hrec τ₁' τ₂' h₁' h₂' hfix₁' hfix₂' v).1]
    simp only [heven_iff v, heq]
  · rw [(hrec τ₁ τ₂ h₁ h₂ hfix₁ hfix₂ v).2, (hrec τ₁' τ₂' h₁' h₂' hfix₁' hfix₂' v).2]
    simp only [heven_iff v, heq]

end Pairing

/-- The square of the number of perfect matchings of a finite simple graph `G` is at most the
permanent of its adjacency matrix ([AlonFriedland2008]). -/
theorem sq_card_isPerfectMatching_le_permanent_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Nat.card {M : G.Subgraph // M.IsPerfectMatching}) ^ 2 ≤ (G.adjMatrix ℕ).permanent := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let S := {τ : Perm V // (∀ v, τ (τ v) = v) ∧ ∀ v, G.Adj v (τ v)}
  have hcard : Nat.card {M : G.Subgraph // M.IsPerfectMatching} = Fintype.card S := by
    rw [Nat.card_congr (isPerfectMatchingEquivInvolution G), Nat.card_eq_fintype_card]
  rw [hcard, sq, ← Fintype.card_prod]
  have hle : ∀ i j, G.adjMatrix ℕ i j ≤ 1 := fun i j => by
    simp only [adjMatrix_apply]; split_ifs <;> omega
  rw [Matrix.permanent_eq_card_filter_of_le_one hle]
  have hfix : ∀ τ : S, ∀ v, τ.val v ≠ v := fun τ v h => (τ.property.2 v).ne h.symm
  let f : S × S → Perm V := fun p =>
    pairPerm p.1.val p.2.val p.1.property.1 p.2.property.1 (hfix p.1) (hfix p.2)
  have hf_mem : ∀ p : S × S,
      f p ∈ Finset.univ.filter (fun σ : Perm V => ∀ i, G.adjMatrix ℕ i (σ i) = 1) := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjMatrix_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not]
    intro v
    classical
    rw [show f p v = if IsEvenSide p.1.val p.2.val v then p.1.val v else p.2.val v from
      pairPerm_apply _ _ _ _ v]
    split_ifs
    · exact p.1.property.2 v
    · exact p.2.property.2 v
  have hf_inj : Function.Injective f := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := pairPerm_injective p.1.property.1 p.2.property.1 (hfix p.1) (hfix p.2)
      q.1.property.1 q.2.property.1 (hfix q.1) (hfix q.2) hpq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn f (fun p _ => hf_mem p) (fun _ _ _ _ h => hf_inj h)

/-- **Kahn–Lovász / Alon–Friedland upper bound on perfect matchings** [AlonFriedland2008]: the
number of perfect matchings of a finite simple graph `G` is at most
`∏ v, (G.degree v)! ^ (1 / (2 * G.degree v))`. -/
theorem card_isPerfectMatching_le_prod_factorial_rpow [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) ≤
      ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ))) := by
  classical
  have hsq_nat := sq_card_isPerfectMatching_le_permanent_adjMatrix G
  have hle : ∀ i j, G.adjMatrix ℕ i j ≤ 1 := fun i j => by
    simp only [adjMatrix_apply]; split_ifs <;> omega
  have hrow : ∀ v : V, ∑ w : V, G.adjMatrix ℕ v w = G.degree v := by
    intro v
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    have hfilt : Finset.univ.filter (fun w => G.Adj v w) = G.neighborFinset v := by
      ext w; simp [mem_neighborFinset]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [adjMatrix_apply]
  have hbreg : ((G.adjMatrix ℕ).permanent : ℝ) ≤
      ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (G.degree v : ℝ)) := by
    refine (Matrix.permanent_le_prod_factorial_rpow hle).trans_eq ?_
    exact Finset.prod_congr rfl fun v _ => by rw [hrow v]
  have hsq : ((Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ)) ^ 2 ≤
      (∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ)))) ^ 2 := by
    calc ((Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ)) ^ 2
        = (((Nat.card {M : G.Subgraph // M.IsPerfectMatching}) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((G.adjMatrix ℕ).permanent : ℝ) := by exact_mod_cast hsq_nat
      _ ≤ ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (G.degree v : ℝ)) := hbreg
      _ = ∏ v : V, (((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ)))) ^ 2 := by
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          by_cases hd : (G.degree v : ℝ) = 0
          · simp [hd]
          · field_simp
      _ = (∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ)))) ^ 2 :=
          Finset.prod_pow _ _ _
  have hnonneg : 0 ≤ ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ))) :=
    Finset.prod_nonneg fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_of_sq_le_sq hsq hnonneg

end SimpleGraph
