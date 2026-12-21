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
import CslibFrontier.Foundations.Data.Matrix.Permanent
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

* `Cslib.ForMathlib.SimpleGraph.isPerfectMatchingEquivInvolution`: equivalence between perfect
  matchings of `G` and fixed-point-free involutions of `V` along the edges of `G` (characterized by
  `Cslib.ForMathlib.SimpleGraph.isPerfectMatchingEquivInvolution_apply_eq_iff`).

## Main results

* `Cslib.ForMathlib.SimpleGraph.sq_card_isPerfectMatching_le_permanent_adjMatrix`: the square of
  the number of perfect matchings of `G` is at most the permanent of its adjacency matrix.
* `Cslib.ForMathlib.SimpleGraph.card_isPerfectMatching_le_prod_factorial_rpow`: the Kahn–Lovász /
  Alon–Friedland upper bound `M(G) ≤ ∏ v, (G.degree v)! ^ (1 / (2 * G.degree v))`.

## References

* [N. Alon and S. Friedland, *The maximum number of perfect matchings in graphs with a given degree
  sequence*][AlonFriedland2008]
* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
-/

public section

open Equiv Finset SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- Equivalence between perfect matchings of `G` and involutions of `V` moving every vertex to a
neighbour. -/
noncomputable def isPerfectMatchingEquivInvolution (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃
      {τ : Perm V // (∀ v, τ (τ v) = v) ∧ ∀ v, G.Adj v (τ v)} where
  toFun M :=
    let hM := Subgraph.isPerfectMatching_iff.1 M.property
    let hf : Function.Involutive fun v => (hM v).choose := fun v =>
      ((hM _).choose_spec.2 v (hM v).choose_spec.1.symm).symm
    ⟨hf.toPerm, hf, fun v => M.val.adj_sub (hM v).choose_spec.1⟩
  invFun τ :=
    ⟨{ verts := Set.univ
       Adj := (τ.val · = ·)
       adj_sub := fun h => h ▸ τ.property.2 _
       edge_vert := fun _ => Set.mem_univ _
       symm := ⟨fun _ _ h => h ▸ τ.property.1 _⟩ },
     Subgraph.isPerfectMatching_iff.2 fun v => ⟨τ.val v, rfl, fun _ (hw : τ.val v = _) => hw.symm⟩⟩
  left_inv M := Subtype.ext <| Subgraph.ext (Set.eq_univ_of_forall M.property.2).symm <|
    funext fun v => funext fun w => propext
      ⟨fun h => h ▸ (Subgraph.isPerfectMatching_iff.1 M.property v).choose_spec.1,
       fun h => ((Subgraph.isPerfectMatching_iff.1 M.property v).choose_spec.2 w h).symm⟩
  right_inv τ := Subtype.ext <| Equiv.ext fun v => by
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
    generalize_proofs h
    exact h.choose_spec.1.symm

/-- The involution associated with a perfect matching `M` sends `v` to `w` if and only if
`M.Adj v w`. -/
@[simp]
theorem isPerfectMatchingEquivInvolution_apply_eq_iff (G : SimpleGraph V)
    (M : {M : G.Subgraph // M.IsPerfectMatching}) (v w : V) :
    (isPerfectMatchingEquivInvolution G M).val v = w ↔ M.val.Adj v w :=
  ⟨fun h => h ▸ (Subgraph.isPerfectMatching_iff.1 M.property v).choose_spec.1,
   fun h => ((Subgraph.isPerfectMatching_iff.1 M.property v).choose_spec.2 w h).symm⟩

/-- A fixed-point-free involution of `V`. -/
private structure FpfInv (V : Type*) where
  p : Perm V
  invol : ∀ v, p (p v) = v
  ne_self : ∀ v, p v ≠ v

private theorem FpfInv.inv_eq (τ : FpfInv V) : τ.p⁻¹ = τ.p :=
  inv_eq_iff_mul_eq_one.2 (Perm.ext τ.invol)

/-- For two involutions `τ₁, τ₂` with `ρ = τ₂ * τ₁`, `τ₁` conjugates `ρ` to `ρ⁻¹`. -/
private theorem inv_conj_zpow (τ₁ τ₂ : FpfInv V) (k : ℤ) (v : V) :
    τ₁.p (((τ₂.p * τ₁.p) ^ k) v) = ((τ₂.p * τ₁.p) ^ (-k)) (τ₁.p v) := by
  have hconj : τ₁.p * (τ₂.p * τ₁.p) * τ₁.p⁻¹ = (τ₂.p * τ₁.p)⁻¹ := by
    rw [mul_inv_rev, τ₁.inv_eq, τ₂.inv_eq]
    ext x
    simp [τ₁.invol]
  have hpow : τ₁.p * (τ₂.p * τ₁.p) ^ k * τ₁.p⁻¹ = (τ₂.p * τ₁.p) ^ (-k) := by
    rw [← conj_zpow, hconj, inv_zpow, ← zpow_neg]
  simpa [τ₁.inv_eq, τ₁.invol] using congrArg (· (τ₁.p v)) hpow

/-- If `τ₁, τ₂` are fixed-point-free involutions and `ρ = τ₂ * τ₁`, then `τ₁ v` is never in the
`ρ`-cycle of `v`. -/
private theorem not_sameCycle_apply (τ₁ τ₂ : FpfInv V) (v : V) :
    ¬ (τ₂.p * τ₁.p).SameCycle v (τ₁.p v) := by
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h := congrArg ((τ₂.p * τ₁.p) ^ (-j)) hk
    rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel_left, ← inv_conj_zpow] at h
    exact τ₁.ne_self _ h.symm
  · have h := congrArg ((τ₂.p * τ₁.p) ^ (-j)) hk
    rw [← Perm.mul_apply, ← zpow_add, show -j + (2 * j + 1) = 1 + j by omega,
      zpow_add, zpow_one, Perm.mul_apply, Perm.mul_apply, ← inv_conj_zpow] at h
    exact τ₂.ne_self _ h

section Pairing

variable [Fintype V]

open Classical in
/-- The `⟨τ₁, τ₂⟩`-orbit of a vertex `v` as a nonempty finset, where `ρ = τ₂ * τ₁`. -/
private noncomputable def dihedralOrbit (τ₁ τ₂ : FpfInv V) (v : V) : Finset V :=
  Finset.univ.filter fun w =>
    (τ₂.p * τ₁.p).SameCycle v w ∨ (τ₂.p * τ₁.p).SameCycle v (τ₁.p w)

private theorem mem_dihedralOrbit {τ₁ τ₂ : FpfInv V} {v w : V} :
    w ∈ dihedralOrbit τ₁ τ₂ v ↔
      (τ₂.p * τ₁.p).SameCycle v w ∨ (τ₂.p * τ₁.p).SameCycle v (τ₁.p w) := by
  classical
  simp [dihedralOrbit]

private theorem self_mem_dihedralOrbit (τ₁ τ₂ : FpfInv V) (v : V) :
    v ∈ dihedralOrbit τ₁ τ₂ v :=
  mem_dihedralOrbit.2 (Or.inl Perm.SameCycle.rfl)

private theorem dihedralOrbit_eq_of_mem (τ₁ τ₂ : FpfInv V) {u v : V}
    (hv : v ∈ dihedralOrbit τ₁ τ₂ u) :
    dihedralOrbit τ₁ τ₂ v = dihedralOrbit τ₁ τ₂ u := by
  have hconj : ∀ {x y}, (τ₂.p * τ₁.p).SameCycle x y →
      (τ₂.p * τ₁.p).SameCycle (τ₁.p x) (τ₁.p y) :=
    fun ⟨k, hk⟩ => ⟨-k, hk ▸ (inv_conj_zpow τ₁ τ₂ k _).symm⟩
  ext w
  simp only [mem_dihedralOrbit] at hv ⊢
  rcases hv with hvu | hvu
  · exact or_congr ⟨hvu.trans, hvu.symm.trans⟩ ⟨hvu.trans, hvu.symm.trans⟩
  · refine (or_comm.trans (or_congr ?_ ?_)).symm <;>
      exact ⟨fun h => by simpa [τ₁.invol] using hconj (hvu.symm.trans h),
             fun h => hvu.trans (by simpa [τ₁.invol] using hconj h)⟩

private theorem dihedralOrbit_apply_left (τ₁ τ₂ : FpfInv V) (v : V) :
    dihedralOrbit τ₁ τ₂ (τ₁.p v) = dihedralOrbit τ₁ τ₂ v :=
  dihedralOrbit_eq_of_mem τ₁ τ₂
    (mem_dihedralOrbit.2 (Or.inr (by simpa [τ₁.invol] using Perm.SameCycle.rfl)))

private theorem dihedralOrbit_apply_right (τ₁ τ₂ : FpfInv V) (v : V) :
    dihedralOrbit τ₁ τ₂ (τ₂.p v) = dihedralOrbit τ₁ τ₂ v := by
  calc dihedralOrbit τ₁ τ₂ (τ₂.p v)
      = dihedralOrbit τ₁ τ₂ ((τ₂.p * τ₁.p) (τ₁.p v)) := by simp [τ₁.invol]
    _ = dihedralOrbit τ₁ τ₂ (τ₁.p v) :=
        dihedralOrbit_eq_of_mem τ₁ τ₂ (mem_dihedralOrbit.2 (Or.inl ⟨1, rfl⟩))
    _ = dihedralOrbit τ₁ τ₂ v := dihedralOrbit_apply_left τ₁ τ₂ v

variable [LinearOrder V]

/-- Minimum element of the `⟨τ₁, τ₂⟩`-orbit of `v`. -/
private noncomputable def orbitMin (τ₁ τ₂ : FpfInv V) (v : V) : V :=
  (dihedralOrbit τ₁ τ₂ v).min' ⟨v, self_mem_dihedralOrbit τ₁ τ₂ v⟩

/-- Even-side predicate: `v` lies in the `(τ₂ * τ₁)`-cycle of the minimum element of its
`⟨τ₁, τ₂⟩`-orbit. -/
private def IsEvenSide (τ₁ τ₂ : FpfInv V) (v : V) : Prop :=
  (τ₂.p * τ₁.p).SameCycle (orbitMin τ₁ τ₂ v) v

private theorem isEvenSide_orbitMin (τ₁ τ₂ : FpfInv V) (v : V) :
    IsEvenSide τ₁ τ₂ (orbitMin τ₁ τ₂ v) := by
  set m := orbitMin τ₁ τ₂ v
  have hm : dihedralOrbit τ₁ τ₂ m = dihedralOrbit τ₁ τ₂ v :=
    dihedralOrbit_eq_of_mem τ₁ τ₂ (Finset.min'_mem _ _)
  simp only [IsEvenSide, orbitMin, hm]
  exact Perm.SameCycle.rfl

private theorem isEvenSide_apply_left_iff (τ₁ τ₂ : FpfInv V) (v : V) :
    IsEvenSide τ₁ τ₂ (τ₁.p v) ↔ ¬ IsEvenSide τ₁ τ₂ v := by
  have hmem : v ∈ dihedralOrbit τ₁ τ₂ (orbitMin τ₁ τ₂ v) := by
    have hmin : orbitMin τ₁ τ₂ v ∈ dihedralOrbit τ₁ τ₂ v := Finset.min'_mem _ _
    rw [dihedralOrbit_eq_of_mem τ₁ τ₂ hmin]
    exact self_mem_dihedralOrbit τ₁ τ₂ v
  simp only [IsEvenSide, orbitMin, dihedralOrbit_apply_left]
  exact ⟨fun h1 h2 => not_sameCycle_apply τ₁ τ₂ v (h2.symm.trans h1),
    fun hnot => (mem_dihedralOrbit.1 hmem).resolve_left hnot⟩

private theorem isEvenSide_apply_right_iff (τ₁ τ₂ : FpfInv V) (v : V) :
    IsEvenSide τ₁ τ₂ (τ₂.p v) ↔ ¬ IsEvenSide τ₁ τ₂ v := by
  have hsame : (τ₂.p * τ₁.p).SameCycle (τ₁.p v) (τ₂.p v) := ⟨1, by simp [τ₁.invol]⟩
  rw [← isEvenSide_apply_left_iff τ₁ τ₂ v]
  simp only [IsEvenSide, orbitMin, dihedralOrbit_apply_left, dihedralOrbit_apply_right]
  exact ⟨fun h => h.trans hsame.symm, fun h => h.trans hsame⟩

open Classical in
/-- Combine two fixed-point-free involutions into a single permutation by taking `τ₁` on the even
side of each dihedral orbit and `τ₂` on the odd side. -/
private noncomputable def pairPerm (τ₁ τ₂ : FpfInv V) : Perm V where
  toFun v := if IsEvenSide τ₁ τ₂ v then τ₁.p v else τ₂.p v
  invFun v := if IsEvenSide τ₁ τ₂ v then τ₂.p v else τ₁.p v
  left_inv v := by
    by_cases hv : IsEvenSide τ₁ τ₂ v <;>
      simp [hv, isEvenSide_apply_left_iff, isEvenSide_apply_right_iff, τ₁.invol, τ₂.invol]
  right_inv v := by
    by_cases hv : IsEvenSide τ₁ τ₂ v <;>
      simp [hv, isEvenSide_apply_left_iff, isEvenSide_apply_right_iff, τ₁.invol, τ₂.invol]

private theorem pairPerm_apply (τ₁ τ₂ : FpfInv V) [DecidablePred (IsEvenSide τ₁ τ₂)] (v : V) :
    pairPerm τ₁ τ₂ v = if IsEvenSide τ₁ τ₂ v then τ₁.p v else τ₂.p v := by
  classical
  dsimp only [pairPerm, Equiv.coe_fn_mk]
  by_cases hv : IsEvenSide τ₁ τ₂ v <;> simp [hv]

private theorem pairPerm_inv_apply (τ₁ τ₂ : FpfInv V) [DecidablePred (IsEvenSide τ₁ τ₂)] (v : V) :
    (pairPerm τ₁ τ₂)⁻¹ v = if IsEvenSide τ₁ τ₂ v then τ₂.p v else τ₁.p v := by
  classical
  dsimp only [pairPerm, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
  by_cases hv : IsEvenSide τ₁ τ₂ v <;> simp [hv]

/-- Even powers of `pairPerm τ₁ τ₂` act as powers of `τ₂ * τ₁` on the even side. -/
private theorem pairPerm_pow_two_mul (τ₁ τ₂ : FpfInv V) {v : V}
    (hv : IsEvenSide τ₁ τ₂ v) (n : ℕ) :
    ((pairPerm τ₁ τ₂) ^ (2 * n)) v = ((τ₂.p * τ₁.p) ^ n) v := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hev : IsEvenSide τ₁ τ₂ (((τ₂.p * τ₁.p) ^ n) v) := by
      have hsc : (τ₂.p * τ₁.p).SameCycle v (((τ₂.p * τ₁.p) ^ n) v) :=
        Perm.sameCycle_pow_right.2 Perm.SameCycle.rfl
      simp only [IsEvenSide, orbitMin,
        dihedralOrbit_eq_of_mem τ₁ τ₂ (mem_dihedralOrbit.2 (Or.inl hsc))]
      exact hv.trans hsc
    rw [Nat.mul_succ, add_comm, pow_add, pow_two, pow_succ', Perm.mul_apply, Perm.mul_apply,
      Perm.mul_apply, ih]
    simp [pairPerm_apply, hev, isEvenSide_apply_left_iff]

/-- The `pairPerm` map is injective on pairs of fixed-point-free involutions. -/
private theorem pairPerm_injective {τ₁ τ₂ τ₁' τ₂' : FpfInv V}
    (heq : pairPerm τ₁ τ₂ = pairPerm τ₁' τ₂') :
    τ₁.p = τ₁'.p ∧ τ₂.p = τ₂'.p := by
  classical
  have horb (a b : FpfInv V) (v : V) :
      dihedralOrbit a b v = Finset.univ.filter fun w => (pairPerm a b).SameCycle v w := by
    set σ := pairPerm a b
    have hstep (x : V) : dihedralOrbit a b (σ x) = dihedralOrbit a b x := by
      rw [pairPerm_apply]
      split_ifs
      · exact dihedralOrbit_apply_left a b x
      · exact dihedralOrbit_apply_right a b x
    have hpow (n : ℕ) : dihedralOrbit a b ((σ ^ n) v) = dihedralOrbit a b v := by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, hstep, ih]
    set m := orbitMin a b v
    have hm : dihedralOrbit a b m = dihedralOrbit a b v :=
      dihedralOrbit_eq_of_mem a b (Finset.min'_mem _ _)
    have hreach (x : V) (hx : x ∈ dihedralOrbit a b m) : σ.SameCycle m x := by
      rcases mem_dihedralOrbit.1 hx with h | h
      · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
        exact ⟨↑(2 * n), by
          rw [zpow_natCast]
          exact pairPerm_pow_two_mul a b (isEvenSide_orbitMin a b v) n⟩
      · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        have hev : IsEvenSide a b (a.p x) := by
          simp only [IsEvenSide, orbitMin, dihedralOrbit_apply_left,
            dihedralOrbit_eq_of_mem a b (hm ▸ hx)]
          exact h
        exact Perm.SameCycle.trans (y := a.p x)
          ⟨↑(2 * n), by
            rw [zpow_natCast]
            exact (pairPerm_pow_two_mul a b (isEvenSide_orbitMin a b v) n).trans hn⟩
          ⟨1, by simp [σ, pairPerm_apply, hev, a.invol]⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => (hreach v (hm.symm ▸ self_mem_dihedralOrbit a b v)).symm.trans
        (hreach w (hm.symm ▸ hw)),
      fun h => by
        obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
        exact hpow n ▸ self_mem_dihedralOrbit a b _⟩
  have hmin (v : V) : orbitMin τ₁ τ₂ v = orbitMin τ₁' τ₂' v := by
    simp only [orbitMin, horb, heq]
  have heven_char (a b : FpfInv V) (v : V) :
      IsEvenSide a b v ↔ ∃ n : ℕ, ((pairPerm a b) ^ (2 * n)) (orbitMin a b v) = v :=
    ⟨fun h => by
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨n, (pairPerm_pow_two_mul a b (isEvenSide_orbitMin a b v) n).trans hn⟩,
     fun ⟨n, hn⟩ =>
       ⟨n, by simpa [← pairPerm_pow_two_mul a b (isEvenSide_orbitMin a b v) n] using hn⟩⟩
  have heven (v : V) : IsEvenSide τ₁ τ₂ v ↔ IsEvenSide τ₁' τ₂' v := by
    rw [heven_char, heven_char, hmin, heq]
  constructor <;> ext v <;> by_cases hv : IsEvenSide τ₁ τ₂ v
  · simpa [pairPerm_apply, hv, (heven v).1 hv] using congrArg (· v) heq
  · simpa [pairPerm_inv_apply, hv, mt (heven v).2 hv] using congrArg (·⁻¹ v) heq
  · simpa [pairPerm_inv_apply, hv, (heven v).1 hv] using congrArg (·⁻¹ v) heq
  · simpa [pairPerm_apply, hv, mt (heven v).2 hv] using congrArg (· v) heq

end Pairing

/-- The square of the number of perfect matchings of a finite simple graph `G` is at most the
permanent of its adjacency matrix ([AlonFriedland2008]). -/
theorem sq_card_isPerfectMatching_le_permanent_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Nat.card {M : G.Subgraph // M.IsPerfectMatching}) ^ 2 ≤ (G.adjMatrix ℕ).permanent := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let S := {τ : Perm V // (∀ v, τ (τ v) = v) ∧ ∀ v, G.Adj v (τ v)}
  have hle : ∀ i j, G.adjMatrix ℕ i j ≤ 1 := fun i j => by
    rw [adjMatrix_apply]
    split_ifs <;> omega
  rw [Nat.card_congr (isPerfectMatchingEquivInvolution G), Nat.card_eq_fintype_card, sq,
    ← Fintype.card_prod, ← Finset.card_univ, Matrix.permanent_eq_card_filter_of_le_one hle]
  let toFpf : S → FpfInv V := fun τ => ⟨τ.val, τ.property.1, fun v h => (τ.property.2 v).ne h.symm⟩
  let f : S × S → Perm V := fun p => pairPerm (toFpf p.1) (toFpf p.2)
  refine Finset.card_le_card_of_injOn f (fun p _ => ?_) (fun p _ q _ hpq => ?_)
  · classical
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, adjMatrix_apply,
      ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    intro v
    rw [show f p v = if IsEvenSide (toFpf p.1) (toFpf p.2) v then p.1.val v else p.2.val v from
      pairPerm_apply _ _ v]
    split_ifs
    · exact p.1.property.2 v
    · exact p.2.property.2 v
  · obtain ⟨h1, h2⟩ := pairPerm_injective hpq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- **Kahn–Lovász / Alon–Friedland upper bound on perfect matchings** [AlonFriedland2008]: the
number of perfect matchings of a finite simple graph `G` is at most
`∏ v, (G.degree v)! ^ (1 / (2 * G.degree v))`. -/
theorem card_isPerfectMatching_le_prod_factorial_rpow [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) ≤
      ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ))) := by
  classical
  have hrow (v : V) : ∑ w : V, G.adjMatrix ℕ v w = G.degree v := by
    simp [← card_neighborFinset_eq_degree, adjMatrix_apply, neighborFinset_def]
  have hle : ∀ i j, G.adjMatrix ℕ i j ≤ 1 := fun i j => by
    rw [adjMatrix_apply]
    split_ifs <;> omega
  have hsq : ((Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ)) ^ 2 ≤
      (∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ)))) ^ 2 := by
    calc ((Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ)) ^ 2
        ≤ ((G.adjMatrix ℕ).permanent : ℝ) := by
          exact_mod_cast sq_card_isPerfectMatching_le_permanent_adjMatrix G
      _ ≤ ∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (G.degree v : ℝ)) := by
          simpa only [hrow] using Matrix.permanent_le_prod_factorial_rpow hle
      _ = (∏ v : V, ((G.degree v).factorial : ℝ) ^ (1 / (2 * (G.degree v : ℝ)))) ^ 2 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          rw [div_mul_eq_mul_div, mul_comm 1 2, mul_div_mul_left _ _ two_ne_zero]
  exact le_of_sq_le_sq hsq
    (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Cslib.ForMathlib.SimpleGraph
