/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Signs of permutations, permutation matrix bits, and reversing cycles

The sign of a permutation of a finite linear order is the product of `-1` over its inversions
(`Cslib.ForMathlib.Equiv.Perm.sign_eq_prod_inversions`). For a permutation `σ` of a finite type and
a `σ`-invariant set `B`, write `σ_B` for `σ` on `B` and the identity elsewhere
(`Cslib.ForMathlib.Equiv.Perm.restrictTo`). If `σ` has no fixed points, then summing
`(-1) ^ |B| sign σ_B` over the invariant sets `B` avoiding a point `r` gives `1` when `σ` is a
single cycle and `0` otherwise (`Cslib.ForMathlib.Equiv.Perm.sum_invariantWeight`). The sum is
`∏ (1 - 1)` over the cycles not through `r`: toggling the cycle of a point outside the cycle of `r`
changes the sign.
This is the cancellation in the proof of Proposition 9 of the manuscript of #8623
[Anonymous, Proposition 9][Anonymous2026MonotoneCNF].

The module also provides the row-major bit representation of a permutation matrix
(`Cslib.ForMathlib.Equiv.Perm.matrixBits`) and the involution
`Cslib.ForMathlib.Equiv.Perm.reverseCycle` that reverses a single cycle of a permutation while
preserving its sign and cycle supports, as used in Tutte's determinant criterion for perfect
matchings [Tutte1947].

## Main definitions

* `Cslib.ForMathlib.Equiv.Perm.restrictTo`: a permutation on an invariant set and the identity
  elsewhere.
* `Cslib.ForMathlib.Equiv.Perm.invariantWeight`: the signed weight `(-1) ^ |B| sign σ_B` of an
  invariant set.
* `Cslib.ForMathlib.Equiv.Perm.matrixBits`: the bits of the permutation matrix in row-major order.
* `Cslib.ForMathlib.Equiv.Perm.reverseCycle`: reverse the cycle of `σ` through `x`.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.sign_eq_prod_inversions`: the sign as a product over the inversions.
* `Cslib.ForMathlib.Equiv.Perm.sum_invariantWeight`: the cancellation.
* `Cslib.ForMathlib.Equiv.Perm.matrixBits_finProdFinEquiv`,
  `Cslib.ForMathlib.Equiv.Perm.matrixBits_injective`,
  `Cslib.ForMathlib.Equiv.Perm.card_matrixBits`: bit entries, injectivity, and Hamming weight of
  permutation matrices.
* `Cslib.ForMathlib.Equiv.Perm.reverseCycle_apply`,
  `Cslib.ForMathlib.Equiv.Perm.sign_reverseCycle`,
  `Cslib.ForMathlib.Equiv.Perm.support_cycleOf_reverseCycle`,
  `Cslib.ForMathlib.Equiv.Perm.reverseCycle_reverseCycle`,
  `Cslib.ForMathlib.Equiv.Perm.reverseCycle_ne`,
  `Cslib.ForMathlib.Equiv.Perm.forall_even_cycleType_iff`: single-cycle reversal and even cycle
  lengths.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Proposition 9][Anonymous2026MonotoneCNF]
* [W. T. Tutte, *The factorization of linear graphs*][Tutte1947]
-/

public section

open Finset

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The sign by inversions.** On a finite linear order, the sign of a permutation is the product
of `-1` over its inversions, the pairs `u < v` with `τ v < τ u`. This is
`Equiv.Perm.sign_eq_prod_prod_Ioi` transported from `Fin n` along the order isomorphism. -/
theorem sign_eq_prod_inversions [LinearOrder α] (τ : Perm α) :
    (sign τ : ℤ) = ∏ p ∈ univ.filter (fun p : α × α => p.1 < p.2),
      if τ p.2 < τ p.1 then -1 else 1 := by
  set e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  set τ' : Perm (Fin (Fintype.card α)) := (e.symm.toEquiv.trans τ).trans e.toEquiv
  have hs : sign τ' = sign τ := sign_symm_trans_trans τ e.toEquiv
  rw [← hs, sign_eq_prod_prod_Ioi, Units.coe_prod]
  simp only [Units.coe_prod, apply_ite Units.val, Units.val_one, Units.val_neg]
  rw [prod_sigma']
  refine prod_nbij' (fun x => (e.symm x.1, e.symm x.2)) (fun q => ⟨e q.1, e q.2⟩)
    (fun x hx => ?_) (fun q hq => ?_) (fun x _ => ?_) (fun q _ => ?_) (fun x hx => ?_)
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simpa using hx
  · simp only [mem_filter, mem_univ, true_and] at hq
    simpa using hq
  · simp
  · simp
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simp only [τ', trans_apply]
    have hne : τ (e.symm x.2) ≠ τ (e.symm x.1) := fun h =>
      (ne_of_lt hx) (e.symm.injective (τ.injective h)).symm
    by_cases h : τ (e.symm x.1) < τ (e.symm x.2)
    · simp [h, not_lt_of_gt h]
    · have h' : τ (e.symm x.2) < τ (e.symm x.1) := lt_of_le_of_ne (not_lt.1 h) hne
      simp [h, h']

/-- `σ` on a `σ`-invariant set `B` and the identity elsewhere. -/
@[expose] def restrictTo (σ : Perm α) (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) : Perm α :=
  ofSubtype (σ.subtypePerm hB)

omit [Fintype α] in
/-- `σ_B` agrees with `σ` on `B`. -/
theorem restrictTo_apply_of_mem (σ : Perm α) {B : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B) {a : α}
    (ha : a ∈ B) : restrictTo σ B hB a = σ a := by
  simp [restrictTo, ofSubtype_apply_of_mem _ ha]

omit [Fintype α] in
/-- `σ_B` fixes the points outside `B`. -/
theorem restrictTo_apply_of_notMem (σ : Perm α) {B : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B)
    {a : α} (ha : a ∉ B) : restrictTo σ B hB a = a :=
  ofSubtype_apply_of_not_mem _ ha

/-- The sign of `σ_B` is the sign of `σ` as a permutation of `B`. -/
theorem sign_restrictTo (σ : Perm α) (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) :
    sign (restrictTo σ B hB) = sign (σ.subtypePerm hB) :=
  sign_ofSubtype _

omit [Fintype α] in
/-- On disjoint invariant sets the restrictions multiply. -/
theorem restrictTo_union (σ : Perm α) {B C : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B)
    (hC : ∀ a, σ a ∈ C ↔ a ∈ C) (hBC : _root_.Disjoint B C) :
    restrictTo σ (B ∪ C) (fun a => by simp [hB, hC]) = restrictTo σ B hB * restrictTo σ C hC := by
  ext a
  by_cases haB : a ∈ B
  · have haC : a ∉ C := disjoint_left.mp hBC haB
    rw [restrictTo_apply_of_mem _ _ (mem_union_left _ haB), mul_apply,
      restrictTo_apply_of_notMem _ hC haC, restrictTo_apply_of_mem _ hB haB]
  · by_cases haC : a ∈ C
    · have hσB : σ a ∉ B := disjoint_right.mp hBC ((hC a).mpr haC)
      rw [restrictTo_apply_of_mem _ _ (mem_union_right _ haC), mul_apply,
        restrictTo_apply_of_mem _ hC haC, restrictTo_apply_of_notMem _ hB hσB]
    · rw [restrictTo_apply_of_notMem _ _ (by simp [haB, haC]), mul_apply,
        restrictTo_apply_of_notMem _ hC haC, restrictTo_apply_of_notMem _ hB haB]

omit [Fintype α] [DecidableEq α] in
/-- An invariant set contains the cycle of each of its points. -/
theorem SameCycle.mem_of_invariant [Finite α] {σ : Perm α} {B : Finset α}
    (hB : ∀ a, σ a ∈ B ↔ a ∈ B) {a b : α} (hab : σ.SameCycle a b) (ha : a ∈ B) : b ∈ B := by
  obtain ⟨i, -, rfl⟩ := hab.exists_pow_eq'
  clear hab
  induction i with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ', mul_apply, hB]; exact ih

/-- The signed weight `(-1) ^ |B| sign σ_B` of an invariant set `B`, and `0` for other sets. -/
@[expose] def invariantWeight (σ : Perm α) (B : Finset α) : ℤ :=
  if hB : ∀ a, σ a ∈ B ↔ a ∈ B then (-1) ^ B.card * (sign (restrictTo σ B hB) : ℤ) else 0

/-- The cycle of a point that `σ` moves is invariant, and `σ` on it is the cycle of the point. -/
theorem restrictTo_cycleOf (σ : Perm α) (u : α) :
    ∃ hO : ∀ a, σ a ∈ (σ.cycleOf u).supportFinset ↔ a ∈ (σ.cycleOf u).supportFinset,
      restrictTo σ _ hO = σ.cycleOf u := by
  have hO (a : α) : σ a ∈ (σ.cycleOf u).supportFinset ↔ a ∈ (σ.cycleOf u).supportFinset := by
    simp only [mem_supportFinset_cycleOf_iff, sameCycle_apply_right]
  refine ⟨hO, ?_⟩
  ext a
  by_cases ha : a ∈ (σ.cycleOf u).supportFinset
  · rw [restrictTo_apply_of_mem _ _ ha, (mem_supportFinset_cycleOf_iff.mp ha).1.cycleOf_apply]
  · rw [restrictTo_apply_of_notMem _ _ ha]
    exact (notMem_supportFinset_iff.mp ha).symm

/-- Adding the cycle of a moved point to a disjoint invariant set negates the weight. -/
theorem invariantWeight_union_cycleOf (σ : Perm α) {u : α} (hu : σ u ≠ u) {B : Finset α}
    (hB : ∀ a, σ a ∈ B ↔ a ∈ B) (hdisj : _root_.Disjoint B (σ.cycleOf u).supportFinset) :
    invariantWeight σ (B ∪ (σ.cycleOf u).supportFinset) = -invariantWeight σ B := by
  obtain ⟨hO, hres⟩ := restrictTo_cycleOf σ u
  have hBO : ∀ a, σ a ∈ B ∪ (σ.cycleOf u).supportFinset ↔
      a ∈ B ∪ (σ.cycleOf u).supportFinset := fun a => by
    simp [hB, hO]
  rw [invariantWeight, dite_eq_left hBO, invariantWeight, dite_eq_left hB,
    card_union_of_disjoint hdisj, restrictTo_union σ hB hO hdisj, hres, map_mul,
    (isCycle_cycleOf σ hu).sign, pow_add]
  push_cast
  have h2 : ((-1 : ℤ) ^ (σ.cycleOf u).supportFinset.card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(sign (restrictTo σ B hB) : ℤ) * (-1) ^ B.card) * h2

open Classical in
/-- **The cancellation of the cycles not through `r`.** For a permutation without fixed points,
the weights of the invariant sets avoiding `r` sum to `1` if the permutation is a single cycle and
to `0` otherwise. -/
theorem sum_invariantWeight (σ : Perm α) (hσ : ∀ a, σ a ≠ a) (r : α) :
    ∑ B ∈ univ.filter (fun B : Finset α => r ∉ B), invariantWeight σ B =
      if σ.IsCycleOn _root_.Set.univ then 1 else 0 := by
  split_ifs with hcyc
  · -- Only the empty set is invariant and avoids `r`.
    rw [sum_eq_single_of_mem ∅ (by simp) fun B hB hne => ?_]
    · have h1 : restrictTo σ ∅ (by simp) = 1 := by
        ext a; exact restrictTo_apply_of_notMem _ _ (notMem_empty a)
      simp [invariantWeight, h1]
    · rw [invariantWeight, dite_eq_right]
      rintro hinv
      obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hne
      exact (mem_filter.mp hB).2 (SameCycle.mem_of_invariant hinv
        (hcyc.2 (_root_.Set.mem_univ a) (_root_.Set.mem_univ r)) ha)
  · -- Toggle the cycle of a point outside the cycle of `r`.
    obtain ⟨u, hu⟩ : ∃ u, ¬σ.SameCycle r u := by
      by_contra h
      push Not at h
      exact hcyc ⟨_root_.Set.bijOn_univ.mpr σ.bijective, fun x _ y _ =>
        (h x).symm.trans (h y)⟩
    obtain ⟨hO, -⟩ := restrictTo_cycleOf σ u
    set O := (σ.cycleOf u).supportFinset
    have huO : u ∈ O :=
      mem_supportFinset_cycleOf_iff.mpr ⟨SameCycle.refl _ _, mem_supportFinset_iff.mpr (hσ u)⟩
    have hrO : r ∉ O := fun h => hu (mem_supportFinset_cycleOf_iff.mp h).1.symm
    have hinv_iff (B : Finset α) :
        (∀ a, σ a ∈ symmDiff B O ↔ a ∈ symmDiff B O) ↔ ∀ a, σ a ∈ B ↔ a ∈ B := by
      constructor
      · intro h a
        have := h a
        rw [mem_symmDiff, mem_symmDiff, hO] at this
        tauto
      · intro h a
        rw [mem_symmDiff, mem_symmDiff, hO, h a]
    -- An invariant set contains `O` or is disjoint from it.
    have hdich (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) : O ⊆ B ∨ _root_.Disjoint B O := by
      by_cases h : ∃ a ∈ O, a ∈ B
      · obtain ⟨a, haO, haB⟩ := h
        left
        intro b hb
        exact SameCycle.mem_of_invariant hB
          ((mem_supportFinset_cycleOf_iff.mp haO).1.symm.trans
            (mem_supportFinset_cycleOf_iff.mp hb).1) haB
      · push Not at h
        exact .inr (disjoint_left.mpr fun a ha haO => h a haO ha)
    refine sum_involution (fun B _ => symmDiff B O) (fun B hB => ?_) (fun B _ _ => ?_)
      (fun B hB => ?_) (fun B _ => symmDiff_symmDiff_cancel_right _ _)
    · by_cases hinv : ∀ a, σ a ∈ B ↔ a ∈ B
      · rcases hdich B hinv with hsub | hdisj
        · have hsd : ∀ a, σ a ∈ B \ O ↔ a ∈ B \ O := fun a => by simp [mem_sdiff, hinv, hO]
          have h := invariantWeight_union_cycleOf σ (hσ u) hsd disjoint_sdiff_self_left
          rw [sdiff_union_of_subset hsub] at h
          rw [symmDiff_of_ge hsub, h]
          ring
        · rw [hdisj.symmDiff_eq_sup, invariantWeight_union_cycleOf σ (hσ u) hinv hdisj]
          ring
      · rw [invariantWeight, dite_eq_right hinv, invariantWeight,
          dite_eq_right fun h => hinv ((hinv_iff B).mp h)]
        ring
    · intro h
      have hO0 := symmDiff_eq_left.mp h
      rw [hO0, bot_eq_empty] at huO
      exact notMem_empty u huO
    · simp only [mem_filter, mem_univ, true_and, mem_symmDiff, not_or, not_and, not_not] at hB ⊢
      exact ⟨fun h => absurd h hB, fun h => absurd h hrO⟩

end Cslib.ForMathlib.Equiv.Perm

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section MatrixBits

variable {n : ℕ}

/-- The bits of the permutation matrix of `σ` in row-major order: the bit at `(i, j)` is
`σ i = j`. -/
@[expose] def matrixBits (σ : Perm (Fin n)) (z : Fin (n * n)) : Bool :=
  decide (σ (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm z).2)

/-- The bit of the permutation matrix at `(i, j)` is `σ i = j`. -/
@[simp] theorem matrixBits_finProdFinEquiv (σ : Perm (Fin n)) (i j : Fin n) :
    matrixBits σ (finProdFinEquiv (i, j)) = decide (σ i = j) := by
  simp [matrixBits]

/-- The permutation matrix determines the permutation. -/
theorem matrixBits_injective : Function.Injective (matrixBits (n := n)) := by
  intro σ τ h
  refine _root_.Equiv.ext fun i => ?_
  have := congrFun h (finProdFinEquiv (i, σ i))
  simp only [matrixBits_finProdFinEquiv, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- A permutation matrix has `n` ones. -/
theorem card_matrixBits (σ : Perm (Fin n)) : #{z | matrixBits σ z = true} = n := by
  rw [Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

end MatrixBits

section ReverseCycle

variable {α : Type*}

private theorem apply_inv_apply (σ : Perm α) (y : α) : σ (σ⁻¹ y) = y :=
  σ.apply_symm_apply y

private theorem inv_apply_apply (σ : Perm α) (y : α) : σ⁻¹ (σ y) = y :=
  σ.symm_apply_apply y

private theorem sameCycle_inv_apply_right' {σ : Perm α} {x y : α} :
    σ.SameCycle x (σ⁻¹ y) ↔ σ.SameCycle x y :=
  sameCycle_symm_apply_right

/-- If `ρ` moves every point within its `σ`-cycle, then every `ρ`-cycle lies inside a
`σ`-cycle. -/
theorem SameCycle.of_forall_sameCycle_apply {σ ρ : Perm α} (h : ∀ y, σ.SameCycle y (ρ y))
    {y z : α} (hyz : ρ.SameCycle y z) : σ.SameCycle y z := by
  obtain ⟨i, rfl⟩ := hyz
  induction i using Int.induction_on with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [add_comm, _root_.zpow_add, zpow_one, mul_apply]
    exact ih.trans (h _)
  | pred n ih =>
    rw [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg_one, mul_apply]
    refine ih.trans ?_
    have := h (ρ⁻¹ ((ρ ^ (-(n : ℤ))) y))
    rw [apply_inv_apply] at this
    exact this.symm

end ReverseCycle

section ReverseCycleFinite

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem cycleOf_inv_apply_of_sameCycle {σ : Perm α} {x y : α} (h : σ.SameCycle x y) :
    (σ.cycleOf x)⁻¹ y = σ⁻¹ y := by
  rw [inv_eq_iff_eq, (sameCycle_inv_apply_right'.2 h).cycleOf_apply, apply_inv_apply]

private theorem cycleOf_inv_apply_of_not_sameCycle {σ : Perm α} {x y : α}
    (h : ¬ σ.SameCycle x y) : (σ.cycleOf x)⁻¹ y = y := by
  rw [inv_eq_iff_eq, cycleOf_apply_of_not_sameCycle h]

/-- Reverse the cycle of `σ` through `x`: the result sends `y` to `σ⁻¹ y` on that cycle and to
`σ y` elsewhere (`Cslib.ForMathlib.Equiv.Perm.reverseCycle_apply`). -/
def reverseCycle (σ : Perm α) (x : α) : Perm α :=
  σ * ((σ.cycleOf x)⁻¹ * (σ.cycleOf x)⁻¹)

theorem reverseCycle_apply (σ : Perm α) (x y : α) :
    reverseCycle σ x y = if σ.SameCycle x y then σ⁻¹ y else σ y := by
  simp only [reverseCycle, mul_apply]
  split_ifs with h
  · rw [cycleOf_inv_apply_of_sameCycle h,
      cycleOf_inv_apply_of_sameCycle (sameCycle_inv_apply_right'.2 h), apply_inv_apply]
  · rw [cycleOf_inv_apply_of_not_sameCycle h, cycleOf_inv_apply_of_not_sameCycle h]

/-- Reversing a cycle preserves the sign. -/
theorem sign_reverseCycle (σ : Perm α) (x : α) : sign (reverseCycle σ x) = sign σ := by
  rw [reverseCycle, sign_mul, sign_mul, sign_inv, Int.units_mul_self, mul_one]

/-- Reversing a cycle preserves the relation of lying on a common cycle. -/
theorem sameCycle_reverseCycle_iff {σ : Perm α} {x y z : α} :
    (reverseCycle σ x).SameCycle y z ↔ σ.SameCycle y z := by
  refine ⟨SameCycle.of_forall_sameCycle_apply fun y => ?_,
    SameCycle.of_forall_sameCycle_apply fun y => ?_⟩
  · rw [reverseCycle_apply]
    split_ifs
    · exact sameCycle_inv_apply_right'.2 (.refl _ _)
    · exact sameCycle_apply_right.2 (.refl _ _)
  · by_cases h : σ.SameCycle x y
    · exact ⟨-1, by rw [_root_.zpow_neg_one, inv_eq_iff_eq, reverseCycle_apply,
        ite_eq_left (sameCycle_apply_right.2 h), inv_apply_apply]⟩
    · exact ⟨1, by rw [zpow_one, reverseCycle_apply, ite_eq_right h]⟩

/-- Reversing a cycle preserves the support. -/
theorem mem_support_reverseCycle {σ : Perm α} {x y : α} :
    y ∈ (reverseCycle σ x).supportFinset ↔ y ∈ σ.supportFinset := by
  rw [mem_supportFinset_iff, mem_supportFinset_iff, reverseCycle_apply]
  split_ifs
  · rw [Ne, inv_eq_iff_eq, eq_comm]
  · rfl

/-- Reversing a cycle preserves every cycle as a set. -/
theorem support_cycleOf_reverseCycle (σ : Perm α) (x y : α) :
    ((reverseCycle σ x).cycleOf y).supportFinset = (σ.cycleOf y).supportFinset := by
  ext z
  rw [mem_supportFinset_cycleOf_iff, mem_supportFinset_cycleOf_iff, sameCycle_reverseCycle_iff,
    mem_support_reverseCycle]

/-- Reversing the same cycle twice gives back the permutation. -/
theorem reverseCycle_reverseCycle (σ : Perm α) (x : α) :
    reverseCycle (reverseCycle σ x) x = σ := by
  ext y
  by_cases h : σ.SameCycle x y
  · rw [reverseCycle_apply, ite_eq_left (sameCycle_reverseCycle_iff.2 h), inv_eq_iff_eq,
      reverseCycle_apply, ite_eq_left (sameCycle_apply_right.2 h), inv_apply_apply]
  · rw [reverseCycle_apply, ite_eq_right (mt sameCycle_reverseCycle_iff.1 h), reverseCycle_apply,
      ite_eq_right h]

/-- A point on a cycle of odd length is moved: fixed points have empty `cycleOf` support. -/
theorem apply_ne_of_odd_card_support_cycleOf {σ : Perm α} {x : α}
    (hx : Odd #(σ.cycleOf x).supportFinset) : σ x ≠ x := by
  intro h
  rw [(cycleOf_eq_one_iff σ).2 h, supportFinset_one, card_empty] at hx
  exact Nat.not_odd_zero hx

/-- Reversing a cycle of odd length changes the permutation. -/
theorem reverseCycle_ne {σ : Perm α} {x : α} (hx : Odd #(σ.cycleOf x).supportFinset) :
    reverseCycle σ x ≠ σ := by
  intro h
  have hσx := apply_ne_of_odd_card_support_cycleOf hx
  have h1 : σ⁻¹ x = σ x := by
    simpa only [reverseCycle_apply, ite_eq_left (SameCycle.refl _ _)] using congrArg (· x) h
  have h2 : (σ ^ (2 : ℤ)) x = (σ ^ (0 : ℤ)) x := by
    rw [zpow_ofNat, pow_two, mul_apply, ← h1, apply_inv_apply, zpow_zero, one_apply]
  have hL := two_le_card_supportFinset_cycleOf_iff.2 hσx
  obtain ⟨k, hk⟩ := hx
  rw [zpow_eq_zpow_on_iff σ hσx, Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (by omega)] at h2
  omega

/-- All cycle lengths of `σ` are even exactly when the cycle of every point has a support of even
size (fixed points have empty `cycleOf` support). -/
theorem forall_even_cycleType_iff {σ : Perm α} :
    (∀ n ∈ σ.cycleType, Even n) ↔ ∀ x, Even #(σ.cycleOf x).supportFinset := by
  refine ⟨fun h x => ?_, fun h n hn => ?_⟩
  · by_cases hx : σ x = x
    · simp [(cycleOf_eq_one_iff σ).2 hx]
    · exact h _ (cycleType_def σ ▸ Multiset.mem_map_of_mem _
        (cycleOf_mem_cycleFactorsFinset_iff.2 (mem_supportFinset_iff.2 hx)))
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 (cycleType_def σ ▸ hn)
    obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_supportFinset
    simpa only [Function.comp_apply, cycle_is_cycleOf ha hc] using h a

end ReverseCycleFinite

end Cslib.ForMathlib.Equiv.Perm
