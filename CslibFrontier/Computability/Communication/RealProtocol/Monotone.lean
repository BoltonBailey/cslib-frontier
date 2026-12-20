/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Communication.RealProtocol.DecisionTree
public import CslibFrontier.Computability.Communication.RealProtocol.MiddleLayer
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Probability.Extractor.TwoSource
import CslibFrontier.Computability.Circuit.Monotone.InnerProduct
import CslibFrontier.Computability.Communication.RealProtocol.SliceCircuit
import CslibFrontier.Computability.DecisionTree.InnerProduct
import CslibFrontier.Foundations.Combinatorics.NoMonochromaticRectangle
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.TwoSourceExtractor

/-!
# Monotone functions with large real comparison trees

These library-original applications count structural leaves, with no restriction on depth.
The first three bounds hold for bi-monotone queries, so also for real protocols via
`RealProtocol.toDecisionTree`. The last theorem combines a counting argument with the
monotone slice construction to give an unconditional separation for real protocols.

## Main results

* `choose_le_ballSize_mul_leafCount` treats a threshold of disjoint conjunctions.
* `exists_monotone_circuit_large_leafCount` uses a dual-rail restriction to inner product.
* `choose_lt_rpow_mul_leafCount` converts any Boolean two-source extractor with error
  below one half into a lower bound for its monotone slice extension.
* `exists_monotone_slice_large_leafCount` gives linear binary gate count and a leaf lower
  bound within a polynomial factor of the row-by-row upper bound, without an explicit extractor.
-/

public section

namespace Cslib.Communication

open BitString Circuits Circuits.Monotone Logic.PL.CuttingPlanes Logic.PL.StabbingPlanes
open Cslib.ForMathlib.SimpleGraph (ramsey_bipartite_of_twoSourceExtractor)

variable {n : ℕ}

private theorem middle_rectangle
    (t : DecisionTree (BiMonotoneComparison (BitString n) (BitString n)) Bool) :
    ∃ (A B : Finset (BitString n)) (c : Bool),
      A ⊆ weightLayer n (n / 2) ∧ B ⊆ weightLayer n (n - n / 2) ∧
      n.choose (n / 2) ≤ min A.card B.card * t.leafCount ∧
      ∀ x ∈ A, ∀ y ∈ B, t.eval (fun q => q.eval x y) = c := by
  obtain ⟨A, B, p, hA, hB, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, ha, hb, hp⟩ :=
    t.exists_leaf_rectangle_biMonotone _ _ (weightLayer_nonempty (Nat.div_le_self n 2))
      (weightLayer_nonempty (Nat.sub_le n (n / 2)))
  rw [card_weightLayer] at ha
  rw [card_weightLayer, Nat.choose_symm (Nat.div_le_self _ _)] at hb
  refine ⟨A, B, t.eval (fun q => q.eval x₀ y₀), hA, hB, ?_, fun x hx y hy =>
    t.eval_eq_of_path_eq ((hp x hx y hy).trans (hp x₀ hx₀ y₀ hy₀).symm)⟩
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact le_min ha hb

/-- A threshold of `n` disjoint ANDs forces a loss of at least the ratio of the middle
layer size to the size of a Hamming ball of radius `⌊(n+1)/4⌋`. -/
theorem choose_le_ballSize_mul_leafCount
    (t : DecisionTree (BiMonotoneComparison (BitString n) (BitString n)) Bool)
    (ht : ∀ x y, t.eval (fun q => q.eval x y) = intersectionThreshold x y) :
    n.choose (n / 2) ≤ ballSize n ((n + 1) / 4) * t.leafCount := by
  obtain ⟨A, B, c, hA, hB, hsize, hc⟩ := middle_rectangle t
  exact hsize.trans (Nat.mul_le_mul_right _ (min_card_le_of_intersectionThreshold hA hB
    (c := c) fun x hx y hy => (ht x y).symm.trans (hc x hx y hy)))

/-- A linear-size logarithmic-depth monotone circuit on four independent blocks of `n` bits
requires at least `2^(n/2)` leaves, with the first two blocks on the left. -/
theorem exists_monotone_circuit_large_leafCount (n : ℕ) :
    ∃ C : Circuit signature ((n + n) + (n + n)) 1,
      C.size ≤ 8 * n + 2 ∧ C.depth ≤ 1 + 2 * Nat.clog 2 n ∧
      ∀ t : DecisionTree (BiMonotoneComparison (BitString (n + n)) (BitString (n + n))) Bool,
        (∀ x y, t.eval (fun q => q.eval x y) = C.eval interpretation (Fin.append x y) 0) →
        2 ^ n ≤ t.leafCount ^ 2 := by
  obtain ⟨C, hs, hd, hC⟩ := exists_dualRail_dotProduct n
  refine ⟨C, hs, hd, fun t ht => ?_⟩
  let rail (x : BitString n) := Fin.append x (fun i => !x i)
  let restrict (q : BiMonotoneComparison (BitString (n + n)) (BitString (n + n))) :
      BiMonotoneComparison (BitString n) (BitString n) :=
    { q with left := q.left ∘ rail, right := q.right ∘ rail }
  have h := (t.mapQueries restrict).two_pow_le_leafCount_sq_of_biMonotone_dotProduct
    fun x y => by
      rw [DecisionTree.eval_mapQueries]
      exact (ht (rail x) (rail y)).trans (hC x y)
  simpa using h

private theorem slice_rectangle {E : BitString n → BitString n → Bool}
    (t : DecisionTree (BiMonotoneComparison (BitString n) (BitString n)) Bool)
    (ht : ∀ x y, t.eval (fun q => q.eval x y) = sliceExtension E x y) :
    ∃ (A B : Finset (BitString n)) (c : Bool),
      n.choose (n / 2) ≤ min A.card B.card * t.leafCount ∧
      ∀ x ∈ A, ∀ y ∈ B, E x y = c := by
  obtain ⟨A, B, c, hA, hB, hsize, hc⟩ := middle_rectangle t
  refine ⟨A, B, c, hsize, fun x hx y hy => ?_⟩
  rw [← sliceExtension_eq_of_mem_weightLayer E (hA hx) (hB hy), ← ht]
  exact hc x hx y hy

/-- A two-source extractor with min-entropy threshold `k` and error strictly below one half
gives a monotone function requiring strictly more than `choose n (n/2) / 2^k` leaves. -/
theorem choose_lt_rpow_mul_leafCount {E : BitString n → BitString n → Bool}
    {k ε : ℝ} (hε : ε < 1 / 2) (he : Probability.IsTwoSourceExtractor E k k ε)
    (t : DecisionTree (BiMonotoneComparison (BitString n) (BitString n)) Bool)
    (ht : ∀ x y, t.eval (fun q => q.eval x y) = sliceExtension E x y) :
    (n.choose (n / 2) : ℝ) < (2 : ℝ) ^ k * t.leafCount := by
  obtain ⟨A, B, c, hs, hc⟩ := slice_rectangle t ht
  have hlt : (min A.card B.card : ℕ) < (2 : ℝ) ^ k := by
    by_contra! h
    rw [Nat.cast_min, le_min_iff] at h
    exact ramsey_bipartite_of_twoSourceExtractor hε he A B h.1 h.2 c hc
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr t.leafCount_pos))
  exact_mod_cast hs

/-- Some monotone slice on two `n`-bit inputs has a linear-size integer-valued monotone
DAG, yet every real protocol computing it has at least `choose n (n/2) / (2*n+1)` leaves.
This existence result uses counting and does not assert an efficient construction. -/
theorem exists_monotone_slice_large_leafCount (n : ℕ) :
    ∃ f : BitString n → BitString n → Bool, Monotone (Function.uncurry f) ∧
      (∃ D : MonRealDAG (n + n) ℤ, D.binCount = 4 * n - 1 ∧
        ∀ x y, 1 ≤ D.eval (Fin.append x y) ↔ f x y = true) ∧
      ∀ P : RealProtocol (BitString n) (BitString n) Bool,
        (∀ x y, P.run x y = f x y) → n.choose (n / 2) ≤ (2 * n + 1) * P.leafCount := by
  obtain ⟨E, he⟩ := exists_no_monochromatic_rectangle n
  refine ⟨sliceExtension E, monotone_sliceExtension E, exists_monRealDAG_sliceExtension E,
    fun P hP => ?_⟩
  obtain ⟨A, B, c, hs, hc⟩ := slice_rectangle (E := E) P.toDecisionTree
    fun x y => (P.eval_toDecisionTree x y).trans (hP x y)
  rw [RealProtocol.leafCount_toDecisionTree] at hs
  apply hs.trans
  apply Nat.mul_le_mul_right
  by_contra! h
  obtain ⟨ha, hb⟩ := le_min_iff.mp (Nat.succ_le_of_lt h)
  exact he A B ha hb c hc

end Cslib.Communication
