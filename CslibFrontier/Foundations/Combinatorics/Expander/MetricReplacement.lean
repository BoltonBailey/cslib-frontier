/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Contraction
public import CslibFrontier.Foundations.Combinatorics.Expander.MetricPoincare
public import CslibFrontier.Foundations.Combinatorics.Expander.Replacement
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Metric Poincaré bounds for balanced replacement and bounded-fiber contraction

Replace each vertex of a graph by a copy of its label graph. Within each copy, choose a vertex
whose mean squared distance to the others is at most their all-pairs mean. Going through these
representatives compares distances in the replacement graph to the two original bounds
(`Cslib.RotationMap.expect_dist_sq_balancedReplacement`).

For a bounded-fiber contraction `RotationMap.contract`, surjectivity onto `W` gives a section to
compare the pair sums, yielding a factor of at most `|Q|²` uniformly in the target pseudometric
space and graph order (`Cslib.RotationMap.hasPoincareBound_contract`), a bounded-slot variant of
the quotient in [OpenAI2026HamiltonianPermanent, Section 6].

## Main results

* `Cslib.RotationMap.expect_dist_sq_balancedReplacement`: metric Poincaré comparison for the
  balanced replacement product.
* `Cslib.RotationMap.hasPoincareBound_contract`: metric Poincaré comparison for bounded-fiber
  contraction.
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

private theorem dist_sq_le_three_steps {X : Type*} [PseudoMetricSpace X] (x y z t : X) :
    dist x t ^ 2 ≤ 3 * (dist x y ^ 2 + dist y z ^ 2 + dist z t ^ 2) := by
  nlinarith [dist_triangle4 x y z t, dist_nonneg (x := x) (y := t), sq_nonneg (dist x y - dist y z),
    sq_nonneg (dist y z - dist z t), sq_nonneg (dist x y - dist z t)]

private theorem expect_sum_self {D : Type*} [Fintype D] (f : D ⊕ D → ℝ) :
    2 * (𝔼 d, f d) = (𝔼 d, f (.inl d)) + 𝔼 d, f (.inr d) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
  rw [← two_mul, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, add_div]

/-- Squared-distance comparisons with constants `a` and `b` on the outer and inner graphs
give a comparison on the balanced replacement product. The bound holds for the same target
pseudometric space. -/
theorem expect_dist_sq_balancedReplacement {V D E X : Type*} [Fintype V] [Fintype D] [Fintype E]
    [Nonempty V] [Nonempty D] [Nonempty E] [PseudoMetricSpace X]
    (G : RotationMap V D) (H : RotationMap D E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : G.HasPoincareBound X a) (hH : H.HasPoincareBound X b) (f : V × D → X) :
    (𝔼 p, 𝔼 q, dist (f p) (f q) ^ 2) ≤ 36 * (1 + a) * (1 + b) *
      𝔼 p : (V × D) × (E ⊕ E), dist (f p.1) (f ((G.balancedReplacement H).rot p).1) ^ 2 := by
  let inside (u : V) := 𝔼 p : D × E, dist (f (u, p.1)) (f (u, (H.rot p).1)) ^ 2
  let matching := 𝔼 p : V × D, dist (f p) (f (G.rot p)) ^ 2
  choose pick hpick using fun u => exists_le_of_expect_le univ_nonempty (hH fun k => f (u, k))
  let z (u : V) := f (u, pick u)
  have herr : (𝔼 p, dist (f p) (z p.1) ^ 2) ≤ b * 𝔼 u, inside u := by
    rw [Fintype.expect_prod_type, mul_expect]
    exact expect_le_expect fun u _ => by simpa only [z, dist_comm] using (hpick u).2
  have hedge : (𝔼 p : V × D, dist (z p.1) (z (G.rot p).1) ^ 2) ≤
      3 * (2 * (𝔼 p, dist (f p) (z p.1) ^ 2) + matching) := by
    refine (expect_le_expect fun p _ => dist_comm (z p.1) (f p) ▸
      dist_sq_le_three_steps (z p.1) (f p) (f (G.rot p)) (z (G.rot p).1)).trans_eq ?_
    rw [← mul_expect, expect_add_distrib, expect_add_distrib,
      G.expect_comp_rot fun p => dist (f p) (z p.1) ^ 2]
    ring
  have hvar : (𝔼 p, 𝔼 q, dist (f p) (f q) ^ 2) ≤
      3 * (2 * (𝔼 p, dist (f p) (z p.1) ^ 2) + 𝔼 u, 𝔼 v, dist (z u) (z v) ^ 2) := by
    refine (expect_le_expect fun p _ => expect_le_expect fun q _ => dist_comm (z q.1) (f q) ▸
      dist_sq_le_three_steps (f p) (z p.1) (z q.1) (f q)).trans_eq ?_
    simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, Fintype.expect_prod_type]
    ring
  have hsplit : 2 * (𝔼 p : (V × D) × (E ⊕ E),
      dist (f p.1) (f ((G.balancedReplacement H).rot p).1) ^ 2) = (𝔼 u, inside u) + matching := by
    rw [Fintype.expect_prod_type, mul_expect]
    simp only [expect_sum_self, rot_balancedReplacement_inl, rot_balancedReplacement_inr,
      Fintype.expect_const, expect_add_distrib, Fintype.expect_prod_type, inside, matching]
  have hi : 0 ≤ 𝔼 u, inside u := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ matching := expect_nonneg fun _ _ => sq_nonneg _
  nlinarith only [ha, hb, hi, hm, herr, hedge, hvar, hsplit, hG z, mul_nonneg ha hb]

/-! ### Metric Poincaré bounds for bounded-fiber contraction -/

section QuotientPoincare

open Function

variable {V W Q D : Type*}

variable (encode : V → W × Q) (decode : W × Q → Option V) (hinv : IsPartialInv encode decode)
  (G : RotationMap V D)

/-- A quotient with at most `|Q|` slots per vertex increases the squared-distance comparison
constant by at most `|Q|²`. This bound is uniform in the target space and the graph order. -/
theorem hasPoincareBound_contract [Fintype V] [Fintype W] [Nonempty W] [Fintype Q]
    [Fintype D] [Nonempty D] (hs : Surjective fun v => (encode v).1)
    {X : Type*} [PseudoMetricSpace X] {b : ℝ}
    (hb : 0 ≤ b) (hG : G.HasPoincareBound X b) :
    (contract encode decode hinv G).HasPoincareBound X (b * (Fintype.card Q : ℝ) ^ 2) := fun f => by
  classical
  let g (v : V) := f (encode v).1
  have hpair : ∑ p : W × W, dist (f p.1) (f p.2) ^ 2 ≤ ∑ p : V × V, dist (g p.1) (g p.2) ^ 2 :=
    sum_le_sum_of_injOn (Prod.map (surjInv hs) (surjInv hs))
      ((injective_surjInv hs).prodMap (injective_surjInv hs)).injOn (fun _ _ => mem_univ _)
      (fun _ _ => by simp only [g, Prod.map_fst, Prod.map_snd, surjInv_eq hs, le_refl])
      fun _ _ _ => sq_nonneg _
  simp only [← Fintype.card_mul_expect, Fintype.card_prod, ← sq, Nat.cast_pow,
    Fintype.expect_prod_type] at hpair
  let ew := 𝔼 p : W × (Q × D), dist (f p.1) (f ((contract encode decode hinv G).rot p).1) ^ 2
  have hedge := sum_edgeCost_contract encode decode hinv G (fun w w' => dist (f w) (f w') ^ 2)
    fun _ => by simp only [dist_self, zero_pow two_ne_zero]
  simp only [← Fintype.card_mul_expect, Fintype.card_prod, Nat.cast_mul] at hedge
  have hew : 0 ≤ ew := expect_nonneg fun _ _ => sq_nonneg _
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_
    (Nat.cast_pos.2 (Fintype.card_pos (α := D))))
    (pow_pos (Nat.cast_pos.2 (Fintype.card_pos (α := W))) 2)
  exact ((mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_left (hG g) (sq_nonneg _)))
    (Nat.cast_nonneg _)).trans_eq (by linear_combination b * Fintype.card V * hedge.symm)).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (Fintype.card V : ℝ) ≤ Fintype.card W * Fintype.card Q by
        simpa only [Fintype.card_prod, Nat.cast_mul] using
          (Nat.cast_le (α := ℝ)).2 (Fintype.card_le_of_injective _ hinv.injective)) hb)
      (by positivity : (0 : ℝ) ≤ Fintype.card W * (Fintype.card Q * Fintype.card D) * ew)).trans_eq
      (by ring)

end QuotientPoincare

end Cslib.RotationMap
