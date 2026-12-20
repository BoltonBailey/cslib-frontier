/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Greedy covers in terms of the size of the sumset

Pick an uncovered sum and select both endpoints of any representation. Each new
sum has no representation using a previously selected endpoint. This order
condition becomes a tricolored sum-free condition on words with fixed letter
counts. A linear map isolates at least half the target sums from all competing
pair sums. Thus the dimension used by the slice rank bound depends only on the
number of distinct sums in the power.

The estimate in terms of the pair sumset and the variable distinguished part
are original claims. The ambient-dimension cover is due to Ellenberg.

The original result `mixed_pow_le` treats a tricolored sum-free family over two
prime fields. The two linear maps must also avoid collisions between
sums agreeing in one coordinate. The sum of
the products of the row and column sizes over marked cells is at most the square
of the sumset size. Grouping cells by scale therefore allows the two maps to be
chosen with small joint image. This gives a quantitative bound for mixed primes
without a subgroup covering theorem.

The original result `dilation_pow_le` works in any abelian group. For a prime
`p`, compress the kernel of multiplication by `p` and keep the image as labels.
A section need not be additive. Its correction term is determined by the labels,
so the shifted slice bound applies. The binary sums-of-dilates argument of Boris
Bukh then allows the prime estimates to telescope, even for repeated factors.
Tensor powers remove all rounding losses.

## Main results

* `Cslib.GreedySumset.length_bound` bounds ordered triples with a distinguished
  part that may vary with the index.
* `Cslib.GreedySumset.exists_cover` gives a two-sided cover satisfying the finite
  power estimate simultaneously for all powers and admissible dimensions.
* `Cslib.GreedySumset.mixed_pow_le` bounds a tricolored family by a power of
  the pair sumset size over a product of two prime fields. Its exponent inputs
  can be certified by
  `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_of_weight`.
* `Cslib.GreedySumset.dilation_pow_le` bounds the loss in the first part of a
  tricolored family under multiplication by any positive integer.
* `Cslib.GreedySumset.exists_dilation_cover` applies this estimate to two-sided covers.

## References

* [B. Bukh, *Sums of dilates*, proof of Theorem 3][Bukh2007]
* [J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Theorem 1 and
  Question 7][Ellenberg2017Sumsets]
-/

open Finset Matrix
open scoped Pointwise

namespace Cslib.GreedySumset

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Exactly one in every `p ^ k` matrices kills a given nonzero vector. -/
public theorem zero_count [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) (k : ℕ) :
    #{M : Matrix (Fin k) ι (ZMod p) | M *ᵥ v = 0} * p ^ k =
      Fintype.card (Matrix (Fin k) ι (ZMod p)) := by
  have hr : #{M : Fin k → ι → ZMod p | ∀ i, M i ⬝ᵥ v = 0} = #{r | r ⬝ᵥ v = 0} ^ k := by
    rw [← Fintype.card_piFinset_const]
    exact congrArg Finset.card (Finset.ext fun M => by simp [Fintype.mem_piFinset])
  change #{M : Fin k → ι → ZMod p | _} * _ = Fintype.card (Fin k → ι → ZMod p)
  simpa only [funext_iff, mulVec, Pi.zero_apply, hr, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, mul_pow] using congrArg (· ^ k) (card_filter_dotProduct_eq_mul_card hv 0)

variable {k : ℕ}

/-- Bound the scaled cardinality of a finite indexed union from a uniform fiber bound. -/
public theorem card_biUnion_mul_le {α β : Type*} [DecidableEq β]
    (F : Finset α) (g : α → Finset β) (u b : ℕ) (h : ∀ K ∈ F, #(g K) * u ≤ b) :
    #(F.biUnion g) * u ≤ #F * b := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  simpa only [sum_mul, sum_const, smul_eq_mul] using sum_le_sum h

/-- For `1 < p` and `0 < y ≤ x`, choose `k` with `x < p ^ k * y` and `p ^ k * y ≤ p * x`. -/
public theorem round_pow_mul {x y p : ℕ} (hp : 1 < p) (hy : 0 < y) (h : y ≤ x) :
    ∃ k : ℕ, x < p ^ k * y ∧ p ^ k * y ≤ p * x := by
  refine ⟨_, (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_pow_succ_log_self hp (x / y)), ?_⟩
  rw [pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _
    ((Nat.le_div_iff_mul_le hy).mp (Nat.pow_log_le_self p (Nat.div_pos h hy).ne'))

/-- Cyclically rotating a three-term sum in a commutative additive monoid preserves vanishing. -/
public theorem cyclic_sum_fin3_eq_zero {G : Type*} [AddCommMonoid G] (x : Fin 3 → G) (i : Fin 3) :
    x i + x (i + 1) + x (i + 2) = 0 ↔ x 0 + x 1 + x 2 = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rfl
  · change x 1 + x 2 + x 0 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (by ac_rfl))
  · change x 2 + x 0 + x 1 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (by ac_rfl))

/-- If at most half of the choices are bad for each index, a single choice
avoids the bad sets for at least half of the indices. -/
public theorem avoid {α R : Type*} [Fintype α] [Fintype R] [Nonempty R]
    (bad : α → Finset R) (hbad : ∀ i, 2 * #(bad i) ≤ Fintype.card R) :
    ∃ (M : R) (S : Finset α), Fintype.card α ≤ 2 * #S ∧ ∀ i ∈ S, M ∉ bad i := by
  classical
  let B (M : R) := univ.filter fun i => M ∈ bad i
  obtain ⟨M, _, hm⟩ := exists_le_of_sum_le (s := univ) (f := fun M => 2 * #(B M))
    (g := fun _ => Fintype.card α) univ_nonempty (by
      have h := sum_le_sum (s := univ) fun i _ => hbad i
      simp only [B, ← mul_sum, sum_const, card_univ, smul_eq_mul, card_filter] at h ⊢
      rw [sum_comm, mul_comm (Fintype.card R)]
      simpa only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] using h)
  exact ⟨M, (B M)ᶜ, by rw [card_compl]; omega, fun i hi he =>
    mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)⟩

variable {q l : ℕ} [Fact q.Prime] {κ : Type*} [Fintype κ]

private abbrev Maps (p k : ℕ) (ι : Type*) := Matrix (Fin k) ι (ZMod p)

open scoped Classical in
private noncomputable def hit (k : ℕ) (v w : ι → ZMod p) : Finset (Maps p k ι) :=
  univ.filter fun M => M *ᵥ (v - w) = 0

private theorem isolate_fibers {α : Type*} [Fintype α] (z : α → ι → ZMod p)
    (W : α → Finset (ι → ZMod p)) (hk : ∀ i, 2 * #(W i) ≤ p ^ k) :
    ∃ (M : Matrix (Fin k) ι (ZMod p)) (S : Finset α), Fintype.card α ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ w ∈ W i, M *ᵥ w = M *ᵥ z i → w = z i := by
  classical
  let bad (i : α) := ((W i).erase (z i)).biUnion fun w => hit k w (z i)
  have hbad (i : α) : 2 * #(bad i) ≤ Fintype.card (Maps p k ι) := by
    have h : #(bad i) * p ^ k ≤ #((W i).erase (z i)) * Fintype.card (Maps p k ι) :=
      card_biUnion_mul_le _ _ _ _ fun w hw =>
        (zero_count (w - z i) (sub_ne_zero.mpr (mem_erase.mp hw).1) k).le
    have hw := (Nat.mul_le_mul_left 2 (card_le_card (erase_subset (z i) (W i)))).trans (hk i)
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (pow_pos (Fact.out : p.Prime).pos k)
  obtain ⟨M, S, hs, hi⟩ := avoid bad hbad
  refine ⟨M, S, hs, fun i hmem w hw he => by_contra fun hn => hi i hmem ?_⟩
  exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hn, hw⟩,
    mem_filter.mpr ⟨mem_univ _, by rw [mulVec_sub, he, sub_self]⟩⟩

open scoped Classical in
private theorem hit_count (k : ℕ) (v w : ι → ZMod p) :
    #(hit k v w) * p ^ k = Fintype.card (Maps p k ι) * (if v = w then p ^ k else 1) := by
  split_ifs with h
  · subst h
    simp [hit]
  · rw [mul_one]
    exact zero_count _ (sub_ne_zero.mpr h) _

open scoped Classical in
/-- Bound simultaneous collisions of two independent linear maps. An equal coordinate
costs its entire output space. At most one of the two coordinates can be equal. -/
public theorem joint_count (k l : ℕ) (v w : (ι → ZMod p) × (κ → ZMod q)) (h : v ≠ w) :
    #({M ∈ (univ : Finset (Matrix (Fin k) ι (ZMod p))) | M *ᵥ (v.1 - w.1) = 0} ×ˢ
      {M ∈ (univ : Finset (Matrix (Fin l) κ (ZMod q))) | M *ᵥ (v.2 - w.2) = 0}) * (p ^ k * q ^ l) ≤
      Fintype.card (Matrix (Fin k) ι (ZMod p) × Matrix (Fin l) κ (ZMod q)) *
        (1 + (if v.1 = w.1 then p ^ k else 0) + if v.2 = w.2 then q ^ l else 0) := by
  change #(hit k v.1 w.1 ×ˢ hit l v.2 w.2) * (p ^ k * q ^ l) ≤ _
  rw [card_product, mul_mul_mul_comm, hit_count, hit_count, Fintype.card_prod, mul_mul_mul_comm]
  apply Nat.mul_le_mul_left
  split_ifs <;> simp_all
  grind

open scoped Classical in
private theorem joint_bad (k l : ℕ) (W : Finset ((ι → ZMod p) × (κ → ZMod q)))
    (z : (ι → ZMod p) × (κ → ZMod q)) (hv : 8 * #W ≤ p ^ k * q ^ l)
    (hp : 8 * #{w ∈ W | w.2 = z.2} ≤ p ^ k) (hq : 8 * #{w ∈ W | w.1 = z.1} ≤ q ^ l) :
    2 * #((W.erase z).biUnion fun w => hit k w.1 z.1 ×ˢ hit l w.2 z.2) ≤
      Fintype.card (Maps p k ι × Maps q l κ) := by
  -- Collisions cost 1/(PQ) off both axes, 1/Q in a row and 1/P in a column.
  let C (v : (ι → ZMod p) × (κ → ZMod q)) :=
    1 + (if v.1 = z.1 then p ^ k else 0) + if v.2 = z.2 then q ^ l else 0
  have hc : 2 * ∑ v ∈ W, C v ≤ p ^ k * q ^ l := by
    simp only [C, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    linarith only [hv, Nat.mul_le_mul_right (q ^ l) hp, Nat.mul_le_mul_right (p ^ k) hq]
  have hbu : #((W.erase z).biUnion fun w => hit k w.1 z.1 ×ˢ hit l w.2 z.2) * (p ^ k * q ^ l) ≤
      Fintype.card (Maps p k ι × Maps q l κ) * ∑ v ∈ W, C v := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul, mul_sum]
    exact (sum_le_sum fun v hv => joint_count k l v z (mem_erase.mp hv).1).trans
      (sum_le_sum_of_subset (erase_subset _ _))
  exact Nat.le_of_mul_le_mul_right
    (by linarith only [hbu, Nat.mul_le_mul_left (Fintype.card (Maps p k ι × Maps q l κ)) hc])
    (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k) (pow_pos (Fact.out : q.Prime).pos l))

open Combinatorics.SliceRankMethod

-- Both ambient bounds apply to the same surviving indices.
private theorem mixed_rank {J : Type*} [Fintype J]
    (x y z : J → (Fin k → ZMod p) × (Fin l → ZMod q))
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u) :
    Fintype.card J ≤ 3 * min (lowDegMonomialCount p k * q ^ l)
      (lowDegMonomialCount q l * p ^ k) := by
  let e := (Fintype.equivFin J).symm
  have h (i j u) := hd (e i) (e j) (e u)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    e.injective.eq_iff] at h
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min <;> rw [← mul_assoc]
  · simpa [Fintype.card_fun, ZMod.card] using card_tricoloredSumFree_prod_le_lowDeg p
      (fun i => (x (e i)).1) (fun i => (y (e i)).1) (fun i => (z (e i)).1)
      (fun i => (x (e i)).2) (fun i => (y (e i)).2) (fun i => (z (e i)).2) h
  · simpa [Fintype.card_fun, ZMod.card] using card_tricoloredSumFree_prod_le_lowDeg q
      (fun i => (x (e i)).2) (fun i => (y (e i)).2) (fun i => (z (e i)).2)
      (fun i => (x (e i)).1) (fun i => (y (e i)).1) (fun i => (z (e i)).1)
      (fun i j u => and_comm.trans (h i j u))

open scoped Classical in
private theorem mixed_compress {J : Type*} [Fintype J]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u)
    (hv : 8 * #W ≤ p ^ k * q ^ l)
    (h : ∀ i, 8 * #{w ∈ W | w.2 = (-z i).2} ≤ p ^ k ∧
      8 * #{w ∈ W | w.1 = (-z i).1} ≤ q ^ l) :
    Fintype.card J ≤ 6 * min (lowDegMonomialCount p k * q ^ l)
      (lowDegMonomialCount q l * p ^ k) := by
  let bad (i : J) := (W.erase (-z i)).biUnion fun w =>
    hit k w.1 (-z i).1 ×ˢ hit l w.2 (-z i).2
  obtain ⟨⟨P, Q⟩, S, hs, hi⟩ := avoid bad fun i => joint_bad k l W _ hv (h i).1 (h i).2
  let F (a : (ι → ZMod p) × (κ → ZMod q)) := (P *ᵥ a.1, Q *ᵥ a.2)
  have hu : ∀ i j u : S, F (x i) + F (y j) + F (z u) = 0 ↔ i = j ∧ j = u := by
    intro i j u
    rw [← Subtype.val_inj, ← Subtype.val_inj, ← hd]
    refine ⟨fun he => add_eq_zero_iff_eq_neg.mpr (by_contra fun hn => hi _ u.property ?_),
      fun he => by simpa [F, mulVec_add] using congrArg F he⟩
    refine mem_biUnion.mpr ⟨_, mem_erase.mpr ⟨hn, hW i j⟩, ?_⟩
    simpa [hit, Prod.ext_iff, F, sub_eq_add_neg, mulVec_add] using he
  have ht := mixed_rank (fun i : S => F (x i)) (fun i : S => F (y i)) (fun i : S => F (z i)) hu
  rw [Fintype.card_coe] at ht
  omega

-- A marked cell is determined by any point in its column and any
-- point in its row. Thus the corresponding rectangles are disjoint.
private theorem grid_mass {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I]
    (W : Finset (A × B)) (τ : I → A × B) (hinj : Function.Injective τ) :
    (∑ i, #{w ∈ W | w.2 = (τ i).2} * #{w ∈ W | w.1 = (τ i).1}) ≤ #W ^ 2 := by
  let R (i : I) := {w ∈ W | w.2 = (τ i).2} ×ˢ {w ∈ W | w.1 = (τ i).1}
  have h : #(univ.sigma R) ≤ #(W ×ˢ W) := by
    refine card_le_card_of_injOn (fun u => u.2) ?_ ?_
    · rintro ⟨i, x, y⟩ hu
      simp only [R, mem_coe, mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hu ⊢
      exact ⟨hu.1.1, hu.2.1⟩
    · rintro ⟨i, u⟩ hi ⟨j, v⟩ hj (rfl : u = v)
      simp only [R, mem_coe, mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hi hj
      exact Sigma.ext (hinj (Prod.ext (hi.2.2.symm.trans hj.2.2) (hi.1.2.symm.trans hj.1.2)))
        (heq_of_eq rfl)
  simpa only [card_sigma, R, card_product, sq] using h

-- Discard cells with unusually large rectangles, then take a largest
-- class of cells by binary column scale.
private theorem grid_bucket {I : Type*} [Fintype I] [Nonempty I] (M : ℕ)
    (u v : I → ℕ) (hu : ∀ i, 0 < u i) (hm : ∀ i, u i ≤ M)
    (h : (∑ i, u i * v i) ≤ M ^ 2) :
    ∃ (S : Finset I) (a : ℕ), Fintype.card I ≤ 2 * (Nat.log 2 M + 1) * #S ∧
      0 < a ∧ a ≤ M ∧ ∀ i ∈ S, u i ≤ 2 * a ∧ v i * (Fintype.card I * a) ≤ 2 * M ^ 2 := by
  classical
  let n := Fintype.card I
  let P (i : I) := n * (u i * v i) ≤ 2 * M ^ 2
  let T := univ.filter P
  have hT : n ≤ 2 * #T := by
    have hM : 0 < M := (hu (Classical.arbitrary I)).trans_le (hm _)
    have hsum := sum_le_sum (s := univ) fun i _ =>
      show 2 * M ^ 2 ≤ (if P i then 2 * M ^ 2 else 0) + n * (u i * v i) by
        unfold P
        split <;> omega
    simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← sum_filter, ← mul_sum] at hsum
    exact Nat.le_of_mul_le_mul_right (by linarith only [hsum, Nat.mul_le_mul_left n h])
      (Nat.pow_pos (n := 2) hM)
  let f i := Nat.log 2 (u i)
  let U b := T.filter fun i => f i = b
  have ht : T.Nonempty := card_pos.mp (by have := Fintype.card_pos (α := I); omega)
  obtain ⟨b, hb, hmax⟩ := (T.image f).exists_max_image (fun b => #(U b)) (ht.image f)
  have hU := T.card_le_mul_card_image (f := f) #(U b) hmax
  have hsize : #(T.image f) ≤ Nat.log 2 M + 1 :=
    (card_le_card (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hm i))))).trans_eq (card_range _)
  refine ⟨U b, 2 ^ b,
    hT.trans (Nat.mul_le_mul_left 2 (hU.trans
      ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ hsize))) |>.trans_eq (mul_assoc ..).symm),
    by positivity, ?_, fun i hi => ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact (Nat.pow_log_le_self 2 (hu i).ne').trans (hm i)
  · obtain ⟨hit, rfl⟩ := mem_filter.mp hi
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u i)
    rw [pow_succ'] at hx
    have hlo : 2 ^ f i ≤ u i := Nat.pow_log_le_self 2 (hu i).ne'
    have hmem : n * (u i * v i) ≤ 2 * M ^ 2 := (mem_filter.mp hit).2
    exact ⟨hx.le, by linarith only [hmem, Nat.mul_le_mul_left n (Nat.mul_le_mul_right (v i) hlo)]⟩

private theorem grid_scale (n M a p q : ℕ) (hn : 0 < n) (hm : n ≤ M) (ha : 0 < a)
    (ha' : a ≤ M) (hp : 1 < p) (hq : 1 < q) :
    ∃ k l : ℕ, n * (p ^ k * q ^ l) ≤ 256 * p * q * M ^ 2 ∧ 8 * M ≤ p ^ k * q ^ l ∧
      16 * a ≤ p ^ k ∧ 16 * M ^ 2 ≤ q ^ l * (n * a) := by
  obtain ⟨k, h₁, hk⟩ := round_pow_mul (x := 16 * a) hp one_pos (by omega)
  obtain ⟨l, h₂, hl⟩ := round_pow_mul (x := 16 * M ^ 2) hq (Nat.mul_pos hn ha)
    (((Nat.mul_le_mul hm ha').trans_eq (sq M).symm).trans
      (Nat.le_mul_of_pos_left (M ^ 2) (by decide : 0 < 16)))
  rw [mul_one] at h₁ hk
  refine ⟨k, l,
    Nat.le_of_mul_le_mul_right (by linarith only [Nat.mul_le_mul hk hl]) ha,
    Nat.le_of_mul_le_mul_right (calc
      8 * M * (n * a) = 8 * a * (n * M) := by ring
      _ ≤ 16 * a * (16 * M ^ 2) := Nat.mul_le_mul (by omega)
        (((Nat.mul_le_mul_right M hm).trans_eq (sq M).symm).trans
          (Nat.le_mul_of_pos_left (M ^ 2) (by decide : 0 < 16)))
      _ ≤ p ^ k * (q ^ l * (n * a)) := Nat.mul_le_mul h₁.le h₂.le
      _ = p ^ k * q ^ l * (n * a) := (mul_assoc _ _ _).symm) (Nat.mul_pos hn ha),
    h₁.le, h₂.le⟩

open scoped Classical in
private theorem grid {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I] [Nonempty I]
    (W : Finset (A × B)) (τ : I → A × B) (hinj : Function.Injective τ)
    (hmem : ∀ i, τ i ∈ W) (p q : ℕ) (hp : 1 < p) (hq : 1 < q) :
    ∃ (S : Finset I) (k l : ℕ), Fintype.card I ≤ 2 * (Nat.log 2 #W + 1) * #S ∧
      Fintype.card I * (p ^ k * q ^ l) ≤ 256 * p * q * #W ^ 2 ∧ 8 * #W ≤ p ^ k * q ^ l ∧
      ∀ i ∈ S, 8 * #{w ∈ W | w.2 = (τ i).2} ≤ p ^ k ∧
        8 * #{w ∈ W | w.1 = (τ i).1} ≤ q ^ l := by
  let u i := #{w ∈ W | w.2 = (τ i).2}
  let v i := #{w ∈ W | w.1 = (τ i).1}
  have hm : Fintype.card I ≤ #W :=
    card_univ.symm.trans_le (card_le_card_of_injOn τ (fun i _ => hmem i) hinj.injOn)
  obtain ⟨S, a, hs, ha, ha', hu⟩ := grid_bucket #W u v
    (fun i => card_pos.mpr ⟨τ i, mem_filter.mpr ⟨hmem i, rfl⟩⟩)
    (fun i => card_filter_le _ _) (grid_mass W τ hinj)
  obtain ⟨k, l, ht, hw, hk, hl⟩ := grid_scale (Fintype.card I) #W a p q
    Fintype.card_pos hm ha ha' hp hq
  refine ⟨S, k, l, hs, ht, hw, fun i hi => ?_⟩
  obtain ⟨h₁, h₂⟩ := hu i hi
  dsimp only [u, v] at h₁ h₂
  exact ⟨by omega, Nat.le_of_mul_le_mul_right (by linarith only [h₂, hl])
    (Nat.mul_pos (Fintype.card_pos (α := I)) ha)⟩

omit [Fintype ι] [Fintype κ] in
/-- A bound in terms of the pair sumset alone for tricolored sum-free families over
two prime fields. The dimensions of the two compressed factors are chosen jointly.
The primes need not be distinct. -/
private theorem mixed_bound {J : Type*} [Fintype J] [Finite ι] [Finite κ]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u) :
    ∃ k l : ℕ, Fintype.card J * (p ^ k * q ^ l) ≤ 256 * p * q * #W ^ 2 ∧
      Fintype.card J ≤ 12 * (Nat.log 2 #W + 1) *
        min (lowDegMonomialCount p k * q ^ l) (lowDegMonomialCount q l * p ^ k) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty J with he | he
  · exact ⟨0, 0, by simp, by simp⟩
  have hinj : Function.Injective (fun i => -z i) := fun i j e =>
    ((hd i i j).mp (by rw [← neg_injective e]; exact (hd i i i).mpr ⟨rfl, rfl⟩)).2
  have hmem (i : J) : -z i ∈ W :=
    add_eq_zero_iff_eq_neg.mp ((hd i i i).mpr ⟨rfl, rfl⟩) ▸ hW i i
  obtain ⟨S, k, l, hs, hsize, hv, h⟩ := grid W _ hinj hmem p q
    (Fact.out : p.Prime).one_lt (Fact.out : q.Prime).one_lt
  have ht := mixed_compress (fun i : S => x i) (fun i : S => y i) (fun i : S => z i)
    W (fun i j => hW i j) (by intro i j u; rw [hd, Subtype.val_inj, Subtype.val_inj])
    hv (fun i => h _ i.property)
  rw [Fintype.card_coe] at ht
  exact ⟨k, l, hsize,
    hs.trans (by linarith only [Nat.mul_le_mul_left (2 * (Nat.log 2 #W + 1)) ht])⟩

-- Tensor powers remove a polynomial loss. Taking t = (v+1)sd makes a
-- strict gap grow at least as fast as (2^s)^d relative to v^t.
/-- A polynomial factor in the length of a tensor power disappears in the base inequality. -/
public theorem remove_loss {u v C d : ℕ}
    (h : ∀ t : ℕ, u ^ t ≤ (C * (t + 1)) ^ d * v ^ t) : u ≤ v := by
  by_cases hd : d = 0
  · simpa [hd] using h 1
  by_contra! hu
  have hv : v ≠ 0 := fun h0 => hu.not_ge (by simpa [h0] using h 1)
  have grow (n : ℕ) : (v + n + 1) * v ^ n ≤ u ^ (n + 1) := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ v, pow_succ u (n + 1), mul_left_comm, ← mul_assoc]
      exact le_trans (by nlinarith only [Nat.zero_le n, Nat.zero_le (v ^ n)])
        (Nat.mul_le_mul ih (show v + 1 ≤ u from hu))
  have h₂ : 2 * v ^ (v + 1) ≤ u ^ (v + 1) := by
    rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right (v ^ v) (by omega)).trans (grow v)
  let m := C * ((v + 1) * d + 1)
  set a := 3 * m + 1 with ha'
  have hs : C * ((v + 1) * ((a + a) * d) + 1) < 2 ^ (a + a) := by
    have hmul : (v + 1) * ((a + a) * d) + 1 ≤ ((v + 1) * d + 1) * (a + a + 1) := by
      rw [mul_comm (a + a) d, ← mul_assoc, mul_add ((v + 1) * d + 1), add_mul ((v + 1) * d) 1,
        mul_one, one_mul]
      omega
    calc
      _ ≤ m * (a + a + 1) := (Nat.mul_le_mul_left C hmul).trans_eq (mul_assoc C _ _).symm
      _ < a * a := by nlinarith only [ha']
      _ ≤ 2 ^ (a + a) :=
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans_eq (pow_add 2 a a).symm
  have H : (2 * v ^ (v + 1)) ^ ((a + a) * d) ≤
      (C * ((v + 1) * ((a + a) * d) + 1)) ^ d * v ^ ((v + 1) * ((a + a) * d)) :=
    (Nat.pow_le_pow_left h₂ _).trans ((pow_mul u _ _).symm ▸ h _)
  rw [mul_pow, ← pow_mul v, pow_mul 2] at H
  exact (Nat.pow_lt_pow_left hs hd).not_ge
    (Nat.le_of_mul_le_mul_right H (Nat.pow_pos (Nat.pos_of_ne_zero hv)))

-- Multiply the two slice-rank bounds with the complementary weights.
private theorem rank_trade {P Q X Y a b d : ℕ}
    (hx : X ^ (a + d) ≤ P ^ a) (hy : Y ^ (b + d) ≤ Q ^ b) :
    min (X * Q) (Y * P) ^ (a + b + d + d) ≤ (P * Q) ^ (a + b + d) := by
  rw [show a + b + d + d = a + d + (b + d) by omega, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) _)
    (Nat.pow_le_pow_left (min_le_right _ _) _)).trans ?_
  rw [mul_pow, mul_pow]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)).trans
    (by simp only [mul_pow, pow_add]; exact le_of_eq (by ring))

private theorem eliminate_volume {n P Q X Y A B M r d : ℕ}
    (hv : n * (P * Q) ≤ B * M ^ 2) (hn : n ≤ A * min (X * Q) (Y * P))
    (hr : min (X * Q) (Y * P) ^ (r + d) ≤ (P * Q) ^ r) (hb : 0 < B) :
    n ^ (2 * r + d) ≤ (A * B) ^ (r + d) * (M ^ (2 * r)) := by
  calc
    _ = n ^ (r + d) * n ^ r := by rw [← pow_add]; ring_nf
    _ ≤ (A * min (X * Q) (Y * P)) ^ (r + d) * n ^ r := by gcongr
    _ = A ^ (r + d) * (min (X * Q) (Y * P) ^ (r + d) * n ^ r) := by rw [mul_pow, mul_assoc]
    _ ≤ A ^ (r + d) * ((P * Q) ^ r * n ^ r) := by gcongr
    _ = A ^ (r + d) * (n * (P * Q)) ^ r := by rw [← mul_pow, mul_comm n]
    _ ≤ A ^ (r + d) * (B * M ^ 2) ^ r := by gcongr
    _ = A ^ (r + d) * B ^ r * M ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ _ := by rw [mul_pow]; gcongr; omega

-- One coordinate per nonzero test suffices, even for an infinite coordinate type.
private theorem test_coords {I J A : Type*} [Finite J] [Zero A] (f : J → I → A) :
    ∃ S : Finset I, ∀ j, (∀ i : S, f j i = 0) → f j = 0 := by
  classical
  let _ := Fintype.ofFinite J
  choose g hg using fun j : {j // f j ≠ 0} => Function.ne_iff.mp j.property
  exact ⟨univ.image g, fun j hj => by_contra fun he =>
    hg ⟨j, he⟩ (hj ⟨_, mem_image_of_mem g (mem_univ ⟨j, he⟩)⟩)⟩

omit [Fintype ι] [Fintype κ] in
/-- Original result. Transfer any pair of rational monomial-count savings to a power saving in
the size of the pair sumset. There is no multiplicative constant or dependence on
the ambient dimensions. For instance, over binary and ternary vector spaces the
weights 1/2 and 3/5 certify `a = b = 12` and `d = 1`, giving `m ^ 51 ≤ #W ^ 50`. -/
public theorem mixed_pow_le {J : Type*} [Fintype J]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u)
    {a b d : ℕ}
    (hp : ∀ k, lowDegMonomialCount p k ^ (a + d) ≤ (p ^ k) ^ a)
    (hq : ∀ l, lowDegMonomialCount q l ^ (b + d) ≤ (q ^ l) ^ b) :
    Fintype.card J ^ (2 * (a + b + d) + d) ≤ #W ^ (2 * (a + b + d)) := by
  classical
  let test (j : J × J × J) := x j.1 + y j.2.1 + z j.2.2
  obtain ⟨S, hs⟩ := test_coords fun j => (test j).1
  obtain ⟨T, ht⟩ := test_coords fun j => (test j).2
  let B := 256 * p * q
  refine remove_loss (C := 12 * (#W + 1) * B) (d := a + b + d + d) fun t => ?_
  let lift (f : Fin t → (ι → ZMod p) × (κ → ZMod q)) :=
    (fun i : Fin t × S => (f i.1).1 i.2, fun i : Fin t × T => (f i.1).2 i.2)
  let V := univ.image fun g : Fin t → W => lift fun i => (g i).val
  have hv : #V ≤ #W ^ t := card_image_le.trans (by simp)
  obtain ⟨k, l, hsize, hn⟩ := mixed_bound (fun u : Fin t → J => lift (x ∘ u))
    (fun u => lift (y ∘ u)) (fun u => lift (z ∘ u)) V
    (fun u v => mem_image.mpr ⟨fun i => ⟨_, hW (u i) (v i)⟩, mem_univ _, rfl⟩) (fun u v w => by
      refine ⟨fun he => ?_, ?_⟩
      · have e (i : Fin t) := (hd (u i) (v i) (w i)).mp (Prod.ext
          (hs (u i, v i, w i) fun j => congrFun (congrArg Prod.fst he) (i, j))
          (ht (u i, v i, w i) fun j => congrFun (congrArg Prod.snd he) (i, j)))
        exact ⟨funext fun i => (e i).1, funext fun i => (e i).2⟩
      · rintro ⟨rfl, rfl⟩
        have e (i : Fin t) := (hd (u i) (u i) (u i)).mpr ⟨rfl, rfl⟩
        exact Prod.ext (funext fun i => congrFun (congrArg Prod.fst (e i.1)) i.2)
          (funext fun i => congrFun (congrArg Prod.snd (e i.1)) i.2))
  have hb : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Fact.out : p.Prime).pos)
    (Fact.out : q.Prime).pos
  have h := eliminate_volume hsize hn (rank_trade (hp k) (hq l)) hb
  rw [Fintype.card_fun, Fintype.card_fin, pow_right_comm _ t] at h
  have hlog : Nat.log 2 #V ≤ #W * t := by
    rw [← Nat.log_pow (by decide : 1 < 2) (#W * t), pow_mul]
    exact Nat.log_mono_right (hv.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  rw [pow_right_comm #W]
  refine h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left hv _))
  change 12 * (Nat.log 2 #V + 1) * B ≤ 12 * (#W + 1) * B * (t + 1)
  nlinarith

section Torsion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

-- Recover the first input by subtracting the second output after scaling.
-- The representative is fixed, so this also recovers the second input.
private theorem image_product {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (t : ℕ) :
    #(X.image (fun x => t • x)) * #Y ≤ #(X + Y) * #(Y.image (fun x => t • x)) := by
  choose! r hr he using fun a ha => mem_image.mp (show a ∈ X.image (fun x => t • x) from ha)
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (fun a => (r a.1 + a.2, t • a.2)) ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact mem_product.mpr ⟨add_mem_add (hr a ha) hb, mem_image_of_mem _ hb⟩
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have e := congrArg (t • ·) h₁
    rw [smul_add, smul_add, he a (mem_product.mp ha).1, he c (mem_product.mp hc).1, h₂] at e
    obtain rfl := add_right_cancel e
    exact Prod.ext rfl (add_left_cancel h₁)

-- Applying the image inequality at t to X and p·X controls the drop from
-- t·X to (tp)·X without asserting small doubling for t·X.
private theorem telescope {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G)
    {K N L : ℕ} (hk : 2 ≤ K) (hn : 0 < N)
    (h : ∀ p b : ℕ, p.Prime → p ∣ N → p < 2 ^ b →
      #(X + X.image (fun x => p • x)) ≤ K ^ (L * b) * #(X.image (fun x => p • x))) :
    #X ≤ K ^ (2 * L * Nat.log 2 N) * #(X.image (fun x => N • x)) := by
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp
  let D (t : ℕ) := X.image (fun x => t • x)
  have aux (n : ℕ) (hn' : 0 < n) (hd : n ∣ N) :
      #X ≤ K ^ (2 * L * Nat.log 2 n) * #(D n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · simp [D, h1]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      let t := n / p
      have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hn' hpn) hp.pos
      have htp : t * p = n := mul_comm p t ▸ Nat.mul_div_cancel' hpn
      have hp' : p < 2 ^ (2 * Nat.log 2 p) :=
        (Nat.lt_pow_succ_log_self (by decide) p).trans_le
          (Nat.pow_le_pow_right (by decide)
            (by have := Nat.log_pos (by decide : 1 < 2) hp.two_le; omega))
      have hstep : #(D t) ≤ K ^ (L * (2 * Nat.log 2 p)) * #(D n) := by
        have hi := image_product X (D p) t
        have he : (D p).image (fun x => t • x) = D n := by
          simp only [D, image_image, Function.comp_def, ← mul_smul, htp]
        rw [he] at hi
        refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr (hx.image (fun x => p • x)))
        rw [mul_right_comm]
        exact hi.trans (Nat.mul_le_mul_right _ (h p _ hp (dvd_trans hpn hd) hp'))
      have hlog : Nat.log 2 t + Nat.log 2 p ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by decide) (by
          rw [pow_add, ← htp]
          exact Nat.mul_le_mul (Nat.pow_log_le_self _ ht.ne') (Nat.pow_log_le_self _ hp.ne_zero))
      refine (ih t (Nat.div_lt_self hn' hp.one_lt) ht (dvd_trans ⟨p, htp.symm⟩ hd)).trans
        ((Nat.mul_le_mul_left _ hstep).trans ?_)
      rw [← mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
        (by simpa only [mul_add, ← mul_assoc, mul_comm L 2] using Nat.mul_le_mul_left (2 * L) hlog))
  exact aux N hn (dvd_refl _)

-- Only the kernel of multiplication by p is a vector space. A choice
-- of representatives contributes a correction determined by two labels.
private theorem section_coords.{u} {G : Type u} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (W : Finset G) :
    ∃ (I : Type u) (_ : Fintype I) (f : G → I → ZMod p) (c : G → G → I → ZMod p),
      (∀ x y, f (x + y) = f x + f y + c (p • x) (p • y)) ∧
      ∀ x ∈ W, ∀ y ∈ W, p • x = p • y → f x = f y → x = y := by
  classical
  let H : AddSubgroup G := (nsmulAddMonoidHom (α := G) p).ker
  let m : Module (ZMod p) H := AddCommGroup.zmodModule fun x => Subtype.ext x.property
  let e := (@Module.Basis.ofVectorSpace (ZMod p) H _ _ m).repr.toAddEquiv
  let s := Function.invFun (fun x : G => p • x)
  have hs (x : G) : p • s (p • x) = p • x := Function.invFun_eq (f := fun y : G => p • y) ⟨x, rfl⟩
  let r (x : G) : H :=
    ⟨x - s (p • x), by change p • (x - s (p • x)) = 0; rw [smul_sub, hs, sub_self]⟩
  obtain ⟨S, hS⟩ := test_coords (fun j : W × W => fun i => e (r j.1) i - e (r j.2) i)
  refine ⟨↥S, inferInstance, fun x i => e (r x) i, fun u v i => e (r (s u + s v)) i, ?_, ?_⟩
  · intro x y
    have h : r (x + y) = r x + r y + r (s (p • x) + s (p • y)) := Subtype.ext (by
      change x + y - s (p • (x + y)) = (x - s (p • x)) + (y - s (p • y)) +
        (s (p • x) + s (p • y) - s (p • (s (p • x) + s (p • y))))
      rw [smul_add, smul_add, hs, hs]
      abel)
    exact funext fun i => by simp [h]
  · intro x hx y hy hxy he
    have eq := hS (⟨x, hx⟩, ⟨y, hy⟩) fun i => sub_eq_zero.mpr (congrFun he i)
    have h := congrArg Subtype.val
      (e.injective (Finsupp.ext fun i => sub_eq_zero.mp (congrFun eq i)))
    simpa only [r, hxy, sub_left_inj] using h

-- For each target only competitors with the same quotient label can collide.
private theorem compress_kernel {J : Type*} [Fintype J] [Nonempty J]
    (x y t : J → G) (W : Finset G) (hw : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j = t u ↔ i = j ∧ j = u)
    (hk : ∀ i, 2 * #{w ∈ W | p • w = p • t i} ≤ p ^ k) :
    Fintype.card J ≤ 6 * lowDegMonomialCount p k * #(W.image (fun w => p • w)) := by
  classical
  obtain ⟨I, inst, f, c, hf, hi⟩ := section_coords p W
  let L := W.image (fun w => p • w)
  obtain ⟨M, S, hs, hm⟩ := isolate_fibers (f ∘ t) (fun i => {w ∈ W | p • w = p • t i}.image f)
    (fun i => (Nat.mul_le_mul_left 2 card_image_le).trans (hk i))
  let e := S.equivFin.symm
  let j₀ := Classical.arbitrary J
  let label (i j : J) : L := ⟨_, mem_image_of_mem _ (hw i j)⟩
  let X (a : L) := a.val - p • y j₀
  let Y (a : L) := a.val - p • x j₀
  have hx (i : J) : X (label i j₀) = p • x i := by simp [X, label, smul_add]
  have hy (i : J) : Y (label j₀ i) = p • y i := by simp [Y, label, smul_add]
  have ht (i : J) : (label i i).val = p • t i := congrArg (p • ·) ((hd i i i).mpr ⟨rfl, rfl⟩)
  have h := card_tricoloredSumFree_shift_le_lowDeg p
    (fun i => M *ᵥ f (x (e i))) (fun i => M *ᵥ f (y (e i))) (fun i => -(M *ᵥ f (t (e i))))
    (fun i => label (e i) j₀) (fun i => label j₀ (e i)) (fun i => label (e i) (e i))
    (fun a b d => X a + Y b = d.val) (fun a b _ => M *ᵥ c (X a) (Y b)) (by
      intro i j u
      rw [hx, hy, ht, add_right_comm, add_neg_eq_zero, ← mulVec_add, ← mulVec_add, ← hf,
        ← smul_add]
      have hiff := hd (e i) (e j) (e u)
      simp only [Subtype.val_inj, e.injective.eq_iff] at hiff
      rw [← hiff]
      refine ⟨fun ⟨h₁, h₂⟩ => hi _ (hw _ _) _
        ((hd (e u) (e u) (e u)).mpr ⟨rfl, rfl⟩ ▸ hw _ _) h₂
        (hm _ (e u).property _ (mem_image_of_mem f (mem_filter.mpr ⟨hw _ _, h₂⟩)) h₁),
        fun he => by rw [he]; exact ⟨rfl, rfl⟩⟩)
  rw [Fintype.card_coe] at h
  change Fintype.card J ≤ 6 * lowDegMonomialCount p k * #L
  linarith only [h, hs]

-- Comparing the image volume to the slice bound cancels both m and R.
-- The slack K ≥ 12p absorbs the rank constant and the final rounding to a
-- power of p. It disappears in the tensor argument.
private theorem kernel_size {m R K b : ℕ} (hm : 0 < m) (hK : 12 * p ≤ K)
    (hb : p ≤ 2 ^ b) (hmr : m ≤ p ^ k * R)
    (hv : p ^ k * R ≤ p * (2 * K ^ 4 * m))
    (hd : m ≤ 6 * lowDegMonomialCount p k * (K ^ 4 * R)) :
    m ≤ K ^ (126 * b) * R := by
  have h : 20 ^ k ≤ K ^ 9 * 19 ^ k := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ ≤ 6 * (20 ^ k * lowDegMonomialCount p k) * (K ^ 4 * R) := by
        simpa only [mul_left_comm, mul_assoc, mul_comm] using Nat.mul_le_mul_left (20 ^ k) hd
      _ ≤ 6 * (19 * p) ^ k * (K ^ 4 * R) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lowDegMonomialCount_pow_le_all_prime p k))
      _ = (6 * 19 ^ k * K ^ 4) * (p ^ k * R) := by rw [mul_pow]; ring
      _ ≤ (6 * 19 ^ k * K ^ 4) * (p * (2 * K ^ 4 * m)) := by gcongr
      _ = 12 * p * (K ^ 8 * 19 ^ k * m) := by ring
      _ ≤ K * (K ^ 8 * 19 ^ k * m) := by gcongr
      _ = _ := by ring
  have hh : 2 ^ k ≤ K ^ 126 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (19 ^ k) ^ 14)
    calc
      _ = (2 * 19 ^ 14) ^ k := by rw [mul_pow, pow_right_comm 19]
      _ ≤ (20 ^ 14) ^ k := Nat.pow_le_pow_left (by decide) _
      _ = (20 ^ k) ^ 14 := pow_right_comm _ _ _
      _ ≤ (K ^ 9 * 19 ^ k) ^ 14 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  refine hmr.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans ?_))
  rw [pow_right_comm, pow_mul]
  exact Nat.pow_le_pow_left hh _

-- A maximum fiber and the label count are both controlled by the triple sumset.
private theorem prime_step {J : Type*} [Fintype J] [Nonempty J]
    (x y t : J → G) (X Y : Finset G) (hw : ∀ i j, x i + y j ∈ X + Y)
    (hd : ∀ i j u, x i + y j = t u ↔ i = j ∧ j = u)
    (hx : #X = Fintype.card J) {K b : ℕ} (hK : 12 * p ≤ K) (hb : p ≤ 2 ^ b)
    (hs : #(X + Y + X) ≤ K ^ 4 * #X) :
    #X ≤ K ^ (126 * b) * #(X.image (fun w => p • w)) := by
  let W := X + Y
  let R := #(X.image (fun w => p • w))
  have hm : 0 < #X := hx.symm ▸ Fintype.card_pos
  have hr : 0 < R := card_pos.mpr ((card_pos.mp hm).image _)
  have hK' : 0 < K := (Nat.mul_pos (by decide) (Fact.out : p.Prime).pos).trans_le hK
  have ha : #X ≤ 2 * K ^ 4 * #X := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨k, hl, hk⟩ := round_pow_mul (Fact.out : p.Prime).one_lt hr (card_image_le.trans ha)
  refine kernel_size hm hK hb (ha.trans hl.le) hk ?_
  have hL : #(W.image (fun w => p • w)) ≤ K ^ 4 * R :=
    Nat.le_of_mul_le_mul_right
      (by rw [mul_right_comm]; exact (image_product W X p).trans (Nat.mul_le_mul_right _ hs)) hm
  rw [hx]
  refine (compress_kernel (p := p) (k := k) x y t W hw hd fun i => ?_).trans
    (Nat.mul_le_mul_left _ hL)
  let F := {w ∈ W | p • w = p • t i}
  have hf : #(F.image (fun w => p • w)) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
  have hsub : X + F ⊆ W + X := by rw [add_comm]; exact add_subset_add (filter_subset _ _) le_rfl
  have h := (image_product X F p).trans (Nat.mul_le_mul ((card_le_card hsub).trans hs) hf)
  exact Nat.le_of_mul_le_mul_right (by linarith only [Nat.mul_le_mul_left 2 h, hl]) hr

variable {X Y : Finset G} {K : ℕ}
private theorem sum_diff_card (hne : X.Nonempty) (he : #X = #Y) (hk : #(X + Y) ≤ K * #X)
    (m n : ℕ) : #(m • X - n • X) ≤ K ^ (m + n) * #X := by
  have hy : Y.Nonempty := card_pos.mp (he ▸ card_pos.mpr hne)
  have h : (#(Y + X) / #Y : ℚ≥0) ≤ K := by
    rw [div_le_iff₀ (by positivity), add_comm, ← he]
    exact_mod_cast hk
  rw [he]
  exact_mod_cast (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hy X m n).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h (m + n)) (by positivity))

private theorem triple_sum (hne : X.Nonempty) (he : #X = #Y) (hk : #(X + Y) ≤ K * #X) :
    #(X + Y + X) ≤ K ^ 4 * #X := by
  have h := sum_diff_card hne he hk 1 2
  rw [one_smul, two_smul] at h
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hne)
  rw [add_right_comm]
  exact (ruzsa_triangle_inequality_add_sub_add (X + X) X Y).trans
    ((Nat.mul_le_mul h hk).trans_eq (by ring))

private theorem cover_difference (hne : X.Nonempty) (he : #X = #Y) (hk : #(X + Y) ≤ K * #X) :
    ∃ C : Finset G, #C ≤ K ^ 5 ∧ (X - X) + (X - X) ⊆ C + (X - X) := by
  have h := sum_diff_card hne he hk 3 2
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_smul, one_smul, two_smul] at h
  have h' : #((X - X) + (X - X) + X) ≤ K ^ 5 * #X := by
    rwa [sub_add_sub_comm, sub_add_eq_add_sub]
  obtain ⟨C, _, hc, hcov⟩ := ruzsa_covering_add (K := (K ^ 5 : ℕ)) (A := X - X + (X - X))
    hne (by exact_mod_cast h')
  exact ⟨C, by exact_mod_cast hc, hcov⟩

-- A binary digit costs two covering sets, one for the units bit
-- and one for the doubled part of the dilate.
-- Binary expansion step in Bukh’s sums-of-dilates argument.
private theorem dilation_step {B C : Finset G} (hz : 0 ∈ B) (hc : B + B ⊆ C + B) (p : ℕ) :
    #(B + B.image (fun x => p • x)) ≤
      #C ^ 2 * #(B + B.image (fun x => (p / 2) • x)) := by
  let f : G → G := fun x => (p / 2) • x
  have hsub : B + B.image (fun x => p • x) ⊆ (C + C.image f) + (B + B.image f) :=
    add_subset_iff.mpr fun x hx y hy => by
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
      have hbit : (p % 2) • z ∈ B := by
        rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h, hz, hz']
      obtain ⟨a, ha, b, hb, h⟩ := mem_add.mp (hc (add_mem_add hx hbit))
      obtain ⟨c, hc', d, hd, h'⟩ := mem_add.mp (hc (add_mem_add hz' hz'))
      rw [show x + p • z = a + f c + (b + f d) from by
        rw [add_add_add_comm a, h, ← nsmul_add, h', ← two_smul ℕ z, ← mul_smul, add_assoc,
          ← add_smul, add_comm (p % 2), Nat.div_add_mod']]
      exact add_mem_add (add_mem_add ha (mem_image_of_mem f hc'))
        (add_mem_add hb (mem_image_of_mem f hd))
  rw [sq]
  exact (card_le_card hsub).trans
    (card_add_le.trans (Nat.mul_le_mul_right _
      (card_add_le.trans (Nat.mul_le_mul_left _ card_image_le))))

private theorem dilation (hne : X.Nonempty) (he : #X = #Y) (hk : #(X + Y) ≤ K * #X)
    (p b : ℕ) (hp : p < 2 ^ b) :
    #(X + X.image (fun x => p • x)) ≤ K ^ (10 * b + 2) * #X := by
  let B := X - X
  obtain ⟨C, hc, hcov⟩ := cover_difference hne he hk
  obtain ⟨s, hs⟩ := hne
  have hz : 0 ∈ B := sub_self s ▸ sub_mem_sub hs hs
  have hB : #(B + B.image (fun x => p • x)) ≤ K ^ (10 * b + 2) * #X := by
    induction b generalizing p with
    | zero =>
      rw [show p = 0 by simpa using hp]
      simpa [image_const ⟨0, hz⟩, B] using sum_diff_card ⟨_, hs⟩ he hk 1 1
    | succ b ih =>
      rw [pow_succ] at hp
      exact (dilation_step hz hcov p).trans
        ((Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (ih (p / 2) (by omega))).trans_eq
          (by rw [← pow_mul, ← mul_assoc, ← pow_add]; ring_nf))
  refine (card_le_card_of_injOn (· - (s + p • s)) (fun v hv => ?_)
    fun _ _ _ _ h => sub_left_inj.mp h).trans hB
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hv
  obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
  dsimp only
  rw [add_sub_add_comm, ← nsmul_sub]
  exact add_mem_add (sub_mem_sub hx hs) (mem_image_of_mem _ (sub_mem_sub hz' hs))

private theorem integer_bound {J : Type*} [Fintype J] [Nonempty J]
    (x y t : J → G) (W : Finset G) (hw : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j = t u ↔ i = j ∧ j = u)
    {N K : ℕ} (hn : 0 < N) (hk : 2 ≤ K) (hnk : 12 * N ≤ K) (hm : #W ≤ K * Fintype.card J) :
    Fintype.card J ≤ K ^ (276 * Nat.log 2 N) * #(univ.image fun i => N • x i) := by
  classical
  let X := univ.image x
  let Y := univ.image y
  have hx : #X = Fintype.card J := (card_image_of_injective _ fun i j e =>
    ((hd i j j).mp (by change x i = x j at e; rw [e]; exact (hd j j j).mpr ⟨rfl, rfl⟩)).1).trans
      card_univ
  have hy : #Y = Fintype.card J := (card_image_of_injective _ fun i j e =>
    ((hd i j i).mp (by change y i = y j at e; rw [← e]; exact (hd i i i).mpr ⟨rfl, rfl⟩)).1).trans
      card_univ
  have hxy : #(X + Y) ≤ K * #X := by
    rw [hx]
    refine (card_le_card (add_subset_iff.mpr fun a ha b hb => ?_)).trans hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact hw i j
  have hne : X.Nonempty := univ_nonempty.image x
  have he := hx.trans hy.symm
  rw [← hx, show (univ.image fun i => N • x i) = X.image (fun w => N • w) from
    (image_image ..).symm]
  refine telescope X (L := 138) hk hn fun p b hp hpn hb => ?_
  have : Fact p.Prime := ⟨hp⟩
  have h := prime_step (p := p) x y t X Y
    (fun i j => add_mem_add (mem_image_of_mem _ (mem_univ i)) (mem_image_of_mem _ (mem_univ j)))
    hd hx ((Nat.mul_le_mul_left 12 (Nat.le_of_dvd hn hpn)).trans hnk) hb.le
    (triple_sum hne he hxy)
  refine (dilation hne he hxy p b hb).trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← mul_assoc, ← pow_add]
  have hb' : b ≠ 0 := by rintro rfl; have := hp.two_le; simp at hb; omega
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

-- Clear the rounding in the integral expansion factor before taking powers.
private theorem clear_ratio {n M N L r : ℕ} (hn : 0 < n) (hm : n ≤ M)
    (h : ∀ K : ℕ, 2 ≤ K → N ≤ K → M ≤ K * n → n ≤ K ^ L * r) :
    n ^ (L + 1) ≤ (N + 3) ^ L * (M ^ L * r) := by
  let K := N + 2 + M / n
  have hl : M ≤ K * n := ((Nat.div_lt_iff_lt_mul hn).mp (show M / n < K by omega)).le
  have hu : K * n ≤ (N + 3) * M := by
    have := Nat.div_mul_le_self M n
    unfold K
    nlinarith
  have h' := h K ((Nat.le_add_left 2 N).trans (Nat.le_add_right _ _))
    ((Nat.le_add_right N 2).trans (Nat.le_add_right _ _)) hl
  rw [pow_succ', mul_comm n, ← mul_assoc, ← mul_pow]
  refine (Nat.mul_le_mul_left _ h').trans ?_
  rw [← mul_assoc, ← mul_pow, mul_comm n]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)

open scoped Classical in
private theorem power_box {α : Type*} (A : Finset α) (t : ℕ) :
    ∃ V : Finset (Fin t → α), #V ≤ #A ^ t ∧ ∀ f, (∀ i, f i ∈ A) → f ∈ V :=
  ⟨univ.image (fun g : Fin t → A => fun i => (g i).val), card_image_le.trans (by simp),
    fun _ h => mem_image.mpr ⟨fun i => ⟨_, h i⟩, mem_univ _, rfl⟩⟩

/-- Original bound on the loss of distinct first entries under multiplication by
a positive integer `N`. For a tricolored sum-free family with `m` triples and
pair sumset of size `M`, put `L = 276 * Nat.log 2 N`. Then `m^(L+1) ≤ M^L * |N·X|`.
In particular when `N` annihilates the group the last factor is at most one. -/
public theorem dilation_pow_le {J : Type*} [Fintype J] (x y z : J → G) (W : Finset G)
    (hw : ∀ i j, x i + y j ∈ W) (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u)
    (N : ℕ) (hn : 0 < N) :
    Fintype.card J ^ (276 * Nat.log 2 N + 1) ≤
      #W ^ (276 * Nat.log 2 N) * #(univ.image fun i => N • x i) := by
  classical
  rcases isEmpty_or_nonempty J with he | he
  · simp
  let L := 276 * Nat.log 2 N
  let R := univ.image fun i => N • x i
  have hm : Fintype.card J ≤ #W := card_univ.symm.trans_le <|
    card_le_card_of_injOn (fun i => x i + y i) (fun i _ => hw i i) fun i _ j _ h =>
      ((hd i i j).mp (by
        change x i + y i = x j + y j at h; rw [h]; exact (hd j j j).mpr ⟨rfl, rfl⟩)).2
  refine remove_loss (C := 12 * N + 3) (d := L) fun t => ?_
  rw [pow_right_comm _ _ t, mul_pow (#W ^ _), pow_right_comm #W]
  refine (clear_ratio (N := 12 * N) (L := L) (r := #R ^ t)
    (Nat.pow_pos Fintype.card_pos) (Nat.pow_le_pow_left hm t) fun K hk hnk hM => ?_).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _))
  obtain ⟨V, hv, hV⟩ := power_box W t
  have h := integer_bound (fun u : Fin t → J => x ∘ u) (fun v => y ∘ v) (fun w i => -z (w i)) V
    (fun u v => hV _ fun i => hw (u i) (v i)) (fun u v w => by
      simp only [funext_iff, Pi.add_apply, Function.comp_apply, ← add_eq_zero_iff_eq_neg,
        hd, forall_and]) hn hk hnk (by simpa using hv.trans hM)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  obtain ⟨U, hu, hU⟩ := power_box R t
  exact h.trans (Nat.mul_le_mul_left _ ((card_le_card (image_subset_iff.mpr fun u _ =>
    hU _ fun i => mem_image_of_mem _ (mem_univ (u i)))).trans hu))

end Torsion

variable {m t : ℕ}

private def hist (u : Fin t → Fin m) (i : Fin m) : ℕ := #{a | u a = i}

private theorem layer {u v w : Fin t → Fin m} (hv : hist u = hist v) (hw : hist u = hist w)
    (h : ∀ i, (∀ a, u a = i → i ≤ v a ∧ i ≤ w a) ∨
      (∀ a, v a = i → i ≤ u a ∧ i ≤ w a) ∨ (∀ a, w a = i → i ≤ u a ∧ i ≤ v a)) :
    u = v ∧ v = w := by
  -- Higher letters already agree. Equal counts upgrade each forced inclusion to equality.
  have agree (i : Fin m) : ∀ a, (u a = i ↔ v a = i) ∧ (u a = i ↔ w a = i) := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      have same (f g : Fin t → Fin m) (he : hist f = hist g)
          (hle : ∀ a, f a = i → i ≤ g a) (hgt : ∀ j > i, ∀ a, g a = j → f a = j) :
          ∀ a, f a = i ↔ g a = i := fun a => by
        have hsub : univ.filter (fun a => f a = i) = univ.filter (fun a => g a = i) :=
          eq_of_subset_of_card_le (by simp only [subset_iff, mem_filter, mem_univ, true_and]; grind)
            (congrFun he i).ge
        simpa using Finset.ext_iff.mp hsub a
      rcases h i with e | e | e
      · have := same u v hv (fun a ha => (e a ha).1) (by grind)
        have := same u w hw (fun a ha => (e a ha).2) (by grind)
        grind
      · have := same v u hv.symm (fun a ha => (e a ha).1) (by grind)
        have := same v w (hv.symm.trans hw) (fun a ha => (e a ha).2) (by grind)
        grind
      · have := same w u hw.symm (fun a ha => (e a ha).1) (by grind)
        have := same w v (hw.symm.trans hv) (fun a ha => (e a ha).2) (by grind)
        grind
  constructor <;> ext a <;> specialize agree (u a) a <;> grind

omit [Fintype ι] in
private theorem compress [Finite ι] {α : Type*} [Fintype α] (x y z : α → ι → ZMod p)
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W) (hk : 2 * #W ≤ p ^ k)
    (hd : ∀ i j l, x i + y j + z l = 0 ↔ i = j ∧ j = l) :
    Fintype.card α ≤ 6 * lowDegMonomialCount p k := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨M, S, hs, hi⟩ := isolate_fibers (fun i => -z i) (fun _ => W) (fun _ => hk)
  let e := S.equivFin.symm
  have h := card_tricoloredSumFree_le_lowDeg p (fun i => M *ᵥ x (e i))
    (fun i => M *ᵥ y (e i)) (fun i => M *ᵥ z (e i)) (by
      intro i j l
      rw [← mulVec_add, add_eq_zero_iff_eq_neg, ← mulVec_neg,
        Iff.intro (hi _ (e l).property _ (hW (e i) (e j)))
          (congrArg (M *ᵥ ·)), ← add_eq_zero_iff_eq_neg, hd]
      simp [e])
  omega

omit [Fintype ι] in
private theorem power_bound [Finite ι] (x y z : Fin m → ι → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (hk : 2 * #W ^ t ≤ p ^ k) (S : Finset (Fin t → Fin m))
    (hs : ∀ u ∈ S, ∀ v ∈ S, hist u = hist v) : #S ≤ 6 * lowDegMonomialCount p k := by
  classical
  let lift (f : Fin m → ι → ZMod p) (u : S) (a : Fin t × ι) := f (u.val a.1) a.2
  let V := univ.image fun g : Fin t → W => fun a : Fin t × ι => (g a.1).val a.2
  have hv : #V ≤ #W ^ t := card_image_le.trans (by simp)
  rw [← Fintype.card_coe]
  refine compress (lift x) (lift y) (lift z) V
    (fun u v => mem_image.mpr ⟨fun i => ⟨_, hW (u.val i) (v.val i)⟩, mem_univ _, rfl⟩)
    ((Nat.mul_le_mul_left 2 hv).trans hk) fun u v w => ⟨fun h => ?_, ?_⟩
  · have he (a : Fin t) : x (u.val a) + y (v.val a) + z (w.val a) = 0 :=
      funext fun b => congrFun h (a, b)
    have hvw := layer (hs _ u.property _ v.property) (hs _ u.property _ w.property) fun i => by
      rcases hg i with hx | hy | hz <;> grind
    exact ⟨Subtype.ext hvw.1, Subtype.ext hvw.2⟩
  · rintro ⟨rfl, rfl⟩
    exact funext fun a => congrFun (hd (u.val a.1)) a.2

private theorem word_frequency {α : Type*} {t : ℕ} (x : Fin t → α) (a : α)
    (σ : Equiv.Perm (Fin t)) [DecidableEq α] :
    Fintype.card {i // (x ∘ σ) i = a} = Fintype.card {i // x i = a} :=
  Fintype.card_congr (Equiv.subtypeEquiv (q := fun i => x i = a) σ fun _ => Iff.rfl)

/-- A bounded histogram is a complete invariant for the action of coordinate permutations. -/
public theorem word_profile (α : Type*) (t : ℕ) :
    ∃ c : (Fin t → α) → α → Fin (t + 1), ∀ x y, c y = c x ↔
      ∃ σ : Equiv.Perm (Fin t), x ∘ σ = y := by
  classical
  let count (x : Fin t → α) (a : α) : Fin (t + 1) :=
    ⟨Fintype.card {i // x i = a}, Nat.lt_succ_of_le (by
      simpa using Fintype.card_subtype_le (fun i => x i = a))⟩
  refine ⟨count, fun x y => ⟨fun he => ?_, fun ⟨σ, hσ⟩ =>
    hσ ▸ funext fun a => Fin.ext (word_frequency x a σ)⟩⟩
  let e (a : α) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun he a))
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

/-- Choose a whole permutation orbit by pigeonholing the letter counts. -/
public theorem word_orbit {α : Type*} [Fintype α] {t : ℕ} (E : Finset (Fin t → α))
    (hne : E.Nonempty) (hE : ∀ x ∈ E, ∀ σ : Equiv.Perm (Fin t), x ∘ σ ∈ E) :
    ∃ J ⊆ E, J.Nonempty ∧ #E ≤ (t + 1) ^ Fintype.card α * #J ∧
      (∀ x ∈ J, ∀ σ : Equiv.Perm (Fin t), x ∘ σ ∈ J) ∧
      ∀ x ∈ J, ∀ y ∈ J, ∃ σ : Equiv.Perm (Fin t), x ∘ σ = y := by
  classical
  obtain ⟨count, eq⟩ := word_profile α t
  let U b := E.filter fun x => count x = b
  obtain ⟨b, hb, hmax⟩ := (E.image count).exists_max_image (fun b => #(U b)) (hne.image _)
  refine ⟨U b, filter_subset _ _, ?_, ?_, ?_, fun x hx y hy =>
    (eq x y).mp ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  · have h := mul_comm #(U b) _ ▸ E.card_le_mul_card_image (f := count) #(U b) hmax
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      h.trans (Nat.mul_le_mul_right _ (E.image count).card_le_univ)
  · intro x hx σ
    obtain ⟨he, hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hE _ he σ, ((eq _ _).mpr ⟨σ, rfl⟩).trans hb⟩

private theorem hist_bound (m t : ℕ) :
    ∃ S : Finset (Fin t → Fin m), (∀ u ∈ S, ∀ v ∈ S, hist u = hist v) ∧
      m ^ t ≤ (t + 1) ^ m * #S := by
  rcases isEmpty_or_nonempty (Fin t → Fin m) with h | h
  · have h₀ : Fintype.card (Fin t → Fin m) = 0 := Fintype.card_eq_zero
    simp only [Fintype.card_fun, Fintype.card_fin] at h₀
    exact ⟨∅, by simp, by simp [h₀]⟩
  obtain ⟨S, _, _, hs, _, ht⟩ := word_orbit (univ : Finset (Fin t → Fin m))
    univ_nonempty (fun _ _ _ => mem_univ _)
  refine ⟨S, fun u hu v hv => ?_, by simpa [Fintype.card_fun] using hs⟩
  obtain ⟨σ, rfl⟩ := ht u hu v hv
  exact funext fun i => by simpa only [hist, Fintype.card_subtype] using (word_frequency u i σ).symm

omit [Fintype ι] in
/-- In each zero-sum triple at least one occurrence has no solution using an earlier
occurrence from another part. Bound the length of any such sequence in terms of a
set containing the pair sums from the first two parts. Permuting the parts gives
the estimate for any of the three pair sumsets. -/
public theorem length_bound [Finite ι] (x y z : Fin m → ι → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (t k : ℕ) (hk : 2 * #W ^ t ≤ p ^ k) :
    m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  obtain ⟨S, hs, h⟩ := hist_bound m t
  exact h.trans (Nat.mul_le_mul_left _ (power_bound x y z hd hg W hW hk S hs))

private theorem maximal {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    ∃ (m : ℕ) (x y : Fin m → G), (∀ i, x i ∈ A ∧ y i ∈ B) ∧
      (∀ i j l, x j + y l = x i + y i → i ≤ j ∧ i ≤ l) ∧
      univ.image x ⊆ A ∧ univ.image y ⊆ B ∧
      A + B = (univ.image x + B) ∪ (A + univ.image y) := by
  classical
  let P (m : ℕ) := ∃ x y : Fin m → G, (∀ i, x i ∈ A ∧ y i ∈ B) ∧
    ∀ i j, (∀ b ∈ B, x j + b = x i + y i → i ≤ j) ∧ (∀ a ∈ A, a + y j = x i + y i → i ≤ j)
  have hb (m) (h : P m) : m ≤ #A := by
    obtain ⟨x, y, hxy, h⟩ := h
    have hi : Function.Injective x := fun i j e =>
      le_antisymm ((h i j).1 _ (hxy i).2 (e ▸ rfl)) ((h j i).1 _ (hxy j).2 (e ▸ rfl))
    simpa [card_image_of_injective _ hi] using
      card_le_card ((image_subset_iff (s := univ)).mpr fun i _ => (hxy i).1)
  obtain ⟨x, y, hxy, h⟩ := Nat.findGreatest_spec (P := P) (m := 0) (n := #A) (Nat.zero_le _)
    ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hx : univ.image x ⊆ A := image_subset_iff.mpr fun i _ => (hxy i).1
  have hy : univ.image y ⊆ B := image_subset_iff.mpr fun i _ => (hxy i).2
  refine ⟨_, x, y, hxy, fun i j l he => ⟨(h i j).1 _ (hxy l).2 he, (h i l).2 _ (hxy j).1 he⟩,
    hx, hy, Subset.antisymm (fun s hs => by_contra fun hn => ?_)
      (union_subset (add_subset_add hx Subset.rfl) (add_subset_add Subset.rfl hy))⟩
  obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp hs
  have hnew : P (Nat.findGreatest P #A + 1) := by
    refine ⟨Fin.snoc x a, Fin.snoc y b,
      Fin.lastCases (by simpa using ⟨ha, hb'⟩) (by simpa using hxy),
      fun i => Fin.lastCases ⟨fun _ _ _ => Fin.le_last _, fun _ _ _ => Fin.le_last _⟩ fun j => ?_⟩
    cases i using Fin.lastCases with
    | cast i => simpa using h i j
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun b' hb'' he => (hn (mem_union_left _
          (mem_add.mpr ⟨_, mem_image_of_mem x (mem_univ j), _, hb'', he⟩))).elim,
        fun a' ha' he => (hn (mem_union_right _
          (mem_add.mpr ⟨_, ha', _, mem_image_of_mem y (mem_univ j), he⟩))).elim⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (hb _ hnew) hnew)

/-- Two-sided greedy cover in any abelian group. The cost depends on how many
different first representatives remain after multiplication by `N`. In a group
annihilated by `N` the last factor is at most one. -/
public theorem exists_dilation_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    ∃ X Y : Finset G, X ⊆ A ∧ Y ⊆ B ∧ A + B = (X + B) ∪ (A + Y) ∧
      ∀ N : ℕ, 0 < N → max #X #Y ^ (276 * Nat.log 2 N + 1) ≤
        #(A + B) ^ (276 * Nat.log 2 N) * #(X.image fun a => N • a) := by
  obtain ⟨m, x, y, hxy, h, hx, hy, hc⟩ := maximal A B
  refine ⟨_, _, hx, hy, hc, fun N hn => ?_⟩
  let L := 276 * Nat.log 2 N
  let R := (univ.image x).image fun a => N • a
  have hm : max #(univ.image x) #(univ.image y) ≤ m :=
    max_le (by simpa using card_image_le (f := x) (s := univ))
      (by simpa using card_image_le (f := y) (s := univ))
  refine (Nat.pow_le_pow_left hm _).trans (remove_loss (C := 1) (d := m * (L + 1)) fun t => ?_)
  obtain ⟨S, hs, hb⟩ := hist_bound m t
  rw [pow_right_comm m, one_mul, pow_mul, mul_pow, pow_right_comm #(A + B)]
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [mul_pow]
  refine Nat.mul_le_mul_left _ ?_
  obtain ⟨V, hv, hV⟩ := power_box (A + B) t
  obtain ⟨U, hu, hU⟩ := power_box R t
  rw [← Fintype.card_coe]
  refine (dilation_pow_le (fun u : S => x ∘ u.val) (fun v => y ∘ v.val)
    (fun w a => -(x (w.val a) + y (w.val a))) V
    (fun u v => hV _ fun i => add_mem_add (hxy (u.val i)).1 (hxy (v.val i)).2)
    (fun u v w => by
      simp only [funext_iff, Pi.add_apply, Function.comp_apply, Pi.zero_apply, add_neg_eq_zero]
      refine ⟨fun he => ?_, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
      obtain ⟨e, f⟩ := layer (hs _ u.property _ v.property) (hs _ u.property _ w.property)
        (fun i => Or.inr (Or.inr fun a ha => ha ▸ h _ _ _ (he a)))
      exact ⟨Subtype.ext e, Subtype.ext f⟩) N hn).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hv _)
      ((card_le_card (image_subset_iff.mpr fun u _ =>
        hU _ fun i => mem_image_of_mem _ (mem_image_of_mem x (mem_univ (u.val i))))).trans hu))

/-- Cover the sumset with at most `m` representatives on each side. The dimension
parameter in the estimate depends only on the size of the sumset and the power. -/
public theorem exists_cover (A B : Finset (ι → ZMod p)) :
    ∃ (X Y : Finset (ι → ZMod p)) (m : ℕ), X ⊆ A ∧ Y ⊆ B ∧
      A + B = (X + B) ∪ (A + Y) ∧ #X ≤ m ∧ #Y ≤ m ∧
      ∀ t k : ℕ, 2 * #(A + B) ^ t ≤ p ^ k →
        m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  obtain ⟨m, x, y, hxy, h, hx, hy, hc⟩ := maximal A B
  refine ⟨_, _, m, hx, hy, hc, ?_, ?_, ?_⟩
  · simpa using (card_image_le (s := univ) (f := x))
  · simpa using (card_image_le (s := univ) (f := y))
  exact length_bound x y (fun i => -(x i + y i)) (fun i => add_neg_cancel _)
    (fun i => Or.inr (Or.inr fun j l he => h i j l (by rwa [add_neg_eq_zero] at he)))
    (A + B) (fun i j => add_mem_add (hxy i).1 (hxy j).2)

end Cslib.GreedySumset
