/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.Additive.GreedySumset
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic triangle removal in exponent six

Let three injections enumerate the endpoints of a matching of `m` zero-sum triples in
a product of binary and ternary vector spaces. Let `T` count all zero-sum triples on those
endpoints and `M` be the geometric mean of the three pair sumset sizes. We prove
`m ^ 51 ≤ T * M ^ 49`. This is an original claim. The normalization uses the actual
sumsets and allows the two characteristics to occur together.

## Main results

* `Cslib.GreedySumset.mixed_triangle_removal` gives the cubed inequality over naturals.

A maximal matching in arbitrary finite input sets covers every triangle by its endpoints.
Thus if clearing all triangles requires at least εM vertex deletions, there are at least
`(ε / 3) ^ 51 * M ^ 2` triangles. Here M can be computed on the full sets by monotonicity.

## Proof

Choose a large permutation orbit of words on the matching, then a large orbit of triangles
on those words. Count competitors in the entire triangle set, including other orbits.
Use the two coordinate projections of the orbit to choose the sizes of two independent
linear hashes. Rotating the colors in a threefold product balances the costs of all
three sumsets. A hash fiber contains an induced matching with a small sumset, to which
`mixed_pow_le` applies. Arbitrary word lengths remove the polynomial losses.

## References

* [Fox and Lovász, Theorem 3][FoxLovasz2016] gives the ambient prime-field bound.
* [Shao, Corollaries 2.5 and 2.6][Shao2018] uses a common small-doubling container.
-/

open Finset Matrix
open scoped Pointwise

namespace Cslib.GreedySumset

open Combinatorics.SliceRankMethod

section
variable {p q k l a b : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

private abbrev Plane (p q : ℕ) (ι κ : Type*) := (ι → ZMod p) × (κ → ZMod q)
variable {J : Type*} [Fintype J]

-- Independent matrices over the two fields.
private abbrev Rng (p q k l : ℕ) (ι κ : Type*) :=
  Matrix (Fin k) ι (ZMod p) × Matrix (Fin l) κ (ZMod q)

private def hashMap (r : Rng p q k l ι κ) :
    Plane p q ι κ →+ Plane p q (Fin k) (Fin l) :=
  { toFun := fun w => (r.1 *ᵥ w.1, r.2 *ᵥ w.2)
    map_zero' := by simp
    map_add' := by intros; simp [mulVec_add] }

open scoped Classical in
private noncomputable def excess (U : Finset (Plane p q ι κ)) (r : Rng p q k l ι κ) :=
  #{v ∈ U.erase 0 | hashMap r v = 0}

-- After scaling by the size of the codomain, a difference with both components
-- nonzero costs one. For a zero component, pay for all rows in that field.
open scoped Classical in
private noncomputable def cost (k l : ℕ) (U : Finset (Plane p q ι κ)) :=
  ∑ v ∈ U.erase 0, (1 + (if v.1 = 0 then p ^ k else 0) + if v.2 = 0 then q ^ l else 0)

open scoped Classical in
private theorem total_excess (k l : ℕ) (U : Finset (Plane p q ι κ)) :
    (∑ r : Rng p q k l ι κ, excess U r) * (p ^ k * q ^ l) ≤
      Fintype.card (Rng p q k l ι κ) * cost k l U := by
  rw [show (∑ r, excess U r) = ∑ v ∈ U.erase 0, #{r : Rng p q k l ι κ | hashMap r v = 0} by
    simpa only [excess, card_filter] using sum_comm, sum_mul, cost, mul_sum]
  exact sum_le_sum fun v hv => by
    simpa only [show (univ.filter fun r : Rng p q k l ι κ => hashMap r v = 0) =
      (univ.filter (· *ᵥ v.1 = 0)) ×ˢ (univ.filter (· *ᵥ v.2 = 0)) from Finset.ext fun _ => by
        simp [hashMap, Prod.ext_iff], Prod.fst_zero, Prod.snd_zero, sub_zero] using
      joint_count k l v 0 (mem_erase.mp hv).1

open scoped Classical in
private theorem pick (k l C : ℕ) (W U : J → Finset (Plane p q ι κ)) (hc : 0 < C)
    (h : ∀ i, 2 * (C * cost k l (W i) + cost k l (U i)) ≤ C * (p ^ k * q ^ l)) :
    ∃ (F : Plane p q ι κ →+ Plane p q (Fin k) (Fin l)) (S : Finset J),
      Fintype.card J ≤ 2 * #S ∧ ∀ i ∈ S,
        (∀ v ∈ W i, F v = 0 → v = 0) ∧ #{v ∈ U i | F v = 0} ≤ C := by
  let f (i : J) (r : Rng p q k l ι κ) := C * excess (W i) r + excess (U i) r
  obtain ⟨r, S, hs, hi⟩ := avoid (fun i => {r : Rng p q k l ι κ | C ≤ f i r}) fun i =>
    Nat.le_of_mul_le_mul_right (by
      have h1 := Nat.mul_le_mul_right (p ^ k * q ^ l)
        (mul_card_filter_le_sum univ (fun r => C ≤ f i r) (f i) fun _ _ => id)
      simp only [f, sum_add_distrib, ← mul_sum, add_mul, mul_assoc] at h1 ⊢
      linarith only [h1, Nat.mul_le_mul_left C (total_excess k l (W i)),
        total_excess k l (U i), Nat.mul_le_mul_left (Fintype.card (Rng p q k l ι κ)) (h i)])
      (mul_pos hc (mul_pos (pow_pos (Fact.out : p.Prime).pos k)
        (pow_pos (Fact.out : q.Prime).pos l)))
  refine ⟨hashMap r, S, hs, fun i hmem => ?_⟩
  have hh : C * excess (W i) r + excess (U i) r < C := lt_of_not_ge fun he => hi i hmem (by grind)
  have : #{v ∈ U i | hashMap r v = 0} - 1 ≤ excess (U i) r :=
    card_sub_one_le_card_erase.trans_eq (congrArg card (filter_erase ..).symm)
  exact ⟨fun v hv he => by_contra fun hn =>
    (show 0 < excess (W i) r from card_pos.mpr ⟨v, by grind⟩).not_ge (by nlinarith), by omega⟩

-- W rules out competitors that form a triangle. U caps the number of surviving
-- values of x + y by comparing them with a single target in the chosen fiber.
open scoped Classical in
private theorem local_extraction (k l C : ℕ) (x y z : J → Plane p q ι κ)
    (hd : ∀ i, x i + y i + z i = 0)
    (hi : ∀ i j, x i = x j → y i = y j → i = j)
    (W U : J → Finset (Plane p q ι κ)) (hw : ∀ i j u, x i + y j + z u = 0 →
      y j - y i ∈ W i ∧ x i - x j ∈ W j ∧ x i - x u ∈ W u)
    (hu : ∀ i j u, x i + y j + z u ∈ U u)
    (hc : 0 < C)
    (h : ∀ i, 2 * (C * cost k l (W i) + cost k l (U i)) ≤ C * (p ^ k * q ^ l)) :
    ∃ S : Finset J, Fintype.card J ≤ 2 * #S * (p ^ k * q ^ l) ^ 2 ∧
      (∀ i j u : S, x i + y j + z u = 0 ↔ i = j ∧ j = u) ∧
      #(S.image x + S.image y) ≤ C := by
  obtain ⟨F, T, ht, he⟩ := pick k l C W U hc h
  let g i := (F (x i), F (y i))
  obtain ⟨c, _, hmax⟩ := exists_max_image univ (fun c => #{i ∈ T | g i = c}) univ_nonempty
  let S := {i ∈ T | g i = c}
  have hf {i j} (a : i ∈ S) (b : j ∈ S) : F (x i) = F (x j) ∧ F (y i) = F (y j) := by grind
  have eq0 {k a b} (hk : k ∈ S) (hv : a - b ∈ W k) (hF : F a = F b) :=
    sub_eq_zero.mp ((he k (mem_filter.mp hk).1).1 _ hv (by rw [map_sub, hF, sub_self]))
  exact ⟨S, ht.trans <| (mul_assoc 2 #S _).symm ▸ Nat.mul_le_mul_left 2
      ((T.card_le_mul_card_image (f := g) #S fun b _ => hmax b (mem_univ _)).trans
        (Nat.mul_le_mul_left _ (by simpa [Plane, ZMod.card, sq] using (T.image g).card_le_univ))),
    fun ⟨i, hi'⟩ ⟨j, hj'⟩ ⟨u, hu'⟩ => ⟨fun ht =>
      let ⟨hy', hx', hu''⟩ := hw _ _ _ ht
      let ex := eq0 hj' hx' (hf hi' hj').1
      let eu := eq0 hu' hu'' (hf hi' hu').1
      ⟨Subtype.ext (hi _ _ ex (eq0 hi' hy' (hf hj' hi').2).symm),
        Subtype.ext (hi _ _ (ex.symm.trans eu) (by grind))⟩, fun | ⟨rfl, rfl⟩ => hd _⟩,
    S.eq_empty_or_nonempty.elim (fun h0 => by simp [h0]) fun ⟨u, hu'⟩ =>
      (card_le_card_of_injOn (· + z u) (fun _ hw' => by
        simp only [mem_coe, mem_add, mem_image] at hw'
        obtain ⟨_, ⟨i, hi', rfl⟩, _, ⟨j, hj', rfl⟩, rfl⟩ := hw'
        exact mem_filter.mpr ⟨hu i j u, by simpa [hf hi' hu', hf hj' hu'] using congrArg F (hd u)⟩)
        fun _ _ _ _ => add_right_cancel).trans (he u (mem_filter.mp hu').1).2⟩

/-! ## The induced bound applied to one hash fiber -/

open scoped Classical in
private theorem extraction_six (k l C : ℕ) (x y z : J → Plane 2 3 ι κ)
    (hd : ∀ i, x i + y i + z i = 0)
    (hi : ∀ i j, x i = x j → y i = y j → i = j)
    (W U : J → Finset (Plane 2 3 ι κ)) (hw : ∀ i j u, x i + y j + z u = 0 →
      y j - y i ∈ W i ∧ x i - x j ∈ W j ∧ x i - x u ∈ W u)
    (hu : ∀ i j u, x i + y j + z u ∈ U u)
    (hc : 0 < C)
    (h : ∀ i, 2 * (C * cost k l (W i) + cost k l (U i)) ≤ C * (2 ^ k * 3 ^ l)) :
    Fintype.card J ^ 50 ≤ (2 * (2 ^ k * 3 ^ l) ^ 2) ^ 50 * C ^ 49 := by
  obtain ⟨S, hs, hdiag, hS⟩ := local_extraction k l C x y z hd hi W U hw hu hc h
  exact (Nat.pow_le_pow_left (mul_right_comm 2 #S _ ▸ hs) 50).trans <|
    (mul_pow (2 * (2 ^ k * 3 ^ l) ^ 2) #S 50).symm ▸ Nat.mul_le_mul_left _
      (((Nat.pow_le_pow_iff_left two_ne_zero).mp (by
        simpa only [← pow_mul, Fintype.card_coe] using mixed_pow_le (fun i : S => x i)
          (fun i => y i) (fun i => z i) (S.image x + S.image y)
          (fun i j => add_mem_add (mem_image_of_mem _ i.property) (mem_image_of_mem _ j.property))
          hdiag (a := 23) (b := 24) (d := 2)
          (lowDegMonomialCount_pow_le_of_weight (u := 1) (v := 2) (by decide) (by decide))
          (lowDegMonomialCount_pow_le_of_weight (u := 3) (v := 5) (by decide) (by decide)))).trans
        (Nat.pow_le_pow_left hS 49))

/-! ## Cyclic symmetrization -/

private abbrev Triple (ι κ : Type*) := Plane 2 3 (Fin 3 × ι) (Fin 3 × κ)

open scoped Classical in
private noncomputable def budget (k l : ℕ) (V : Fin 3 → Finset (Plane 2 3 ι κ)) : ℕ :=
  (∏ v, #(V v)) + (∏ v, #{a ∈ V v | a.2 = 0}) * 3 ^ l +
    (∏ v, #{a ∈ V v | a.1 = 0}) * 2 ^ k

private def chunk (w : Triple ι κ) (r : Fin 3) : Plane 2 3 ι κ :=
  (fun i => w.1 (r, i), fun j => w.2 (r, j))

omit [Fintype ι] [Fintype κ] in
private theorem chunk_ext {w z : Triple ι κ}
    (h : ∀ r, chunk w r = chunk z r) : w = z :=
  Prod.ext (funext fun ⟨r, i⟩ => congrFun (congrArg Prod.fst (h r)) i)
    (funext fun ⟨r, j⟩ => congrFun (congrArg Prod.snd (h r)) j)

-- If the middle vertex is fixed, the two other differences are opposites.
-- Use the convention that the competitor set always tracks the next color.
private def rotated (c : Fin 3) (w : Triple ι κ) (v : Fin 3) : Plane 2 3 ι κ :=
  if c = 1 then -chunk w (v - c) else chunk w (v - c)

open scoped Classical in
private noncomputable def box (c : Fin 3) (V : Fin 3 → Finset (Plane 2 3 ι κ)) :
    Finset (Triple ι κ) :=
  univ.filter fun w => ∀ v, rotated c w v ∈ V v

open scoped Classical in
private theorem box_bound (k l : ℕ) (c : Fin 3) (V : Fin 3 → Finset (Plane 2 3 ι κ)) :
    cost k l (box c V) ≤ budget k l V := by
  have haxis (P : Triple ι κ → Prop) (Q : Plane 2 3 ι κ → Prop)
      [DecidablePred P] [DecidablePred Q] (h : ∀ w, P w → ∀ v, Q (rotated c w v)) :
      #{w ∈ (box c V).erase 0 | P w} ≤ ∏ v, #{a ∈ V v | Q a} :=
    (Fintype.card_piFinset fun v => {a ∈ V v | Q a}).symm ▸ card_le_card_of_injOn (rotated c)
      (fun w hw => Fintype.mem_piFinset.mpr fun v => by grind [box])
      (fun _ _ _ _ h => chunk_ext fun r => by
        by_cases hc : c = 1 <;> simpa [rotated, hc] using congrFun h (r + c))
  simp only [cost, budget, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [add_right_comm]
  refine Nat.add_le_add (Nat.add_le_add
    (by simpa using haxis (fun _ => True) (fun _ => True) fun _ _ _ => trivial)
    (Nat.mul_le_mul_right _ (haxis _ _ fun w hw v => ?_)))
    (Nat.mul_le_mul_right _ (haxis _ _ fun w hw v => ?_)) <;>
    (by_cases hc : c = 1 <;> simp [rotated, hc, chunk, hw, funext_iff])

open scoped Classical in
private theorem cost_union (k l : ℕ) (X Y : Finset (Triple ι κ)) :
    cost k l (X ∪ Y) ≤ cost k l X + cost k l Y := by
  rw [cost, cost, cost, erase_union_distrib, ← sum_union_inter]
  exact Nat.le_add_right _ _

-- In block r, send color c to original color r + c.
private def roll (x : Fin 3 → J → Plane 2 3 ι κ) (c : Fin 3) (f : Fin 3 → J) :
    Triple ι κ :=
  (fun ⟨r, i⟩ => (x (r + c) (f r)).1 i, fun ⟨r, j⟩ => (x (r + c) (f r)).2 j)

omit [Fintype ι] [Fintype κ] [Fintype J] in
private theorem roll_eq (x : Fin 3 → J → Plane 2 3 ι κ) (f g h : Fin 3 → J) :
    roll x 0 f + roll x 1 g + roll x 2 h = 0 ↔
      ∀ r, x r (f r) + x (r + 1) (g r) + x (r + 2) (h r) = 0 :=
  ⟨fun e r => by simpa [chunk, roll, Prod.ext_iff, funext_iff] using congrArg (chunk · r) e,
    fun he => chunk_ext fun r => by simpa [chunk, roll, Prod.ext_iff, funext_iff] using he r⟩

omit [Fintype ι] [Fintype κ] [Fintype J] in
private theorem roll_diag (x : Fin 3 → J → Plane 2 3 ι κ)
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0) (f : Fin 3 → J) :
    roll x 0 f + roll x 1 f + roll x 2 f = 0 :=
  (roll_eq x f f f).mpr fun r => (cyclic_sum_fin3_eq_zero (fun c => x c (f r)) r).mpr (hd _)

omit [Fintype ι] [Fintype κ] [Fintype J] in
private theorem roll_inj (x : Fin 3 → J → Plane 2 3 ι κ)
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0)
    (hi : ∀ i j, x 0 i = x 0 j → x 1 i = x 1 j → i = j)
    (f g : Fin 3 → J) (hf : roll x 0 f = roll x 0 g) (hg : roll x 1 f = roll x 1 g) :
    f = g := by
  have hz := add_left_cancel ((hf ▸ hg ▸ roll_diag x hd f).trans (roll_diag x hd g).symm)
  have e r (c : Fin 3) : x (r + c) (f r) = x (r + c) (g r) :=
    congrArg (chunk · r) (show roll x c f = roll x c g by fin_cases c <;> assumption)
  exact funext fun r => hi _ _ (by simpa using e r (0 - r)) (by simpa using e r (1 - r))

private noncomputable def around (V : Fin 3 → J → Finset (Plane 2 3 ι κ))
    (c : Fin 3) (f : Fin 3 → J) : Finset (Triple ι κ) :=
  box c fun v => V v (f (v - c))

omit [Fintype J] in
open scoped Classical in
private theorem mem_around (V : Fin 3 → J → Finset (Plane 2 3 ι κ))
    (c : Fin 3) (f : Fin 3 → J) (w : Triple ι κ)
    (h : ∀ r, (if c = 1 then -chunk w r else chunk w r) ∈ V (r + c) (f r)) :
    w ∈ around V c f :=
  mem_filter.mpr ⟨mem_univ _, fun v => by simpa only [rotated, sub_add_cancel] using h (v - c)⟩

open scoped Classical in
omit [Fintype J] in
private theorem roll_neighbors (x : Fin 3 → J → Plane 2 3 ι κ)
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0)
    (W : Fin 3 → J → Finset (Plane 2 3 ι κ))
    (hw : ∀ v i j u, x v i + x (v + 1) j + x (v + 2) u = 0 → x (v + 1) j - x (v + 1) i ∈ W v i)
    (f g h : Fin 3 → J) (he : roll x 0 f + roll x 1 g + roll x 2 h = 0) :
    roll x 1 g - roll x 1 f ∈ around W 0 f ∧
    roll x 0 f - roll x 0 g ∈ around W 1 g ∧
    roll x 0 f - roll x 0 h ∈ around W 2 h := by
  have ht := (roll_eq x f g h).mp he
  exact ⟨mem_around W 0 f _ fun r => show x (r + 1) (g r) - x (r + 1) (f r) ∈ W (r + 0) (f r) from
      (add_zero r).symm ▸ hw _ _ _ _ (ht r),
    mem_around W 1 g _ fun r => (show -(x (r + 0) (f r) - x (r + 0) (g r)) =
      x (r + 1 + 1) (h r) - x (r + 1 + 1) (g r) by
        have := (roll_eq x g g g).mp (roll_diag x hd g) r
        fin_cases r <;> grind) ▸ hw (r + 1) (g r) (h r) (f r) (by fin_cases r <;> grind),
    mem_around W 2 h _ fun r => show x (r + 0) (f r) - x (r + 0) (h r) ∈ W (r + 2) (h r) from
      (show x (r + 0) (f r) - x (r + 0) (h r) = x (r + 2 + 1) (f r) - x (r + 2 + 1) (h r) by
        fin_cases r <;> rfl) ▸ hw (r + 2) (h r) (f r) (g r) (by fin_cases r <;> grind)⟩

-- Pool the three orientations before comparing the two collision budgets.
open scoped Classical in
private theorem cube_bound (k l C : ℕ) (x : Fin 3 → J → Plane 2 3 ι κ)
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0)
    (hi : ∀ i j, x 0 i = x 0 j → x 1 i = x 1 j → i = j)
    (W U : Fin 3 → J → Finset (Plane 2 3 ι κ))
    (hw : ∀ v i j u, x v i + x (v + 1) j + x (v + 2) u = 0 →
      x (v + 1) j - x (v + 1) i ∈ W v i)
    (hu : ∀ v i j u, x v i + x (v + 1) j + x (v + 2) u ∈ U v i)
    (hc : 0 < C)
    (h : ∀ f g : Fin 3 → J, 2 * (C * (3 * budget k l (fun v => W v (f v))) +
      budget k l (fun v => U v (g v))) ≤ C * (2 ^ k * 3 ^ l)) :
    (Fintype.card J ^ 3) ^ 50 ≤ (2 * (2 ^ k * 3 ^ l) ^ 2) ^ 50 * C ^ 49 := by
  rw [← Fintype.card_fin 3, ← Fintype.card_fun]
  refine extraction_six k l C (roll x 0) (roll x 1) (roll x 2) (roll_diag x hd) (roll_inj x hd hi)
    (fun f => around W 0 f ∪ around W 1 f ∪ around W 2 f) (around U 2)
    (fun f g j he => let ⟨h₁, h₂, h₃⟩ := roll_neighbors x hd W hw f g j he
      ⟨by simp [h₁], by simp [h₂], by simp [h₃]⟩)
    (fun f g j => mem_around U 2 j _ fun r => by
      change x (r + 0) (f r) + x (r + 1) (g r) + x (r + 2) (j r) ∈ _
      have := hu (r + 2) (j r) (f r) (g r)
      fin_cases r <;> grind) hc fun f => ?_
  obtain ⟨c, _, hm⟩ := exists_max_image univ
    (fun c : Fin 3 => budget k l fun v => W v (f (v - c))) univ_nonempty
  have hb a : cost k l (around W a f) ≤ budget k l fun v => W v (f (v - c)) :=
    (box_bound k l a _).trans (hm a (mem_univ _))
  nlinarith only [h (fun v => f (v - c)) (fun v => f (v - 2)), hb 0, hb 1, hb 2,
    cost_union k l (around W 0 f ∪ around W 1 f) (around W 2 f),
    cost_union k l (around W 0 f) (around W 1 f),
    show cost k l (around U 2 f) ≤ budget k l fun v => U v (f (v - 2)) from box_bound k l 2 _]

/-! ## Balancing the two hash sizes -/

-- Each collision count has three possible supports.
private theorem cover_costs {r n m d R P B A Q C : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hR : 0 < R) (hd : d ≤ R * r)
    (hP : 0 < P) (hpb : P ≤ n * B) (hrb : r * B ≤ P * n)
    (ha : 48 * R * P ≤ A * n) (hq : 48 * R * r ≤ Q * P) (hc : m * n ≤ C * r)
    (w wp wq s sp sq : ℕ) (hw : w * n ≤ 3 * d) (hwp : wp * r * n ≤ 3 * d * P)
    (hwq : wq * P ≤ 3 * d) (hs : s ≤ m) (hsp : sp * n ≤ m * B) (hsq : sq * B ≤ m) :
    2 * (C * (w + wp * Q + wq * A) + (s + sp * Q + sq * A)) ≤ C * (A * Q) := by
  have c {a b k} (h : a * k ≤ b * k) (hk : 0 < k) := Nat.le_of_mul_le_mul_right h hk
  have ha0 : 48 * P ≤ A * n := by nlinarith only [ha, hR]
  have htr : 48 * R * r ≤ A * Q * n := by nlinarith only [hq, Nat.mul_le_mul_left Q ha0]
  have hw' : 12 * w ≤ A * Q := c (by nlinarith only [hw, hd, htr]) hn
  have hp' : 12 * wp ≤ A := c (by nlinarith only [hwp, hd, ha]) (mul_pos hr hn)
  have hq' : 12 * wq ≤ Q := c (by nlinarith only [hwq, hd, hq]) hP
  have hs' : 12 * s ≤ C * (A * Q) :=
    c (by nlinarith only [hs, hc, show 48 * r ≤ A * Q * n by nlinarith only [htr, hR]]) hn
  have hsp0 : sp * n ≤ C * P := c (by nlinarith only [hsp, hrb, hc, hr, hP, Nat.zero_le m]) hr
  have hsp' : 12 * sp ≤ C * A := c (by nlinarith only [ha0, hsp0]) hn
  have hsq' : 12 * sq ≤ C * Q :=
    c (by nlinarith only [hpb, hsq, hc, show 48 * r ≤ Q * P by nlinarith only [hq, hR]]) hP
  nlinarith only [hw', hp', hq', hs', hsp', hsq']

-- After cubing, n counts vertices per color, r counts marked edges, and d counts
-- all edges. P records a vertex together with the binary part of its neighbor.
-- Round the two ratios P/n and r/P separately, with slack for the orbit loss R.
private theorem removal_parameters {r n m d R P B : ℕ}
    (hn : 0 < n) (hm : n ≤ m)
    (hR : 0 < R) (hd : d ≤ R * r) (hnp : n ≤ P) (hpr : P ≤ r)
    (hpb : P ≤ n * B) (hrb : r * B ≤ P * n) :
    ∃ k l C : ℕ, 0 < C ∧
      (∀ w wp wq s sp sq : ℕ, w * n ≤ 3 * d → wp * r * n ≤ 3 * d * P →
        wq * P ≤ 3 * d → s ≤ m → sp * n ≤ m * B → sq * B ≤ m →
        2 * (C * (w + wp * 3 ^ l + wq * 2 ^ k) + (s + sp * 3 ^ l + sq * 2 ^ k)) ≤
          C * (2 ^ k * 3 ^ l)) ∧
      (r ^ 50 ≤ (2 * (2 ^ k * 3 ^ l) ^ 2) ^ 50 * C ^ 49 →
        n ^ 51 ≤ (256 * R) ^ 200 * r * m ^ 49) := by
  have hP := hn.trans_le hnp
  have hr := hP.trans_le hpr
  obtain ⟨k, ha, ha'⟩ := round_pow_mul (x := 48 * R * P) (by decide : 1 < 2) hn (by nlinarith)
  obtain ⟨l, hq, hq'⟩ := round_pow_mul (x := 48 * R * r) (by decide : 1 < 3) hP (by nlinarith)
  obtain ⟨j, hc, hc'⟩ := round_pow_mul (x := m * n) (by decide : 1 < 2) hr
    (Nat.le_of_mul_le_mul_right (by nlinarith only [hrb, hpb, hm]) (by nlinarith : 0 < B))
  exact ⟨k, l, 2 ^ j, Nat.pow_pos (by decide), cover_costs hn hr hR hd hP hpb hrb ha.le hq.le hc.le,
    fun h => Nat.le_of_mul_le_mul_right (((((by ring : n ^ 51 * (r ^ 99 * n ^ 49) =
        r ^ 50 * (n ^ 100 * r ^ 49)).trans_le (Nat.mul_le_mul_right _ h)).trans_eq (by ring)).trans
      ((Nat.mul_le_mul_left (2 ^ 50 * (2 ^ k * 3 ^ l * n) ^ 100) (Nat.pow_le_pow_left hc' 49)).trans
        ((by linarith only [Nat.zero_le ((2 ^ k * 3 ^ l * n) ^ 100 * (m * n) ^ 49)] :
          _ ≤ (2 * (2 ^ k * 3 ^ l * n)) ^ 100 * (m * n) ^ 49).trans (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (show 2 * (2 ^ k * 3 ^ l * n) ≤ (256 * R) ^ 2 * r from
              Nat.le_of_mul_le_mul_right (by
                linarith only [Nat.mul_le_mul ha' hq', Nat.zero_le (R ^ 2 * r * P)]) hP)
              100))))).trans_eq (by ring)) (mul_pos (pow_pos hr 99) (pow_pos hn 49))⟩

open scoped Classical in
private theorem join_bound (x : Fin 3 → J → Plane 2 3 ι κ)
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0)
    (hi : ∀ i j, x 0 i = x 0 j → x 1 i = x 1 j → i = j)
    (W U : Fin 3 → J → Finset (Plane 2 3 ι κ))
    (hw : ∀ v i j u, x v i + x (v + 1) j + x (v + 2) u = 0 →
      x (v + 1) j - x (v + 1) i ∈ W v i)
    (hu : ∀ v i j u, x v i + x (v + 1) j + x (v + 2) u ∈ U v i)
    (u e R : ℕ) (P B M : Fin 3 → ℕ) (h : 0 < u)
    (he : e ≤ R * Fintype.card J) (hR : 0 < R)
    (hb : ∀ v, u ≤ M v ∧ u ≤ P v ∧ P v ≤ Fintype.card J ∧ P v ≤ u * B (v + 1) ∧
      Fintype.card J * B (v + 1) ≤ P v * u ∧ ∀ i, #(W v i) * u ≤ e ∧
        #{w ∈ W v i | w.2 = 0} * Fintype.card J * u ≤ e * P v ∧
        #{w ∈ W v i | w.1 = 0} * P v ≤ e ∧ #(U v i) ≤ M v ∧
        #{w ∈ U v i | w.2 = 0} * u ≤ M v * B v ∧ #{w ∈ U v i | w.1 = 0} * B v ≤ M v) :
    (u ^ 3) ^ 51 ≤ (256 * R ^ 3) ^ 200 * Fintype.card J ^ 3 * (∏ v, M v) ^ 49 := by
  have hshift : (∏ v, B (v + 1)) = ∏ v, B v := Equiv.prod_comp (Equiv.addRight 1) B
  have hp {a b : Fin 3 → ℕ} (hle : ∀ v, a v ≤ b v) := prod_le_prod (s := univ) fun v _ => hle v
  obtain ⟨k, l, C, hc, hcst, hres⟩ := removal_parameters (Nat.pow_pos h)
    (by simpa using hp fun v => (hb v).1) (pow_pos hR _)
    ((Nat.pow_le_pow_left he 3).trans_eq (mul_pow ..))
    (by simpa using hp fun v => (hb v).2.1) (by simpa using hp fun v => (hb v).2.2.1)
    (by simpa [prod_mul_distrib, hshift] using hp fun v => (hb v).2.2.2.1)
    (by simpa [prod_mul_distrib, hshift] using hp fun v => (hb v).2.2.2.2.1)
  refine hres (cube_bound k l C x hd hi W U hw hu hc fun f g => ?_)
  have ha v := (hb v).2.2.2.2.2 (f v)
  have hs v := (hb v).2.2.2.2.2 (g v)
  have hm3 {a b : Fin 3 → ℕ} (hle : ∀ v, a v ≤ b v) := Nat.mul_le_mul_left 3 (hp hle)
  simp only [budget, mul_add 3, ← mul_assoc 3 _ (3 ^ l), ← mul_assoc 3 _ (2 ^ k)]
  exact hcst _ _ _ _ _ _
    (by simpa [mul_assoc, prod_mul_distrib] using hm3 fun v => (ha v).1)
    (by simpa [mul_assoc, prod_mul_distrib, mul_pow] using hm3 fun v => (ha v).2.1)
    (by simpa [mul_assoc, prod_mul_distrib] using hm3 fun v => (ha v).2.2.1)
    (hp fun v => (hs v).2.2.2.1)
    (by simpa [prod_mul_distrib, hshift] using hp fun v => (hs v).2.2.2.2.1)
    (by simpa [prod_mul_distrib, hshift] using hp fun v => (hs v).2.2.2.2.2)

end

/-! ## Counting on transitive sets -/

section

variable {α β δ : Type*} [DecidableEq β] [DecidableEq δ]

/-- Count competitors in the entire invariant set, including other orbits. -/
private theorem fiber_pack {γ : Type*} (E : Finset α) (J : Finset γ) (f : α → β) (g : γ → β)
    (rot : ∀ i ∈ J, ∀ j ∈ J, ∃ (σ : Equiv.Perm α) (τ : β → β),
      τ (g i) = g j ∧ ∀ a ∈ E, σ a ∈ E ∧ f (σ a) = τ (f a)) (i : γ) (hi : i ∈ J) :
    #{a ∈ E | f a = g i} * #(J.image g) ≤ #E :=
  (by simp [mul_comm] : #{a ∈ E | f a = g i} * #(J.image g) =
    ∑ _ ∈ J.image g, #{a ∈ E | f a = g i}).trans_le <| (sum_le_sum fun _ hb =>
      let ⟨j, hj, hb⟩ := mem_image.mp hb
      let ⟨σ, τ, hτ, hσ⟩ := rot i hi j hj
      hb ▸ card_le_card_of_injOn σ (fun _ _ => by grind) σ.injective.injOn).trans
    ((sum_card_fiberwise_eq_card_filter E (J.image g) f).trans_le (card_filter_le _ _))

/-- The number of possibilities for the remaining coordinates decreases
when more of the initial coordinates are fixed, on a transitive orbit. -/
private theorem orbit_increment {A D : Type*} [DecidableEq A] [DecidableEq D] (J : Finset α)
    (f : α → β) (g : α → A × D)
    (det : ∀ x ∈ J, ∀ y ∈ J, f x = f y → (g x).1 = (g y).1)
    (inj : ∀ x ∈ J, ∀ y ∈ J, f x = f y → g x = g y → x = y)
    (rot : ∀ i ∈ J, ∀ j ∈ J, ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm A) (ψ : Equiv.Perm D),
      σ i = j ∧ (∀ a ∈ J, σ a ∈ J) ∧ ∀ a, g (σ a) = (τ (g a).1, ψ (g a).2)) :
    #J * #(J.image (Prod.fst ∘ g)) ≤ #(J.image f) * #(J.image g) := by
  have hle := sum_le_sum (s := J.image f) fun _ hb =>
    let ⟨x, hx, hb⟩ := mem_image.mp hb
    hb ▸ (Nat.mul_le_mul_right _ (card_le_card_of_injOn (s := {a ∈ J | f a = f x}) g
      (fun _ ha => by grind) fun _ ha _ hb => by grind)).trans
      (fiber_pack (J.image g) J Prod.fst (Prod.fst ∘ g) (fun i hi j hj =>
        let ⟨σ, τ, ψ, hσ, hJ, he⟩ := rot i hi j hj
        ⟨τ.prodCongr ψ, τ, congrArg Prod.fst (hσ ▸ he i).symm, fun _ ha =>
          let ⟨a, ha, ha'⟩ := mem_image.mp ha
          ha' ▸ ⟨mem_image.mpr ⟨_, hJ _ ha, he a⟩, rfl⟩⟩) x hx)
  simpa only [← sum_mul, ← card_eq_sum_card_image, sum_const, smul_eq_mul] using hle

end

/-! ## Projections of marked triangles -/

section

variable {α X B C : Type*} [DecidableEq X] [DecidableEq B] [DecidableEq C]

/-- Per-color conditional projection counts for a transitive set of marked triangles. -/
private theorem orbit_charge (E J : Finset α) (x : α → X) (y : α → B × C) (u : ℕ)
    (hx : #(J.image x) = u) (hy : #(J.image y) = u)
    (inj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j)
    (rot : ∀ i ∈ J, ∀ j ∈ J, ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm X)
        (φ : Equiv.Perm B) (ψ : Equiv.Perm C), σ i = j ∧
      (∀ a ∈ E, σ a ∈ E) ∧ (∀ a ∈ J, σ a ∈ J) ∧
      (∀ a, x (σ a) = τ (x a)) ∧ ∀ a, y (σ a) = (φ (y a).1, ψ (y a).2)) :
    let P := #(J.image fun a => (x a, (y a).1))
    let b := #(J.image fun a => (y a).1)
    u ≤ P ∧ P ≤ #J ∧ P ≤ u * b ∧ #J * b ≤ P * u ∧ ∀ i ∈ J,
      let F := {a ∈ E | x a = x i}
      #F * u ≤ #E ∧ #{a ∈ F | (y a).2 = (y i).2} * #J * u ≤ #E * P ∧
        #{a ∈ F | (y a).1 = (y i).1} * P ≤ #E := by
  let p (a : α) := (x a, (y a).1)
  let q (a : α) := (x a, (y a).2)
  have hq : #J * u ≤ #(J.image p) * #(J.image q) := hx ▸ orbit_increment J p q
    (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun i hi j hj _ _ => inj i hi j hj (by grind) (by grind))
    fun i hi j hj => let ⟨σ, τ, _, ψ, he, _, hJ, hs, ht⟩ := rot i hi j hj
      ⟨σ, τ, ψ, he, hJ, fun a => by grind⟩
  refine ⟨hx ▸ image_image (f := p) (g := Prod.fst) ▸ card_image_le, card_image_le,
    (card_le_card subset_product).trans_eq (by simp [hx, image_image, Function.comp_def]),
    hy ▸ orbit_increment J p y (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun i hi j hj h => inj _ hi _ hj (Prod.mk.inj h).1) fun i hi j hj =>
        let ⟨σ, _, φ, ψ, he, _, hJ, _, ht⟩ := rot i hi j hj
        ⟨σ, φ, ψ, he, hJ, ht⟩,
    fun i hi => ?_⟩
  have hq' : #{a ∈ {a ∈ E | x a = x i} | (y a).2 = (y i).2} * #(J.image q) ≤ #E := by
    simpa only [q, Prod.mk.injEq, filter_filter] using fiber_pack E J q q (fun j hj k hk =>
      let ⟨σ, τ, _, ψ, hσ, hE, _, hs, ht⟩ := rot j hj k hk
      ⟨σ, Prod.map τ ψ, by grind, fun a ha => ⟨hE a ha, by grind⟩⟩) i hi
  exact ⟨hx ▸ fiber_pack E J x x (fun j hj k hk =>
      let ⟨σ, τ, _, _, hσ, hE, _, hs, _⟩ := rot j hj k hk
      ⟨σ, τ, by grind, fun a ha => ⟨hE a ha, hs a⟩⟩) i hi,
    (mul_assoc _ #J u ▸ Nat.mul_le_mul_left _ hq).trans <|
      (mul_left_comm _ #(J.image p) _ ▸ Nat.mul_le_mul_left #(J.image p) hq').trans_eq
        (mul_comm ..),
    by simpa only [p, Prod.mk.injEq, filter_filter] using fiber_pack E J p p (fun j hj k hk =>
      let ⟨σ, τ, φ, _, hσ, hE, _, hs, ht⟩ := rot j hj k hk
      ⟨σ, Prod.map τ φ, by grind, fun a ha => ⟨hE a ha, by grind⟩⟩) i hi⟩

end

/-! ## Translating the two kinds of competitors -/

section

variable {B C : Type*} [AddGroup B] [AddGroup C] [DecidableEq B] [DecidableEq C]

private theorem cross_bound {α : Type*} (U : Finset (B × C)) (J : Finset α) (f : α → B × C)
    (rot : ∀ p ∈ J, ∀ q ∈ J, ∃ (φ : Equiv.Perm B) (ψ : Equiv.Perm C),
      (φ (f p).1, ψ (f p).2) = f q ∧ ∀ a ∈ U, (φ a.1, ψ a.2) ∈ U)
    (i : α) (hi : i ∈ J) :
    let V := U.image fun a => f i - a
    #V ≤ #U ∧ #{v ∈ V | v.2 = 0} * #(J.image f) ≤ #U * #(J.image (Prod.fst ∘ f)) ∧
      #{v ∈ V | v.1 = 0} * #(J.image (Prod.fst ∘ f)) ≤ #U := by
  have h2 : #{a ∈ U | a.2 = (f i).2} * #(J.image (Prod.snd ∘ f)) ≤ #U :=
    fiber_pack U J Prod.snd (Prod.snd ∘ f) (fun p hp q hq => let ⟨φ, ψ, he, h⟩ := rot p hp q hq
      ⟨φ.prodCongr ψ, ψ, congrArg Prod.snd he, fun a ha => ⟨h a ha, rfl⟩⟩) i hi
  exact ⟨card_image_le,
    by simpa only [filter_image, Prod.snd_sub, sub_eq_zero, eq_comm (a := (f i).2)] using
      ((Nat.mul_le_mul card_image_le (card_le_card subset_product)).trans_eq
        (by simp [card_product, image_image, mul_comm, mul_assoc])).trans
          (Nat.mul_le_mul_right _ h2),
    by simpa only [filter_image, Prod.fst_sub, sub_eq_zero, eq_comm (a := (f i).1),
        Function.comp_apply] using (Nat.mul_le_mul_right _ card_image_le).trans <|
      fiber_pack U J Prod.fst (Prod.fst ∘ f) (fun p hp q hq => let ⟨φ, ψ, he, h⟩ := rot p hp q hq
        ⟨φ.prodCongr ψ, φ, congrArg Prod.fst he, fun a ha => ⟨h a ha, rfl⟩⟩) i hi⟩

end

/-! ## Words of triangles -/

section

variable {ι κ I : Type*} {t : ℕ}

private abbrev V (ι κ : Type*) := Plane 2 3 ι κ

private def flatten (t : ℕ) : (Fin t → V ι κ) ≃+ V (Fin t × ι) (Fin t × κ) where
  toFun w := (fun s => (w s.1).1 s.2, fun s => (w s.1).2 s.2)
  invFun v i := (fun a => v.1 (i, a), fun b => v.2 (i, b))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def shift (ι A : Type*) (σ : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin t × ι → A) :=
  Equiv.arrowCongr (Equiv.prodCongr σ.symm (Equiv.refl _)) (Equiv.refl _)

private abbrev Edges (x : Fin 3 → I → V ι κ) :=
  {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0}

private def vertex (x : Fin 3 → I → V ι κ) (v : Fin 3)
    (w : Fin t → Edges x) : V (Fin t × ι) (Fin t × κ) :=
  flatten t (fun a => x v ((w a).val v))

private theorem vertex_add (x : Fin 3 → I → V ι κ) (w : Fin t → Edges x) :
    vertex x 0 w + vertex x 1 w + vertex x 2 w = 0 := by
  rw [vertex, vertex, vertex, ← map_add, ← map_add]
  exact (congrArg (flatten t) (funext fun a => (w a).property)).trans (map_zero _)

private theorem edge_inj (x : Fin 3 → I → V ι κ) (hi : ∀ v, Function.Injective (x v))
    (v : Fin 3) (a b : Fin t → Edges x)
    (h : vertex x v a = vertex x v b) (h' : vertex x (v + 1) a = vertex x (v + 1) b) : a = b :=
  funext fun j => Subtype.ext <| funext fun i => hi i <| congrFun ((flatten t).injective <|
    show vertex x i a = vertex x i b by
      have := vertex_add x a
      have := vertex_add x b
      fin_cases v <;> fin_cases i <;> grind) j

private def idx (v : Fin 3) {x : Fin 3 → I → V ι κ} (w : Fin t → Edges x) :=
  fun a => (w a).val v

variable [Fintype ι] [Fintype κ] [Fintype I]

open scoped Classical in
private noncomputable def cloud (x : Fin 3 → I → V ι κ) (S : Finset (Fin t → I)) :
    Finset (Fin t → Edges x) :=
  {w : Fin t → Edges x | ∀ v, idx v w ∈ S}

open scoped Classical in
private theorem cloud_view (x : Fin 3 → I → V ι κ) (hi : ∀ v, Function.Injective (x v))
    (S : Finset (Fin t → I)) (ht : ∀ i ∈ S, ∀ j ∈ S, ∃ σ : Equiv.Perm (Fin t), i ∘ σ = j)
    (J : Finset (Fin t → Edges x)) (hj : J ⊆ cloud x S) (hne : J.Nonempty)
    (hc : ∀ i ∈ J, ∀ σ : Equiv.Perm (Fin t), i ∘ σ ∈ J) (v : Fin 3) :
    #(J.image (vertex x v)) = #S := by
  let ⟨j, hj'⟩ := hne
  exact (Subset.antisymm (image_subset_iff.mpr fun _ hi =>
      mem_image_of_mem _ ((mem_filter.mp (hj hi)).2 v))
    (image_subset_iff.mpr fun i hi => (ht _ ((mem_filter.mp (hj hj')).2 v) i hi).elim fun σ hσ =>
      mem_image.mpr ⟨_, hc j hj' σ, congrArg (flatten t ∘ (x v ∘ ·)) hσ⟩)) ▸
    card_image_of_injective _ ((flatten t).injective.comp (hi v).comp_left)

open scoped Classical in
private noncomputable def near (x : Fin 3 → I → V ι κ) (S : Finset (Fin t → I))
    (v : Fin 3) (i : Fin t → Edges x) :=
  ({a ∈ cloud x S | vertex x v a = vertex x v i}).image
    fun a => vertex x (v + 1) a - vertex x (v + 1) i

open scoped Classical in
private theorem near_mem (x : Fin 3 → I → V ι κ) (S : Finset (Fin t → I))
    (v : Fin 3) (i j u : Fin t → Edges x) (hi : i ∈ cloud x S)
    (hj : j ∈ cloud x S) (hu : u ∈ cloud x S)
    (h : vertex x v i + vertex x (v + 1) j + vertex x (v + 2) u = 0) :
    vertex x (v + 1) j - vertex x (v + 1) i ∈ near x S v i := by
  let f (a : Fin t) (c : Fin 3) :=
    if c = v then idx c i a else if c = v + 1 then idx c j a else idx c u a
  refine mem_image.mpr ⟨fun a => ⟨f a, (cyclic_sum_fin3_eq_zero (fun c => x c (f a c)) v).mp <| by
      have := congrFun ((map_eq_zero_iff _ (flatten t).injective).mp (by
        simpa only [vertex, ← map_add] using h)) a
      fin_cases v <;> simpa [f, idx] using this⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun c => show (fun a => f a c) ∈ S by
      fin_cases v <;> fin_cases c <;>
        simp [f, (mem_filter.mp hi).2, (mem_filter.mp hj).2, (mem_filter.mp hu).2]⟩, ?_⟩, ?_⟩ <;>
    (fin_cases v <;> simp [vertex, f, idx])

private def pairs (x : Fin 3 → I → V ι κ) (v : Fin 3) :=
  univ.image (x (v + 1)) + univ.image (x (v + 2))

private noncomputable def targets (t : ℕ) (N : Finset (V ι κ)) :=
  univ.image fun g : Fin t → N => flatten t (fun a => -(g a).val)

private theorem target_mem (x : Fin 3 → I → V ι κ) (v : Fin 3)
    (i j : Fin t → Edges x) :
    -(vertex x (v + 1) i + vertex x (v + 2) j) ∈ targets t (pairs x v) :=
  mem_image.mpr ⟨fun a => ⟨x (v + 1) ((i a).val (v + 1)) + x (v + 2) ((j a).val (v + 2)),
    add_mem_add (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))⟩,
    mem_univ _, (map_neg (flatten t) _).trans (congrArg (-·) (map_add (flatten t) _ _))⟩

-- Remove the histogram and orbit losses simultaneously.
private theorem remove_orbit_loss {m T M D : ℕ}
    (h : ∀ t : ℕ, ∃ u j : ℕ, m ^ t ≤ (t + 1) ^ m * u ∧ j ≤ T ^ t ∧
      (u ^ 3) ^ 51 ≤ (256 * ((t + 1) ^ T) ^ 3) ^ D * (j ^ 3) * (M ^ t) ^ 49) :
    m ^ 153 ≤ T ^ 3 * M ^ 49 := by
  refine remove_loss (C := 256) (d := m * 153 + (1 + T * 3) * D) fun t => ?_
  obtain ⟨u, j, hu, hj, h'⟩ := h t
  have h₁ : t + 1 ≤ 256 * (t + 1) := by omega
  rw [pow_right_comm m, mul_pow (T ^ 3), pow_right_comm T, pow_right_comm M, pow_add,
    pow_mul _ (1 + T * 3)]
  exact ((Nat.pow_le_pow_left hu 153).trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul])).trans <|
    (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (h'.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by
        simpa only [pow_add, pow_one, ← pow_mul] using
          Nat.mul_le_mul (by omega : 256 ≤ 256 * (t + 1)) (Nat.pow_le_pow_left h₁ _)) D)
        (Nat.pow_le_pow_left hj 3))))).trans_eq (by ring)

open scoped Classical in
private theorem closed_cloud (x : Fin 3 → I → V ι κ) (S : Finset (Fin t → I))
    (hc : ∀ i ∈ S, ∀ σ : Equiv.Perm (Fin t), i ∘ σ ∈ S) :
    ∀ w ∈ cloud x S, ∀ σ : Equiv.Perm (Fin t), w ∘ σ ∈ cloud x S :=
  fun w hw σ => mem_filter.mpr ⟨mem_univ _, fun v => hc (idx v w) ((mem_filter.mp hw).2 v) σ⟩

-- The small orbit J determines the projection counts. We must still exclude
-- competitors from the whole cloud, since the three words can come from different edges.
open scoped Classical in
private theorem powered (x : Fin 3 → I → V ι κ) (hi : ∀ v, Function.Injective (x v))
    (S : Finset (Fin t → I)) (hs : S.Nonempty)
    (hc : ∀ i ∈ S, ∀ σ : Equiv.Perm (Fin t), i ∘ σ ∈ S)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∃ σ : Equiv.Perm (Fin t), i ∘ σ = j)
    (J : Finset (Fin t → Edges x)) (hj : J ⊆ cloud x S) (hne : J.Nonempty)
    (hcl : ∀ i ∈ J, ∀ σ : Equiv.Perm (Fin t), i ∘ σ ∈ J)
    (htr : ∀ i ∈ J, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin t), i ∘ σ = j)
    (R : ℕ) (hr : 0 < R) (he : #(cloud x S) ≤ R * #J) :
    (#S ^ 3) ^ 51 ≤ (256 * R ^ 3) ^ 200 * #J ^ 3 * ((∏ v, #(pairs x v)) ^ t) ^ 49 := by
  have hv := cloud_view x hi S ht J hj hne hcl
  rw [← Fintype.card_coe J, ← prod_pow]
  refine join_bound (J := ↥J) (fun v i => vertex x v i.val) (fun i => vertex_add x i.val)
    (fun i j a b => Subtype.ext (edge_inj x hi 0 i.val j.val a b)) (fun v i => near x S v i.val)
    (fun v i => (targets t (pairs x v)).image fun a => vertex x v i.val - a)
    (fun v i j k => near_mem x S v _ _ _ (hj i.property) (hj j.property) (hj k.property))
    (fun v _ j k => mem_image.mpr
      ⟨_, target_mem x v j.val k.val, by rw [sub_neg_eq_add, add_assoc]⟩)
    #S #(cloud x S) R (fun v => #(J.image fun i => (vertex x v i, (vertex x (v + 1) i).1)))
    (fun v => #(J.image (Prod.fst ∘ vertex x v))) (fun v => #(pairs x v) ^ t)
    (card_pos.mpr hs) (by rwa [Fintype.card_coe]) hr fun v => ?_
  simp only [Fintype.card_coe]
  have h := orbit_charge (cloud x S) J (vertex x v) (vertex x (v + 1)) #S (hv v) (hv (v + 1))
    (fun i _ j _ => edge_inj x hi v i j) fun i hi j hj => (htr i hi j hj).elim fun σ hσ =>
      ⟨Equiv.arrowCongr σ.symm (Equiv.refl _), Equiv.prodCongr (shift ι _ σ) (shift κ _ σ),
        shift ι _ σ, shift κ _ σ, hσ, fun a ha => closed_cloud x S hc a ha σ,
        fun a ha => hcl a ha σ, fun _ => rfl, fun _ => rfl⟩
  have ht_le : #(targets t (pairs x v)) ≤ #(pairs x v) ^ t := card_image_le.trans (by simp)
  refine ⟨(hv v ▸ card_le_card (s := J.image (vertex x v)) (t := targets t (pairs x v)) fun _ ha =>
      (mem_image.mp ha).elim fun i ⟨_, ha⟩ => ha ▸ eq_neg_of_add_eq_zero_left
        (add_assoc (vertex x v i) _ _ ▸ (cyclic_sum_fin3_eq_zero (fun c => vertex x c i) v).mpr
          (vertex_add x i)) ▸ target_mem x v i i).trans ht_le,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i => ?_⟩
  have hu := hv v ▸ cross_bound (targets t (pairs x v)) J (vertex x v) (fun p hp q hq =>
    (htr p hp q hq).elim fun σ hσ => ⟨shift ι _ σ, shift κ _ σ, hσ ▸ rfl, fun _ hz =>
      (mem_image.mp hz).elim fun g ⟨_, hz⟩ => hz ▸ mem_image.mpr ⟨g ∘ σ, mem_univ _, rfl⟩⟩)
    i.val i.property
  refine ⟨(Nat.mul_le_mul_right _ card_image_le).trans (h.2.2.2.2 i.val i.property).1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)).trans (h.2.2.2.2 i.val i.property).2.1,
    (Nat.mul_le_mul_right _ ?_).trans (h.2.2.2.2 i.val i.property).2.2,
    hu.1.trans ht_le, hu.2.1.trans (Nat.mul_le_mul_right _ ht_le), hu.2.2.trans ht_le⟩ <;>
    simpa only [near, filter_image, Prod.snd_sub, Prod.fst_sub, sub_eq_zero] using card_image_le

/-- Arithmetic triangle removal in products of binary and ternary vector spaces, normalized
by pair sumsets. The three injections enumerate the endpoints of a matching. The subtype
counts **all** triangles on those endpoints. Cubing clears the geometric mean. -/
public theorem mixed_triangle_removal
    (x : Fin 3 → I → (ι → ZMod 2) × (κ → ZMod 3))
    (hi : ∀ v, Function.Injective (x v)) (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0) :
    Fintype.card I ^ 153 ≤
      Fintype.card {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0} ^ 3 *
        (∏ v : Fin 3, #(univ.image (x (v + 1)) + univ.image (x (v + 2)))) ^ 49 := by
  classical
  exact (isEmpty_or_nonempty I).elim (fun _ => by simp) fun _ =>
    remove_orbit_loss (D := 200) fun t =>
      let ⟨S, _, ⟨w, hw⟩, hu, hc, ht⟩ := word_orbit (univ : Finset (Fin t → I))
        univ_nonempty fun _ _ _ => mem_univ _
      let ⟨J, hj, hne, he, hcl, htr⟩ := word_orbit (cloud x S)
        ⟨fun a => ⟨fun _ => w a, hd _⟩, mem_filter.mpr ⟨mem_univ _, fun _ => hw⟩⟩
        (closed_cloud x S hc)
      ⟨#S, #J, by simpa using hu, by simpa [Fintype.card_fun] using J.card_le_univ,
        powered x hi S ⟨w, hw⟩ hc ht J hj hne hcl htr _ (pow_pos (Nat.succ_pos _) _) he⟩

end

end Cslib.GreedySumset
