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
  simp only [excess, cost, card_filter, mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun v hv => ?_
  have he : (univ.filter fun r : Rng p q k l ι κ => hashMap r v = 0) =
      (univ.filter fun M : Matrix (Fin k) ι (ZMod p) => M *ᵥ v.1 = 0) ×ˢ
      (univ.filter fun M : Matrix (Fin l) κ (ZMod q) => M *ᵥ v.2 = 0) := by
    ext r
    simp [hashMap, Prod.ext_iff]
  rw [← card_filter, he]
  simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero] using
    joint_count k l v 0 (mem_erase.mp hv).1

open scoped Classical in
private theorem pick (k l C : ℕ) (W U : J → Finset (Plane p q ι κ)) (hc : 0 < C)
    (h : ∀ i, 2 * (C * cost k l (W i) + cost k l (U i)) ≤ C * (p ^ k * q ^ l)) :
    ∃ (F : Plane p q ι κ →+ Plane p q (Fin k) (Fin l)) (S : Finset J),
      Fintype.card J ≤ 2 * #S ∧ ∀ i ∈ S,
        (∀ v ∈ W i, F v = 0 → v = 0) ∧ #{v ∈ U i | F v = 0} ≤ C := by
  let R := Rng p q k l ι κ
  let D := p ^ k * q ^ l
  let f (i : J) (r : R) := C * excess (W i) r + excess (U i) r
  let bad (i : J) := univ.filter fun r => C ≤ f i r
  have hb (i) : 2 * #(bad i) ≤ Fintype.card R := by
    have hr0 : C * #(bad i) ≤ ∑ r, f i r := mul_card_filter_le_sum univ _ (f i) fun _ _ he => he
    have hr := Nat.mul_le_mul_right D hr0
    have hsum : (∑ r, f i r) * D ≤ Fintype.card R * (C * cost k l (W i) + cost k l (U i)) := by
      simp only [f, sum_add_distrib, ← mul_sum, add_mul, mul_assoc, R, D]
      exact (Nat.add_le_add (Nat.mul_le_mul_left C (total_excess k l (W i)))
        (total_excess k l (U i))).trans_eq (by rw [mul_left_comm C, ← mul_add])
    have hR := Nat.mul_le_mul_left (Fintype.card R) (h i)
    dsimp only [R, D] at hr hsum hR ⊢
    exact Nat.le_of_mul_le_mul_right (by linarith)
      (Nat.mul_pos hc (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k)
        (pow_pos (Fact.out : q.Prime).pos l)))
  obtain ⟨r, S, hs, hi⟩ := avoid bad hb
  refine ⟨hashMap r, S, hs, fun i hmem => ?_⟩
  have hh : C * excess (W i) r + excess (U i) r < C :=
    lt_of_not_ge fun he => hi i hmem (mem_filter.mpr ⟨mem_univ _, he⟩)
  refine ⟨fun v hv he => by_contra fun hn => ?_, ?_⟩
  · have : 0 < excess (W i) r := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨hn, hv⟩, he⟩⟩
    nlinarith
  · have hu : excess (U i) r < C := by omega
    rw [excess, filter_erase, card_erase_eq_ite] at hu
    split at hu <;> omega

omit [Fintype J] in
private theorem diag {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (x y z : J → A) (hd : ∀ i, x i + y i + z i = 0)
    (hi : ∀ i j, x i = x j → y i = y j → i = j)
    (W : J → Finset A) (hw : ∀ i j u, x i + y j + z u = 0 →
      y j - y i ∈ W i ∧ x i - x j ∈ W j ∧ x i - x u ∈ W u)
    (F : A →+ B) (S : Finset J) (hs : ∀ i ∈ S, ∀ v ∈ W i, F v = 0 → v = 0)
    (hx : ∀ i ∈ S, ∀ j ∈ S, F (x i) = F (x j))
    (hy : ∀ i ∈ S, ∀ j ∈ S, F (y i) = F (y j)) :
    ∀ i j u : S, x i + y j + z u = 0 ↔ i = j ∧ j = u := by
  intro i j u
  constructor
  · intro ht
    obtain ⟨hy', hx', hu'⟩ := hw _ _ _ ht
    have ey := sub_eq_zero.mp (hs i i.property _ hy'
      (by rw [map_sub, hy _ j.property _ i.property, sub_self]))
    have ex := sub_eq_zero.mp (hs j j.property _ hx'
      (by rw [map_sub, hx _ i.property _ j.property, sub_self]))
    have eu := sub_eq_zero.mp (hs u u.property _ hu'
      (by rw [map_sub, hx _ i.property _ u.property, sub_self]))
    have e : i = j := Subtype.ext (hi _ _ ex ey.symm)
    rw [ey, eu] at ht
    exact ⟨e, e.symm.trans (Subtype.ext (hi _ _ eu
      (add_left_cancel (add_right_cancel (ht.trans (hd u).symm)))))⟩
  · rintro ⟨rfl, rfl⟩
    exact hd _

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
  let f (i : J) := (F (x i), F (y i))
  let S (c) := T.filter fun i => f i = c
  obtain ⟨c, _, hmax⟩ := exists_max_image univ (fun c => #(S c)) univ_nonempty
  have hh (i) (hi : i ∈ S c) (j) (hj : j ∈ S c) : f i = f j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hx (i) (hi : i ∈ S c) (j) (hj : j ∈ S c) : F (x i) = F (x j) :=
    congrArg Prod.fst (hh i hi j hj)
  have hy (i) (hi : i ∈ S c) (j) (hj : j ∈ S c) : F (y i) = F (y j) :=
    congrArg Prod.snd (hh i hi j hj)
  refine ⟨S c, ?_, diag x y z hd hi W hw F _ (fun i hi => (he i (mem_filter.mp hi).1).1) hx hy, ?_⟩
  · have hT := T.card_le_mul_card_image (f := f) #(S c) (fun b _ => hmax b (mem_univ _))
    have hf : #(T.image f) ≤ (p ^ k * q ^ l) ^ 2 := by
      simpa [Plane, Fintype.card_fun, ZMod.card, sq] using (T.image f).card_le_univ
    rw [mul_assoc]
    exact ht.trans (Nat.mul_le_mul_left _ (hT.trans (Nat.mul_le_mul_left _ hf)))
  · rcases (S c).eq_empty_or_nonempty with h0 | ⟨u, hmem⟩
    · simp [h0]
    refine (card_le_card_of_injOn (· + z u) (fun w hw' => ?_)
      fun _ _ _ _ h => add_right_cancel h).trans (he u (mem_filter.mp hmem).1).2
    obtain ⟨_, hi', _, hj', rfl⟩ := mem_add.mp hw'
    obtain ⟨i, hi'', rfl⟩ := mem_image.mp hi'
    obtain ⟨j, hj'', rfl⟩ := mem_image.mp hj'
    refine mem_filter.mpr ⟨hu i j u, ?_⟩
    rw [map_add, map_add, hx i hi'' u hmem, hy j hj'' u hmem, ← map_add, ← map_add, hd, map_zero]

/-! ## The induced bound applied to one hash fiber -/

open scoped Classical in
private theorem extraction_six {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    (k l C : ℕ) (x y z : J → Plane 2 3 ι κ)
    (hd : ∀ i, x i + y i + z i = 0)
    (hi : ∀ i j, x i = x j → y i = y j → i = j)
    (W U : J → Finset (Plane 2 3 ι κ)) (hw : ∀ i j u, x i + y j + z u = 0 →
      y j - y i ∈ W i ∧ x i - x j ∈ W j ∧ x i - x u ∈ W u)
    (hu : ∀ i j u, x i + y j + z u ∈ U u)
    (hc : 0 < C)
    (h : ∀ i, 2 * (C * cost k l (W i) + cost k l (U i)) ≤ C * (2 ^ k * 3 ^ l)) :
    Fintype.card J ^ 50 ≤ (2 * (2 ^ k * 3 ^ l) ^ 2) ^ 50 * C ^ 49 := by
  obtain ⟨S, hs, hdiag, hS⟩ := local_extraction k l C x y z hd hi W U hw hu hc h
  have hr := mixed_pow_le (fun i : S => x i) (fun i => y i) (fun i => z i)
    (S.image x + S.image y) (fun i j => add_mem_add (mem_image_of_mem _ i.property)
      (mem_image_of_mem _ j.property)) hdiag (a := 23) (b := 24) (d := 2)
    (lowDegMonomialCount_pow_le_of_weight (u := 1) (v := 2) (by decide) (by decide))
    (lowDegMonomialCount_pow_le_of_weight (u := 3) (v := 5) (by decide) (by decide))
  have hhalf : #S ^ 50 ≤ #(S.image x + S.image y) ^ 49 :=
    (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp (by
      simpa only [← pow_mul, Fintype.card_coe] using hr)
  rw [mul_right_comm] at hs
  refine (Nat.pow_le_pow_left hs 50).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (hhalf.trans (Nat.pow_le_pow_left hS 49))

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
    (h : ∀ r, chunk w r = chunk z r) : w = z := by
  exact Prod.ext (funext fun ⟨r, i⟩ => congrFun (congrArg Prod.fst (h r)) i)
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
  have hi : Function.Injective (rotated (ι := ι) (κ := κ) c) := fun w z h =>
    chunk_ext fun r => by
      by_cases hc : c = 1 <;> simpa [rotated, hc] using congrFun h (r + c)
  have haxis (P : Triple ι κ → Prop) (Q : Plane 2 3 ι κ → Prop)
      [DecidablePred P] [DecidablePred Q] (h : ∀ w, P w → ∀ v, Q (rotated c w v)) :
      #{w ∈ (box c V).erase 0 | P w} ≤ ∏ v, #{a ∈ V v | Q a} := by
    rw [← Fintype.card_piFinset]
    refine card_le_card_of_injOn (rotated c) (fun w hw => ?_) hi.injOn
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact Fintype.mem_piFinset.mpr fun v =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hw).2).2 v, h w he v⟩
  unfold cost budget
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, add_right_comm]
  simp only [sum_const, smul_eq_mul, mul_one]
  refine Nat.add_le_add (Nat.add_le_add
    (by simpa using haxis (fun _ => True) (fun _ => True) (fun _ _ _ => trivial))
    (Nat.mul_le_mul_right _ (haxis _ _ ?_)))
    (Nat.mul_le_mul_right _ (haxis _ _ ?_))
  all_goals
    intro w hw v
    unfold rotated
    split <;> simp [chunk, hw, funext_iff]

open scoped Classical in
private theorem cost_union (k l : ℕ) (X Y : Finset (Triple ι κ)) :
    cost k l (X ∪ Y) ≤ cost k l X + cost k l Y := by
  unfold cost
  rw [erase_union_distrib, ← sum_union_inter]
  exact Nat.le_add_right _ _

-- In block r, send color c to original color r + c.
private def roll (x : Fin 3 → J → Plane 2 3 ι κ) (c : Fin 3) (f : Fin 3 → J) :
    Triple ι κ :=
  (fun ⟨r, i⟩ => (x (r + c) (f r)).1 i, fun ⟨r, j⟩ => (x (r + c) (f r)).2 j)

omit [Fintype ι] [Fintype κ] [Fintype J] in
private theorem roll_eq (x : Fin 3 → J → Plane 2 3 ι κ) (f g h : Fin 3 → J) :
    roll x 0 f + roll x 1 g + roll x 2 h = 0 ↔
      ∀ r, x r (f r) + x (r + 1) (g r) + x (r + 2) (h r) = 0 := by
  suffices roll x 0 f + roll x 1 g + roll x 2 h = 0 ↔
      ∀ r, x (r + 0) (f r) + x (r + 1) (g r) + x (r + 2) (h r) = 0 by simpa using this
  exact ⟨fun e r => congrArg (chunk · r) e, fun he => chunk_ext he⟩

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
  have hz : roll x 2 f = roll x 2 g :=
    add_left_cancel ((hf ▸ hg ▸ roll_diag x hd f).trans (roll_diag x hd g).symm)
  funext r
  have e (c : Fin 3) : x (r + c) (f r) = x (r + c) (g r) := by
    have he : roll x c f = roll x c g := by fin_cases c <;> assumption
    exact congrArg (chunk · r) he
  exact hi _ _ (by simpa using e (0 - r)) (by simpa using e (1 - r))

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

omit [Fintype ι] [Fintype κ] [Fintype J] in
private theorem cycle_eq {A : Type*} [AddCommGroup A]
    (x : Fin 3 → J → A) (r : Fin 3) (i j u : J) :
    x (r + 2) u + x (r + 2 + 1) i + x (r + 2 + 2) j =
      x r i + x (r + 1) j + x (r + 2) u := by
  rw [add_assoc r 2 1, add_assoc r 2 2, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, add_zero, add_assoc, add_comm]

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
  refine ⟨mem_around W 0 f _ fun r => by rw [add_zero]; exact hw _ _ _ _ (ht r),
    mem_around W 1 g _ fun r => ?_, mem_around W 2 h _ fun r => ?_⟩
  · have hd' := (roll_eq x g g g).mp (roll_diag x hd g) r
    have h' := hw _ _ _ _ (by
      rw [add_assoc r 1 1, add_assoc r 1 2, show (1 + 2 : Fin 3) = 0 from rfl,
        add_zero, add_comm, ← add_assoc]
      exact ht r)
    rw [add_assoc r 1 1] at h'
    change -(x (r + 0) (f r) - x (r + 0) (g r)) ∈ _
    rw [add_zero, neg_sub]
    have heq : x r (g r) - x r (f r) = x (r + 2) (h r) - x (r + 2) (g r) := by
      rw [sub_eq_sub_iff_add_eq_add]
      apply add_right_cancel (b := x (r + 1) (g r))
      rw [add_right_comm, add_comm (x (r + 2) (h r)), add_right_comm (x r (f r))]
      exact hd'.trans (ht r).symm
    exact heq ▸ h'
  · have h' := hw _ _ _ _ ((cycle_eq x r (f r) (g r) (h r)).trans (ht r))
    rwa [add_assoc r 2 1, show (2 + 1 : Fin 3) = 0 from rfl] at h'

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
  let T (f : Fin 3 → J) := around W 0 f ∪ around W 1 f ∪ around W 2 f
  rw [← Fintype.card_fin 3, ← Fintype.card_fun]
  refine extraction_six k l C (roll x 0) (roll x 1) (roll x 2)
    (roll_diag x hd) (roll_inj x hd hi) T (around U 2) ?_ ?_ hc ?_
  · intro f g j he
    obtain ⟨h₁, h₂, h₃⟩ := roll_neighbors x hd W hw f g j he
    exact ⟨mem_union_left _ (mem_union_left _ h₁), mem_union_left _ (mem_union_right _ h₂),
      mem_union_right _ h₃⟩
  · refine fun f g j => mem_around U 2 j _ fun r => ?_
    have he := hu (r + 2) (j r) (f r) (g r)
    rw [cycle_eq] at he
    change x (r + 0) (f r) + x (r + 1) (g r) + x (r + 2) (j r) ∈ _
    rwa [add_zero]
  · intro f
    let D (c : Fin 3) := budget k l (fun v => W v (f (v - c)))
    obtain ⟨c, _, hm⟩ := exists_max_image univ D univ_nonempty
    have hb (a : Fin 3) : cost k l (around W a f) ≤ D c :=
      (box_bound k l a _).trans (hm a (mem_univ _))
    refine le_trans ?_ (h (fun v => f (v - c)) (fun v => f (v - 2)))
    refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left C ?_) (box_bound k l 2 _))
    have hc1 := (cost_union k l _ _).trans (Nat.add_le_add (hb 0) (hb 1))
    have hc2 := (cost_union k l _ _).trans (Nat.add_le_add hc1 (hb 2))
    dsimp only [T, D] at hc1 hc2 ⊢
    omega

/-! ## Balancing the two hash sizes -/

-- Each collision count has three possible supports.
private theorem cover_costs {r n m d R P B A Q C : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hR : 0 < R) (hd : d ≤ R * r)
    (hP : 0 < P) (hpb : P ≤ n * B) (hrb : r * B ≤ P * n)
    (ha : 48 * R * P ≤ A * n) (hq : 48 * R * r ≤ Q * P) (hc : m * n ≤ C * r)
    (w wp wq s sp sq : ℕ) (hw : w * n ≤ 3 * d) (hwp : wp * r * n ≤ 3 * d * P)
    (hwq : wq * P ≤ 3 * d) (hs : s ≤ m) (hsp : sp * n ≤ m * B) (hsq : sq * B ≤ m) :
    2 * (C * (w + wp * Q + wq * A) + (s + sp * Q + sq * A)) ≤ C * (A * Q) := by
  have htr : 48 * R * r ≤ A * Q * n := by
    have : P ≤ A * n := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 48) hR)).trans ha
    exact hq.trans ((Nat.mul_le_mul_left _ this).trans_eq (by ring))
  have hw' : 12 * w ≤ A * Q :=
    Nat.le_of_mul_le_mul_right (by linarith only [hw, hd, htr, Nat.zero_le d]) hn
  have hp' : 12 * wp ≤ A := Nat.le_of_mul_le_mul_right
    (by linarith only [hwp, Nat.mul_le_mul_right P hd, Nat.mul_le_mul_right r ha,
      Nat.zero_le (d * P)]) (Nat.mul_pos hr hn)
  have hq' : 12 * wq ≤ Q :=
    Nat.le_of_mul_le_mul_right (by linarith only [hwq, hd, hq, Nat.zero_le d]) hP
  have hs' : 12 * s ≤ C * (A * Q) := Nat.le_of_mul_le_mul_right
    (by linarith only [Nat.mul_le_mul_right n hs, hc, Nat.mul_le_mul_left C htr,
      Nat.mul_le_mul_right (C * r) hR, Nat.zero_le (C * r)]) hn
  have hsp' : 12 * sp ≤ C * A := Nat.le_of_mul_le_mul_right
    (by linarith only [Nat.mul_le_mul_right r hsp, Nat.mul_le_mul_left m hrb,
      Nat.mul_le_mul_right P hc, Nat.mul_le_mul_right r (Nat.mul_le_mul_left C ha),
      Nat.mul_le_mul_right (C * P * r) hR, Nat.zero_le (C * P * r)]) (Nat.mul_pos hr hn)
  have hsq' : 12 * sq ≤ C * Q := Nat.le_of_mul_le_mul_right
    (by linarith only [Nat.mul_le_mul_left sq hpb, Nat.mul_le_mul_right n hsq, hc,
      Nat.mul_le_mul_left C hq, Nat.mul_le_mul_right (C * r) hR, Nat.zero_le (C * r)]) hP
  linarith only [Nat.mul_le_mul_left C hw', Nat.mul_le_mul_right (C * Q) hp',
    Nat.mul_le_mul_right (C * A) hq', hs', Nat.mul_le_mul_right Q hsp',
    Nat.mul_le_mul_right A hsq', Nat.zero_le (C * A * Q)]

-- Cancel the powers of the orbit size. A factor with power 51 on the
-- right cancels one with power 50 on the left, leaving one copy of r.
private theorem cancel_extraction {r n m U C M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hu : U * n ≤ M ^ 2 * r) (hc : C * r ≤ 2 * (m * n))
    (h : r ^ 50 ≤ (2 * U ^ 2) ^ 50 * C ^ 49) :
    n ^ 51 ≤ (2 * M) ^ 200 * r * m ^ 49 := by
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos hn) : 0 < r ^ 99 * n ^ 49)
  calc
    _ = r ^ 50 * (n ^ 100 * r ^ 49) := by ring
    _ ≤ (2 * U ^ 2) ^ 50 * C ^ 49 * (n ^ 100 * r ^ 49) := by gcongr
    _ = 2 ^ 50 * (U * n) ^ 100 * (C * r) ^ 49 := by ring
    _ ≤ 2 ^ 50 * (M ^ 2 * r) ^ 100 * (2 * (m * n)) ^ 49 := by gcongr
    _ = 2 ^ 99 * (M ^ 200 * r ^ 100 * m ^ 49 * n ^ 49) := by ring
    _ ≤ 2 ^ 200 * (M ^ 200 * r ^ 100 * m ^ 49 * n ^ 49) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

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
  have hrn : r ≤ n ^ 2 := Nat.le_of_mul_le_mul_right
    (hrb.trans ((Nat.mul_le_mul_right n hpb).trans_eq (by ring)))
    (Nat.pos_of_mul_pos_left (hP.trans_le hpb))
  have hpos := Nat.mul_pos (by decide : 0 < 48) hR
  obtain ⟨k, ha, ha'⟩ := round_pow_mul (x := 48 * R * P) (by decide : 1 < 2) hn
    (hnp.trans (Nat.le_mul_of_pos_left P hpos))
  obtain ⟨l, hq, hq'⟩ := round_pow_mul (x := 48 * R * r) (by decide : 1 < 3) hP
    (hpr.trans (Nat.le_mul_of_pos_left r hpos))
  obtain ⟨j, hc, hc'⟩ := round_pow_mul (x := m * n) (by decide : 1 < 2) hr
    (hrn.trans (by rw [sq]; exact Nat.mul_le_mul_right n hm))
  rw [show 256 * R = 2 * (128 * R) by ring]
  refine ⟨k, l, 2 ^ j, Nat.pow_pos (by decide),
    cover_costs hn hr hR hd hP hpb hrb ha.le hq.le hc.le, cancel_extraction hn hr ?_ hc'⟩
  exact Nat.le_of_mul_le_mul_right
    (by linarith only [Nat.mul_le_mul ha' hq', Nat.zero_le (R ^ 2 * r * P)]) hP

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
  obtain ⟨k, l, C, hc, hcst, hres⟩ := removal_parameters (Nat.pow_pos h)
    (by simpa using prod_le_prod (s := univ) fun v _ => (hb v).1) (pow_pos hR _)
    ((Nat.pow_le_pow_left he 3).trans_eq (mul_pow _ _ _))
    (by simpa using prod_le_prod (s := univ) fun v _ => (hb v).2.1)
    (by simpa using prod_le_prod (s := univ) fun v _ => (hb v).2.2.1)
    (by simpa [prod_mul_distrib, hshift] using prod_le_prod (s := univ) fun v _ => (hb v).2.2.2.1)
    (by simpa [prod_mul_distrib, hshift] using
      prod_le_prod (s := univ) fun v _ => (hb v).2.2.2.2.1)
  refine hres (cube_bound k l C x hd hi W U hw hu hc fun f g => ?_)
  have ha v := (hb v).2.2.2.2.2 (f v)
  have hs v := (hb v).2.2.2.2.2 (g v)
  unfold budget
  rw [mul_add 3, mul_add 3, ← mul_assoc 3 _ (3 ^ l), ← mul_assoc 3 _ (2 ^ k)]
  refine hcst _ _ _ _ _ _ ?_ ?_ ?_ (prod_le_prod fun v _ => (hs v).2.2.2.1)
    (by simpa [prod_mul_distrib] using prod_le_prod (s := univ) fun v _ => (hs v).2.2.2.2.1)
    (by simpa [prod_mul_distrib] using prod_le_prod (s := univ) fun v _ => (hs v).2.2.2.2.2)
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by
      simpa [prod_mul_distrib] using prod_le_prod (s := univ) fun v _ => (ha v).1)
  · rw [mul_assoc 3, mul_assoc 3, mul_assoc 3]
    exact Nat.mul_le_mul_left _ (by
      simpa [prod_mul_distrib] using prod_le_prod (s := univ) fun v _ => (ha v).2.1)
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by
      simpa [prod_mul_distrib] using prod_le_prod (s := univ) fun v _ => (ha v).2.2.1)

end

/-! ## Counting on transitive sets -/

section

variable {α β δ : Type*} [DecidableEq β] [DecidableEq δ]

/-- Count competitors in the entire invariant set, including other orbits. -/
private theorem fiber_pack (E J : Finset α) (f : α → β)
    (rot : ∀ x ∈ J, ∀ y ∈ J, ∃ σ : Equiv.Perm α,
      ∀ a ∈ E, f a = f x → σ a ∈ E ∧ f (σ a) = f y) (x : α) (hx : x ∈ J) :
    #{a ∈ E | f a = f x} * #(J.image f) ≤ #E := by
  classical
  have h (b) (hb : b ∈ J.image f) : #{a ∈ E | f a = f x} ≤ #{a ∈ E | f a = b} := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨σ, hσ⟩ := rot x hx y hy
    exact card_le_card_of_injOn σ
      (fun a ha => mem_filter.mpr (hσ a (mem_filter.mp ha).1 (mem_filter.mp ha).2))
      σ.injective.injOn
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum h).trans ?_
  simp only [card_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_image, sum_boole, Nat.cast_id]
  exact card_filter_le _ _

/-- The number of possibilities for the remaining coordinates decreases
when more of the initial coordinates are fixed, on a transitive orbit. -/
private theorem orbit_increment {κ : Type*} [DecidableEq κ] (J : Finset α)
    (f : α → β) (g : α → δ) (h : δ → κ)
    (det : ∀ x ∈ J, ∀ y ∈ J, f x = f y → h (g x) = h (g y))
    (inj : ∀ x ∈ J, ∀ y ∈ J, f x = f y → g x = g y → x = y)
    (rot : ∀ x ∈ J.image g, ∀ y ∈ J.image g, ∃ σ : Equiv.Perm δ,
      ∀ a ∈ J.image g, h a = h x → σ a ∈ J.image g ∧ h (σ a) = h y) :
    #J * #(J.image (h ∘ g)) ≤ #(J.image f) * #(J.image g) := by
  classical
  have hb (b) (hb : b ∈ J.image f) : #{a ∈ J | f a = b} * #(J.image (h ∘ g)) ≤ #(J.image g) := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    rw [← image_image]
    refine (Nat.mul_le_mul_right _ (card_le_card_of_injOn g
      (fun a ha => mem_filter.mpr ⟨mem_image_of_mem g (mem_filter.mp ha).1,
        det _ (mem_filter.mp ha).1 _ hx (mem_filter.mp ha).2⟩)
      fun a ha b hb he => inj _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)).trans
      (fiber_pack _ _ h rot _ (mem_image_of_mem g hx))
  have := sum_le_sum hb
  rwa [← sum_mul, ← card_eq_sum_card_image, sum_const, smul_eq_mul] at this

end

/-! ## Projections of marked triangles -/

section

variable {α X B C : Type*} [DecidableEq X] [DecidableEq B] [DecidableEq C]

-- Lift transitivity from the edges to the image of a pair of projections.
omit [DecidableEq X] [DecidableEq B] [DecidableEq C] in
private theorem pair_rotation {A D : Type*} [DecidableEq A] [DecidableEq D]
    (J : Finset α) (g : α → A × D)
    (h : ∀ i ∈ J, ∀ j ∈ J, ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm A) (ψ : Equiv.Perm D),
      σ i = j ∧ (∀ a ∈ J, σ a ∈ J) ∧ ∀ a, g (σ a) = (τ (g a).1, ψ (g a).2)) :
    ∀ i ∈ J.image g, ∀ j ∈ J.image g, ∃ σ : Equiv.Perm (A × D),
      ∀ a ∈ J.image g, a.1 = i.1 → σ a ∈ J.image g ∧ (σ a).1 = j.1 := by
  intro i hi j hj
  obtain ⟨i, hi0, rfl⟩ := mem_image.mp hi
  obtain ⟨j, hj0, rfl⟩ := mem_image.mp hj
  obtain ⟨σ, τ, ψ, rfl, hJ, he⟩ := h i hi0 j hj0
  refine ⟨τ.prodCongr ψ, fun a ha e => ?_⟩
  obtain ⟨a, ha0, rfl⟩ := mem_image.mp ha
  exact ⟨mem_image.mpr ⟨_, hJ _ ha0, he a⟩,
    (congrArg τ e).trans (congrArg Prod.fst (he i).symm)⟩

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
  have hq : #J * u ≤ #(J.image p) * #(J.image q) := by
    rw [← hx]
    refine orbit_increment J p q Prod.fst (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun i hi j hj hp hq => inj i hi j hj (Prod.mk.inj hp).1
        (Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hq).2))
      (pair_rotation J q fun i hi j hj => by
        obtain ⟨σ, τ, _, ψ, he, _, hJ, hs, ht⟩ := rot i hi j hj
        exact ⟨σ, τ, ψ, he, hJ, fun a => by simp only [q, hs, ht]⟩)
  refine ⟨by rw [← hx]; simpa only [image_image, Function.comp_def, p] using
      (card_image_le (s := J.image p) (f := Prod.fst)),
    card_image_le,
    by rw [← hx, ← card_product]
       exact card_le_card (image_subset_iff.mpr fun a ha =>
         mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩),
    by rw [← hy]
       refine orbit_increment J p y Prod.fst (fun _ _ _ _ h => (Prod.mk.inj h).2)
         (fun i hi j hj h => inj _ hi _ hj (Prod.mk.inj h).1)
         (pair_rotation J y fun i hi j hj => ?_)
       obtain ⟨σ, _, φ, ψ, he, _, hJ, _, ht⟩ := rot i hi j hj
       exact ⟨σ, φ, ψ, he, hJ, ht⟩,
    fun i hi => ?_⟩
  have move : ∀ j ∈ J, ∀ k ∈ J, ∃ σ : Equiv.Perm α,
      (∀ a ∈ E, x a = x j → σ a ∈ E ∧ x (σ a) = x k) ∧
      (∀ a ∈ E, p a = p j → σ a ∈ E ∧ p (σ a) = p k) ∧
      (∀ a ∈ E, q a = q j → σ a ∈ E ∧ q (σ a) = q k) := by
    intro j hj k hk
    obtain ⟨σ, _, _, _, rfl, hE, _, hs, ht⟩ := rot j hj k hk
    refine ⟨σ, fun a ha e => ⟨hE a ha, by rw [hs, hs, e]⟩, ?_, ?_⟩ <;>
      intro a ha e <;> refine ⟨hE a ha, ?_⟩ <;> simp [p, q] at e <;> simp [p, q, hs, ht, e]
  have hp := fiber_pack E J p (fun j hj k hk => (move j hj k hk).imp fun _ h => h.2.1) i hi
  have hr := fiber_pack E J q (fun j hj k hk => (move j hj k hk).imp fun _ h => h.2.2) i hi
  simp only [q, Prod.mk.injEq] at hr
  refine ⟨hx ▸ fiber_pack E J x (fun j hj k hk => (move j hj k hk).imp fun _ h => h.1) i hi,
    ?_, by simpa only [p, Prod.mk.injEq, filter_filter] using hp⟩
  rw [filter_filter, mul_assoc]
  exact (Nat.mul_le_mul_left _ hq).trans (by
    rw [mul_left_comm, mul_comm]
    exact Nat.mul_le_mul_right _ hr)

end

/-! ## Translating the two kinds of competitors -/

section

variable {B C : Type*} [AddGroup B] [AddGroup C] [DecidableEq B] [DecidableEq C]

private theorem neighbor_translate {α : Type*} (F : Finset α) (y : α → B × C) (i : α) :
    let W := F.image fun a => y a - y i
    #W ≤ #F ∧ #{v ∈ W | v.2 = 0} ≤ #{a ∈ F | (y a).2 = (y i).2} ∧
      #{v ∈ W | v.1 = 0} ≤ #{a ∈ F | (y a).1 = (y i).1} := by
  dsimp only
  refine ⟨card_image_le, ?_, ?_⟩ <;>
    simp only [filter_image, Prod.snd_sub, Prod.fst_sub, sub_eq_zero] <;> exact card_image_le

private theorem cross_bound (U X : Finset (B × C))
    (rot : ∀ x ∈ X, ∀ y ∈ X, ∃ (φ : Equiv.Perm B) (ψ : Equiv.Perm C),
      (φ x.1, ψ x.2) = y ∧ ∀ a ∈ U, (φ a.1, ψ a.2) ∈ U)
    (i : B × C) (hi : i ∈ X) :
    let V := U.image fun a => i - a
    #V ≤ #U ∧ #{v ∈ V | v.2 = 0} * #X ≤ #U * #(X.image Prod.fst) ∧
      #{v ∈ V | v.1 = 0} * #(X.image Prod.fst) ≤ #U := by
  have both : (#{a ∈ U | a.1 = i.1} * #(X.image Prod.fst) ≤ #U) ∧
      (#{a ∈ U | a.2 = i.2} * #(X.image Prod.snd) ≤ #U) := by
    constructor <;> refine fiber_pack U X _ ?_ i hi
    all_goals
      intro x hx y hy
      obtain ⟨φ, ψ, rfl, h⟩ := rot _ hx _ hy
      refine ⟨φ.prodCongr ψ, fun a ha he => ⟨h a ha, ?_⟩⟩
      first | exact congrArg φ he | exact congrArg ψ he
  dsimp only
  refine ⟨card_image_le, ?_, ?_⟩
  · simp only [filter_image, Prod.snd_sub, sub_eq_zero, eq_comm (a := i.2)]
    refine (Nat.mul_le_mul card_image_le (card_le_card subset_product)).trans ?_
    rw [card_product, mul_comm #(X.image Prod.fst), ← mul_assoc]
    exact Nat.mul_le_mul_right _ both.2
  · simp only [filter_image, Prod.fst_sub, sub_eq_zero, eq_comm (a := i.1)]
    exact (Nat.mul_le_mul_right _ card_image_le).trans both.1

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
  unfold vertex
  rw [← map_add, ← map_add]
  exact (congrArg (flatten t) (funext fun a => (w a).property)).trans (map_zero _)

private theorem edge_inj (x : Fin 3 → I → V ι κ) (hi : ∀ v, Function.Injective (x v))
    (v : Fin 3) (a b : Fin t → Edges x)
    (h : vertex x v a = vertex x v b) (h' : vertex x (v + 1) a = vertex x (v + 1) b) : a = b := by
  have h'' : vertex x (v + 2) a = vertex x (v + 2) b := by
    have ha := (cyclic_sum_fin3_eq_zero (fun i => vertex x i a) v).mpr (vertex_add x a)
    have hb := (cyclic_sum_fin3_eq_zero (fun i => vertex x i b) v).mpr (vertex_add x b)
    rw [h, h'] at ha
    exact add_left_cancel (ha.trans hb.symm)
  funext j
  refine Subtype.ext (funext fun i => ?_)
  have e : vertex x i a = vertex x i b := by
    rcases (show i = v ∨ i = v + 1 ∨ i = v + 2 by omega) with rfl | rfl | rfl <;> assumption
  exact hi i (congrFun ((flatten t).injective e) j)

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
  let f (i : Fin t → I) := flatten t (x v ∘ i)
  have h : J.image (vertex x v) = S.image f := by
    refine Subset.antisymm (image_subset_iff.mpr fun i hi =>
      mem_image_of_mem f ((mem_filter.mp (hj hi)).2 v)) (image_subset_iff.mpr fun i hmem => ?_)
    obtain ⟨j, hj'⟩ := hne
    obtain ⟨σ, rfl⟩ := ht (idx v j) ((mem_filter.mp (hj hj')).2 v) i hmem
    exact mem_image.mpr ⟨_, hc j hj' σ, rfl⟩
  rw [h]
  exact card_image_of_injective _ fun a b e =>
    funext fun i => hi v (congrFun ((flatten t).injective e) i)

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
  -- Splice three words coordinatewise. Their marginals stay in the original orbit.
  let f (a : Fin t) (c : Fin 3) :=
    if c = v then idx c i a else if c = v + 1 then idx c j a else idx c u a
  unfold vertex at h
  rw [← map_add, ← map_add, map_eq_zero_iff _ (flatten t).injective] at h
  have he (a) : x 0 (f a 0) + x 1 (f a 1) + x 2 (f a 2) = 0 :=
    (cyclic_sum_fin3_eq_zero (fun c => x c (f a c)) v).mp (by
      simpa [f, idx, show v + 1 ≠ v by omega, show v + 2 ≠ v by omega,
        show v + 2 ≠ v + 1 by omega] using congrFun h a)
  let w : Fin t → Edges x := fun a => ⟨f a, he a⟩
  have hw : w ∈ cloud x S := mem_filter.mpr ⟨mem_univ _, fun c => by
    change (fun a => f a c) ∈ S
    unfold f
    split_ifs
    · exact (mem_filter.mp hi).2 _
    · exact (mem_filter.mp hj).2 _
    · exact (mem_filter.mp hu).2 _⟩
  refine mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, ?_⟩, ?_⟩ <;>
    simp [vertex, w, f, idx, show v + 1 ≠ v by omega]

private def pairs (x : Fin 3 → I → V ι κ) (v : Fin 3) :=
  univ.image (x (v + 1)) + univ.image (x (v + 2))

private noncomputable def targets (t : ℕ) (N : Finset (V ι κ)) :=
  univ.image fun g : Fin t → N => flatten t (fun a => -(g a).val)

private theorem target_mem (x : Fin 3 → I → V ι κ) (v : Fin 3)
    (i j : Fin t → Edges x) :
    -(vertex x (v + 1) i + vertex x (v + 2) j) ∈ targets t (pairs x v) := by
  refine mem_image.mpr ⟨fun a => ⟨x (v + 1) ((i a).val (v + 1)) + x (v + 2) ((j a).val (v + 2)),
    add_mem_add (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))⟩,
    mem_univ _, ?_⟩
  unfold vertex
  rw [← map_add, ← map_neg]
  rfl

private theorem target_rot (x : Fin 3 → I → V ι κ) (v : Fin 3)
    (J : Finset (Fin t → Edges x))
    (ht : ∀ i ∈ J, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin t), i ∘ σ = j)
    (i) (hi : i ∈ J) :
    let X := J.image (vertex x v)
    let U := (targets t (pairs x v)).image fun a => vertex x v i - a
    #U ≤ #(pairs x v) ^ t ∧
      #{w ∈ U | w.2 = 0} * #X ≤ #(pairs x v) ^ t * #(X.image Prod.fst) ∧
      #{w ∈ U | w.1 = 0} * #(X.image Prod.fst) ≤ #(pairs x v) ^ t := by
  have hu : #(targets t (pairs x v)) ≤ #(pairs x v) ^ t := card_image_le.trans (by simp)
  have h := cross_bound (targets t (pairs x v)) (J.image (vertex x v)) (fun a ha b hb => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    obtain ⟨σ, rfl⟩ := ht p hp q hq
    refine ⟨shift ι _ σ, shift κ _ σ, rfl, fun z hz => ?_⟩
    obtain ⟨g, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨g ∘ σ, mem_univ _, rfl⟩) _ (mem_image_of_mem _ hi)
  exact ⟨h.1.trans hu, h.2.1.trans (Nat.mul_le_mul_right _ hu), h.2.2.trans hu⟩

-- Remove the histogram and orbit losses simultaneously.
private theorem remove_orbit_loss {m T M D : ℕ}
    (h : ∀ t : ℕ, ∃ u j : ℕ, m ^ t ≤ (t + 1) ^ m * u ∧ j ≤ T ^ t ∧
      (u ^ 3) ^ 51 ≤ (256 * ((t + 1) ^ T) ^ 3) ^ D * (j ^ 3) * (M ^ t) ^ 49) :
    m ^ 153 ≤ T ^ 3 * M ^ 49 := by
  refine remove_loss (C := 256) (d := m * 153 + (1 + T * 3) * D) fun t => ?_
  obtain ⟨u, j, hu, hj, h'⟩ := h t
  rw [pow_right_comm m, mul_pow (T ^ 3), pow_right_comm T, pow_right_comm M]
  have h₁ : t + 1 ≤ 256 * (t + 1) := by omega
  have h₂ : 256 * ((t + 1) ^ T) ^ 3 ≤ (256 * (t + 1)) ^ (1 + T * 3) := by
    rw [pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ _) _)
  refine (Nat.pow_le_pow_left hu 153).trans ?_
  rw [mul_pow, ← pow_mul, show u ^ 153 = (u ^ 3) ^ 51 by rw [← pow_mul]]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h').trans ?_
  rw [pow_add, pow_mul _ (1 + T * 3), mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h₂ D)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hj 3)))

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
  let X v := J.image (vertex x v)
  let P v := #(J.image fun i => (vertex x v i, (vertex x (v + 1) i).1))
  let B v := #((X v).image Prod.fst)
  let U v i := (targets t (pairs x v)).image fun a => vertex x v i - a
  rw [← Fintype.card_coe J, ← prod_pow]
  refine join_bound (J := ↥J) (fun v i => vertex x v i.val) (fun i => vertex_add x i.val)
    (fun i j a b => Subtype.ext (edge_inj x hi 0 i.val j.val a b))
    (fun v i => near x S v i.val) (fun v i => U v i.val)
    (fun v i j k => near_mem x S v i.val j.val k.val (hj i.prop) (hj j.prop) (hj k.prop))
    (fun v i j k => mem_image.mpr ⟨_, target_mem x v j.val k.val,
      by rw [sub_neg_eq_add, add_assoc]⟩)
    #S #(cloud x S) R P B (fun v => #(pairs x v) ^ t) (card_pos.mpr hs)
    (by rwa [Fintype.card_coe]) hr fun v => ?_
  simp only [Fintype.card_coe]
  have h := orbit_charge (cloud x S) J (vertex x v) (vertex x (v + 1)) #S (hv v) (hv (v + 1))
    (fun i _ j _ => edge_inj x hi v i j) fun i hi j hj => by
      obtain ⟨σ, rfl⟩ := htr i hi j hj
      exact ⟨Equiv.arrowCongr σ.symm (Equiv.refl _),
        Equiv.prodCongr (shift ι _ σ) (shift κ _ σ), shift ι _ σ, shift κ _ σ, rfl,
        fun a ha => closed_cloud x S hc a ha σ, fun a ha => hcl a ha σ, fun _ => rfl,
        fun _ => rfl⟩
  rw [show B (v + 1) = #(J.image fun i => (vertex x (v + 1) i).1) by
    unfold B X; rw [image_image]; rfl]
  refine ⟨?_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i => ?_⟩
  · rw [← hv v]
    refine (card_le_card (t := targets t (pairs x v)) fun a ha => ?_).trans
      (card_image_le.trans (by simp))
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have h0 := (cyclic_sum_fin3_eq_zero (fun c => vertex x c i) v).mpr (vertex_add x i)
    rw [add_assoc] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact target_mem x v i i
  · have hn := h.2.2.2.2 i.val i.prop
    have hd := neighbor_translate {a ∈ cloud x S | vertex x v a = vertex x v i.val}
      (vertex x (v + 1)) i.val
    have hu := target_rot x v J htr i.val i.prop
    dsimp only at hu
    rw [hv v] at hu
    exact ⟨(Nat.mul_le_mul_right _ hd.1).trans hn.1,
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd.2.1)).trans hn.2.1,
      (Nat.mul_le_mul_right _ hd.2.2).trans hn.2.2, hu⟩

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
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    refine remove_orbit_loss (D := 200) fun t => ?_
    obtain ⟨S, _, hs, hu, hc, ht⟩ := word_orbit (univ : Finset (Fin t → I))
      univ_nonempty (fun _ _ _ => mem_univ _)
    have hn : (cloud x S).Nonempty := by
      obtain ⟨w, hw⟩ := hs
      exact ⟨fun a => ⟨fun _ => w a, hd _⟩, mem_filter.mpr ⟨mem_univ _, fun _ => hw⟩⟩
    obtain ⟨J, hj, hne, he, hcl, htr⟩ := word_orbit (cloud x S) hn (closed_cloud x S hc)
    refine ⟨#S, #J, ?_, ?_,
      powered x hi S hs hc ht J hj hne hcl htr _ (pow_pos (Nat.succ_pos _) _) he⟩
    · simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hu
    · simpa only [Fintype.card_fun, Fintype.card_fin] using J.card_le_univ

end

end Cslib.GreedySumset
