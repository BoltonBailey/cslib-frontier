/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Combinatorics.Additive.GreedySumset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic triangles and induced matchings modulo four

An original finite transfer for arithmetic triangle removal, in the direction suggested
by [Fox and Lovász, Section 4][FoxLovasz2016]. The additive group of a vector space over
the four-element field has exponent two. Here the ambient group has exponent four.

## Main results

* `Cslib.QuotientIsolation.four_transfer` bounds the matching size in terms of the total
  triangle count and induced matching sizes in two smaller groups. The losses are
  polynomial in the length of a tensor power for each fixed input.

## Proof

Partition words of triangles by their histograms. Maximize the product of three projection
sizes before maximizing cell size. Each projection records one vertex and the parities
of all three vertices. Rotate three copies to equalize the projection sizes. At each marked
vertex, short lists now suffice to exclude competing triangles even from other cells.

Test the low and upper digits with one unit triangular transformation. After fixing the
common prefixes, every possible cross triangle agrees with each of its marks on all
three parities. This fixes its carries. An induced binary matching can therefore separate
any extra upper digits. Compress the remaining coordinates and cancel the costs.

This transfer does not assume or prove estimates on the growth of induced matchings.
-/

open Finset
namespace Cslib.QuotientIsolation

/-! ## Isolation lists -/

section

variable {E X L : Type*} [DecidableEq X] [DecidableEq L]

private def view (x : Fin 3 → E → X) (q : E → L) (v : Fin 3) (e : E) := (x v e, q e)

private def size (x : Fin 3 → E → X) (q : E → L) (K : Finset E) (v : Fin 3) :=
  #(K.image (view x q v))

variable [DecidableEq E]

private def low (x : Fin 3 → E → X) (q : E → L) (J : Finset E)
    (v : Fin 3) (i : E) (K : Finset E) : Finset L :=
  if size x q K v ≤ size x q J v then
    ((K.filter fun a => x v a = x v i).image q).erase (q i)
  else ∅

private def high (x : Fin 3 → E → X) (q : E → L) (J : Finset E)
    (v : Fin 3) (i : E) (K : Finset E) : Finset E :=
  if #K ≤ #J ∧ size x q J v = size x q K v then
    (K.filter fun a => view x q v a = view x q v i).erase i
  else ∅

omit [DecidableEq E] in
private theorem forced (x : Fin 3 → E → X) (q : E → L) (J K : Finset E) (hj : J.Nonempty)
    (hm : (∏ v, size x q K v) ≤ (∏ v, size x q J v))
    (eq : ∀ v, ∀ i ∈ J, ∀ a ∈ K, x v i = x v a → q i = q a → size x q J v = size x q K v)
    (i : Fin 3 → E) (hi : ∀ v, i v ∈ J) (a : E) (ha : a ∈ K)
    (hx : ∀ v, x v (i v) = x v a) (hl : ∀ v, q a ∉ low x q J v (i v) K) :
    ∀ v, size x q J v = size x q K v ∧ q (i v) = q a := by
  have hh (v) (h : size x q K v ≤ size x q J v) : q (i v) = q a := by_contra fun hne => hl v <| by
    rw [low, ite_eq_left h]
    exact mem_erase.mpr ⟨Ne.symm hne, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, (hx v).symm⟩, rfl⟩⟩
  have hle (v) : size x q J v ≤ size x q K v :=
    (le_total (size x q K v) _).elim (fun h => (eq v _ (hi v) _ ha (hx v) (hh v h)).le) id
  intro v
  have h : size x q K v ≤ size x q J v := by
    by_contra! h
    exact hm.not_gt <|
      prod_lt_prod₀ (fun _ _ => card_pos.mpr (hj.image _)) (fun a _ => hle a) ⟨v, mem_univ _, h⟩
  exact ⟨eq v _ (hi v) _ ha (hx v) (hh v h), hh v h⟩

omit [DecidableEq E] in
/-- Given a maximizing cell, choose two lists per edge and color. The first rules out
incorrect quotient labels. Once labels agree, only the second list of full edges remains.
The fiber hypotheses come from transitivity with `u` vertices per color.
The product of projection sizes takes priority over edge count. -/
private theorem isolation_lists (x : Fin 3 → E → X) (q : E → L) (F : Finset (Finset E))
    (J : Finset E) (hj : J ∈ F) (hn : J.Nonempty) (u : ℕ)
    (hm : ∀ K ∈ F,
      (∏ v, #(K.image fun e => (x v e, q e))) ≤ (∏ v, #(J.image fun e => (x v e, q e))) ∧
      ((∀ v, #(J.image fun e => (x v e, q e)) = #(K.image fun e => (x v e, q e))) → #K ≤ #J))
    (hc : ∀ J ∈ F, ∀ K ∈ F, ∀ v, ∀ i ∈ J, ∀ a ∈ K, x v i = x v a → q i = q a →
      #(J.image fun e => (x v e, q e)) = #(K.image fun e => (x v e, q e)))
    (hl : ∀ K ∈ F, ∀ v i, #((K.filter fun a => x v a = x v i).image q) * u ≤
      #(K.image fun e => (x v e, q e)))
    (hh : ∀ K ∈ F, ∀ v i, #{a ∈ K | (x v a, q a) = (x v i, q i)} *
      #(K.image fun e => (x v e, q e)) ≤ #K) :
    ∃ (A : Fin 3 → E → Finset L) (B : Fin 3 → E → Finset E),
      (∀ v i, q i ∉ A v i ∧ i ∉ B v i ∧
        #(A v i) * u ≤ #F * #(J.image fun e => (x v e, q e)) ∧
        #(B v i) * #(J.image fun e => (x v e, q e)) ≤ #F * #J) ∧
      ∀ K ∈ F, ∀ a ∈ K, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v a) →
        (∀ v, q a ∉ A v (i v)) → (∀ v, q (i v) = q a) ∧
          (∀ v, a ∉ B v (i v) → i v = a) := by
  classical
  refine ⟨fun v i => F.biUnion (low x q J v i), fun v i => F.biUnion (high x q J v i),
    fun v i => ⟨?_, ?_, GreedySumset.card_biUnion_mul_le _ _ _ _ fun K hk => ?_,
      GreedySumset.card_biUnion_mul_le _ _ _ _ fun K hk => ?_⟩, fun K hk a ha i hi hx h => ?_⟩
  · intro h
    obtain ⟨K, _, hk⟩ := mem_biUnion.mp h
    unfold low at hk
    split at hk <;> simp_all only [notMem_erase, notMem_empty]
  · intro h
    obtain ⟨K, _, hk⟩ := mem_biUnion.mp h
    unfold high at hk
    split at hk <;> simp_all only [notMem_erase, notMem_empty]
  · unfold low
    split
    · exact (Nat.mul_le_mul_right _ card_erase_le).trans ((hl K hk v i).trans ‹_›)
    · simp
  · unfold high
    split
    next he =>
      change _ * size x q J v ≤ _
      rw [he.2]
      exact (Nat.mul_le_mul_right _ card_erase_le).trans ((hh K hk v i).trans he.1)
    · simp
  · have hv := forced x q J K hn (hm K hk).1 (hc J hj K hk) i hi a ha hx
      (fun v h' => h v (mem_biUnion.mpr ⟨K, hk, h'⟩))
    refine ⟨fun v => (hv v).2, fun v he => by_contra fun hne => he (mem_biUnion.mpr ⟨K, hk, ?_⟩)⟩
    rw [high, ite_eq_left ⟨(hm K hk).2 fun v => (hv v).1, (hv v).1⟩]
    exact mem_erase.mpr ⟨Ne.symm hne, mem_filter.mpr ⟨ha, Prod.ext (hx v).symm (hv v).2.symm⟩⟩

omit [DecidableEq X] [DecidableEq L] [DecidableEq E] in
/-- A template on the upper digits converts label isolation to an induced matching.
The tag of each vertex depends on the common label. -/
private theorem pack {H : Type*} [AddCommGroup H] {R : Type*}
    (x : Fin 3 → E → X) (q : E → L) (d : L → Fin 3 → X → H)
    (hd : ∀ a, d (q a) 0 (x 0 a) + d (q a) 1 (x 1 a) + d (q a) 2 (x 2 a) = 0)
    (A : Fin 3 → E → Finset L) (B : Fin 3 → E → Finset E) (J S : Finset E)
    (hS : S ⊆ J)
    (hi : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v a) →
      (∀ v, q a ∉ A v (i v)) → (∀ v, q (i v) = q a) ∧ (∀ v, a ∉ B v (i v) → i v = a))
    (hl : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v a) →
      ∀ v, q a ∉ A v (i v))
    (hh : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v a) →
      ∀ v, a ∈ B v (i v) → q (i v) = q a →
      d (q (i v)) (v + 1) (x (v + 1) (i v)) ≠ d (q a) (v + 1) (x (v + 1) a))
    (y : Fin 3 → R → H)
    (ht : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 → i = j ∧ j = k)
    (c : E → R) (hc : ∀ i ∈ S, ∀ v, d (q i) v (x v i) = y v (c i))
    (a : E) (i : Fin 3 → E) (hs : ∀ v, i v ∈ S) (hx : ∀ v, x v (i v) = x v a) :
    ∀ v, i v = a := by
  obtain ⟨hq, he⟩ := hi a i (fun v => hS (hs v)) hx (hl a i hs hx)
  have h (v) : d (q a) v (x v a) = y v (c (i v)) := by rw [← hx v, ← hq v]; exact hc _ (hs v) v
  obtain ⟨h01, h12⟩ := ht _ _ _ (by simpa only [h] using hd a)
  have h0 (v : Fin 3) : c (i v) = c (i 0) := by
    fin_cases v
    exacts [rfl, h01.symm, (h01.trans h12).symm]
  exact fun v => he v fun hm => hh a i hs hx v hm (hq v) (by
    rw [hc _ (hs v), h (v + 1), h0 v, h0 (v + 1)])

/-- Correcting the third high digit by the sum of parities divided by two removes
the carry on a zero-sum triple. -/
private theorem high_digit (a b c : ZMod 4) (h : a + b + c = 0) :
    ((a.val / 2 : ℕ) : ZMod 2) + ((b.val / 2 : ℕ) : ZMod 2) +
      (((c.val / 2 : ℕ) : ZMod 2) +
        (((a.val % 2 + b.val % 2 + c.val % 2) / 2 : ℕ) : ZMod 2)) = 0 := by
  revert a b c
  decide

omit [DecidableEq E] in
/-- Some zero-sum translate of a full-table induced matching captures at least
the average number of indexed triples, counting repetitions. -/
public theorem translate_template {H R : Type*} [AddCommGroup H] [Fintype H]
    [Fintype R] [Nonempty R]
    (S : Finset E) (f : Fin 3 → E → H) (hf : ∀ i, f 0 i + f 1 i + f 2 i = 0)
    (y : Fin 3 → R → H) (ht : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ S, #S * Fintype.card R ≤ #U * Fintype.card H ^ 2 ∧
      ∃ (g : Fin 3 → R → H) (c : E → R),
        (∀ i j k, g 0 i + g 1 j + g 2 k = 0 → i = j ∧ j = k) ∧
        ∀ i ∈ U, ∀ v, f v i = g v (c i) := by
  classical
  let L (i : E) := univ.image fun j => (f 0 i - y 0 j, f 1 i - y 1 j)
  let U (z : H × H) := S.filter fun i => z ∈ L i
  have hl (i) : #(L i) = Fintype.card R := (card_image_of_injective _ fun j k e =>
    ((ht j k k).mp (by
      rw [sub_right_injective (congrArg Prod.fst e)]
      exact (ht k k k).mpr ⟨rfl, rfl⟩)).1).trans card_univ
  obtain ⟨z, _, hmax⟩ := univ.exists_max_image (fun z => #(U z)) univ_nonempty
  have hz (i) : ∃ r, i ∈ U z → (f 0 i - y 0 r, f 1 i - y 1 r) = z := by
    by_cases hi : i ∈ U z
    · obtain ⟨r, _, h⟩ := mem_image.mp (mem_filter.mp hi).2
      exact ⟨r, fun _ => h⟩
    · exact ⟨Classical.arbitrary R, fun h => (hi h).elim⟩
  choose c hc using hz
  let g (v : Fin 3) (r : R) := y v r + if v = 0 then z.1 else if v = 1 then z.2 else -(z.1 + z.2)
  have hg (i j k) : g 0 i + g 1 j + g 2 k = y 0 i + y 1 j + y 2 k := by
    simp only [g, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    abel
  refine ⟨U z, filter_subset _ _, ?_, g, c, fun i j k h => (ht i j k).mp ((hg i j k).symm.trans h),
    fun i hi v => ?_⟩
  · have h := sum_le_sum hmax
    rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, mul_comm _ #(U z), ← sq] at h
    refine le_trans (le_of_eq ?_) h
    simp only [U, card_filter]
    rw [sum_comm]
    simp [hl]
  · obtain ⟨a, b⟩ := Prod.mk.inj (hc i hi)
    have h0 : f 0 i = g 0 (c i) := by simp [g, ← a]
    have h1 : f 1 i = g 1 (c i) := by simp [g, ← b]
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact add_left_cancel ((h0 ▸ h1 ▸ hf i).trans
        ((hg _ _ _).trans ((ht _ _ _).mpr ⟨rfl, rfl⟩)).symm)

omit [DecidableEq X] [DecidableEq L] [DecidableEq E] in
/-- Extract an induced family using any finite induced template on the corrected digits.
A witness for a vertex of a surviving edge must be that very edge, even if the candidate
edge came from another cell. -/
private theorem extract {H R : Type*} [AddCommGroup H] [Fintype H] [Fintype R] [Nonempty R]
    (x : Fin 3 → E → X) (q : E → L) (d : L → Fin 3 → X → H)
    (hd : ∀ a, d (q a) 0 (x 0 a) + d (q a) 1 (x 1 a) + d (q a) 2 (x 2 a) = 0)
    (A : Fin 3 → E → Finset L) (B : Fin 3 → E → Finset E) (J S : Finset E)
    (hS : S ⊆ J)
    (hi : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v a) →
      (∀ v, q a ∉ A v (i v)) → (∀ v, q (i v) = q a) ∧ (∀ v, a ∉ B v (i v) → i v = a))
    (hl : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v a) →
      ∀ v, q a ∉ A v (i v))
    (hh : ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v a) →
      ∀ v, a ∈ B v (i v) → q (i v) = q a →
      d (q (i v)) (v + 1) (x (v + 1) (i v)) ≠ d (q a) (v + 1) (x (v + 1) a))
    (y : Fin 3 → R → H) (ht : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ S, #S * Fintype.card R ≤ #U * Fintype.card H ^ 2 ∧
      ∀ a, ∀ i : Fin 3 → E, (∀ v, i v ∈ U) → (∀ v, x v (i v) = x v a) → ∀ v, i v = a := by
  obtain ⟨U, hu, hn, g, c, hg, hc⟩ := translate_template S (fun v i => d (q i) v (x v i)) hd y ht
  exact ⟨U, hu, hn, pack x q d hd A B J U (hu.trans hS) hi
    (fun a i h => hl a i (fun v => hu (h v))) (fun a i h => hh a i (fun v => hu (h v)))
    g hg c hc⟩

end

/-! ## Uniform projection fibers -/

section

/-- The transitivity conditions on a cell family imply all three projection
hypotheses of `isolation_lists` for a single color. -/
private theorem uniform_fibers {E X L : Type*} [DecidableEq E] [DecidableEq X] [DecidableEq L]
    (x : E → X) (q : E → L) (F : Finset (Finset E)) (u : ℕ)
    (hu : ∀ K ∈ F, #(K.image x) = u)
    (rot : ∀ J ∈ F, ∀ i ∈ J, ∀ j ∈ J, ∃ (f : Equiv.Perm E) (g : Equiv.Perm X)
      (d : Equiv.Perm L), f i = j ∧ (∀ e, x (f e) = g (x e)) ∧
      (∀ e, q (f e) = d (q e)) ∧ ∀ K ∈ F, K.image f = K) :
    (∀ J ∈ F, ∀ K ∈ F, ∀ i ∈ J, ∀ a ∈ K, x i = x a → q i = q a →
      #(J.image fun e => (x e, q e)) = #(K.image fun e => (x e, q e))) ∧
    (∀ K ∈ F, ∀ i, #((K.filter fun a => x a = x i).image q) * u ≤
      #(K.image fun e => (x e, q e))) ∧
    (∀ K ∈ F, ∀ i, #{a ∈ K | (x a, q a) = (x i, q i)} *
      #(K.image fun e => (x e, q e)) ≤ #K) := by
  let p := fun e => (x e, q e)
  have hincl : ∀ J ∈ F, ∀ K ∈ F, ∀ i ∈ J, ∀ a ∈ K, x i = x a → q i = q a →
      J.image p ⊆ K.image p := by
    intro J hJ K hK i hi a ha ex eq b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨f, g, d, rfl, hx, hq, hf⟩ := rot J hJ i hi j hj
    exact mem_image.mpr ⟨f a, (hf K hK) ▸ mem_image_of_mem f ha, by simp only [p, hx, hq, ex, eq]⟩
  refine ⟨fun J hJ K hK i hi a ha ex eq => congrArg card (Subset.antisymm
      (hincl J hJ K hK i hi a ha ex eq) (hincl K hK J hJ a ha i hi ex.symm eq.symm)),
    fun K hK i => ?_, fun K hK i => ?_⟩
  · rcases (K.filter fun a => x a = x i).eq_empty_or_nonempty with hem | ⟨a, ha⟩
    · simp [hem]
    · obtain ⟨ha, he⟩ := mem_filter.mp ha
      have hp : (K.image p).image Prod.fst = K.image x := by rw [image_image]; rfl
      rw [← hu K hK, ← hp]
      apply mul_card_image_le_card
      intro b hb
      rw [hp] at hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      obtain ⟨f, g, d, rfl, hx, hq, hf⟩ := rot K hK a ha j hj
      refine card_le_card_of_injOn (fun z => (x (f a), d z)) (fun z hz => ?_)
        (fun _ _ _ _ h => d.injective (congrArg Prod.snd h))
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      obtain ⟨hc, hy⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_image.mpr ⟨f c, (hf K hK) ▸ mem_image_of_mem f hc,
        by simp only [p, hx, hq, he, hy]⟩, rfl⟩
  · rcases (K.filter fun a => p a = p i).eq_empty_or_nonempty with hem | ⟨a, ha⟩
    · change #(K.filter fun a => p a = p i) * _ ≤ _
      simp [hem]
    · obtain ⟨ha, he⟩ := mem_filter.mp ha
      apply mul_card_image_le_card
      intro b hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      obtain ⟨f, g, d, rfl, hx, hq, hf⟩ := rot K hK a ha j hj
      refine card_le_card_of_injOn f (fun c hc => ?_) f.injective.injOn
      obtain ⟨hc, hy⟩ := mem_filter.mp hc
      have e := Prod.mk.inj (hy.trans he.symm)
      exact mem_filter.mpr ⟨(hf K hK) ▸ mem_image_of_mem f hc, by simp only [hx, hq, e.1, e.2]⟩

end

/-! ## Unit triangular hashing -/

section

variable {n k : ℕ} {R : Type*} [CommRing R]

/-- The upper triangular transform with unit diagonal specified by the strict
upper part of a square array. -/
private def mix (M : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) :=
  v i + ∑ j ∈ Ioi i, M i j * v j

private theorem lastDiff {α : Type*} (v w : Fin n → α) (h : v ≠ w) :
    ∃ j, v j ≠ w j ∧ ∀ i, j < i → v i = w i := by
  classical
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  obtain ⟨j, hj, hm⟩ := (univ.filter fun i => v i ≠ w i).exists_max_image id
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact ⟨j, (mem_filter.mp hj).2, fun i hi => by_contra fun e =>
    (not_le_of_gt hi) (hm i (mem_filter.mpr ⟨mem_univ _, e⟩))⟩

/-- Invertibility follows from the last coordinate of disagreement. -/
private theorem mix_injective (M : Fin n → Fin n → R) : Function.Injective (mix M) := by
  intro v w h
  by_contra hn
  obtain ⟨j, hj, he⟩ := lastDiff v w hn
  have e := congrFun h j
  rw [mix, mix, sum_congr rfl fun i hi => by rw [he i (mem_Ioi.mp hi)]] at e
  exact hj (add_right_cancel e)

/-- The transform is additive over any commutative ring. -/
private theorem mix_add (M : Fin n → Fin n → R) (v w : Fin n → R) :
    mix M (v + w) = mix M v + mix M w := by
  funext i
  simp only [mix, Pi.add_apply, mul_add, sum_add_distrib, add_add_add_comm (v i) (w i)]

private def mask (j : Fin n) (u : Fin k → R) (a b : Fin n) :=
  if b = j then if h : a.val < k then u ⟨a.val, h⟩ else 0 else 0

private theorem read_mask (j : Fin n) (u : Fin k → R) (v : Fin n → R)
    (h : k ≤ j.val) (a : Fin k) :
    mix (mask j u) v (a.castLE (h.trans j.isLt.le)) =
      v (a.castLE (h.trans j.isLt.le)) + u a * v j := by
  have hj : a.castLE (h.trans j.isLt.le) < j := a.isLt.trans_le h
  simp [mix, mask, ite_mul, a.isLt, hj]

variable {p : ℕ} [Fact p.Prime]

/-- The same distribution supports all prefix lengths, including the whole dimension. -/
private theorem prefix_collision (v : Fin n → ZMod p) (hv : v ≠ 0) (hk : k ≤ n) :
    #{M : Fin n → Fin n → ZMod p | ∀ i : Fin k, mix M v (i.castLE hk) = 0} * p ^ k ≤
      Fintype.card (Fin n → Fin n → ZMod p) := by
  let S := univ.filter fun M : Fin n → Fin n → ZMod p => ∀ i : Fin k, mix M v (i.castLE hk) = 0
  obtain ⟨j, hj, he⟩ := lastDiff v 0 hv
  change v j ≠ 0 at hj
  by_cases h : k ≤ j.val
  · have ht : #(univ : Finset (Fin k → ZMod p)) = p ^ k := by simp [ZMod.card]
    rw [← ht, ← card_product, ← card_univ]
    have hf (M u) (hM : M ∈ S) (a : Fin k) : mix (M + mask j u) v (a.castLE hk) = u a * v j := by
      have h0 := (mem_filter.mp hM).2 a
      have eq := read_mask j u v h a
      simp only [mix, Pi.add_apply, add_mul, sum_add_distrib] at eq h0 ⊢
      rw [← add_assoc, h0, zero_add]
      exact add_left_cancel eq
    refine card_le_card_of_injOn (fun z => z.1 + mask j z.2) (fun _ _ => mem_univ _) ?_
    rintro ⟨M, u⟩ hM ⟨N, w⟩ hN e
    dsimp only at e
    have hu : u = w := funext fun i => mul_right_cancel₀ hj <| by
      rw [← hf M u (mem_product.mp hM).1 i, ← hf N w (mem_product.mp hN).1 i, e]
    subst w
    exact Prod.ext (add_right_cancel e) rfl
  · have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun M hM => hj <| by
      have e : mix M v j = 0 := (mem_filter.mp hM).2 ⟨j.val, by omega⟩
      rwa [mix, sum_eq_zero fun i hi => by rw [he i (mem_Ioi.mp hi), Pi.zero_apply, mul_zero],
        add_zero] at e
    change #S * p ^ k ≤ _
    simp [hs]

/-- Binary values used as the upper bit in a mod-four coordinate. -/
private def evenBit : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * x.val
  map_zero' := rfl
  map_add' := by decide

/-- The reduction of a mod-four coordinate to its lower bit. -/
private def parity : ZMod 4 →+ ZMod 2 where
  toFun x := x.val
  map_zero' := rfl
  map_add' := by decide

/-- The triangular array lifted entrywise to modulus four acts on even differences
through the same binary transformation. -/
private theorem mix_even (M : Fin n → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    mix (fun i j => ((M i j).val : ZMod 4)) (evenBit ∘ v) = evenBit ∘ mix M v := by
  have hm : ∀ a b : ZMod 2, (a.val : ZMod 4) * evenBit b = evenBit (a * b) := by decide
  funext i
  simp only [mix, Function.comp_apply, map_add, map_sum, hm]

/-- On arbitrary inputs the same binary transformation computes the residues. -/
private theorem parity_mix (M : Fin n → Fin n → ZMod 2) (v : Fin n → ZMod 4) :
    parity ∘ mix (fun i j => ((M i j).val : ZMod 4)) v = mix M (parity ∘ v) := by
  have hm : ∀ (a : ZMod 2) (b : ZMod 4), parity (a.val * b) = a * parity b := by decide
  funext i
  simp only [mix, Function.comp_apply, map_add, map_sum, hm]

end

/-! ## Binary digits -/

section

/-- A vector of residues. -/
private abbrev Vec (r n : ℕ) := Fin n → ZMod r

/-- Random binary matrix supplying the strict upper triangle. -/
private abbrev Seed (n : ℕ) := Fin n → Vec 2 n

variable {n k r : ℕ}

/-- Lift the entries to modulus four before applying the transform. -/
private def travel (M : Seed n) (v : Vec 4 n) : Vec 4 n :=
  mix (fun i j => ((M i j).val : ZMod 4)) v

/-- The low binary digit in each coordinate. -/
private def lo (v : Vec 4 n) : Vec 2 n := parity ∘ v

/-- The upper binary digit in each coordinate. -/
private def up (v : Vec 4 n) : Vec 2 n := fun j => ((v j).val / 2 : ℕ)

/-- Restrict a vector to the first k coordinates. -/
private def pref (hk : k ≤ n) (w : Vec r n) : Vec r k :=
  fun i => w (i.castLE hk)

/-- Linear transformations transport zero-sum triples. -/
private theorem mix_zero_sum {R : Type*} [CommRing R] (M : Fin n → Fin n → R)
    {x y z : Fin n → R} (h : x + y + z = 0) :
    mix M x + mix M y + mix M z = 0 := by
  rw [← mix_add, ← mix_add, h]
  exact add_left_cancel ((mix_add M 0 0).symm.trans
    (by rw [add_zero, add_zero] : mix M (0 + 0) = mix M 0 + 0))

/-- Projection to the low digit respects zero sums. -/
private theorem lo_zero_sum {x y z : Vec 4 n} (h : x + y + z = 0) :
    lo x + lo y + lo z = 0 := by
  funext i
  simpa only [lo, Function.comp_apply, Pi.add_apply, Pi.zero_apply, map_add, map_zero] using
    congrArg parity (congrFun h i)

end

/-! ## Bounds for both collision tests -/

section

variable {k n : ℕ}

/-- With every row present, distinct binary inputs never collide. -/
private theorem low_full (v w : Vec 2 n) (h : v ≠ w) (M : Seed n) :
    mix M v ≠ mix M w := (mix_injective M).ne h

/-- The first k rows test a nonzero binary difference with failure probability at most
two to the power minus k. -/
private theorem low_bound (hk : k ≤ n) (v w : Vec 2 n) (h : v ≠ w) :
    #{M : Seed n | pref hk (mix M v) = pref hk (mix M w)} * 2 ^ k ≤
      Fintype.card (Seed n) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (prefix_collision (v - w) (sub_ne_zero.mpr h) hk)
  intro M hm
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  have e : mix M (v - w) = mix M v - mix M w := by
    rw [eq_sub_iff_add_eq, ← mix_add, sub_add_cancel]
  rw [e, Pi.sub_apply, sub_eq_zero]
  exact congrFun (mem_filter.mp hm).2 i

private theorem upper_difference (v w : Vec 4 n) (hl : lo v = lo w) (h : v ≠ w) :
    up v ≠ up w ∧ ∀ (M : Seed n) (i : Fin n),
      up (travel M v) i = up (travel M w) i → mix M (up v) i = mix M (up w) i := by
  have lift : ∀ a b : ZMod 4, parity a = parity b →
      evenBit (((a.val / 2 : ℕ) : ZMod 2) - ((b.val / 2 : ℕ) : ZMod 2)) + b = a := by
    decide
  have e : evenBit ∘ (up v - up w) + w = v :=
    funext fun i => lift (v i) (w i) (congrFun hl i)
  constructor
  · intro hu
    rw [hu, sub_self] at e
    exact h (e.symm.trans (by ext i; simp))
  intro M i hi
  have read : ∀ (a : ZMod 2) (b : ZMod 4),
      ((((evenBit a + b).val / 2 : ℕ) : ZMod 2) = ((b.val / 2 : ℕ) : ZMod 2)) → a = 0 := by
    decide
  have he : evenBit ∘ mix M (up v - up w) + travel M w = travel M v := by
    rw [← mix_even, travel, travel, ← mix_add, e]
  rw [← he] at hi
  have hm := read (mix M (up v - up w) i) (travel M w i) hi
  have hs := congrFun (mix_add M (up v - up w) (up w)) i
  rw [sub_add_cancel, Pi.add_apply, hm, zero_add] at hs
  exact hs

/-- If low digits agree, the full vector of upper digits separates unequal inputs. -/
private theorem high_full (v w : Vec 4 n) (hl : lo v = lo w) (h : v ≠ w) (M : Seed n) :
    up (travel M v) ≠ up (travel M w) := by
  obtain ⟨hu, he⟩ := upper_difference v w hl h
  exact fun eq => low_full _ _ hu M (funext fun i => he M i (congrFun eq i))

/-- Within a single low-digit fiber the upper prefix has the same collision bound. -/
private theorem high_bound (hk : k ≤ n) (v w : Vec 4 n) (hl : lo v = lo w) (h : v ≠ w) :
    #{M : Seed n | pref hk (up (travel M v)) = pref hk (up (travel M w))} * 2 ^ k ≤
      Fintype.card (Seed n) := by
  obtain ⟨hu, he⟩ := upper_difference v w hl h
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (low_bound hk _ _ hu)
  intro M hm
  exact mem_filter.mpr ⟨mem_univ _, funext fun i =>
    he M (i.castLE hk) (congrFun (mem_filter.mp hm).2 i)⟩

end

/-! ## Joint avoidance -/

section

variable {E : Type*} {n a b : ℕ}

private theorem one_list {Y Z W : Type*} [DecidableEq W] (L : Finset Y)
    (y : Y → Z) (p : Z → Prop) (h : Seed n → Z → W) (t : Z)
    (hs : ∀ w, p w → #{M : Seed n | h M t = h M w} * 2 ^ a ≤ Fintype.card (Seed n))
    (hf : a = n → ∀ w, p w → ∀ M, h M t ≠ h M w)
    (hl : 12 * #L ≤ 2 ^ a ∨ a = n) :
    ∃ B : Finset (Seed n), 12 * #B ≤ Fintype.card (Seed n) ∧
      ∀ M ∉ B, ∀ i ∈ L, p (y i) → h M t ≠ h M (y i) := by
  classical
  rcases hl with hl | hl
  · let S := L.filter fun i => p (y i)
    let f (i : Y) := univ.filter fun M : Seed n => h M t = h M (y i)
    refine ⟨S.biUnion f, Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 2) (n := a)),
      fun M hm i hi hp he => hm (mem_biUnion.mpr
        ⟨i, mem_filter.mpr ⟨hi, hp⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩)⟩
    rw [mul_assoc, mul_comm (Fintype.card _)]
    exact (Nat.mul_le_mul_left 12
      ((GreedySumset.card_biUnion_mul_le S f _ _ fun i hi => hs _ (mem_filter.mp hi).2).trans
        (Nat.mul_le_mul_right _ (card_filter_le _ _)))).trans
      ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right _ hl))
  · exact ⟨∅, by simp, fun M _ i _ hp => hf hl _ hp M⟩

/-- At least half of the marks can simultaneously separate the competing labels
and the competing same-parity edges using one seed. -/
private theorem separate (ha : a ≤ n) (hb : b ≤ n)
    (x : Fin 3 → E → Vec 4 n) (J : Finset E)
    (A : Fin 3 → E → Finset (Fin 3 → Vec 2 n)) (B : Fin 3 → E → Finset E)
    (hl : ∀ v i, 12 * #(A v i) ≤ 2 ^ a ∨ a = n)
    (hh : ∀ v i, 12 * #(B v i) ≤ 2 ^ b ∨ b = n) :
    ∃ (M : Seed n) (T : Finset E), T ⊆ J ∧ #J ≤ 2 * #T ∧
      ∀ i ∈ T, ∀ v : Fin 3,
        (∀ q ∈ A v i, lo (x (v + 1) i) ≠ q (v + 1) →
          pref ha (mix M (lo (x (v + 1) i))) ≠ pref ha (mix M (q (v + 1)))) ∧
        (∀ e ∈ B v i, lo (x (v + 1) i) = lo (x (v + 1) e) → x (v + 1) i ≠ x (v + 1) e →
          pref hb (up (travel M (x (v + 1) i))) ≠ pref hb (up (travel M (x (v + 1) e)))) := by
  classical
  choose D hd hd' using fun (i : J) (v : Fin 3) => one_list (A v i) (fun q => q (v + 1))
    (fun w => lo (x (v + 1) i) ≠ w) (fun M w => pref ha (mix M w)) (lo (x (v + 1) i))
    (fun w h => low_bound ha _ w h) (fun e w h M => e ▸ low_full _ _ h M) (hl v i)
  choose H he he' using fun (i : J) (v : Fin 3) => one_list (B v i) (x (v + 1))
    (fun w => lo (x (v + 1) i) = lo w ∧ x (v + 1) i ≠ w)
    (fun M w => pref hb (up (travel M w))) (x (v + 1) i)
    (fun w h => high_bound hb _ w h.1 h.2) (fun e w h M => e ▸ high_full _ _ h.1 h.2 M) (hh v i)
  let bad (i : J) := univ.biUnion fun v => D i v ∪ H i v
  have small (i : J) : 2 * #(bad i) ≤ Fintype.card (Seed n) := by
    have h : #(bad i) ≤ ∑ v, (#(D i v) + #(H i v)) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)
    have hs := sum_le_sum (s := univ) fun v _ => Nat.add_le_add (hd i v) (he i v)
    simp only [← mul_add, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  obtain ⟨M, T, hn, hm⟩ := GreedySumset.avoid bad small
  refine ⟨M, T.image Subtype.val, image_subset_iff.mpr fun i _ => i.property, ?_, fun i hi v => ?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    rwa [Fintype.card_coe] at hn
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have h : M ∉ D j v ∪ H j v := fun h => hm j hj (mem_biUnion.mpr ⟨v, mem_univ _, h⟩)
    exact ⟨hd' j v M fun e => h (mem_union_left _ e),
      fun e h1 h2 h3 => he' j v M (fun u => h (mem_union_right _ u)) e h1 ⟨h2, h3⟩⟩

end

/-! ## A common bucket -/

section

variable {a r n : ℕ}

private theorem third {A : Type*} [AddCommGroup A] {u v w x y z : A}
    (h : u + v + w = 0) (g : x + y + z = 0) (e : u = x) (f : v = y) : w = z := by
  subst x y
  exact add_left_cancel (h.trans g.symm)

/-- The two digit prefixes on each of the first two colors fix those on all three.
The longest upper prefix allowed is the length of the lower prefix. -/
private theorem bucket {E : Type*}
    (ha : a ≤ n) (hr : r ≤ a) (x : Fin 3 → E → Vec 4 n)
    (hx : ∀ i, x 0 i + x 1 i + x 2 i = 0) (T : Finset E) :
    ∃ S ⊆ T, #T ≤ #S * (2 ^ a * 2 ^ r) ^ 2 ∧ ∀ v, ∀ i ∈ S, ∀ j ∈ S,
      pref ha (lo (x v i)) = pref ha (lo (x v j)) ∧
      pref (hr.trans ha) (up (x v i)) = pref (hr.trans ha) (up (x v j)) := by
  let key v i := (pref ha (lo (x v i)), pref (hr.trans ha) (up (x v i)))
  let f i := (key 0 i, key 1 i)
  let U b := T.filter fun i => f i = b
  obtain ⟨b, _, hm⟩ := univ.exists_max_image (fun b => #(U b)) univ_nonempty
  refine ⟨U b, filter_subset _ _, ?_, ?_⟩
  · have h := T.card_le_mul_card_image (f := f) #(U b) (fun c _ => hm c (mem_univ _))
    simpa only [Fintype.card_prod, Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, sq] using
      h.trans (Nat.mul_le_mul_left _ (T.image f).card_le_univ)
  intro v i hi j hj
  have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have h₀ := Prod.mk.inj (Prod.mk.inj eq).1
  have h₁ := Prod.mk.inj (Prod.mk.inj eq).2
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  constructor
  · funext t
    exact third (congrFun (lo_zero_sum (hx i)) (t.castLE ha))
      (congrFun (lo_zero_sum (hx j)) (t.castLE ha)) (congrFun h₀.1 t) (congrFun h₁.1 t)
  · funext t
    have recov : ∀ u w : ZMod 4, parity u = parity w →
        ((u.val / 2 : ℕ) : ZMod 2) = ((w.val / 2 : ℕ) : ZMod 2) → u = w := by decide
    let l := t.castLE (hr.trans ha)
    have e : x 2 i l = x 2 j l := third (congrFun (hx i) l) (congrFun (hx j) l)
      (recov _ _ (congrFun h₀.1 (t.castLE hr)) (congrFun h₀.2 t))
      (recov _ _ (congrFun h₁.1 (t.castLE hr)) (congrFun h₁.2 t))
    exact congrArg (fun u : ZMod 4 => ((u.val / 2 : ℕ) : ZMod 2)) e

end

/-! ## Carry correction -/

section

variable {n a b : ℕ}

/-- On upper bits outside the common prefix, add the carry determined by the
entire low-digit label to the last color. -/
private def tag (M : Seed n) (a : ℕ) (hb : b ≤ n) (q : Fin 3 → Vec 2 n)
    (v : Fin 3) (x : Vec 4 n) : Vec 2 (b - a) := fun j =>
  let i : Fin n := ⟨a + j.val, by omega⟩
  let r (c : Fin 3) := (mix M (q c) i).val
  up (travel M x) i + if v = 2 then ((r 0 + r 1 + r 2) / 2 : ℕ) else 0

/-- Once corrected with the true label, the three tags sum to zero. -/
private theorem tag_zero (M : Seed n) (a : ℕ) (hb : b ≤ n) (x : Fin 3 → Vec 4 n)
    (hx : x 0 + x 1 + x 2 = 0) :
    tag M a hb (lo ∘ x) 0 (x 0) + tag M a hb (lo ∘ x) 1 (x 1) +
      tag M a hb (lo ∘ x) 2 (x 2) = 0 := by
  have hr (v : Fin 3) (i : Fin n) : (mix M (lo (x v)) i).val = (travel M (x v) i).val % 2 := by
    have h : ∀ z : ZMod 4, (parity z).val = z.val % 2 := by decide
    rw [← h]
    exact congrArg ZMod.val (congrFun (parity_mix M (x v)).symm i)
  funext j
  let i : Fin n := ⟨a + j.val, by omega⟩
  have hs : travel M (x 0) + travel M (x 1) + travel M (x 2) = 0 :=
    mix_zero_sum _ hx
  simp only [tag, Pi.add_apply, Pi.zero_apply, Function.comp_apply, hr,
    ite_eq_right (by decide : (0 : Fin 3) ≠ 2),
    ite_eq_right (by decide : (1 : Fin 3) ≠ 2),
    ite_true, Nat.cast_zero, add_zero]
  exact high_digit _ _ _ (congrFun hs i)

/-- For one fixed label, a difference of upper prefixes beyond the bucket
forces a difference of tags. -/
private theorem tag_ne (M : Seed n) (ha : a ≤ n) (hb : b ≤ n) (q : Fin 3 → Vec 2 n)
    (v : Fin 3) (x y : Vec 4 n)
    (he : pref ((min_le_left a b).trans ha) (up (travel M x)) =
      pref ((min_le_left a b).trans ha) (up (travel M y)))
    (hne : pref hb (up (travel M x)) ≠ pref hb (up (travel M y))) :
    tag M a hb q v x ≠ tag M a hb q v y := by
  intro ht
  refine hne (funext fun i => ?_)
  by_cases h : i.val < a
  · exact congrFun he ⟨i.val, by omega⟩
  · have hj : (⟨a + (i.val - a), by omega⟩ : Fin n) = i.castLE hb :=
      Fin.ext (by change a + (i.val - a) = i.val; omega)
    have ht' := add_right_cancel (congrFun ht ⟨i.val - a, by omega⟩)
    change up (travel M x) ⟨a + (i.val - a), by omega⟩ =
      up (travel M y) ⟨a + (i.val - a), by omega⟩ at ht'
    rwa [hj] at ht'

end

/-! ## Compressing free digits -/

section

private theorem pair_eq : ∀ s t u v : ZMod 4, parity s = parity u → parity t = parity v →
    ((s.val / 2 : ℕ) : ZMod 2) + ((t.val / 2 : ℕ) : ZMod 2) =
      ((u.val / 2 : ℕ) : ZMod 2) + ((v.val / 2 : ℕ) : ZMod 2) → s + t = u + v := by
  decide

/-- An induced matching with fixed low and high prefixes descends to the product
of the remaining mod-four coordinates and the free upper digits. -/
private theorem compress {a r n : ℕ} {I : Type*} (ha : a ≤ n) (hr : r ≤ a)
    (x : Fin 3 → I → Vec 4 n)
    (hx : ∀ i j k, x 0 i + x 1 j + x 2 k = 0 ↔ i = j ∧ j = k)
    (hc : ∀ v i j, pref ha (lo (x v i)) = pref ha (lo (x v j)) ∧
      pref (hr.trans ha) (up (x v i)) = pref (hr.trans ha) (up (x v j))) :
    ∃ z : Fin 3 → I → (Vec 4 (n - a) × Vec 2 (a - r)),
      ∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k := by
  let middle (p : Fin (a - r)) : Fin n := ⟨p.val + r, by omega⟩
  let tail (p : Fin (n - a)) : Fin n := ⟨p.val + a, by omega⟩
  let y (v : Fin 3) (i : I) : Vec 4 (n - a) × Vec 2 (a - r) :=
    (x v i ∘ tail, up (x v i) ∘ middle)
  refine ⟨fun v i => if v = 2 then -(y 0 i + y 1 i) else y v i, ?_⟩
  intro i j k
  change y 0 i + y 1 j + -(y 0 k + y 1 k) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    apply (hx i j k).mp
    suffices he : x 0 i + x 1 j = x 0 k + x 1 k by
      rw [he]
      exact (hx k k k).mpr ⟨rfl, rfl⟩
    funext q
    by_cases hq : q.val < a
    · apply pair_eq _ _ _ _ (congrFun (hc 0 i k).1 ⟨q.val, hq⟩)
        (congrFun (hc 1 j k).1 ⟨q.val, hq⟩)
      by_cases hp : q.val < r
      · exact congrArg₂ (· + ·) (congrFun (hc 0 i k).2 ⟨q.val, hp⟩)
          (congrFun (hc 1 j k).2 ⟨q.val, hp⟩)
      · obtain ⟨p, rfl⟩ : ∃ p : Fin (a - r), q = middle p :=
          ⟨⟨q.val - r, by omega⟩, Fin.ext (by simp only [middle]; omega)⟩
        exact congrFun (congrArg Prod.snd h) p
    · obtain ⟨p, rfl⟩ : ∃ p : Fin (n - a), q = tail p :=
        ⟨⟨q.val - a, by omega⟩, Fin.ext (by simp only [tail]; omega)⟩
      exact congrFun (congrArg Prod.fst h) p
  · rintro ⟨rfl, rfl⟩
    rfl

end

/-! ## Extraction from balanced cells -/

section

variable {E R : Type*} {n a b : ℕ}

private theorem triangle_ext {G : Type*} [AddCommGroup G] (x y : Fin 3 → G)
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0)
    (v : Fin 3) (hv : x v = y v) (hw : x (v + 1) = y (v + 1)) : x = y := by
  have he := third ((GreedySumset.cyclic_sum_fin3_eq_zero x v).mpr hx)
    ((GreedySumset.cyclic_sum_fin3_eq_zero y v).mpr hy) hv hw
  funext i
  rcases (show i = v ∨ i = v + 1 ∨ i = v + 2 by omega) with rfl | rfl | rfl <;> assumption

/-- All three parities of a marked edge. -/
private def label (x : Fin 3 → E → Vec 4 n) (e : E) : Fin 3 → Vec 2 n :=
  fun v => lo (x v e)

private theorem match_of_closed (x : Fin 3 → E → Vec 4 n)
    (hx : ∀ e, x 0 e + x 1 e + x 2 e = 0)
    (hc : ∀ i : Fin 3 → E, x 0 (i 0) + x 1 (i 1) + x 2 (i 2) = 0 →
      ∃ e, ∀ v, x v (i v) = x v e)
    (M : Seed n) (U : Finset E)
    (he : ∀ e, ∀ i : Fin 3 → E, (∀ v, i v ∈ U) → (∀ v, x v (i v) = x v e) → ∀ v, i v = e) :
    ∀ i j k : U, travel M (x 0 i) + travel M (x 1 j) + travel M (x 2 k) = 0 ↔
      i = j ∧ j = k := by
  intro i j k
  constructor
  · intro h
    have hs : x 0 i + x 1 j + x 2 k = 0 :=
      mix_injective (fun s t => ((M s t).val : ZMod 4))
        (by rw [mix_add, mix_add]; exact h.trans (funext fun _ => by simp [mix]))
    let w : Fin 3 → U := fun v => if v = 0 then i else if v = 1 then j else k
    obtain ⟨e, hw⟩ := hc (fun v => w v) hs
    have h' := he e (fun v => w v) (fun v => (w v).property) hw
    exact ⟨Subtype.ext ((h' 0).trans (h' 1).symm), Subtype.ext ((h' 1).trans (h' 2).symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact mix_zero_sum _ (hx _)

private theorem combine {j t s u r : ℕ} (h1 : j ≤ 2 * t)
    (h2 : t ≤ s * (2 ^ a * 2 ^ min a b) ^ 2)
    (h3 : s * r ≤ u * (2 ^ (b - a)) ^ 2) :
    j * r ≤ 2 * u * (2 ^ a * 2 ^ b) ^ 2 := by
  calc
    _ ≤ 2 * (s * (2 ^ a * 2 ^ min a b) ^ 2) * r :=
      Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = 2 * (s * r) * (2 ^ a * 2 ^ min a b) ^ 2 := by ring
    _ ≤ 2 * (u * (2 ^ (b - a)) ^ 2) * (2 ^ a * 2 ^ min a b) ^ 2 := by gcongr
    _ = _ := by
      have e : 2 ^ b = 2 ^ min a b * (2 ^ (b - a) : ℕ) := by
        rw [← pow_add, show min a b + (b - a) = b by omega]
      rw [e]
      ring

variable [Fintype R] [Nonempty R]

private theorem isolate (ha : a ≤ n) (hb : b ≤ n)
    (x : Fin 3 → E → Vec 4 n) (hx : ∀ e, x 0 e + x 1 e + x 2 e = 0)
    (hinj : ∀ i j, (∀ v, x v i = x v j) → i = j)
    (hc : ∀ i : Fin 3 → E, x 0 (i 0) + x 1 (i 1) + x 2 (i 2) = 0 →
      ∃ e, ∀ v, x v (i v) = x v e)
    (J : Finset E) (A : Fin 3 → E → Finset (Fin 3 → Vec 2 n)) (B : Fin 3 → E → Finset E)
    (hs : ∀ v i, label x i ∉ A v i ∧ i ∉ B v i)
    (hl : ∀ v i, 12 * #(A v i) ≤ 2 ^ a ∨ a = n)
    (hh : ∀ v i, 12 * #(B v i) ≤ 2 ^ b ∨ b = n)
    (hi : ∀ e, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v e) →
      (∀ v, label x e ∉ A v (i v)) →
      (∀ v, label x (i v) = label x e) ∧ (∀ v, e ∉ B v (i v) → i v = e))
    (y : Fin 3 → R → Vec 2 (b - a))
    (hy : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ J, #J * Fintype.card R ≤ 2 * #U * (2 ^ a * 2 ^ b) ^ 2 ∧
      ∃ z : Fin 3 → U → Vec 4 (n - a) × Vec 2 (a - b),
        ∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k := by
  obtain ⟨M, T, ht, hn, sep⟩ := separate ha hb x J A B hl hh
  let f (v : Fin 3) (i : E) := travel M (x v i)
  obtain ⟨S, hsT, htS, key⟩ := bucket ha (min_le_left a b) f
    (fun i => mix_zero_sum _ (hx i)) T
  have hlow : ∀ e, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v e) →
      ∀ v, label x e ∉ A v (i v) := fun e i hiS he v hA =>
    (sep _ (hsT (hiS v)) v).1 _ hA (fun eq => (hs v _).1
      ((triangle_ext (label x (i v)) (label x e) (lo_zero_sum (hx _))
        (lo_zero_sum (hx _)) v (congrArg lo (he v)) eq).symm ▸ hA)) (by
      have hh' := (key (v + 1) _ (hiS v) _ (hiS (v + 1))).1
      unfold f travel lo at hh'
      rwa [parity_mix, parity_mix, he] at hh')
  have hhigh : ∀ e, ∀ i : Fin 3 → E, (∀ v, i v ∈ S) → (∀ v, x v (i v) = x v e) →
      ∀ v, e ∈ B v (i v) → label x (i v) = label x e →
      tag M a hb (label x (i v)) (v + 1) (x (v + 1) (i v)) ≠
        tag M a hb (label x e) (v + 1) (x (v + 1) e) := fun e i hiS he v hB hq => hq ▸
    tag_ne M ha hb _ _ _ _ (by
        have hh' := (key (v + 1) _ (hiS v) _ (hiS (v + 1))).2
        dsimp only [f] at hh'
        rwa [he] at hh')
      ((sep _ (hsT (hiS v)) v).2 _ hB (congrFun hq _) fun eq => (hs v _).2
        ((hinj _ _ (congrFun (triangle_ext (fun w => x w (i v)) (fun w => x w e)
          (hx _) (hx _) v (he v) eq))).symm ▸ hB))
  obtain ⟨U, hu, hr, hu'⟩ := extract x (label x) (tag M a hb)
    (fun e => tag_zero M a hb (fun v => x v e) (hx e))
    A B J S (hsT.trans ht) hi hlow hhigh y hy
  refine ⟨U, hu.trans (hsT.trans ht), combine hn htS
    (by simpa only [Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin] using hr), ?_⟩
  rw [show a - b = a - min a b by omega]
  exact compress ha (min_le_left a b) (fun v i => f v i)
    (match_of_closed x hx hc M U hu') (fun v i j => key v _ (hu i.property) _ (hu j.property))

private theorem affordable {s u m : ℕ} (hu : 0 < u) (h : s * u ≤ m)
    (hd : 12 * m ≤ 2 ^ a * u ∨ a = n) : 12 * s ≤ 2 ^ a ∨ a = n :=
  hd.imp_left fun h' => Nat.le_of_mul_le_mul_right
    (by rw [mul_assoc]; exact (Nat.mul_le_mul_left 12 h).trans h') hu

/-- Finite two-digit extraction. A family covering all triangles is partitioned
into transitive cells, all projecting to the same number of vertices. Start with a
cell maximizing the product of the three label projection sizes, breaking ties by
cardinality, with equal projection sizes across colors. The resulting induced
matching lies in a smaller mixed group. The input matching on the extra binary
digits can be arbitrary. -/
private theorem transfer [DecidableEq E] (ha : a ≤ n) (hb : b ≤ n)
    (x : Fin 3 → E → Vec 4 n) (hx : ∀ e, x 0 e + x 1 e + x 2 e = 0)
    (hinj : ∀ i j, (∀ v, x v i = x v j) → i = j)
    (hc : ∀ i : Fin 3 → E, x 0 (i 0) + x 1 (i 1) + x 2 (i 2) = 0 →
      ∃ e, ∀ v, x v (i v) = x v e)
    (F : Finset (Finset E)) (cover : ∀ e, ∃ K ∈ F, e ∈ K)
    (J : Finset E) (hj : J ∈ F) (hn : J.Nonempty) (u P : ℕ)
    (hu : ∀ v, ∀ K ∈ F, #(K.image (x v)) = u)
    (hp : ∀ v, #(J.image fun e => (x v e, label x e)) = P)
    (hm : ∀ K ∈ F,
      (∏ v, #(K.image fun e => (x v e, label x e))) ≤ P ^ 3 ∧
      ((∀ v, #(K.image fun e => (x v e, label x e)) = P) → #K ≤ #J))
    (rot : ∀ v, ∀ K ∈ F, ∀ i ∈ K, ∀ j ∈ K, ∃ (f : Equiv.Perm E)
      (g : Equiv.Perm (Vec 4 n)) (d : Equiv.Perm (Fin 3 → Vec 2 n)),
      f i = j ∧ (∀ e, x v (f e) = g (x v e)) ∧
      (∀ e, label x (f e) = d (label x e)) ∧ ∀ L ∈ F, L.image f = L)
    (hl : 12 * (#F * P) ≤ 2 ^ a * u ∨ a = n)
    (hh : 12 * (#F * #J) ≤ 2 ^ b * P ∨ b = n)
    (y : Fin 3 → R → Vec 2 (b - a))
    (hy : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ J, #J * Fintype.card R ≤ 2 * #U * (2 ^ a * 2 ^ b) ^ 2 ∧
      ∃ z : Fin 3 → U → Vec 4 (n - a) × Vec 2 (a - b),
        ∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k := by
  have fibers (v : Fin 3) := uniform_fibers (x v) (label x) F u (hu v) (rot v)
  have hu' : 0 < u := (hu 0 J hj) ▸ card_pos.mpr (hn.image (x 0))
  have hp' : 0 < P := (hp 0) ▸ card_pos.mpr (hn.image _)
  obtain ⟨A, B, hs, hi⟩ := isolation_lists x (label x) F J hj hn u (fun K hk =>
    ⟨by simpa only [hp, prod_const, card_univ, Fintype.card_fin] using (hm K hk).1,
     fun h => (hm K hk).2 fun v => (h v).symm.trans (hp v)⟩)
    (fun L hL K hK v => (fibers v).1 L hL K hK) (fun K hK v => (fibers v).2.1 K hK)
    (fun K hK v => (fibers v).2.2 K hK)
  exact isolate ha hb x hx hinj hc J A B (fun v i => ⟨(hs v i).1, (hs v i).2.1⟩)
    (fun v i => affordable hu' (by simpa only [hp] using (hs v i).2.2.1) hl)
    (fun v i => affordable hp' (by simpa only [hp] using (hs v i).2.2.2) hh)
    (fun e => let ⟨K, hk, he⟩ := cover e; hi K hk e he) y hy

end

/-! ## Transitive families -/

section

/-- A closed family of triangles. Within each cell a transitive action permutes
the vertices and parity labels while preserving every cell. -/
private structure Family (E : Type*) [DecidableEq E] (n u : ℕ) where
  /-- Vertex in each color. -/
  x : Fin 3 → E → Vec 4 n
  /-- Every edge is a triangle. -/
  hx : ∀ e, x 0 e + x 1 e + x 2 e = 0
  /-- The three vertices determine the edge. -/
  hinj : ∀ i j, (∀ v, x v i = x v j) → i = j
  /-- Includes every triangle on these endpoints. -/
  hc : ∀ i : Fin 3 → E, x 0 (i 0) + x 1 (i 1) + x 2 (i 2) = 0 →
    ∃ e, ∀ v, x v (i v) = x v e
  /-- Cells covering the edges. -/
  F : Finset (Finset E)
  /-- All cells are nonempty. -/
  hn : ∀ K ∈ F, K.Nonempty
  /-- All edges are present. -/
  cover : ∀ e, ∃ K ∈ F, e ∈ K
  /-- All cells see u vertices in each color. -/
  hu : ∀ v, ∀ K ∈ F, #(K.image (x v)) = u
  /-- Transitive symmetry compatible with the projection to each color and label. -/
  rot : ∀ v, ∀ K ∈ F, ∀ i ∈ K, ∀ j ∈ K, ∃ (f : Equiv.Perm E)
      (g : Equiv.Perm (Vec 4 n)) (d : Equiv.Perm (Fin 3 → Vec 2 n)),
      f i = j ∧ (∀ e, x v (f e) = g (x v e)) ∧
      (∀ e, label x (f e) = d (label x e)) ∧ ∀ L ∈ F, L.image f = L

end

/-! ## Words and histograms -/

section

variable {t n : ℕ}

private theorem partition_words {E A : Type*} [Finite E] [DecidableEq E] [Fintype A]
    (w : E → Fin t → A) (hw : Function.Injective w)
    (p : Equiv.Perm (Fin t) → Equiv.Perm E)
    (hp : ∀ σ i, w (p σ i) = w i ∘ σ) :
    ∃ F : Finset (Finset E), #F ≤ (t + 1) ^ Fintype.card A ∧
      (∀ K ∈ F, K.Nonempty) ∧ (∀ e, ∃ K ∈ F, e ∈ K) ∧
      (∀ K ∈ F, ∀ σ, K.image (p σ) = K) ∧
      ∀ K ∈ F, ∀ i ∈ K, ∀ j ∈ K, ∃ σ, p σ i = j := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨profile, hprofile⟩ := GreedySumset.word_profile A t
  let c (i : E) := profile (w i)
  let cell i := univ.filter fun j => c j = c i
  have self (i) : i ∈ cell i := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have eq (i σ) : c (p σ i) = c i := (hprofile _ _).mpr ⟨σ, (hp σ i).symm⟩
  refine ⟨univ.image cell, ?_, ?_, fun i => ⟨_, mem_image_of_mem _ (mem_univ i), self i⟩, ?_, ?_⟩
  · let f b := univ.filter fun j => c j = b
    have h : univ.image cell ⊆ univ.image f := image_subset_iff.mpr fun i _ =>
      mem_image_of_mem _ (mem_univ (c i))
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      (card_le_card h).trans card_image_le
  · intro K hK
    obtain ⟨i, _, rfl⟩ := mem_image.mp hK
    exact ⟨i, self i⟩
  · intro K hK σ
    obtain ⟨i, _, rfl⟩ := mem_image.mp hK
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injective _
      (p σ).injective).ge
    exact fun j hj => mem_filter.mpr ⟨mem_univ _, (eq j σ).trans (mem_filter.mp hj).2⟩
  · intro K hK i hi j hj
    obtain ⟨l, _, rfl⟩ := mem_image.mp hK
    have h := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    obtain ⟨σ, hσ⟩ := (hprofile _ _).mp h
    exact ⟨σ, hw ((hp _ _).trans hσ)⟩

/-- Place blocks side by side. -/
private def blocks {m : ℕ} (n : ℕ) (r : ℕ) : (Fin m → Vec r n) ≃ Vec r (m * n) :=
  (Equiv.curry (Fin m) (Fin n) (ZMod r)).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

private def shift (n q : ℕ) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Vec q (t * n)) :=
  Equiv.arrowCongr (finProdFinEquiv.symm.trans
    ((Equiv.prodCongr σ.symm (Equiv.refl _)).trans finProdFinEquiv)) (Equiv.refl _)

private theorem shift_flat (σ : Equiv.Perm (Fin t)) (u : Fin t → Vec 4 n) :
    blocks n 4 (u ∘ σ) = shift n 4 σ (blocks n 4 u) := by
  funext i
  simp [shift, blocks]

universe uI

/-- Coordinatewise triangles on a large common orbit of matching indices, partitioned
into cells by their triangle histograms. The cardinality costs apply also at length zero. -/
private theorem words {I : Type uI} [Fintype I] [Nonempty I] (x : Fin 3 → I → Vec 4 n)
    (hi : ∀ v, Function.Injective (x v)) (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0) (t : ℕ) :
    ∃ (E : Type uI) (_ : Fintype E) (_ : Nonempty E) (_ : DecidableEq E) (u : ℕ)
      (W : Family E (t * n) u), Fintype.card I ^ t ≤ (t + 1) ^ Fintype.card I * u ∧
      Fintype.card E ≤ Fintype.card {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0} ^ t ∧
      #W.F ≤ (t + 1) ^ Fintype.card {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0} := by
  classical
  obtain ⟨S, _, hs, hu, hc, ht⟩ := GreedySumset.word_orbit (univ : Finset (Fin t → I))
    univ_nonempty (fun _ _ _ => mem_univ _)
  let A := {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0}
  let idx (v : Fin 3) (w : Fin t → A) := fun l => (w l).val v
  let E := {w : Fin t → A // ∀ v, idx v w ∈ S}
  have hn : Nonempty E := by
    obtain ⟨a, ha⟩ := hs
    exact ⟨⟨fun l => ⟨fun _ => a l, hd _⟩, fun _ => ha⟩⟩
  let rot (σ : Equiv.Perm (Fin t)) (e : E) : E :=
    ⟨e.val ∘ σ, fun v => hc _ (e.property v) σ⟩
  let p (σ : Equiv.Perm (Fin t)) : Equiv.Perm E :=
    ⟨rot σ, rot σ.symm,
      fun e => Subtype.ext (funext fun k => congrArg e.val (σ.apply_symm_apply k)),
      fun e => Subtype.ext (funext fun k => congrArg e.val (σ.symm_apply_apply k))⟩
  obtain ⟨F, hF, hne, hcover, hclosed, htr⟩ := partition_words (fun e : E => e.val)
    Subtype.val_injective p (fun _ _ => rfl)
  let f (v : Fin 3) (z : Fin t → I) := blocks n 4 (x v ∘ z)
  let y (v : Fin 3) (e : E) := f v (idx v e.val)
  have hf (v) : Function.Injective (f v) := fun _ _ h =>
    funext fun l => hi v (congrFun ((blocks (m := t) n 4).injective h) l)
  refine ⟨E, inferInstance, hn, inferInstance, #S,
    ⟨y, ?_, ?_, ?_, F, hne, hcover, ?_, ?_⟩, ?_, ?_, hF⟩
  · intro e
    exact congrArg (blocks n 4) (show (x 0 ∘ idx 0 e.val) + (x 1 ∘ idx 1 e.val) +
      (x 2 ∘ idx 2 e.val) = 0 from funext fun k => (e.val k).property)
  · intro i j h
    exact Subtype.ext (funext fun k => Subtype.ext (funext fun v => congrFun (hf v (h v)) k))
  · intro i h
    have h' : (x 0 ∘ idx 0 (i 0).val) + (x 1 ∘ idx 1 (i 1).val) +
        (x 2 ∘ idx 2 (i 2).val) = 0 := (blocks (m := t) n 4).injective h
    exact ⟨⟨fun k => ⟨fun v => (i v).val k |>.val v, congrFun h' k⟩,
      fun v => (i v).property v⟩, fun _ => rfl⟩
  · intro v K hk
    have e : K.image (y v) = S.image (f v) := by
      refine Subset.antisymm (image_subset_iff.mpr fun i _ => mem_image_of_mem _ (i.property v))
        (image_subset_iff.mpr ?_)
      intro z hz
      obtain ⟨i, hii⟩ := hne K hk
      obtain ⟨σ, hσ⟩ := ht _ (i.property v) z hz
      exact mem_image.mpr ⟨p σ i, (hclosed K hk σ) ▸ mem_image_of_mem _ hii, congrArg (f v) hσ⟩
    rw [e, card_image_of_injective _ (hf v)]
  · intro v K hK i hii j hj
    obtain ⟨σ, hσ⟩ := htr K hK i hii j hj
    refine ⟨p σ, shift n 4 σ, Equiv.piCongrRight (fun _ => shift n 2 σ), hσ,
      fun e => shift_flat σ (x v ∘ idx v e.val), ?_, fun L hL => hclosed L hL σ⟩
    intro e
    funext c k
    exact congrArg parity (congrFun (shift_flat σ (x c ∘ idx c e.val)) k)
  · simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hu
  · simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_subtype_le (fun w : Fin t → A => ∀ v, idx v w ∈ S)

end

/-! ## Rotated products -/

section

variable {E : Type*} {n u : ℕ}

/-- Product of three cells. -/
private def box (K : Fin 3 → Finset E) : Finset (Fin 3 → E) := Fintype.piFinset K

variable [DecidableEq E]

/-- Rotate the colors in each successive block. -/
private def roll (W : Family E n u) (v : Fin 3) (i : Fin 3 → E) : Vec 4 (3 * n) :=
  blocks n 4 fun r => W.x (v + r) (i r)

/-- All choices of three cells, with repetition. -/
private def boxes (W : Family E n u) : Finset (Finset (Fin 3 → E)) :=
  univ.image (fun k : Fin 3 → W.F => box fun r => (k r).val)

end

/-! ## Closure of rotated products -/

section

variable {E : Type*} [DecidableEq E] {n u : ℕ} (W : Family E n u)

private theorem block_sum (i : Fin 3 → Fin 3 → E) :
    roll W 0 (i 0) + roll W 1 (i 1) + roll W 2 (i 2) = 0 ↔
      ∀ r, W.x 0 (i (0 - r) r) + W.x 1 (i (1 - r) r) + W.x 2 (i (2 - r) r) = 0 := by
  let f (r v : Fin 3) := W.x v (i (v - r) r)
  have eq (r : Fin 3) (s : Fin n) (v : Fin 3) :
      roll W v (i v) (finProdFinEquiv (r, s)) = f r (r + v) s := by
    change W.x (v + (finProdFinEquiv.symm (finProdFinEquiv (r, s))).1)
      (i v (finProdFinEquiv.symm (finProdFinEquiv (r, s))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (r, s))).2 = _
    simp [f, add_comm r v]
  refine ⟨fun h r => (GreedySumset.cyclic_sum_fin3_eq_zero (f r) r).mp (funext fun j => by
    simpa only [Pi.add_apply, Pi.zero_apply, eq, add_zero] using
      congrFun h (finProdFinEquiv (r, j))), fun h => funext fun j => ?_⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  simpa only [Pi.add_apply, Pi.zero_apply, eq, add_zero] using
    congrFun ((GreedySumset.cyclic_sum_fin3_eq_zero (f r) r).mpr (h r)) s

/-- Every rotated edge is a triangle, and all triangles are represented uniquely. -/
private theorem box_base :
    (∀ e, roll W 0 e + roll W 1 e + roll W 2 e = 0) ∧
    (∀ i j, (∀ v, roll W v i = roll W v j) → i = j) ∧
    (∀ i : Fin 3 → Fin 3 → E, roll W 0 (i 0) + roll W 1 (i 1) + roll W 2 (i 2) = 0 →
      ∃ e, ∀ v, roll W v (i v) = roll W v e) := by
  refine ⟨fun e => (block_sum W (fun _ => e)).mpr (fun r => W.hx (e r)),
    fun i j h => funext fun r => W.hinj _ _ fun v => by
      simpa only [sub_add_cancel] using congrFun ((blocks n 4).injective (h (v - r))) r,
    fun i hi => ?_⟩
  choose e he using fun r => W.hc (fun v => i (v - r) r) ((block_sum W i).mp hi r)
  exact ⟨e, fun v => congrArg (blocks n 4) (funext fun r => by
    simpa only [add_sub_cancel_right] using he r (v + r))⟩

/-- Products of covering cells cover, and no product cell is empty. -/
private theorem boxes_cover :
    (∀ K ∈ boxes W, K.Nonempty) ∧ (∀ e, ∃ K ∈ boxes W, e ∈ K) ∧
    #(boxes W) ≤ #W.F ^ 3 := by
  refine ⟨fun K hK => ?_, fun i => ?_, card_image_le.trans (by simp)⟩
  · obtain ⟨k, _, rfl⟩ := mem_image.mp hK
    choose i hi using fun r => W.hn _ (k r).property
    exact ⟨i, Fintype.mem_piFinset.mpr hi⟩
  · choose k hk hi using fun r => W.cover (i r)
    exact ⟨_, mem_image.mpr ⟨fun r => ⟨k r, hk r⟩, mem_univ _, rfl⟩, Fintype.mem_piFinset.mpr hi⟩

end

/-! ## Symmetry of rotated products -/

section

variable {E : Type*} [DecidableEq E] {n u : ℕ}

/-- Rotate the colors in each block before grouping the low digits by color. -/
private def blockLabels (n : ℕ) : (Fin 3 → Fin 3 → Vec 2 n) ≃ (Fin 3 → Vec 2 (3 * n)) :=
  (Equiv.piCongrRight fun r : Fin 3 =>
    Equiv.arrowCongr (Equiv.addRight r).symm (Equiv.refl (Vec 2 n))).trans
      ((Equiv.piComm fun _ _ => Vec 2 n).trans (Equiv.piCongrRight fun _ => blocks n 2))

/-- The whole parity label is a reindexing of the labels from the three blocks. -/
private theorem label_roll (W : Family E n u) (i : Fin 3 → E) :
    label (roll W) i = blockLabels n (fun r => label W.x (i r)) := by
  rfl

/-- Coordinatewise symmetries make the product cells transitive, with the action
on labels conjugated by the same cyclic reindexing. -/
private theorem box_rot (W : Family E n u) :
    ∀ v, ∀ K ∈ boxes W, ∀ i ∈ K, ∀ j ∈ K, ∃ (f : Equiv.Perm (Fin 3 → E))
      (g : Equiv.Perm (Vec 4 (3 * n))) (d : Equiv.Perm (Fin 3 → Vec 2 (3 * n))),
      f i = j ∧ (∀ e, roll W v (f e) = g (roll W v e)) ∧
      (∀ e, label (roll W) (f e) = d (label (roll W) e)) ∧ ∀ L ∈ boxes W, L.image f = L := by
  intro v K hK i hi j hj
  obtain ⟨k, _, rfl⟩ := mem_image.mp hK
  choose f g d hf hg hd hL using fun r : Fin 3 =>
    W.rot (v + r) (k r).val (k r).property (i r) (Fintype.mem_piFinset.mp hi r)
      (j r) (Fintype.mem_piFinset.mp hj r)
  refine ⟨Equiv.piCongrRight f, (blocks n 4).permCongr (Equiv.piCongrRight g),
    (blockLabels n).permCongr (Equiv.piCongrRight d), funext hf, ?_, ?_, ?_⟩
  · intro e
    rw [Equiv.permCongr_apply, roll, roll, Equiv.symm_apply_apply]
    exact congrArg (blocks n 4) (funext fun r => hg r (e r))
  · intro e
    rw [Equiv.permCongr_apply, label_roll, label_roll, Equiv.symm_apply_apply]
    exact congrArg (blockLabels n) (funext fun r => hd r (e r))
  · intro L h
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective L
      (Equiv.piCongrRight f).injective).ge
    obtain ⟨l, _, rfl⟩ := mem_image.mp h
    intro e he
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    apply Fintype.mem_piFinset.mpr
    intro r
    exact hL r (l r).val (l r).property ▸ mem_image_of_mem (f r) (Fintype.mem_piFinset.mp hz r)

end

/-! ## A lexicographic maximum -/

section

variable {K : Type*}

/-- Three cyclic copies of one cell have the same projection size in every color. -/
private theorem cyclic_product (P : K → Fin 3 → ℕ) (i : K) (v : Fin 3) :
    (∏ r, P i (v + r)) = ∏ r, P i r :=
  Equiv.prod_comp (Equiv.addLeft v) (P i)

/-- One repeated cell maximizes the product of projection sizes in the rotated
product. Among products tying it in every color, it also maximizes cell size. -/
private theorem balanced_choice [Finite K] [Nonempty K] (P : K → Fin 3 → ℕ) (j : K → ℕ)
    (hp : ∀ i v, 0 < P i v) :
    ∃ i, ∀ k : Fin 3 → K,
      (∏ v, ∏ r, P (k r) (v + r)) ≤ (∏ v, P i v) ^ 3 ∧
      ((∀ v, (∏ r, P (k r) (v + r)) = ∏ v, P i v) → (∏ r, j (k r)) ≤ j i ^ 3) := by
  let := Fintype.ofFinite K
  let s (i : K) := ∏ v, P i v
  obtain ⟨m, hm, hs⟩ := exists_max_image univ s univ_nonempty
  obtain ⟨i, hi, hj⟩ := exists_max_image (univ.filter fun a => s a = s m) j
    ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  have he := (mem_filter.mp hi).2
  refine ⟨i, fun k => ?_⟩
  have hle (r : Fin 3) (_ : r ∈ univ) : s (k r) ≤ s i :=
    (hs _ (mem_univ _)).trans_eq he.symm
  have hprod : (∏ v, ∏ r, P (k r) (v + r)) = ∏ r, s (k r) := by
    rw [prod_comm]
    exact prod_congr rfl fun r _ => Equiv.prod_comp (Equiv.addRight r) (P (k r))
  constructor
  · rw [hprod]
    simpa only [card_univ, Fintype.card_fin] using
      prod_le_pow_card univ (fun r => s (k r)) (s i) hle
  intro hv
  have heq : (∏ r, s (k r)) = ∏ _ : Fin 3, s i := by
    rw [← hprod]
    exact prod_congr rfl fun v _ => hv v
  have hsize (r : Fin 3) (_ : r ∈ univ) : j (k r) ≤ j i := by
    apply hj
    refine mem_filter.mpr ⟨mem_univ _, Eq.trans ?_ he⟩
    by_contra h
    have hlt := (hle r (mem_univ _)).lt_of_ne h
    exact heq.not_lt (prod_lt_prod₀ (fun t _ => prod_pos fun v _ => hp (k t) v) hle
      ⟨r, mem_univ _, hlt⟩)
  simpa only [card_univ, Fintype.card_fin] using
    prod_le_pow_card univ (fun r => j (k r)) (j i) hsize

end

/-! ## Balancing the projections -/

section

variable {E : Type*} {n u : ℕ}

private theorem box_image {A B : Type*} [DecidableEq A] [DecidableEq B]
    (k : Fin 3 → Finset E) (f : Fin 3 → E → A) (g : (Fin 3 → A) → B)
    (hg : Function.Injective g) :
    #((box k).image fun e => g fun r => f r (e r)) = ∏ r, #((k r).image (f r)) := by
  rw [← Fintype.card_piFinset (fun r => (k r).image (f r)),
    Fintype.piFinset_image f k, ← card_image_of_injective _ hg, image_image]
  rfl

variable [DecidableEq E]

/-- Each color of each box has one independent vertex choice per block. -/
private theorem box_vertices (W : Family E n u) :
    ∀ v, ∀ K ∈ boxes W, #(K.image (roll W v)) = u ^ 3 := by
  intro v K hK
  obtain ⟨k, _, rfl⟩ := mem_image.mp hK
  refine (box_image (fun r => (k r).val) (fun r => W.x (v + r)) (blocks n 4)
    (blocks n 4).injective).trans ?_
  have h (r : Fin 3) := W.hu (v + r) _ (k r).property
  simp [h]

private theorem box_projection (W : Family E n u) (k : Fin 3 → W.F) (v : Fin 3) :
    #((box fun r => (k r).val).image fun e => (roll W v e, label (roll W) e)) =
      ∏ r, #((k r).val.image fun e => (W.x (v + r) e, label W.x e)) := by
  simp only [label_roll]
  refine box_image (fun r => (k r).val) (fun r e => (W.x (v + r) e, label W.x e))
    (fun z => (blocks n 4 fun r => (z r).1, blockLabels n fun r => (z r).2)) ?_
  intro z y h
  funext r
  exact Prod.ext (congrFun ((blocks n 4).injective (congrArg Prod.fst h)) r)
    (congrFun ((blockLabels n).injective (congrArg Prod.snd h)) r)

/-- There is a box with balanced projection sizes maximizing the projection product
and then the cell size among competitors having these same sizes. -/
private theorem balanced_box [Nonempty E] (W : Family E n u) :
    ∃ (J : Finset (Fin 3 → E)) (P : ℕ), J ∈ boxes W ∧
      (∀ v, #(J.image fun e => (roll W v e, label (roll W) e)) = P) ∧
      ∀ K ∈ boxes W, (∏ v, #(K.image fun e => (roll W v e, label (roll W) e))) ≤ P ^ 3 ∧
        ((∀ v, #(K.image fun e => (roll W v e, label (roll W) e)) = P) → #K ≤ #J) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨C, hC, _⟩ := W.cover e
  have : Nonempty W.F := ⟨⟨C, hC⟩⟩
  let p (i : W.F) (v : Fin 3) := #(i.val.image fun e => (W.x v e, label W.x e))
  obtain ⟨i, hi⟩ := balanced_choice p (fun K => #K.val)
    (fun K _ => card_pos.mpr ((W.hn K.val K.property).image _))
  refine ⟨box (fun _ => i.val), ∏ v, p i v, mem_image.mpr ⟨fun _ => i, mem_univ _, rfl⟩,
    fun v => (box_projection W (fun _ => i) v).trans (cyclic_product p i v), ?_⟩
  intro K hK
  obtain ⟨k, _, rfl⟩ := mem_image.mp hK
  simp only [box_projection]
  simp only [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact hi k

end

/-! ## Rounding and cancellation -/

section

private theorem budget (n : ℕ) {u v l : ℕ} (h : u ≤ v) (hl : 0 < l) :
    ∃ a ≤ n, (12 * (l * v) ≤ 2 ^ a * u ∨ a = n) ∧ 2 ^ a * u ≤ 24 * l * v := by
  have H : ∃ a : ℕ, 12 * (l * v) ≤ 2 ^ a * u ∨ a = n := ⟨n, .inr rfl⟩
  refine ⟨Nat.find H, Nat.find_min' H (.inr rfl), Nat.find_spec H, ?_⟩
  cases he : Nat.find H with
  | zero =>
    rw [pow_zero, one_mul]
    exact h.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hl))
  | succ k =>
    have ht : 2 ^ k * u < 12 * (l * v) :=
      lt_of_not_ge fun g => Nat.find_min H (show k < Nat.find H by omega) (.inl g)
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ht.le).trans_eq (by ring)

/-- The projection count cancels between the two rounded thresholds. -/
private theorem budgets (n : ℕ) {u p j l : ℕ} (h : u ≤ p) (h' : p ≤ j)
    (hp : 0 < p) (hl : 0 < l) :
    ∃ a ≤ n, ∃ b ≤ n, (12 * (l * p) ≤ 2 ^ a * u ∨ a = n) ∧
      (12 * (l * j) ≤ 2 ^ b * p ∨ b = n) ∧
      u * 2 ^ (a + b) ≤ (24 * l) ^ 2 * j := by
  obtain ⟨a, ha, h1, ha'⟩ := budget n h hl
  obtain ⟨b, hb, h2, hb'⟩ := budget n h' hl
  refine ⟨a, ha, b, hb, h1, h2, Nat.le_of_mul_le_mul_right ?_ hp⟩
  calc
    _ = (2 ^ a * u) * (2 ^ b * p) := by rw [pow_add]; ring
    _ ≤ _ := (Nat.mul_le_mul ha' hb').trans_eq (by ring)

/-- Replace the orbit and cell counts by explicit polynomial losses. -/
private theorem rates {u m t l T d j : ℕ}
    (hu : m ^ t ≤ (t + 1) ^ m * u)
    (hl : l ≤ ((t + 1) ^ T) ^ 3)
    (hd : u ^ 3 * d ≤ (24 * l) ^ 2 * j) :
    m ^ (3 * t) * d ≤ 24 ^ 2 * (t + 1) ^ (6 * T + 3 * m) * j := by
  calc
    _ = (m ^ t) ^ 3 * d := by rw [mul_comm 3 t, pow_mul]
    _ ≤ ((t + 1) ^ m * u) ^ 3 * d := by gcongr
    _ = ((t + 1) ^ m) ^ 3 * (u ^ 3 * d) := by rw [mul_pow, mul_assoc]
    _ ≤ ((t + 1) ^ m) ^ 3 * ((24 * l) ^ 2 * j) := by gcongr
    _ ≤ ((t + 1) ^ m) ^ 3 * ((24 * ((t + 1) ^ T) ^ 3) ^ 2 * j) := by gcongr
    _ = _ := by
      rw [pow_add, mul_comm 6 T, mul_comm 3 m, pow_mul, pow_mul]
      ring

/-- Cancel the cost of one copy of the collision space. -/
private theorem cancel_cost {m d l j r s : ℕ} (hd : 0 < d) (h : m * d ≤ l * j)
    (he : j * r ≤ 2 * s * d ^ 2) : m * r ≤ 2 * l * d * s := by
  refine Nat.le_of_mul_le_mul_right ?_ hd
  calc
    _ = (m * d) * r := by ring
    _ ≤ l * (j * r) := (Nat.mul_le_mul_right _ h).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := (Nat.mul_le_mul_left _ he).trans_eq (by ring)

end

/-! ## Finite transfer -/

section

/-- For every word length, choose two digit budgets. The first inequality bounds the factor
`2 ^ (a + b)` by the powered average triangle degree up to polynomial loss. For each binary
induced matching on the excess upper digits, the second inequality exhibits a
large induced matching on the remaining coordinates. -/
public theorem four_transfer {I : Type*} [Fintype I] {n : ℕ}
    (x : Fin 3 → I → (Fin n → ZMod 4)) (hi : ∀ v, Function.Injective (x v))
    (hd : ∀ i, x 0 i + x 1 i + x 2 i = 0) (t : ℕ) :
    let m := Fintype.card I
    let T := Fintype.card {e : Fin 3 → I // x 0 (e 0) + x 1 (e 1) + x 2 (e 2) = 0}
    let L := 24 ^ 2 * (t + 1) ^ (6 * T + 3 * m)
    let h := 3 * (t * n)
    ∃ a ≤ h, ∃ b ≤ h, m ^ (3 * t) * 2 ^ (a + b) ≤ L * T ^ (3 * t) ∧
      ∀ (r : ℕ), ∀ y : Fin 3 → Fin r → (Fin (b - a) → ZMod 2),
        (∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) →
        ∃ s : ℕ, m ^ (3 * t) * r ≤ 2 * L * 2 ^ (a + b) * s ∧
          ∃ z : Fin 3 → Fin s → (Fin (h - a) → ZMod 4) × (Fin (a - b) → ZMod 2),
            ∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k := by
  intro m T L h
  rcases isEmpty_or_nonempty I with hI | hI
  · have hm : m = 0 := Fintype.card_eq_zero
    refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ?_, ?_⟩
    · cases t <;> simp [hm, L, Nat.mul_succ]
    intro r y hy
    cases t with
    | zero =>
      refine ⟨r, by simp [L]; omega, fun _ _ => 0, fun i j k => ?_⟩
      exact iff_of_true (by simp) ((hy i j k).mp (funext fun t => Fin.elim0 t))
    | succ t =>
      exact ⟨0, by simp [hm, Nat.mul_succ], fun _ i => i.elim0, fun i => i.elim0⟩
  obtain ⟨E, hE, hne, de, u, W, hu, he, hf⟩ := words x hi hd t
  obtain ⟨J, P, hj, hp, hm⟩ := balanced_box W
  obtain ⟨ne, cover, cost⟩ := boxes_cover W
  have hj' := ne J hj
  have hv := box_vertices W
  have h1 : u ^ 3 ≤ P := by
    rw [← hv 0 J hj, ← hp 0]
    let g e := (roll W 0 e, label (roll W) e)
    have hproj : (J.image g).image Prod.fst = J.image (roll W 0) := by
      rw [image_image]
      rfl
    rw [← hproj]
    exact card_image_le
  have h2 : P ≤ #J := (hp 0).ge.trans card_image_le
  have h3 : 0 < P := by
    rw [← hp 0]
    exact card_pos.mpr (hj'.image _)
  obtain ⟨a, ha, b, hb, hlow, hhigh, hab⟩ :=
    budgets h h1 h2 h3 (card_pos.mpr ⟨J, hj⟩)
  have hrate : m ^ (3 * t) * 2 ^ (a + b) ≤ L * #J :=
    rates hu (cost.trans (Nat.pow_le_pow_left hf 3)) hab
  refine ⟨a, ha, b, hb, hrate.trans (Nat.mul_le_mul_left _ ?_), ?_⟩
  · refine J.card_le_univ.trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm 3 t, pow_mul]
    exact Nat.pow_le_pow_left he 3
  intro r y hy
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, by simp, fun _ i => i.elim0, fun i => i.elim0⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨hx, hinj, hc⟩ := box_base W
  obtain ⟨U, _, hs, z, hz⟩ := transfer ha hb (roll W) hx hinj hc (boxes W) cover
    J hj hj' _ _ hv hp hm (box_rot W) hlow hhigh y hy
  rw [Fintype.card_fin, ← pow_add] at hs
  refine ⟨#U, cancel_cost (Nat.pow_pos (by decide)) hrate hs, ?_⟩
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  refine ⟨fun v i => z v (e.symm i), fun i j k => ?_⟩
  rw [hz, e.symm.injective.eq_iff, e.symm.injective.eq_iff]

end

end Cslib.QuotientIsolation
