/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `InformationTheory/Hamming.lean`)

public import Cslib.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Density
public import Mathlib.InformationTheory.Hamming
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Relative Hamming distance and Hamming distance one

The coordinates where two functions agree and those where they differ make up all the coordinates
(`card_filter_eq_add_hammingDist`), so agreeing on a subset `s` bounds the distance by
`Fintype.card ι - #s` (`Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn`) and the Hamming distance
is the number of coordinates times one minus the density of the coordinates of agreement
(`hammingDist_eq_card_mul_one_sub_dens`). The
relative Hamming distance is the probability that the two functions differ at a uniformly random
coordinate (`hammingDist_div_eq_expect`). A distance of at most `r + s` splits into one of at
most `r` followed by one of at most `s` (`exists_hammingDist_le_and_hammingDist_le`). Conversely, a
function within `s` of one of two functions more than `s + t` apart is more than `t` away from the
other (`Cslib.ForMathlib.lt_hammingDist_of_add_lt`).

Two functions are at Hamming distance one when they differ at exactly one coordinate
(`hammingDist_eq_one_iff`); changing one coordinate of a function to a new value moves it to
distance one (`hammingDist_update_of_ne`), and two functions at distance at most one that differ
at a coordinate differ only there (`update_eq_of_hammingDist_le_one`). Updating two functions at
the same coordinate changes their distance only through that coordinate
(`hammingDist_update_update`). Translating two functions by a common function keeps their
distance (`hammingDist_add_left`); over additive groups it is the norm of the difference
(`Cslib.ForMathlib.hammingNorm_sub`). The distance between functions on `ι₁ ⊕ ι₂` is the sum of
the distances between their halves (`hammingDist_sum_type`). The pairs of `A × B` at Hamming
distance one are the edges of the Hamming graph between `A` and `B` (`hammingEdges`); counting
them from either side gives the same number (`card_hammingEdges_comm`,
`card_hammingEdges_eq_sum_card_filter`).

## Main definitions

* `hammingEdges`: the pairs of `A × B` at Hamming distance one.

## Main results

* `card_filter_eq_add_hammingDist`, `Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn`,
  `hammingDist_eq_card_mul_one_sub_dens`: the coordinates of agreement and of disagreement.
* `hammingDist_div_eq_expect`: the relative Hamming distance is a probability.
* `exists_hammingDist_le_and_hammingDist_le`: splitting a distance.
* `hammingDist_eq_one_iff`: Hamming distance one.
* `update_eq_of_hammingDist_le_one`, `update_not_eq_of_hammingDist_le_one`: functions at distance
  at most one differ at most at one coordinate.
* `hammingDist_update_update`: updating two functions at the same coordinate.
* `hammingDist_add_left`, `hammingDist_add_right`: translations are isometries.
* `Cslib.ForMathlib.hammingNorm_sub`: over additive groups, the distance is the norm of the
  difference.
* `hammingNorm_sum_type`, `hammingDist_sum_type`: the Hamming norm and distance on `ι₁ ⊕ ι₂` add
  over the two halves.
* `card_hammingEdges_eq_sum_card_filter`: counting the edges of the Hamming graph.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-! ### Relative Hamming distance -/

/-- The Hamming distance counts the subtype of coordinates where the two functions differ. -/
theorem natCard_ne_eq_hammingDist (x y : ∀ i, β i) :
    Nat.card ({i | x i ≠ y i} : Set ι) = hammingDist x y := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq, hammingDist]

/-- The coordinates where two functions agree and those where they differ make up all the
coordinates. -/
theorem card_filter_eq_add_hammingDist (x y : ∀ i, β i) :
    #{i | x i = y i} + hammingDist x y = Fintype.card ι := by
  rw [hammingDist, ← card_univ]
  exact card_filter_add_card_filter_not _

/-- Agreement on a coordinate subset `s` bounds the Hamming distance by `Fintype.card ι - #s`. -/
theorem Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn {x y : ∀ i, β i} {s : Finset ι}
    (h : ∀ i ∈ s, x i = y i) : hammingDist x y ≤ Fintype.card ι - #s := by
  have htot := card_filter_eq_add_hammingDist x y
  have hle : #s ≤ #{i | x i = y i} := card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, h i hi⟩
  omega

/-- The Hamming distance is the number of coordinates times one minus the density of the
coordinates where the functions agree. -/
theorem hammingDist_eq_card_mul_one_sub_dens {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (x y : ∀ i, β i) : (hammingDist x y : 𝕜) = Fintype.card ι * (1 - dens {i | x i = y i}) := by
  rw [mul_sub, mul_one, natCast_card_mul_nnratCast_dens, ← card_filter_eq_add_hammingDist x y]
  push_cast
  ring

/-- **The relative Hamming distance is a probability**: that of the two functions differing at a
uniformly random coordinate. -/
theorem hammingDist_div_eq_expect {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜] (x y : ∀ i, β i) :
    (hammingDist x y : 𝕜) / Fintype.card ι = 𝔼 i, if x i ≠ y i then 1 else 0 := by
  rw [Fintype.expect_boole, nnratCast_dens, hammingDist]

/-- **Splitting a distance**: between two functions at Hamming distance at most `r + s` lies a
function at distance at most `r` from the first and at most `s` from the second. It takes the
values of the second on at most `r` of the coordinates where the two differ, and the values of the
first elsewhere. -/
theorem exists_hammingDist_le_and_hammingDist_le {x y : ∀ i, β i} {r s : ℕ}
    (h : hammingDist x y ≤ r + s) : ∃ z, hammingDist x z ≤ r ∧ hammingDist z y ≤ s := by
  classical
  set D := univ.filter fun i => x i ≠ y i
  obtain ⟨A, hAD, hA⟩ := exists_subset_card_eq (min_le_right r #D)
  refine ⟨fun i => if i ∈ A then y i else x i, ?_, ?_⟩
  · have hfilter : (univ.filter fun i => x i ≠ if i ∈ A then y i else x i) = A := by
      ext i
      by_cases hi : i ∈ A
      · simpa [hi] using (mem_filter.1 (hAD hi)).2
      · simp [hi]
    rw [hammingDist, hfilter, hA]
    exact min_le_left _ _
  · have hfilter : (univ.filter fun i => (if i ∈ A then y i else x i) ≠ y i) = D \ A := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi, D]
    have hD : #D ≤ r + s := h
    rw [hammingDist, hfilter, card_sdiff_of_subset hAD, hA]
    omega

/-- If two words are more than `s + t` apart, a word within distance `s` of the first is more than
`t` away from the second. -/
theorem Cslib.ForMathlib.lt_hammingDist_of_add_lt {x y w : ∀ i, β i} {s t : ℕ}
    (h : s + t < hammingDist x y) (hxw : hammingDist x w ≤ s) : t < hammingDist y w := by
  have := hammingDist_triangle_right x y w
  omega

/-! ### Hamming distance one -/

/-- Two functions are at Hamming distance one when they differ at exactly one coordinate. -/
theorem hammingDist_eq_one_iff {x y : ∀ i, β i} :
    hammingDist x y = 1 ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [hammingDist, card_eq_one]
  refine ⟨?_, fun ⟨i, hi, h⟩ => ⟨i, Finset.ext fun j => ?_⟩⟩
  · rintro ⟨i, hi⟩
    have hmem (j : ι) : x j ≠ y j ↔ j = i := by simpa using Finset.ext_iff.1 hi j
    exact ⟨i, (hmem i).2 rfl, fun j hj => not_not.1 fun h => hj ((hmem j).1 h)⟩
  · by_cases hj : j = i
    · simpa [hj] using hi
    · simpa [hj] using h j hj

/-- Changing one coordinate to a new value moves to Hamming distance one. -/
theorem hammingDist_update_of_ne [DecidableEq ι] {x : ∀ i, β i} {i : ι} {v : β i}
    (h : x i ≠ v) : hammingDist x (update x i v) = 1 :=
  hammingDist_eq_one_iff.2 ⟨i, by simpa using h, fun j hj => (update_of_ne hj _ _).symm⟩

/-- Two functions at Hamming distance at most one that differ at `i` differ only at `i`: changing
the `i`-th coordinate of the first to that of the second gives the second. -/
theorem update_eq_of_hammingDist_le_one [DecidableEq ι] {x y : ∀ i, β i}
    (h : hammingDist x y ≤ 1) {i : ι} (hi : x i ≠ y i) : update x i (y i) = y := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · exact update_self _ _ _
  · rw [update_of_ne hj]
    exact not_ne_iff.1 fun hne => hj (card_le_one.1 h j (by simpa using hne) i (by simpa using hi))

/-- Two Boolean functions at Hamming distance at most one that differ at `i` differ only at `i`:
the second is the first with its `i`-th bit flipped. -/
theorem update_not_eq_of_hammingDist_le_one [DecidableEq ι] {x y : ι → Bool}
    (h : hammingDist x y ≤ 1) {i : ι} (hi : x i ≠ y i) : update x i (!x i) = y := by
  rw [← Bool.eq_not_of_ne (Ne.symm hi), update_eq_of_hammingDist_le_one h hi]

/-- Updating two functions at the same coordinate changes their Hamming distance only through
that coordinate. -/
theorem hammingDist_update_update [DecidableEq ι] (x y : ∀ i, β i) (i : ι) (a b : β i) :
    hammingDist (update x i a) (update y i b) + (if x i ≠ y i then 1 else 0) =
      hammingDist x y + (if a ≠ b then 1 else 0) := by
  simp only [hammingDist, card_filter]
  rw [sum_apply_update_of_mem (mem_univ i)
      (fun j v => if v ≠ update y i b j then (1 : ℕ) else 0), update_self,
    sum_apply_update_of_notMem (notMem_erase i univ) (fun j v => if x j ≠ v then 1 else 0),
    ← add_sum_erase _ (fun j => if x j ≠ y j then 1 else 0) (mem_univ i)]
  ac_rfl

/-! ### Translations and disjoint unions -/

/-- Translating two functions by the same function on the left keeps their Hamming distance. -/
@[simp] theorem hammingDist_add_left [∀ i, Add (β i)] [∀ i, IsLeftCancelAdd (β i)]
    (a x y : ∀ i, β i) :
    hammingDist (a + x) (a + y) = hammingDist x y :=
  hammingDist_comp (fun i b => a i + b) fun i => add_right_injective (a i)

/-- Translating two functions by the same function on the right keeps their Hamming distance. -/
@[simp] theorem hammingDist_add_right [∀ i, Add (β i)] [∀ i, IsRightCancelAdd (β i)]
    (x y a : ∀ i, β i) :
    hammingDist (x + a) (y + a) = hammingDist x y :=
  hammingDist_comp (fun i b => b + a i) fun i => add_left_injective (a i)

/-- The Hamming distance between two functions is the Hamming norm of their difference. -/
theorem Cslib.ForMathlib.hammingNorm_sub [∀ i, AddGroup (β i)] (x y : ∀ i, β i) :
    hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, ne_eq, sub_eq_zero]

/-- The Hamming norm of a function on `ι₁ ⊕ ι₂` is the sum of the norms of its two halves. -/
theorem hammingNorm_sum_type {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Zero α]
    [DecidableEq α] (v : ι₁ ⊕ ι₂ → α) :
    hammingNorm v = hammingNorm (fun i => v (.inl i)) + hammingNorm (fun j => v (.inr j)) := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type]

/-- The Hamming distance between functions on `ι₁ ⊕ ι₂` is the sum of the distances between their
two halves. -/
theorem hammingDist_sum_type {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq α]
    (v w : ι₁ ⊕ ι₂ → α) :
    hammingDist v w = hammingDist (fun i => v (.inl i)) (fun i => w (.inl i)) +
      hammingDist (fun j => v (.inr j)) (fun j => w (.inr j)) := by
  simp only [hammingDist, card_filter, Fintype.sum_sum_type]

/-- Hamming distance on a product of finite types is the sum of the row distances. -/
theorem Cslib.ForMathlib.hammingDist_prod_type {κ : Type*} [Fintype κ]
    {α : ι × κ → Type*} [∀ p, DecidableEq (α p)] (x y : ∀ p, α p) :
    hammingDist x y = ∑ i, hammingDist (fun j => x (i, j)) (fun j => y (i, j)) := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type]

/-- The pairs of `A × B` at Hamming distance one: the edges of the Hamming graph between `A` and
`B`. -/
def hammingEdges (A B : Finset (∀ i, β i)) : Finset ((∀ i, β i) × ∀ i, β i) :=
  (A ×ˢ B).filter fun e => hammingDist e.1 e.2 = 1

variable {A B : Finset (∀ i, β i)}

/-- A pair is an edge between `A` and `B` exactly when its first entry is in `A`, its second entry
is in `B`, and they are at Hamming distance one. -/
@[simp] theorem mem_hammingEdges {e : (∀ i, β i) × ∀ i, β i} :
    e ∈ hammingEdges A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ hammingDist e.1 e.2 = 1 := by
  simp [hammingEdges, and_assoc]

/-- There are as many edges from `A` to `B` as from `B` to `A`. -/
theorem card_hammingEdges_comm (A B : Finset (∀ i, β i)) :
    #(hammingEdges A B) = #(hammingEdges B A) :=
  card_equiv (Equiv.prodComm _ _) fun e => by
    simp only [mem_hammingEdges, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hammingDist_comm e.2 e.1, and_left_comm]

/-- Splitting `B` splits the edges. -/
theorem card_hammingEdges_filter_add_card_hammingEdges_filter_not (p : (∀ i, β i) → Prop)
    [DecidablePred p] :
    #(hammingEdges A (B.filter p)) + #(hammingEdges A (B.filter fun b => ¬p b)) =
      #(hammingEdges A B) := by
  have h (q : (∀ i, β i) → Prop) [DecidablePred q] :
      hammingEdges A (B.filter q) = (hammingEdges A B).filter fun e => q e.2 := by
    ext e
    simp only [mem_hammingEdges, mem_filter]
    tauto
  rw [h, h, card_filter_add_card_filter_not]

/-- The number of edges is the sum over `A` of the numbers of neighbors in `B`. -/
theorem card_hammingEdges_eq_sum_card_filter (A B : Finset (∀ i, β i)) :
    #(hammingEdges A B) = ∑ a ∈ A, #{b ∈ B | hammingDist a b = 1} := by
  simp only [hammingEdges, card_filter, sum_product]
