/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Finset.card_le_mul_card_image`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting a finite set by its fibers

`Set.ncard` forms of the familiar `Finset` estimates.

## Main results

* `Set.sum_ncard_inter_mul`: double counting weighted incidences within a finite set.
* `Set.ncard_eq_sum_ncard_fiberwise`: a finite set mapped into a finset is the disjoint union of
  its fibers (`Finset.card_eq_sum_card_fiberwise`).
* `Set.sum_ncard_fiber_mem`, `Set.sum_ncard_fiber`: summing the fiber cardinalities of `f` over a
  finset `t` counts `{a | f a ∈ t}`, and summing over all values counts `Nat.card α`.
* `Set.ncard_le_mul_ncard_image`: a finite set whose fibers under `f` have at most `n` elements
  has at most `n` times as many elements as its image (`Finset.card_le_mul_card_image`).
* `Cslib.ForMathlib.Set.ncard_preimage_le_of_card_fiber_le`: if every fiber of `f` has at most
  `k` elements, the preimage of a set `U` has at most `k * U.ncard` elements.
* `Cslib.ForMathlib.Set.ncard_setOf_fst_mem_le`: along `e : α ≃ β × γ`, the elements whose first
  coordinate lies in `R` number at most `Nat.card γ * R.ncard`.
* `Set.ncard_image_le_ncard_image_of_factorsThrough`: if `f` factors through `g` on `s`, then
  `f` takes at most as many values on `s` as `g`.
* `Set.encard_lt_coe_iff_finite_ncard_lt`: `encard` and `ncard` agree below a natural number
  (`Set.encard_le_coe_iff_finite_ncard_le`).
* `Set.encard_le_three_of_subset`: a subset of `{a, b, c}` has at most three elements
  (`Finset.card_le_three`).
* `Set.exists_triple_of_encard_le_three`: a nonempty set with `encard ≤ 3` is the range of some
  triple `Fin 3 → α`.
* `Set.encard_le_coe_iff_forall_finset`: `s.encard ≤ k` iff every finite subset of `s` has
  cardinality at most `k`.
* `Set.finite_setOf_le_ncard_fiber`, `Set.mul_ncard_setOf_le_ncard_fiber_le`: a finite set has
  finitely many fibers with at least `n ≠ 0` elements, and at most `s.ncard / n` of them.
-/

public section

namespace Set

variable {α β γ : Type*}

open Classical in
/-- Summing weighted intersections with a finite set counts each element with the weights of
all sets containing it. -/
theorem sum_ncard_inter_mul [Fintype β] {R : Type*} [Semiring R]
    (A : β → Set α) (s : Finset α) (w : β → R) :
    ∑ i, ((A i ∩ (s : Set α)).ncard : R) * w i = ∑ a ∈ s, ∑ i with a ∈ A i, w i := by
  calc
    _ = ∑ i, ∑ a ∈ s.bipartiteAbove (fun i a => a ∈ A i) i, w i :=
      Finset.sum_congr rfl fun i _ => by
        have hset : A i ∩ (s : Set α) = ↑(s.filter fun a => a ∈ A i) := by
          ext a
          simp [and_comm]
        rw [hset, ncard_coe_finset, Finset.bipartiteAbove, Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (fun i a => a ∈ A i) (fun i _ => w i)

/-- A set has fewer than `k` elements, counted with `encard`, exactly when it is finite with fewer
than `k` elements counted with `ncard`. -/
theorem encard_lt_coe_iff_finite_ncard_lt {s : Set α} {k : ℕ} :
    s.encard < k ↔ s.Finite ∧ s.ncard < k := by
  refine ⟨fun h => ?_, fun ⟨hs, h⟩ => ?_⟩
  · have hs : s.Finite := encard_lt_top_iff.mp (h.trans (ENat.natCast_lt_top k))
    rw [← hs.cast_ncard_eq] at h
    exact ⟨hs, by exact_mod_cast h⟩
  · rw [← hs.cast_ncard_eq]
    exact_mod_cast h

/-- A subset of `{a, b, c}` has at most three elements, counted with `encard`. -/
theorem encard_le_three_of_subset {s : Set α} (a b c : α) (h : s ⊆ {a, b, c}) :
    s.encard ≤ 3 :=
  calc
    s.encard ≤ ({a, b, c} : Set α).encard := encard_le_encard h
    _ ≤ ({b, c} : Set α).encard + 1 := encard_insert_le {b, c} a
    _ ≤ ({c} : Set α).encard + 1 + 1 := add_le_add (encard_insert_le {c} b) le_rfl
    _ = 3 := by rw [encard_singleton]; rfl

/-- A nonempty set with at most three elements is listed by some triple of its elements. -/
theorem exists_triple_of_encard_le_three {s : Set α} (hne : s.Nonempty) (h3 : s.encard ≤ 3) :
    ∃ l : Fin 3 → α, (∀ i, l i ∈ s) ∧ ∀ m ∈ s, ∃ i, l i = m := by
  have hfin : s.Finite := finite_of_encard_le_coe h3
  have hn : s.encard = s.ncard := hfin.cast_ncard_eq.symm
  have h0 : s.ncard ≠ 0 := (ncard_pos hfin).2 hne |>.ne'
  have h3' : s.ncard ≤ 3 := by exact_mod_cast hn ▸ h3
  obtain h | h | h : s.ncard = 1 ∨ s.ncard = 2 ∨ s.ncard = 3 := by omega
  · have h1 : s.encard = 1 := by
      rw [hn, h]
      rfl
    obtain ⟨a, rfl⟩ := encard_eq_one.1 h1
    exact ⟨fun _ => a, fun _ => rfl, fun m hm => ⟨0, by simpa using hm.symm⟩⟩
  · have h2 : s.encard = 2 := by
      rw [hn, h]
      rfl
    obtain ⟨a, b, -, rfl⟩ := encard_eq_two.1 h2
    refine ⟨fun | 0 => a | 1 => b | 2 => b,
      fun | 0 => by simp | 1 => by simp | 2 => by simp, fun m hm => ?_⟩
    rcases hm with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · have h3e : s.encard = 3 := by
      rw [hn, h]
      rfl
    obtain ⟨a, b, e, -, -, -, rfl⟩ := encard_eq_three.1 h3e
    refine ⟨fun | 0 => a | 1 => b | 2 => e,
      fun | 0 => by simp | 1 => by simp | 2 => by simp, fun m hm => ?_⟩
    rcases hm with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- A set has at most `k` elements, counted with `encard`, iff every finite subset has cardinality
at most `k`. -/
theorem encard_le_coe_iff_forall_finset {s : Set α} {k : ℕ} :
    s.encard ≤ k ↔ ∀ t : Finset α, (t : Set α) ⊆ s → t.card ≤ k := by
  refine ⟨fun h t ht => ?_, fun h => ?_⟩
  · simpa only [encard_coe_eq_coe_finsetCard, Nat.cast_le] using (encard_le_encard ht).trans h
  · classical
    by_contra! hlt
    obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq (k := ((k + 1 : ℕ) : ℕ∞))
      (by simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt)
    have htFin : t.Finite := finite_of_encard_eq_coe ht
    have hcard : htFin.toFinset.card = k + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← encard_coe_eq_coe_finsetCard, Finite.coe_toFinset, ht]
    have := h htFin.toFinset (by simpa using hts)
    omega

/-- A finite set that `f` maps into the finset `t` is the disjoint union of its fibers over
`t`. -/
theorem ncard_eq_sum_ncard_fiberwise {s : Set α} (hs : s.Finite) {f : α → β} {t : Finset β}
    (H : MapsTo f s t) : s.ncard = ∑ b ∈ t, {a ∈ s | f a = b}.ncard := by
  classical
  lift s to Finset α using hs
  rw [ncard_coe_finset, Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ncard_coe_finset, Finset.coe_filter]
  rfl

/-- Summing the fiber cardinalities of `f` over a finset `t` counts `{a | f a ∈ t}`. -/
theorem sum_ncard_fiber_mem (f : α → β) (t : Finset β) (h : {a | f a ∈ t}.Finite) :
    ∑ b ∈ t, {a | f a = b}.ncard = {a | f a ∈ t}.ncard := by
  rw [ncard_eq_sum_ncard_fiberwise h fun _ ha => ha]
  refine Finset.sum_congr rfl fun b hb => congrArg ncard <| Set.ext fun a => ?_
  simp only [mem_ofPred_eq]
  exact ⟨fun ha => ⟨ha.symm ▸ hb, ha⟩, And.right⟩

/-- The fiber cardinalities of `f : α → β` sum to `Nat.card α`. -/
theorem sum_ncard_fiber [Finite α] [Fintype β] (f : α → β) :
    ∑ b, {a | f a = b}.ncard = Nat.card α := by
  simpa only [Finset.mem_univ, ofPred_true, ncard_univ] using
    sum_ncard_fiber_mem f Finset.univ (toFinite _)

/-- A finite set whose fibers under `f` have at most `n` elements has at most `n` times as many
elements as its image. -/
theorem ncard_le_mul_ncard_image {s : Set α} (hs : s.Finite) (f : α → β) (n : ℕ)
    (hn : ∀ b ∈ f '' s, {a ∈ s | f a = b}.ncard ≤ n) : s.ncard ≤ n * (f '' s).ncard := by
  classical
  lift s to Finset α using hs
  rw [ncard_coe_finset, ← Finset.coe_image, ncard_coe_finset]
  refine Finset.card_le_mul_card_image s n fun b hb => ?_
  have := hn b (by simpa using hb)
  rwa [← ncard_coe_finset, Finset.coe_filter]

/-- If `f` factors through `g` on `s`, that is, `f` agrees on any two points of `s` at which `g`
agrees, then `f` takes at most as many values on the finite set `s` as `g` does. -/
theorem ncard_image_le_ncard_image_of_factorsThrough {s : Set α} (hs : s.Finite) {f : α → β}
    {g : α → γ} (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (f '' s).ncard ≤ (g '' s).ncard := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have : Nonempty α := ⟨a₀⟩
  -- `f` is a function of `g` on `s`: read `f` off any point of `s` with the same value of `g`.
  have hfg : f '' s = (fun c => f (Function.invFunOn g s c)) '' (g '' s) := by
    rw [image_image]
    refine image_congr fun a ha => ?_
    exact (h _ (Function.invFunOn_mem ⟨a, ha, rfl⟩) a ha (Function.invFunOn_eq ⟨a, ha, rfl⟩)).symm
  exact hfg ▸ ncard_image_le (hs.image g)

/-- Over a finite set, the points whose fiber under `f` has at least `n ≠ 0` elements form a finite
set. -/
theorem finite_setOf_le_ncard_fiber {s : Set α} (hs : s.Finite) (f : α → β) {n : ℕ} (hn : n ≠ 0) :
    {b | n ≤ {a ∈ s | f a = b}.ncard}.Finite := by
  refine (hs.image f).subset fun b hb => ?_
  have hb : n ≤ {a ∈ s | f a = b}.ncard := hb
  obtain ⟨a, ha, hab⟩ := nonempty_of_ncard_ne_zero (by omega : {a ∈ s | f a = b}.ncard ≠ 0)
  exact ⟨a, ha, hab⟩

/-- **Heavy fibers are few.** A finite set has at most `s.ncard / n` points whose fiber under `f`
has at least `n` elements. This is the `Set.ncard` counterpart of Mathlib's
`Finset.mul_card_image_le_card_of_maps_to`. -/
theorem mul_ncard_setOf_le_ncard_fiber_le {s : Set α} (hs : s.Finite) (f : α → β) (n : ℕ) :
    n * {b | n ≤ {a ∈ s | f a = b}.ncard}.ncard ≤ s.ncard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set B := {b | n ≤ {a ∈ s | f a = b}.ncard}
  have hB : B.Finite := finite_setOf_le_ncard_fiber hs f hn.ne'
  classical
  rw [ncard_eq_toFinset_card _ hB, ncard_eq_toFinset_card _ hs]
  refine (Finset.mul_card_image_le_card_of_maps_to
    (s := hs.toFinset.filter fun a => f a ∈ B) (f := f)
    (fun _ ha => hB.mem_toFinset.mpr (Finset.mem_filter.mp ha).2) n
    (fun b hb => ?_)).trans (Finset.card_filter_le _ _)
  have hbB : b ∈ B := hB.mem_toFinset.mp hb
  rw [← ncard_coe_finset]
  refine (show n ≤ {a ∈ s | f a = b}.ncard from hbB).trans_eq (congrArg ncard ?_)
  ext a
  simp only [Finset.mem_coe, Finset.mem_filter, hs.mem_toFinset, mem_ofPred_eq]
  exact ⟨fun ⟨ha, hab⟩ => ⟨⟨ha, hab.symm ▸ hbB⟩, hab⟩, fun ⟨⟨ha, _⟩, hab⟩ => ⟨ha, hab⟩⟩

end Set

namespace Cslib.ForMathlib.Set

variable {α β γ : Type*}

/-- If every fiber of `f` has at most `k` elements, the preimage of a set `U` has at most `k`
times as many elements as `U`. -/
theorem ncard_preimage_le_of_card_fiber_le [Finite α] [Finite β] {f : α → β} {k : ℕ}
    (hf : ∀ b, Nat.card {a // f a = b} ≤ k) (U : Set β) : (f ⁻¹' U).ncard ≤ k * U.ncard :=
  (Set.ncard_le_mul_ncard_image (Set.toFinite _) f k fun b _ =>
    (Set.ncard_le_ncard (t := {a | f a = b}) fun _ => And.right).trans
      ((Nat.card_coe_set_eq _).symm.trans_le (hf b))).trans
    (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (Set.image_preimage_subset f U)))

/-- Along `e : α ≃ β × γ`, the elements whose first coordinate lies in `R` number at most
`Nat.card γ` per element of `R`. -/
theorem ncard_setOf_fst_mem_le [Finite β] [Finite γ] (e : α ≃ β × γ) (R : Set β) :
    {a | (e a).1 ∈ R}.ncard ≤ Nat.card γ * R.ncard := by
  have h : {a | (e a).1 ∈ R}.ncard ≤ (R ×ˢ (Set.univ : Set γ)).ncard :=
    Set.ncard_le_ncard_of_injOn e (fun _ ha => ⟨ha, Set.mem_univ _⟩) e.injective.injOn
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.mul_comm] at h

end Cslib.ForMathlib.Set
