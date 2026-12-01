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
* `Set.ncard_le_mul_ncard_image`: a finite set whose fibers under `f` have at most `n` elements
  has at most `n` times as many elements as its image (`Finset.card_le_mul_card_image`).
* `Set.ncard_image_le_ncard_image_of_factorsThrough`: if `f` factors through `g` on `s`, then
  `f` takes at most as many values on `s` as `g`.
* `Set.encard_lt_coe_iff_finite_ncard_lt`: `encard` and `ncard` agree below a natural number
  (`Set.encard_le_coe_iff_finite_ncard_le`).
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
