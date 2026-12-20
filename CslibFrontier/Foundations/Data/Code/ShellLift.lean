/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Module.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Foundations.Data.Hamming

/-!
# Enlarging the length of exact-distance Hamming covers

Replace each outer symbol by a block with that symbol as its sum. For every prescribed
nonzero change of sum, the block offers a choice of colors at distance one. Across any
`k` changed blocks, a Vandermonde matrix combines the independent choices into `k` colors.

## Main results

* `Cslib.Code.exists_shell_lift` constructs a coloring that realizes every new color above
  every prescribed outer word at distance exactly `k`.
* `Cslib.Code.exists_expanded_shell_cover` bounds the size of a lifted cover by averaging.

This is an original finite construction motivated by the all-length covering density
question. Its two auxiliary fields may have unrelated characteristics.
-/

open Finset Function

namespace Cslib.Code

variable {I T X W K D F : Type*}

private theorem smaller {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (h : Fintype.card B ≤ Fintype.card A) : ∃ f : A → B, Surjective f := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le h
  exact ⟨invFun e, (leftInverse_invFun e.injective).surjective⟩

variable [Field X] [DecidableEq X] [Fintype W] [AddCommGroup W] [Module X W]

private theorem change_moment (x : W → X) (d : X) (hd : d ≠ 0) (v : W) :
    ∃ y : W → X, hammingDist x y = 1 ∧ ∑ w, y w = ∑ w, x w + d ∧
      ∑ w, y w • w = v := by
  classical
  let a := d⁻¹ • (v - ∑ w, x w • w)
  let y := update x a (x a + d)
  refine ⟨y, hammingDist_update_of_ne (by simpa using hd), ?_, ?_⟩
  · have hy (w : W) : y w = x w + if w = a then d else 0 := by
      by_cases h : w = a <;> simp [y, h]
    simp [hy, sum_add_distrib]
  · have hy (w : W) : y w • w = x w • w + if w = a then d • w else 0 := by
      by_cases h : w = a <;> simp [y, h, add_smul]
    simp only [hy, sum_add_distrib, Fintype.sum_ite_eq', a, smul_inv_smul₀ hd, add_sub_cancel]

variable [Field K] [AddCommGroup D]

private def lineColor (j : Option K) (v : K × D) : K × K × D :=
  match j with
  | none => (0, v.1, v.2)
  | some a => (v.1, a * v.1, v.2)

private theorem line_step (x : Option K → K × D) (b : K × K × D) :
    ∃ j v, lineColor j v = lineColor j (x j) + b := by
  obtain ⟨u, v, w⟩ := b
  by_cases h : u = 0
  · exact ⟨none, x none + (v, w), by simp [lineColor, h, Prod.ext_iff]⟩
  let j := some (v / u)
  refine ⟨j, x j + (u, w), ?_⟩
  simp [j, lineColor, mul_add, div_mul_cancel₀ _ h]

variable [Fintype K]

private theorem block_color [Fintype D] (h : Fintype.card (K × D) ≤ Fintype.card W) :
    ∃ f : (Option K × W → X) → K × K × D,
      ∀ x d, d ≠ (0 : X) → ∀ b, ∃ y, hammingDist x y = 1 ∧
        ∑ t, y t = ∑ t, x t + d ∧ f y = b := by
  classical
  obtain ⟨g, hg⟩ := smaller h
  let m := fun a : W → X => g (∑ w, a w • w)
  let f := fun x : Option K × W → X => ∑ j, lineColor j (m (fun w => x (j, w)))
  refine ⟨f, fun x d hd b => ?_⟩
  let u := fun j w => x (j, w)
  obtain ⟨j, v, hv⟩ := line_step (fun l => m (u l)) (b - f x)
  obtain ⟨w, hw⟩ := hg v
  obtain ⟨a, ha, hs, hm⟩ := change_moment (u j) d hd w
  let y := fun t : Option K × W => update u j a t.1 t.2
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [Cslib.ForMathlib.hammingDist_prod_type, Fintype.sum_eq_single j]
    · simpa [y, u] using ha
    · intro l hl
      simp [y, update_of_ne hl, u]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have he (l : Option K) :
        ∑ t, y (l, t) = ∑ t, x (l, t) + if l = j then d else 0 := by
      by_cases hl : l = j
      · subst l
        simpa [y, u] using hs
      simp [y, u, hl]
    simp [he, sum_add_distrib]
  · have he (l : Option K) : lineColor l (m (fun t => y (l, t))) =
        lineColor l (m (u l)) + if l = j then b - f x else 0 := by
      by_cases hl : l = j
      · subst l
        have hma : m a = v := by simp only [m, hm, hw]
        simpa [y, hma] using hv
      simp [y, hl]
    change ∑ l, lineColor l (m (fun t => y (l, t))) = b
    simp only [he, sum_add_distrib, Fintype.sum_ite_eq']
    exact add_sub_cancel _ _

variable [Field F]

private theorem moments (α : I ↪ F) {k : ℕ} (s : Finset I) (hs : s.card = k)
    (b : Fin k → F) :
    ∃ c : I → F, ∀ j : Fin k, ∑ i ∈ s, c i * α i ^ j.val = b j := by
  classical
  let e := (equivFinOfCardEq hs).symm
  let v : Fin k → F := fun j => α (e j)
  have hv : Injective v := α.injective.comp (Subtype.val_injective.comp e.injective)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  obtain ⟨a, ha⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu b
  let c (i : I) := if hi : i ∈ s then a (e.symm ⟨i, hi⟩) else 0
  refine ⟨c, fun j => ?_⟩
  rw [← sum_finset_coe]
  refine (e.sum_comp (fun i : s => c i * α i ^ j.val)).symm.trans ?_
  simpa [Matrix.vecMul, dotProduct, c, v] using congrFun ha j

variable [Fintype I]

private theorem lift_blocks [Fintype T] {k : ℕ}
    (α : I ↪ F) (f : (T → X) → F)
    (hf : ∀ x d, d ≠ (0 : X) → ∀ b, ∃ y, hammingDist x y = 1 ∧
      ∑ t, y t = ∑ t, x t + d ∧ f y = b) :
    ∃ g : (I × T → X) → Fin k → F, ∀ (x : I × T → X) (z : I → X),
      hammingDist (fun i => ∑ t, x (i, t)) z = k →
      ∀ b, ∃ y, hammingDist x y = k ∧ (∀ i, ∑ t, y (i, t) = z i) ∧ g y = b := by
  classical
  let g := fun (u : I × T → X) (j : Fin k) => ∑ i, f (fun t => u (i, t)) * α i ^ j.val
  refine ⟨g, fun x z hx b => ?_⟩
  let u := fun i t => x (i, t)
  let a := fun i => ∑ t, u i t
  let s := univ.filter fun i => a i ≠ z i
  have hs : s.card = k := hx
  obtain ⟨c, hc⟩ := moments α s hs (b - g x)
  have step (i : I) : ∃ y : T → X, hammingDist (u i) y = (if i ∈ s then 1 else 0) ∧
      ∑ t, y t = z i ∧ f y = f (u i) + (if i ∈ s then c i else 0) := by
    by_cases h : i ∈ s
    · have hn : z i - a i ≠ 0 := sub_ne_zero.mpr (mem_filter.mp h).2.symm
      obtain ⟨y, hy, hsum, hcol⟩ := hf (u i) _ hn (f (u i) + c i)
      refine ⟨y, by simpa [h] using hy, ?_, by simpa [h] using hcol⟩
      rw [hsum]
      exact (add_comm (a i) _).trans (sub_add_cancel _ _)
    · have he : a i = z i := by simpa [s] using h
      exact ⟨u i, by simp [h], he, by simp [h]⟩
  choose y hy hsum hcol using step
  refine ⟨fun t => y t.1 t.2, ?_, hsum, ?_⟩
  · rw [Cslib.ForMathlib.hammingDist_prod_type]
    change ∑ i, hammingDist (u i) (y i) = k
    simp [hy, hs]
  · funext j
    change ∑ i, f (y i) * α i ^ j.val = b j
    simp only [hcol, add_mul, sum_add_distrib, ite_mul, zero_mul, ← sum_filter]
    rw [filter_mem_eq_inter, univ_inter, hc]
    exact (add_comm (g x j) _).trans (sub_add_cancel (b j) _)

/-- A finite length transfer for Hamming shells over the field `X`. A block has
`(|K| + 1) |W|` positions. For any prescribed outer word at distance exactly `k` from
the block sums, every one of `|F| ^ k` colors occurs at distance exactly `k` above that word.
The vector space `W` over `X` supplies `⌊|W| / |K|⌋` complete groups of `|K|` labels. -/
public theorem exists_shell_lift [Fintype F] (k : ℕ)
    (hc : Fintype.card F ≤ Fintype.card K ^ 2 * (Fintype.card W / Fintype.card K))
    (hi : Fintype.card I ≤ Fintype.card F) :
    ∃ g : (I × (Option K × W) → X) → Fin k → F,
      ∀ (x : I × (Option K × W) → X) (z : I → X),
        hammingDist (fun i => ∑ t, x (i, t)) z = k →
        ∀ b, ∃ y, hammingDist x y = k ∧ (∀ i, ∑ t, y (i, t) = z i) ∧ g y = b := by
  obtain ⟨α⟩ := Embedding.nonempty_of_card_le hi
  let l := Fintype.card W / Fintype.card K
  have : NeZero l := ⟨fun h => by
    have hle : Fintype.card F ≤ Fintype.card K ^ 2 * l := hc
    simp [h] at hle⟩
  have hw : Fintype.card (K × ZMod l) ≤ Fintype.card W := by
    rw [Fintype.card_prod, ZMod.card]
    exact Nat.mul_div_le _ _
  have hcap : Fintype.card F ≤ Fintype.card (K × K × ZMod l) := by
    simpa only [Fintype.card_prod, ZMod.card, sq, mul_assoc, l] using hc
  obtain ⟨f, hf⟩ := block_color (X := X) hw
  obtain ⟨r, hr⟩ := smaller hcap
  refine lift_blocks α (r ∘ f) fun x d hd b => ?_
  obtain ⟨c, rfl⟩ := hr b
  obtain ⟨y, hy, hs, he⟩ := hf x d hd c
  exact ⟨y, hy, hs, congrArg r he⟩

private theorem small_fiber {A B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (S : Finset A) (f : A → B) : ∃ b, #{a ∈ S | f a = b} * Fintype.card B ≤ S.card := by
  obtain ⟨b, _, hb⟩ := exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
    (s := S) (t := univ) (f := f) (w := fun _ => Fintype.card B) (b := S.card)
    (fun _ _ => mem_univ _) univ_nonempty (by simp [mul_comm])
  exact ⟨b, by simpa only [sum_const, smul_eq_mul] using hb⟩

/-- Expand an arbitrary exact-distance cover by blocks of length `(|K| + 1) |W|`.
The fraction of words in the resulting cover is at most the original fraction divided
by `|F| ^ k`. The seed and the resulting cover need not be linear. -/
public theorem exists_expanded_shell_cover [Fintype X] [Fintype F] (k : ℕ)
    (hc : Fintype.card F ≤ Fintype.card K ^ 2 * (Fintype.card W / Fintype.card K))
    (hi : Fintype.card I ≤ Fintype.card F)
    (C : Finset (I → X)) (hC : ∀ x, ∃ z ∈ C, hammingDist x z = k) :
    ∃ S : Finset (I × (Option K × W) → X), (∀ x, ∃ y ∈ S, hammingDist x y = k) ∧
      S.card * (Fintype.card X ^ Fintype.card I * Fintype.card F ^ k) ≤
        Fintype.card X ^ Fintype.card (I × (Option K × W)) * C.card := by
  classical
  obtain ⟨g, hg⟩ := exists_shell_lift (X := X) (K := K) (W := W) k hc hi
  let a := fun (x : I × (Option K × W) → X) i => ∑ t, x (i, t)
  let f := fun p : (I × (Option K × W) → X) × (I → X) => (a p.1 - p.2, g p.1)
  obtain ⟨⟨u, b⟩, hb⟩ := small_fiber (univ ×ˢ C) f
  let T := (univ ×ˢ C).filter fun p => f p = (u, b)
  refine ⟨T.image Prod.fst, fun x => ?_, ?_⟩
  · obtain ⟨z, hz, hd⟩ := hC (a x - u)
    have he : hammingDist (a x) (z + u) = k := by
      simpa only [hammingDist, Pi.sub_apply, Pi.add_apply, ne_eq, sub_eq_iff_eq_add] using hd
    obtain ⟨y, hy, ha, hgy⟩ := hg x (z + u) he b
    have hm : (y, z) ∈ T := by
      have hay : a y = z + u := funext ha
      simp [T, f, hz, hay, hgy]
    exact ⟨y, mem_image_of_mem Prod.fst hm, hy⟩
  · refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_product,
      card_univ, T] using hb

end Cslib.Code
