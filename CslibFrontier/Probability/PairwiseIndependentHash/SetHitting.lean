/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PairwiseIndependentHash.Retention
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!
# Pairwise-Independent Hitting Bounds for Arbitrary Target Sets

Miss-probability bounds for hitting an arbitrary nonempty target set `G ⊆ Y` under a
pairwise-independent hash family, derived directly from the arbitrary-target moments and Chebyshev
bound in `CslibFrontier.Probability.PairwiseIndependentHash.Retention`.

## Main results

* `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_disjoint_image_le`: for nonempty
  `S : Finset X` and `G : Finset Y`, `dens {i | Disjoint (S.image (h i)) G} ≤ |Y| / (#S * #G)`.
* `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_forall_notMem_le`: over a nonempty
  finite domain `X`, a pairwise independent family misses `G` with probability at most
  `|Y| / (|X| * #G)`.
* `Cslib.Probability.IsPairwiseIndependentHash.dens_miss_target_set_le`: real-valued `Fin K`
  specialization of the arbitrary-target miss bound.
-/

public section

namespace Cslib.Probability.IsPairwiseIndependentHash

open Finset

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- **Chebyshev miss bound for arbitrary target sets**: for nonempty `S : Finset X` and
`G : Finset Y`, a pairwise-independent family misses `G` on `S` with density at most
`|Y| / (#S * #G)`. -/
theorem dens_filter_disjoint_image_le {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S : Finset X} (hS : S.Nonempty)
    {G : Finset Y} (hG : G.Nonempty) :
    dens {i | Disjoint (S.image (h i)) G} ≤ Fintype.card Y / (#S * #G) := by
  classical
  have hY : (0 : ℚ) < Fintype.card Y := by
    have : Nonempty Y := ⟨hG.choose⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hSp : (0 : ℚ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hGp : (0 : ℚ) < #G := Nat.cast_pos.mpr hG.card_pos
  set μ : ℚ := #S * (#G / Fintype.card Y)
  have hμ : 0 < μ := by positivity
  have hsub : ({i : ι | Disjoint (S.image (h i)) G} : Finset ι) ⊆
      ({i : ι | μ ≤ |(#{x ∈ S | h i x ∈ G} : ℚ) - μ|} : Finset ι) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hzero : #{x ∈ S | h i x ∈ G} = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun x hx ↦
        Finset.disjoint_left.mp hi (Finset.mem_image_of_mem _ hx)
    simp only [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ, le_refl]
  have hcheb := hh.dens_le_abs_card_filter_apply_mem_sub_le (𝕜 := ℚ) S G hμ
  have hmono : dens ({i : ι | Disjoint (S.image (h i)) G} : Finset ι) ≤
      dens ({i : ι | μ ≤ |(#{x ∈ S | h i x ∈ G} : ℚ) - μ|} : Finset ι) := by
    simp only [Finset.dens]
    gcongr
  have hle : (dens {i | Disjoint (S.image (h i)) G} : ℚ) ≤
      #S * (#G / Fintype.card Y) / μ ^ 2 :=
    ((NNRat.cast_le (K := ℚ)).mpr hmono).trans hcheb
  have hrhs : #S * (#G / Fintype.card Y) / μ ^ 2 = (Fintype.card Y : ℚ) / (#S * #G) := by
    simp only [μ]
    field_simp [hY.ne', hSp.ne', hGp.ne']
  rw [hrhs] at hle
  exact_mod_cast hle

/-- Over a nonempty finite domain `X`, a pairwise independent family misses a nonempty target set
`G` everywhere with probability at most `|Y| / (|X| * #G)`. -/
theorem dens_filter_forall_notMem_le [Fintype X] [Nonempty X] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {G : Finset Y} (hG : G.Nonempty) :
    dens {i | ∀ x : X, h i x ∉ G} ≤ Fintype.card Y / (Fintype.card X * #G) := by
  classical
  have hEq : ({i : ι | ∀ x : X, h i x ∉ G} : Finset ι) =
      ({i : ι | Disjoint (Finset.univ.image (h i)) G} : Finset ι) := by
    ext i
    simp [Finset.disjoint_left]
  convert hh.dens_filter_disjoint_image_le Finset.univ_nonempty hG using 1
  · congr 1
  · simp [Finset.card_univ]

/-- Real-valued `Fin K` wrapper for the arbitrary-target pairwise-independent hitting bound:
drawing `K > 0` pairwise independent samples from `Y`, the density of seeds missing a nonempty
target set `G ⊆ Y` is at most `|Y| / (#G * K)`. -/
theorem dens_miss_target_set_le {K : ℕ} (hK : 0 < K) {h : ι → Fin K → Y}
    (hh : IsPairwiseIndependentHash h) {G : Finset Y} (hG : G.Nonempty) :
    ((dens {s : ι | ∀ i : Fin K, h s i ∉ G} : ℚ≥0) : ℝ) ≤
      (Fintype.card Y : ℝ) / ((#G : ℝ) * (K : ℝ)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hq : dens {s : ι | ∀ i : Fin K, h s i ∉ G} ≤
      Fintype.card Y / (Fintype.card (Fin K) * #G) := by
    convert hh.dens_filter_forall_notMem_le hG using 2
    ext; simp
  simpa [NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast, Fintype.card_fin, mul_comm] using
    (NNRat.cast_le (K := ℝ)).2 hq

end Cslib.Probability.IsPairwiseIndependentHash
