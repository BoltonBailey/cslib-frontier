/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Positivity

/-!
# Discounted Fourier energy under a block expansion

Taking a partial Fourier coefficient in one four-bit block leaves a function of the
other blocks. Its nonzero modes correspond to the original modes with exactly that
choice of frequencies on the selected block. The geometric degree discount factors
across this decomposition.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace all four bits of block `i` by the word `t`. -/
@[expose] def putBlock (i : ι) (t : Fin 4 → Bool) (x : ι × Fin 4 → Bool) (p : ι × Fin 4) :=
  if p.1 = i then t p.2 else x p

/-- The Fourier coefficient on the selected block, keeping the other blocks fixed. -/
@[expose] noncomputable def partialCoeff (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (S : Finset (Fin 4)) (x : ι × Fin 4 → Bool) : ℝ :=
  𝔼 t, f (putBlock i t x) * chi ℝ S t

/-- Resampling one four-bit block preserves the uniform distribution. -/
private theorem expect_putBlock (f : (ι × Fin 4 → Bool) → ℝ) (i : ι) :
    (𝔼 x, 𝔼 t, f (putBlock i t x)) = 𝔼 x, f x := by
  let e : Equiv.Perm ((ι × Fin 4 → Bool) × (Fin 4 → Bool)) :=
    Function.Involutive.toPerm (fun p => (putBlock i p.2 p.1, fun j => p.1 (i, j))) (by
      rintro ⟨x, t⟩
      refine Prod.ext (funext fun p => ?_) (funext fun j => ?_)
      · rcases p with ⟨k, j⟩
        by_cases h : k = i
        · subst k
          simp [putBlock]
        simp [putBlock, h]
      · simp [putBlock])
  rw [← Fintype.expect_comp_fst (β := Fin 4 → Bool) f]
  exact (Fintype.expect_prod_type (fun p => f (e p).1)).symm.trans
    (Fintype.expect_equiv e _ _ fun _ => rfl)

private def blockPos (i : ι) : Fin 4 ↪ ι × Fin 4 :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem blockPos_apply (i : ι) (j : Fin 4) : blockPos i j = (i, j) := rfl

private def outside (i : ι) : Finset (ι × Fin 4) := univ.filter (fun p => p.1 ≠ i)

private theorem block_disjoint (i : ι) (S : Finset (Fin 4))
    {T : Finset (ι × Fin 4)} (hT : T ⊆ outside i) :
    Disjoint (S.map (blockPos i)) T := by
  refine disjoint_left.mpr fun p hp ht => ?_
  obtain ⟨k, _, rfl⟩ := mem_map.mp hp
  exact (mem_filter.mp (hT ht)).2 rfl

private theorem partialCoeff_zero (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (S : Finset (Fin 4)) {T : Finset (ι × Fin 4)} (hT : ¬ T ⊆ outside i) :
    fourierCoeff (partialCoeff f i S) T = 0 := by
  have h (x y : ι × Fin 4 → Bool) :
      partialCoeff f i S ((outside i).piecewise x y) = partialCoeff f i S x := by
    have he (t) : putBlock i t ((outside i).piecewise x y) = putBlock i t x := by
      funext p
      by_cases hpi : p.1 = i <;> simp [putBlock, outside, piecewise, hpi]
    simp only [partialCoeff, he]
  simpa only [h, Fintype.expect_const, ite_eq_right hT] using
    fourierCoeff_expect_piecewise (partialCoeff f i S) (outside i) T

private theorem partialCoeff_eq (f : (ι × Fin 4 → Bool) → ℝ) (i : ι)
    (S : Finset (Fin 4)) {T : Finset (ι × Fin 4)} (hT : T ⊆ outside i) :
    fourierCoeff (partialCoeff f i S) T = fourierCoeff f (S.map (blockPos i) ∪ T) := by
  unfold fourierCoeff partialCoeff
  rw [← expect_putBlock (fun x => f x * chi ℝ (S.map (blockPos i) ∪ T) x) i]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_mul]
  refine expect_congr rfl fun t _ => ?_
  have hs : chi ℝ (S.map (blockPos i)) (putBlock i t x) = chi ℝ S t := by
    simp [chi, prod_map, blockPos_apply, putBlock]
  have ht : chi ℝ T (putBlock i t x) = chi ℝ T x := by
    refine prod_congr rfl fun p hp => ?_
    simp [putBlock, (mem_filter.mp (hT hp)).2]
  rw [chi_union (block_disjoint i S hT), hs, ht, mul_assoc]

private theorem pair_unique (i : ι) {S S' : Finset (Fin 4)} {T T' : Finset (ι × Fin 4)}
    (hT : T ⊆ outside i) (hT' : T' ⊆ outside i)
    (h : S.map (blockPos i) ∪ T = S'.map (blockPos i) ∪ T') : (S, T) = (S', T') := by
  have hz {U : Finset (ι × Fin 4)} (hU : U ⊆ outside i) {p : ι × Fin 4} (hp : p.1 = i) :
      p ∉ U := fun hu => (mem_filter.mp (hU hu)).2 hp
  refine Prod.ext ?_ ?_
  · ext j
    have hj := congrArg (fun W => (i, j) ∈ W) h
    simpa [blockPos_apply, hz hT (p := (i, j)) rfl, hz hT' (p := (i, j)) rfl] using hj
  · ext p
    by_cases hp : p.1 = i
    · simp [hz hT hp, hz hT' hp]
    have hm (V : Finset (Fin 4)) : p ∉ V.map (blockPos i) := by
      intro hmem
      obtain ⟨_, _, rfl⟩ := mem_map.mp hmem
      exact hp rfl
    simpa [hm] using congrArg (fun W => p ∈ W) h

/-- Expanding along block `i` and charging its degree once preserves the energy bound. -/
theorem sum_partialCoeff_le (f : (ι × Fin 4 → Bool) → ℝ) (i : ι) :
    (∑ S : Finset (Fin 4), ((99 / 100 : ℝ) ^ 2) ^ S.card *
      noiseStability ((99 / 100 : ℝ) ^ 2) (partialCoeff f i S)) ≤
      noiseStability ((99 / 100 : ℝ) ^ 2) f := by
  simp only [noiseStability_eq_sum, mul_sum]
  rw [← sum_product']
  rw [← sum_filter_of_ne (p := fun p => p.2 ⊆ outside i) ?_]
  · refine sum_le_sum_of_injOn (fun p => p.1.map (blockPos i) ∪ p.2) ?_ (subset_univ _) ?_
      (fun _ _ _ => by positivity)
    · exact fun _ hp _ hq h => pair_unique i (mem_filter.mp hp).2 (mem_filter.mp hq).2 h
    · rintro ⟨S, T⟩ h
      have hT : T ⊆ outside i := (mem_filter.mp h).2
      rw [partialCoeff_eq f i S hT, card_union_of_disjoint (block_disjoint i S hT), card_map,
        pow_add, mul_assoc]
  · rintro ⟨S, T⟩ _ h
    by_contra hT
    exact h (by simp [partialCoeff_zero f i S hT])

end Cslib.Communication.Lifting
