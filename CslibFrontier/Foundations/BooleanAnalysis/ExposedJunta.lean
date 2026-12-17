/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import CslibFrontier.Foundations.BooleanAnalysis.LocalExtrema
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Boolean partitions by low-degree zero sets

The following original argument bounds the number of relevant coordinates of a Boolean
function whose two fibers are zero sets of degree-`k` real polynomials on the full cube.
A directed crossing from the support of `q` to its zero set in coordinate `i` is witnessed
by the nonvanishing of `q(x) p(flipOn {i} x)`. By Schwartz–Zippel, a relevant direction
therefore has crossing density at least `2 ^ (-2k)`. The local extrema bound limits how
many directions can have this density.

## Main results

* `Cslib.BitString.exists_junta_bound_of_lowDegree_partition` gives a uniform junta bound
  depending only on the degree.
-/

public section

namespace Cslib.BitString

open Finset LocalExtrema

variable {ι : Type*} [DecidableEq ι] {k : ℕ} {p q : (ι → Bool) → ℝ}

private theorem flip_mem_lowDegree (hp : p ∈ lowDegree ℝ ι k) (i : ι) :
    (fun x => p (flipOn {i} x)) ∈ lowDegree ℝ ι k := by
  refine comp_mem_lowDegree (φ := flipOn {i}) ?_ hp
  intro j
  by_cases h : j = i
  · subst j
    simp only [flipOn_singleton_self, bitVal_not]
    exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
  simp only [flipOn_singleton_of_ne h]
  exact bitVal_mem_lowDegree j

private theorem flip_interactions (hq : q ∈ lowDegree ℝ ι k) (A : Finset ι) :
    q ∈ interactions (fun i => flipOn {i}) A k := by
  refine (Submodule.span_le.mpr ?_ : lowDegree ℝ ι k ≤
    interactions (fun i => flipOn {i}) A k) hq
  rintro _ ⟨s, hs, rfl⟩
  apply Submodule.subset_span
  refine ⟨s, hs, fun i _ hi x => ?_⟩
  exact prod_congr rfl fun j hj => congrArg (bitVal ℝ)
    (flipOn_singleton_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) x)

private theorem dependsOn_of_crossings [Finite ι] (f : (ι → Bool) → Bool) (A : Finset ι)
    (hA : ∀ i x, f x = false → f (flipOn {i} x) = true → i ∈ A) :
    DependsOn f A := by
  let := Fintype.ofFinite ι
  intro x y hxy
  have hflip (i : ι) (hi : i ∉ A) (z : ι → Bool) : f (flipOn {i} z) = f z := by
    cases hz : f z <;> cases ht : f (flipOn {i} z)
    · rfl
    · exact (hi (hA i z hz ht)).elim
    · exact (hi (hA i _ ht (by rwa [flipOn_flipOn]))).elim
    · rfl
  have h (s : Finset ι) (hs : ∀ i ∈ s, i ∉ A) : f (flipOn s x) = f x := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [flipOn_insert hi, hflip i (hs _ (mem_insert_self _ _)),
        ih (fun j hj => hs j (mem_insert_of_mem hj))]
  rw [← flipOn_filter_ne x y, h]
  exact fun i hi hiA => (mem_filter.mp hi).2 (hxy i hiA)

/-- If both fibers of a Boolean function on the full cube are zero sets of real
polynomials of degree at most `k`, its value depends on a bounded number of bits,
uniformly over all finite cubes. -/
theorem exists_junta_bound_of_lowDegree_partition (k : ℕ) :
    ∃ C : ℕ, ∀ {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) (p q : (ι → Bool) → ℝ),
      p ∈ lowDegree ℝ ι k → q ∈ lowDegree ℝ ι k →
      (∀ x, p x = 0 ↔ f x = false) → (∀ x, q x = 0 ↔ f x = true) →
      ∃ S : Finset ι, S.card ≤ C ∧ DependsOn f (S : Set ι) := by
  classical
  refine ⟨4 ^ (2 ^ k - 1) * (2 ^ (k + k)) ^ (2 ^ k), ?_⟩
  intro ι _ f p q hp hq zp zq
  let := Fintype.ofFinite ι
  let A : Finset ι := {i | ∃ x, f x = false ∧ f (flipOn {i} x) = true}
  refine ⟨A, ?_, dependsOn_of_crossings f A fun i x hx hy =>
    mem_filter.mpr ⟨mem_univ i, x, hx, hy⟩⟩
  refine card_le_of_crossings (fun i _ => flipOn_involutive {i}) ?_
    (flip_interactions hq A) ?_
  · intro i _ j _ x
    funext l
    simp only [flipOn_apply]
    split_ifs <;> rfl
  intro i hi
  obtain ⟨x, hx, hy⟩ := (mem_filter.mp hi).2
  have hn : q * (fun y => p (flipOn {i} y)) ≠ 0 := by
    intro h
    have h₀ := congrFun h x
    simp [zp, zq, hx, hy] at h₀
  rw [Fintype.card_fun, Fintype.card_bool]
  refine (two_pow_card_le_two_pow_mul_card_ne_zero _
    (mul_mem_lowDegree hq (flip_mem_lowDegree hp i)) hn).trans ?_
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro y hy
  simpa [zp, zq] using hy

end Cslib.BitString
