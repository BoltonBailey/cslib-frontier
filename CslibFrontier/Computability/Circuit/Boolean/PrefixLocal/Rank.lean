/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of the difference of two gate energies

Subtracting evaluations at two settings of some coordinates cancels monomials
avoiding those coordinates. Apply this first to the output bit, then to the data.
All columns of the difference matrix therefore lie in a translate of the space of
degree-`k` functions of the control bits when the gate has order `k + 2`.

## Main results

* `Cslib.BitString.PrefixLocal.card_le_of_independent_differences`: bounds the number of
  linearly independent output-difference rows in terms of the number of control bits alone.
-/

public section

namespace Cslib.BitString.PrefixLocal

variable {κ τ A Y : Type} {k : ℕ}

private theorem sub_mem_of_split {φ : Y → (κ → Bool) → τ → Bool}
    (hφ : ∀ i, (∃ d : Y → Bool, ∀ y c, φ y c i = d y) ∨
      ∃ j, ∀ y c, φ y c i = c j) {E : (τ → Bool) → ℝ} (hE : E ∈ lowDegree ℝ τ (k + 1))
    (y z : Y) : (fun c => E (φ y c) - E (φ z c)) ∈ lowDegree ℝ κ k := by
  classical
  have hd (w : Y) (i : τ) : (fun c => bitVal ℝ (φ w c i)) ∈ lowDegree ℝ κ 1 := by
    rcases hφ i with ⟨d, h⟩ | ⟨j, h⟩
    · simp only [h]
      exact const_mem_lowDegree _ _
    · simp only [h]
      exact bitVal_mem_lowDegree _
  suffices h : lowDegree ℝ τ (k + 1) ≤ (lowDegree ℝ κ k).comap
      (LinearMap.funLeft ℝ ℝ (φ y) - LinearMap.funLeft ℝ ℝ (φ z)) from h hE
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, hs, rfl⟩
  change s.card ≤ k + 1 at hs
  change (fun c => monomial ℝ s (φ y c) - monomial ℝ s (φ z c)) ∈ lowDegree ℝ κ k
  by_cases h : ∀ i ∈ s, ∀ c, φ y c i = φ z c i
  · have he (c) : monomial ℝ s (φ y c) = monomial ℝ s (φ z c) :=
      Finset.prod_congr rfl fun i hi => congrArg (bitVal ℝ) (h i hi c)
    simp only [he, sub_self]
    exact const_mem_lowDegree _ _
  push Not at h
  obtain ⟨i, hi, c, hne⟩ := h
  obtain ⟨d, he⟩ := (hφ i).resolve_right fun ⟨j, hj⟩ =>
    hne ((hj y c).trans (hj z c).symm)
  have hdeg : monomial ℝ (s.erase i) ∈ lowDegree ℝ τ k :=
    monomial_mem_lowDegree (by
      rw [Finset.card_erase_of_mem hi]
      lia)
  have hterm (w : Y) : (fun c => monomial ℝ s (φ w c)) ∈ lowDegree ℝ κ k := by
    convert (lowDegree ℝ κ k).smul_mem (bitVal ℝ (d w)) (comp_mem_lowDegree (hd w) hdeg) using 1
    funext u
    simpa only [monomial, Pi.smul_apply, smul_eq_mul, he] using
      (Finset.mul_prod_erase s (fun j => bitVal ℝ (φ w u j)) hi).symm
  exact (lowDegree ℝ κ k).sub_mem (hterm y) (hterm z)

/-- For each data word `y`, every wire is either fixed by the data or copies a control
bit. The independent rows of the output-energy difference are bounded in terms of
the number of controls alone. This is an original finite bound. -/
theorem card_le_of_independent_differences [Fintype κ] [Finite Y]
    {φ : Y → (κ → Bool) → τ → Bool}
    (hφ : ∀ i, (∃ d : Y → Bool, ∀ y c, φ y c i = d y) ∨ ∃ j, ∀ y c, φ y c i = c j)
    {E : (Option τ → Bool) → ℝ} (hE : E ∈ lowDegree ℝ (Option τ) (k + 2))
    (u : A → κ → Bool) (s : Finset A)
    (hi : LinearIndependent ℝ (fun a : ↥s => fun y =>
      E (fun i => i.elim false (φ y (u a.val))) - E (fun i => i.elim true (φ y (u a.val))))) :
    s.card ≤ 1 + (Fintype.card κ + 1) ^ k := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · suffices s = ∅ by simp [this]
    exact Finset.eq_empty_of_forall_notMem fun a ha => hi.ne_zero ⟨a, ha⟩ (Subsingleton.elim _ _)
  obtain ⟨z⟩ := hY
  let F := fun w : τ → Bool => E (fun i => i.elim false w) - E (fun i => i.elim true w)
  have hF : F ∈ lowDegree ℝ τ (k + 1) := by
    apply sub_mem_of_split (φ := fun b (w : τ → Bool) i => Option.elim i b w) _ hE false true
    rintro (_ | i)
    · exact .inl ⟨id, fun _ _ => rfl⟩
    · exact .inr ⟨i, fun _ _ => rfl⟩
  let M : Matrix (↥s) Y ℝ := Matrix.of fun a y => F (φ y (u a.val))
  let L := LinearMap.funLeft ℝ ℝ (fun a : ↥s => u a.val)
  let V := (lowDegree ℝ κ k).map L
  have hcol : Submodule.span ℝ (Set.range M.col) ≤ Submodule.span ℝ {M.col z} ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup.mpr ⟨M.col z, Submodule.subset_span (Set.mem_singleton _),
      M.col y - M.col z, ⟨_, sub_mem_of_split hφ hF y z, rfl⟩, add_sub_cancel _ _⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ {M.col z}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℝ) ({M.col z} : Set (↥s → ℝ)))
  have hv : Module.finrank ℝ V ≤ (Fintype.card κ + 1) ^ k :=
    (Submodule.finrank_map_le _ _).trans
      ((finrank_lowDegree_le (R := ℝ) k).trans (card_filter_card_le_le_pow k))
  have hr : M.rank = Fintype.card (↥s) := LinearIndependent.rank_matrix (M := M) hi
  rw [Fintype.card_coe] at hr
  rw [← hr, ← M.finrank_span_range_col]
  exact (Submodule.finrank_mono hcol).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add h1 hv))

end Cslib.BitString.PrefixLocal
