/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle Zero-Counting Induction and Finite Cardinality Helpers

This module provides shared finite-cardinality combinators and Rolle's theorem zero-counting
induction on order-connected subsets of `ℝ`, reused across the Beta trinomial and bivariate
trinomial zero-bound modules.

## Main results

* `Cslib.ForMathlib.MvPolynomial.finite_ncard_subset_le`: finiteness and cardinality bound transfer
  along set inclusion.
* `Cslib.ForMathlib.MvPolynomial.finite_ncard_union_le`: finiteness and additive cardinality bound
  for unions.
* `Cslib.ForMathlib.MvPolynomial.rolle_zeros_le_succ`: on any `Set.OrdConnected` domain `I ⊆ ℝ`, if
  `f'` has at most `k` zeros in `I`, then `f` has at most `k + 1` zeros in `I`.

## Implementation notes

Interval convexity is stated via Mathlib's `Set.OrdConnected`, finiteness-from-finite-subsets
reuses `Set.encard_le_coe_iff_forall_finset` from `CslibFrontier.Foundations.Data.Set.Card`, and
finiteness/cardinality premises are kept unbundled (`(htf : t.Finite) (htc : t.ncard ≤ k)`) for
clean composition.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

/-- Finiteness and cardinality bound transfer along set inclusion. -/
lemma finite_ncard_subset_le {α : Type*} {s t : Set α} {k : ℕ}
    (hsub : s ⊆ t) (htf : t.Finite) (htc : t.ncard ≤ k) :
    s.Finite ∧ s.ncard ≤ k :=
  ⟨htf.subset hsub, (Set.ncard_le_ncard hsub htf).trans htc⟩

/-- Finiteness and additive cardinality bound for a union of two finite sets. -/
lemma finite_ncard_union_le {α : Type*} {s t : Set α} {a b : ℕ}
    (hsf : s.Finite) (hsc : s.ncard ≤ a) (htf : t.Finite) (htc : t.ncard ≤ b) :
    (s ∪ t).Finite ∧ (s ∪ t).ncard ≤ a + b :=
  ⟨hsf.union htf, (Set.ncard_union_le s t).trans (Nat.add_le_add hsc htc)⟩

private lemma exists_deriv_zero_between {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : I.OrdConnected) (hderiv : ∀ x ∈ I, HasDerivAt f (f' x) x)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (hfu : f u = 0) (hfv : f v = 0) :
    ∃ ξ ∈ I, u < ξ ∧ ξ < v ∧ f' ξ = 0 := by
  have hsub : Set.Icc u v ⊆ I := hconv.out hu hv
  have hcont : ContinuousOn f (Set.Icc u v) := fun x hx =>
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨ξ, ⟨huξ, hξv⟩, hξ0⟩ :=
    exists_hasDerivAt_eq_zero huv hcont (hfu.trans hfv.symm) fun x ⟨hx1, hx2⟩ =>
      hderiv x (hsub ⟨hx1.le, hx2.le⟩)
  exact ⟨ξ, hsub ⟨huξ.le, hξv.le⟩, huξ, hξv, hξ0⟩

/-- Rolle's theorem zero-counting induction: on any order-connected domain `I ⊆ ℝ`, if `f'` has
at most `k` zeros in `I`, then `f` has at most `k + 1` zeros in `I`. -/
lemma rolle_zeros_le_succ {k : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : I.OrdConnected) (hderiv : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hdf : {x ∈ I | f' x = 0}.Finite) (hdc : {x ∈ I | f' x = 0}.ncard ≤ k) :
    {x ∈ I | f x = 0}.Finite ∧ {x ∈ I | f x = 0}.ncard ≤ k + 1 := by
  induction k generalizing I with
  | zero =>
    have hempty : {x ∈ I | f' x = 0} = ∅ :=
      (Set.ncard_eq_zero hdf).mp (Nat.eq_zero_of_le_zero hdc)
    refine Set.encard_le_coe_iff_finite_ncard_le.mp
      (Set.encard_le_coe_iff_forall_finset.mpr fun F hF => Finset.card_le_one.mpr ?_)
    intro a ha b hb
    by_contra hab
    rcases hF ha with ⟨haI, hfa⟩
    rcases hF hb with ⟨hbI, hfb⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · obtain ⟨ξ, hξI, _, _, hξ0⟩ :=
        exists_deriv_zero_between hconv hderiv haI hbI hlt hfa hfb
      have hmem : ξ ∈ ({x ∈ I | f' x = 0} : Set ℝ) := ⟨hξI, hξ0⟩
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨ξ, hξI, _, _, hξ0⟩ :=
        exists_deriv_zero_between hconv hderiv hbI haI hlt hfb hfa
      have hmem : ξ ∈ ({x ∈ I | f' x = 0} : Set ℝ) := ⟨hξI, hξ0⟩
      rw [hempty] at hmem
      exact hmem
  | succ k ih =>
    refine Set.encard_le_coe_iff_finite_ncard_le.mp
      (Set.encard_le_coe_iff_forall_finset.mpr fun F hF => ?_)
    by_cases hcard : F.card ≤ 1
    · omega
    -- Peel off the minimum zero `m` and locate a critical point `ξ ∈ (m, m₂)` before the rest.
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let m := F.min' hFne
    have hm : m ∈ F := F.min'_mem hFne
    let F' := F.erase m
    have hF'card : F'.card + 1 = F.card := Finset.card_erase_add_one hm
    have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
    let m₂ := F'.min' hF'ne
    have hm₂' : m₂ ∈ F' := F'.min'_mem hF'ne
    have hm₂ : m₂ ∈ F := Finset.mem_of_mem_erase hm₂'
    have hlt_m : m < m₂ :=
      lt_of_le_of_ne (F.min'_le m₂ hm₂) (Finset.ne_of_mem_erase hm₂').symm
    rcases hF hm with ⟨hmI, hfm⟩
    rcases hF hm₂ with ⟨hm₂I, hfm₂⟩
    obtain ⟨ξ, hξI, _, hξm₂, hξ0⟩ :=
      exists_deriv_zero_between hconv hderiv hmI hm₂I hlt_m hfm hfm₂
    let I' : Set ℝ := {x ∈ I | ξ < x}
    have hconv' : I'.OrdConnected := by
      refine Set.ordConnected_iff.mpr ?_
      rintro u ⟨huI, huξ⟩ v ⟨hvI, _⟩ _ z ⟨huz, hzv⟩
      exact ⟨hconv.out huI hvI ⟨huz, hzv⟩, lt_of_lt_of_le huξ huz⟩
    have hderiv' : ∀ x ∈ I', HasDerivAt f (f' x) x := fun x hx => hderiv x hx.1
    have hsub_d : {x ∈ I' | f' x = 0} ⊆ {x ∈ I | f' x = 0} \ {ξ} := by
      rintro x ⟨⟨hxI, hxξ⟩, hx0⟩
      exact ⟨⟨hxI, hx0⟩, Set.mem_singleton_iff.not.mpr (ne_of_gt hxξ)⟩
    have hsdiff_eq : ({x ∈ I | f' x = 0} \ {ξ}).ncard + 1 = {x ∈ I | f' x = 0}.ncard :=
      Set.ncard_sdiff_singleton_add_one ⟨hξI, hξ0⟩ hdf
    rcases finite_ncard_subset_le hsub_d hdf.sdiff (by omega : ({x ∈ I | f' x = 0} \ {ξ}).ncard ≤ k)
      with ⟨hd'f, hd'c⟩
    rcases ih hconv' hderiv' hd'f hd'c with ⟨hZ'f, hZ'c⟩
    have hF'sub : (F' : Set ℝ) ⊆ {x ∈ I' | f x = 0} := by
      intro x hx
      have hxF' : x ∈ F' := Finset.mem_coe.mp hx
      rcases hF (Finset.mem_of_mem_erase hxF') with ⟨hxI, hfx⟩
      exact ⟨⟨hxI, lt_of_lt_of_le hξm₂ (F'.min'_le x hxF')⟩, hfx⟩
    have hle' : F'.card ≤ {x ∈ I' | f x = 0}.ncard := by
      rw [← Set.ncard_coe_finset F']
      exact Set.ncard_le_ncard hF'sub hZ'f
    omega

end Cslib.ForMathlib.MvPolynomial

end
