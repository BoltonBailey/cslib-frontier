/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon

import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Block Interpolation Counting

Over a finite field `F` of cardinality `q`, each coefficient vector `c : Fin d → F` (encoding a
univariate polynomial of degree strictly less than `d`) determines a graph
`Cslib.polynomialBlock F d c ⊆ F × F`. This module establishes the exact fiber-counting property
for **coefficient vectors** via Lagrange interpolation and rank–nullity: every set `S ⊆ F × F` of
at most `d` points with pairwise distinct first coordinates is contained in the graphs of exactly
`q ^ (d - |S|)` coefficient vectors `c : Fin d → F`, and every set `S ⊆ F × F` of size at most `d`
is contained in the graphs of at most `q ^ (d - |S|)` coefficient vectors.

Note that the count is over coefficient vectors `Fin d → F`, not distinct graph subsets: when
`d > q`, distinct coefficient vectors can yield the same graph (for instance, over `ZMod 2` with
`d = 3`, `0` and `X ^ 2 + X` have identical graphs).

## Main results

* `Cslib.card_polynomialBlock_containing_eq`: exact count
  `Fintype.card F ^ (d - S.card)` of coefficient vectors `c : Fin d → F` whose graph contains a set
  `S` of at most `d` points with distinct first coordinates.
* `Cslib.card_polynomialBlock_containing_le`: upper bound
  `≤ Fintype.card F ^ (d - S.card)` on coefficient vectors `c : Fin d → F` for an arbitrary point
  set `S` of cardinality at most `d`.
-/

public section

namespace Cslib

open Cslib Finset Polynomial

/-- Over a finite field `F`, for any set `S ⊆ F × F` of at most `d` points with pairwise distinct
first coordinates, exactly `Fintype.card F ^ (d - S.card)` coefficient vectors `c : Fin d → F` have
`S ⊆ Cslib.polynomialBlock F d c`. -/
theorem card_polynomialBlock_containing_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (S : Finset (F × F)) (hS : S.card ≤ d)
    (hrow : ∀ p ∈ S, ∀ p' ∈ S, p.fst = p'.fst → p = p') :
    (Finset.univ.filter fun c : Fin d → F => S ⊆ Cslib.polynomialBlock F d c).card =
      Fintype.card F ^ (d - S.card) := by
  classical
  let ev : (Fin d → F) →ₗ[F] (S → F) :=
    { toFun := fun c p => ∑ i : Fin d, c i * p.val.fst ^ (i : ℕ)
      map_add' := fun c₁ c₂ => by
        funext p
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hsurj : Function.Surjective ev := by
    intro y
    have hinj : Set.InjOn (fun p : S => p.val.fst) ((Finset.univ : Finset S) : Set S) :=
      fun p _ p' _ h => Subtype.ext (hrow p.val p.property p'.val p'.property h)
    let P : F[X] := Lagrange.interpolate Finset.univ (fun p : S => p.val.fst) y
    have hdeg : P.degree < (d : WithBot ℕ) := by
      have h1 : P.degree < ((Finset.univ : Finset S).card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt y hinj
      have hcard : (Finset.univ : Finset S).card = S.card := by simp
      rw [hcard] at h1
      exact h1.trans_le (by exact_mod_cast hS)
    let c : Fin d → F := Polynomial.degreeLTEquiv F d ⟨P, Polynomial.mem_degreeLT.2 hdeg⟩
    refine ⟨c, ?_⟩
    funext p
    have hev : ∑ i : Fin d, c i * p.val.fst ^ (i : ℕ) = P.eval p.val.fst := by
      have h1 := Polynomial.eval_eq_sum_degreeLTEquiv
        (Polynomial.mem_degreeLT.2 hdeg) p.val.fst
      simpa [c] using h1.symm
    change ∑ i : Fin d, c i * p.val.fst ^ (i : ℕ) = y p
    rw [hev]
    exact Lagrange.eval_interpolate_at_node y hinj (mem_univ p)
  let target : S → F := fun p => p.val.snd
  obtain ⟨c₀, hc₀⟩ := hsurj target
  have hmem_iff : ∀ c : Fin d → F,
      S ⊆ Cslib.polynomialBlock F d c ↔ c - c₀ ∈ LinearMap.ker ev := by
    intro c
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hc₀]
    constructor
    · intro hsub
      funext p
      exact (Cslib.mem_polynomialBlock.1 (hsub p.property)).symm
    · intro heq p hp
      exact Cslib.mem_polynomialBlock.2 (congrFun heq ⟨p, hp⟩).symm
  let fiber := Finset.univ.filter fun c : Fin d → F => S ⊆ Cslib.polynomialBlock F d c
  have hcard_ker : fiber.card = Fintype.card (LinearMap.ker ev) := by
    have heq : fiber = Finset.univ.image (fun v : LinearMap.ker ev => c₀ + v.val) := by
      ext c
      simp only [fiber, mem_filter, mem_univ, true_and, mem_image]
      rw [hmem_iff]
      constructor
      · intro h
        exact ⟨⟨c - c₀, h⟩, add_sub_cancel c₀ c⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        simpa [add_sub_cancel_left] using hv
    rw [heq, card_image_of_injective, card_univ]
    intro v₁ v₂ h
    exact Subtype.ext (add_left_cancel h)
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.2 hsurj
  rw [hrange, finrank_top] at hrk
  have hfin_dom : Module.finrank F (Fin d → F) = d := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hfin_cod : Module.finrank F (S → F) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hker_dim : Module.finrank F (LinearMap.ker ev) = d - S.card := by
    rw [hfin_dom, hfin_cod] at hrk
    omega
  rw [show (Finset.univ.filter fun c : Fin d → F => S ⊆ Cslib.polynomialBlock F d c).card =
      fiber.card from rfl, hcard_ker, Module.card_eq_pow_finrank (K := F), hker_dim]

/-- Over a finite field `F`, for any set `S ⊆ F × F` of cardinality at most `d`, at most
`Fintype.card F ^ (d - S.card)` coefficient vectors `c : Fin d → F` satisfy
`S ⊆ Cslib.polynomialBlock F d c`. -/
theorem card_polynomialBlock_containing_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (S : Finset (F × F)) (hS : S.card ≤ d) :
    (Finset.univ.filter fun c : Fin d → F => S ⊆ Cslib.polynomialBlock F d c).card ≤
      Fintype.card F ^ (d - S.card) := by
  by_cases hrow : ∀ p ∈ S, ∀ p' ∈ S, p.fst = p'.fst → p = p'
  · exact (card_polynomialBlock_containing_eq S hS hrow).le
  · push Not at hrow
    obtain ⟨p, hp, p', hp', h1, hne⟩ := hrow
    have hempty : (Finset.univ.filter fun c : Fin d → F =>
        S ⊆ Cslib.polynomialBlock F d c) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hsub := (mem_filter.1 hc).2
      have h2 := Cslib.mem_polynomialBlock.1 (hsub hp)
      have h2' := Cslib.mem_polynomialBlock.1 (hsub hp')
      rw [h1] at h2
      exact hne (Prod.ext h1 (h2.trans h2'.symm))
    rw [hempty, card_empty]
    exact Nat.zero_le _

end Cslib
