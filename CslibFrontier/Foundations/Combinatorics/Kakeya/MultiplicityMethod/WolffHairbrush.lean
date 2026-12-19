/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-Field Wolff Hairbrush Bound

This module defines finite families of affine lines with pairwise distinct projective directions
(`DirectedLineFamily`) and proves the finite-field Wolff hairbrush lower bound
(`card_hairbrush_ge_wolff`), following [Wolff1999] and [MockenhauptTao2004].

## Main definitions

* `Cslib.Combinatorics.Kakeya.DirectedLineFamily`: line family with pairwise distinct directions.

## Main results

* `Cslib.Combinatorics.Kakeya.card_hairbrush_ge_wolff`: finite-field Wolff hairbrush bound.

## References

* [G. Mockenhaupt and T. Tao, *Restriction and Kakeya Phenomena for Finite
  Fields*][MockenhauptTao2004]
* [T. H. Wolff, *Recent Work Connected with the Kakeya Problem*][Wolff1999]
-/

public section

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset

section WolffHairbrush

/-- A finite family of affine lines in `F ^ n` with pairwise distinct projective directions. -/
structure DirectedLineFamily (F : Type*) [Field F] (n : ℕ) where
  /-- Finite set of direction vectors indexing the lines in the family. -/
  base : Finset (Fin n → F)
  /-- Base point (anchor) of the affine line associated with each direction vector. -/
  anchor : (Fin n → F) → (Fin n → F)
  /-- Every direction vector in `base` is nonzero. -/
  nonzero : ∀ v ∈ base, v ≠ 0
  /-- Distinct direction vectors in `base` are not scalar multiples of one another. -/
  distinctDirs : ∀ u ∈ base, ∀ v ∈ base, u ≠ v → ∀ c : F, u ≠ c • v

section Helpers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

private noncomputable def DirectedLineFamily.line (L : DirectedLineFamily F n) (v : Fin n → F) :
    Finset (Fin n → F) :=
  Finset.univ.image fun t : F => L.anchor v + t • v

private noncomputable def DirectedLineFamily.mult (L : DirectedLineFamily F n) (x : Fin n → F) :
    ℕ :=
  (L.base.filter fun v => x ∈ L.line v).card

private noncomputable def DirectedLineFamily.brush (L : DirectedLineFamily F n) (v₀ : Fin n → F) :
    Finset (Fin n → F) :=
  L.base.filter fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty

private noncomputable def DirectedLineFamily.plane (L : DirectedLineFamily F n) (v₀ v : Fin n → F) :
    Finset (Fin n → F) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : F × F => L.anchor v₀ + p.1 • v₀ + p.2 • v

private theorem DirectedLineFamily.card_line (L : DirectedLineFamily F n) {v : Fin n → F}
    (hv : v ∈ L.base) : (L.line v).card = Fintype.card F := by
  refine (Finset.card_image_of_injective _ fun t₁ t₂ heq => ?_).trans Finset.card_univ
  have h0 : (t₁ - t₂) • v = 0 := by rw [sub_smul, add_left_cancel heq, sub_self]
  by_contra hne
  exact L.nonzero v hv (by rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) v, h0, smul_zero])

private theorem DirectedLineFamily.card_line_inter_le_one (L : DirectedLineFamily F n)
    {u v : Fin n → F} (hu : u ∈ L.base) (hv : v ∈ L.base) (huv : u ≠ v) :
    (L.line u ∩ L.line v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
  rcases Finset.mem_inter.mp hy with ⟨hyu, hyv⟩
  rcases Finset.mem_image.mp hxu with ⟨s₁, _, rfl⟩
  rcases Finset.mem_image.mp hxv with ⟨t₁, _, hxt⟩
  rcases Finset.mem_image.mp hyu with ⟨s₂, _, rfl⟩
  rcases Finset.mem_image.mp hyv with ⟨t₂, _, hyt⟩
  have hdiff : (s₁ - s₂) • u = (t₁ - t₂) • v := by
    simpa only [add_sub_add_left_eq_sub, sub_smul] using congrArg₂ (· - ·) hxt.symm hyt.symm
  by_cases hs : s₁ = s₂
  · rw [hs]
  · exact absurd (by rw [mul_smul, ← hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hs)])
      (L.distinctDirs u hu v hv huv ((s₁ - s₂)⁻¹ * (t₁ - t₂)))

private theorem DirectedLineFamily.sum_lines_eq_sum_mult (L : DirectedLineFamily F n)
    {K : Finset (Fin n → F)} (hline_sub : ∀ v ∈ L.base, L.line v ⊆ K) (f : (Fin n → F) → ℕ) :
    ∑ v ∈ L.base, ∑ x ∈ L.line v, f x = ∑ x ∈ K, L.mult x * f x := by
  calc
    ∑ v ∈ L.base, ∑ x ∈ L.line v, f x
        = ∑ v ∈ L.base, ∑ x ∈ K, if x ∈ L.line v then f x else 0 :=
      Finset.sum_congr rfl fun v hv => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hline_sub v hv)]
    _ = ∑ x ∈ K, ∑ v ∈ L.base, if x ∈ L.line v then f x else 0 := Finset.sum_comm
    _ = ∑ x ∈ K, L.mult x * f x := Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl

private theorem DirectedLineFamily.exists_heavy_stem (L : DirectedLineFamily F n)
    {K : Finset (Fin n → F)} (hline_sub : ∀ v ∈ L.base, L.line v ⊆ K) (hM : 1 ≤ L.base.card) :
    ∃ v₀ ∈ L.base, Fintype.card F ^ 2 * L.base.card ≤ K.card * ∑ x ∈ L.line v₀, L.mult x := by
  obtain ⟨v_any, hv_any⟩ := Finset.card_pos.mp (by omega : 0 < L.base.card)
  have hsum_μ : ∑ x ∈ K, L.mult x = Fintype.card F * L.base.card := by
    have h1 := L.sum_lines_eq_sum_mult hline_sub (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h1
    rw [← h1, Finset.sum_congr rfl fun v hv => L.card_line hv, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hsum_sq : ∑ v ∈ L.base, ∑ x ∈ L.line v, L.mult x = ∑ x ∈ K, L.mult x ^ 2 := by
    simpa only [sq] using L.sum_lines_eq_sum_mult hline_sub L.mult
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image L.base
    (fun v => ∑ x ∈ L.line v, L.mult x) ⟨v_any, hv_any⟩
  refine ⟨v₀, hv₀, Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < L.base.card)⟩
  have hcs : (∑ x ∈ K, L.mult x) ^ 2 ≤ K.card * ∑ x ∈ K, L.mult x ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := K) (f := fun x => (L.mult x : ℤ))
  have hmax : ∑ v ∈ L.base, ∑ x ∈ L.line v, L.mult x ≤
      L.base.card * ∑ x ∈ L.line v₀, L.mult x :=
    (Finset.sum_le_sum hv₀_max).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  calc
    L.base.card * (Fintype.card F ^ 2 * L.base.card) = (Fintype.card F * L.base.card) ^ 2 := by ring
    _ ≤ K.card * (L.base.card * ∑ x ∈ L.line v₀, L.mult x) := by
      rw [← hsum_μ]
      exact hcs.trans (Nat.mul_le_mul_left _ (hsum_sq ▸ hmax))
    _ = L.base.card * (K.card * ∑ x ∈ L.line v₀, L.mult x) := by ring

private theorem DirectedLineFamily.card_brush_add_card (L : DirectedLineFamily F n)
    {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base) :
    (L.brush v₀).card + Fintype.card F = ∑ x ∈ L.line v₀, L.mult x := by
  have hswap : ∑ x ∈ L.line v₀, L.mult x = ∑ v ∈ L.base, (L.line v ∩ L.line v₀).card := by
    simp_rw [DirectedLineFamily.mult, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [hswap, ← Finset.add_sum_erase _ _ hv₀, Finset.inter_self, L.card_line hv₀, add_comm]
  congr 1
  calc
    (L.brush v₀).card = ∑ v ∈ L.base.erase v₀,
        if (L.line v ∩ L.line v₀).Nonempty then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [DirectedLineFamily.brush, Finset.mem_erase, and_left_comm, and_assoc]
    _ = ∑ v ∈ L.base.erase v₀, (L.line v ∩ L.line v₀).card := Finset.sum_congr rfl fun v hv => by
      rcases Finset.mem_erase.mp hv with ⟨hne, hvb⟩
      split_ifs with h
      · exact (le_antisymm (L.card_line_inter_le_one hvb hv₀ hne) (Finset.card_pos.mpr h)).symm
      · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm

private theorem DirectedLineFamily.line_sub_plane (L : DirectedLineFamily F n) {v₀ v : Fin n → F}
    (hinter : (L.line v ∩ L.line v₀).Nonempty) : L.line v ⊆ L.plane v₀ v := by
  intro x hx
  obtain ⟨y, hy⟩ := hinter
  rcases Finset.mem_inter.mp hy with ⟨hyv, hyv₀⟩
  rcases Finset.mem_image.mp hyv₀ with ⟨t₀, _, rfl⟩
  rcases Finset.mem_image.mp hyv with ⟨s₀, _, hys₀⟩
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  refine Finset.mem_image.mpr ⟨(t₀, s - s₀), Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩, ?_⟩
  rw [eq_sub_of_add_eq hys₀, sub_smul]
  abel

private theorem DirectedLineFamily.plane_eq_of_mem_sdiff (L : DirectedLineFamily F n)
    (v₀ v : Fin n → F) {x : Fin n → F} (hx : x ∈ L.plane v₀ v \ L.line v₀) :
    L.plane v₀ v = (Finset.univ ×ˢ Finset.univ).image
      (fun p : F × F => L.anchor v₀ + p.1 • v₀ + p.2 • (x - L.anchor v₀)) := by
  rcases Finset.mem_sdiff.mp hx with ⟨hxp, hxn⟩
  rcases Finset.mem_image.mp hxp with ⟨⟨α, β⟩, _, rfl⟩
  dsimp only at hxn ⊢
  have hβ : β ≠ 0 := fun h0 => hxn (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, by simp [h0]⟩)
  have hxa : L.anchor v₀ + α • v₀ + β • v - L.anchor v₀ = α • v₀ + β • v := by abel
  ext z
  simp only [DirectedLineFamily.plane, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_self, true_and, Prod.exists, hxa]
  constructor
  · rintro ⟨r, s, rfl⟩
    refine ⟨r - s * β⁻¹ * α, s * β⁻¹, ?_⟩
    rw [smul_add, sub_smul, mul_smul, mul_smul, ← mul_smul (s * β⁻¹) β v, mul_assoc,
      inv_mul_cancel₀ hβ, mul_one]
    abel
  · rintro ⟨r, s, rfl⟩
    refine ⟨r + s * α, s * β, ?_⟩
    rw [smul_add, add_smul, mul_smul, mul_smul]
    abel

private theorem DirectedLineFamily.card_plane_lines_le (L : DirectedLineFamily F n)
    {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base) (v : Fin n → F) :
    ((L.brush v₀).filter fun u => L.plane v₀ u = L.plane v₀ v).card ≤ Fintype.card F := by
  set HP := (L.brush v₀).filter fun u => L.plane v₀ u = L.plane v₀ v
  have hex_slope : ∀ u : {u // u ∈ HP}, ∃ lam c : F, c ≠ 0 ∧ u.val = c • (lam • v₀ + v) := by
    rintro ⟨u, hu⟩
    rcases Finset.mem_filter.mp hu with ⟨huH, huP⟩
    rcases Finset.mem_filter.mp huH with ⟨hu_base, hu_ne, hinter⟩
    have ⟨y, hy⟩ := hinter
    rcases Finset.mem_inter.mp hy with ⟨hyu, hyv₀⟩
    rcases Finset.mem_image.mp hyv₀ with ⟨t₀, _, rfl⟩
    rcases Finset.mem_image.mp hyu with ⟨s₀, _, hys₀⟩
    have hpt : L.anchor v₀ + t₀ • v₀ + (1 : F) • u ∈ L.plane v₀ v := by
      rw [← huP]
      refine L.line_sub_plane hinter (Finset.mem_image.mpr ⟨s₀ + 1, Finset.mem_univ _, ?_⟩)
      rw [add_smul, ← add_assoc, hys₀]
    rcases Finset.mem_image.mp hpt with ⟨⟨r, s⟩, _, hEq⟩
    have hu_eq : u = (r - t₀) • v₀ + s • v := by
      have h1 := congrArg (· - (L.anchor v₀ + t₀ • v₀)) hEq
      simp only [one_smul, add_sub_cancel_left] at h1
      rw [← h1, sub_smul]
      abel
    have hs : s ≠ 0 := fun hs0 =>
      L.distinctDirs u hu_base v₀ hv₀ hu_ne (r - t₀) (by simpa [hs0] using hu_eq)
    refine ⟨(r - t₀) * s⁻¹, s, hs, ?_⟩
    dsimp only
    rw [smul_add, ← mul_smul, mul_comm s, mul_assoc, inv_mul_cancel₀ hs, mul_one, hu_eq]
  choose slope coeff hcoeff_ne hslope_eq using hex_slope
  rw [← Fintype.card_coe HP]
  refine Fintype.card_le_of_injective slope fun u₁ u₂ heq => ?_
  by_contra hne
  exact L.distinctDirs u₁.val (Finset.mem_filter.mp (Finset.mem_filter.mp u₁.property).1).1
    u₂.val (Finset.mem_filter.mp (Finset.mem_filter.mp u₂.property).1).1
    (Subtype.coe_ne_coe.mpr hne) (coeff u₁ * (coeff u₂)⁻¹)
    (by rw [hslope_eq u₁, heq, hslope_eq u₂, mul_smul, inv_smul_smul₀ (hcoeff_ne u₂)])

private theorem DirectedLineFamily.card_plane_points_ge (L : DirectedLineFamily F n)
    {K : Finset (Fin n → F)} (hline_sub : ∀ v ∈ L.base, L.line v ⊆ K) {v₀ : Fin n → F}
    (hv₀ : v₀ ∈ L.base) {P : Finset (Fin n → F)} (hP : P ∈ (L.brush v₀).image (L.plane v₀)) :
    (Fintype.card F - 1) * ((L.brush v₀).filter fun u => L.plane v₀ u = P).card ≤
      2 * (K ∩ (P \ L.line v₀)).card := by
  set q := Fintype.card F
  rcases Finset.mem_image.mp hP with ⟨v, _, rfl⟩
  set HP := (L.brush v₀).filter fun u => L.plane v₀ u = L.plane v₀ v
  set U := K ∩ (L.plane v₀ v \ L.line v₀)
  let m : (Fin n → F) → ℕ := fun x => (HP.filter fun u => x ∈ L.line u).card
  have hsum1 : ∑ x ∈ U, m x = HP.card * (q - 1) := by
    calc
      ∑ x ∈ U, m x = ∑ u ∈ HP, (U.filter fun x => x ∈ L.line u).card := by
        simp_rw [m, Finset.card_filter]
        exact Finset.sum_comm
      _ = ∑ u ∈ HP, (q - 1) := Finset.sum_congr rfl fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huH, huP⟩
        rcases Finset.mem_filter.mp huH with ⟨hub, hune, huint⟩
        have hfilt : U.filter (fun x => x ∈ L.line u) = L.line u \ L.line v₀ := by
          ext x
          simp only [U, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun ⟨hxu, hxn⟩ =>
            ⟨⟨hline_sub u hub hxu, huP ▸ L.line_sub_plane huint hxu, hxn⟩, hxu⟩⟩
        have h1 : (L.line u ∩ L.line v₀).card = 1 :=
          le_antisymm (L.card_line_inter_le_one hub hv₀ hune) (Finset.card_pos.mpr huint)
        have hs := Finset.card_sdiff_add_card_inter (L.line u) (L.line v₀)
        rw [L.card_line hub, h1] at hs
        rw [hfilt]
        omega
      _ = HP.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ x ∈ U, m x * (m x - 1) ≤ HP.card * (HP.card - 1) := by
    calc
      ∑ x ∈ U, m x * (m x - 1)
          = ∑ x ∈ U, ∑ p ∈ HP.offDiag, if x ∈ L.line p.1 ∧ x ∈ L.line p.2 then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by
          rw [Nat.mul_sub, mul_one, ← Finset.offDiag_card, ← Finset.card_filter]
          congr 1
          ext ⟨u, w⟩
          simp [Finset.mem_offDiag, Finset.mem_filter, and_assoc, and_left_comm, and_comm]
      _ = ∑ p ∈ HP.offDiag, (U.filter fun x => x ∈ L.line p.1 ∧ x ∈ L.line p.2).card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _p ∈ HP.offDiag, 1 := Finset.sum_le_sum fun p hp => by
        rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
        refine (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
          (Finset.mem_filter.mp hx).2).trans (L.card_line_inter_le_one
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1 hne)
      _ = HP.card * (HP.card - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card, Nat.mul_sub, mul_one]
  have h2m : ∑ x ∈ U, 2 * m x ≤ ∑ x ∈ U, (2 + m x * (m x - 1)) :=
    Finset.sum_le_sum fun x _ => by
      rcases hm : m x with _ | _ | k
      · simp
      · simp
      · simp only [Nat.add_sub_cancel]
        nlinarith
  rw [← Finset.mul_sum, hsum1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_comm U.card 2] at h2m
  have hHP_mul : HP.card * (HP.card - 1) ≤ HP.card * (q - 1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (L.card_plane_lines_le hv₀ v) 1)
  have hcomm : (q - 1) * HP.card = HP.card * (q - 1) := mul_comm _ _
  omega

end Helpers

/-- **Finite-field Wolff hairbrush bound** ([Wolff1999]; [MockenhauptTao2004]): any set `K ⊆ F ^ n`
containing an `M`-direction line family (`M ≥ 1`) satisfies
`q + q * (q - 1) / 2 * (q * M / K.card - 1) ≤ K.card`. -/
theorem card_hairbrush_ge_wolff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : DirectedLineFamily F n) {K : Finset (Fin n → F)}
    (hsub : ∀ v ∈ L.base, ∀ t : F, L.anchor v + t • v ∈ K) (hM : 1 ≤ L.base.card) :
    (Fintype.card F : ℝ) +
      (Fintype.card F : ℝ) * (Fintype.card F - 1) / 2 *
        ((Fintype.card F : ℝ) * L.base.card / K.card - 1) ≤ K.card := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hline_sub : ∀ v ∈ L.base, L.line v ⊆ K := fun v hv x hx => by
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hsub v hv t
  obtain ⟨v₀, hv₀, hstem⟩ := L.exists_heavy_stem hline_sub hM
  rw [← L.card_brush_add_card hv₀] at hstem
  have hK_ge_q : q ≤ K.card :=
    (L.card_line hv₀).symm.trans_le (Finset.card_le_card (hline_sub v₀ hv₀))
  have hplanes_disj : ((L.brush v₀).image (L.plane v₀) : Set (Finset (Fin n → F))).PairwiseDisjoint
      (fun P => K ∩ (P \ L.line v₀)) := fun _ hP₁ _ hP₂ hne => by
    rcases Finset.mem_image.mp hP₁ with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨v, _, rfl⟩
    exact (Finset.disjoint_left.mpr fun _ hxu hxv => hne
      ((L.plane_eq_of_mem_sdiff v₀ u hxu).trans (L.plane_eq_of_mem_sdiff v₀ v hxv).symm)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hK_diff : (q - 1) * (L.brush v₀).card ≤ 2 * (K.card - q) := by
    calc
      (q - 1) * (L.brush v₀).card
          = ∑ P ∈ (L.brush v₀).image (L.plane v₀),
              (q - 1) * ((L.brush v₀).filter fun u => L.plane v₀ u = P).card := by
        rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise
          (fun _ hu => Finset.mem_image_of_mem (L.plane v₀) hu)]
      _ ≤ ∑ P ∈ (L.brush v₀).image (L.plane v₀), 2 * (K ∩ (P \ L.line v₀)).card :=
        Finset.sum_le_sum fun _ hP => L.card_plane_points_ge hline_sub hv₀ hP
      _ = 2 * (((L.brush v₀).image (L.plane v₀)).biUnion fun P => K ∩ (P \ L.line v₀)).card := by
        rw [← Finset.mul_sum, Finset.card_biUnion hplanes_disj]
      _ ≤ 2 * (K \ L.line v₀).card := Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨_, _, hxP⟩
        rcases Finset.mem_inter.mp hxP with ⟨hxK, hxS⟩
        exact Finset.mem_sdiff.mpr ⟨hxK, (Finset.mem_sdiff.mp hxS).2⟩)
      _ = 2 * (K.card - q) := by
        rw [Finset.card_sdiff_of_subset (hline_sub v₀ hv₀), L.card_line hv₀]
  have hK_pos : (0 : ℝ) < K.card := by cast_linarith
  have hstem_r : (q : ℝ) ^ 2 * L.base.card ≤ K.card * (((L.brush v₀).card : ℝ) + q) := by
    exact_mod_cast hstem
  have hdiff_r : ((q : ℝ) - 1) * ((L.brush v₀).card : ℝ) ≤ 2 * ((K.card : ℝ) - q) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hK_diff
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub hK_ge_q, Nat.cast_one, Nat.cast_ofNat] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * K.card)
  rw [show 2 * (K.card : ℝ) * ((q : ℝ) + (q : ℝ) * ((q : ℝ) - 1) / 2 *
        ((q : ℝ) * L.base.card / K.card - 1)) =
      2 * (K.card : ℝ) * q + ((q : ℝ) - 1) * ((q : ℝ) ^ 2 * L.base.card - K.card * q) by
    field_simp [hK_pos.ne']]
  nlinarith [mul_le_mul_of_nonneg_left hstem_r (by cast_linarith : (0 : ℝ) ≤ q - 1),
    mul_le_mul_of_nonneg_left hdiff_r hK_pos.le]

end WolffHairbrush

end Cslib.Combinatorics.Kakeya
