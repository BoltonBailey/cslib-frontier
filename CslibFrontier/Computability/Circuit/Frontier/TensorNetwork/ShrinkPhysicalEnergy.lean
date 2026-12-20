/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexPlacement
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkingRate

/-!
# Energy of the padded physical shrinking graph

A shrinking step replaces the old wires by the padded physical slots of the cheaper layout,
splitting each motif's admitted widths into balanced blocks. This file bounds the squared-width
energy of those slots, normalized by the new mass per position, by a fixed fraction of the old
energy plus a constant times the square of the number of old positions.

The proof reads the slot sum, motif by motif through the bundle order, as the surviving cost of
`exists_strict_shrinking_rate` at three thin pieces per thick piece. The slot mass is the
reciprocal of the new position count times the output degree.

## Main definitions

* `BundleOrder.PhysicalBound`: the energy contraction of the padded slots, uniformly over all
  geometries, bundle orders and admitted widths at a given pair of degrees, monotone in the
  additive constant (`BundleOrder.PhysicalBound.mono`).

## Main results

* `BundleOrder.exists_physical_rate`: one contraction factor below one, chosen from the admission
  rate alone, works at every table budget and input degree for all large enough output exponents.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder

open SixPartyLayout Finset Cslib.ForMathlib.Fin

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)
    [Fintype X] [Fintype T] [Fintype L]

private theorem oldSquares_eq (w : Dart X T L d → ℕ) :
    oldSquares (fun b => w ∘ O.abArc b) (fun b => w ∘ O.cdArc b) = ∑ e, (w e : ℝ) ^ 2 := by
  classical
  have h := congrArg Multiplicative.toAdd
    (O.prod_arcs (fun e => Multiplicative.ofAdd ((w e : ℝ) ^ 2)))
  simpa only [toAdd_prod, toAdd_mul,
    toAdd_ofAdd, oldSquares, Function.comp_apply] using h

open scoped Classical in
private theorem physical_cost (width : G.Motif → Supply → ℕ) (hd : 0 < d)
    (hK : 0 < 2 ^ (2 * d + 1) * d) (out : ℕ) (ho : 0 < out) {p : ℝ} (hp : 0 < p) :
    let K := 2 ^ (2 * d + 1) * d
    let mass := p * K * d / out
    let first := cheaperLayout width
    (∑ a : G.PaddedSlot first out, (G.paddedWidth width a : ℝ) ^ 2 / mass) =
      survivingCost (width ∘ O.motifOrder) p mass := by
  intro K mass first
  have floor_eq (e) : ⌊p * (supplyMass e : ℝ) / mass⌋₊ = slotCount K d out e :=
    (slotCount_eq hK hd ho hp e).symm
  let parts (w n : ℕ) := ∑ j : Fin n, (balancedBlockSize w n j : ℝ) ^ 2 / mass
  let cost (m : G.Motif) (e : Supply) := parts (width m e) (keptCount d out first e)
  have slots (m : G.Motif) (e : Supply) : cost m e =
      if firstGroup e = first then 0 else parts (width m e) (slotCount K d out e) := by
    by_cases h : firstGroup e = first
    · simp [cost, keptCount, h, show ∀ w, parts w 0 = 0 by simp [parts]]
    · simp [cost, keptCount, h, K]
  calc
    _ = ∑ e, ∑ m, cost m e := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, paddedWidth, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        zero_div, sum_const_zero, add_zero]
      rfl
    _ = ∑ bi, ∑ e, cost (O.motifOrder bi) e := by
      rw [sum_comm]
      exact (O.motifOrder.sum_comp (fun m => ∑ e, cost m e)).symm
    _ = survivingCost (width ∘ O.motifOrder) p mass := by
      unfold survivingCost
      dsimp only
      rw [cheaperLayout_comp_equiv]
      change _ = ∑ bi, ∑ e, if firstGroup e = first then 0 else
        parts (width (O.motifOrder bi) e) ⌊p * (supplyMass e : ℝ) / mass⌋₊
      simp only [slots, floor_eq]

omit [AddGroup T] in
/-- Without old positions there are no darts, so both sides of the bound vanish. -/
private theorem bound_of_card_eq_zero (w : Dart X T L d → ℕ)
    (width : G.Motif → Supply → ℕ) (first : Bool) (out : ℕ) (ρ C p mass : ℝ)
    (h : Fintype.card (OldPosition X T L d) = 0) :
    (∑ a : G.PaddedSlot first out, (G.paddedWidth width a : ℝ) ^ 2 / mass) ≤
      ρ * ((∑ e, (w e : ℝ) ^ 2) / p) + C * (Fintype.card (OldPosition X T L d) : ℝ) ^ 2 := by
  have : IsEmpty (OldPosition X T L d) := Fintype.card_eq_zero_iff.mp h
  have : IsEmpty (Dart X T L d) := ⟨fun e => isEmptyElim (Geometry.oldPosition e)⟩
  simp [Fintype.sum_sum_type, paddedWidth]

open scoped Classical in
/-- The squared-width contraction of the padded physical graph at input degree `d` and output
degree `2 ^ j`: for every geometry, bundle order, old widths `w` and widths `width` admitted on
each motif, the padded-slot energy at the new mass per position is at most `ρ` times the old
energy plus `C` times the square of the number of old positions. The statement quantifies over
geometries in `Type`, so that it does not carry universe parameters its users would have to
supply. -/
@[expose] def PhysicalBound (rate : ℚ) (A : ℕ) (ρ C : ℝ) (d j : ℕ) : Prop :=
  ∀ {X T L : Type} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
    {G : Geometry X T L d} (O : G.BundleOrder)
    (w : Dart X T L d → ℕ) (width : G.Motif → Supply → ℕ),
    (∀ m, admitsWidths rate A (O.demandAt w m) (width m)) →
    let P := Fintype.card (OldPosition X T L d)
    let positions := Fintype.card (Position X T L)
    let p : ℝ := 1 / ((P : ℝ) * d)
    let out : ℕ := 2 ^ j
    let mass : ℝ := 1 / ((positions : ℝ) * out)
    (∑ a : G.PaddedSlot (cheaperLayout width) out, (G.paddedWidth width a : ℝ) ^ 2 / mass) ≤
      ρ * ((∑ e, (w e : ℝ) ^ 2) / p) + C * (P : ℝ) ^ 2

/-- A single upper bound on the additive charges serves all steps of a finite block. -/
theorem PhysicalBound.mono {rate : ℚ} {A d j : ℕ} {ρ C C' : ℝ}
    (h : PhysicalBound rate A ρ C d j) (hc : C ≤ C') : PhysicalBound rate A ρ C' d j :=
  fun O w width had => (h O w width had).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _)

/-- Every admitted list of widths on actual motifs contracts the squared-width energy
of the padded graph. The factor depends only on the admission rate. For each table budget and
input degree, every large enough output exponent works with an additive constant that is
independent of geometry, position count, layout and widths. -/
theorem exists_physical_rate (rate : ℚ) (hR : rate < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ A d : ℕ, ∃ k : ℕ, ∀ j ≥ k, ∃ C : ℝ, 0 ≤ C ∧
      PhysicalBound rate A ρ C d j := by
  obtain ⟨ρ, hρ, hρ', threshold⟩ := exists_strict_shrinking_rate rate hR
  refine ⟨ρ, hρ, hρ', fun A d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Without lanes there are no old positions.
    exact ⟨0, fun j _ => ⟨0, le_rfl, fun O w width _ =>
      bound_of_card_eq_zero w width _ _ _ _ _ _ (by simp)⟩⟩
  let K := 2 ^ (2 * d + 1) * d
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨k, hk⟩ := threshold A K d (quarter d) _ hK hd le_rfl
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨C, hC, bound⟩ := hk j hj
  refine ⟨C, hC, ?_⟩
  intro X T L _ _ _ _ G O w width admit
  dsimp only
  let P := Fintype.card (OldPosition X T L d)
  let sites := Fintype.card (Position X T L)
  let p : ℝ := 1 / ((P : ℝ) * d)
  rcases Nat.eq_zero_or_pos P with hP | hP
  · exact bound_of_card_eq_zero w width _ _ _ _ _ _ hP
  have hpack : P = sites * K := by
    simp only [P, sites, K, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    ring
  have hJ : Fintype.card (Bundle X T L d) ≤ P * d := by
    have hsites_le : sites ≤ P := hpack ▸ Nat.le_mul_of_pos_right sites hK
    calc
      Fintype.card (Bundle X T L d) = sites * d := by
        simp only [Bundle, sites, Fintype.card_prod, Fintype.card_fin]
        ring
      _ ≤ P * d := Nat.mul_le_mul_right _ hsites_le
  let thick (b) := w ∘ O.abArc b
  let thin (b) := w ∘ O.cdArc b
  have ha (bi : Bundle X T L d × Fin (3 * quarter d)) :
      admitsWidths rate A (pairWidth (thick bi.1) (thin bi.1) bi.2)
        ((width ∘ O.motifOrder) bi) := by
    simpa only [demandAt, Equiv.symm_apply_apply, BundleOrder.demandWidths, thick, thin,
      Function.comp_apply] using admit (O.motifOrder bi)
  have H := bound P hP _ hJ thick thin (width ∘ O.motifOrder) ha
  have hp : 0 < p := by dsimp only [p]; positivity
  have hm : p * K * d / (2 ^ j : ℕ) = 1 / ((sites : ℝ) * (2 ^ j : ℕ)) := by
    dsimp only [p]
    rw [hpack, Nat.cast_mul]
    field_simp
  rw [← hm, O.physical_cost width hd hK _ (by positivity) hp, ← O.oldSquares_eq w]
  exact H

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder
