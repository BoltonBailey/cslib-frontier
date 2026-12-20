/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ApproxAdditive
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modeled Real 3SUM Instances and Scale Separation (Definition 4.2 & Lemma 4.3)

Formalizes Definition 4.2 (`RealModeling`), greedy width-`Δ` covers (`densePts`, `denseCoverSet`,
`greedyStarts`), minimum-width `s`-element windows (`exists_minWidth_window`), and the Lemma 4.3
scale-separation decomposition (`ModeledInstance`, `ModeledDecomp`, `exists_modeled_decomp`) from
[FischerPolakSchmidt2026] (pp. 20–22).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.RealModeling`: `(g, s, c)`-modeling (Definition 4.2).
* `Cslib.Algorithms.ThreeSum.RealToInt.densePts`,
  `Cslib.Algorithms.ThreeSum.RealToInt.denseCoverSet`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyStarts`: dense subsets and greedy width-`Δ` cover.
* `Cslib.Algorithms.ThreeSum.RealToInt.ModeledInstance`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledDecomp`: Lemma 4.3 decomposition bundle.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.card_greedyStarts_mul_le`: `|S| * t ≤ 5 * |E|`.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_minWidth_window`: minimum-width `s`-element window.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_decomp`: Lemma 4.3 scale separation.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §4 (Definition 4.2 and Lemma 4.3, pp. 20–22).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset

/-! ### Definition 4.2: Modeled Real 3SUM instances -/

/-- A `(g, s, c)`-modeling of a finite real set `A` (Definition 4.2 of [FischerPolakSchmidt2026],
p. 20): a map `phi : ℝ → ℝ` and threshold `delta ≥ 0` such that `phi(A)` has size `≤ g` and is
`(delta, c)`-spaced, every fiber `phi⁻¹(x) ∩ A` has size `≤ s`, and every exact 3SUM triple in
`A` maps to a `delta`-approximate 3SUM triple. -/
structure RealModeling (g s c : ℕ) (A : Finset ℝ) where
  /-- Modeling map `phi : ℝ → ℝ`. -/
  phi : ℝ → ℝ
  /-- Approximation threshold `delta ≥ 0`. -/
  delta : ℝ
  /-- Nonnegativity of `delta`. -/
  delta_nonneg : 0 ≤ delta
  /-- Image cardinality bound `|phi(A)| ≤ g`. -/
  image_card_le : #(A.image phi) ≤ g
  /-- Approximate spacing of the image `phi(A)`. -/
  image_spaced : IsApproxSpaced delta c (A.image phi)
  /-- Uniform fiber bound `|phi⁻¹(x) ∩ A| ≤ s`. -/
  fiber_card_le : ∀ x ∈ A.image phi, #{a ∈ A | phi a = x} ≤ s
  /-- Approximate preservation of exact 3SUM solutions. -/
  threeSum_approx : ∀ a ∈ A, ∀ b ∈ A, ∀ c' ∈ A,
    a + b + c' = 0 → |phi a + phi b + phi c'| ≤ delta

/-! ### Greedy width-`Δ` interval cover and minimum-width windows -/

open Classical in
/-- Elements of `A` having at least `t` neighbors within distance `Δ` in `A`. -/
@[expose] noncomputable def densePts (A : Finset ℝ) (Δ : ℝ) (t : ℕ) : Finset ℝ :=
  A.filter fun a => t ≤ #{b ∈ A | |a - b| ≤ Δ}

open Classical in
/-- Union of all `Δ`-neighborhoods in `A` around `t`-dense points (`A_k` in Lemma 4.3). -/
@[expose] noncomputable def denseCoverSet (A : Finset ℝ) (Δ : ℝ) (t : ℕ) : Finset ℝ :=
  A.filter fun b => ∃ d ∈ densePts A Δ t, |b - d| ≤ Δ

private theorem densePts_subset_denseCoverSet {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℕ) :
    densePts A Δ t ⊆ denseCoverSet A Δ t := fun d hd =>
  mem_filter.mpr ⟨(mem_filter.mp hd).1, d, hd, by simpa only [sub_self, abs_zero] using hΔ⟩

private theorem denseCoverSet_subset (A : Finset ℝ) (Δ : ℝ) (t : ℕ) :
    denseCoverSet A Δ t ⊆ A :=
  filter_subset _ _

private theorem denseCoverSet_anti {A : Finset ℝ} {Δ : ℝ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    denseCoverSet A Δ t₂ ⊆ denseCoverSet A Δ t₁ := fun _ hb => by
  obtain ⟨hbA, d, hd, hbd⟩ := mem_filter.mp hb
  obtain ⟨hdA, hdcard⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hbA, d, mem_filter.mpr ⟨hdA, ht.trans hdcard⟩, hbd⟩

private theorem card_filter_gt_min'_lt {E : Finset ℝ} (hE : E.Nonempty) (Δ : ℝ) :
    #(E.filter fun b => E.min' hE + max Δ 0 < b) < #E := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => ?_⟩)
  have hmem : E.min' hE ∈ E.filter fun b => E.min' hE + max Δ 0 < b := by
    rw [heq]
    exact min'_mem E hE
  linarith [(mem_filter.mp hmem).2, le_max_right Δ 0]

open Classical in
/-- Greedy left-to-right selection of disjoint width-`Δ` interval starting points covering `E`
([FischerPolakSchmidt2026], Lemma 4.3, p. 21). -/
@[expose] noncomputable def greedyStarts (E : Finset ℝ) (Δ : ℝ) : Finset ℝ :=
  if hE : E.Nonempty then
    let x := E.min' hE
    insert x (greedyStarts (E.filter fun b => x + max Δ 0 < b) Δ)
  else ∅
termination_by #E
decreasing_by exact card_filter_gt_min'_lt hE Δ

private theorem greedyStarts_of_nonempty {E : Finset ℝ} (hE : E.Nonempty) (Δ : ℝ) :
    greedyStarts E Δ =
      insert (E.min' hE) (greedyStarts (E.filter fun b => E.min' hE + max Δ 0 < b) Δ) := by
  classical
  conv_lhs => unfold greedyStarts
  simp only [hE, ↓reduceDIte]

private theorem greedyStarts_subset (E : Finset ℝ) (Δ : ℝ) : greedyStarts E Δ ⊆ E := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hE : E.Nonempty
    · rw [greedyStarts_of_nonempty hE Δ]
      exact insert_subset (min'_mem E hE)
        ((ih _ (hcard ▸ card_filter_gt_min'_lt hE Δ) _ rfl).trans (filter_subset _ _))
    · unfold greedyStarts
      simp only [hE, ↓reduceDIte, empty_subset]

private theorem greedyStarts_gt {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ x ∈ greedyStarts E Δ, ∀ y ∈ greedyStarts E Δ, x ≠ y → Δ < |x - y| := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro x hx y hy hxy
    by_cases hE : E.Nonempty
    · set m := E.min' hE
      set rest := E.filter fun b => m + max Δ 0 < b
      have hfar : ∀ z ∈ greedyStarts rest Δ, Δ < |z - m| := fun z hz => by
        have hgt := (mem_filter.mp (greedyStarts_subset rest Δ hz)).2
        rw [max_eq_left hΔ] at hgt
        rw [abs_of_pos (by linarith)]
        linarith
      rw [greedyStarts_of_nonempty hE Δ] at hx hy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · simpa only [abs_sub_comm] using hfar y hy'
      · exact hfar x hx'
      · exact ih #rest (hcard ▸ card_filter_gt_min'_lt hE Δ) rfl x hx' y hy' hxy
    · unfold greedyStarts at hx
      simp only [hE, ↓reduceDIte, notMem_empty] at hx

private theorem greedyStarts_isSpaced {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSpaced Δ (greedyStarts E Δ) := by
  classical
  intro a ha
  refine (card_le_card (t := {a}) fun b hb => ?_).trans_eq (card_singleton a)
  obtain ⟨hbS, hab⟩ := mem_filter.mp hb
  by_contra hne
  linarith [greedyStarts_gt hΔ a ha b hbS (fun h => hne (mem_singleton.mpr h.symm))]

private theorem greedyStarts_covers {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ b ∈ E, ∃ x ∈ greedyStarts E Δ, x ≤ b ∧ b ≤ x + Δ := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro b hb
    have hE : E.Nonempty := ⟨b, hb⟩
    set m := E.min' hE
    set rest := E.filter fun u => m + max Δ 0 < u
    rw [greedyStarts_of_nonempty hE Δ]
    by_cases hle : b ≤ m + Δ
    · exact ⟨m, mem_insert_self m _, min'_le E b hb, hle⟩
    · have hbr : b ∈ rest := mem_filter.mpr ⟨hb, by linarith [max_eq_left hΔ]⟩
      obtain ⟨x, hx, hxb, hbx⟩ := ih #rest (hcard ▸ card_filter_gt_min'_lt hE Δ) rfl b hbr
      exact ⟨x, mem_insert_of_mem hx, hxb, hbx⟩

/-- **Greedy interval cover density bound** ([FischerPolakSchmidt2026], Lemma 4.3, p. 21):
the greedy disjoint width-`Δ` starts `S = greedyStarts (denseCoverSet A Δ t) Δ` satisfy
`#S * t ≤ 5 * #(denseCoverSet A Δ t)`. -/
theorem card_greedyStarts_mul_le {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℕ) :
    #(greedyStarts (denseCoverSet A Δ t) Δ) * t ≤ 5 * #(denseCoverSet A Δ t) := by
  classical
  set E := denseCoverSet A Δ t
  set S := greedyStarts E Δ
  let rep (x : ℝ) : ℝ :=
    if h : ∃ d ∈ densePts A Δ t, |x - d| ≤ Δ then Classical.choose h else x
  have hrep : ∀ x ∈ S, rep x ∈ densePts A Δ t ∧ |x - rep x| ≤ Δ := fun x hx => by
    have hEx : ∃ d ∈ densePts A Δ t, |x - d| ≤ Δ := (mem_filter.mp (greedyStarts_subset E Δ hx)).2
    simpa only [rep, hEx, ↓reduceDIte] using Classical.choose_spec hEx
  set P := (S ×ˢ E).filter fun xb => |xb.2 - rep xb.1| ≤ Δ
  have hlo : #S * t ≤ #P := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      fun xb hxb => (mem_product.mp (mem_filter.mp hxb).1).1]
    refine (Finset.card_nsmul_le_sum S _ t fun x hx => ?_).trans_eq' (smul_eq_mul _ _)
    obtain ⟨hd, _⟩ := hrep x hx
    refine (mem_filter.mp hd).2.trans (Finset.card_le_card_of_injOn (fun b => (x, b)) ?_
      fun _ _ _ _ h => congrArg Prod.snd h)
    intro b hb
    obtain ⟨hbA, hdist⟩ := mem_filter.mp hb
    have hdist' : |b - rep x| ≤ Δ := by rwa [abs_sub_comm]
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hx, mem_filter.mpr ⟨hbA, rep x, hd, hdist'⟩⟩, hdist'⟩, rfl⟩
  have hhi : #P ≤ 5 * #E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      fun xb hxb => (mem_product.mp (mem_filter.mp hxb).1).2]
    refine (Finset.sum_le_card_nsmul E _ 5 fun b _ => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
    have hball := (greedyStarts_isSpaced (E := E) hΔ).card_ball_mul_le hΔ 2 b
    refine (Finset.card_le_card_of_injOn Prod.fst ?_ fun _ h₁ _ h₂ heq =>
      Prod.ext heq ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)).trans
      (by simpa only [Nat.reduceMul, Nat.reduceAdd, mul_one] using hball)
    intro xb hxb
    obtain ⟨hxbP, rfl⟩ := mem_filter.mp hxb
    obtain ⟨hprod, hbd⟩ := mem_filter.mp hxbP
    have hxS := (mem_product.mp hprod).1
    have hxd := (hrep xb.1 hxS).2
    have htri := abs_sub_le xb.1 (rep xb.1) xb.2
    rw [abs_sub_comm (rep xb.1) xb.2] at htri
    exact mem_filter.mpr ⟨hxS, by cast_linarith⟩
  exact hlo.trans hhi

/-- **Minimum-width `s`-element window** ([FischerPolakSchmidt2026], Lemma 4.3, p. 21):
for any `A : Finset ℝ` with `2 ≤ s ≤ #A`, there exists `Δ > 0` such that every closed
width-`Δ` interval contains at most `s` elements of `A`, and at least `s` elements of `A`
have `≥ s` neighbors within distance `Δ`. -/
theorem exists_minWidth_window {A : Finset ℝ} {s : ℕ} (hs : 2 ≤ s) (hA : s ≤ #A) :
    ∃ Δ : ℝ, 0 < Δ ∧ (∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) ∧ s ≤ #(densePts A Δ s) := by
  classical
  let e : Fin #A ↪o ℝ := A.orderEmbOfFin rfl
  let gap (j : Fin (#A - (s - 1))) : ℝ := e ⟨j.val + (s - 1), by omega⟩ - e ⟨j.val, by omega⟩
  obtain ⟨j₀, -, hj₀_min⟩ :=
    Finset.exists_min_image Finset.univ gap ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨gap j₀, sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (by omega))), ?_, ?_⟩
  · intro x
    by_contra hgt
    push Not at hgt
    set B := A.filter fun a => x ≤ a ∧ a ≤ x + gap j₀
    set I := (Finset.univ : Finset (Fin #A)).filter fun i => e i ∈ B
    have hcard_I : #B ≤ #I := (card_le_card (t := I.image e) fun a ha => by
      have haR : a ∈ Set.range e := (Finset.range_orderEmbOfFin A rfl).symm ▸
        Finset.mem_coe.mpr (mem_filter.mp ha).1
      obtain ⟨i, rfl⟩ := Set.mem_range.mp haR
      exact mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _, ha⟩)).trans card_image_le
    have hI_ne : I.Nonempty := card_pos.mp (by omega)
    set imin := I.min' hI_ne
    set imax := I.max' hI_ne
    have hspan : #I ≤ imax.val + 1 - imin.val := by
      rw [← card_image_of_injOn (f := Fin.val) fun _ _ _ _ h => Fin.ext h]
      refine (card_le_card fun _ hv => ?_).trans_eq (Nat.card_Icc imin.val imax.val)
      obtain ⟨idx, hidx, rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨min'_le I idx hidx, le_max' I idx hidx⟩
    have hmin_le : gap j₀ ≤ e ⟨imin.val + (s - 1), by omega⟩ - e imin :=
      hj₀_min ⟨imin.val, by omega⟩ (mem_univ _)
    have hlt : e ⟨imin.val + (s - 1), by omega⟩ < e imax :=
      e.strictMono (Fin.lt_def.mpr (by grind))
    linarith [(mem_filter.mp (mem_filter.mp (min'_mem I hI_ne)).2).2.1,
      (mem_filter.mp (mem_filter.mp (max'_mem I hI_ne)).2).2.2]
  · let w (r : Fin s) : ℝ := e ⟨j₀.val + r.val, by omega⟩
    have hw_inj : Function.Injective w := fun r₁ r₂ h => by
      have := congrArg Fin.val (e.injective h)
      exact Fin.ext (by grind)
    have hw_card : #(Finset.univ.image w) = s := by
      rw [card_image_of_injective _ hw_inj, card_univ, Fintype.card_fin]
    have hw_bounds : ∀ r : Fin s,
        e ⟨j₀.val, by omega⟩ ≤ w r ∧ w r ≤ e ⟨j₀.val + (s - 1), by omega⟩ := fun r =>
      ⟨e.monotone (Fin.mk_le_mk.mpr (by omega)), e.monotone (Fin.mk_le_mk.mpr (by omega))⟩
    rw [← hw_card]
    refine card_le_card fun _ ha => ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl _, card_le_card fun _ hb => ?_⟩
    obtain ⟨r', -, rfl⟩ := mem_image.mp hb
    have hgap : gap j₀ = e ⟨j₀.val + (s - 1), by omega⟩ - e ⟨j₀.val, by omega⟩ := rfl
    exact mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl _,
      abs_le.mpr ⟨by linarith [hw_bounds r, hw_bounds r'],
        by linarith [hw_bounds r, hw_bounds r']⟩⟩

/-! ### Lemma 4.3: Scale separation and reduction to modeled instances -/

/-- A modeled subinstance emitted during Lemma 4.3 scale separation. -/
structure ModeledInstance (g s c : ℕ) (A : Finset ℝ) where
  /-- The subset `A' ⊆ A`. -/
  subset : Finset ℝ
  /-- Containment `subset ⊆ A`. -/
  subset_le : subset ⊆ A
  /-- The `(g, s, c)`-modeling of `subset`. -/
  modeling : RealModeling g s c subset

open Classical in
/-- Left endpoint of the greedy width-`Δ` interval containing `a`, or `a` outside the cover. -/
private noncomputable def greedyIntervalBase (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  if h : ∃ x ∈ greedyStarts E Δ, x ≤ a ∧ a ≤ x + Δ then Classical.choose h else a

open Classical in
/-- Midpoint modeling map `a ↦ greedyIntervalBase E Δ a + Δ / 2` for Lemma 4.3. -/
private noncomputable def greedyModelPhi (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  greedyIntervalBase E Δ a + Δ / 2

private theorem greedyIntervalBase_spec {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : ℝ} (ha : a ∈ E) :
    greedyIntervalBase E Δ a ∈ greedyStarts E Δ ∧
    greedyIntervalBase E Δ a ≤ a ∧ a ≤ greedyIntervalBase E Δ a + Δ := by
  have hex := greedyStarts_covers hΔ a ha
  simpa only [greedyIntervalBase, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- Existence of a `RealModeling (5 * n / tLow) s 5` on `denseCoverSet A Δ t` from
`greedyStarts` and a width-`Δ` window bound `s`. -/
private theorem exists_greedyModeling {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t s : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) :
    Nonempty (RealModeling (5 * n / tLow) s 5 (denseCoverSet A Δ t)) := by
  classical
  set E := denseCoverSet A Δ t
  set S := greedyStarts E Δ
  have himg : E.image (greedyModelPhi E Δ) ⊆ S.image (· + Δ / 2) := fun _ hy => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨greedyIntervalBase E Δ a, (greedyIntervalBase_spec hΔ ha).1, rfl⟩
  have hS_card : #S ≤ 5 * n / tLow := (Nat.le_div_iff_mul_le (by omega)).mpr <|
    (Nat.mul_le_mul_left #S ht_ge).trans <| (card_greedyStarts_mul_le (A := A) hΔ t).trans <|
      Nat.mul_le_mul_left 5 ((card_le_card (denseCoverSet_subset _ _ _)).trans hA_le)
  refine ⟨⟨greedyModelPhi E Δ, 2 * Δ, by linarith,
    ((card_le_card himg).trans card_image_le).trans hS_card, fun y _ => ?_, fun y hy => ?_,
    fun a ha b hb c' hc' hsum => ?_⟩⟩
  · have h5 := (greedyStarts_isSpaced (E := E) hΔ).card_ball_mul_le hΔ 2 (y - Δ / 2)
    refine (Finset.card_le_card_of_injOn (· - Δ / 2) ?_ fun _ _ _ _ h => by linarith).trans
      (by simpa only [Nat.reduceMul, Nat.reduceAdd, mul_one] using h5)
    intro z hz
    obtain ⟨hzI, hdist⟩ := mem_filter.mp hz
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp (himg hzI)
    refine mem_filter.mpr ⟨by simpa only [add_sub_cancel_right] using hxS, ?_⟩
    dsimp only
    rw [add_sub_cancel_right, show x - (y - Δ / 2) = -(y - (x + Δ / 2)) by ring, abs_neg]
    simpa only [Nat.cast_ofNat] using hdist
  · obtain ⟨a₀, _, rfl⟩ := mem_image.mp hy
    set x := greedyIntervalBase E Δ a₀
    refine (card_le_card fun a ha => ?_).trans (hwin x)
    obtain ⟨haE, hphi⟩ := mem_filter.mp ha
    obtain ⟨_, h1, h2⟩ := greedyIntervalBase_spec hΔ haE
    have hbeq : greedyIntervalBase E Δ a = x := by
      unfold greedyModelPhi at hphi
      linarith
    exact mem_filter.mpr ⟨denseCoverSet_subset A Δ t haE, hbeq ▸ h1, hbeq ▸ h2⟩
  · obtain ⟨_, ha1, ha2⟩ := greedyIntervalBase_spec hΔ ha
    obtain ⟨_, hb1, hb2⟩ := greedyIntervalBase_spec hΔ hb
    obtain ⟨_, hc1, hc2⟩ := greedyIntervalBase_spec hΔ hc'
    unfold greedyModelPhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open Classical in
/-- Explicit Case-1 candidate pairs `(b, c) ∈ A × A` arising from intervals `x ∈ S_k` whose
shifted target interval `[-(c + x + Δ), -(c + x)]` contains fewer than `tNext` elements of `A`. -/
private noncomputable def case1Candidates (A S : Finset ℝ) (Δ : ℝ) (tNext : ℕ) :
    Finset (ℝ × ℝ) :=
  (A ×ˢ S).biUnion fun cx =>
    if #{b ∈ A | -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)} < tNext then
      (A.filter fun b => -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)).image fun b => (b, cx.1)
    else ∅

private theorem card_case1Candidates_le (A S : Finset ℝ) (Δ : ℝ) (tNext : ℕ) :
    #(case1Candidates A S Δ tNext) ≤ #A * #S * tNext := by
  classical
  unfold case1Candidates
  refine card_biUnion_le.trans <|
    (Finset.sum_le_card_nsmul (A ×ˢ S) _ tNext fun cx _ => ?_).trans_eq
      (by rw [smul_eq_mul, card_product])
  split_ifs with h
  · exact card_image_le.trans (Nat.le_of_lt h)
  · simp

private theorem mem_case1Candidates_of_cross {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {tCur tNext : ℕ} {a b c : ℝ} (ha : a ∈ denseCoverSet A Δ tCur) (hbA : b ∈ A)
    (hb_not : b ∉ denseCoverSet A Δ tNext) (hcA : c ∈ A) (hsum : a + b + c = 0) :
    (b, c) ∈ case1Candidates A (greedyStarts (denseCoverSet A Δ tCur) Δ) Δ tNext := by
  classical
  obtain ⟨x, hxS, hxa, hax⟩ := greedyStarts_covers hΔ a ha
  have hblt : #{b' ∈ A | -(c + x + Δ) ≤ b' ∧ b' ≤ -(c + x)} < tNext := by
    by_contra hge
    push Not at hge
    refine hb_not (densePts_subset_denseCoverSet hΔ tNext (mem_filter.mpr ⟨hbA,
      hge.trans (card_le_card fun _ hb' => ?_)⟩))
    obtain ⟨hb'A, h1, h2⟩ := mem_filter.mp hb'
    exact mem_filter.mpr ⟨hb'A, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine mem_biUnion.mpr ⟨(c, x), mem_product.mpr ⟨hcA, hxS⟩, ?_⟩
  simp only [hblt, ↓reduceIte]
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hbA, by linarith, by linarith⟩, rfl⟩

/-- Case-split lemma for a single scale-separation peel `Ak ⊆ Ak1 ⊆ A`: every 3SUM solution in `A`
either hits `case1Candidates`, lies wholly in `Ak1`, or lies wholly in `A \ Ak`. -/
private theorem scale_peel_threeSum_cases {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {tCur tNext : ℕ} (ht : tNext ≤ tCur)
    {a b c : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hsum : a + b + c = 0) :
    (∃ p ∈ case1Candidates A (greedyStarts (denseCoverSet A Δ tCur) Δ) Δ tNext,
      p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
    HasFinsetThreeSum (denseCoverSet A Δ tNext) ∨
    HasFinsetThreeSum (A \ denseCoverSet A Δ tCur) := by
  set Ak := denseCoverSet A Δ tCur
  set Ak1 := denseCoverSet A Δ tNext
  have step : ∀ u ∈ Ak, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 →
      (∃ p ∈ case1Candidates A (greedyStarts Ak Δ) Δ tNext,
        p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨ HasFinsetThreeSum Ak1 := fun u hu v hv w hw h => by
    by_cases hv1 : v ∈ Ak1
    · by_cases hw1 : w ∈ Ak1
      · exact Or.inr ⟨u, denseCoverSet_anti ht hu, v, hv1, w, hw1, h⟩
      · exact Or.inl ⟨(w, v), mem_case1Candidates_of_cross hΔ hu hw hw1 hv (by linarith),
          hw, hv, (show -(w + v) = u by linarith) ▸ denseCoverSet_subset A Δ tCur hu⟩
    · exact Or.inl ⟨(v, w), mem_case1Candidates_of_cross hΔ hu hv hv1 hw h,
        hv, hw, (show -(v + w) = u by linarith) ▸ denseCoverSet_subset A Δ tCur hu⟩
  by_cases haK : a ∈ Ak
  · exact (step a haK b hb c hc hsum).elim Or.inl (Or.inr ∘ Or.inl)
  · by_cases hbK : b ∈ Ak
    · exact (step b hbK a ha c hc (by linarith)).elim Or.inl (Or.inr ∘ Or.inl)
    · by_cases hcK : c ∈ Ak
      · exact (step c hcK a ha b hb (by linarith)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr ⟨a, mem_sdiff.mpr ⟨ha, haK⟩,
          b, mem_sdiff.mpr ⟨hb, hbK⟩, c, mem_sdiff.mpr ⟨hc, hcK⟩, hsum⟩)

/-- Output of the Lemma 4.3 scale-separation decomposition on `A` of size `≤ n`. -/
structure ModeledDecomp (n tLow R B M s : ℕ) (A : Finset ℝ) where
  /-- Direct candidate pairs `(b, c)` tested for `-(b + c) ∈ A`. -/
  directPairs : Finset (ℝ × ℝ)
  /-- Upper bound budget for Case-1 candidate pairs. -/
  case1Budget : ℕ
  /-- Upper bound budget for Case-2.1 (and base-case) candidate pairs. -/
  case21Budget : ℕ
  /-- Emitted `(5 * n / tLow, s, 5)`-modeled subinstances of `A`. -/
  instances : List (ModeledInstance (5 * n / tLow) s 5 A)
  /-- Exact 3SUM equivalence between `A` and (direct pairs ∨ emitted modeled instances). -/
  threeSum_iff : HasFinsetThreeSum A ↔
    (∃ p ∈ directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
    (∃ inst ∈ instances, HasFinsetThreeSum inst.subset)
  /-- Direct candidate pair count bounded by `case1Budget + case21Budget`. -/
  directPairs_card_le : #directPairs ≤ case1Budget + case21Budget
  /-- Case-1 budget bound `R * case1Budget ≤ 5 * n * #A`. -/
  case1Budget_le : R * case1Budget ≤ 5 * n * #A
  /-- Case-2.1 budget bound `case21Budget ≤ M * B * #A + s ^ 2`. -/
  case21Budget_le : case21Budget ≤ M * B * #A + s ^ 2
  /-- Modeled instance count bound `instances.length * M ≤ B * #A`. -/
  instances_length_le : instances.length * M ≤ B * #A

/-- Unified Lemma 4.3 peel step: eliminates `Ak = denseCoverSet A Δ tCur`, folds Case-1 pairs into
`directPairs`, and handles `Ak1 = denseCoverSet A Δ tNext` either via Case 2.1 (`#Ak1 ≤ M`,
direct pairs `Ak1 ×ˢ Ak1`) or via Case 2.2 (`M < #Ak1`, emitting greedy-modeled `Ak1`). -/
private theorem ModeledDecomp.exists_peelStep {n tLow R B M s tCur tNext : ℕ}
    {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (htLow : 1 ≤ tLow) (hR : 1 ≤ R)
    (hA : #A ≤ n) (hth_eq : tCur = R * tNext) (htNext_ge : tLow ≤ tNext)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s)
    (hk_ratio : #(denseCoverSet A Δ tNext) ≤ B * #(denseCoverSet A Δ tCur))
    (decRem : ModeledDecomp n tLow R B M s (A \ denseCoverSet A Δ tCur)) :
    Nonempty (ModeledDecomp n tLow R B M s A) := by
  classical
  set Ak := denseCoverSet A Δ tCur
  set Ak1 := denseCoverSet A Δ tNext
  set Sk := greedyStarts Ak Δ
  set c1Pairs := case1Candidates A Sk Δ tNext
  let liftInst : ModeledInstance (5 * n / tLow) s 5 (A \ Ak) →
      ModeledInstance (5 * n / tLow) s 5 A :=
    fun inst => ⟨inst.subset, inst.subset_le.trans sdiff_subset, inst.modeling⟩
  have hAk1_sub : Ak1 ⊆ A := denseCoverSet_subset A Δ tNext
  have hrem_add : #(A \ Ak) + #Ak = #A :=
    Finset.card_sdiff_add_card_eq_card (denseCoverSet_subset A Δ tCur)
  have hAk1_step : ∃ (ep : Finset (ℝ × ℝ)) (eb : ℕ)
      (ei : List (ModeledInstance (5 * n / tLow) s 5 A)),
      (HasFinsetThreeSum Ak1 →
        (∃ p ∈ ep, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
        ∃ inst ∈ ei, HasFinsetThreeSum inst.subset) ∧
      #ep ≤ eb ∧ eb ≤ M * B * #Ak ∧ ei.length * M ≤ B * #Ak := by
    by_cases hSmall : #Ak1 ≤ M
    · refine ⟨Ak1 ×ˢ Ak1, #Ak1 ^ 2, [], fun ⟨u, hu, v, hv, w, hw, huvw⟩ =>
        Or.inl ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, hAk1_sub hu, hAk1_sub hv,
          (show -(u + v) = w by linarith) ▸ hAk1_sub hw⟩,
        by rw [card_product, sq],
        (sq #Ak1).symm ▸ (Nat.mul_le_mul hSmall hk_ratio).trans_eq (by ring), by simp⟩
    · obtain ⟨mod1⟩ := exists_greedyModeling hΔ htLow htNext_ge hA hwin
      exact ⟨∅, 0, [⟨Ak1, hAk1_sub, mod1⟩], fun h => Or.inr ⟨_, List.mem_cons_self, h⟩,
        by simp, Nat.zero_le _, by simp only [List.length_singleton, one_mul]; omega⟩
  obtain ⟨ep, eb, ei, hcov1, hep_le, heb_le, hei_le⟩ := hAk1_step
  refine ⟨⟨c1Pairs ∪ ep ∪ decRem.directPairs, #A * #Sk * tNext + decRem.case1Budget,
    eb + decRem.case21Budget, ei ++ decRem.instances.map liftInst, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases scale_peel_threeSum_cases hΔ (hth_eq ▸ Nat.le_mul_of_pos_left _ (by omega))
      ha hb hc hsum with ⟨p, hp, h1, h2, h3⟩ | h2 | hrem
    · exact Or.inl ⟨p, mem_union_left _ (mem_union_left _ hp), h1, h2, h3⟩
    · rcases hcov1 h2 with ⟨p, hp, h1, h2, h3⟩ | ⟨inst, hinst, hs⟩
      · exact Or.inl ⟨p, mem_union_left _ (mem_union_right _ hp), h1, h2, h3⟩
      · exact Or.inr ⟨inst, List.mem_append_left _ hinst, hs⟩
    · rcases decRem.threeSum_iff.mp hrem with ⟨p, hp, h1, h2, h3⟩ | ⟨inst, hinst, hs⟩
      · exact Or.inl ⟨p, mem_union_right _ hp, sdiff_subset h1, sdiff_subset h2, sdiff_subset h3⟩
      · exact Or.inr ⟨liftInst inst, List.mem_append_right _ (List.mem_map_of_mem hinst), hs⟩
  · rintro (⟨⟨u, v⟩, _, hu, hv, hw⟩ | ⟨inst, _, u, hu, v, hv, w, hw, huvw⟩)
    · exact ⟨u, hu, v, hv, -(u + v), hw, by ring⟩
    · exact ⟨u, inst.subset_le hu, v, inst.subset_le hv, w, inst.subset_le hw, huvw⟩
  · have h1 : #(c1Pairs ∪ ep ∪ decRem.directPairs) ≤ #c1Pairs + #ep + #decRem.directPairs := by
      finset_card
    have hc1_card : #c1Pairs ≤ #A * #Sk * tNext := card_case1Candidates_le A Sk Δ tNext
    have hdp_rem := decRem.directPairs_card_le
    omega
  · have h1 : R * (#A * #Sk * tNext) ≤ 5 * n * #Ak :=
      ((show R * (#A * #Sk * tNext) = #A * (#Sk * (R * tNext)) by ring).trans
        (congrArg (fun x => #A * (#Sk * x)) hth_eq.symm)).trans_le <|
        (Nat.mul_le_mul hA (card_greedyStarts_mul_le (A := A) hΔ tCur)).trans_eq (by ring)
    have hrem := decRem.case1Budget_le
    nlinarith
  · have hrem := decRem.case21Budget_le
    rw [← hrem_add, mul_add]
    omega
  · rw [List.length_append, List.length_map, Nat.add_mul, ← hrem_add, mul_add]
    have hrem := decRem.instances_length_le
    omega

/-- Pigeonhole step in Lemma 4.3: among `L` geometric threshold levels with `n ≤ B ^ L` and
`1 ≤ f 0`, there exists `k < L` with `f (k + 1) ≤ B * f k`. -/
private theorem exists_good_scale_level {L B n : ℕ} (hL : 1 ≤ L)
    (hn : n ≤ B ^ L) (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hfL : f L ≤ n) :
    ∃ k < L, f (k + 1) ≤ B * f k := by
  by_contra hall
  push Not at hall
  have hpow : ∀ k ≤ L, (if k = 0 then 0 else 1) + B ^ k ≤ f k := fun k hk => by
    induction k with
    | zero => simpa only [↓reduceIte, zero_add, pow_zero] using hf0
    | succ k ih =>
      have h1 := hall k (by omega)
      have h2 := Nat.mul_le_mul_left B (le_trans (Nat.le_add_left _ _) (ih (by omega)))
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ']
      omega
  have := hpow L le_rfl
  split_ifs at this <;> omega

/-- **Reduction to Modeled Instances** ([FischerPolakSchmidt2026], Lemma 4.3, pp. 20–22):
for any `A : Finset ℝ` with `#A ≤ n` and geometric scale parameters `(tLow, R, L, B, M, s)`
satisfying `n ≤ B ^ L` and `tLow * R ^ L ≤ s`, there exists a `ModeledDecomp n tLow R B M s A`. -/
theorem exists_modeled_decomp {n tLow R L B M s : ℕ}
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hL : 1 ≤ L) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) : Nonempty (ModeledDecomp n tLow R B M s A) := by
  classical
  induction hcard : #A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hsmall : #A < s
    · refine ⟨⟨A ×ˢ A, 0, #A ^ 2, [],
        ⟨fun ⟨a, ha, b, hb, c, hc, hsum⟩ => Or.inl ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ha, hb,
            (show -(a + b) = c by linarith) ▸ hc⟩,
          fun h => by
            rcases h with ⟨⟨a, b⟩, _, ha, hb, hc⟩ | ⟨_, hmem, _⟩
            · exact ⟨a, ha, b, hb, -(a + b), hc, by ring⟩
            · simp at hmem⟩,
        by rw [card_product, zero_add, sq], by simp,
        Nat.le_add_left _ _ |>.trans' (Nat.pow_le_pow_left (Nat.le_of_lt hsmall) 2), by simp⟩⟩
    · obtain ⟨Δ, hΔ_pos, hwin, hdense0⟩ := exists_minWidth_window hs (Nat.le_of_not_lt hsmall)
      have hΔ : 0 ≤ Δ := hΔ_pos.le
      let thresh (k : ℕ) : ℕ := tLow * R ^ (L - k)
      have hA0_pos : 1 ≤ #(denseCoverSet A Δ (thresh 0)) := by
        have h1 : densePts A Δ s ⊆ densePts A Δ (thresh 0) := fun _ ha =>
          mem_filter.mpr ⟨(mem_filter.mp ha).1,
            Nat.le_trans (by simpa only [thresh, Nat.sub_zero] using ht0) (mem_filter.mp ha).2⟩
        have h2 := card_le_card (h1.trans (densePts_subset_denseCoverSet hΔ (thresh 0)))
        omega
      obtain ⟨k, hkL, hk_ratio⟩ := exists_good_scale_level hL hn
        (fun j => #(denseCoverSet A Δ (thresh j))) hA0_pos
        ((card_le_card (denseCoverSet_subset _ _ _)).trans hA)
      have hth_eq : thresh k = R * thresh (k + 1) := by
        dsimp only [thresh]
        rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ']
        ring
      have hth1_ge : tLow ≤ thresh (k + 1) :=
        Nat.le_mul_of_pos_right tLow (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
      have hAk_pos : 1 ≤ #(denseCoverSet A Δ (thresh k)) :=
        hA0_pos.trans (card_le_card (denseCoverSet_anti
          (Nat.mul_le_mul_left tLow (Nat.pow_le_pow_right (by omega) (by omega)))))
      have hrem_lt : #(A \ denseCoverSet A Δ (thresh k)) < m := by
        have := Finset.card_sdiff_add_card_eq_card (denseCoverSet_subset A Δ (thresh k))
        omega
      obtain ⟨decRem⟩ := ih #(A \ denseCoverSet A Δ (thresh k)) hrem_lt (by finset_card) rfl
      exact decRem.exists_peelStep hΔ htLow hR hA hth_eq hth1_ge hwin hk_ratio

end Cslib.Algorithms.ThreeSum.RealToInt
