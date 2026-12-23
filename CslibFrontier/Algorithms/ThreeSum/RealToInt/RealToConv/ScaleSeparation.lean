/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ApproxAdditive
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge
import CslibFrontier.Tactic.LinarithCast

/-!
# Modeled Real 3SUM Instances and Scale Separation (Definition 4.2 & a step of Lemma 4.3)

Formalizes Definition 4.2 (`RealModeling`), greedy width-`Δ` covers (`densePts`, `denseCoverSet`,
`greedyStarts`), minimum-width `s`-element windows (`minWidthWindow`, `minWidthWindow_spec`),
and a step of the Lemma 4.3 scale-separation decomposition
(`CoversTriple`, `ModeledInstance`, `greedyIntervalBase`, `greedyModelPhi`, `greedyModeling`,
`case1Candidates`, `goodScaleLevel`, `ModeledDecomp`, `modeledDecomp`, `modeledDecomp_spec`) from
[FischerPolakSchmidt2026] (pp. 20–22). This is a set-based combinatorial decomposition; no
comparison-addition or Real-RAM running time is proved here.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.RealModeling`: `(g, s, c)`-modeling (Definition 4.2).
* `Cslib.Algorithms.ThreeSum.RealToInt.densePts`,
  `Cslib.Algorithms.ThreeSum.RealToInt.denseCoverSet`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyStarts`: dense subsets and greedy width-`Δ` cover.
* `Cslib.Algorithms.ThreeSum.RealToInt.minWidthWindow`: deterministic minimum-width `s`-element
  window width.
* `Cslib.Algorithms.ThreeSum.RealToInt.CoversTriple`: per-triple ordered-pair coverage predicate.
* `Cslib.Algorithms.ThreeSum.RealToInt.ModeledInstance`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyIntervalBase`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyModelPhi`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyModeling`,
  `Cslib.Algorithms.ThreeSum.RealToInt.case1Candidates`,
  `Cslib.Algorithms.ThreeSum.RealToInt.goodScaleLevel`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledDecomp`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp`: concrete Lemma 4.3 scale-separation
  procedure and output bundle.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.card_greedyStarts_mul_le`: `|S| * t ≤ 5 * |E|`.
* `Cslib.Algorithms.ThreeSum.RealToInt.minWidthWindow_spec`: minimum-width `s`-element window
  specification.
* `Cslib.Algorithms.ThreeSum.RealToInt.greedyModeling_phi`,
  `Cslib.Algorithms.ThreeSum.RealToInt.greedyModeling_delta`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_of_lt`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_of_ge_of_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_of_ge_of_gt`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_cover`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_threeSum_iff`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_bounds`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledDecomp_spec`: equational laws, per-triple coverage,
  3SUM equivalence, and budget/length bounds for `modeledDecomp` (a step of Lemma 4.3; runtime not
  proved).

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

open Classical in
/-- Minimum width of a contiguous `s`-element window in `A` (returning `0` when `s < 2` or
`#A < s`). -/
@[expose] noncomputable def minWidthWindow (A : Finset ℝ) (s : ℕ) : ℝ :=
  if h : 2 ≤ s ∧ s ≤ #A then
    let e : Fin #A ↪o ℝ := A.orderEmbOfFin rfl
    let gaps : Finset ℝ :=
      (Finset.univ : Finset (Fin (#A - (s - 1)))).image fun j =>
        e ⟨j.val + (s - 1), by omega⟩ - e ⟨j.val, by omega⟩
    gaps.min' ⟨_, mem_image_of_mem _ (mem_univ ⟨0, by omega⟩)⟩
  else 0

/-- **Minimum-width `s`-element window specification** (a step of [FischerPolakSchmidt2026],
Lemma 4.3, p. 21): for any `A : Finset ℝ` with `2 ≤ s ≤ #A`, `Δ = minWidthWindow A s` satisfies
`0 < Δ`, every closed width-`Δ` interval contains at most `s` elements of `A`, and at least `s`
elements of `A` have `≥ s` neighbors within distance `Δ`. -/
theorem minWidthWindow_spec {A : Finset ℝ} {s : ℕ} (hs : 2 ≤ s) (hA : s ≤ #A) :
    let Δ := minWidthWindow A s
    0 < Δ ∧ (∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) ∧ s ≤ #(densePts A Δ s) := by
  classical
  let e : Fin #A ↪o ℝ := A.orderEmbOfFin rfl
  let gap (j : Fin (#A - (s - 1))) : ℝ := e ⟨j.val + (s - 1), by omega⟩ - e ⟨j.val, by omega⟩
  have hne : (Finset.univ.image gap).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ ⟨0, by omega⟩)⟩
  obtain ⟨j₀, -, hj₀_eq⟩ := mem_image.mp (Finset.min'_mem _ hne)
  have hΔ_eq : minWidthWindow A s = gap j₀ := by
    unfold minWidthWindow
    rw [dite_eq_left ⟨hs, hA⟩]
    exact hj₀_eq.symm
  have hj₀_min : ∀ j, gap j₀ ≤ gap j := fun j =>
    hj₀_eq ▸ Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ j))
  dsimp only
  rw [hΔ_eq]
  refine ⟨sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (by omega))), ?_, ?_⟩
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
      hj₀_min ⟨imin.val, by omega⟩
    have hlt : e ⟨imin.val + (s - 1), by omega⟩ < e imax :=
      e.strictMono (Fin.lt_def.mpr (by grind))
    linarith [(mem_filter.mp (mem_filter.mp (min'_mem I hI_ne)).2).2.1,
      (mem_filter.mp (mem_filter.mp (max'_mem I hI_ne)).2).2.2]
  · let w (r : Fin s) : ℝ := e ⟨j₀.val + r.val, by omega⟩
    have hw_card : #(Finset.univ.image w) = s := by
      rw [card_image_of_injective _ fun r₁ r₂ h => Fin.ext (by
        have := congrArg Fin.val (e.injective h); grind), card_univ, Fintype.card_fin]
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

/-! ### A step of Lemma 4.3: Concrete scale separation into modeled instances -/

/-- Per-triple ordered-pair coverage predicate: a pair set `P` covers a triple `(a, b, c)` if at
least one of its six ordered pairs lies in `P`. -/
@[expose] def CoversTriple (P : Finset (ℝ × ℝ)) (a b c : ℝ) : Prop :=
  (a, b) ∈ P ∨ (b, a) ∈ P ∨ (a, c) ∈ P ∨ (c, a) ∈ P ∨ (b, c) ∈ P ∨ (c, b) ∈ P

private theorem CoversTriple.mono {P Q : Finset (ℝ × ℝ)} (hPQ : P ⊆ Q) {a b c : ℝ}
    (h : CoversTriple P a b c) : CoversTriple Q a b c := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (hPQ h)
  · exact Or.inr (Or.inl (hPQ h))
  · exact Or.inr (Or.inr (Or.inl (hPQ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hPQ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPQ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPQ h)))))

private theorem CoversTriple.exists_pair {A : Finset ℝ} {P : Finset (ℝ × ℝ)} {a b c : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hsum : a + b + c = 0) (h : CoversTriple P a b c) :
    ∃ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A := by
  rcases h with h | h | h | h | h | h
  · exact ⟨(a, b), h, ha, hb, (show -(a + b) = c by linarith) ▸ hc⟩
  · exact ⟨(b, a), h, hb, ha, (show -(b + a) = c by linarith) ▸ hc⟩
  · exact ⟨(a, c), h, ha, hc, (show -(a + c) = b by linarith) ▸ hb⟩
  · exact ⟨(c, a), h, hc, ha, (show -(c + a) = b by linarith) ▸ hb⟩
  · exact ⟨(b, c), h, hb, hc, (show -(b + c) = a by linarith) ▸ ha⟩
  · exact ⟨(c, b), h, hc, hb, (show -(c + b) = a by linarith) ▸ ha⟩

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
@[expose] noncomputable def greedyIntervalBase (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  if h : ∃ x ∈ greedyStarts E Δ, x ≤ a ∧ a ≤ x + Δ then Classical.choose h else a

open Classical in
/-- Midpoint modeling map `a ↦ greedyIntervalBase E Δ a + Δ / 2` for Lemma 4.3. -/
@[expose] noncomputable def greedyModelPhi (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  greedyIntervalBase E Δ a + Δ / 2

private theorem greedyIntervalBase_spec {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : ℝ} (ha : a ∈ E) :
    greedyIntervalBase E Δ a ∈ greedyStarts E Δ ∧
    greedyIntervalBase E Δ a ≤ a ∧ a ≤ greedyIntervalBase E Δ a + Δ := by
  have hex := greedyStarts_covers hΔ a ha
  simpa only [greedyIntervalBase, hex, ↓reduceDIte] using Classical.choose_spec hex

private theorem greedyModelPhi_image_subset {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    E.image (greedyModelPhi E Δ) ⊆ (greedyStarts E Δ).image (· + Δ / 2) := fun _ hy => by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨greedyIntervalBase E Δ a, (greedyIntervalBase_spec hΔ ha).1, rfl⟩

private theorem greedyModeling_image_card_le {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n) :
    #((denseCoverSet A Δ t).image (greedyModelPhi (denseCoverSet A Δ t) Δ)) ≤ 5 * n / tLow := by
  classical
  have hS_card : #(greedyStarts (denseCoverSet A Δ t) Δ) ≤ 5 * n / tLow :=
    (Nat.le_div_iff_mul_le (by omega)).mpr <|
      (Nat.mul_le_mul_left _ ht_ge).trans <| (card_greedyStarts_mul_le (A := A) hΔ t).trans <|
        Nat.mul_le_mul_left 5 ((card_le_card (denseCoverSet_subset _ _ _)).trans hA_le)
  exact ((card_le_card (greedyModelPhi_image_subset hΔ)).trans card_image_le).trans hS_card

private theorem greedyModeling_image_spaced {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (y : ℝ) :
    #{z ∈ E.image (greedyModelPhi E Δ) | |y - z| ≤ 2 * Δ} ≤ 5 := by
  classical
  have h5 := (greedyStarts_isSpaced (E := E) hΔ).card_ball_mul_le hΔ 2 (y - Δ / 2)
  refine (Finset.card_le_card_of_injOn (· - Δ / 2) ?_ fun _ _ _ _ h => by linarith).trans
    (by simpa only [Nat.reduceMul, Nat.reduceAdd, mul_one] using h5)
  intro z hz
  obtain ⟨hzI, hdist⟩ := mem_filter.mp hz
  obtain ⟨x, hxS, rfl⟩ := mem_image.mp (greedyModelPhi_image_subset hΔ hzI)
  refine mem_filter.mpr ⟨by simpa only [add_sub_cancel_right] using hxS, ?_⟩
  dsimp only
  rw [add_sub_cancel_right, show x - (y - Δ / 2) = -(y - (x + Δ / 2)) by ring, abs_neg]
  simpa only [Nat.cast_ofNat] using hdist

private theorem greedyModeling_fiber_card_le {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {t s : ℕ} (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s)
    {y : ℝ} (hy : y ∈ (denseCoverSet A Δ t).image (greedyModelPhi (denseCoverSet A Δ t) Δ)) :
    #{a ∈ denseCoverSet A Δ t | greedyModelPhi (denseCoverSet A Δ t) Δ a = y} ≤ s := by
  classical
  set E := denseCoverSet A Δ t
  obtain ⟨a₀, _, rfl⟩ := mem_image.mp hy
  set x := greedyIntervalBase E Δ a₀
  refine (card_le_card fun a ha => ?_).trans (hwin x)
  obtain ⟨haE, hphi⟩ := mem_filter.mp ha
  obtain ⟨_, h1, h2⟩ := greedyIntervalBase_spec hΔ haE
  have hbeq : greedyIntervalBase E Δ a = x := by
    unfold greedyModelPhi at hphi
    linarith
  exact mem_filter.mpr ⟨denseCoverSet_subset A Δ t haE, hbeq ▸ h1, hbeq ▸ h2⟩

private theorem greedyModeling_threeSum_approx {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {a b c' : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hc' : c' ∈ E) (hsum : a + b + c' = 0) :
    |greedyModelPhi E Δ a + greedyModelPhi E Δ b + greedyModelPhi E Δ c'| ≤ 2 * Δ := by
  obtain ⟨_, ha1, ha2⟩ := greedyIntervalBase_spec hΔ ha
  obtain ⟨_, hb1, hb2⟩ := greedyIntervalBase_spec hΔ hb
  obtain ⟨_, hc1, hc2⟩ := greedyIntervalBase_spec hΔ hc'
  unfold greedyModelPhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Concrete `RealModeling (5 * n / tLow) s 5` on `denseCoverSet A Δ t` built from
`greedyModelPhi` and threshold `2 * Δ` (a step of [FischerPolakSchmidt2026], Lemma 4.3, p. 21). -/
noncomputable def greedyModeling {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t s : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) :
    RealModeling (5 * n / tLow) s 5 (denseCoverSet A Δ t) where
  phi := greedyModelPhi (denseCoverSet A Δ t) Δ
  delta := 2 * Δ
  delta_nonneg := mul_nonneg zero_le_two hΔ
  image_card_le := greedyModeling_image_card_le hΔ htLow_pos ht_ge hA_le
  image_spaced := fun y _ => greedyModeling_image_spaced hΔ y
  fiber_card_le := fun _ hy => greedyModeling_fiber_card_le hΔ hwin hy
  threeSum_approx := fun _ ha _ hb _ hc' hsum => greedyModeling_threeSum_approx hΔ ha hb hc' hsum

/-- Modeling map of `greedyModeling` is `greedyModelPhi`. -/
theorem greedyModeling_phi {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t s : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) :
    (greedyModeling hΔ htLow_pos ht_ge hA_le hwin).phi =
      greedyModelPhi (denseCoverSet A Δ t) Δ := by rfl

/-- Approximation threshold of `greedyModeling` is `2 * Δ`. -/
theorem greedyModeling_delta {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t s : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) :
    (greedyModeling hΔ htLow_pos ht_ge hA_le hwin).delta = 2 * Δ := by rfl

open Classical in
/-- Explicit Case-1 candidate pairs `(b, c) ∈ A × A` arising from intervals `x ∈ S_k` whose
shifted target interval `[-(c + x + Δ), -(c + x)]` contains fewer than `tNext` elements of `A`. -/
@[expose] noncomputable def case1Candidates (A S : Finset ℝ) (Δ : ℝ) (tNext : ℕ) :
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
  · simp only [card_empty, Nat.zero_le]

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

/-- Per-triple case split for a single scale-separation peel `Ak ⊆ Ak1 ⊆ A`: every 3SUM triple
`(a, b, c)` in `A` either is covered by `case1Candidates`, lies wholly in `Ak1`, or lies wholly
in `A \ Ak`. -/
private theorem scale_peel_threeSum_cases {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {tCur tNext : ℕ} (ht : tNext ≤ tCur)
    {a b c : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hsum : a + b + c = 0) :
    CoversTriple (case1Candidates A (greedyStarts (denseCoverSet A Δ tCur) Δ) Δ tNext) a b c ∨
    (a ∈ denseCoverSet A Δ tNext ∧ b ∈ denseCoverSet A Δ tNext ∧ c ∈ denseCoverSet A Δ tNext) ∨
    (a ∈ A \ denseCoverSet A Δ tCur ∧ b ∈ A \ denseCoverSet A Δ tCur ∧
      c ∈ A \ denseCoverSet A Δ tCur) := by
  set Ak := denseCoverSet A Δ tCur
  set Ak1 := denseCoverSet A Δ tNext
  set c1 := case1Candidates A (greedyStarts Ak Δ) Δ tNext
  have step : ∀ u ∈ Ak, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 →
      ((v, w) ∈ c1 ∨ (w, v) ∈ c1) ∨ (u ∈ Ak1 ∧ v ∈ Ak1 ∧ w ∈ Ak1) := fun u hu v hv w hw h => by
    by_cases hv1 : v ∈ Ak1
    · by_cases hw1 : w ∈ Ak1
      · exact Or.inr ⟨denseCoverSet_anti ht hu, hv1, hw1⟩
      · exact Or.inl (Or.inr (mem_case1Candidates_of_cross hΔ hu hw hw1 hv (by linarith)))
    · exact Or.inl (Or.inl (mem_case1Candidates_of_cross hΔ hu hv hv1 hw h))
  by_cases haK : a ∈ Ak
  · rcases step a haK b hb c hc hsum with (h1 | h2) | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · by_cases hbK : b ∈ Ak
    · rcases step b hbK a ha c hc (by linarith) with (h1 | h2) | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · by_cases hcK : c ∈ Ak
      · rcases step c hcK a ha b hb (by linarith) with (h1 | h2) | ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
      · exact Or.inr (Or.inr ⟨mem_sdiff.mpr ⟨ha, haK⟩,
          mem_sdiff.mpr ⟨hb, hbK⟩, mem_sdiff.mpr ⟨hc, hcK⟩⟩)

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

open Classical in
/-- Least scale index `k < L` whose `denseCoverSet` grows by at most `B` between levels `k` and
`k + 1`, or `0` if none exists. -/
@[expose] noncomputable def goodScaleLevel (A : Finset ℝ) (Δ : ℝ) (tLow R L B : ℕ) : ℕ :=
  let good := (Finset.range L).filter fun k =>
    #(denseCoverSet A Δ (tLow * R ^ (L - (k + 1)))) ≤
      B * #(denseCoverSet A Δ (tLow * R ^ (L - k)))
  if h : good.Nonempty then good.min' h else 0

private theorem goodScaleLevel_spec {n tLow R L B s : ℕ}
    (hR : 1 ≤ R) (hs : 2 ≤ s) (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) (hge : s ≤ #A) :
    let Δ := minWidthWindow A s
    let k := goodScaleLevel A Δ tLow R L B
    k < L ∧
    #(denseCoverSet A Δ (tLow * R ^ (L - (k + 1)))) ≤
      B * #(denseCoverSet A Δ (tLow * R ^ (L - k))) ∧
    1 ≤ #(denseCoverSet A Δ (tLow * R ^ (L - k))) ∧
    tLow * R ^ (L - k) = R * (tLow * R ^ (L - (k + 1))) := by
  classical
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun h0 => by subst h0; simp only [pow_zero] at hn; omega
  set Δ := minWidthWindow A s
  have hspec := minWidthWindow_spec hs hge
  have hΔ : 0 ≤ Δ := hspec.1.le
  have hA0_pos : 1 ≤ #(denseCoverSet A Δ (tLow * R ^ L)) := by
    have h1 : densePts A Δ s ⊆ densePts A Δ (tLow * R ^ L) := fun _ ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1, ht0.trans (mem_filter.mp ha).2⟩
    have h2 := card_le_card (h1.trans (densePts_subset_denseCoverSet hΔ _))
    have h3 : s ≤ #(densePts A Δ s) := hspec.2.2
    omega
  obtain ⟨k₀, hk₀L, hk₀_ratio⟩ := exists_good_scale_level hL hn
    (fun j => #(denseCoverSet A Δ (tLow * R ^ (L - j))))
    (by simpa only [Nat.sub_zero] using hA0_pos)
    ((card_le_card (denseCoverSet_subset _ _ _)).trans hA)
  set good := (Finset.range L).filter fun k =>
    #(denseCoverSet A Δ (tLow * R ^ (L - (k + 1)))) ≤
      B * #(denseCoverSet A Δ (tLow * R ^ (L - k)))
  have hne : good.Nonempty := ⟨k₀, mem_filter.mpr ⟨mem_range.mpr hk₀L, hk₀_ratio⟩⟩
  have hmem := mem_filter.mp (Finset.min'_mem good hne)
  have hkeq : goodScaleLevel A Δ tLow R L B = good.min' hne := by
    unfold goodScaleLevel
    rw [dite_eq_left hne]
  have hkL : goodScaleLevel A Δ tLow R L B < L := hkeq ▸ mem_range.mp hmem.1
  refine ⟨hkL, hkeq ▸ hmem.2, ?_, ?_⟩
  · rw [hkeq]
    exact hA0_pos.trans (card_le_card (denseCoverSet_anti
      (Nat.mul_le_mul_left tLow (Nat.pow_le_pow_right hR (Nat.sub_le L _)))))
  · rw [show L - goodScaleLevel A Δ tLow R L B =
      (L - (goodScaleLevel A Δ tLow R L B + 1)) + 1 by omega, pow_succ']
    ring

private theorem card_sdiff_Ak_lt {n tLow R L B s : ℕ}
    (hR : 1 ≤ R) (hs : 2 ≤ s) (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) (hge : s ≤ #A) :
    #(A \ denseCoverSet A (minWidthWindow A s)
      (tLow * R ^ (L - goodScaleLevel A (minWidthWindow A s) tLow R L B))) < #A := by
  have hpos := (goodScaleLevel_spec hR hs hn ht0 hA hge).2.2.1
  have hadd := Finset.card_sdiff_add_card_eq_card (denseCoverSet_subset A (minWidthWindow A s)
    (tLow * R ^ (L - goodScaleLevel A (minWidthWindow A s) tLow R L B)))
  omega

/-- Concrete output bundle of the Lemma 4.3 scale-separation procedure on `A : Finset ℝ`. -/
structure ModeledDecomp (g s c : ℕ) (A : Finset ℝ) where
  /-- Direct candidate pairs `(b, c)` tested for `-(b + c) ∈ A`. -/
  directPairs : Finset (ℝ × ℝ)
  /-- Upper bound budget for Case-1 candidate pairs. -/
  case1Budget : ℕ
  /-- Upper bound budget for Case-2.1 (and base-case) candidate pairs. -/
  case21Budget : ℕ
  /-- Emitted `(g, s, c)`-modeled subinstances of `A`. -/
  instances : List (ModeledInstance g s c A)

open Classical in
/-- **Concrete recursive scale-separation procedure** (a step of [FischerPolakSchmidt2026],
Lemma 4.3, pp. 20–22; set-based combinatorial decomposition, no comparison-addition runtime is
proved). When `#A < s`, emits `A ×ˢ A` directly; otherwise computes `Δ = minWidthWindow A s` and
`k = goodScaleLevel A Δ tLow R L B`, collects `case1Candidates A Sk Δ tNext`, handles `Ak1` via
`Ak1 ×ˢ Ak1` (`#Ak1 ≤ M`) or `greedyModeling` (`M < #Ak1`), and recurses on `A \ Ak`. -/
noncomputable def modeledDecomp {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    (A : Finset ℝ) (hA : #A ≤ n) : ModeledDecomp (5 * n / tLow) s 5 A :=
  if hsmall : #A < s then
    { directPairs := A ×ˢ A
      case1Budget := 0
      case21Budget := #A ^ 2
      instances := [] }
  else
    let hge : s ≤ #A := Nat.le_of_not_lt hsmall
    let Δ := minWidthWindow A s
    let k := goodScaleLevel A Δ tLow R L B
    let tCur := tLow * R ^ (L - k)
    let tNext := tLow * R ^ (L - (k + 1))
    let Ak := denseCoverSet A Δ tCur
    let Ak1 := denseCoverSet A Δ tNext
    let Sk := greedyStarts Ak Δ
    let c1Pairs := case1Candidates A Sk Δ tNext
    let decRem := modeledDecomp M htLow hR hs hn ht0 (A \ Ak)
      ((card_le_card sdiff_subset).trans hA)
    let liftInst : ModeledInstance (5 * n / tLow) s 5 (A \ Ak) →
        ModeledInstance (5 * n / tLow) s 5 A :=
      fun inst => ⟨inst.subset, inst.subset_le.trans sdiff_subset, inst.modeling⟩
    if #Ak1 ≤ M then
      { directPairs := c1Pairs ∪ (Ak1 ×ˢ Ak1) ∪ decRem.directPairs
        case1Budget := #A * #Sk * tNext + decRem.case1Budget
        case21Budget := #Ak1 ^ 2 + decRem.case21Budget
        instances := decRem.instances.map liftInst }
    else
      let hspec := minWidthWindow_spec hs hge
      let mod1 := greedyModeling hspec.1.le htLow
        (Nat.le_mul_of_pos_right tLow (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
        hA hspec.2.1
      { directPairs := c1Pairs ∪ decRem.directPairs
        case1Budget := #A * #Sk * tNext + decRem.case1Budget
        case21Budget := decRem.case21Budget
        instances := ⟨Ak1, filter_subset _ _, mod1⟩ ::
          decRem.instances.map liftInst }
termination_by #A
decreasing_by exact card_sdiff_Ak_lt hR hs hn ht0 hA (Nat.le_of_not_lt hsmall)

/-- Base-case equational lemma for `modeledDecomp` when `#A < s`. -/
theorem modeledDecomp_of_lt {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) (hsmall : #A < s) :
    modeledDecomp M htLow hR hs hn ht0 A hA =
      { directPairs := A ×ˢ A, case1Budget := 0, case21Budget := #A ^ 2, instances := [] } := by
  conv_lhs => unfold modeledDecomp
  rw [dite_eq_left hsmall]

open Classical in
/-- Recursive Case-2.1 equational lemma for `modeledDecomp` when `s ≤ #A` and `#Ak1 ≤ M`. -/
theorem modeledDecomp_of_ge_of_le {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) (hge : s ≤ #A)
    (hSmall : #(denseCoverSet A (minWidthWindow A s)
      (tLow * R ^ (L - (goodScaleLevel A (minWidthWindow A s) tLow R L B + 1)))) ≤ M) :
    let Δ := minWidthWindow A s
    let k := goodScaleLevel A Δ tLow R L B
    let Ak := denseCoverSet A Δ (tLow * R ^ (L - k))
    let Ak1 := denseCoverSet A Δ (tLow * R ^ (L - (k + 1)))
    let Sk := greedyStarts Ak Δ
    let decRem := modeledDecomp M htLow hR hs hn ht0 (A \ Ak)
      ((card_le_card sdiff_subset).trans hA)
    modeledDecomp M htLow hR hs hn ht0 A hA =
      { directPairs := case1Candidates A Sk Δ (tLow * R ^ (L - (k + 1))) ∪ (Ak1 ×ˢ Ak1) ∪
          decRem.directPairs
        case1Budget := #A * #Sk * (tLow * R ^ (L - (k + 1))) + decRem.case1Budget
        case21Budget := #Ak1 ^ 2 + decRem.case21Budget
        instances := decRem.instances.map fun inst =>
          ⟨inst.subset, inst.subset_le.trans sdiff_subset, inst.modeling⟩ } := by
  dsimp only
  conv_lhs => unfold modeledDecomp
  rw [dite_eq_right (Nat.not_lt.mpr hge)]
  exact ite_eq_left hSmall

open Classical in
/-- Recursive Case-2.2 equational lemma for `modeledDecomp` when `s ≤ #A` and `M < #Ak1`. -/
theorem modeledDecomp_of_ge_of_gt {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) (hge : s ≤ #A)
    (hLarge : M < #(denseCoverSet A (minWidthWindow A s)
      (tLow * R ^ (L - (goodScaleLevel A (minWidthWindow A s) tLow R L B + 1))))) :
    let Δ := minWidthWindow A s
    let k := goodScaleLevel A Δ tLow R L B
    let tNext := tLow * R ^ (L - (k + 1))
    let Ak := denseCoverSet A Δ (tLow * R ^ (L - k))
    let Ak1 := denseCoverSet A Δ tNext
    let Sk := greedyStarts Ak Δ
    let decRem := modeledDecomp M htLow hR hs hn ht0 (A \ Ak)
      ((card_le_card sdiff_subset).trans hA)
    let hspec := minWidthWindow_spec hs hge
    let mod1 := greedyModeling hspec.1.le htLow
      (Nat.le_mul_of_pos_right tLow (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
      hA hspec.2.1
    modeledDecomp M htLow hR hs hn ht0 A hA =
      { directPairs := case1Candidates A Sk Δ tNext ∪ decRem.directPairs
        case1Budget := #A * #Sk * tNext + decRem.case1Budget
        case21Budget := decRem.case21Budget
        instances := ⟨Ak1, filter_subset _ _, mod1⟩ ::
          decRem.instances.map fun inst =>
            ⟨inst.subset, inst.subset_le.trans sdiff_subset, inst.modeling⟩ } := by
  dsimp only
  conv_lhs => unfold modeledDecomp
  rw [dite_eq_right (Nat.not_lt.mpr hge)]
  exact ite_eq_right (Nat.not_le.mpr hLarge)

/-- Per-triple coverage for `modeledDecomp`: every exact 3SUM triple `(a, b, c)` in `A` is either
covered by `dec.directPairs` or lies wholly in `inst.subset` for some `inst ∈ dec.instances`. -/
theorem modeledDecomp_cover {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) :
    let dec := modeledDecomp M htLow hR hs hn ht0 A hA
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
      CoversTriple dec.directPairs a b c ∨
      ∃ inst ∈ dec.instances, a ∈ inst.subset ∧ b ∈ inst.subset ∧ c ∈ inst.subset := by
  classical
  induction hcard : #A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    dsimp only
    by_cases hsmall : #A < s
    · rw [modeledDecomp_of_lt M htLow hR hs hn ht0 hA hsmall]
      exact fun a ha b hb _ _ _ => Or.inl (Or.inl (mem_product.mpr ⟨ha, hb⟩))
    · have hge : s ≤ #A := Nat.le_of_not_lt hsmall
      set Δ := minWidthWindow A s
      set k := goodScaleLevel A Δ tLow R L B
      set Ak := denseCoverSet A Δ (tLow * R ^ (L - k))
      set Ak1 := denseCoverSet A Δ (tLow * R ^ (L - (k + 1)))
      have ht_le : tLow * R ^ (L - (k + 1)) ≤ tLow * R ^ (L - k) :=
        Nat.mul_le_mul_left tLow (Nat.pow_le_pow_right hR (Nat.sub_le_sub_left (Nat.le_succ k) L))
      have ihCov := ih #(A \ Ak) (hcard ▸ card_sdiff_Ak_lt hR hs hn ht0 hA hge)
        ((card_le_card sdiff_subset).trans hA) rfl
      intro a ha b hb c hc hsum
      have hcases := scale_peel_threeSum_cases (minWidthWindow_spec hs hge).1.le ht_le ha hb hc hsum
      by_cases hS : #Ak1 ≤ M
      · rw [modeledDecomp_of_ge_of_le M htLow hR hs hn ht0 hA hge hS]
        rcases hcases with hc1 | ⟨ha1, hb1, _⟩ | ⟨haR, hbR, hcR⟩
        · exact Or.inl (hc1.mono (subset_union_left.trans subset_union_left))
        · exact Or.inl (Or.inl (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨ha1, hb1⟩))))
        · rcases ihCov a haR b hbR c hcR hsum with hrem | ⟨inst, hinst, haI, hbI, hcI⟩
          · exact Or.inl (hrem.mono subset_union_right)
          · exact Or.inr ⟨_, List.mem_map_of_mem hinst, haI, hbI, hcI⟩
      · rw [modeledDecomp_of_ge_of_gt M htLow hR hs hn ht0 hA hge (Nat.lt_of_not_ge hS)]
        rcases hcases with hc1 | ⟨ha1, hb1, hc1⟩ | ⟨haR, hbR, hcR⟩
        · exact Or.inl (hc1.mono subset_union_left)
        · exact Or.inr ⟨_, List.mem_cons_self, ha1, hb1, hc1⟩
        · rcases ihCov a haR b hbR c hcR hsum with hrem | ⟨inst, hinst, haI, hbI, hcI⟩
          · exact Or.inl (hrem.mono subset_union_right)
          · exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hinst), haI, hbI, hcI⟩

/-- Exact 3SUM equivalence for `modeledDecomp`. -/
theorem modeledDecomp_threeSum_iff {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) :
    let dec := modeledDecomp M htLow hR hs hn ht0 A hA
    HasFinsetThreeSum A ↔
      (∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      (∃ inst ∈ dec.instances, HasFinsetThreeSum inst.subset) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases modeledDecomp_cover M htLow hR hs hn ht0 hA a ha b hb c hc hsum with
      hpair | ⟨inst, hinst, haI, hbI, hcI⟩
    · exact Or.inl (hpair.exists_pair ha hb hc hsum)
    · exact Or.inr ⟨inst, hinst, a, haI, b, hbI, c, hcI, hsum⟩
  · rintro (⟨⟨u, v⟩, _, hu, hv, hw⟩ | ⟨inst, _, u, hu, v, hv, w, hw, huvw⟩)
    · exact ⟨u, hu, v, hv, -(u + v), hw, by ring⟩
    · exact ⟨u, inst.subset_le hu, v, inst.subset_le hv, w, inst.subset_le hw, huvw⟩

/-- Pair-count, Case-1, Case-2.1, and subinstance-count bounds for `modeledDecomp`. -/
theorem modeledDecomp_bounds {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) :
    let dec := modeledDecomp M htLow hR hs hn ht0 A hA
    #dec.directPairs ≤ dec.case1Budget + dec.case21Budget ∧
    R * dec.case1Budget ≤ 5 * n * #A ∧
    dec.case21Budget ≤ M * B * #A + s ^ 2 ∧
    dec.instances.length * M ≤ B * #A := by
  classical
  induction hcard : #A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    dsimp only
    rw [← hcard]
    by_cases hsmall : #A < s
    · rw [modeledDecomp_of_lt M htLow hR hs hn ht0 hA hsmall]
      exact ⟨by rw [card_product, zero_add, sq], by simp only [mul_zero, Nat.zero_le],
        (Nat.pow_le_pow_left (Nat.le_of_lt hsmall) 2).trans (Nat.le_add_left _ _),
        by simp only [List.length_nil, zero_mul, Nat.zero_le]⟩
    · have hge : s ≤ #A := Nat.le_of_not_lt hsmall
      set Δ := minWidthWindow A s
      set k := goodScaleLevel A Δ tLow R L B
      set tCur := tLow * R ^ (L - k)
      set tNext := tLow * R ^ (L - (k + 1))
      set Ak := denseCoverSet A Δ tCur
      set Ak1 := denseCoverSet A Δ tNext
      set Sk := greedyStarts Ak Δ
      set decRem := modeledDecomp M htLow hR hs hn ht0 (A \ Ak)
        ((card_le_card sdiff_subset).trans hA)
      obtain ⟨-, hk_ratio, -, hth_eq⟩ := goodScaleLevel_spec hR hs hn ht0 hA hge
      have hadd (c : ℕ) : c * #(A \ Ak) + c * #Ak = c * #A := by
        rw [← mul_add, Finset.card_sdiff_add_card_eq_card (denseCoverSet_subset A Δ tCur)]
      have hc1_card := card_case1Candidates_le A Sk Δ tNext
      have hc1_work : R * (#A * #Sk * tNext) ≤ 5 * n * #Ak := by
        have hm : #A * (#Sk * tCur) ≤ n * (5 * #Ak) := Nat.mul_le_mul hA
          (card_greedyStarts_mul_le (A := A) (minWidthWindow_spec hs hge).1.le tCur)
        rw [show tCur = R * tNext from hth_eq] at hm
        linarith
      obtain ⟨hdp_r, hc1_r, hc21_r, hlen_r⟩ :
          #decRem.directPairs ≤ decRem.case1Budget + decRem.case21Budget ∧
          R * decRem.case1Budget ≤ 5 * n * #(A \ Ak) ∧
          decRem.case21Budget ≤ M * B * #(A \ Ak) + s ^ 2 ∧
          decRem.instances.length * M ≤ B * #(A \ Ak) :=
        ih #(A \ Ak) (hcard ▸ card_sdiff_Ak_lt hR hs hn ht0 hA hge)
          ((card_le_card sdiff_subset).trans hA) rfl
      have hc1_tot : R * (#A * #Sk * tNext + decRem.case1Budget) ≤ 5 * n * #A := by
        linarith [mul_add R (#A * #Sk * tNext) decRem.case1Budget, hadd (5 * n)]
      have hle_A (c : ℕ) : c * #(A \ Ak) ≤ c * #A := (hadd c) ▸ Nat.le_add_right _ _
      by_cases hSmall : #Ak1 ≤ M
      · rw [modeledDecomp_of_ge_of_le M htLow hR hs hn ht0 hA hge hSmall]
        have hcard_u : #(case1Candidates A Sk Δ tNext ∪ (Ak1 ×ˢ Ak1) ∪ decRem.directPairs) ≤
            #(case1Candidates A Sk Δ tNext) + #Ak1 ^ 2 + #decRem.directPairs :=
          (card_union_le _ _).trans
            (Nat.add_le_add_right ((card_union_le _ _).trans_eq (by rw [card_product, ← sq])) _)
        have hsq : #Ak1 ^ 2 ≤ M * B * #Ak :=
          (sq #Ak1).symm ▸ (Nat.mul_le_mul hSmall hk_ratio).trans_eq (by ring)
        refine ⟨show #(case1Candidates A Sk Δ tNext ∪ (Ak1 ×ˢ Ak1) ∪ decRem.directPairs) ≤
            (#A * #Sk * tNext + decRem.case1Budget) + (#Ak1 ^ 2 + decRem.case21Budget) by omega,
          hc1_tot, ?_, by simpa only [List.length_map] using hlen_r.trans (hle_A B)⟩
        exact show #Ak1 ^ 2 + decRem.case21Budget ≤ M * B * #A + s ^ 2 by linarith [hadd (M * B)]
      · rw [modeledDecomp_of_ge_of_gt M htLow hR hs hn ht0 hA hge (Nat.lt_of_not_ge hSmall)]
        have hcard_u := card_union_le (case1Candidates A Sk Δ tNext) decRem.directPairs
        have hk_ratio' : #Ak1 ≤ B * #Ak := hk_ratio
        exact ⟨show #(case1Candidates A Sk Δ tNext ∪ decRem.directPairs) ≤
            (#A * #Sk * tNext + decRem.case1Budget) + decRem.case21Budget by omega,
          hc1_tot, hc21_r.trans (Nat.add_le_add_right (hle_A (M * B)) _),
          by simpa only [List.length_cons, List.length_map, Nat.succ_mul] using
            show decRem.instances.length * M + M ≤ B * #A by linarith [hadd B]⟩

/-- **Scale-separation specification for `modeledDecomp`** (a step of [FischerPolakSchmidt2026],
Lemma 4.3, pp. 20–22; set-based combinatorial decomposition, no comparison-addition runtime is
proved): for any `A : Finset ℝ` with `#A ≤ n` and geometric scale parameters
`(tLow, R, L, B, M, s)` satisfying `n ≤ B ^ L` and `tLow * R ^ L ≤ s`, the concrete procedure
`dec := modeledDecomp M htLow hR hs hn ht0 A hA` covers every 3SUM triple per-triple, satisfies
exact `HasFinsetThreeSum` equivalence, and obeys all four Lemma 4.3 work and instance-count
bounds. -/
theorem modeledDecomp_spec {n tLow R L B s : ℕ} (M : ℕ)
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) :
    let dec := modeledDecomp M htLow hR hs hn ht0 A hA
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
      CoversTriple dec.directPairs a b c ∨
      ∃ inst ∈ dec.instances, a ∈ inst.subset ∧ b ∈ inst.subset ∧ c ∈ inst.subset) ∧
    (HasFinsetThreeSum A ↔
      (∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      (∃ inst ∈ dec.instances, HasFinsetThreeSum inst.subset)) ∧
    #dec.directPairs ≤ dec.case1Budget + dec.case21Budget ∧
    R * dec.case1Budget ≤ 5 * n * #A ∧
    dec.case21Budget ≤ M * B * #A + s ^ 2 ∧
    dec.instances.length * M ≤ B * #A :=
  ⟨modeledDecomp_cover M htLow hR hs hn ht0 hA,
    modeledDecomp_threeSum_iff M htLow hR hs hn ht0 hA,
    modeledDecomp_bounds M htLow hR hs hn ht0 hA⟩

/-! ### Inline Non-Vacuity & Boundary Witnesses -/

private theorem denseCoverSet_one_eq_self {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    denseCoverSet A Δ 1 = A := by
  classical
  refine Finset.Subset.antisymm (denseCoverSet_subset A Δ 1) fun a ha => ?_
  refine densePts_subset_denseCoverSet hΔ 1 (mem_filter.mpr ⟨ha, ?_⟩)
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, by simpa only [sub_self, abs_zero] using hΔ⟩⟩

/-- Positive witness (`#A ≥ s`, Case 2.2 with `#Ak1 > M`): on `A = {-1, 0, 1}` with `s = 2`,
`M = 1`, `modeledDecomp` emits a nonempty modeled subinstance containing the 3SUM triple
`(-1, 0, 1)` with modeling map `greedyModelPhi` and threshold `2 * minWidthWindow A 2`. -/
private example :
    let A : Finset ℝ := {-1, 0, 1}
    have hA : #A ≤ 3 := by
      have hcard : #A = 3 := by
        rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num),
          card_singleton]
      omega
    let dec := modeledDecomp (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 1
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) A hA
    dec.instances ≠ [] ∧
    ∃ inst ∈ dec.instances, HasFinsetThreeSum inst.subset ∧
      inst.modeling.phi = greedyModelPhi A (minWidthWindow A 2) ∧
      inst.modeling.delta = 2 * minWidthWindow A 2 := by
  classical
  intro A hA dec
  have hcard : #A = 3 := by
    rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num), card_singleton]
  have hge : 2 ≤ #A := by omega
  have hΔ : 0 ≤ minWidthWindow A 2 := (minWidthWindow_spec le_rfl hge).1.le
  have hk0 : goodScaleLevel A (minWidthWindow A 2) 1 1 1 3 = 0 := by
    have := (goodScaleLevel_spec (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
      le_rfl le_rfl (by norm_num) (by norm_num) hA hge).1
    omega
  have hAk1 : denseCoverSet A (minWidthWindow A 2) (1 * 1 ^ (1 - (0 + 1))) = A := by
    simpa only [one_pow, mul_one] using denseCoverSet_one_eq_self (A := A) hΔ
  have hLarge : 1 < #(denseCoverSet A (minWidthWindow A 2)
      (1 * 1 ^ (1 - (goodScaleLevel A (minWidthWindow A 2) 1 1 1 3 + 1)))) := by
    rw [hk0, hAk1, hcard]; omega
  have hdec := modeledDecomp_of_ge_of_gt (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
    1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hA hge hLarge
  dsimp only [dec]
  rw [hdec]
  refine ⟨List.cons_ne_nil _ _, ⟨_, List.mem_cons_self, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [hk0, hAk1]
    exact ⟨-1, by simp [A], 0, by simp [A], 1, by simp [A], by norm_num⟩
  · dsimp only
    rw [greedyModeling_phi, hk0, hAk1]
  · dsimp only
    rw [greedyModeling_delta]

/-- Positive witness (`#A ≥ s`, Case 2.1 with `#Ak1 ≤ M`): on `A = {-1, 0, 1}` with `s = 2`,
`M = 3`, `modeledDecomp` covers `(-1, 0, 1)` directly via `dec.directPairs`. -/
private example :
    let A : Finset ℝ := {-1, 0, 1}
    have hA : #A ≤ 3 := by
      have hcard : #A = 3 := by
        rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num),
          card_singleton]
      omega
    let dec := modeledDecomp (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 3
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) A hA
    CoversTriple dec.directPairs (-1) 0 1 ∧ dec.instances = [] := by
  classical
  intro A hA dec
  have hcard : #A = 3 := by
    rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num), card_singleton]
  have hge : 2 ≤ #A := by omega
  have hΔ : 0 ≤ minWidthWindow A 2 := (minWidthWindow_spec le_rfl hge).1.le
  have hk0 : goodScaleLevel A (minWidthWindow A 2) 1 1 1 3 = 0 := by
    have := (goodScaleLevel_spec (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
      le_rfl le_rfl (by norm_num) (by norm_num) hA hge).1
    omega
  have hAk : denseCoverSet A (minWidthWindow A 2) (1 * 1 ^ (1 - 0)) = A := by
    simpa only [one_pow, mul_one] using denseCoverSet_one_eq_self (A := A) hΔ
  have hAk1 : denseCoverSet A (minWidthWindow A 2) (1 * 1 ^ (1 - (0 + 1))) = A := by
    simpa only [one_pow, mul_one] using denseCoverSet_one_eq_self (A := A) hΔ
  have hSmall : #(denseCoverSet A (minWidthWindow A 2)
      (1 * 1 ^ (1 - (goodScaleLevel A (minWidthWindow A 2) 1 1 1 3 + 1)))) ≤ 3 := by
    rw [hk0, hAk1, hcard]
  have hdec := modeledDecomp_of_ge_of_le (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
    3 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hA hge hSmall
  have hspec := modeledDecomp_spec (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
    3 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hA
  have hnil : dec.instances = [] := by
    dsimp only [dec]
    rw [hdec]
    dsimp only
    have hsdiff : A \ denseCoverSet A (minWidthWindow A 2)
        (1 * 1 ^ (1 - goodScaleLevel A (minWidthWindow A 2) 1 1 1 3)) = ∅ := by
      rw [hk0, hAk, sdiff_self, bot_eq_empty]
    have hrem : (modeledDecomp (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 3
        le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
        (A \ denseCoverSet A (minWidthWindow A 2)
          (1 * 1 ^ (1 - goodScaleLevel A (minWidthWindow A 2) 1 1 1 3)))
        ((card_le_card sdiff_subset).trans hA)).instances = [] := by
      rw [modeledDecomp_of_lt (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 3
        le_rfl le_rfl le_rfl (by norm_num) (by norm_num) _
        (by rw [hsdiff, card_empty]; omega)]
    rw [hrem, List.map_nil]
  refine ⟨?_, hnil⟩
  rcases hspec.1 (-1) (by simp [A]) 0 (by simp [A]) 1 (by simp [A]) (by norm_num) with
    hcov | ⟨_, hmem, _⟩
  · exact hcov
  · rw [hnil] at hmem; cases hmem

/-- Negative witness (`#A ≥ s`, `¬HasFinsetThreeSum A`): on `A = {1, 2, 4}`, `modeledDecomp_spec`
rules out both direct-pair completions and subinstance 3SUM triples. -/
private example :
    let A : Finset ℝ := {1, 2, 4}
    have hA : #A ≤ 3 := by
      have hcard : #A = 3 := by
        rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num),
          card_singleton]
      omega
    let dec := modeledDecomp (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2) 1
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) A hA
    ¬HasFinsetThreeSum A ∧
    ¬((∃ p ∈ dec.directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
      (∃ inst ∈ dec.instances, HasFinsetThreeSum inst.subset)) := by
  intro A hA dec
  have hno : ¬HasFinsetThreeSum A := by
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    simp only [A, mem_insert, mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> norm_num at hsum
  have hiff := (modeledDecomp_spec (n := 3) (tLow := 1) (R := 1) (L := 1) (B := 3) (s := 2)
    1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hA).2.1
  exact ⟨hno, mt hiff.mpr hno⟩

end Cslib.Algorithms.ThreeSum.RealToInt
