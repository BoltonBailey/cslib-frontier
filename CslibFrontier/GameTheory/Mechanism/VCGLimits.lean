/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.VCG
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-parameter limits of the VCG mechanism

Although the Vickrey–Clarke–Groves (VCG) mechanism is dominant-strategy incentive compatible,
individually rational, welfare-maximizing, and free of positive transfers
(`CslibFrontier.GameTheory.Mechanism.VCG`), on multi-parameter combinatorial domains it suffers
from severe revenue and coalition pathologies (see [Nisan2007], Chapter 9, discussion of VCG
limitations; the classic two-item combinatorial counterexamples are due to Ausubel and Milgrom,
whose exact section locators are not verified against a primary PDF here).

We formalize two canonical pathologies on two indivisible items (`Fin 2`), where an outcome is an
item-to-bidder assignment `ω : Fin 2 → Option ι` (assigning each item to at most one bidder) and
every bidder has a nonnegative, normalized (`none ↦ 0`), free-disposal monotone single-minded
valuation (`singleMindedVal`):

1. **Failure of revenue monotonicity** (`vcg_not_revenue_monotone`):
   * With two bidders (`revMonoVal2`)—bidder `0` wanting both items `{0, 1}` for `2` and bidder `1`
     wanting item `0` for `2`—**every** welfare-maximizing VCG mechanism earns total revenue `2`
     (`vcg_revenue_revMonoVal2`).
   * Adding a third bidder (`revMonoVal3 = twoItemVal3 2 2 2`) wanting item `1` for `2` (leaving
     the valuations of bidders `0` and `1` unchanged, `revMonoVal3_castSucc`) drops total VCG
     revenue to `0` for **every** welfare-maximizing VCG mechanism (`vcg_revenue_revMonoVal3`).
2. **Vulnerability to bidder collusion** (`vcg_vulnerable_to_collusion`):
   * With three bidders (`collusionTrueVal = twoItemVal3 3 1 1`)—bidder `0` wanting `{0, 1}` for
     `3`, bidder `1` wanting `{0}` for `1`, and bidder `2` wanting `{1}` for `1`—truthful
     reporting awards both items to bidder `0` at price `2`, leaving bidders `1` and `2` with
     utility `0` and seller revenue `2`.
   * If losing bidders `1` and `2` jointly overbid `3` on `{0}` and `{1}` respectively while
     bidder `0` stays truthful (`collusionReport = twoItemVal3 3 3 3`), **every**
     welfare-maximizing VCG mechanism awards `{0}` to bidder `1` and `{1}` to bidder `2` at price
     `0` each: both colluding bidders strictly increase their true utility from `0` to `1` (with no
     side transfers needed) while seller revenue drops from `2` to `0`.

Both results hold universally over all welfare-maximizing outcome rules `f` (independent of
tie-breaking).

## Main definitions

* `Mechanism.singleMindedVal`: single-minded combinatorial valuation on two-item assignments
  `Fin 2 → Option ι`.
* `Mechanism.twoItemVal3`: three-bidder, two-item valuation family where bidder `0` wants `{0, 1}`
  for `v₀`, bidder `1` wants `{0}` for `v₁`, and bidder `2` wants `{1}` for `v₂`.
* `Mechanism.revMonoVal2`, `Mechanism.revMonoVal3`: two- and three-bidder valuation profiles
  witnessing the failure of VCG revenue monotonicity.
* `Mechanism.collusionTrueVal`, `Mechanism.collusionReport`: truthful and collusive three-bidder
  valuation profiles witnessing VCG vulnerability to bidder collusion.

## Main results

* `Mechanism.singleMindedVal_nonneg`, `Mechanism.singleMindedVal_none`,
  `Mechanism.singleMindedVal_mono`: every `singleMindedVal` with nonnegative value and nonempty
  desired bundle is nonnegative, normalized, and monotone (free disposal).
* `Mechanism.vcg_revenue_revMonoVal2`, `Mechanism.vcg_revenue_revMonoVal3`,
  `Mechanism.vcg_not_revenue_monotone`: adding a bidder with a nonnegative monotone valuation
  strictly decreases VCG revenue from `2` to `0` for every welfare-maximizing outcome rule.
* `Mechanism.vcg_collusion_truthful`, `Mechanism.vcg_collusion_report`,
  `Mechanism.vcg_vulnerable_to_collusion`: two losing bidders jointly misreporting strictly
  increase both of their true utilities (from `0` to `1`) and strictly decrease seller revenue
  (from `2` to `0`) for every welfare-maximizing outcome rule.

## References

* [N. Nisan, *Introduction to mechanism design (for computer scientists)*][Nisan2007]
-/

public section

namespace Cslib.GameTheory.Mechanism

/-! ### Single-minded valuations on two-item assignments -/

/-- A single-minded valuation on two-item assignments `ω : Fin 2 → Option ι`: bidder `i` obtains
value `val` if it receives every item in `S` (`∀ k ∈ S, ω k = some i`), and `0` otherwise. -/
@[expose] def singleMindedVal {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (Fin 2))
    (val : ℝ) (ω : Fin 2 → Option ι) : ℝ :=
  if ∀ k ∈ S, ω k = some i then val else 0

theorem singleMindedVal_nonneg {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (Fin 2))
    {val : ℝ} (hval : 0 ≤ val) (ω : Fin 2 → Option ι) :
    0 ≤ singleMindedVal i S val ω := by
  unfold singleMindedVal
  split_ifs
  · exact hval
  · exact le_rfl

/-- Normalized valuation: receiving no items (`fun _ => none`) gives value `0` whenever the desired
bundle `S` is nonempty. -/
theorem singleMindedVal_none {ι : Type*} [DecidableEq ι] (i : ι) {S : Finset (Fin 2)}
    (hS : S.Nonempty) (val : ℝ) :
    singleMindedVal i S val (fun _ => none) = 0 := by
  obtain ⟨k, hk⟩ := hS
  unfold singleMindedVal
  rw [ite_eq_right]
  intro h
  have := h k hk
  simp at this

/-- Free-disposal monotonicity: assigning bidder `i` a superset of its items never lowers its
value. -/
theorem singleMindedVal_mono {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (Fin 2))
    {val : ℝ} (hval : 0 ≤ val) {ω ω' : Fin 2 → Option ι}
    (hsub : ∀ k, ω k = some i → ω' k = some i) :
    singleMindedVal i S val ω ≤ singleMindedVal i S val ω' := by
  unfold singleMindedVal
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun k hk => hsub k (h1 k hk)) h2
  · exact hval
  · exact le_rfl

private theorem singleMindedVal_le {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (Fin 2))
    {val : ℝ} (hval : 0 ≤ val) (ω : Fin 2 → Option ι) :
    singleMindedVal i S val ω ≤ val := by
  unfold singleMindedVal
  split_ifs
  · exact le_rfl
  · exact hval

private theorem clarkePivot_eq_of_le_of_exists {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {i : ι} {b : ι → Ω → ℝ} {c : ℝ}
    (hle : ∀ ω : Ω, ∑ j ∈ Finset.univ.erase i, b j ω ≤ c)
    (hex : ∃ ω : Ω, ∑ j ∈ Finset.univ.erase i, b j ω = c) :
    clarkePivot i b = c := by
  obtain ⟨ω₀, hω₀⟩ := hex
  exact le_antisymm (Finset.sup'_le _ _ fun ω _ => hle ω)
    (Finset.le_sup'_of_le (fun ω => ∑ j ∈ Finset.univ.erase i, b j ω) (Finset.mem_univ ω₀)
      (le_of_eq hω₀.symm))

private theorem sum_erase_fin2_0 (g : Fin 2 → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, g j = g 1 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [h, Finset.sum_singleton]

private theorem sum_erase_fin2_1 (g : Fin 2 → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, g j = g 0 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h, Finset.sum_singleton]

private theorem sum_erase_fin3_0 (g : Fin 3 → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, g j = g 1 + g 2 := by
  have h : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [h, Finset.sum_pair (by decide)]

private theorem sum_erase_fin3_1 (g : Fin 3 → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 1, g j = g 0 + g 2 := by
  have h : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [h, Finset.sum_pair (by decide)]

private theorem sum_erase_fin3_2 (g : Fin 3 → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 2, g j = g 0 + g 1 := by
  have h : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-! ### Three-bidder two-item family -/

/-- Three-bidder, two-item combinatorial valuation family: bidder `0` wants the bundle `{0, 1}` for
`v₀`, bidder `1` wants item `0` for `v₁`, and bidder `2` wants item `1` for `v₂`. -/
@[expose] def twoItemVal3 (v₀ v₁ v₂ : ℝ) : Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ
  | 0 => singleMindedVal 0 Finset.univ v₀
  | 1 => singleMindedVal 1 {0} v₁
  | 2 => singleMindedVal 2 {1} v₂

private def splitAlloc : Fin 2 → Option (Fin 3) := fun k => if k = 0 then some 1 else some 2

private theorem clarkePivot_twoItemVal3_0 {v₀ v₁ v₂ : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) :
    clarkePivot 0 (twoItemVal3 v₀ v₁ v₂) = v₁ + v₂ :=
  clarkePivot_eq_of_le_of_exists
    (fun ω => by
      rw [sum_erase_fin3_0]
      exact add_le_add (singleMindedVal_le (1 : Fin 3) {0} h₁ ω)
        (singleMindedVal_le (2 : Fin 3) {1} h₂ ω))
    ⟨splitAlloc, by
      rw [sum_erase_fin3_0]
      simp [twoItemVal3, singleMindedVal, splitAlloc]⟩

private theorem clarkePivot_twoItemVal3_1 {v₀ v₁ v₂ : ℝ} (h₀ : 0 ≤ v₀) :
    clarkePivot 1 (twoItemVal3 v₀ v₁ v₂) = max v₀ v₂ :=
  clarkePivot_eq_of_le_of_exists
    (fun ω => by
      rw [sum_erase_fin3_1]
      simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const,
        Finset.mem_singleton, forall_eq]
      split_ifs with ha hb
      · exact absurd (Option.some.inj ((ha 1).symm.trans hb)) (by decide)
      · rw [add_zero]; exact le_max_left _ _
      · rw [zero_add]; exact le_max_right _ _
      · rw [add_zero]; exact h₀.trans (le_max_left _ _))
    (by
      rcases le_total v₂ v₀ with h | h
      · refine ⟨fun _ => some 0, ?_⟩
        rw [sum_erase_fin3_1, max_eq_left h]
        simp [twoItemVal3, singleMindedVal]
      · refine ⟨fun _ => some 2, ?_⟩
        rw [sum_erase_fin3_1, max_eq_right h]
        have h0 : twoItemVal3 v₀ v₁ v₂ 0 (fun _ => some 2) = 0 := by
          simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
          rw [ite_eq_right]
          intro hc
          exact absurd (Option.some.inj hc) (by decide)
        have h2 : twoItemVal3 v₀ v₁ v₂ 2 (fun _ => some 2) = v₂ := by
          simp [twoItemVal3, singleMindedVal]
        linarith)

private theorem clarkePivot_twoItemVal3_2 {v₀ v₁ v₂ : ℝ} (h₀ : 0 ≤ v₀) :
    clarkePivot 2 (twoItemVal3 v₀ v₁ v₂) = max v₀ v₁ :=
  clarkePivot_eq_of_le_of_exists
    (fun ω => by
      rw [sum_erase_fin3_2]
      simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const,
        Finset.mem_singleton, forall_eq]
      split_ifs with ha hb
      · exact absurd (Option.some.inj ((ha 0).symm.trans hb)) (by decide)
      · rw [add_zero]; exact le_max_left _ _
      · rw [zero_add]; exact le_max_right _ _
      · rw [add_zero]; exact h₀.trans (le_max_left _ _))
    (by
      rcases le_total v₁ v₀ with h | h
      · refine ⟨fun _ => some 0, ?_⟩
        rw [sum_erase_fin3_2, max_eq_left h]
        simp [twoItemVal3, singleMindedVal]
      · refine ⟨fun _ => some 1, ?_⟩
        rw [sum_erase_fin3_2, max_eq_right h]
        have h0 : twoItemVal3 v₀ v₁ v₂ 0 (fun _ => some 1) = 0 := by
          simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
          rw [ite_eq_right]
          intro hc
          exact absurd (Option.some.inj hc) (by decide)
        have h1 : twoItemVal3 v₀ v₁ v₂ 1 (fun _ => some 1) = v₁ := by
          simp [twoItemVal3, singleMindedVal]
        linarith)

/-- When `v₀ < v₁ + v₂` (with `0 ≤ v₀` and `0 < v₁, v₂`), every welfare-maximizing rule on
`twoItemVal3 v₀ v₁ v₂` assigns item `0` to bidder `1` and item `1` to bidder `2`. -/
private theorem twoItemVal3_outcome_of_lt
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) {v₀ v₁ v₂ : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (hlt : v₀ < v₁ + v₂) :
    f (twoItemVal3 v₀ v₁ v₂) 0 = some 1 ∧ f (twoItemVal3 v₀ v₁ v₂) 1 = some 2 := by
  set ω := f (twoItemVal3 v₀ v₁ v₂)
  have hge : v₁ + v₂ ≤ twoItemVal3 v₀ v₁ v₂ 0 ω + twoItemVal3 v₀ v₁ v₂ 1 ω +
      twoItemVal3 v₀ v₁ v₂ 2 ω := by
    have h := hf (twoItemVal3 v₀ v₁ v₂) splitAlloc
    simp only [welfare, Fin.sum_univ_three] at h
    have hv0 : twoItemVal3 v₀ v₁ v₂ 0 splitAlloc = 0 := by
      simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
      rw [ite_eq_right]
      intro hc
      have h0 := hc 0
      simp only [splitAlloc, ↓reduceIte] at h0
      exact absurd (Option.some.inj h0) (by decide)
    have hv1 : twoItemVal3 v₀ v₁ v₂ 1 splitAlloc = v₁ := by
      simp [twoItemVal3, singleMindedVal, splitAlloc]
    have hv2 : twoItemVal3 v₀ v₁ v₂ 2 splitAlloc = v₂ := by
      simp [twoItemVal3, singleMindedVal, splitAlloc]
    linarith
  have hv0 : twoItemVal3 v₀ v₁ v₂ 0 ω = 0 := by
    simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
    rw [ite_eq_right]
    intro ha
    have ha1 : twoItemVal3 v₀ v₁ v₂ 1 ω = 0 := by
      simp only [twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
      rw [ite_eq_right]
      intro hw
      exact absurd (Option.some.inj ((ha 0).symm.trans hw)) (by decide)
    have ha2 : twoItemVal3 v₀ v₁ v₂ 2 ω = 0 := by
      simp only [twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
      rw [ite_eq_right]
      intro hw
      exact absurd (Option.some.inj ((ha 1).symm.trans hw)) (by decide)
    have hle0 : twoItemVal3 v₀ v₁ v₂ 0 ω ≤ v₀ := singleMindedVal_le (0 : Fin 3) Finset.univ h₀ ω
    linarith
  have hle1 : twoItemVal3 v₀ v₁ v₂ 1 ω ≤ v₁ := singleMindedVal_le (1 : Fin 3) {0} h₁.le ω
  have hle2 : twoItemVal3 v₀ v₁ v₂ 2 ω ≤ v₂ := singleMindedVal_le (2 : Fin 3) {1} h₂.le ω
  have hv1 : twoItemVal3 v₀ v₁ v₂ 1 ω = v₁ := le_antisymm hle1 (by linarith)
  have hv2 : twoItemVal3 v₀ v₁ v₂ 2 ω = v₂ := le_antisymm hle2 (by linarith)
  refine ⟨?_, ?_⟩
  · by_contra hne
    have : twoItemVal3 v₀ v₁ v₂ 1 ω = 0 := by
      simp only [twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
      exact ite_eq_right hne
    linarith
  · by_contra hne
    have : twoItemVal3 v₀ v₁ v₂ 2 ω = 0 := by
      simp only [twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
      exact ite_eq_right hne
    linarith

/-- When `v₁ + v₂ < v₀` (with `0 ≤ v₁, v₂`), every welfare-maximizing rule on
`twoItemVal3 v₀ v₁ v₂` assigns both items to bidder `0`. -/
private theorem twoItemVal3_outcome_of_gt
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) {v₀ v₁ v₂ : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂)
    (hgt : v₁ + v₂ < v₀) :
    ∀ k : Fin 2, f (twoItemVal3 v₀ v₁ v₂) k = some 0 := by
  set ω := f (twoItemVal3 v₀ v₁ v₂)
  have hge : v₀ ≤ twoItemVal3 v₀ v₁ v₂ 0 ω + twoItemVal3 v₀ v₁ v₂ 1 ω +
      twoItemVal3 v₀ v₁ v₂ 2 ω := by
    have h := hf (twoItemVal3 v₀ v₁ v₂) (fun _ => some 0)
    simp only [welfare, Fin.sum_univ_three] at h
    have hv0 : twoItemVal3 v₀ v₁ v₂ 0 (fun _ => some 0) = v₀ := by
      simp [twoItemVal3, singleMindedVal]
    have hv1 : twoItemVal3 v₀ v₁ v₂ 1 (fun _ => some 0) = 0 := by
      simp [twoItemVal3, singleMindedVal]
    have hv2 : twoItemVal3 v₀ v₁ v₂ 2 (fun _ => some 0) = 0 := by
      simp [twoItemVal3, singleMindedVal]
    linarith
  by_contra hnot
  have hv0 : twoItemVal3 v₀ v₁ v₂ 0 ω = 0 := by
    simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
    exact ite_eq_right hnot
  have hle1 : twoItemVal3 v₀ v₁ v₂ 1 ω ≤ v₁ := singleMindedVal_le (1 : Fin 3) {0} h₁ ω
  have hle2 : twoItemVal3 v₀ v₁ v₂ 2 ω ≤ v₂ := singleMindedVal_le (2 : Fin 3) {1} h₂ ω
  linarith

/-- When all three bidders in `twoItemVal3 c c c` have the same positive valuation `c > 0`, every
welfare-maximizing VCG mechanism assigns item `0` to bidder `1`, assigns item `1` to bidder `2`,
and charges every bidder `0`. -/
private theorem vcg_twoItemVal3_diag
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) {c : ℝ} (hc : 0 < c) :
    f (twoItemVal3 c c c) 0 = some 1 ∧ f (twoItemVal3 c c c) 1 = some 2 ∧
      ∀ i : Fin 3, (vcg f).payment (twoItemVal3 c c c) i = 0 := by
  obtain ⟨hω0, hω1⟩ := twoItemVal3_outcome_of_lt hf hc.le hc hc (by linarith)
  have hp0 := clarkePivot_twoItemVal3_0 (v₀ := c) (v₁ := c) (v₂ := c) hc.le hc.le
  have hp1 := clarkePivot_twoItemVal3_1 (v₀ := c) (v₁ := c) (v₂ := c) hc.le
  have hp2 := clarkePivot_twoItemVal3_2 (v₀ := c) (v₁ := c) (v₂ := c) hc.le
  have hv0 : twoItemVal3 c c c 0 (f (twoItemVal3 c c c)) = 0 := by
    simp only [twoItemVal3, singleMindedVal, Finset.mem_univ, forall_const]
    rw [ite_eq_right]
    intro h
    exact absurd (Option.some.inj ((h 0).symm.trans hω0)) (by decide)
  have hv1 : twoItemVal3 c c c 1 (f (twoItemVal3 c c c)) = c := by
    simp [twoItemVal3, singleMindedVal, hω0]
  have hv2 : twoItemVal3 c c c 2 (f (twoItemVal3 c c c)) = c := by
    simp [twoItemVal3, singleMindedVal, hω1]
  refine ⟨hω0, hω1, fun i => ?_⟩
  match i with
  | 0 => simp only [vcg, groves, sum_erase_fin3_0, hp0, hv1, hv2]; linarith
  | 1 => simp only [vcg, groves, sum_erase_fin3_1, hp1, hv0, hv2, max_self]; linarith
  | 2 => simp only [vcg, groves, sum_erase_fin3_2, hp2, hv0, hv1, max_self]; linarith

/-! ### Failure of VCG revenue monotonicity -/

/-- Two-bidder, two-item combinatorial valuation profile: bidder `0` values the full bundle
`{0, 1}` at `2`, and bidder `1` values item `0` at `2`. -/
@[expose] def revMonoVal2 : Fin 2 → (Fin 2 → Option (Fin 2)) → ℝ
  | 0 => singleMindedVal 0 Finset.univ 2
  | 1 => singleMindedVal 1 {0} 2

/-- Three-bidder extension of `revMonoVal2`: bidders `0` and `1` keep the same valuations (`2` for
`{0, 1}` and `2` for `{0}`), and a new bidder `2` values item `1` at `2`. -/
@[expose] def revMonoVal3 : Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ :=
  twoItemVal3 2 2 2

/-- Bidders `0` and `1` have the exact same valuations in `revMonoVal2` and `revMonoVal3` when a
two-bidder assignment is embedded into three-bidder assignments via `Fin.castSucc`. -/
theorem revMonoVal3_castSucc (i : Fin 2) (ω : Fin 2 → Option (Fin 2)) :
    revMonoVal3 i.castSucc (fun k => (ω k).map Fin.castSucc) = revMonoVal2 i ω := by
  fin_cases i
  · change singleMindedVal (0 : Fin 3) Finset.univ 2 (fun k => (ω k).map Fin.castSucc) =
      singleMindedVal (0 : Fin 2) Finset.univ 2 ω
    simp only [singleMindedVal, Finset.mem_univ, forall_const]
    have hiff : (∀ k, (ω k).map Fin.castSucc = some 0) ↔ ∀ k, ω k = some 0 :=
      forall_congr' fun k => by cases ω k <;> simp [Fin.castSucc_eq_zero_iff]
    rw [if_congr hiff rfl rfl]
  · change singleMindedVal (1 : Fin 3) {0} 2 (fun k => (ω k).map Fin.castSucc) =
      singleMindedVal (1 : Fin 2) {0} 2 ω
    simp only [singleMindedVal, Finset.mem_singleton, forall_eq]
    have hiff : (ω 0).map Fin.castSucc = some 1 ↔ ω 0 = some 1 := by
      cases h : ω 0 with
      | none => simp
      | some a =>
        fin_cases a <;> simp [Fin.castSucc]
    rw [if_congr hiff rfl rfl]

/-- **Two-bidder VCG revenue is `2`**: for every welfare-maximizing outcome rule `f₂`, the VCG
mechanism on `revMonoVal2` collects total revenue `2` (independent of tie-breaking). -/
theorem vcg_revenue_revMonoVal2
    {f₂ : (Fin 2 → (Fin 2 → Option (Fin 2)) → ℝ) → Fin 2 → Option (Fin 2)}
    (hf₂ : IsWelfareMaximizing f₂) :
    ∑ i : Fin 2, (vcg f₂).payment revMonoVal2 i = 2 := by
  have hp0 : clarkePivot 0 revMonoVal2 = 2 :=
    clarkePivot_eq_of_le_of_exists
      (fun ω => by
        rw [sum_erase_fin2_0]
        exact singleMindedVal_le (1 : Fin 2) {0} (by norm_num) ω)
      ⟨fun _ => some 1, by
        rw [sum_erase_fin2_0]
        simp [revMonoVal2, singleMindedVal]⟩
  have hp1 : clarkePivot 1 revMonoVal2 = 2 :=
    clarkePivot_eq_of_le_of_exists
      (fun ω => by
        rw [sum_erase_fin2_1]
        exact singleMindedVal_le (0 : Fin 2) Finset.univ (by norm_num) ω)
      ⟨fun _ => some 0, by
        rw [sum_erase_fin2_1]
        simp [revMonoVal2, singleMindedVal]⟩
  set ω := f₂ revMonoVal2
  have hge : 2 ≤ revMonoVal2 0 ω + revMonoVal2 1 ω := by
    have h := hf₂ revMonoVal2 (fun _ => some 0)
    simp only [welfare, Fin.sum_univ_two] at h
    have h0 : revMonoVal2 0 (fun _ => some 0) = 2 := by simp [revMonoVal2, singleMindedVal]
    have h1 : revMonoVal2 1 (fun _ => some 0) = 0 := by simp [revMonoVal2, singleMindedVal]
    linarith
  have hle : revMonoVal2 0 ω + revMonoVal2 1 ω ≤ 2 := by
    simp only [revMonoVal2, singleMindedVal, Finset.mem_univ, forall_const,
      Finset.mem_singleton, forall_eq]
    split_ifs with h0 h1
    · exact absurd (Option.some.inj ((h0 0).symm.trans h1)) (by decide)
    · norm_num
    · norm_num
    · norm_num
  have hsum : revMonoVal2 0 ω + revMonoVal2 1 ω = 2 := le_antisymm hle hge
  rw [Fin.sum_univ_two]
  simp only [vcg, groves, sum_erase_fin2_0, sum_erase_fin2_1, hp0, hp1]
  linarith

/-- **Three-bidder VCG revenue drops to `0`**: for every welfare-maximizing outcome rule `f₃`,
adding bidder `2` in `revMonoVal3` causes every bidder to pay `0` in VCG. -/
theorem vcg_revenue_revMonoVal3
    {f₃ : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf₃ : IsWelfareMaximizing f₃) :
    ∑ i : Fin 3, (vcg f₃).payment revMonoVal3 i = 0 := by
  obtain ⟨_, _, hpay⟩ := vcg_twoItemVal3_diag hf₃ (by norm_num : (0 : ℝ) < 2)
  exact Finset.sum_eq_zero fun i _ => hpay i

/-- **Failure of VCG revenue monotonicity**: adding a third bidder with a nonnegative, normalized,
monotone single-minded valuation (`revMonoVal2` to `revMonoVal3`) strictly lowers VCG total revenue
(from `2` to `0`) for every pair of welfare-maximizing outcome rules. -/
theorem vcg_not_revenue_monotone
    {f₂ : (Fin 2 → (Fin 2 → Option (Fin 2)) → ℝ) → Fin 2 → Option (Fin 2)}
    {f₃ : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf₂ : IsWelfareMaximizing f₂) (hf₃ : IsWelfareMaximizing f₃) :
    ∑ i : Fin 3, (vcg f₃).payment revMonoVal3 i <
      ∑ i : Fin 2, (vcg f₂).payment revMonoVal2 i := by
  rw [vcg_revenue_revMonoVal3 hf₃, vcg_revenue_revMonoVal2 hf₂]
  norm_num

/-! ### Vulnerability of VCG to bidder collusion -/

/-- True valuation profile for the VCG collusion counterexample: bidder `0` values `{0, 1}` at `3`,
bidder `1` values `{0}` at `1`, and bidder `2` values `{1}` at `1`. -/
@[expose] def collusionTrueVal : Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ :=
  twoItemVal3 3 1 1

/-- Collusive report profile: bidder `0` reports truthfully
(`collusionReport 0 = collusionTrueVal 0`), while losing bidders `1` and `2` jointly overbid `3`
on `{0}` and `{1}` respectively. -/
@[expose] def collusionReport : Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ :=
  twoItemVal3 3 3 3

/-- Under truthful reporting `collusionTrueVal`, every welfare-maximizing VCG mechanism gives
bidders `1` and `2` utility `0` and earns total seller revenue `2`. -/
theorem vcg_collusion_truthful
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) :
    (vcg f).utility 1 (collusionTrueVal 1) collusionTrueVal = 0 ∧
      (vcg f).utility 2 (collusionTrueVal 2) collusionTrueVal = 0 ∧
      ∑ i : Fin 3, (vcg f).payment collusionTrueVal i = 2 := by
  have h0win := twoItemVal3_outcome_of_gt hf (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) + 1 < 3)
  have hp0 := clarkePivot_twoItemVal3_0 (v₀ := 3) (v₁ := 1) (v₂ := 1) (by norm_num) (by norm_num)
  have hp1 := clarkePivot_twoItemVal3_1 (v₀ := 3) (v₁ := 1) (v₂ := 1) (by norm_num)
  have hp2 := clarkePivot_twoItemVal3_2 (v₀ := 3) (v₁ := 1) (v₂ := 1) (by norm_num)
  have hv0 : collusionTrueVal 0 (f collusionTrueVal) = 3 := by
    simp [collusionTrueVal, twoItemVal3, singleMindedVal, h0win]
  have hv1 : collusionTrueVal 1 (f collusionTrueVal) = 0 := by
    simp only [collusionTrueVal, twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
    rw [ite_eq_right]
    intro h
    exact absurd (Option.some.inj ((h0win 0).symm.trans h)) (by decide)
  have hv2 : collusionTrueVal 2 (f collusionTrueVal) = 0 := by
    simp only [collusionTrueVal, twoItemVal3, singleMindedVal, Finset.mem_singleton, forall_eq]
    rw [ite_eq_right]
    intro h
    exact absurd (Option.some.inj ((h0win 1).symm.trans h)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [utility, vcg, groves, sum_erase_fin3_1, collusionTrueVal]
    rw [hp1]
    change collusionTrueVal 1 (f collusionTrueVal) -
        (max 3 1 - (collusionTrueVal 0 (f collusionTrueVal) +
          collusionTrueVal 2 (f collusionTrueVal))) = 0
    rw [hv0, hv1, hv2]
    norm_num
  · simp only [utility, vcg, groves, sum_erase_fin3_2, collusionTrueVal]
    rw [hp2]
    change collusionTrueVal 2 (f collusionTrueVal) -
        (max 3 1 - (collusionTrueVal 0 (f collusionTrueVal) +
          collusionTrueVal 1 (f collusionTrueVal))) = 0
    rw [hv0, hv1, hv2]
    norm_num
  · rw [Fin.sum_univ_three]
    simp only [vcg, groves, sum_erase_fin3_0, sum_erase_fin3_1, sum_erase_fin3_2, collusionTrueVal]
    rw [hp0, hp1, hp2]
    change (1 + 1 - (collusionTrueVal 1 (f collusionTrueVal) +
          collusionTrueVal 2 (f collusionTrueVal))) +
        (max 3 1 - (collusionTrueVal 0 (f collusionTrueVal) +
          collusionTrueVal 2 (f collusionTrueVal))) +
        (max 3 1 - (collusionTrueVal 0 (f collusionTrueVal) +
          collusionTrueVal 1 (f collusionTrueVal))) = 2
    rw [hv0, hv1, hv2]
    norm_num

/-- Under the collusive report profile `collusionReport`, every welfare-maximizing VCG mechanism
gives both colluding bidders `1` and `2` true utility `1` while total seller revenue drops to
`0`. -/
theorem vcg_collusion_report
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) :
    (vcg f).utility 1 (collusionTrueVal 1) collusionReport = 1 ∧
      (vcg f).utility 2 (collusionTrueVal 2) collusionReport = 1 ∧
      ∑ i : Fin 3, (vcg f).payment collusionReport i = 0 := by
  obtain ⟨hω0, hω1, hpay⟩ := vcg_twoItemVal3_diag hf (by norm_num : (0 : ℝ) < 3)
  refine ⟨?_, ?_, Finset.sum_eq_zero fun i _ => hpay i⟩
  · simp only [utility, collusionReport]
    rw [hpay 1, sub_zero]
    simp [vcg, groves, collusionTrueVal, twoItemVal3, singleMindedVal, hω0]
  · simp only [utility, collusionReport]
    rw [hpay 2, sub_zero]
    simp [vcg, groves, collusionTrueVal, twoItemVal3, singleMindedVal, hω1]

/-- **Vulnerability of VCG to bidder collusion**: for every welfare-maximizing outcome rule `f`,
the two losing bidders `1` and `2` in `collusionTrueVal` can jointly misreport (`collusionReport`,
leaving bidder `0`'s report unchanged) so that **both** strictly increase their true utilities
(`0 < 1`) and seller revenue strictly decreases (`0 < 2`). -/
theorem vcg_vulnerable_to_collusion
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) :
    collusionReport 0 = collusionTrueVal 0 ∧
      (vcg f).utility 1 (collusionTrueVal 1) collusionTrueVal <
        (vcg f).utility 1 (collusionTrueVal 1) collusionReport ∧
      (vcg f).utility 2 (collusionTrueVal 2) collusionTrueVal <
        (vcg f).utility 2 (collusionTrueVal 2) collusionReport ∧
      ∑ i : Fin 3, (vcg f).payment collusionReport i <
        ∑ i : Fin 3, (vcg f).payment collusionTrueVal i := by
  obtain ⟨ht1, ht2, htrev⟩ := vcg_collusion_truthful hf
  obtain ⟨hr1, hr2, hrrev⟩ := vcg_collusion_report hf
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> linarith

end Cslib.GameTheory.Mechanism
