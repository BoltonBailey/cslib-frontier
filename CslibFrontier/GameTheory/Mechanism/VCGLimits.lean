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
  split_ifs <;> linarith

/-- Normalized valuation: receiving no items (`fun _ => none`) gives value `0` whenever the desired
bundle `S` is nonempty. -/
theorem singleMindedVal_none {ι : Type*} [DecidableEq ι] (i : ι) {S : Finset (Fin 2)}
    (hS : S.Nonempty) (val : ℝ) :
    singleMindedVal i S val (fun _ => none) = 0 := by
  obtain ⟨k, hk⟩ := hS
  exact ite_eq_right fun h => by simpa using h k hk

/-- Free-disposal monotonicity: assigning bidder `i` a superset of its items never lowers its
value. -/
theorem singleMindedVal_mono {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (Fin 2))
    {val : ℝ} (hval : 0 ≤ val) {ω ω' : Fin 2 → Option ι}
    (hsub : ∀ k, ω k = some i → ω' k = some i) :
    singleMindedVal i S val ω ≤ singleMindedVal i S val ω' := by
  unfold singleMindedVal
  split_ifs <;> first | exact le_rfl | exact hval | grind

private theorem clarkePivot_eq_of_le_of_exists {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {i : ι} {b : ι → Ω → ℝ} {c : ℝ}
    (hle : ∀ ω : Ω, ∑ j ∈ Finset.univ.erase i, b j ω ≤ c)
    (hex : ∃ ω : Ω, ∑ j ∈ Finset.univ.erase i, b j ω = c) :
    clarkePivot i b = c := by
  obtain ⟨ω₀, hω₀⟩ := hex
  exact le_antisymm (Finset.sup'_le _ _ fun ω _ => hle ω)
    (Finset.le_sup'_of_le (fun ω => ∑ j ∈ Finset.univ.erase i, b j ω) (Finset.mem_univ ω₀)
      (le_of_eq hω₀.symm))

/-! ### Three-bidder two-item family -/

/-- Three-bidder, two-item combinatorial valuation family: bidder `0` wants the bundle `{0, 1}` for
`v₀`, bidder `1` wants item `0` for `v₁`, and bidder `2` wants item `1` for `v₂`. -/
@[expose] def twoItemVal3 (v₀ v₁ v₂ : ℝ) : Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ
  | 0 => singleMindedVal 0 Finset.univ v₀
  | 1 => singleMindedVal 1 {0} v₁
  | 2 => singleMindedVal 2 {1} v₂

private def splitAlloc : Fin 2 → Option (Fin 3) := fun k => if k = 0 then some 1 else some 2

private theorem clarkePivot_twoItemVal3 {v₀ v₁ v₂ : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) :
    clarkePivot 0 (twoItemVal3 v₀ v₁ v₂) = v₁ + v₂ ∧
    clarkePivot 1 (twoItemVal3 v₀ v₁ v₂) = max v₀ v₂ ∧
    clarkePivot 2 (twoItemVal3 v₀ v₁ v₂) = max v₀ v₁ := by
  refine ⟨clarkePivot_eq_of_le_of_exists (fun ω => ?_) ⟨splitAlloc, ?_⟩,
    clarkePivot_eq_of_le_of_exists (fun ω => ?_) ?_,
    clarkePivot_eq_of_le_of_exists (fun ω => ?_) ?_⟩
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three, twoItemVal3,
      singleMindedVal, Finset.mem_univ, Finset.mem_singleton, forall_const, forall_eq,
      Fin.forall_fin_two]
    split_ifs <;> linarith
  · simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, twoItemVal3, singleMindedVal, splitAlloc,
      Fin.forall_fin_two]
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three, twoItemVal3,
      singleMindedVal, Finset.mem_univ, Finset.mem_singleton, forall_const, forall_eq,
      Fin.forall_fin_two]
    split_ifs <;> grind
  · rcases le_total v₂ v₀ with h | h
    · exact ⟨fun _ => some 0, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, twoItemVal3,
        singleMindedVal, max_eq_left h]⟩
    · exact ⟨fun _ => some 2, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, twoItemVal3,
        singleMindedVal, max_eq_right h]⟩
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three, twoItemVal3,
      singleMindedVal, Finset.mem_univ, Finset.mem_singleton, forall_const, forall_eq,
      Fin.forall_fin_two]
    split_ifs <;> grind
  · rcases le_total v₁ v₀ with h | h
    · exact ⟨fun _ => some 0, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, twoItemVal3,
        singleMindedVal, max_eq_left h]⟩
    · exact ⟨fun _ => some 1, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, twoItemVal3,
        singleMindedVal, max_eq_right h]⟩

/-- When all three bidders in `twoItemVal3 c c c` have the same positive valuation `c > 0`, every
welfare-maximizing VCG mechanism assigns item `0` to bidder `1`, assigns item `1` to bidder `2`,
and charges every bidder `0`. -/
private theorem vcg_twoItemVal3_diag
    {f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)}
    (hf : IsWelfareMaximizing f) {c : ℝ} (hc : 0 < c) :
    f (twoItemVal3 c c c) 0 = some 1 ∧ f (twoItemVal3 c c c) 1 = some 2 ∧
      ∀ i : Fin 3, (vcg f).payment (twoItemVal3 c c c) i = 0 := by
  have hge := hf (twoItemVal3 c c c) splitAlloc
  simp only [welfare, Fin.sum_univ_three, twoItemVal3, singleMindedVal, Finset.mem_univ,
    Finset.mem_singleton, forall_const, forall_eq, Fin.forall_fin_two, splitAlloc,
    ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Option.some.injEq] at hge
  have ⟨hω0, hω1⟩ : f (twoItemVal3 c c c) 0 = some 1 ∧ f (twoItemVal3 c c c) 1 = some 2 := by
    split_ifs at hge <;> grind
  obtain ⟨hp0, hp1, hp2⟩ := clarkePivot_twoItemVal3 (v₀ := c) (v₁ := c) (v₂ := c) hc.le hc.le hc.le
  refine ⟨hω0, hω1, fun i => ?_⟩
  fin_cases i <;>
    simp [vcg, groves, Finset.sum_erase_eq_sub, Fin.sum_univ_three, hp0, hp1, hp2, twoItemVal3,
      singleMindedVal, Fin.forall_fin_two, hω0, hω1]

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
  · change singleMindedVal (0 : Fin 2).castSucc Finset.univ 2 (fun k => (ω k).map Fin.castSucc) = _
    simp [revMonoVal2, singleMindedVal]
  · change singleMindedVal (1 : Fin 2).castSucc {0} 2 (fun k => (ω k).map Fin.castSucc) = _
    simp [revMonoVal2, singleMindedVal]

/-- **Two-bidder VCG revenue is `2`**: for every welfare-maximizing outcome rule `f₂`, the VCG
mechanism on `revMonoVal2` collects total revenue `2` (independent of tie-breaking). -/
theorem vcg_revenue_revMonoVal2
    {f₂ : (Fin 2 → (Fin 2 → Option (Fin 2)) → ℝ) → Fin 2 → Option (Fin 2)}
    (hf₂ : IsWelfareMaximizing f₂) :
    ∑ i : Fin 2, (vcg f₂).payment revMonoVal2 i = 2 := by
  have hp : ∀ i : Fin 2, clarkePivot i revMonoVal2 = 2 := fun i => by
    fin_cases i <;> refine clarkePivot_eq_of_le_of_exists (fun ω => ?_) ?_
    · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two, revMonoVal2,
        singleMindedVal, Finset.mem_singleton, forall_eq]
      split_ifs <;> norm_num
    · exact ⟨fun _ => some 1, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two, revMonoVal2,
        singleMindedVal]⟩
    · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two, revMonoVal2,
        singleMindedVal, Finset.mem_univ, forall_const]
      split_ifs <;> norm_num
    · exact ⟨fun _ => some 0, by simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two, revMonoVal2,
        singleMindedVal]⟩
  have hge := hf₂ revMonoVal2 (fun _ => some 0)
  simp only [welfare, Fin.sum_univ_two, revMonoVal2, singleMindedVal, Finset.mem_univ,
    Finset.mem_singleton, forall_const, forall_eq, Fin.forall_fin_two] at hge
  simp only [Fin.sum_univ_two, vcg, groves, Finset.sum_erase_eq_sub (Finset.mem_univ _), hp,
    revMonoVal2, singleMindedVal, Finset.mem_univ, Finset.mem_singleton, forall_const,
    forall_eq, Fin.forall_fin_two]
  split_ifs at hge ⊢ <;> grind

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
  have hge := hf collusionTrueVal (fun _ => some 0)
  simp only [welfare, Fin.sum_univ_three, collusionTrueVal, twoItemVal3, singleMindedVal,
    Finset.mem_univ, Finset.mem_singleton, forall_const, forall_eq, Fin.forall_fin_two] at hge
  have ⟨hω0, hω1⟩ : f (twoItemVal3 3 1 1) 0 = some 0 ∧ f (twoItemVal3 3 1 1) 1 = some 0 := by
    split_ifs at hge <;> grind
  obtain ⟨hp0, hp1, hp2⟩ := clarkePivot_twoItemVal3 (v₀ := 3) (v₁ := 1) (v₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [utility, vcg, groves, Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    collusionTrueVal, hp0, hp1, hp2, twoItemVal3, singleMindedVal, Finset.mem_univ,
    Finset.mem_singleton, forall_const, forall_eq, Fin.forall_fin_two, hω0, hω1]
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
  · rw [utility, collusionReport, hpay 1]
    simp [vcg, groves, collusionTrueVal, twoItemVal3, singleMindedVal, hω0]
  · rw [utility, collusionReport, hpay 2]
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
