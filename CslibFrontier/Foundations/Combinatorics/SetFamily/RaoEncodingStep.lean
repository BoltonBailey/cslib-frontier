/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` `C = 4` Rao Coding-Fragmentation Bound (`hit ≥ 4 / 5`)

Pure-`ℚ`, zero-`Real`, zero-`noncomputable` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the core rational `p`-biased product-measure API (`Cslib.SetFamily.*`) and the
sharpened `C = 4` Rao / Park–Pham coding-fragmentation probability bound for random-set hitting of
spread and fractionally spread families (after [Rao2020], [AlweissLovettWuZhang2021], and
[ParkPham2024]):

1. **Pure-`ℚ` `p`-biased product law & spreadness:** `upperClosure`, `ratBernWt`, `ratBernProb`,
   `IsRatSpread`, `IsRatFracSpread`, `HasRatFracCoverLe`, total probability `ratBernProb_univ`,
   upper-event monotonicity `ratBernProb_mono_p`, and `isRatFracSpread_of_isRatSpread`.
2. **Exact max-multiplicative `C = 4` coding step:** Taking per-round layer density
   `p₀ = (4 * q) / (1 + 4 * q)` makes `(1 - p₀) * q = (1 / 4) * p₀` hold identically for all
   `0 ≤ q`, while splitting `2 ^ X` into `upperClosure H` and its complement turns the round error
   from additive to multiplicative:
   `c ≤ (5 / 4) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H)`.
3. **Sharp `4 / 5 = 80%` hitting bound without casework tables:** Pascal symmetry gives
   `raoStepErr ℓ ≤ 1 / 4` uniformly in `ℓ`, yielding `rao_coverCost_le`, `rao_coverCost_le_min`,
   `rao_ratBernProb_ge_of_isRatFracSpread`, `rao_ratBernProb_ge_of_isRatSpread`, and `t`-round
   amplification `rao_spread_miss_prob_le` (`miss ≤ (1 / 5) ^ t` whenever
   `4 * t * (Nat.log 2 w + 1) ≤ α * κ`).

## Main definitions

* `Cslib.SetFamily.upperClosure`: upward closure of a finite set family on a finite ground type.
* `Cslib.SetFamily.ratBernWt`: exact `ℚ`-valued `p`-biased weight of a single subset `W ⊆ X`.
* `Cslib.SetFamily.ratBernProb`: exact `ℚ`-valued `p`-biased product probability on subsets of `X`.
* `Cslib.SetFamily.IsRatSpread`: division-free rational `κ`-spreadness.
* `Cslib.SetFamily.IsRatFracSpread`: fractional `q`-spreadness over `ℚ`.
* `Cslib.SetFamily.HasRatFracCoverLe`: rational fractional `q`-cover of bounded total weight.

## Main results

* `Cslib.SetFamily.ratBernProb_univ`: total-probability identity `ratBernProb p Finset.univ = 1`.
* `Cslib.SetFamily.ratBernProb_mono_p`: monotonicity of `ratBernProb p U` in `p` for upper events.
* `Cslib.SetFamily.rao_coverCost_le`: exact `C = 4` odds-ratio cover-cost threshold bound
  `c ≤ (5 / 4) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H)`.
* `Cslib.SetFamily.rao_coverCost_le_min`: clamped `min 1 (4 * (Nat.log 2 w + 1) * q)` corollary.
* `Cslib.SetFamily.rao_ratBernProb_ge_of_isRatFracSpread`: single-pass `C = 4` fractional spread
  lemma (`hit ≥ 4 / 5`).
* `Cslib.SetFamily.rao_ratBernProb_ge_of_isRatSpread`: exact `1 - (κ / (κ + 4)) ^ (log₂ w + 1)`
  hitting bound (`hit ≥ 4 / 5`) for `κ`-spread families.
* `Cslib.SetFamily.rao_spread_miss_prob_le`: `t`-round iterated amplification bound
  `1 - ratBernProb α (upperClosure F) ≤ (1 / 5) ^ t`.

## References

* [A. Rao, *Coding for Sunflowers*][Rao2020]
* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. Pure-`ℚ` `p`-Biased Product Law, Spreadness, and Fractional Covers -/

/-- Upward closure `{W : Finset X | ∃ S ∈ H, S ⊆ W}` on a finite ground type `X`. -/
@[expose] def upperClosure {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) : Finset (Finset X) :=
  Finset.univ.filter fun W => ∃ S ∈ H, S ⊆ W

/-- Exact `ℚ`-valued `p`-biased Bernoulli weight of a single subset `W ⊆ X`. -/
@[expose] def ratBernWt {X : Type*} [Fintype X] (p : ℚ) (W : Finset X) : ℚ :=
  p ^ W.card * (1 - p) ^ (Fintype.card X - W.card)

/-- Exact `ℚ`-valued `p`-biased Bernoulli product probability of `U ⊆ 2 ^ X`. -/
@[expose] def ratBernProb {X : Type*} [Fintype X] (p : ℚ) (U : Finset (Finset X)) : ℚ :=
  ∑ W ∈ U, p ^ W.card * (1 - p) ^ (Fintype.card X - W.card)

/-- Division-free rational `κ`-spreadness (after [AlweissLovettWuZhang2021], Def. 1.10;
[Rao2020]). -/
@[expose] def IsRatSpread {X : Type*} [DecidableEq X] (κ : ℚ) (F : Finset (Finset X)) : Prop :=
  ∀ T : Finset X, κ ^ T.card * ((F.filter (T ⊆ ·)).card : ℚ) ≤ (F.card : ℚ)

/-- Fractional `q`-spreadness over `ℚ` ([FrankstonKahnNarayananPark2021], Section 1). -/
@[expose] def IsRatFracSpread {X : Type*} [DecidableEq X] (q : ℚ)
    (H : Finset (Finset X)) : Prop :=
  ∃ ν : Finset X → ℚ, (∀ S ∈ H, 0 ≤ ν S) ∧ (∑ S ∈ H, ν S = 1) ∧
    ∀ T : Finset X, (∑ S ∈ H with T ⊆ S, ν S) ≤ q ^ T.card

/-- Rational fractional `q`-cover of `H` of total weight at most `c` ([Talagrand2010Small]). -/
@[expose] def HasRatFracCoverLe {X : Type*} [Fintype X] (q c : ℚ)
    (H : Finset (Finset X)) : Prop :=
  ∃ g : Finset X → ℚ, (∀ T, 0 ≤ g T) ∧ (∀ S ∈ H, 1 ≤ ∑ T ∈ S.powerset, g T) ∧
    (∑ T : Finset X, g T * q ^ T.card) ≤ c

private theorem ratBernWt_nonneg {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset X) : 0 ≤ ratBernWt p W :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

/-- Binomial expansion over `S.powerset` in `ℚ`. -/
theorem sum_powerset_pow_mul_pow {X : Type*} (S : Finset X) (a b : ℚ) :
    ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card - A.card) = (a + b) ^ S.card := by
  classical
  rw [← prod_const, Finset.prod_add]
  exact sum_congr rfl fun A hA => by
    rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 hA)]

/-- Total-probability identity for `ratBernProb`: the sum of weights over all subsets is `1`. -/
theorem ratBernProb_univ {X : Type*} [Fintype X] (p : ℚ) :
    ratBernProb p (Finset.univ : Finset (Finset X)) = 1 := by
  simpa only [ratBernProb, powerset_univ, card_univ, add_sub_cancel, one_pow] using
    sum_powerset_pow_mul_pow (Finset.univ : Finset X) p (1 - p)

private theorem ratBernProb_mono_set {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U V : Finset (Finset X)} (hUV : U ⊆ V) : ratBernProb p U ≤ ratBernProb p V :=
  sum_le_sum_of_subset_of_nonneg hUV fun W _ _ => ratBernWt_nonneg hp0 hp1 W

/-- Every event has `ratBernProb` at most `1` for `p ∈ [0, 1]`. -/
theorem ratBernProb_le_one {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Finset X)) : ratBernProb p U ≤ 1 :=
  (ratBernProb_mono_set hp0 hp1 (subset_univ U)).trans_eq (ratBernProb_univ p)

private theorem sum_ratBernWt_union {X : Type*} [Fintype X] [DecidableEq X] (p₁ p₂ : ℚ)
    (f : Finset X → ℚ) :
    ∑ W₁ : Finset X, ratBernWt p₁ W₁ * ∑ W₂ : Finset X, ratBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W : Finset X, ratBernWt (p₁ + p₂ - p₁ * p₂) W * f W := by
  let wt (S : Finset X) (p : ℚ) (W : Finset X) : ℚ := p ^ W.card * (1 - p) ^ (S.card - W.card)
  have hgen : ∀ (S : Finset X) (g : Finset X → ℚ),
      ∑ W₁ ∈ S.powerset, wt S p₁ W₁ * ∑ W₂ ∈ S.powerset, wt S p₂ W₂ * g (W₁ ∪ W₂) =
        ∑ W ∈ S.powerset, wt S (p₁ + p₂ - p₁ * p₂) W * g W := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g
      simp only [wt, powerset_empty, sum_singleton, card_empty, pow_zero, Nat.sub_zero, one_mul,
        empty_union]
    | @insert a S ha ih =>
      have hsplit (p : ℚ) (h : Finset X → ℚ) :
          ∑ W ∈ (insert a S).powerset, wt (insert a S) p W * h W =
            (1 - p) * ∑ W ∈ S.powerset, wt S p W * h W +
            p * ∑ W ∈ S.powerset, wt S p W * h (insert a W) := by
        have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) :=
          disjoint_left.2 fun W hW hIm => by
            obtain ⟨_, _, rfl⟩ := mem_image.1 hIm
            exact ha (mem_powerset.1 hW (mem_insert_self a _))
        have hinj : Set.InjOn (insert a : Finset X → Finset X) (S.powerset : Set (Finset X)) :=
          fun W₁ hW₁ W₂ hW₂ heq => by
            rw [← erase_insert (fun h => ha (mem_powerset.1 hW₁ h)),
              ← erase_insert (fun h => ha (mem_powerset.1 hW₂ h)), heq]
        rw [powerset_insert, sum_union hdisj, sum_image hinj, mul_sum, mul_sum]
        refine congrArg₂ (· + ·) (sum_congr rfl fun W hW => ?_) (sum_congr rfl fun W hW => ?_)
        · simp only [wt, card_insert_of_notMem ha, Nat.succ_sub (card_le_card (mem_powerset.1 hW)),
            pow_succ]
          ring
        · simp only [wt, card_insert_of_notMem ha,
            card_insert_of_notMem (fun h => ha (mem_powerset.1 hW h)), Nat.succ_sub_succ, pow_succ]
          ring
      intro g
      have hpull (c : ℚ) (h : Finset X → ℚ) :
          ∑ W ∈ S.powerset, wt S p₁ W * (c * h W) = c * ∑ W ∈ S.powerset, wt S p₁ W * h W := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      simp only [hsplit p₁, hsplit p₂, hsplit (p₁ + p₂ - p₁ * p₂), insert_union, union_insert,
        insert_idem, mul_add, sum_add_distrib, hpull, ih g, ih (fun W => g (insert a W))]
      ring
  simpa only [wt, powerset_univ, card_univ, ratBernWt] using hgen Finset.univ f

/-- Monotonicity of `ratBernProb p U` in `p ∈ [0, 1]` for any upward-closed event `U`. -/
theorem ratBernProb_mono_p {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p₁ p₂ : ℚ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    ratBernProb p₁ U ≤ ratBernProb p₂ U := by
  classical
  by_cases h1 : p₁ = 1
  · rw [h1, le_antisymm hp₂1 (h1 ▸ hp₁₂)]
  · have hden : 0 < 1 - p₁ := sub_pos.2 (lt_of_le_of_ne (hp₁₂.trans hp₂1) h1)
    set r : ℚ := (p₂ - p₁) / (1 - p₁)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hp₁₂) hden.le
    have hr1 : r ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcomb : p₁ + r - p₁ * r = p₂ := by
      simp only [r]
      field_simp [hden.ne']
      ring
    have hind (p : ℚ) : ratBernProb p U =
        ∑ W : Finset X, ratBernWt p W * if W ∈ U then (1 : ℚ) else 0 := by
      simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [hind p₁, hind p₂, ← hcomb, ← sum_ratBernWt_union p₁ r (fun W => if W ∈ U then 1 else 0)]
    refine sum_le_sum fun W₁ _ => mul_le_mul_of_nonneg_left ?_
      (ratBernWt_nonneg hp₁0 (hp₁₂.trans hp₂1) W₁)
    split_ifs with hW₁
    · have hmem : ∀ W₂ : Finset X, W₁ ∪ W₂ ∈ U := fun W₂ => hup W₁ _ hW₁ subset_union_left
      simpa only [hmem, ↓reduceIte, mul_one, ratBernProb, ratBernWt] using
        (ratBernProb_univ (X := X) r).ge
    · exact sum_nonneg fun W₂ _ =>
        mul_nonneg (ratBernWt_nonneg hr0 hr1 W₂) (by split_ifs <;> norm_num)

/-- `upperClosure H` is upward-closed under subset inclusion. -/
theorem upperClosure_upper {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) :
    ∀ W₁ W₂, W₁ ∈ upperClosure H → W₁ ⊆ W₂ → W₂ ∈ upperClosure H := by
  intro W₁ W₂ hW₁ hsub
  obtain ⟨S, hS, hSW₁⟩ := (mem_filter.1 hW₁).right
  exact mem_filter.2 ⟨mem_univ _, S, hS, hSW₁.trans hsub⟩

private theorem one_sub_pow_le_mul {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - (1 - p) ^ t ≤ (t : ℚ) * p
  | 0 => by simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | t + 1 => by
    have ih := one_sub_pow_le_mul hp0 hp1 t
    have hle1 : (1 - p) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem ratBernProb_union_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - ratBernProb (p + q - p * q) U ≤ (1 - ratBernProb p U) * (1 - ratBernProb q U) := by
  classical
  have hmiss (r : ℚ) : 1 - ratBernProb r U =
      ∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0 := by
    have hsplit : ratBernProb r U +
        (∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0) = 1 := by
      simpa only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_filter,
        filter_mem_eq_inter, univ_inter] using
        (sum_filter_add_sum_filter_not (univ : Finset (Finset X)) (· ∈ U) (ratBernWt r)).trans
          (ratBernProb_univ r)
    linarith
  rw [hmiss (p + q - p * q),
    ← sum_ratBernWt_union p q (fun W => if W ∉ U then (1 : ℚ) else 0),
    hmiss p, hmiss q, sum_mul]
  refine sum_le_sum fun W₁ _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hp0 hp1 W₁)
  rw [mul_sum]
  refine sum_le_sum fun W₂ _ => ?_
  by_cases h1 : W₁ ∈ U
  · simp only [h1, hup W₁ _ h1 subset_union_left, not_true_eq_false, ↓reduceIte, mul_zero,
      zero_mul, le_refl]
  · by_cases h2 : W₂ ∈ U
    · simp only [h1, h2, hup W₂ _ h2 subset_union_right, not_true_eq_false, not_false_eq_true,
        ↓reduceIte, mul_zero, le_refl]
    · simp only [h1, h2, not_false_eq_true, ↓reduceIte, one_mul, mul_one]
      split_ifs <;> linarith [ratBernWt_nonneg hq0 hq1 W₂]

private theorem ratBernProb_iter_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - ratBernProb (1 - (1 - p) ^ t) U ≤ (1 - ratBernProb p U) ^ t
  | 0 => by
    have h0 : 0 ≤ ratBernProb 0 U := sum_nonneg fun W _ => ratBernWt_nonneg le_rfl zero_le_one W
    simp only [pow_zero, sub_self]
    linarith
  | t + 1 => by
    set pt : ℚ := 1 - (1 - p) ^ t
    have hpt0 : 0 ≤ pt := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp1) (by linarith))
    have hpt1 : pt ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.2 hp1) t)
    have hcomb : p + pt - p * pt = 1 - (1 - p) ^ (t + 1) := by
      simp only [pt, pow_succ']
      ring
    calc 1 - ratBernProb (1 - (1 - p) ^ (t + 1)) U
      _ ≤ (1 - ratBernProb p U) * (1 - ratBernProb pt U) :=
          hcomb ▸ ratBernProb_union_miss_le hup hp0 hp1 hpt0 hpt1
      _ ≤ (1 - ratBernProb p U) * (1 - ratBernProb p U) ^ t :=
          mul_le_mul_of_nonneg_left (ratBernProb_iter_miss_le hup hp0 hp1 t)
            (sub_nonneg.2 (ratBernProb_le_one hp0 hp1 U))
      _ = (1 - ratBernProb p U) ^ (t + 1) := (pow_succ' _ _).symm

/-- Any nonempty `κ`-spread family (`0 < κ`) is fractionally `κ⁻¹`-spread via the uniform
distribution on `F`. -/
theorem isRatFracSpread_of_isRatSpread {X : Type*} [DecidableEq X]
    {κ : ℚ} {F : Finset (Finset X)} (hne : F.Nonempty) (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    IsRatFracSpread κ⁻¹ F := by
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.2 hne.card_pos
  refine ⟨fun _ => (F.card : ℚ)⁻¹, fun _ _ => inv_nonneg.2 hFpos.le,
    by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hFpos.ne'], fun T => ?_⟩
  rw [sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hFpos, inv_mul_eq_div,
    le_div_iff₀' (pow_pos hκ T.card)]
  exact hsp T

/-! ### 2. `C = 4` Max-Multiplicative Rao Coding-Fragmentation Bound -/

private def raoStepErr (ℓ : ℕ) : ℚ :=
  ∑ r ∈ Icc (ℓ / 2 + 1) ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ r

private def raoRounds : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => Nat.log 2 (ℓ + 1) + 1

private theorem raoRounds_succ : ∀ w : ℕ, raoRounds (w + 1) = raoRounds ((w + 1) / 2) + 1
  | 0 => by simp only [raoRounds, zero_add, Nat.log_one_right, show (1 : ℕ) / 2 = 0 by omega]
  | w + 1 => by
    have hpos : 0 < (w + 2) / 2 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlog : Nat.log 2 (w + 2) = Nat.log 2 ((w + 2) / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by omega) (by omega)
    rw [raoRounds, hlog, hm, raoRounds]

private theorem raoRounds_le_log_succ : ∀ w : ℕ, raoRounds w ≤ Nat.log 2 w + 1
  | 0 => by simp only [raoRounds, Nat.zero_le]
  | _ + 1 => le_rfl

private theorem raoLayerP_bounds {q : ℚ} (hq0 : 0 ≤ q) :
    0 ≤ (4 * q) / (1 + 4 * q) ∧ (4 * q) / (1 + 4 * q) ≤ 1 ∧
      1 - (4 * q) / (1 + 4 * q) = 1 / (1 + 4 * q) := by
  have hden : 0 < 1 + 4 * q := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith), ?_⟩
  field_simp [hden.ne']
  ring

private theorem two_mul_sum_Icc_choose_le (ℓ : ℕ) :
    2 * ∑ r ∈ Icc (ℓ / 2 + 1) ℓ, ℓ.choose r ≤ 2 ^ ℓ := by
  set m : ℕ := ℓ / 2 + 1
  have hle : ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ ∑ r ∈ range m, ℓ.choose r := by
    calc ∑ r ∈ Icc m ℓ, ℓ.choose r
      _ = ∑ r ∈ (Icc m ℓ).image (ℓ - ·), ℓ.choose r := by
          rw [sum_image fun _ h₁ _ h₂ h => by
            simp only [mem_coe, mem_Icc] at h₁ h₂
            omega]
          exact sum_congr rfl fun r hr => (Nat.choose_symm (mem_Icc.1 hr).2).symm
      _ ≤ ∑ r ∈ range m, ℓ.choose r := sum_le_sum_of_subset fun x hx => by
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
          simp only [mem_Icc] at hr
          exact mem_range.2 (by omega)
  have htot := (sum_range_add_sum_Ico ℓ.choose (show m ≤ ℓ + 1 by omega)).trans
    (Nat.sum_range_choose ℓ)
  rw [show Ico m (ℓ + 1) = Icc m ℓ by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega] at htot
  omega

/-- Uniform Pascal-symmetry bound: `raoStepErr ℓ ≤ 1 / 4` for every `ℓ : ℕ` without casework
tables. -/
private theorem raoStepErr_le_one_fourth (ℓ : ℕ) : raoStepErr ℓ ≤ 1 / 4 := by
  rcases ℓ with _ | ℓ'
  · simp only [raoStepErr, show Icc (0 / 2 + 1) 0 = ∅ by decide, sum_empty]
    norm_num
  · set ℓ : ℕ := ℓ' + 1
    set m : ℕ := ℓ / 2 + 1
    have hsum_le : ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := by
      have h2 : 2 * ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ ℓ := two_mul_sum_Icc_choose_le ℓ
      have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact_mod_cast (show ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ (ℓ - 1) by omega)
    calc raoStepErr ℓ
      _ ≤ ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ m :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Icc.1 hr).1) (Nat.cast_nonneg _)
      _ = (∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ)) * (1 / 4 : ℚ) ^ m := (sum_mul _ _ _).symm
      _ ≤ (2 : ℚ) ^ (2 * (m - 1)) * (1 / 4 : ℚ) ^ m := mul_le_mul_of_nonneg_right
          (hsum_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
      _ = ((4 : ℚ) * (1 / 4 : ℚ)) ^ (m - 1) * (1 / 4 : ℚ) := by
          rw [pow_mul, mul_pow, show (1 / 4 : ℚ) ^ m = (1 / 4 : ℚ) ^ (m - 1) * (1 / 4 : ℚ) by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
          norm_num
          ring
      _ = 1 / 4 := by norm_num

private def raoMinFragments {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun T =>
    Disjoint T W ∧ (W ∪ T) ∈ upperClosure H ∧
      ∀ T' ∈ T.ssubsets, (W ∪ T') ∉ upperClosure H

private theorem exists_raoMinFragment_subset {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W S : Finset X} (hS : S ∈ H) :
    ∃ T ∈ raoMinFragments H W, T ⊆ S := by
  set C := (S \ W).powerset.filter fun T => W ∪ T ∈ upperClosure H
  have hmem : S \ W ∈ C := mem_filter.2 ⟨mem_powerset.2 Subset.rfl,
    mem_filter.2 ⟨mem_univ _, S, hS,
      (union_sdiff_self_eq_union (s := W) (t := S)).symm ▸ subset_union_right⟩⟩
  obtain ⟨T, hT, hTmin⟩ := exists_min_image C Finset.card ⟨S \ W, hmem⟩
  have hTsub : T ⊆ S \ W := mem_powerset.1 (mem_filter.1 hT).1
  refine ⟨T, mem_filter.2 ⟨mem_univ _, disjoint_sdiff_self_left.mono_left hTsub,
    (mem_filter.1 hT).2, fun T' hT' hup => ?_⟩, hTsub.trans sdiff_subset⟩
  have hT'sub : T' ⊂ T := mem_ssubsets.1 hT'
  exact Nat.not_lt_of_ge (hTmin T' (mem_filter.2 ⟨mem_powerset.2 (hT'sub.subset.trans hTsub), hup⟩))
    (card_lt_card hT'sub)

private theorem raoMinFragment_subset_witness {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W T S : Finset X} (hT : T ∈ raoMinFragments H W)
    (hS : S ∈ H) (hsub : S ⊆ W ∪ T) : T ⊆ S := by
  have hT'up : W ∪ (S \ W) ∈ upperClosure H :=
    mem_filter.2 ⟨mem_univ _, S, hS,
      (union_sdiff_self_eq_union (s := W) (t := S)).symm ▸ subset_union_right⟩
  have hTeq : S \ W = T := by
    by_contra hne
    exact (mem_filter.1 hT).2.2.2 (S \ W)
      (mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_le_iff.2 hsub, hne⟩)) hT'up
  exact hTeq ▸ sdiff_subset

private theorem ratBernWt_mul_q_pow_eq {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℚ} (hq0 : 0 ≤ q) {W T : Finset X} (hdisj : Disjoint T W) :
    ratBernWt ((4 * q) / (1 + 4 * q)) W * q ^ T.card =
      ratBernWt ((4 * q) / (1 + 4 * q)) (W ∪ T) * (1 / 4 : ℚ) ^ T.card := by
  set p₀ : ℚ := (4 * q) / (1 + 4 * q)
  have h1p₀q : (1 - p₀) * q = (1 / 4 : ℚ) * p₀ := by
    have hden : (1 + 4 * q : ℚ) ≠ 0 := by linarith
    simp only [p₀]
    field_simp
    ring
  have hcard : (W ∪ T).card = W.card + T.card := card_union_of_disjoint hdisj.symm
  have hrem : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by
    have := card_le_univ (W ∪ T)
    omega
  calc ratBernWt p₀ W * q ^ T.card
    _ = p₀ ^ W.card * (1 - p₀) ^ (Fintype.card X - (W ∪ T).card) * ((1 - p₀) * q) ^ T.card := by
        simp only [ratBernWt, hrem, pow_add, mul_pow]
        ring
    _ = ratBernWt p₀ (W ∪ T) * (1 / 4 : ℚ) ^ T.card := by
        rw [h1p₀q]
        simp only [ratBernWt, hcard, pow_add, mul_pow]
        ring

private theorem sum_powerset_filter_quarter_pow_le {X : Type*} {ℓ : ℕ}
    {S : Finset X} (hScard : S.card ≤ ℓ) :
    ∑ T ∈ S.powerset.filter (fun T => ℓ / 2 < T.card), (1 / 4 : ℚ) ^ T.card ≤ raoStepErr ℓ := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (ℓ / 2 + 1) ℓ) (fun T hT => by
    obtain ⟨hTp, hTgt⟩ := mem_filter.1 hT
    exact mem_Icc.2 ⟨hTgt, (card_le_card (mem_powerset.1 hTp)).trans hScard⟩)]
  refine sum_le_sum fun r hr => ?_
  have hflt : (S.powerset.filter (fun T => ℓ / 2 < T.card)).filter (fun T => T.card = r) =
      S.powersetCard r := by
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have hrgt : ℓ / 2 < r := (mem_Icc.1 hr).1
    exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, hc ▸ hrgt⟩, hc⟩⟩
  rw [hflt, sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).2], sum_const,
    card_powersetCard, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose r hScard)) (by positivity)

private theorem sum_large_raoMinFragments_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : ℚ} (hq0 : 0 ≤ q) :
    ∑ W : Finset X, ratBernWt ((4 * q) / (1 + 4 * q)) W *
      ∑ T ∈ (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card), q ^ T.card ≤
    ratBernProb ((4 * q) / (1 + 4 * q)) (upperClosure H) * raoStepErr ℓ := by
  classical
  set p₀ : ℚ := (4 * q) / (1 + 4 * q)
  obtain ⟨hp0, hp1, _⟩ := raoLayerP_bounds hq0
  choose χ hχ_mem hχ_sub using fun (U : Finset X) (hU : U ∈ upperClosure H) => (mem_filter.1 hU).2
  set S₁ := (Finset.univ : Finset (Finset X)).sigma
    (fun W => (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card))
  set S₂ := (upperClosure H).attach.sigma
    (fun U => (χ U.val U.property).powerset.filter (fun T => ℓ / 2 < T.card))
  let φ : (Σ _ : Finset X, Finset X) → Finset X × Finset X := fun x => (x.1 ∪ x.2, x.2)
  let ψ : (Σ U : {U // U ∈ upperClosure H}, Finset X) → Finset X × Finset X :=
    fun y => (y.1.val, y.2)
  let g : Finset X × Finset X → ℚ := fun z => ratBernWt p₀ z.1 * (1 / 4 : ℚ) ^ z.2.card
  have hφ_inj : Set.InjOn φ S₁ := fun x₁ hx₁ x₂ hx₂ heq => by
    have hd₁ := (mem_filter.1 (mem_filter.1 (mem_sigma.1 hx₁).2).1).2.1
    have hd₂ := (mem_filter.1 (mem_filter.1 (mem_sigma.1 hx₂).2).1).2.1
    have hU : x₁.1 ∪ x₁.2 = x₂.1 ∪ x₂.2 := congrArg Prod.fst heq
    have hT : x₁.2 = x₂.2 := congrArg Prod.snd heq
    exact Sigma.ext
      (by rw [← union_sdiff_cancel_right hd₁.symm, ← union_sdiff_cancel_right hd₂.symm, hU, hT])
      (heq_of_eq hT)
  have hψ_inj : Set.InjOn ψ S₂ := fun _ _ _ _ heq =>
    Sigma.ext (Subtype.ext (congrArg Prod.fst heq)) (heq_of_eq (congrArg Prod.snd heq))
  have him_sub : S₁.image φ ⊆ S₂.image ψ := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨hTmin, hTgt⟩ := mem_filter.1 (mem_sigma.1 hx).2
    have hUmem : x.1 ∪ x.2 ∈ upperClosure H := (mem_filter.1 hTmin).2.2.1
    exact mem_image.2 ⟨⟨⟨x.1 ∪ x.2, hUmem⟩, x.2⟩, mem_sigma.2 ⟨mem_attach _ _,
      mem_filter.2 ⟨mem_powerset.2 (raoMinFragment_subset_witness hTmin (hχ_mem _ hUmem)
        (hχ_sub _ hUmem)), hTgt⟩⟩, rfl⟩
  calc ∑ W : Finset X, ratBernWt p₀ W *
        ∑ T ∈ (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card), q ^ T.card
    _ = ∑ x ∈ S₁, g (φ x) := by
        rw [sum_sigma]
        exact sum_congr rfl fun W _ => by
          rw [mul_sum]
          exact sum_congr rfl fun T hT => ratBernWt_mul_q_pow_eq hq0
            (mem_filter.1 (mem_filter.1 hT).1).2.1
    _ = ∑ z ∈ S₁.image φ, g z := (sum_image hφ_inj).symm
    _ ≤ ∑ z ∈ S₂.image ψ, g z := sum_le_sum_of_subset_of_nonneg him_sub fun z _ _ =>
        mul_nonneg (ratBernWt_nonneg hp0 hp1 z.1) (by positivity)
    _ = ∑ U ∈ (upperClosure H).attach, ratBernWt p₀ U.val *
          ∑ T ∈ (χ U.val U.property).powerset.filter (fun T => ℓ / 2 < T.card),
            (1 / 4 : ℚ) ^ T.card := by
        rw [sum_image hψ_inj, sum_sigma]
        refine sum_congr rfl fun U _ => ?_
        dsimp only [g, ψ]
        exact (mul_sum _ _ _).symm
    _ ≤ ∑ U ∈ (upperClosure H).attach, ratBernWt p₀ U.val * raoStepErr ℓ := sum_le_sum fun U _ =>
        mul_le_mul_of_nonneg_left
          (sum_powerset_filter_quarter_pow_le (hℓ _ (hχ_mem U.val U.property)))
          (ratBernWt_nonneg hp0 hp1 U.val)
    _ = ratBernProb p₀ (upperClosure H) * raoStepErr ℓ := by
        rw [← sum_mul, sum_attach (upperClosure H) (fun U => ratBernWt p₀ U)]
        rfl

private theorem exists_min_qCover {X : Type*} [Finite X] (H : Finset (Finset X)) (q : ℚ) :
    ∃ G : Finset (Finset X),
      (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) ∧
      ∀ G' : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G', T ⊆ S) →
        ∑ T ∈ G, q ^ T.card ≤ ∑ T ∈ G', q ^ T.card := by
  let _ : Fintype X := Fintype.ofFinite X
  classical
  set covs := (Finset.univ : Finset (Finset (Finset X))).filter fun G => ∀ S ∈ H, ∃ T ∈ G, T ⊆ S
  obtain ⟨G, hG, hGmin⟩ := exists_min_image covs (fun G => ∑ T ∈ G, q ^ T.card)
    ⟨H, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, Subset.rfl⟩⟩⟩
  exact ⟨G, (mem_filter.1 hG).2, fun G' hG' => hGmin G' (mem_filter.2 ⟨mem_univ _, hG'⟩)⟩

private theorem rao_upperClosure_split_le {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (k : ℕ) {p₀ pRem : ℚ}
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hpRem0 : 0 ≤ pRem) (hpRem1 : pRem ≤ 1) :
    ratBernProb p₀ (upperClosure H) +
        (∑ W ∈ Finset.univ \ upperClosure H,
          ratBernWt p₀ W *
            ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ k)))) ≤
      ratBernProb (p₀ + pRem - p₀ * pRem) (upperClosure H) := by
  have hind (p : ℚ) (U : Finset (Finset X)) : ratBernProb p U =
      ∑ W : Finset X, ratBernWt p W * if W ∈ U then (1 : ℚ) else 0 := by
    simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [hind (p₀ + pRem - p₀ * pRem) (upperClosure H), ← sum_ratBernWt_union p₀ pRem,
    ← sum_sdiff (subset_univ (upperClosure H)), add_comm (ratBernProb p₀ _)]
  refine add_le_add
    (sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hp0 hp1 W)) ?_
  · rw [hind pRem]
    refine sum_le_sum fun W' _ => mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hpRem0 hpRem1 W')
    split_ifs with hW' hWW'
    · rfl
    · obtain ⟨T, hT, hTW'⟩ := (mem_filter.1 hW').2
      exact absurd (upperClosure_upper H (W ∪ T) (W ∪ W')
        (mem_filter.1 (mem_filter.1 hT).1).2.2.1 (union_subset_union_right hTW')) hWW'
    · norm_num
    · rfl
  · refine le_of_eq (sum_congr rfl fun W hW => ?_)
    have hmem : ∀ W' : Finset X, W ∪ W' ∈ upperClosure H :=
      fun W' => upperClosure_upper H W _ hW subset_union_left
    have h1 :
        ∑ W' : Finset X, ratBernWt pRem W' * (if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0) =
        1 := by
      simpa only [hmem, ↓reduceIte, mul_one, ratBernProb, ratBernWt] using
        ratBernProb_univ (X := X) pRem
    rw [h1, mul_one]
    rfl

private theorem rao_coverCost_le_empty {X : Type*} [Fintype X] [DecidableEq X]
    {q c p : ℚ} (hcov : ∀ G : Finset (Finset X), (∀ S ∈ (∅ : Finset (Finset X)), ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) * ratBernProb p (upperClosure (∅ : Finset (Finset X))) := by
  have hc : c ≤ 0 := by
    simpa only [sum_empty] using hcov ∅ (fun _ h => absurd h (notMem_empty _))
  have hU : upperClosure (∅ : Finset (Finset X)) = ∅ := by
    ext W
    simp only [upperClosure, mem_filter, mem_univ, notMem_empty, false_and, exists_false, and_false]
  rw [hU, ratBernProb, sum_empty, mul_zero]
  exact hc

private theorem rao_coverCost_le_zero {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ 0) {q c : ℚ}
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) → c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) * ratBernProb 0 (upperClosure H) := by
  by_cases hH : H = ∅
  · subst hH
    exact rao_coverCost_le_empty hcov
  · obtain ⟨S, hS⟩ := ne_empty_iff_nonempty.1 hH
    have hc : c ≤ 1 := by
      simpa only [sum_singleton, card_empty, pow_zero] using
        hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    have hU : upperClosure H = Finset.univ := by
      ext W
      simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S, hS, card_eq_zero.1 (Nat.le_zero.1 (hw S hS)) ▸ empty_subset W⟩
    rw [hU, ratBernProb_univ, mul_one]
    linarith

private theorem coverCost_le_small_add_large {X : Type*} [Fintype X] [DecidableEq X]
    {H G : Finset (Finset X)} {W : Finset X} {k : ℕ} {q c : ℚ} (hq0 : 0 ≤ q)
    (hcov : ∀ G' : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G', T ⊆ S) → c ≤ ∑ T ∈ G', q ^ T.card)
    (hG : ∀ S ∈ (raoMinFragments H W).filter (·.card ≤ k), ∃ T ∈ G, T ⊆ S) :
    c ≤ (∑ T ∈ G, q ^ T.card) +
      ∑ T ∈ (raoMinFragments H W).filter (k < ·.card), q ^ T.card := by
  set Hlg := (raoMinFragments H W).filter (k < ·.card)
  have hcombCov : ∀ S ∈ H, ∃ T ∈ G ∪ Hlg, T ⊆ S := fun S hS => by
    obtain ⟨T, hT, hTS⟩ := exists_raoMinFragment_subset (W := W) hS
    by_cases hle : T.card ≤ k
    · obtain ⟨T', hT', hT'T⟩ := hG T (mem_filter.2 ⟨hT, hle⟩)
      exact ⟨T', mem_union_left _ hT', hT'T.trans hTS⟩
    · exact ⟨T, mem_union_right _ (mem_filter.2 ⟨hT, Nat.lt_of_not_ge hle⟩), hTS⟩
  have hinter_nn : 0 ≤ ∑ T ∈ G ∩ Hlg, q ^ T.card := sum_nonneg fun _ _ => pow_nonneg hq0 _
  linarith [hcov _ hcombCov,
    sum_union_inter (s₁ := G) (s₂ := Hlg) (f := fun T : Finset X => q ^ T.card)]

private theorem rao_coverCost_split_step {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w + 1) {q c pRem : ℚ} (hq0 : 0 ≤ q)
    (hc1 : c ≤ 1)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) → c ≤ ∑ T ∈ G, q ^ T.card)
    (hIH_step : ∀ W : Finset X, ∀ G : Finset (Finset X),
      (∀ G' : Finset (Finset X),
        (∀ S ∈ (raoMinFragments H W).filter (·.card ≤ (w + 1) / 2), ∃ T ∈ G', T ⊆ S) →
          ∑ T ∈ G, q ^ T.card ≤ ∑ T ∈ G', q ^ T.card) →
      ∑ T ∈ G, q ^ T.card ≤ (5 / 4 : ℚ) *
        ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ (w + 1) / 2)))) :
    c ≤ (5 / 4 : ℚ) * (ratBernProb ((4 * q) / (1 + 4 * q)) (upperClosure H) +
      ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt ((4 * q) / (1 + 4 * q)) W *
        ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ (w + 1) / 2)))) := by
  classical
  set p₀ : ℚ := (4 * q) / (1 + 4 * q)
  obtain ⟨hp0, hp1, _⟩ := raoLayerP_bounds hq0
  let Hsm (W : Finset X) := (raoMinFragments H W).filter (·.card ≤ (w + 1) / 2)
  let Hlg (W : Finset X) := (raoMinFragments H W).filter ((w + 1) / 2 < ·.card)
  choose Gopt hGopt_cov hGopt_min using fun W : Finset X => exists_min_qCover (Hsm W) q
  have h2a : ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * (∑ T ∈ Gopt W, q ^ T.card) ≤
      (5 / 4 : ℚ) * ∑ W ∈ Finset.univ \ upperClosure H,
        ratBernWt p₀ W * ratBernProb pRem (upperClosure (Hsm W)) := by
    rw [mul_sum]
    refine sum_le_sum fun W _ => ?_
    linarith [mul_le_mul_of_nonneg_left (hIH_step W (Gopt W) (hGopt_min W))
      (ratBernWt_nonneg hp0 hp1 W)]
  have h2b : ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card ≤
      (1 / 4 : ℚ) * ratBernProb p₀ (upperClosure H) := by
    calc ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card
      _ ≤ ∑ W : Finset X, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun W _ _ =>
            mul_nonneg (ratBernWt_nonneg hp0 hp1 W) (sum_nonneg fun _ _ => pow_nonneg hq0 _)
      _ ≤ ratBernProb p₀ (upperClosure H) * raoStepErr (w + 1) :=
          sum_large_raoMinFragments_le (ℓ := w + 1) hw hq0
      _ ≤ ratBernProb p₀ (upperClosure H) * (1 / 4 : ℚ) :=
          mul_le_mul_of_nonneg_left (raoStepErr_le_one_fourth (w + 1))
            (sum_nonneg fun W _ => ratBernWt_nonneg hp0 hp1 W)
      _ = (1 / 4 : ℚ) * ratBernProb p₀ (upperClosure H) := mul_comm _ _
  have htot : c ≤ ratBernProb p₀ (upperClosure H) +
      (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * (∑ T ∈ Gopt W, q ^ T.card)) +
      (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card) := by
    calc c = ∑ W : Finset X, ratBernWt p₀ W * c := by
          rw [← sum_mul, show ∑ W : Finset X, ratBernWt p₀ W = 1 from ratBernProb_univ p₀, one_mul]
      _ = (∑ W ∈ upperClosure H, ratBernWt p₀ W * c) +
            ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * c := by
          rw [add_comm, sum_sdiff (subset_univ _)]
      _ ≤ ratBernProb p₀ (upperClosure H) +
            ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W *
              ((∑ T ∈ Gopt W, q ^ T.card) + ∑ T ∈ Hlg W, q ^ T.card) :=
          add_le_add
            (sum_le_sum fun W _ => by
              simpa only [mul_one, ratBernWt] using
                mul_le_mul_of_nonneg_left hc1 (ratBernWt_nonneg hp0 hp1 W))
            (sum_le_sum fun W _ => mul_le_mul_of_nonneg_left
              (coverCost_le_small_add_large hq0 hcov (hGopt_cov W)) (ratBernWt_nonneg hp0 hp1 W))
      _ = _ := by
          simp only [mul_add, sum_add_distrib, add_assoc]
  linarith

private theorem rao_coverCost_le_rounds {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ w : ℕ, ∀ {H : Finset (Finset X)}, (∀ S ∈ H, S.card ≤ w) →
      ∀ {q c : ℚ}, 0 ≤ q →
        (∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) → c ≤ ∑ T ∈ G, q ^ T.card) →
        c ≤ (5 / 4 : ℚ) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ raoRounds w) (upperClosure H) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro H hw q c hq0 hcov
    rcases w with _ | w
    · simpa only [raoRounds, pow_zero, sub_self] using rao_coverCost_le_zero hw hcov
    · by_cases hH : H = ∅
      · subst hH
        exact rao_coverCost_le_empty hcov
      · set p₀ : ℚ := (4 * q) / (1 + 4 * q)
        obtain ⟨hp0, hp1, h1mp₀⟩ := raoLayerP_bounds hq0
        set pRem : ℚ := 1 - (1 / (1 + 4 * q)) ^ raoRounds ((w + 1) / 2)
        have hbase0 : 0 ≤ (1 / (1 + 4 * q)) := h1mp₀ ▸ sub_nonneg.2 hp1
        have hbase1 : (1 / (1 + 4 * q)) ≤ 1 := h1mp₀ ▸ sub_le_self 1 hp0
        have hcomb : p₀ + pRem - p₀ * pRem = 1 - (1 / (1 + 4 * q)) ^ raoRounds (w + 1) := by
          have hmul : (1 - p₀) * (1 - pRem) = (1 / (1 + 4 * q)) ^ raoRounds (w + 1) := by
            rw [h1mp₀, raoRounds_succ w, pow_succ']
            simp only [pRem]
            ring
          linarith
        have hc1 : c ≤ 1 := by
          simpa only [sum_singleton, card_empty, pow_zero] using
            hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
        have hstep := rao_coverCost_split_step hw hq0 hc1 hcov fun W G hGmin =>
          ih ((w + 1) / 2) (by omega) (fun S hS => (mem_filter.1 hS).2) hq0 hGmin
        have hlift := rao_upperClosure_split_le H ((w + 1) / 2) (pRem := pRem) hp0 hp1
          (sub_nonneg.2 (pow_le_one₀ hbase0 hbase1)) (sub_le_self 1 (pow_nonneg hbase0 _))
        rw [hcomb] at hlift
        linarith

/-- **Zero-`Real` `C = 4` Rao Coding-Fragmentation Threshold Theorem:**
if every integral cover `G` of a `w`-bounded family `H` satisfies `c ≤ ∑ T ∈ G, q ^ #T` (`0 ≤ q`),
then `c ≤ (5 / 4) * ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H)`. -/
theorem rao_coverCost_le {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) *
      ratBernProb (1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1)) (upperClosure H) := by
  obtain ⟨hp0, hp1, h1mp⟩ := raoLayerP_bounds hq
  have hbase0 : 0 ≤ (1 / (1 + 4 * q)) := h1mp ▸ sub_nonneg.2 hp1
  have hbase1 : (1 / (1 + 4 * q)) ≤ 1 := h1mp ▸ sub_le_self 1 hp0
  have hmono := ratBernProb_mono_p (upperClosure_upper H)
    (sub_nonneg.2 (pow_le_one₀ hbase0 hbase1))
    (sub_le_sub_left (pow_le_pow_of_le_one hbase0 hbase1 (raoRounds_le_log_succ w)) 1)
    (sub_le_self 1 (pow_nonneg hbase0 _))
  linarith [rao_coverCost_le_rounds w hw hq hcov]

/-- **Clamped `min 1 (4 * (Nat.log 2 w + 1) * q)` Corollary of `rao_coverCost_le`.** -/
theorem rao_coverCost_le_min {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) *
      ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  set r₀ : ℚ := (4 * q) / (1 + 4 * q)
  obtain ⟨hr₀0, hr₀1, h1mr⟩ := raoLayerP_bounds hq
  have hmul_le : 1 - (1 - r₀) ^ (Nat.log 2 w + 1) ≤ 4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q := by
    calc 1 - (1 - r₀) ^ (Nat.log 2 w + 1)
      _ ≤ ((Nat.log 2 w + 1 : ℕ) : ℚ) * r₀ := one_sub_pow_le_mul hr₀0 hr₀1 _
      _ ≤ ((Nat.log 2 w + 1 : ℕ) : ℚ) * (4 * q) :=
          mul_le_mul_of_nonneg_left (div_le_self (by linarith) (by linarith)) (Nat.cast_nonneg _)
      _ = 4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q := by ring
  have hmono := ratBernProb_mono_p (upperClosure_upper H)
    (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hr₀1) (by linarith)))
    (le_min (sub_le_self 1 (pow_nonneg (sub_nonneg.2 hr₀1) _)) hmul_le) (min_le_left _ _)
  rw [h1mr] at hmono
  linarith [rao_coverCost_le hw hq hcov]

private theorem one_le_coverCost_of_isRatFracSpread {X : Type*} [DecidableEq X]
    {q : ℚ} {H : Finset (Finset X)} (hsp : IsRatFracSpread q H)
    {G : Finset (Finset X)} (hG : ∀ S ∈ H, ∃ T ∈ G, T ⊆ S) :
    (1 : ℚ) ≤ ∑ T ∈ G, q ^ T.card := by
  obtain ⟨ν, hν0, hν1, hνsp⟩ := hsp
  calc (1 : ℚ) = ∑ S ∈ H, ν S := hν1.symm
    _ ≤ ∑ S ∈ H, ∑ T ∈ G with T ⊆ S, ν S := sum_le_sum fun S hS => by
        obtain ⟨T, hTG, hTS⟩ := hG S hS
        exact single_le_sum (fun _ _ => hν0 S hS) (mem_filter.2 ⟨hTG, hTS⟩)
    _ = ∑ T ∈ G, ∑ S ∈ H with T ⊆ S, ν S := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ T ∈ G, q ^ T.card := sum_le_sum fun T _ => hνsp T

/-- **Single-Pass `C = 4` Fractional Spread Lemma (`hit ≥ 4 / 5 = 80%`).** -/
theorem rao_ratBernProb_ge_of_isRatFracSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hsp : IsRatFracSpread q H) :
    (4 / 5 : ℚ) ≤
      ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  linarith [rao_coverCost_le_min hw hq fun _ hG => one_le_coverCost_of_isRatFracSpread hsp hG]

/-- **Rao Coding-Theoretic Random-Set Hitting Bound (`hit ≥ 4 / 5` at `C = 4`)** for any
nonempty `κ`-spread family `F` of sets of size at most `w` (`0 < κ`), in exact rational
`1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)` density form. -/
theorem rao_ratBernProb_ge_of_isRatSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {κ : ℚ} (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    (4 / 5 : ℚ) ≤
      ratBernProb (1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)) (upperClosure F) := by
  have hmain := rao_coverCost_le hw (inv_nonneg.2 hκ.le) fun _ hG =>
    one_le_coverCost_of_isRatFracSpread (isRatFracSpread_of_isRatSpread hne hκ hsp) hG
  rw [show 1 / (1 + 4 * κ⁻¹) = κ / (κ + 4) by field_simp [hκ.ne']] at hmain
  linarith

/-- **Multi-Pass `C = 4` Rao Hitting Bound (`miss ≤ (1 / 5) ^ t`):**
if `F` is nonempty, `w`-bounded, and `κ`-spread (`0 < κ`), and `t` rounds satisfy
`4 * t * (Nat.log 2 w + 1) ≤ α * κ` with `α ≤ 1`, then a `p = α` random subset misses `F` with
probability at most `(1 / 5) ^ t`. -/
theorem rao_spread_miss_prob_le {X : Type*} [Fintype X] [DecidableEq X] {w t : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {α κ : ℚ} (hα1 : α ≤ 1) (hκ : 0 < κ) (hsp : IsRatSpread κ F)
    (hthresh : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - ratBernProb α (upperClosure F) ≤ (1 / 5 : ℚ) ^ t := by
  set p₁ : ℚ := min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹)
  have hp₁0 : 0 ≤ p₁ := le_min zero_le_one (by positivity)
  have hp₁1 : p₁ ≤ 1 := min_le_left _ _
  have hpass : (4 / 5 : ℚ) ≤ ratBernProb p₁ (upperClosure F) :=
    rao_ratBernProb_ge_of_isRatFracSpread hw (inv_nonneg.2 hκ.le)
      (isRatFracSpread_of_isRatSpread hne hκ hsp)
  have hptle : 1 - (1 - p₁) ^ t ≤ α := by
    calc 1 - (1 - p₁) ^ t ≤ (t : ℚ) * p₁ := one_sub_pow_le_mul hp₁0 hp₁1 t
      _ ≤ (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) * κ⁻¹ := by
          push_cast
          ring
      _ ≤ (α * κ) * κ⁻¹ := mul_le_mul_of_nonneg_right hthresh (inv_nonneg.2 hκ.le)
      _ = α := mul_inv_cancel_right₀ hκ.ne' α
  have hmono := ratBernProb_mono_p (upperClosure_upper F)
    (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp₁1) (by linarith))) hptle hα1
  have hpow : (1 - ratBernProb p₁ (upperClosure F)) ^ t ≤ (1 / 5 : ℚ) ^ t :=
    pow_le_pow_left₀ (sub_nonneg.2 (ratBernProb_le_one hp₁0 hp₁1 _)) (by linarith) t
  linarith [ratBernProb_iter_miss_le (upperClosure_upper F) hp₁0 hp₁1 t]

end Cslib.SetFamily
