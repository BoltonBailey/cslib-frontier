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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
  have h := Finset.prod_add (fun _ : X => a) (fun _ : X => b) S
  simp only [prod_const] at h
  rw [h]
  refine sum_congr rfl fun A hA => ?_
  rw [card_sdiff_of_subset (mem_powerset.1 hA)]

/-- Total-probability identity for `ratBernProb`: the sum of weights over all subsets is `1`. -/
theorem ratBernProb_univ {X : Type*} [Fintype X] (p : ℚ) :
    ratBernProb p (Finset.univ : Finset (Finset X)) = 1 := by
  have huniv : (Finset.univ : Finset (Finset X)) = (Finset.univ : Finset X).powerset := by
    ext W
    simp only [mem_univ, mem_powerset, subset_univ]
  rw [ratBernProb, huniv]
  simpa only [card_univ, add_sub_cancel, one_pow] using
    sum_powerset_pow_mul_pow (Finset.univ : Finset X) p (1 - p)

private theorem ratBernProb_mono_set {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U V : Finset (Finset X)} (hUV : U ⊆ V) : ratBernProb p U ≤ ratBernProb p V :=
  sum_le_sum_of_subset_of_nonneg hUV fun W _ _ => ratBernWt_nonneg hp0 hp1 W

/-- Every event has `ratBernProb` at most `1` for `p ∈ [0, 1]`. -/
theorem ratBernProb_le_one {X : Type*} [Fintype X] {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Finset X)) : ratBernProb p U ≤ 1 :=
  (ratBernProb_mono_set hp0 hp1 (subset_univ U)).trans_eq (ratBernProb_univ p)

private theorem sum_powerset_ratBernWt_sdiff_union {X : Type*} [Fintype X] [DecidableEq X]
    (p₂ : ℚ) {W W₁ : Finset X} (hW₁sub : W₁ ⊆ W) :
    ∑ D ∈ W₁.powerset, ratBernWt p₂ ((W \ W₁) ∪ D) =
      p₂ ^ (W \ W₁).card * (1 - p₂) ^ (Fintype.card X - W.card) := by
  have hWle : W.card ≤ Fintype.card X := card_le_univ W
  have hsum : ∑ D ∈ W₁.powerset, ratBernWt p₂ ((W \ W₁) ∪ D) =
      p₂ ^ (W \ W₁).card * (1 - p₂) ^ (Fintype.card X - W.card) *
      ∑ D ∈ W₁.powerset, p₂ ^ D.card * (1 - p₂) ^ (W₁.card - D.card) := by
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hDsub : D ⊆ W₁ := mem_powerset.1 hD
    have hdisj : Disjoint (W \ W₁) D := disjoint_sdiff_self_left.mono_right hDsub
    have hcard : ((W \ W₁) ∪ D).card = (W \ W₁).card + D.card := card_union_of_disjoint hdisj
    have hsdiff : (W \ W₁).card = W.card - W₁.card := card_sdiff_of_subset hW₁sub
    have hW₁le : W₁.card ≤ W.card := card_le_card hW₁sub
    have hDle : D.card ≤ W₁.card := card_le_card hDsub
    have hrem : Fintype.card X - ((W \ W₁) ∪ D).card =
        (Fintype.card X - W.card) + (W₁.card - D.card) := by omega
    rw [ratBernWt, hrem, hcard, pow_add, pow_add]
    ring
  rw [hsum, sum_powerset_pow_mul_pow, add_sub_cancel, one_pow, mul_one]

private theorem ratBernWt_union_fiber {X : Type*} [Fintype X] [DecidableEq X] (p₁ p₂ : ℚ)
    (W : Finset X) :
    ∑ W₁ ∈ W.powerset, ratBernWt p₁ W₁ *
      ∑ D ∈ W₁.powerset, ratBernWt p₂ ((W \ W₁) ∪ D) =
    ratBernWt (p₁ + p₂ - p₁ * p₂) W := by
  calc
    ∑ W₁ ∈ W.powerset, ratBernWt p₁ W₁ * ∑ D ∈ W₁.powerset, ratBernWt p₂ ((W \ W₁) ∪ D)
      = ∑ W₁ ∈ W.powerset, ratBernWt p₁ W₁ *
          (p₂ ^ (W \ W₁).card * (1 - p₂) ^ (Fintype.card X - W.card)) :=
        sum_congr rfl fun W₁ hW₁ => by
          rw [sum_powerset_ratBernWt_sdiff_union p₂ (mem_powerset.1 hW₁)]
    _ = ((1 - p₁) * (1 - p₂)) ^ (Fintype.card X - W.card) *
          ∑ W₁ ∈ W.powerset, p₁ ^ W₁.card * ((1 - p₁) * p₂) ^ (W.card - W₁.card) := by
        rw [mul_sum]
        refine sum_congr rfl fun W₁ hW₁ => ?_
        have hW₁sub : W₁ ⊆ W := mem_powerset.1 hW₁
        have hWle : W.card ≤ Fintype.card X := card_le_univ W
        have hW₁le : W₁.card ≤ W.card := card_le_card hW₁sub
        have hsdiff : (W \ W₁).card = W.card - W₁.card := card_sdiff_of_subset hW₁sub
        have hrem : Fintype.card X - W₁.card =
            (Fintype.card X - W.card) + (W.card - W₁.card) := by omega
        rw [ratBernWt, hsdiff, hrem, pow_add, mul_pow, mul_pow]
        ring
    _ = ((1 - p₁) * (1 - p₂)) ^ (Fintype.card X - W.card) *
          (p₁ + (1 - p₁) * p₂) ^ W.card := by
        rw [sum_powerset_pow_mul_pow]
    _ = ratBernWt (p₁ + p₂ - p₁ * p₂) W := by
        simp only [ratBernWt]
        have h1 : 1 - (p₁ + p₂ - p₁ * p₂) = (1 - p₁) * (1 - p₂) := by ring
        have h2 : p₁ + p₂ - p₁ * p₂ = p₁ + (1 - p₁) * p₂ := by ring
        rw [h1, h2]
        ring

private theorem sum_union_fiber_eq_sum_powerset {X : Type*} [Fintype X] [DecidableEq X]
    (a b : Finset X → ℚ) (W : Finset X) :
    ∑ p ∈ (Finset.univ : Finset (Finset X × Finset X)).filter (fun p => p.fst ∪ p.snd = W),
        a p.fst * b p.snd =
      ∑ W₁ ∈ W.powerset, a W₁ * ∑ D ∈ W₁.powerset, b ((W \ W₁) ∪ D) := by
  have hsigma : ∑ W₁ ∈ W.powerset, a W₁ * ∑ D ∈ W₁.powerset, b ((W \ W₁) ∪ D) =
      ∑ x ∈ W.powerset.sigma (fun W₁ => W₁.powerset), a x.fst * b ((W \ x.fst) ∪ x.snd) := by
    rw [sum_sigma]
    exact sum_congr rfl fun W₁ _ => by rw [mul_sum]
  rw [hsigma]
  refine sum_bij (fun p _ => ⟨p.fst, p.fst ∩ p.snd⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hU : p.fst ∪ p.snd = W := (mem_filter.1 hp).right
    exact mem_sigma.2 ⟨mem_powerset.2 (hU ▸ subset_union_left), mem_powerset.2 inter_subset_left⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hU₁ : p₁.fst ∪ p₁.snd = W := (mem_filter.1 hp₁).right
    have hU₂ : p₂.fst ∪ p₂.snd = W := (mem_filter.1 hp₂).right
    have hfst : p₁.fst = p₂.fst := congrArg Sigma.fst heq
    have hsnd : p₁.fst ∩ p₁.snd = p₂.fst ∩ p₂.snd := by
      simpa only [Sigma.mk.inj_iff, hfst, heq_eq_eq, true_and] using heq
    refine Prod.ext hfst (Finset.ext fun x => ?_)
    have hx1 : x ∈ p₁.snd ↔ x ∈ p₁.fst ∩ p₁.snd ∨ x ∈ W \ p₁.fst := by
      rw [← hU₁, mem_inter, mem_sdiff, mem_union]; tauto
    have hx2 : x ∈ p₂.snd ↔ x ∈ p₂.fst ∩ p₂.snd ∨ x ∈ W \ p₂.fst := by
      rw [← hU₂, mem_inter, mem_sdiff, mem_union]; tauto
    rw [hx1, hx2, hsnd, hfst]
  · intro x hx
    obtain ⟨h1', h2'⟩ := mem_sigma.1 hx
    have hW₁ : x.fst ⊆ W := mem_powerset.1 h1'
    have hD : x.snd ⊆ x.fst := mem_powerset.1 h2'
    refine ⟨(x.fst, (W \ x.fst) ∪ x.snd), mem_filter.2 ⟨mem_univ _, ?_⟩,
      Sigma.ext rfl (heq_of_eq ?_)⟩
    · ext y
      simp only [mem_union, mem_sdiff]
      exact ⟨by rintro (hy | ⟨hy, _⟩ | hy); exacts [hW₁ hy, hy, hW₁ (hD hy)],
        fun hy => by by_cases hy1 : y ∈ x.fst; exacts [Or.inl hy1, Or.inr (Or.inl ⟨hy, hy1⟩)]⟩
    · ext y
      simp only [mem_inter, mem_union, mem_sdiff]
      exact ⟨by rintro ⟨hy1, ⟨_, hny1⟩ | hy2⟩; exacts [absurd hy1 hny1, hy2],
        fun hy2 => ⟨hD hy2, Or.inr hy2⟩⟩
  · intro p hp
    have hU : p.fst ∪ p.snd = W := (mem_filter.1 hp).right
    have hrec : (W \ p.fst) ∪ (p.fst ∩ p.snd) = p.snd := by
      ext x; rw [← hU]; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [hrec]

private theorem sum_ratBernWt_union {X : Type*} [Fintype X] [DecidableEq X] (p₁ p₂ : ℚ)
    (f : Finset X → ℚ) :
    ∑ W₁ : Finset X, ratBernWt p₁ W₁ * ∑ W₂ : Finset X, ratBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W : Finset X, ratBernWt (p₁ + p₂ - p₁ * p₂) W * f W := by
  have h1 : ∑ W₁ : Finset X, ratBernWt p₁ W₁ * ∑ W₂ : Finset X, ratBernWt p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ p : Finset X × Finset X, ratBernWt p₁ p.fst * ratBernWt p₂ p.snd * f (p.fst ∪ p.snd) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun W₁ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun W₂ _ => by ring
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun p : Finset X × Finset X => p.fst ∪ p.snd)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun W _ => ?_
  have hconst : ∑ p ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun p => p.fst ∪ p.snd = W), ratBernWt p₁ p.fst * ratBernWt p₂ p.snd * f (p.fst ∪ p.snd) =
      (∑ p ∈ (Finset.univ : Finset (Finset X × Finset X)).filter
        (fun p => p.fst ∪ p.snd = W), ratBernWt p₁ p.fst * ratBernWt p₂ p.snd) * f W := by
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).right]
  rw [hconst, sum_union_fiber_eq_sum_powerset, ratBernWt_union_fiber]

/-- Monotonicity of `ratBernProb p U` in `p ∈ [0, 1]` for any upward-closed event `U`. -/
theorem ratBernProb_mono_p {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p₁ p₂ : ℚ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    ratBernProb p₁ U ≤ ratBernProb p₂ U := by
  classical
  by_cases h1 : p₁ = 1
  · have h2 : p₂ = 1 := le_antisymm hp₂1 (h1 ▸ hp₁₂)
    rw [h1, h2]
  · have hden : 0 < 1 - p₁ := sub_pos.2 (lt_of_le_of_ne (hp₁₂.trans hp₂1) h1)
    set r : ℚ := (p₂ - p₁) / (1 - p₁)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hp₁₂) hden.le
    have hr1 : r ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcomb : p₁ + r - p₁ * r = p₂ := by
      simp only [r]
      field_simp [hden.ne']
      ring
    have hind : ∀ p, ratBernProb p U =
        ∑ W : Finset X, ratBernWt p W * if W ∈ U then (1 : ℚ) else 0 := fun p => by
      simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [hind p₁, hind p₂, ← hcomb, ← sum_ratBernWt_union p₁ r (fun W => if W ∈ U then 1 else 0)]
    refine sum_le_sum fun W₁ _ => ?_
    have hinner : (if W₁ ∈ U then (1 : ℚ) else 0) ≤
        ∑ W₂ : Finset X, ratBernWt r W₂ * if W₁ ∪ W₂ ∈ U then (1 : ℚ) else 0 := by
      split_ifs with hW₁
      · have heq : ∀ W₂ : Finset X, (if W₁ ∪ W₂ ∈ U then (1 : ℚ) else 0) = 1 := fun W₂ => by
          have hmem : W₁ ∪ W₂ ∈ U := hup W₁ (W₁ ∪ W₂) hW₁ subset_union_left
          simp only [hmem, ↓reduceIte]
        simp only [heq, mul_one]
        simpa only [ratBernProb, ratBernWt] using (ratBernProb_univ (X := X) r).ge
      · refine sum_nonneg fun W₂ _ => mul_nonneg (ratBernWt_nonneg hr0 hr1 W₂) ?_
        split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left hinner (ratBernWt_nonneg hp₁0 (hp₁₂.trans hp₂1) W₁)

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
    have hstep : 1 - (1 - p) ^ (t + 1) = (1 - (1 - p) ^ t) + p * (1 - p) ^ t := by
      rw [pow_succ]; ring
    have hle1 : (1 - p) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
    rw [hstep, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem ratBernProb_union_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - ratBernProb (p + q - p * q) U ≤ (1 - ratBernProb p U) * (1 - ratBernProb q U) := by
  classical
  have hmiss : ∀ r : ℚ, 1 - ratBernProb r U =
      ∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0 := fun r => by
    have htot := ratBernProb_univ (X := X) r
    have hsplit : ratBernProb r (Finset.univ : Finset (Finset X)) =
        ratBernProb r U + ∑ W : Finset X, ratBernWt r W * if W ∉ U then (1 : ℚ) else 0 := by
      simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero]
      rw [← sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset X)) (· ∈ U)]
      congr 1
      · rw [filter_mem_eq_inter, univ_inter]
      · rw [sum_filter]
    linarith
  rw [hmiss (p + q - p * q),
    ← sum_ratBernWt_union p q (fun W => if W ∉ U then (1 : ℚ) else 0),
    hmiss p, hmiss q, sum_mul]
  refine sum_le_sum fun W₁ _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hp0 hp1 W₁)
  rw [mul_sum]
  refine sum_le_sum fun W₂ _ => ?_
  have hw₂ := ratBernWt_nonneg hq0 hq1 W₂
  by_cases h1 : W₁ ∈ U
  · have h12 : W₁ ∪ W₂ ∈ U := hup W₁ (W₁ ∪ W₂) h1 subset_union_left
    simp only [h1, h12, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, le_refl]
  · by_cases h2 : W₂ ∈ U
    · have h12 : W₁ ∪ W₂ ∈ U := hup W₂ (W₁ ∪ W₂) h2 subset_union_right
      simp only [h1, h2, h12, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, le_refl]
    · simp only [h1, h2, not_false_eq_true, ↓reduceIte, one_mul, mul_one]
      split_ifs
      · rw [mul_zero]; exact hw₂
      · rw [mul_one]

private theorem ratBernProb_iter_miss_le {X : Type*} [Fintype X]
    {U : Finset (Finset X)} (hup : ∀ W₁ W₂, W₁ ∈ U → W₁ ⊆ W₂ → W₂ ∈ U)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : ℕ, 1 - ratBernProb (1 - (1 - p) ^ t) U ≤ (1 - ratBernProb p U) ^ t
  | 0 => by
    have h0 : 0 ≤ ratBernProb 0 U := sum_nonneg fun W _ => ratBernWt_nonneg le_rfl zero_le_one W
    simp only [pow_zero, sub_self]
    linarith
  | t + 1 => by
    have ih := ratBernProb_iter_miss_le hup hp0 hp1 t
    set pt : ℚ := 1 - (1 - p) ^ t
    have hpt0 : 0 ≤ pt := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp1) (by linarith))
    have hpt1 : pt ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.2 hp1) t)
    have hcomb : p + pt - p * pt = 1 - (1 - p) ^ (t + 1) := by
      simp only [pt, pow_succ']; ring
    have hstep := hcomb ▸ ratBernProb_union_miss_le hup hp0 hp1 hpt0 hpt1
    have h1mp : 0 ≤ 1 - ratBernProb p U := sub_nonneg.2 (ratBernProb_le_one hp0 hp1 U)
    calc
      1 - ratBernProb (1 - (1 - p) ^ (t + 1)) U
        ≤ (1 - ratBernProb p U) * (1 - ratBernProb pt U) := hstep
      _ ≤ (1 - ratBernProb p U) * (1 - ratBernProb p U) ^ t :=
          mul_le_mul_of_nonneg_left ih h1mp
      _ = (1 - ratBernProb p U) ^ (t + 1) := by rw [pow_succ']

/-- Any nonempty `κ`-spread family (`0 < κ`) is fractionally `κ⁻¹`-spread via the uniform
distribution on `F`. -/
theorem isRatFracSpread_of_isRatSpread {X : Type*} [DecidableEq X]
    {κ : ℚ} {F : Finset (Finset X)} (hne : F.Nonempty) (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    IsRatFracSpread κ⁻¹ F := by
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.2 hne.card_pos
  refine ⟨fun _ => (F.card : ℚ)⁻¹, fun _ _ => inv_nonneg.2 hFpos.le, ?_, fun T => ?_⟩
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hFpos.ne']
  · rw [sum_const, nsmul_eq_mul]
    have hT := hsp T
    have hpow : (0 : ℚ) < κ ^ T.card := pow_pos hκ T.card
    rw [inv_pow]
    calc
      ((F.filter (T ⊆ ·)).card : ℚ) * (F.card : ℚ)⁻¹
        = (κ ^ T.card * ((F.filter (T ⊆ ·)).card : ℚ)) * (κ ^ T.card * (F.card : ℚ))⁻¹ := by
          field_simp [hpow.ne', hFpos.ne']
      _ ≤ (F.card : ℚ) * (κ ^ T.card * (F.card : ℚ))⁻¹ :=
          mul_le_mul_of_nonneg_right hT (inv_nonneg.2 (mul_pos hpow hFpos).le)
      _ = (κ ^ T.card)⁻¹ := by field_simp [hpow.ne', hFpos.ne']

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
  have hdisj : Disjoint (Icc m ℓ) ((Icc m ℓ).image fun r => ℓ - r) := by
    refine disjoint_left.2 fun x hx hxIm => ?_
    obtain ⟨r, hr, hrx⟩ := mem_image.1 hxIm
    have hxm : m ≤ x := (mem_Icc.1 hx).left
    have hrm : m ≤ r := (mem_Icc.1 hr).left
    change ℓ - r = x at hrx
    omega
  have hinj : Set.InjOn (fun r => ℓ - r) (Icc m ℓ) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁le : r₁ ≤ ℓ := (mem_Icc.1 hr₁).right
    have hr₂le : r₂ ≤ ℓ := (mem_Icc.1 hr₂).right
    change ℓ - r₁ = ℓ - r₂ at h
    omega
  have himSum : ∑ r ∈ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r =
      ∑ r ∈ Icc m ℓ, ℓ.choose r := by
    rw [sum_image hinj]
    exact sum_congr rfl fun r hr => Nat.choose_symm (mem_Icc.1 hr).right
  have hsub : Icc m ℓ ∪ (Icc m ℓ).image (fun r => ℓ - r) ⊆ range (ℓ + 1) := by
    intro x hx
    rw [mem_range]
    rcases mem_union.1 hx with hx | hxIm
    · exact Nat.lt_succ_of_le (mem_Icc.1 hx).right
    · obtain ⟨r, _, hrx⟩ := mem_image.1 hxIm
      change ℓ - r = x at hrx
      omega
  calc
    2 * ∑ r ∈ Icc m ℓ, ℓ.choose r
      = (∑ r ∈ Icc m ℓ, ℓ.choose r) +
          (∑ r ∈ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r) := by rw [himSum, two_mul]
    _ = ∑ r ∈ Icc m ℓ ∪ (Icc m ℓ).image (fun r => ℓ - r), ℓ.choose r := (sum_union hdisj).symm
    _ ≤ ∑ r ∈ range (ℓ + 1), ℓ.choose r := sum_le_sum_of_subset hsub
    _ = 2 ^ ℓ := Nat.sum_range_choose ℓ

/-- Uniform Pascal-symmetry bound: `raoStepErr ℓ ≤ 1 / 4` for every `ℓ : ℕ` without casework
tables. -/
private theorem raoStepErr_le_one_fourth (ℓ : ℕ) : raoStepErr ℓ ≤ 1 / 4 := by
  rcases ℓ with _ | ℓ'
  · rw [raoStepErr, show Icc (0 / 2 + 1) 0 = ∅ by decide, sum_empty]
    norm_num
  · set ℓ : ℕ := ℓ' + 1
    set m : ℕ := ℓ / 2 + 1
    have h2sum : 2 * ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ ℓ := two_mul_sum_Icc_choose_le ℓ
    have hpow2 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    have hsum_le : ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := by
      have hnat : ∑ r ∈ Icc m ℓ, ℓ.choose r ≤ 2 ^ (ℓ - 1) := by omega
      exact_mod_cast hnat
    have hexp_le : ℓ - 1 ≤ 2 * (m - 1) := by omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow4_lhs : (2 : ℚ) ^ (2 * (m - 1)) = (4 : ℚ) ^ (m - 1) := by
      rw [pow_mul]; norm_num
    have hpow4_rhs : (1 / 4 : ℚ) ^ m = (1 / 4 : ℚ) ^ (m - 1) * (1 / 4 : ℚ) := by
      conv_lhs => rw [hm_eq, pow_succ]
    calc
      raoStepErr ℓ
        = ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ r := rfl
      _ ≤ ∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ m :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Icc.1 hr).left)
            (Nat.cast_nonneg _)
      _ = (∑ r ∈ Icc m ℓ, (ℓ.choose r : ℚ)) * (1 / 4 : ℚ) ^ m := (sum_mul _ _ _).symm
      _ ≤ (2 : ℚ) ^ (ℓ - 1) * (1 / 4 : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ ≤ (2 : ℚ) ^ (2 * (m - 1)) * (1 / 4 : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp_le) (by positivity)
      _ = (4 : ℚ) ^ (m - 1) * ((1 / 4 : ℚ) ^ (m - 1) * (1 / 4 : ℚ)) := by
          rw [hpow4_lhs, hpow4_rhs]
      _ = ((4 : ℚ) * (1 / 4 : ℚ)) ^ (m - 1) * (1 / 4 : ℚ) := by rw [← mul_assoc, ← mul_pow]
      _ = 1 / 4 := by norm_num

private def raoMinFragments {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun T =>
    Disjoint T W ∧ (W ∪ T) ∈ upperClosure H ∧
      ∀ T' ∈ T.ssubsets, (W ∪ T') ∉ upperClosure H

private theorem exists_raoMinFragment_subset {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W S : Finset X} (hS : S ∈ H) :
    ∃ T ∈ raoMinFragments H W, T ⊆ S := by
  have hmem : S \ W ∈ (S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H) := by
    refine mem_filter.2 ⟨mem_powerset.2 Subset.rfl, mem_filter.2 ⟨mem_univ _, S, hS, ?_⟩⟩
    intro x hx
    by_cases hxW : x ∈ W
    · exact mem_union_left _ hxW
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxW⟩)
  obtain ⟨T, hT, hTmin⟩ := exists_min_image
    ((S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H)) Finset.card ⟨S \ W, hmem⟩
  have hTsub : T ⊆ S \ W := mem_powerset.1 (mem_filter.1 hT).left
  refine ⟨T, mem_filter.2 ⟨mem_univ _, disjoint_sdiff_self_left.mono_left hTsub,
    (mem_filter.1 hT).right, fun T' hT' hup => ?_⟩, hTsub.trans sdiff_subset⟩
  have hT'sub : T' ⊂ T := mem_ssubsets.1 hT'
  have hT'mem : T' ∈ (S \ W).powerset.filter (fun T => (W ∪ T) ∈ upperClosure H) :=
    mem_filter.2 ⟨mem_powerset.2 (hT'sub.subset.trans hTsub), hup⟩
  exact Nat.not_lt_of_ge (hTmin T' hT'mem) (card_lt_card hT'sub)

private theorem raoMinFragment_subset_witness {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {W T S : Finset X} (hT : T ∈ raoMinFragments H W)
    (hS : S ∈ H) (hsub : S ⊆ W ∪ T) : T ⊆ S := by
  obtain ⟨_, _, hmin⟩ := (mem_filter.1 hT).right
  set T' : Finset X := S \ W
  have hT'sub : T' ⊆ T := by
    intro a ha
    obtain ⟨haS, hanW⟩ := mem_sdiff.1 ha
    rcases mem_union.1 (hsub haS) with haW | haT
    · exact absurd haW hanW
    · exact haT
  have hT'up : W ∪ T' ∈ upperClosure H := by
    refine mem_filter.2 ⟨mem_univ _, S, hS, fun a ha => ?_⟩
    by_cases haW : a ∈ W
    · exact mem_union_left _ haW
    · exact mem_union_right _ (mem_sdiff.2 ⟨ha, haW⟩)
  have hTeq : T' = T := by
    by_contra hne
    exact hmin T' (mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨hT'sub, hne⟩)) hT'up
  rw [← hTeq]
  exact sdiff_subset

private theorem ratBernWt_mul_q_pow_eq {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℚ} (hq0 : 0 ≤ q) {W T : Finset X} (hdisj : Disjoint T W) :
    ratBernWt ((4 * q) / (1 + 4 * q)) W * q ^ T.card =
      ratBernWt ((4 * q) / (1 + 4 * q)) (W ∪ T) * (1 / 4 : ℚ) ^ T.card := by
  set p₀ : ℚ := (4 * q) / (1 + 4 * q)
  have hden : 0 < 1 + 4 * q := by linarith
  have h1p₀q : (1 - p₀) * q = (1 / 4 : ℚ) * p₀ := by
    simp only [p₀]
    field_simp [hden.ne']
    ring
  have hcard : (W ∪ T).card = W.card + T.card := card_union_of_disjoint hdisj.symm
  have hUle : (W ∪ T).card ≤ Fintype.card X := card_le_univ _
  have hrem : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by omega
  calc
    ratBernWt p₀ W * q ^ T.card
      = p₀ ^ W.card * (1 - p₀) ^ (Fintype.card X - (W ∪ T).card) *
          ((1 - p₀) * q) ^ T.card := by
        simp only [ratBernWt, hrem, pow_add, mul_pow]; ring
    _ = p₀ ^ W.card * (1 - p₀) ^ (Fintype.card X - (W ∪ T).card) *
          ((1 / 4 : ℚ) * p₀) ^ T.card := by rw [h1p₀q]
    _ = ratBernWt p₀ (W ∪ T) * (1 / 4 : ℚ) ^ T.card := by
        simp only [ratBernWt, hcard, pow_add, mul_pow]; ring

private theorem sum_powerset_filter_quarter_pow_le {X : Type*} {ℓ : ℕ}
    {S : Finset X} (hScard : S.card ≤ ℓ) :
    ∑ T ∈ S.powerset.filter (fun T => ℓ / 2 < T.card), (1 / 4 : ℚ) ^ T.card ≤ raoStepErr ℓ := by
  classical
  have hfib : ∑ T ∈ S.powerset.filter (fun T => ℓ / 2 < T.card), (1 / 4 : ℚ) ^ T.card =
      ∑ r ∈ Icc (ℓ / 2 + 1) S.card, (S.card.choose r : ℚ) * (1 / 4 : ℚ) ^ r := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (ℓ / 2 + 1) S.card)
      (fun T hT => by
        obtain ⟨hTp, hTgt⟩ := mem_filter.1 hT
        exact mem_Icc.2 ⟨hTgt, card_le_card (mem_powerset.1 hTp)⟩)]
    refine sum_congr rfl fun r hr => ?_
    have hrgt : ℓ / 2 < r := (mem_Icc.1 hr).left
    have hflt : (S.powerset.filter (fun T => ℓ / 2 < T.card)).filter (fun T => T.card = r) =
        S.powersetCard r := by
      ext T
      simp only [mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, hc ▸ hrgt⟩, hc⟩⟩
    rw [hflt]
    have hconst : ∑ T ∈ S.powersetCard r, (1 / 4 : ℚ) ^ T.card =
        ∑ _T ∈ S.powersetCard r, (1 / 4 : ℚ) ^ r :=
      sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 hT).right]
    rw [hconst, sum_const, card_powersetCard, nsmul_eq_mul]
  rw [hfib]
  calc
    ∑ r ∈ Icc (ℓ / 2 + 1) S.card, (S.card.choose r : ℚ) * (1 / 4 : ℚ) ^ r
      ≤ ∑ r ∈ Icc (ℓ / 2 + 1) S.card, (ℓ.choose r : ℚ) * (1 / 4 : ℚ) ^ r :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Nat.choose_le_choose r hScard)) (by positivity)
    _ ≤ raoStepErr ℓ := by
        refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
        obtain ⟨hr1, hr2⟩ := mem_Icc.1 hr
        exact mem_Icc.2 ⟨hr1, hr2.trans hScard⟩

private theorem sum_large_raoMinFragments_le {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {H : Finset (Finset X)} (hℓ : ∀ S ∈ H, S.card ≤ ℓ) {q : ℚ} (hq0 : 0 ≤ q) :
    ∑ W : Finset X, ratBernWt ((4 * q) / (1 + 4 * q)) W *
      ∑ T ∈ (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card), q ^ T.card ≤
    ratBernProb ((4 * q) / (1 + 4 * q)) (upperClosure H) * raoStepErr ℓ := by
  classical
  set p₀ : ℚ := (4 * q) / (1 + 4 * q)
  obtain ⟨hp0, hp1, _⟩ := raoLayerP_bounds hq0
  choose χ hχ_mem hχ_sub using fun (U : Finset X) (hU : U ∈ upperClosure H) =>
    (mem_filter.1 hU).right
  set S₁ := (Finset.univ : Finset (Finset X)).sigma
    (fun W => (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card))
  set S₂ := (upperClosure H).attach.sigma
    (fun U => (χ U.val U.property).powerset.filter (fun T => ℓ / 2 < T.card))
  let φ : (Σ _ : Finset X, Finset X) → Finset X × Finset X := fun x => (x.fst ∪ x.snd, x.snd)
  let ψ : (Σ U : {U // U ∈ upperClosure H}, Finset X) → Finset X × Finset X :=
    fun y => (y.fst.val, y.snd)
  let g : Finset X × Finset X → ℚ := fun z => ratBernWt p₀ z.fst * (1 / 4 : ℚ) ^ z.snd.card
  have hφ_inj : Set.InjOn φ S₁ := fun x₁ hx₁ x₂ hx₂ heq => by
    have hd₁ := (mem_filter.1 (mem_filter.1 (mem_sigma.1 hx₁).right).left).right.left
    have hd₂ := (mem_filter.1 (mem_filter.1 (mem_sigma.1 hx₂).right).left).right.left
    have hU : x₁.fst ∪ x₁.snd = x₂.fst ∪ x₂.snd := congrArg Prod.fst heq
    have hT : x₁.snd = x₂.snd := congrArg Prod.snd heq
    have hW : x₁.fst = x₂.fst := by
      rw [← union_sdiff_cancel_right hd₁.symm, ← union_sdiff_cancel_right hd₂.symm, hU, hT]
    exact Sigma.ext hW (heq_of_eq hT)
  have hψ_inj : Set.InjOn ψ S₂ := fun y₁ _ y₂ _ heq =>
    Sigma.ext (Subtype.ext (congrArg Prod.fst heq)) (heq_of_eq (congrArg Prod.snd heq))
  have him_sub : S₁.image φ ⊆ S₂.image ψ := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨hTmin, hTgt⟩ := mem_filter.1 (mem_sigma.1 hx).right
    have hUmem : x.fst ∪ x.snd ∈ upperClosure H := (mem_filter.1 hTmin).right.right.left
    have hsub := raoMinFragment_subset_witness hTmin (hχ_mem _ hUmem) (hχ_sub _ hUmem)
    exact mem_image.2 ⟨⟨⟨x.fst ∪ x.snd, hUmem⟩, x.snd⟩,
      mem_sigma.2 ⟨mem_attach _ _, mem_filter.2 ⟨mem_powerset.2 hsub, hTgt⟩⟩, rfl⟩
  calc
    ∑ W : Finset X, ratBernWt p₀ W *
        ∑ T ∈ (raoMinFragments H W).filter (fun T => ℓ / 2 < T.card), q ^ T.card
      = ∑ x ∈ S₁, ratBernWt p₀ x.fst * q ^ x.snd.card := by
        rw [sum_sigma]; exact sum_congr rfl fun W _ => by rw [mul_sum]
    _ = ∑ x ∈ S₁, g (φ x) := sum_congr rfl fun x hx =>
        ratBernWt_mul_q_pow_eq hq0
          (mem_filter.1 (mem_filter.1 (mem_sigma.1 hx).right).left).right.left
    _ = ∑ z ∈ S₁.image φ, g z := (sum_image hφ_inj).symm
    _ ≤ ∑ z ∈ S₂.image ψ, g z :=
        sum_le_sum_of_subset_of_nonneg him_sub fun z _ _ =>
          mul_nonneg (ratBernWt_nonneg hp0 hp1 z.fst) (by positivity)
    _ = ∑ y ∈ S₂, g (ψ y) := sum_image hψ_inj
    _ = ∑ U ∈ (upperClosure H).attach, ratBernWt p₀ U.val *
          ∑ T ∈ (χ U.val U.property).powerset.filter (fun T => ℓ / 2 < T.card),
            (1 / 4 : ℚ) ^ T.card := by
        rw [sum_sigma]; exact sum_congr rfl fun U _ => by rw [mul_sum]
    _ ≤ ∑ U ∈ (upperClosure H).attach, ratBernWt p₀ U.val * raoStepErr ℓ :=
        sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (sum_powerset_filter_quarter_pow_le (hℓ _ (hχ_mem U.val U.property)))
          (ratBernWt_nonneg hp0 hp1 U.val)
    _ = ratBernProb p₀ (upperClosure H) * raoStepErr ℓ := by
        rw [← sum_mul, sum_attach (upperClosure H) (fun U => ratBernWt p₀ U)]; rfl

private theorem exists_min_qCover {X : Type*} [Finite X] (H : Finset (Finset X)) (q : ℚ) :
    ∃ G : Finset (Finset X),
      (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) ∧
      ∀ G' : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G', T ⊆ S) →
        ∑ T ∈ G, q ^ T.card ≤ ∑ T ∈ G', q ^ T.card := by
  let _ : Fintype X := Fintype.ofFinite X
  classical
  set covs : Finset (Finset (Finset X)) :=
    Finset.univ.filter fun G => ∀ S ∈ H, ∃ T ∈ G, T ⊆ S
  have hne : covs.Nonempty := ⟨H, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, Subset.rfl⟩⟩⟩
  obtain ⟨G, hG, hGmin⟩ := exists_min_image covs (fun G => ∑ T ∈ G, q ^ T.card) hne
  exact ⟨G, (mem_filter.1 hG).right, fun G' hG' => hGmin G' (mem_filter.2 ⟨mem_univ _, hG'⟩)⟩

private theorem rao_upperClosure_split_le {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (k : ℕ) {p₀ pRem : ℚ}
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hpRem0 : 0 ≤ pRem) (hpRem1 : pRem ≤ 1) :
    ratBernProb p₀ (upperClosure H) +
        (∑ W ∈ Finset.univ \ upperClosure H,
          ratBernWt p₀ W *
            ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ k)))) ≤
      ratBernProb (p₀ + pRem - p₀ * pRem) (upperClosure H) := by
  have hind : ∀ p, ratBernProb p (upperClosure H) =
      ∑ W : Finset X, ratBernWt p W * if W ∈ upperClosure H then (1 : ℚ) else 0 := fun p => by
    simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  have hA_eq : ratBernProb p₀ (upperClosure H) =
      ∑ W ∈ upperClosure H, ratBernWt p₀ W *
        ∑ W' : Finset X, ratBernWt pRem W' *
          if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0 := by
    change (∑ W ∈ upperClosure H, ratBernWt p₀ W) = _
    refine sum_congr rfl fun W hW => ?_
    have huniv : ∑ W' : Finset X, ratBernWt pRem W' = 1 := by
      simpa only [ratBernProb, ratBernWt] using ratBernProb_univ (X := X) pRem
    have hif : ∑ W' : Finset X, ratBernWt pRem W' *
        (if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0) = 1 := by
      conv_rhs => rw [← huniv]
      refine sum_congr rfl fun W' _ => ?_
      have hmem := upperClosure_upper H W (W ∪ W') hW subset_union_left
      simp only [hmem, ↓reduceIte, mul_one]
    rw [hif, mul_one]
  have hB_le :
      ∑ W ∈ Finset.univ \ upperClosure H,
          ratBernWt p₀ W *
            ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ k))) ≤
        ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W *
          ∑ W' : Finset X, ratBernWt pRem W' *
            if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0 := by
    refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hp0 hp1 W)
    have hind_sm : ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ k))) =
        ∑ W' : Finset X, ratBernWt pRem W' *
          if W' ∈ upperClosure ((raoMinFragments H W).filter (·.card ≤ k)) then (1 : ℚ) else 0 := by
      simp only [ratBernProb, ratBernWt, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [hind_sm]
    refine sum_le_sum fun W' _ =>
      mul_le_mul_of_nonneg_left ?_ (ratBernWt_nonneg hpRem0 hpRem1 W')
    split_ifs with hW' hWW'
    · rfl
    · obtain ⟨T, hT, hTW'⟩ := (mem_filter.1 hW').right
      have hWT : W ∪ T ∈ upperClosure H := (mem_filter.1 (mem_filter.1 hT).left).right.right.left
      exact absurd (upperClosure_upper H (W ∪ T) (W ∪ W') hWT (union_subset_union_right hTW')) hWW'
    · norm_num
    · rfl
  calc
    ratBernProb p₀ (upperClosure H) +
        ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W *
          ratBernProb pRem (upperClosure ((raoMinFragments H W).filter (·.card ≤ k)))
      ≤ (∑ W ∈ upperClosure H, ratBernWt p₀ W *
            ∑ W' : Finset X, ratBernWt pRem W' *
              if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0) +
          (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W *
            ∑ W' : Finset X, ratBernWt pRem W' *
              if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0) := add_le_add hA_eq.le hB_le
    _ = ∑ W : Finset X, ratBernWt p₀ W *
          ∑ W' : Finset X, ratBernWt pRem W' *
            if W ∪ W' ∈ upperClosure H then (1 : ℚ) else 0 := by
        rw [add_comm, sum_sdiff (subset_univ (upperClosure H))]
    _ = ratBernProb (p₀ + pRem - p₀ * pRem) (upperClosure H) := by
        rw [sum_ratBernWt_union p₀ pRem
          (fun W => if W ∈ upperClosure H then (1 : ℚ) else 0), hind]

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
  · subst hH; exact rao_coverCost_le_empty hcov
  · obtain ⟨S, hS⟩ := ne_empty_iff_nonempty.1 hH
    have hSe : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 (hw S hS))
    have hc : c ≤ 1 := by
      simpa only [sum_singleton, card_empty, pow_zero] using
        hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
    have hU : upperClosure H = Finset.univ := by
      ext W
      simp only [upperClosure, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S, hS, hSe ▸ empty_subset W⟩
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
  have hunion := sum_union_inter (s₁ := G) (s₂ := Hlg) (f := fun T : Finset X => q ^ T.card)
  have hinter_nn : 0 ≤ ∑ T ∈ G ∩ Hlg, q ^ T.card := sum_nonneg fun _ _ => pow_nonneg hq0 _
  linarith [hcov _ hcombCov]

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
  let Hsm : Finset X → Finset (Finset X) :=
    fun W => (raoMinFragments H W).filter (·.card ≤ (w + 1) / 2)
  let Hlg : Finset X → Finset (Finset X) :=
    fun W => (raoMinFragments H W).filter ((w + 1) / 2 < ·.card)
  choose Gopt hGopt_cov hGopt_min using fun W : Finset X => exists_min_qCover (Hsm W) q
  have hsplit_c : c = (∑ W ∈ upperClosure H, ratBernWt p₀ W * c) +
      (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * c) := by
    have huniv : ∑ W : Finset X, ratBernWt p₀ W = 1 := by
      simpa only [ratBernProb, ratBernWt] using ratBernProb_univ (X := X) p₀
    conv_lhs => rw [show c = ∑ W : Finset X, ratBernWt p₀ W * c by rw [← sum_mul, huniv, one_mul]]
    rw [← sum_sdiff (subset_univ (upperClosure H)), add_comm]
  have hterm1 : ∑ W ∈ upperClosure H, ratBernWt p₀ W * c ≤ ratBernProb p₀ (upperClosure H) := by
    calc
      ∑ W ∈ upperClosure H, ratBernWt p₀ W * c
        ≤ ∑ W ∈ upperClosure H, ratBernWt p₀ W * 1 :=
          sum_le_sum fun W _ => mul_le_mul_of_nonneg_left hc1 (ratBernWt_nonneg hp0 hp1 W)
      _ = ratBernProb p₀ (upperClosure H) := by simp only [mul_one, ratBernProb, ratBernWt]
  have h2a : ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * (∑ T ∈ Gopt W, q ^ T.card) ≤
      (5 / 4 : ℚ) * ∑ W ∈ Finset.univ \ upperClosure H,
        ratBernWt p₀ W * ratBernProb pRem (upperClosure (Hsm W)) := by
    rw [mul_sum]
    refine sum_le_sum fun W _ => ?_
    linarith [mul_le_mul_of_nonneg_left (hIH_step W (Gopt W) (hGopt_min W))
      (ratBernWt_nonneg hp0 hp1 W)]
  have h2b : ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card ≤
      (1 / 4 : ℚ) * ratBernProb p₀ (upperClosure H) := by
    have hprob_nn : 0 ≤ ratBernProb p₀ (upperClosure H) :=
      sum_nonneg fun W _ => ratBernWt_nonneg hp0 hp1 W
    calc
      ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card
        ≤ ∑ W : Finset X, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun W _ _ =>
            mul_nonneg (ratBernWt_nonneg hp0 hp1 W) (sum_nonneg fun _ _ => pow_nonneg hq0 _)
      _ ≤ ratBernProb p₀ (upperClosure H) * raoStepErr (w + 1) :=
          sum_large_raoMinFragments_le (ℓ := w + 1) hw hq0
      _ ≤ ratBernProb p₀ (upperClosure H) * (1 / 4 : ℚ) :=
          mul_le_mul_of_nonneg_left (raoStepErr_le_one_fourth (w + 1)) hprob_nn
      _ = (1 / 4 : ℚ) * ratBernProb p₀ (upperClosure H) := mul_comm _ _
  have hcompl : ∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * c ≤
      (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * (∑ T ∈ Gopt W, q ^ T.card)) +
      (∑ W ∈ Finset.univ \ upperClosure H, ratBernWt p₀ W * ∑ T ∈ Hlg W, q ^ T.card) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun W _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (coverCost_le_small_add_large hq0 hcov (hGopt_cov W))
      (ratBernWt_nonneg hp0 hp1 W)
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
      · subst hH; exact rao_coverCost_le_empty hcov
      · set p₀ : ℚ := (4 * q) / (1 + 4 * q)
        obtain ⟨hp0, hp1, h1mp₀⟩ := raoLayerP_bounds hq0
        have hden : 0 < 1 + 4 * q := by linarith
        set pRem : ℚ := 1 - (1 / (1 + 4 * q)) ^ raoRounds ((w + 1) / 2)
        have hbase0 : 0 ≤ (1 / (1 + 4 * q)) := div_nonneg zero_le_one hden.le
        have hbase1 : (1 / (1 + 4 * q)) ≤ 1 := (div_le_one hden).2 (by linarith)
        have hpRem0 : 0 ≤ pRem := sub_nonneg.2 (pow_le_one₀ hbase0 hbase1)
        have hpRem1 : pRem ≤ 1 := sub_le_self 1 (pow_nonneg hbase0 _)
        have hcomb : p₀ + pRem - p₀ * pRem = 1 - (1 / (1 + 4 * q)) ^ raoRounds (w + 1) := by
          have hr : raoRounds (w + 1) = raoRounds ((w + 1) / 2) + 1 := raoRounds_succ w
          have hmul : (1 - p₀) * (1 - pRem) = (1 / (1 + 4 * q)) ^ raoRounds (w + 1) := by
            rw [h1mp₀, hr, pow_succ']; simp only [pRem]; ring
          linarith
        have hc1 : c ≤ 1 := by
          simpa only [sum_singleton, card_empty, pow_zero] using
            hcov {∅} (fun _ _ => ⟨∅, mem_singleton_self _, empty_subset _⟩)
        have hstep := rao_coverCost_split_step hw hq0 hc1 hcov fun W G hGmin =>
          ih ((w + 1) / 2) (by omega) (fun S hS => (mem_filter.1 hS).right) hq0 hGmin
        have hlift := rao_upperClosure_split_le H ((w + 1) / 2) hp0 hp1 hpRem0 hpRem1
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
  have hden : 0 < 1 + 4 * q := by linarith
  have hbase0 : 0 ≤ (1 / (1 + 4 * q)) := div_nonneg zero_le_one hden.le
  have hbase1 : (1 / (1 + 4 * q)) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hp₁0 : 0 ≤ 1 - (1 / (1 + 4 * q)) ^ raoRounds w :=
    sub_nonneg.2 (pow_le_one₀ hbase0 hbase1)
  have hp₁₂ : 1 - (1 / (1 + 4 * q)) ^ raoRounds w ≤
      1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) := by
    have hpow : (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) ≤
        (1 / (1 + 4 * q)) ^ raoRounds w :=
      pow_le_pow_of_le_one hbase0 hbase1 (raoRounds_le_log_succ w)
    linarith
  have hp₂1 : 1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) ≤ 1 :=
    sub_le_self 1 (pow_nonneg hbase0 _)
  have hmono := ratBernProb_mono_p (upperClosure_upper H) hp₁0 hp₁₂ hp₂1
  have hmain := rao_coverCost_le_rounds w hw hq hcov
  linarith

/-- **Clamped `min 1 (4 * (Nat.log 2 w + 1) * q)` Corollary of `rao_coverCost_le`.** -/
theorem rao_coverCost_le_min {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c ≤ (5 / 4 : ℚ) *
      ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  set r₀ : ℚ := (4 * q) / (1 + 4 * q)
  obtain ⟨hr₀0, hr₀1, h1mr⟩ := raoLayerP_bounds hq
  have hp₁0 : 0 ≤ 1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) := by
    rw [← h1mr]
    exact sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hr₀1) (by linarith))
  have hp₁1 : 1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) ≤ 1 := by
    rw [← h1mr]
    exact sub_le_self 1 (pow_nonneg (sub_nonneg.2 hr₀1) _)
  have hr₀_le : r₀ ≤ 4 * q := div_le_self (by linarith) (by linarith)
  have hmul_le : 1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) ≤
      4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q := by
    rw [← h1mr]
    calc
      1 - (1 - r₀) ^ (Nat.log 2 w + 1)
        ≤ ((Nat.log 2 w + 1 : ℕ) : ℚ) * r₀ := one_sub_pow_le_mul hr₀0 hr₀1 _
      _ ≤ ((Nat.log 2 w + 1 : ℕ) : ℚ) * (4 * q) :=
          mul_le_mul_of_nonneg_left hr₀_le (Nat.cast_nonneg _)
      _ = 4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q := by ring
  have hp₁₂ : 1 - (1 / (1 + 4 * q)) ^ (Nat.log 2 w + 1) ≤
      min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q) := le_min hp₁1 hmul_le
  have hmono := ratBernProb_mono_p (upperClosure_upper H) hp₁0 hp₁₂ (min_le_left _ _)
  have hmain := rao_coverCost_le hw hq hcov
  linarith

private theorem one_le_coverCost_of_isRatFracSpread {X : Type*} [DecidableEq X]
    {q : ℚ} {H : Finset (Finset X)} (hsp : IsRatFracSpread q H)
    {G : Finset (Finset X)} (hG : ∀ S ∈ H, ∃ T ∈ G, T ⊆ S) :
    (1 : ℚ) ≤ ∑ T ∈ G, q ^ T.card := by
  obtain ⟨ν, hν0, hν1, hνsp⟩ := hsp
  calc
    (1 : ℚ) = ∑ S ∈ H, ν S := hν1.symm
    _ ≤ ∑ S ∈ H, ∑ T ∈ G with T ⊆ S, ν S := by
        refine sum_le_sum fun S hS => ?_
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
  have hmain := rao_coverCost_le_min hw hq fun _ hG => one_le_coverCost_of_isRatFracSpread hsp hG
  linarith

/-- **Rao Coding-Theoretic Random-Set Hitting Bound (`hit ≥ 4 / 5` at `C = 4`)** for any
nonempty `κ`-spread family `F` of sets of size at most `w` (`0 < κ`), in exact rational
`1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)` density form. -/
theorem rao_ratBernProb_ge_of_isRatSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w)
    {κ : ℚ} (hκ : 0 < κ) (hsp : IsRatSpread κ F) :
    (4 / 5 : ℚ) ≤
      ratBernProb (1 - (κ / (κ + 4)) ^ (Nat.log 2 w + 1)) (upperClosure F) := by
  have hfrac := isRatFracSpread_of_isRatSpread hne hκ hsp
  have hmain := rao_coverCost_le hw (inv_nonneg.2 hκ.le)
    fun _ hG => one_le_coverCost_of_isRatFracSpread hfrac hG
  have hpeq : 1 / (1 + 4 * κ⁻¹) = κ / (κ + 4) := by
    field_simp [hκ.ne']
  rw [hpeq] at hmain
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
  have hq0 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  set p₁ : ℚ := min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹)
  have hp₁0 : 0 ≤ p₁ := le_min zero_le_one (by positivity)
  have hp₁1 : p₁ ≤ 1 := min_le_left _ _
  have hpass : (4 / 5 : ℚ) ≤ ratBernProb p₁ (upperClosure F) :=
    rao_ratBernProb_ge_of_isRatFracSpread hw hq0 (isRatFracSpread_of_isRatSpread hne hκ hsp)
  set pt : ℚ := 1 - (1 - p₁) ^ t
  have hpt0 : 0 ≤ pt := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp₁1) (by linarith))
  have hptle : pt ≤ α := by
    have hmul : (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) ≤ α := by
      have hcast : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) =
          4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
        push_cast; ring
      have hle' : 4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) ≤ α * κ := hcast ▸ hthresh
      calc
        (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹)
          = (4 * (t : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ)) * κ⁻¹ := by ring
        _ ≤ (α * κ) * κ⁻¹ := mul_le_mul_of_nonneg_right hle' hq0
        _ = α := mul_inv_cancel_right₀ hκ.ne' α
    calc
      pt ≤ (t : ℚ) * p₁ := one_sub_pow_le_mul hp₁0 hp₁1 t
      _ ≤ (t : ℚ) * (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ α := hmul
  have hmono := ratBernProb_mono_p (upperClosure_upper F) hpt0 hptle hα1
  have hmiss := ratBernProb_iter_miss_le (upperClosure_upper F) hp₁0 hp₁1 t
  have hmiss1 : 1 - ratBernProb p₁ (upperClosure F) ≤ 1 / 5 := by linarith
  have hmiss0 : 0 ≤ 1 - ratBernProb p₁ (upperClosure F) :=
    sub_nonneg.2 (ratBernProb_le_one hp₁0 hp₁1 _)
  have hpow : (1 - ratBernProb p₁ (upperClosure F)) ^ t ≤ (1 / 5 : ℚ) ^ t :=
    pow_le_pow_left₀ hmiss0 hmiss1 t
  linarith

end Cslib.SetFamily
