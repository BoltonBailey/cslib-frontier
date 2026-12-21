/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.BernoulliPMF
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Alweiss–Lovett–Wu–Zhang improved sunflower lemma via Shannon entropy

A family `F` of finite sets is *`κ`-spread* (`Cslib.IsSpread`) if every subset `T` is contained in
at most `κ ^ (-#T) · #F` members of `F`, written division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). (Unlike
`Cslib.Probability.Spread.IsSpread`, which uses Talagrand's small-parameter `q`-spread convention
on real mass functions over a `[Fintype ι]` ground set, `Cslib.IsSpread` uses the ALWZ
large-parameter `κ ≥ 1` division-free convention on finite families `F : Finset (Finset α)` over an
arbitrary ground type `α`.)

The **Alweiss–Lovett–Wu–Zhang spread lemma** ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4 for uniform fixed-size subsets) states that
for a nonempty `κ`-spread family of sets of size at most `w` with `κ ≥ spreadThreshold r w`, a
`1 / r`-random subset `W` of the ground set contains a member of `F` with probability strictly
greater than `1 - 1 / r` (`Cslib.spread_lemma`). A union bound over a uniformly random `r`-coloring
then yields `r` pairwise disjoint sets (`Cslib.exists_pairwiseDisjoint_of_isSpread`,
[AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2).

Passing to a maximal heavy link reduces any `w`-uniform family of size exceeding
`improvedSunflowerBound r w = (spreadThreshold r w) ^ w` to a `spreadThreshold r w`-spread family
of nonempty sets, proving the **Alweiss–Lovett–Wu–Zhang improved sunflower lemma**
(`Cslib.containsSunflower_of_improvedSunflowerBound_lt`, [AlweissLovettWuZhang2021], Section 1;
[Rao2020], Theorem 1) with base `Θ(r · log(r w) · log(r · log(r w)))` — strictly improving the
`r`-dependence of [AlweissLovettWuZhang2021] (`(C r ^ 3 log w log log w) ^ w`) and exponentially
smaller in `w` than the Erdős–Rado factorial bound `(r - 1) ^ w * w!` (`Cslib.sunflowerBound`,
[ErdosRado1960], Theorem), as certified by
`Cslib.improvedSunflowerBound_lt_sunflowerBound_eventually`.

## Proof architecture

We use a two-stage uniform-density Shannon-entropy variant of the spread-lemma proof (after
[AlweissLovettWuZhang2021], [Rao2020], and Tao's Shannon-entropy exposition):

1. **One-round entropy contraction (`one_round_entropy_shrink`):** Given an indexed family
   `A : ι → Finset α` with `κ ^ #T * #{i | T ⊆ A i} ≤ |ι|` and an independent `q`-random subset
   `W ~ bernoulliSubsetPMF q`, let `S*(Z)` be a minimum-cardinality member `A j ⊆ Z` and
   `nextSet W i := S*(W ∪ A i) \ W`. Combining the chain rule
   (`PMF.entropy_chain_rule_deterministic`), Gibbs's inequality
   (`PMF.entropy_le_sum_mul_surprisal`), product entropy (`PMF.entropy_pi`), and `κ`-spreadness on
   `T = A i ∩ S*(W ∪ A i)` yields
   `𝔼_{W, i}[#(nextSet W i)] · log₂ κ ≤ 𝔼_i[#(A i)] · log₂(2 / q)`.
2. **Multi-round iteration (`multi_round_spread_miss_prob_le`):** Because `nextSet W i ⊆ A i` and
   `nextSet W i ∪ W` contains some `A j`, iterating `m` independent layers of density `q` preserves
   `κ`-spreadness with the exact same `κ` and contracts expected residual size by
   `(log₂(2 / q) / log₂ κ) ^ m`. Setting `q = 1 - (1 - 1 / r) ^ (1 / m)` makes the union of the `m`
   layers have the *exact* law `bernoulliSubsetPMF (1 / r)` without an auxiliary monotone coupling,
   and Markov's inequality bounds the miss probability below `1 / r`.
3. **Coloring & maximal-link reduction:** A uniform `r`-coloring `c : α → Fin r` has marginal
   `bernoulliSubsetPMF (1 / r)` on every color class, yielding `r` pairwise disjoint petals; taking
   a maximal heavy subset `T` lifts this to an `r`-sunflower with core `T` for any `w`-uniform
   family (and via size pigeonhole to any family of sets of size at most `w`).

## Scope

This module proves the spread lemma and improved sunflower lemma with the explicit computable
threshold `spreadThreshold r w = 16 * r * s * L`, where `s = Nat.clog 2 (2 * r * max 1 w)` and
`L = 2 * Nat.clog 2 (4 * r * max 1 s)`, achieving the `Θ(r log(r w) log(r log(r w)))` base and
exponentially beating `Cslib.sunflowerBound` as `w → ∞`. Because the one-round contraction
conditions on `T = A i ∩ S*(W ∪ A i)` with a single uniform layer density `q`, it retains the inner
`L = Θ(log(r log(r w)))` factor; sharper bounds removing the iterated logarithm (such as Rao's
`(C r log(r w)) ^ w` or the `O(r log w)` sharpening) can build directly on the reusable reductions
`Cslib.exists_pairwiseDisjoint_of_isSpread_fin_lift`,
`Cslib.containsSunflower_of_pow_lt_of_spread_disjoint`, and
`Cslib.containsSunflower_of_forall_card_le_of_uniform`.

## Main definitions

* `Cslib.IsSpread`: `κ`-spreadness of a finite set family ([AlweissLovettWuZhang2021], Section 1 /
  arXiv:1908.08483 Definition 1.10, omitting `|F| ≥ κ ^ w` as in [Rao2020]).
* `Cslib.bernoulliSubsetPMF`: `q`-random subset of a finite ground type.
* `Cslib.spreadThreshold`, `Cslib.improvedSunflowerBound`: explicit computable ALWZ spread
  threshold and sunflower size bound.

## Main results

* `Cslib.bernoulliSubsetPMF_apply`, `Cslib.bernoulliSubsetPMF_bind_union`: point-mass formula and
  independent union-of-layers identity for `Cslib.bernoulliSubsetPMF`.
* `Cslib.multi_round_spread_miss_prob_le`: general `m`-round spread miss-probability bound
  `(log₂(2 / q) / log₂ κ) ^ m · w` for any `κ`-spread family of sets of size at most `w`.
* `Cslib.spread_lemma`: **Alweiss–Lovett–Wu–Zhang spread lemma** ([AlweissLovettWuZhang2021],
  Section 1 / arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4) — a `1 / r`-random subset
  contains a member of any `(spreadThreshold r w)`-spread family of sets of size at most `w` with
  probability strictly greater than `1 - 1 / r`.
* `Cslib.exists_pairwiseDisjoint_of_isSpread_fin_lift`: lifts any finite-ground-type `κ`-spread
  pairwise-disjoint extractor to an arbitrary ground type `α`.
* `Cslib.exists_pairwiseDisjoint_of_isSpread`: every `(spreadThreshold r w)`-spread family of
  nonempty sets of size at most `w` contains `r` pairwise disjoint sets ([AlweissLovettWuZhang2021],
  Section 1 / arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2).
* `Cslib.containsSunflower_of_pow_lt_of_spread_disjoint`: maximal heavy-link reduction from any
  `κ`-spread pairwise-disjoint extractor to the sunflower lemma for `w`-uniform families exceeding
  `κ ^ w` sets.
* `Cslib.containsSunflower_of_forall_card_le_of_uniform`: non-uniform size-pigeonhole reduction
  from any monotone uniform sunflower bound `B k` to `(w + 1) * B w`.
* `Cslib.containsSunflower_of_improvedSunflowerBound_lt`: **Alweiss–Lovett–Wu–Zhang improved
  sunflower lemma** ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1) for `w`-uniform
  families of size strictly exceeding `improvedSunflowerBound r w`.
* `Cslib.containsSunflower_of_forall_card_le_improved`: corollary for non-uniform families of sets
  of size at most `w` exceeding `(w + 1) * improvedSunflowerBound r w`.
* `Cslib.improvedSunflowerBound_lt_sunflowerBound_eventually`: asymptotic domination over the
  Erdős–Rado bound `Cslib.sunflowerBound` ([ErdosRado1960], Theorem) for every `2 ≤ r`.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved Bounds for the Sunflower
  Lemma*][AlweissLovettWuZhang2021], Section 1 (arXiv:1908.08483, Theorem 1.4, Definition 1.5,
  Lemma 1.6, Definition 1.10)
* [A. Rao, *Coding for Sunflowers*][Rao2020], Theorem 1, Lemma 2, and Lemma 4
* [P. Erdős, R. Rado, *Intersection Theorems for Systems of Sets*][ErdosRado1960], Theorem
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Cslib

open Probability
open scoped Cslib.Probability.PMF

/-! ### Section 1: Spread families and explicit ALWZ parameters -/

section Definitions

variable {α : Type*} [DecidableEq α]

/-- A family `F` of finite sets is **`κ`-spread** if every subset `T` is contained in at most
`κ ^ (-#T) · #F` members of `F`, stated division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). -/
@[expose] def IsSpread (κ : ℝ) (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, κ ^ T.card * (F.filter fun S => T ⊆ S).card ≤ F.card

/-- Spreadness is antitone in `κ` for `0 ≤ κ₁ ≤ κ₂`. -/
theorem IsSpread.mono {κ₁ κ₂ : ℝ} {F : Finset (Finset α)} (hκ : 0 ≤ κ₁) (hle : κ₁ ≤ κ₂)
    (h : IsSpread κ₂ F) : IsSpread κ₁ F := fun T =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hle T.card) (Nat.cast_nonneg _)).trans (h T)

/-- Equivalent negative-exponent form of `κ`-spreadness for `0 < κ`. -/
theorem IsSpread.card_filter_le {κ : ℝ} {F : Finset (Finset α)} (h : IsSpread κ F)
    (hκ : 0 < κ) (T : Finset α) :
    ((F.filter fun S => T ⊆ S).card : ℝ) ≤ κ ^ (-(T.card : ℤ)) * F.card := by
  have hpos : 0 < κ ^ T.card := pow_pos hκ T.card
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h T

/-- Explicit computable ALWZ spread threshold
`κ(r, w) = 16 · r · s · L = Θ(r log(r w) log(r log(r w)))`, where
`s = ⌈log₂(2 r · max 1 w)⌉` and `L = 2 · ⌈log₂(4 r · max 1 s)⌉`. -/
@[expose] def spreadThreshold (r w : ℕ) : ℕ :=
  let s := Nat.clog 2 (2 * r * max 1 w)
  16 * r * s * (2 * Nat.clog 2 (4 * r * max 1 s))

/-- Explicit ALWZ improved sunflower bound `spreadThreshold r w ^ w`. -/
@[expose] def improvedSunflowerBound (r w : ℕ) : ℕ :=
  spreadThreshold r w ^ w

end Definitions

/-! ### Section 2: Bernoulli subset laws and union-of-layers identity -/

section BernoulliSubset

variable {α : Type*} [Fintype α]

private theorem mem_support_bernoulliSubsetPMF {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (Z : Finset α) :
    Z ∈ (bernoulliSubsetPMF q).support :=
  (PMF.mem_support_iff _ _).mpr fun h0 => by
    have hpos : 0 < (q : ℝ) ^ Z.card * (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) :=
      mul_pos (pow_pos hq0 _) (pow_pos (sub_pos.mpr hq1) _)
    linarith [bernoulliSubsetPMF_apply q Z, show (bernoulliSubsetPMF q Z).toReal = 0 by simp [h0]]

private theorem entropy_bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) :
    PMF.entropy (bernoulliSubsetPMF (α := α) q) =
      (Fintype.card α : ℝ) * (Real.binEntropy q / Real.log 2) := by
  classical
  rw [bernoulliSubsetPMF_eq_map, PMF.entropy_map_of_injective _ BitString.supportEquiv.injective,
    BitString.bernoulliPMF, PMF.entropy_pi]
  simp [PMF.entropy_coin]

private theorem expect_card_union_bernoulliSubsetPMF [DecidableEq α]
    (q : Set.Icc (0 : ℝ) 1) (A : Finset α) :
    ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal * ((W ∪ A).card : ℝ) =
      (q : ℝ) * Fintype.card α + (1 - (q : ℝ)) * A.card := by
  rw [sum_bernoulliSubsetPMF_mul]
  have hcard (w : α → Bool) :
      ((Finset.univ.filter (fun a => w a = true) ∪ A).card : ℝ) =
        ∑ a : α, if (w a = true ∨ a ∈ A) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp
  simp_rw [hcard, BitString.bernoulliAverage_sum]
  have hterm (a : α) :
      BitString.bernoulliAverage (ι := α) q (fun w => if (w a = true ∨ a ∈ A) then 1 else 0) =
        if a ∈ A then 1 else (q : ℝ) := by
    by_cases ha : a ∈ A <;>
      simp [ha, BitString.bernoulliAverage_const, BitString.bernoulliAverage_coordinate]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_of_subset (Finset.subset_univ A), Finset.filter_notMem_eq_sdiff,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
    Nat.cast_sub (Finset.card_le_univ A)]
  ring

/-- The union of two independent Bernoulli random subsets with densities `q₁` and `q₂` is a
Bernoulli random subset with density `1 - (1 - q₁)(1 - q₂)`. -/
theorem bernoulliSubsetPMF_bind_union [DecidableEq α] (q₁ q₂ : Set.Icc (0 : ℝ) 1) :
    ((bernoulliSubsetPMF (α := α) q₁).bind fun W₁ =>
      (bernoulliSubsetPMF (α := α) q₂).map fun W₂ => W₁ ∪ W₂) =
      bernoulliSubsetPMF (α := α)
        ⟨1 - (1 - q₁) * (1 - q₂),
          ⟨by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2],
           by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2]⟩⟩ := by
  ext W
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  let score (V : Finset α) : ℝ := if V = W then 1 else 0
  have mass (μ : PMF (Finset α)) : (μ W).toReal = ∑ V, (μ V).toReal * score V := by
    simp [score, mul_ite]
  simp_rw [mass, PMF.sum_bind_mul, PMF.sum_map_mul, sum_bernoulliSubsetPMF_mul,
    ← Finset.filter_or, ← Bool.or_eq_true]
  rw [BitString.bernoulliAverage_union _ _
    (fun x : α → Bool => score (Finset.univ.filter fun i => x i = true))]
  congr 1
  ring

end BernoulliSubset

/-! ### Section 3: One-round Shannon-entropy contraction -/

section EntropyContraction

/-- Deterministically picks a minimum-cardinality member `A j ⊆ Z` whenever at least one exists
(falling back to `∅` otherwise). -/
private noncomputable def minSubMember {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) (Z : Finset α) : Finset α :=
  let cands := Finset.univ.filter fun j : ι => A j ⊆ Z
  if h : cands.Nonempty then
    A (Classical.choose (Finset.exists_min_image cands (fun j => (A j).card) h))
  else ∅

private theorem minSubMember_subset_and_card_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) {Z : Finset α} {i : ι} (hi : A i ⊆ Z) :
    minSubMember A Z ⊆ Z ∧ (minSubMember A Z).card ≤ (A i).card ∧
      ∃ j : ι, minSubMember A Z = A j := by
  have hne : (Finset.univ.filter fun j : ι => A j ⊆ Z).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image _ (fun j => (A j).card) hne)
  rw [minSubMember, dite_eq_left hne]
  exact ⟨(Finset.mem_filter.mp hspec.1).2,
    hspec.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), _, rfl⟩

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

private noncomputable def bernoulliIdxJoint (q : Set.Icc (0 : ℝ) 1) : PMF (Finset α × ι) :=
  (bernoulliSubsetPMF q).bind fun W => (PMF.uniformOfFintype ι).map fun i => (W, i)

private theorem bernoulliIdxJoint_apply_toReal (q : Set.Icc (0 : ℝ) 1) (W : Finset α) (i : ι) :
    (bernoulliIdxJoint q (W, i)).toReal =
      (bernoulliSubsetPMF q W).toReal * (Fintype.card ι : ℝ)⁻¹ := by
  rw [bernoulliIdxJoint, PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  simp [PMF.uniformOfFintype_apply]

private theorem entropy_bernoulliIdxJoint (q : Set.Icc (0 : ℝ) 1) :
    PMF.entropy (bernoulliIdxJoint (α := α) (ι := ι) q) =
      PMF.entropy (bernoulliSubsetPMF (α := α) q) + PMF.entropy (PMF.uniformOfFintype ι) := by
  unfold bernoulliIdxJoint
  exact PMF.entropy_prod _ _

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem surprisal_bernoulliSubsetPMF {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (Z : Finset α) :
    PMF.surprisal (bernoulliSubsetPMF (α := α) q) Z =
      (Fintype.card α : ℝ) * Real.logb 2 (1 / (1 - (q : ℝ))) +
      (Z.card : ℝ) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  rw [PMF.surprisal, bernoulliSubsetPMF_apply, ← Real.rpow_natCast (1 - (q : ℝ)),
    Nat.cast_sub (Finset.card_le_univ Z)]
  real_log [Real.logb]

private theorem expect_card_union_bernoulliIdxJoint (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    ∑ Z : Finset α,
        (((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) Z).toReal * (Z.card : ℝ) =
      (q : ℝ) * Fintype.card α +
      (1 - (q : ℝ)) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) := by
  have hcardι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.sum_map_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [bernoulliIdxJoint_apply_toReal, mul_right_comm _ (Fintype.card ι : ℝ)⁻¹,
    ← Finset.sum_mul, expect_card_union_bernoulliSubsetPMF, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Gibbs's inequality step: `H(W ∪ A i) - H(W) ≤ (1 - q) E[#(A i)] log₂((1 - q) / q)`. -/
private theorem entropy_union_sub_le {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (A : ι → Finset α) :
    PMF.entropy ((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) -
        PMF.entropy (bernoulliSubsetPMF (α := α) q) ≤
      (1 - (q : ℝ)) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
        Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  have hg := PMF.entropy_le_sum_mul_surprisal (p := (bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2)
    (q := bernoulliSubsetPMF (α := α) q) fun Z _ => mem_support_bernoulliSubsetPMF hq0 hq1 Z
  simp_rw [surprisal_bernoulliSubsetPMF hq0 hq1, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul, PMF.sum_toReal, one_mul, expect_card_union_bernoulliIdxJoint] at hg
  have hbe : Real.binEntropy (q : ℝ) / Real.log 2 =
      Real.logb 2 (1 / (1 - (q : ℝ))) + (q : ℝ) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    real_log [Real.logb]
  rw [entropy_bernoulliSubsetPMF, hbe]
  linarith

/-- Bijection between subsets of `B : Finset α` and Boolean indicators `B → Bool`. -/
private def subsetEquivBoolFun {α : Type*} [DecidableEq α] (B : Finset α) :
    {S : Finset α // S ⊆ B} ≃ (B → Bool) where
  toFun S a := decide (a.val ∈ S.val)
  invFun f :=
    ⟨(Finset.univ.filter fun a : B => f a = true).map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hx => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.property⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, decide_eq_true_eq]
    exact ⟨fun ⟨_, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, S.property hx⟩, hx, rfl⟩⟩
  right_inv f := funext fun a => by
    simp [Finset.mem_filter]

private theorem entropy_inter_bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) (B : Finset α) :
    PMF.entropy ((bernoulliSubsetPMF q).map fun W => W ∩ B) =
      (B.card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) := by
  classical
  let restrictBool (w : α → Bool) : B → Bool := fun a => w a.val
  have hfac : ((bernoulliSubsetPMF q).map fun W => W ∩ B) =
      ((PMF.pi fun _ : α => PMF.coin q).map restrictBool).map
        (Subtype.val ∘ (subsetEquivBoolFun B).symm) := by
    simp only [bernoulliSubsetPMF_eq_map, BitString.bernoulliPMF, PMF.map_comp]
    congr 1
    funext w
    ext x
    simp only [Function.comp_apply, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, BitString.supportEquiv_apply, subsetEquivBoolFun, Equiv.coe_fn_symm_mk,
      Finset.mem_map, Function.Embedding.coeFn_mk, restrictBool]
    exact ⟨fun ⟨hwx, hxb⟩ => ⟨⟨x, hxb⟩, hwx, rfl⟩, fun ⟨⟨_, hyb⟩, hwy, h⟩ => h ▸ ⟨hwy, hyb⟩⟩
  have hrestrict_law :
      (PMF.pi fun _ : α => PMF.coin q).map restrictBool = PMF.pi fun _ : B => PMF.coin q := by
    convert PMF.pi_map_restrict (· ∈ B) (fun _ : α => PMF.coin q)
  rw [hfac, hrestrict_law, PMF.entropy_map_of_injective _
    (Subtype.val_injective.comp (subsetEquivBoolFun B).symm.injective), PMF.entropy_pi]
  simp [PMF.entropy_coin]

private theorem conditionalEntropy_union_self_single_le (q : Set.Icc (0 : ℝ) 1) (B : Finset α) :
    PMF.conditionalEntropy ((bernoulliSubsetPMF q).map fun W => (W ∪ B, W)) ≤
      (B.card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) := by
  let μW : PMF (Finset α) := bernoulliSubsetPMF q
  have hinj : Function.Injective (fun W : Finset α => (W ∪ B, W ∩ B)) := fun W₁ W₂ h => by
    ext a
    by_cases ha : a ∈ B
    · simpa [ha] using Finset.ext_iff.mp (Prod.mk.inj h).2 a
    · simpa [ha] using Finset.ext_iff.mp (Prod.mk.inj h).1 a
  have hce : PMF.conditionalEntropy (μW.map fun W => (W ∪ B, W)) =
      PMF.conditionalEntropy (μW.map fun W => (W ∪ B, W ∩ B)) := by
    simp only [PMF.conditionalEntropy, PMF.map_comp,
      PMF.entropy_map_of_injective μW fun _ _ h => (Prod.mk.inj h).2,
      PMF.entropy_map_of_injective μW hinj]
    rfl
  rw [hce]
  refine (PMF.conditionalEntropy_le_entropy_map_snd _).trans_eq ?_
  rw [PMF.map_comp]
  exact entropy_inter_bernoulliSubsetPMF q B

private theorem entropy_union_idx_eq (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.entropy ((bernoulliIdxJoint q).map fun p => (p.1 ∪ A p.2, p.2)) =
      PMF.entropy (PMF.uniformOfFintype ι) +
        ∑ i : ι, (PMF.uniformOfFintype ι i).toReal *
          PMF.entropy ((bernoulliSubsetPMF q).map fun W => W ∪ A i) := by
  have hswap : ((bernoulliIdxJoint q).map fun p => (p.1 ∪ A p.2, p.2)) =
      ((PMF.uniformOfFintype ι).bind fun i =>
        ((bernoulliSubsetPMF q).map fun W => W ∪ A i).map fun Z => (i, Z)).map Prod.swap := by
    simp only [bernoulliIdxJoint, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      Prod.swap_prod_mk]
    exact PMF.bind_comm _ _ _
  rw [hswap, PMF.entropy_map_of_injective _ Prod.swap_injective, PMF.entropy_bind_pair]

/-- Conditional entropy of `(W, i)` given `(W ∪ A i, i)` is at most `E[#(A i)] * h₂(q)`. -/
private theorem conditionalEntropy_union_self_le (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.conditionalEntropy ((bernoulliIdxJoint q).map fun p => ((p.1 ∪ A p.2, p.2), p)) ≤
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
        (Real.binEntropy (q : ℝ) / Real.log 2) := by
  let μW : PMF (Finset α) := bernoulliSubsetPMF q
  let μI : PMF ι := PMF.uniformOfFintype ι
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  have hstep :
      PMF.conditionalEntropy (joint.map fun p => ((p.1 ∪ A p.2, p.2), p)) =
        ∑ i : ι, (μI i).toReal * PMF.conditionalEntropy (μW.map fun W => (W ∪ A i, W)) := by
    simp only [PMF.conditionalEntropy, PMF.map_comp, mul_sub, Finset.sum_sub_distrib,
      PMF.entropy_map_of_injective joint fun _ _ h => (Prod.mk.inj h).2,
      PMF.entropy_map_of_injective μW fun _ _ h => (Prod.mk.inj h).2,
      ← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have h1 : (joint.map (Prod.fst ∘ fun p => ((p.1 ∪ A p.2, p.2), p))) =
        joint.map fun p => (p.1 ∪ A p.2, p.2) := rfl
    have h2 (i : ι) : (μW.map (Prod.fst ∘ fun W => (W ∪ A i, W))) =
        μW.map fun W => W ∪ A i := rfl
    simp_rw [h1, h2, joint, entropy_bernoulliIdxJoint, entropy_union_idx_eq]
    ring
  rw [hstep]
  simp_rw [μI, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, PMF.conditionalEntropy (μW.map fun W => (W ∪ A i, W))
      ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ((A i).card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          conditionalEntropy_union_self_single_le q (A i)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

private theorem conditionalEntropy_map_le_sum {γ β₁ β₂ : Type*} [Fintype β₁] [Finite β₂]
    (μ : PMF γ) (f : γ → β₁) (g : γ → β₂) (B : β₁ → ℝ)
    (hB : ∀ a ∈ (μ.map f).support,
      PMF.entropy (PMF.conditionalSnd (μ.map fun x => (f x, g x)) a) ≤ B a) :
    PMF.conditionalEntropy (μ.map fun x => (f x, g x)) ≤
      ∑ a : β₁, ((μ.map f) a).toReal * B a := by
  let := Fintype.ofFinite β₂
  rw [PMF.conditionalEntropy_eq_sum, PMF.map_comp]
  dsimp only [Function.comp_def]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ (μ.map f).support
  · exact mul_le_mul_of_nonneg_left (hB a ha) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem conditionalEntropy_minSubInter_le (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.conditionalEntropy
        ((bernoulliIdxJoint q).map fun p => (p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2))) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ) := by
  classical
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZ (p : Finset α × ι) : Finset α := p.1 ∪ A p.2
  let fT (p : Finset α × ι) : Finset α := A p.2 ∩ minSubMember A (fZ p)
  have hfst : (joint.map fun p => (fZ p, fT p)).map Prod.fst = joint.map fZ := by
    rw [PMF.map_comp]
    rfl
  have hB (Z : Finset α) (hZ : Z ∈ (joint.map fZ).support) :
      PMF.entropy (PMF.conditionalSnd (joint.map fun p => (fZ p, fT p)) Z) ≤
        ((minSubMember A Z).card : ℝ) := by
    have hsupp : (PMF.conditionalSnd (joint.map fun p => (fZ p, fT p)) Z).support ⊆
        (minSubMember A Z).powerset := fun T hT => by
      rw [PMF.mem_support_conditionalSnd_iff _ _ (hfst.symm ▸ hZ), PMF.mem_support_map_iff] at hT
      obtain ⟨p, _, hp⟩ := hT
      rw [Finset.mem_coe, Finset.mem_powerset, ← (Prod.mk.inj hp).2, ← (Prod.mk.inj hp).1]
      exact Finset.inter_subset_right
    simpa only [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] using
      PMF.entropy_le_logb_card_of_support_subset _ hsupp
  calc PMF.conditionalEntropy (joint.map fun p => (fZ p, fT p))
      ≤ ∑ Z : Finset α, ((joint.map fZ) Z).toReal * ((minSubMember A Z).card : ℝ) :=
        conditionalEntropy_map_le_sum joint fZ fT (fun Z => ((minSubMember A Z).card : ℝ)) hB
    _ = ∑ p : Finset α × ι, (joint p).toReal * ((minSubMember A (fZ p)).card : ℝ) :=
        PMF.sum_map_mul joint fZ fun Z => ((minSubMember A Z).card : ℝ)
    _ ≤ ∑ p : Finset α × ι, (joint p).toReal * ((A p.2).card : ℝ) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (minSubMember_subset_and_card_le A Finset.subset_union_right).2.1)
          ENNReal.toReal_nonneg
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [joint, bernoulliIdxJoint_apply_toReal, mul_assoc, ← Finset.sum_mul,
          PMF.sum_toReal, one_mul, ← Finset.mul_sum]

private theorem conditionalEntropy_idx_given_union_inter_le {κ : ℝ} (hκ : 1 < κ)
    (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α)
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι) :
    PMF.conditionalEntropy
        ((bernoulliIdxJoint q).map fun p =>
          ((p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2)), p.2)) ≤
      Real.logb 2 (Fintype.card ι) -
        (∑ p : Finset α × ι, (bernoulliIdxJoint q p).toReal *
          ((A p.2 ∩ minSubMember A (p.1 ∪ A p.2)).card : ℝ)) * Real.logb 2 κ := by
  classical
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZT (p : Finset α × ι) : Finset α × Finset α :=
    (p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2))
  have hfst : (joint.map fun p => (fZT p, p.2)).map Prod.fst = joint.map fZT := by
    rw [PMF.map_comp]
    rfl
  have hB (zt : Finset α × Finset α) (hzt : zt ∈ (joint.map fZT).support) :
      PMF.entropy (PMF.conditionalSnd (joint.map fun p => (fZT p, p.2)) zt) ≤
        Real.logb 2 (Fintype.card ι) - (zt.2.card : ℝ) * Real.logb 2 κ := by
    let sT : Finset ι := Finset.univ.filter fun i : ι => zt.2 ⊆ A i
    have hsupp : (PMF.conditionalSnd (joint.map fun p => (fZT p, p.2)) zt).support ⊆ sT :=
      fun i hi => by
        rw [PMF.mem_support_conditionalSnd_iff _ _ (hfst.symm ▸ hzt), PMF.mem_support_map_iff] at hi
        obtain ⟨p, _, hp⟩ := hi
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ i,
          congrArg Prod.snd (Prod.mk.inj hp).1 ▸ (Prod.mk.inj hp).2 ▸ Finset.inter_subset_left⟩
    obtain ⟨i₀, hi₀⟩ := (PMF.conditionalSnd _ zt).support_nonempty
    have hsT_pos : (0 : ℝ) < sT.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hsupp hi₀⟩)
    have hκpos : 0 < κ ^ zt.2.card := pow_pos (by linarith) _
    have h1 := Real.logb_le_logb_of_le one_lt_two (mul_pos hκpos hsT_pos) (hspread zt.2)
    rw [Real.logb_mul hκpos.ne' hsT_pos.ne', Real.logb_pow] at h1
    linarith [PMF.entropy_le_logb_card_of_support_subset _ hsupp]
  refine (conditionalEntropy_map_le_sum joint fZT Prod.snd _ hB).trans_eq ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, PMF.sum_toReal, one_mul,
    PMF.sum_map_mul]
  rfl

private theorem expect_nextSet_le_inter (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    (∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((minSubMember A (W ∪ A i) \ W).card : ℝ))) ≤
      ∑ p : Finset α × ι,
        (bernoulliIdxJoint q p).toReal * ((A p.2 ∩ minSubMember A (p.1 ∪ A p.2)).card : ℝ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun W _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [bernoulliIdxJoint_apply_toReal, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_))
    (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [Finset.mem_sdiff] at hx
  exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp
    ((minSubMember_subset_and_card_le A Finset.subset_union_right).1 hx.1)).resolve_left hx.2,
    hx.1⟩

/-- **One-round entropy contraction ([AlweissLovettWuZhang2021], [Rao2020]):**
Given an indexed family `A : ι → Finset α` satisfying `κ ^ #T * #{i | T ⊆ A i} ≤ |ι|` for all `T`,
and a `q`-random subset `W ~ bernoulliSubsetPMF q` (`0 < q < 1`), replacing `A i` with
`minSubMember A (W ∪ A i) \ W` contracts the average set size by `log₂(2 / q) / log₂ κ`. -/
private theorem one_round_entropy_shrink {κ : ℝ} (hκ : 1 < κ)
    {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (A : ι → Finset α)
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι) :
    (∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
        ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ((minSubMember A (W ∪ A i) \ W).card : ℝ))) * Real.logb 2 κ ≤
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) * Real.logb 2 (2 / (q : ℝ)) := by
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZ (p : Finset α × ι) : Finset α := p.1 ∪ A p.2
  let fT (p : Finset α × ι) : Finset α := A p.2 ∩ minSubMember A (fZ p)
  have hchain := PMF.entropy_chain_rule_deterministic joint fZ Prod.snd
  have hent_joint : PMF.entropy joint =
      PMF.entropy (bernoulliSubsetPMF (α := α) q) + Real.logb 2 (Fintype.card ι) := by
    rw [entropy_bernoulliIdxJoint, PMF.entropy_uniform]
  have hq_cancel :
      (1 - (q : ℝ)) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) +
        Real.binEntropy (q : ℝ) / Real.log 2 + 1 = Real.logb 2 (2 / (q : ℝ)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    real_log [Real.logb]
  have hcomb :
      (∑ p : Finset α × ι, (joint p).toReal * ((fT p).card : ℝ)) * Real.logb 2 κ ≤
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) * Real.logb 2 (2 / (q : ℝ)) := by
    rw [← hq_cancel]
    have hsum := add_le_add (add_le_add (entropy_union_sub_le hq0 hq1 A)
      (conditionalEntropy_union_self_le q A))
      (add_le_add (conditionalEntropy_minSubInter_le q A)
        (conditionalEntropy_idx_given_union_inter_le hκ q A hspread))
    have hsub := PMF.conditionalEntropy_le_add_conditionalEntropy joint fZ fT Prod.snd
    linarith
  exact (mul_le_mul_of_nonneg_right (expect_nextSet_le_inter q A) hlogκ.le).trans hcomb

end EntropyContraction

/-! ### Section 4: Multi-round iteration and the ALWZ / Rao spread lemma -/

section SpreadLemma

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem multi_round_shrink_support_step {ι : Type*} [Fintype ι]
    {A : ι → Finset α} {ν₀ : PMF (Finset α × (ι → Finset α))} {q : Set.Icc (0 : ℝ) 1}
    (hinv₀ : ∀ p ∈ ν₀.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1)
    {p' : Finset α × (ι → Finset α)}
    (hp' : p' ∈ (ν₀.bind fun p => (bernoulliSubsetPMF q).map
      fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)).support)
    (i : ι) :
    p'.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p'.2 i ∪ p'.1 := by
  supp_cases hp' with ⟨p, hp₀, W, _, rfl⟩
  have hsub := minSubMember_subset_and_card_le p.2 (Z := W ∪ p.2 i) (i := i)
    Finset.subset_union_right
  have hsub_p : minSubMember p.2 (W ∪ p.2 i) \ W ⊆ p.2 i := fun x hx => by
    rw [Finset.mem_sdiff] at hx
    exact (Finset.mem_union.mp (hsub.1 hx.1)).resolve_left hx.2
  obtain ⟨j, hj⟩ := hsub.2.2
  obtain ⟨_, k, hk⟩ := hinv₀ p hp₀ j
  refine ⟨hsub_p.trans (hinv₀ p hp₀ i).1, k, hk.trans fun x hx => ?_⟩
  rw [Finset.mem_union] at hx ⊢
  rcases hx with hxj | hxp1
  · by_cases hxW : x ∈ W
    · exact Or.inr (Finset.mem_union_right _ hxW)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hj ▸ hxj, hxW⟩)
  · exact Or.inr (Finset.mem_union_left _ hxp1)

private theorem multi_round_shrink_expect_step {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 1 < κ) {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {A : ι → Finset α}
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι)
    {ν₀ : PMF (Finset α × (ι → Finset α))}
    (hinv₀ : ∀ p ∈ ν₀.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1) :
    ∑ p' : Finset α × (ι → Finset α),
        ((ν₀.bind fun p => (bernoulliSubsetPMF q).map
          fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)) p').toReal *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p'.2 i).card : ℝ)) ≤
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
        ∑ p : Finset α × (ι → Finset α),
          (ν₀ p).toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) := by
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  rw [PMF.sum_bind_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [PMF.sum_map_mul, mul_left_comm]
  by_cases hp : p ∈ ν₀.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hsp_p (T : Finset α) :
        κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ p.2 i).card ≤ Fintype.card ι := by
      have hle_filt : (Finset.univ.filter fun i : ι => T ⊆ p.2 i).card ≤
          (Finset.univ.filter fun i : ι => T ⊆ A i).card :=
        Finset.card_le_card fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.trans (hinv₀ p hp i).1⟩
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle_filt)
        (pow_nonneg (by linarith) _)).trans (hspread T)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogκ, mul_comm (Real.logb 2 (2 / (q : ℝ)))]
    exact one_round_entropy_shrink hκ hq0 hq1 p.2 hsp_p
  · rw [PMF.mem_support_iff, not_not] at hp
    simp [hp]

/-- Iterated `m`-round random-layer residual contraction for an indexed family `A : ι → Finset α`.
Produces a `PMF` over `(W, A')` where `W` has exact law `bernoulliSubsetPMF (1 - (1 - q) ^ m)`,
every `A' i ⊆ A i`, every `A' i ∪ W` contains some `A j`, and the expected average cardinality
of `A' i` is at most `(log₂(2 / q) / log₂ κ) ^ m * 𝔼_i[#(A i)]`. -/
private theorem multi_round_shrink_exists {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 1 < κ) {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∀ (m : ℕ) (A : ι → Finset α),
      (∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
        Fintype.card ι) →
      ∃ (ν : PMF (Finset α × (ι → Finset α))),
        ν.map Prod.fst = bernoulliSubsetPMF ⟨1 - (1 - (q : ℝ)) ^ m,
          ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)),
           sub_le_self _ (pow_nonneg (by linarith) m)⟩⟩ ∧
        (∀ p ∈ ν.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1) ∧
        ∑ p : Finset α × (ι → Finset α),
            (ν p).toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) ≤
          (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ m *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ))
  | 0, A, _ => by
    refine ⟨PMF.pure (∅, A), ?_, ?_, ?_⟩
    · ext Z
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [PMF.pure_map, bernoulliSubsetPMF_apply]
      rcases eq_or_ne Z ∅ with rfl | hZ
      · simp
      · simp [hZ, zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hZ))]
    · rintro p hp i
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨Finset.Subset.rfl, i, Finset.subset_union_left⟩
    · rw [pow_zero, one_mul, Finset.sum_eq_single (∅, A)]
      · simp
      · intro p _ hp
        simp [PMF.pure_apply, hp]
      · simp
  | m + 1, A, hspread => by
    have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
    have hlog2q : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
      Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith)
    obtain ⟨ν₀, hfst₀, hinv₀, hexp₀⟩ := multi_round_shrink_exists hκ hq0 hq1 m A hspread
    let ν : PMF (Finset α × (ι → Finset α)) :=
      ν₀.bind fun p => (bernoulliSubsetPMF q).map
        fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)
    refine ⟨ν, ?_, fun _ hp' i => multi_round_shrink_support_step hinv₀ hp' i, ?_⟩
    · have h1 : ν.map Prod.fst =
          (ν₀.map Prod.fst).bind fun W₁ => (bernoulliSubsetPMF q).map fun W₂ => W₁ ∪ W₂ := by
        simp only [ν, PMF.map_bind, PMF.map_comp, PMF.bind_map]
        rfl
      rw [h1, hfst₀, bernoulliSubsetPMF_bind_union]
      congr 1
      ext
      simp only [pow_succ]
      ring
    · exact (multi_round_shrink_expect_step hκ hq0 hq1 hspread hinv₀).trans
        ((mul_le_mul_of_nonneg_left hexp₀ (div_nonneg hlog2q hlogκ.le)).trans_eq
          (by rw [pow_succ', mul_assoc]))

private theorem miss_prob_le_expect_card {F : Finset (Finset α)} (hFne : F.Nonempty)
    {ν : PMF (Finset α × (F → Finset α))}
    (hinv : ∀ p ∈ ν.support, ∀ i : F, p.2 i ⊆ i.val ∧ ∃ j : F, j.val ⊆ p.2 i ∪ p.1) :
    ((ν.map Prod.fst).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤
      ∑ p : Finset α × (F → Finset α),
        (ν p).toReal * ((Fintype.card F : ℝ)⁻¹ * ∑ i : F, ((p.2 i).card : ℝ)) := by
  have : Nonempty F := hFne.coe_sort
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.sum_map_mul]
  simp only [Set.mem_ofPred_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ ν.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hno : ∀ S ∈ F, ¬ S ⊆ p.1
    · rw [ite_eq_left hno, le_inv_mul_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_one]
      calc (Fintype.card F : ℝ) = ∑ _i : F, (1 : ℝ) := by simp
        _ ≤ ∑ i : F, ((p.2 i).card : ℝ) := Finset.sum_le_sum fun i _ => by
            have hne : (p.2 i).Nonempty := by
              by_contra hempty
              obtain ⟨j, hj⟩ := (hinv p hp i).2
              rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.empty_union] at hj
              exact hno j.val j.property hj
            exact_mod_cast hne.card_pos
    · rw [ite_eq_right hno]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · rw [PMF.mem_support_iff, not_not] at hp
    simp [hp]

omit [DecidableEq α] in
private theorem miss_prob_bernoulliSubsetPMF_one {F : Finset (Finset α)} (hFne : F.Nonempty) :
    ((bernoulliSubsetPMF (α := α) ⟨1, ⟨zero_le_one, le_rfl⟩⟩).toOuterMeasure
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal = 0 := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_eq_zero fun W _ => ?_
  by_cases hW : W = Finset.univ
  · obtain ⟨S, hSF⟩ := hFne
    simp [show ¬ (∀ T ∈ F, ¬ T ⊆ W) from fun h => h S hSF (hW ▸ Finset.subset_univ S)]
  · have hlt : W.card < Fintype.card α :=
      lt_of_le_of_ne (Finset.card_le_univ W) fun h => hW (Finset.eq_univ_of_card W h)
    rw [bernoulliSubsetPMF_apply]
    simp [zero_pow (by omega : Fintype.card α - W.card ≠ 0)]

omit [DecidableEq α] in
private theorem miss_prob_eq_zero_of_card_zero {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hF0 : ∀ S ∈ F, S.card ≤ 0) (p : Set.Icc (0 : ℝ) 1) :
    ((bernoulliSubsetPMF (α := α) p).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal =
      0 := by
  obtain ⟨S, hSF⟩ := hFne
  have hempty : {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun W hW => hW S hSF (Finset.card_eq_zero.mp (Nat.le_zero.mp (hF0 S hSF)) ▸
      Finset.empty_subset W)
  simp [hempty]

omit [DecidableEq α] in
private theorem hit_prob_add_miss_prob (p : Set.Icc (0 : ℝ) 1) (F : Finset (Finset α)) :
    ((bernoulliSubsetPMF (α := α) p).toOuterMeasure {W : Finset α | ∃ S ∈ F, S ⊆ W}).toReal +
      ((bernoulliSubsetPMF (α := α) p).toOuterMeasure
        {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal = 1 := by
  have hcompl : ({W : Finset α | ∃ S ∈ F, S ⊆ W} : Set (Finset α))ᶜ =
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
    ext W
    simp
  rw [← hcompl]
  exact PMF.toOuterMeasure_toReal_add_compl _ _

/-- **General `m`-round spread miss-probability bound:** for any nonempty `κ`-spread family `F`
of sets of size at most `w`, `1 < κ`, `0 < q ≤ 1`, and `m : ℕ`, a Bernoulli random subset of
density `1 - (1 - q) ^ m` misses every member of `F` with probability at most
`(log₂(2 / q) / log₂ κ) ^ m · w`. -/
theorem multi_round_spread_miss_prob_le {F : Finset (Finset α)} (hFne : F.Nonempty)
    {w m : ℕ} (hFw : ∀ S ∈ F, S.card ≤ w) {κ : ℝ} (hκ : 1 < κ) (hspread : IsSpread κ F)
    {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) :
    ((bernoulliSubsetPMF ⟨1 - (1 - (q : ℝ)) ^ m,
        ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2)
           (sub_le_self _ q.property.1)),
         sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩⟩).toOuterMeasure
        {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ m * (w : ℝ) := by
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  have hlog2q : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
    Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith [q.property.2])
  rcases eq_or_lt_of_le q.property.2 with hq1 | hq1
  · set pₘ : Set.Icc (0 : ℝ) 1 := ⟨1 - (1 - (q : ℝ)) ^ m,
      ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self _ q.property.1)),
       sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ 0 * (w : ℝ) = (w : ℝ) by simp]
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · rw [miss_prob_eq_zero_of_card_zero hFne hFw, Nat.cast_zero]
      · have hle1 : ((bernoulliSubsetPMF (α := α) pₘ).toOuterMeasure
            {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤ 1 := by
          linarith [hit_prob_add_miss_prob (α := α) pₘ F,
            ENNReal.toReal_nonneg (a := (bernoulliSubsetPMF (α := α) pₘ).toOuterMeasure
              {W : Finset α | ∃ S ∈ F, S ⊆ W})]
        exact hle1.trans (by exact_mod_cast hw)
    · have hp1 : pₘ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ :=
        Subtype.ext (by simp [pₘ, hq1, zero_pow hm.ne'])
      rw [hp1, miss_prob_bernoulliSubsetPMF_one hFne]
      exact mul_nonneg (pow_nonneg (div_nonneg hlog2q hlogκ.le) m) (Nat.cast_nonneg w)
  have : Nonempty F := hFne.coe_sort
  have hspA (T : Finset α) :
      κ ^ T.card * (Finset.univ.filter fun i : F => T ⊆ i.val).card ≤ Fintype.card F := by
    have hcard_eq : (Finset.univ.filter fun i : F => T ⊆ i.val).card =
        (F.filter fun S => T ⊆ S).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩, rfl⟩)
    rw [hcard_eq, Fintype.card_coe]
    exact hspread T
  obtain ⟨ν, hfst, hinv, hexp⟩ := multi_round_shrink_exists hκ hq0 hq1 m Subtype.val hspA
  have havg_le_w : (Fintype.card F : ℝ)⁻¹ * ∑ i : F, ((i.val).card : ℝ) ≤ (w : ℝ) := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc ∑ i : F, ((i.val).card : ℝ) ≤ ∑ _i : F, (w : ℝ) :=
          Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hFw i.val i.property)
      _ = (Fintype.card F : ℝ) * w := by simp
  rw [← hfst]
  exact (miss_prob_le_expect_card hFne hinv).trans
    (hexp.trans (mul_le_mul_of_nonneg_left havg_le_w (pow_nonneg (div_nonneg hlog2q hlogκ.le) m)))

/-- Elementary bound `2 k ≤ 2 ^ k` for all `k ≥ 2`. -/
private theorem two_mul_le_two_pow : ∀ {k : ℕ}, 2 ≤ k → 2 * k ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := two_mul_le_two_pow (k := k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega

private theorem one_sub_inv_pos {r : ℕ} (hr : 2 ≤ r) : 0 < 1 - 1 / (r : ℝ) := by
  have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hr)
  linarith

private theorem one_sub_inv_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ 1 - 1 / (L : ℝ) :=
  sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hL) (Nat.cast_nonneg _))

private theorem layerDensity_ge_inv_mul {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    1 / ((r : ℝ) * m) ≤ 1 - (1 - 1 / (r : ℝ)) ^ ((m : ℝ)⁻¹) := by
  have h1r_pos : 0 < 1 - 1 / (r : ℝ) := one_sub_inv_pos hr
  have hinv_le1 : 1 / ((r : ℝ) * m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    cast_nlinarith [hr, hm]
  have hbern : 1 - 1 / (r : ℝ) ≤ (1 - 1 / ((r : ℝ) * m)) ^ m := by
    have h1 := one_add_mul_le_pow (a := -(1 / ((r : ℝ) * m))) (by linarith) m
    have hsimp : 1 + (m : ℝ) * (-(1 / ((r : ℝ) * m))) = 1 - 1 / (r : ℝ) := by
      field_simp [(by positivity : (r : ℝ) ≠ 0), (Nat.cast_ne_zero.mpr hm.ne')]
      ring
    linarith [h1, show (1 + -(1 / ((r : ℝ) * m))) ^ m = (1 - 1 / ((r : ℝ) * m)) ^ m by ring]
  have hrp := Real.rpow_le_rpow h1r_pos.le hbern (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one] at hrp
  linarith

private theorem one_sub_inv_pow_le_half {L : ℕ} (hL : 1 ≤ L) :
    (1 - 1 / (L : ℝ)) ^ L ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hL with rfl | hL2
  · norm_num
  have h1L : 0 < 1 - 1 / (L : ℝ) := one_sub_inv_pos hL2
  have h1 : 1 - 1 / (L : ℝ) ≤ Real.exp (-(1 / (L : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (L : ℝ)))]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  real_log [h1, he]

private def spreadOuterRounds (r w : ℕ) : ℕ :=
  Nat.clog 2 (2 * r * max 1 w)

private def spreadInnerRounds (r w : ℕ) : ℕ :=
  2 * Nat.clog 2 (4 * r * max 1 (spreadOuterRounds r w))

private def spreadRounds (r w : ℕ) : ℕ :=
  spreadOuterRounds r w * spreadInnerRounds r w

private theorem spreadThreshold_params_ge {r w : ℕ} (hr : 2 ≤ r) :
    2 ≤ spreadOuterRounds r w ∧ 8 ≤ spreadInnerRounds r w ∧ 0 < spreadRounds r w ∧
      2 * r * spreadRounds r w ≤ 2 ^ spreadInnerRounds r w ∧
      (spreadThreshold r w : ℝ) = 8 * (2 * (r : ℝ) * spreadRounds r w) := by
  set s := spreadOuterRounds r w
  set k := Nat.clog 2 (4 * r * max 1 s)
  have hs_ge : 2 ≤ s :=
    le_trans (by decide : 2 ≤ Nat.clog 2 4)
      (Nat.clog_mono_right 2 (by have : 1 ≤ max 1 w := le_max_left 1 w; nlinarith))
  have hk_ge : 4 ≤ k :=
    le_trans (by decide : 4 ≤ Nat.clog 2 16)
      (Nat.clog_mono_right 2
        (by have : 2 ≤ max 1 s := le_trans hs_ge (le_max_right 1 s); nlinarith))
  have hL_ge : 8 ≤ spreadInnerRounds r w := Nat.mul_le_mul_left 2 hk_ge
  refine ⟨hs_ge, hL_ge, Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · have h1 : 4 * r * s ≤ 2 ^ k :=
      (Nat.mul_le_mul_left _ (le_max_right 1 s)).trans (Nat.le_pow_clog one_lt_two _)
    calc 2 * r * spreadRounds r w = (2 * r * s) * (2 * k) := by
          simp only [spreadRounds, spreadInnerRounds, s, k]
          ring
      _ ≤ (4 * r * s) * (2 * k) := Nat.mul_le_mul_right (2 * k) (by nlinarith)
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 (two_mul_le_two_pow (by omega))
      _ = 2 ^ spreadInnerRounds r w := by simp only [spreadInnerRounds, two_mul, pow_add, k, s]
  · simp only [spreadThreshold, spreadRounds, spreadOuterRounds, spreadInnerRounds,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem one_lt_spreadThreshold_real {r w : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) < (spreadThreshold r w : ℝ) := by
  obtain ⟨_, _, hm_pos, _, hκ_eq⟩ := spreadThreshold_params_ge (w := w) hr
  rw [hκ_eq]
  cast_nlinarith [hr, hm_pos]

private theorem spreadThreshold_log_ratio_le {r w : ℕ} (hr : 2 ≤ r) {q_val : ℝ} (hq0 : 0 < q_val)
    (hq_ge : 1 / ((r : ℝ) * spreadRounds r w) ≤ q_val) :
    Real.logb 2 (2 / q_val) / Real.logb 2 (spreadThreshold r w : ℝ) ≤
      1 - 1 / (spreadInnerRounds r w : ℝ) := by
  obtain ⟨_, hL_ge, hm_pos, h2rm_le, hκ_eq⟩ := spreadThreshold_params_ge (w := w) hr
  have hLpos : (0 : ℝ) < spreadInnerRounds r w := by positivity
  have h2q_le : 2 / q_val ≤ 2 * (r : ℝ) * spreadRounds r w := by
    rw [div_le_iff₀ hq0]
    have hmul := mul_le_mul_of_nonneg_left hq_ge
      (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) * spreadRounds r w)
    have h1 : 2 * (r : ℝ) * spreadRounds r w * (1 / ((r : ℝ) * spreadRounds r w)) = 2 := by
      field_simp [(by positivity : (r : ℝ) ≠ 0), (Nat.cast_ne_zero.mpr hm_pos.ne')]
    linarith
  have hlog2q_le_L : Real.logb 2 (2 / q_val) ≤ (spreadInnerRounds r w : ℝ) := by
    have hle : 2 * (r : ℝ) * spreadRounds r w ≤ (2 : ℝ) ^ spreadInnerRounds r w := by
      exact_mod_cast h2rm_le
    real_log [Real.logb, h2q_le.trans hle]
  have hlogκ_ge : Real.logb 2 (2 / q_val) + 3 ≤ Real.logb 2 (spreadThreshold r w : ℝ) := by
    have h8 : (2 : ℝ) ^ 3 * (2 / q_val) ≤ (spreadThreshold r w : ℝ) := by
      rw [hκ_eq]
      linarith
    real_log [Real.logb, h8]
  rw [div_le_iff₀ (Real.logb_pos one_lt_two (one_lt_spreadThreshold_real hr))]
  have h1 : Real.logb 2 (2 / q_val) ≤
      (1 - 1 / (spreadInnerRounds r w : ℝ)) * (Real.logb 2 (2 / q_val) + 3) := by
    have hdiv_nn : 0 ≤ (3 * (spreadInnerRounds r w : ℝ) - Real.logb 2 (2 / q_val) - 3) /
        (spreadInnerRounds r w : ℝ) :=
      div_nonneg (by cast_linarith [hL_ge, hlog2q_le_L]) hLpos.le
    have hdiff : (1 - 1 / (spreadInnerRounds r w : ℝ)) * (Real.logb 2 (2 / q_val) + 3) -
        Real.logb 2 (2 / q_val) =
        (3 * (spreadInnerRounds r w : ℝ) - Real.logb 2 (2 / q_val) - 3) /
          (spreadInnerRounds r w : ℝ) := by
      field_simp [hLpos.ne']
      ring
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hlogκ_ge (one_sub_inv_nonneg (by omega)))

private theorem spreadThreshold_miss_bound_lt_inv {r w : ℕ} (hr : 2 ≤ r) {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq_ge : 1 / ((r : ℝ) * spreadRounds r w) ≤ (q : ℝ)) :
    (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 (spreadThreshold r w : ℝ)) ^ spreadRounds r w *
        (w : ℝ) <
      1 / (r : ℝ) := by
  obtain ⟨_, hL_ge, _, _, _⟩ := spreadThreshold_params_ge (w := w) hr
  have hlogκ_pos : 0 < Real.logb 2 (spreadThreshold r w : ℝ) :=
    Real.logb_pos one_lt_two (one_lt_spreadThreshold_real hr)
  have hlog2q_nn : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
    Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith [q.property.2])
  have hpow_m :
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 (spreadThreshold r w : ℝ)) ^ spreadRounds r w ≤
        (1 / 2 : ℝ) ^ spreadOuterRounds r w :=
    (pow_le_pow_left₀ (div_nonneg hlog2q_nn hlogκ_pos.le)
      (spreadThreshold_log_ratio_le hr hq0 hq_ge) _).trans <| by
      rw [show spreadRounds r w = spreadInnerRounds r w * spreadOuterRounds r w from
        mul_comm _ _, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (one_sub_inv_nonneg (by omega)) _)
        (one_sub_inv_pow_le_half (by omega)) _
  have h2s : 2 * r * w ≤ 2 ^ spreadOuterRounds r w :=
    (Nat.mul_le_mul_left _ (le_max_right 1 w)).trans (Nat.le_pow_clog one_lt_two _)
  have hfinal : (1 / 2 : ℝ) ^ spreadOuterRounds r w * (w : ℝ) ≤ 1 / (2 * (r : ℝ)) := by
    rw [one_div_pow, one_div, inv_mul_le_iff₀ (pow_pos (by norm_num) _),
      mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    cast_linarith [h2s]
  have hstrict : 1 / (2 * (r : ℝ)) < 1 / (r : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [(by positivity : (0 : ℝ) < r)]
  exact (mul_le_mul_of_nonneg_right hpow_m (Nat.cast_nonneg w)).trans_lt (hfinal.trans_lt hstrict)

/-- **The Alweiss–Lovett–Wu–Zhang Spread Lemma** ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4 for uniform fixed-size subsets): if `F` is
a nonempty `(spreadThreshold r w)`-spread family of sets of size at most `w` (`1 ≤ r`), then a
`1 / r`-random subset of the ground type `α` contains a member of `F` with probability strictly
greater than `1 - 1 / r`. -/
theorem spread_lemma {r w : ℕ} (hr : 1 ≤ r) {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    1 - 1 / (r : ℝ) <
      ((bernoulliSubsetPMF ⟨1 / (r : ℝ),
          ⟨by positivity,
            by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩).toOuterMeasure
        {W : Finset α | ∃ S ∈ F, S ⊆ W}).toReal := by
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg _)⟩⟩
  suffices hlt : ((bernoulliSubsetPMF (α := α) p_r).toOuterMeasure
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal < 1 / (r : ℝ) by
    linarith [hit_prob_add_miss_prob (α := α) p_r F]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hp1 : p_r = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext (by simp [p_r])
    rw [hp1, miss_prob_bernoulliSubsetPMF_one hFne]
    norm_num
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [miss_prob_eq_zero_of_card_zero hFne hFw]
    positivity
  have hm_pos : 0 < spreadRounds r w := (spreadThreshold_params_ge (w := w) hr2).2.2.1
  have h1r_pos : 0 < 1 - 1 / (r : ℝ) := one_sub_inv_pos hr2
  have hpow_lt := Real.rpow_lt_one h1r_pos.le
    (by linarith [div_pos one_pos (by positivity : (0 : ℝ) < r)])
    (inv_pos.mpr (Nat.cast_pos.mpr hm_pos))
  have hpow_pos := Real.rpow_pos_of_pos h1r_pos ((spreadRounds r w : ℝ)⁻¹)
  let q : Set.Icc (0 : ℝ) 1 :=
    ⟨1 - (1 - 1 / (r : ℝ)) ^ ((spreadRounds r w : ℝ)⁻¹), ⟨by linarith, by linarith⟩⟩
  have hq0 : 0 < (q : ℝ) := sub_pos.mpr hpow_lt
  have h1sub_pow : 1 - (1 - (q : ℝ)) ^ spreadRounds r w = 1 / (r : ℝ) := by
    have h1q : 1 - (q : ℝ) = (1 - 1 / (r : ℝ)) ^ ((spreadRounds r w : ℝ)⁻¹) := by simp [q]
    rw [h1q, ← Real.rpow_natCast, ← Real.rpow_mul h1r_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
    ring
  have hmain := multi_round_spread_miss_prob_le (q := q) hFne hFw
    (one_lt_spreadThreshold_real hr2) hspread hq0 (m := spreadRounds r w)
  rw [show (⟨1 - (1 - (q : ℝ)) ^ spreadRounds r w, _⟩ : Set.Icc (0 : ℝ) 1) = p_r from
    Subtype.ext h1sub_pow] at hmain
  exact hmain.trans_lt (spreadThreshold_miss_bound_lt_inv hr2 hq0
    (layerDensity_ge_inv_mul hr2 hm_pos))

private theorem uniform_coloring_marginal_eq_bernoulliSubsetPMF {r : ℕ} [Nonempty (Fin r)]
    (hr : 1 ≤ r) (j : Fin r) :
    (PMF.uniformOfFintype (α → Fin r)).map (fun c => Finset.univ.filter fun a => c a = j) =
      bernoulliSubsetPMF ⟨1 / (r : ℝ),
        ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩ := by
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg _)⟩⟩
  have hcoord :
      (PMF.uniformOfFintype (Fin r)).map (fun k => decide (k = j)) = PMF.coin p_r := by
    have htrue : ((PMF.uniformOfFintype (Fin r)).map (fun k => decide (k = j))) true =
        PMF.coin p_r true := by
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
      · simp [PMF.uniformOfFintype_apply, PMF.coin_apply_toReal, p_r]
      · intro k _ hkj
        simp [hkj]
      · simp
    ext b
    cases b with
    | true => exact htrue
    | false =>
      have hsum₁ := ((PMF.uniformOfFintype (Fin r)).map (fun k => decide (k = j))).tsum_coe
      have hsum₂ := (PMF.coin p_r).tsum_coe
      rw [tsum_bool, htrue] at hsum₁
      rw [tsum_bool] at hsum₂
      exact (ENNReal.add_left_inj (PMF.apply_ne_top _ true)).mp (hsum₁.trans hsum₂.symm)
  have h1 : (PMF.uniformOfFintype (α → Fin r)).map (fun c a => decide (c a = j)) =
      PMF.pi fun _ : α => PMF.coin p_r := by
    rw [← PMF.pi_uniformOfFintype,
      ← PMF.pi_map (fun _ : α => PMF.uniformOfFintype (Fin r))
        (fun (_ : α) (k : Fin r) => decide (k = j))]
    simp_rw [hcoord]
  have h2 : (fun c : α → Fin r => Finset.univ.filter fun a => c a = j) =
      (fun w : α → Bool => Finset.univ.filter fun a => w a = true) ∘
        (fun c a => decide (c a = j)) := by
    funext c
    ext a
    simp
  rw [h2, ← PMF.map_comp, h1, bernoulliSubsetPMF_eq_map, BitString.bernoulliPMF]
  rfl

private theorem exists_coloring_hitting_all_classes {r w : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFw : ∀ S ∈ F, S.card ≤ w)
    (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ c : α → Fin r, ∀ j : Fin r, ∃ S ∈ F, S ⊆ Finset.univ.filter fun a => c a = j := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, by rw [div_le_one hr_pos]; exact_mod_cast hr⟩⟩
  let colorClass (c : α → Fin r) (j : Fin r) : Finset α := Finset.univ.filter fun a => c a = j
  have hmiss_lt (j : Fin r) :
      ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
        {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal < 1 / (r : ℝ) := by
    have heq :
        (PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j} =
        (bernoulliSubsetPMF p_r).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
      rw [← uniform_coloring_marginal_eq_bernoulliSubsetPMF hr j,
        _root_.PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    linarith [spread_lemma hr hFne hFw hspread, hit_prob_add_miss_prob (α := α) p_r F]
  by_contra hall
  push Not at hall
  have huniv :
      (⋃ j ∈ (Finset.univ : Finset (Fin r)),
        {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun c => by simpa only [Set.mem_iUnion, Finset.mem_univ,
      Set.mem_ofPred_eq, exists_true_left] using hall c
  have hbad_sum :
      (1 : ℝ) ≤ ∑ j : Fin r,
        ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal := by
    have hub := PMF.toOuterMeasure_toReal_biUnion_finset_le (PMF.uniformOfFintype (α → Fin r))
      Finset.univ (fun j => {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j})
    rw [huniv, PMF.toOuterMeasure_apply_toReal] at hub
    simpa only [Set.mem_univ, ite_true, PMF.sum_toReal] using hub
  have hlt_one :
      ∑ j : Fin r,
        ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal < 1 :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hmiss_lt j).trans_eq
      (by simp [mul_inv_cancel₀ hr_pos.ne'])
  linarith

private theorem exists_pairwiseDisjoint_of_isSpread_finite {α : Type*} [Finite α] [DecidableEq α]
    {r w : ℕ} (hr : 1 ≤ r) {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hFpos : ∀ S ∈ F, S.Nonempty) (hFw : ∀ S ∈ F, S.card ≤ w)
    (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  let := Fintype.ofFinite α
  obtain ⟨c, hc⟩ := exists_coloring_hitting_all_classes hr hFne hFw hspread
  choose S hSF hSsub using hc
  have hdisj_color {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
      Disjoint (Finset.univ.filter fun a => c a = j₁) (Finset.univ.filter fun a => c a = j₂) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hS_inj : Function.Injective S := fun j₁ j₂ heq => by_contra fun hne => by
    obtain ⟨a, ha⟩ := hFpos (S j₁) (hSF j₁)
    exact Finset.disjoint_left.mp (hdisj_color hne) (hSsub j₁ ha) (hSsub j₂ (heq ▸ ha))
  refine ⟨Finset.univ.image S, fun _ hX => ?_, ?_, fun _ hX _ hY hXY => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX
    exact hSF j
  · rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    exact (hdisj_color fun h => hXY (congrArg S h)).mono (hSsub j₁) (hSsub j₂)

end SpreadLemma

/-! ### Section 5: The Alweiss–Lovett–Wu–Zhang improved sunflower lemma -/

section ImprovedSunflower

variable {α : Type*} [DecidableEq α]

private theorem map_subtype_eq_self {U S : Finset α} (hS : S ⊆ U) :
    (S.subtype (· ∈ U)).map (Function.Embedding.subtype (· ∈ U)) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
  exact ⟨fun ⟨_, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, hS hx⟩, hx, rfl⟩⟩

private theorem isSpread_restrict_image {κ : ℝ} {F : Finset (Finset α)}
    (hspread : IsSpread κ F) :
    let U : Finset α := F.biUnion id
    IsSpread κ (F.image fun S => S.subtype (· ∈ U)) := by
  intro U R
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrict (S : Finset α) : Finset {x // x ∈ U} := S.subtype (· ∈ U)
  have hsubU {S : Finset α} (hS : S ∈ F) : S ⊆ U := Finset.subset_biUnion_of_mem id hS
  have hrestrict_inj : Set.InjOn restrict F := fun _ h₁ _ h₂ hEq => by
    dsimp only [restrict] at hEq
    rw [← map_subtype_eq_self (hsubU h₁), ← map_subtype_eq_self (hsubU h₂), hEq]
  let R' : Finset α := R.map emb
  have hfilt : (F.image restrict).filter (fun A => R ⊆ A) =
      (F.filter fun S => R' ⊆ S).image restrict := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨S, hSF, hSA⟩, hRA⟩ => ⟨S, ⟨hSF, ?_⟩, hSA⟩,
      fun ⟨S, ⟨hSF, hR'S⟩, hSA⟩ => ⟨⟨S, hSF, hSA⟩, fun u hu =>
        hSA ▸ Finset.mem_subtype.mpr (hR'S (Finset.mem_map.mpr ⟨u, hu, rfl⟩))⟩⟩
    rw [← map_subtype_eq_self (hsubU hSF)]
    exact Finset.map_subset_map.mpr (by simpa only [← hSA] using hRA)
  rw [hfilt, Finset.card_image_of_injOn (hrestrict_inj.mono (Finset.filter_subset _ _)),
    Finset.card_image_of_injOn hrestrict_inj, ← Finset.card_map emb]
  exact hspread R'

/-- Lift a pairwise-disjoint extractor for `κ`-spread families on finite ground types
`{x // x ∈ U}` to an arbitrary ground type `α` by restricting `F` to its finite support
`U = F.biUnion id`. -/
theorem exists_pairwiseDisjoint_of_isSpread_fin_lift {κ : ℝ} {r w : ℕ}
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread κ F)
    (hfin : ∀ (U : Finset α) (H : Finset (Finset {x // x ∈ U})),
      H.Nonempty → (∀ A ∈ H, A.Nonempty) → (∀ A ∈ H, A.card ≤ w) → IsSpread κ H →
        ∃ D ⊆ H, D.card = r ∧ (D : Set (Finset {x // x ∈ U})).Pairwise Disjoint) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  set U : Finset α := F.biUnion id
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrict (S : Finset α) : Finset {x // x ∈ U} := S.subtype (· ∈ U)
  have hsubU {S : Finset α} (hS : S ∈ F) : S ⊆ U := Finset.subset_biUnion_of_mem id hS
  have hrestrict_card {S : Finset α} (hS : S ∈ F) : (restrict S).card = S.card := by
    rw [← Finset.card_map emb, map_subtype_eq_self (hsubU hS)]
  have hHpos : ∀ A ∈ F.image restrict, A.Nonempty := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.card_pos.mp (hrestrict_card hS ▸ (hFpos S hS).card_pos)
  have hHw : ∀ A ∈ F.image restrict, A.card ≤ w := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    exact hrestrict_card hS ▸ hFw S hS
  obtain ⟨D, hDH, hDcard, hDdisj⟩ :=
    hfin U (F.image restrict) (hFne.image restrict) hHpos hHw (isSpread_restrict_image hspread)
  refine ⟨D.image (Finset.map emb), fun S hS => ?_, ?_, fun S₁ hS₁ S₂ hS₂ hne => ?_⟩
  · obtain ⟨A, hAD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp (hDH hAD)
    rwa [map_subtype_eq_self (hsubU hTF)]
  · rw [Finset.card_image_of_injective D (Finset.map_injective emb), hDcard]
  · obtain ⟨A₁, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨A₂, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    have hdisj := hDdisj h₁ h₂ fun h => hne (congrArg (Finset.map emb) h)
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.map_inter,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.map_empty]

/-- Every `(spreadThreshold r w)`-spread family of nonempty sets of size at most `w` on any ground
type `α` contains `r` pairwise disjoint sets ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2). -/
theorem exists_pairwiseDisjoint_of_isSpread {r w : ℕ}
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, Finset.empty_subset F, rfl, by simp⟩
  · exact exists_pairwiseDisjoint_of_isSpread_fin_lift hFne hFpos hFw hspread
      fun _ _ hHne hHpos hHw hHsp =>
        exists_pairwiseDisjoint_of_isSpread_finite hr hHne hHpos hHw hHsp

private theorem one_le_clog_mul_max {c r n : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) :
    1 ≤ Nat.clog 2 (c * r * max 1 n) :=
  le_trans (by decide : 1 ≤ Nat.clog 2 2)
    (Nat.clog_mono_right 2 (Nat.mul_le_mul (Nat.mul_le_mul hc hr) (le_max_left 1 n)))

private theorem one_le_spreadThreshold {r w : ℕ} (hr : 1 ≤ r) : 1 ≤ spreadThreshold r w := by
  unfold spreadThreshold
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr) (one_le_clog_mul_max (by decide) hr))
    (Nat.mul_pos two_pos (one_le_clog_mul_max (by decide) hr))

private theorem containsSunflower_of_lt_two {r : ℕ} (hr : r < 2) {F : Finset (Finset α)}
    (hcard : r ≤ F.card) : ContainsSunflower r F := by
  obtain ⟨S, hSF, hS⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨S, hSF, hS, ∅, fun _ _ => Finset.empty_subset _, fun s hs t ht hne =>
    absurd (Finset.card_le_one.mp (by omega : S.card ≤ 1) s hs t ht) hne⟩

private theorem card_link_eq_card_filter (F : Finset (Finset α)) (T : Finset α) :
    ((F.filter fun S => T ⊆ S).image (· \ T)).card = (F.filter fun S => T ⊆ S).card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ hEq => by
    rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).right,
      ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).right, hEq]

private theorem isSpread_link_of_maximal_heavy {w κ : ℕ} {F : Finset (Finset α)}
    (hFw : ∀ S ∈ F, S.card = w) {T : Finset α}
    (hTU : T ⊆ F.biUnion id) (hTgt : κ ^ (w - T.card) < (F.filter fun S => T ⊆ S).card)
    (hTmax : ∀ T' ∈ (F.biUnion id).powerset.filter
      (fun T' => κ ^ (w - T'.card) < (F.filter fun S => T' ⊆ S).card), T'.card ≤ T.card) :
    IsSpread (κ : ℝ) ((F.filter fun S => T ⊆ S).image (· \ T)) := by
  set U : Finset α := F.biUnion id
  set F_T : Finset (Finset α) := F.filter fun S => T ⊆ S
  set link : Finset (Finset α) := F_T.image (· \ T)
  have hlink_card : link.card = F_T.card := card_link_eq_card_filter F T
  intro R
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · simp
  by_cases hgood : Disjoint R T ∧ R ⊆ U
  · obtain ⟨hdisjRT, hRU⟩ := hgood
    have hfilt_le :
        (link.filter fun A => R ⊆ A).card ≤ (F.filter fun S => T ∪ R ⊆ S).card :=
      (Finset.card_le_card fun A hA => by
        obtain ⟨hAlink, hRA⟩ := Finset.mem_filter.mp hA
        obtain ⟨S, hSFT, rfl⟩ := Finset.mem_image.mp hAlink
        obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hSFT
        exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
          ⟨hSF, Finset.union_subset hTS (hRA.trans Finset.sdiff_subset)⟩, rfl⟩).trans
        Finset.card_image_le
    have hTR_card : (T ∪ R).card = T.card + R.card := Finset.card_union_of_disjoint hdisjRT.symm
    have hTR_le : (F.filter fun S => T ∪ R ⊆ S).card ≤ κ ^ (w - (T ∪ R).card) := by
      by_contra hgt
      have hle := hTmax (T ∪ R) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hTU hRU), Nat.lt_of_not_ge hgt⟩)
      have hRpos := hRne.card_pos
      omega
    have hnat : κ ^ R.card * (link.filter fun A => R ⊆ A).card ≤ link.card := by
      by_cases hle_w : T.card + R.card ≤ w
      · calc κ ^ R.card * (link.filter fun A => R ⊆ A).card
            ≤ κ ^ R.card * κ ^ (w - (T ∪ R).card) :=
              Nat.mul_le_mul_left _ (hfilt_le.trans hTR_le)
          _ = κ ^ (w - T.card) := by
              rw [← pow_add, hTR_card]
              congr 1
              omega
          _ ≤ link.card := hlink_card ▸ hTgt.le
      · have hzero : (F.filter fun S => T ∪ R ⊆ S).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S hSF hsub => by
            have := Finset.card_le_card hsub
            rw [hFw S hSF, hTR_card] at this
            omega)
        simp [Nat.eq_zero_of_le_zero (hzero ▸ hfilt_le)]
    exact_mod_cast hnat
  · have hzero : (link.filter fun A => R ⊆ A).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun A hAlink hRA => by
        obtain ⟨S, hSFT, rfl⟩ := Finset.mem_image.mp hAlink
        exact hgood ⟨Finset.disjoint_left.mpr fun _ hxR hxT =>
            (Finset.mem_sdiff.mp (hRA hxR)).2 hxT,
          fun _ hx => Finset.mem_biUnion.mpr
            ⟨S, (Finset.mem_filter.mp hSFT).1, (Finset.mem_sdiff.mp (hRA hx)).1⟩⟩)
    simp [hzero]

private theorem containsSunflower_of_link_disjoint {r : ℕ} {F : Finset (Finset α)} {T : Finset α}
    {D : Finset (Finset α)}
    (hDlink : D ⊆ (F.filter fun S => T ⊆ S).image (· \ T))
    (hDcard : D.card = r) (hDdisj : (D : Set (Finset α)).Pairwise Disjoint) :
    ContainsSunflower r F := by
  have hDdisjT {A : Finset α} (hA : A ∈ D) : Disjoint A T := by
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (hDlink hA)
    exact Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).right
  have hunion_inj : Set.InjOn (· ∪ T) D := fun A₁ h₁ A₂ h₂ hEq => by
    dsimp only at hEq
    rw [← Finset.union_sdiff_cancel_right (hDdisjT h₁),
      ← Finset.union_sdiff_cancel_right (hDdisjT h₂), hEq]
  refine ⟨D.image (· ∪ T), fun S hS => ?_,
    (Finset.card_image_of_injOn hunion_inj).trans hDcard, T, fun S hS => ?_,
    fun S₁ hS₁ S₂ hS₂ hne => ?_⟩
  · obtain ⟨A, hAD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨S₀, hS₀FT, rfl⟩ := Finset.mem_image.mp (hDlink hAD)
    obtain ⟨hS₀F, hTS₀⟩ := Finset.mem_filter.mp hS₀FT
    rwa [Finset.sdiff_union_of_subset hTS₀]
  · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.subset_union_right
  · obtain ⟨A₁, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨A₂, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    rw [← Finset.inter_union_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (hDdisj h₁ h₂ fun h => hne (congrArg (· ∪ T) h)),
      Finset.empty_union]

/-- Maximal heavy-link reduction: any `κ`-spread pairwise-disjoint extractor for families of
nonempty sets of size at most `w` yields an `r`-sunflower in every `w`-uniform family of size
strictly exceeding `κ ^ w` ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1). -/
theorem containsSunflower_of_pow_lt_of_spread_disjoint {r w κ : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card = w) (hlarge : κ ^ w < F.card)
    (hdisj : ∀ (H : Finset (Finset α)), H.Nonempty → (∀ A ∈ H, A.Nonempty) →
      (∀ A ∈ H, A.card ≤ w) → IsSpread (κ : ℝ) H →
        ∃ D ⊆ H, D.card = r ∧ (D : Set (Finset α)).Pairwise Disjoint) :
    ContainsSunflower r F := by
  set U : Finset α := F.biUnion id
  let heavy : Finset (Finset α) :=
    U.powerset.filter fun T => κ ^ (w - T.card) < (F.filter fun S => T ⊆ S).card
  have hheavy_ne : heavy.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U),
      by simpa only [Finset.card_empty, Nat.sub_zero, Finset.empty_subset, Finset.filter_true]
        using hlarge⟩⟩
  obtain ⟨T, hTheavy, hTmax⟩ := Finset.exists_max_image heavy Finset.card hheavy_ne
  obtain ⟨hTpow, hTgt⟩ := Finset.mem_filter.mp hTheavy
  have hTlt : T.card < w := by
    by_contra hge
    have hge' := Nat.le_of_not_lt hge
    rw [Nat.sub_eq_zero_of_le hge', pow_zero] at hTgt
    have hle1 : (F.filter fun S => T ⊆ S).card ≤ 1 := Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ => by
      obtain ⟨hS₁F, hTS₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hS₂F, hTS₂⟩ := Finset.mem_filter.mp h₂
      have heq₁ : T = S₁ := Finset.eq_of_subset_of_card_le hTS₁ (hFw S₁ hS₁F ▸ hge')
      have heq₂ : T = S₂ := Finset.eq_of_subset_of_card_le hTS₂ (hFw S₂ hS₂F ▸ hge')
      exact heq₁.symm.trans heq₂
    omega
  let link : Finset (Finset α) := (F.filter fun S => T ⊆ S).image (· \ T)
  have hlink_size : ∀ A ∈ link, A.card = w - T.card := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
    rw [Finset.card_sdiff_of_subset hTS, hFw S hSF]
  obtain ⟨D, hDlink, hDcard, hDdisj⟩ := hdisj link
    (Finset.card_pos.mp ((card_link_eq_card_filter F T).symm ▸ Nat.zero_lt_of_lt hTgt))
    (fun A hA => Finset.card_pos.mp ((hlink_size A hA).symm ▸ Nat.sub_pos_of_lt hTlt))
    (fun A hA => (hlink_size A hA).le.trans (Nat.sub_le w T.card))
    (isSpread_link_of_maximal_heavy hFw (Finset.mem_powerset.mp hTpow) hTgt hTmax)
  exact containsSunflower_of_link_disjoint hDlink hDcard hDdisj

/-- **Alweiss–Lovett–Wu–Zhang improved sunflower lemma (uniform families)**
([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1):
every `w`-uniform family of more than `improvedSunflowerBound r w = spreadThreshold r w ^ w` sets
contains a sunflower with `r` petals. -/
theorem containsSunflower_of_improvedSunflowerBound_lt {r w : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card = w)
    (hlarge : improvedSunflowerBound r w < F.card) :
    ContainsSunflower r F :=
  containsSunflower_of_pow_lt_of_spread_disjoint hFw hlarge
    fun _ hHne hHpos hHw hHsp => exists_pairwiseDisjoint_of_isSpread hHne hHpos hHw hHsp

/-- Non-uniform size-pigeonhole reduction: given any bound `B : ℕ → ℕ` monotone up to `w` such
that every `k`-uniform family (`k ≤ w`) of more than `B k` sets contains an `r`-sunflower, every
family of more than `(w + 1) * B w` sets of size at most `w` contains an `r`-sunflower. -/
theorem containsSunflower_of_forall_card_le_of_uniform {r w : ℕ} {B : ℕ → ℕ}
    (hB_mono : ∀ {k}, k ≤ w → B k ≤ B w)
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card ≤ w)
    (hlarge : (w + 1) * B w < F.card)
    (hunif : ∀ {k}, k ≤ w → ∀ (H : Finset (Finset α)),
      (∀ S ∈ H, S.card = k) → B k < H.card → ContainsSunflower r H) :
    ContainsSunflower r F := by
  have hsum : F.card = ∑ k ∈ Finset.range (w + 1), (F.filter fun S => S.card = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hS => ⟨S.card, Nat.lt_succ_of_le (hFw S hS), hS, rfl⟩,
        fun ⟨_, _, hS, _⟩ => hS⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun S h₁ h₂ =>
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hex : ∃ k ∈ Finset.range (w + 1), B w < (F.filter fun S => S.card = k).card := by
    by_contra hall
    push Not at hall
    have hle : F.card ≤ (w + 1) * B w :=
      hsum ▸ (Finset.sum_le_sum hall).trans_eq (by simp)
    omega
  obtain ⟨k, hk, hFk_gt⟩ := hex
  have hkw : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨S, hSFk, hScard, K, hSun⟩ := hunif hkw (F.filter fun S => S.card = k)
    (fun _ hX => (Finset.mem_filter.mp hX).2) (lt_of_le_of_lt (hB_mono hkw) hFk_gt)
  exact ⟨S, hSFk.trans (Finset.filter_subset _ F), hScard, K, hSun⟩

/-- **Alweiss–Lovett–Wu–Zhang improved sunflower lemma (non-uniform families of sets of size at
most `w`)** ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1): by pigeonhole over the
`w + 1` possible sizes `0, 1, …, w`, every family of more than
`(w + 1) * improvedSunflowerBound r w` sets of size at most `w` contains an `r`-sunflower. -/
theorem containsSunflower_of_forall_card_le_improved {r w : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card ≤ w)
    (hlarge : (w + 1) * improvedSunflowerBound r w < F.card) :
    ContainsSunflower r F := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rcases Nat.eq_zero_or_pos r with rfl | hr1
    · exact containsSunflower_of_lt_two hr (Nat.zero_le _)
    · have h1 : 1 ≤ (w + 1) * improvedSunflowerBound r w :=
        Nat.mul_pos (Nat.succ_pos w) (Nat.pow_pos (one_le_spreadThreshold hr1))
      exact containsSunflower_of_lt_two hr (by omega)
  exact containsSunflower_of_forall_card_le_of_uniform (B := improvedSunflowerBound r)
    (fun {k} hkw => by
      have hs := Nat.clog_mono_right 2 (Nat.mul_le_mul_left (2 * r) (max_le_max_left 1 hkw))
      have hL := Nat.mul_le_mul_left 2
        (Nat.clog_mono_right 2 (Nat.mul_le_mul_left (4 * r) (max_le_max_left 1 hs)))
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hL) k).trans
        (Nat.pow_le_pow_right (one_le_spreadThreshold (by omega)) hkw))
    hFw hlarge fun _ _ hH hHlarge =>
      containsSunflower_of_improvedSunflowerBound_lt hH hHlarge

private theorem nat_pow_seven_le_two_pow : ∀ k : ℕ, k ^ 7 ≤ 2 ^ 24 * 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    by_cases hk : k + 1 ≤ 10
    · exact (Nat.pow_le_pow_left hk 7).trans
        ((by decide : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos two_pos)))
    · have hmul : 10 ^ 7 * (k + 1) ^ 7 ≤ 10 ^ 7 * (2 * k ^ 7) := by
        calc 10 ^ 7 * (k + 1) ^ 7 = (10 * (k + 1)) ^ 7 := by ring
          _ ≤ (11 * k) ^ 7 := Nat.pow_le_pow_left (by omega) 7
          _ = 11 ^ 7 * k ^ 7 := by ring
          _ ≤ (2 * 10 ^ 7) * k ^ 7 := Nat.mul_le_mul_right _ (by decide)
          _ = 10 ^ 7 * (2 * k ^ 7) := by ring
      have hstep : (k + 1) ^ 7 ≤ 2 * k ^ 7 := Nat.le_of_mul_le_mul_left hmul (by decide)
      calc (k + 1) ^ 7 ≤ 2 * k ^ 7 := hstep
        _ ≤ 2 * (2 ^ 24 * 2 ^ k) := Nat.mul_le_mul_left 2 (nat_pow_seven_le_two_pow k)
        _ = 2 ^ 24 * 2 ^ (k + 1) := by ring

private theorem clog_pow_seven_le (n : ℕ) : (Nat.clog 2 n) ^ 7 ≤ 2 ^ 25 * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc (Nat.clog 2 n) ^ 7 ≤ 2 ^ 24 * 2 ^ Nat.clog 2 n := nat_pow_seven_le_two_pow _
      _ ≤ 2 ^ 24 * (2 * n) := Nat.mul_le_mul_left _ (Nat.pow_clog_le_mul Nat.one_lt_two hn)
      _ = 2 ^ 25 * n := by ring

/-- **Asymptotic domination over Erdős–Rado (`Cslib.sunflowerBound`, [ErdosRado1960], Theorem)**:
for every `2 ≤ r`, there exists `w₀` such that for all `w ≥ w₀`,
`improvedSunflowerBound r w < sunflowerBound r w = (r - 1) ^ w * w!`. -/
theorem improvedSunflowerBound_lt_sunflowerBound_eventually {r : ℕ} (hr : 2 ≤ r) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → improvedSunflowerBound r w < sunflowerBound r w := by
  let C : ℕ := 2 ^ 101 * r ^ 16
  refine ⟨max 4 (2 * (3 ^ 6 * C ^ 3 + 1)), fun w hw => ?_⟩
  have hw4 : 4 ≤ w := le_trans (le_max_left _ _) hw
  have hwC : 2 * (3 ^ 6 * C ^ 3 + 1) ≤ w := le_trans (le_max_right _ _) hw
  set s := Nat.clog 2 (2 * r * max 1 w)
  have hs_le : s ^ 7 ≤ 2 ^ 26 * r * w := by
    have h1 := clog_pow_seven_le (2 * r * w)
    rw [show 2 ^ 25 * (2 * r * w) = 2 ^ 26 * r * w by ring] at h1
    simpa only [s, max_eq_right (by omega : 1 ≤ w)] using h1
  have hL_le : 2 * Nat.clog 2 (4 * r * max 1 s) ≤ 8 * r * s := by
    rw [max_eq_right (one_le_clog_mul_max (by decide) (by omega) : 1 ≤ s)]
    have hc := (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self (n := 4 * r * s)).le
    linarith
  have hκ7 : spreadThreshold r w ^ 7 ≤ C * w ^ 2 := by
    have hκ_le : spreadThreshold r w ≤ 128 * r ^ 2 * s ^ 2 := by
      dsimp only [spreadThreshold]
      calc 16 * r * s * (2 * Nat.clog 2 (4 * r * max 1 s))
          ≤ 16 * r * s * (8 * r * s) := Nat.mul_le_mul_left _ hL_le
        _ = 128 * r ^ 2 * s ^ 2 := by ring
    calc spreadThreshold r w ^ 7
        ≤ (128 * r ^ 2 * s ^ 2) ^ 7 := Nat.pow_le_pow_left hκ_le 7
      _ = 128 ^ 7 * r ^ 14 * (s ^ 7) ^ 2 := by ring
      _ ≤ 128 ^ 7 * r ^ 14 * (2 ^ 26 * r * w) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le 2)
      _ = C * w ^ 2 := by
          dsimp only [C]
          ring
  have hκ3_lt : spreadThreshold r w ^ 3 < w / 2 :=
    lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) <|
      calc (spreadThreshold r w ^ 3) ^ 7 = (spreadThreshold r w ^ 7) ^ 3 := by ring
        _ ≤ (C * w ^ 2) ^ 3 := Nat.pow_le_pow_left hκ7 3
        _ ≤ C ^ 3 * (3 * (w / 2)) ^ 6 := by
            rw [show (C * w ^ 2) ^ 3 = C ^ 3 * w ^ 6 by ring]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
        _ < (w / 2) ^ 7 := by
            rw [show C ^ 3 * (3 * (w / 2)) ^ 6 = (3 ^ 6 * C ^ 3) * (w / 2) ^ 6 by ring,
              show (w / 2) ^ 7 = (w / 2) * (w / 2) ^ 6 by ring]
            exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  calc improvedSunflowerBound r w
      ≤ spreadThreshold r w ^ (3 * (w / 2)) :=
        Nat.pow_le_pow_right (one_le_spreadThreshold (by omega)) (by omega)
    _ = (spreadThreshold r w ^ 3) ^ (w / 2) := pow_mul _ _ _
    _ < (w / 2) ^ (w / 2) := Nat.pow_lt_pow_left hκ3_lt (by omega)
    _ ≤ w.factorial := Nat.half_pow_half_le_factorial w
    _ ≤ sunflowerBound r w := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

end ImprovedSunflower

end Cslib
