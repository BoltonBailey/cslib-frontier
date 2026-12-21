/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.KWiseIndependent.Moments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-sensitive moment concentration under `k`-wise independence

For a `2m`-wise independent hash family `h : ι → X → Y` (`Cslib.Probability.IsKWiseIndependentHash`)
and `[0, 1]`-valued score functions `g z : Y → ℝ` on a finite set `R : Finset X` whose total mean
`∑ z ∈ R, 𝔼 y, g z y` is at most `μ`, `IsKWiseIndependentHash.expect_sum_pow_le` in
`CslibFrontier.Probability.KWiseIndependent` bounds the `2m`-th central moment by
`m ^ (2 * m) * (#R) ^ m`, scaling with the number of summands `#R` rather than `μ`. When individual
means are small (`μ ≪ #R`, such as indicator variables for balls landing in one of many bins), that
bound loses the `μ / #R` variance factor.

This module proves an elementary variance-sensitive `2m`-th central moment bound and Markov tail
inequalities in the spirit of the limited-independence moment method of Bellare and Rompel
[BellareRompel1994] and Theorem 5 of Schmidt, Siegel, and Srinivasan
[SchmidtSiegelSrinivasan1995]:
* Grouping `2m`-tuples `t : Fin (2 * m) → R` by image cardinality `r = #(univ.image t) ∈ [1, m]`,
  every tuple whose image has a singleton fiber has zero centered expectation, while on every tuple
  where each distinct coordinate appears `c ≥ 2` times we have
  `|𝔼 y, (g z y - 𝔼 y', g z y') ^ c| ≤ 𝔼 y, g z y`.
* Counting `r`-image tuples with product weight via `r ^ r ≤ 3 ^ r * r!`
  (`Nat.pow_self_le_three_pow_mul_factorial`) and summing a geometric factor `(1 / 2) ^ (m - r)`
  when `2 * m ≤ 3 * μ` yields
  `𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * m * μ) ^ m`
  (`expect_sum_sub_expect_pow_le`) and tail density at most `2 * (3 * m * μ / a ^ 2) ^ m`
  (`dens_abs_sum_sub_expect_le`).

For centered `[-1, 1]`-valued random variables with heterogeneous per-coordinate variance bounds
`v x` or small total mean where `2 * m ≤ 3 * μ` does not hold, see
`CslibFrontier.Probability.KWiseIndependent.VarianceTail` (`expect_sum_pow_le_of_sq_le`,
`dens_filter_le_abs_sum_of_sq_le`, `dens_filter_le_abs_sum_sub_expect_of_Icc`), which drops the
`1 / r!` symmetry factor and `2 * m ≤ 3 * μ` hypothesis at the cost of an extra factor of `m` inside
the base (`m * (m ^ 2 * max (∑ x ∈ S, v x) 1 / a ^ 2) ^ m`).

## Main results

* `Cslib.Probability.abs_expect_sub_expect_pow_le`: for `g : Y → [0, 1]` and `2 ≤ c`,
  `|𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y`.
* `Cslib.Probability.expect_sum_sub_expect_pow_le`: variance-sensitive `2m`-th central moment bound
  for `[0, 1]`-valued sums under `2m`-wise independence.
* `Cslib.Probability.dens_abs_sum_sub_expect_le`: Markov tail bound
  `2 * (3 * m * μ / a ^ 2) ^ m` for `2m`-wise independent `[0, 1]` sums.
* `Cslib.Probability.dens_abs_sum_sub_expect_le_two_pow`: exponential `2 * (1 / 2) ^ m`
  specialization when `6 * m * μ ≤ a ^ 2` and `a ≤ μ`.
* `Cslib.Probability.IsKWiseIndependentHash.dens_miss_target_set_le`: an exponential miss bound
  for sampling a target set with a limited-independence hash family.
* `Cslib.Probability.dens_abs_sum_restrict_sub_expect_le`: `2m`-th moment tail bound for sums of
  `[0, 1]`-valued functions of pairwise disjoint hash restrictions `(B b).restrict (h θ)` of size
  at most `K` under `(2 * m * K)`-wise independence.
* `Cslib.Probability.dens_kWise_heavyBucket_le`: union bound for `t`-element bucket load under
  `k`-wise independence.
* `Cslib.Probability.dens_kWise_weightedBucket_le`: moment-concentration union bound for weighted
  bucket sums under `(2 * m)`-wise independence.

## References

* [J. P. Schmidt, A. Siegel, and A. Srinivasan, *Chernoff–Hoeffding Bounds for Applications with
  Limited Independence*][SchmidtSiegelSrinivasan1995]
* [M. Bellare and J. Rompel, *Randomness-Efficient Oblivious Sampling*][BellareRompel1994]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-- For any `[0, 1]`-valued random variable `g : Y → ℝ` on a nonempty finite type `Y` and exponent
`2 ≤ c`, the `c`-th centered moment satisfies `|𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y`. -/
theorem abs_expect_sub_expect_pow_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1) {c : ℕ} (hc : 2 ≤ c) :
    |𝔼 y, (g y - 𝔼 y', g y') ^ c| ≤ 𝔼 y, g y := by
  set p : ℝ := 𝔼 y, g y
  have hz1 (y : Y) : |g y - p| ≤ 1 := abs_le.2
    ⟨by linarith [(hg y).1, expect_le univ_nonempty fun y _ => (hg y).2],
     by linarith [(hg y).2, expect_nonneg (s := univ) fun y _ => (hg y).1]⟩
  have hsq : 𝔼 y, (g y - p) ^ 2 ≤ p - 2 * p * p + p ^ 2 :=
    (expect_le_expect (g := fun y => g y - 2 * p * g y + p ^ 2) fun y _ => by
      nlinarith [(hg y).1, (hg y).2]).trans_eq
      (by rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const])
  nlinarith [show |𝔼 y, (g y - p) ^ c| ≤ 𝔼 y, (g y - p) ^ 2 by
    simpa only [one_pow, mul_one] using abs_expect_pow_le_mul_pow hz1 hc]

/-- Shared variance-sensitive `2m`-th central moment bound for any family of `[0, 1]`-valued
coordinates whose centered products over at most `2m` coordinates factor. -/
private theorem expect_sum_sub_expect_pow_le_of_factor {ι X : Type*} [Fintype ι]
    {α : X → Type*} [∀ x, Fintype (α x)] [∀ x, Nonempty (α x)]
    {m : ℕ} (hm : 1 ≤ m) (R : Finset X) (Z : ∀ x, ι → α x) (g : ∀ x, α x → ℝ)
    (hg : ∀ x ∈ R, ∀ u, g x u ∈ Set.Icc 0 1)
    (hfactor : ∀ T : Finset X, T ⊆ R → #T ≤ 2 * m → ∀ c : X → ℕ,
      (𝔼 i, ∏ x ∈ T, (g x (Z x i) - 𝔼 u, g x u) ^ c x) =
        ∏ x ∈ T, 𝔼 u, (g x u - 𝔼 u', g x u') ^ c x)
    {μ : ℝ} (hmean : ∑ x ∈ R, (𝔼 u, g x u) ≤ μ) (hmμ : 2 * (m : ℝ) ≤ 3 * μ) :
    𝔼 i, (∑ x ∈ R, (g x (Z x i) - 𝔼 u, g x u)) ^ (2 * m) ≤ 2 * (3 * (m : ℝ) * μ) ^ m := by
  let p (x : X) : ℝ := 𝔼 u, g x u
  have hsum_p0 : 0 ≤ ∑ x ∈ R, p x := sum_nonneg fun x hx => expect_nonneg fun u _ => (hg x hx u).1
  have hμ0 : 0 ≤ μ := hsum_p0.trans hmean
  have hbase := expect_sum_pow_two_mul_le R m (fun x i => g x (Z x i) - p x)
    (fun x c => 𝔼 u, (g x u - p x) ^ c) p 1 hfactor
    (fun x _ => (expect_congr rfl fun _ _ => pow_one _).trans (Fintype.expect_balance (g x)))
    (fun x hx c hc _ => by simpa using abs_expect_sub_expect_pow_le (g x) (hg x hx) hc)
  rw [sum_range_succ'] at hbase
  simp only [one_pow, mul_one, Nat.cast_zero, zero_pow (by omega : 2 * m ≠ 0),
    zero_div, zero_mul, add_zero] at hbase
  refine hbase.trans ((sum_le_sum
    (g := fun k => ((1 : ℝ) / 2) ^ (m - 1 - k) * (3 * (m : ℝ) * μ) ^ m) fun k hk => ?_).trans ?_)
  · set r := k + 1
    have hrm : r ≤ m := Nat.succ_le_of_lt (mem_range.1 hk)
    have hrmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have hfac : (r : ℝ) ^ r / r.factorial ≤ 3 ^ r := (div_le_iff₀ (by positivity)).2
      (by exact_mod_cast Nat.pow_self_le_three_pow_mul_factorial r)
    calc (r : ℝ) ^ (2 * m) / r.factorial * (∑ x ∈ R, p x) ^ r
        = (r : ℝ) ^ r / r.factorial * (r : ℝ) ^ m * (r : ℝ) ^ (m - r) * (∑ x ∈ R, p x) ^ r := by
          rw [show 2 * m = r + m + (m - r) by omega, pow_add, pow_add]
          ring
      _ ≤ 3 ^ r * (m : ℝ) ^ m * (1 / 2 * (3 * μ)) ^ (m - r) * μ ^ r := by
          gcongr
          linarith
      _ = ((1 : ℝ) / 2) ^ (m - 1 - k) * (3 * (m : ℝ) * μ) ^ m := by
          rw [show m - r = m - 1 - k by omega, mul_pow,
            show (3 * (m : ℝ) * μ) ^ m = (m : ℝ) ^ m * (3 * μ) ^ (r + (m - 1 - k)) by
              rw [show r + (m - 1 - k) = m by omega, mul_right_comm, mul_pow, mul_comm],
            pow_add, mul_pow]
          ring
  · rw [← sum_mul, sum_range_reflect (fun k => ((1 : ℝ) / 2) ^ k) m]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le m) (by positivity)

/-- **Variance-sensitive `2m`-th central moment bound under `2m`-wise independence**
(cf. [BellareRompel1994]; [SchmidtSiegelSrinivasan1995, Theorem 5]): for `1 ≤ m`, a `2m`-wise
independent family `h : ι → X → Y`, scores `g z : Y → [0, 1]` on `R : Finset X` with total mean at
most `μ`, and `2 * m ≤ 3 * μ`,
`𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * m * μ) ^ m`. -/
theorem expect_sum_sub_expect_pow_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (hmμ : 2 * (m : ℝ) ≤ 3 * μ) :
    𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 2 * (3 * (m : ℝ) * μ) ^ m :=
  expect_sum_sub_expect_pow_le_of_factor hm R (fun z i => h i z) g hg
    (fun _ _ hT c => hh.expect_prod hT fun z y => (g z y - 𝔼 y', g z y') ^ c z) hmean hmμ

/-- **Markov tail bound for `2m`-wise independent `[0, 1]` sums**
(cf. [SchmidtSiegelSrinivasan1995, Theorem 5]): when `1 ≤ m`, `2 * m ≤ 3 * μ`, and `0 < a`, the sum
`∑ z ∈ R, g z (h i z)` deviates from its mean by at least `a` with seed density at most
`2 * (3 * m * μ / a ^ 2) ^ m`. -/
theorem dens_abs_sum_sub_expect_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  refine (dens_le_abs_le_expect_pow_two_mul_div _ m ha).trans
    ((div_le_div_of_nonneg_right (expect_sum_sub_expect_pow_le hm hh R g hg hmean hmμ)
      (by positivity)).trans_eq ?_)
  rw [mul_div_assoc, div_pow, ← pow_mul]

/-- Exponential `2 * (1 / 2) ^ m` specialization of `dens_abs_sum_sub_expect_le` when
`6 * m * μ ≤ a ^ 2` and `a ≤ μ`. -/
theorem dens_abs_sum_sub_expect_le_two_pow {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 1 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (ha : 0 < a) (haμ : a ≤ μ)
    (h6 : 6 * (m : ℝ) * μ ≤ a ^ 2) :
    (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by
  have : 0 < μ := ha.trans_le haμ
  have hrat : 3 * (m : ℝ) * μ / a ^ 2 ≤ 1 / 2 := (div_le_iff₀ (pow_pos ha 2)).2 (by linarith)
  exact (dens_abs_sum_sub_expect_le hm hh R g hg hmean (by nlinarith) ha).trans (by gcongr)

/-- A `2m`-wise independent hash family misses a target on all points of `R` with
probability at most `2 / 2^m` when the expected hit count is at least `6m`. -/
theorem IsKWiseIndependentHash.dens_miss_target_set_le {ι X Y : Type*}
    [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash (2 * m) h)
    (R : Finset X) (T : Finset Y) (hsize : 6 * m * Fintype.card Y ≤ #R * #T) :
    (dens {i | ∀ x ∈ R, h i x ∉ T} : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ)).trans (by norm_num)
  set μ : ℝ := ∑ _x ∈ R, 𝔼 y : Y, if y ∈ T then (1 : ℝ) else 0
  have hμ : 6 * (m : ℝ) ≤ μ := by
    simp only [μ, Fintype.expect_boole_mem, sum_const, nsmul_eq_mul, nnratCast_dens]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact_mod_cast hsize
  have hp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  refine (NNRat.cast_le.2 (dens_le_dens fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩)).trans
    (dens_abs_sum_sub_expect_le_two_pow hm hh R (fun _ y => if y ∈ T then (1 : ℝ) else 0)
      (fun _ _ y => by split_ifs <;> norm_num) le_rfl hp le_rfl (by nlinarith))
  rw [sum_sub_distrib, sum_eq_zero fun x hx => ite_eq_right ((mem_filter.1 hi).2 x hx),
    zero_sub, abs_neg, abs_of_pos hp]

/-- `2m`-th moment concentration for sums of `[0, 1]`-valued functions of pairwise disjoint hash
restrictions `(B b).restrict (h θ)` of size `≤ K` under `(2 * m * K)`-wise independence. -/
theorem dens_abs_sum_restrict_sub_expect_le {ι α β Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {m K k_indep : ℕ} (hm : 1 ≤ m)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash k_indep h) (hk : 2 * m * K ≤ k_indep)
    (R : Finset β) (B : β → Finset α) (hB : ∀ b ∈ R, #(B b) ≤ K)
    (hdisj : (R : Set β).Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (score : (b : β) → (B b → Y) → ℝ) (hscore : ∀ b ∈ R, ∀ u, score b u ∈ Set.Icc 0 1)
    {μ a : ℝ} (hmean : ∑ b ∈ R, (𝔼 θ, score b ((B b).restrict (h θ))) ≤ μ)
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens {θ : ι | a ≤ |∑ b ∈ R,
      (score b ((B b).restrict (h θ)) - 𝔼 θ', score b ((B b).restrict (h θ')))|} : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  have hexp : ∀ b ∈ R, (𝔼 θ, score b ((B b).restrict (h θ))) = 𝔼 u, score b u := fun b hb =>
    hh.expect_restrict ((hB b hb).trans ((Nat.le_mul_of_pos_left K (by omega)).trans hk)) (score b)
  have hfactor : ∀ T : Finset β, T ⊆ R → #T ≤ 2 * m → ∀ c : β → ℕ,
      (𝔼 θ, ∏ b ∈ T, (score b ((B b).restrict (h θ)) - 𝔼 u, score b u) ^ c b) =
        ∏ b ∈ T, 𝔼 u, (score b u - 𝔼 u', score b u') ^ c b := fun T hTR hT c => by
    let U := T.biUnion B
    have hU : #U ≤ k_indep := card_biUnion_le.trans <|
      (sum_le_card_nsmul T _ K fun b hb => hB b (hTR hb)).trans <|
        (smul_eq_mul _ _).trans_le ((Nat.mul_le_mul_right K hT).trans hk)
    let e : (Σ b : T, B b) ≃ U := Equiv.ofBijective
      (fun p => ⟨p.2.val, mem_biUnion.2 ⟨p.1.val, p.1.property, p.2.property⟩⟩)
      ⟨fun ⟨⟨b₁, hb₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨x₂, hx₂⟩⟩ hEq => by
        obtain rfl : x₁ = x₂ := congrArg Subtype.val hEq
        obtain rfl : b₁ = b₂ := by_contra fun hne =>
          disjoint_left.1 (hdisj (hTR hb₁) (hTR hb₂) hne) hx₁ hx₂
        rfl,
       fun ⟨x, hx⟩ => by
        obtain ⟨b, hb, hxB⟩ := mem_biUnion.1 hx
        exact ⟨⟨⟨b, hb⟩, ⟨x, hxB⟩⟩, rfl⟩⟩
    simp_rw [fun θ => (prod_coe_sort T
      fun b => (score b ((B b).restrict (h θ)) - 𝔼 u, score b u) ^ c b).symm]
    refine (hh.expect_restrict hU fun w =>
        ∏ b : T, (score b (fun x => w (e ⟨b, x⟩)) - 𝔼 u, score b u) ^ c b).trans
      ((Fintype.expect_equiv ((e.symm.arrowCongr (Equiv.refl Y)).trans
        (Equiv.piCurry fun _ _ => Y)) _
        (fun v : ∀ b : T, B b → Y => ∏ b : T, (score b (v b) - 𝔼 u, score b u) ^ c b)
        (fun _ => rfl)).trans ?_)
    rw [← prod_coe_sort T]
    simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, prod_mul_distrib, Fintype.card_pi,
      Nat.cast_prod, prod_inv_distrib, Fintype.prod_sum]
  simp_rw [show ∀ θ, ∑ b ∈ R, (score b ((B b).restrict (h θ)) -
      𝔼 θ', score b ((B b).restrict (h θ'))) =
      ∑ b ∈ R, (score b ((B b).restrict (h θ)) - 𝔼 u, score b u) from
    fun _ => sum_congr rfl fun b hb => by rw [hexp b hb]]
  refine (dens_le_abs_le_expect_pow_two_mul_div _ m ha).trans
    ((div_le_div_of_nonneg_right (expect_sum_sub_expect_pow_le_of_factor hm R
      (fun b θ => (B b).restrict (h θ)) score hscore hfactor
      ((sum_congr rfl hexp).symm.trans_le hmean) hmμ) (by positivity)).trans_eq ?_)
  rw [mul_div_assoc, div_pow, ← pow_mul]

/-- Union bound for an existentially quantified event over a finite index type. -/
private theorem dens_exists_le_sum {Ω J : Type*} [Fintype Ω] [Fintype J]
    (P : J → Ω → Prop) [DecidablePred fun x => ∃ j, P j x] [∀ j, DecidablePred (P j)] :
    (dens {x : Ω | ∃ j, P j x} : ℝ) ≤ ∑ j, (dens {x : Ω | P j x} : ℝ) := by
  classical
  simpa only [NNRat.cast_sum] using (NNRat.cast_le (K := ℝ)).2
    ((dens_le_dens (t := univ.biUnion fun j => {x | P j x}) fun _ h => by simpa using h).trans
      dens_biUnion_le)

/-- Union bound for bucket load under a `k`-wise independent hash family: the fraction of seeds
placing at least `t ≤ k` elements of `H` in any single bucket of `Fin r` is at most
`r * (#H / r) ^ t`. -/
theorem dens_kWise_heavyBucket_le {Ω X : Type*} [Fintype Ω]
    {r k : ℕ} {h : Ω → X → Fin r} (hh : IsKWiseIndependentHash k h)
    (H : Finset X) {t : ℕ} (ht : t ≤ k) :
    (dens {hs : Ω | ∃ j : Fin r, t ≤ #(H.filter fun i => h hs i = j)} : ℝ) ≤
      (r : ℝ) * ((#H : ℝ) / (r : ℝ)) ^ t := by
  classical
  refine (dens_exists_le_sum _).trans
    ((sum_le_sum (g := fun _ => ((#H : ℝ) / r) ^ t) fun j _ => ?_).trans_eq (by simp))
  have hsub : ({hs : Ω | t ≤ #(H.filter fun i => h hs i = j)} : Finset Ω) ⊆
      (H.powersetCard t).biUnion fun T => {hs | T.restrict (h hs) = fun _ => j} := fun hs hhs => by
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (mem_filter.1 hhs).2
    exact mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨hTsub.trans (filter_subset _ _), hTcard⟩,
      mem_filter.2 ⟨mem_univ _, funext fun ⟨i, hi⟩ => (mem_filter.1 (hTsub hi)).2⟩⟩
  have hpow : (#H).choose t ≤ #H ^ t := (Nat.le_mul_of_pos_left _ t.factorial_pos).trans
    (Nat.descFactorial_eq_factorial_mul_choose #H t ▸ Nat.descFactorial_le_pow #H t)
  have hq := (dens_le_dens hsub).trans dens_biUnion_le
  rw [sum_congr rfl fun T hT => by
    have hTc := (mem_powersetCard.1 hT).2
    simpa [hTc] using hh.dens_filter_restrict_eq (hTc.le.trans ht) fun _ => j] at hq
  refine ((NNRat.cast_le (K := ℝ)).2 hq).trans ?_
  simpa [div_eq_mul_inv, mul_pow, inv_pow] using
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpow : ((#H).choose t : ℝ) ≤ (#H : ℝ) ^ t)
      (by positivity : (0 : ℝ) ≤ ((r : ℝ) ^ t)⁻¹)

/-- Moment-concentration union bound for weighted bucket sums under a `(2 * m)`-wise independent
hash family: if weights `w i ≤ W` on `S` have per-bucket mean `(∑ i ∈ S, w i) / (W * r) ≤ μ_mean`,
`μ_mean ≤ μ`, `m ≤ μ`, and `W * (μ_mean + 4 * μ) ≤ cap`, then the fraction of seeds where any
bucket reaches at least `cap` is at most `r * (2 * (1 / 2) ^ m)`. -/
theorem dens_kWise_weightedBucket_le {Ω X : Type*} [Fintype Ω]
    {r m W cap : ℕ} (hW : 1 ≤ W)
    {h : Ω → X → Fin r} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset X) (w : X → ℕ) (hw : ∀ i ∈ S, w i ≤ W)
    {μ_mean μ : ℝ} (hmean : (∑ i ∈ S, (w i : ℝ)) / ((W : ℝ) * (r : ℝ)) ≤ μ_mean)
    (hmean_le : μ_mean ≤ μ) (hm_le : (m : ℝ) ≤ μ)
    (hcap : (W : ℝ) * (μ_mean + 4 * μ) ≤ (cap : ℝ)) :
    (dens {hs : Ω | ∃ j : Fin r, cap ≤ ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
      (r : ℝ) * (2 * ((1 : ℝ) / 2) ^ m) := by
  classical
  refine (dens_exists_le_sum _).trans
    ((sum_le_sum (g := fun _ => 2 * ((1 : ℝ) / 2) ^ m) fun j _ => ?_).trans_eq (by simp))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ)).trans (by norm_num)
  have : Nonempty (Fin r) := ⟨j⟩
  have hW_pos : (0 : ℝ) < W := by exact_mod_cast hW
  have hμ_pos : (0 : ℝ) < μ := (by exact_mod_cast hm : (0 : ℝ) < m).trans_le hm_le
  let g (i : X) (y : Fin r) : ℝ := if y = j then (w i : ℝ) / W else 0
  have hmean_g : ∑ i ∈ S, 𝔼 y : Fin r, g i y ≤ μ_mean := by
    simpa only [g, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte, div_div, ← sum_div] using hmean
  refine ((NNRat.cast_le.2 (dens_le_dens fun hs hhs => mem_filter.2 ⟨mem_univ _, ?_⟩)).trans
    (dens_abs_sum_sub_expect_le hm hh S g (fun i hi y => by
      dsimp only [g]
      split_ifs
      · exact ⟨by positivity, (div_le_one hW_pos).2 (by exact_mod_cast hw i hi)⟩
      · norm_num) (hmean_g.trans hmean_le) (by linarith) (a := 4 * μ) (by positivity))).trans ?_
  · have hge : (cap : ℝ) ≤ ∑ i ∈ S with h hs i = j, (w i : ℝ) := by
      exact_mod_cast (mem_filter.1 hhs).2
    have hsum_g : ∑ i ∈ S, g i (h hs i) = (∑ i ∈ S with h hs i = j, (w i : ℝ)) / W := by
      simp [g, sum_ite, sum_div]
    rw [sum_sub_distrib]
    exact (show 4 * μ ≤ _ by
      linarith [(le_div_iff₀ hW_pos).2
        (by linarith : (μ_mean + 4 * μ) * W ≤ ∑ i ∈ S with h hs i = j, (w i : ℝ))]).trans
      (le_abs_self _)
  · have : 3 * (m : ℝ) * μ / (4 * μ) ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    gcongr

end Cslib.Probability
