/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Tactic.SumRing

/-!
# Peres block-partition chain-crossing identities and binomial bounds

Core block-partition definitions, the exact chain-crossing Abel summation identity, pair-swap
Rademacher symmetrization, and sharp Wallis and Gaussian-tail bounds on binomial weights
underlying the exact constant in Peres's theorem for linear threshold functions
[Peres][Peres2004], [O'Donnell, Section 5.5][ODonnell2014].

## Main definitions

* `Cslib.BitString.blockSum`: signed weight sum of coordinates mapped into a block `r : Fin m`.
* `Cslib.BitString.binomWeight`: normalized binomial weight `C(m - 1, k - 1) / 2 ^ (m - 1)`.
* `Cslib.BitString.blockMidSum`: sum of absolute block sums over the middle blocks `ℓ ≤ r < m - ℓ`.
* `Cslib.BitString.blockPairDiff`: absolute difference `||W_r| - |W_{m - 1 - r}||` of paired outer
  blocks.
* `Cslib.BitString.blockPairDiffSqSum`: sum of squares of the `ℓ` outer paired block differences.
* `Cslib.BitString.chainCrossingProb`: probability over uniform `(z, π)` that the canonical
  monotone block chain crosses the threshold within the middle blocks.

## Main results

* `Cslib.BitString.binomWeight_le_succ`, `Cslib.BitString.binomWeight_mid_eq_centralBinom`:
  monotonicity and central-binomial normalization of `binomWeight`.
* `Cslib.BitString.noiseSensitivity_inv_eq_abel_sum`: exact chain-crossing identity and Abel
  summation for `NS_{1/m}[f]` of a tie-free linear threshold function.
* `Cslib.BitString.chainCrossingProb_eq_expect_rademacher`: pair-swap Rademacher symmetrization of
  `chainCrossingProb`.
* `Cslib.BitString.centralBinom_div_four_pow_lt_inv_sqrt`,
  `Cslib.BitString.choose_half_div_two_pow_lt_sqrt`,
  `Cslib.BitString.binomWeight_le_mid_mul_exp`, `Cslib.BitString.binomWeight_mid_lt_sqrt`:
  sharp Wallis and Gaussian-tail bounds for central and off-center binomial weights.

## Implementation notes

The block-restricted linear threshold function obtained after sign-flipping negative blocks is
packaged via private helpers `blockSignFlip` and `signedBlockRestrict` so its positivity,
decision formula, and monotonicity are stated cleanly as separate lemmas. Similarly, the outer
block involution `pairSwap` carries dedicated evaluation lemmas on the prefix, suffix, and middle
ranges.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
-/

public section

namespace Cslib.BitString

open Finset Function Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Block sums, binomial weights, and chain-crossing probability -/

/-- The signed weight sum of coordinates mapped into block `r : Fin m`. -/
@[expose] def blockSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m) (r : Fin m) : ℝ :=
  ∑ i with π i = r, a i * signVal (z i)

/-- The normalized binomial weight `C(m - 1, k - 1) / 2 ^ (m - 1)` appearing in Peres's
chain-crossing identity. -/
@[expose] noncomputable def binomWeight (m k : ℕ) : ℝ :=
  ((m - 1).choose (k - 1) : ℝ) / 2 ^ (m - 1)

/-- The sum of absolute block sums over the middle blocks `ℓ ≤ r < m - ℓ`. -/
@[expose] noncomputable def blockMidSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) : ℝ :=
  ∑ r : Fin m with ℓ ≤ r.val ∧ r.val < m - ℓ, |blockSum a z π r|

/-- The absolute difference `||W_r| - |W_{m - 1 - r}||` of the `r`-th outer block pair. -/
@[expose] noncomputable def blockPairDiff {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) (r : Fin ℓ) : ℝ :=
  |(|blockSum a z π ⟨r.val, by omega⟩| - |blockSum a z π ⟨m - 1 - r.val, by omega⟩|)|

/-- The sum of squares of the `ℓ` outer paired block differences. -/
@[expose] noncomputable def blockPairDiffSqSum {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) : ℝ :=
  ∑ r : Fin ℓ, blockPairDiff a z π ℓ hℓ r ^ 2

/-- The probability over uniform `(z, π)` that the canonical monotone chain crosses the
threshold within the middle blocks `ℓ ≤ r < m - ℓ`. -/
@[expose] noncomputable def chainCrossingProb (a : ι → ℝ) (θ : ℝ) (m ℓ : ℕ) : ℝ :=
  𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
    if |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
        (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| <
      blockMidSum a z π ℓ then (1 : ℝ) else 0

/-! ### Basic properties of binomial weights -/

/-- The binomial weights `binomWeight m ℓ` are nondecreasing up to the midpoint
`L = (m - 1) / 2`. -/
theorem binomWeight_le_succ {m ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ (m - 1) / 2) :
    binomWeight m ℓ ≤ binomWeight m (ℓ + 1) := by
  simp only [binomWeight, Nat.add_sub_cancel]
  gcongr
  have h := Nat.choose_succ_right_eq (m - 1) (ℓ - 1)
  rw [Nat.sub_add_cancel hℓ1, show m - 1 - (ℓ - 1) = m - ℓ by omega] at h
  exact_mod_cast Nat.le_of_mul_le_mul_right
    (h ▸ Nat.mul_le_mul_left _ (by omega : ℓ ≤ m - ℓ)) (by omega)

/-- For `m ≥ 1`, the midpoint binomial weight equals the normalized central binomial coefficient
`C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋`. -/
theorem binomWeight_mid_eq_centralBinom {m : ℕ} (hm : 1 ≤ m) :
    binomWeight m ((m - 1) / 2 + 1) = ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  simp only [binomWeight, Nat.add_sub_cancel]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hch : (2 * (s + 1)).choose (s + 1) = 2 * (2 * s + 1).choose s := by
      have h := Nat.add_one_mul_choose_eq (2 * s + 1) s
      rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega] at h
      nlinarith
    rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show (2 * s + 1) / 2 = s by omega,
      show 2 * (s + 1) / 2 = s + 1 by omega, hch, show (4 : ℝ) ^ (s + 1) = 2 * 2 ^ (2 * s + 1) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring]
    push_cast
    ring
  · rw [show 2 * r + 1 - 1 = 2 * r by omega, show 2 * r / 2 = r by omega,
      show (2 * r + 1) / 2 = r by omega, show (4 : ℝ) ^ r = 2 ^ (2 * r) by
        rw [pow_mul]
        norm_num]

/-! ### Exact chain-crossing identity and Abel summation (Lemma 4.1) -/

private theorem signVal_decide_neg_mul (x : ℝ) : signVal (decide (x < 0)) * x = |x| := by
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx]
  · simp [hx, abs_of_nonneg (not_lt.mp hx)]

private theorem totalInfluence_comp_add_right {m : ℕ} (g : (Fin m → Bool) → Bool)
    (s : Fin m → Bool) :
    totalInfluence (fun w => signVal (g (w + s))) = totalInfluence (fun w => signVal (g w)) := by
  refine sum_congr rfl fun j _ => ?_
  have hupd (w : Fin m → Bool) : update w j (!w j) + s = update (w + s) j (!(w + s) j) :=
    funext fun r => by
      by_cases hr : r = j
      · subst hr
        simp only [Pi.add_apply, update_self, Bool.add_eq_xor]
        cases w r <;> cases s r <;> rfl
      · simp [hr]
  simp only [influence_signVal, hupd]
  exact Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ => rfl

private theorem sum_choose_mul_sub_eq_sum_binomWeight {m : ℕ} (hm : 1 ≤ m) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) / 2 ^ m) * ((2 * (k : ℝ) - m) / m) * F k) =
      ∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((F k - F (k - 1)) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let w : ℕ → ℝ := fun j => (n.choose j : ℝ) / 2 ^ (n + 1)
  have hrhs : (∑ k ∈ Finset.Icc 1 (n + 1), binomWeight (n + 1) k * ((F k - F (k - 1)) / 2)) =
      (∑ j ∈ Finset.range (n + 1), w j * F (j + 1)) - ∑ j ∈ Finset.range (n + 1), w j * F j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [binomWeight, w, Nat.add_comm 1 j, Nat.add_sub_cancel, pow_succ]
    ring
  have hshift : (∑ j ∈ Finset.range (n + 1), w j * F j) =
      w 0 * F 0 + ∑ j ∈ Finset.range (n + 1), w (j + 1) * F (j + 1) := by
    have h1 := Finset.sum_range_succ (fun j => w j * F j) (n + 1)
    have h2 := Finset.sum_range_succ' (fun j => w j * F j) (n + 1)
    have hm0 : w (n + 1) = 0 := by simp [w]
    linarith [show w (n + 1) * F (n + 1) = 0 by rw [hm0, zero_mul]]
  rw [hrhs, hshift, Finset.sum_range_succ', sub_add_eq_sub_sub, sub_right_comm, ← sum_sub_distrib,
    sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul]
    congr 1
    have h1 : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) = ((n + 1).choose (j + 1) : ℝ) * (j + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have h2 : ((n + 1).choose (j + 1) : ℝ) = (n.choose j : ℝ) + (n.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n j
    simp only [w, Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
    field_simp
    nlinarith
  · simp only [w, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    field_simp
    ring

private theorem sum_crossing_antitone {b : ℕ → Bool} (hb : Antitone b) {p q : ℕ} (hpq : p ≤ q) :
    (∑ k ∈ Finset.Icc (p + 1) q, (signVal (b k) - signVal (b (k - 1))) / 2) =
      if b p = true ∧ b q = false then 1 else 0 := by
  have hsum : (∑ k ∈ Finset.Icc (p + 1) q, (signVal (b k) - signVal (b (k - 1))) / 2) =
      (signVal (b q) - signVal (b p)) / 2 := by
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q _ ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  rw [hsum]
  have hle := hb hpq
  cases h1 : b p <;> cases h2 : b q <;> simp_all [signVal, Bool.le_iff_imp]

private theorem binomWeight_eq_abel_sum {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    binomWeight m k = binomWeight m 1 + ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2),
        if ℓ + 1 ≤ k ∧ k ≤ m - ℓ then binomWeight m (ℓ + 1) - binomWeight m ℓ else 0 := by
  set d := min (k - 1) (m - k)
  have hsymm : binomWeight m k = binomWeight m (d + 1) := by
    simp only [binomWeight, Nat.add_sub_cancel]
    rcases le_total (k - 1) (m - k) with h | h
    · rw [show d = k - 1 from min_eq_left h]
    · rw [show d = m - k from min_eq_right h,
        ← show m - 1 - (k - 1) = m - k by omega, Nat.choose_symm (by omega)]
  have hfilt : (Finset.Icc 1 ((m - 1) / 2)).filter (fun ℓ => ℓ + 1 ≤ k ∧ k ≤ m - ℓ) =
      Finset.Icc 1 d := by
    ext ℓ
    simp only [mem_filter, mem_Icc]
    omega
  rw [hsymm, ← sum_filter, hfilt, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have htel := Finset.sum_range_sub (fun j => binomWeight m (j + 1)) d
  simpa only [Nat.add_comm 1, add_zero, sub_eq_iff_eq_add', eq_comm] using htel

/-- Any Boolean vector `w : Fin m → Bool` can be permuted so that its `false` entries occupy
the prefix `r < #{i | w i = false}`. -/
private theorem exists_perm_comp_eq_prefixThreshold {m : ℕ} (w : Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m), ∀ r, w (σ r) = decide (#{i : Fin m | w i = false} ≤ r.val) := by
  set k := #{i : Fin m | w i = false}
  have hk_le : k ≤ m := by
    simpa only [card_univ, Fintype.card_fin] using card_le_univ {r : Fin m | w r = false}
  have hcard_lt : Fintype.card {i : Fin m // i.val < k} = k := by
    conv_rhs => rw [← Fintype.card_fin k]
    exact Fintype.card_congr
      ⟨fun i => ⟨i.val.val, i.property⟩, fun j => ⟨⟨j.val, by omega⟩, j.isLt⟩,
        fun _ => rfl, fun _ => rfl⟩
  have hcard_ge : Fintype.card {i : Fin m // ¬i.val < k} =
      Fintype.card {r : Fin m // ¬w r = false} := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin m => i.val < k)
    have h2 := Fintype.card_subtype_compl (fun r : Fin m => w r = false)
    have hcard_w : Fintype.card {r : Fin m // w r = false} = k := Fintype.card_subtype _
    rw [hcard_lt, Fintype.card_fin] at h1
    rw [hcard_w, Fintype.card_fin] at h2
    omega
  let e₁ := Fintype.equivOfCardEq (hcard_lt.trans (Fintype.card_subtype _).symm)
  let e₂ := Fintype.equivOfCardEq hcard_ge
  refine ⟨(Equiv.sumCompl _).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl _)),
    fun r => ?_⟩
  by_cases hr : r.val < k
  · simpa [hr, not_le.mpr hr] using (e₁ ⟨r, hr⟩).property
  · simpa [hr, not_lt.mp hr] using Bool.eq_true_of_not_eq_false (e₂ ⟨r, hr⟩).property

/-- The count of Boolean vectors in `Fin m → Bool` with `k` `false` entries is `C(m, k)`. -/
private theorem card_filter_count_false_eq_choose (m k : ℕ) :
    #(Finset.univ.filter fun w : Fin m → Bool => #{r : Fin m | w r = false} = k) = m.choose k := by
  conv_rhs => rw [← Fintype.card_fin m, ← card_univ, ← card_powersetCard]
  refine card_nbij' (fun w => univ.filter fun r : Fin m => w r = false) (fun s r => decide (r ∉ s))
    (fun _ hw => mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hw).2⟩))
    (fun s hs => by
      simp only [mem_coe, mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_not]
      simpa only [filter_mem_eq_inter, univ_inter] using (mem_powersetCard.mp hs).2)
    (fun w _ => funext fun r => by cases h : w r <;> simp [h])
    (fun _ _ => by simp)

/-- Abel summation of binomial weights against an antitone Boolean chain `b : ℕ → Bool`. -/
private theorem abel_sum_antitone_crossing {m : ℕ} {b : ℕ → Bool} (hb : Antitone b) :
    (∑ k ∈ Finset.Icc 1 m, binomWeight m k * ((signVal (b k) - signVal (b (k - 1))) / 2)) =
      binomWeight m 1 * (if b 0 = true ∧ b m = false then (1 : ℝ) else 0) +
        ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2), (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
          (if b ℓ = true ∧ b (m - ℓ) = false then (1 : ℝ) else 0) := by
  rw [sum_congr rfl fun k hk => by
      rw [binomWeight_eq_abel_sum (mem_Icc.mp hk).1 (mem_Icc.mp hk).2, add_mul, sum_mul],
    sum_add_distrib, ← mul_sum, sum_crossing_antitone hb (Nat.zero_le m), Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun ℓ hℓ => ?_
  have hℓm : ℓ ≤ m - ℓ := by
    have := (mem_Icc.mp hℓ).2
    omega
  rw [← sum_crossing_antitone hb hℓm, mul_sum]
  simp only [ite_mul, zero_mul, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_Icc]
  omega

omit [DecidableEq ι] in
/-- Threshold chain crossing at level `ℓ` (`2 * ℓ ≤ m`) is equivalent to the outer-prefix
difference lying within `blockMidSum a z π ℓ` of `θ`. -/
private theorem blockSum_chain_crossing_iff {m : ℕ} (a : ι → ℝ) (θ : ℝ)
    (z : ι → Bool) (π : ι → Fin m) {ℓ : ℕ} (hℓ : 2 * ℓ ≤ m)
    (hne : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) - θ ≠ 0) :
    (decide (∑ r : Fin m, |blockSum a z π r| * signVal (decide (ℓ ≤ r.val)) - θ < 0) = true ∧
      decide (∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) - θ < 0) = false) ↔
      |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
          (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π ℓ := by
  have hval1 : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (ℓ ≤ r.val)) =
      (∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) - blockMidSum a z π ℓ -
        ∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r| := by
    simp only [blockMidSum, sum_filter, ← sum_sub_distrib, signVal, decide_eq_true_eq]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> first | omega | ring
  have hval2 : ∑ r : Fin m, |blockSum a z π r| * signVal (decide (m - ℓ ≤ r.val)) =
      (∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) + blockMidSum a z π ℓ -
        ∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r| := by
    simp only [blockMidSum, sum_filter, ← sum_add_distrib, ← sum_sub_distrib, signVal,
      decide_eq_true_eq]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> first | omega | ring
  rw [hval2] at hne
  simp only [hval1, hval2, decide_eq_true_iff, decide_eq_false_iff_not, not_lt, abs_lt]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hlt := lt_of_le_of_ne h2 hne.symm
  constructor <;> linarith

/-- Sign mask flipping each block `r` whose `blockSum` is negative. -/
private noncomputable def blockSignFlip {m : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m) :
    Fin m → Bool :=
  fun r => decide (blockSum a z π r < 0)

/-- The block-restricted Boolean function obtained after sign-flipping negative blocks. -/
private noncomputable def signedBlockRestrict {m : ℕ} (f : (ι → Bool) → Bool) (a : ι → ℝ)
    (z : ι → Bool) (π : ι → Fin m) (w : Fin m → Bool) : Bool :=
  f (z + fun i => (w + blockSignFlip a z π) (π i))

omit [DecidableEq ι] in
/-- After flipping negative blocks, `signedBlockRestrict` satisfies the strict sign inequality with
nonnegative block weights `|blockSum a z π r|`. -/
private theorem signedBlockRestrict_pos {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ}
    (z : ι → Bool) (π : ι → Fin m) (w : Fin m → Bool) :
    0 < signVal (signedBlockRestrict f a z π w) *
      (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ) := by
  have hlin : ∑ i, a i * signVal ((z + fun i => (w + blockSignFlip a z π) (π i)) i) =
      ∑ r : Fin m, |blockSum a z π r| * signVal (w r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    rw [← signVal_decide_neg_mul (blockSum a z π r)]
    conv_rhs =>
      lhs
      rhs
      rw [blockSum]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [Pi.add_apply, Bool.add_eq_xor, signVal_xor, blockSignFlip, (mem_filter.mp hi).2]
    ring
  simpa only [signedBlockRestrict, hlin] using
    hf (z + fun i => (w + blockSignFlip a z π) (π i))

omit [DecidableEq ι] in
/-- `signedBlockRestrict` agrees with the threshold decision rule for `|blockSum a z π r|`. -/
private theorem signedBlockRestrict_eq_decide {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ}
    (z : ι → Bool) (π : ι → Fin m) (w : Fin m → Bool) :
    signedBlockRestrict f a z π w =
      decide (∑ r : Fin m, |blockSum a z π r| * signVal (w r) - θ < 0) := by
  have hp := signedBlockRestrict_pos hf z π w
  cases hval : signedBlockRestrict f a z π w <;>
    simp only [hval, signVal_false, signVal_true, one_mul, neg_mul, Left.neg_pos_iff] at hp
  · simp [not_lt.mpr hp.le]
  · simp [hp]

omit [DecidableEq ι] in
/-- `signedBlockRestrict` is monotone in the block-sign vector `w`. -/
private theorem signedBlockRestrict_monotone {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ}
    (z : ι → Bool) (π : ι → Fin m) :
    Monotone (signedBlockRestrict f a z π) := by
  intro w₁ w₂ hw
  simp only [signedBlockRestrict_eq_decide hf, Bool.le_iff_imp, decide_eq_true_eq]
  refine lt_of_le_of_lt (sub_le_sub_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) θ)
  have hr := hw r
  cases h1 : w₁ r <;> cases h2 : w₂ r <;> simp_all [signVal, Bool.le_iff_imp]

private theorem sum_signVal_eq_two_mul_count_false_sub {m : ℕ} (w : Fin m → Bool) :
    ∑ r : Fin m, signVal (w r) = 2 * (#{r : Fin m | w r = false} : ℝ) - m := by
  have hpt (r : Fin m) : signVal (w r) = 2 * (if w r = false then (1 : ℝ) else 0) - 1 := by
    cases w r <;> norm_num [signVal]
  simp only [hpt, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Canonical prefix-threshold block vector with `false` on `r < k` and `true` on `k ≤ r`. -/
private def prefixThreshold (m k : ℕ) (r : Fin m) : Bool :=
  decide (k ≤ r.val)

/-- By permutation symmetry of `π`, the expected value of `signVal (signedBlockRestrict ... w)`
depends on `w` only through its count of `false` entries. -/
private theorem expect_signedBlockRestrict_eq_prefixThreshold {f : (ι → Bool) → Bool}
    {a : ι → ℝ} {θ : ℝ} (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ))
    {m : ℕ} (z : ι → Bool) (w : Fin m → Bool) :
    (𝔼 π : ι → Fin m, signVal (signedBlockRestrict f a z π w)) =
      𝔼 π : ι → Fin m,
        signVal (signedBlockRestrict f a z π
          (prefixThreshold m #{i : Fin m | w i = false})) := by
  obtain ⟨σ, hwσ⟩ := exists_perm_comp_eq_prefixThreshold w
  refine Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) σ.symm) _ _ fun π =>
    congrArg signVal ?_
  rw [signedBlockRestrict_eq_decide hf, signedBlockRestrict_eq_decide hf]
  refine congrArg (fun x => decide (x - θ < 0)) ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun r _ => ?_
  have hblk : blockSum a z (σ.symm ∘ π) r = blockSum a z π (σ r) := by
    simp only [blockSum, comp_apply]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Equiv.symm_apply_eq]
  change |blockSum a z π (σ r)| * signVal (w (σ r)) =
    |blockSum a z (σ.symm ∘ π) r| * signVal (prefixThreshold m #{i : Fin m | w i = false} r)
  rw [hblk, prefixThreshold, hwσ]

/-- Expressing the `π`-averaged normalized total influence at fixed `z` as the expected Abel sum
along the canonical prefix-threshold chain `prefixThreshold m k`. -/
private theorem inv_mul_expect_totalInfluence_blockRestrict_eq_abel {f : (ι → Bool) → Bool}
    {a : ι → ℝ} {θ : ℝ} (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ))
    {m : ℕ} (hm : 1 ≤ m) (z : ι → Bool) :
    ((m : ℝ)⁻¹ * 𝔼 π : ι → Fin m,
        totalInfluence fun w : Fin m → Bool => signVal (f (z + fun i => w (π i)))) =
      𝔼 π : ι → Fin m, ∑ k ∈ Finset.Icc 1 m,
        binomWeight m k *
          ((signVal (signedBlockRestrict f a z π (prefixThreshold m k)) -
            signVal (signedBlockRestrict f a z π (prefixThreshold m (k - 1)))) / 2) := by
  have : NeZero m := ⟨by omega⟩
  have hinf (π : ι → Fin m) :
      totalInfluence (fun w : Fin m → Bool => signVal (f (z + fun i => w (π i)))) =
        𝔼 w : Fin m → Bool,
          signVal (signedBlockRestrict f a z π w) * ∑ r : Fin m, signVal (w r) := by
    rw [← totalInfluence_comp_add_right (fun w => f (z + fun i => w (π i))) (blockSignFlip a z π)]
    change totalInfluence (fun w => signVal (signedBlockRestrict f a z π w)) = _
    rw [totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone
      (signedBlockRestrict_monotone hf z π)]
    simp only [fourierCoeff, chi, prod_singleton, ← signVal_eq_neg_one_pow, ← expect_sum_comm,
      ← mul_sum]
  simp only [hinf]
  rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, ← mul_assoc,
    mul_comm (m : ℝ)⁻¹, mul_assoc, mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin m → Bool => #{r : Fin m | w r = false})
      (t := Finset.range (m + 1)) fun w _ => mem_range.mpr (Nat.lt_succ_of_le (by
        simpa only [card_univ, Fintype.card_fin] using card_le_univ {r : Fin m | w r = false})),
    mul_sum]
  have hfib : (∑ k ∈ Finset.range (m + 1), (2 ^ m : ℝ)⁻¹ *
      ∑ w ∈ univ.filter fun w : Fin m → Bool => #{r : Fin m | w r = false} = k,
        (m : ℝ)⁻¹ * 𝔼 π : ι → Fin m, signVal (signedBlockRestrict f a z π w) * ∑ r, signVal (w r)) =
    ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) / 2 ^ m) * ((2 * (k : ℝ) - m) / m) *
      𝔼 π : ι → Fin m, signVal (signedBlockRestrict f a z π (prefixThreshold m k)) := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun w hw => by
        rw [← expect_mul, sum_signVal_eq_two_mul_count_false_sub,
          expect_signedBlockRestrict_eq_prefixThreshold hf, (mem_filter.mp hw).2],
      sum_const, card_filter_count_false_eq_choose, nsmul_eq_mul]
    ring
  rw [hfib, sum_choose_mul_sub_eq_sum_binomWeight hm, expect_sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← expect_sub_distrib, Finset.expect_div, ← mul_expect]

/-- **Lemma 4.1 (Exact Chain-Crossing Identity & Abel Summation)** [Peres][Peres2004],
[O'Donnell, Section 5.5][ODonnell2014]. -/
theorem noiseSensitivity_inv_eq_abel_sum {f : (ι → Bool) → Bool} {a : ι → ℝ} {θ : ℝ}
    (hf : ∀ x, 0 < signVal (f x) * (∑ i, a i * signVal (x i) - θ)) {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (m : ℝ)⁻¹ f =
      binomWeight m 1 * chainCrossingProb a θ m 0 +
        ∑ ℓ ∈ Finset.Icc 1 ((m - 1) / 2),
          (binomWeight m (ℓ + 1) - binomWeight m ℓ) * chainCrossingProb a θ m ℓ := by
  have : NeZero m := ⟨by omega⟩
  rw [noiseSensitivity_inv_eq_expect_totalInfluence _ _ (by omega), mul_expect,
    expect_congr rfl fun z _ => inv_mul_expect_totalInfluence_blockRestrict_eq_abel hf hm z]
  simp only [chainCrossingProb, mul_expect, ← expect_sum_comm, ← expect_add_distrib]
  refine expect_congr rfl fun z _ => expect_congr rfl fun π _ => ?_
  have hb_anti : Antitone (fun k => signedBlockRestrict f a z π (prefixThreshold m k)) :=
    fun _ _ hk => signedBlockRestrict_monotone hf z π fun _ => by
      simp only [prefixThreshold, Bool.le_iff_imp, decide_eq_true_eq]
      exact hk.trans
  have hcross (ℓ : ℕ) (hℓ : 2 * ℓ ≤ m) :
      (signedBlockRestrict f a z π (prefixThreshold m ℓ) = true ∧
        signedBlockRestrict f a z π (prefixThreshold m (m - ℓ)) = false) ↔
      |(∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
          (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) - θ| < blockMidSum a z π ℓ := by
    simp only [signedBlockRestrict_eq_decide hf, prefixThreshold]
    refine blockSum_chain_crossing_iff a θ z π hℓ fun h0 => ?_
    have hp := signedBlockRestrict_pos hf z π (prefixThreshold m (m - ℓ))
    simp only [prefixThreshold, h0, mul_zero, lt_self_iff_false] at hp
  rw [abel_sum_antitone_crossing hb_anti,
    if_congr (by simpa only [Nat.sub_zero] using hcross 0 (by omega)) rfl rfl]
  exact congrArg _ (sum_congr rfl fun ℓ hℓ =>
    congrArg _ (if_congr (hcross ℓ ((Nat.mul_le_mul_left 2 (mem_Icc.mp hℓ).2).trans
      ((Nat.mul_div_le _ 2).trans (Nat.sub_le m 1)))) rfl rfl))

/-! ### Pair-swap symmetry (Lemma 4.2) -/

private def pairSwapFun {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (j : Fin m) : Fin m :=
  if h1 : j.val < ℓ then if ε ⟨j.val, h1⟩ then ⟨m - 1 - j.val, by omega⟩ else j
  else if h2 : m - ℓ ≤ j.val then
    if ε ⟨m - 1 - j.val, by omega⟩ then ⟨m - 1 - j.val, by omega⟩ else j
  else j

private theorem pairSwapFun_involutive {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) :
    Function.Involutive (pairSwapFun hℓ ε) := fun j => by
  have hj := j.isLt
  by_cases h1 : j.val < ℓ
  · cases hε : ε ⟨j.val, h1⟩
    · simp [pairSwapFun, h1, hε]
    · simp only [pairSwapFun, h1, dite_true, hε, ite_true, show ¬(m - 1 - j.val < ℓ) by omega,
        show m - ℓ ≤ m - 1 - j.val by omega, dite_false,
        show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin ℓ) = ⟨j.val, h1⟩ from
          Fin.ext (show m - 1 - (m - 1 - j.val) = j.val by omega)]
      exact Fin.ext (show m - 1 - (m - 1 - j.val) = j.val by omega)
  · by_cases h2 : m - ℓ ≤ j.val
    · cases hε : ε ⟨m - 1 - j.val, by omega⟩
      · simp [pairSwapFun, h1, h2, hε]
      · simp only [pairSwapFun, h1, h2, dite_false, dite_true, hε, ite_true,
          show m - 1 - j.val < ℓ by omega]
        exact Fin.ext (show m - 1 - (m - 1 - j.val) = j.val by omega)
    · simp [pairSwapFun, h1, h2]

private def pairSwap {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) : Equiv.Perm (Fin m) :=
  (pairSwapFun_involutive hℓ ε).toPerm

private theorem pairSwap_apply_lt {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (r : Fin ℓ) :
    pairSwap hℓ ε ⟨r.val, by omega⟩ =
      if ε r then ⟨m - 1 - r.val, by omega⟩ else ⟨r.val, by omega⟩ := by
  simp [pairSwap, pairSwapFun, r.isLt]

private theorem pairSwap_apply_ge {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (r : Fin ℓ) :
    pairSwap hℓ ε ⟨m - 1 - r.val, by omega⟩ =
      if ε r then ⟨r.val, by omega⟩ else ⟨m - 1 - r.val, by omega⟩ := by
  have hr := r.isLt
  simp only [pairSwap, Function.Involutive.coe_toPerm, pairSwapFun,
    show ¬(m - 1 - r.val < ℓ) by omega, show m - ℓ ≤ m - 1 - r.val by omega,
    dite_false, dite_true,
    show (⟨m - 1 - (m - 1 - r.val), by omega⟩ : Fin ℓ) = r from
      Fin.ext (show m - 1 - (m - 1 - r.val) = r.val by omega)]
  split_ifs
  · exact Fin.ext (show m - 1 - (m - 1 - r.val) = r.val by omega)
  · rfl

private theorem pairSwap_apply_mid {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) {j : Fin m}
    (hj1 : ℓ ≤ j.val) (hj2 : j.val < m - ℓ) :
    pairSwap hℓ ε j = j := by
  simp [pairSwap, pairSwapFun, show ¬(j.val < ℓ) by omega, show ¬(m - ℓ ≤ j.val) by omega]

omit [DecidableEq ι] in
private theorem blockSum_comp_pairSwap {m ℓ : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) (r : Fin m) :
    blockSum a z (pairSwap hℓ ε ∘ π) r = blockSum a z π (pairSwap hℓ ε r) := by
  have hinv (j : Fin m) : pairSwap hℓ ε (pairSwap hℓ ε j) = j := pairSwapFun_involutive hℓ ε j
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, comp_apply]
  exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩

omit [DecidableEq ι] in
private theorem sub_outer_blockSum_eq_sum {m ℓ : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (hℓ : 2 * ℓ ≤ m) :
    (∑ r : Fin m with r.val < ℓ, |blockSum a z π r|) -
      (∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r|) =
      ∑ r : Fin ℓ,
        (|blockSum a z π ⟨r.val, by omega⟩| - |blockSum a z π ⟨m - 1 - r.val, by omega⟩|) := by
  have hlt (g : Fin m → ℝ) :
      ∑ r : Fin m with r.val < ℓ, g r = ∑ r : Fin ℓ, g ⟨r.val, by omega⟩ :=
    (sum_bij (s := (univ : Finset (Fin ℓ))) (t := univ.filter fun r : Fin m => r.val < ℓ)
      (fun r _ => ⟨r.val, by omega⟩) (fun r _ => by simp [r.isLt])
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j hj => ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩)
      fun _ _ => rfl).symm
  have hge : ∑ r : Fin m with m - ℓ ≤ r.val, |blockSum a z π r| =
      ∑ r : Fin m with r.val < ℓ, |blockSum a z π r.rev| := by
    simp only [sum_filter]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun r _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hge, hlt, hlt, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [show (⟨r.val, by omega⟩ : Fin m).rev = ⟨m - 1 - r.val, by omega⟩ from
    Fin.ext ((Fin.val_rev _).trans (show m - (r.val + 1) = m - 1 - r.val by omega))]

omit [DecidableEq ι] in
private theorem blockMidSum_comp_pairSwap {m ℓ : ℕ} (a : ι → ℝ) (z : ι → Bool) (π : ι → Fin m)
    (hℓ : 2 * ℓ ≤ m) (ε : Fin ℓ → Bool) :
    blockMidSum a z (pairSwap hℓ ε ∘ π) ℓ = blockMidSum a z π ℓ :=
  sum_congr rfl fun _ hj => by
    rw [blockSum_comp_pairSwap,
      pairSwap_apply_mid hℓ ε (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2]

/-- **Lemma 4.2 (Pair-Swap Symmetry)** for `chainCrossingProb`. -/
theorem chainCrossingProb_eq_expect_rademacher (a : ι → ℝ) (θ : ℝ) {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) :
    chainCrossingProb a θ m ℓ =
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, 𝔼 ε : Fin ℓ → Bool,
        if |∑ r : Fin ℓ, signVal (ε r) * blockPairDiff a z π ℓ hℓ r - θ| <
          blockMidSum a z π ℓ then (1 : ℝ) else 0 := by
  simp only [chainCrossingProb, sub_outer_blockSum_eq_sum _ _ _ hℓ]
  refine expect_congr rfl fun z _ => ?_
  let d : (ι → Fin m) → Fin ℓ → ℝ := fun π r =>
    |blockSum a z π ⟨r.val, by omega⟩| - |blockSum a z π ⟨m - 1 - r.val, by omega⟩|
  have hswap (ε : Fin ℓ → Bool) (π : ι → Fin m) :
      ∑ r : Fin ℓ, d (pairSwap hℓ ε ∘ π) r = ∑ r : Fin ℓ, signVal (ε r) * d π r :=
    sum_congr rfl fun r _ => by
      simp only [d, blockSum_comp_pairSwap, pairSwap_apply_lt, pairSwap_apply_ge]
      cases ε r <;> simp [signVal]
  rw [← Fintype.expect_const (ι := Fin ℓ → Bool) (𝔼 π : ι → Fin m, _),
    expect_congr rfl fun ε _ =>
      (Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) (pairSwap hℓ ε)) _ _ fun π => by
        change (if |∑ r, signVal (ε r) * d π r - θ| < blockMidSum a z π ℓ then (1 : ℝ) else 0) =
          if |∑ r, d (pairSwap hℓ ε ∘ π) r - θ| < blockMidSum a z (pairSwap hℓ ε ∘ π) ℓ then
            (1 : ℝ) else 0
        rw [hswap, blockMidSum_comp_pairSwap]).symm,
    Finset.expect_comm]
  refine expect_congr rfl fun π _ =>
    (Fintype.expect_equiv (Equiv.addRight fun r => decide (d π r < 0)) _ _ fun ε =>
      congrArg (fun x => if |x - θ| < blockMidSum a z π ℓ then (1 : ℝ) else 0) <|
        sum_congr rfl fun r _ => by
          simp only [blockPairDiff, d, Equiv.coe_addRight, Pi.add_apply, Bool.add_eq_xor,
            signVal_xor, mul_assoc, signVal_decide_neg_mul]).symm

/-! ### Wallis and Gaussian-tail binomial bounds (Lemma 4.5) -/

/-- **Lemma 4.5(1) (Sharp Wallis upper bound)**: `C(2r, r) / 4^r < 1 / √(π (r + 1 / 4))`. -/
theorem centralBinom_div_four_pow_lt_inv_sqrt (r : ℕ) :
    ((2 * r).choose r : ℝ) / 4 ^ r < 1 / √(Real.pi * (r + 1 / 4)) := by
  let c : ℕ → ℝ := fun n => (Nat.centralBinom n : ℝ) / 4 ^ n
  let a : ℕ → ℝ := fun n => c n ^ 2 * ((n : ℝ) + 1 / 4)
  have hc_pos (n : ℕ) : 0 < c n :=
    div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos n)) (by positivity)
  have ha_strictMono : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    have hdiff : a (n + 1) - a n = c n ^ 2 / (4 * (2 * (n : ℝ) + 2) ^ 2) := by
      simp only [a, c, Real.centralBinom_div_four_pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    linarith [div_pos (sq_pos_of_pos (hc_pos n))
      (by positivity : (0 : ℝ) < 4 * (2 * (n : ℝ) + 2) ^ 2)]
  have ha_tendsto : Tendsto a atTop (𝓝 (1 / Real.pi)) := by
    have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 4) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) :=
      (show Tendsto (fun n : ℕ => 1 / 2 - (4 * (2 * (n : ℝ) + 1))⁻¹) atTop (𝓝 (1 / 2)) by
        simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub <|
          tendsto_inv_atTop_zero.comp <|
          (((tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two' ℝ)).atTop_add
            tendsto_const_nhds).const_mul_atTop (by norm_num))).congr fun n => by
        field_simp
        ring
    rw [show (1 / Real.pi : ℝ) = 1 / 2 * (Real.pi / 2)⁻¹ by field_simp]
    refine (hfrac.mul
      (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity))).congr fun n => ?_
    simp only [Real.Wallis.inv_W_eq, a, c]
    field_simp
  have ha_lt : a r < 1 / Real.pi := (ha_strictMono (Nat.lt_succ_self r)).trans_le <|
    ge_of_tendsto ha_tendsto (eventually_atTop.mpr ⟨r + 1, fun _ hn => ha_strictMono.monotone hn⟩)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Nat.centralBinom_eq_two_mul_choose]
  refine (pow_lt_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
  have h1 := (lt_div_iff₀' Real.pi_pos).mp ha_lt
  dsimp only [a, c] at h1
  linarith

/-- **Lemma 4.5(2)**: `C(d, ⌊d / 2⌋) / 2 ^ d < √(2 / (π d))` for all `d ≥ 1`. -/
theorem choose_half_div_two_pow_lt_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d.choose (d / 2) : ℝ) / 2 ^ d < √(2 / (Real.pi * d)) := by
  have hmid : (d.choose (d / 2) : ℝ) / 2 ^ d =
      ((2 * ((d + 1) / 2)).choose ((d + 1) / 2) : ℝ) / 4 ^ ((d + 1) / 2) := by
    simpa only [binomWeight, Nat.add_sub_cancel] using
      binomWeight_mid_eq_centralBinom (m := d + 1) (by omega)
  rw [hmid]
  refine (centralBinom_div_four_pow_lt_inv_sqrt ((d + 1) / 2)).trans ?_
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hd_le : (d : ℝ) ≤ 2 * ((d + 1) / 2 : ℕ) := by
    exact_mod_cast (by omega : d ≤ 2 * ((d + 1) / 2))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

private theorem one_sub_div_one_add_le_exp_neg_two_mul {x : ℝ} (hx : 0 ≤ x) :
    (1 - x) / (1 + x) ≤ Real.exp (-(2 * x)) := by
  let f : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
  have hf (t : ℝ) : HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := by
    convert (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_neg t).exp).sub
      (((hasDerivAt_id' t).const_sub 1).mul (Real.hasDerivAt_exp t)) using 1
    ring
  have h0x : 0 ≤ f x := by
    simpa [f] using monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      (fun s hs => (hf s).deriv ▸ mul_nonneg (interior_subset hs).1
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [(interior_subset hs).1]))))
      ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [div_le_iff₀ (by linarith : 0 < 1 + x), show -(2 * x) = -x - x by ring, Real.exp_sub,
    mul_comm, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos x)]
  linarith

/-- Single-step exponential ratio bound for `binomWeight m r` up to the midpoint. -/
private theorem binomWeight_le_succ_mul_exp {m r : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r)
    (hrL : r ≤ (m - 1) / 2) :
    binomWeight m r ≤ binomWeight m (r + 1) * Real.exp (-(2 * ((m : ℝ) - 2 * r) / m)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmr : (m : ℝ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ r))
  have hratio : binomWeight m r = ((r : ℝ) / ((m : ℝ) - r)) * binomWeight m (r + 1) := by
    have hnat := Nat.choose_succ_right_eq (m - 1) (r - 1)
    rw [Nat.sub_add_cancel hr1, show m - 1 - (r - 1) = m - r by omega] at hnat
    have hmul : ((m - 1).choose r : ℝ) * r = ((m - 1).choose (r - 1) : ℝ) * ((m : ℝ) - r) := by
      rw [← Nat.cast_sub (by omega : r ≤ m)]
      exact_mod_cast hnat
    simp only [binomWeight, Nat.add_sub_cancel]
    field_simp
    linarith
  rw [hratio, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have h2r : (2 * r : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * r ≤ m)
  have hx0 : 0 ≤ ((m : ℝ) - 2 * r) / m := div_nonneg (by linarith) hmpos.le
  refine (show (r : ℝ) / ((m : ℝ) - r) =
      (1 - ((m : ℝ) - 2 * r) / m) / (1 + ((m : ℝ) - 2 * r) / m) by
    rw [div_eq_div_iff hmr (by linarith : 1 + ((m : ℝ) - 2 * r) / m ≠ 0)]
    field_simp
    ring).symm ▸ (one_sub_div_one_add_le_exp_neg_two_mul hx0).trans_eq
      (congrArg Real.exp (by ring))

/-- **Lemma 4.5(3a) (Gaussian tail of binomial weights)**. -/
theorem binomWeight_le_mid_mul_exp {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ (m - 1) / 2) :
    binomWeight m ℓ ≤
      binomWeight m ((m - 1) / 2 + 1) * Real.exp (-(((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let L := (m - 1) / 2
  have hprod : ∀ d : ℕ, ℓ + d ≤ L + 1 → binomWeight m ℓ ≤ binomWeight m (ℓ + d) *
        Real.exp (-(2 / (m : ℝ) * ∑ j ∈ Finset.range d, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ)))) := by
    intro d
    induction d with
    | zero => exact fun _ => by simp
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans <| (mul_le_mul_of_nonneg_right
        (binomWeight_le_succ_mul_exp hm (by omega) (by omega)) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_assoc]
      congr 2
      ring
  have hmain := hprod (L + 1 - ℓ) (by omega)
  rw [show ℓ + (L + 1 - ℓ) = L + 1 by omega] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (div_nonneg (Nat.cast_nonneg _) (by positivity)))
  set n := L + 1 - ℓ
  have hsum_val : (∑ j ∈ Finset.range n, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ))) =
      (n : ℝ) * ((m : ℝ) - 2 * ℓ - n + 1) := by
    have h2j : 2 * ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : (((∑ j ∈ Finset.range n, j) * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two n
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      linarith
    have hlin : (∑ j ∈ Finset.range n, ((m : ℝ) - 2 * ((ℓ + j : ℕ) : ℝ))) =
        (n : ℝ) * (m - 2 * ℓ) - 2 * ∑ j ∈ Finset.range n, (j : ℝ) := by
      sum_ring [Nat.cast_add, mul_add, Finset.card_range]
    linarith
  have hlo : (m : ℝ) ≤ 2 * n + 2 * ℓ := by exact_mod_cast (by omega : m ≤ 2 * n + 2 * ℓ)
  have hhi : (2 * n + 2 * ℓ : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 2 * n + 2 * ℓ ≤ m + 1)
  have hu : (2 * ℓ : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * ℓ ≤ m)
  rw [hsum_val]
  have hq : ((m : ℝ) - 2 * ℓ) ^ 2 / 4 ≤ (n : ℝ) * ((m : ℝ) - 2 * ℓ - n + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 / m),
    show 2 / (m : ℝ) * (((m : ℝ) - 2 * ℓ) ^ 2 / 4) = ((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m) by ring]

/-- **Lemma 4.5(3b)**: for `m ≥ 2`, `binomWeight m ((m - 1) / 2 + 1) < √(2 / (π (m - 1 / 2)))`. -/
theorem binomWeight_mid_lt_sqrt {m : ℕ} (hm : 2 ≤ m) :
    binomWeight m ((m - 1) / 2 + 1) < √(2 / (Real.pi * ((m : ℝ) - 1 / 2))) := by
  rw [binomWeight_mid_eq_centralBinom (by omega)]
  refine (centralBinom_div_four_pow_lt_inv_sqrt (m / 2)).trans_le ?_
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  refine Real.sqrt_le_sqrt ?_
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
  rw [div_le_div_iff₀ (by positivity) (by nlinarith [Real.pi_pos])]
  nlinarith [Real.pi_pos]

end Cslib.BitString
