/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ApproxAdditive
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.FrankTardos
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subset-Sum Covers, "Poor Man's" Freiman's Theorem, and Popular-Element Integer Hashing

This module formalizes Section 3.3 of [FischerPolakSchmidt2026] (pp. 15–19): approximate
subset-sum covers (Definition 3.6), binary refinement (Observation 3.7), the greedy
Cayley-graph cover for popular elements (Lemma 3.8), "Poor Man's" Freiman's theorem in both
approximate and exact forms (Theorem 3.10 & Theorem 1.6), and Frank–Tardos-backed integer hashing
for popular elements (Lemma 3.9).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.SubsetSumCover`: a `Δ`-approximate subset-sum cover
  `(basis, coeff)` of rank `d` for a finite set `A ⊆ ℝ` (Definition 3.6).
* `Cslib.Algorithms.ThreeSum.RealToInt.SubsetSumCover.refine`: binary-error refinement dividing
  `Δ` by `C` at the cost of `2 * (Nat.log 2 C + 1)` extra basis reals (Observation 3.7).
* `Cslib.Algorithms.ThreeSum.RealToInt.IsIntervalCovered`: covering `S ⊆ ℝ` by at most `m`
  closed intervals of width `Δ`.
* `Cslib.Algorithms.ThreeSum.RealToInt.PopularIntHash`: shifted integer hash family with
  explicit bit-range bound, `≥ 1/27` completeness, `100 Δ`-soundness, and `≤ 65 * t` bucket load.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.exists_subsetSumCover_of_popular`:
  [FischerPolakSchmidt2026], Lemma 3.8.
* `Cslib.Algorithms.ThreeSum.RealToInt.poor_mans_freiman`,
  `Cslib.Algorithms.ThreeSum.RealToInt.poor_mans_freiman_exact`:
  [FischerPolakSchmidt2026], Theorem 3.10 and Theorem 1.6.
* `Cslib.Algorithms.ThreeSum.RealToInt.SubsetSumCover.toPopularIntHash`,
  `Cslib.Algorithms.ThreeSum.RealToInt.SubsetSumCover.bound_toPopularIntHash`,
  `Cslib.Algorithms.ThreeSum.RealToInt.exists_popularIntHash`:
  [FischerPolakSchmidt2026], Lemma 3.9.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], arXiv:2610.10153, §3.3, pp. 15–19.
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset
open scoped Pointwise

/-! ### Section 1: Subset-Sum Covers and Binary Refinement (Definition 3.6 & Observation 3.7) -/

/-- A `Δ`-approximate subset-sum cover `(basis, coeff)` of rank `rank` for `A ⊆ ℝ`
([FischerPolakSchmidt2026], Definition 3.6, p. 15). -/
structure SubsetSumCover (Δ : ℝ) (A : Finset ℝ) where
  /-- Number of basis reals `d`. -/
  rank : ℕ
  /-- Basis vector `α ∈ ℝ^d`. -/
  basis : Fin rank → ℝ
  /-- Boolean selector `f(a) ∈ {0, 1}^d` for each `a`. -/
  coeff : ℝ → Fin rank → Bool
  /-- Approximation guarantee `|a - α · f(a)| ≤ Δ` for all `a ∈ A`. -/
  covers : ∀ a ∈ A, |a - ∑ i : Fin rank, if coeff a i then basis i else 0| ≤ Δ

/-- Evaluate the subset sum `α · f(a)` of a `SubsetSumCover`. -/
@[expose] def SubsetSumCover.eval {Δ : ℝ} {A : Finset ℝ} (cov : SubsetSumCover Δ A) (a : ℝ) : ℝ :=
  ∑ i : Fin cov.rank, if cov.coeff a i then cov.basis i else 0

/-- Integer `{0, 1}` coefficient vector corresponding to `cov.coeff a`. -/
@[expose] def SubsetSumCover.coeffInt {Δ : ℝ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) : Fin cov.rank → ℤ :=
  fun i => if cov.coeff a i then 1 else 0

@[simp]
theorem SubsetSumCover.eval_eq_sum_coeffInt {Δ : ℝ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) :
    ∑ i : Fin cov.rank, cov.basis i * (cov.coeffInt a i : ℝ) = cov.eval a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [SubsetSumCover.coeffInt]
  cases cov.coeff a i <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero,
    Int.cast_one, mul_one]

theorem SubsetSumCover.coeffInt_abs_le {Δ : ℝ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) (i : Fin cov.rank) :
    |cov.coeffInt a i| ≤ 1 := by
  dsimp only [SubsetSumCover.coeffInt]
  cases cov.coeff a i <;> norm_num

/-- Signed binary expansion of an integer `z` with `|z| < 2^k` multiplied by a real scale `d`. -/
private theorem signed_bin_sum_eq {k : ℕ} (z : ℤ) (d : ℝ) (hz : z.natAbs < 2 ^ k) :
    (∑ j : Fin k,
      if decide (0 ≤ z ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) then (2 : ℝ) ^ j.val * d else 0) +
    (∑ j : Fin k,
      if decide (z < 0 ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) then -((2 : ℝ) ^ j.val * d) else 0) =
      (z : ℝ) * d := by
  have hbin : ∑ j : Fin k, (if (z.natAbs / 2 ^ j.val) % 2 = 1 then (2 : ℝ) ^ j.val * d else 0) =
      (z.natAbs : ℝ) * d := by
    have hZ := sum_binBit_mul_two_pow k z.natAbs hz
    have hR : ((∑ j : Fin k, binBit z.natAbs j.val * (2 : ℤ) ^ j.val : ℤ) : ℝ) =
        ((z.natAbs : ℤ) : ℝ) := by exact_mod_cast hZ
    rw [Int.cast_natCast] at hR
    rw [← hR, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [binBit]
    split_ifs <;> simp only [Int.cast_zero, Int.cast_pow, Int.cast_ofNat, one_mul, zero_mul]
  by_cases hz0 : 0 ≤ z
  · have h1 : ∀ j : Fin k,
        decide (0 ≤ z ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) =
          decide ((z.natAbs / 2 ^ j.val) % 2 = 1) := fun j => by
      simp only [hz0, true_and]
    have h2 : ∀ j : Fin k, decide (z < 0 ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) = false := fun j => by
      simp only [decide_eq_false_iff_not, not_and]; intro hlt; omega
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero,
      decide_eq_true_eq, hbin]
    have hcast : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg hz0
    rw [Int.cast_natCast] at hcast
    rw [hcast]
  · have hzneg : z < 0 := not_le.mp hz0
    have h1 : ∀ j : Fin k, decide (0 ≤ z ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) = false := fun j => by
      simp only [decide_eq_false_iff_not, not_and]; intro hge; omega
    have h2 : ∀ j : Fin k,
        decide (z < 0 ∧ (z.natAbs / 2 ^ j.val) % 2 = 1) =
          decide ((z.natAbs / 2 ^ j.val) % 2 = 1) := fun j => by
      simp only [hzneg, true_and]
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add,
      decide_eq_true_eq]
    have hneg : ∑ j : Fin k,
        (if (z.natAbs / 2 ^ j.val) % 2 = 1 then -((2 : ℝ) ^ j.val * d) else 0) =
        -((z.natAbs : ℝ) * d) := by
      rw [← hbin, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hneg]
    have hcast : -((z.natAbs : ℝ)) = (z : ℝ) := by
      have : -((z.natAbs : ℤ)) = z := by omega
      exact_mod_cast this
    rw [← neg_mul, hcast]

/-- Binary-error correction: any real `e` with `|e| ≤ B * δ` (`δ ≥ 0`, `B < 2^k`) can be
approximated within `δ` by a signed binary sum of `± 2^j * δ` (`j < k`). -/
private theorem exists_signed_bin_approx {δ e : ℝ} (hδ : 0 ≤ δ) {B k : ℕ} (hBk : B < 2 ^ k)
    (he : |e| ≤ (B : ℝ) * δ) :
    ∃ (posBits negBits : Fin k → Bool),
      |e - ((∑ j : Fin k, if posBits j then (2 : ℝ) ^ j.val * δ else 0) +
            (∑ j : Fin k, if negBits j then -((2 : ℝ) ^ j.val * δ) else 0))| ≤ δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδpos
  · simp only [mul_zero] at he
    refine ⟨fun _ => false, fun _ => false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_zero]
    exact he
  · set q : ℕ := ⌊|e| / δ⌋.toNat
    have hfl_nn : 0 ≤ ⌊|e| / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (abs_nonneg _) hδpos.le)
    have hq_cast : (q : ℝ) = (⌊|e| / δ⌋ : ℝ) := by
      have : (q : ℤ) = ⌊|e| / δ⌋ := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast this
    have hq_le_B : q ≤ B := by
      have h1 : |e| / δ ≤ (B : ℝ) := (div_le_iff₀ hδpos).mpr he
      have h2 : ⌊|e| / δ⌋ ≤ (B : ℤ) := Int.floor_le_iff.mpr (by cast_linarith)
      have : (q : ℤ) = ⌊|e| / δ⌋ := Int.toNat_of_nonneg hfl_nn
      omega
    set z : ℤ := if 0 ≤ e then (q : ℤ) else -(q : ℤ)
    have hz_natAbs : z.natAbs < 2 ^ k := by
      have hna : z.natAbs = q := by dsimp only [z]; split_ifs <;> simp only [Int.natAbs_natCast,
        Int.natAbs_neg]
      rw [hna]; exact lt_of_le_of_lt hq_le_B hBk
    refine ⟨fun j => decide (0 ≤ z ∧ (z.natAbs / 2 ^ j.val) % 2 = 1),
      fun j => decide (z < 0 ∧ (z.natAbs / 2 ^ j.val) % 2 = 1), ?_⟩
    rw [signed_bin_sum_eq z δ hz_natAbs]
    have hrem : |(|e| - (q : ℝ) * δ)| ≤ δ := by
      have hlo := Int.floor_le (|e| / δ)
      have hhi := Int.lt_floor_add_one (|e| / δ)
      rw [← hq_cast, le_div_iff₀ hδpos] at hlo
      rw [← hq_cast, div_lt_iff₀ hδpos] at hhi
      rw [abs_le]; constructor <;> linarith
    by_cases hsign : 0 ≤ e
    · have hz_eq : (z : ℝ) = (q : ℝ) := by simp only [z, hsign, ↓reduceIte, Int.cast_natCast]
      rw [hz_eq]; rwa [abs_of_nonneg hsign] at hrem
    · have hz_eq : (z : ℝ) = -(q : ℝ) := by
        simp only [z, hsign, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      rw [hz_eq]
      rw [abs_of_neg (not_le.mp hsign)] at hrem
      have hrew : e - -(q : ℝ) * δ = -(-e - (q : ℝ) * δ) := by ring
      rwa [hrew, abs_neg]

open Classical in
/-- Signed binary correction bits used by `SubsetSumCover.refine`. -/
private noncomputable def refineChooseBits {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) {C : ℕ} (hC : 1 ≤ C) (a : ℝ) :
    (Fin (Nat.log 2 C + 1) → Bool) × (Fin (Nat.log 2 C + 1) → Bool) :=
  if h : a ∈ A then
    have hδ : 0 ≤ Δ / (C : ℝ) := div_nonneg hΔ (Nat.cast_nonneg C)
    have hCk : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
    have hbound : |a - cov.eval a| ≤ (C : ℝ) * (Δ / (C : ℝ)) := by
      have hCne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ Δ hCne]; exact cov.covers a h
    let ex := exists_signed_bin_approx hδ hCk hbound
    (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
  else (fun _ => false, fun _ => false)

/-- **Refining a Subset-Sum Cover** ([FischerPolakSchmidt2026], Observation 3.7, p. 15):
any `Δ`-approximate subset-sum cover of rank `d` refines to a `(Δ / C)`-approximate cover of rank
`d + 2 * (Nat.log 2 C + 1)` for every `1 ≤ C`. -/
noncomputable def SubsetSumCover.refine {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) {C : ℕ} (hC : 1 ≤ C) : SubsetSumCover (Δ / C) A :=
  let k := Nat.log 2 C + 1
  let δ := Δ / (C : ℝ)
  let e : Fin cov.rank ⊕ (Fin k ⊕ Fin k) ≃ Fin (cov.rank + (k + k)) :=
    ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
  { rank := cov.rank + (k + k)
    basis := fun idx => match e.symm idx with
      | Sum.inl i => cov.basis i
      | Sum.inr (Sum.inl j) => (2 : ℝ) ^ j.val * δ
      | Sum.inr (Sum.inr j) => -((2 : ℝ) ^ j.val * δ)
    coeff := fun a idx => match e.symm idx with
      | Sum.inl i => cov.coeff a i
      | Sum.inr (Sum.inl j) => (refineChooseBits hΔ cov hC a).1 j
      | Sum.inr (Sum.inr j) => (refineChooseBits hΔ cov hC a).2 j
    covers := fun a ha => by
      classical
      rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
      have hδ : 0 ≤ δ := div_nonneg hΔ (Nat.cast_nonneg C)
      have hCk : C < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) C
      have hbound : |a - cov.eval a| ≤ (C : ℝ) * δ := by
        have hCne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ Δ hCne]; exact cov.covers a ha
      let ex := exists_signed_bin_approx hδ hCk hbound
      have hcb : refineChooseBits hΔ cov hC a =
          (Classical.choose ex, Classical.choose (Classical.choose_spec ex)) := by
        simp only [refineChooseBits, ha, ↓reduceDIte]
      rw [hcb]
      have hspec := Classical.choose_spec (Classical.choose_spec ex)
      have hsub : ∀ x y z : ℝ, x - (y + z) = (x - y) - z := fun _ _ _ => by ring
      rw [hsub]
      exact hspec }

theorem SubsetSumCover.rank_refine {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) {C : ℕ} (hC : 1 ≤ C) :
    (cov.refine hΔ hC).rank = cov.rank + 2 * (Nat.log 2 C + 1) := by
  dsimp only [SubsetSumCover.refine]; omega

/-- Construct a `Δ`-approximate subset-sum cover from an approximate integer linear combination
with root `roots (r a)` and coefficients `c a j ∈ [-B, B]` with error `≤ B * Δ`. -/
private theorem exists_subsetSumCover_of_linear_approx {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    {ℓ m B : ℕ} (roots : Fin ℓ → ℝ) (diffs : Fin m → ℝ)
    (r : ℝ → Fin ℓ) (c : ℝ → Fin m → ℤ)
    (hc : ∀ a ∈ A, ∀ j : Fin m, |c a j| ≤ (B : ℤ))
    (herr : ∀ a ∈ A, |a - (roots (r a) + ∑ j : Fin m, (c a j : ℝ) * diffs j)| ≤ (B : ℝ) * Δ) :
    ∃ cov : SubsetSumCover Δ A, cov.rank = ℓ + 2 * (m + 1) * (Nat.log 2 B + 1) := by
  classical
  let k := Nat.log 2 B + 1
  have hBk : B < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) B
  let posBit (z : ℤ) (j : Fin k) : Bool := decide (0 ≤ z ∧ (z.natAbs / 2 ^ j.val) % 2 = 1)
  let negBit (z : ℤ) (j : Fin k) : Bool := decide (z < 0 ∧ (z.natAbs / 2 ^ j.val) % 2 = 1)
  let chooseErr (a : ℝ) : (Fin k → Bool) × (Fin k → Bool) :=
    if h : a ∈ A then
      let ex := exists_signed_bin_approx hΔ hBk (herr a h)
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
    else (fun _ => false, fun _ => false)
  let eDiff : (Fin m × Fin k) ⊕ (Fin m × Fin k) ≃ Fin (m * k + m * k) :=
    (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv
  let eAll : Fin ℓ ⊕ (((Fin m × Fin k) ⊕ (Fin m × Fin k)) ⊕ (Fin k ⊕ Fin k)) ≃
      Fin (ℓ + ((m * k + m * k) + (k + k))) :=
    ((Equiv.refl _).sumCongr ((eDiff.sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv
  have hrank : ℓ + ((m * k + m * k) + (k + k)) = ℓ + 2 * (m + 1) * k := by ring
  let e : Fin ℓ ⊕ (((Fin m × Fin k) ⊕ (Fin m × Fin k)) ⊕ (Fin k ⊕ Fin k)) ≃
      Fin (ℓ + 2 * (m + 1) * k) := eAll.trans (finCongr hrank)
  refine ⟨{
    rank := ℓ + 2 * (m + 1) * k
    basis := fun idx => match e.symm idx with
      | Sum.inl i => roots i
      | Sum.inr (Sum.inl (Sum.inl (j, b))) => (2 : ℝ) ^ b.val * diffs j
      | Sum.inr (Sum.inl (Sum.inr (j, b))) => -((2 : ℝ) ^ b.val * diffs j)
      | Sum.inr (Sum.inr (Sum.inl b)) => (2 : ℝ) ^ b.val * Δ
      | Sum.inr (Sum.inr (Sum.inr b)) => -((2 : ℝ) ^ b.val * Δ)
    coeff := fun a idx => match e.symm idx with
      | Sum.inl i => decide (i = r a)
      | Sum.inr (Sum.inl (Sum.inl (j, b))) => posBit (c a j) b
      | Sum.inr (Sum.inl (Sum.inr (j, b))) => negBit (c a j) b
      | Sum.inr (Sum.inr (Sum.inl b)) => (chooseErr a).1 b
      | Sum.inr (Sum.inr (Sum.inr b)) => (chooseErr a).2 b
    covers := fun a ha => ?_ }, rfl⟩
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Equiv.symm_apply_apply,
    decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlin :
      (∑ j : Fin m, ∑ b : Fin k, if posBit (c a j) b then (2 : ℝ) ^ b.val * diffs j else 0) +
      (∑ j : Fin m, ∑ b : Fin k, if negBit (c a j) b then -((2 : ℝ) ^ b.val * diffs j) else 0) =
      ∑ j : Fin m, (c a j : ℝ) * diffs j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => signed_bin_sum_eq (c a j) (diffs j) ?_
    exact lt_of_le_of_lt (Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hc a ha j)) hBk
  rw [hlin]
  let ex := exists_signed_bin_approx hΔ hBk (herr a ha)
  have hcb : chooseErr a = (Classical.choose ex, Classical.choose (Classical.choose_spec ex)) := by
    simp only [chooseErr, ha, ↓reduceDIte]
  rw [hcb]
  have hspec := Classical.choose_spec (Classical.choose_spec ex)
  have hsub : ∀ x y z w : ℝ, x - (y + (z + w)) = (x - (y + z)) - w := fun _ _ _ _ => by ring
  rw [hsub]
  exact hspec

/-! ### Section 2: Subset-Sum Cover for Popular Elements (Lemma 3.8) -/

/-- One undirected edge `{a, b}` in the approximate Cayley graph `Γ^{±Δ}_A(D)`
([FischerPolakSchmidt2026], proof of Lemma 3.8, p. 15). -/
private def approxStep (Δ : ℝ) (D : Finset ℝ) (a b : ℝ) : Prop :=
  ∃ d ∈ D, |(a - b) - d| ≤ Δ ∨ |(b - a) - d| ≤ Δ

/-- Connectedness relation in the approximate Cayley graph `Γ^{±Δ}_A(D)`. -/
private def approxReach (Δ : ℝ) (A D : Finset ℝ) : ℝ → ℝ → Prop :=
  Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ approxStep Δ D x y)

private theorem approxStep_symm {Δ : ℝ} {D : Finset ℝ} {a b : ℝ} (h : approxStep Δ D a b) :
    approxStep Δ D b a :=
  let ⟨d, hd, h'⟩ := h; ⟨d, hd, h'.symm⟩

private theorem approxStep_mono {Δ : ℝ} {D₁ D₂ : Finset ℝ} (hD : D₁ ⊆ D₂) {a b : ℝ}
    (h : approxStep Δ D₁ a b) : approxStep Δ D₂ a b :=
  let ⟨d, hd, h'⟩ := h; ⟨d, hD hd, h'⟩

private theorem approxReach_symm {Δ : ℝ} {A D : Finset ℝ} {a b : ℝ} (h : approxReach Δ A D a b) :
    approxReach Δ A D b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, approxStep_symm hstep.2.2⟩ ih

private theorem approxReach_mono {Δ : ℝ} {A D₁ D₂ : Finset ℝ} (hD : D₁ ⊆ D₂) {a b : ℝ}
    (h : approxReach Δ A D₁ a b) : approxReach Δ A D₂ a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hstep.2.1, approxStep_mono hD hstep.2.2⟩

open Classical in
/-- Connected component of `a` in `Γ^{±Δ}_A(D)`. -/
private noncomputable def approxComp (Δ : ℝ) (A D : Finset ℝ) (a : ℝ) : Finset ℝ :=
  {b ∈ A | approxReach Δ A D a b}

open Classical in
/-- Collection of all connected components of `Γ^{±Δ}_A(D)`. -/
private noncomputable def approxComponents (Δ : ℝ) (A D : Finset ℝ) : Finset (Finset ℝ) :=
  A.image (approxComp Δ A D)

private theorem mem_approxComp_self {Δ : ℝ} {A D : Finset ℝ} {a : ℝ} (ha : a ∈ A) :
    a ∈ approxComp Δ A D a := by
  classical exact Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩

private theorem approxComp_eq_of_mem {Δ : ℝ} {A D : Finset ℝ} {a b : ℝ}
    (hb : b ∈ approxComp Δ A D a) : approxComp Δ A D b = approxComp Δ A D a := by
  classical
  have hab : approxReach Δ A D a b := (Finset.mem_filter.mp hb).2
  ext x
  simp only [approxComp, Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun hbx => hab.trans hbx, fun hax => (approxReach_symm hab).trans hax⟩

private theorem approxComp_disjoint_of_ne {Δ : ℝ} {A D : Finset ℝ} {a b : ℝ}
    (hne : approxComp Δ A D a ≠ approxComp Δ A D b) :
    Disjoint (approxComp Δ A D a) (approxComp Δ A D b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  exact hne ((approxComp_eq_of_mem hxa).symm.trans (approxComp_eq_of_mem hxb))

private theorem sum_card_approxComponents (Δ : ℝ) (A D : Finset ℝ) :
    ∑ C ∈ approxComponents Δ A D, C.card = A.card := by
  classical
  have hdisj : (approxComponents Δ A D : Set (Finset ℝ)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    exact approxComp_disjoint_of_ne hne
  have hbi := Finset.card_biUnion hdisj
  simp only [id_eq] at hbi
  rw [← hbi]
  congr 1
  ext a
  simp only [Finset.mem_biUnion, id_eq, approxComponents, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, ha⟩; exact (Finset.mem_filter.mp ha).1
  · intro ha; exact ⟨approxComp Δ A D a, ⟨a, ha, rfl⟩, mem_approxComp_self ha⟩

open Classical in
/-- Vertices of `A` reachable from `r` in at most `k` steps in `Γ^{±Δ}_A(D)`. -/
private noncomputable def approxBall (Δ : ℝ) (A D : Finset ℝ) (r : ℝ) : ℕ → Finset ℝ
  | 0 => {r}
  | k + 1 =>
    approxBall Δ A D r k ∪ {b ∈ A | ∃ x ∈ approxBall Δ A D r k, approxStep Δ D x b}

private theorem approxBall_subset_succ (Δ : ℝ) (A D : Finset ℝ) (r : ℝ) (k : ℕ) :
    approxBall Δ A D r k ⊆ approxBall Δ A D r (k + 1) := by
  classical exact Finset.subset_union_left

private theorem approxBall_subset_A {Δ : ℝ} {A D : Finset ℝ} {r : ℝ} (hr : r ∈ A) :
    ∀ k : ℕ, approxBall Δ A D r k ⊆ A
  | 0 => Finset.singleton_subset_iff.mpr hr
  | k + 1 => by
    classical
    exact Finset.union_subset (approxBall_subset_A hr k) (Finset.filter_subset _ A)

private theorem mem_approxBall_of_approxReach {Δ : ℝ} {A D : Finset ℝ} {r a : ℝ} (hr : r ∈ A)
    (hreach : approxReach Δ A D r a) : a ∈ approxBall Δ A D r A.card := by
  classical
  have hstabilize : ∃ k ≤ A.card, approxBall Δ A D r (k + 1) = approxBall Δ A D r k := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ k ≤ A.card + 1, k ≤ (approxBall Δ A D r k).card := by
      intro k
      induction k with
      | zero => intro _; simp only [approxBall, Finset.card_singleton, Nat.zero_le]
      | succ k ih =>
        intro hk
        have hss : approxBall Δ A D r k ⊂ approxBall Δ A D r (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨approxBall_subset_succ Δ A D r k, Ne.symm (hnone k (by omega))⟩
        have hlt := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have hsub := approxBall_subset_A (Δ := Δ) (D := D) hr (A.card + 1)
    have hge := hgrow (A.card + 1) le_rfl
    finset_card [approxBall Δ A D r (A.card + 1), A]
  obtain ⟨k, hk, hfix⟩ := hstabilize
  have hclosed : ∀ x ∈ approxBall Δ A D r k, ∀ y ∈ A, approxStep Δ D x y →
      y ∈ approxBall Δ A D r k := fun x hx y hy hstep => by
    rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hx, hstep⟩)
  have hmem_k : a ∈ approxBall Δ A D r k := by
    induction hreach with
    | refl =>
      have h0 : r ∈ approxBall Δ A D r 0 := Finset.mem_singleton_self r
      have hmono : ∀ s, approxBall Δ A D r 0 ⊆ approxBall Δ A D r s := fun s => by
        induction s with
        | zero => exact Subset.rfl
        | succ s ih => exact ih.trans (approxBall_subset_succ Δ A D r s)
      exact hmono k h0
    | tail _ hstep ih => exact hclosed _ ih _ hstep.2.1 hstep.2.2
  have hmono2 : ∀ s, approxBall Δ A D r k ⊆ approxBall Δ A D r (k + s) := fun s => by
    induction s with
    | zero => exact Subset.rfl
    | succ s ih => exact ih.trans (approxBall_subset_succ Δ A D r (k + s))
  have hsub := hmono2 (A.card - k)
  rw [Nat.add_sub_cancel' hk] at hsub
  exact hsub hmem_k

/-- Single-step coefficient update for `approxBall_linear_approx`: stepping from `x` to `a`
with `|a - x - s * diffs j₀| ≤ Δ` (`s ∈ {-1, 1}`) increases `‖c‖_∞` by at most `1` and error
by at most `Δ`. -/
private theorem approxStep_linear_update {Δ r x a : ℝ} {m k : ℕ} {diffs : Fin m → ℝ} {c : Fin m → ℤ}
    (hc : ∀ j : Fin m, |c j| ≤ (k : ℤ))
    (herr : |x - (r + ∑ j : Fin m, (c j : ℝ) * diffs j)| ≤ (k : ℝ) * Δ)
    (j₀ : Fin m) (s : ℤ) (hs : |s| ≤ 1)
    (hstep : |(a - x) - (s : ℝ) * diffs j₀| ≤ Δ) :
    ∃ c' : Fin m → ℤ,
      (∀ j : Fin m, |c' j| ≤ ((k + 1 : ℕ) : ℤ)) ∧
      |a - (r + ∑ j : Fin m, (c' j : ℝ) * diffs j)| ≤ ((k + 1 : ℕ) : ℝ) * Δ := by
  let c' : Fin m → ℤ := fun j => if j = j₀ then c j + s else c j
  refine ⟨c', fun j => ?_, ?_⟩
  · dsimp only [c']
    split_ifs
    · have hcj := abs_le.mp (hc j)
      have hs' := abs_le.mp hs
      rw [abs_le]
      push_cast
      constructor <;> omega
    · exact (hc j).trans (by exact_mod_cast Nat.le_succ k)
  · have hsum : ∑ j : Fin m, (c' j : ℝ) * diffs j =
        (∑ j : Fin m, (c j : ℝ) * diffs j) + (s : ℝ) * diffs j₀ := by
      have hterm : ∀ j : Fin m, (c' j : ℝ) * diffs j =
          (c j : ℝ) * diffs j + if j = j₀ then (s : ℝ) * diffs j else 0 := by
        intro j
        dsimp only [c']
        split_ifs
        · push_cast
          ring
        · ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrew : a - (r + ∑ j : Fin m, (c' j : ℝ) * diffs j) =
        (x - (r + ∑ j : Fin m, (c j : ℝ) * diffs j)) + ((a - x) - (s : ℝ) * diffs j₀) := by
      rw [hsum]
      ring
    calc |a - (r + ∑ j : Fin m, (c' j : ℝ) * diffs j)|
        ≤ |x - (r + ∑ j : Fin m, (c j : ℝ) * diffs j)| + |(a - x) - (s : ℝ) * diffs j₀| := by
          rw [hrew]
          exact abs_add_le _ _
      _ ≤ (k : ℝ) * Δ + Δ := add_le_add herr hstep
      _ = ((k + 1 : ℕ) : ℝ) * Δ := by
          push_cast
          ring

/-- Every element in `approxBall Δ A D r k` has an approximate integer linear combination of `D`
with `ℓ₁`-bounded coefficients `|c j| ≤ k` and error at most `k * Δ`. -/
private theorem approxBall_linear_approx {Δ : ℝ} (hΔ : 0 ≤ Δ) {A D : Finset ℝ} {m : ℕ}
    (diffs : Fin m → ℝ) (hD : ∀ d ∈ D, ∃ j : Fin m, diffs j = d) (r : ℝ) :
    ∀ (k : ℕ) (a : ℝ), a ∈ approxBall Δ A D r k →
      ∃ c : Fin m → ℤ,
        (∀ j : Fin m, |c j| ≤ (k : ℤ)) ∧
        |a - (r + ∑ j : Fin m, (c j : ℝ) * diffs j)| ≤ (k : ℝ) * Δ := by
  classical
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [approxBall, Finset.mem_singleton] at ha
    subst ha
    refine ⟨0, fun _ => by simp only [Pi.zero_apply, abs_zero, Nat.cast_zero, le_refl], ?_⟩
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_self,
      abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    intro a ha
    rcases Finset.mem_union.mp ha with ha' | ha'
    · obtain ⟨c, hc, herr⟩ := ih a ha'
      refine ⟨c, fun j => (hc j).trans (by exact_mod_cast Nat.le_succ k),
        herr.trans (by cast_linarith)⟩
    · obtain ⟨_, x, hx, d, hdD, hstep⟩ := Finset.mem_filter.mp ha'
      obtain ⟨c, hc, herr⟩ := ih x hx
      obtain ⟨j₀, hj₀⟩ := hD d hdD
      rcases hstep with hpos | hneg
      · refine approxStep_linear_update hc herr j₀ (-1) (by decide) ?_
        have hrew : (a - x) - ((-1 : ℤ) : ℝ) * diffs j₀ = -((x - a) - d) := by
          rw [hj₀]
          push_cast
          ring
        rw [hrew, abs_neg]
        exact hpos
      · refine approxStep_linear_update hc herr j₀ 1 (by decide) ?_
        simpa only [hj₀, Int.cast_one, one_mul] using hneg

/-- Any small nonempty subset `C ⊆ A` (`4 * t * K * #C < #A`) of a popular `(Δ, t)`-spaced set `A`
has at least `#A^2 / (4 * t * K)` pairs `(p₁, p₂) ∈ A × A` whose difference `p₁ - p₂` crosses
between `C` and `A \ C` within `Δ`. -/
private theorem card_crossing_diffs_ge_of_small_subset {Δ : ℝ} {t K : ℕ} {A C : Finset ℝ}
    (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a)
    (hCA : C ⊆ A) (hCne : C.Nonempty) (hCsmall : 4 * t * K * C.card < A.card) :
    A.card ^ 2 ≤ 4 * t * K *
      #{p ∈ A ×ˢ A | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - (p.1 - p.2)| ≤ Δ} := by
  classical
  obtain ⟨a₀, ha₀C⟩ := hCne
  have ha₀A : a₀ ∈ A := hCA ha₀C
  have hsplit : approxRepTriple Δ A a₀ =
      (∑ b ∈ C, approxRepSub Δ A A (a₀ - b)) + (∑ b ∈ A \ C, approxRepSub Δ A A (a₀ - b)) := by
    rw [approxRepTriple_eq_sum_approxRepSub, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hCA]
  have hCsum : ∑ b ∈ C, approxRepSub Δ A A (a₀ - b) ≤ C.card * (2 * t * A.card) := by
    calc ∑ b ∈ C, approxRepSub Δ A A (a₀ - b)
        ≤ ∑ _b ∈ C, (2 * t * A.card) := Finset.sum_le_sum fun b _ =>
          approxRepSub_le_two_mul_card hSp (a₀ - b)
      _ = C.card * (2 * t * A.card) := by simp only [Finset.sum_const, smul_eq_mul]
  have hrest : A.card ^ 2 ≤ 2 * K * ∑ b ∈ A \ C, approxRepSub Δ A A (a₀ - b) := by
    have h1 := hPop a₀ ha₀A
    rw [hsplit] at h1
    have h2 : 2 * K * (C.card * (2 * t * A.card)) = (4 * t * K * C.card) * A.card := by ring
    have h3 : (4 * t * K * C.card) * A.card ≤ A.card ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right A.card hCsmall.le
    have h4 : 2 * K * ∑ b ∈ C, approxRepSub Δ A A (a₀ - b) ≤ A.card ^ 2 :=
      (Nat.mul_le_mul_left (2 * K) hCsum).trans (h2 ▸ h3)
    nlinarith
  set G := {p ∈ A ×ˢ A | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - (p.1 - p.2)| ≤ Δ}
  set E := {q ∈ (A \ C) ×ˢ (A ×ˢ A) | |(q.2.1 - q.2.2) - (a₀ - q.1)| ≤ Δ}
  have hE_eq : #E = ∑ b ∈ A \ C, approxRepSub Δ A A (a₀ - b) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A \ C)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [approxRepSub]
    refine Finset.card_nbij' Prod.snd (fun p => (b, p)) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqE, hqb⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqm, hqa⟩ := Finset.mem_filter.mp hqE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqm).2, hqb ▸ hqa⟩
    · intro p hp
      obtain ⟨hpm, hpa⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hpm⟩, hpa⟩,
        rfl⟩
    · intro q hq; exact Prod.ext (Finset.mem_filter.mp hq).2.symm rfl
    · intro _ _; rfl
  have hE_le : #E ≤ 2 * t * #G := by
    have hmaps : ∀ q ∈ E, q.2 ∈ G := fun q hq => by
      obtain ⟨hqm, hqa⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqb, hqp⟩ := Finset.mem_product.mp hqm
      exact Finset.mem_filter.mpr ⟨hqp, a₀, ha₀C, q.1, hqb, by rwa [abs_sub_comm]⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ p ∈ G, #{q ∈ E | q.2 = p}
        ≤ ∑ _p ∈ G, (2 * t) := Finset.sum_le_sum fun p _ => by
          have hle : #{q ∈ E | q.2 = p} ≤ #{b ∈ A | |b - (a₀ - (p.1 - p.2))| ≤ Δ} := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_)
              (fun q₁ hq₁ q₂ hq₂ h => ?_)
            · obtain ⟨hqE, hqp⟩ := Finset.mem_filter.mp hq
              obtain ⟨hqm, hqa⟩ := Finset.mem_filter.mp hqE
              refine Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp (Finset.mem_product.mp hqm).1).1, ?_⟩
              have hrew : q.1 - (a₀ - (p.1 - p.2)) = (q.2.1 - q.2.2) - (a₀ - q.1) := by
                rw [hqp]; ring
              rwa [hrew]
            · exact Prod.ext h ((Finset.mem_filter.mp hq₁).2.trans
                (Finset.mem_filter.mp hq₂).2.symm)
          exact hle.trans (hSp.card_ball_le _)
      _ = 2 * t * #G := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
  calc A.card ^ 2 ≤ 2 * K * #E := hE_eq ▸ hrest
    _ ≤ 2 * K * (2 * t * #G) := Nat.mul_le_mul_left _ hE_le
    _ = 4 * t * K * #G := by ring

/-- One greedy hitting difference: given a nonempty collection `U` of small subsets of `A`, there
exists `d : ℝ` connecting at least `⌈#U / (4 * t * K)⌉` members of `U` outside themselves. -/
private theorem exists_single_hitting_diff {Δ : ℝ} {t K : ℕ} {A : Finset ℝ}
    (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a)
    (U : Finset (Finset ℝ)) (hUne : U.Nonempty)
    (hU : ∀ C ∈ U, C ⊆ A ∧ C.Nonempty ∧ 4 * t * K * C.card < A.card) :
    ∃ d : ℝ, 4 * t * K *
      #{C ∈ U | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ} ≥ U.card := by
  classical
  have hAne : A.Nonempty := by
    obtain ⟨C, hCU⟩ := hUne
    obtain ⟨hCA, ⟨a, ha⟩, _⟩ := hU C hCU
    exact ⟨a, hCA ha⟩
  let hit (p : ℝ × ℝ) : ℕ :=
    #{C ∈ U | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - (p.1 - p.2)| ≤ Δ}
  have hsum_swap : ∑ p ∈ A ×ˢ A, hit p =
      ∑ C ∈ U, #{p ∈ A ×ˢ A | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - (p.1 - p.2)| ≤ Δ} := by
    simp only [hit, Finset.card_filter]
    exact Finset.sum_comm
  have htot : U.card * A.card ^ 2 ≤ 4 * t * K * ∑ p ∈ A ×ˢ A, hit p := by
    rw [hsum_swap, Finset.mul_sum]
    calc U.card * A.card ^ 2 = ∑ _C ∈ U, A.card ^ 2 := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ U, 4 * t * K *
            #{p ∈ A ×ˢ A | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - (p.1 - p.2)| ≤ Δ} :=
          Finset.sum_le_sum fun C hCU => by
            obtain ⟨hCA, hCne, hCsmall⟩ := hU C hCU
            exact card_crossing_diffs_ge_of_small_subset hSp hPop hCA hCne hCsmall
  have hAAne : (A ×ˢ A).Nonempty := hAne.product hAne
  obtain ⟨p₀, _, hp₀max⟩ := Finset.exists_max_image (A ×ˢ A) hit hAAne
  have hsum_le : ∑ p ∈ A ×ˢ A, hit p ≤ A.card ^ 2 * hit p₀ := by
    calc ∑ p ∈ A ×ˢ A, hit p
        ≤ ∑ _p ∈ A ×ˢ A, hit p₀ := Finset.sum_le_sum hp₀max
      _ = (A ×ˢ A).card * hit p₀ := by simp only [Finset.sum_const, smul_eq_mul]
      _ = A.card ^ 2 * hit p₀ := by rw [Finset.card_product, sq]
  have hA2pos : 0 < A.card ^ 2 := Nat.pow_pos (Finset.card_pos.mpr hAne)
  have hmul : A.card ^ 2 * U.card ≤ A.card ^ 2 * (4 * t * K * hit p₀) := by
    calc A.card ^ 2 * U.card = U.card * A.card ^ 2 := mul_comm _ _
      _ ≤ 4 * t * K * ∑ p ∈ A ×ˢ A, hit p := htot
      _ ≤ 4 * t * K * (A.card ^ 2 * hit p₀) := Nat.mul_le_mul_left _ hsum_le
      _ = A.card ^ 2 * (4 * t * K * hit p₀) := by ring
  exact ⟨p₀.1 - p₀.2, Nat.le_of_mul_le_mul_left hmul hA2pos⟩

open Classical in
/-- Subset of `U` consisting of components not yet hit by any difference in `S`. -/
private noncomputable def unhitComponents (Δ : ℝ) (A : Finset ℝ) (U : Finset (Finset ℝ))
    (S : Finset ℝ) : Finset (Finset ℝ) :=
  {C ∈ U | ∀ d ∈ S, ¬∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ}

/-- Iterating `r` greedy steps reduces the unhit set `U` by `N^r * #U' ≤ (N - 1)^r * #U`. -/
private theorem exists_hitting_diff_steps {Δ : ℝ} {t K : ℕ} (ht : 1 ≤ t) (hK : 1 ≤ K)
    {A : Finset ℝ} (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a) :
    ∀ (r : ℕ) (U : Finset (Finset ℝ)),
      (∀ C ∈ U, C ⊆ A ∧ C.Nonempty ∧ 4 * t * K * C.card < A.card) →
      ∃ S : Finset ℝ, S.card ≤ r ∧
        (4 * t * K) ^ r * (unhitComponents Δ A U S).card ≤ (4 * t * K - 1) ^ r * U.card := by
  classical
  set N := 4 * t * K
  have hN : 1 ≤ N := by dsimp only [N]; nlinarith
  intro r
  induction r with
  | zero =>
    intro U _
    refine ⟨∅, le_rfl, ?_⟩
    simp only [unhitComponents, pow_zero, one_mul, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Finset.filter_true, le_refl]
  | succ r ih =>
    intro U hU
    by_cases hUne : U.Nonempty
    · obtain ⟨d, hd⟩ := exists_single_hitting_diff hSp hPop U hUne hU
      set U' := U.filter fun C => ¬∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ
      have hU'sub : U' ⊆ U := Finset.filter_subset _ U
      have hU'card : N * U'.card ≤ (N - 1) * U.card := by
        have hpart : #{C ∈ U | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ} + U'.card = U.card :=
          Finset.card_filter_add_card_filter_not _
        have hsub_eq : #{C ∈ U | ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ} = U.card - U'.card := by
          omega
        have h1 : U.card ≤ N * (U.card - U'.card) := by
          rw [← hsub_eq]; exact hd
        have h2 : U'.card ≤ U.card := Finset.card_le_card hU'sub
        have h3 : N * (U.card - U'.card) + N * U'.card = N * U.card := by
          rw [← mul_add, Nat.sub_add_cancel h2]
        have h4 : (N - 1) * U.card + U.card = N * U.card := by
          rw [← add_one_mul, Nat.sub_add_cancel hN]
        omega
      obtain ⟨S', hS'card, hS'bound⟩ := ih U' (fun C hC => hU C (hU'sub hC))
      refine ⟨insert d S', (Finset.card_insert_le d S').trans (Nat.succ_le_succ hS'card), ?_⟩
      have hfilt : unhitComponents Δ A U (insert d S') = unhitComponents Δ A U' S' := by
        ext C
        simp only [unhitComponents, U', Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp,
          and_assoc]
      rw [hfilt, pow_succ, pow_succ]
      calc N ^ r * N * (unhitComponents Δ A U' S').card
          = N * (N ^ r * (unhitComponents Δ A U' S').card) := by ring
        _ ≤ N * ((N - 1) ^ r * U'.card) := Nat.mul_le_mul_left N hS'bound
        _ = (N - 1) ^ r * (N * U'.card) := by ring
        _ ≤ (N - 1) ^ r * ((N - 1) * U.card) := Nat.mul_le_mul_left _ hU'card
        _ = (N - 1) ^ r * (N - 1) * U.card := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hUne]
      refine ⟨∅, Nat.zero_le _, ?_⟩
      simp only [unhitComponents, Finset.filter_empty, Finset.card_empty, mul_zero, le_refl]

/-- Full greedy hitting set: every collection `U` of small components is hit completely by a set
`S` of at most `4 * t * K * (Nat.log 2 U.card + 1)` differences. -/
private theorem exists_full_hitting_diff_set {Δ : ℝ} {t K : ℕ} (ht : 1 ≤ t) (hK : 1 ≤ K)
    {A : Finset ℝ} (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a) :
    ∀ (m : ℕ) (U : Finset (Finset ℝ)), U.card ≤ m →
      (∀ C ∈ U, C ⊆ A ∧ C.Nonempty ∧ 4 * t * K * C.card < A.card) →
      ∃ S : Finset ℝ, S.card ≤ 4 * t * K * (Nat.log 2 U.card + 1) ∧
        ∀ C ∈ U, ∃ d ∈ S, ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ := by
  classical
  set N := 4 * t * K
  have hN : 1 ≤ N := by dsimp only [N]; nlinarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUm hU
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨S₁, hS₁card, hS₁bound⟩ := exists_hitting_diff_steps ht hK hSp hPop N U hU
      set U' := unhitComponents Δ A U S₁
      have hU'sub : U' ⊆ U := Finset.filter_subset _ U
      have hhalf : 2 * U'.card ≤ U.card := by
        have hber := Nat.two_mul_pred_pow_le hN
        have h1 : N ^ N * (2 * U'.card) ≤ N ^ N * U.card := by
          calc N ^ N * (2 * U'.card) = 2 * (N ^ N * U'.card) := by ring
            _ ≤ 2 * ((N - 1) ^ N * U.card) := Nat.mul_le_mul_left 2 hS₁bound
            _ = (2 * (N - 1) ^ N) * U.card := by ring
            _ ≤ N ^ N * U.card := Nat.mul_le_mul_right U.card hber
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
      have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      have hU'lt : U'.card < m := by omega
      rcases U'.eq_empty_or_nonempty with hU'0 | hU'ne
      · refine ⟨S₁, hS₁card.trans (Nat.le_mul_of_pos_right N (Nat.succ_pos _)), fun C hCU => ?_⟩
        by_contra hnone
        have hnone' : ∀ d ∈ S₁, ¬∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ :=
          fun d hd hex => hnone ⟨d, hd, hex⟩
        have hmem : C ∈ U' := Finset.mem_filter.mpr ⟨hCU, hnone'⟩
        rw [hU'0] at hmem; exact Finset.notMem_empty C hmem
      · obtain ⟨S₂, hS₂card, hS₂hit⟩ := ih U'.card hU'lt U' le_rfl (fun C hC => hU C (hU'sub hC))
        have hlog : Nat.log 2 U'.card + 1 ≤ Nat.log 2 U.card := by
          have h1 : 2 ^ (Nat.log 2 U'.card + 1) ≤ U.card := by
            have h2 := Nat.pow_log_le_self 2 (Finset.card_pos.mpr hU'ne).ne'
            rw [pow_succ']; omega
          exact Nat.le_log_of_pow_le (by norm_num) h1
        refine ⟨S₁ ∪ S₂, ?_, fun C hCU => ?_⟩
        · calc (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
            _ ≤ N + N * (Nat.log 2 U'.card + 1) := Nat.add_le_add hS₁card hS₂card
            _ = N * (Nat.log 2 U'.card + 1 + 1) := by ring
            _ ≤ N * (Nat.log 2 U.card + 1) := Nat.mul_le_mul_left N (Nat.succ_le_succ hlog)
        · by_cases hC1 : ∃ d ∈ S₁, ∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ
          · obtain ⟨d, hd, h⟩ := hC1; exact ⟨d, Finset.mem_union_left _ hd, h⟩
          · have hC1' : ∀ d ∈ S₁, ¬∃ a ∈ C, ∃ b ∈ A \ C, |(a - b) - d| ≤ Δ :=
              fun d hd hex => hC1 ⟨d, hd, hex⟩
            obtain ⟨d, hd, h⟩ := hS₂hit C (Finset.mem_filter.mpr ⟨hCU, hC1'⟩)
            exact ⟨d, Finset.mem_union_right _ hd, h⟩

/-- Stage induction for Lemma 3.8: after `s` component-doubling stages, there exists `D` with
`#D ≤ s * (4 * t * K * (Nat.log 2 #A + 1))` such that every connected component `C` of
`Γ^{±Δ}_A(D)` satisfies `2 ^ s ≤ #C ∨ #A ≤ 4 * t * K * #C`. -/
private theorem exists_diff_set_stage {Δ : ℝ} {t K : ℕ} (ht : 1 ≤ t) (hK : 1 ≤ K)
    {A : Finset ℝ} (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a) :
    ∀ s : ℕ, ∃ D : Finset ℝ,
      D.card ≤ s * (4 * t * K * (Nat.log 2 A.card + 1)) ∧
      ∀ C ∈ approxComponents Δ A D, 2 ^ s ≤ C.card ∨ A.card ≤ 4 * t * K * C.card := by
  classical
  intro s
  induction s with
  | zero =>
    refine ⟨∅, by simp only [zero_mul, Finset.card_empty, le_refl], fun C hC => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
    exact Or.inl (Finset.card_pos.mpr ⟨a, mem_approxComp_self ha⟩)
  | succ s ih =>
    obtain ⟨D, hDcard, hDcomp⟩ := ih
    set U := (approxComponents Δ A D).filter fun C =>
      C.card < 2 ^ (s + 1) ∧ 4 * t * K * C.card < A.card
    have hU : ∀ C ∈ U, C ⊆ A ∧ C.Nonempty ∧ 4 * t * K * C.card < A.card := fun C hCU => by
      obtain ⟨hCcomp, _, hsmall⟩ := Finset.mem_filter.mp hCU
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hCcomp
      exact ⟨Finset.filter_subset _ A, ⟨a, mem_approxComp_self ha⟩, hsmall⟩
    obtain ⟨S, hScard, hShit⟩ := exists_full_hitting_diff_set ht hK hSp hPop U.card U le_rfl hU
    have hUcard_le : U.card ≤ A.card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have hSbound : S.card ≤ 4 * t * K * (Nat.log 2 A.card + 1) :=
      hScard.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right hUcard_le)))
    refine ⟨D ∪ S, ?_, fun C' hC' => ?_⟩
    · calc (D ∪ S).card ≤ D.card + S.card := Finset.card_union_le _ _
        _ ≤ s * (4 * t * K * (Nat.log 2 A.card + 1)) +
              4 * t * K * (Nat.log 2 A.card + 1) := Nat.add_le_add hDcard hSbound
        _ = (s + 1) * (4 * t * K * (Nat.log 2 A.card + 1)) := by ring
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC'
      set C := approxComp Δ A D a
      have hC_sub : C ⊆ approxComp Δ A (D ∪ S) a := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          approxReach_mono Finset.subset_union_left (Finset.mem_filter.mp hx).2⟩
      have hC_in : C ∈ approxComponents Δ A D := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      by_cases hCU : C ∈ U
      · obtain ⟨d, hdS, x, hxC, b, hbAC, hab⟩ := hShit C hCU
        have hbA : b ∈ A := (Finset.mem_sdiff.mp hbAC).1
        have hbnotC : b ∉ C := (Finset.mem_sdiff.mp hbAC).2
        have hstep_xb : approxStep Δ (D ∪ S) x b := ⟨d, Finset.mem_union_right _ hdS, Or.inl hab⟩
        have hreach_ab : approxReach Δ A (D ∪ S) a b :=
          (approxReach_mono Finset.subset_union_left (Finset.mem_filter.mp hxC).2).tail
            ⟨(Finset.mem_filter.mp hxC).1, hbA, hstep_xb⟩
        set Cb := approxComp Δ A D b
        have hCb_sub : Cb ⊆ approxComp Δ A (D ∪ S) a := fun y hy =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
            hreach_ab.trans
              (approxReach_mono Finset.subset_union_left (Finset.mem_filter.mp hy).2)⟩
        have hdisj : Disjoint C Cb := by
          apply approxComp_disjoint_of_ne
          intro heq
          have hmb : b ∈ approxComp Δ A D b := mem_approxComp_self hbA
          rw [← heq] at hmb
          exact hbnotC hmb
        have hcard_ge : C.card + Cb.card ≤ (approxComp Δ A (D ∪ S) a).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hC_sub hCb_sub)
        have hC_ge : 2 ^ s ≤ C.card := by
          rcases hDcomp C hC_in with h | h
          · exact h
          · have := (Finset.mem_filter.mp hCU).2.2; omega
        rcases hDcomp Cb (Finset.mem_image.mpr ⟨b, hbA, rfl⟩) with hCb_ge | hCb_big
        · left; rw [pow_succ]; omega
        · right; have hle := Finset.card_le_card hCb_sub; nlinarith
      · have hnot : ¬(C.card < 2 ^ (s + 1) ∧ 4 * t * K * C.card < A.card) := fun h =>
          hCU (Finset.mem_filter.mpr ⟨hC_in, h⟩)
        have hle := Finset.card_le_card hC_sub
        by_cases h1 : 2 ^ (s + 1) ≤ C.card
        · exact Or.inl (h1.trans hle)
        · right; push Not at h1
          have h2 : A.card ≤ 4 * t * K * C.card := by omega
          exact h2.trans (Nat.mul_le_mul_left _ hle)

/-- **Subset-Sum Cover for Popular Elements** ([FischerPolakSchmidt2026], Lemma 3.8, p. 15):
for any `Δ ≥ 0` and `(Δ, t)`-spaced finite set `A ⊆ ℝ` with
`A.card ^ 2 ≤ K * approxRepTriple Δ A a` for all `a ∈ A`, there exists a `Δ`-approximate
subset-sum cover of `A` with rank at most
`4 * t * K + 2 * (4 * t * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1)`. -/
theorem exists_subsetSumCover_of_popular {Δ : ℝ} (hΔ : 0 ≤ Δ) {t K : ℕ}
    {A : Finset ℝ} (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple Δ A a) :
    ∃ cov : SubsetSumCover Δ A,
      cov.rank ≤ 4 * t * K +
        2 * (4 * t * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩,
      Nat.zero_le _⟩
  · have ⟨a₀, ha₀⟩ := hAne
    have ht : 1 ≤ t := (Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr
      ⟨ha₀, by rw [sub_self, abs_zero]; exact hΔ⟩⟩).trans_le (hSp a₀ ha₀)
    have hK : 1 ≤ K := by
      have hpos : 0 < A.card ^ 2 := Nat.pow_pos (Finset.card_pos.mpr ⟨a₀, ha₀⟩)
      have hle := hPop a₀ ha₀
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, zero_mul] at hle
      omega
    set s := Nat.log 2 A.card + 1
    obtain ⟨D, hDcard, hDcomp⟩ := exists_diff_set_stage ht hK hSp hPop s
    have hcomp_big : ∀ C ∈ approxComponents Δ A D, A.card ≤ 4 * t * K * C.card := fun C hC => by
      rcases hDcomp C hC with hpow | hbig
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
        have hle : (approxComp Δ A D a).card ≤ A.card :=
          Finset.card_le_card (Finset.filter_subset _ A)
        have hlt : A.card < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) A.card
        omega
      · exact hbig
    have hnum_comp : (approxComponents Δ A D).card ≤ 4 * t * K := by
      have h1 : (approxComponents Δ A D).card * A.card ≤ 4 * t * K * A.card := by
        calc (approxComponents Δ A D).card * A.card
            = ∑ _C ∈ approxComponents Δ A D, A.card := by
              simp only [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ C ∈ approxComponents Δ A D, 4 * t * K * C.card := Finset.sum_le_sum hcomp_big
          _ = 4 * t * K * ∑ C ∈ approxComponents Δ A D, C.card := (Finset.mul_sum _ _ _).symm
          _ = 4 * t * K * A.card := by rw [sum_card_approxComponents]
      exact Nat.le_of_mul_le_mul_right h1 (Finset.card_pos.mpr hAne)
    set comps := approxComponents Δ A D
    have hcomps_ne : comps.Nonempty := by
      obtain ⟨a, ha⟩ := hAne; exact ⟨approxComp Δ A D a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    let eC : Fin comps.card ≃ {C // C ∈ comps} := comps.equivFin.symm
    let eD : Fin D.card ≃ {d // d ∈ D} := D.equivFin.symm
    have hcomp_ne : ∀ i : Fin comps.card, (eC i).val.Nonempty := fun i => by
      obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp (eC i).property
      rw [← hEq]; exact ⟨a, mem_approxComp_self ha⟩
    let roots : Fin comps.card → ℝ := fun i => Classical.choose (hcomp_ne i)
    have hroot_mem : ∀ i : Fin comps.card, roots i ∈ (eC i).val := fun i =>
      Classical.choose_spec (hcomp_ne i)
    have hroot_A : ∀ i : Fin comps.card, roots i ∈ A := fun i => by
      obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp (eC i).property
      have hm := hroot_mem i; rw [← hEq] at hm; exact (Finset.mem_filter.mp hm).1
    let diffs : Fin D.card → ℝ := fun j => (eD j).val
    have hD_cov : ∀ d ∈ D, ∃ j : Fin D.card, diffs j = d := fun d hd =>
      ⟨eD.symm ⟨d, hd⟩, by simp only [diffs, Equiv.apply_symm_apply]⟩
    let compIdx (a : ℝ) : Fin comps.card :=
      if ha : a ∈ A then eC.symm ⟨approxComp Δ A D a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      else ⟨0, Finset.card_pos.mpr hcomps_ne⟩
    have hreach_root : ∀ a ∈ A, approxReach Δ A D (roots (compIdx a)) a := fun a ha => by
      have hCeq : (eC (compIdx a)).val = approxComp Δ A D a := by
        simp only [compIdx, ha, ↓reduceDIte, Equiv.apply_symm_apply]
      have hr_in : roots (compIdx a) ∈ approxComp Δ A D a := by
        rw [← hCeq]; exact hroot_mem (compIdx a)
      exact approxReach_symm (Finset.mem_filter.mp hr_in).2
    let chooseC (a : ℝ) : Fin D.card → ℤ :=
      if ha : a ∈ A then
        Classical.choose (approxBall_linear_approx hΔ diffs hD_cov (roots (compIdx a)) A.card a
          (mem_approxBall_of_approxReach (hroot_A (compIdx a)) (hreach_root a ha)))
      else 0
    have hCspec : ∀ a ∈ A,
        (∀ j : Fin D.card, |chooseC a j| ≤ (A.card : ℤ)) ∧
        |a - (roots (compIdx a) + ∑ j : Fin D.card, (chooseC a j : ℝ) * diffs j)| ≤
          (A.card : ℝ) * Δ := fun a ha => by
      have h := Classical.choose_spec (approxBall_linear_approx hΔ diffs hD_cov (roots (compIdx a))
        A.card a (mem_approxBall_of_approxReach (hroot_A (compIdx a)) (hreach_root a ha)))
      simpa only [chooseC, ha, ↓reduceDIte] using h
    obtain ⟨cov, hrank⟩ := exists_subsetSumCover_of_linear_approx hΔ roots diffs compIdx chooseC
      (fun a ha => (hCspec a ha).1) (fun a ha => (hCspec a ha).2)
    refine ⟨cov, ?_⟩
    rw [hrank]
    have hD_le : D.card ≤ 4 * t * K * s ^ 2 := by
      have h1 : s * (4 * t * K * s) = 4 * t * K * s ^ 2 := by ring
      exact hDcard.trans_eq h1
    have hmul : 2 * (D.card + 1) * s ≤ 2 * (4 * t * K * s ^ 2 + 1) * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hD_le))
    exact Nat.add_le_add hnum_comp hmul

/-! ### Section 3: "Poor Man's" Freiman's Theorem (Theorem 3.10 & Theorem 1.6) -/

/-- A finite set `S ⊆ ℝ` is covered by at most `m` closed intervals of width `Δ`. -/
@[expose] def IsIntervalCovered (Δ : ℝ) (S : Finset ℝ) (m : ℕ) : Prop :=
  ∃ centers : Finset ℝ, centers.card ≤ m ∧ ∀ x ∈ S, ∃ c ∈ centers, c ≤ x ∧ x ≤ c + Δ

/-- Small approximate doubling implies large approximate additive energy:
if `A + A` is covered by `≤ K * #A` width-`Δ` intervals, then `#A ^ 3 ≤ K * approxEnergy Δ A A`. -/
theorem card_cube_le_mul_approxEnergy_of_intervalCovered {Δ : ℝ} {A : Finset ℝ} {K : ℕ}
    (hcov : IsIntervalCovered Δ (A + A) (K * A.card)) :
    A.card ^ 3 ≤ K * approxEnergy Δ A A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [Finset.card_empty, zero_pow (by decide : 3 ≠ 0), Nat.zero_le]
  · obtain ⟨centers, hcard, hmem⟩ := hcov
    let pick (p : ℝ × ℝ) : ℝ :=
      if hp : p ∈ A ×ˢ A then
        Classical.choose (hmem (p.1 + p.2)
          (Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2))
      else 0
    have hpick : ∀ p ∈ A ×ˢ A, pick p ∈ centers ∧ pick p ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ pick p + Δ :=
      fun p hp => by
        simpa only [pick, hp, ↓reduceDIte] using
          Classical.choose_spec (hmem (p.1 + p.2)
            (Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2))
    let fib (c : ℝ) : Finset (ℝ × ℝ) := {p ∈ A ×ˢ A | pick p = c}
    have hsum_fib : ∑ c ∈ centers, (fib c).card = A.card ^ 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun p hp => (hpick p hp).1), Finset.card_product, sq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := centers) (f := fun c => ((fib c).card : ℝ))
    have hcsNat : (A.card ^ 2) ^ 2 ≤ centers.card * ∑ c ∈ centers, (fib c).card ^ 2 := by
      have h1 : ((A.card ^ 2 : ℕ) : ℝ) ^ 2 ≤
          (centers.card : ℝ) * ((∑ c ∈ centers, (fib c).card ^ 2 : ℕ) : ℝ) := by
        rw [← hsum_fib]; push_cast; exact hcs
      exact_mod_cast h1
    have hfib_sq_le : ∑ c ∈ centers, (fib c).card ^ 2 ≤ approxEnergy Δ A A := by
      let blk (c : ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fib c ×ˢ fib c
      have hdisj : (centers : Set ℝ).PairwiseDisjoint blk := fun c₁ _ c₂ _ hne => by
        change Disjoint (blk c₁) (blk c₂)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq2).1).2
        exact hne (h1.symm.trans h2)
      have hsub : centers.biUnion blk ⊆
          {q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)| ≤ Δ} := by
        intro q hq
        obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqc
        obtain ⟨hm1, hp1⟩ := Finset.mem_filter.mp hq1
        obtain ⟨hm2, hp2⟩ := Finset.mem_filter.mp hq2
        obtain ⟨_, lo1, hi1⟩ := hpick q.1 hm1
        obtain ⟨_, lo2, hi2⟩ := hpick q.2 hm2
        rw [hp1] at lo1 hi1; rw [hp2] at lo2 hi2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      rw [approxEnergy_eq_card_pairs]
      calc ∑ c ∈ centers, (fib c).card ^ 2
          = ∑ c ∈ centers, #(blk c) := Finset.sum_congr rfl fun c _ => by
            simp only [blk, Finset.card_product, sq]
        _ = #(centers.biUnion blk) := (Finset.card_biUnion hdisj).symm
        _ ≤ #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)| ≤ Δ} :=
            Finset.card_le_card hsub
    have h4 : A.card * A.card ^ 3 ≤ A.card * (K * approxEnergy Δ A A) := by
      calc A.card * A.card ^ 3 = (A.card ^ 2) ^ 2 := by ring
        _ ≤ centers.card * ∑ c ∈ centers, (fib c).card ^ 2 := hcsNat
        _ ≤ (K * A.card) * approxEnergy Δ A A := Nat.mul_le_mul hcard hfib_sq_le
        _ = A.card * (K * approxEnergy Δ A A) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (Finset.card_pos.mpr hAne)

/-- Approximate Ruzsa covering lemma: given `Δ`-spaced `A`, nonempty `P ⊆ A`, and a cover of
`A + A` by `≤ M` width-`Δ` intervals, there exists `T ⊆ A` with `T.card * P.card ≤ M` such that
every `a ∈ A` satisfies `|a - (t + p - p')| ≤ Δ` for some `t ∈ T` and `p, p' ∈ P`. -/
theorem exists_approx_ruzsa_covering {Δ : ℝ} (hΔ : 0 ≤ Δ) {A P : Finset ℝ}
    (hSp : IsSpaced Δ A) (hPA : P ⊆ A) (hPne : P.Nonempty) {M : ℕ}
    (hcov : IsIntervalCovered Δ (A + A) M) :
    ∃ T ⊆ A, T.card * P.card ≤ M ∧
      ∀ a ∈ A, ∃ t ∈ T, ∃ p ∈ P, ∃ p' ∈ P, |a - (t + p - p')| ≤ Δ := by
  classical
  let IsSep (T : Finset ℝ) : Prop :=
    ∀ t₁ ∈ T, ∀ p₁ ∈ P, ∀ t₂ ∈ T, ∀ p₂ ∈ P, (t₁, p₁) ≠ (t₂, p₂) → Δ < |(t₁ + p₁) - (t₂ + p₂)|
  set valid := A.powerset.filter IsSep
  have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset A, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨T, hTval, hTmax⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  obtain ⟨hTA_pow, hTsep⟩ := Finset.mem_filter.mp hTval
  have hTA : T ⊆ A := Finset.mem_powerset.mp hTA_pow
  obtain ⟨centers, hcenters_card, hcenters_cov⟩ := hcov
  have hTP_le : T.card * P.card ≤ M := by
    let pick (q : ℝ × ℝ) : ℝ :=
      if hq : q ∈ T ×ˢ P then
        Classical.choose (hcenters_cov (q.1 + q.2)
          (Finset.add_mem_add (hTA (Finset.mem_product.mp hq).1)
            (hPA (Finset.mem_product.mp hq).2)))
      else 0
    have hpick : ∀ q ∈ T ×ˢ P, pick q ∈ centers ∧ pick q ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ pick q + Δ :=
      fun q hq => by
        simpa only [pick, hq, ↓reduceDIte] using
          Classical.choose_spec (hcenters_cov (q.1 + q.2)
            (Finset.add_mem_add (hTA (Finset.mem_product.mp hq).1)
              (hPA (Finset.mem_product.mp hq).2)))
    have hinj : Set.InjOn pick (T ×ˢ P : Finset (ℝ × ℝ)) := fun q₁ hq₁ q₂ hq₂ heq => by
      by_contra hne
      obtain ⟨_, lo1, hi1⟩ := hpick q₁ hq₁
      obtain ⟨_, lo2, hi2⟩ := hpick q₂ hq₂
      rw [heq] at lo1 hi1
      have hle : |(q₁.1 + q₁.2) - (q₂.1 + q₂.2)| ≤ Δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hgt := hTsep q₁.1 (Finset.mem_product.mp hq₁).1 q₁.2 (Finset.mem_product.mp hq₁).2
        q₂.1 (Finset.mem_product.mp hq₂).1 q₂.2 (Finset.mem_product.mp hq₂).2 hne
      linarith
    calc T.card * P.card = (T ×ˢ P).card := (Finset.card_product T P).symm
      _ ≤ centers.card := Finset.card_le_card_of_injOn pick (fun q hq => (hpick q hq).1) hinj
      _ ≤ M := hcenters_card
  refine ⟨T, hTA, hTP_le, fun a ha => ?_⟩
  by_cases haT : a ∈ T
  · obtain ⟨p₀, hp₀⟩ := hPne
    refine ⟨a, haT, p₀, hp₀, p₀, hp₀, ?_⟩
    rw [add_sub_cancel_right, sub_self, abs_zero]
    exact hΔ
  · have hnot : ¬IsSep (insert a T) := fun hsep => by
      have hmem : insert a T ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hTA), hsep⟩
      have hle := hTmax (insert a T) hmem
      rw [Finset.card_insert_of_notMem haT] at hle
      omega
    dsimp only [IsSep] at hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, p₁, hp₁, t₂, ht₂, p₂, hp₂, hne, hclose⟩ := hnot
    rcases Finset.mem_insert.mp ht₁ with rfl | ht₁T <;>
      rcases Finset.mem_insert.mp ht₂ with rfl | ht₂T
    · have hp_eq : p₁ = p₂ := hSp.eq_of_abs_sub_le (hPA hp₁) (hPA hp₂)
        (by simpa only [add_sub_add_left_eq_sub] using hclose)
      exact absurd (congrArg (t₂, ·) hp_eq) hne
    · refine ⟨t₂, ht₂T, p₂, hp₂, p₁, hp₁, ?_⟩
      have hrew : t₁ - (t₂ + p₂ - p₁) = (t₁ + p₁) - (t₂ + p₂) := by ring
      rwa [hrew]
    · refine ⟨t₁, ht₁T, p₁, hp₁, p₂, hp₂, ?_⟩
      have hrew : t₂ - (t₁ + p₁ - p₂) = -((t₁ + p₁) - (t₂ + p₂)) := by ring
      rwa [hrew, abs_neg]
    · exact absurd (hTsep t₁ ht₁T p₁ hp₁ t₂ ht₂T p₂ hp₂ hne) (not_lt.mpr hclose)

/-- Lifting a `Δ`-approximate subset-sum cover `covP` on `P` across an approximate Ruzsa covering
`A ⊆^{±Δ} T + P - P` yields a `Δ`-approximate cover on `A` of rank `#T + 4 * (covP.rank + 1)`. -/
private theorem exists_subsetSumCover_of_ruzsa_covering {Δ : ℝ} (hΔ : 0 ≤ Δ) {A P T : Finset ℝ}
    (hTne : T.Nonempty) (covP : SubsetSumCover Δ P)
    (hTcov : ∀ a ∈ A, ∃ t ∈ T, ∃ p ∈ P, ∃ p' ∈ P, |a - (t + p - p')| ≤ Δ) :
    ∃ cov : SubsetSumCover Δ A, cov.rank = T.card + 4 * (covP.rank + 1) := by
  classical
  let eT : Fin T.card ≃ {t // t ∈ T} := T.equivFin.symm
  let roots : Fin T.card → ℝ := fun i => (eT i).val
  let chooseTriple (a : ℝ) : Fin T.card × ℝ × ℝ :=
    if ha : a ∈ A then
      let t := Classical.choose (hTcov a ha)
      let ht := Classical.choose_spec (hTcov a ha)
      let p := Classical.choose ht.2
      let hp := Classical.choose_spec ht.2
      let p' := Classical.choose hp.2
      (eT.symm ⟨t, ht.1⟩, p, p')
    else (⟨0, Finset.card_pos.mpr hTne⟩, 0, 0)
  let rFn (a : ℝ) : Fin T.card := (chooseTriple a).1
  let cFn (a : ℝ) : Fin covP.rank → ℤ :=
    fun j => covP.coeffInt (chooseTriple a).2.1 j - covP.coeffInt (chooseTriple a).2.2 j
  have hc_le : ∀ a ∈ A, ∀ j : Fin covP.rank, |cFn a j| ≤ (3 : ℤ) := fun a _ j => by
    have h1 := covP.coeffInt_abs_le (chooseTriple a).2.1 j
    have h2 := covP.coeffInt_abs_le (chooseTriple a).2.2 j
    have h3 := abs_sub (covP.coeffInt (chooseTriple a).2.1 j) (covP.coeffInt (chooseTriple a).2.2 j)
    dsimp only [cFn]; omega
  have herr : ∀ a ∈ A, |a - (roots (rFn a) + ∑ j : Fin covP.rank, (cFn a j : ℝ) * covP.basis j)| ≤
      ((3 : ℕ) : ℝ) * Δ := fun a ha => by
    set t := Classical.choose (hTcov a ha)
    have ht := Classical.choose_spec (hTcov a ha)
    set p := Classical.choose ht.2
    have hp := Classical.choose_spec ht.2
    set p' := Classical.choose hp.2
    have hp' := Classical.choose_spec hp.2
    have hct : chooseTriple a = (eT.symm ⟨t, ht.1⟩, p, p') := by
      simp only [chooseTriple, ha, ↓reduceDIte, t, p, p']
    have hroot_eq : roots (rFn a) = t := by
      simp only [roots, rFn, hct, Equiv.apply_symm_apply]
    have hsum_eq : ∑ j : Fin covP.rank, (cFn a j : ℝ) * covP.basis j =
        covP.eval p - covP.eval p' := by
      simp only [cFn, hct, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;>
      · rw [← SubsetSumCover.eval_eq_sum_coeffInt]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hroot_eq, hsum_eq]
    have hrew : a - (t + (covP.eval p - covP.eval p')) =
        (a - (t + p - p')) + ((p - covP.eval p) - (p' - covP.eval p')) := by ring
    have h1 := hp'.2
    have h2 := covP.covers p hp.1
    have h3 := covP.covers p' hp'.1
    change |p - covP.eval p| ≤ Δ at h2
    change |p' - covP.eval p'| ≤ Δ at h3
    have htri1 := abs_add_le (a - (t + p - p')) ((p - covP.eval p) - (p' - covP.eval p'))
    have htri2 := abs_sub (p - covP.eval p) (p' - covP.eval p')
    rw [hrew]; cast_linarith
  obtain ⟨cov, hrank⟩ :=
    exists_subsetSumCover_of_linear_approx hΔ roots covP.basis rFn cFn hc_le herr
  have hlog3 : Nat.log 2 3 + 1 = 2 := by
    rw [show Nat.log 2 3 = 1 from (Nat.log_eq_iff (by decide)).mpr (by decide)]
  refine ⟨cov, ?_⟩
  rw [hrank, hlog3]; ring

/-- **"Poor Man's" Freiman's Theorem (Approximate Version)**
([FischerPolakSchmidt2026], Theorem 3.10, p. 18):
if `Δ ≥ 0`, `A ⊆ ℝ` is `Δ`-spaced, and `A + A` is covered by at most `K * #A` intervals
of width `Δ`, then `A` admits a `Δ`-approximate subset-sum cover of rank polynomial in
`K` and `Nat.log 2 #A + 1`. -/
theorem poor_mans_freiman {Δ : ℝ} (hΔ : 0 ≤ Δ) {K : ℕ} {A : Finset ℝ}
    (hSp : IsSpaced Δ A) (hcov : IsIntervalCovered Δ (A + A) (K * A.card)) :
    ∃ cov : SubsetSumCover Δ A,
      cov.rank ≤ 4 * K ^ 2 +
        4 * (16 * K + 2 * (16 * K * (Nat.log 2 A.card + 1) ^ 2 + 1) *
          (Nat.log 2 A.card + 1) + 1) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩,
      Nat.zero_le _⟩
  · have hK : 1 ≤ K := by
      obtain ⟨a₁, ha₁⟩ := hAne
      obtain ⟨centers, hcard, hmem⟩ := hcov
      obtain ⟨c, hc, _⟩ := hmem (a₁ + a₁) (Finset.add_mem_add ha₁ ha₁)
      have hpos : 0 < centers.card := Finset.card_pos.mpr ⟨c, hc⟩
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, zero_mul] at hcard
      omega
    have hE := card_cube_le_mul_approxEnergy_of_intervalCovered hcov
    obtain ⟨P, hPA, hPpop, _, hUene⟩ := exists_popular_unpopular_decomp Δ A K
    have hPne : P.Nonempty := by
      by_contra hP0
      rw [Finset.not_nonempty_iff_eq_empty] at hP0
      subst hP0
      rw [Finset.sdiff_empty] at hUene
      have := hUene hAne
      omega
    have ⟨a₀, ha₀P⟩ := hPne
    have hPsp : IsSpaced Δ P := hSp.mono_subset hPA
    have hPtriple_le : approxRepTriple Δ P a₀ ≤ 2 * P.card ^ 2 := by
      rw [approxRepTriple_eq_sum_approxRepSub]
      calc ∑ b ∈ P, approxRepSub Δ P P (a₀ - b)
          ≤ ∑ _b ∈ P, (2 * 1 * P.card) := Finset.sum_le_sum fun b _ =>
            approxRepSub_le_two_mul_card hPsp (a₀ - b)
        _ = 2 * P.card ^ 2 := by simp only [Finset.sum_const, smul_eq_mul]; ring
    have hA_le_P : A.card ^ 2 ≤ 8 * K * P.card ^ 2 := by
      calc A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P a₀ := hPpop a₀ ha₀P
        _ ≤ 4 * K * (2 * P.card ^ 2) := Nat.mul_le_mul_left _ hPtriple_le
        _ = 8 * K * P.card ^ 2 := by ring
    have hPpop' : ∀ a ∈ P, P.card ^ 2 ≤ (4 * K) * approxRepTriple Δ P a := fun a ha =>
      (Nat.pow_le_pow_left (Finset.card_le_card hPA) 2).trans (by
        have := hPpop a ha; linarith)
    obtain ⟨covP, hcovP_rank⟩ :=
      exists_subsetSumCover_of_popular hΔ hPsp hPpop'
    obtain ⟨T, _, hTP_le, hTcov⟩ := exists_approx_ruzsa_covering hΔ hSp hPA hPne hcov
    have hT_le : T.card ≤ 4 * K ^ 2 := by
      have hP2pos : 0 < P.card ^ 2 := Nat.pow_pos (Finset.card_pos.mpr hPne)
      have hsq : T.card ^ 2 * P.card ^ 2 ≤ (4 * K ^ 2) ^ 2 * P.card ^ 2 := by
        calc T.card ^ 2 * P.card ^ 2 = (T.card * P.card) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (K * A.card) ^ 2 := Nat.pow_le_pow_left hTP_le 2
          _ = K ^ 2 * A.card ^ 2 := mul_pow _ _ _
          _ ≤ K ^ 2 * (8 * K * P.card ^ 2) := Nat.mul_le_mul_left _ hA_le_P
          _ = 8 * K ^ 3 * P.card ^ 2 := by ring
          _ ≤ (4 * K ^ 2) ^ 2 * P.card ^ 2 := Nat.mul_le_mul_right _ (by
              have hK3 : K ^ 3 ≤ K ^ 4 := by
                rw [pow_succ]; exact Nat.le_mul_of_pos_right (K ^ 3) (by omega : 0 < K)
              have : (4 * K ^ 2) ^ 2 = 16 * K ^ 4 := by ring
              omega)
      have hsq' := Nat.le_of_mul_le_mul_right hsq hP2pos
      nlinarith
    have hTne : T.Nonempty := by
      obtain ⟨t, ht, _⟩ := hTcov a₀ (hPA ha₀P); exact ⟨t, ht⟩
    obtain ⟨cov, hrank⟩ := exists_subsetSumCover_of_ruzsa_covering hΔ hTne covP hTcov
    have hlogP : Nat.log 2 P.card ≤ Nat.log 2 A.card :=
      Nat.log_mono_right (Finset.card_le_card hPA)
    have hcovP_le : covP.rank ≤ 16 * K +
        2 * (16 * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1) := by
      have h1 : 4 * 1 * (4 * K) = 16 * K := by ring
      rw [h1] at hcovP_rank
      have hpow : (Nat.log 2 P.card + 1) ^ 2 ≤ (Nat.log 2 A.card + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hlogP) 2
      have hmul : 2 * (16 * K * (Nat.log 2 P.card + 1) ^ 2 + 1) * (Nat.log 2 P.card + 1) ≤
          2 * (16 * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.mul_le_mul_left _ hpow)))
          (Nat.succ_le_succ hlogP)
      exact hcovP_rank.trans (Nat.add_le_add_left hmul _)
    exact ⟨cov, hrank.le.trans (Nat.add_le_add hT_le (Nat.mul_le_mul_left 4
      (Nat.succ_le_succ hcovP_le)))⟩

/-- **"Poor Man's" Freiman's Theorem (Exact Version)**
([FischerPolakSchmidt2026], Theorem 1.6, p. 7; Theorem 3.10 at `Δ = 0`):
any finite set `A ⊆ ℝ` with doubling `(A + A).card ≤ K * A.card` admits an exact
(`Δ = 0`) subset-sum cover of rank polynomial in `K` and `Nat.log 2 #A + 1`. -/
theorem poor_mans_freiman_exact {K : ℕ} {A : Finset ℝ}
    (hdoub : (A + A).card ≤ K * A.card) :
    ∃ cov : SubsetSumCover 0 A,
      cov.rank ≤ 4 * K ^ 2 +
        4 * (16 * K + 2 * (16 * K * (Nat.log 2 A.card + 1) ^ 2 + 1) *
          (Nat.log 2 A.card + 1) + 1) :=
  poor_mans_freiman le_rfl (isSpaced_zero A)
    ⟨A + A, hdoub, fun x hx => ⟨x, hx, le_rfl, by rw [add_zero]⟩⟩

/-! ### Section 4: Hashing Popular Elements to Integers (Lemma 3.9) -/

/-- The family of shifted integer hash functions `h σ a = base a + (σ a).val` produced by
Lemma 3.9 ([FischerPolakSchmidt2026], p. 17). -/
structure PopularIntHash (Δ : ℝ) (t : ℕ) (A : Finset ℝ) where
  /-- Deterministic base integer hash `g : ℝ → ℤ`. -/
  base : ℝ → ℤ
  /-- Explicit magnitude bound on every output `|g a + (σ a).val|`. -/
  bound : ℕ
  /-- Every hashed value lies in `[-bound, bound]`. -/
  abs_le : ∀ (σ : ℝ → Fin 3) (a : ℝ), a ∈ A → |base a + ((σ a).val : ℤ)| ≤ (bound : ℤ)
  /-- Completeness (i): every `Δ`-approximate zero-sum triple in `A^3` hashes to exact zero for at
  least a `1/27` fraction of shift assignments `σ : A → Fin 3`. -/
  completeness : ∀ (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ A) (c : ℝ) (hc : c ∈ A),
    |a + b + c| ≤ Δ →
      Fintype.card (A → Fin 3) ≤
        27 * #(Finset.univ.filter fun σ : A → Fin 3 =>
          (base a + ((σ ⟨a, ha⟩).val : ℤ)) +
          (base b + ((σ ⟨b, hb⟩).val : ℤ)) +
          (base c + ((σ ⟨c, hc⟩).val : ℤ)) = 0)
  /-- Soundness (ii): any exact integer zero-sum triple corresponds to a `100 Δ`-approximate
  real zero-sum triple. -/
  soundness : ∀ (σ : ℝ → Fin 3), ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    (base a + ((σ a).val : ℤ)) + (base b + ((σ b).val : ℤ)) + (base c + ((σ c).val : ℤ)) = 0 →
      |a + b + c| ≤ 100 * Δ
  /-- Constant bucket load (iii): every bucket under `h σ` has size at most `65 * t`. -/
  bucket_le : ∀ (σ : ℝ → Fin 3), ∀ a ∈ A,
    #{b ∈ A | base a + ((σ a).val : ℤ) = base b + ((σ b).val : ℤ)} ≤ 65 * t

/-- Witness-existence corollary of `PopularIntHash.completeness`: every `Δ`-approximate zero-sum
triple in `A^3` admits at least one shift assignment `σ : A → Fin 3` mapping it to exact zero. -/
theorem PopularIntHash.exists_zero_shift {Δ : ℝ} {t : ℕ} {A : Finset ℝ}
    (h : PopularIntHash Δ t A) {a b c : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (habc : |a + b + c| ≤ Δ) :
    ∃ σ : A → Fin 3,
      (h.base a + ((σ ⟨a, ha⟩).val : ℤ)) +
      (h.base b + ((σ ⟨b, hb⟩).val : ℤ)) +
      (h.base c + ((σ ⟨c, hc⟩).val : ℤ)) = 0 := by
  have hcard := h.completeness a ha b hb c hc habc
  have hpos : 0 < Fintype.card (A → Fin 3) := Fintype.card_pos
  have hfilt_pos : 0 < #(Finset.univ.filter fun σ : A → Fin 3 =>
      (h.base a + ((σ ⟨a, ha⟩).val : ℤ)) +
      (h.base b + ((σ ⟨b, hb⟩).val : ℤ)) +
      (h.base c + ((σ ⟨c, hc⟩).val : ℤ)) = 0) := by omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hfilt_pos
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- Counting lemma for Lemma 3.9(i): for any `a, b, c ∈ A` and any target residue
`r ∈ {-3, -2, -1, 0}`, at least a `1/27` fraction of assignments `σ : A → Fin 3` satisfy
`(σ a).val + (σ b).val + (σ c).val + r = 0` (provided `3 ∣ r` when `a = b = c`). -/
private theorem fin3_shift_hit_count {A : Finset ℝ} (a b c : A) {r : ℤ}
    (hr : r = 0 ∨ r = -1 ∨ r = -2 ∨ r = -3)
    (heq3 : a = b → b = c → r = 0 ∨ r = -3) :
    Fintype.card (A → Fin 3) ≤
      27 * #(Finset.univ.filter fun σ : A → Fin 3 =>
        (((σ a).val : ℤ) + ((σ b).val : ℤ) + ((σ c).val : ℤ)) + r = 0) := by
  classical
  have hsingle :
      (∃ u v w : Fin 3, (a = b → u = v) ∧ (b = c → v = w) ∧ (a = c → u = w) ∧
        (((u.val : ℤ) + (v.val : ℤ) + (w.val : ℤ)) + r = 0)) →
      Fintype.card (A → Fin 3) ≤
        27 * #(Finset.univ.filter fun σ : A → Fin 3 =>
          (((σ a).val : ℤ) + ((σ b).val : ℤ) + ((σ c).val : ℤ)) + r = 0) := by
    rintro ⟨u, v, w, hab, hbc, hac, hsum⟩
    set G : Finset (A → Fin 3) := Finset.univ.filter fun σ : A → Fin 3 =>
      (((σ a).val : ℤ) + ((σ b).val : ℤ) + ((σ c).val : ℤ)) + r = 0
    let fix (σ : A → Fin 3) (x : A) : Fin 3 :=
      if x = a then u else if x = b then v else if x = c then w else σ x
    have hfix_mem : ∀ σ : A → Fin 3, fix σ ∈ G := fun σ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfa : fix σ a = u := by simp only [fix, ↓reduceIte]
      have hfb : fix σ b = v := by
        by_cases h1 : b = a
        · simp only [fix, h1, ↓reduceIte]
          exact hab h1.symm
        · simp only [fix, h1, ↓reduceIte]
      have hfc : fix σ c = w := by
        by_cases h1 : c = a
        · simp only [fix, h1, ↓reduceIte]
          exact hac h1.symm
        · by_cases h2 : c = b
          · have hba : b ≠ a := h2 ▸ h1
            simp only [fix, h2, hba, ↓reduceIte]
            exact hbc h2.symm
          · simp only [fix, h1, h2, ↓reduceIte]
      rw [hfa, hfb, hfc]
      exact hsum
    have hfib : ∀ τ ∈ G, #(Finset.univ.filter fun σ : A → Fin 3 => fix σ = τ) ≤ 27 := fun τ _ => by
      let proj (σ : A → Fin 3) : Fin 3 × Fin 3 × Fin 3 := (σ a, σ b, σ c)
      have hinj : Set.InjOn proj
          (Finset.univ.filter fun σ : A → Fin 3 => fix σ = τ : Finset (A → Fin 3)) :=
        fun σ₁ h₁ σ₂ h₂ h => by
          have hp1 := (Finset.mem_filter.mp h₁).2
          have hp2 := (Finset.mem_filter.mp h₂).2
          simp only [proj, Prod.mk.injEq] at h
          funext x
          by_cases hxa : x = a
          · exact hxa ▸ h.1
          · by_cases hxb : x = b
            · exact hxb ▸ h.2.1
            · by_cases hxc : x = c
              · exact hxc ▸ h.2.2
              · have e1 := congrFun hp1 x
                have e2 := congrFun hp2 x
                simp only [fix, hxa, hxb, hxc, ↓reduceIte] at e1 e2
                exact e1.trans e2.symm
      calc #(Finset.univ.filter fun σ : A → Fin 3 => fix σ = τ)
          ≤ Fintype.card (Fin 3 × Fin 3 × Fin 3) :=
            (Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj).trans
              (by simp only [Finset.card_univ, le_refl])
        _ = 27 := by decide
    calc Fintype.card (A → Fin 3)
        = (Finset.univ : Finset (A → Fin 3)).card := rfl
      _ = ∑ τ ∈ G, #(Finset.univ.filter fun σ : A → Fin 3 => fix σ = τ) :=
          Finset.card_eq_sum_card_fiberwise (fun σ _ => hfix_mem σ)
      _ ≤ ∑ _τ ∈ G, 27 := Finset.sum_le_sum hfib
      _ = 27 * #G := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
  apply hsingle
  have hpair : ∀ x y : Fin 3, (x.val : ℤ) + (y.val : ℤ) + (y.val : ℤ) + r = 0 →
      ¬(a = b ∧ b = c) →
      ∃ u v w : Fin 3, (a = b → u = v) ∧ (b = c → v = w) ∧ (a = c → u = w) ∧
        (((u.val : ℤ) + (v.val : ℤ) + (w.val : ℤ)) + r = 0) := by
    intro x y hxy hnot
    by_cases hab : a = b
    · refine ⟨y, y, x, fun _ => rfl, fun hbc => absurd ⟨hab, hbc⟩ hnot,
        fun hac => absurd ⟨hab, hab.symm.trans hac⟩ hnot, ?_⟩
      omega
    · by_cases hac : a = c
      · refine ⟨y, x, y, fun h => absurd h hab, fun hbc => absurd (hac.trans hbc.symm) hab,
          fun _ => rfl, ?_⟩
        omega
      · exact ⟨x, y, y, fun h => absurd h hab, fun _ => rfl, fun h => absurd h hac, hxy⟩
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl, by decide⟩
  · exact hpair 1 0 (by decide) fun ⟨hab, hbc⟩ => by rcases heq3 hab hbc with h | h <;> omega
  · exact hpair 0 1 (by decide) fun ⟨hab, hbc⟩ => by rcases heq3 hab hbc with h | h <;> omega
  · exact ⟨1, 1, 1, fun _ => rfl, fun _ => rfl, fun _ => rfl, by decide⟩

/-- Integer dot product `∑ i, v i * cov.coeffInt a i` using the rounded basis from
`frankTardosThreshold 3 100 cov.basis Δ`. -/
private noncomputable def SubsetSumCover.ftDot {Δ : ℝ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) : ℤ :=
  ∑ i : Fin cov.rank, (frankTardosThreshold 3 100 cov.basis Δ).1 i * cov.coeffInt a i

/-- Base integer hash constructed from a `Δ`-approximate subset-sum cover `cov` via
`frankTardosThreshold 3 100 cov.basis Δ`. -/
private noncomputable def SubsetSumCover.ftHashBase {Δ : ℝ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) : ℤ :=
  let D := (frankTardosThreshold 3 100 cov.basis Δ).2
  if D = 0 then 10 * cov.ftDot a else cov.ftDot a / (10 * D)

/-- Threshold equivalence for triples under `SubsetSumCover.ftDot`: for any `0 ≤ c ≤ 100`,
`|cov.eval a + cov.eval b + cov.eval c| ≤ c * Δ ↔ |ftDot a + ftDot b + ftDot c| ≤ c * D`. -/
private theorem SubsetSumCover.ftDot_triple_threshold_iff {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a b c : ℝ) {k : ℤ} (hk0 : 0 ≤ k) (hk100 : k ≤ 100) :
    |cov.eval a + cov.eval b + cov.eval c| ≤ (k : ℝ) * Δ ↔
      |cov.ftDot a + cov.ftDot b + cov.ftDot c| ≤
        k * (frankTardosThreshold 3 100 cov.basis Δ).2 := by
  obtain ⟨-, -, -, -, hthresh⟩ := frankTardosThreshold_spec 3 100 (by decide) cov.basis hΔ
  have hth := hthresh (fun i => cov.coeffInt a i + cov.coeffInt b i + cov.coeffInt c i)
    (fun i => by
      have h1 := cov.coeffInt_abs_le a i; have h2 := cov.coeffInt_abs_le b i
      have h3 := cov.coeffInt_abs_le c i
      have t1 := abs_add_le (cov.coeffInt a i + cov.coeffInt b i) (cov.coeffInt c i)
      have t2 := abs_add_le (cov.coeffInt a i) (cov.coeffInt b i); omega)
    k hk0 hk100
  have h1 : ∑ i : Fin cov.rank,
      cov.basis i * ((cov.coeffInt a i + cov.coeffInt b i + cov.coeffInt c i : ℤ) : ℝ) =
      cov.eval a + cov.eval b + cov.eval c := by
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, SubsetSumCover.eval_eq_sum_coeffInt]
  have h2 : ∑ i : Fin cov.rank,
      (frankTardosThreshold 3 100 cov.basis Δ).1 i *
        (cov.coeffInt a i + cov.coeffInt b i + cov.coeffInt c i) =
      cov.ftDot a + cov.ftDot b + cov.ftDot c := by
    simp only [mul_add, Finset.sum_add_distrib, SubsetSumCover.ftDot]
  rwa [h1, h2] at hth

/-- Euclidean-division triple-sum band: for `D > 0` and integers `x, y, z`,
if `|x + y + z| ≤ 4 * D` then `-3 ≤ x / (10 * D) + y / (10 * D) + z / (10 * D) ≤ 0`,
and conversely if `-6 ≤ x / (10 * D) + y / (10 * D) + z / (10 * D) ≤ 0` then
`|x + y + z| ≤ 60 * D`. -/
private theorem ediv_three_sum_band {D : ℤ} (hD : 0 < D) (x y z : ℤ) :
    (|x + y + z| ≤ 4 * D →
      -3 ≤ x / (10 * D) + y / (10 * D) + z / (10 * D) ∧
        x / (10 * D) + y / (10 * D) + z / (10 * D) ≤ 0) ∧
    (-6 ≤ x / (10 * D) + y / (10 * D) + z / (10 * D) →
      x / (10 * D) + y / (10 * D) + z / (10 * D) ≤ 0 →
      |x + y + z| ≤ 60 * D) := by
  have h1 := Int.mul_ediv_add_emod x (10 * D)
  have h2 := Int.mul_ediv_add_emod y (10 * D)
  have h3 := Int.mul_ediv_add_emod z (10 * D)
  have l1 := Int.emod_nonneg x (by omega : 10 * D ≠ 0)
  have l2 := Int.emod_nonneg y (by omega : 10 * D ≠ 0)
  have l3 := Int.emod_nonneg z (by omega : 10 * D ≠ 0)
  have u1 := Int.emod_lt_of_pos x (by omega : 0 < 10 * D)
  have u2 := Int.emod_lt_of_pos y (by omega : 0 < 10 * D)
  have u3 := Int.emod_lt_of_pos z (by omega : 0 < 10 * D)
  refine ⟨fun h4 => ?_, fun hlo hhi => ?_⟩
  · rw [abs_le] at h4
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

/-- Completeness of `SubsetSumCover.ftHashBase`: every `Δ`-approximate 3SUM triple in `A`
hashes to exact zero for at least a `1/27` fraction of shift assignments `σ : A → Fin 3`. -/
private theorem SubsetSumCover.ftHashBase_completeness {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ A) (c : ℝ) (hc : c ∈ A)
    (habc : |a + b + c| ≤ Δ) :
    Fintype.card (A → Fin 3) ≤
      27 * #(Finset.univ.filter fun σ : A → Fin 3 =>
        (cov.ftHashBase a + ((σ ⟨a, ha⟩).val : ℤ)) +
        (cov.ftHashBase b + ((σ ⟨b, hb⟩).val : ℤ)) +
        (cov.ftHashBase c + ((σ ⟨c, hc⟩).val : ℤ)) = 0) := by
  classical
  have hD_nn : 0 ≤ (frankTardosThreshold 3 100 cov.basis Δ).2 :=
    (frankTardosThreshold_spec 3 100 (by decide) cov.basis hΔ).1
  set D := (frankTardosThreshold 3 100 cov.basis Δ).2
  have hft : ∀ x, cov.ftHashBase x = if D = 0 then 10 * cov.ftDot x else cov.ftDot x / (10 * D) :=
    fun _ => rfl
  have hev : |cov.eval a + cov.eval b + cov.eval c| ≤ ((4 : ℤ) : ℝ) * Δ := by
    have h1 := cov.covers a ha
    have h2 := cov.covers b hb
    have h3 := cov.covers c hc
    change |a - cov.eval a| ≤ Δ at h1
    change |b - cov.eval b| ≤ Δ at h2
    change |c - cov.eval c| ≤ Δ at h3
    have hrew : cov.eval a + cov.eval b + cov.eval c =
        (a + b + c) - (a - cov.eval a) - (b - cov.eval b) - (c - cov.eval c) := by ring
    rw [hrew, abs_le]
    rw [abs_le] at habc h1 h2 h3
    constructor <;> cast_linarith
  have hS3 : |cov.ftDot a + cov.ftDot b + cov.ftDot c| ≤ 4 * D :=
    (cov.ftDot_triple_threshold_iff hΔ a b c (by decide) (by decide)).mp hev
  have hfilt_eq :
      (Finset.univ.filter fun σ : A → Fin 3 =>
        (cov.ftHashBase a + ((σ ⟨a, ha⟩).val : ℤ)) +
        (cov.ftHashBase b + ((σ ⟨b, hb⟩).val : ℤ)) +
        (cov.ftHashBase c + ((σ ⟨c, hc⟩).val : ℤ)) = 0) =
      (Finset.univ.filter fun σ : A → Fin 3 =>
        (((σ ⟨a, ha⟩).val : ℤ) + ((σ ⟨b, hb⟩).val : ℤ) + ((σ ⟨c, hc⟩).val : ℤ)) +
          (cov.ftHashBase a + cov.ftHashBase b + cov.ftHashBase c) = 0) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> omega
  rw [hfilt_eq]
  apply fin3_shift_hit_count ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  · rw [hft a, hft b, hft c]
    split_ifs with hD0
    · rw [hD0, mul_zero] at hS3
      have h0 : cov.ftDot a + cov.ftDot b + cov.ftDot c = 0 :=
        abs_eq_zero.mp (le_antisymm hS3 (abs_nonneg _))
      left
      omega
    · have hband :=
        (ediv_three_sum_band (by omega : 0 < D) (cov.ftDot a) (cov.ftDot b) (cov.ftDot c)).1 hS3
      omega
  · intro hab_eq hbc_eq
    have h1 : a = b := congrArg Subtype.val hab_eq
    have h2 : b = c := congrArg Subtype.val hbc_eq
    subst h1
    subst h2
    rw [hft a]
    split_ifs with hD0
    · rw [hD0, mul_zero] at hS3
      have h0 : cov.ftDot a + cov.ftDot a + cov.ftDot a = 0 :=
        abs_eq_zero.mp (le_antisymm hS3 (abs_nonneg _))
      left
      omega
    · have hband :=
        (ediv_three_sum_band (by omega : 0 < D) (cov.ftDot a) (cov.ftDot a) (cov.ftDot a)).1 hS3
      omega

/-- Soundness of `SubsetSumCover.ftHashBase`: any shifted integer zero-sum triple corresponds to a
`100 Δ`-approximate real zero-sum triple (in fact `63 Δ`). -/
private theorem SubsetSumCover.ftHashBase_soundness {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (σ : ℝ → Fin 3) {a b c : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hzero : (cov.ftHashBase a + ((σ a).val : ℤ)) +
      (cov.ftHashBase b + ((σ b).val : ℤ)) +
      (cov.ftHashBase c + ((σ c).val : ℤ)) = 0) :
    |a + b + c| ≤ 100 * Δ := by
  have hD_nn : 0 ≤ (frankTardosThreshold 3 100 cov.basis Δ).2 :=
    (frankTardosThreshold_spec 3 100 (by decide) cov.basis hΔ).1
  set D := (frankTardosThreshold 3 100 cov.basis Δ).2
  have hft : ∀ x, cov.ftHashBase x = if D = 0 then 10 * cov.ftDot x else cov.ftDot x / (10 * D) :=
    fun _ => rfl
  have hσa : ((σ a).val : ℤ) ≤ 2 := by
    have := (σ a).isLt
    omega
  have hσb : ((σ b).val : ℤ) ≤ 2 := by
    have := (σ b).isLt
    omega
  have hσc : ((σ c).val : ℤ) ≤ 2 := by
    have := (σ c).isLt
    omega
  have hS60 : |cov.ftDot a + cov.ftDot b + cov.ftDot c| ≤ 60 * D := by
    rw [hft a, hft b, hft c] at hzero
    split_ifs at hzero with hD0
    · have h0 : cov.ftDot a + cov.ftDot b + cov.ftDot c = 0 := by omega
      rw [h0, abs_zero, hD0, mul_zero]
    · exact (ediv_three_sum_band (by omega : 0 < D) (cov.ftDot a) (cov.ftDot b)
        (cov.ftDot c)).2 (by omega) (by omega)
  have hev60 : |cov.eval a + cov.eval b + cov.eval c| ≤ ((60 : ℤ) : ℝ) * Δ :=
    (cov.ftDot_triple_threshold_iff hΔ a b c (by decide) (by decide)).mpr hS60
  have h1 : |a - cov.eval a| ≤ Δ := cov.covers a ha
  have h2 : |b - cov.eval b| ≤ Δ := cov.covers b hb
  have h3 : |c - cov.eval c| ≤ Δ := cov.covers c hc
  rw [abs_le] at hev60 h1 h2 h3
  rw [abs_le]
  constructor <;> cast_linarith

/-- Constant bucket-load bound for `SubsetSumCover.ftHashBase` on a `(Δ, t)`-spaced set `A`. -/
private theorem SubsetSumCover.ftHashBase_bucket_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (hSp : IsApproxSpaced Δ t A) (σ : ℝ → Fin 3) {a : ℝ} (ha : a ∈ A) :
    #{b ∈ A | cov.ftHashBase a + ((σ a).val : ℤ) = cov.ftHashBase b + ((σ b).val : ℤ)} ≤
      65 * t := by
  classical
  obtain ⟨hD_nn, -, -, -, hthresh⟩ := frankTardosThreshold_spec 3 100 (by decide) cov.basis hΔ
  set D := (frankTardosThreshold 3 100 cov.basis Δ).2
  have hsub : {b ∈ A | cov.ftHashBase a + ((σ a).val : ℤ) = cov.ftHashBase b + ((σ b).val : ℤ)} ⊆
      {b ∈ A | |b - a| ≤ ((32 : ℕ) : ℝ) * Δ} := by
    intro b hb
    obtain ⟨hbA, hgb⟩ := Finset.mem_filter.mp hb
    have hσa : 0 ≤ ((σ a).val : ℤ) ∧ ((σ a).val : ℤ) ≤ 2 := ⟨by omega, by have := (σ a).isLt; omega⟩
    have hσb : 0 ≤ ((σ b).val : ℤ) ∧ ((σ b).val : ℤ) ≤ 2 := ⟨by omega, by have := (σ b).isLt; omega⟩
    have hS30 : |cov.ftDot b - cov.ftDot a| ≤ 30 * D := by
      have hft : ∀ x,
          cov.ftHashBase x = if D = 0 then 10 * cov.ftDot x else cov.ftDot x / (10 * D) :=
        fun _ => rfl
      rw [hft a, hft b] at hgb
      split_ifs at hgb with hD0
      · have : cov.ftDot b - cov.ftDot a = 0 := by omega
        rw [this, abs_zero, hD0, mul_zero]
      · have hDpos : 0 < D := by omega
        have h1 := Int.mul_ediv_add_emod (cov.ftDot a) (10 * D)
        have h2 := Int.mul_ediv_add_emod (cov.ftDot b) (10 * D)
        have l1 := Int.emod_nonneg (cov.ftDot a) (by omega : 10 * D ≠ 0)
        have l2 := Int.emod_nonneg (cov.ftDot b) (by omega : 10 * D ≠ 0)
        have u1 := Int.emod_lt_of_pos (cov.ftDot a) (by omega : 0 < 10 * D)
        have u2 := Int.emod_lt_of_pos (cov.ftDot b) (by omega : 0 < 10 * D)
        rw [abs_le]; constructor <;> nlinarith
    have hth := hthresh (fun i => cov.coeffInt b i - cov.coeffInt a i)
      (fun i => by
        have h1 := cov.coeffInt_abs_le b i; have h2 := cov.coeffInt_abs_le a i
        have h3 := abs_sub (cov.coeffInt b i) (cov.coeffInt a i); omega)
      30 (by decide) (by decide)
    have hlin1 : ∑ i : Fin cov.rank, cov.basis i * ((cov.coeffInt b i - cov.coeffInt a i : ℤ) : ℝ) =
        cov.eval b - cov.eval a := by
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
        SubsetSumCover.eval_eq_sum_coeffInt]
    have hlin2 : ∑ i : Fin cov.rank,
        (frankTardosThreshold 3 100 cov.basis Δ).1 i * (cov.coeffInt b i - cov.coeffInt a i) =
        cov.ftDot b - cov.ftDot a := by
      simp only [mul_sub, Finset.sum_sub_distrib, SubsetSumCover.ftDot]
    rw [hlin1, hlin2] at hth
    have hev30 := hth.mpr hS30
    have h1 := cov.covers a ha; have h2 := cov.covers b hbA
    change |a - cov.eval a| ≤ Δ at h1; change |b - cov.eval b| ≤ Δ at h2
    rw [abs_le] at hev30 h1 h2
    refine Finset.mem_filter.mpr ⟨hbA, abs_le.mpr ?_⟩
    constructor <;> cast_linarith
  exact (Finset.card_le_card hsub).trans (hSp.card_ball_mul_le hΔ 32 a)

/-- Explicit magnitude bound for shifted `SubsetSumCover.ftHashBase` outputs. -/
private theorem SubsetSumCover.ftHashBase_abs_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (σ : ℝ → Fin 3) (a : ℝ) :
    |cov.ftHashBase a + ((σ a).val : ℤ)| ≤
      ((10 * cov.rank * 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) + 2 : ℕ) : ℤ) := by
  obtain ⟨hD_nn, -, hv_le, -, -⟩ := frankTardosThreshold_spec 3 100 (by decide) cov.basis hΔ
  set v := (frankTardosThreshold 3 100 cov.basis Δ).1
  set D := (frankTardosThreshold 3 100 cov.basis Δ).2
  set E : ℤ := (2 : ℤ) ^ (5 * ((cov.rank + 1) * 14) ^ 3)
  have hE_nn : 0 ≤ E := pow_nonneg (by norm_num) _
  have hlog100 : (Nat.log 2 (max 3 100) + 1) * 2 = 14 := by
    rw [show max 3 100 = 100 by decide,
      show Nat.log 2 100 = 6 from (Nat.log_eq_iff (by decide)).mpr (by decide)]
  have hS_abs : |cov.ftDot a| ≤ (cov.rank : ℤ) * E := by
    have hv_max : ∀ i : Fin cov.rank, |v i| ≤ E := fun i => by
      have h := hv_le i; rwa [mul_assoc, hlog100] at h
    calc |cov.ftDot a|
        ≤ ∑ i : Fin cov.rank, |v i * cov.coeffInt a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin cov.rank, E :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            have h1 := mul_le_mul (hv_max i) (cov.coeffInt_abs_le a i) (abs_nonneg _) hE_nn
            simpa only [mul_one] using h1
      _ = (cov.rank : ℤ) * E := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hσ : |((σ a).val : ℤ)| ≤ 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; have := (σ a).isLt; omega
  have hg : |cov.ftHashBase a| ≤ 10 * (cov.rank : ℤ) * E := by
    have hft : cov.ftHashBase a = if D = 0 then 10 * cov.ftDot a else cov.ftDot a / (10 * D) := rfl
    rw [hft]
    split_ifs with hD0
    · rw [abs_mul, show |(10 : ℤ)| = 10 by decide, mul_assoc]
      exact mul_le_mul_of_nonneg_left hS_abs (by norm_num)
    · have hdiv_le : |cov.ftDot a / (10 * D)| ≤ |cov.ftDot a| := by
        simpa only [← Int.natCast_natAbs] using
          Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs (cov.ftDot a) (10 * D))
      have h1 := hdiv_le.trans hS_abs
      have hpos : (0 : ℤ) ≤ (cov.rank : ℤ) * E := mul_nonneg (Nat.cast_nonneg _) hE_nn
      have hle10 : (cov.rank : ℤ) * E ≤ 10 * (cov.rank : ℤ) * E := by
        rw [mul_assoc]; exact le_mul_of_one_le_left hpos (by norm_num)
      exact h1.trans hle10
  have hcast : (((10 * cov.rank * 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) + 2 : ℕ) : ℤ)) =
      10 * (cov.rank : ℤ) * E + 2 := by
    simp only [E, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  exact (abs_add_le (cov.ftHashBase a) ((σ a).val : ℤ)).trans (add_le_add hg hσ)

/-- Convert any `Δ`-approximate subset-sum cover on a `(Δ, t)`-spaced set `A` into a
`PopularIntHash Δ t A` via Frank–Tardos threshold rounding, with explicit magnitude bound
`10 * cov.rank * 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) + 2`. -/
noncomputable def SubsetSumCover.toPopularIntHash {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (hSp : IsApproxSpaced Δ t A) : PopularIntHash Δ t A where
  base := cov.ftHashBase
  bound := 10 * cov.rank * 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) + 2
  abs_le := fun σ a _ => cov.ftHashBase_abs_le hΔ σ a
  completeness := cov.ftHashBase_completeness hΔ
  soundness := fun σ _ ha _ hb _ hc hz => cov.ftHashBase_soundness hΔ σ ha hb hc hz
  bucket_le := fun σ _ ha => cov.ftHashBase_bucket_le hΔ hSp σ ha

/-- Explicit magnitude bound of `SubsetSumCover.toPopularIntHash`. -/
@[simp]
theorem SubsetSumCover.bound_toPopularIntHash {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A : Finset ℝ}
    (cov : SubsetSumCover Δ A) (hSp : IsApproxSpaced Δ t A) :
    (cov.toPopularIntHash hΔ hSp).bound =
      10 * cov.rank * 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) + 2 := by
  rfl

/-- **Hashing Popular Elements to Integers** ([FischerPolakSchmidt2026], Lemma 3.9, p. 17):
combining `exists_subsetSumCover_of_popular`, `SubsetSumCover.refine`, and
`SubsetSumCover.toPopularIntHash` yields a bounded integer hash family `PopularIntHash Δ t A`
with explicit exponential range bound `10 * dMax * 2 ^ (5 * ((dMax + 1) * 14) ^ 3) + 2`,
where `dMax` is polynomial in `C`, `t`, `K`, and `Nat.log 2 A.card + 1`. -/
theorem exists_popularIntHash {Δ : ℝ} (hΔ : 0 ≤ Δ) {C t K : ℕ}
    (hC : 1 ≤ C) {A : Finset ℝ}
    (hSp : IsApproxSpaced Δ t A)
    (hPop : ∀ a ∈ A, A.card ^ 2 ≤ K * approxRepTriple ((C : ℝ) * Δ) A a) :
    ∃ h : PopularIntHash Δ t A,
      let t' := (2 * C + 1) * t
      let dMax := 4 * t' * K +
        2 * (4 * t' * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1) +
        2 * (Nat.log 2 C + 1)
      h.bound ≤ 10 * dMax * 2 ^ (5 * ((dMax + 1) * 14) ^ 3) + 2 := by
  classical
  have hCΔ : 0 ≤ (C : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg C) hΔ
  set t' := (2 * C + 1) * t
  have hSpC : IsApproxSpaced ((C : ℝ) * Δ) t' A := fun a _ => by
    have hsub : {b ∈ A | |a - b| ≤ (C : ℝ) * Δ} ⊆ {b ∈ A | |b - a| ≤ (C : ℝ) * Δ} := fun b hb =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, by
        rw [abs_sub_comm]; exact (Finset.mem_filter.mp hb).2⟩
    exact (Finset.card_le_card hsub).trans (hSp.card_ball_mul_le hΔ C a)
  obtain ⟨covC, hcovC_rank⟩ := exists_subsetSumCover_of_popular hCΔ hSpC hPop
  set covRef := covC.refine hCΔ hC
  have hCdiv : ((C : ℝ) * Δ) / (C : ℝ) = Δ :=
    mul_div_cancel_left₀ Δ (Nat.cast_ne_zero.mpr (by omega))
  let cov : SubsetSumCover Δ A :=
    { rank := covRef.rank
      basis := covRef.basis
      coeff := covRef.coeff
      covers := fun a ha => (covRef.covers a ha).trans_eq hCdiv }
  set dMax := 4 * t' * K +
    2 * (4 * t' * K * (Nat.log 2 A.card + 1) ^ 2 + 1) * (Nat.log 2 A.card + 1) +
    2 * (Nat.log 2 C + 1)
  have hd_le : cov.rank ≤ dMax := by
    have hr : cov.rank = covC.rank + 2 * (Nat.log 2 C + 1) := covC.rank_refine hCΔ hC
    dsimp only [dMax]; omega
  refine ⟨cov.toPopularIntHash hΔ hSp, ?_⟩
  rw [cov.bound_toPopularIntHash hΔ hSp]
  have hpow : 2 ^ (5 * ((cov.rank + 1) * 14) ^ 3) ≤ 2 ^ (5 * ((dMax + 1) * 14) ^ 3) :=
    Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right 14 (Nat.succ_le_succ hd_le)) 3))
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hd_le) hpow) 2

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let A : Finset ℝ := {0, 1}
    let cov : SubsetSumCover 1 A :=
      { rank := 1
        basis := ![1]
        coeff := fun a _ => decide (a = 1)
        covers := fun a ha => by
          rcases Finset.mem_insert.mp ha with rfl | ha
          · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num
          · rw [Finset.mem_singleton.mp ha]
            simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num }
    (cov.refine (by norm_num) (by decide : 1 ≤ 4)).rank = 7 := by
  intro A cov
  rw [cov.rank_refine (by norm_num) (by decide : 1 ≤ 4)]
  have hlog : Nat.log 2 4 = 2 := (Nat.log_eq_iff (by decide)).mpr (by decide)
  dsimp only [cov]
  rw [hlog]

private example :
    let A : Finset ℝ := {0, 1, 2, 3}
    ∃ cov : SubsetSumCover 0 A, ∀ a ∈ A, cov.eval a = a := by
  intro A
  have hcard : A.card = 4 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hsub : A + A ⊆ ({0, 1, 2, 3, 4, 5, 6} : Finset ℝ) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  have h7 : ({0, 1, 2, 3, 4, 5, 6} : Finset ℝ).card ≤ 7 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (by simp only [Finset.card_singleton, le_refl])
  have hdoub : (A + A).card ≤ 2 * A.card := by
    have := (Finset.card_le_card hsub).trans h7
    omega
  obtain ⟨cov, -⟩ := poor_mans_freiman_exact (K := 2) hdoub
  refine ⟨cov, fun a ha => ?_⟩
  have h0 : |a - cov.eval a| ≤ 0 := cov.covers a ha
  have heq : a - cov.eval a = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  linarith

private example :
    let A : Finset ℝ := {-1, 0, 1}
    ∃ h : PopularIntHash 1 3 A,
      h.bound = 10 * 2 * 2 ^ (5 * ((2 + 1) * 14) ^ 3) + 2 ∧
      (∃ σ : A → Fin 3,
        (h.base (-1) + ((σ ⟨-1, Finset.mem_insert_self (-1) _⟩).val : ℤ)) +
        (h.base 0 + ((σ ⟨0, Finset.mem_insert_of_mem (Finset.mem_insert_self 0 _)⟩).val : ℤ)) +
        (h.base 1 + ((σ ⟨1, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))⟩).val : ℤ)) = 0) := by
  intro A
  let cov : SubsetSumCover 1 A :=
    { rank := 2
      basis := ![-1, 1]
      coeff := fun a i => if i = 0 then decide (a = -1) else decide (a = 1)
      covers := fun a ha => by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;>
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] <;> norm_num }
  have hSp : IsApproxSpaced 1 3 A := fun a _ =>
    (Finset.card_le_card (Finset.filter_subset _ A)).trans (by
      have hcard : A.card ≤ 3 := by
        dsimp only [A]
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by
          simp only [Finset.card_singleton, le_refl]))
      exact hcard)
  let h := cov.toPopularIntHash (by norm_num : (0 : ℝ) ≤ 1) hSp
  have hm1 : (-1 : ℝ) ∈ A := Finset.mem_insert_self (-1) _
  have h0 : (0 : ℝ) ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self 0 _)
  have h1 : (1 : ℝ) ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  exact ⟨h, cov.bound_toPopularIntHash (by norm_num) hSp,
    h.exists_zero_shift hm1 h0 h1 (by norm_num)⟩

private example :
    let A : Finset ℝ := {0}
    ∃ h : PopularIntHash 0 1 A,
      (∃ σ : A → Fin 3,
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) +
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) +
        (h.base 0 + ((σ ⟨0, Finset.mem_singleton_self 0⟩).val : ℤ)) = 0) := by
  intro A
  have hpop : ∀ a ∈ A, A.card ^ 2 ≤ 1 * approxRepTriple (((1 : ℕ) : ℝ) * (0 : ℝ)) A a := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    have hmem : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈
        {t ∈ A ×ˢ (A ×ˢ A) | |(t.1 + t.2.1 - t.2.2) - (0 : ℝ)| ≤ ((1 : ℕ) : ℝ) * (0 : ℝ)} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 0⟩⟩, ?_⟩
      norm_num
    have hpos : 1 ≤ approxRepTriple (((1 : ℕ) : ℝ) * (0 : ℝ)) A 0 := Finset.card_pos.mpr ⟨_, hmem⟩
    have h1 : A.card = 1 := Finset.card_singleton 0
    rw [h1]; omega
  obtain ⟨h, -⟩ := exists_popularIntHash (Δ := 0) le_rfl (C := 1) (t := 1) (K := 1)
    le_rfl (isSpaced_zero A) hpop
  have h0A : (0 : ℝ) ∈ A := Finset.mem_singleton_self 0
  exact ⟨h, h.exists_zero_shift h0A h0A h0A (by norm_num)⟩

private example :
    (∃ cov : SubsetSumCover 0 (∅ : Finset ℝ), cov.rank = 0) ∧
    (∃ cov : SubsetSumCover 1 (∅ : Finset ℝ), cov.rank = 0) :=
  ⟨⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩,
   ⟨⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩⟩

end Cslib.Algorithms.ThreeSum.RealToInt
