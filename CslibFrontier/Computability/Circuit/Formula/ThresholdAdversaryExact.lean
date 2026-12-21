/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact negative-weight spectral adversary bound for threshold and majority functions

This module determines the exact values of `Cslib.Quantum.spectralAdversary` (`ADV`) and
`Cslib.Quantum.generalAdversary` (`ADV±`) for every `threshold n k` (`1 ≤ k ≤ n`) and every
`majority n`:

$$\mathrm{ADV}(\mathrm{Th}_k^n) = \mathrm{ADV}_\pm(\mathrm{Th}_k^n) = \sqrt{k(n + 1 - k)},
  \qquad \mathrm{ADV}_\pm(\mathrm{MAJ}_n)^2 = \left\lfloor \frac{(n + 1)^2}{4} \right\rfloor,$$

sharpening the trivial `ADV±(f)² ≤ n²` bound by an exact factor of `4` on `majority n`
across all multi-layer, multi-distance signed adversary matrices.

The upper bound uses the tensor-product unit embedding `ψ_s(0) = (√((1+s)/2), √((1-s)/2))`,
`ψ_s(1) = (√((1+s)/2), -√((1-s)/2))` over `j ≠ i`, AM–GM with `λ = √((n + 1 - k) / k)`, and
integration of polynomials over `[0, 1]`. The matching lower bound is witnessed by the symmetric
adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`.

## Main results

* `Cslib.Quantum.opNorm_le_sqrt_mul_maxDiffNorm_of_threshold`: exact multi-layer signed adversary
  matrix ceiling.
* `Cslib.Quantum.spectralAdversary_threshold_eq`, `Cslib.Quantum.generalAdversary_threshold_eq`,
  `Cslib.Quantum.generalAdversary_threshold_sq_eq`: exact adversary values for `threshold n k`.
* `Cslib.Quantum.generalAdversary_majority_sq_eq`: exact `ADV±(majority n)² = ⌊(n + 1)² / 4⌋`.

## References

* [P. Høyer, T. Lee, and R. Špalek, *Negative weights make adversaries
  stronger*][HoyerLeeSpalek2007]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix Cslib.BitString
open scoped RealInnerProductSpace

section Helpers

private noncomputable def psiFactor (s : ℝ) (b ω : Bool) : ℝ :=
  if ω then (if b then -√((1 - s) / 2) else √((1 - s) / 2)) else √((1 + s) / 2)

private noncomputable def phiTensor {n : ℕ} (s : ℝ) (i : Fin n) (x : BitString n)
    (ω : {j : Fin n // j ≠ i} → Bool) : ℝ :=
  ∏ j : {j : Fin n // j ≠ i}, psiFactor s (x j.val) (ω j)

private def thSet (n k : ℕ) (b : Bool) : Finset (BitString n) :=
  univ.filter fun x => threshold n k x = b

private noncomputable abbrev thKernelP {n : ℕ} (k : ℕ) (M : Matrix (BitString n) (BitString n) ℝ)
    (a b : EuclideanSpace ℝ (BitString n)) (s : ℝ) : ℝ :=
  ∑ x ∈ thSet n k true, ∑ y ∈ thSet n k false,
    let d := #{i : Fin n | x i = true ∧ y i = false}
    a.ofLp x * M x y * b.ofLp y * (2 * (d : ℝ) * s ^ (2 * d - 1))

private noncomputable abbrev thKernelQ {n : ℕ} (k : ℕ) (C lam : ℝ)
    (a b : EuclideanSpace ℝ (BitString n)) (s : ℝ) : ℝ :=
  (C / 2) *
    (lam * ∑ x ∈ thSet n k true, a.ofLp x ^ 2 * (#{i : Fin n | x i = true} : ℝ) *
        (2 * s ^ (2 * (weight x - k) + 1)) +
      lam⁻¹ * ∑ y ∈ thSet n k false, b.ofLp y ^ 2 * (#{i : Fin n | y i = false} : ℝ) *
        (2 * s ^ (2 * (k - 1 - weight y) + 1)))

private theorem sum_phiTensor_mul {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin n)
    (x y : BitString n) :
    ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i x ω * phiTensor s i y ω =
      s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j} := by
  calc _ = ∏ j : {j : Fin n // j ≠ i},
          ∑ b : Bool, psiFactor s (x j.val) b * psiFactor s (y j.val) b := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm
    _ = ∏ j : {j : Fin n // j ≠ i}, if x j.val ≠ y j.val then s else 1 :=
        Finset.prod_congr rfl fun j _ => by
          rw [Fintype.sum_bool]
          cases x j.val <;> cases y j.val <;>
            simp only [psiFactor, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
              Bool.false_eq_true, Bool.true_eq_false, neg_mul, mul_neg, neg_neg,
              Real.mul_self_sqrt (by linarith : 0 ≤ (1 + s) / 2),
              Real.mul_self_sqrt (by linarith : 0 ≤ (1 - s) / 2)] <;> ring
    _ = s ^ #{j : Fin n | j ≠ i ∧ x j ≠ y j} := by
        simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        exact Finset.card_bij (fun j _ => j.val) (fun j hj => by grind)
          (fun _ _ _ _ => Subtype.ext) fun j hj => ⟨⟨j, (mem_filter.1 hj).2.1⟩, by grind, rfl⟩

/-- Shared quadratic collapse of `phiTensor` over `(i, ω)` for either bit value `bit`. -/
private theorem sum_phiTensor_bit_sq {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (S : Finset (BitString n)) (bit : Bool) (c : BitString n → ℝ) (e : BitString n → ℕ) :
    ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool), ∑ z : BitString n,
        (if z ∈ S ∧ z i = bit then c z * s ^ e z * phiTensor s i z ω else 0) ^ 2 =
      ∑ z ∈ S, c z ^ 2 * (#{i : Fin n | z i = bit} : ℝ) * s ^ (2 * e z) := by
  trans ∑ i : Fin n, ∑ z ∈ S, if z i = bit then c z ^ 2 * s ^ (2 * e z) else 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_subset (subset_univ S) (fun _ _ hz => by simp [hz])]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases hzi : z i = bit
    · simp only [hz, hzi, and_self, ↓reduceIte, mul_pow, ← pow_mul, mul_comm (e z) 2,
        ← Finset.mul_sum, show ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i z ω ^ 2 = 1 by
          simpa [sq] using sum_phiTensor_mul hs0 hs1 i z z, mul_one]
    · simp [hzi]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring

/-- Shared integral-and-ratio bound for both sides of the tensor-kernel AM–GM step. -/
private theorem integral_weighted_pow_le {n : ℕ} (S : Finset (BitString n))
    (v : EuclideanSpace ℝ (BitString n)) (hv : ‖v‖ ≤ 1)
    (wFn eFn : BitString n → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hratio : ∀ z ∈ S, (wFn z : ℝ) / ((eFn z : ℝ) + 1) ≤ B) :
    (∫ s in (0 : ℝ)..1, ∑ z ∈ S, v.ofLp z ^ 2 * (wFn z : ℝ) * (2 * s ^ (2 * eFn z + 1))) ≤ B := by
  rw [intervalIntegral.integral_finsetSum fun _ _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  refine (Finset.sum_le_sum fun z hz => ?_).trans
    ((Finset.sum_mul S (fun z => v.ofLp z ^ 2) B).symm.trans_le ?_)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hmul : v.ofLp z ^ 2 * (wFn z : ℝ) * (2 * (1 / (((2 * eFn z + 1 : ℕ) : ℝ) + 1))) =
        v.ofLp z ^ 2 * ((wFn z : ℝ) / ((eFn z : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (hratio z hz) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv)) hB).trans_eq (one_mul B)

private theorem threshold_posDiff_identities {n k : ℕ} {x y : BitString n}
    (hx : k ≤ weight x) (hy : weight y < k) :
    1 ≤ #{i : Fin n | x i = true ∧ y i = false} ∧ ∀ i : Fin n, x i = true → y i = false →
      (weight x - k) + (k - 1 - weight y) + #{j : Fin n | j ≠ i ∧ x j ≠ y j} =
        2 * #{j : Fin n | x j = true ∧ y j = false} - 2 := by
  have hsum : weight x + #{j : Fin n | x j ≠ y j} =
      2 * #{j : Fin n | x j = true ∧ y j = false} + weight y := by
    simp only [weight, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> cases y j <;> decide
  refine ⟨by omega, fun i hxi hyi => ?_⟩
  have herase : #{j : Fin n | j ≠ i ∧ x j ≠ y j} + 1 = #{j : Fin n | x j ≠ y j} := by
    rw [← card_erase_add_one
      (show i ∈ ({j : Fin n | x j ≠ y j} : Finset (Fin n)) by simp [hxi, hyi])]
    congr 2
    ext j
    simp [mem_erase]
  omega

end Helpers

section TensorKernelUpperBound

private abbrev thMi {n : ℕ} (M : Matrix (BitString n) (BitString n) ℝ) (i : Fin n) :
    Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y => if x i = true ∧ y i = false then M x y else 0

private noncomputable abbrev thPx {n : ℕ} (k : ℕ) (a : EuclideanSpace ℝ (BitString n)) (s : ℝ)
    (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (x : BitString n) : ℝ :=
  if x ∈ thSet n k true ∧ x i = true then a.ofLp x * s ^ (weight x - k) * phiTensor s i x ω else 0

private noncomputable abbrev thQy {n : ℕ} (k : ℕ) (b : EuclideanSpace ℝ (BitString n)) (s : ℝ)
    (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) (y : BitString n) : ℝ :=
  if y ∈ thSet n k false ∧ y i = false then
    b.ofLp y * s ^ (k - 1 - weight y) * phiTensor s i y ω else 0

/-- Tensor-kernel decomposition of `thKernelP` into rank-1 tensor bilinear forms. -/
private theorem threshold_tensorKernel_eq {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ) (a b : EuclideanSpace ℝ (BitString n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    thKernelP k M a b s =
      2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
        ∑ x : BitString n, ∑ y : BitString n,
          thPx k a s i ω x * thMi M i x y * thQy k b s i ω y := by
  calc thKernelP k M a b s
      = ∑ x ∈ thSet n k true, ∑ y ∈ thSet n k false,
          2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
            thPx k a s i ω x * thMi M i x y * thQy k b s i ω y := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨hd1, hexp⟩ := threshold_posDiff_identities
          (by simpa [thSet, threshold] using hx) (by simpa [thSet, threshold] using hy)
        let d := #{i : Fin n | x i = true ∧ y i = false}
        have hinner (i : Fin n) :
            (∑ ω : ({j : Fin n // j ≠ i} → Bool),
              thPx k a s i ω x * thMi M i x y * thQy k b s i ω y) =
            if x i = true ∧ y i = false then
              a.ofLp x * M x y * b.ofLp y * s ^ (2 * d - 2) else 0 := by
          split_ifs with hi
          · rw [show (∑ ω : ({j : Fin n // j ≠ i} → Bool),
                thPx k a s i ω x * thMi M i x y * thQy k b s i ω y) =
                a.ofLp x * M x y * b.ofLp y * (s ^ (weight x - k) * s ^ (k - 1 - weight y)) *
                  ∑ ω : ({j : Fin n // j ≠ i} → Bool), phiTensor s i x ω * phiTensor s i y ω by
                sum_ring [thPx, thQy, thMi, Matrix.of_apply, hx, hy, hi.1, hi.2, and_self,
                  ↓reduceIte],
              sum_phiTensor_mul hs0 hs1 i x y, mul_assoc, ← pow_add, ← pow_add, hexp i hi.1 hi.2]
          · simp [thMi, hi]
        simp only [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
        rw [show 2 * d - 1 = 2 * d - 2 + 1 by omega, pow_succ]
        change _ = 2 * s * ((d : ℝ) * _)
        ring
    _ = 2 * s * ∑ i : Fin n, ∑ ω : ({j : Fin n // j ≠ i} → Bool),
          ∑ x ∈ thSet n k true, ∑ y ∈ thSet n k false,
            thPx k a s i ω x * thMi M i x y * thQy k b s i ω y := by
        sum_ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_subset (subset_univ (thSet n k true)) (fun _ _ h => by simp [thPx, h])]
        exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_subset (subset_univ (thSet n k false)) (fun _ _ h => by simp [thQy, h])

/-- Pointwise tensor-kernel AM–GM domination `P(s) ≤ Q(s)` on `[0, 1]`. -/
private theorem threshold_tensorKernel_le {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ) (a b : EuclideanSpace ℝ (BitString n))
    {lam s : ℝ} (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    thKernelP k M a b s ≤ thKernelQ k (maxDiffNorm M) lam a b s := by
  have hbil (i : Fin n) (ω : {j : Fin n // j ≠ i} → Bool) :
      (∑ x, ∑ y, thPx k a s i ω x * thMi M i x y * thQy k b s i ω y) ≤
        (maxDiffNorm M / 2) *
          (lam * ∑ x, thPx k a s i ω x ^ 2 + lam⁻¹ * ∑ y, thQy k b s i ω y ^ 2) := by
    have h1 := (le_abs_self _).trans
      (Matrix.abs_sum_mul_le_l2_opNorm (thMi M i) (thPx k a s i ω) (thQy k b s i ω))
    rw [← Matrix.l2_opNorm_toEuclideanCLM] at h1
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (thMi M i)‖ ≤ maxDiffNorm M :=
      (show thMi M i = Matrix.of fun x y =>
          if x i = true ∧ y i = false then (M.hadamard (diffMatrix i)) x y else 0 by
        ext x y
        by_cases hx : x i = true <;> by_cases hy : y i = false <;>
          simp [thMi, Matrix.hadamard_apply, diffMatrix_apply, hx, hy]) ▸
        (Matrix.opNorm_toEuclideanCLM_mask_le _ _ _).trans
          (norm_toEuclideanCLM_hadamard_le_maxDiffNorm M i)
    have hamgm : 2 * √(∑ x, thPx k a s i ω x ^ 2) * √(∑ y, thQy k b s i ω y ^ 2) ≤
        lam * ∑ x, thPx k a s i ω x ^ 2 + lam⁻¹ * ∑ y, thQy k b s i ω y ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hlam
      have hsq := sq_nonneg (lam * √(∑ x, thPx k a s i ω x ^ 2) - √(∑ y, thQy k b s i ω y ^ 2))
      rw [sub_sq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      rw [mul_add, ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam.ne', one_mul]
      linarith
    nlinarith [maxDiffNorm_nonneg M, mul_le_mul_of_nonneg_right h2 (by positivity :
      0 ≤ √(∑ x, thPx k a s i ω x ^ 2) * √(∑ y, thQy k b s i ω y ^ 2))]
  rw [threshold_tensorKernel_eq M a b hs0 hs1]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ => hbil i ω) (by linarith)).trans_eq ?_
  simp only [thKernelQ, ← Finset.mul_sum, Finset.sum_add_distrib, thPx, thQy,
    sum_phiTensor_bit_sq hs0 hs1 (thSet n k true) true a.ofLp (fun x => weight x - k),
    sum_phiTensor_bit_sq hs0 hs1 (thSet n k false) false b.ofLp (fun y => k - 1 - weight y)]
  sum_ring [pow_succ]

/-- Integrating the tensor-kernel LHS over `[0, 1]` recovers `⟨a, M b⟩`. -/
private theorem integral_threshold_tensorKernel_lhs {n k : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 → threshold n k x = true ∧ threshold n k y = false)
    (a b : EuclideanSpace ℝ (BitString n)) :
    (∫ s in (0 : ℝ)..1, thKernelP k M a b s) =
      inner ℝ a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b) := by
  rw [intervalIntegral.integral_finsetSum fun _ _ =>
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  trans ∑ x ∈ thSet n k true, ∑ y ∈ thSet n k false, a.ofLp x * (M x y * b.ofLp y)
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ =>
      (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hd1 := (threshold_posDiff_identities
      (by simpa [thSet, threshold] using hx) (by simpa [thSet, threshold] using hy)).1
    set d := #{i : Fin n | x i = true ∧ y i = false}
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      show ((2 * d - 1 : ℕ) : ℝ) + 1 = 2 * (d : ℝ) by
        exact_mod_cast (by omega : 2 * d - 1 + 1 = 2 * d)]
    field_simp [show (d : ℝ) ≠ 0 by positivity]
  · simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, mul_sum]
    rw [← Finset.sum_subset (subset_univ (thSet n k true)) fun x _ hx =>
      Finset.sum_eq_zero fun y _ => by
        simp [show M x y = 0 from by_contra fun h =>
          hx (mem_filter.2 ⟨mem_univ _, (hsupp x y h).1⟩)]]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_subset (subset_univ (thSet n k false)) fun y _ hy => by
        simp [show M x y = 0 from by_contra fun h =>
          hy (mem_filter.2 ⟨mem_univ _, (hsupp x y h).2⟩)]

/-- Integrating the tensor-kernel RHS over `[0, 1]` at the optimal `λ = √((n + 1 - k) / k)` yields
`√(k * (n + 1 - k)) * maxDiffNorm M`. -/
private theorem integral_threshold_tensorKernel_rhs {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {C : ℝ} (hC : 0 ≤ C) (a b : EuclideanSpace ℝ (BitString n)) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (∫ s in (0 : ℝ)..1, thKernelQ k C (√(((n + 1 - k : ℕ) : ℝ) / (k : ℝ))) a b s) ≤
      √((k * (n + 1 - k) : ℕ) : ℝ) * C := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnkpos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 - k by omega)
  have hXle := integral_weighted_pow_le (thSet n k true) a ha (fun x => #{i : Fin n | x i = true})
    (fun x => weight x - k) hkpos.le fun x hx => by
      have hxU : k ≤ weight x := by simpa [thSet, threshold] using hx
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show weight x ≤ k * ((weight x - k) + 1) by
        nlinarith [show weight x = k + (weight x - k) by omega])
  have hYle := integral_weighted_pow_le (thSet n k false) b hb (fun y => #{i : Fin n | y i = false})
    (fun y => k - 1 - weight y) hnkpos.le fun y hy => by
      have hyV : weight y < k := by simpa [thSet, threshold] using hy
      have hcf : weight y + #{i : Fin n | y i = false} = n := by
        simpa [weight, Bool.not_eq_true] using
          card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => y i = true)
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show #{i : Fin n | y i = false} ≤ (n + 1 - k) * ((k - 1 - weight y) + 1) by
        nlinarith [show #{i : Fin n | y i = false} = (n + 1 - k) + (k - 1 - weight y) by omega,
          show 1 ≤ n + 1 - k by omega])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (by gcongr : (C / 2) * _ ≤ (C / 2) * (√(((n + 1 - k : ℕ) : ℝ) / (k : ℝ)) * (k : ℝ) +
      (√(((n + 1 - k : ℕ) : ℝ) / (k : ℝ)))⁻¹ * ((n + 1 - k : ℕ) : ℝ))).trans_eq ?_
  rw [Real.sqrt_div hnkpos.le, inv_div, Nat.cast_mul, Real.sqrt_mul hkpos.le]
  field_simp [(Real.sqrt_pos.2 hkpos).ne', (Real.sqrt_pos.2 hnkpos).ne']
  rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hnkpos.le]
  ring

/-- **Exact multi-layer / multi-distance bipartite spectral adversary ceiling for `threshold n k`**:
every real matrix `M` supported on `(threshold n k)⁻¹(true) × (threshold n k)⁻¹(false)` satisfies
`‖M‖ ≤ √(k * (n + 1 - k)) * maxDiffNorm M`. -/
theorem opNorm_le_sqrt_mul_maxDiffNorm_of_threshold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Matrix (BitString n) (BitString n) ℝ)
    (hsupp : ∀ x y, M x y ≠ 0 → threshold n k x = true ∧ threshold n k y = false) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤
      √((k * (n + 1 - k) : ℕ) : ℝ) * maxDiffNorm M := by
  have hCnn : 0 ≤ maxDiffNorm M := maxDiffNorm_nonneg M
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner M (by positivity) fun a b ha hb => ?_
  have hlam : 0 < √(((n + 1 - k : ℕ) : ℝ) / (k : ℝ)) := Real.sqrt_pos.2
    (div_pos (by exact_mod_cast (show 0 < n + 1 - k by omega)) (by exact_mod_cast hk1))
  exact (integral_threshold_tensorKernel_lhs M hsupp a b).symm.trans_le
    ((intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous (thKernelP k M a b)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (thKernelQ k (maxDiffNorm M) _ a b)).intervalIntegrable 0 1)
      fun _ hs => threshold_tensorKernel_le (k := k) M a b hlam hs.1 hs.2).trans
      (integral_threshold_tensorKernel_rhs hk1 hkn hCnn a b ha hb))

/-- A symmetric Boolean-bipartite matrix has Euclidean operator norm bounded by its
`f⁻¹(true) × f⁻¹(false)` block. -/
private theorem opNorm_le_bipartite_block {n : ℕ} (f : BitString n → Bool)
    (Γ : Matrix (BitString n) (BitString n) ℝ) (hsym : Γ.IsSymm)
    (hΓ : ∀ x y, Γ x y ≠ 0 → f x ≠ f y) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0)‖ := by
  let M : Matrix (BitString n) (BitString n) ℝ :=
    Matrix.of fun x y => if f x = true ∧ f y = false then Γ x y else 0
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner Γ (norm_nonneg _) fun u v hu hv => ?_
  let proj (b : Bool) (w : EuclideanSpace ℝ (BitString n)) : EuclideanSpace ℝ (BitString n) :=
    WithLp.toLp 2 fun x => if f x = b then w.ofLp x else 0
  have hns (w : EuclideanSpace ℝ (BitString n)) (hw : ‖w‖ ≤ 1) :
      ‖proj true w‖ ^ 2 + ‖proj false w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun x _ => by cases hfx : f x <;> simp [proj, hfx]).trans_le
      ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw)
  have hsplit : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
      inner ℝ (proj true u) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (proj false v)) +
        inner ℝ (proj true v) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (proj false u)) := by
    simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum,
      M, proj]
    conv_rhs => enter [2]; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hsy := hsym.apply x y
    cases hfx : f x <;> cases hfy : f y <;>
      simp [hfx, hfy, hsy, mul_assoc, mul_comm, mul_left_comm,
        show f x = f y → Γ x y = 0 from fun h => by_contra fun h0 => hΓ x y h0 h]
  have hb (a b : EuclideanSpace ℝ (BitString n)) :=
    (real_inner_le_norm a (Matrix.toEuclideanCLM (𝕜 := ℝ) M b)).trans
      (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm b) (norm_nonneg a))
  have hprod : ‖proj true u‖ * ‖proj false v‖ + ‖proj true v‖ * ‖proj false u‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖proj true u‖ - ‖proj false v‖),
      sq_nonneg (‖proj true v‖ - ‖proj false u‖), hns u hu, hns v hv]
  nlinarith [hsplit, hb (proj true u) (proj false v), hb (proj true v) (proj false u),
    hprod, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M)]

/-- Exact upper bound `ADV±(threshold n k) ≤ √(k * (n + 1 - k))` for `1 ≤ k ≤ n`. -/
private theorem generalAdversary_threshold_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) ≤ √((k * (n + 1 - k) : ℕ) : ℝ) := by
  refine (generalAdversary_le_iff (Real.sqrt_nonneg _)).2 fun Γ hsym hΓ => ?_
  let M : Matrix (BitString n) (BitString n) ℝ :=
    Matrix.of fun x y => if threshold n k x = true ∧ threshold n k y = false then Γ x y else 0
  have hmd : maxDiffNorm M ≤ maxDiffNorm Γ :=
    (maxDiffNorm_le_iff (maxDiffNorm_nonneg Γ)).2 fun i => by
    rw [show M.hadamard (diffMatrix i) = Matrix.of fun x y =>
        if threshold n k x = true ∧ threshold n k y = false then
          (Γ.hadamard (diffMatrix i)) x y else 0 by
      ext x y
      by_cases h : threshold n k x = true ∧ threshold n k y = false <;>
        simp [M, Matrix.hadamard_apply, h]]
    exact (Matrix.opNorm_toEuclideanCLM_mask_le _ _ _).trans
      (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)
  exact (opNorm_le_bipartite_block (threshold n k) Γ hsym fun x y h0 => (hΓ x y h0).2.2).trans
    ((opNorm_le_sqrt_mul_maxDiffNorm_of_threshold hk1 hkn M
      fun x y h0 => by_contra fun hn => by simp [M, hn] at h0).trans (by gcongr))

end TensorKernelUpperBound

section LowerBoundAndExact

/-- Directed positive Hamming-1 edge (`x` obtained from `y` by flipping one `false` bit to
`true`). -/
private def posEdge {n : ℕ} (x y : BitString n) : Prop :=
  ∃ i : Fin n, x i = true ∧ y i = false ∧ ∀ j, j ≠ i → x j = y j

private instance {n : ℕ} (x y : BitString n) : Decidable (posEdge x y) := by
  unfold posEdge
  infer_instance

/-- Symmetric adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`. -/
private def adjacentLayerMatrix (n k : ℕ) : Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y =>
    if (x ∈ weightLayer n k ∧ y ∈ weightLayer n (k - 1) ∧ posEdge x y) ∨
        (y ∈ weightLayer n k ∧ x ∈ weightLayer n (k - 1) ∧ posEdge y x) then 1 else 0

/-- Every `x ∈ weightLayer n k` has exactly `k` downward Hamming-1 neighbors in
`weightLayer n (k - 1)`. -/
private theorem card_posEdge_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) {x : BitString n}
    (hx : x ∈ weightLayer n k) :
    #{y ∈ weightLayer n (k - 1) | posEdge x y} = k := by
  have hwx : weight x = k := mem_weightLayer.1 hx
  rw [← hwx]
  refine (Finset.card_bij (fun i _ => Function.update x i false) ?_ ?_ ?_).symm
  · intro i hi
    have hxi : x i = true := (mem_filter.1 hi).2
    have hwu := weight_update_false hxi
    exact mem_filter.2 ⟨mem_weightLayer.2 (by omega),
      ⟨i, hxi, by simp, fun j hj => by simp [hj]⟩⟩
  · intro i hi j _ heq
    by_contra hne
    simpa [hne, (mem_filter.1 hi).2] using congrFun heq i
  · intro y hy
    obtain ⟨_, i, hxi, hyi, hr⟩ := mem_filter.1 hy
    exact ⟨i, by simp [hxi], funext fun j => by by_cases h : j = i <;> simp_all⟩

/-- Each coordinate-difference slice `(adjacentLayerMatrix n k) ∘ D_i` has at most one `1` per row
and column, so `maxDiffNorm (adjacentLayerMatrix n k) ≤ 1`. -/
private theorem maxDiffNorm_adjacentLayerMatrix_le_one (n k : ℕ) :
    maxDiffNorm (adjacentLayerMatrix n k) ≤ 1 := by
  have hsym : (adjacentLayerMatrix n k).IsSymm := Matrix.ext fun _ _ => by
    simp only [Matrix.transpose_apply, adjacentLayerMatrix, Matrix.of_apply, or_comm]
  refine (maxDiffNorm_le_iff zero_le_one).2 fun i => ?_
  have hrow (x : BitString n) :
      ∑ y : BitString n, |((adjacentLayerMatrix n k).hadamard (diffMatrix i)) x y| ≤ 1 := by
    refine (Finset.sum_le_sum fun y _ =>
      show |((adjacentLayerMatrix n k).hadamard (diffMatrix i)) x y| ≤
        if y = Function.update x i (!x i) then 1 else 0 from ?_).trans (by simp)
    simp only [Matrix.hadamard_apply, adjacentLayerMatrix, Matrix.of_apply, diffMatrix_apply]
    split_ifs with h1 h2 hy <;> norm_num
    apply hy
    rcases h1 with ⟨_, _, j, hxj, hyj, hr⟩ | ⟨_, _, j, hyj, hxj, hr⟩ <;>
    · have hji : j = i := by_contra fun h => by
        have := hr i (Ne.symm h)
        simp_all
      subst hji
      funext l
      by_cases hl : l = j <;> simp_all
  exact (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow fun y => by
    simpa only [Matrix.hadamard_apply, diffMatrix_apply, ne_comm, hsym.apply] using hrow y).trans_eq
    (by norm_num)

/-- Uniform layer-indicator vectors witness `‖adjacentLayerMatrix n k‖ ≥ √(k * (n + 1 - k))`. -/
private theorem sqrt_mul_le_opNorm_adjacentLayerMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    √((k * (n + 1 - k) : ℕ) : ℝ) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (adjacentLayerMatrix n k)‖ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set L₁ := weightLayer n (k' + 1)
  set L₀ := weightLayer n k'
  have hc1 : (0 : ℝ) < #L₁ := by exact_mod_cast (weightLayer_nonempty (n := n) hkn).card_pos
  have hc0 : (0 : ℝ) < #L₀ := by exact_mod_cast (weightLayer_nonempty (n := n) (by omega)).card_pos
  let u : BitString n → ℝ := fun x => if x ∈ L₁ then 1 else 0
  let v : BitString n → ℝ := fun y => if y ∈ L₀ then 1 else 0
  have hsum : ∑ x, ∑ y, u x * adjacentLayerMatrix n (k' + 1) x y * v y =
      (#L₁ : ℝ) * (k' + 1 : ℕ) := by
    rw [← Finset.sum_subset (subset_univ L₁) fun _ _ h => by simp [u, h]]
    refine (Finset.sum_congr (g := fun _ => ((k' + 1 : ℕ) : ℝ)) rfl fun x hx => ?_).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul])
    rw [← Finset.sum_subset (subset_univ L₀) fun _ _ h => by simp [v, h]]
    have hwx := mem_weightLayer.1 hx
    rw [Finset.sum_congr rfl fun y hy => show u x * adjacentLayerMatrix n (k' + 1) x y * v y =
        if posEdge x y then 1 else 0 by
          have hwy := mem_weightLayer.1 hy
          simp [u, v, hx, hy, adjacentLayerMatrix, hwx, hwy]]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, L₀]
    exact_mod_cast card_posEdge_weightLayer hk1 hx
  have hratio : (#L₁ : ℝ) * (k' + 1 : ℕ) = (#L₀ : ℝ) * ((n - k' : ℕ) : ℝ) := by
    rw [show #L₁ = n.choose (k' + 1) from card_weightLayer n _,
      show #L₀ = n.choose k' from card_weightLayer n _]
    exact_mod_cast Nat.choose_succ_right_eq n k'
  have hbound := Matrix.abs_sum_mul_le_l2_opNorm (adjacentLayerMatrix n (k' + 1)) u v
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hsum,
    show ∑ x, u x ^ 2 = (#L₁ : ℝ) by simp [u, apply_ite (· ^ 2)],
    show ∑ y, v y ^ 2 = (#L₀ : ℝ) by simp [v, apply_ite (· ^ 2)],
    abs_of_nonneg (by positivity)] at hbound
  have hsq : √(((k' + 1) * (n + 1 - (k' + 1)) : ℕ) : ℝ) * (√(#L₁ : ℝ) * √(#L₀ : ℝ)) =
      (#L₁ : ℝ) * (k' + 1 : ℕ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      show n + 1 - (k' + 1) = n - k' by omega, Nat.cast_mul,
      show ((k' + 1 : ℕ) : ℝ) * ((n - k' : ℕ) : ℝ) * ((#L₁ : ℝ) * (#L₀ : ℝ)) =
        (#L₁ : ℝ) * (k' + 1 : ℕ) * ((#L₀ : ℝ) * ((n - k' : ℕ) : ℝ)) by ring, ← hratio]
    ring
  exact le_of_mul_le_mul_right (by linarith) (mul_pos (Real.sqrt_pos.2 hc1) (Real.sqrt_pos.2 hc0))

/-- Matching lower bound `√(k * (n + 1 - k)) ≤ ADV(threshold n k)` via the symmetric
adjacent-layer incidence matrix on `(weightLayer n k, weightLayer n (k - 1))`. -/
private theorem sqrt_mul_le_spectralAdversary_threshold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    √((k * (n + 1 - k) : ℕ) : ℝ) ≤ spectralAdversary (fun _ => True) (threshold n k) := by
  let Γ := adjacentLayerMatrix n k
  have hΓ : IsAdversaryMatrix (fun _ => True) (threshold n k) Γ := fun x y hne => by
    simp only [Γ, adjacentLayerMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, mem_weightLayer] at hne
    refine ⟨trivial, trivial, ?_⟩
    simp only [threshold, ne_eq, decide_eq_decide]
    omega
  have hmd_pos : 0 < maxDiffNorm Γ := (maxDiffNorm_nonneg Γ).lt_of_ne' fun h0 => by
    have h0' : Γ = 0 := eq_zero_of_maxDiffNorm_eq_zero hΓ h0
    have : 0 < √((k * (n + 1 - k) : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos (by omega) (by omega))
    linarith [sqrt_mul_le_opNorm_adjacentLayerMatrix hk1 hkn,
      show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ = 0 by simp [h0']]
  exact ((div_one _).symm.trans_le (div_le_div₀ (norm_nonneg _)
    (sqrt_mul_le_opNorm_adjacentLayerMatrix hk1 hkn) hmd_pos
    (maxDiffNorm_adjacentLayerMatrix_le_one n k))).trans
    (le_spectralAdversary (Matrix.ext fun _ _ => by simp [adjacentLayerMatrix, or_comm])
      (fun _ _ => by
        dsimp only [Γ, adjacentLayerMatrix, Matrix.of_apply]
        split_ifs <;> norm_num) hΓ)

/-- **Exact nonnegative spectral adversary bound**: `ADV(threshold n k) = √(k * (n + 1 - k))`. -/
theorem spectralAdversary_threshold_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    spectralAdversary (fun _ => True) (threshold n k) = √((k * (n + 1 - k) : ℕ) : ℝ) :=
  le_antisymm
    ((spectralAdversary_le_generalAdversary _ _).trans (generalAdversary_threshold_le hk1 hkn))
    (sqrt_mul_le_spectralAdversary_threshold hk1 hkn)

/-- **Exact negative-weight adversary bound**: `ADV±(threshold n k) = √(k * (n + 1 - k))`. -/
theorem generalAdversary_threshold_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) = √((k * (n + 1 - k) : ℕ) : ℝ) :=
  le_antisymm (generalAdversary_threshold_le hk1 hkn)
    ((sqrt_mul_le_spectralAdversary_threshold hk1 hkn).trans
      (spectralAdversary_le_generalAdversary _ _))

/-- Exact squared negative-weight adversary bound `ADV±(threshold n k)² = k * (n + 1 - k)`. -/
theorem generalAdversary_threshold_sq_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalAdversary (fun _ => True) (threshold n k) ^ 2 = ((k * (n + 1 - k) : ℕ) : ℝ) := by
  rw [generalAdversary_threshold_eq hk1 hkn, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Exact squared negative-weight adversary ceiling for majority**:
`ADV±(majority n)² = ⌊(n + 1)² / 4⌋` for all `n : ℕ`. -/
theorem generalAdversary_majority_sq_eq (n : ℕ) :
    generalAdversary (fun _ => True) (majority n) ^ 2 = (((n + 1) ^ 2 / 4 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : generalAdversary (fun _ : BitString 0 => True) (majority 0) ≤ 0 :=
      (generalAdversary_le_iff le_rfl).2 fun Γ _ hΓ => by
        simp [show Γ = 0 from Matrix.ext fun x y => by_contra fun hne =>
          (hΓ x y hne).2.2 (congrArg (majority 0) (Subsingleton.elim x y))]
    simp [le_antisymm h0 (generalAdversary_nonneg _ _)]
  · rw [majority, generalAdversary_threshold_sq_eq (by omega) (by omega)]
    congr 1
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show (n + 1) / 2 = m by omega, show n + 1 - m = m by omega,
        show (n + 1) ^ 2 = 4 * (m * m) by nlinarith, Nat.mul_div_cancel_left _ (by decide)]
    · rw [show (n + 1) / 2 = m by omega, show n + 1 - m = m + 1 by omega,
        show (n + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by nlinarith,
        Nat.add_mul_div_left _ _ (by decide), Nat.zero_add]

end LowerBoundAndExact

end Cslib.Quantum
