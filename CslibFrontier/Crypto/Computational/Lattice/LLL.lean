/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Crypto.Computational.Lattice.MinimaFiltration

import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet
import CslibFrontier.Foundations.Analysis.Lattice.Sublattice

/-!
# Cryptographic approximation bounds for LLL lattice basis reduction

This module bridges the exact rational LLL basis-reduction algorithm
`Cslib.Algorithms.LatticeReduction.lll` / `lllWith` and the `δ`-reducedness predicate
`Cslib.Algorithms.LatticeReduction.IsReduced` to the cryptographic lattice approximation problems
`SVP_γ`, `HSVP_γ`, `SMP_γ`, and `SIVP_γ` (`Cslib.Crypto.SVP.IsSolution`, `HSVP.IsSolution`,
`SMP.IsSolution`, `SIVP.IsSolution`), establishing the classical approximation bounds of
[LenstraLenstraLovasz1982] without duplicating the reduction algorithm or potential proof:

1. **Individual basis vector & orthogonality-defect bounds (Proposition (1.6)):**
   For any `δ`-reduced family `b : Fin n → E` with `1 / 4 < δ ≤ 1` and `α = 4 / (4 * δ - 1)`:
   * `norm_sq_le_pow_mul_gramSchmidt`: `‖b i‖ ^ 2 ≤ α ^ i.val * ‖b* i‖ ^ 2` (and for `δ = 3 / 4`,
     `norm_le_sqrt_two_pow_mul_gramSchmidt`: `‖b i‖ ≤ (√2) ^ i.val * ‖b* i‖`).
   * `prod_norm_le_rpow_mul_prod_gramSchmidt`:
     `∏ i, ‖b i‖ ≤ α ^ (n * (n - 1) / 4) * ∏ i, ‖b* i‖`, specializing for `δ = 3 / 4` on a
     full-rank lattice `L` in `EuclideanSpace ℝ (Fin n)` to
     `∏ i, ‖b i‖ ≤ 2 ^ (n * (n - 1) / 4) * covolume L` (`prod_norm_le_two_rpow_mul_covolume`).
2. **Hermite root-determinant bound (customarily Proposition (1.6) / (1.9)) & `HSVP`:**
   * `norm_zero_le_rpow_mul_prod_gramSchmidt_rpow`:
     `‖b 0‖ ≤ α ^ ((n : ℝ) / 4) * (∏ i, ‖b* i‖) ^ ((n + 1 : ℝ)⁻¹)` for `b : Fin (n + 1) → E`
     and any `1 / 4 < δ` (for `δ = 3 / 4`, factor `2 ^ (n / 4)`).
   * `hsvp_isSolution_lll`, `hsvp_isSolution_lllWith`: on any nonsingular square integer matrix
     `B` of dimension `n + 1`, the first row of `lll B` solves `HSVP_{2 ^ (n / 4)}` (and `lllWith δ`
     solves `HSVP_{α ^ (n / 4)}`).
3. **Shortest-vector approximation (`SVP`, Proposition (1.11)):**
   * `svp_isSolution_of_isReduced`: generalizes `SVP.isSolution_of_isReduced` to any `1/4 < δ ≤ 1`.
   * `svp_isSolution_lll`, `svp_isSolution_lllWith`: directly on the output of `lll` and `lllWith`
     for arbitrary rectangular integer bases `B : Vector (Vector ℤ m) (n + 1)`.
4. **All successive minima (`SMP` and `SIVP`, customarily Proposition (1.12); pending primary
   source inspection in `manual/sources.md`):**
   * `norm_sq_le_pow_mul_of_linearIndependent`: for any `k` linearly independent lattice vectors
     `x : Fin k → E` and any `j : Fin n` with `j.val < k`, there is `t` with
     `‖b j‖ ^ 2 ≤ α ^ (n - 1) * ‖x t‖ ^ 2`.
   * `norm_le_rpow_mul_successiveMinimum`, `norm_le_sqrt_two_pow_mul_successiveMinimum`:
     for every `j : Fin n`, `‖b j‖ ≤ (√α) ^ (n - 1) * λ_{j+1}(L)` (for `δ = 3/4`,
     `‖b j‖ ≤ (√2) ^ (n - 1) * λ_{j+1}(L)`).
   * `smp_isSolution_lll`, `sivp_isSolution_lll`, `sivp_isSolution_lllWith`: `lll B` solves both
     `SMP_{(√2) ^ (n - 1)}` and `SIVP_{(√2) ^ (n - 1)}` on the lattice spanned by `realRows B`.

## Main results

* `Cslib.Crypto.LLL.norm_sq_le_pow_mul_gramSchmidt`,
  `Cslib.Crypto.LLL.norm_le_sqrt_two_pow_mul_gramSchmidt`: individual vector vs Gram–Schmidt bounds.
* `Cslib.Crypto.LLL.prod_norm_le_rpow_mul_prod_gramSchmidt`,
  `Cslib.Crypto.LLL.prod_norm_le_two_rpow_mul_covolume`: orthogonality-defect bounds.
* `Cslib.Crypto.LLL.norm_zero_le_rpow_mul_prod_gramSchmidt_rpow`,
  `Cslib.Crypto.LLL.norm_zero_le_two_rpow_mul_prod_gramSchmidt_rpow`: Hermite bounds.
* `Cslib.Crypto.LLL.svp_isSolution_lll`, `Cslib.Crypto.LLL.svp_isSolution_lllWith`: `SVP` bridges.
* `Cslib.Crypto.LLL.hsvp_isSolution_lll`, `Cslib.Crypto.LLL.hsvp_isSolution_lllWith`: `HSVP`
  bridges.
* `Cslib.Crypto.LLL.norm_le_sqrt_two_pow_mul_successiveMinimum`,
  `Cslib.Crypto.LLL.smp_isSolution_lll`, `Cslib.Crypto.LLL.sivp_isSolution_lll`,
  `Cslib.Crypto.LLL.sivp_isSolution_lllWith`: Proposition (1.12) and `SMP` / `SIVP` bridges.

## References

* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982] (Propositions (1.6) and (1.11) inspected in
  `manual/sources.md`; customary numbering (1.9) and Proposition (1.12) pending primary source
  inspection in `manual/sources.md`).
-/

public section

namespace Cslib.Crypto.LLL

open InnerProductSpace Module ZLattice Cslib.Algorithms.LatticeReduction
open Cslib.ForMathlib.ZLattice (latticeDet_eq_covolume latticeDet_eq_prod_norm_gramSchmidt)
open scoped RealInnerProductSpace

/-! ### Helper lemmas for Gram–Schmidt expansions, rank, and covolume -/

section Helpers

/-- The `ℤ`-rank of the integer span of an `ℝ`-linearly independent family `b : Fin n → E` equals
`n`. -/
theorem finrank_span_int {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hli : LinearIndependent ℝ b) :
    finrank ℤ (Submodule.span ℤ (Set.range b)) = n := by
  let bZ : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)) :=
    Basis.span (hli.restrict_scalars' ℤ)
  simpa using finrank_eq_card_basis bZ

private theorem geom_bound_step {α : ℝ} (hα : 4 / 3 ≤ α) :
    ∀ k : ℕ, 1 + (1 / 4 : ℝ) * ∑ t ∈ Finset.range k, α ^ (k - t) ≤ α ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ t ∈ Finset.range (k + 1), α ^ (k + 1 - t) =
        α * (∑ t ∈ Finset.range k, α ^ (k - t)) + α := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t < k := Finset.mem_range.1 ht
      rw [show k + 1 - t = (k - t) + 1 by omega, pow_succ']
    rw [hsum]
    have hα0 : 0 ≤ α := by linarith
    calc
      1 + (1 / 4 : ℝ) * (α * (∑ t ∈ Finset.range k, α ^ (k - t)) + α)
          = α * (1 + (1 / 4 : ℝ) * ∑ t ∈ Finset.range k, α ^ (k - t)) + (1 - 3 / 4 * α) := by
            ring
      _ ≤ α * α ^ k + 0 := add_le_add (mul_le_mul_of_nonneg_left ih hα0) (by linarith)
      _ = α ^ (k + 1) := by rw [add_zero, pow_succ']

private theorem sum_fin_val (n : ℕ) :
    ∑ i : Fin n, (i.val : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => t), Finset.sum_range_id]

private theorem cast_sum_fin_val_div_two (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) / 2 = (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel heven
  cases n with
  | zero => simp
  | succ m =>
    have hprod : (((m + 1) * m : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      ring
    simp only [Nat.add_sub_cancel] at hcast ⊢
    linarith

private theorem isZLattice_span_int_full {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ b) :
    have : DiscreteTopology (Submodule.span ℤ (Set.range b)) :=
      ZLattice.discreteTopology_span_int hli
    IsZLattice ℝ (Submodule.span ℤ (Set.range b)) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)) :=
    ZLattice.discreteTopology_span_int hli
  refine ⟨?_⟩
  rw [Submodule.span_span_of_tower ℤ ℝ]
  exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))

private theorem covolume_span_eq_prod_gramSchmidt {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ b) :
    covolume (Submodule.span ℤ (Set.range b)) = ∏ i : Fin n, ‖gramSchmidt ℝ b i‖ := by
  let L := Submodule.span ℤ (Set.range b)
  have : DiscreteTopology L := ZLattice.discreteTopology_span_int hli
  have : IsZLattice ℝ L := isZLattice_span_int_full hli
  let bZ : Basis (Fin n) ℤ L := Basis.span (hli.restrict_scalars' ℤ)
  have hbZ : (fun j : Fin n => (bZ j : EuclideanSpace ℝ (Fin n))) = b :=
    funext fun j => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) j)
  rw [← latticeDet_eq_covolume L, latticeDet_eq_prod_norm_gramSchmidt bZ, hbZ]

private theorem alpha_ge_four_thirds {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) :
    (4 / 3 : ℝ) ≤ 4 / (4 * δ - 1) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

end Helpers

/-! ### Proposition (1.6): Individual vector, orthogonality-defect, and Hermite bounds -/

section Prop16

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- [LenstraLenstraLovasz1982], Proposition (1.6) (general `δ ∈ (1/4, 1]`): every vector `b i` of a
`δ`-reduced family satisfies `‖b i‖ ^ 2 ≤ (4 / (4δ - 1)) ^ i * ‖b* i‖ ^ 2`. -/
theorem norm_sq_le_pow_mul_gramSchmidt {δ : ℝ} {b : Fin n → E} (hb : IsReduced δ b)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (i : Fin n) :
    ‖b i‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  set α : ℝ := 4 / (4 * δ - 1)
  have hα : 4 / 3 ≤ α := alpha_ge_four_thirds hδ hδ1
  have hterm : ∀ j ∈ Finset.Iio i,
      gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
        (1 / 4 : ℝ) * (α ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2) := by
    intro j hj
    have hji : j < i := Finset.mem_Iio.1 hj
    have hμ : gramSchmidtCoeff ℝ b i j ^ 2 ≤ 1 / 4 := by
      have habs := hb.sizeReduced i j hji
      nlinarith [sq_abs (gramSchmidtCoeff ℝ b i j), abs_nonneg (gramSchmidtCoeff ℝ b i j)]
    have hk : j.val + (i.val - j.val) < n := by omega
    have hchain := hb.norm_sq_gramSchmidt_chain hδ j (i.val - j.val) hk
    have hidx : (⟨j.val + (i.val - j.val), hk⟩ : Fin n) = i := Fin.ext (Nat.add_sub_of_le hji.le)
    rw [hidx] at hchain
    exact mul_le_mul hμ hchain (sq_nonneg _) (by norm_num)
  have hsum_eq : ∑ j ∈ Finset.Iio i, α ^ (i.val - j.val) =
      ∑ t ∈ Finset.range i.val, α ^ (i.val - t) := by
    refine Finset.sum_nbij (fun j => j.val)
      (fun j hj => Finset.mem_range.2 (Fin.lt_def.1 (Finset.mem_Iio.1 hj)))
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.1 ht) i.isLt⟩,
        Finset.mem_Iio.2 (Fin.mk_lt_mk.2 (Finset.mem_range.1 ht)), rfl⟩)
      (fun _ _ => rfl)
  calc
    ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
        ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 :=
      Cslib.ForMathlib.InnerProductSpace.norm_sq_eq_gramSchmidt_add_sum b i
    _ ≤ ‖gramSchmidt ℝ b i‖ ^ 2 +
        ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * (α ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2) :=
      add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = (1 + (1 / 4 : ℝ) * ∑ t ∈ Finset.range i.val, α ^ (i.val - t)) *
          ‖gramSchmidt ℝ b i‖ ^ 2 := by
      rw [← hsum_eq, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ α ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (geom_bound_step hα i.val) (sq_nonneg _)

/-- [LenstraLenstraLovasz1982], Proposition (1.6) (`δ = 3/4`): every vector `b i` of a
`3/4`-reduced family satisfies `‖b i‖ ≤ (√2) ^ i * ‖b* i‖`. -/
theorem norm_le_sqrt_two_pow_mul_gramSchmidt {b : Fin n → E} (hb : IsReduced (3 / 4) b)
    (i : Fin n) :
    ‖b i‖ ≤ Real.sqrt 2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ := by
  have h := norm_sq_le_pow_mul_gramSchmidt hb (by norm_num) (by norm_num) i
  have hrhs : (Real.sqrt 2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖) ^ 2 =
      2 ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num, ← hrhs] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)) two_ne_zero).1 h

/-- [LenstraLenstraLovasz1982], Proposition (1.6) (orthogonality defect, general `δ ∈ (1/4, 1]`):
`∏ i, ‖b i‖ ≤ (4 / (4δ - 1)) ^ (n(n-1)/4) * ∏ i, ‖b* i‖`. -/
theorem prod_norm_le_rpow_mul_prod_gramSchmidt {δ : ℝ} {b : Fin n → E} (hb : IsReduced δ b)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) :
    ∏ i : Fin n, ‖b i‖ ≤
      (4 / (4 * δ - 1)) ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) * ∏ i : Fin n, ‖gramSchmidt ℝ b i‖ := by
  set α : ℝ := 4 / (4 * δ - 1)
  have hαpos : 0 < α := div_pos (by norm_num) (by linarith)
  have hprod_sq : (∏ i : Fin n, ‖b i‖) ^ 2 ≤
      α ^ (n * (n - 1) / 2) * (∏ i : Fin n, ‖gramSchmidt ℝ b i‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← sum_fin_val n, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
      norm_sq_le_pow_mul_gramSchmidt hb hδ hδ1 i
  have hrhs : (α ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) * ∏ i : Fin n, ‖gramSchmidt ℝ b i‖) ^ 2 =
      α ^ (n * (n - 1) / 2) * (∏ i : Fin n, ‖gramSchmidt ℝ b i‖) ^ 2 := by
    rw [mul_pow, ← cast_sum_fin_val_div_two n, ← Real.rpow_natCast (α ^ _),
      ← Real.rpow_mul hαpos.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  rw [← hrhs] at hprod_sq
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hαpos.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    two_ne_zero).1 hprod_sq

/-- [LenstraLenstraLovasz1982], Proposition (1.6) (`δ = 3/4`): for a full-rank `3/4`-reduced basis
`b : Fin n → EuclideanSpace ℝ (Fin n)`, `∏ i, ‖b i‖ ≤ 2 ^ (n(n-1)/4) * covolume L`. -/
theorem prod_norm_le_two_rpow_mul_covolume {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : IsReduced (3 / 4) b) (hli : LinearIndependent ℝ b) :
    ∏ i : Fin n, ‖b i‖ ≤
      (2 : ℝ) ^ ((n : ℝ) * ((n : ℝ) - 1) / 4) * covolume (Submodule.span ℤ (Set.range b)) := by
  rw [covolume_span_eq_prod_gramSchmidt hli]
  simpa [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] using
    prod_norm_le_rpow_mul_prod_gramSchmidt hb (by norm_num) (by norm_num)

/-- [LenstraLenstraLovasz1982], Proposition (1.6) (Hermite bound, customarily also (1.9); holds for
any `1 / 4 < δ`): for `b : Fin (n + 1) → E`,
`‖b 0‖ ≤ (4 / (4δ - 1)) ^ (n / 4) * (∏ i, ‖b* i‖) ^ (1 / (n + 1))`. -/
theorem norm_zero_le_rpow_mul_prod_gramSchmidt_rpow {δ : ℝ} {b : Fin (n + 1) → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) :
    ‖b 0‖ ≤ (4 / (4 * δ - 1)) ^ ((n : ℝ) / 4) *
      (∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  set α : ℝ := 4 / (4 * δ - 1)
  have hαpos : 0 < α := div_pos (by norm_num) (by linarith)
  have hprod_sq : (‖b 0‖ ^ (n + 1)) ^ 2 ≤
      α ^ ((n + 1) * n / 2) * (∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖) ^ 2 := by
    have hpow : (‖b 0‖ ^ (n + 1)) ^ 2 = ∏ _i : Fin (n + 1), ‖b 0‖ ^ 2 := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    rw [hpow, ← Finset.prod_pow, show (n + 1) * n / 2 = ∑ i : Fin (n + 1), i.val from
        (sum_fin_val (n + 1)).symm, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
    have hchain := hb.norm_sq_gramSchmidt_chain hδ 0 i.val (by simpa using i.isLt)
    have hidx : (⟨(0 : Fin (n + 1)).val + i.val, by simpa using i.isLt⟩ : Fin (n + 1)) = i :=
      Fin.ext (by simp)
    rw [hidx, ← bot_eq_zero, gramSchmidt_bot ℝ b] at hchain
    exact hchain
  have hstep : ‖b 0‖ ^ (n + 1) ≤
      α ^ (((n + 1 : ℕ) : ℝ) * (n : ℝ) / 4) * ∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖ := by
    have hrhs : (α ^ (((n + 1 : ℕ) : ℝ) * (n : ℝ) / 4) *
        ∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖) ^ 2 =
        α ^ ((n + 1) * n / 2) * (∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖) ^ 2 := by
      have hcast := cast_sum_fin_val_div_two (n + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcast
      rw [mul_pow, ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hαpos.le, Nat.cast_ofNat]
      have hexp : (((n + 1 : ℕ) : ℝ) * (n : ℝ) / 4) * 2 = (((n + 1) * n / 2 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, ← hcast]
        ring
      rw [hexp, Real.rpow_natCast]
    rw [← hrhs] at hprod_sq
    exact (pow_le_pow_iff_left₀ (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg hαpos.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      two_ne_zero).1 hprod_sq
  have hdpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hstep (inv_nonneg.2 hdpos.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hdpos.ne',
    Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg hαpos.le _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _),
    ← Real.rpow_mul hαpos.le] at hr
  refine hr.trans_eq ?_
  congr 2
  field_simp [hdpos.ne']

/-- [LenstraLenstraLovasz1982], Hermite bound (`δ = 3/4`): for `b : Fin (n + 1) → E`,
`‖b 0‖ ≤ 2 ^ (n / 4) * (∏ i, ‖b* i‖) ^ (1 / (n + 1))`. -/
theorem norm_zero_le_two_rpow_mul_prod_gramSchmidt_rpow {b : Fin (n + 1) → E}
    (hb : IsReduced (3 / 4) b) :
    ‖b 0‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) *
      (∏ i : Fin (n + 1), ‖gramSchmidt ℝ b i‖) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  simpa [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] using
    norm_zero_le_rpow_mul_prod_gramSchmidt_rpow hb (by norm_num)

end Prop16

/-! ### `SVP` and `HSVP` bridges for `IsReduced`, `lll`, and `lllWith` -/

section SVPandHSVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General `δ ∈ (1/4, 1]` version of `SVP.isSolution_of_isReduced`: the first vector of a
`δ`-reduced family `b : Fin (n + 1) → E` with `b 0 ≠ 0` solves `SVP_{(√(4/(4δ-1)))ⁿ}`. -/
theorem svp_isSolution_of_isReduced {n : ℕ} {δ : ℝ} {b : Fin (n + 1) → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (hb0 : b 0 ≠ 0) :
    SVP.IsSolution (Real.sqrt (4 / (4 * δ - 1)) ^ n) (Submodule.span ℤ (Set.range b)) (b 0) := by
  have hαpos : 0 < 4 / (4 * δ - 1) := div_pos (by norm_num) (by linarith)
  have hmem : b 0 ∈ Submodule.span ℤ (Set.range b) := Submodule.subset_span ⟨0, rfl⟩
  have hL : Submodule.span ℤ (Set.range b) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨b 0, hmem, hb0⟩
  have hpos : 0 < Real.sqrt (4 / (4 * δ - 1)) ^ n := pow_pos (Real.sqrt_pos.2 hαpos) n
  refine ⟨hmem, hb0, (div_le_iff₀' hpos).1 <| (le_minimum_iff hL).2 fun x hx hx0 => ?_⟩
  rw [div_le_iff₀' hpos]
  have hsq := hb.norm_sq_le hδ hδ1 hx hx0
  have hrhs : (Real.sqrt (4 / (4 * δ - 1)) ^ n * ‖x‖) ^ 2 =
      (4 / (4 * δ - 1)) ^ n * ‖x‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hαpos.le]
  rw [← hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hpos.le (norm_nonneg _)) two_ne_zero).1 hsq

/-- `lllWith δ` solves `SVP_{(√(4/(4δ-1)))ⁿ}` on the lattice spanned by `realRows B` for every
`1/4 < δ < 1` and `n + 1` linearly independent integer rows. -/
theorem svp_isSolution_lllWith {m n : ℕ} {δ : ℚ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (B : Vector (Vector ℤ m) (n + 1)) (hB : LinearIndependent ℝ (realRows B)) :
    SVP.IsSolution (Real.sqrt (4 / (4 * (δ : ℝ) - 1)) ^ n)
      (Submodule.span ℤ (Set.range (realRows B))) (realRows (lllWith δ B) 0) := by
  obtain ⟨hred, hli⟩ := isReduced_lllWith (by linarith) hδ1 B hB
  have hspan : Submodule.span ℤ (Set.range (realRows (lllWith δ B))) =
      Submodule.span ℤ (Set.range (realRows B)) := by
    rw [span_realRows, span_realRows, span_lllWith]
  rw [← hspan]
  exact svp_isSolution_of_isReduced hred (by simpa using Rat.cast_lt (K := ℝ).2 hδ)
    (by exact_mod_cast hδ1.le) (hli.ne_zero 0)

/-- `lll` (`δ = 3/4`) solves `SVP_{(√2)ⁿ}` on the lattice spanned by `realRows B` for any `n + 1`
linearly independent integer rows ([LenstraLenstraLovasz1982], Proposition (1.11)). -/
theorem svp_isSolution_lll {m n : ℕ} (B : Vector (Vector ℤ m) (n + 1))
    (hB : LinearIndependent ℝ (realRows B)) :
    SVP.IsSolution (Real.sqrt 2 ^ n)
      (Submodule.span ℤ (Set.range (realRows B))) (realRows (lll B) 0) := by
  have h := svp_isSolution_lllWith (δ := 3 / 4) (by norm_num) (by norm_num) B hB
  rw [← lll_eq_lllWith, show (4 : ℝ) / (4 * ((3 / 4 : ℚ) : ℝ) - 1) = 2 by norm_num] at h
  exact h

/-- The first vector of a full-rank `δ`-reduced basis `b` in `EuclideanSpace ℝ (Fin (n + 1))`
(for any `1 / 4 < δ`) solves Hermite `HSVP_{(4/(4δ-1))^{n/4}}` ([LenstraLenstraLovasz1982],
Proposition (1.6); customarily also (1.9)). -/
theorem hsvp_isSolution_of_isReduced {n : ℕ} {δ : ℝ}
    {b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hli : LinearIndependent ℝ b) :
    HSVP.IsSolution ((4 / (4 * δ - 1)) ^ ((n : ℝ) / 4))
      (Submodule.span ℤ (Set.range b)) (b 0) := by
  refine ⟨Submodule.subset_span ⟨0, rfl⟩, hli.ne_zero 0, ?_⟩
  rw [Fintype.card_fin, covolume_span_eq_prod_gramSchmidt hli]
  exact norm_zero_le_rpow_mul_prod_gramSchmidt_rpow hb hδ

/-- `lllWith δ` solves `HSVP_{(4/(4δ-1))^{n/4}}` on any full-rank square integer basis `B` of
dimension `n + 1`. -/
theorem hsvp_isSolution_lllWith {n : ℕ} {δ : ℚ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (B : Vector (Vector ℤ (n + 1)) (n + 1)) (hB : LinearIndependent ℝ (realRows B)) :
    HSVP.IsSolution ((4 / (4 * (δ : ℝ) - 1)) ^ ((n : ℝ) / 4))
      (Submodule.span ℤ (Set.range (realRows B))) (realRows (lllWith δ B) 0) := by
  obtain ⟨hred, hli⟩ := isReduced_lllWith (by linarith) hδ1 B hB
  have hspan : Submodule.span ℤ (Set.range (realRows (lllWith δ B))) =
      Submodule.span ℤ (Set.range (realRows B)) := by
    rw [span_realRows, span_realRows, span_lllWith]
  rw [← hspan]
  exact hsvp_isSolution_of_isReduced hred (by simpa using Rat.cast_lt (K := ℝ).2 hδ) hli

/-- `lll` (`δ = 3/4`) solves Hermite `HSVP_{2^{n/4}}` on any full-rank square integer basis `B` of
dimension `n + 1` ([LenstraLenstraLovasz1982], Proposition (1.6); customarily also (1.9)). -/
theorem hsvp_isSolution_lll {n : ℕ} (B : Vector (Vector ℤ (n + 1)) (n + 1))
    (hB : LinearIndependent ℝ (realRows B)) :
    HSVP.IsSolution ((2 : ℝ) ^ ((n : ℝ) / 4))
      (Submodule.span ℤ (Set.range (realRows B))) (realRows (lll B) 0) := by
  have h := hsvp_isSolution_lllWith (δ := 3 / 4) (by norm_num) (by norm_num) B hB
  rw [← lll_eq_lllWith, show (4 : ℝ) / (4 * ((3 / 4 : ℚ) : ℝ) - 1) = 2 by norm_num] at h
  exact h

end SVPandHSVP

/-! ### Successive minima, `SMP`, and `SIVP` bounds (customarily Proposition (1.12)) -/

section Prop112

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `j ≤ i` in a `δ`-reduced family (`1/4 < δ ≤ 1`),
`‖b j‖ ^ 2 ≤ (4 / (4δ - 1)) ^ i * ‖b* i‖ ^ 2`. -/
theorem norm_sq_le_pow_mul_gramSchmidt_of_le {n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) {j i : Fin n} (hji : j ≤ i) :
    ‖b j‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  set α : ℝ := 4 / (4 * δ - 1)
  have hα0 : 0 ≤ α := (div_pos (by norm_num) (by linarith)).le
  have hk : j.val + (i.val - j.val) < n := (Nat.add_sub_of_le hji).symm ▸ i.isLt
  have hchain := hb.norm_sq_gramSchmidt_chain hδ j (i.val - j.val) hk
  have hidx : (⟨j.val + (i.val - j.val), hk⟩ : Fin n) = i := Fin.ext (Nat.add_sub_of_le hji)
  rw [hidx] at hchain
  calc
    ‖b j‖ ^ 2 ≤ α ^ (j : ℕ) * ‖gramSchmidt ℝ b j‖ ^ 2 :=
      norm_sq_le_pow_mul_gramSchmidt hb hδ hδ1 j
    _ ≤ α ^ (j : ℕ) * (α ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hchain (pow_nonneg hα0 _)
    _ = α ^ (i : ℕ) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hji]

/-- [LenstraLenstraLovasz1982] (customarily Proposition (1.12), pending primary source inspection
in `manual/sources.md`; vector form, general `δ ∈ (1/4, 1]`): given `k` `ℝ`-linearly independent
vectors `x : Fin k → E` in `span ℤ (range b)` and any `j : Fin n` with `j.val < k`, some `x t`
satisfies `‖b j‖ ^ 2 ≤ (4 / (4δ - 1)) ^ (n - 1) * ‖x t‖ ^ 2`. -/
theorem norm_sq_le_pow_mul_of_linearIndependent {n k : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    {x : Fin k → E} (hx_li : LinearIndependent ℝ x)
    (hx_mem : ∀ t, x t ∈ Submodule.span ℤ (Set.range b)) {j : Fin n} (hjk : j.val < k) :
    ∃ t : Fin k, ‖b j‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (n - 1) * ‖x t‖ ^ 2 := by
  classical
  have hα1 : 1 ≤ 4 / (4 * δ - 1) := by
    have := alpha_ge_four_thirds hδ hδ1
    linarith
  have hcoeff : ∀ t : Fin k, ∃ c : Fin n → ℤ, x t = ∑ l : Fin n, c l • b l := fun t =>
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hx_mem t)
    ⟨c, hc.symm⟩
  choose c hc using hcoeff
  have hne_finset (t : Fin k) : (Finset.univ.filter fun l : Fin n => c t l ≠ 0).Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun hemp =>
      hx_li.ne_zero t <| (hc t).trans <| Finset.sum_eq_zero fun l _ => by
        simp [not_not.1 (Finset.filter_eq_empty_iff.1 hemp (Finset.mem_univ l))]
  let m : Fin k → Fin n := fun t =>
    (Finset.univ.filter fun l : Fin n => c t l ≠ 0).max' (hne_finset t)
  have hm_ne (t : Fin k) : c t (m t) ≠ 0 :=
    (Finset.mem_filter.1 (Finset.max'_mem _ (hne_finset t))).2
  have hm_top (t : Fin k) : ∀ l : Fin n, m t < l → c t l = 0 := fun l hl => by
    by_contra hcl
    exact hl.not_ge (Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hcl⟩))
  have hex : ∃ t : Fin k, j ≤ m t := by
    by_contra hall
    push Not at hall
    have hsub : Submodule.span ℝ (Set.range x) ≤
        Submodule.span ℝ (b '' (Finset.Iio j : Set (Fin n))) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [hc t]
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hcl : c t l = 0
      · simp [hcl]
      · have hlm : l ≤ m t := Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hcl⟩)
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨l, Finset.mem_Iio.2 (lt_of_le_of_lt hlm (hall t)), rfl⟩)
    have hfin_pre : FiniteDimensional ℝ (Submodule.span ℝ (b '' (Finset.Iio j : Set (Fin n)))) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.Iio j).finite_toSet.image b)
    have hdim_le : finrank ℝ (Submodule.span ℝ (b '' (Finset.Iio j : Set (Fin n)))) ≤ j.val := by
      calc
        finrank ℝ (Submodule.span ℝ (b '' (Finset.Iio j : Set (Fin n))))
            ≤ ((Finset.Iio j).image b).card := by
              simpa [Set.toFinset_image, Finset.toFinset_coe] using
                finrank_span_le_card (R := ℝ) (b '' (Finset.Iio j : Set (Fin n)))
        _ ≤ (Finset.Iio j).card := Finset.card_image_le
        _ = j.val := Fin.card_Iio j
    have hdim_x : finrank ℝ (Submodule.span ℝ (Set.range x)) = k := by
      rw [finrank_span_eq_card hx_li, Fintype.card_fin]
    have hmono := Submodule.finrank_mono hsub
    omega
  obtain ⟨t, ht⟩ := hex
  have hgs_le : ‖gramSchmidt ℝ b (m t)‖ ≤ ‖x t‖ := by
    rw [hc t]
    exact norm_gramSchmidt_le_norm_sum_zsmul (𝕜 := ℝ) b (c t) (hm_ne t) (hm_top t)
  refine ⟨t, ?_⟩
  have hmt_le : (m t : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt (m t).isLt
  calc
    ‖b j‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (m t : ℕ) * ‖gramSchmidt ℝ b (m t)‖ ^ 2 :=
      norm_sq_le_pow_mul_gramSchmidt_of_le hb hδ hδ1 ht
    _ ≤ (4 / (4 * δ - 1)) ^ (n - 1) * ‖x t‖ ^ 2 := by gcongr

/-- [LenstraLenstraLovasz1982] (customarily Proposition (1.12), pending primary source inspection
in `manual/sources.md`; general `δ ∈ (1/4, 1]`): for a full-rank `δ`-reduced basis `b : Fin n → E`,
every vector satisfies `‖b j‖ ≤ (√(4/(4δ-1))) ^ (n - 1) * λ_{j+1}(span ℤ (range b))`. -/
theorem norm_le_rpow_mul_successiveMinimum [FiniteDimensional ℝ E] {n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (hli : LinearIndependent ℝ b)
    [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] (j : Fin n) :
    ‖b j‖ ≤ Real.sqrt (4 / (4 * δ - 1)) ^ (n - 1) *
      successiveMinimum (Submodule.span ℤ (Set.range b)) (j.val + 1) := by
  let L := Submodule.span ℤ (Set.range b)
  have hrank : finrank ℝ E = n := (ZLattice.rank ℝ L).symm.trans (finrank_span_int hli)
  obtain ⟨x, hx_li, hx_mem, hx_norm⟩ :=
    exists_linearIndependent_norm_le_successiveMinimum L (k := j.val + 1) (hrank ▸ j.isLt)
  obtain ⟨t, ht⟩ :=
    norm_sq_le_pow_mul_of_linearIndependent hb hδ hδ1 hx_li hx_mem (Nat.lt_succ_self _)
  set α : ℝ := 4 / (4 * δ - 1)
  have hαpos : 0 < α := div_pos (by norm_num) (by linarith)
  set C : ℝ := Real.sqrt α ^ (n - 1)
  have hCpos : 0 < C := pow_pos (Real.sqrt_pos.2 hαpos) _
  have hCsq : (C * ‖x t‖) ^ 2 = α ^ (n - 1) * ‖x t‖ ^ 2 := by
    rw [mul_pow, show C ^ 2 = α ^ (n - 1) from by
      rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt hαpos.le]]
  rw [← hCsq] at ht
  have hnorm : ‖b j‖ ≤ C * ‖x t‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hCpos.le (norm_nonneg _)) two_ne_zero).1 ht
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hx_norm t) hCpos.le)

/-- [LenstraLenstraLovasz1982] (customarily Proposition (1.12), pending primary source inspection
in `manual/sources.md`; `δ = 3/4`): every vector `b j` of a full-rank `3/4`-reduced basis
`b : Fin n → E` satisfies `‖b j‖ ≤ (√2) ^ (n - 1) * λ_{j+1}(span ℤ (range b))`. -/
theorem norm_le_sqrt_two_pow_mul_successiveMinimum [FiniteDimensional ℝ E] {n : ℕ} {b : Fin n → E}
    (hb : IsReduced (3 / 4) b) (hli : LinearIndependent ℝ b)
    [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] (j : Fin n) :
    ‖b j‖ ≤ Real.sqrt 2 ^ (n - 1) *
      successiveMinimum (Submodule.span ℤ (Set.range b)) (j.val + 1) := by
  have h := norm_le_rpow_mul_successiveMinimum hb (by norm_num) (by norm_num) hli j
  rw [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h
  exact h

/-- A full-rank `δ`-reduced basis `b : Fin n → E` (`1/4 < δ ≤ 1`) solves the successive minima
problem `SMP_{(√(4/(4δ-1))) ^ (n - 1)}` on `span ℤ (range b)`. -/
theorem smp_isSolution_of_isReduced [FiniteDimensional ℝ E] {n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (hli : LinearIndependent ℝ b)
    [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] :
    SMP.IsSolution (Real.sqrt (4 / (4 * δ - 1)) ^ (n - 1))
      (Submodule.span ℤ (Set.range b)) (b ∘ finCongr (finrank_span_int hli)) :=
  ⟨hli.comp _ (finCongr _).injective,
   fun i => Submodule.subset_span ⟨finCongr (finrank_span_int hli) i, rfl⟩,
   fun i => by simpa [Function.comp_apply, finCongr_apply] using
     norm_le_rpow_mul_successiveMinimum hb hδ hδ1 hli (finCongr (finrank_span_int hli) i)⟩

/-- A full-rank `δ`-reduced basis `b : Fin n → E` (`1/4 < δ ≤ 1`) solves
`SIVP_{(√(4/(4δ-1))) ^ (n - 1)}` on `span ℤ (range b)`. -/
theorem sivp_isSolution_of_isReduced [FiniteDimensional ℝ E] {n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (hli : LinearIndependent ℝ b)
    [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] :
    SIVP.IsSolution (Real.sqrt (4 / (4 * δ - 1)) ^ (n - 1))
      (Submodule.span ℤ (Set.range b)) (b ∘ finCongr (finrank_span_int hli)) := by
  have hsmp := smp_isSolution_of_isReduced hb hδ hδ1 hli
  refine ⟨hsmp.linearIndependent, hsmp.mem, fun i => ?_⟩
  refine (hsmp.norm_le i).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _))
  exact successiveMinimum_mono _ i.isLt (ZLattice.rank ℝ _).le

/-- `lllWith δ` solves `SMP_{(√(4/(4δ-1))) ^ (n - 1)}` on any full-rank square integer basis `B`. -/
theorem smp_isSolution_lllWith {n : ℕ} {δ : ℚ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (B : Vector (Vector ℤ n) n) (hB : LinearIndependent ℝ (realRows B)) :
    SMP.IsSolution (Real.sqrt (4 / (4 * (δ : ℝ) - 1)) ^ (n - 1))
      (Submodule.span ℤ (Set.range (realRows B)))
      (realRows (lllWith δ B) ∘ finCongr (finrank_span_int hB)) := by
  obtain ⟨hred, hli⟩ := isReduced_lllWith (by linarith) hδ1 B hB
  have hspan : Submodule.span ℤ (Set.range (realRows (lllWith δ B))) =
      Submodule.span ℤ (Set.range (realRows B)) := by
    rw [span_realRows, span_realRows, span_lllWith]
  have : DiscreteTopology (Submodule.span ℤ (Set.range (realRows (lllWith δ B)))) :=
    ZLattice.discreteTopology_span_int hli
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range (realRows (lllWith δ B)))) :=
    isZLattice_span_int_full hli
  refine ⟨hli.comp _ (finCongr _).injective,
    fun i => hspan.le (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hi := norm_le_rpow_mul_successiveMinimum hred (by simpa using Rat.cast_lt (K := ℝ).2 hδ)
    (by exact_mod_cast hδ1.le) hli (finCongr (finrank_span_int hB) i)
  simpa [hspan, Function.comp_apply, finCongr_apply] using hi

/-- `lll` (`δ = 3/4`) solves `SMP_{(√2) ^ (n - 1)}` on any full-rank square integer basis `B`
([LenstraLenstraLovasz1982], customarily Proposition (1.12), pending primary source inspection in
`manual/sources.md`). -/
theorem smp_isSolution_lll {n : ℕ} (B : Vector (Vector ℤ n) n)
    (hB : LinearIndependent ℝ (realRows B)) :
    SMP.IsSolution (Real.sqrt 2 ^ (n - 1))
      (Submodule.span ℤ (Set.range (realRows B)))
      (realRows (lll B) ∘ finCongr (finrank_span_int hB)) := by
  have h := smp_isSolution_lllWith (δ := 3 / 4) (by norm_num) (by norm_num) B hB
  rw [← lll_eq_lllWith, show (4 : ℝ) / (4 * ((3 / 4 : ℚ) : ℝ) - 1) = 2 by norm_num] at h
  exact h

/-- `lllWith δ` solves `SIVP_{(√(4/(4δ-1))) ^ (n - 1)}` on any full-rank square integer basis `B`.
-/
theorem sivp_isSolution_lllWith {n : ℕ} {δ : ℚ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (B : Vector (Vector ℤ n) n) (hB : LinearIndependent ℝ (realRows B)) :
    SIVP.IsSolution (Real.sqrt (4 / (4 * (δ : ℝ) - 1)) ^ (n - 1))
      (Submodule.span ℤ (Set.range (realRows B)))
      (realRows (lllWith δ B) ∘ finCongr (finrank_span_int hB)) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range (realRows B))) :=
    ZLattice.discreteTopology_span_int hB
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range (realRows B))) := isZLattice_span_int_full hB
  have hsmp := smp_isSolution_lllWith hδ hδ1 B hB
  refine ⟨hsmp.linearIndependent, hsmp.mem, fun i => ?_⟩
  refine (hsmp.norm_le i).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _))
  exact successiveMinimum_mono _ i.isLt (ZLattice.rank ℝ _).le

/-- `lll` (`δ = 3/4`) solves `SIVP_{(√2) ^ (n - 1)}` on any full-rank square integer basis `B`
([LenstraLenstraLovasz1982], customarily Proposition (1.12), pending primary source inspection in
`manual/sources.md`). -/
theorem sivp_isSolution_lll {n : ℕ} (B : Vector (Vector ℤ n) n)
    (hB : LinearIndependent ℝ (realRows B)) :
    SIVP.IsSolution (Real.sqrt 2 ^ (n - 1))
      (Submodule.span ℤ (Set.range (realRows B)))
      (realRows (lll B) ∘ finCongr (finrank_span_int hB)) := by
  have h := sivp_isSolution_lllWith (δ := 3 / 4) (by norm_num) (by norm_num) B hB
  rw [← lll_eq_lllWith, show (4 : ℝ) / (4 * ((3 / 4 : ℚ) : ℝ) - 1) = 2 by norm_num] at h
  exact h

end Prop112

/-! ### Checked concrete non-vacuity examples -/

/-- Non-vacuity witness on a skewed `2 × 2` unimodular integer basis `[[3, 1], [2, 1]]`: `lll B`
simultaneously satisfies `SVP`, `HSVP`, `SMP`, `SIVP`, and the orthogonality-defect bound. -/
private example :
    let B : Vector (Vector ℤ 2) 2 := #v[#v[3, 1], #v[2, 1]]
    ∃ hB : LinearIndependent ℝ (realRows B),
      SVP.IsSolution (Real.sqrt 2 ^ 1) (Submodule.span ℤ (Set.range (realRows B)))
        (realRows (lll B) 0) ∧
      HSVP.IsSolution ((2 : ℝ) ^ ((1 : ℝ) / 4)) (Submodule.span ℤ (Set.range (realRows B)))
        (realRows (lll B) 0) ∧
      SMP.IsSolution (Real.sqrt 2 ^ 1) (Submodule.span ℤ (Set.range (realRows B)))
        (realRows (lll B) ∘ finCongr (finrank_span_int hB)) ∧
      SIVP.IsSolution (Real.sqrt 2 ^ 1) (Submodule.span ℤ (Set.range (realRows B)))
        (realRows (lll B) ∘ finCongr (finrank_span_int hB)) ∧
      ∏ i : Fin 2, ‖realRows (lll B) i‖ ≤
        (2 : ℝ) ^ ((2 : ℝ) * ((2 : ℝ) - 1) / 4) *
          covolume (Submodule.span ℤ (Set.range (realRows (lll B)))) := by
  intro B
  have hB : LinearIndependent ℝ (realRows B) := by
    rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
    simp [B, dotProduct, Fin.sum_univ_two]
  obtain ⟨hred, hli⟩ := isReduced_lll B hB
  exact ⟨hB, svp_isSolution_lll B hB, by simpa using hsvp_isSolution_lll B hB,
    smp_isSolution_lll B hB, sivp_isSolution_lll B hB,
    prod_norm_le_two_rpow_mul_covolume hred hli⟩

/-- Non-vacuity witness on a non-square `2 × 3` rank-2 integer basis `[[2, 1, 0], [3, 2, 1]]`
exercising `svp_isSolution_lll` and `norm_sq_le_pow_mul_of_linearIndependent` when `n < m`. -/
private example :
    let B : Vector (Vector ℤ 3) 2 := #v[#v[2, 1, 0], #v[3, 2, 1]]
    ∃ _hB : LinearIndependent ℝ (realRows B),
      SVP.IsSolution (Real.sqrt 2 ^ 1) (Submodule.span ℤ (Set.range (realRows B)))
        (realRows (lll B) 0) ∧
      ∏ i : Fin 2, ‖realRows (lll B) i‖ ≤
        (2 : ℝ) ^ ((2 : ℝ) * ((2 : ℝ) - 1) / 4) *
          ∏ i : Fin 2, ‖gramSchmidt ℝ (realRows (lll B)) i‖ := by
  intro B
  have hB : LinearIndependent ℝ (realRows B) := by
    rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
    simp [B, dotProduct, Fin.sum_univ_three]
  obtain ⟨hred, -⟩ := isReduced_lll B hB
  refine ⟨hB, svp_isSolution_lll B hB, ?_⟩
  have h := prod_norm_le_rpow_mul_prod_gramSchmidt hred (by norm_num) (by norm_num)
  rw [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h
  exact h

end Cslib.Crypto.LLL
