/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Sidon Sets and Binary Hamming-Weight Polynomial Degree Bounds

This module defines binary Sidon sets in `𝔽₂ⁿ`, proves that binary Sidon sets avoid every
sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3`, and proves that univariate polynomials over
`BinaryField t` whose supported exponents have binary Hamming weight at most `w` induce
coordinatewise degree-`≤ w` multilinear maps over `𝔽₂^t`.

## Main definitions

* `Cslib.IsBinarySidon`: binary Sidon set predicate on
  `Set (BitString n)`.

## Main results

* `Cslib.binaryField_poly_lowDegree_of_hammingWeight`:
  univariate polynomials over `𝔽_{2^t}` with exponent binary weights (`Nat.bitIndices.length`)
  `≤ w` have coordinatewise multilinear degree `≤ w` over `𝔽₂`.
* `binaryField_monomial_lowDegree_of_hammingWeight`: monomial specialization `x ↦ x ^ d`.
* `Cslib.binarySidon_no_sumset`: no binary Sidon set
  contains a sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3`.
-/

public section

namespace Cslib

open Cslib Cslib.BitString Cslib.BinaryField Finset Polynomial Module
open scoped BigOperators

/-- A subset `S ⊆ 𝔽₂ⁿ` is a binary Sidon set if no two distinct unordered pairs of distinct
elements have the same bitwise XOR sum. -/
@[expose] def IsBinarySidon {n : ℕ} (S : Set (BitString n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → c ≠ d → ({a, b} : Set (BitString n)) ≠ {c, d} → a + b ≠ c + d

/-- Basis-coordinate identity for `BinaryField.equivBits`. -/
private theorem binaryField_coord_eq_repr {t : ℕ} (ht : t ≠ 0) (z : BinaryField t) (j : Fin t) :
    bitEquiv.symm (equivBits ht z j) = (BinaryField.basis ht).repr z j := by
  rw [BinaryField.equivBits_apply, bitEquiv.symm_apply_apply]

/-- Applying a `ZMod 2`-linear map to a tuple of degree-`≤ w` Boolean functions produces
degree-`≤ w` coordinates. -/
private theorem linear_comp_mem_lowDegree {m t w : ℕ}
    {f : BitString m → BinaryField t} {ht : t ≠ 0}
    (hf : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (f y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w)
    (T : BinaryField t →ₗ[ZMod 2] BinaryField t) (i : Fin t) :
    (fun y ↦ bitEquiv.symm (equivBits ht (T (f y)) i)) ∈ lowDegree (ZMod 2) (Fin m) w := by
  let b := BinaryField.basis ht
  have hT_expand (y : BitString m) :
      bitEquiv.symm (equivBits ht (T (f y)) i) =
      ∑ j : Fin t, b.repr (T (b j)) i * bitEquiv.symm (equivBits ht (f y) j) := by
    rw [binaryField_coord_eq_repr]
    have hfy : f y = ∑ j : Fin t, b.repr (f y) j • b j := (b.sum_repr (f y)).symm
    conv_lhs => rw [hfy]
    rw [map_sum, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, binaryField_coord_eq_repr, mul_comm]
  have hfun : (fun y ↦ bitEquiv.symm (equivBits ht (T (f y)) i)) =
      ∑ j : Fin t, b.repr (T (b j)) i • (fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) := by
    funext y
    rw [hT_expand y, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf j)

/-- Pointwise field product of two `BinaryField t`-valued maps of degrees `≤ w₁` and `≤ w₂` has
coordinatewise multilinear degree `≤ w₁ + w₂`. -/
private theorem mul_field_mem_lowDegree {m t w₁ w₂ : ℕ} {ht : t ≠ 0}
    {f g : BitString m → BinaryField t}
    (hf : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (f y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w₁)
    (hg : ∀ i : Fin t, (fun y ↦ bitEquiv.symm (equivBits ht (g y) i)) ∈
      lowDegree (ZMod 2) (Fin m) w₂)
    (i : Fin t) :
    (fun y ↦ bitEquiv.symm (equivBits ht (f y * g y) i)) ∈
      lowDegree (ZMod 2) (Fin m) (w₁ + w₂) := by
  let b := BinaryField.basis ht
  have hexpand (y : BitString m) :
      bitEquiv.symm (equivBits ht (f y * g y) i) =
      ∑ j : Fin t, ∑ l : Fin t,
        b.repr (b j * b l) i *
          (bitEquiv.symm (equivBits ht (f y) j) * bitEquiv.symm (equivBits ht (g y) l)) := by
    rw [binaryField_coord_eq_repr]
    have hfy : f y = ∑ j : Fin t, b.repr (f y) j • b j := (b.sum_repr (f y)).symm
    have hgy : g y = ∑ l : Fin t, b.repr (g y) l • b l := (b.sum_repr (g y)).symm
    conv_lhs => rw [hfy, hgy]
    rw [Finset.sum_mul, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul,
      binaryField_coord_eq_repr, binaryField_coord_eq_repr, mul_comm]
  have hfun : (fun y ↦ bitEquiv.symm (equivBits ht (f y * g y) i)) =
      ∑ j : Fin t, ∑ l : Fin t,
        b.repr (b j * b l) i •
          ((fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) *
            (fun y ↦ bitEquiv.symm (equivBits ht (g y) l))) := by
    funext y
    rw [hexpand y, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ by simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (mul_mem_lowDegree (hf j) (hg l))

/-- For any exponent `d : ℕ`, the monomial map `y ↦ φ(φ⁻¹(y) ^ d)` has coordinatewise multilinear
degree at most `d.bitIndices.length`. -/
private theorem pow_mem_lowDegree_weight {t : ℕ} (ht : t ≠ 0) (d : ℕ) :
    ∀ i : Fin t,
      (fun y : BitString t ↦ bitEquiv.symm (equivBits ht (((equivBits ht).symm y) ^ d) i)) ∈
        lowDegree (ZMod 2) (Fin t) d.bitIndices.length := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · intro i
      simp only [pow_zero, Nat.bitIndices_zero, List.length_nil]
      exact const_mem_lowDegree (R := ZMod 2) 0 _
    · -- Frobenius squaring `z ↦ z ^ 2` is `ZMod 2`-linear in `BinaryField t`.
      let frob : BinaryField t →ₗ[ZMod 2] BinaryField t :=
        { toFun := fun z ↦ z ^ 2
          map_add' := fun a b ↦ by
            have h2 : (2 : BinaryField t) = 0 := CharTwo.two_eq_zero
            linear_combination (a * b) * h2
          map_smul' := fun c a ↦ by
            fin_cases c
            · change ((0 : ZMod 2) • a) ^ 2 = (0 : ZMod 2) • a ^ 2
              simp
            · change ((1 : ZMod 2) • a) ^ 2 = (1 : ZMod 2) • a ^ 2
              simp }
      have hhalf_lt : d / 2 < d := Nat.div_lt_self hd_pos (by norm_num)
      have hih := ih (d / 2) hhalf_lt
      have hsq : ∀ i : Fin t,
          (fun y : BitString t ↦
            bitEquiv.symm (equivBits ht ((((equivBits ht).symm y) ^ (d / 2)) ^ 2) i)) ∈
            lowDegree (ZMod 2) (Fin t) (d / 2).bitIndices.length :=
        fun i ↦ linear_comp_mem_lowDegree hih frob i
      have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
      rcases hmod with h0 | h1
      · have hd_eq : d = 2 * (d / 2) := by omega
        have hw : d.bitIndices.length = (d / 2).bitIndices.length := by
          conv_lhs => rw [hd_eq]
          rw [Nat.bitIndices_two_mul, List.length_map]
        intro i
        rw [hw]
        have hpow (y : BitString t) : ((equivBits ht).symm y) ^ d =
            (((equivBits ht).symm y) ^ (d / 2)) ^ 2 := by
          conv_lhs => rw [hd_eq, mul_comm, pow_mul]
        simpa only [hpow] using hsq i
      · have hd_eq : d = 2 * (d / 2) + 1 := by omega
        have hw : d.bitIndices.length = (d / 2).bitIndices.length + 1 := by
          conv_lhs => rw [hd_eq]
          rw [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        have hid : ∀ j : Fin t,
            (fun y : BitString t ↦ bitEquiv.symm (equivBits ht ((equivBits ht).symm y) j)) ∈
              lowDegree (ZMod 2) (Fin t) 1 := by
          intro j
          have hfun : (fun y : BitString t ↦
                bitEquiv.symm (equivBits ht ((equivBits ht).symm y) j)) =
              fun y ↦ bitVal (ZMod 2) (y j) := by
            funext y
            rw [AddEquiv.apply_symm_apply, bitEquiv_symm_apply]
          rw [hfun]
          exact bitVal_mem_lowDegree j
        intro i
        rw [hw]
        have hpow (y : BitString t) : ((equivBits ht).symm y) ^ d =
            (((equivBits ht).symm y) ^ (d / 2)) ^ 2 * ((equivBits ht).symm y) := by
          conv_lhs => rw [hd_eq, pow_succ, mul_comm 2 (d / 2), pow_mul]
        simpa only [hpow] using mul_field_mem_lowDegree hsq hid i

/-- **Binary Hamming weight degree bound over `𝔽_{2^t}`**: if every exponent `k` in the support
of `p : Polynomial (BinaryField t)` has binary Hamming weight (`Nat.bitIndices.length`) at most
`w`, then the coordinate representation `φ(p(φ⁻¹(y)))` over `𝔽₂^t` has coordinatewise multilinear
degree at most `w`. -/
theorem binaryField_poly_lowDegree_of_hammingWeight {t w : ℕ} (ht : t ≠ 0)
    (p : Polynomial (BinaryField t))
    (hp : ∀ k ∈ p.support, k.bitIndices.length ≤ w) :
    ∃ q : BitString t → BitString t,
      (∀ i : Fin t, (fun y ↦ bitEquiv.symm (q y i)) ∈ lowDegree (ZMod 2) (Fin t) w) ∧
      ∀ x : BinaryField t, equivBits ht (p.eval x) = q (equivBits ht x) := by
  let q : BitString t → BitString t := fun y ↦ equivBits ht (p.eval ((equivBits ht).symm y))
  refine ⟨q, fun i ↦ ?_, fun x ↦ by simp [q]⟩
  have hsum (y : BitString t) :
      bitEquiv.symm (q y i) =
      ∑ k ∈ p.support,
        bitEquiv.symm (equivBits ht (p.coeff k * ((equivBits ht).symm y) ^ k) i) := by
    have heval : p.eval ((equivBits ht).symm y) =
        ∑ k ∈ p.support, p.coeff k * ((equivBits ht).symm y) ^ k := Polynomial.eval_eq_sum
    simp only [q, heval, map_sum, Finset.sum_apply, map_sum]
  have hfun : (fun y ↦ bitEquiv.symm (q y i)) =
      ∑ k ∈ p.support,
        fun y ↦ bitEquiv.symm (equivBits ht (p.coeff k * ((equivBits ht).symm y) ^ k) i) := by
    funext y; rw [hsum y, Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hmon := pow_mem_lowDegree_weight ht k
  have hconst : ∀ j : Fin t,
      (fun _ : BitString t ↦ bitEquiv.symm (equivBits ht (p.coeff k) j)) ∈
        lowDegree (ZMod 2) (Fin t) 0 := fun j ↦ const_mem_lowDegree 0 _
  have hprod := mul_field_mem_lowDegree hconst hmon i
  rw [zero_add] at hprod
  exact lowDegree_mono (hp k hk) hprod

/-- Monomial specialization: `φ(x ^ d)` over `𝔽₂^t` has coordinatewise multilinear degree at
most `d.bitIndices.length`. -/
theorem binaryField_monomial_lowDegree_of_hammingWeight {t d : ℕ} (ht : t ≠ 0) :
    ∃ q : BitString t → BitString t,
      (∀ i : Fin t, (fun y ↦ bitEquiv.symm (q y i)) ∈
        lowDegree (ZMod 2) (Fin t) d.bitIndices.length) ∧
      ∀ x : BinaryField t, equivBits ht (x ^ d) = q (equivBits ht x) := by
  have hp : ∀ k ∈ (Polynomial.X ^ d : Polynomial (BinaryField t)).support,
      k.bitIndices.length ≤ d.bitIndices.length := by
    intro k hk
    rw [Polynomial.support_X_pow] at hk
    rw [Finset.mem_singleton.mp hk]
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    binaryField_poly_lowDegree_of_hammingWeight ht (Polynomial.X ^ d) hp


/-- A binary Sidon set `S ⊆ 𝔽₂ⁿ` contains no sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3`. -/
theorem binarySidon_no_sumset {n : ℕ} {S : Set (BitString n)} (hS : IsBinarySidon S)
    {A B : Finset (BitString n)} (hA : 2 ≤ A.card) (hB : 3 ≤ B.card) :
    ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) := by
  intro hsub
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  -- Pick `b₁, b₂ ∈ B` distinct with `b₁ + b₂ ≠ a₁ + a₂`.
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hB1 : 2 ≤ (B.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
  obtain ⟨b₂, hb₂_er, b₃, hb₃_er, hb23⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.erase b₁).card)
  have hb₂ : b₂ ∈ B := Finset.mem_of_mem_erase hb₂_er
  have hb₃ : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er
  have hb12 : b₁ ≠ b₂ := (Finset.ne_of_mem_erase hb₂_er).symm
  have hb13 : b₁ ≠ b₃ := (Finset.ne_of_mem_erase hb₃_er).symm
  have hpair : ∃ b' ∈ B, b₁ ≠ b' ∧ a₁ + a₂ ≠ b₁ + b' := by
    by_cases h : a₁ + a₂ = b₁ + b₂
    · refine ⟨b₃, hb₃, hb13, ?_⟩
      intro h'
      exact hb23 (add_left_cancel (h.symm.trans h'))
    · exact ⟨b₂, hb₂, hb12, h⟩
  obtain ⟨b', hb', hb1_ne, hdiff⟩ := hpair
  have h1 : a₁ + b₁ ≠ a₁ + b' := fun h ↦ hb1_ne (add_left_cancel h)
  have h2 : a₂ + b₁ ≠ a₂ + b' := fun h ↦ hb1_ne (add_left_cancel h)
  have hneq_pair : ({a₁ + b₁, a₁ + b'} : Set (BitString n)) ≠ {a₂ + b₁, a₂ + b'} := by
    intro heq
    have hmem : a₁ + b₁ ∈ ({a₂ + b₁, a₂ + b'} : Set (BitString n)) := by
      rw [← heq]; exact Set.mem_insert _ _
    rcases hmem with h_l | h_r
    · exact ha_ne (add_right_cancel h_l)
    · apply hdiff
      have h_eq : a₁ + b₁ = a₂ + b' := h_r
      have h_add := congrArg (· + (a₂ + b₁)) h_eq
      calc a₁ + a₂ = (a₁ + b₁) + (a₂ + b₁) := by
              rw [show (a₁ + b₁) + (a₂ + b₁) = a₁ + a₂ + (b₁ + b₁) by abel,
                BitString.add_self, add_zero]
        _ = (a₂ + b') + (a₂ + b₁) := h_add
        _ = b₁ + b' := by
              rw [show (a₂ + b') + (a₂ + b₁) = (a₂ + a₂) + (b₁ + b') by abel,
                BitString.add_self, zero_add]
  have hsum_eq : (a₁ + b₁) + (a₁ + b') = (a₂ + b₁) + (a₂ + b') := by
    calc (a₁ + b₁) + (a₁ + b') = (a₁ + a₁) + (b₁ + b') := by abel
      _ = b₁ + b' := by rw [BitString.add_self, zero_add]
      _ = (a₂ + a₂) + (b₁ + b') := by rw [BitString.add_self, zero_add]
      _ = (a₂ + b₁) + (a₂ + b') := by abel
  exact hS _ (hsub a₁ ha₁ b₁ hb₁) _ (hsub a₁ ha₁ b' hb') _ (hsub a₂ ha₂ b₁ hb₁)
    _ (hsub a₂ ha₂ b' hb') h1 h2 hneq_pair hsum_eq


end Cslib
