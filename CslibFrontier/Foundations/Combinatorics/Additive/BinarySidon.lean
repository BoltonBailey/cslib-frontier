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
import Mathlib.Tactic.NormNum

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
  suffices (fun y ↦ bitEquiv.symm (equivBits ht (T (f y)) i)) =
      ∑ j : Fin t, b.repr (T (b j)) i • (fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) by
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf j)
  funext y
  rw [binaryField_coord_eq_repr, Finset.sum_apply]
  conv_lhs => rw [← b.sum_repr (f y)]
  rw [map_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul, binaryField_coord_eq_repr, b]
  exact mul_comm _ _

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
  suffices (fun y ↦ bitEquiv.symm (equivBits ht (f y * g y) i)) =
      ∑ j : Fin t, ∑ l : Fin t, b.repr (b j * b l) i •
        ((fun y ↦ bitEquiv.symm (equivBits ht (f y) j)) *
          (fun y ↦ bitEquiv.symm (equivBits ht (g y) l))) by
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (mul_mem_lowDegree (hf j) (hg l))
  funext y
  rw [binaryField_coord_eq_repr, Finset.sum_apply]
  conv_lhs => rw [← b.sum_repr (f y), ← b.sum_repr (g y)]
  rw [Finset.sum_mul, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, map_sum, sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [smul_mul_smul_comm, map_smul, smul_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    binaryField_coord_eq_repr, b]
  exact mul_comm _ _

/-- For any exponent `d : ℕ`, the monomial map `y ↦ φ(φ⁻¹(y) ^ d)` has coordinatewise multilinear
degree at most `d.bitIndices.length`. -/
private theorem pow_mem_lowDegree_weight {t : ℕ} (ht : t ≠ 0) (d : ℕ) :
    ∀ i : Fin t,
      (fun y : BitString t ↦ bitEquiv.symm (equivBits ht (((equivBits ht).symm y) ^ d) i)) ∈
        lowDegree (ZMod 2) (Fin t) d.bitIndices.length := by
  let frob : BinaryField t →ₗ[ZMod 2] BinaryField t :=
    { toFun := (· ^ 2)
      map_add' := fun a b ↦ by
        linear_combination (a * b) * (CharTwo.two_eq_zero (R := BinaryField t))
      map_smul' := fun c a ↦ by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;> simp }
  have hid : ∀ j : Fin t,
      (fun y : BitString t ↦ bitEquiv.symm (equivBits ht ((equivBits ht).symm y) j)) ∈
        lowDegree (ZMod 2) (Fin t) 1 := fun j ↦ by
    simpa only [AddEquiv.apply_symm_apply, bitEquiv_symm_apply] using
      bitVal_mem_lowDegree (R := ZMod 2) j
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact fun _ ↦ by simpa using const_mem_lowDegree (R := ZMod 2) 0 _
    · have hsq : ∀ i : Fin t,
          (fun y : BitString t ↦
            bitEquiv.symm (equivBits ht ((((equivBits ht).symm y) ^ (d / 2)) ^ 2) i)) ∈
            lowDegree (ZMod 2) (Fin t) (d / 2).bitIndices.length := fun i ↦
        linear_comp_mem_lowDegree (ih (d / 2) (Nat.div_lt_self hd_pos (by norm_num))) frob i
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · have hd_eq : d = 2 * (d / 2) := by omega
        intro i
        rw [hd_eq, Nat.bitIndices_two_mul, List.length_map]
        simpa only [mul_comm 2, pow_mul] using hsq i
      · have hd_eq : d = 2 * (d / 2) + 1 := by omega
        intro i
        rw [hd_eq, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        simpa only [pow_add, pow_one, mul_comm 2, pow_mul] using mul_field_mem_lowDegree hsq hid i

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
  have hfun : (fun y ↦ bitEquiv.symm (q y i)) =
      ∑ k ∈ p.support,
        fun y ↦ bitEquiv.symm (equivBits ht (p.coeff k * ((equivBits ht).symm y) ^ k) i) := by
    funext y
    simp only [q, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum, Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun k hk ↦ lowDegree_mono (hp k hk) ?_
  simpa only [zero_add] using mul_field_mem_lowDegree
    (fun _ ↦ const_mem_lowDegree (R := ZMod 2) 0 _) (pow_mem_lowDegree_weight ht k) i

/-- Monomial specialization: `φ(x ^ d)` over `𝔽₂^t` has coordinatewise multilinear degree at
most `d.bitIndices.length`. -/
theorem binaryField_monomial_lowDegree_of_hammingWeight {t d : ℕ} (ht : t ≠ 0) :
    ∃ q : BitString t → BitString t,
      (∀ i : Fin t, (fun y ↦ bitEquiv.symm (q y i)) ∈
        lowDegree (ZMod 2) (Fin t) d.bitIndices.length) ∧
      ∀ x : BinaryField t, equivBits ht (x ^ d) = q (equivBits ht x) := by
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    binaryField_poly_lowDegree_of_hammingWeight ht (Polynomial.X ^ d) fun k hk ↦ by
      rw [Polynomial.support_X_pow] at hk
      rw [Finset.mem_singleton.mp hk]


/-- A binary Sidon set `S ⊆ 𝔽₂ⁿ` contains no sumset `A + B` with `|A| ≥ 2` and `|B| ≥ 3`. -/
theorem binarySidon_no_sumset {n : ℕ} {S : Set (BitString n)} (hS : IsBinarySidon S)
    {A B : Finset (BitString n)} (hA : 2 ≤ A.card) (hB : 3 ≤ B.card) :
    ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) := by
  intro hsub
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨b₂, hb₂_er, b₃, hb₃_er, hb23⟩ := Finset.one_lt_card.mp
    (show 1 < (B.erase b₁).card by rw [Finset.card_erase_of_mem hb₁]; omega)
  have ⟨b', hb', hb1_ne, hdiff⟩ : ∃ b' ∈ B, b₁ ≠ b' ∧ a₁ + a₂ ≠ b₁ + b' := by
    by_cases h : a₁ + a₂ = b₁ + b₂
    · exact ⟨b₃, mem_of_mem_erase hb₃_er, (ne_of_mem_erase hb₃_er).symm,
        fun h' ↦ hb23 (add_left_cancel (h.symm.trans h'))⟩
    · exact ⟨b₂, mem_of_mem_erase hb₂_er, (ne_of_mem_erase hb₂_er).symm, h⟩
  have hxor (x y z : BitString n) : (x + y) + (x + z) = y + z := by
    rw [show (x + y) + (x + z) = (x + x) + (y + z) by abel, BitString.add_self, zero_add]
  refine hS _ (hsub a₁ ha₁ b₁ hb₁) _ (hsub a₁ ha₁ b' hb') _ (hsub a₂ ha₂ b₁ hb₁)
    _ (hsub a₂ ha₂ b' hb') (fun h ↦ hb1_ne (add_left_cancel h))
    (fun h ↦ hb1_ne (add_left_cancel h)) (fun heq ↦ ?_) (by rw [hxor, hxor])
  rcases heq ▸ Set.mem_insert (a₁ + b₁) {a₁ + b'} with h_l | h_r
  · exact ha_ne (add_right_cancel h_l)
  · exact hdiff <| by
      have h_add := congrArg (· + (a₂ + b₁)) h_r
      rw [hxor a₂ b' b₁, add_comm a₁ b₁, add_comm a₂ b₁, hxor b₁ a₁ a₂, add_comm b' b₁] at h_add
      exact h_add


end Cslib
