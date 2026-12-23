/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.SBox
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Data.FinEnum
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import Mathlib.Tactic.Ring

/-!
# Differential and Linear Cryptanalysis of S-Boxes

This module formalizes the foundational tables and algebraic resistance bounds of differential
([BihamShamir1991], [Nyberg1993], locator not verified) and linear ([Matsui1993], locator not
verified) cryptanalysis for block-cipher S-boxes:

1. **Difference Distribution Table (`ddt`) and differential uniformity (`differentialUniformity`)**:
   defined over arbitrary finite additive abelian groups, with specializations to `BitString n`
   and `BitVec n` under bitwise XOR.
2. **Almost Perfect Nonlinear (APN) lower bound (`two_le_differentialUniformity_of_two_torsion`)**:
   for every function `S : G → H` between finite elementary abelian `2`-groups with `2 ≤ |G|`,
   every nonzero input difference yields even DDT entries summing to `|G|`, forcing
   `differentialUniformity S ≥ 2`. We define `IsAPN`, prove Gold's cube theorem (`isAPN_cube`) over
   every finite field of characteristic `2`, and include inline checked `BitVec 3` APN and non-APN
   boundary witnesses.
3. **Linear Approximation Table (`lat`) and Parseval energy identities**: unshifted
   Walsh–Hadamard transform `lat S a b = ∑ x, (-1)^(⟨a, x⟩ + ⟨b, S x⟩)`, exact connection to
   Matsui's linear approximation agreement count (`lat_eq_two_mul_agree_sub`), unconditional
   input-mask Parseval identity (`lat_parseval_input`), output-mask Parseval identity for
   injective S-boxes (`lat_parseval_output_of_injective`), and DDT–LAT autocorrelation duality
   (`sum_lat_sq_mul_sign_eq_ddt`).
4. **Nyberg's theorem and concrete AES S-box differential uniformity**: we prove
   `differentialUniformity (fun x : K => x⁻¹) ≤ 4` for every finite field `K` of characteristic `2`
   (`nyberg_inv_differentialUniformity_le_four`), construct the ring-level byte bridge
   `byteToGF256 : ℕ → BinaryField 8` identifying `Cslib.Crypto.AES.mul` and `Cslib.Crypto.AES.inv`
   with multiplication and inversion in `Cslib.BinaryField 8`, prove affine invariance of
   differential uniformity, and combine this with a concrete 4-solution witness at `(0x01, 0x1F)`
   to prove `differentialUniformity aesSBox = 4` and
   `bitVecDifferentialUniformity aesSBoxBitVec = 4` for the actual `Cslib.Crypto.AES.sbox`
   ([NIST2023FIPS197], Update 1, May 9, 2023, Section 5.1.1, Eqs. (5.2)-(5.4) and Table 4,
   printed pp. 13-14 / PDF pp. 21-22).

## Main definitions

* `Cslib.Crypto.BlockCipher.Cryptanalysis.ddt`: Difference Distribution Table entry.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.differentialUniformity`: maximum DDT entry over
  nonzero input differences.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.IsAPN`: Almost Perfect Nonlinear predicate
  (`differentialUniformity S = 2`).
* `Cslib.Crypto.BlockCipher.Cryptanalysis.bitVecDDT`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.bitVecDifferentialUniformity`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.IsBitVecAPN`: `BitVec` XOR specializations.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.lat`: unshifted Walsh–Hadamard Linear Approximation
  Table on `Fin n → ZMod 2`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.byteToGF256`: algebraic map from bytes `< 256` to
  `Cslib.BinaryField 8`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.aesSBox`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.aesSBoxBitVec`: the AES S-box (`Cslib.Crypto.AES.sbox`)
  on `BitString 8` and `BitVec 8`.

## Main results

* `Cslib.Crypto.BlockCipher.Cryptanalysis.two_le_differentialUniformity_of_two_torsion`:
  general APN lower bound `2 ≤ differentialUniformity S`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.isAPN_cube`: Gold cube APN theorem over arbitrary
  characteristic-`2` finite fields.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.lat_parseval_input`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.lat_parseval_output_of_injective`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.sum_lat_sq_mul_sign_eq_ddt`: LAT Parseval energy
  identities and DDT–LAT autocorrelation duality.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.nyberg_inv_differentialUniformity_le_four`: Nyberg's
  upper bound `≤ 4` for finite-field inversion in characteristic `2`.
* `Cslib.Crypto.BlockCipher.Cryptanalysis.differentialUniformity_aesSBox`,
  `Cslib.Crypto.BlockCipher.Cryptanalysis.bitVecDifferentialUniformity_aesSBoxBitVec`: exact AES
  S-box differential uniformity `= 4`.

## References

* [E. Biham and A. Shamir, *Differential Cryptanalysis of DES-like Cryptosystems*]
  [BihamShamir1991] (locator not verified).
* [M. Matsui, *Linear Cryptanalysis Method for DES Cipher*][Matsui1993] (locator not verified).
* [K. Nyberg, *Differentially Uniform Mappings for Cryptography*][Nyberg1993] (locator not
  verified).
* [NIST, *Advanced Encryption Standard (AES)*, FIPS 197][NIST2023FIPS197], Update 1 (May 9, 2023),
  Section 5.1.1 (`SUBBYTES()`, Eqs. (5.2)-(5.4) and Table 4, printed pp. 13-14 / PDF pp. 21-22).
-/

public section

namespace Cslib.Crypto.BlockCipher.Cryptanalysis

open Finset Polynomial
open Cslib.BooleanAnalysis.DicksonBent
  (zmod2Sign zmod2Sign_zero zmod2Sign_add sum_zmod2Sign_dotProduct
    boolWalshSum boolWalshSum_eq_sum_sign sum_boolWalshSum_sq)
open scoped BigOperators

/-! ### Difference Distribution Table and Differential Uniformity -/

section DDT

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [DecidableEq H]

/-- The **Difference Distribution Table (DDT)** entry `ddt S Δx Δy`: the number of inputs `x : G`
satisfying `S (x + Δx) - S x = Δy`. Over an elementary abelian `2`-group (`∀ y, y + y = 0`),
subtraction agrees with addition (XOR). -/
@[expose] def ddt (S : G → H) (Δx : G) (Δy : H) : ℕ :=
  (Finset.univ.filter fun x : G => S (x + Δx) - S x = Δy).card

/-- Every DDT entry is bounded above by the domain size `Fintype.card G`. -/
theorem ddt_le_card (S : G → H) (Δx : G) (Δy : H) : ddt S Δx Δy ≤ Fintype.card G :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

scoped grind_pattern ddt_le_card => ddt S Δx Δy

/-- At zero input difference `Δx = 0`, all inputs map to zero output difference. -/
@[simp, scoped grind =]
theorem ddt_zero_left (S : G → H) (Δy : H) :
    ddt S 0 Δy = if Δy = 0 then Fintype.card G else 0 := by
  unfold ddt
  split_ifs with h
  · subst h
    simp only [add_zero, sub_self, Finset.filter_true, Finset.card_univ]
  · have hne : ∀ x : G, ¬ (S (x + 0) - S x = Δy) := by
      intro x
      simp only [add_zero, sub_self]
      exact Ne.symm h
    simp only [hne, Finset.filter_false, Finset.card_empty]

/-- For a fixed input difference `Δx`, the DDT entries sum over all output differences `Δy` to
the domain size `Fintype.card G`. -/
@[simp, scoped grind =]
theorem sum_ddt_eq_card [Fintype H] (S : G → H) (Δx : G) :
    ∑ Δy : H, ddt S Δx Δy = Fintype.card G := by
  unfold ddt
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun x : G => S (x + Δx) - S x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ] using h.symm

/-- The **differential uniformity** of an S-box `S : G → H`: the maximum of `ddt S Δx Δy` over
all nonzero input differences `Δx ≠ 0` and all output differences `Δy`. -/
@[expose] def differentialUniformity [DecidableEq G] [Fintype H] (S : G → H) : ℕ :=
  Finset.univ.sup fun Δx : G =>
    if Δx = 0 then 0 else Finset.univ.sup fun Δy : H => ddt S Δx Δy

/-- An S-box `S : G → H` is **Almost Perfect Nonlinear (APN)** if its differential uniformity
attains the characteristic-`2` minimum `2`. -/
def IsAPN [DecidableEq G] [Fintype H] (S : G → H) : Prop :=
  differentialUniformity S = 2

/-- Specification of `IsAPN` in terms of `differentialUniformity`. -/
theorem isAPN_iff [DecidableEq G] [Fintype H] (S : G → H) :
    IsAPN S ↔ differentialUniformity S = 2 := Iff.rfl

/-- Every DDT entry at a nonzero input difference is bounded above by `differentialUniformity S`. -/
theorem ddt_le_differentialUniformity [DecidableEq G] [Fintype H] (S : G → H)
    {Δx : G} (hΔx : Δx ≠ 0) (Δy : H) :
    ddt S Δx Δy ≤ differentialUniformity S := by
  unfold differentialUniformity
  calc
    ddt S Δx Δy ≤ Finset.univ.sup (fun y : H => ddt S Δx y) :=
      Finset.le_sup (f := fun y : H => ddt S Δx y) (Finset.mem_univ Δy)
    _ = (if Δx = 0 then 0 else Finset.univ.sup fun y : H => ddt S Δx y) := by
      rw [ite_eq_right hΔx]
    _ ≤ _ :=
      Finset.le_sup (f := fun d : G => if d = 0 then 0 else Finset.univ.sup fun y : H => ddt S d y)
        (Finset.mem_univ Δx)

scoped grind_pattern ddt_le_differentialUniformity => ddt S Δx Δy, differentialUniformity S

/-- Upper-bound characterization of `differentialUniformity S`. -/
theorem differentialUniformity_le_iff [DecidableEq G] [Fintype H] (S : G → H) (k : ℕ) :
    differentialUniformity S ≤ k ↔ ∀ Δx : G, Δx ≠ 0 → ∀ Δy : H, ddt S Δx Δy ≤ k := by
  unfold differentialUniformity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h Δx hΔx Δy
    have h' := h Δx
    rw [ite_eq_right hΔx] at h'
    exact (Finset.sup_le_iff.mp h') Δy (Finset.mem_univ Δy)
  · intro h Δx
    by_cases hΔx : Δx = 0
    · rw [ite_eq_left hΔx]
      exact Nat.zero_le k
    · rw [ite_eq_right hΔx]
      exact Finset.sup_le fun Δy _ => h Δx hΔx Δy

/-- Transporting `ddt` along additive group equivalences on domain and codomain. -/
theorem ddt_congr_addEquiv {G' H' : Type*}
    [AddCommGroup G'] [Fintype G'] [AddCommGroup H'] [DecidableEq H']
    (eG : G ≃+ G') (eH : H ≃+ H') (S : G → H) (Δx : G) (Δy : H) :
    ddt (fun x' => eH (S (eG.symm x'))) (eG Δx) (eH Δy) = ddt S Δx Δy := by
  unfold ddt
  refine Finset.card_bij (fun x' _ => eG.symm x') ?_ ?_ ?_
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    have h1 : eG.symm (x' + eG Δx) = eG.symm x' + Δx := by
      rw [map_add, AddEquiv.symm_apply_apply]
    rw [h1, ← map_sub] at hx'
    exact eH.injective hx'
  · intro x₁ _ x₂ _ h
    exact eG.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨eG x, ?_, AddEquiv.symm_apply_apply eG x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_add, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← map_sub, hx]

/-- Differential uniformity is invariant under conjugation by additive group equivalences. -/
theorem differentialUniformity_congr_addEquiv {G' H' : Type*}
    [DecidableEq G] [Fintype H]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    [AddCommGroup H'] [Fintype H'] [DecidableEq H']
    (eG : G ≃+ G') (eH : H ≃+ H') (S : G → H) :
    differentialUniformity (fun x' => eH (S (eG.symm x'))) = differentialUniformity S := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro Δx' hΔx' Δy'
    have hΔx : eG.symm Δx' ≠ 0 := by
      intro h0
      apply hΔx'
      have := congrArg eG h0
      simpa only [AddEquiv.apply_symm_apply, map_zero] using this
    have hcongr := ddt_congr_addEquiv eG eH S (eG.symm Δx') (eH.symm Δy')
    simp only [AddEquiv.apply_symm_apply] at hcongr
    rw [hcongr]
    exact ddt_le_differentialUniformity S hΔx (eH.symm Δy')
  · rw [differentialUniformity_le_iff]
    intro Δx hΔx Δy
    have hΔx' : eG Δx ≠ 0 := by
      intro h0
      exact hΔx (eG.injective (h0.trans (map_zero eG).symm))
    rw [← ddt_congr_addEquiv eG eH S Δx Δy]
    exact ddt_le_differentialUniformity _ hΔx' (eH Δy)

/-- Post-composing an S-box with an invertible affine map `y ↦ L y + c` permutes output
differences by `L`. -/
theorem ddt_comp_affine_left (S : G → H) (L : H ≃+ H) (c : H) (Δx : G) (Δy : H) :
    ddt (fun x => L (S x) + c) Δx Δy = ddt S Δx (L.symm Δy) := by
  unfold ddt
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_add_right_eq_sub, ← map_sub]
  exact L.toEquiv.eq_symm_apply.symm

/-- Post-composing an S-box with an invertible affine map preserves differential uniformity. -/
theorem differentialUniformity_comp_affine_left [DecidableEq G] [Fintype H]
    (S : G → H) (L : H ≃+ H) (c : H) :
    differentialUniformity (fun x => L (S x) + c) = differentialUniformity S := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro Δx hΔx Δy
    rw [ddt_comp_affine_left]
    exact ddt_le_differentialUniformity S hΔx (L.symm Δy)
  · rw [differentialUniformity_le_iff]
    intro Δx hΔx Δy
    have h := ddt_le_differentialUniformity (fun x => L (S x) + c) hΔx (L Δy)
    rw [ddt_comp_affine_left, AddEquiv.symm_apply_apply] at h
    exact h

end DDT

/-! ### APN Lower Bound and Gold Cube APN Theorem -/

section APN

/-- Every DDT entry at a nonzero input difference between elementary abelian `2`-groups is even,
because `x ↦ x + Δx` is a fixed-point-free involution on the solution set. -/
theorem even_ddt_of_two_torsion {G H : Type*}
    [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [DecidableEq H]
    (hG2 : ∀ x : G, x + x = 0) (hH2 : ∀ y : H, y + y = 0)
    (S : G → H) {Δx : G} (hΔx : Δx ≠ 0) (Δy : H) :
    Even (ddt S Δx Δy) := by
  have hnegH : ∀ y : H, -y = y := fun y => neg_eq_of_add_eq_zero_right (hH2 y)
  refine Finset.even_card_of_involution (fun x => x + Δx) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [add_assoc, hG2 Δx, add_zero]
    have hsub : S x - S (x + Δx) = -(S (x + Δx) - S x) := (neg_sub _ _).symm
    rw [hsub, hx, hnegH]
  · intro x _
    rw [add_assoc, hG2 Δx, add_zero]
  · intro x _ h
    exact hΔx (add_left_cancel (h.trans (add_zero x).symm))

/-- **General APN lower bound**: every function `S : G → H` between finite elementary abelian
`2`-groups with `2 ≤ Fintype.card G` has `differentialUniformity S ≥ 2`
([Nyberg1993], locator not verified). -/
theorem two_le_differentialUniformity_of_two_torsion {G H : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hG2 : ∀ x : G, x + x = 0) (hH2 : ∀ y : H, y + y = 0)
    (hcard : 2 ≤ Fintype.card G) (S : G → H) :
    2 ≤ differentialUniformity S := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨Δx, hΔx⟩ := exists_ne (0 : G)
  have hsum : ∑ Δy : H, ddt S Δx Δy = Fintype.card G := sum_ddt_eq_card S Δx
  have hpos : ∃ Δy : H, 0 < ddt S Δx Δy := by
    by_contra h
    push Not at h
    have hzero : ∀ Δy : H, ddt S Δx Δy = 0 := fun Δy => Nat.eq_zero_of_le_zero (h Δy)
    have : ∑ Δy : H, ddt S Δx Δy = 0 :=
      Finset.sum_eq_zero fun Δy _ => hzero Δy
    omega
  obtain ⟨Δy, hΔy⟩ := hpos
  obtain ⟨k, hk⟩ := even_ddt_of_two_torsion hG2 hH2 S hΔx Δy
  have h2 : 2 ≤ ddt S Δx Δy := by omega
  exact h2.trans (ddt_le_differentialUniformity S hΔx Δy)

/-- Every S-box on `BitString n` with `1 ≤ n` has differential uniformity at least `2`. -/
theorem two_le_differentialUniformity_bitString {n m : ℕ} (hn : 1 ≤ n)
    (S : BitString n → BitString m) :
    2 ≤ differentialUniformity S := by
  refine two_le_differentialUniformity_of_two_torsion
    (fun x => BitString.add_self x) (fun y => BitString.add_self y) ?_ S
  rw [BitString.card]
  exact Nat.le_self_pow (by omega) 2

/-- **Gold's cube APN theorem**: for any finite field `K` of characteristic `2`, the cubic power
map `x ↦ x ^ 3` is Almost Perfect Nonlinear (`differentialUniformity = 2`)
([Nyberg1993], locator not verified). -/
theorem isAPN_cube {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] :
    IsAPN (fun x : K => x ^ 3) := by
  have h2 : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
  have hcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [isAPN_iff]
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro Δx hΔx Δy
    unfold ddt
    set T := Finset.univ.filter fun x : K => (x + Δx) ^ 3 - x ^ 3 = Δy
    rcases T.eq_empty_or_nonempty with hT | ⟨x₀, hx₀⟩
    · rw [hT, Finset.card_empty]
      exact Nat.zero_le 2
    · have hsub : T ⊆ ({x₀, x₀ + Δx} : Finset K) := by
        intro x hx
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀ hx
        have hdiff : ((x + Δx) ^ 3 - x ^ 3) - ((x₀ + Δx) ^ 3 - x₀ ^ 3) = 0 := by
          rw [hx, hx₀, sub_self]
        have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hthree : (3 : K) = 1 := by
          calc
            (3 : K) = 2 + 1 := by norm_num
            _ = 1 := by rw [htwo, zero_add]
        have hfac : Δx * (x - x₀) * ((x - x₀) + Δx) = 0 := by
          have hexp :
              ((x + Δx) ^ 3 - x ^ 3) - ((x₀ + Δx) ^ 3 - x₀ ^ 3) =
                3 * Δx * (x - x₀) * (x + x₀ + Δx) := by
            ring
          have hadd : x + x₀ = x - x₀ := (CharTwo.sub_eq_add x x₀).symm
          rw [hexp, hthree, one_mul, hadd] at hdiff
          exact hdiff
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · rcases mul_eq_zero.mp h1 with hΔ | hx_eq
          · exact (hΔx hΔ).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            left
            exact sub_eq_zero.mp hx_eq
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          have hsub_eq : x - x₀ = Δx := by
            have := eq_neg_of_add_eq_zero_left h2'
            rwa [CharTwo.neg_eq] at this
          rw [eq_add_of_sub_eq' hsub_eq, add_comm]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · exact two_le_differentialUniformity_of_two_torsion h2 h2 hcard _

private example : IsAPN (fun x : BinaryField 3 => x ^ 3) := isAPN_cube

/-! ### `BitVec` XOR Specializations -/

private theorem bitString_sub_eq_add {n : ℕ} (x y : BitString n) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (BitString.add_self y)]

/-- Difference Distribution Table entry for a `BitVec` S-box under bitwise XOR `^^^`. -/
@[expose] def bitVecDDT {n m : ℕ} (S : BitVec n → BitVec m)
    (Δx : BitVec n) (Δy : BitVec m) : ℕ :=
  (Finset.univ.filter fun x : BitVec n => (S (x ^^^ Δx) ^^^ S x) = Δy).card

/-- Differential uniformity of a `BitVec` S-box under bitwise XOR `^^^`. -/
@[expose] def bitVecDifferentialUniformity {n m : ℕ} (S : BitVec n → BitVec m) : ℕ :=
  Finset.univ.sup fun Δx : BitVec n =>
    if Δx = 0#n then 0 else Finset.univ.sup fun Δy : BitVec m => bitVecDDT S Δx Δy

/-- Almost Perfect Nonlinear predicate for `BitVec` S-boxes. -/
def IsBitVecAPN {n m : ℕ} (S : BitVec n → BitVec m) : Prop :=
  bitVecDifferentialUniformity S = 2

/-- Specification of `IsBitVecAPN` in terms of `bitVecDifferentialUniformity`. -/
theorem isBitVecAPN_iff {n m : ℕ} (S : BitVec n → BitVec m) :
    IsBitVecAPN S ↔ bitVecDifferentialUniformity S = 2 := Iff.rfl

private theorem bitVecDDT_eq_ddt {n m : ℕ} (S : BitVec n → BitVec m)
    (Δx : BitVec n) (Δy : BitVec m) :
    bitVecDDT S Δx Δy =
      ddt (fun x : BitString n => BitString.equivBitVec.symm (S (BitString.equivBitVec x)))
        (BitString.equivBitVec.symm Δx) (BitString.equivBitVec.symm Δy) := by
  unfold bitVecDDT ddt
  refine Finset.card_bij (fun x _ => BitString.equivBitVec.symm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← BitString.equivBitVec_symm_xor, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      bitString_sub_eq_add, ← BitString.equivBitVec_symm_xor, hx]
  · intro x₁ _ x₂ _ h
    exact BitString.equivBitVec.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨BitString.equivBitVec x, ?_, Equiv.symm_apply_apply _ x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply BitString.equivBitVec.symm.injective
    rw [BitString.equivBitVec_symm_xor, ← bitString_sub_eq_add]
    simpa only [BitString.equivBitVec_add, Equiv.apply_symm_apply] using hx

private theorem bitVecDifferentialUniformity_eq {n m : ℕ} (S : BitVec n → BitVec m) :
    bitVecDifferentialUniformity S =
      differentialUniformity
        (fun x : BitString n => BitString.equivBitVec.symm (S (BitString.equivBitVec x))) := by
  let S' : BitString n → BitString m :=
    fun x => BitString.equivBitVec.symm (S (BitString.equivBitVec x))
  apply le_antisymm
  · unfold bitVecDifferentialUniformity
    refine Finset.sup_le fun Δx _ => ?_
    by_cases hΔx : Δx = 0#n
    · rw [ite_eq_left hΔx]
      exact Nat.zero_le _
    · rw [ite_eq_right hΔx]
      refine Finset.sup_le fun Δy _ => ?_
      rw [bitVecDDT_eq_ddt]
      have hne : BitString.equivBitVec.symm Δx ≠ 0 := by
        intro h0
        apply hΔx
        have := congrArg BitString.equivBitVec h0
        simpa only [Equiv.apply_symm_apply, BitString.equivBitVec_zero] using this
      exact ddt_le_differentialUniformity S' hne (BitString.equivBitVec.symm Δy)
  · rw [differentialUniformity_le_iff]
    intro Δx hΔx Δy
    have hne : BitString.equivBitVec Δx ≠ 0#n := by
      intro h0
      apply hΔx
      have := congrArg BitString.equivBitVec.symm h0
      simpa only [Equiv.symm_apply_apply, BitString.equivBitVec_symm_zero] using this
    have hddt := bitVecDDT_eq_ddt S (BitString.equivBitVec Δx) (BitString.equivBitVec Δy)
    simp only [Equiv.symm_apply_apply] at hddt
    rw [← hddt]
    unfold bitVecDifferentialUniformity
    calc
      bitVecDDT S (BitString.equivBitVec Δx) (BitString.equivBitVec Δy)
          ≤ Finset.univ.sup (fun y : BitVec m => bitVecDDT S (BitString.equivBitVec Δx) y) :=
            Finset.le_sup (f := fun y : BitVec m => bitVecDDT S (BitString.equivBitVec Δx) y)
              (Finset.mem_univ _)
      _ = (if BitString.equivBitVec Δx = 0#n then 0
            else Finset.univ.sup fun y : BitVec m => bitVecDDT S (BitString.equivBitVec Δx) y) := by
            rw [ite_eq_right hne]
      _ ≤ _ :=
            Finset.le_sup (f := fun d : BitVec n =>
              if d = 0#n then 0 else Finset.univ.sup fun y : BitVec m => bitVecDDT S d y)
              (Finset.mem_univ _)

/-- Every `BitVec` S-box with `1 ≤ n` has differential uniformity at least `2`. -/
theorem two_le_bitVecDifferentialUniformity {n m : ℕ} (hn : 1 ≤ n)
    (S : BitVec n → BitVec m) :
    2 ≤ bitVecDifferentialUniformity S := by
  rw [bitVecDifferentialUniformity_eq]
  exact two_le_differentialUniformity_bitString hn _

/-- Concrete 3-bit APN S-box on `BitVec 3`: the cubic map `x ↦ x ^ 3` in
`GF(2³) = 𝔽₂[X] / (X³ + X + 1)`. -/
private def cubeBitVec3 (x : BitVec 3) : BitVec 3 :=
  match x.toNat with
  | 0 => 0#3
  | 1 => 1#3
  | 2 => 3#3
  | 3 => 4#3
  | 4 => 5#3
  | 5 => 6#3
  | 6 => 7#3
  | _ => 2#3

/-- Concrete checked APN witness on `BitVec 3`: `cubeBitVec3` has differential uniformity `2`. -/
private example : IsBitVecAPN cubeBitVec3 := by
  rw [isBitVecAPN_iff]
  unfold bitVecDifferentialUniformity bitVecDDT cubeBitVec3
  decide +kernel

/-- Negative non-APN witness: the identity map on `BitVec 3` has differential uniformity `8`. -/
private example : bitVecDifferentialUniformity (id : BitVec 3 → BitVec 3) = 8 := by
  unfold bitVecDifferentialUniformity bitVecDDT
  decide +kernel

private example : ¬ IsBitVecAPN (id : BitVec 3 → BitVec 3) := by
  rw [isBitVecAPN_iff]
  unfold bitVecDifferentialUniformity bitVecDDT
  decide +kernel

end APN

/-! ### Linear Approximation Table (LAT) and Parseval Energy Identities -/

section LAT

/-- The **Linear Approximation Table (LAT)** (unshifted Walsh–Hadamard transform) entry
`lat S a b = ∑ x, (-1)^(⟨a, x⟩ + ⟨b, S x⟩)` for an S-box
`S : (Fin n → ZMod 2) → (Fin m → ZMod 2)`, input mask `a`, and output mask `b`
([Matsui1993], locator not verified). -/
@[expose] def lat {n m : ℕ} (S : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct a x + dotProduct b (S x))

/-- Exact bridge between the unshifted Walsh–Hadamard entry `lat S a b` and Matsui's linear
approximation agreement count `|{x | ⟨a, x⟩ = ⟨b, S x⟩}|`. -/
theorem lat_eq_two_mul_agree_sub {n m : ℕ}
    (S : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) :
    lat S a b =
      2 * ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
        dotProduct a x = dotProduct b (S x)).card : ℤ) - (2 ^ n : ℤ) := by
  unfold lat
  have hterm : ∀ x : Fin n → ZMod 2,
      zmod2Sign (dotProduct a x + dotProduct b (S x)) =
        (if dotProduct a x = dotProduct b (S x) then (2 : ℤ) else 0) - 1 := by
    intro x
    have h0 : dotProduct a x + dotProduct b (S x) = 0 ↔ dotProduct a x = dotProduct b (S x) :=
      CharTwo.add_eq_zero
    unfold zmod2Sign
    by_cases heq : dotProduct a x = dotProduct b (S x)
    · rw [ite_eq_left (h0.mpr heq), ite_eq_left heq]
      norm_num
    · rw [ite_eq_right (mt h0.mp heq), ite_eq_right heq]
      norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem zmodTwo_add_eq_zero_iff {k : ℕ} (u v : Fin k → ZMod 2) :
    u + v = 0 ↔ u = v := by
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]

private theorem zmodTwo_sub_eq_add {k : ℕ} (u v : Fin k → ZMod 2) : u - v = u + v := by
  funext i
  exact CharTwo.sub_eq_add (u i) (v i)

/-- **Input-mask Parseval energy identity**: for EVERY S-box
`S : (Fin n → ZMod 2) → (Fin m → ZMod 2)` and EVERY output mask `b`, the squared LAT entries
sum over all input masks `a` to `(2 ^ n) ^ 2 = 2 ^ (2 * n)`. -/
theorem lat_parseval_input {n m : ℕ}
    (S : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    ∑ a : Fin n → ZMod 2, (lat S a b) ^ 2 = (2 ^ n : ℤ) ^ 2 := by
  have hlat (a : Fin n → ZMod 2) :
      lat S a b = boolWalshSum (fun x => dotProduct b (S x)) a := by
    rw [lat, boolWalshSum_eq_sum_sign]
    exact Finset.sum_congr rfl fun x _ => by rw [add_comm, dotProduct_comm a]
  simp_rw [hlat]
  rw [sum_boolWalshSum_sq, two_mul, pow_add, sq]

/-- General output-mask energy identity for any S-box `S`, exposing the collision sum over pairs
`(x, x')` with `S x = S x'`. -/
theorem lat_sum_sq_output_eq_collision_sum {n m : ℕ}
    (S : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (a : Fin n → ZMod 2) :
    ∑ b : Fin m → ZMod 2, (lat S a b) ^ 2 =
      (2 ^ m : ℤ) * ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
        if S x = S x' then zmod2Sign (dotProduct a (x + x')) else 0 := by
  have hsq : ∀ b : Fin m → ZMod 2,
      (lat S a b) ^ 2 =
        ∑ x : Fin n → ZMod 2, ∑ x' : Fin n → ZMod 2,
          zmod2Sign (dotProduct b (S x + S x')) * zmod2Sign (dotProduct a (x + x')) := by
    intro b
    rw [sq, lat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← zmod2Sign_add, ← zmod2Sign_add, dotProduct_add, dotProduct_add]
    congr 1
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.sum_mul, sum_zmod2Sign_dotProduct]
  by_cases hxx' : S x = S x'
  · rw [ite_eq_left ((zmodTwo_add_eq_zero_iff (S x) (S x')).mpr hxx'), ite_eq_left hxx']
  · rw [ite_eq_right (mt (zmodTwo_add_eq_zero_iff (S x) (S x')).mp hxx'), ite_eq_right hxx',
      zero_mul, mul_zero]

/-- **Output-mask Parseval energy identity for injective S-boxes**: if `S` is injective, then
for every input mask `a`, `∑ b, (lat S a b) ^ 2 = 2 ^ m * 2 ^ n`. -/
theorem lat_parseval_output_of_injective {n m : ℕ}
    {S : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hS : Function.Injective S)
    (a : Fin n → ZMod 2) :
    ∑ b : Fin m → ZMod 2, (lat S a b) ^ 2 = (2 ^ m : ℤ) * (2 ^ n : ℤ) := by
  rw [lat_sum_sq_output_eq_collision_sum]
  congr 1
  have hinner : ∀ x : Fin n → ZMod 2,
      ∑ x' : Fin n → ZMod 2,
        (if S x = S x' then zmod2Sign (dotProduct a (x + x')) else 0) = 1 := by
    intro x
    have hcond : ∀ x' : Fin n → ZMod 2,
        (if S x = S x' then zmod2Sign (dotProduct a (x + x')) else 0) =
          if x' = x then 1 else 0 := by
      intro x'
      by_cases hx : x' = x
      · rw [hx, ite_eq_left rfl, ite_eq_left rfl, (zmodTwo_add_eq_zero_iff x x).mpr rfl,
          dotProduct_zero, zmod2Sign_zero]
      · have hne : S x ≠ S x' := fun h => hx (hS h).symm
        rw [ite_eq_right hne, ite_eq_right hx]
    simp_rw [hcond]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- **DDT–LAT autocorrelation duality**: the two-dimensional Walsh–Hadamard transform of the
squared LAT equals `2 ^ (n + m)` times the DDT. -/
theorem sum_lat_sq_mul_sign_eq_ddt {n m : ℕ}
    (S : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (Δx : Fin n → ZMod 2) (Δy : Fin m → ZMod 2) :
    ∑ a : Fin n → ZMod 2, ∑ b : Fin m → ZMod 2,
      (lat S a b) ^ 2 * zmod2Sign (dotProduct a Δx + dotProduct b Δy) =
      (2 ^ (n + m) : ℤ) * (ddt S Δx Δy : ℤ) := by
  have hexpand : ∀ a b,
      (lat S a b) ^ 2 * zmod2Sign (dotProduct a Δx + dotProduct b Δy) =
        ∑ x, ∑ x', zmod2Sign (dotProduct a (x + x' + Δx)) *
          zmod2Sign (dotProduct b (S x + S x' + Δy)) := by
    intro a b
    rw [sq, lat, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← zmod2Sign_add, ← zmod2Sign_add, ← zmod2Sign_add,
      dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add]
    congr 1
    ring
  simp_rw [hexpand]
  calc
    (∑ a, ∑ b, ∑ x, ∑ x', zmod2Sign (dotProduct a (x + x' + Δx)) *
        zmod2Sign (dotProduct b (S x + S x' + Δy)))
        = ∑ a, ∑ x, ∑ x', ∑ b, zmod2Sign (dotProduct a (x + x' + Δx)) *
            zmod2Sign (dotProduct b (S x + S x' + Δy)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = ∑ x, ∑ x', ∑ a, ∑ b, zmod2Sign (dotProduct a (x + x' + Δx)) *
          zmod2Sign (dotProduct b (S x + S x' + Δy)) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = ∑ x, ∑ x', (if x + x' + Δx = 0 then (2 ^ n : ℤ) else 0) *
          (if S x + S x' + Δy = 0 then (2 ^ m : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2Sign_dotProduct]
    _ = ∑ x, if S (x + Δx) - S x = Δy then (2 ^ (n + m) : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hterm : ∀ x',
              (if x + x' + Δx = 0 then (2 ^ n : ℤ) else 0) *
                (if S x + S x' + Δy = 0 then (2 ^ m : ℤ) else 0) =
              if x' = x + Δx then (if S (x + Δx) - S x = Δy then (2 ^ (n + m) : ℤ) else 0)
              else 0 := by
            intro x'
            have hcond : x + x' + Δx = 0 ↔ x' = x + Δx := by
              rw [add_right_comm, zmodTwo_add_eq_zero_iff, eq_comm]
            by_cases hx' : x' = x + Δx
            · rw [ite_eq_left (hcond.mpr hx'), ite_eq_left hx', hx']
              have hSc : S x + S (x + Δx) + Δy = 0 ↔ S (x + Δx) - S x = Δy := by
                rw [zmodTwo_add_eq_zero_iff, zmodTwo_sub_eq_add, add_comm (S x)]
              by_cases hSy : S (x + Δx) - S x = Δy
              · rw [ite_eq_left (hSc.mpr hSy), ite_eq_left hSy, ← pow_add]
              · rw [ite_eq_right (mt hSc.mp hSy), ite_eq_right hSy, mul_zero]
            · rw [ite_eq_right (mt hcond.mp hx'), ite_eq_right hx', zero_mul]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = (2 ^ (n + m) : ℤ) * (ddt S Δx Δy : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          rfl

/-- Concrete boundary witness: the non-injective constant-zero map on `Fin 2 → ZMod 2` has
output-mask energy `64 ≠ (2 ^ 2) ^ 2 = 16`, demonstrating why `lat_parseval_output_of_injective`
requires injectivity. -/
private example :
    ∑ b : Fin 2 → ZMod 2,
      (lat (fun _ : Fin 2 → ZMod 2 => (0 : Fin 2 → ZMod 2)) 0 b) ^ 2 = 64 := by
  unfold lat dotProduct zmod2Sign
  decide +kernel

end LAT

/-! ### Nyberg's Theorem and AES S-Box Differential Uniformity (`= 4`) -/

section NybergAndAES

/-- **Nyberg's inversion theorem**: in any finite field `K` of characteristic `2`, the inversion
mapping `x ↦ x⁻¹` (with `0⁻¹ = 0`) has differential uniformity at most `4`
([Nyberg1993], locator not verified). -/
theorem nyberg_inv_differentialUniformity_le_four {K : Type*}
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2] :
    differentialUniformity (fun x : K => x⁻¹) ≤ 4 := by
  rw [differentialUniformity_le_iff]
  intro Δx hΔx Δy
  unfold ddt
  let T : Finset K := Finset.univ.filter fun x : K => (x + Δx)⁻¹ - x⁻¹ = Δy
  let T_reg : Finset K := T.filter fun x : K => x ≠ 0 ∧ x ≠ Δx
  let T_sing : Finset K := T.filter fun x : K => ¬ (x ≠ 0 ∧ x ≠ Δx)
  have hsplit : T.card = T_reg.card + T_sing.card :=
    (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun x : K => x ≠ 0 ∧ x ≠ Δx)).symm
  have hsing_le : T_sing.card ≤ 2 := by
    have hsub : T_sing ⊆ ({0, Δx} : Finset K) := by
      intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  let p : Polynomial K := C Δy * X ^ 2 + C (Δy * Δx) * X + C Δx
  have hp_ne : p ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add, eval_zero] at hev
    exact hΔx hev
  have hp_deg : p.natDegree ≤ 2 := by
    dsimp only [p]
    compute_degree!
  have hreg_sub : T_reg ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨hxT, hx0, hxΔ⟩ := Finset.mem_filter.mp hx
    have heq : (x + Δx)⁻¹ - x⁻¹ = Δy := (Finset.mem_filter.mp hxT).2
    have hxΔ_ne : x + Δx ≠ 0 := by
      intro h0
      apply hxΔ
      have := eq_neg_of_add_eq_zero_left h0
      rwa [CharTwo.neg_eq] at this
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hmul : ((x + Δx)⁻¹ - x⁻¹) * (x * (x + Δx)) = Δy * (x * (x + Δx)) :=
      congrArg (· * (x * (x + Δx))) heq
    have hlhs : ((x + Δx)⁻¹ - x⁻¹) * (x * (x + Δx)) = Δx := by
      have h1 : (x + Δx)⁻¹ * (x * (x + Δx)) = x := by
        rw [mul_comm x (x + Δx), ← mul_assoc, inv_mul_cancel₀ hxΔ_ne, one_mul]
      have h2 : x⁻¹ * (x * (x + Δx)) = x + Δx := by
        rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      rw [sub_mul, h1, h2, sub_add_cancel_left, CharTwo.neg_eq]
    rw [hlhs] at hmul
    have hpoly : Δy * x ^ 2 + Δy * Δx * x = Δy * (x * (x + Δx)) := by ring
    rw [hpoly, ← hmul]
    exact CharTwo.add_self_eq_zero Δx
  have hreg_le : T_reg.card ≤ 2 :=
    ((Finset.card_le_card hreg_sub).trans (Multiset.toFinset_card_le _)).trans
      ((Polynomial.card_roots' p).trans hp_deg)
  change T.card ≤ 4
  omega

private theorem xor_mod_256 (a b : ℕ) : (a ^^^ b) % 256 = (a % 256) ^^^ (b % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : ℕ) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and, Bool.xor_self]

/-- Algebraic interpretation of a byte `b : ℕ` (via its low 8 bits) as an element of the AES
field `Cslib.BinaryField 8 = 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)`. -/
@[expose] noncomputable def byteToGF256 (b : ℕ) : BinaryField 8 :=
  AdjoinRoot.mk (leastIrreducible 8) (polyOfCode (b % 256))

/-- `byteToGF256` reads only the low 8 bits of its input. -/
@[simp, scoped grind =]
theorem byteToGF256_mod (b : ℕ) : byteToGF256 (b % 256) = byteToGF256 b := by
  simp only [byteToGF256, Nat.mod_mod]

/-- `byteToGF256 0 = 0`. -/
@[simp, scoped grind =]
theorem byteToGF256_zero : byteToGF256 0 = 0 := by
  simp only [byteToGF256, Nat.zero_mod, polyOfCode_zero, map_zero]

/-- `byteToGF256 1 = 1`. -/
@[simp, scoped grind =]
theorem byteToGF256_one : byteToGF256 1 = 1 := by
  simp only [byteToGF256, show 1 % 256 = 1 by decide, polyOfCode_one, map_one]

/-- `byteToGF256` maps bitwise XOR to field addition in `BinaryField 8`. -/
@[simp, scoped grind =]
theorem byteToGF256_xor (a b : ℕ) :
    byteToGF256 (a ^^^ b) = byteToGF256 a + byteToGF256 b := by
  simp only [byteToGF256, xor_mod_256, polyOfCode_xor, map_add]

private theorem byteToGF256_equivFin (x : BitString 8) :
    byteToGF256 (BitString.equivFin 8 x).val =
      (BinaryField.equivBits (w := 8) (by decide)).symm x := by
  have hlt : (BitString.equivFin 8 x).val < 256 := (BitString.equivFin 8 x).isLt
  rw [byteToGF256, Nat.mod_eq_of_lt hlt]
  have hsymm := BinaryField.equivFin_symm_eq_mk_polyOfCode (w := 8) (by decide)
    (BitString.equivFin 8 x)
  rw [← hsymm]
  apply (BinaryField.equivFin (w := 8) (by decide)).injective
  rw [Equiv.apply_symm_apply]
  symm
  change BitString.equivFin 8
    ((BinaryField.equivBits (w := 8) (by decide))
      ((BinaryField.equivBits (w := 8) (by decide)).symm x)) = BitString.equivFin 8 x
  rw [AddEquiv.apply_symm_apply]

private theorem byteToGF256_inj {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : byteToGF256 a = byteToGF256 b) : a = b := by
  have h1 := BinaryField.val_equivFin_mk_polyOfCode (w := 8) (by decide) ha
  have h2 := BinaryField.val_equivFin_mk_polyOfCode (w := 8) (by decide) hb
  simp only [byteToGF256, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rw [← h1, ← h2, h]

/-- A byte `a < 256` maps to `0` in `BinaryField 8` iff `a = 0`. -/
theorem byteToGF256_eq_zero_iff {a : ℕ} (ha : a < 256) :
    byteToGF256 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact byteToGF256_inj ha (by decide) (h.trans byteToGF256_zero.symm)
  · intro h
    subst h
    exact byteToGF256_zero

private theorem aes_xtime_lt (a : ℕ) : AES.xtime a < 256 :=
  Nat.mod_lt _ (by decide)

private theorem byteToGF256_xtime {a : ℕ} (ha : a < 256) :
    byteToGF256 (AES.xtime a) = AdjoinRoot.root (leastIrreducible 8) * byteToGF256 a := by
  have hshift : a <<< 1 = 2 * a := by
    rw [Nat.shiftLeft_eq, pow_one, mul_comm]
  unfold AES.xtime
  rw [hshift]
  by_cases h7 : a.testBit 7 = true
  · rw [ite_eq_left h7]
    have hlt_xor : (2 * a) ^^^ 0x11B < 256 := by
      have hall : (List.range 256).all (fun n => !n.testBit 7 || (((2 * n) ^^^ 0x11B) < 256)) =
          true := by
        decide +kernel
      have := List.all_eq_true.mp hall a (List.mem_range.mpr ha)
      simpa only [h7, Bool.not_true, Bool.false_or, decide_eq_true_eq] using this
    rw [byteToGF256, Nat.mod_mod, Nat.mod_eq_of_lt hlt_xor, polyOfCode_xor, polyOfCode_two_mul,
      show (0x11B : ℕ) = 283 from rfl, ← leastIrreducible_eight, map_add, AdjoinRoot.mk_self,
      add_zero, map_mul, AdjoinRoot.mk_X, byteToGF256, Nat.mod_eq_of_lt ha]
  · have h7f : a.testBit 7 = false := Bool.eq_false_iff.mpr h7
    rw [ite_eq_right h7, Nat.xor_zero]
    have hlt2 : 2 * a < 256 := by
      have hall : (List.range 256).all (fun n => n.testBit 7 || (2 * n < 256)) = true := by
        decide +kernel
      have := List.all_eq_true.mp hall a (List.mem_range.mpr ha)
      simpa only [h7f, Bool.false_or, decide_eq_true_eq] using this
    rw [byteToGF256, Nat.mod_mod, Nat.mod_eq_of_lt hlt2, polyOfCode_two_mul, map_mul,
      AdjoinRoot.mk_X, byteToGF256, Nat.mod_eq_of_lt ha]

private theorem byteToGF256_mulAux (n : ℕ) : ∀ {a : ℕ} (_ : a < 256) (b : ℕ),
    byteToGF256 (AES.mulAux n a b) =
      byteToGF256 a * AdjoinRoot.mk (leastIrreducible 8) (polyOfCode (b % 2 ^ n)) := by
  induction n with
  | zero =>
    intro a _ b
    simp only [AES.mulAux, pow_zero, Nat.mod_one, polyOfCode_zero, map_zero, mul_zero,
      byteToGF256_zero]
  | succ n ih =>
    intro a ha b
    simp only [AES.mulAux]
    rw [byteToGF256_xor, ih (aes_xtime_lt a) (b >>> 1), byteToGF256_xtime ha]
    have hb_div : (b >>> 1) % 2 ^ n = (b % 2 ^ (n + 1)) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, pow_succ, mul_comm (2 ^ n) 2,
        Nat.mod_mul_right_div_self]
    have hb_bit : b.testBit 0 = ((b % 2 ^ (n + 1)) % 2 == 1) := by
      rw [Nat.testBit_zero, Nat.mod_mod_of_dvd b (dvd_pow_self 2 (Nat.succ_ne_zero n))]
      rfl
    have hpoly : polyOfCode (b % 2 ^ (n + 1)) =
        C ((b % 2 ^ (n + 1) : ℕ) : ZMod 2) + X * polyOfCode ((b % 2 ^ (n + 1)) / 2) :=
      polyOfCode_eq_C_add_X_mul (b % 2 ^ (n + 1))
    rw [hb_div, hpoly, map_add, map_mul, AdjoinRoot.mk_X, mul_add]
    congr 1
    · rw [natCast_zmod_two_eq, hb_bit]
      rcases Nat.mod_two_eq_zero_or_one (b % 2 ^ (n + 1)) with h | h
      · rw [h]
        simp only [beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, byteToGF256_zero, map_zero, mul_zero]
      · rw [h]
        simp only [beq_self_eq_true, ↓reduceIte, map_one, mul_one]
    · ring

/-- **`Cslib.Crypto.AES.mul` refines field multiplication in `BinaryField 8`**. -/
@[simp, scoped grind =]
theorem byteToGF256_mul (a b : ℕ) :
    byteToGF256 (AES.mul a b) = byteToGF256 a * byteToGF256 b := by
  unfold AES.mul
  rw [byteToGF256_mulAux 8 (Nat.mod_lt a (by decide)) b, byteToGF256_mod]
  rfl

/-- **`Cslib.Crypto.AES.inv` refines field inversion (`0 ↦ 0`) in `BinaryField 8`**. -/
@[simp, scoped grind =]
theorem byteToGF256_inv (a : ℕ) :
    byteToGF256 (AES.inv a) = (byteToGF256 a)⁻¹ := by
  rw [AES.inv_mod a, ← byteToGF256_mod a]
  set r := a % 256
  have hr : r < 256 := Nat.mod_lt a (by decide)
  by_cases h0 : r = 0
  · rw [h0, AES.inv_zero, byteToGF256_zero, inv_zero]
  · have hmul : byteToGF256 r * byteToGF256 (AES.inv r) = 1 := by
      rw [← byteToGF256_mul, AES.mul_inv hr h0, byteToGF256_one]
    exact eq_inv_of_mul_eq_one_right hmul

private theorem aes_mulAux_lt (n : ℕ) : ∀ {a : ℕ}, a < 256 → ∀ b : ℕ, AES.mulAux n a b < 256 := by
  induction n with
  | zero =>
    intro _ _ _
    simp only [AES.mulAux]
    decide
  | succ n ih =>
    intro a ha b
    simp only [AES.mulAux]
    have h1 : (if b.testBit 0 then a else 0) < 2 ^ 8 := by
      split_ifs
      · exact ha
      · decide
    exact Nat.xor_lt_two_pow h1 (ih (aes_xtime_lt a) (b >>> 1))

/-- Every output of `AES.mul` is a byte `< 256`. -/
theorem aes_mul_lt (a b : ℕ) : AES.mul a b < 256 :=
  aes_mulAux_lt 8 (Nat.mod_lt a (by decide)) b

private theorem aes_sqChain_lt : ∀ (n s acc : ℕ), acc < 256 → AES.sqChain n s acc < 256
  | 0, _, _, hacc => hacc
  | n + 1, s, acc, _ => aes_sqChain_lt n (AES.mul s s) (AES.mul acc (AES.mul s s)) (aes_mul_lt _ _)

private theorem aes_inv_lt (a : ℕ) : AES.inv a < 256 :=
  aes_sqChain_lt 7 a 1 (by decide)

private theorem aes_affine_lt (b : ℕ) : AES.affine b < 256 := by
  unfold AES.affine AES.rotr
  have hlt : ∀ x : ℕ, x % 256 < 2 ^ 8 := fun x => Nat.mod_lt x (by decide)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (hlt _) (hlt _)) (hlt _)) (hlt _)) (hlt _)) (by decide)

/-- Every output of `AES.sbox` is a byte `< 256`. -/
theorem aes_sbox_lt (b : ℕ) : AES.sbox b < 256 :=
  aes_affine_lt (AES.inv b)

private def aesAffineLinear (b : ℕ) : ℕ :=
  b % 256 ^^^ AES.rotr b 4 ^^^ AES.rotr b 5 ^^^ AES.rotr b 6 ^^^ AES.rotr b 7

private def aesAffineLinearInv (b : ℕ) : ℕ :=
  AES.rotr b 2 ^^^ AES.rotr b 5 ^^^ AES.rotr b 7

private theorem aesAffineLinear_lt (b : ℕ) : aesAffineLinear b < 256 := by
  unfold aesAffineLinear AES.rotr
  have hlt : ∀ x : ℕ, x % 256 < 2 ^ 8 := fun x => Nat.mod_lt x (by decide)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (hlt _) (hlt _)) (hlt _)) (hlt _)) (hlt _)

private theorem aesAffineLinearInv_lt (b : ℕ) : aesAffineLinearInv b < 256 := by
  unfold aesAffineLinearInv AES.rotr
  have hlt : ∀ x : ℕ, x % 256 < 2 ^ 8 := fun x => Nat.mod_lt x (by decide)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hlt _) (hlt _)) (hlt _)

private theorem rotr_xor (a b k : ℕ) :
    AES.rotr (a ^^^ b) k = AES.rotr a k ^^^ AES.rotr b k := by
  unfold AES.rotr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : ℕ) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hge : 8 - k ≤ i
    · have hlt1 : k + i < 8 → False := by omega
      have hlt2 : i - (8 - k) < 8 := by omega
      by_cases hk : k + i < 8
      · exact (hlt1 hk).elim
      · simp only [hk, decide_false, Bool.false_and, Bool.false_or, hge, decide_true,
          Bool.true_and, hlt2]
    · simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      by_cases hk : k + i < 8
      · simp only [hk, decide_true, Bool.true_and]
      · simp only [hk, decide_false, Bool.false_and, Bool.xor_self]
  · simp only [hi, decide_false, Bool.false_and, Bool.xor_self]

private theorem aesAffineLinear_xor (a b : ℕ) :
    aesAffineLinear (a ^^^ b) = aesAffineLinear a ^^^ aesAffineLinear b := by
  unfold aesAffineLinear
  rw [xor_mod_256, rotr_xor, rotr_xor, rotr_xor, rotr_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  grind

private theorem aesAffineLinearInv_left_inv {b : ℕ} (hb : b < 256) :
    aesAffineLinearInv (aesAffineLinear b) = b := by
  have hall : (List.range 256).all (fun n => aesAffineLinearInv (aesAffineLinear n) == n) =
      true := by
    decide +kernel
  simpa only [beq_iff_eq] using List.all_eq_true.mp hall b (List.mem_range.mpr hb)

private theorem aesAffineLinearInv_right_inv {b : ℕ} (hb : b < 256) :
    aesAffineLinear (aesAffineLinearInv b) = b := by
  have hall : (List.range 256).all (fun n => aesAffineLinear (aesAffineLinearInv n) == n) =
      true := by
    decide +kernel
  simpa only [beq_iff_eq] using List.all_eq_true.mp hall b (List.mem_range.mpr hb)

private def aesAffineLinearEquiv : BitString 8 ≃+ BitString 8 where
  toFun x := (BitString.equivFin 8).symm
    ⟨aesAffineLinear (BitString.equivFin 8 x).val, aesAffineLinear_lt _⟩
  invFun x := (BitString.equivFin 8).symm
    ⟨aesAffineLinearInv (BitString.equivFin 8 x).val, aesAffineLinearInv_lt _⟩
  left_inv x := by
    apply (BitString.equivFin 8).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact aesAffineLinearInv_left_inv (BitString.equivFin 8 x).isLt
  right_inv x := by
    apply (BitString.equivFin 8).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact aesAffineLinearInv_right_inv (BitString.equivFin 8 x).isLt
  map_add' x y := by
    apply (BitString.equivFin 8).injective
    apply Fin.ext
    simp only [BitString.val_equivFin_add, Equiv.apply_symm_apply]
    exact aesAffineLinear_xor _ _

private def aesConst63 : BitString 8 :=
  (BitString.equivFin 8).symm ⟨0x63, by decide⟩

/-- The AES S-box (`Cslib.Crypto.AES.sbox`) on `BitString 8`. -/
@[expose] def aesSBox (x : BitString 8) : BitString 8 :=
  (BitString.equivFin 8).symm ⟨AES.sbox (BitString.equivFin 8 x).val, aes_sbox_lt _⟩

/-- The AES S-box (`Cslib.Crypto.AES.sbox`) on `BitVec 8`. -/
@[expose] def aesSBoxBitVec (x : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (AES.sbox x.toNat)

private theorem aesSBox_eq_affine_comp_inv (x : BitString 8) :
    aesSBox x =
      aesAffineLinearEquiv
        ((BinaryField.equivBits (w := 8) (by decide))
          (((BinaryField.equivBits (w := 8) (by decide)).symm x)⁻¹)) + aesConst63 := by
  have hinv_eq :
      (BinaryField.equivBits (w := 8) (by decide))
          (((BinaryField.equivBits (w := 8) (by decide)).symm x)⁻¹) =
        (BitString.equivFin 8).symm ⟨AES.inv (BitString.equivFin 8 x).val, aes_inv_lt _⟩ := by
    apply (BinaryField.equivBits (w := 8) (by decide)).symm.injective
    rw [AddEquiv.symm_apply_apply, ← byteToGF256_equivFin, ← byteToGF256_equivFin,
      Equiv.apply_symm_apply, ← byteToGF256_inv]
  rw [hinv_eq]
  apply (BitString.equivFin 8).injective
  apply Fin.ext
  rw [BitString.val_equivFin_add]
  simp only [aesSBox, aesAffineLinearEquiv, aesConst63, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, AES.sbox, AES.affine, aesAffineLinear]

/-- **Exact differential uniformity of the AES S-box**: `differentialUniformity aesSBox = 4`
for the FIPS 197 S-box `Cslib.Crypto.AES.sbox` ([NIST2023FIPS197], Update 1, Section 5.1.1,
Eqs. (5.2)-(5.4) and Table 4, printed pp. 13-14 / PDF pp. 21-22; [Nyberg1993], locator not
verified). -/
theorem differentialUniformity_aesSBox : differentialUniformity aesSBox = 4 := by
  apply le_antisymm
  · have hfun : aesSBox = fun x =>
        aesAffineLinearEquiv
          ((BinaryField.equivBits (w := 8) (by decide))
            (((BinaryField.equivBits (w := 8) (by decide)).symm x)⁻¹)) + aesConst63 :=
      funext aesSBox_eq_affine_comp_inv
    rw [hfun, differentialUniformity_comp_affine_left,
      differentialUniformity_congr_addEquiv
        (BinaryField.equivBits (w := 8) (by decide))
        (BinaryField.equivBits (w := 8) (by decide))
        (fun x : BinaryField 8 => x⁻¹)]
    exact nyberg_inv_differentialUniformity_le_four
  · let Δx : BitString 8 := (BitString.equivFin 8).symm ⟨0x01, by decide⟩
    let Δy : BitString 8 := (BitString.equivFin 8).symm ⟨0x1F, by decide⟩
    have hΔx : Δx ≠ 0 := fun h0 => (by decide : (1 : ℕ) ≠ 0) <| by
      have h0' : (BitString.equivFin 8 0).val = 0 := BitString.val_equivFin_false 8
      simpa only [Δx, Equiv.apply_symm_apply, h0'] using
        congrArg (fun z => (BitString.equivFin 8 z).val) h0
    let S4 : Finset (Fin (2 ^ 8)) :=
      {⟨0x00, by decide⟩, ⟨0x01, by decide⟩, ⟨0xBC, by decide⟩, ⟨0xBD, by decide⟩}
    have hS4_card : S4.card = 4 := by decide
    have hS4_check : ∀ m ∈ S4, AES.sbox (m.val ^^^ 0x01) ^^^ AES.sbox m.val = 0x1F := by
      decide +kernel
    have hsub4 : S4.image (BitString.equivFin 8).symm ⊆
        Finset.univ.filter fun x : BitString 8 => aesSBox (x + Δx) - aesSBox x = Δy := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitString_sub_eq_add]
      apply (BitString.equivFin 8).injective
      apply Fin.ext
      simp only [aesSBox, Δx, Δy, BitString.val_equivFin_add, Equiv.apply_symm_apply]
      exact hS4_check m hm
    have h4 : 4 ≤ ddt aesSBox Δx Δy := by
      unfold ddt
      rw [← hS4_card, ← Finset.card_image_of_injective S4 (BitString.equivFin 8).symm.injective]
      exact Finset.card_le_card hsub4
    exact h4.trans (ddt_le_differentialUniformity aesSBox hΔx Δy)

/-- Exact differential uniformity of the AES S-box on `BitVec 8`: `= 4`. -/
theorem bitVecDifferentialUniformity_aesSBoxBitVec :
    bitVecDifferentialUniformity aesSBoxBitVec = 4 := by
  rw [bitVecDifferentialUniformity_eq]
  have hfun : (fun x : BitString 8 =>
      BitString.equivBitVec.symm (aesSBoxBitVec (BitString.equivBitVec x))) = aesSBox := by
    funext x
    apply BitString.equivBitVec.injective
    apply BitVec.eq_of_toNat_eq
    rw [Equiv.apply_symm_apply, aesSBoxBitVec, BitVec.toNat_ofNat,
      BitString.toNat_equivBitVec_eq_equivFin, BitString.toNat_equivBitVec_eq_equivFin,
      aesSBox, Equiv.apply_symm_apply, Nat.mod_eq_of_lt (aes_sbox_lt _)]
  rw [hfun]
  exact differentialUniformity_aesSBox

/-- Negative non-APN witness: the AES S-box has differential uniformity `4 ≠ 2`. -/
private example : ¬ IsAPN aesSBox := by
  rw [isAPN_iff, differentialUniformity_aesSBox]
  decide

/-- Concrete 4-solution witness for `Cslib.Crypto.AES.sbox` at `(Δx, Δy) = (0x01, 0x1F)`. -/
private example :
    AES.sbox (0x00 ^^^ 0x01) ^^^ AES.sbox 0x00 = 0x1F ∧
      AES.sbox (0x01 ^^^ 0x01) ^^^ AES.sbox 0x01 = 0x1F ∧
      AES.sbox (0xBC ^^^ 0x01) ^^^ AES.sbox 0xBC = 0x1F ∧
      AES.sbox (0xBD ^^^ 0x01) ^^^ AES.sbox 0xBD = 0x1F := by
  decide +kernel

end NybergAndAES

end Cslib.Crypto.BlockCipher.Cryptanalysis
