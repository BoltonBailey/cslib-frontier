/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction from Sum-Aggregates by Coprime Residue

Formalizes the nonzero residue aggregation matrix and its invertibility over `ℚ` and `ℂ` via a
block-diagonal root-of-unity factorization `A = U * V` and Vandermonde determinant bounds.

For any list `ps : List ℕ` of pairwise coprime positive integers with aggregation size
`s = 1 + ∑ (p_b - 1)`, the matrix recording total sum together with nonzero residue-class sums
modulo each `p_b` is invertible, enabling unique reconstruction of any vector from its residue
aggregates.

## Main definitions

* `Cslib.Matrix.residueAggSize`: total dimension `1 + ∑ (p_b - 1)`.
* `Cslib.Matrix.BandIdx`: row index type over total sum and nonzero
  residue classes.
* `Cslib.Matrix.residueAggMatrix`: nonzero residue aggregation matrix.
* `Cslib.Matrix.complexU`,
  `Cslib.Matrix.complexV`: complex factorization `A = U * V`.

## Main results

* `Cslib.Matrix.residueAggMatrix_eq_U_mul_V`: factorization over `ℂ`.
* `Cslib.Matrix.det_residueAggMatrixSq_complex_ne_zero`: nonvanishing
  determinant over `ℂ` for any pairwise coprime positive moduli.
* `Cslib.Matrix.isUnit_det_residueAggMatrixSq_rat`: invertibility over `ℚ`.
* `Cslib.Matrix.reconstruct_nat_of_aggregates_eq`: unique reconstruction
  of `ℕ`-valued functions from total sum and nonzero prime residue aggregates.
-/

public section

open Complex Finset Matrix

namespace Cslib.Matrix

/-- The reconstruction size `s = 1 + ∑ (p_b - 1)` for a list of moduli `ps`. -/
@[expose] def residueAggSize (ps : List ℕ) : ℕ :=
  1 + (ps.map (· - 1)).sum

/-- Band-index type for the `s` rows of the nonzero residue aggregation matrix:
`none` represents the total-sum row, and `some ⟨b, i⟩` represents modulus `ps[b]` and nonzero
residue `i.1 + 1 ∈ {1, ..., ps[b] - 1}`. -/
abbrev BandIdx (ps : List ℕ) : Type :=
  Option (Σ b : Fin ps.length, Fin (ps[b] - 1))

private theorem list_map_sum_eq_fin_sum (ps : List ℕ) :
    (ps.map (· - 1)).sum = ∑ b : Fin ps.length, (ps[b] - 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    rw [ih]
    rfl

/-- The cardinality of `BandIdx ps` equals `residueAggSize ps`. -/
theorem card_bandIdx (ps : List ℕ) :
    Fintype.card (BandIdx ps) = residueAggSize ps := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin, residueAggSize, list_map_sum_eq_fin_sum]
  omega

/-- Canonical bijection between `BandIdx ps` and `Fin (residueAggSize ps)`. -/
noncomputable def bandIdxEquiv (ps : List ℕ) : BandIdx ps ≃ Fin (residueAggSize ps) :=
  Fintype.equivFinOfCardEq (card_bandIdx ps)

/-- The `s × s` nonzero residue aggregation matrix over any ring `R`. -/
def residueAggMatrix (ps : List ℕ) (R : Type*) [Zero R] [One R] :
    _root_.Matrix (BandIdx ps) (Fin (residueAggSize ps)) R :=
  _root_.Matrix.of fun r ℓ =>
    match r with
    | none => 1
    | some ⟨b, i⟩ => if (ℓ : ℕ) % ps[b] = i.val + 1 then 1 else 0

/-- Square version of `residueAggMatrix` indexed by `Fin (residueAggSize ps)` on both sides. -/
noncomputable def residueAggMatrixSq (ps : List ℕ) (R : Type*) [Zero R] [One R] :
    _root_.Matrix (Fin (residueAggSize ps)) (Fin (residueAggSize ps)) R :=
  (residueAggMatrix ps R).submatrix (bandIdxEquiv ps).symm id

/-- Map `residueAggMatrixSq` under a ring homomorphism preserving `0` and `1`. -/
theorem map_residueAggMatrixSq {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (ps : List ℕ) :
    (residueAggMatrixSq ps R).map f = residueAggMatrixSq ps S := by
  ext i j
  simp only [_root_.Matrix.map_apply, residueAggMatrixSq, _root_.Matrix.submatrix_apply,
    residueAggMatrix, _root_.Matrix.of_apply, id_eq]
  cases (bandIdxEquiv ps).symm i with
  | none => exact hf1
  | some bi =>
    rcases bi with ⟨b, i'⟩
    dsimp only
    split_ifs <;> simp [hf0, hf1]

/-- Primitive `N`-th complex root of unity `exp(2πi / N)`. -/
noncomputable def omegaRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem omegaRoot_pow_self {N : ℕ} (hN : 0 < N) : omegaRoot N ^ N = 1 :=
  (Complex.isPrimitiveRoot_exp N hN.ne').pow_eq_one

theorem omegaRoot_zpow_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℤ) :
    omegaRoot N ^ k = 1 ↔ (N : ℤ) ∣ k :=
  (Complex.isPrimitiveRoot_exp N hN.ne').zpow_eq_one_iff_dvd k

/-- Root-of-unity orthogonality sum. -/
theorem root_power_sum {N : ℕ} (hN : 0 < N) (d : ℤ) :
    ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (omegaRoot N ^ d) ^ k =
      if (N : ℤ) ∣ d then 1 else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  split_ifs with hd
  · have h1 : omegaRoot N ^ d = 1 := (omegaRoot_zpow_eq_one_iff hN d).mpr hd
    simp [h1, hN0]
  · have hne : omegaRoot N ^ d ≠ 1 := fun h1 => hd ((omegaRoot_zpow_eq_one_iff hN d).mp h1)
    have hpow : (omegaRoot N ^ d) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, omegaRoot_pow_self hN,
        one_zpow]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-- Block-diagonal factor `U` of the complex decomposition `A = U * V`. -/
noncomputable def complexU (ps : List ℕ) : _root_.Matrix (BandIdx ps) (BandIdx ps) ℂ :=
  _root_.Matrix.of fun r c =>
    match r, c with
    | none, none => 1
    | none, some _ => 0
    | some ⟨b, _⟩, none => ((ps[b] : ℂ)⁻¹)
    | some ⟨b, i⟩, some ⟨d, k⟩ =>
      if hbd : b = d then
        ((ps[b] : ℂ)⁻¹) * omegaRoot (ps[b]) ^ (-(((i.val + 1 : ℤ) * (k.val + 1 : ℤ))))
      else 0

/-- Vandermonde factor `V` of the complex decomposition `A = U * V`. -/
noncomputable def complexV (ps : List ℕ) :
    _root_.Matrix (BandIdx ps) (Fin (residueAggSize ps)) ℂ :=
  _root_.Matrix.of fun r ℓ =>
    match r with
    | none => 1
    | some ⟨d, k⟩ => omegaRoot (ps[d]) ^ ((k.val + 1 : ℤ) * (ℓ : ℤ))

/-- Vandermonde nodes associated with `complexV`. -/
noncomputable def vandermondeNodes (ps : List ℕ) : BandIdx ps → ℂ
  | none => 1
  | some ⟨d, k⟩ => omegaRoot (ps[d]) ^ (k.val + 1)

theorem complexV_eq_vandermonde_nodes (ps : List ℕ) (r : BandIdx ps)
    (ℓ : Fin (residueAggSize ps)) :
    complexV ps r ℓ = (vandermondeNodes ps r) ^ (ℓ : ℕ) := by
  cases r with
  | none => simp [complexV, vandermondeNodes]
  | some dk =>
    rcases dk with ⟨d, k⟩
    simp only [complexV, _root_.Matrix.of_apply, vandermondeNodes]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    push_cast
    rfl

private theorem omegaRoot_ne_zero (N : ℕ) : omegaRoot N ≠ 0 :=
  Complex.exp_ne_zero _

private theorem sum_range_eq_one_add_fin {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range m, f k = f 0 + ∑ k : Fin (m - 1), f (k.val + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ]

/-- Factorization identity `residueAggMatrix ps ℂ = complexU ps * complexV ps`. -/
theorem residueAggMatrix_eq_U_mul_V (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p) :
    residueAggMatrix ps ℂ = complexU ps * complexV ps := by
  ext r ℓ
  rw [_root_.Matrix.mul_apply]
  cases r with
  | none =>
    simp only [residueAggMatrix, _root_.Matrix.of_apply]
    rw [Fintype.sum_option]
    simp only [complexU, complexV, _root_.Matrix.of_apply, mul_one, zero_mul,
      Finset.sum_const_zero, add_zero]
  | some bi =>
    rcases bi with ⟨b, i⟩
    have hpb : 0 < ps[b] := hps ps[b] (List.getElem_mem _)
    have hpb_ge : 2 ≤ ps[b] := by
      have hi := i.isLt
      omega
    rw [Fintype.sum_option]
    simp only [complexU, complexV, _root_.Matrix.of_apply]
    have hsplit : (∑ x : Σ d : Fin ps.length, Fin (ps[d] - 1),
        (if hbd : b = x.1 then
            (ps[b] : ℂ)⁻¹ * omegaRoot ps[b] ^ (-((i.val + 1 : ℤ) * (x.2.val + 1 : ℤ)))
          else 0) *
          omegaRoot ps[x.1] ^ ((x.2.val + 1 : ℤ) * (ℓ : ℤ))) =
        ∑ k : Fin (ps[b] - 1),
          ((ps[b] : ℂ)⁻¹) *
            (omegaRoot ps[b] ^ ((ℓ : ℤ) - (i.val + 1 : ℤ))) ^ (k.val + 1) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only
        split_ifs with h
        · rw [mul_assoc, ← zpow_add₀ (omegaRoot_ne_zero _)]
          congr 1
          rw [← zpow_natCast, ← zpow_mul]
          congr 1
          push_cast
          ring
        · exact absurd rfl h
      · intro d _ hdb
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only
        split_ifs with h
        · exact absurd h.symm hdb
        · exact zero_mul _
      · intro hbmem
        exact absurd (Finset.mem_univ b) hbmem
    rw [hsplit]
    have hshift :
        (ps[b] : ℂ)⁻¹ +
          ∑ k : Fin (ps[b] - 1), (ps[b] : ℂ)⁻¹ *
            (omegaRoot ps[b] ^ ((ℓ : ℤ) - (i.val + 1 : ℤ))) ^ (k.val + 1) =
          (ps[b] : ℂ)⁻¹ * ∑ k ∈ Finset.range ps[b],
            (omegaRoot ps[b] ^ ((ℓ : ℤ) - (i.val + 1 : ℤ))) ^ k := by
      rw [sum_range_eq_one_add_fin hpb, pow_zero, mul_add, mul_one, Finset.mul_sum]
    simp only [mul_one]
    rw [hshift, root_power_sum hpb]
    simp only [residueAggMatrix, _root_.Matrix.of_apply]
    have hdvd_iff : (ps[b] : ℤ) ∣ ((ℓ : ℤ) - (i.val + 1 : ℤ)) ↔ (ℓ : ℕ) % ps[b] = i.val + 1 := by
      rw [← Int.modEq_iff_dvd]
      change (i.val + 1 : ℤ) ≡ (ℓ : ℤ) [ZMOD (ps[b] : ℤ)] ↔ _
      rw [Int.ModEq, Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast (show i.val + 1 < ps[b] by omega))]
      have hcast : ((ℓ : ℤ) % (ps[b] : ℤ)) = (((ℓ : ℕ) % ps[b] : ℕ) : ℤ) := by
        exact_mod_cast (Int.natCast_mod ℓ ps[b]).symm
      rw [hcast]
      exact ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hdvd_iff.mpr h1) h2
    · exact absurd (hdvd_iff.mp h2) h1
    · rfl

private theorem omegaRoot_pow_ne_one {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < N) :
    omegaRoot N ^ j ≠ 1 :=
  (Complex.isPrimitiveRoot_exp N (by omega)).pow_ne_one_of_pos_of_lt (by omega) hj2

private theorem omegaRoot_pow_injOn {N : ℕ} {j₁ j₂ : ℕ} (_ : 1 ≤ j₁) (hj₁u : j₁ < N)
    (_ : 1 ≤ j₂) (hj₂u : j₂ < N) (h : omegaRoot N ^ j₁ = omegaRoot N ^ j₂) : j₁ = j₂ :=
  (Complex.isPrimitiveRoot_exp N (by omega)).pow_inj hj₁u hj₂u h

private theorem omegaRoot_pow_ne_of_coprime {p q j k : ℕ}
    (hcop : Nat.Coprime p q) (hj1 : 1 ≤ j) (hj2 : j < p) (hk1 : 1 ≤ k) (hk2 : k < q) :
    omegaRoot p ^ j ≠ omegaRoot q ^ k := by
  intro h
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have hpow : omegaRoot p ^ (j * q) = 1 := by
    rw [pow_mul, h, ← pow_mul, mul_comm k q, pow_mul, omegaRoot_pow_self hq, one_pow]
  rw [← zpow_natCast, omegaRoot_zpow_eq_one_iff hp] at hpow
  have hdvd : p ∣ j * q := Int.natCast_dvd_natCast.mp hpow
  have hpj : p ∣ j := hcop.dvd_of_dvd_mul_right hdvd
  have hle : p ≤ j := Nat.le_of_dvd (by omega) hpj
  omega

/-- Injectivity of `vandermondeNodes ps` when the moduli in `ps` are pairwise coprime. -/
theorem pairwise_ne_vandermondeNodes (ps : List ℕ)
    (hcop : ps.Pairwise Nat.Coprime) :
    Function.Injective (vandermondeNodes ps) := by
  intro r₁ r₂ h
  cases r₁ with
  | none =>
    cases r₂ with
    | none => rfl
    | some dk =>
      rcases dk with ⟨d, k⟩
      simp only [vandermondeNodes] at h
      exact absurd h.symm (omegaRoot_pow_ne_one (by omega) (by have := k.isLt; omega))
  | some bi =>
    rcases bi with ⟨b, i⟩
    cases r₂ with
    | none =>
      simp only [vandermondeNodes] at h
      exact absurd h (omegaRoot_pow_ne_one (by omega) (by have := i.isLt; omega))
    | some dk =>
      rcases dk with ⟨d, k⟩
      simp only [vandermondeNodes] at h
      by_cases hbd : b = d
      · subst hbd
        have hi := omegaRoot_pow_injOn (by omega) (by have := i.isLt; omega)
          (by omega) (by have := k.isLt; omega) h
        have hik : i = k := Fin.ext (by omega)
        subst hik
        rfl
      · have hcop_bd : Nat.Coprime ps[b] ps[d] := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbd) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hcop) b.val d.val b.isLt d.isLt hlt
          · exact ((List.pairwise_iff_getElem.mp hcop) d.val b.val d.isLt b.isLt hgt).symm
        exact absurd h (omegaRoot_pow_ne_of_coprime hcop_bd (by omega)
          (by have := i.isLt; omega) (by omega) (by have := k.isLt; omega))

/-- Nonvanishing of `det (complexV ps)` when the moduli in `ps` are pairwise coprime. -/
theorem det_complexV_ne_zero (ps : List ℕ) (hcop : ps.Pairwise Nat.Coprime) :
    ((complexV ps).submatrix (bandIdxEquiv ps).symm id).det ≠ 0 := by
  have hV : (complexV ps).submatrix (bandIdxEquiv ps).symm id =
      _root_.Matrix.vandermonde (vandermondeNodes ps ∘ (bandIdxEquiv ps).symm) := by
    ext ℓ m
    simp only [_root_.Matrix.submatrix_apply, _root_.Matrix.vandermonde_apply,
      Function.comp_apply, id_eq]
    exact complexV_eq_vandermonde_nodes ps ((bandIdxEquiv ps).symm ℓ) m
  rw [hV, _root_.Matrix.det_vandermonde_ne_zero_iff]
  exact (pairwise_ne_vandermondeNodes ps hcop).comp (bandIdxEquiv ps).symm.injective

/-- Nonvanishing of `det (complexU ps)` whenever all moduli in `ps` are positive. -/
theorem det_complexU_ne_zero (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p) :
    (complexU ps).det ≠ 0 := by
  intro hdet0
  obtain ⟨x, hx0, hmul⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hx_none : x none = 0 := by
    have hrow := congrFun hmul none
    rw [_root_.Matrix.mulVec, dotProduct, Fintype.sum_option] at hrow
    simp only [complexU, _root_.Matrix.of_apply, one_mul, zero_mul, Finset.sum_const_zero,
      add_zero, Pi.zero_apply] at hrow
    exact hrow
  have hx_some : ∀ b : Fin ps.length, ∀ k : Fin (ps[b] - 1), x (some ⟨b, k⟩) = 0 := by
    intro b
    have hpb : 0 < ps[b] := hps ps[b] (List.getElem_mem _)
    have hpb0 : (ps[b] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpb.ne'
    let xb : Fin (ps[b] - 1) → ℂ := fun k => (omegaRoot ps[b])⁻¹ ^ (k.val + 1) * x (some ⟨b, k⟩)
    let Vb : _root_.Matrix (Fin (ps[b] - 1)) (Fin (ps[b] - 1)) ℂ :=
      _root_.Matrix.vandermonde fun i : Fin (ps[b] - 1) => (omegaRoot ps[b])⁻¹ ^ (i.val + 1)
    have hVb_mul : Vb.transpose *ᵥ xb = 0 := by
      ext i
      have hrow := congrFun hmul (some ⟨b, i⟩)
      rw [_root_.Matrix.mulVec, dotProduct, Fintype.sum_option, hx_none, mul_zero,
        zero_add] at hrow
      have hsplit : (∑ y : Σ d : Fin ps.length, Fin (ps[d] - 1),
          complexU ps (some ⟨b, i⟩) (some y) * x (some y)) =
          (ps[b] : ℂ)⁻¹ *
            ∑ k : Fin (ps[b] - 1),
              ((omegaRoot ps[b])⁻¹ ^ (k.val + 1)) ^ (i.val : ℕ) * xb k := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single b]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [complexU, _root_.Matrix.of_apply, ↓reduceDIte, xb]
          have heq : omegaRoot ps[b] ^ (-((i.val + 1 : ℤ) * (k.val + 1 : ℤ))) =
              (omegaRoot ps[b])⁻¹ ^ ((i.val + 1) * (k.val + 1)) := by
            rw [zpow_neg, ← inv_zpow, ← zpow_natCast]
            push_cast
            rfl
          have hpow : (omegaRoot ps[b])⁻¹ ^ ((i.val + 1) * (k.val + 1)) =
              ((omegaRoot ps[b])⁻¹ ^ (k.val + 1)) ^ i.val *
                (omegaRoot ps[b])⁻¹ ^ (k.val + 1) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
          rw [heq, hpow]
          ring
        · intro d _ hdb
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [complexU, _root_.Matrix.of_apply]
          split_ifs with h
          · exact absurd h.symm hdb
          · exact zero_mul _
        · intro hbmem
          exact absurd (Finset.mem_univ b) hbmem
      rw [hsplit, Pi.zero_apply] at hrow
      have hcoeff_ne : (ps[b] : ℂ)⁻¹ ≠ 0 := inv_ne_zero hpb0
      have hsum0 : (∑ k : Fin (ps[b] - 1),
          ((omegaRoot ps[b])⁻¹ ^ (k.val + 1)) ^ (i.val : ℕ) * xb k) = 0 :=
        (mul_eq_zero.mp hrow).resolve_left hcoeff_ne
      simpa only [Vb, _root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply,
        _root_.Matrix.vandermonde_apply, Pi.zero_apply] using hsum0
    have hVb_det : Vb.transpose.det ≠ 0 := by
      rw [_root_.Matrix.det_transpose, _root_.Matrix.det_vandermonde_ne_zero_iff]
      intro i₁ i₂ h
      exact Fin.ext (by
        have := (Complex.isPrimitiveRoot_exp _ hpb.ne').inv.pow_inj
          (by have := i₁.isLt; omega) (by have := i₂.isLt; omega) h
        omega)
    have hxb0 : xb = 0 := by
      by_contra hxb_ne
      exact hVb_det (_root_.Matrix.exists_mulVec_eq_zero_iff.mp ⟨xb, hxb_ne, hVb_mul⟩)
    intro k
    have hxk := congrFun hxb0 k
    simp only [xb, Pi.zero_apply, mul_eq_zero] at hxk
    exact hxk.resolve_left (pow_ne_zero _ (inv_ne_zero (Complex.exp_ne_zero _)))
  exact hx0 (funext fun r => match r with | none => hx_none | some ⟨b, k⟩ => hx_some b k)

/-- Nonvanishing determinant of `residueAggMatrixSq ps ℂ` for pairwise coprime positive moduli. -/
theorem det_residueAggMatrixSq_complex_ne_zero (ps : List ℕ)
    (hps : ∀ p ∈ ps, 0 < p) (hcop : ps.Pairwise Nat.Coprime) :
    (residueAggMatrixSq ps ℂ).det ≠ 0 := by
  have hsub : residueAggMatrixSq ps ℂ =
      (complexU ps).submatrix (bandIdxEquiv ps).symm (bandIdxEquiv ps).symm *
        (complexV ps).submatrix (bandIdxEquiv ps).symm id := by
    ext i j
    rw [residueAggMatrixSq, _root_.Matrix.submatrix_apply, residueAggMatrix_eq_U_mul_V ps hps,
      _root_.Matrix.mul_apply, _root_.Matrix.mul_apply]
    exact (Equiv.sum_comp (bandIdxEquiv ps).symm fun r =>
      complexU ps ((bandIdxEquiv ps).symm i) r * complexV ps r j).symm
  rw [hsub, _root_.Matrix.det_mul, _root_.Matrix.det_submatrix_equiv_self]
  exact mul_ne_zero (det_complexU_ne_zero ps hps) (det_complexV_ne_zero ps hcop)

/-- Invertibility of `residueAggMatrixSq ps ℚ` for pairwise coprime positive moduli. -/
theorem isUnit_det_residueAggMatrixSq_rat (ps : List ℕ)
    (hps : ∀ p ∈ ps, 0 < p) (hcop : ps.Pairwise Nat.Coprime) :
    IsUnit (residueAggMatrixSq ps ℚ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  have hcast : ((residueAggMatrixSq ps ℚ).map (Rat.castHom ℂ)).det =
      ((residueAggMatrixSq ps ℚ).det : ℂ) := by
    simpa only [RingHom.mapMatrix_apply, Rat.coe_castHom] using
      ((Rat.castHom ℂ).map_det (residueAggMatrixSq ps ℚ)).symm
  have hmap : (residueAggMatrixSq ps ℚ).map (Rat.castHom ℂ) = residueAggMatrixSq ps ℂ :=
    map_residueAggMatrixSq (Rat.castHom ℂ) (map_zero _) (map_one _) ps
  rw [hmap, hdet0, Rat.cast_zero] at hcast
  exact det_residueAggMatrixSq_complex_ne_zero ps hps hcop hcast

/-- Invertibility of `residueAggMatrixSq ps ℚ` for a duplicate-free list of primes. -/
theorem isUnit_det_residueAggMatrixSq_of_primes (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) (hnodup : ps.Nodup) :
    IsUnit (residueAggMatrixSq ps ℚ).det := by
  refine isUnit_det_residueAggMatrixSq_rat ps (fun p hp => (hprime p hp).pos) ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hp_i := hprime ps[i] (List.getElem_mem hi)
  have hp_j := hprime ps[j] (List.getElem_mem hj)
  have hne : ps[i] ≠ ps[j] := fun heq => absurd (List.Nodup.getElem_inj_iff hnodup |>.mp heq) hij.ne
  exact (Nat.coprime_primes hp_i hp_j).mpr hne

/-- Uniqueness of reconstruction over `ℚ` from total sum and nonzero prime residue aggregates. -/
theorem reconstruct_eq_of_mulVec_eq_rat (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) (hnodup : ps.Nodup)
    {f₁ f₂ : Fin (residueAggSize ps) → ℚ}
    (hEq : residueAggMatrix ps ℚ *ᵥ f₁ = residueAggMatrix ps ℚ *ᵥ f₂) :
    f₁ = f₂ := by
  have hsq : residueAggMatrixSq ps ℚ *ᵥ f₁ = residueAggMatrixSq ps ℚ *ᵥ f₂ := by
    ext i
    exact congrFun hEq ((bandIdxEquiv ps).symm i)
  have hdiff : residueAggMatrixSq ps ℚ *ᵥ (f₁ - f₂) = 0 := by
    rw [_root_.Matrix.mulVec_sub, hsq, sub_self]
  have hzero : f₁ - f₂ = 0 := by
    by_contra hne
    exact (isUnit_det_residueAggMatrixSq_of_primes ps hprime hnodup).ne_zero
      (_root_.Matrix.exists_mulVec_eq_zero_iff.mp ⟨f₁ - f₂, hne, hdiff⟩)
  exact sub_eq_zero.mp hzero

/-- Unique reconstruction of `ℕ`-valued functions from total sum and nonzero prime residue
aggregates. -/
theorem reconstruct_nat_of_aggregates_eq (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) (hnodup : ps.Nodup)
    (f₁ f₂ : Fin (residueAggSize ps) → ℕ)
    (hsum : ∑ ℓ, f₁ ℓ = ∑ ℓ, f₂ ℓ)
    (hmod : ∀ (b : Fin ps.length) (r : ℕ), 1 ≤ r → r < ps[b] →
      ∑ ℓ ∈ (Finset.univ : Finset (Fin (residueAggSize ps))).filter
          (fun ℓ : Fin (residueAggSize ps) => ℓ.val % ps[b] = r), f₁ ℓ =
        ∑ ℓ ∈ (Finset.univ : Finset (Fin (residueAggSize ps))).filter
          (fun ℓ : Fin (residueAggSize ps) => ℓ.val % ps[b] = r), f₂ ℓ) :
    f₁ = f₂ := by
  have hmul : residueAggMatrix ps ℚ *ᵥ (fun ℓ => (f₁ ℓ : ℚ)) =
      residueAggMatrix ps ℚ *ᵥ (fun ℓ => (f₂ ℓ : ℚ)) := by
    ext b_idx
    cases b_idx with
    | none =>
      simp only [_root_.Matrix.mulVec, dotProduct, residueAggMatrix, _root_.Matrix.of_apply,
        one_mul]
      exact_mod_cast hsum
    | some bi =>
      rcases bi with ⟨b, i⟩
      simp only [_root_.Matrix.mulVec, dotProduct, residueAggMatrix, _root_.Matrix.of_apply,
        ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      exact_mod_cast hmod b (i.val + 1) (by omega) (by have := i.isLt; omega)
  have hrat := reconstruct_eq_of_mulVec_eq_rat ps hprime hnodup hmul
  funext ℓ
  exact_mod_cast congrFun hrat ℓ

end Cslib.Matrix
