/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Cslib, bridge between `Polynomial.Truncated` and `Cslib.JetTable`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.StagedJetArithmetic
public import CslibFrontier.Foundations.Data.Polynomial.TruncatedAlgebra

/-!
# Bridge between `Polynomial.Truncated` and `Cslib.JetTable`

Connects the general quotient algebra `Polynomial.Truncated R r = R[T] / (T ^ r)` to the
univariate specializations `Cslib.JetTable r 1 R` (`R[z] / (z ^ r)`) and `Cslib.JetTable 1 r R`
(`R[V] / (V ^ r)`) from `StagedJetArithmetic.lean`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Truncated.equivJetTableR1`: ring isomorphism
  `Truncated R r ≃+* Cslib.JetTable r 1 R`.
* `Cslib.ForMathlib.Polynomial.Truncated.equivJetTable1R`: ring isomorphism
  `Truncated R r ≃+* Cslib.JetTable 1 r R`.

## Main results

* `Cslib.ForMathlib.Polynomial.Truncated.equivJetTableR1_mk`: `equivJetTableR1` sends `mk r p` to
  `Cslib.JetTable.ofPolyZ r 1 p`.
* `Cslib.ForMathlib.Polynomial.Truncated.equivJetTable1R_mk`: `equivJetTable1R` sends `mk r p` to
  `Cslib.JetTable.ofPolyVPolyZ 1 r (p.map Polynomial.C)`.
-/

public section

open scoped Polynomial
open Polynomial (C X Truncated)
open Polynomial.Truncated Finset Cslib

namespace Cslib.ForMathlib.Polynomial.Truncated

noncomputable section

variable {R : Type*} [CommRing R]

private def toJetTableR1Hom (R : Type*) [CommRing R] (r : ℕ) :
    Truncated R r →+* JetTable r 1 R :=
  Ideal.Quotient.lift (Ideal.span {(X : R[X]) ^ r}) (JetTable.ofPolyZ r 1) fun p hp => by
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hp
    ext j u
    simp only [JetTable.ofPolyZ_apply, JetTable.coe_zero]
    split_ifs
    · exact hp j.val j.isLt
    · rfl

private abbrev fromJetTableR1 (R : Type*) [CommRing R] (r : ℕ) (A : JetTable r 1 R) :
    Truncated R r :=
  mk r (∑ j : Fin r, C (A j 0) * X ^ (j : ℕ))

private theorem toJetTableR1Hom_mk (R : Type*) [CommRing R] (r : ℕ) (p : R[X]) :
    toJetTableR1Hom R r (mk r p) = JetTable.ofPolyZ r 1 p := by
  rw [toJetTableR1Hom, mk_apply, Ideal.Quotient.lift_mk]

private theorem coeff_sum_jetTableR1 {r : ℕ} (A : JetTable r 1 R) (j : Fin r) :
    (∑ k : Fin r, C (A k 0) * X ^ (k : ℕ)).coeff (j : ℕ) = A j 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext h.symm)
    simp only [hne, ↓reduceIte]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private theorem equivJetTableR1_left_inv (R : Type*) [CommRing R] (r : ℕ) (x : Truncated R r) :
    fromJetTableR1 R r (toJetTableR1Hom R r x) = x := by
  induction x using induction_on with
  | hp p =>
    rw [fromJetTableR1, toJetTableR1Hom_mk, mk_eq_mk_iff]
    intro i hi
    simpa [JetTable.ofPolyZ_apply] using coeff_sum_jetTableR1 (JetTable.ofPolyZ r 1 p) ⟨i, hi⟩

private theorem equivJetTableR1_right_inv (R : Type*) [CommRing R] (r : ℕ) (A : JetTable r 1 R) :
    toJetTableR1Hom R r (fromJetTableR1 R r A) = A := by
  ext j u
  rw [fromJetTableR1, toJetTableR1Hom_mk, JetTable.ofPolyZ_apply, Fin.eq_zero u]
  simp only [Fin.val_zero, ↓reduceIte, coeff_sum_jetTableR1]

/-- Ring isomorphism between `Truncated R r` and `Cslib.JetTable r 1 R` (`R[z] / (z ^ r)`). -/
def equivJetTableR1 (R : Type*) [CommRing R] (r : ℕ) :
    Truncated R r ≃+* JetTable r 1 R where
  toFun := toJetTableR1Hom R r
  invFun := fromJetTableR1 R r
  left_inv := equivJetTableR1_left_inv R r
  right_inv := equivJetTableR1_right_inv R r
  map_mul' := (toJetTableR1Hom R r).map_mul
  map_add' := (toJetTableR1Hom R r).map_add

@[simp]
theorem equivJetTableR1_mk (r : ℕ) (p : R[X]) :
    equivJetTableR1 R r (mk r p) = JetTable.ofPolyZ r 1 p :=
  toJetTableR1Hom_mk R r p

@[simp]
theorem coeff_equivJetTableR1_symm {r : ℕ} (i : ℕ) (A : JetTable r 1 R) :
    coeff i ((equivJetTableR1 R r).symm A) = if h : i < r then A ⟨i, h⟩ 0 else 0 := by
  split_ifs with hi
  · have h2 : JetTable.ofPolyZ r 1 (toPoly ((equivJetTableR1 R r).symm A)) = A := by
      rw [← equivJetTableR1_mk, mk_toPoly, (equivJetTableR1 R r).apply_symm_apply]
    conv_rhs => rw [← h2, JetTable.ofPolyZ_apply]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, coeff_toPoly]
  · exact coeff_eq_zero_of_le (not_lt.mp hi) _

private def transposeEquiv (J ℓ : ℕ) (R : Type*) [CommRing R] :
    JetTable ℓ J R ≃+* JetTable J ℓ R where
  toFun := JetTable.transpose
  invFun := JetTable.transpose
  left_inv _ := JetTable.ext fun _ _ => rfl
  right_inv _ := JetTable.ext fun _ _ => rfl
  map_mul' := (JetTable.transpose (J := J) (ℓ := ℓ)).map_mul
  map_add' := (JetTable.transpose (J := J) (ℓ := ℓ)).map_add

/-- Ring isomorphism between `Truncated R r` and `Cslib.JetTable 1 r R` (`R[V] / (V ^ r)`). -/
def equivJetTable1R (R : Type*) [CommRing R] (r : ℕ) :
    Truncated R r ≃+* JetTable 1 r R :=
  (equivJetTableR1 R r).trans (transposeEquiv 1 r R)

@[simp]
theorem equivJetTable1R_mk (r : ℕ) (p : R[X]) :
    equivJetTable1R R r (mk r p) =
      JetTable.ofPolyVPolyZ 1 r (Polynomial.mapRingHom Polynomial.C p) := by
  rw [equivJetTable1R, RingEquiv.trans_apply, equivJetTableR1_mk]
  ext j u
  change JetTable.ofPolyZ r 1 p u j =
    (JetTable.ofPolyVPolyZ 1 r (Polynomial.map Polynomial.C p)) j u
  rw [JetTable.ofPolyZ_apply, JetTable.ofPolyVPolyZ_apply, Polynomial.coeff_map, Polynomial.coeff_C]

@[simp]
theorem coeff_equivJetTable1R_symm {r : ℕ} (i : ℕ) (A : JetTable 1 r R) :
    coeff i ((equivJetTable1R R r).symm A) =
      if h : i < r then A 0 ⟨i, h⟩ else 0 := by
  change coeff i ((equivJetTableR1 R r).symm A.transpose) = _
  rw [coeff_equivJetTableR1_symm]
  split_ifs <;> rfl

end

end Cslib.ForMathlib.Polynomial.Truncated
