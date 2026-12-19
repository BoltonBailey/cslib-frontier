/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic

import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.ArtinSchreierOrderings
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Unique Ordering and Quadratic Algebraic Closure of Real-Closed Fields

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the canonical linear order on a real-closed field `R` (`0 ≤ x ↔ IsSquare x`) and
the Euler–Lagrange–Artin–Schreier theorem that `QuadraticAlgebra R (-1) 0` is algebraically closed
(via Laplace's symmetric-polynomial induction).

## Main results

* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_unique_isOrdering`: unique
  ordering `Subsemiring.sumSq R` (all squares) on every real-closed field `R`.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_exists_linearOrder`: induced
  canonical strictly ordered ring structure (`0 ≤ x ↔ IsSquare x`) on every real-closed field.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isAlgClosed_quadraticAlgebra_neg_one`:
  Euler–Lagrange–Artin–Schreier theorem that `QuadraticAlgebra R (-1) 0` is algebraically closed
  whenever `IsRealClosed R`.

## References

* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

open scoped BigOperators

universe u

/-- **Unique Ordering on a Real-Closed Field:** on every `[IsRealClosed R]`, sums of squares
coincide with squares and `Subsemiring.sumSq R` is the unique ordering on `R`. -/
theorem isRealClosed_unique_isOrdering (R : Type u) [Field R] [IsRealClosed R] :
    (Subsemiring.sumSq R).IsOrdering ∧
      (∀ a : R, IsSumSq a ↔ IsSquare a) ∧
      ∀ P : Subsemiring R, P.IsOrdering ↔ P = Subsemiring.sumSq R := by
  have hFR : IsFormallyReal R := (isFormallyReal_iff_isSemireal R).mpr inferInstance
  have hpre : (Subsemiring.sumSq R).IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le le_rfl
      (by simpa [Subsemiring.mem_sumSq] using IsSemireal.not_isSumSq_neg_one R)
  have hspan : (Subsemiring.sumSq R).IsSpanning := by
    rw [Subsemiring.isSpanning_def]
    exact fun a => (IsRealClosed.isSquare_or_isSquare_neg a).imp
      (fun h => Subsemiring.mem_sumSq.mpr h.isSumSq)
      (fun h => Subsemiring.mem_sumSq.mpr h.isSumSq)
  have hord : (Subsemiring.sumSq R).IsOrdering :=
    ⟨hspan, hpre.support_ne_top, fun h => by
      rcases mul_eq_zero.mp (Subsemiring.isPointed_def.mp hpre.isPointed h.1 h.2) with rfl | rfl <;>
        simp⟩
  refine ⟨hord, fun a => ⟨fun ha => (IsRealClosed.isSquare_or_isSquare_neg a).elim id fun h =>
      (IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg ha h.isSumSq) ▸ IsSquare.zero,
    IsSquare.isSumSq⟩, fun P => ⟨fun hP => ?_, fun h => h ▸ hord⟩⟩
  ext a
  refine ⟨fun ha => (Subsemiring.isSpanning_def.mp hspan a).elim id fun h =>
      (Subsemiring.isPointed_def.mp hP.isPreordering.isPointed ha
        (hP.isPreordering.sumSq_le h)) ▸ (Subsemiring.sumSq R).zero_mem,
    fun ha => hP.isPreordering.sumSq_le ha⟩

/-- Every real-closed field `R` (`IsRealClosed R`) carries a canonical linear order making it a
strictly ordered ring (`0 ≤ x ↔ IsSquare x`). -/
theorem isRealClosed_exists_linearOrder (R : Type u) [Field R] [IsRealClosed R] :
    ∃ (instLO : LinearOrder R),
      let _ : LinearOrder R := instLO
      IsStrictOrderedRing R ∧ ∀ x : R, 0 ≤ x ↔ IsSquare x := by
  have hord := (isRealClosed_unique_isOrdering R).1
  let _ : DecidablePred (· ∈ (Subsemiring.sumSq R).toAddSubmonoid) := Classical.decPred _
  let instLO : LinearOrder R :=
    LinearOrder.ofAddSubmonoid hord.isPreordering.isPointed hord.isSpanning
  let _ : LinearOrder R := instLO
  have _ : IsOrderedRing R := IsOrderedRing.ofSubsemiring hord.isPreordering.isPointed
  exact ⟨instLO, IsOrderedRing.toIsStrictOrderedRing R, fun _ => IsRealClosed.nonneg_iff_isSquare⟩

private abbrev QuadC (R : Type u) [Field R] : Type u :=
  QuadraticAlgebra R (-1) 0

private local instance fact_not_isSquare_neg_one {R : Type u} [Field R] [IsRealClosed R] :
    Fact (¬ IsSquare (-1 : R)) :=
  ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩

private abbrev ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

private noncomputable def polyMapCoeff {A B : Type*} [Semiring A] [Semiring B]
    (f : A → B) (hf0 : f 0 = 0) (p : Polynomial A) : Polynomial B :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f hf0 (AddMonoidAlgebra.coeff p))

private theorem coeff_polyMapCoeff {A B : Type*} [Semiring A] [Semiring B]
    (f : A → B) (hf0 : f 0 = 0) (p : Polynomial A) (d : ℕ) :
    (polyMapCoeff f hf0 p).coeff d = f (p.coeff d) :=
  Finsupp.mapRange_apply (hf := hf0)

private theorem exists_sq_eq_quadraticAlgebra_neg_one {R : Type u} [Field R] [IsRealClosed R]
    (z : QuadC R) : ∃ w : QuadC R, w ^ 2 = z := by
  obtain ⟨instLO, instSOR, h0le⟩ := isRealClosed_exists_linearOrder R
  let _ : LinearOrder R := instLO
  let _ : IsStrictOrderedRing R := instSOR
  have hsq_pos : ∀ x : R, 0 ≤ x → ∃ t : R, 0 ≤ t ∧ t ^ 2 = x := fun x hx =>
    let ⟨t, ht⟩ := (h0le x).mp hx
    ⟨|t|, abs_nonneg t, by rw [sq_abs, sq, ht]⟩
  rcases z with ⟨a, b⟩
  obtain ⟨r, hr0, hr2⟩ := hsq_pos (a ^ 2 + b ^ 2) (by positivity)
  have ⟨hrna, hra⟩ :=
    abs_le.mp <| (sq_le_sq₀ (abs_nonneg a) hr0).mp (by linarith [sq_abs a, sq_nonneg b])
  obtain ⟨u, hu0, hu2⟩ := hsq_pos ((r + a) / 2) (div_nonneg (by linarith) two_pos.le)
  obtain ⟨v, hv0, hv2⟩ := hsq_pos ((r - a) / 2) (div_nonneg (by linarith) two_pos.le)
  have h2uv_sq : (2 * u * v) ^ 2 = b ^ 2 := by
    have h4 : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [h4, hu2, hv2]
    field_simp [two_pos.ne']
    linarith
  have hre : u * u + -1 * v * v = a := by
    have : u * u + -1 * v * v = u ^ 2 - v ^ 2 := by ring
    rw [this, hu2, hv2]
    field_simp [two_pos.ne']
    ring
  have h2uv_nn : 0 ≤ 2 * u * v := by positivity
  rcases le_total 0 b with hb | hb
  · refine ⟨⟨u, v⟩, QuadraticAlgebra.ext (by simpa [sq] using hre) ?_⟩
    simp only [sq, QuadraticAlgebra.im_mul]
    nlinarith
  · refine ⟨⟨u, -v⟩, QuadraticAlgebra.ext (by simpa [sq] using hre) ?_⟩
    simp only [sq, QuadraticAlgebra.im_mul]
    nlinarith

private theorem exists_root_quadratic_quadraticAlgebra_neg_one {R : Type u} [Field R]
    [IsRealClosed R] (s p : QuadC R) : ∃ z : QuadC R, z ^ 2 - s * z + p = 0 := by
  have h2ne : (2 : QuadC R) ≠ 0 := fun h0 =>
    two_ne_zero (show (2 : R) = 0 from congrArg QuadraticAlgebra.re h0)
  obtain ⟨w, hw⟩ := exists_sq_eq_quadraticAlgebra_neg_one ((s / 2) ^ 2 - p)
  refine ⟨s / 2 + w, ?_⟩
  calc (s / 2 + w) ^ 2 - s * (s / 2 + w) + p
      = w ^ 2 - ((s / 2) ^ 2 - p) + (s / 2 * 2 - s) * (s / 2 + w) := by ring
    _ = 0 := by rw [hw, sub_self, zero_add, div_mul_cancel₀ _ h2ne, sub_self, zero_mul]

private theorem laplace_polyC_coeff_isSymmetric {R : Type u} [CommRing R] (n : ℕ) (c : R) (d : ℕ) :
    ((∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
        (MvPolynomial.X p.1 + MvPolynomial.X p.2 +
          MvPolynomial.C c * MvPolynomial.X p.1 * MvPolynomial.X p.2))).coeff d).IsSymmetric := by
  intro σ
  let pairMap (τ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  have hmem : ∀ τ p, p ∈ ltPairs n → pairMap τ p ∈ ltPairs n := fun τ p hp => by
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [pairMap]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) fun h => hp.ne (τ.injective h.symm)
  have hinv : ∀ τ p, p ∈ ltPairs n → pairMap τ.symm (pairMap τ p) = p := fun τ p hp => by
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [pairMap]
    split_ifs <;> simp_all [lt_asymm]
  have hmap : (∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
      (MvPolynomial.X p.1 + MvPolynomial.X p.2 +
        MvPolynomial.C c * MvPolynomial.X p.1 * MvPolynomial.X p.2))).map
      (MvPolynomial.rename σ).toRingHom =
      ∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
        (MvPolynomial.X p.1 + MvPolynomial.X p.2 +
          MvPolynomial.C c * MvPolynomial.X p.1 * MvPolynomial.X p.2)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Finset.prod_bij (fun p _ => pairMap σ p) (fun p hp => hmem σ p hp)
      (fun p₁ hp₁ p₂ hp₂ h => by rw [← hinv σ p₁ hp₁, ← hinv σ p₂ hp₂, h])
      (fun q hq => ⟨pairMap σ.symm q, hmem σ.symm q hq, hinv σ.symm q hq⟩) fun p _ => ?_
    congr 2
    simp only [map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C, pairMap]
    split_ifs <;> ring
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    congrArg (fun q : Polynomial (MvPolynomial (Fin n) R) => q.coeff d) hmap

private theorem eval_esymmAlgEquiv_symm_eq {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {n : ℕ} {α : Fin n → L} {eVals : Fin n → R}
    (hesymm : ∀ j : Fin n,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) = algebraMap R L (eVals j))
    (P : MvPolynomial (Fin n) R) (hP : P.IsSymmetric) :
    algebraMap R L (MvPolynomial.eval eVals
        ((MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨P, hP⟩)) =
      MvPolynomial.aeval α P := by
  let eSym := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  let Q := eSym.symm ⟨P, hP⟩
  have hQ : MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) R (j.val + 1)) Q = P :=
    (MvPolynomial.esymmAlgHom_apply Q).symm.trans
      (congrArg Subtype.val (eSym.apply_symm_apply ⟨P, hP⟩))
  have hcomp : (Algebra.ofId R L).comp (MvPolynomial.aeval eVals) =
      (MvPolynomial.aeval α).comp
        (MvPolynomial.aeval fun j : Fin n => MvPolynomial.esymm (Fin n) R (j.val + 1)) :=
    MvPolynomial.algHom_ext fun j => by simpa using (hesymm j).symm
  simpa only [← MvPolynomial.aeval_eq_eval, AlgHom.comp_apply, Algebra.ofId_apply, hQ] using
    AlgHom.congr_fun hcomp Q

private theorem laplace_pair_poly_exists {R L : Type*} [Field R] [Field L] [Algebra R L]
    {n : ℕ} (f : Polynomial R) (α : Fin n → L)
    (hesymm : ∀ j : Fin n,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) =
        algebraMap R L ((-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))))
    (c : R) :
    ∃ Gc : Polynomial R, Gc.Monic ∧ Gc.natDegree = (ltPairs n).card ∧
      Gc.map (algebraMap R L) =
        ∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
            (α p.1 + α p.2 + algebraMap R L c * (α p.1 * α p.2))) := by
  let polyC : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
      (MvPolynomial.X p.1 + MvPolynomial.X p.2 +
        MvPolynomial.C c * MvPolynomial.X p.1 * MvPolynomial.X p.2))
  have hsymm : ∀ d : ℕ, (polyC.coeff d).IsSymmetric := laplace_polyC_coeff_isSymmetric n c
  let eSym := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  let eVals : Fin n → R := fun j => (-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))
  classical
  let φCoeff : MvPolynomial (Fin n) R → R := fun P =>
    if h : P.IsSymmetric then MvPolynomial.eval eVals (eSym.symm ⟨P, h⟩) else 0
  have hφ0 : φCoeff 0 = 0 := by
    have h0 : (⟨0, MvPolynomial.IsSymmetric.zero⟩ : MvPolynomial.symmetricSubalgebra (Fin n) R) =
        0 := rfl
    simp only [φCoeff, MvPolynomial.IsSymmetric.zero, ↓reduceDIte, h0, map_zero]
  let Gc : Polynomial R := polyMapCoeff φCoeff hφ0 polyC
  have hGc_map : Gc.map (algebraMap R L) =
      ∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
        (α p.1 + α p.2 + algebraMap R L c * (α p.1 * α p.2))) := by
    have hmap_polyC : polyC.map (MvPolynomial.aeval α).toRingHom =
        ∏ p ∈ ltPairs n, (Polynomial.X - Polynomial.C
          (α p.1 + α p.2 + algebraMap R L c * (α p.1 * α p.2))) := by
      simp only [polyC, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 2
      simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      ring
    rw [← hmap_polyC]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    change (Gc.map (algebraMap R L)).coeff d = (polyC.map (MvPolynomial.aeval α).toRingHom).coeff d
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_polyMapCoeff]
    simp only [φCoeff, hsymm d, ↓reduceDIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact eval_esymmAlgEquiv_symm_eq hesymm (polyC.coeff d) (hsymm d)
  refine ⟨Gc, (Polynomial.monic_map_iff (f := algebraMap R L)).mp (hGc_map ▸
      Polynomial.monic_prod_of_monic (ltPairs n) _ fun _ _ => Polynomial.monic_X_sub_C _),
    ?_, hGc_map⟩
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap R L).injective, hGc_map,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

private theorem splits_prod_and_esymm_of_monic {R L : Type*} [Field R] [Field L] [IsAlgClosed L]
    [Algebra R L] {n : ℕ} (f : Polynomial R) (hfmonic : f.Monic) (hdeg : f.natDegree = n) :
    ∃ α : Fin n → L,
      f.map (algebraMap R L) = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) ∧
      ∀ j : Fin n, MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) =
        algebraMap R L ((-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))) := by
  have hfL_monic : (f.map (algebraMap R L)).Monic := hfmonic.map _
  have hfL_deg : (f.map (algebraMap R L)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap R L).injective, hdeg]
  have hrl_len : (f.map (algebraMap R L)).roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hfL_deg]
  let α : Fin n → L := fun i => (f.map (algebraMap R L)).roots.toList[i.val]'(by omega)
  have hroots_eq : (f.map (algebraMap R L)).roots = Finset.univ.val.map α := by
    rw [← Multiset.coe_toList (f.map (algebraMap R L)).roots]
    conv_lhs => rw [show (f.map (algebraMap R L)).roots.toList = (List.finRange n).map α from
      List.ext_getElem (by simp [hrl_len]) (fun i _ _ => by simp [α])]
    rfl
  refine ⟨α, ?_, fun j => ?_⟩
  · have hsp := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := f.map (algebraMap R L)) IsAlgClosed.card_roots_eq_natDegree
    rw [hfL_monic.leadingCoeff, map_one, one_mul, hroots_eq] at hsp
    rw [← hsp, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  · have hvieta := Polynomial.coeff_eq_esymm_roots_of_card (p := f.map (algebraMap R L))
      IsAlgClosed.card_roots_eq_natDegree (k := n - (j.val + 1)) (by
        rw [hfL_deg]
        omega)
    rw [hfL_deg, hfL_monic.leadingCoeff, one_mul, hroots_eq,
      Nat.sub_sub_self (Nat.succ_le_of_lt j.isLt), Polynomial.coeff_map] at hvieta
    have hmul := congrArg (fun x : L => (-1 : L) ^ (j.val + 1) * x) hvieta
    simp only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] at hmul
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hmul, map_mul, map_pow, map_neg, map_one]

private theorem exists_root_quadraticAlgebra_of_pair_collision {R : Type u} [Field R]
    [IsRealClosed R] {n : ℕ} (f : Polynomial R) (α : Fin n → AlgebraicClosure (QuadC R))
    (hfL_prod : f.map ((algebraMap (QuadC R) _).comp (algebraMap R _)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)))
    {i j : Fin n} {c₁ c₂ : R} {w₁ w₂ : QuadC R} (hcne : c₁ ≠ c₂)
    (h1 : α i + α j + algebraMap (QuadC R) _ (algebraMap R _ c₁) * (α i * α j) =
      algebraMap (QuadC R) _ w₁)
    (h2 : α i + α j + algebraMap (QuadC R) _ (algebraMap R _ c₂) * (α i * α j) =
      algebraMap (QuadC R) _ w₂) :
    ∃ z : QuadC R, Polynomial.aeval z f = 0 := by
  let ιRC : R →+* QuadC R := algebraMap R (QuadC R)
  let ιCL : QuadC R →+* AlgebraicClosure (QuadC R) := algebraMap (QuadC R) _
  have hneC : ιRC (c₁ - c₂) ≠ 0 := fun h0 =>
    sub_ne_zero.mpr hcne (ιRC.injective (h0.trans (map_zero ιRC).symm))
  have hneL : ιCL (ιRC (c₁ - c₂)) ≠ 0 := fun h0 =>
    hneC (ιCL.injective (h0.trans (map_zero ιCL).symm))
  let prodC : QuadC R := (ιRC (c₁ - c₂))⁻¹ * (w₁ - w₂)
  have hprod_eq : α i * α j = ιCL prodC := by
    apply mul_left_cancel₀ hneL
    have hdiff : ιCL (ιRC (c₁ - c₂)) * (α i * α j) = ιCL (w₁ - w₂) := by
      simp only [map_sub]
      linear_combination h1 - h2
    rw [hdiff, ← map_mul, show ιRC (c₁ - c₂) * prodC = w₁ - w₂ by
      simp only [prodC, ← mul_assoc, mul_inv_cancel₀ hneC, one_mul]]
  let sumC : QuadC R := w₁ - ιRC c₁ * prodC
  have hsum_eq : α i + α j = ιCL sumC := by
    simp only [sumC, map_sub, map_mul, ← hprod_eq]
    linear_combination h1
  obtain ⟨z, hz⟩ := exists_root_quadratic_quadraticAlgebra_neg_one sumC prodC
  have hquadL : (ιCL z - α i) * (ιCL z - α j) = 0 := by
    have h0 : ιCL (z ^ 2 - sumC * z + prodC) = 0 := by rw [hz, map_zero]
    simp only [map_add, map_sub, map_pow, map_mul, ← hsum_eq, ← hprod_eq] at h0
    linear_combination h0
  have hrootL : (f.map (ιCL.comp ιRC)).eval (ιCL z) = 0 := by
    rw [hfL_prod, Polynomial.eval_prod]
    rcases mul_eq_zero.mp hquadL with hfst | hsnd
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_eq_zero.mp hfst])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sub_eq_zero.mp hsnd])
  refine ⟨z, ιCL.injective ?_⟩
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂ f ιRC ιCL z, ← Polynomial.eval_map, hrootL,
    map_zero]

private theorem exists_root_quadraticAlgebra_of_monic {R : Type u} [Field R] [IsRealClosed R]
    (k : ℕ) :
    ∀ (m : ℕ), Odd m → ∀ (f : Polynomial R), f.Monic → f.natDegree = 2 ^ k * m →
      ∃ z : QuadC R, Polynomial.aeval z f = 0 := by
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  induction k with
  | zero =>
    intro m hm f _ hdeg
    obtain ⟨x, hx⟩ :=
      IsRealClosed.exists_isRoot_of_odd_natDegree (f := f) (by simpa [hdeg] using hm)
    exact ⟨algebraMap R (QuadC R) x,
      by rw [Polynomial.aeval_def, Polynomial.eval₂_at_apply, hx, map_zero]⟩
  | succ k ih =>
    intro m hm f hfmonic hdeg
    let n : ℕ := 2 ^ (k + 1) * m
    let L := AlgebraicClosure (QuadC R)
    let ιRL : R →+* L := (algebraMap (QuadC R) L).comp (algebraMap R (QuadC R))
    let _ : Algebra R L := ιRL.toAlgebra
    obtain ⟨α, hfL_prod, hesymm_R⟩ := splits_prod_and_esymm_of_monic (L := L) f hfmonic hdeg
    have hn_eq : n = 2 * (2 ^ k * m) := by ring
    have hpairs_card : (ltPairs n).card = 2 ^ k * (m * (n - 1)) := by
      have hcard : (ltPairs n).card = n.choose 2 := by
        simpa only [ltPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
          Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
      rw [hcard, Nat.choose_two_right, hn_eq]
      have : 2 * (2 ^ k * m) * (2 * (2 ^ k * m) - 1) =
          2 * (2 ^ k * (m * (2 * (2 ^ k * m) - 1))) := by ring
      omega
    have hodd_pair : Odd (m * (n - 1)) := hm.mul <| by
      have hm1 : 1 ≤ m := by
        obtain ⟨s, rfl⟩ := hm
        omega
      have : 1 ≤ 2 ^ k * m := Nat.mul_le_mul (Nat.one_le_pow k 2 (by decide)) hm1
      exact ⟨2 ^ k * m - 1, by omega⟩
    have hpair_of_c : ∀ c : R, ∃ p ∈ ltPairs n, ∃ w : QuadC R,
        α p.1 + α p.2 + ιRL c * (α p.1 * α p.2) = algebraMap (QuadC R) L w := fun c => by
      obtain ⟨Gc, hGc_monic, hGc_deg, hGc_map⟩ := laplace_pair_poly_exists f α hesymm_R c
      obtain ⟨w, hw⟩ := ih (m * (n - 1)) hodd_pair Gc hGc_monic (hGc_deg.trans hpairs_card)
      have hevL : (Gc.map (algebraMap R L)).eval (algebraMap (QuadC R) L w) = 0 := by
        change (Gc.map ιRL).eval (algebraMap (QuadC R) L w) = 0
        rw [Polynomial.eval_map,
          ← Polynomial.hom_eval₂ Gc (algebraMap R (QuadC R)) (algebraMap (QuadC R) L) w,
          ← Polynomial.aeval_def, hw, map_zero]
      rw [hGc_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hevL
      obtain ⟨p, hp, hpeq⟩ := hevL
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeq
      exact ⟨p, hp, w, hpeq.symm⟩
    choose pf hpf wf hwf using hpair_of_c
    obtain ⟨c₁, c₂, hcne, hpeq⟩ := Finite.exists_ne_map_eq_of_infinite pf
    exact exists_root_quadraticAlgebra_of_pair_collision f α hfL_prod hcne (hwf c₁)
      (by simpa only [hpeq, ιRL, RingHom.comp_apply] using hwf c₂)

/-- **Euler–Lagrange–Artin–Schreier Closure Theorem:** for every `[IsRealClosed R]`,
`QuadraticAlgebra R (-1) 0` (`= R(√(-1))`) is algebraically closed. -/
theorem isAlgClosed_quadraticAlgebra_neg_one (R : Type u) [Field R] [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    IsAlgClosed (QuadraticAlgebra R (-1) 0) := by
  let C := QuadraticAlgebra R (-1) 0
  refine IsAlgClosed.of_exists_root C fun h hmonic hirr => ?_
  let conj : C →+* C := (QuadraticAlgebra.starAlgEquiv (R := R) (a := -1) (b := 0)).toRingHom
  have hconj_invol : ∀ z : C, conj (conj z) = z := star_star
  let H : Polynomial C := h * h.map conj
  have hH_conj : H.map conj = H := by
    have hcc : (h.map conj).map conj = h := by
      rw [Polynomial.map_map, show conj.comp conj = RingHom.id C from RingHom.ext hconj_invol,
        Polynomial.map_id]
    dsimp only [H]
    rw [Polynomial.map_mul, hcc, mul_comm]
  have hH_im0 : ∀ d : ℕ, (H.coeff d).im = 0 := fun d => by
    have hc : conj (H.coeff d) = H.coeff d := by
      simpa only [Polynomial.coeff_map] using congrArg (fun p : Polynomial C => p.coeff d) hH_conj
    have him : -(H.coeff d).im = (H.coeff d).im := by
      have h1 : (star (H.coeff d)).im = (H.coeff d).im := congrArg QuadraticAlgebra.im hc
      rwa [QuadraticAlgebra.im_star] at h1
    exact (mul_eq_zero.mp (by linear_combination -him : (2 : R) * (H.coeff d).im = 0)).resolve_left
      two_ne_zero
  let F : Polynomial R := polyMapCoeff QuadraticAlgebra.re rfl H
  have hF_map : F.map (algebraMap R C) = H := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    change (F.map (algebraMap R C)).coeff d = H.coeff d
    rw [Polynomial.coeff_map, coeff_polyMapCoeff]
    exact QuadraticAlgebra.ext rfl (hH_im0 d).symm
  have hF_monic : F.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap R C)).mp (hF_map ▸ hmonic.mul (hmonic.map conj))
  have hF_deg_pos : 0 < F.natDegree := by
    have hh_pos := hirr.natDegree_pos
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap R C).injective, hF_map,
      hmonic.natDegree_mul' (hmonic.map conj).ne_zero]
    omega
  obtain ⟨k, m, hm, hdeg⟩ := Nat.exists_eq_two_pow_mul_odd hF_deg_pos.ne'
  obtain ⟨z, hz⟩ := exists_root_quadraticAlgebra_of_monic k m hm F hF_monic hdeg
  have hHz : (h * h.map conj).eval z = 0 := by
    rw [← show H = h * h.map conj from rfl, ← hF_map, Polynomial.eval_map]
    exact hz
  rw [Polynomial.eval_mul] at hHz
  rcases mul_eq_zero.mp hHz with hz0 | hcz0
  · exact ⟨z, hz0⟩
  · refine ⟨conj z, ?_⟩
    have hev : conj (h.eval (conj z)) = (h.map conj).eval z := by
      rw [Polynomial.eval_map]
      simpa [RingHom.comp_id, hconj_invol] using Polynomial.hom_eval₂ h (RingHom.id C) conj (conj z)
    have h1 := congrArg conj (hev.trans hcz0)
    rwa [hconj_invol, map_zero] at h1

end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
