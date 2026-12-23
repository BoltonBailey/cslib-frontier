/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.JordanCanonicalForm
import Mathlib.Dynamics.Newton
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Diagonalizability Criterion and All-Characteristic Jordan–Chevalley Decomposition

Split-squarefree minimal-polynomial characterization of matrix diagonalizability and C. Chevalley's
(1951) additive polynomial Jordan–Chevalley decomposition `A = S + N` in all characteristics
(including imperfect fields of characteristic `p`), with strictly zero `Real` or `Complex`
dependencies.

## Main results

- `IsGLDiagonalizable`: `K`-diagonalizability predicate (`∃ d, IsConj S (Matrix.diagonal d)`).
- `isGLDiagonalizable_iff_splits_squarefree_minpoly`: `S` is diagonalizable over `K` if and only
  if `minpoly K S` splits and is squarefree (in arbitrary characteristic).
- `jordan_chevalley_exists_poly`: whenever `A.charpoly.Splits`, there exist commuting
  `S` (diagonalizable) and `N` (`N ^ n = 0`) with `A = S + N`, realized as constant-free
  polynomials `S = P(A)` and `N = Q(A)` (`P.coeff 0 = Q.coeff 0 = 0`) that preserve the
  centralizer of `A`.
- `jordan_chevalley_existsUnique`: strict uniqueness (`∃!`) of the commuting
  diagonalizable-plus-nilpotent decomposition whenever `A.charpoly.Splits`, complementing
  Mathlib's `Module.End.exists_isNilpotent_isSemisimple` (which requires `[PerfectField K]`).

## Implementation notes

- Existence delegates to Mathlib's Newton–Raphson root lifting
  (`Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero`) over the separable split radical
  `∏ μ ∈ A.charpoly.roots.toFinset, (X - C μ)` inside `Algebra.adjoin K {A}`, followed by a
  constant-term adjustment modulo `minpoly K A` so `P.coeff 0 = Q.coeff 0 = 0` and
  `Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent` for `N ^ n = 0`.
- Uniqueness conjugates `S` to diagonal form `D` and applies Mathlib's
  `Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil` to each standard basis
  eigenvector of `D` (all characteristics, without `[PerfectField K]`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u

/-! ### Diagonalizability and the split-squarefree minimal polynomial criterion -/

/-- `K`-diagonalizability predicate: conjugacy (`IsConj`) to a diagonal matrix over `K`. -/
@[expose] def IsGLDiagonalizable {K : Type u} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ d : Fin n → K, IsConj S (Matrix.diagonal d)

section BlockDiagZero

variable {K : Type u} [Zero K]

private theorem matrixListBlockDiag_offDiag_zero
    (blocks : List (Σ r : ℕ, Matrix (Fin r) (Fin r) K))
    (hblocks : ∀ b ∈ blocks, ∀ i j : Fin b.fst, i ≠ j → b.snd i j = 0)
    {a c : Fin (blocks.map Sigma.fst).sum} (hac : a ≠ c) :
    matrixListBlockDiag blocks a c = 0 := by
  induction blocks with
  | nil => exact Fin.elim0 a
  | cons hd tl ih =>
    rcases hd with ⟨k, B⟩
    revert a c
    intro (a : Fin (k + (tl.map Sigma.fst).sum)) (c : Fin (k + (tl.map Sigma.fst).sum)) hac
    change (if ha : a.val < k then
        if hc : c.val < k then B ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < k then 0
        else matrixListBlockDiag tl
          ⟨a.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp ha) a.isLt⟩
          ⟨c.val - k, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hc) c.isLt⟩) = 0
    by_cases ha : a.val < k <;> by_cases hc : c.val < k
    · simp only [ha, hc, ↓reduceDIte]
      exact hblocks ⟨k, B⟩ List.mem_cons_self ⟨a.val, ha⟩ ⟨c.val, hc⟩
        (fun h => hac (Fin.ext (congrArg (Fin.val (n := k)) h)))
    · simp [ha, hc]
    · simp [ha, hc]
    · simp only [ha, hc, ↓reduceDIte]
      apply ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact hac (Fin.ext (by omega))

end BlockDiagZero

section CommRingHelpers

variable {K : Type u} [CommRing K] {n : ℕ}

private theorem aeval_diagonal (d : Fin n → K) (P : Polynomial K) :
    Polynomial.aeval (Matrix.diagonal d) P =
      Matrix.diagonal (fun i => Polynomial.eval (d i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.diagonal_add, Polynomial.eval_add]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
      Matrix.smul_mul, Matrix.one_mul, Polynomial.eval_monomial]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

private theorem aeval_units_conj (G : (Matrix (Fin n) (Fin n) K)ˣ)
    (A : Matrix (Fin n) (Fin n) K) (P : Polynomial K) :
    Polynomial.aeval (G.val * A * G⁻¹.val) P = G.val * Polynomial.aeval A P * G⁻¹.val := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, G.conj_pow,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

end CommRingHelpers

section FieldCriterion

variable {K : Type u} [Field K]

/-- All-characteristic split-squarefree minimal-polynomial criterion for diagonalizability. -/
theorem isGLDiagonalizable_iff_splits_squarefree_minpoly {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) :
    IsGLDiagonalizable S ↔ (minpoly K S).Splits ∧ Squarefree (minpoly K S) := by
  classical
  constructor
  · rintro ⟨d, hconj⟩
    rcases (isConj_iff_exists_units_conj _ _).mp hconj with ⟨G, hG⟩
    let R_set : Finset K := Finset.univ.image d
    let F : Polynomial K := ∏ μ ∈ R_set, (Polynomial.X - Polynomial.C μ)
    have hF_split : F.Splits :=
      Polynomial.Splits.prod fun μ _ => Polynomial.Splits.X_sub_C μ
    have hF_ann : Polynomial.aeval S F = 0 := by
      have hconj_aeval := aeval_units_conj G S F
      rw [hG, aeval_diagonal] at hconj_aeval
      have hdiag0 : Matrix.diagonal (fun i => Polynomial.eval (d i) F) = 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, F, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
        · simp [hij]
      rw [hdiag0] at hconj_aeval
      exact G.mul_right_eq_zero.mp (G⁻¹.mul_left_eq_zero.mp hconj_aeval.symm)
    have hdvd : minpoly K S ∣ F := minpoly.dvd K S hF_ann
    have hF_sep : F.Separable :=
      (Polynomial.separable_prod_X_sub_C_iff' (f := id)).mpr (Set.injOn_id _)
    exact ⟨hF_split.of_dvd hF_sep.ne_zero hdvd, hF_sep.squarefree.squarefree_of_dvd hdvd⟩
  · rintro ⟨hsplit, hsq⟩
    have hmin_ne : minpoly K S ≠ 0 := (minpoly.monic (Matrix.isIntegral S)).ne_zero
    rcases exists_jordan_canonical_form_of_annihilator_splits S hmin_ne (minpoly.aeval K S)
        hsplit with ⟨bs, hbs, hsim, hdvd⟩
    have hall1 : ∀ b ∈ bs, b.snd = 1 := by
      intro b hb
      have hge1 : 1 ≤ b.snd := hbs.pos b hb
      by_contra hne1
      have hge2 : 2 ≤ b.snd := by omega
      have hsq_dvd : (Polynomial.X - Polynomial.C b.fst) * (Polynomial.X - Polynomial.C b.fst) ∣
          minpoly K S := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow _ hge2) (hdvd b hb)
      exact (Polynomial.irreducible_X_sub_C b.fst).not_isUnit (hsq _ hsq_dvd)
    have hdiag_eq : ∃ d : Fin n → K, jordanCanonicalMatrix bs hbs.sum_eq = Matrix.diagonal d := by
      refine ⟨fun i => jordanCanonicalMatrix bs hbs.sum_eq i i, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [Matrix.diagonal_apply_ne _ hij]
        unfold jordanCanonicalMatrix
        refine matrixListBlockDiag_offDiag_zero _ (fun b hb a c hac => ?_) (fun h => by
          have h' := congrArg Fin.val h
          simp only [Fin.val_cast] at h'
          exact hij (Fin.ext h'))
        rcases List.mem_map.mp hb with ⟨pair, hpair, rfl⟩
        have h1 : pair.snd = 1 := hall1 pair hpair
        have ha := a.isLt
        have hc := c.isLt
        dsimp only at ha hc
        exact (hac (Fin.ext (by omega))).elim
    rcases hdiag_eq with ⟨d, hd⟩
    rw [hd] at hsim
    exact ⟨d, hsim⟩

end FieldCriterion

/-! ### C. Chevalley's (1951) additive polynomial Jordan–Chevalley decomposition -/

section JordanChevalleyTheorems

variable {K : Type u} [Field K] {n : ℕ}

/-- C. Chevalley's (1951) additive polynomial Jordan–Chevalley decomposition in all
characteristics (including imperfect fields of characteristic `p`) whenever `A.charpoly.Splits`:
`A = S + N` with `S` diagonalizable, `N ^ n = 0`, `Commute S N`, constant-free polynomials
`S = P(A)` and `N = Q(A)` (`P.coeff 0 = Q.coeff 0 = 0`), and centralizer preservation. -/
theorem jordan_chevalley_exists_poly
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃ (S N : Matrix (Fin n) (Fin n) K) (P Q : Polynomial K),
      A = S + N ∧
      IsGLDiagonalizable S ∧
      N ^ n = 0 ∧
      Commute S N ∧
      P.coeff 0 = 0 ∧
      Q.coeff 0 = 0 ∧
      S = Polynomial.aeval A P ∧
      N = Polynomial.aeval A Q ∧
      ∀ B : Matrix (Fin n) (Fin n) K, Commute A B → Commute S B ∧ Commute N B := by
  classical
  -- Build the separable split radical `P_sep := ∏ μ ∈ R_set, (X - C μ)` dividing `A.charpoly`.
  let R_set : Finset K := A.charpoly.roots.toFinset
  let P_sep : Polynomial K := ∏ μ ∈ R_set, (Polynomial.X - Polynomial.C μ)
  have hP_split : P_sep.Splits :=
    Polynomial.Splits.prod fun μ _ => Polynomial.Splits.X_sub_C μ
  have hP_sep : P_sep.Separable :=
    (Polynomial.separable_prod_X_sub_C_iff' (f := id)).mpr (Set.injOn_id _)
  have hchar_dvd : A.charpoly ∣ P_sep ^ n := by
    rw [hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic A),
      Polynomial.prod_multiset_root_eq_finset_root]
    dsimp only [P_sep, R_set]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun μ _ => pow_dvd_pow _ ?_
    calc A.charpoly.rootMultiplicity μ
        = A.charpoly.roots.count μ := (Polynomial.count_roots A.charpoly).symm
      _ ≤ A.charpoly.roots.card := Multiset.count_le_card μ A.charpoly.roots
      _ ≤ A.charpoly.natDegree := Polynomial.card_roots' A.charpoly
      _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmin_dvd : minpoly K A ∣ P_sep ^ n := (Matrix.minpoly_dvd_charpoly A).trans hchar_dvd
  -- Apply Mathlib's Newton–Raphson lifting inside the commutative subalgebra `K[A]`.
  let AA : Algebra.adjoin K ({A} : Set _) := ⟨A, Algebra.self_mem_adjoin_singleton K A⟩
  have hnil_AA : IsNilpotent (Polynomial.aeval AA P_sep) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change (Algebra.adjoin K ({A} : Set _)).val (Polynomial.aeval AA (P_sep ^ n)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hmin_dvd (minpoly.aeval K A)
  have hsep_AA : IsUnit (Polynomial.aeval AA (Polynomial.derivative P_sep)) := by
    obtain ⟨u, v, huv⟩ : IsCoprime (P_sep ^ n) (Polynomial.derivative P_sep) := hP_sep.pow_left
    have hv : Polynomial.aeval A v * Polynomial.aeval A (Polynomial.derivative P_sep) = 1 := by
      have h0 := congrArg (Polynomial.aeval A) huv
      have hPn : Polynomial.aeval A (P_sep ^ n) = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hmin_dvd (minpoly.aeval K A)
      simpa only [map_add, map_mul, map_one, hPn, mul_zero, zero_add] using h0
    refine .of_mul_eq_one_right (Polynomial.aeval AA v) (Subtype.ext_iff.mpr ?_)
    simpa only [AA, OneMemClass.coe_one, MulMemClass.coe_mul, Polynomial.coe_aeval_mk_apply,
      mul_comm] using hv
  obtain ⟨⟨S, hS_mem⟩, ⟨hN_nil_sub, hS_root_sub⟩, -⟩ :=
    Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hnil_AA hsep_AA
  let N : Matrix (Fin n) (Fin n) K := A - S
  have hN_mem : N ∈ Algebra.adjoin K ({A} : Set _) :=
    sub_mem (Algebra.self_mem_adjoin_singleton K A) hS_mem
  have hN_nil : IsNilpotent N := by
    rcases hN_nil_sub with ⟨k, hk⟩
    exact ⟨k, by
      simpa only [Subtype.ext_iff, ZeroMemClass.coe_zero, SubmonoidClass.coe_pow,
        AddSubgroupClass.coe_sub, AA, N] using hk⟩
  have hS_root : Polynomial.aeval S P_sep = 0 := by
    simpa only [Subtype.ext_iff, ZeroMemClass.coe_zero, Polynomial.coe_aeval_mk_apply] using
      hS_root_sub
  -- Diagonalizability of `S` and `N ^ n = 0` follow from `minpoly K S ∣ P_sep` and Cayley–Hamilton.
  have hS_diag : IsGLDiagonalizable S :=
    (isGLDiagonalizable_iff_splits_squarefree_minpoly S).mpr
      ⟨hP_split.of_dvd hP_sep.ne_zero (minpoly.dvd K S hS_root),
        hP_sep.squarefree.squarefree_of_dvd (minpoly.dvd K S hS_root)⟩
  have hN_pow : N ^ n = 0 := by
    have hch : N.charpoly = Polynomial.X ^ n := by
      have hz := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN_nil).eq_zero
      simpa only [Fintype.card_fin] using sub_eq_zero.mp hz
    have haev := Matrix.aeval_self_charpoly N
    rw [hch, map_pow, Polynomial.aeval_X] at haev
    exact haev
  -- Extract constant-free polynomials `P, Q` with `S = P(A)` and `N = Q(A)`.
  have hS_mem' := hS_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hS_mem'
  obtain ⟨P₀, hP₀⟩ := hS_mem'
  change Polynomial.aeval A P₀ = S at hP₀
  obtain ⟨P, hP0, hPA⟩ : ∃ P : Polynomial K, P.coeff 0 = 0 ∧ Polynomial.aeval A P = S := by
    by_cases hc : (minpoly K A).coeff 0 = 0
    · refine ⟨P₀, ?_, hP₀⟩
      have hroot : (minpoly K A.mulVecLin).IsRoot 0 := by
        rw [Matrix.minpoly_mulVecLin, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hc]
      obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
      have hAv : Matrix.toLinAlgEquiv' A v = 0 := by
        simpa only [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply, zero_smul] using
          hv.apply_eq_smul
      have hSv : Matrix.toLinAlgEquiv' S v = P₀.coeff 0 • v := by
        have h := Module.End.aeval_apply_of_hasEigenvector (p := P₀) hv
        change Polynomial.aeval ((Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom A) P₀ v =
          P₀.eval 0 • v at h
        rw [Polynomial.aeval_algHom_apply, hP₀, ← Polynomial.coeff_zero_eq_eval_zero] at h
        exact h
      have hNv : Matrix.toLinAlgEquiv' N v = (-P₀.coeff 0) • v := by
        simp only [N, map_sub, LinearMap.sub_apply, hAv, hSv, zero_sub, neg_smul]
      have heig : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' N) (-P₀.coeff 0) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hNv, hv.2⟩
      have hN_end_nil : IsNilpotent (Matrix.toLinAlgEquiv' N : Module.End K (Fin n → K)) :=
        hN_nil.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toRingHom
      exact neg_eq_zero.mp (heig.isNilpotent_of_isNilpotent hN_end_nil).eq_zero
    · refine ⟨P₀ - Polynomial.C (P₀.coeff 0 / (minpoly K A).coeff 0) * minpoly K A, ?_, ?_⟩
      · simp [div_mul_cancel₀ _ hc]
      · simp [hP₀, minpoly.aeval]
  let Q : Polynomial K := Polynomial.X - P
  have hQ0 : Q.coeff 0 = 0 := by simp [Q, hP0]
  have hQA : Polynomial.aeval A Q = N := by simp [Q, N, hPA]
  refine ⟨S, N, P, Q, (add_sub_cancel S A).symm, hS_diag, hN_pow,
    Algebra.commute_of_mem_adjoin_singleton_of_commute hN_mem
      (Algebra.commute_of_mem_adjoin_self hS_mem).symm,
    hP0, hQ0, hPA.symm, hQA.symm, ?_⟩
  intro B hAB
  exact ⟨(Algebra.commute_of_mem_adjoin_singleton_of_commute hS_mem hAB.symm).symm,
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hN_mem hAB.symm).symm⟩

/-- C. Chevalley's (1951) strict uniqueness (`∃!`) for the commuting diagonalizable-plus-nilpotent
decomposition in all characteristics whenever `A.charpoly.Splits`, using Mathlib's `IsNilpotent`
and `Commute`. -/
theorem jordan_chevalley_existsUnique
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃! sn : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
      A = sn.fst + sn.snd ∧
      IsGLDiagonalizable sn.fst ∧
      IsNilpotent sn.snd ∧
      Commute sn.fst sn.snd := by
  classical
  rcases jordan_chevalley_exists_poly A hsplit with
    ⟨S, N, _, _, hA, hS, hNpow, hSN, _, _, _, _, hcommB⟩
  refine ⟨(S, N), ⟨hA, hS, ⟨n, hNpow⟩, hSN⟩, ?_⟩
  rintro ⟨S', N'⟩ ⟨hA', hS', hN'nil, hS'N'⟩
  have hSS' : Commute S S' := (hcommB S' (hA' ▸ (Commute.refl S').add_left hS'N'.symm)).left
  have hNN' : Commute N N' := (hcommB N' (hA' ▸ hS'N'.add_left (Commute.refl N'))).right
  have hdiff_eq : S - S' = N' - N := by
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, hA.symm.trans hA', add_comm]
  have hdiff_nil : IsNilpotent (S - S') := hdiff_eq ▸ hNN'.symm.isNilpotent_sub hN'nil ⟨n, hNpow⟩
  -- Conjugate `S` to diagonal `D` and compare `e T` and `e D` on each standard basis eigenvector.
  rcases hS with ⟨d, hSconj⟩
  rcases (isConj_iff_exists_units_conj _ _).mp hSconj with ⟨G, hG⟩
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal d
  let T : Matrix (Fin n) (Fin n) K := G.val * S' * G⁻¹.val
  have hDT_eq : D - T = G.val * (S - S') * G⁻¹.val := by
    dsimp only [D, T]
    rw [← hG, Matrix.mul_sub, Matrix.sub_mul]
  have hTD_comm : Commute T D := by
    change T * D = D * T
    simp only [D, T, ← hG, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹.val, Units.inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc G⁻¹.val, Units.inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc S', ← hSS'.eq, Matrix.mul_assoc]
  have hT_diag : IsGLDiagonalizable T :=
    ⟨hS'.choose, ((isConj_iff_exists_units_conj S' T).mpr ⟨G, rfl⟩).symm.trans hS'.choose_spec⟩
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  have hT_ss : Module.End.IsSemisimple (e T) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      ((isGLDiagonalizable_iff_splits_squarefree_minpoly T).mp hT_diag).right (by
        change Polynomial.aeval (e.toAlgHom T) (minpoly K T) = 0
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
  have hDT_nil : IsNilpotent (e D - e T) := by
    rw [← map_sub, hDT_eq]
    rcases hdiff_nil with ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, G.conj_pow, hk, Matrix.mul_zero, Matrix.zero_mul, map_zero]⟩
  have hDT_zero : D - T = 0 := by
    rw [sub_eq_zero]
    have hcol : ∀ i : Fin n, e T (Pi.single i 1) = e D (Pi.single i 1) := fun i => by
      have hDi : e D (Pi.single i 1) = d i • Pi.single i (1 : K) := by
        ext j
        simp [e, D, Pi.single_apply, eq_comm]
      rw [hDi]
      exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil
        (Module.End.mem_genEigenspace_one.mpr hDi)
        (hTD_comm.symm.map e) hT_ss.isFinitelySemisimple hDT_nil
    ext r c
    simpa only [e, Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply] using (congrFun (hcol c) r).symm
  have hdiff0 : S - S' = 0 := by
    rw [hDT_eq] at hDT_zero
    exact G.mul_right_eq_zero.mp (G⁻¹.mul_left_eq_zero.mp hDT_zero)
  have hSeq : S' = S := (sub_eq_zero.mp hdiff0).symm
  exact Prod.ext hSeq (add_left_cancel (by rw [← hA', hA, hSeq]))

end JordanChevalleyTheorems

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
