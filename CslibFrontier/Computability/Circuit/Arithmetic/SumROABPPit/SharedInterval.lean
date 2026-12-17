/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator

/-!
# Subset Coefficient Extraction and Shared-Interval Multilinear Concentration

This module provides reusable general-width helpers for slicing multivariate polynomials along
variable subsets (`extractSubsetCoeff`) and proving freezing-stable strong concentration of
shared-interval alternating matrix products (`sharedAltProd`,
`isStronglyConcentrated_sharedAlternating`, `intervalProd_extractSubset_as_sharedAltProd`).

## Main definitions

- `extractSubsetCoeff`, `sharedAltProd`: variable-subset monomial extraction and alternating
  matrix products.

## Main results

- `isStronglyConcentrated_sharedAlternating`: joint strong `(∑ ℓ_r)`-concentration for families
  of alternating matrix products sharing pairwise-disjoint strongly `ℓ_r`-concentrated factors.
- `intervalProd_extractSubset_as_sharedAltProd`: decomposition of an extracted ROABP interval
  matrix product into an alternating product over at most `S.card + 1` contiguous intervals.
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

/-! ### §1. Subset Coefficient Extraction -/

open scoped Classical in
/-- Extract the polynomial coefficient of the monomial `w_S^α` (variables in `S`), returning a
polynomial supported strictly outside `S`. -/
@[expose] noncomputable def extractSubsetCoeff {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ d ∈ f.support.filter (fun d => d.filter (· ∈ S) = α), monomial (d.filter (· ∉ S)) (f.coeff d)

private theorem finsupp_filter_add_of_support_disjoint {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {a b : ι →₀ ℕ} (ha : a.support ⊆ S) (hb : Disjoint b.support S) :
    (a + b).filter (· ∈ S) = a ∧ (a + b).filter (· ∉ S) = b := by
  have ha0 : ∀ v ∉ S, a v = 0 := fun v hv =>
    Finsupp.notMem_support_iff.mp fun h => hv (ha h)
  have hb0 : ∀ v ∈ S, b v = 0 := fun v hv =>
    Finsupp.notMem_support_iff.mp fun h => Finset.disjoint_left.mp hb h hv
  constructor
  · ext v
    simp only [Finsupp.filter_apply, add_apply]
    by_cases hv : v ∈ S <;> simp [hv, ha0, hb0]
  · ext v
    simp only [Finsupp.filter_apply, add_apply]
    by_cases hv : v ∈ S <;> simp [hv, ha0, hb0]

theorem coeff_extractSubsetCoeff {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S)
    (f : MvPolynomial (Fin n) K) (η : Fin n →₀ ℕ) :
    (extractSubsetCoeff S α f).coeff η = if Disjoint η.support S then f.coeff (α + η) else 0 := by
  classical
  rw [extractSubsetCoeff, coeff_sum]
  by_cases hdisj : Disjoint η.support S
  · rw [ite_eq_left hdisj]
    obtain ⟨hsplit_in, hsplit_out⟩ := finsupp_filter_add_of_support_disjoint S hα hdisj
    have hd_unique : ∀ d ∈ f.support.filter (fun d => d.filter (· ∈ S) = α),
        d.filter (· ∉ S) = η → d = α + η := fun d hd hout => by
      rw [← Finsupp.filter_add_filter_not d (· ∈ S), (Finset.mem_filter.mp hd).right, hout]
    by_cases hmem : α + η ∈ f.support
    · rw [Finset.sum_eq_single (α + η)]
      · rw [hsplit_out, coeff_monomial, ite_eq_left rfl]
      · intro d hd hne
        rw [coeff_monomial]
        split_ifs with hout
        · exact absurd (hd_unique d hd hout.symm) hne
        · rfl
      · exact fun hnot => absurd (Finset.mem_filter.mpr ⟨hmem, hsplit_in⟩) hnot
    · rw [not_not.mp (mem_support_iff.not.mp hmem)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [coeff_monomial]
      split_ifs with hout
      · exact absurd (hd_unique d hd hout.symm ▸ (Finset.mem_filter.mp hd).left) hmem
      · rfl
  · rw [ite_eq_right hdisj]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [coeff_monomial]
    split_ifs with hout
    · refine absurd (Finset.disjoint_left.mpr fun v hv hvS => ?_) hdisj
      rw [hout, Finsupp.mem_support_iff, Finsupp.filter_apply,
        ite_eq_right (not_not.mpr hvS)] at hv
      exact hv rfl
    · rfl

theorem extractSubsetCoeff_zero {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (α : Fin n →₀ ℕ) :
    extractSubsetCoeff (K := K) S α 0 = 0 := by
  simp [extractSubsetCoeff]

theorem extractSubsetCoeff_add {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (f g : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (f + g) = extractSubsetCoeff S α f + extractSubsetCoeff S α g := by
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_extractSubsetCoeff S hα,
    coeff_extractSubsetCoeff S hα, coeff_extractSubsetCoeff S hα]
  split_ifs
  · rw [AddMonoidAlgebra.coeff_add, add_apply]
  · simp

theorem extractSubsetCoeff_smul {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (r : K)
    (f : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (r • f) = r • extractSubsetCoeff S α f := by
  refine MvPolynomial.ext _ _ fun η => ?_
  simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    coeff_extractSubsetCoeff S hα]
  split_ifs <;> simp

theorem extractSubsetCoeff_sum {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (∑ i ∈ s, g i) = ∑ i ∈ s, extractSubsetCoeff S α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractSubsetCoeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extractSubsetCoeff_add S hα, ih]

theorem extractSubsetCoeff_comp {K : Type*} [Field K] {n : ℕ}
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    {α₁ α₂ : Fin n →₀ ℕ} (h1 : α₁.support ⊆ S₁) (h2 : α₂.support ⊆ S₂)
    (f : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S₂ α₂ (extractSubsetCoeff S₁ α₁ f) =
      extractSubsetCoeff (S₁ ∪ S₂) (α₁ + α₂) f := by
  have h12 : (α₁ + α₂).support ⊆ S₁ ∪ S₂ :=
    Finsupp.support_add.trans (Finset.union_subset_union h1 h2)
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff S₂ h2, coeff_extractSubsetCoeff (S₁ ∪ S₂) h12]
  by_cases hη2 : Disjoint η.support S₂
  · rw [ite_eq_left hη2, coeff_extractSubsetCoeff S₁ h1]
    have hiff : Disjoint (α₂ + η).support S₁ ↔ Disjoint η.support (S₁ ∪ S₂) := by
      rw [Finsupp.support_add_eq (hη2.symm.mono_left h2), Finset.disjoint_union_left,
        Finset.disjoint_union_right, and_iff_right (hdisj.symm.mono_left h2), and_iff_left hη2]
    by_cases hc : Disjoint (α₂ + η).support S₁
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), add_assoc]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  · rw [ite_eq_right hη2, ite_eq_right fun h => hη2 (h.mono_right Finset.subset_union_right)]

theorem extractSubsetCoeff_mul_disjoint {K : Type*} [Field K] {n : ℕ}
    (P : Finset (Fin n)) {β : Fin n →₀ ℕ} (hβ : β.support ⊆ P)
    {p q : MvPolynomial (Fin n) K}
    (hp : ∀ d, p.coeff d ≠ 0 → d.support ⊆ P)
    (hq : ∀ d, q.coeff d ≠ 0 → Disjoint d.support P) :
    extractSubsetCoeff P β (p * q) = p.coeff β • q := by
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff P hβ, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  by_cases hη : Disjoint η.support P
  · rw [ite_eq_left hη, coeff_mul_of_disjoint_pred (· ∈ P)
      (fun d hd v hv => hp d hd (Finsupp.mem_support_iff.mpr hv))
      (fun d hd v hv => Finset.disjoint_left.mp (hq d hd) (Finsupp.mem_support_iff.mpr hv))]
    obtain ⟨h1, h2⟩ := finsupp_filter_add_of_support_disjoint P hβ hη
    rw [h1, h2]
  · have hq0 : q.coeff η = 0 := by_contra fun h => hη (hq η h)
    rw [ite_eq_right hη, hq0, mul_zero]

/-! ### §2. Shared-Interval Multilinear Concentration (General Width, Reusable) -/

/-- Entrywise alternating product of constant matrices and shared disjoint-variable matrix
polynomials. -/
@[expose] noncomputable def sharedAltProd {K : Type*} [Field K] {n w : ℕ} :
    Matrix (Fin w) (Fin w) K →
    List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Matrix (Fin w) (Fin w) K) →
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)
  | C₀, [] => C₀.map C
  | C₀, (N, C₁) :: rest => C₀.map C * N * sharedAltProd C₁ rest

private theorem sharedAltProd_mul_left {K : Type*} [Field K] {n w : ℕ}
    (A B : Matrix (Fin w) (Fin w) K)
    (l : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Matrix (Fin w) (Fin w) K)) :
    sharedAltProd (A * B) l = A.map C * sharedAltProd B l := by
  cases l with
  | nil =>
    simp only [sharedAltProd]
    exact map_mul (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K)) A B
  | cons p ps =>
    simp only [sharedAltProd, ← Matrix.mul_assoc]
    congr 2
    exact map_mul (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K)) A B

theorem coeff_mul_disjoint_mat {K : Type*} [Field K] {n a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) K))
    (B : Matrix (Fin b) (Fin c) (MvPolynomial (Fin n) K))
    (V : Finset (Fin n))
    (hA : ∀ i k d, (A i k).coeff d ≠ 0 → d.support ⊆ V)
    (hB : ∀ k j d, (B k j).coeff d ≠ 0 → Disjoint d.support V)
    (m : Fin n →₀ ℕ) :
    matCoeff (A * B) m = matCoeff A (m.filter (· ∈ V)) * matCoeff B (m.filter (· ∉ V)) := by
  classical
  refine Matrix.ext fun i j => ?_
  simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, coeff_sum]
  refine Finset.sum_congr rfl fun k _ =>
    coeff_mul_of_disjoint_pred (· ∈ V)
      (fun d hd v hv => hA i k d hd (Finsupp.mem_support_iff.mpr hv))
      (fun d hd v hv => Finset.disjoint_left.mp (hB k j d hd) (Finsupp.mem_support_iff.mpr hv)) m

private theorem matCoeff_map_C_mul {K : Type*} [Field K] {n a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) K) (A : Matrix (Fin b) (Fin c) (MvPolynomial (Fin n) K))
    (m : Fin n →₀ ℕ) : matCoeff (M.map C * A) m = M * matCoeff A m := Matrix.ext fun _ _ => by
  simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, coeff_sum, coeff_C_mul]

/-- Every nonzero monomial coefficient of `sharedAltProd` has support disjoint from `V` whenever
every matrix factor in the list has support disjoint from `V`. -/
private theorem sharedAltProd_coeff_disjoint {K : Type*} [Field K] {n w : ℕ} (V : Finset (Fin n)) :
    ∀ (rs : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Matrix (Fin w) (Fin w) K))
      (A : Matrix (Fin w) (Fin w) K),
      (∀ p ∈ rs, ∀ i k d, (p.fst i k).coeff d ≠ 0 → Disjoint d.support V) →
      ∀ i k d, (sharedAltProd A rs i k).coeff d ≠ 0 → Disjoint d.support V
  | [], A, _, i, k, d, hd => by
    simp only [sharedAltProd, Matrix.map_apply, coeff_C] at hd
    split_ifs at hd with hd0
    · subst hd0
      simp
    · exact absurd rfl hd
  | (N, C₁) :: rs, A, hdisj, i, k, d, hd => by
    simp only [sharedAltProd, Matrix.mul_apply, coeff_sum] at hd
    obtain ⟨r₁, _, hr₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [coeff_mul] at hr₁
    obtain ⟨⟨e₁, e₂⟩, he, hne_e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr₁
    have h1 := left_ne_zero_of_mul hne_e
    simp only [coeff_sum, Matrix.map_apply, coeff_C_mul] at h1
    obtain ⟨r₂, _, hr₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hd1 : Disjoint e₁.support V :=
      hdisj (N, C₁) (List.mem_cons_self ..) r₂ r₁ e₁ (right_ne_zero_of_mul hr₂)
    have hd2 : Disjoint e₂.support V :=
      sharedAltProd_coeff_disjoint V rs C₁ (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
        r₁ k e₂ (right_ne_zero_of_mul hne_e)
    rw [← Finset.mem_antidiagonal.mp he]
    exact (Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩).mono_left Finsupp.support_add

private theorem exists_entry_coeff_ne_zero {K : Type*} [Field K] {n w : ℕ}
    {M : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)} {m : Fin n →₀ ℕ}
    (h : matCoeff M m ≠ 0) : ∃ i k : Fin w, (M i k).coeff m ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h (Matrix.ext hall)

/-- **Shared-interval multilinear concentration (general width `w`):** Given a family indexed by
`j : Fin M` of alternating products `C₀ j * N₀ * C₁ j * ... * N_{k-1} * C_k j` where the `N_r` are
**shared** across all `j`, supported on pairwise disjoint variable sets `V_r`, and strongly
`ℓ_r`-concentrated, the joint tuple `j ↦ matCoeff (prod j) m` is strongly `(∑ ℓ_r)`-concentrated
over `K`. -/
theorem isStronglyConcentrated_sharedAlternating {K : Type*} [Field K] {n w M : ℕ} :
    ∀ (steps : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Finset (Fin n) × ℕ))
      (C₀ : Fin M → Matrix (Fin w) (Fin w) K)
      (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)), (∀ j, (Cs j).length = steps.length) →
      (steps.map fun (_, V, _) => V).Pairwise Disjoint →
      (∀ s ∈ steps, let (mat, V, _) := s; ∀ i k d, (mat i k).coeff d ≠ 0 → d.support ⊆ V) →
      (∀ s ∈ steps, let (mat, _, ℓ) := s; IsStronglyConcentratedMat ℓ mat) →
      IsStronglyConcentrated K ((steps.map fun (_, _, ℓ) => ℓ).sum) (fun m (j : Fin M) =>
          matCoeff (sharedAltProd (C₀ j) ((steps.map Prod.fst).zip (Cs j))) m)
  | [], C₀, Cs, _, _, _, _, m => by
      classical
      by_cases hm : m = 0
      · exact hm ▸ Submodule.subset_span ⟨0, by simp, rfl⟩
      · have hz : (fun j : Fin M => matCoeff (sharedAltProd (C₀ j) []) m) = 0 := funext fun j =>
          Matrix.ext fun i k => by
            simp only [sharedAltProd, matCoeff, Matrix.map_apply, Matrix.zero_apply, coeff_C,
              ite_eq_right hm, Pi.zero_apply]
        change (fun j : Fin M => matCoeff (sharedAltProd (C₀ j) []) m) ∈ _
        rw [hz]
        exact Submodule.zero_mem _
  | (N, V, ℓ) :: rest, C₀, Cs, hlen, hdisj, hsupp, hconc, m => by
      classical
      have hne_c : ∀ j : Fin M, Cs j ≠ [] := fun j h => by
        simpa [h] using hlen j
      let C₁ : Fin M → Matrix (Fin w) (Fin w) K := fun j => (Cs j).head (hne_c j)
      let Ctail : Fin M → List (Matrix (Fin w) (Fin w) K) := fun j => (Cs j).tail
      have hcs_eq : ∀ j, Cs j = C₁ j :: Ctail j := fun j => (List.cons_head_tail (hne_c j)).symm
      have hlen_t : ∀ j, (Ctail j).length = rest.length := fun j => by
        simpa [hcs_eq j] using hlen j
      have hsupp_N : ∀ i k d, (N i k).coeff d ≠ 0 → d.support ⊆ V :=
        hsupp (N, V, ℓ) (List.mem_cons_self ..)
      have hsupp_tail : ∀ (j : Fin M) (A : Matrix (Fin w) (Fin w) K) (i k : Fin w) (d : Fin n →₀ ℕ),
          (sharedAltProd A ((rest.map Prod.fst).zip (Ctail j)) i k).coeff d ≠ 0 →
          Disjoint d.support V := fun j A =>
        sharedAltProd_coeff_disjoint V ((rest.map Prod.fst).zip (Ctail j)) A fun p hp i k d hd => by
          obtain ⟨s, hs, hsp⟩ := List.mem_map.mp (List.of_mem_zip hp).left
          exact ((List.pairwise_cons.mp hdisj).left s.snd.fst
            (List.mem_map.mpr ⟨s, hs, rfl⟩)).symm.mono_left
            (hsupp s (List.mem_cons_of_mem _ hs) i k d (hsp ▸ hd))
      have hcoeff_fac : ∀ (m' : Fin n →₀ ℕ) (j : Fin M),
          matCoeff (sharedAltProd (C₀ j) ((((N, V, ℓ) :: rest).map Prod.fst).zip (Cs j))) m' =
            C₀ j * matCoeff N (m'.filter (· ∈ V)) *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j)))
                (m'.filter (· ∉ V)) := fun m' j => by
        rw [hcs_eq j, List.map_cons, List.zip_cons_cons, sharedAltProd,
          coeff_mul_disjoint_mat _ _ V (fun i k d hd => by
            simp only [Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul] at hd
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
            exact hsupp_N r k d (right_ne_zero_of_mul hr))
          (hsupp_tail j (C₁ j)), matCoeff_map_C_mul]
      set mV := m.filter (· ∈ V)
      set mR := m.filter (· ∉ V)
      let T : Fin M → Matrix (Fin w) (Fin w) K := fun j =>
        matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR
      suffices (fun j : Fin M => C₀ j * matCoeff N mV * T j) ∈ _ by
        simpa only [funext (hcoeff_fac m)] using this
      refine Submodule.span_induction (p := fun B _ => (fun j : Fin M => C₀ j * B * T j) ∈ _) ?_
        ((show (fun j : Fin M => C₀ j * 0 * T j) = 0 from funext fun j => by simp) ▸
          Submodule.zero_mem _)
        (fun X Y _ _ hX hY =>
          (show (fun j : Fin M => C₀ j * (X + Y) * T j) =
            (fun j => C₀ j * X * T j) + (fun j => C₀ j * Y * T j) from
              funext fun j => by simp [Matrix.mul_add, Matrix.add_mul]) ▸
          Submodule.add_mem _ hX hY)
        (fun r X _ hX =>
          (show (fun j : Fin M => C₀ j * (r • X) * T j) = r • (fun j => C₀ j * X * T j) from
              funext fun j => by simp) ▸
          Submodule.smul_mem _ r hX)
        (hconc (N, V, ℓ) (List.mem_cons_self ..) mV)
      rintro _ ⟨τ, hτ, rfl⟩
      by_cases hN0 : matCoeff N τ = 0
      · exact (show (fun j : Fin M => C₀ j * matCoeff N τ * T j) = 0 from
          funext fun j => by simp [hN0]) ▸ Submodule.zero_mem _
      · obtain ⟨i₀, k₀, hik₀⟩ := exists_entry_coeff_ne_zero hN0
        have hτV : τ.support ⊆ V := hsupp_N i₀ k₀ τ hik₀
        have hshift : ∀ (j : Fin M) (d : Fin n →₀ ℕ),
            matCoeff (sharedAltProd (C₀ j * matCoeff N τ * C₁ j)
              ((rest.map Prod.fst).zip (Ctail j))) d = C₀ j * matCoeff N τ *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) d :=
          fun j d => by rw [sharedAltProd_mul_left, matCoeff_map_C_mul]
        rw [show (fun j => C₀ j * matCoeff N τ * T j) = (fun j => matCoeff (sharedAltProd
          (C₀ j * matCoeff N τ * C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR)
          from funext fun j => (hshift j mR).symm]
        refine Submodule.span_induction (p := fun x _ => x ∈ _) ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
          (fun r _ _ hx => Submodule.smul_mem _ r hx)
          (isStronglyConcentrated_sharedAlternating rest (fun j => C₀ j * matCoeff N τ * C₁ j)
            Ctail hlen_t (List.pairwise_cons.mp hdisj).right
            (fun s hs => hsupp s (List.mem_cons_of_mem _ hs))
            (fun s hs => hconc s (List.mem_cons_of_mem _ hs)) mR)
        rintro _ ⟨σ, hσ, rfl⟩
        by_cases hT0 : (fun j : Fin M => matCoeff (sharedAltProd (C₀ j * matCoeff N τ * C₁ j)
            ((rest.map Prod.fst).zip (Ctail j))) σ) = 0
        · dsimp only
          rw [hT0]
          exact Submodule.zero_mem _
        · obtain ⟨j, hj⟩ : ∃ j : Fin M,
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) σ ≠ 0 :=
            by_contra fun hall => by
              push Not at hall
              exact hT0 (funext fun j => by simp [hshift j σ, hall j])
          obtain ⟨i, k, hik⟩ := exists_entry_coeff_ne_zero hj
          obtain ⟨hf1, hf2⟩ := finsupp_filter_add_of_support_disjoint V hτV
            (hsupp_tail j (C₁ j) i k σ hik)
          exact Submodule.subset_span ⟨τ + σ,
            (Finset.card_le_card Finsupp.support_add).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add hτ hσ)),
            funext fun j => (hcoeff_fac (τ + σ) j).trans (by rw [hf1, hf2, ← hshift j σ])⟩

/-! ### §3. Extracting an ROABP Interval Product into a `sharedAltProd` -/

/-- `extractSubsetCoeff` distributes across a disjoint-variable matrix product `A * B`. -/
private theorem extractSubsetCoeff_mat_mul_disjoint {K : Type*} [Field K] {n w : ℕ}
    (T V : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ T)
    (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K))
    (hA : ∀ i r d, (A i r).coeff d ≠ 0 → d.support ⊆ V)
    (hB : ∀ r k d, (B r k).coeff d ≠ 0 → Disjoint d.support V)
    (i k : Fin w) :
    extractSubsetCoeff T α ((A * B) i k) =
      ∑ r : Fin w,
        extractSubsetCoeff T (α.filter (· ∈ V)) (A i r) *
          extractSubsetCoeff T (α.filter (· ∉ V)) (B r k) := by
  classical
  have hα1 : (α.filter (· ∈ V)).support ⊆ T := fun v hv => hα (Finset.mem_filter.mp hv).left
  have hα2 : (α.filter (· ∉ V)).support ⊆ T := fun v hv => hα (Finset.mem_filter.mp hv).left
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff T hα, coeff_sum]
  have hterm : ∀ r : Fin w,
      (extractSubsetCoeff T (α.filter (· ∈ V)) (A i r) *
        extractSubsetCoeff T (α.filter (· ∉ V)) (B r k)).coeff η =
      (extractSubsetCoeff T (α.filter (· ∈ V)) (A i r)).coeff (η.filter (· ∈ V)) *
        (extractSubsetCoeff T (α.filter (· ∉ V)) (B r k)).coeff (η.filter (· ∉ V)) := fun r =>
    coeff_mul_of_disjoint_pred (· ∈ V)
      (fun d hd v hv => by
        rw [coeff_extractSubsetCoeff T hα1] at hd
        split_ifs at hd with hdisj
        · exact hA i r _ hd (Finsupp.mem_support_iff.mpr
            (Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hv))))
        · exact absurd rfl hd)
      (fun d hd v hv => by
        rw [coeff_extractSubsetCoeff T hα2] at hd
        split_ifs at hd with hdisj
        · exact Finset.disjoint_left.mp (hB r k _ hd) (Finsupp.mem_support_iff.mpr
            (Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hv))))
        · exact absurd rfl hd) η
  simp_rw [hterm, coeff_extractSubsetCoeff T hα1, coeff_extractSubsetCoeff T hα2]
  by_cases hη : Disjoint η.support T
  · rw [ite_eq_left hη]
    have hη1 : Disjoint (η.filter (· ∈ V)).support T :=
      by rw [Finsupp.support_filter]; exact hη.mono_left (Finset.filter_subset _ _)
    have hη2 : Disjoint (η.filter (· ∉ V)).support T :=
      by rw [Finsupp.support_filter]; exact hη.mono_left (Finset.filter_subset _ _)
    have hmat := congrFun (congrFun (coeff_mul_disjoint_mat A B V hA hB (α + η)) i) k
    rw [matCoeff, Matrix.map_apply] at hmat
    rw [hmat, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [matCoeff, matCoeff, Matrix.map_apply, Matrix.map_apply, ite_eq_left hη1, ite_eq_left hη2,
      Finsupp.filter_add, Finsupp.filter_add]
  · rw [ite_eq_right hη]
    symm
    obtain ⟨v, hvη, hvT⟩ := Finset.not_disjoint_iff.mp hη
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hvV : v ∈ V
    · have hmem : v ∈ (η.filter (· ∈ V)).support := by
        rw [Finsupp.support_filter]
        exact Finset.mem_filter.mpr ⟨hvη, hvV⟩
      rw [ite_eq_right fun h => Finset.disjoint_left.mp h hmem hvT, zero_mul]
    · have hmem : v ∈ (η.filter (· ∉ V)).support := by
        rw [Finsupp.support_filter]
        exact Finset.mem_filter.mpr ⟨hvη, hvV⟩
      rw [ite_eq_right fun h => Finset.disjoint_left.mp h hmem hvT, mul_zero]

/-- On an interval `[a, c)` containing no variables from `S`, extracting `0` on `S ∪ F₀` agrees
with freezing `F₀` to `0`. -/
private theorem extractSubsetCoeff_zero_intervalProd {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (S F₀ : Finset (Fin n)) (a c : ℕ)
    (hnoS : ∀ t : Fin n, a ≤ t.val → t.val < c → P.order t ∉ S) (i k : Fin w) :
    extractSubsetCoeff (S ∪ F₀) 0 (P.intervalProd a c i k) =
      shiftedFrozenInterval P 0 F₀ a c i k := by
  classical
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff (S ∪ F₀) (by simp), zero_add]
  have hsf : (shiftedFrozenInterval P 0 F₀ a c i k).coeff η =
      if Disjoint η.support F₀ then (P.intervalProd a c i k).coeff η else 0 := by
    by_cases hηF : Disjoint η.support F₀
    · rw [ite_eq_left hηF]
      have heq : shiftFreeze (0 : Fin n → K) F₀ (P.intervalProd a c i k) =
          MvPolynomial.aeval (fun v => if v ∈ F₀ᶜ then (X v : MvPolynomial (Fin n) K) else 0)
            (P.intervalProd a c i k) := by
        congr 1
        ext v
        simp [shiftFreeze]
      simpa only [shiftedFrozenInterval, Matrix.map_apply, heq] using
        coeff_kill_outside F₀ᶜ (P.intervalProd a c i k) fun v hv =>
          Finset.mem_compl.mpr (Finset.disjoint_left.mp hηF hv)
    · rw [ite_eq_right hηF]
      by_contra hnz
      obtain ⟨v, hvη, hvF⟩ := Finset.not_disjoint_iff.mp hηF
      exact (shiftedFrozenInterval_coeff_support P 0 F₀ a c hnz hvη).left hvF
  rw [hsf]
  by_cases hηF : Disjoint η.support F₀
  · rw [ite_eq_left hηF]
    by_cases hηS : Disjoint η.support S
    · rw [ite_eq_left (Finset.disjoint_union_right.mpr ⟨hηS, hηF⟩)]
    · rw [ite_eq_right fun h => hηS (h.mono_right Finset.subset_union_left)]
      symm
      by_contra hc
      obtain ⟨v, hvη, hvS⟩ := Finset.not_disjoint_iff.mp hηS
      obtain ⟨h1, h2⟩ := intervalProd_coeff_support P a c hc hvη
      exact hnoS (P.order.symm v) h1 h2 (by rwa [Equiv.apply_symm_apply])
  · rw [ite_eq_right hηF, ite_eq_right fun h => hηF (h.mono_right Finset.subset_union_right)]

/-- Extracting the `e`-th power of variable `P.order t` from the singleton layer interval
`P.intervalProd t (t + 1)` recovers the constant scalar matrix coefficient
`(P.layer t r q).coeff e`. -/
private theorem extractSubsetCoeff_intervalProd_singleton {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (S F₀ : Finset (Fin n)) (t : Fin n) (e : ℕ)
    (htS : P.order t ∈ S) (r q : Fin w) :
    extractSubsetCoeff (S ∪ F₀) (Finsupp.single (P.order t) e)
      (P.intervalProd t.val (t.val + 1) r q) = C ((P.layer t r q).coeff e) := by
  classical
  have hsing_sub : (Finsupp.single (P.order t) e).support ⊆ S ∪ F₀ :=
    Finsupp.support_single_subset.trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ htS))
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff (S ∪ F₀) hsing_sub, coeff_C]
  by_cases hη0 : η = 0
  · subst hη0
    rw [ite_eq_left (by simp), ite_eq_left rfl, add_zero, P.intervalProd_singleton t]
    simp only [Matrix.map_apply]
    induction P.layer t r q using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 =>
      rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, Polynomial.coeff_add, h1, h2]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, algebraMap_eq, Polynomial.coeff_monomial,
        show C c * (X (P.order t) : MvPolynomial (Fin n) K) ^ k =
          monomial (Finsupp.single (P.order t) k) c by
            simp [monomial_eq, Finsupp.prod_single_index], coeff_monomial]
      by_cases hk : k = e
      · subst hk
        simp
      · rw [ite_eq_right (fun h => hk (by simpa using congrArg (fun g => g (P.order t)) h.symm)),
          Finsupp.single_eq_of_ne (Ne.symm hk)]
  · rw [ite_eq_right hη0]
    split_ifs with hdisj
    · obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hη0
      by_contra hc
      have hv' : v ∈ (Finsupp.single (P.order t) e + η).support :=
        Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.add_pos_right _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))))
      obtain ⟨h1, h2⟩ := intervalProd_coeff_support P t.val (t.val + 1) hc hv'
      have hveq : v = P.order t := by
        rw [← Equiv.apply_symm_apply P.order v, Fin.ext (by omega : (P.order.symm v).val = t.val)]
      exact Finset.disjoint_left.mp hdisj hv (Finset.mem_union_left _ (hveq ▸ htS))
    · rfl

/-- Extract coefficient `α` (on `S ∪ F₀`, where `α.support ⊆ S`) of a single
ROABP interval `[0, b)` as a `sharedAltProd` over the maximal contiguous intervals separated by
`S ∩ π([0, b))`. -/
theorem intervalProd_extractSubset_as_sharedAltProd {K : Type*} [Field K] {n d w M : ℕ}
    (P : UnknownOrderROABP K n d w) (S F₀ : Finset (Fin n))
    {b : ℕ} (α : Fin M → (Fin n →₀ ℕ)) (hα : ∀ j, (α j).support ⊆ S)
    (hαb : ∀ j v, v ∈ (α j).support → (P.order.symm v).val < b) :
    ∃ (ivs : List (ℕ × ℕ)) (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)),
      ivs.length ≤ S.card + 1 ∧ (∀ iv ∈ ivs, iv.fst ≤ iv.snd ∧ iv.snd ≤ b) ∧
      (∀ j, (Cs j).length = ivs.length) ∧
      (ivs.map fun iv => (Finset.univ : Finset (Fin n)).filter fun v =>
        v ∉ S ∧ v ∉ F₀ ∧ iv.fst ≤ (P.order.symm v).val ∧ (P.order.symm v).val < iv.snd).Pairwise
        Disjoint ∧ (∀ (j : Fin M) (i k : Fin w),
        extractSubsetCoeff (S ∪ F₀) (α j) (P.intervalProd 0 b i k) = sharedAltProd 1
            ((ivs.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs j)) i k) ∧
      (∀ iv ∈ ivs, ∀ t : Fin n, iv.fst ≤ t.val → t.val < iv.snd → P.order t ∉ S) := by
  classical
  let pos : List (Fin n) := (List.finRange n).filter fun t => decide (t.val < b ∧ P.order t ∈ S)
  let hlayer_coeff (t : Fin n) (e : ℕ) : Matrix (Fin w) (Fin w) K :=
    (P.layer t).map fun q => q.coeff e
  have h1C : (1 : Matrix (Fin w) (Fin w) K).map (C : K →+* MvPolynomial (Fin n) K) = 1 :=
    map_one (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K))
  have hbuild : ∀ (l : List (Fin n)) (start : ℕ), start ≤ b →
      l.Pairwise (fun x y => x.val < y.val) →
      (∀ t ∈ l, start ≤ t.val ∧ t.val < b ∧ P.order t ∈ S) →
      (∀ t : Fin n, start ≤ t.val → t.val < b → P.order t ∈ S → t ∈ l) →
      ∃ (ivs : List (ℕ × ℕ)) (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)),
        ivs.length = l.length + 1 ∧ (∀ iv ∈ ivs, start ≤ iv.fst ∧ iv.fst ≤ iv.snd ∧ iv.snd ≤ b) ∧
        (∀ j, (Cs j).length = ivs.length) ∧
        (ivs.map fun iv => (Finset.univ : Finset (Fin n)).filter fun v =>
          v ∉ S ∧ v ∉ F₀ ∧ iv.fst ≤ (P.order.symm v).val ∧ (P.order.symm v).val < iv.snd).Pairwise
          Disjoint ∧ (∀ (j : Fin M) (i k : Fin w),
          extractSubsetCoeff (S ∪ F₀) ((α j).filter fun v =>
            start ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b)
            (P.intervalProd start b i k) = sharedAltProd 1
            ((ivs.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs j)) i k) ∧
        (∀ iv ∈ ivs, ∀ t : Fin n, iv.fst ≤ t.val → t.val < iv.snd → P.order t ∉ S) := by
    intro l
    induction l with
    | nil =>
      intro start hsb _ _ hnone
      refine ⟨[(start, b)], fun _ => [1], rfl,
        fun iv hiv => (List.mem_singleton.mp hiv) ▸ ⟨le_rfl, hsb, le_rfl⟩,
        fun _ => rfl, List.pairwise_singleton _ _, fun j i k => ?_,
        fun iv hiv t ht1 ht2 hS => by
          rw [List.mem_singleton.mp hiv] at ht1 ht2
          exact List.not_mem_nil (hnone t ht1 ht2 hS)⟩
      simp only [List.map_singleton, List.zip_cons_cons, List.zip_nil_left, sharedAltProd, h1C,
        Matrix.one_mul, Matrix.mul_one]
      have hα0 : (α j).filter (fun v => start ≤ (P.order.symm v).val ∧
          (P.order.symm v).val < b) = 0 := Finsupp.ext fun v => by
        simp only [Finsupp.filter_apply, FunLike.coe_zero, Pi.zero_apply]
        split_ifs with hv
        · exact by_contra fun h => List.not_mem_nil (hnone (P.order.symm v) hv.left hv.right
            ((Equiv.apply_symm_apply P.order v).symm ▸ hα j (Finsupp.mem_support_iff.mpr h)))
        · rfl
      rw [hα0]
      exact extractSubsetCoeff_zero_intervalProd P S F₀ start b
        (fun t h1 h2 hS => List.not_mem_nil (hnone t h1 h2 hS)) i k
    | cons t ts ih =>
      intro start hsb hpw hmem hnone
      obtain ⟨hst, htb, htS⟩ := hmem t (List.mem_cons_self ..)
      have hpw_t := List.pairwise_cons.mp hpw
      have hnoS_left : ∀ x : Fin n, start ≤ x.val → x.val < t.val → P.order x ∉ S :=
        fun x hx1 hx2 hS => (List.mem_cons.mp (hnone x hx1 (by omega) hS)).elim
          (fun h => by omega) (fun hts => by have := hpw_t.left _ hts; omega)
      obtain ⟨ivs_r, Cs_r, hlen_r, hbd_r, hClen_r, hdisj_r, heq_r, hnoS_r⟩ :=
        ih (t.val + 1) htb hpw_t.right
          (fun x hx => ⟨hpw_t.left x hx, (hmem x (List.mem_cons_of_mem _ hx)).right⟩)
          (fun x h1 h2 hS => (List.mem_cons.mp (hnone x (by omega) h2 hS)).resolve_left (by omega))
      refine ⟨(start, t.val) :: ivs_r, fun j => hlayer_coeff t (α j (P.order t)) :: Cs_r j,
        by simp [hlen_r], fun iv hiv => (List.mem_cons.mp hiv).elim
          (fun h => h ▸ ⟨le_rfl, hst, htb.le⟩)
          (fun hr => let ⟨h1, h2, h3⟩ := hbd_r iv hr; ⟨by omega, h2, h3⟩),
        fun j => by simp [hClen_r j], ?_, fun j i k => ?_,
        fun iv hiv x hx1 hx2 hS => (List.mem_cons.mp hiv).elim
          (fun h => by rw [h] at hx1 hx2; exact hnoS_left x hx1 hx2 hS)
          (fun hr => hnoS_r iv hr x hx1 hx2 hS)⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun _ hmem_m => ?_, hdisj_r⟩
        obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hmem_m
        have := (hbd_r iv hiv).left
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        omega
      · rw [List.map_cons, List.zip_cons_cons, sharedAltProd, h1C, Matrix.one_mul,
          ← P.intervalProd_mul (b := t.val) hst htb.le]
        let V₁ : Finset (Fin n) := Finset.univ.filter fun v => (P.order.symm v).val < t.val
        let V₂ : Finset (Fin n) := Finset.univ.filter fun v => (P.order.symm v).val = t.val
        let αs := (α j).filter fun v => start ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b
        have hαs_sub : αs.support ⊆ S ∪ F₀ := fun v hv =>
          Finset.mem_union_left _ (hα j (Finset.mem_filter.mp hv).left)
        rw [extractSubsetCoeff_mat_mul_disjoint (S ∪ F₀) V₁ hαs_sub _ _
          (fun _ _ _ hd _ hv => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (intervalProd_coeff_support P start t.val hd hv).right⟩)
          (fun _ _ _ hd => Finset.disjoint_left.mpr fun v hv hv1 => by
            have := (intervalProd_coeff_support P t.val b hd hv).left
            have := (Finset.mem_filter.mp hv1).right
            omega)]
        have hαs_v1 : αs.filter (· ∈ V₁) = 0 := Finsupp.ext fun v => by
          simp only [αs, V₁, Finsupp.filter_apply, Finset.mem_filter, Finset.mem_univ, true_and,
            FunLike.coe_zero, Pi.zero_apply]
          split_ifs with hv1 hv2
          · exact by_contra fun h => hnoS_left (P.order.symm v) hv2.left hv1
              ((Equiv.apply_symm_apply P.order v).symm ▸ hα j (Finsupp.mem_support_iff.mpr h))
          · rfl
          · rfl
        have hαs_v2 : (αs.filter (· ∉ V₁)).filter (· ∈ V₂) =
            Finsupp.single (P.order t) (α j (P.order t)) := Finsupp.ext fun v => by
          simp only [αs, V₁, V₂, Finsupp.filter_apply, Finset.mem_filter, Finset.mem_univ, true_and,
            Finsupp.single_apply]
          by_cases hvt : P.order t = v
          · subst hvt
            rw [Equiv.symm_apply_apply]
            simp [hst, htb]
          · rw [ite_eq_right (Ne.symm hvt)]
            by_cases h1 : (P.order.symm v).val = t.val
            · exact absurd (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext h1]) hvt
            · simp [h1]
        have hαs_nv2 : (αs.filter (· ∉ V₁)).filter (· ∉ V₂) =
            (α j).filter fun v => t.val + 1 ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b :=
          Finsupp.ext fun v => by
            simp only [αs, V₁, V₂, Finsupp.filter_apply, Finset.mem_filter, Finset.mem_univ,
              true_and]
            split_ifs <;> first | rfl | omega
        rw [show sharedAltProd (hlayer_coeff t (α j (P.order t)))
          ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j)) =
          (hlayer_coeff t (α j (P.order t))).map C * sharedAltProd 1
            ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j)) by
          rw [← sharedAltProd_mul_left, Matrix.mul_one]]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hαs_v1, extractSubsetCoeff_zero_intervalProd P S F₀ start t.val hnoS_left i r,
          ← P.intervalProd_mul (b := t.val + 1) (Nat.le_succ _) htb,
          extractSubsetCoeff_mat_mul_disjoint (S ∪ F₀) V₂
            (fun v hv => hαs_sub (Finset.mem_filter.mp hv).left) _ _
            (fun _ _ _ hd _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              obtain ⟨h1, h2⟩ := intervalProd_coeff_support P t.val (t.val + 1) hd hv
              omega⟩)
            (fun _ _ _ hd => Finset.disjoint_left.mpr fun v hv hv2 => by
              have := (intervalProd_coeff_support P (t.val + 1) b hd hv).left
              have := (Finset.mem_filter.mp hv2).right
              omega),
          hαs_v2, hαs_nv2]
        exact congrArg _ (Finset.sum_congr rfl fun q _ => by
          rw [extractSubsetCoeff_intervalProd_singleton P S F₀ t (α j (P.order t)) htS r q,
            heq_r j q k]
          rfl)
  obtain ⟨ivs, Cs, hlen, hbd, hClen, hdisj, heq, hnoS⟩ := hbuild pos 0 (Nat.zero_le b)
    (List.Pairwise.filter _ (List.pairwise_lt_finRange n))
    (fun t ht => by
      simp only [pos, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      exact ⟨Nat.zero_le _, ht.left, ht.right⟩)
    (fun t _ htb htS => by simp [pos, htb, htS])
  have hpos_card : pos.length ≤ S.card := by
    have hnd : (pos.map P.order).Nodup := ((List.nodup_finRange n).filter _).map P.order.injective
    have hsub : (pos.map P.order).toFinset ⊆ S := fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      simp only [pos, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      exact ht.right
    calc
      pos.length = (pos.map P.order).length := (List.length_map _).symm
      _ = (pos.map P.order).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card hsub
  refine ⟨ivs, Cs, by omega, fun iv hiv => (hbd iv hiv).right, hClen, hdisj, fun j i k => ?_, hnoS⟩
  have hfeq : (α j).filter (fun v => 0 ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b) = α j :=
    Finsupp.ext fun v => by
      simp only [Finsupp.filter_apply, Nat.zero_le, true_and]
      split_ifs with hlt
      · rfl
      · exact (by_contra fun h => hlt (hαb j v (Finsupp.mem_support_iff.mpr h))).symm
  exact hfeq ▸ heq j i k

end Cslib.Circuits.Arithmetic.SumROABPPit
