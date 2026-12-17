/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Symbolic Guruswami–Wang Interpolation Engine

Degree bounds for multivariate polynomial sums, products, and determinants, finite-dimensional
basis-extraction and basis-extension helpers, a Cramer-rule kernel vector theorem over
`MvPolynomial (Fin ℓ) F`, and the symbolic Guruswami–Wang interpolation theorem over
`MvPolynomial (Fin ℓ) F`.

## Main definitions

* `Cslib.Code.FoldedRSProximityGaps.symWord`: symbolic received word
  `w_sym α j = ∑ b, Φ.φ b * C (u b α j)` in `MvPolynomial (Fin ℓ) F`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.mvPoly_totalDegree_sum_le`,
  `Cslib.Code.FoldedRSProximityGaps.mvPoly_totalDegree_prod_le`,
  `Cslib.Code.FoldedRSProximityGaps.mvPoly_totalDegree_det_le`: total-degree bounds for sums,
  products, and determinants of multivariate polynomials.
* `Cslib.Code.FoldedRSProximityGaps.exists_fin_subfamily_basis_span`,
  `Cslib.Code.FoldedRSProximityGaps.exists_fin_extension_to_basis`,
  `Cslib.Code.FoldedRSProximityGaps.span_eq_top_of_dotProduct_eq_zero_imp`: linear-algebraic
  basis extraction and extension helpers.
* `Cslib.Code.FoldedRSProximityGaps.exists_poly_matrix_kernel_vec`: division-free Cramer-rule
  kernel vector with sharp total-degree bound over `MvPolynomial (Fin ℓ) F`.
* `Cslib.Code.FoldedRSProximityGaps.gw_params_arith`: arithmetic inequalities on `gwD1` and `gwD0`.
* `Cslib.Code.FoldedRSProximityGaps.symbolic_gw_interpolation`: symbolic Guruswami–Wang
  interpolation over `MvPolynomial (Fin ℓ) F` with minimal nonvanishing degree shift `e`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Matrix

/-- Total-degree bound for a finite sum of `MvPolynomial`s. -/
theorem mvPoly_totalDegree_sum_le {F σ ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial σ F) (D : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- Total-degree bound for a finite product of `MvPolynomial`s. -/
theorem mvPoly_totalDegree_prod_le {F σ ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- Total-degree bound for a matrix determinant with additive row+column degree bounds. -/
theorem mvPoly_totalDegree_det_le {F σ ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ F)) (rowDeg colDeg : ι → ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ rowDeg i + colDeg j) :
    A.det.totalDegree ≤ (∑ i : ι, rowDeg i) + (∑ j : ι, colDeg j) := by
  rw [Matrix.det_apply]
  apply mvPoly_totalDegree_sum_le
  intro π _
  have hprod :
      (∏ j : ι, A (π j) j).totalDegree ≤ (∑ i : ι, rowDeg i) + (∑ j : ι, colDeg j) := by
    calc (∏ j : ι, A (π j) j).totalDegree
        ≤ ∑ j : ι, (rowDeg (π j) + colDeg j) :=
          mvPoly_totalDegree_prod_le _ _ _ (fun j _ => h (π j) j)
      _ = (∑ j : ι, rowDeg (π j)) + (∑ j : ι, colDeg j) := Finset.sum_add_distrib
      _ = (∑ i : ι, rowDeg i) + (∑ j : ι, colDeg j) := by rw [Equiv.sum_comp π rowDeg]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · rw [hs, one_smul]
    exact hprod
  · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      MvPolynomial.totalDegree_neg]
    exact hprod

/-- Extract an injective subfamily forming a basis of `span K (range f)` for any finite family. -/
theorem exists_fin_subfamily_basis_span {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Finite ι] (f : ι → W) :
    ∃ (ρ : ℕ) (sel : Fin ρ → ι),
      ρ = Module.finrank K (Submodule.span K (Set.range f)) ∧
      Function.Injective sel ∧
      LinearIndependent K (f ∘ sel) ∧
      Submodule.span K (Set.range (f ∘ sel)) = Submodule.span K (Set.range f) := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range f)
  have hb_fin : b.Finite := (Set.finite_range f).subset hb_sub
  let bFin : Finset W := hb_fin.toFinset
  have hb_coe : (bFin : Set W) = b := hb_fin.coe_toFinset
  let ρ := bFin.card
  have hρ_eq : ρ = Module.finrank K (Submodule.span K (Set.range f)) := by
    rw [← hb_span, ← hb_coe]
    have hli' : LinearIndependent K (fun x : bFin => (x : W)) := by
      let emb0 : bFin → b := fun x => ⟨x.val, hb_coe ▸ x.property⟩
      have hcomp : (fun x : bFin => (x : W)) = ((↑) : b → W) ∘ emb0 := rfl
      rw [hcomp]
      exact hb_li.comp emb0 (fun _ _ h => Subtype.ext (congr_arg (fun z : b => z.val) h))
    have hcard := finrank_span_eq_card hli'
    rw [Subtype.range_coe_subtype] at hcard
    simpa [ρ] using hcard.symm
  obtain ⟨e⟩ : Nonempty (Fin ρ ≃ bFin) := ⟨bFin.equivFin.symm⟩
  have hmem_range : ∀ i : Fin ρ, (e i : W) ∈ Set.range f :=
    fun i => hb_sub (hb_coe ▸ (e i).property)
  let sel : Fin ρ → ι := fun i => Classical.choose (hmem_range i)
  have hfsel : ∀ i : Fin ρ, f (sel i) = (e i : W) := fun i => Classical.choose_spec (hmem_range i)
  have hsel_inj : Function.Injective sel := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hfsel i, ← hfsel j, hij]
  have hli_sel : LinearIndependent K (f ∘ sel) := by
    let emb : Fin ρ → b := fun i => ⟨(e i : W), hb_coe ▸ (e i).property⟩
    have hcomp : (f ∘ sel) = ((↑) : b → W) ∘ emb := by
      funext i
      exact hfsel i
    rw [hcomp]
    apply hb_li.comp emb
    intro i j hij
    apply e.injective
    exact Subtype.ext (congr_arg (fun z : b => z.val) hij)
  have hrange_eq : Set.range (f ∘ sel) = b := by
    ext w
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; rw [hfsel i]; exact hb_coe ▸ (e i).property
    · intro hw
      have hw' : w ∈ bFin := by rw [← Finset.mem_coe, hb_coe]; exact hw
      exact ⟨e.symm ⟨w, hw'⟩, by rw [hfsel, Equiv.apply_symm_apply]⟩
  exact ⟨ρ, sel, hρ_eq, hsel_inj, hli_sel, by rw [hrange_eq, hb_span]⟩

/-- Extend linearly independent `g : ι1 → W` using vectors from `h : ι2 → W` when together they
span `⊤`. -/
theorem exists_fin_extension_to_basis {K W ι1 ι2 : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype ι1] [Finite ι2]
    (g : ι1 → W) (hg : LinearIndependent K g) (h : ι2 → W)
    (hspan : Submodule.span K (Set.range g ∪ Set.range h) = ⊤) :
    ∃ (d : ℕ) (sel : Fin d → ι2),
      Fintype.card ι1 + d = Module.finrank K W ∧
      LinearIndependent K (Sum.elim g (h ∘ sel)) := by
  let U : Submodule K W := Submodule.span K (Set.range g)
  have hdimU : Module.finrank K U = Fintype.card ι1 := finrank_span_eq_card hg
  have hdimQ : Module.finrank K (W ⧸ U) + Fintype.card ι1 = Module.finrank K W := by
    rw [← hdimU]; exact Submodule.finrank_quotient_add_finrank U
  obtain ⟨d, sel, hd_eq, _, hli_q, _⟩ :=
    exists_fin_subfamily_basis_span (K := K) (fun j : ι2 => U.mkQ (h j))
  have hspan_top : Submodule.span K (Set.range (fun j : ι2 => U.mkQ (h j))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨w, rfl⟩ := U.mkQ_surjective q
    have hw : w ∈ Submodule.span K (Set.range g ∪ Set.range h) := by rw [hspan]; trivial
    rw [Submodule.span_union] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    have hu0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    rw [map_add, hu0, zero_add]
    have hv' : U.mkQ v ∈ (Submodule.span K (Set.range h)).map U.mkQ := Submodule.mem_map_of_mem hv
    rwa [Submodule.map_span, ← Set.range_comp] at hv'
  rw [hspan_top, finrank_top] at hd_eq
  refine ⟨d, sel, by omega, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hc
  have hq0 : ∑ b : Fin d, c (Sum.inr b) • U.mkQ (h (sel b)) = 0 := by
    have h1 := congr_arg U.mkQ hc
    rw [map_zero, map_add, map_sum, map_sum] at h1
    have hg0 : ∑ i : ι1, U.mkQ (c (Sum.inl i) • g i) = 0 := Finset.sum_eq_zero fun i _ => by
      rw [map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
    rw [hg0, zero_add] at h1
    simpa [map_smul] using h1
  have hc2 : ∀ b : Fin d, c (Sum.inr b) = 0 :=
    (Fintype.linearIndependent_iff.mp hli_q) (fun b => c (Sum.inr b)) hq0
  have hc1_sum : ∑ i : ι1, c (Sum.inl i) • g i = 0 := by
    have h2 : ∑ b : Fin d, c (Sum.inr b) • h (sel b) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hc2 b, zero_smul])
    rwa [h2, add_zero] at hc
  have hc1 : ∀ i : ι1, c (Sum.inl i) = 0 :=
    (Fintype.linearIndependent_iff.mp hg) (fun i => c (Sum.inl i)) hc1_sum
  rintro (i | b)
  · exact hc1 i
  · exact hc2 b

/-- A family `S ⊆ (Fin k → F)` whose orthogonal complement `{v | ∀ r ∈ S, r ⬝ᵥ v = 0}` is `{0}`
spans `⊤`. -/
theorem span_eq_top_of_dotProduct_eq_zero_imp {F : Type*} [Field F] {k : ℕ}
    (S : Set (Fin k → F)) (h : ∀ v : Fin k → F, (∀ r ∈ S, r ⬝ᵥ v = 0) → v = 0) :
    Submodule.span F S = ⊤ := by
  by_contra hne
  let U := Submodule.span F S
  let Q := (Fin k → F) ⧸ U
  have : Module.Free F Q := Module.Free.of_divisionRing F Q
  have hpos : 0 < Module.finrank F Q := by
    by_contra h0; push Not at h0
    have hbot : (⊤ : Submodule F Q) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [finrank_top]; omega)
    apply hne
    rw [Submodule.eq_top_iff']
    intro x
    exact (Submodule.Quotient.mk_eq_zero U).mp
      (show U.mkQ x ∈ (⊥ : Submodule F Q) by rw [← hbot]; trivial)
  let BQ := Module.finBasis F Q
  let φ : (Fin k → F) →ₗ[F] F := (BQ.coord ⟨0, hpos⟩).comp U.mkQ
  let v : Fin k → F := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ x : Fin k → F, φ x = x ⬝ᵥ v := by
    intro x
    have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : F) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [dotProduct, v, map_smul, smul_eq_mul]
  have hv0 : v = 0 := h v fun r hr => by
    rw [← hφ_eq r]
    change (BQ.coord ⟨0, hpos⟩) (U.mkQ r) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span hr),
      map_zero]
  obtain ⟨q0, hq0⟩ : ∃ q0 : Fin k → F, U.mkQ q0 = BQ ⟨0, hpos⟩ := U.mkQ_surjective _
  have h1 : φ q0 = 1 := by
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, hq0, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [hφ_eq, hv0, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- Abstract Cramer-rule kernel vector over `MvPolynomial (Fin ℓ) F` with sharp total-degree
bound. -/
theorem exists_poly_matrix_kernel_vec {F Row Col : Type*} [Field F] [Fintype Row] [Fintype Col]
    {ℓ : ℕ}
    (M : Matrix Row Col (MvPolynomial (Fin ℓ) F)) (hdim : Fintype.card Row < Fintype.card Col)
    (colDeg : Col → ℕ) (hMdeg : ∀ r c, (M r c).totalDegree ≤ colDeg c)
    (Dbnd : ℕ) (hDbnd : ∀ S : Finset Col, S.card ≤ Fintype.card Row → ∑ c ∈ S, colDeg c ≤ Dbnd) :
    ∃ v : Col → MvPolynomial (Fin ℓ) F,
      (∃ c, v c ≠ 0) ∧ M *ᵥ v = 0 ∧ ∀ c, (v c).totalDegree ≤ Dbnd := by
  classical
  let R := MvPolynomial (Fin ℓ) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let MK : Matrix Row Col K := M.map ι
  obtain ⟨ρ, R_piv, _hρ_eq, hR_inj, hR_li, hR_span⟩ :=
    exists_fin_subfamily_basis_span (K := K) (fun r : Row => MK r)
  have hρ_le_row : ρ ≤ Fintype.card Row := by
    have h1 := Fintype.card_le_of_injective R_piv hR_inj
    simpa using h1
  let MK_sub : Matrix (Fin ρ) Col K := fun i c => MK (R_piv i) c
  have hcol_span_top :
      Submodule.span K (Set.range (fun c : Col => fun i : Fin ρ => MK_sub i c)) = ⊤ := by
    apply span_eq_top_of_dotProduct_eq_zero_imp
    intro lam hlam
    have hrel : ∑ i : Fin ρ, lam i • MK (R_piv i) = 0 := by
      funext c
      rw [Finset.sum_apply, Pi.zero_apply]
      have h0 := hlam (fun i : Fin ρ => MK_sub i c) ⟨c, rfl⟩
      simpa [dotProduct, MK_sub, smul_eq_mul, mul_comm] using h0
    funext i
    exact (Fintype.linearIndependent_iff.mp hR_li) lam hrel i
  obtain ⟨ρ', C_piv, hρ'_eq, hC_inj, hC_li, _⟩ :=
    exists_fin_subfamily_basis_span (K := K) (fun c : Col => fun i : Fin ρ => MK_sub i c)
  rw [hcol_span_top, finrank_top, Module.finrank_fin_fun] at hρ'_eq
  subst ρ'
  let M0 : Matrix (Fin ρ) (Fin ρ) R := fun i j => M (R_piv i) (C_piv j)
  have hM0_det_ne : M0.det ≠ 0 := by
    intro h0
    have hK0 : (M0.map ι).det = 0 := by
      have hd := RingHom.map_det ι M0
      change ι M0.det = (M0.map ι).det at hd
      rw [← hd, h0, map_zero]
    obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hK0
    have hsum0 : ∑ j : Fin ρ, w j • (fun i : Fin ρ => MK_sub i (C_piv j)) = 0 := by
      funext i
      rw [Finset.sum_apply, Pi.zero_apply]
      have hi := congr_fun hw_mul i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [← hi]
      apply Finset.sum_congr rfl
      intro j _
      change w j * ι (M (R_piv i) (C_piv j)) = ι (M (R_piv i) (C_piv j)) * w j
      ring
    have hw0 := (Fintype.linearIndependent_iff.mp hC_li) w hsum0
    exact hw_ne (funext hw0)
  have hex_cstar : ∃ cstar : Col, cstar ∉ Finset.univ.image C_piv := by
    have hlt : (Finset.univ.image C_piv).card < (Finset.univ : Finset Col).card := by
      rw [Finset.card_image_of_injective _ hC_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ]
      omega
    obtain ⟨cstar, _, hcstar⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨cstar, hcstar⟩
  obtain ⟨cstar, hcstar_not⟩ := hex_cstar
  let b : Fin ρ → R := fun i => M (R_piv i) cstar
  let w_piv : Fin ρ → R := M0.cramer b
  let v : Col → R := fun c =>
    if c = cstar then M0.det
    else if h : ∃ j : Fin ρ, C_piv j = c then -w_piv (Classical.choose h)
    else 0
  have hv_cstar : v cstar = M0.det := by simp [v]
  have hv_piv : ∀ j : Fin ρ, v (C_piv j) = -w_piv j := by
    intro j
    have hne : C_piv j ≠ cstar :=
      fun h => hcstar_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hex : ∃ j' : Fin ρ, C_piv j' = C_piv j := ⟨j, rfl⟩
    simp only [v, hne, hex, ↓reduceIte, ↓reduceDIte]
    have hch : Classical.choose hex = j := hC_inj (Classical.choose_spec hex)
    rw [hch]
  have hv_other : ∀ c : Col, c ≠ cstar → c ∉ Finset.univ.image C_piv → v c = 0 := by
    intro c hne hnot
    have hnex : ¬∃ j : Fin ρ, C_piv j = c :=
      fun ⟨j, hj⟩ => hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp [v, hne, hnex]
  have hMv_piv : ∀ i : Fin ρ, (M *ᵥ v) (R_piv i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    have hsub_supp : ∀ c ∈ (Finset.univ : Finset Col),
        c ∉ insert cstar (Finset.univ.image C_piv) → M (R_piv i) c * v c = 0 := by
      intro c _ hc
      rw [Finset.mem_insert, not_or] at hc
      rw [hv_other c hc.left hc.right, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (insert cstar (Finset.univ.image C_piv))) hsub_supp]
    rw [Finset.sum_insert hcstar_not, Finset.sum_image (fun _ _ _ _ h => hC_inj h), hv_cstar]
    simp_rw [hv_piv, mul_neg, Finset.sum_neg_distrib]
    have hcr := congr_fun (Matrix.mulVec_cramer M0 b) i
    simp only [Matrix.mulVec, dotProduct, M0, Pi.smul_apply, smul_eq_mul, b] at hcr
    change M (R_piv i) cstar * M0.det + -∑ x : Fin ρ, M (R_piv i) (C_piv x) * w_piv x = 0
    rw [show ∑ x : Fin ρ, M (R_piv i) (C_piv x) * w_piv x = M0.det * M (R_piv i) cstar from hcr]
    ring
  have hMv_all : M *ᵥ v = 0 := by
    funext r
    apply hι_inj
    rw [Pi.zero_apply, map_zero]
    have hr_mem : MK r ∈ Submodule.span K (Set.range (fun i : Fin ρ => MK (R_piv i))) := by
      change MK r ∈ Submodule.span K (Set.range ((fun r => MK r) ∘ R_piv))
      rw [hR_span]
      exact Submodule.subset_span ⟨r, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hr_mem
    obtain ⟨lam, hlam⟩ := hr_mem
    have hι_mul : ι ((M *ᵥ v) r) = (MK *ᵥ (ι ∘ v)) r := by
      simp [Matrix.mulVec, dotProduct, MK, map_sum, map_mul]
    rw [hι_mul]
    have hrow : (MK *ᵥ (ι ∘ v)) r = MK r ⬝ᵥ (ι ∘ v) := rfl
    rw [hrow, ← hlam]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [Function.comp_apply, mul_assoc, ← Finset.mul_sum]
    have hpiv0 : ∑ c : Col, MK (R_piv i) c * ι (v c) = 0 := by
      have h1 := congr_arg ι (hMv_piv i)
      simpa [Matrix.mulVec, dotProduct, MK, map_sum, map_mul] using h1
    rw [hpiv0, mul_zero]
  have hdet_bnd : ∀ (A : Matrix (Fin ρ) (Fin ρ) R) (idx : Fin ρ → Col),
      Function.Injective idx → (∀ i j, (A i j).totalDegree ≤ colDeg (idx j)) →
      A.det.totalDegree ≤ Dbnd := by
    intro A idx hidx_inj hA
    have h1 := mvPoly_totalDegree_det_le A (fun _ => 0) (fun j => colDeg (idx j))
      (fun i j => by simpa only [zero_add] using hA i j)
    simp only [Finset.sum_const_zero, zero_add] at h1
    have hsum_eq : ∑ j : Fin ρ, colDeg (idx j) = ∑ c' ∈ Finset.univ.image idx, colDeg c' :=
      (Finset.sum_image (fun _ _ _ _ h => hidx_inj h)).symm
    rw [hsum_eq] at h1
    have hcard_le : (Finset.univ.image idx).card ≤ Fintype.card Row := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
      exact hρ_le_row
    exact h1.trans (hDbnd _ hcard_le)
  have hv_deg : ∀ c : Col, (v c).totalDegree ≤ Dbnd := by
    intro c
    by_cases hc1 : c = cstar
    · rw [hc1, hv_cstar]
      exact hdet_bnd M0 C_piv hC_inj (fun i j => hMdeg (R_piv i) (C_piv j))
    · by_cases hex : ∃ j : Fin ρ, C_piv j = c
      · obtain ⟨j0, rfl⟩ := hex
        rw [hv_piv j0, MvPolynomial.totalDegree_neg]
        let A := M0.updateCol j0 b
        let colIdx : Fin ρ → Col := fun j => if j = j0 then cstar else C_piv j
        have hcolIdx_inj : Function.Injective colIdx := by
          intro j1 j2 h
          by_cases h1 : j1 = j0 <;> by_cases h2 : j2 = j0
          · rw [h1, h2]
          · simp only [colIdx, h1, h2, ↓reduceIte] at h
            exact absurd (Finset.mem_image.mpr ⟨j2, Finset.mem_univ j2, h.symm⟩) hcstar_not
          · simp only [colIdx, h1, h2, ↓reduceIte] at h
            exact absurd (Finset.mem_image.mpr ⟨j1, Finset.mem_univ j1, h⟩) hcstar_not
          · simp only [colIdx, h1, h2, ↓reduceIte] at h
            exact hC_inj h
        exact hdet_bnd A colIdx hcolIdx_inj (fun i j => by
          simp only [A, Matrix.updateCol_apply, colIdx]
          by_cases hj : j = j0
          · subst hj
            simpa [b] using hMdeg (R_piv i) cstar
          · simpa [hj, M0] using hMdeg (R_piv i) (C_piv j))
      · have hnot : c ∉ Finset.univ.image C_piv := fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          exact hex ⟨j, hj⟩
        rw [hv_other c hc1 hnot, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
  exact ⟨v, ⟨cstar, by rw [hv_cstar]; exact hM0_det_ne⟩, hMv_all, hv_deg⟩

/-- Symbolic received word `w_sym α j ∈ MvPolynomial (Fin ℓ) F`. -/
@[expose] noncomputable def symWord {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (α : P.D) (j : Fin P.s) : MvPolynomial (Fin ℓ) F :=
  ∑ b : Fin (p + 1), Φ.φ b * MvPolynomial.C (u b α j)

/-- Evaluating `symWord` at `z` recovers `evalWordFamily`. -/
theorem symWord_eval {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (z : Fin ℓ → F) (α : P.D) (j : Fin P.s) :
    MvPolynomial.eval z (symWord P Φ u α j) = evalWordFamily P Φ u z α j := by
  simp [symWord, evalWordFamily, map_sum, map_mul]

/-- Total-degree bound `(symWord P Φ u α j).totalDegree ≤ Δ`. -/
theorem symWord_totalDegree_le {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (α : P.D) (j : Fin P.s) :
    (symWord P Φ u α j).totalDegree ≤ Δ := by
  apply mvPoly_totalDegree_sum_le
  intro b _
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, add_zero]; exact Φ.deg_le b)

/-- Arithmetic helper on Guruswami–Wang degree parameters `gwD1` and `gwD0`. -/
theorem gw_params_arith {n k s r : ℕ} (hk1 : 1 ≤ k) (_hr1 : 1 ≤ r) (_hrs : r ≤ s)
    (_hkn : k - 1 ≤ n * (s - r + 1)) :
    1 ≤ gwD1 n k s r ∧ k ≤ gwD0 n k s r ∧ gwD1 n k s r ≤ gwD0 n k s r ∧
      n * (s - r + 1) < gwD0 n k s r + r * gwD1 n k s r := by
  unfold gwD0 gwD1
  have h1 : 1 ≤ (n * (s - r + 1) + 1 - k) / (r + 1) + 1 := Nat.succ_pos _
  have h2 : k ≤ (n * (s - r + 1) + 1 - k) / (r + 1) + 1 + k - 1 := by omega
  have h3 : (n * (s - r + 1) + 1 - k) / (r + 1) + 1 ≤
      (n * (s - r + 1) + 1 - k) / (r + 1) + 1 + k - 1 := by omega
  have h4 : n * (s - r + 1) <
      ((n * (s - r + 1) + 1 - k) / (r + 1) + 1 + k - 1) +
      r * ((n * (s - r + 1) + 1 - k) / (r + 1) + 1) := by
    set M := n * (s - r + 1)
    set q := (M + 1 - k) / (r + 1)
    set rem := (M + 1 - k) % (r + 1)
    have hdiv' : (r + 1) * q + rem = M + 1 - k := Nat.div_add_mod (M + 1 - k) (r + 1)
    have hrem_le : rem ≤ r := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos r))
    have hmul : M + 2 - k ≤ (r + 1) * (q + 1) := by
      rw [mul_add, mul_one]
      omega
    have heq : (q + 1 + k - 1) + r * (q + 1) = (r + 1) * (q + 1) + k - 1 := by
      have h1' : q + 1 + k - 1 = q + k := by omega
      have h2' : (r + 1) * (q + 1) + k - 1 = (r + 1) * (q + 1) - 1 + k := by
        have : 1 ≤ (r + 1) * (q + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      rw [h1', h2']
      have : (r + 1) * (q + 1) = q + r * (q + 1) + 1 := by ring
      omega
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- Symbolic Guruswami–Wang interpolation over `MvPolynomial (Fin ℓ) F`. -/
theorem symbolic_gw_interpolation {F : Type*} [Field F] {ℓ p Δ r : ℕ}
    (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (u : Fin (p + 1) → P.D → Fin P.s → F) :
    let D1 := gwD1 P.D.card P.k P.s r
    let D0 := gwD0 P.D.card P.k P.s r
    let dZ := gwDZ P.D.card P.k P.s r Δ
    ∃ (a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F) (e : ℕ),
      e < D0 ∧
      (∀ j m, (a j m).totalDegree ≤ dZ) ∧
      (∀ m ≥ D0, a 0 m = 0) ∧
      (∀ (j : Fin r) (m : ℕ), m ≥ D1 → a j.succ m = 0) ∧
      (∀ j m, m < e → a j m = 0) ∧
      (∃ j, a j e ≠ 0) ∧
      (∀ (α : P.D) (τ : Fin (P.s - r + 1)),
        (∑ m ∈ Finset.range (D0 - e),
          a 0 (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) +
        ∑ j : Fin r,
          (∑ m ∈ Finset.range (D1 - e),
            a j.succ (e + m) * MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ m)) *
            symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩ = 0) := by
  intro D1 D0 dZ
  classical
  obtain ⟨_hD1_pos, _hD0_ge_k, hD1_le_D0, hN_gt⟩ := gw_params_arith P.hk hr1 hrs hkn
  let Row := P.D × Fin (P.s - r + 1)
  let Col := Fin D0 ⊕ (Fin r × Fin D1)
  have hRow_card : Fintype.card Row = P.D.card * (P.s - r + 1) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hCol_card : Fintype.card Col = D0 + r * D1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hlt_dim : Fintype.card Row < Fintype.card Col := by
    rw [hRow_card, hCol_card]
    exact hN_gt
  let M : Matrix Row Col (MvPolynomial (Fin ℓ) F) := fun ⟨α, τ⟩ c =>
    match c with
    | Sum.inl m => MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ (m : ℕ))
    | Sum.inr ⟨j, m⟩ =>
        MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ (m : ℕ)) *
          symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩
  let colDeg : Col → ℕ := fun c => match c with | Sum.inl _ => 0 | Sum.inr _ => Δ
  have hMdeg : ∀ row col, (M row col).totalDegree ≤ colDeg col := by
    rintro ⟨α, τ⟩ (m | ⟨j, m⟩)
    · change (MvPolynomial.C ((P.γ ^ (τ : ℕ) * (α : F)) ^ (m : ℕ))).totalDegree ≤ 0
      rw [MvPolynomial.totalDegree_C]
    · simp only [M, colDeg]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact symWord_totalDegree_le P Φ u α _)
  have hDbnd : ∀ S : Finset Col, S.card ≤ Fintype.card Row → ∑ c ∈ S, colDeg c ≤ dZ := by
    intro S hScard
    let Sinr := S.filter (fun c : Col => c.isRight = true)
    have hSinr_sub : Sinr ⊆ S := Finset.filter_subset _ S
    have hsum_eq : ∑ c ∈ S, colDeg c = Sinr.card * Δ := by
      rw [← Finset.sum_subset hSinr_sub]
      · calc ∑ c ∈ Sinr, colDeg c
            = ∑ _c ∈ Sinr, Δ := by
              apply Finset.sum_congr rfl
              intro c hc
              have hr := (Finset.mem_filter.mp hc).right
              cases c with
              | inl _ => simp at hr
              | inr _ => rfl
          _ = Sinr.card * Δ := by simp
      · intro c hc hnot
        cases c with
        | inl _ => rfl
        | inr _ => exfalso; exact hnot (Finset.mem_filter.mpr ⟨hc, rfl⟩)
    have hSinr_le_row : Sinr.card ≤ P.D.card * (P.s - r + 1) := by
      rw [← hRow_card]
      exact (Finset.card_le_card hSinr_sub).trans hScard
    have hSinr_le_inr : Sinr.card ≤ r * D1 := by
      have hsub : Sinr ⊆ (Finset.univ : Finset (Fin r × Fin D1)).image Sum.inr := by
        intro c hc
        have hr := (Finset.mem_filter.mp hc).right
        cases c with
        | inl _ => simp at hr
        | inr p => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ p)
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    rw [hsum_eq, mul_comm]
    exact Nat.mul_le_mul_left Δ (le_min hSinr_le_row hSinr_le_inr)
  obtain ⟨v, ⟨c0, hc0_ne⟩, hMv0, hv_deg⟩ :=
    exists_poly_matrix_kernel_vec M hlt_dim colDeg hMdeg dZ hDbnd
  let a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F := fun j m =>
    Fin.cases
      (if h : m < D0 then v (Sum.inl ⟨m, h⟩) else 0)
      (fun j' => if h : m < D1 then v (Sum.inr (j', ⟨m, h⟩)) else 0)
      j
  have ha_deg : ∀ j m, (a j m).totalDegree ≤ dZ := by
    intro j m
    induction j using Fin.cases with
    | zero => simp only [a, Fin.cases_zero]; split_ifs with h <;> [exact hv_deg _; simp]
    | succ j' => simp only [a, Fin.cases_succ]; split_ifs with h <;> [exact hv_deg _; simp]
  have ha0_ge : ∀ m ≥ D0, a 0 m = 0 := fun m hm => by simp [a, show ¬m < D0 by omega]
  have hasucc_ge : ∀ (j : Fin r) (m : ℕ), m ≥ D1 → a j.succ m = 0 := fun j m hm => by
    simp [a, show ¬m < D1 by omega]
  have hex_nz : ∃ m : ℕ, ∃ j : Fin (r + 1), a j m ≠ 0 := by
    cases c0 with
    | inl m => exact ⟨m.val, 0, by simp [a, m.isLt, hc0_ne]⟩
    | inr p => exact ⟨p.snd.val, p.fst.succ, by simp [a, p.snd.isLt, hc0_ne]⟩
  let e := Nat.find hex_nz
  have he_spec : ∃ j : Fin (r + 1), a j e ≠ 0 := Nat.find_spec hex_nz
  have he_min : ∀ j m, m < e → a j m = 0 := fun j m hm => by
    by_contra hne; exact Nat.find_min hex_nz hm ⟨j, hne⟩
  have he_lt_D0 : e < D0 := by
    by_contra hge; push Not at hge
    obtain ⟨j, hj⟩ := he_spec
    induction j using Fin.cases with
    | zero => exact hj (ha0_ge e hge)
    | succ j' => exact hj (hasucc_ge j' e (by omega))
  refine ⟨a, e, he_lt_D0, ha_deg, ha0_ge, hasucc_ge, he_min, he_spec, ?_⟩
  intro α τ
  have hrow0 := congr_fun hMv0 (α, τ)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow0
  change (∑ c : Fin D0 ⊕ (Fin r × Fin D1), M (α, τ) c * v c) = 0 at hrow0
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hrow0
  let x : F := P.γ ^ (τ : ℕ) * (α : F)
  have hx_ne : x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ P.hγ) (fun h0 => P.hzero (h0 ▸ α.property))
  have hshift : ∀ (D : ℕ) (f : ℕ → MvPolynomial (Fin ℓ) F), (∀ m < e, f m = 0) →
      ∑ m ∈ Finset.range D, f m * MvPolynomial.C (x ^ m) =
        MvPolynomial.C (x ^ e) *
          ∑ m ∈ Finset.range (D - e), f (e + m) * MvPolynomial.C (x ^ m) := by
    intro D f hf0
    by_cases heD : e ≤ D
    · have hDeq : D = e + (D - e) := by omega
      conv_lhs => rw [hDeq, Finset.sum_range_add]
      have hlow : ∑ m ∈ Finset.range e, f m * MvPolynomial.C (x ^ m) = 0 :=
        Finset.sum_eq_zero (fun m hm => by rw [hf0 m (Finset.mem_range.mp hm), zero_mul])
      rw [hlow, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [pow_add, map_mul]; ring
    · have h0_sub : D - e = 0 := by omega
      have hlow : ∑ m ∈ Finset.range D, f m * MvPolynomial.C (x ^ m) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [hf0 m (lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)), zero_mul]
      rw [h0_sub, Finset.range_zero, Finset.sum_empty, hlow, mul_zero]
  have hpart0 : ∑ m : Fin D0, M (α, τ) (Sum.inl m) * v (Sum.inl m) =
      MvPolynomial.C (x ^ e) *
        ∑ m ∈ Finset.range (D0 - e), a 0 (e + m) * MvPolynomial.C (x ^ m) := by
    have hsum1 : ∑ m : Fin D0, M (α, τ) (Sum.inl m) * v (Sum.inl m) =
        ∑ m ∈ Finset.range D0, a 0 m * MvPolynomial.C (x ^ m) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => a 0 m * MvPolynomial.C (x ^ m)) D0]
      exact Finset.sum_congr rfl fun m _ => by simp [a, m.isLt, M, x, mul_comm]
    rw [hsum1]; exact hshift D0 (a 0) (he_min 0)
  have hpart1 : ∀ j : Fin r, ∑ m : Fin D1, M (α, τ) (Sum.inr (j, m)) * v (Sum.inr (j, m)) =
      MvPolynomial.C (x ^ e) *
        ((∑ m ∈ Finset.range (D1 - e), a j.succ (e + m) * MvPolynomial.C (x ^ m)) *
          symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩) := by
    intro j
    have hsum1 : ∑ m : Fin D1, M (α, τ) (Sum.inr (j, m)) * v (Sum.inr (j, m)) =
        (∑ m ∈ Finset.range D1, a j.succ m * MvPolynomial.C (x ^ m)) *
          symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩ := by
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun m =>
        a j.succ m * MvPolynomial.C (x ^ m) *
          symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩) D1]
      exact Finset.sum_congr rfl fun m _ => by
        simp only [a, Fin.cases_succ, m.isLt, ↓reduceDIte, M, x]; ring
    rw [hsum1, hshift D1 (a j.succ) (he_min j.succ), mul_assoc]
  rw [hpart0] at hrow0
  simp_rw [hpart1] at hrow0
  rw [← Finset.mul_sum, ← mul_add] at hrow0
  have hCxe : (MvPolynomial.C (x ^ e) : MvPolynomial (Fin ℓ) F) ≠ 0 :=
    fun h0 => pow_ne_zero e hx_ne (MvPolynomial.C_eq_zero.mp h0)
  exact (mul_eq_zero.mp hrow0).resolve_left hCxe

end Cslib.Code.FoldedRSProximityGaps
