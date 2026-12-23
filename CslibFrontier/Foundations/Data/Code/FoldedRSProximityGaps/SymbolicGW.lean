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

import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import Mathlib.Algebra.MvPolynomial.CommRing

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
    (∑ i ∈ s, f i).totalDegree ≤ D :=
  MvPolynomial.totalDegree_finsetSum_le h

/-- Total-degree bound for a finite product of `MvPolynomial`s. -/
theorem mvPoly_totalDegree_prod_le {F σ ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i :=
  (MvPolynomial.totalDegree_finsetProd s f).trans (Finset.sum_le_sum h)

/-- Total-degree bound for a matrix determinant with additive row+column degree bounds. -/
theorem mvPoly_totalDegree_det_le {F σ ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ F)) (rowDeg colDeg : ι → ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ rowDeg i + colDeg j) :
    A.det.totalDegree ≤ (∑ i : ι, rowDeg i) + (∑ j : ι, colDeg j) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun π _ => ?_
  have hprod : (∏ j : ι, A (π j) j).totalDegree ≤ (∑ i, rowDeg i) + ∑ j, colDeg j :=
    (mvPoly_totalDegree_prod_le _ _ _ fun j _ => h (π j) j).trans_eq <| by
      rw [Finset.sum_add_distrib, Equiv.sum_comp π]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
    simpa [hs, Units.smul_def, neg_one_zsmul] using hprod

/-- Extract an injective subfamily forming a basis of `span K (range f)` for any finite family. -/
theorem exists_fin_subfamily_basis_span {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Finite ι] (f : ι → W) :
    ∃ (ρ : ℕ) (sel : Fin ρ → ι),
      ρ = Module.finrank K (Submodule.span K (Set.range f)) ∧
      Function.Injective sel ∧
      LinearIndependent K (f ∘ sel) ∧
      Submodule.span K (Set.range (f ∘ sel)) = Submodule.span K (Set.range f) := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range f)
  let _ : Fintype b := ((Set.finite_range f).subset hb_sub).fintype
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  choose sel hfsel using fun i : Fin (Fintype.card b) => hb_sub (e i).property
  have hcomp : f ∘ sel = Subtype.val ∘ e := funext hfsel
  have hli : LinearIndependent K (f ∘ sel) := hcomp ▸ hb_li.comp e e.injective
  have hrange : Set.range (f ∘ sel) = b := by
    rw [hcomp, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
  exact ⟨Fintype.card b, sel,
    (Fintype.card_fin _).symm.trans <|
      (finrank_span_eq_card hli).symm.trans (by rw [hrange, hb_span]),
    fun i j hij => e.injective (Subtype.ext (by rw [← hfsel i, ← hfsel j, hij])),
    hli, by rw [hrange, hb_span]⟩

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
  obtain ⟨d, sel, hd_eq, _, hli_q, _⟩ := exists_fin_subfamily_basis_span (K := K) (U.mkQ ∘ h)
  have hspan_q : Submodule.span K (Set.range (U.mkQ ∘ h)) = ⊤ :=
    Submodule.eq_top_iff'.2 fun q => by
      obtain ⟨w, rfl⟩ := U.mkQ_surjective q
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1
        (show w ∈ U ⊔ Submodule.span K (Set.range h) by
          rw [← Submodule.span_union, hspan]
          trivial)
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hu, zero_add,
        Set.range_comp, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hv
  have hdim := Submodule.finrank_quotient_add_finrank U
  rw [finrank_span_eq_card hg] at hdim
  rw [hspan_q, finrank_top] at hd_eq
  refine ⟨d, sel, by omega, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩
  rw [Fintype.sum_sum_type] at hc
  have hc2 : ∀ b, c (.inr b) = 0 := Fintype.linearIndependent_iff.1 hli_q _ <| by
    have hg0 : ∑ i, c (.inl i) • U.mkQ (g i) = 0 := sum_eq_zero fun i _ => by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span ⟨i, rfl⟩),
        smul_zero]
    simpa only [map_add, map_sum, map_smul, map_zero, Sum.elim_inl, Sum.elim_inr, hg0, zero_add,
      Function.comp_apply] using congrArg U.mkQ hc
  have hc1 := Fintype.linearIndependent_iff.1 hg _ (by simpa [hc2] using hc)
  rintro (i | b) <;> [exact hc1 i; exact hc2 b]

/-- A family `S ⊆ (Fin k → F)` whose orthogonal complement `{v | ∀ r ∈ S, r ⬝ᵥ v = 0}` is `{0}`
spans `⊤`. -/
theorem span_eq_top_of_dotProduct_eq_zero_imp {F : Type*} [Field F] {k : ℕ}
    (S : Set (Fin k → F)) (h : ∀ v : Fin k → F, (∀ r ∈ S, r ⬝ᵥ v = 0) → v = 0) :
    Submodule.span F S = ⊤ := by_contra fun hne => by
  obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let v : Fin k → F := fun j => φ (Pi.single j 1)
  have hφ (x : Fin k → F) : φ x = x ⬝ᵥ v := by
    conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : F) from funext fun _ => by
      simp [Pi.single_apply]]
    simp [dotProduct, v, map_sum, map_smul]
  have hv : v = 0 := h v fun r hr => by rw [← hφ, hφ_le (Submodule.subset_span hr)]
  exact hφ_ne (LinearMap.ext fun x => by simp [hφ, hv])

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
  let MK : Matrix Row Col K := M.map ι
  obtain ⟨ρ, R_piv, _, hR_inj, hR_li, hR_span⟩ :=
    exists_fin_subfamily_basis_span (K := K) (fun r : Row => MK r)
  have hρ_le_row : ρ ≤ Fintype.card Row := by simpa using Fintype.card_le_of_injective R_piv hR_inj
  let MK_sub : Matrix (Fin ρ) Col K := fun i c => MK (R_piv i) c
  have hcol_span : Submodule.span K (Set.range fun c : Col => fun i : Fin ρ => MK_sub i c) = ⊤ :=
    span_eq_top_of_dotProduct_eq_zero_imp _ fun lam hlam => funext <|
      Fintype.linearIndependent_iff.1 hR_li lam <| funext fun c => by
        simpa [sum_apply, dotProduct, MK_sub, mul_comm] using hlam (fun i => MK_sub i c) ⟨c, rfl⟩
  obtain ⟨ρ', C_piv, hρ'_eq, hC_inj, hC_li, _⟩ :=
    exists_fin_subfamily_basis_span (K := K) (fun c : Col => fun i : Fin ρ => MK_sub i c)
  rw [hcol_span, finrank_top, Module.finrank_fin_fun] at hρ'_eq
  subst ρ'
  let M0 : Matrix (Fin ρ) (Fin ρ) R := fun i j => M (R_piv i) (C_piv j)
  have hM0_det_ne : M0.det ≠ 0 := fun h0 => isUnit_iff_ne_zero.1
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hC_li))
    (Matrix.det_transpose (M0.map ι) ▸ (RingHom.map_det ι M0).symm.trans (by rw [h0, map_zero]))
  obtain ⟨cstar, -, hcstar⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.image C_piv) (t := univ) (by rw [card_image_of_injective _ hC_inj]; simp; omega)
  have hcstar_ne (j : Fin ρ) : C_piv j ≠ cstar :=
    fun h => hcstar (h ▸ mem_image_of_mem C_piv (mem_univ j))
  let b : Fin ρ → R := fun i => M (R_piv i) cstar
  let w_piv : Fin ρ → R := M0.cramer b
  let v : Col → R := Pi.single cstar M0.det - ∑ j : Fin ρ, Pi.single (C_piv j) (w_piv j)
  have hv_cstar : v cstar = M0.det := by simp [v, fun j => (hcstar_ne j).symm]
  have hMv_piv (i : Fin ρ) : (M *ᵥ v) (R_piv i) = 0 := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_single, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul,
      show ∑ x : Fin ρ, M (R_piv i) (C_piv x) * w_piv x = M0.det * M (R_piv i) cstar from
        congrFun (Matrix.mulVec_cramer M0 b) i]
    ring
  have hdet_bnd (A : Matrix (Fin ρ) (Fin ρ) R) (idx : Fin ρ → Col) (hidx : Function.Injective idx)
      (hA : ∀ i j, (A i j).totalDegree ≤ colDeg (idx j)) : A.det.totalDegree ≤ Dbnd :=
    (mvPoly_totalDegree_det_le A (fun _ => 0) (colDeg ∘ idx) (by simpa using hA)).trans <| by
      simpa [← sum_image fun _ _ _ _ h => hidx h] using
        hDbnd (univ.image idx) (by rw [card_image_of_injective _ hidx]; simpa using hρ_le_row)
  refine ⟨v, ⟨cstar, hv_cstar.symm ▸ hM0_det_ne⟩, funext fun r => IsFractionRing.injective R K <| by
      simpa [Matrix.mulVec, dotProduct, MK, ι, map_sum, map_mul] using
        ForMathlib.dotProduct_eq_zero_of_mem_span_left (Set.forall_mem_range.2 fun i => by
            simpa [Matrix.mulVec, dotProduct, MK, ι, map_sum, map_mul] using congrArg ι (hMv_piv i))
          (show MK r ∈ Submodule.span K (Set.range ((fun r => MK r) ∘ R_piv)) from
            hR_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩),
    fun c => if hc1 : c = cstar then
        hc1 ▸ hv_cstar.symm ▸ hdet_bnd M0 C_piv hC_inj fun i j => hMdeg (R_piv i) (C_piv j)
      else if hex : ∃ j, C_piv j = c then
        let ⟨j0, hj0⟩ := hex
        hj0 ▸ (show v (C_piv j0) = -w_piv j0 by
            simp [v, Pi.single_apply, hcstar_ne j0, hC_inj.eq_iff]).symm ▸
          (MvPolynomial.totalDegree_neg (w_piv j0)).trans_le <|
          hdet_bnd (M0.updateCol j0 b) (Function.update C_piv j0 cstar) (fun j1 j2 h => by
              by_cases h1 : j1 = j0 <;> by_cases h2 : j2 = j0
              · exact h1.trans h2.symm
              · exact absurd (by simpa [h1, h2] using h.symm) (hcstar_ne j2)
              · exact absurd (by simpa [h1, h2] using h) (hcstar_ne j1)
              · exact hC_inj (by simpa [h1, h2] using h))
            fun _ _ => by
              rw [Matrix.updateCol_apply, Function.update_apply]
              split_ifs <;> exact hMdeg _ _
      else by simp [v, hc1, fun j => show C_piv j ≠ c from fun h => hex ⟨j, h⟩]⟩

/-- Symbolic received word `w_sym α j ∈ MvPolynomial (Fin ℓ) F`. -/
@[expose] noncomputable def symWord {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (α : P.D) (j : Fin P.s) : MvPolynomial (Fin ℓ) F :=
  ∑ b : Fin (p + 1), Φ.φ b * MvPolynomial.C (u b α j)

/-- Evaluating `symWord` at `z` recovers `evalWordFamily`. -/
@[simp]
theorem symWord_eval {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (z : Fin ℓ → F) (α : P.D) (j : Fin P.s) :
    MvPolynomial.eval z (symWord P Φ u α j) = evalWordFamily P Φ u z α j := by
  simp [symWord, evalWordFamily, map_sum, map_mul]

/-- Total-degree bound `(symWord P Φ u α j).totalDegree ≤ Δ`. -/
theorem symWord_totalDegree_le {F : Type*} [Field F] {ℓ p Δ : ℕ} (P : FRSParams F)
    (Φ : PolyFamily F ℓ p Δ) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (α : P.D) (j : Fin P.s) :
    (symWord P Φ u α j).totalDegree ≤ Δ :=
  MvPolynomial.totalDegree_finsetSum_le fun b _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [Φ.deg_le b])

/-- Arithmetic helper on Guruswami–Wang degree parameters `gwD1` and `gwD0`. -/
theorem gw_params_arith {n k s r : ℕ} (hk1 : 1 ≤ k) (_hr1 : 1 ≤ r) (_hrs : r ≤ s)
    (_hkn : k - 1 ≤ n * (s - r + 1)) :
    1 ≤ gwD1 n k s r ∧ k ≤ gwD0 n k s r ∧ gwD1 n k s r ≤ gwD0 n k s r ∧
      n * (s - r + 1) < gwD0 n k s r + r * gwD1 n k s r := by
  unfold gwD0 gwD1
  set M := n * (s - r + 1)
  have hdiv := Nat.div_add_mod (M + 1 - k) (r + 1)
  have hmod : (M + 1 - k) % (r + 1) ≤ r := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos r))
  generalize (M + 1 - k) / (r + 1) = q at hdiv ⊢
  have hring : q + r * (q + 1) + 1 = (r + 1) * q + (r + 1) := by ring
  omega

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
  obtain ⟨_, _, hD1_le_D0, hN_gt⟩ := gw_params_arith P.hk hr1 hrs hkn
  let Row := P.D × Fin (P.s - r + 1)
  let Col := Fin D0 ⊕ (Fin r × Fin D1)
  let xpt (α : P.D) (τ : Fin (P.s - r + 1)) : F := P.γ ^ (τ : ℕ) * (α : F)
  let M : Matrix Row Col (MvPolynomial (Fin ℓ) F) := fun ⟨α, τ⟩ => Sum.elim
    (fun m => MvPolynomial.C (xpt α τ ^ (m : ℕ)))
    (fun ⟨j, m⟩ => MvPolynomial.C (xpt α τ ^ (m : ℕ)) *
      symWord P Φ u α ⟨(τ : ℕ) + (j : ℕ), by omega⟩)
  let colDeg : Col → ℕ := fun c => if c.isRight then Δ else 0
  obtain ⟨v, ⟨c0, hc0_ne⟩, hMv0, hv_deg⟩ := exists_poly_matrix_kernel_vec M
    (by simpa [Row, Col] using hN_gt) colDeg
    (fun ⟨α, τ⟩ c => c.casesOn (fun _ => (MvPolynomial.totalDegree_C _).le) fun ⟨j, _⟩ =>
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        simpa only [colDeg, Sum.isRight_inr, ↓reduceIte, MvPolynomial.totalDegree_C, zero_add] using
          symWord_totalDegree_le P Φ u α _)
    dZ fun S hS => by
      rw [show ∑ c ∈ S, colDeg c = Δ * (S.filter (·.isRight = true)).card by
        simp [colDeg, sum_ite, mul_comm]]
      exact Nat.mul_le_mul_left Δ <| le_min ((card_filter_le _ _).trans (by simpa [Row] using hS))
        ((card_le_card (t := univ.image Sum.inr) fun c hc => by
          rcases c with _ | _ <;> simp_all).trans (by
            rw [card_image_of_injective _ Sum.inr_injective]
            simp [D1]))
  let a : Fin (r + 1) → ℕ → MvPolynomial (Fin ℓ) F := Fin.cases
    (fun m => if h : m < D0 then v (.inl ⟨m, h⟩) else 0)
    (fun j' m => if h : m < D1 then v (.inr (j', ⟨m, h⟩)) else 0)
  have hex_nz : ∃ m, ∃ j, a j m ≠ 0 := match c0, hc0_ne with
    | .inl m, h => ⟨m, 0, by simp [a, m.isLt, h]⟩
    | .inr ⟨j, m⟩, h => ⟨m, j.succ, by simp [a, m.isLt, h]⟩
  let e := Nat.find hex_nz
  have he_min j m (hm : m < e) : a j m = 0 := not_ne_iff.1 fun h => Nat.find_min hex_nz hm ⟨j, h⟩
  refine ⟨a, e, by_contra fun hge => let ⟨j, hj⟩ := Nat.find_spec hex_nz
      Fin.cases (motive := fun j => a j e ≠ 0 → False)
        (fun h => h (by simp [a, Nat.not_lt.2 (by omega : e ≥ D0)]))
        (fun j' h => h (by simp [a, Nat.not_lt.2 (by omega : e ≥ D1)])) j hj,
    fun j m => by
      cases j using Fin.cases <;> dsimp only [a, Fin.cases_zero, Fin.cases_succ] <;>
        split_ifs <;> first | exact hv_deg _ | simp,
    fun m hm => by simp [a, Nat.not_lt.2 hm], fun j m hm => by simp [a, Nat.not_lt.2 hm],
    he_min, Nat.find_spec hex_nz, fun α τ => (mul_eq_zero.1 (by
      have hshift (D : ℕ) (f : ℕ → MvPolynomial (Fin ℓ) F) (hf0 : ∀ m < e, f m = 0) :
          ∑ m : Fin D, MvPolynomial.C (xpt α τ ^ (m : ℕ)) * f m = MvPolynomial.C (xpt α τ ^ e) *
            ∑ m ∈ range (D - e), f (e + m) * MvPolynomial.C (xpt α τ ^ m) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => MvPolynomial.C (xpt α τ ^ m) * f m)]
        rcases le_or_gt e D with heD | hDe
        · conv_lhs => rw [← Nat.add_sub_cancel' heD, sum_range_add]
          rw [sum_eq_zero fun m hm => by rw [hf0 m (mem_range.1 hm), mul_zero], zero_add, mul_sum]
          exact sum_congr rfl fun m _ => by
            rw [pow_add, map_mul]
            ring
        · rw [Nat.sub_eq_zero_of_le hDe.le, range_zero, sum_empty, mul_zero]
          exact sum_eq_zero fun m hm => by rw [hf0 m ((mem_range.1 hm).trans hDe), mul_zero]
      rw [mul_add, ← hshift D0 (a 0) (he_min 0), mul_sum]
      have hcon := congrFun hMv0 (α, τ)
      simp only [Matrix.mulVec, dotProduct, M, Col, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hcon
      exact Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun m _ => by simp [a, m.isLt]) <|
        sum_congr rfl fun j _ => by
          rw [← mul_assoc, ← hshift D1 (a j.succ) (he_min j.succ), sum_mul]
          exact sum_congr rfl fun m _ => by
            simp only [a, Fin.cases_succ, m.isLt, ↓reduceDIte]
            ring) hcon : MvPolynomial.C (xpt α τ ^ e) * _ = 0)).resolve_left <|
      MvPolynomial.C_ne_zero.2 <| pow_ne_zero e <|
        mul_ne_zero (pow_ne_zero _ P.hγ) fun h => P.hzero (h ▸ α.property)⟩

end Cslib.Code.FoldedRSProximityGaps
