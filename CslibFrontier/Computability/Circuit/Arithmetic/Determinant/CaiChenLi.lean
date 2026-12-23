/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi.Schur
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianPermanent
import CslibFrontier.Tactic.TotalDegree
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A quadratic determinantal complexity lower bound for the permanent in characteristic ≠ 2

Over any field `K` with `(2 : K) ≠ 0` and every `n : ℕ`, the determinantal complexity of the
generic `n × n` permanent satisfies
`n ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent`
(`sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero`). This library-original proof
extends the `n ^ 2 / 2` bound of Mignon and Ressayre [MignonRessayre2004] (stated over
characteristic zero and generalized in `DeterminantalComplexity.lean` to `(n - 1)! ≠ 0`) to every
`n` and every field with `(2 : K) ≠ 0`, alongside the prior characteristic-`≠ 2` quadratic lower
bound of Cai, Chen, and Li [CaiChenLi2010] (*Computational Complexity* 19(1), 2010, §2.2,
Corollary 2.4, p. 43; see `caichenli2010` in `manual/sources.md`), which obtains
`(n - 2)(n - 3) / 2` for infinitely many positive `n` in each odd prime characteristic. Both
bounds have leading coefficient `1 / 2`, while this theorem strengthens the finite-size bound
(`n ^ 2 / 2` vs. `(n - 2)(n - 3) / 2` on the sizes covered by the paper) and covers every `n : ℕ`
and every field of characteristic `≠ 2`.

## Proof architecture

The cases `n < 4` follow directly from `sq_le_two_mul_determinantalComplexity_permanent` because
`(n - 1)! ∈ {1, 2}` is nonzero by `h2`. For `4 ≤ n`, the proof uses a self-contained two-parameter
deformation over `L := RatFunc (RatFunc K)` with `s := RatFunc.X : RatFunc K` and
`t := RatFunc.X : L`, factored across five internal helper modules under `Determinant/CaiChenLi/`:

* `BlockPermanent`: low-order coefficients (`t ^ 0`, `t ^ 1`, `t ^ 2`) of permanents of
  `diag(d) + t (J - I)` blocks in terms of elementary symmetric sums.
* `Deformation`: `cclD`, `cclQ`, `cclAPS`, `cclPSPoint`, `cclPoint`, vanishing permanent, and
  low-order gradient/Hessian formulas.
* `Kernel`: kernel characterization `ker (cclH K n 0) = span {cclV K n k | 2 ≤ k.val}`, scaled
  row/column/diagonal formulas for `cclH K n 0`, and `cclH_zero_mulVec_cclZ`.
* `Preimages`: uniform order-1/order-2 entry lemmas, closed forms for `cclH K n 1 *ᵥ cclZ` and
  `cclH K n 1 *ᵥ cclV`, `cclH_zero_mulVec_cclZ1`, and the Case 2 scalar identities.
* `Schur`: `cclH_zero_mulVec_cclW` and the uniform Schur complement `ccl_schur_entry`.

This file keeps the tangent-space determinant rank bound (Section 1), power-series kernel
elimination and denominator clearing for both `(n : K) - 1 ≠ 0` and `(n : K) - 1 = 0` (Section 2),
and the public headline theorem (Section 3).

## Main results

* `Cslib.Circuits.Arithmetic.sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero`:
  `n ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent` whenever `(2 : K) ≠ 0`.

## References

* [J.-Y. Cai, X. Chen, D. Li, *Quadratic lower bound for permanent vs. determinant in any
  characteristic*][CaiChenLi2010]
* [T. Mignon, N. Ressayre, *A quadratic bound for the determinant and permanent
  problem*][MignonRessayre2004]
-/

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.Matrix (isHomogeneous_permanent_mvPolynomialX)
open Cslib.ForMathlib.MvPolynomial (gradient_map_eq hessian_map_eq)
open Cslib.ForMathlib.MvPolynomial.IsHomogeneous (dotProduct_gradient hessian_mulVec_self)
open Cslib.Circuits.Arithmetic.CaiChenLi.Internal

/-! ### Section 1: General Hessian identities and tangent-space determinant bound -/

/-- Basis matrix whose rows span `ker (fun v => dotProduct g v)` when `g p₀ ≠ 0`. -/
private noncomputable def kerBasis {σ L : Type*} [Field L] [DecidableEq σ] (g : σ → L) (p₀ : σ) :
    Matrix {p : σ // p ≠ p₀} σ L :=
  Matrix.of fun p q => if q = p.val then 1 else if q = p₀ then -(g p.val / g p₀) else 0

/-- Action of a row of `kerBasis g p₀` on any vector `v`. -/
private theorem mulVec_kerBasis_apply {σ L : Type*} [Field L] [Fintype σ] [DecidableEq σ]
    {g : σ → L} {p₀ : σ} (v : σ → L) (w : {p : σ // p ≠ p₀}) :
    (kerBasis g p₀).mulVec v w = v w.val - (g w.val / g p₀) * v p₀ := by
  change ∑ p, kerBasis g p₀ w p * v p = _
  have hterm (p : σ) : kerBasis g p₀ w p * v p =
      (if p = w.val then v w.val else 0) +
        (if p = p₀ then -(g w.val / g p₀) * v p₀ else 0) := by
    simp only [kerBasis, Matrix.of_apply]
    by_cases hpw : p = w.val
    · subst hpw; simp only [↓reduceIte, w.prop, one_mul, add_zero]
    · by_cases hpp0 : p = p₀
      · subst hpp0; simp only [hpw, ↓reduceIte, zero_add]
      · simp only [hpw, hpp0, ↓reduceIte, zero_mul, add_zero]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Each row of `kerBasis g p₀` is orthogonal to `g` when `g p₀ ≠ 0`. -/
private theorem dotProduct_kerBasis_row {σ L : Type*} [Field L] [Fintype σ] [DecidableEq σ]
    {g : σ → L} {p₀ : σ} (hp₀ : g p₀ ≠ 0) (w : {p : σ // p ≠ p₀}) :
    ∑ p, g p * kerBasis g p₀ w p = 0 := by
  have h := mulVec_kerBasis_apply (g := g) (p₀ := p₀) g w
  rw [div_mul_cancel₀ _ hp₀, sub_self] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- If row `z` and column `z` of `M` vanish, the gradient of `det` at `M` vanishes off `(z, z)`. -/
private theorem gradient_det_eq_zero_of_zero_row_col {κ L : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing L] {M : Matrix κ κ L} {z : κ} (hcol : ∀ i, M i z = 0) (hrow : ∀ j, M z j = 0)
    {r c : κ} (hrc : (r, c) ≠ (z, z)) :
    gradient (fun p : κ × κ => M p.1 p.2) (Matrix.mvPolynomialX κ κ L).det (r, c) = 0 := by
  rw [Matrix.det_mvPolynomialX_eq_sum, Cslib.ForMathlib.Matrix.gradient_sum_smul_prod_X]
  refine Finset.sum_eq_zero fun σ _ => ?_
  dsimp only
  split_ifs with hσ
  · suffices h0 : ∏ i ∈ Finset.univ.erase c, M (σ i) i = 0 by rw [h0, mul_zero]
    by_cases hc : c = z
    · have hr : r ≠ z := fun h => hrc (Prod.ext h hc)
      refine Finset.prod_eq_zero (i := σ.symm z) ?_ (by rw [σ.apply_symm_apply, hrow])
      exact Finset.mem_erase.2 ⟨fun h => hr (hσ.symm.trans (by rw [← h, σ.apply_symm_apply])),
        Finset.mem_univ _⟩
    · exact Finset.prod_eq_zero (i := z) (Finset.mem_erase.2 ⟨Ne.symm hc, Finset.mem_univ _⟩)
        (hcol _)
  · rfl

/-- If row `z` and column `z` of `M` vanish, the Hessian of `det` at `M` vanishes whenever `a`
avoids row `z` and column `z` and `b ≠ (z, z)`. -/
private theorem hessian_det_eq_zero_of_zero_row_col {κ L : Type*} [Fintype κ] [DecidableEq κ]
    [Field L] {M : Matrix κ κ L} {z : κ} (hcol : ∀ i, M i z = 0) (hrow : ∀ j, M z j = 0)
    {r c r' c' : κ} (hr : r ≠ z) (hc : c ≠ z) (hb : (r', c') ≠ (z, z)) :
    hessian (fun p : κ × κ => M p.1 p.2) (Matrix.mvPolynomialX κ κ L).det (r, c) (r', c') = 0 := by
  rw [Matrix.det_mvPolynomialX_eq_sum, Matrix.hessian_sum_smul_prod_X]
  refine Finset.sum_eq_zero fun σ _ => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨_, h1, h2⟩ := h
    suffices h0 : ∏ i ∈ (Finset.univ.erase c').erase c, M (σ i) i = 0 by rw [h0, mul_zero]
    by_cases hc' : c' = z
    · have hr' : r' ≠ z := fun heq => hb (Prod.ext heq hc')
      refine Finset.prod_eq_zero (i := σ.symm z) ?_ (by rw [σ.apply_symm_apply, hrow])
      refine Finset.mem_erase.2 ⟨fun heq => hr (h1.symm.trans (by rw [← heq, σ.apply_symm_apply])),
        Finset.mem_erase.2 ⟨fun heq => hr' (h2.symm.trans (by rw [← heq, σ.apply_symm_apply])),
          Finset.mem_univ _⟩⟩
    · exact Finset.prod_eq_zero (i := z)
        (Finset.mem_erase.2 ⟨Ne.symm hc, Finset.mem_erase.2 ⟨Ne.symm hc', Finset.mem_univ _⟩⟩)
        (hcol _)
  · rfl

/-- Any singular square matrix over a field can be multiplied on both sides by invertible matrices
so that row `z` and column `z` both vanish for some `z`. -/
private theorem exists_mul_zero_row_col {κ L : Type*} [Fintype κ] [DecidableEq κ] [Field L]
    (M : Matrix κ κ L) (hM : M.det = 0) :
    ∃ P Q : Matrix κ κ L, P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      ∃ z : κ, (∀ i, (P * M * Q) i z = 0) ∧ (∀ j, (P * M * Q) z j = 0) := by
  obtain ⟨Q, hQ, z, hMQ_col⟩ := Cslib.ForMathlib.Matrix.exists_mul_zero_col hM
  have hMQ_det : (M * Q).transpose.det = 0 := by
    rw [Matrix.det_transpose, Matrix.det_mul, hM, zero_mul]
  obtain ⟨P₀, hP₀, w, hP₀_col⟩ := Cslib.ForMathlib.Matrix.exists_mul_zero_col hMQ_det
  let P : Matrix κ κ L := P₀.transpose.submatrix (Equiv.swap w z) id
  have hP : P.det ≠ 0 := by
    rw [show P = P₀.transpose.submatrix (Equiv.swap w z) id from rfl, Matrix.det_permute,
      Matrix.det_transpose]
    refine mul_ne_zero ?_ hP₀
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap w z)) with h | h <;> simp [h]
  refine ⟨P, Q, hP, hQ, z, fun i => ?_, fun j => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hMQ_col k, mul_zero]
  · rw [Matrix.mul_assoc]
    have hw_row : (P₀.transpose * (M * Q)) w j = 0 := by
      rw [← Matrix.transpose_transpose (M * Q), ← Matrix.transpose_mul]
      exact hP₀_col j
    simpa only [P, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.swap_apply_right, id_eq] using
      hw_row

/-- Rank bound `≤ 2 * card κ - 2` when column `(z, z)` of `Bᵀ` vanishes and `H` is supported on
row `z`, column `z`, and `(z, z)`. -/
private theorem rank_hessian_zero_row_col_le {κ τ L : Type*} [Field L] [Fintype κ] [Finite τ]
    (z : κ) (H : Matrix (κ × κ) (κ × κ) L) (B : Matrix (κ × κ) τ L)
    (hBzz : ∀ w, B (z, z) w = 0)
    (hH : ∀ r c r' c', r ≠ z → c ≠ z → (r', c') ≠ (z, z) → H (r, c) (r', c') = 0) :
    (B.transpose * H * B).rank ≤ 2 * Fintype.card κ - 2 := by
  classical
  let H' : Matrix (κ × κ) (κ × κ) L := Matrix.of fun a b =>
    if a = (z, z) ∨ b = (z, z) then 0 else H a b
  have hprod : B.transpose * H * B = B.transpose * H' * B := by
    ext w₁ w₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H', Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = (z, z)
    · subst hb; simp only [hBzz w₂, mul_zero]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = (z, z)
      · subst ha; simp only [hBzz w₁, zero_mul]
      · simp only [ha, hb, or_self, ↓reduceIte]
  let S := {a : κ × κ // (a.1 = z ∧ a.2 ≠ z) ∨ (a.2 = z ∧ a.1 ≠ z)}
  let E : Matrix (κ × κ) S L := Matrix.of fun a s => if a = s.val then 1 else 0
  have hfac : H' = E * H'.submatrix Subtype.val id := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases ha : (a.1 = z ∧ a.2 ≠ z) ∨ (a.2 = z ∧ a.1 ≠ z)
    · rw [Finset.sum_eq_single ⟨a, ha⟩
        (fun s _ hs => by simp only [E, Matrix.of_apply,
          show a ≠ s.val from fun h => hs (Subtype.ext h.symm), ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [E, Matrix.of_apply, ↓reduceIte, one_mul, Matrix.submatrix_apply, id_eq]
    · have hz : H' a b = 0 := by
        simp only [H', Matrix.of_apply]
        split_ifs with hzz
        · rfl
        · push Not at ha hzz
          exact hH a.1 a.2 b.1 b.2 (fun h => hzz.1 (Prod.ext h (ha.1 h)))
            (fun h => hzz.1 (Prod.ext (ha.2 h) h)) hzz.2
      rw [hz]
      exact (Finset.sum_eq_zero fun s _ => by
        simp only [E, Matrix.of_apply, show a ≠ s.val from fun h => ha (h ▸ s.prop),
          ↓reduceIte, zero_mul]).symm
  have hScard : Fintype.card S = 2 * Fintype.card κ - 2 := by
    rw [Fintype.card_subtype_or_disjoint _ _ (fun _ h1 h2 a ha => (h2 a ha).2 (h1 a ha).1)]
    have h1 : Fintype.card {a : κ × κ // a.1 = z ∧ a.2 ≠ z} = Fintype.card κ - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeProdEquivProd (p := (· = z)) (q := (· ≠ z))),
        Fintype.card_prod, Fintype.card_subtype_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, one_mul]
    have h2 : Fintype.card {a : κ × κ // a.2 = z ∧ a.1 ≠ z} = Fintype.card κ - 1 := by
      rw [Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => and_comm).trans
          (Equiv.subtypeProdEquivProd (p := (· ≠ z)) (q := (· = z)))),
        Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, mul_one]
    rw [h1, h2]
    omega
  rw [hprod]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    ((hfac ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans_eq hScard)

/-- **Tangent-space determinant Hessian bound**: at any smooth zero `x` of an affine `κ × κ`
determinant (`gradient x A.det p₀ ≠ 0`), the Hessian restricted to `ker (gradient x A.det)` via
`kerBasis` has rank at most `2 * card κ - 2`. -/
private theorem rank_hessian_det_kerBasis_le {L σ κ : Type*} [Field L]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial σ L)) (hA : ∀ i j, (A i j).totalDegree ≤ 1)
    {x : σ → L} (hx : eval x A.det = 0) {p₀ : σ} (hp₀ : gradient x A.det p₀ ≠ 0) :
    (kerBasis (gradient x A.det) p₀ * hessian x A.det *
      (kerBasis (gradient x A.det) p₀).transpose).rank ≤ 2 * Fintype.card κ - 2 := by
  let M : Matrix κ κ L := Matrix.of fun i j => eval x (A i j)
  have hM : M.det = 0 := by
    change (RingHom.mapMatrix (eval x) A).det = 0
    rw [← RingHom.map_det]
    exact hx
  obtain ⟨P, Q, hP, hQ, z, hcol, hrow⟩ := exists_mul_zero_row_col M hM
  let c : L := P.det * Q.det
  have hc : c ≠ 0 := mul_ne_zero hP hQ
  let A' : Matrix κ κ (MvPolynomial σ L) := P.map C * A * Q.map C
  have hA' (i j : κ) : (A' i j).totalDegree ≤ 1 := by
    simp only [A', Matrix.mul_apply, Matrix.map_apply]
    total_degree
  have hdet' : A'.det = A.det * C c := by
    rw [Matrix.det_mul, Matrix.det_mul,
      show (P.map C).det = C P.det from (RingHom.map_det C P).symm,
      show (Q.map C).det = C Q.det from (RingHom.map_det C Q).symm,
      map_mul]
    ring
  have hg' : gradient x A'.det = c • gradient x A.det := by
    ext p; simp only [gradient, hdet', mul_comm A.det, pderiv_C_mul, map_mul, eval_C,
      Pi.smul_apply, smul_eq_mul]
  have hh' : hessian x A'.det = c • hessian x A.det := by
    rw [hdet', MvPolynomial.hessian_mul_C]
  have hker_eq : kerBasis (gradient x A'.det) p₀ = kerBasis (gradient x A.det) p₀ := by
    ext p q
    simp only [kerBasis, Matrix.of_apply, hg', Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_div_mul_left _ _ hc]
  have hrank_eq :
      (kerBasis (gradient x A'.det) p₀ * hessian x A'.det *
        (kerBasis (gradient x A'.det) p₀).transpose).rank =
      (kerBasis (gradient x A.det) p₀ * hessian x A.det *
        (kerBasis (gradient x A.det) p₀).transpose).rank := by
    rw [hker_eq, hh', Matrix.mul_smul, Matrix.smul_mul]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)
  rw [← hrank_eq]
  let M' : Matrix κ κ L := Matrix.of fun i j => eval x (A' i j)
  have hM'_eq : M' = P * M * Q := by
    ext i j; simp only [M', M, A', Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      map_sum, map_mul, eval_C]
  have hcol' (i : κ) : M' i z = 0 := hM'_eq ▸ hcol i
  have hrow' (j : κ) : M' z j = 0 := hM'_eq ▸ hrow j
  let L' : κ × κ → MvPolynomial σ L := fun k => A' k.1 k.2
  have hdetA' : A'.det = aeval L' (Matrix.mvPolynomialX κ κ L).det := by
    rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]
  let J : Matrix (κ × κ) σ L := Matrix.of fun k p => gradient x (L' k) p
  let M'vec : κ × κ → L := fun k => M' k.1 k.2
  let G : κ × κ → L := gradient M'vec (Matrix.mvPolynomialX κ κ L).det
  let H : Matrix (κ × κ) (κ × κ) L := hessian M'vec (Matrix.mvPolynomialX κ κ L).det
  have hG_eq (k : κ × κ) (hne : k ≠ (z, z)) : G k = 0 :=
    gradient_det_eq_zero_of_zero_row_col hcol' hrow' hne
  have hg_chain (p : σ) : gradient x A'.det p = ∑ k, G k * J k p := by
    rw [hdetA', gradient, Cslib.ForMathlib.MvPolynomial.pderiv_aeval, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.eval_aeval]; rfl
  have hg'p0 : gradient x A'.det p₀ ≠ 0 := by
    simp only [hg', Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or]; exact ⟨hc, hp₀⟩
  have hGzz : G (z, z) ≠ 0 := fun h0 => hg'p0 <| by
    rw [hg_chain]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hk : k = (z, z)
      · subst hk; rw [h0, zero_mul]
      · rw [hG_eq k hk, zero_mul]
  let K₀ := kerBasis (gradient x A'.det) p₀
  let B : Matrix (κ × κ) {p : σ // p ≠ p₀} L := J * K₀.transpose
  have hBzz (w : {p : σ // p ≠ p₀}) : B (z, z) w = 0 := by
    have hsum : ∑ k, G k * B k w = 0 := calc
      ∑ k, G k * B k w = ∑ k, G k * ∑ p, J k p * K₀ w p := by
          simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ p, (∑ k, G k * J k p) * K₀ w p := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ p, gradient x A'.det p * K₀ w p :=
          Finset.sum_congr rfl fun p _ => by rw [hg_chain]
      _ = 0 := dotProduct_kerBasis_row hg'p0 w
    rw [Finset.sum_eq_single (z, z) (fun k _ hk => by rw [hG_eq k hk, zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim)] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hGzz
  have hHess : hessian x A'.det = J.transpose * H * J := by
    rw [hdetA', MvPolynomial.hessian_aeval, Finset.sum_eq_zero fun k _ => by
      rw [MvPolynomial.hessian_eq_zero_of_totalDegree_le_one x (hA' k.1 k.2), smul_zero], add_zero]
    rfl
  rw [show K₀ * hessian x A'.det * K₀.transpose = B.transpose * H * B by
    rw [hHess]; simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
  exact rank_hessian_zero_row_col_le z H B hBzz fun r c' r' c'' hr hc' hb =>
    hessian_det_eq_zero_of_zero_row_col hcol' hrow' hr hc' hb

/-- If `perm = A.det` for a `κ × κ` affine matrix, `eval x perm = 0`, `g p₀ ≠ 0`, and the kernel
of `hessian x perm` restricted to `ker g` is contained in `span {x}`, then `|ι|² ≤ 2 |κ|`. -/
private theorem card_le_two_mul_of_permanent_eq_det_kerBasis {L ι κ : Type*} [Field L]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial (ι × ι) L)) (hA : ∀ i j, (A i j).totalDegree ≤ 1)
    (hperm : (Matrix.mvPolynomialX ι ι L).permanent = A.det)
    {x : ι × ι → L} (hx : eval x (Matrix.mvPolynomialX ι ι L).permanent = 0)
    {p₀ : ι × ι} (hp₀ : gradient x (Matrix.mvPolynomialX ι ι L).permanent p₀ ≠ 0)
    (hker : ∀ w : {p : ι × ι // p ≠ p₀} → L,
      let g := gradient x (Matrix.mvPolynomialX ι ι L).permanent
      (kerBasis g p₀ * hessian x (Matrix.mvPolynomialX ι ι L).permanent *
        (kerBasis g p₀).transpose).mulVec w = 0 →
      ∃ α : L, (kerBasis g p₀).transpose.mulVec w = α • x) :
    Fintype.card ι * Fintype.card ι ≤ 2 * Fintype.card κ := by
  have hκ : 1 ≤ Fintype.card κ := by
    by_contra h
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by omega)
    have h0 : eval x A.det = 0 := hperm ▸ hx
    rw [Matrix.det_isEmpty, map_one] at h0
    exact one_ne_zero h0
  let g := gradient x (Matrix.mvPolynomialX ι ι L).permanent
  let M := kerBasis g p₀ * hessian x (Matrix.mvPolynomialX ι ι L).permanent *
    (kerBasis g p₀).transpose
  have hrank : M.rank ≤ 2 * Fintype.card κ - 2 := by
    have h := rank_hessian_det_kerBasis_le A hA (hperm ▸ hx) (hperm ▸ hp₀)
    rwa [← hperm] at h
  have hrank_add : M.rank + Module.finrank L (LinearMap.ker M.mulVecLin) =
      Fintype.card {p : ι × ι // p ≠ p₀} := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card {p : ι × ι // p ≠ p₀} = Fintype.card ι * Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod]
  let T : ({p : ι × ι // p ≠ p₀} → L) →ₗ[L] (ι × ι → L) := (kerBasis g p₀).transpose.mulVecLin
  have hT_apply (w) (q : {p : ι × ι // p ≠ p₀}) : T w q.val = w q := by
    change ∑ p : {p : ι × ι // p ≠ p₀}, kerBasis g p₀ p q.val * w p = w q
    rw [Finset.sum_eq_single q (fun p _ hpq => by
      have hne : q.val ≠ p.val := fun h => hpq (Subtype.ext h.symm)
      simp only [kerBasis, Matrix.of_apply, hne, q.prop, ↓reduceIte, zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [kerBasis, Matrix.of_apply, ↓reduceIte, one_mul]
  have hT_inj : Function.Injective T := fun w₁ w₂ h => funext fun q => by
    rw [← hT_apply w₁ q, ← hT_apply w₂ q, h]
  let φ : LinearMap.ker M.mulVecLin →ₗ[L] Submodule.span L ({x} : Set (ι × ι → L)) :=
    (T.domRestrict _).codRestrict _ fun ⟨w, hw⟩ => by
      obtain ⟨α, hα⟩ := hker w hw
      exact Submodule.mem_span_singleton.2 ⟨α, hα.symm⟩
  have hspan_le : Module.finrank L (Submodule.span L ({x} : Set (ι × ι → L))) ≤ 1 := by
    simpa only [Set.toFinset_singleton, Finset.card_singleton] using
      finrank_span_le_card ({x} : Set (ι × ι → L))
  have hker_le : Module.finrank L (LinearMap.ker M.mulVecLin) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective (f := φ) fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Subtype.ext (hT_inj (congrArg Subtype.val h))).trans hspan_le
  omega


/-! ### Section 2: Power-series kernel elimination and denominator clearing -/

private lemma cclPS_coeff_mulVec_zero {K : Type*} [Field K] {n : ℕ}
    (v : Fin n × Fin n → PowerSeries (RatFunc K)) :
    (fun p => PowerSeries.coeff 0 ((hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec v p)) =
      (cclH K n 0).mulVec (fun p => PowerSeries.coeff 0 (v p)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    cclH, Matrix.of_apply]

private lemma cclPS_coeff_mulVec_one {K : Type*} [Field K] {n : ℕ}
    (v : Fin n × Fin n → PowerSeries (RatFunc K)) :
    (fun p => PowerSeries.coeff 1 ((hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec v p)) =
      (cclH K n 0).mulVec (fun p => PowerSeries.coeff 1 (v p)) +
        (cclH K n 1).mulVec (fun p => PowerSeries.coeff 0 (v p)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, Finset.sum_add_distrib, Pi.add_apply, cclH,
    Matrix.of_apply, add_comm, mul_comm]

private lemma cclPS_coeff_mulVec_two {K : Type*} [Field K] {n : ℕ}
    (v : Fin n × Fin n → PowerSeries (RatFunc K)) :
    (fun p => PowerSeries.coeff 2 ((hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec v p)) =
      (cclH K n 0).mulVec (fun p => PowerSeries.coeff 2 (v p)) +
        (cclH K n 1).mulVec (fun p => PowerSeries.coeff 1 (v p)) +
        (cclH K n 2).mulVec (fun p => PowerSeries.coeff 0 (v p)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, map_sum, cclCoeff_mul_two, Finset.sum_add_distrib,
    Pi.add_apply, cclH, Matrix.of_apply]

private lemma cclPS_coeff_smul_eq {K : Type*} [Field K] {n : ℕ}
    (lam : PowerSeries (RatFunc K)) (u : Fin n × Fin n → PowerSeries (RatFunc K))
    (hu : (hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec u =
        lam • gradient (cclPSPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent) :
    ((cclH K n 0).mulVec (fun p => PowerSeries.coeff 0 (u p)) =
      PowerSeries.coeff 0 lam • cclG K n 0) ∧
    ((cclH K n 0).mulVec (fun p => PowerSeries.coeff 1 (u p)) +
      (cclH K n 1).mulVec (fun p => PowerSeries.coeff 0 (u p)) =
        PowerSeries.coeff 0 lam • cclG K n 1 + PowerSeries.coeff 1 lam • cclG K n 0) ∧
    ((cclH K n 0).mulVec (fun p => PowerSeries.coeff 2 (u p)) +
      (cclH K n 1).mulVec (fun p => PowerSeries.coeff 1 (u p)) +
      (cclH K n 2).mulVec (fun p => PowerSeries.coeff 0 (u p)) =
        PowerSeries.coeff 0 lam • cclG K n 2 + PowerSeries.coeff 1 lam • cclG K n 1 +
          PowerSeries.coeff 2 lam • cclG K n 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← cclPS_coeff_mulVec_zero u, hu]; ext p
    simp only [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, cclG]
  · rw [← cclPS_coeff_mulVec_one u, hu]; ext p
    simp only [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, Pi.add_apply, cclG, add_comm, mul_comm]
  · rw [← cclPS_coeff_mulVec_two u, hu]; ext p
    simp only [Pi.smul_apply, smul_eq_mul, cclCoeff_mul_two, Pi.add_apply, cclG]

private lemma cclPS_schur_coeff_eq {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (u : Fin n × Fin n → PowerSeries (RatFunc K))
    (lam : PowerSeries (RatFunc K))
    (hu : (hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec u =
        lam • gradient (cclPSPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent) :
    let I := {k : Fin n // 2 ≤ k.val}
    let s : RatFunc K := RatFunc.X
    let d : RatFunc K :=
      (-2 * s * (s + 1) * ((n : RatFunc K) - 3) - 4 * ((n : RatFunc K) + 1)) / (s + 1)
    let o : RatFunc K := (2 * s * (s + 1) - 4 * (n : RatFunc K)) / (s + 1)
    ∃ c : I → RatFunc K,
      (fun p => PowerSeries.coeff 0 (u p)) =
        PowerSeries.coeff 0 lam • cclZ K n + ∑ k : I, c k • cclV K n k.val ∧
      ∀ j : I, (d - o) * c j + o * (∑ k : I, c k) =
        PowerSeries.coeff 0 lam * (-4 * ((n : RatFunc K) - 1) / (s + 1)) := by
  intro I s d o
  let lam0 := PowerSeries.coeff 0 lam
  let lam1 := PowerSeries.coeff 1 lam
  let u0 : Fin n × Fin n → RatFunc K := fun p => PowerSeries.coeff 0 (u p)
  let u1 : Fin n × Fin n → RatFunc K := fun p => PowerSeries.coeff 1 (u p)
  obtain ⟨hu_eq0, hu_eq1, hu_eq2⟩ := cclPS_coeff_smul_eq lam u hu
  have hker0 : (cclH K n 0).mulVec (u0 - lam0 • cclZ K n) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, cclH_zero_mulVec_cclZ hn, hu_eq0, sub_self]
  obtain ⟨c, hc⟩ := cclH_zero_ker hn h2 _ hker0
  have hu0_eq : u0 = lam0 • cclZ K n + ∑ k : I, c k • cclV K n k.val := eq_add_of_sub_eq' hc
  have hsumW : (∑ k : I, (cclH K n 0).mulVec (c k • cclW K n k.val)) =
      (cclH K n 1).mulVec (∑ k : I, c k • cclV K n k.val) := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, cclH_zero_mulVec_cclW hn h2 k.val k.property]
  have hker1 : (cclH K n 0).mulVec
      (u1 - (lam0 • cclZ1 K n + lam1 • cclZ K n - ∑ k : I, c k • cclW K n k.val)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sum, cclH_zero_mulVec_cclZ1 hn, cclH_zero_mulVec_cclZ hn,
      hsumW, eq_sub_of_add_eq hu_eq1, show (fun p => PowerSeries.coeff 0 (u p)) = u0 from rfl,
      hu0_eq, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  obtain ⟨e, he⟩ := cclH_zero_ker hn h2 _ hker1
  have hu1_eq : u1 = lam0 • cclZ1 K n + lam1 • cclZ K n - ∑ k : I, c k • cclW K n k.val +
      ∑ k : I, e k • cclV K n k.val := eq_add_of_sub_eq' he
  refine ⟨c, hu0_eq, fun j => ?_⟩
  have hvH0 (w : Fin n × Fin n → RatFunc K) :
      dotProduct (cclV K n j.val) ((cclH K n 0).mulVec w) = 0 := by
    rw [cclH_isSymm.dotProduct_mulVec_comm, cclH_zero_mulVec_cclV hn j.val j.property,
      dotProduct_zero]
  have hvg0 : dotProduct (cclV K n j.val) (cclG K n 0) = 0 := by
    rw [dotProduct_comm, cclG_zero_dot_cclV hn j.val j.property]
  have hvg1 : dotProduct (cclV K n j.val) (cclG K n 1) = 0 := by
    rw [dotProduct_comm, cclG_one_dot_cclV hn j.val j.property]
  have hvH1z : dotProduct (cclV K n j.val) ((cclH K n 1).mulVec (cclZ K n)) = 0 := by
    rw [show (cclH K n 1).mulVec (cclZ K n) = cclG K n 1 - (cclH K n 0).mulVec (cclZ1 K n) by
      rw [cclH_zero_mulVec_cclZ1 hn]; abel, dotProduct_sub, hvg1, hvH0, sub_self]
  have hpair := congrArg (dotProduct (cclV K n j.val)) hu_eq2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hvH0, hvg0, hvg1, zero_add, mul_zero,
    add_zero] at hpair
  rw [show (fun p => PowerSeries.coeff 0 (u p)) = u0 from rfl,
    show (fun p => PowerSeries.coeff 1 (u p)) = u1 from rfl,
    hu0_eq, hu1_eq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum,
    Matrix.mulVec_sum, Matrix.mulVec_sum] at hpair
  simp only [Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_sum, smul_eq_mul, hvH1z, mul_zero, add_zero] at hpair
  rw [show ∑ x : I, e x * dotProduct (cclV K n j.val) ((cclH K n 1).mulVec (cclV K n x.val)) = 0
    from Finset.sum_eq_zero fun k _ => by
      rw [cclV_dot_cclH_one_cclV hn j.val k.val j.property k.property, mul_zero], add_zero] at hpair
  have hschur : ∑ k : I, c k * dotProduct (cclV K n j.val) ((cclH K n 2).mulVec (cclV K n k.val)) -
      ∑ k : I, c k * dotProduct (cclV K n j.val) ((cclH K n 1).mulVec (cclW K n k.val)) =
      (d - o) * c j + o * ∑ k : I, c k := by
    rw [← Finset.sum_sub_distrib,
      show ∑ k : I, (c k * dotProduct (cclV K n j.val) ((cclH K n 2).mulVec (cclV K n k.val)) -
            c k * dotProduct (cclV K n j.val) ((cclH K n 1).mulVec (cclW K n k.val))) =
          ∑ k : I, ((if j = k then (d - o) * c k else 0) + o * c k) from
        Finset.sum_congr rfl fun k _ => by
          rw [← mul_sub, ← dotProduct_sub, ccl_schur_entry hn h2 j.val k.val j.property k.property]
          by_cases hjk : j = k
          · subst hjk; simp only [↓reduceIte]; dsimp only [d, o, s]; ring
          · simp only [hjk, show j.val ≠ k.val from fun h => hjk (Subtype.ext h), ↓reduceIte]
            dsimp only [o, s]; ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), Finset.mul_sum]
  have hvr := ccl_case2_vr (K := K) hn j.val j.property
  simp only [dotProduct_sub] at hvr
  linear_combination hpair - hschur + lam0 * hvr

private lemma cclPS_mulVec_eq_zero_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (hn1 : (n : K) - 1 ≠ 0)
    (u : Fin n × Fin n → PowerSeries (RatFunc K))
    (hu : (hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec u = 0) :
    ∀ p, PowerSeries.coeff 0 (u p) = 0 := by
  let I := {k : Fin n // 2 ≤ k.val}
  let s : RatFunc K := RatFunc.X
  let d : RatFunc K :=
    (-2 * s * (s + 1) * ((n : RatFunc K) - 3) - 4 * ((n : RatFunc K) + 1)) / (s + 1)
  let o : RatFunc K := (2 * s * (s + 1) - 4 * (n : RatFunc K)) / (s + 1)
  obtain ⟨c, hu0, hrow⟩ := cclPS_schur_coeff_eq hn h2 u 0 (by simpa only [zero_smul] using hu)
  simp only [map_zero, zero_smul, zero_add, zero_mul] at hu0 hrow
  have h2_rf : (2 : RatFunc K) ≠ 0 := ccl_two_ne_zero h2
  have hn1_rf : (n : RatFunc K) - 1 ≠ 0 := fun h =>
    hn1 ((algebraMap K (RatFunc K)).injective (by rw [map_sub, map_natCast, map_one, map_zero, h]))
  have hs1 : (s + 1 : RatFunc K) ≠ 0 := ccl_X_add_one_ne_zero
  have hcard : (Fintype.card I : RatFunc K) = (n : RatFunc K) - 2 := by
    rw [cclCard_ge2 hn, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hdo_ne : d - o ≠ 0 := by
    rw [show d - o = (-2 * ((n : RatFunc K) - 2) * s * (s + 1) - 4) / (s + 1) by
      dsimp only [d, o]; field_simp [hs1]; ring]
    refine div_ne_zero (fun h => ?_) hs1
    have hpoly : (-2 * ((n : Polynomial K) - 2) * Polynomial.X * (Polynomial.X + 1) - 4 :
        Polynomial K) = 0 := RatFunc.algebraMap_injective K (by
      simpa only [map_sub, map_mul, map_neg, map_add, map_natCast, map_ofNat, map_one, map_zero,
        RatFunc.algebraMap_X] using h)
    have h4 : (-4 : K) = 0 := by simpa using congrArg (Polynomial.eval 0) hpoly
    exact mul_ne_zero h2 h2 (by linear_combination -h4)
  have heig_ne : d + ((n : RatFunc K) - 3) * o ≠ 0 := by
    rw [show d + ((n : RatFunc K) - 3) * o = -4 * ((n : RatFunc K) - 1) ^ 2 / (s + 1) by
      dsimp only [d, o]; field_simp [hs1]; ring]
    exact div_ne_zero (mul_ne_zero (fun h => mul_ne_zero h2_rf h2_rf (by linear_combination -h))
      (pow_ne_zero 2 hn1_rf)) hs1
  have hsum_zero : (∑ k : I, c k) = 0 := by
    have h := Finset.sum_eq_zero (s := Finset.univ) fun j _ => hrow j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at h
    exact (mul_eq_zero.mp (show (d + ((n : RatFunc K) - 3) * o) * (∑ k : I, c k) = 0 by
      linear_combination h)).resolve_left heig_ne
  have hc_zero (j : I) : c j = 0 := by
    have hj := hrow j
    rw [hsum_zero, mul_zero, add_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left hdo_ne
  intro p
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc_zero, zero_mul,
    Finset.sum_const_zero] using congrFun hu0 p

private lemma ccl_hessian_mulVec_self_eq_zero {K R : Type*} [Field K] [CommRing R] {n : ℕ}
    (f : K →+* R) (hn : 4 ≤ n) (hn1 : (n : K) - 1 = 0) (x : Fin n × Fin n → R) :
    (hessian x (Matrix.mvPolynomialX (Fin n) (Fin n) R).permanent).mulVec x = 0 := by
  rw [hessian_mulVec_self isHomogeneous_permanent_mvPolynomialX, Fintype.card_fin]
  have hK : ((n - 1 : ℕ) : K) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn1]
  have hR : ((n - 1 : ℕ) : R) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg f hK
  rw [hR, zero_smul]

private lemma cclPS_ker_gradient_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (hn1 : (n : K) - 1 = 0)
    (u : Fin n × Fin n → PowerSeries (RatFunc K)) (lam : PowerSeries (RatFunc K))
    (hu00 : u (⟨0, by omega⟩, ⟨0, by omega⟩) = 0)
    (hgu : dotProduct (gradient (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent) u = 0)
    (hu : (hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec u =
        lam • gradient (cclPSPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent) :
    ∀ p, PowerSeries.coeff 0 (u p) = 0 := by
  let s : RatFunc K := RatFunc.X
  have hn_rf : (n : RatFunc K) = 1 := by
    simpa only [map_natCast, map_one] using
      congrArg (algebraMap K (RatFunc K)) (sub_eq_zero.mp hn1)
  have h2_rf : (2 : RatFunc K) ≠ 0 := ccl_two_ne_zero h2
  have hs1 : s + 1 ≠ 0 := ccl_X_add_one_ne_zero
  obtain ⟨c, hu0_eq, hrow⟩ := cclPS_schur_coeff_eq hn h2 u lam hu
  let γ : RatFunc K := -(∑ k : {k : Fin n // 2 ≤ k.val}, c k)
  have hc_const (j : {k : Fin n // 2 ≤ k.val}) : c j = γ := by
    have hj := hrow j
    simp only [hn_rf, sub_self, mul_zero, zero_div] at hj
    have hα : (2 * s * (s + 1) - 4) / (s + 1) ≠ 0 := div_ne_zero
      ((show (2 * s * (s + 1) - 4 : RatFunc K) = 2 * (s - 1) * (s + 2) by ring) ▸
        mul_ne_zero (mul_ne_zero h2_rf ccl_X_sub_one_ne_zero) ccl_X_add_two_ne_zero) hs1
    refine sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((2 * s * (s + 1) - 4) / (s + 1)) * (c j - γ) = 0 by
        dsimp only [γ, s] at hj hs1 ⊢; field_simp [hs1] at hj ⊢
        linear_combination hj)).resolve_left hα)
  have hu0_γ : (fun p => PowerSeries.coeff 0 (u p)) =
      PowerSeries.coeff 0 lam • cclZ K n +
        γ • (fun p => PowerSeries.coeff 0 (cclPSPoint K n p)) := by
    rw [hu0_eq, ← ccl_sum_cclV_eq_coeff_zero hn hn1, Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by rw [hc_const k])
  let u' := u - PowerSeries.C γ • cclPSPoint K n
  let permPS := (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
  have hgu' : dotProduct (gradient (cclPSPoint K n) permPS) u' = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hgu,
      dotProduct_gradient isHomogeneous_permanent_mvPolynomialX,
      eval_permanent_cclPSPoint hn, mul_zero, mul_zero, sub_self]
  have hu' : (hessian (cclPSPoint K n) permPS).mulVec u' =
      lam • gradient (cclPSPoint K n) permPS := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu,
      ccl_hessian_mulVec_self_eq_zero (PowerSeries.C.comp (algebraMap K (RatFunc K))) hn hn1 _,
      smul_zero, sub_zero]
  obtain ⟨_, hu'_eq1, hu'_eq2⟩ := cclPS_coeff_smul_eq lam u' hu'
  let u'1 := fun p => PowerSeries.coeff 1 (u' p)
  let l0 := PowerSeries.coeff 0 lam
  let l1 := PowerSeries.coeff 1 lam
  have hu'0_eq : (fun p => PowerSeries.coeff 0 (u' p)) = l0 • cclZ K n := funext fun p => by
    simpa only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      PowerSeries.coeff_C_mul] using sub_eq_of_eq_add (congrFun hu0_γ p)
  have hu'1_H0 : (cclH K n 0).mulVec u'1 =
      l0 • (cclH K n 0).mulVec (cclZ1 K n) + l1 • cclG K n 0 := by
    rw [hu'0_eq, Matrix.mulVec_smul] at hu'_eq1
    rw [eq_sub_of_add_eq hu'_eq1, cclH_zero_mulVec_cclZ1 hn, smul_sub]; abel
  have hu'2_H0 : (cclH K n 0).mulVec (fun p => PowerSeries.coeff 2 (u' p)) =
      l0 • cclG K n 2 + l1 • cclG K n 1 + PowerSeries.coeff 2 lam • cclG K n 0 -
        (cclH K n 1).mulVec u'1 - l0 • (cclH K n 2).mulVec (cclZ K n) := by
    rw [hu'0_eq, Matrix.mulVec_smul] at hu'_eq2
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq hu'_eq2), sub_right_comm]
  have hg2_dot' : dotProduct (cclG K n 0) (fun p => PowerSeries.coeff 2 (u' p)) +
      dotProduct (cclG K n 1) u'1 +
      dotProduct (cclG K n 2) (fun p => PowerSeries.coeff 0 (u' p)) = 0 := by
    simpa only [dotProduct, map_sum, cclCoeff_mul_two, Finset.sum_add_distrib, map_zero, cclG]
      using congrArg (PowerSeries.coeff 2) hgu'
  have hterm_u'2 : dotProduct (cclG K n 0) (fun p => PowerSeries.coeff 2 (u' p)) =
      l0 * dotProduct (cclG K n 2) (cclZ K n) + l1 * dotProduct (cclG K n 1) (cclZ K n) -
        dotProduct ((cclH K n 1).mulVec (cclZ K n)) u'1 -
        l0 * dotProduct (cclZ K n) ((cclH K n 2).mulVec (cclZ K n)) := by
    rw [← cclH_zero_mulVec_cclZ hn, dotProduct_comm ((cclH K n 0).mulVec (cclZ K n)),
      cclH_isSymm.dotProduct_mulVec_comm, hu'2_H0]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (cclZ K n) (cclG K n _), cclG_zero_dot_cclZ hn, mul_zero, add_zero,
      cclH_isSymm.dotProduct_mulVec_comm (x := cclZ K n),
      dotProduct_comm _ ((cclH K n 1).mulVec (cclZ K n))]
  have hterm_u'1 : dotProduct (cclG K n 1) u'1 -
      dotProduct ((cclH K n 1).mulVec (cclZ K n)) u'1 =
      l0 * dotProduct (cclZ1 K n) ((cclH K n 0).mulVec (cclZ1 K n)) +
        l1 * (dotProduct (cclG K n 1) (cclZ K n) -
          dotProduct (cclZ K n) ((cclH K n 1).mulVec (cclZ K n))) := by
    rw [← sub_dotProduct, ← cclH_zero_mulVec_cclZ1 hn, dotProduct_comm,
      cclH_isSymm.dotProduct_mulVec_comm, hu'1_H0,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← cclH_zero_mulVec_cclZ hn, dotProduct_comm (cclZ1 K n),
      cclH_isSymm.dotProduct_mulVec_comm,
      cclH_zero_mulVec_cclZ1 hn, dotProduct_sub, dotProduct_comm (cclZ K n) (cclG K n 1)]
  have hlam0_zero : l0 = 0 := by
    rw [hterm_u'2, hu'0_eq, dotProduct_smul, smul_eq_mul] at hg2_dot'
    refine (mul_eq_zero.mp (by
      linear_combination hg2_dot' - hterm_u'1 - l0 * ccl_case2_val2 (K := K) hn -
        l1 * ccl_case2_order1_eq_zero (K := K) hn :
        l0 * (4 * ((n : RatFunc K) - 2) / (s + 1)) = 0)).resolve_right ?_
    rw [hn_rf, show (4 * ((1 : RatFunc K) - 2)) = -(2 * 2) by ring]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2_rf h2_rf)) hs1
  have hγ_zero : γ = 0 := by
    have hp := congrFun hu0_γ (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [hu00, map_zero, show PowerSeries.coeff 0 lam = 0 from hlam0_zero,
      zero_smul, zero_add, Pi.smul_apply, smul_eq_mul] at hp
    refine (mul_eq_zero.mp hp.symm).resolve_right ?_
    simp only [cclPSPoint, cclGenPoint, and_self, ↓reduceIte, cclAPS_coeff_zero hn, hn_rf]
    rw [show -((1 : RatFunc K) - 2) - RatFunc.X⁻¹ = (s - 1) / s by
      dsimp only [s]; field_simp [RatFunc.X_ne_zero (K := K)]; ring]
    exact div_ne_zero ccl_X_sub_one_ne_zero RatFunc.X_ne_zero
  intro p
  simpa only [show PowerSeries.coeff 0 lam = 0 from hlam0_zero, hγ_zero,
    zero_smul, zero_add, Pi.zero_apply] using congrFun hu0_γ p

/-- Transfer polynomial linear relations at `cclPoint K n` to `cclPSPoint K n` via
`Localization.Away (cclD K n)`. -/
private lemma ccl_lift_rels_to_ps.{u} {K : Type u} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (vR : Fin n × Fin n → Polynomial (RatFunc K)) (lamR : Polynomial (RatFunc K)) :
    let ι : Polynomial (RatFunc K) →+* RatFunc (RatFunc K) := algebraMap _ _
    let φ : Polynomial (RatFunc K) →+* PowerSeries (RatFunc K) :=
      Polynomial.coeToPowerSeries.ringHom
    let gF := gradient (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent
    let HF := hessian (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent
    let gPS := gradient (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
    let HPS := hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
    (dotProduct gF (ι ∘ vR) = 0 → dotProduct gPS (φ ∘ vR) = 0) ∧
      (HF.mulVec (ι ∘ vR) = ι lamR • gF → HPS.mulVec (φ ∘ vR) = φ lamR • gPS) := by
  intro ι φ gF HF gPS HPS
  let R := Polynomial (RatFunc K)
  let F := RatFunc (RatFunc K)
  let PS := PowerSeries (RatFunc K)
  have hD_F_unit : IsUnit (ι (cclD K n)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff ι (RatFunc.algebraMap_injective _)).mpr (cclD_ne_zero hn))
  let S := Localization.Away (cclD K n)
  let ιS : R →+* S := algebraMap R S
  let fF : S →+* F := IsLocalization.Away.lift (cclD K n) hD_F_unit
  let fPS : S →+* PS := IsLocalization.Away.lift (cclD K n) (cclD_ps_isUnit hn)
  have hfF_ιS : ∀ r : R, fF (ιS r) = ι r := IsLocalization.Away.lift_eq (cclD K n) hD_F_unit
  have hfPS_ιS : ∀ r : R, fPS (ιS r) = φ r :=
    IsLocalization.Away.lift_eq (cclD K n) (cclD_ps_isUnit hn)
  have hfF_inj : Function.Injective fF :=
    (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (cclD K n)) fF).2 fun x y =>
      ⟨congrArg fF, fun h => congrArg ιS (RatFunc.algebraMap_injective (RatFunc K)
        ((hfF_ιS x).symm.trans (h.trans (hfF_ιS y))))⟩
  let cclSPoint : Fin n × Fin n → S :=
    cclGenPoint ιS (ιS (-cclQ K n) * IsLocalization.Away.invSelf (cclD K n))
  have hfF_pt : fF ∘ cclSPoint = cclPoint K n :=
    cclGenPoint_map fF ιS ι _ (cclA K n) hfF_ιS <| by
      have hinv : fF (IsLocalization.Away.invSelf (cclD K n)) = (ι (cclD K n))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by
          have h1 := congrArg fF (IsLocalization.Away.mul_invSelf (cclD K n))
          rw [map_mul, map_one] at h1
          rwa [show fF (algebraMap _ S (cclD K n)) = _ from hfF_ιS _] at h1)
      rw [map_mul, hfF_ιS, hinv, map_neg, ← div_eq_mul_inv]; rfl
  have hfPS_pt : fPS ∘ cclSPoint = cclPSPoint K n :=
    cclGenPoint_map fPS ιS φ _ (cclAPS K n) hfPS_ιS <| by
      have hinv : φ (cclD K n) * fPS (IsLocalization.Away.invSelf (cclD K n)) = 1 := by
        have h1 := congrArg fPS (IsLocalization.Away.mul_invSelf (cclD K n))
        rw [map_mul, map_one] at h1
        rwa [show fPS (algebraMap _ S (cclD K n)) = _ from hfPS_ιS _] at h1
      rw [map_mul, hfPS_ιS, map_neg,
        show -φ (cclQ K n) = cclAPS K n * φ (cclD K n) from (cclAPS_mul_cclD hn).symm,
        mul_assoc, hinv, mul_one]
  let permS := (Matrix.mvPolynomialX (Fin n) (Fin n) S).permanent
  let gS := gradient cclSPoint permS
  let HS := hessian cclSPoint permS
  have hperm_map {T : Type u} [CommRing T] (f : S →+* T) :
      MvPolynomial.map f permS = (Matrix.mvPolynomialX (Fin n) (Fin n) T).permanent := by
    rw [RingHom.map_permanent]
    congr 1; ext i j
    simp only [Matrix.map_apply, Matrix.mvPolynomialX_apply, MvPolynomial.map_X]
  have hgrad_F : fF ∘ gS = gF := by
    simpa only [hfF_pt, hperm_map fF] using gradient_map_eq fF cclSPoint permS
  have hgrad_PS : fPS ∘ gS = gPS := by
    simpa only [hfPS_pt, hperm_map fPS] using gradient_map_eq fPS cclSPoint permS
  have hhess_F : HS.map fF = HF := by
    simpa only [hfF_pt, hperm_map fF] using hessian_map_eq fF cclSPoint permS
  have hhess_PS : HS.map fPS = HPS := by
    simpa only [hfPS_pt, hperm_map fPS] using hessian_map_eq fPS cclSPoint permS
  have hvF : fF ∘ (ιS ∘ vR) = ι ∘ vR := funext fun p => hfF_ιS (vR p)
  have hvPS : fPS ∘ (ιS ∘ vR) = φ ∘ vR := funext fun p => hfPS_ιS (vR p)
  refine ⟨fun hdot => ?_, fun hmul => ?_⟩
  · have hdot_S : dotProduct gS (ιS ∘ vR) = 0 :=
      hfF_inj (by rw [map_zero, RingHom.map_dotProduct, hgrad_F, hvF, hdot])
    rw [← hgrad_PS, ← hvPS, ← RingHom.map_dotProduct, hdot_S, map_zero]
  · have hmul_S : HS.mulVec (ιS ∘ vR) = ιS lamR • gS := funext fun a => hfF_inj (by
      rw [RingHom.map_mulVec, hhess_F, hvF, hmul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hfF_ιS, ← hgrad_F, Function.comp_apply])
    exact funext fun a => by
      have ha := congrArg fPS (congrFun hmul_S a)
      rw [RingHom.map_mulVec, hhess_PS, hvPS] at ha
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul, hfPS_ιS, ← hgrad_PS,
        Function.comp_apply] using ha

/-- Factor out the minimum trailing power of `Polynomial.X` from a nonzero polynomial vector. -/
private lemma ccl_poly_min_trailing_shift {K α : Type*} [Field K] [Finite α]
    (vR : α → Polynomial (RatFunc K)) (hne : ∃ p, vR p ≠ 0) :
    ∃ (m : ℕ) (p₁ : α) (wR : α → Polynomial (RatFunc K)),
      (∀ p, vR p = Polynomial.X ^ m * wR p) ∧ (wR p₁).coeff 0 ≠ 0 := by
  classical
  let := Fintype.ofFinite α
  let sV : Finset α := Finset.univ.filter (fun p => vR p ≠ 0)
  have hsV : sV.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let m : ℕ := sV.inf' hsV (fun p => (vR p).natTrailingDegree)
  obtain ⟨p₁, hp₁_mem, hp₁_deg⟩ := Finset.exists_mem_eq_inf' hsV (fun p => (vR p).natTrailingDegree)
  have hp₁_ne : vR p₁ ≠ 0 := (Finset.mem_filter.mp hp₁_mem).2
  have hvR_dvd : ∀ p, Polynomial.X ^ m ∣ vR p := fun p => Polynomial.X_pow_dvd_iff.2 fun j hj => by
    by_cases hp : vR p = 0
    · simp only [hp, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hj
        (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)))
  let wR : α → Polynomial (RatFunc K) := fun p => Classical.choose (hvR_dvd p)
  have hwR_spec : ∀ p, vR p = Polynomial.X ^ m * wR p := fun p => Classical.choose_spec (hvR_dvd p)
  refine ⟨m, p₁, wR, hwR_spec, ?_⟩
  rw [← (show (vR p₁).coeff m = (wR p₁).coeff 0 by
    rw [hwR_spec p₁, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]),
    show m = (vR p₁).natTrailingDegree from hp₁_deg]
  exact Polynomial.trailingCoeff_ne_zero.mpr hp₁_ne

/-- Clear denominators, lift to `PowerSeries`, and factor out the minimum trailing `X ^ m`. -/
private lemma ccl_shift_and_lift_rels {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (v : Fin n × Fin n → RatFunc (RatFunc K)) (lam : RatFunc (RatFunc K)) (hv_ne : v ≠ 0)
    (hdot : dotProduct (gradient (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) v = 0)
    (hmul : (hessian (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent).mulVec v =
        lam • gradient (cclPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) :
    let φ : Polynomial (RatFunc K) →+* PowerSeries (RatFunc K) :=
      Polynomial.coeToPowerSeries.ringHom
    let gPS := gradient (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
    let HPS := hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
    ∃ (m : ℕ) (p₁ : Fin n × Fin n) (wR : Fin n × Fin n → Polynomial (RatFunc K))
      (lamR : Polynomial (RatFunc K)),
      (wR p₁).coeff 0 ≠ 0 ∧ (∀ p, v p = 0 → φ (wR p) = 0) ∧ (lam = 0 → lamR = 0) ∧
        dotProduct gPS (φ ∘ wR) = 0 ∧
        (PowerSeries.X : PowerSeries (RatFunc K)) ^ m • HPS.mulVec (φ ∘ wR) = φ lamR • gPS := by
  intro φ gPS HPS
  let R := Polynomial (RatFunc K)
  let F := RatFunc (RatFunc K)
  let ι : R →+* F := algebraMap R F
  let gF := gradient (cclPoint K n) (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent
  let HF := hessian (cclPoint K n) (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent
  obtain ⟨⟨d, hd⟩, hden⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (Sum.elim v (fun _ : Unit => lam))
  have hιd_ne : ι d ≠ 0 :=
    (map_ne_zero_iff ι (RatFunc.algebraMap_injective _)).mpr (nonZeroDivisors.ne_zero hd)
  let vR : Fin n × Fin n → R := fun p => (hden (Sum.inl p)).choose
  let lamR : R := (hden (Sum.inr ())).choose
  have hvR_eq (p) : ι (vR p) = ι d * v p :=
    (hden (Sum.inl p)).choose_spec.trans (Algebra.smul_def d (v p))
  have hvR_fun : ι ∘ vR = ι d • v := funext hvR_eq
  have hlamR_eq : ι lamR = ι d * lam :=
    (hden (Sum.inr ())).choose_spec.trans (Algebra.smul_def d lam)
  have hvR_ne : ∃ p, vR p ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext fun p =>
      (mul_eq_zero.mp (by rw [← hvR_eq p, h p, map_zero])).resolve_left hιd_ne)
  have hdot_F : dotProduct gF (ι ∘ vR) = 0 := by
    rw [hvR_fun, dotProduct_smul, hdot, smul_zero]
  have hmul_F : HF.mulVec (ι ∘ vR) = ι lamR • gF := by
    rw [hvR_fun, Matrix.mulVec_smul, hmul, smul_smul, hlamR_eq]
  obtain ⟨hdot_PS, hmul_PS⟩ := (ccl_lift_rels_to_ps hn vR lamR).imp (· hdot_F) (· hmul_F)
  obtain ⟨m, p₁, wR, hwR_spec, hnz⟩ := ccl_poly_min_trailing_shift vR hvR_ne
  have hvPS_fun : φ ∘ vR = (PowerSeries.X : PowerSeries (RatFunc K)) ^ m • (φ ∘ wR) :=
    funext fun p => by
      change φ (vR p) = PowerSeries.X ^ m * φ (wR p)
      rw [hwR_spec p, map_mul, map_pow,
        show φ Polynomial.X = PowerSeries.X from Polynomial.coe_X]
  refine ⟨m, p₁, wR, lamR, hnz, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hv0 : vR p = 0 := RatFunc.algebraMap_injective (RatFunc K)
      (by
        change ι (vR p) = ι 0
        rw [hvR_eq p, hp, mul_zero, map_zero])
    have hw0 : (Polynomial.X : R) ^ m * wR p = 0 := by rw [← hwR_spec p, hv0]
    change φ (wR p) = 0
    rw [(mul_eq_zero.mp hw0).resolve_left (pow_ne_zero m Polynomial.X_ne_zero), map_zero]
  · intro hl
    exact RatFunc.algebraMap_injective (RatFunc K)
      (by
        change ι lamR = ι 0
        rw [hlamR_eq, hl, mul_zero, map_zero])
  · refine mul_left_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R := RatFunc K))) ?_
    rw [mul_zero, ← smul_eq_mul, ← dotProduct_smul, ← hvPS_fun, hdot_PS]
  · rw [← Matrix.mulVec_smul, ← hvPS_fun, hmul_PS]

private lemma ccl_hessian_mulVec_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (hn1 : (n : K) - 1 ≠ 0) (u : Fin n × Fin n → RatFunc (RatFunc K))
    (hu : (hessian (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent).mulVec u = 0) :
    u = 0 := by
  by_contra hu_ne
  have hgu : dotProduct (gradient (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) u = 0 := by
    let ψK : K →+* RatFunc (RatFunc K) :=
      (algebraMap (RatFunc K) (RatFunc (RatFunc K))).comp (algebraMap K (RatFunc K))
    have hK : ((n - 1 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; exact hn1
    have hne : ((n - 1 : ℕ) : RatFunc (RatFunc K)) ≠ 0 := by
      simpa only [map_natCast] using (map_ne_zero_iff ψK ψK.injective).mpr hK
    have hdot := congrArg (dotProduct (cclPoint K n)) hu
    rw [dotProduct_zero, Matrix.dotProduct_mulVec,
      show Matrix.vecMul (cclPoint K n) (hessian (cclPoint K n)
        (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) =
        (hessian (cclPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent).mulVec
          (cclPoint K n) from funext fun j => by
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, hessian, pderiv_comm, mul_comm],
      hessian_mulVec_self isHomogeneous_permanent_mvPolynomialX,
      Fintype.card_fin, smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hne
  obtain ⟨m, p₁, wR, lamR, hnz, _, hlam0, _, hmul_wPS⟩ :=
    ccl_shift_and_lift_rels hn u 0 hu_ne hgu (by simpa only [zero_smul] using hu)
  have hw_ker : (hessian (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent).mulVec
      (Polynomial.coeToPowerSeries.ringHom ∘ wR) = 0 := funext fun a =>
    mul_left_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R := RatFunc K))) (by
      simpa only [hlam0 rfl, map_zero, zero_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_zero, zero_mul] using congrFun hmul_wPS a)
  exact hnz (by
    have := cclPS_mulVec_eq_zero_coeff_zero hn h2 hn1 _ hw_ker p₁
    simpa only [Function.comp_apply, show PowerSeries.coeff 0
      (Polynomial.coeToPowerSeries.ringHom (wR p₁)) = (wR p₁).coeff 0 from
      Polynomial.coeff_coe _ _] using this)

private lemma ccl_hessian_ker_gradient_eq_span {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (hn1 : (n : K) - 1 = 0) (u : Fin n × Fin n → RatFunc (RatFunc K))
    (lam : RatFunc (RatFunc K))
    (hgu : dotProduct (gradient (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) u = 0)
    (hu : (hessian (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent).mulVec u =
        lam • gradient (cclPoint K n)
          (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent) :
    ∃ α : RatFunc (RatFunc K), u = α • cclPoint K n := by
  let p0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let φ : Polynomial (RatFunc K) →+* PowerSeries (RatFunc K) :=
    Polynomial.coeToPowerSeries.ringHom
  let gF := gradient (cclPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent
  let HF := hessian (cclPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent
  let gPS := gradient (cclPSPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
  let HPS := hessian (cclPSPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
  let α : RatFunc (RatFunc K) := u p0 / cclA K n
  let v : Fin n × Fin n → RatFunc (RatFunc K) := u - α • cclPoint K n
  refine ⟨α, ?_⟩
  suffices hv_zero : v = 0 from sub_eq_zero.mp hv_zero
  have hv00 : v p0 = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cclPoint, cclGenPoint, p0, and_self,
      ↓reduceIte, α, div_mul_cancel₀ _ (cclA_ne_zero_of_sub_one_eq_zero hn hn1), sub_self]
  have hgv : dotProduct gF v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hgu,
      dotProduct_gradient isHomogeneous_permanent_mvPolynomialX,
      eval_permanent_cclPoint hn, mul_zero, mul_zero, sub_self]
  have hv : HF.mulVec v = lam • gF := by
    let ψK : K →+* RatFunc (RatFunc K) :=
      (algebraMap (RatFunc K) (RatFunc (RatFunc K))).comp (algebraMap K (RatFunc K))
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu,
      ccl_hessian_mulVec_self_eq_zero ψK hn hn1 (cclPoint K n), smul_zero, sub_zero]
  by_contra hv_ne
  obtain ⟨m, p₁, wR, lamR, hnz, hw_zero, _, hdot_wPS, hmul_wPS⟩ :=
    ccl_shift_and_lift_rels hn v lam hv_ne hgv hv
  by_cases hlam_dvd : Polynomial.X ^ m ∣ lamR
  · obtain ⟨μR, hμR⟩ := hlam_dvd
    have hmul_w : HPS.mulVec (φ ∘ wR) = φ μR • gPS := funext fun a =>
      mul_left_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R := RatFunc K))) (by
      have ha := congrFun hmul_wPS a
      simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢
      rwa [show φ lamR = PowerSeries.X ^ m * φ μR by
        rw [hμR, map_mul, map_pow, show φ Polynomial.X = PowerSeries.X from Polynomial.coe_X],
        mul_assoc] at ha)
    exact hnz (by
      have := cclPS_ker_gradient_coeff_zero hn h2 hn1 (φ ∘ wR) (φ μR)
        (hw_zero p0 hv00) hdot_wPS hmul_w p₁
      simpa only [Function.comp_apply, show PowerSeries.coeff 0 (φ (wR p₁)) = (wR p₁).coeff 0 from
        Polynomial.coeff_coe _ _] using this)
  · have hlam_ne : lamR ≠ 0 := fun h0 => hlam_dvd (h0 ▸ dvd_zero _)
    let k : ℕ := lamR.natTrailingDegree
    have hkm : k < m := by
      by_contra hge; push Not at hge
      exact hlam_dvd (Polynomial.X_pow_dvd_iff.2 fun j hj =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hj hge))
    obtain ⟨μR, hμR⟩ := Polynomial.X_pow_dvd_iff.mpr fun j hj =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj (p := lamR)
    have hμ0_ne : μR.coeff 0 ≠ 0 := by
      rw [← show lamR.coeff k = μR.coeff 0 by
        rw [hμR, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]]
      exact Polynomial.trailingCoeff_ne_zero.mpr hlam_ne
    have hsub : (PowerSeries.X : PowerSeries (RatFunc K)) ^ (m - k) • HPS.mulVec (φ ∘ wR) =
        φ μR • gPS := funext fun a =>
      mul_left_cancel₀ (pow_ne_zero k (PowerSeries.X_ne_zero (R := RatFunc K))) (by
      have ha := congrFun hmul_wPS a
      simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢
      rw [show (PowerSeries.X : PowerSeries (RatFunc K)) ^ m =
            PowerSeries.X ^ k * PowerSeries.X ^ (m - k) by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)],
        show φ lamR = PowerSeries.X ^ k * φ μR by
          rw [hμR, map_mul, map_pow, show φ Polynomial.X = PowerSeries.X from Polynomial.coe_X],
        mul_assoc, mul_assoc] at ha
      exact ha)
    have hc0 := congrArg (PowerSeries.coeff 0) (congrFun hsub p0)
    simp only [Pi.smul_apply, smul_eq_mul] at hc0
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.coeff 0 (φ μR) = μR.coeff 0 from Polynomial.coeff_coe _ _,
      show gPS p0 = (cclD K n : PowerSeries (RatFunc K)) from gradient_cclPSPoint_zero_zero hn,
      Polynomial.coeff_coe, cclD_coeff_zero hn] at hc0
    exact (mul_eq_zero.mp hc0.symm).elim hμ0_ne RatFunc.X_ne_zero

/-! ### Section 3: Main theorem -/

private theorem sq_le_two_mul_of_hasDetRep_of_two_ne_zero
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n m : ℕ}
    (h : HasDeterminantalRepresentation (genericMatrix K n).permanent m) : n ^ 2 ≤ 2 * m := by
  by_cases hn : n < 4
  · refine sq_le_two_mul_of_hasDeterminantalRepresentation_permanent ?_ h
    interval_cases n
    · norm_num
    · norm_num
    · norm_num
    · simpa only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat] using h2
  push Not at hn
  let L := RatFunc (RatFunc K)
  let φ : K →+* L := (algebraMap (RatFunc K) L).comp (algebraMap K (RatFunc K))
  obtain ⟨A, hA, hperm⟩ := h.exists_permanent_eq_det_map φ
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let g := gradient (cclPoint K n) (Matrix.mvPolynomialX (Fin n) (Fin n) L).permanent
  let H := hessian (cclPoint K n) (Matrix.mvPolynomialX (Fin n) (Fin n) L).permanent
  have hp₀ : g p₀ ≠ 0 := gradient_cclPoint_zero_zero_ne_zero hn
  have hcard := card_le_two_mul_of_permanent_eq_det_kerBasis A hA hperm
    (eval_permanent_cclPoint hn) hp₀ fun w hw => by
    let u := (kerBasis g p₀).transpose.mulVec w
    have hgu : dotProduct g u = 0 := by
      change dotProduct g ((kerBasis g p₀).transpose.mulVec w) = 0
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hkg : (kerBasis g p₀).mulVec g = 0 := funext fun q => by
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← dotProduct_kerBasis_row hp₀ q]
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hkg, zero_dotProduct]
    let lam : L := H.mulVec u p₀ / g p₀
    have hu : H.mulVec u = lam • g := by
      have hku : (kerBasis g p₀).mulVec (H.mulVec u) = 0 := by
        simpa only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hw
      ext q
      by_cases hq : q = p₀
      · subst hq; simp only [Pi.smul_apply, smul_eq_mul, lam, div_mul_cancel₀ _ hp₀]
      · have hkq := congrFun hku ⟨q, hq⟩
        rw [mulVec_kerBasis_apply (H.mulVec u) ⟨q, hq⟩, Pi.zero_apply] at hkq
        simp only [Pi.smul_apply, smul_eq_mul, lam]; linear_combination hkq
    by_cases hn1 : (n : K) - 1 = 0
    · exact ccl_hessian_ker_gradient_eq_span hn h2 hn1 u lam hgu hu
    · refine ⟨lam / ((n - 1 : ℕ) : L), ?_⟩
      have hneL : ((n - 1 : ℕ) : L) ≠ 0 := by
        have hK : ((n - 1 : ℕ) : K) ≠ 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; exact hn1
        simpa only [map_natCast] using (map_ne_zero_iff φ φ.injective).mpr hK
      have hH_self : H.mulVec (cclPoint K n) = ((n - 1 : ℕ) : L) • g := by
        simpa only [H, g, Fintype.card_fin] using
          hessian_mulVec_self isHomogeneous_permanent_mvPolynomialX (cclPoint K n)
      exact sub_eq_zero.mp (ccl_hessian_mulVec_eq_zero hn h2 hn1 _ (by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hH_self, smul_smul,
          div_mul_cancel₀ _ hneL, sub_self]))
  simpa only [Fintype.card_fin, sq] using hcard

public section

/-- Over any field `K` with `(2 : K) ≠ 0` and every `n : ℕ`, the determinantal complexity of the
generic `n × n` permanent satisfies
`n ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent`. This library-original proof
extends the `n ^ 2 / 2` bound of Mignon and Ressayre [MignonRessayre2004] to all fields with
`(2 : K) ≠ 0` via a self-contained two-parameter deformation (see also [CaiChenLi2010] for prior
quadratic permanent-versus-determinant lower bounds in positive characteristic). -/
theorem sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (n : ℕ∞) ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    le_mul_determinantalComplexity fun _ hm =>
      sq_le_two_mul_of_hasDetRep_of_two_ne_zero h2 hm

end

end Cslib.Circuits.Arithmetic
