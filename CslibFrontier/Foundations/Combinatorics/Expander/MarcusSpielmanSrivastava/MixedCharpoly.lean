/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Convex Real-Rootedness and Real-Stable Mixed Characteristic Polynomials

Convex real-rooted max-root principle and regularity-free real-rootedness of product-weighted
signed adjacency characteristic polynomials via determinantal real stability.

## Main results

* `Cslib.Ramanujan.exists_roots_le_of_convex_splits`: convex real-rooted max-root principle.
* `Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card`: regularity-free real-rootedness of
  product-weighted signed adjacency characteristic polynomials.

## References

* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

section ConvexRealRooted

open Cslib.InterlacingFamilies

/-- **Convex real-rooted max-root principle**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
if `p₀, p₁ ∈ ℝ[X]` are monic of the same degree `n` and every convex combination
`C (1 - t) * p₀ + C t * p₁` (`t ∈ [0, 1]`) splits over `ℝ` (`roots.card = n`), then for any
`t₀ ∈ [0, 1]` and upper bound `B`, if every root of `(1 - t₀) • p₀ + t₀ • p₁` is `≤ B`, then
either every root of `p₀` is `≤ B` or every root of `p₁` is `≤ B`. -/
public theorem exists_roots_le_of_convex_splits {n : ℕ} {p₀ p₁ : Polynomial ℝ} {B : ℝ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic)
    (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hsplit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.card = n)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1)
    (hB : ∀ r ∈ (Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁).roots, r ≤ B) :
    (∀ r ∈ p₀.roots, r ≤ B) ∨ (∀ r ∈ p₁.roots, r ≤ B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun r hr => by
      simp [Multiset.card_eq_zero.mp (by simpa using hsplit 0 le_rfl zero_le_one)] at hr
  let ps : Fin 2 → Polynomial ℝ := ![p₀, p₁]
  have hdeg : ∀ i, (ps i).natDegree = n := fun i => by fin_cases i <;> assumption
  have hreal (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      IsRealRooted (C (1 - t) * p₀ + C t * p₁) ∧ (C (1 - t) * p₀ + C t * p₁).natDegree = n := by
    have hcn : (C (1 - t) * p₀ + C t * p₁).coeff n = 1 := by
      simp only [coeff_add, coeff_C_mul, hd₀ ▸ hm₀.coeff_natDegree, hd₁ ▸ hm₁.coeff_natDegree,
        mul_one, sub_add_cancel]
    have hd : (C (1 - t) * p₀ + C t * p₁).natDegree = n := le_antisymm ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hd₀.le) ((natDegree_C_mul_le _ _).trans hd₁.le)))
      (le_natDegree_of_ne_zero (hcn.symm ▸ one_ne_zero))
    exact ⟨⟨by rw [Monic, leadingCoeff, hd, hcn], (hsplit t ht0 ht1).trans hd.symm⟩, hd⟩
  have hci : HasCommonInterlacer ps :=
    (hasCommonInterlacer_iff_convex_isRealRooted ps hdeg).mpr fun α hα hsum => by
      have hs : 0 < α 0 + α 1 := by simpa [Fin.sum_univ_two] using hsum
      have h0 : α 0 / (α 0 + α 1) = 1 - α 1 / (α 0 + α 1) :=
        eq_sub_iff_add_eq.mpr (by rw [← add_div, div_self hs.ne'])
      rw [show C (∑ i, α i)⁻¹ * ∑ i, C (α i) * ps i =
          C (1 - α 1 / (α 0 + α 1)) * p₀ + C (α 1 / (α 0 + α 1)) * p₁ by
        simp [Fin.sum_univ_two, ps, mul_add, ← mul_assoc, ← map_mul, inv_mul_eq_div, h0]]
      exact (hreal _ (div_nonneg (hα 1) hs.le) ((div_le_one hs).mpr (by linarith [hα 0]))).left
  obtain ⟨⟨i, -, hi_le⟩, -⟩ := exists_orderedRoot_le_and_ge_of_hasCommonInterlacer hci hdeg
    (α := ![1 - t₀, t₀]) (fun i => by fin_cases i <;> dsimp <;> linarith)
    (by simp [Fin.sum_univ_two]) (k := n - 1) (Nat.sub_lt hn one_pos)
  rw [show ∑ j : Fin 2, C ((![1 - t₀, t₀] : Fin 2 → ℝ) j) * ps j =
      C (1 - t₀) * p₀ + C t₀ * p₁ by simp [Fin.sum_univ_two, ps]] at hi_le
  have hroot {q : Polynomial ℝ} (hq : IsRealRooted q) (hd : q.natDegree = n)
      (hle : orderedRoot q (n - 1) ≤ B) : ∀ r ∈ q.roots, r ≤ B := fun r hr =>
    (minRoot_le_and_le_maxRoot hr).right.trans <|
      ((mem_roots_minRoot_and_maxRoot hq (hd ▸ hn)).right.right.right.trans (by rw [hd])).symm ▸ hle
  have hB' : orderedRoot (ps i) (n - 1) ≤ B := hi_le.trans (hB _ (mem_roots_orderedRoot
    (hreal t₀ ht₀0 ht₀1).left ((hreal t₀ ht₀0 ht₀1).right.symm ▸ Nat.sub_lt hn one_pos)))
  fin_cases i
  · exact Or.inl (hroot (by simpa [ps] using (hreal 0 le_rfl zero_le_one).left) hd₀ hB')
  · exact Or.inr (hroot (by simpa [ps] using (hreal 1 zero_le_one le_rfl).left) hd₁ hB')

end ConvexRealRooted

section RealStability

private lemma ringHomClass_map_det {V A B F : Type*} [Fintype V] [DecidableEq V] [CommRing A]
    [CommRing B] [FunLike F A B] [RingHomClass F A B] (f : F) (M : Matrix V V A) :
    f M.det = (M.map f).det :=
  RingHom.map_det (f : A →+* B) M

/-- Determinantal real stability of `w I - diag(d₀) + ∑_i c_i z_{k_i} u_i u_iᵀ` for arbitrary real
diagonal `d₀ : V → ℝ` and nonnegative weights `c_i ≥ 0`. -/
private theorem isRealStable_det_diag_sub_add_rankOne {V ι κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (d₀ : V → ℝ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (u : ι → V → ℝ)
    (k : ι → Option κ) :
    let M : Matrix V V (MvPolynomial (Option κ) ℝ) :=
      (MvPolynomial.X none : MvPolynomial (Option κ) ℝ) •
        (1 : Matrix V V (MvPolynomial (Option κ) ℝ)) -
      (Matrix.diagonal d₀).map MvPolynomial.C +
      ∑ i : ι, (MvPolynomial.C (c i) * MvPolynomial.X (k i) : MvPolynomial (Option κ) ℝ) •
        Matrix.vecMulVec (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
          (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
    Cslib.ForMathlib.MvPolynomial.IsRealStable M.det := by
  intro M
  refine Or.inr fun z hz hzero => ?_
  rw [ringHomClass_map_det] at hzero
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hMmap : M.map (MvPolynomial.aeval z) = z none • (1 : Matrix V V ℂ) -
      Matrix.diagonal (fun a => (d₀ a : ℂ)) + ∑ i : ι, ((c i : ℂ) * z (k i)) •
        Matrix.vecMulVec (fun a => (u i a : ℂ)) (fun a => (u i a : ℂ)) :=
    Matrix.ext fun a b => by by_cases h : a = b <;> simp [M, h, Matrix.vecMulVec_apply]
  have hqf : star v ⬝ᵥ ((M.map (MvPolynomial.aeval z)) *ᵥ v) =
      z none * ((∑ a : V, Complex.normSq (v a) : ℝ) : ℂ) -
      ((∑ a : V, d₀ a * Complex.normSq (v a) : ℝ) : ℂ) +
      ∑ i : ι, (c i : ℂ) * z (k i) * (Complex.normSq (∑ a : V, (u i a : ℂ) * v a) : ℂ) := by
    simp_rw [hMmap, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.vecMulVec_mulVec, Complex.ofReal_sum]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Complex.star_def,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Complex.conj_ofReal]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (sum_congr rfl fun _ _ => by ring))
      (sum_congr rfl fun _ _ =>
        congrArg (_ * ·) ((sum_congr rfl fun _ _ => by ring).trans (sum_mul _ _ _).symm))
  have him := congrArg Complex.im (hqf.symm.trans (by rw [hv_ker, dotProduct_zero]))
  simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add, sub_zero, Complex.im_sum, zero_mul, add_zero] at him
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv_ne
  linarith [mul_pos (hz none) (sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨a₀, mem_univ _, Complex.normSq_pos.mpr ha₀⟩),
    sum_nonneg (s := univ) fun i _ => mul_nonneg (mul_nonneg (hc i) (hz (k i)).le)
      (Complex.normSq_nonneg (∑ a : V, (u i a : ℂ) * v a))]

/-- Column-subset expansion of `det(M + x • D)` via the Leibniz formula. -/
private lemma det_add_smul {V A : Type*} [Fintype V] [DecidableEq V] [CommRing A]
    (M D : Matrix V V A) (x : A) :
    (M + x • D).det =
      ∑ S : Finset V, x ^ S.card * (Matrix.of fun i j => if j ∈ S then D i j else M i j).det := by
  have hprod (σ : Equiv.Perm V) : ∏ j : V, (M + x • D) (σ j) j =
      ∑ S : Finset V, x ^ S.card * ∏ j : V, if j ∈ S then D (σ j) j else M (σ j) j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [prod_congr rfl fun j _ => add_comm (M (σ j) j) _, prod_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, mul_assoc, prod_ite, filter_mem_eq_inter, univ_inter,
      show univ.filter (· ∉ S) = univ \ S from Finset.ext fun _ => by simp]
  simp_rw [Matrix.det_apply, hprod, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, mul_sum, Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- Replacing two or more columns of `M` by columns of a rank-1 matrix `a bᵀ` gives determinant
zero. -/
private lemma det_mix_vecMulVec_eq_zero {V A : Type*} [Fintype V] [DecidableEq V] [CommRing A]
    (M : Matrix V V A) (a b : V → A) {S : Finset V} (hS : 1 < S.card) :
    (Matrix.of fun i j => if j ∈ S then Matrix.vecMulVec a b i j else M i j).det = 0 := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := one_lt_card.mp hS
  rw [show (Matrix.of fun i j => if j ∈ S then Matrix.vecMulVec a b i j else M i j) =
      ((Matrix.of fun i j => if j ∈ S then Matrix.vecMulVec a b i j else M i j).updateCol j₁
        (b j₁ • a)).updateCol j₂ (b j₂ • a) from Matrix.ext fun _ j => by
        by_cases h2 : j = j₂ <;> by_cases h1 : j = j₁ <;>
          simp [h1, h2, hj₁, hj₂, hne, Matrix.vecMulVec_apply, Matrix.updateCol_ne, mul_comm],
    Matrix.det_updateCol_smul, Matrix.updateCol_comm _ hne, Matrix.det_updateCol_smul,
    Matrix.det_zero_of_column_eq hne fun _ => by simp [Matrix.updateCol_ne hne.symm],
    mul_zero, mul_zero]

/-- Rank-1 edge vector associated to an edge `e ∈ G.edgeFinset` and sign `b : Bool`
(`false ↦ e_u - e_v`, `true ↦ e_u + e_v`). -/
private noncomputable def edgeVec {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    V → ℝ :=
  Pi.single e.out.fst 1 + (if b then (1 : ℝ) else -1) • Pi.single e.out.snd 1

/-- Rank-1 edge matrix `(edgeVec e b)(edgeVec e b)ᵀ`. -/
private noncomputable def edgeMat {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    Matrix V V ℝ :=
  Matrix.vecMulVec (edgeVec e b) (edgeVec e b)

/-- Regularity-free edge-Laplacian identity: summing the signed rank-1 edge matrices of any simple
graph `G` yields `diag(deg G) - signedAdjMatrix G s`. -/
private theorem sum_edgeMat_eq_degDiag_sub_signedAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeMat e.val (s e.val) =
      Matrix.diagonal (fun v => (G.degree v : ℝ)) - signedAdjMatrix G s := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_apply, signedAdjMatrix,
    Matrix.of_apply, edgeMat, Matrix.vecMulVec_apply]
  have hout (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
      s(e.val.out.fst, e.val.out.snd) = e.val ∧ e.val.out.fst ≠ e.val.out.snd :=
    ⟨Quot.out_eq e.val, G.ne_of_adj (by
      have h := G.mem_edgeFinset.mp e.property
      rwa [← Quot.out_eq e.val] at h)⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [ite_eq_left rfl, ite_eq_right (G.loopless.irrefl x), sub_zero,
      sum_congr rfl fun e _ => show edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) x =
          if x ∈ e.val then (1 : ℝ) else 0 by
        obtain ⟨hmk, hne⟩ := hout e
        have hmem : x ∈ e.val ↔ x = e.val.out.fst ∨ x = e.val.out.snd := by
          rw [← Sym2.mem_iff, hmk]
        simp only [edgeVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hmem]
        split_ifs <;> grind,
      sum_coe_sort G.edgeFinset (fun e => if x ∈ e then (1 : ℝ) else 0), sum_boole,
      show G.edgeFinset.filter (x ∈ ·) = G.incidenceFinset x from Finset.ext fun _ => by
        simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, G.mem_edgeFinset],
      G.card_incidenceFinset_eq_degree]
  · rw [ite_eq_right hxy, zero_sub,
      sum_congr rfl fun e _ => show edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) y =
          if e.val = s(x, y) then (if s s(x, y) then (1 : ℝ) else -1) else 0 by
        obtain ⟨hmk, hne⟩ := hout e
        have heq : e.val = s(x, y) ↔ (e.val.out.fst = x ∧ e.val.out.snd = y) ∨
            (e.val.out.fst = y ∧ e.val.out.snd = x) := by rw [← Sym2.eq_iff, hmk]
        simp only [edgeVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> grind,
      sum_coe_sort G.edgeFinset
        (fun e => if e = s(x, y) then (if s s(x, y) then (1 : ℝ) else -1) else 0),
      sum_ite_eq' G.edgeFinset s(x, y)]
    by_cases hadj : G.Adj x y <;> cases s s(x, y) <;> simp [G.mem_edgeFinset, hadj]

/-- Convex combination of the two rank-one edge matrices for a single edge. -/
private noncomputable def mixedCmat {V E : Type*} [DecidableEq V]
    (edge : E → Sym2 V) (t : E → ℝ) (e : E) : Matrix V V ℝ :=
  (1 - t e) • edgeMat (edge e) false + t e • edgeMat (edge e) true

/-- Partially-evaluated matrix after resolving edges in `S` according to sign set `T ⊆ S`. -/
private noncomputable def mixedPartialMat {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) (S T : Finset E) :
    Matrix V V (MvPolynomial (Option E) ℝ) :=
  (MvPolynomial.X none : MvPolynomial (Option E) ℝ) • 1 - (Matrix.diagonal d₀).map MvPolynomial.C +
    (∑ e ∈ S, (edgeMat (edge e) (decide (e ∈ T))).map MvPolynomial.C) +
    (∑ e ∈ Sᶜ, (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t e).map MvPolynomial.C)

/-- Single differential operator `P ↦ P + ∂/∂X_{some e} P`. -/
private noncomputable def mixedStepOp {E : Type*} (e : E)
    (P : MvPolynomial (Option E) ℝ) : MvPolynomial (Option E) ℝ :=
  P + MvPolynomial.pderiv (some e) P

/-- Iterated application of `1 + ∂/∂X_{some e}` over a list of edges `l`. -/
private noncomputable def mixedPiter {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) :
    List E → MvPolynomial (Option E) ℝ
  | [] => (mixedPartialMat d₀ edge t ∅ ∅).det
  | e :: l => mixedStepOp e (mixedPiter d₀ edge t l)

/-- Algebra endomorphism zeroing all edge variables in `S`. -/
private noncomputable def mixedZeroPre {E : Type*} [DecidableEq E] (S : Finset E) :
    MvPolynomial (Option E) ℝ →ₐ[ℝ] MvPolynomial (Option E) ℝ :=
  MvPolynomial.aeval fun
    | none => MvPolynomial.X none
    | some e => if e ∈ S then 0 else MvPolynomial.X (some e)

private lemma mixedPiter_isRealStable {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (l : List E) :
    Cslib.ForMathlib.MvPolynomial.IsRealStable (mixedPiter d₀ edge t l) := by
  induction l with
  | nil =>
    let idx_c : E × Bool → ℝ := fun p => if p.snd then t p.fst else 1 - t p.fst
    let idx_u : E × Bool → V → ℝ := fun p => edgeVec (edge p.fst) p.snd
    simpa only [mixedPiter, show mixedPartialMat d₀ edge t ∅ ∅ =
        (MvPolynomial.X none : MvPolynomial (Option E) ℝ) • 1 -
          (Matrix.diagonal d₀).map MvPolynomial.C +
        ∑ p : E × Bool, (MvPolynomial.C (idx_c p) * MvPolynomial.X (some p.fst)) •
          Matrix.vecMulVec (MvPolynomial.C <| idx_u p ·) (MvPolynomial.C <| idx_u p ·) from
        Matrix.ext fun _ _ => by
          simp only [mixedPartialMat, mixedCmat, edgeMat, sum_empty, add_zero, compl_empty,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
            Matrix.map_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fintype.sum_prod_type,
            Fintype.sum_bool, idx_c, idx_u, map_add, map_mul, map_sub, map_one, ite_true,
            Bool.false_eq_true, ite_false]
          exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)] using
      isRealStable_det_diag_sub_add_rankOne d₀ idx_c
        (fun ⟨e, b⟩ => b.casesOn (sub_nonneg.mpr (ht1 e)) (ht0 e)) idx_u (some ·.fst)
  | cons e l ih => simpa [mixedPiter, mixedStepOp] using
      Cslib.RealStable.isRealStable_add_mul_pderiv ih (some e) 1

private lemma mixedPiter_monic_deg {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) (l : List E) :
    ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge t l)).Monic ∧
      ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge t l)).natDegree =
        Fintype.card V := by
  set toPoly := MvPolynomial.optionEquivLeft ℝ E
  induction l with
  | nil =>
    let A : Matrix V V (MvPolynomial E ℝ) := (Matrix.diagonal d₀).map MvPolynomial.C -
      ∑ e : E, (MvPolynomial.X e : MvPolynomial E ℝ) • (mixedCmat edge t e).map MvPolynomial.C
    have htoP₀ : toPoly (mixedPartialMat d₀ edge t ∅ ∅).det = A.charpoly := by
      rw [Matrix.charpoly, Matrix.charmatrix, ringHomClass_map_det]
      exact congrArg Matrix.det (Matrix.ext fun a b => by
        by_cases h : a = b <;> simp [mixedPartialMat, A, toPoly, Matrix.scalar_apply, h,
          sub_eq_add_neg, add_assoc, add_comm])
    exact ⟨htoP₀ ▸ Matrix.charpoly_monic A, htoP₀ ▸ Matrix.charpoly_natDegree_eq_dim A⟩
  | cons e l ih =>
    dsimp only [mixedPiter]
    set p := mixedPiter d₀ edge t l
    have hstep (r : ℕ) : (toPoly (mixedStepOp e p)).coeff r =
        (toPoly p).coeff r + MvPolynomial.pderiv e ((toPoly p).coeff r) := by
      rw [mixedStepOp, map_add, coeff_add]
      refine congrArg (_ + ·) (MvPolynomial.ext _ _ fun d => ?_)
      simp only [toPoly, MvPolynomial.optionEquivLeft_coeff_coeff, MvPolynomial.coeff_pderiv]
      congr 2
      · ext (_ | _) <;> simp [Finsupp.optionElim, Finsupp.single_apply]
      · simp [Finsupp.optionElim]
    have hc : (toPoly (mixedStepOp e p)).coeff (Fintype.card V) = 1 := by
      rw [hstep, ← ih.right, ih.left.coeff_natDegree, Derivation.map_one_eq_zero, add_zero]
    have hd : (toPoly (mixedStepOp e p)).natDegree = Fintype.card V :=
      le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun r hr => by
          rw [hstep, coeff_eq_zero_of_natDegree_lt (ih.right.symm ▸ hr), map_zero, add_zero])
        (le_natDegree_of_ne_zero (hc.symm ▸ one_ne_zero))
    exact ⟨by simp only [Monic, leadingCoeff, hd, hc], hd⟩

@[local simp]
private lemma mixedZeroPre_C {E : Type*} [DecidableEq E] (S : Finset E) (r : ℝ) :
    mixedZeroPre S (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

@[local simp]
private lemma mixedZeroPre_X_none {E : Type*} [DecidableEq E] (S : Finset E) :
    mixedZeroPre S (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [mixedZeroPre]

@[local simp]
private lemma mixedZeroPre_X_some {E : Type*} [DecidableEq E] (S : Finset E) (e : E) :
    mixedZeroPre S (MvPolynomial.X (some e)) = if e ∈ S then 0 else MvPolynomial.X (some e) := by
  simp [mixedZeroPre]

private lemma pderiv_mixedZeroPre {E : Type*} [DecidableEq E] (S : Finset E) (ej : E)
    (P : MvPolynomial (Option E) ℝ) :
    MvPolynomial.pderiv (some ej) (mixedZeroPre S P) =
      if ej ∈ S then 0 else mixedZeroPre S (MvPolynomial.pderiv (some ej) P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => split_ifs at ihp ihq ⊢ <;> simp [ihp, ihq]
  | mul_X _ j ihp =>
    rcases j with _ | e
    · split_ifs at ihp ⊢ <;> simp [MvPolynomial.pderiv_X, ihp]
    · by_cases h : e = ej <;> by_cases hS : e ∈ S <;> by_cases hejS : ej ∈ S <;>
        simp [MvPolynomial.pderiv_X, h, hS, hejS, ihp]

private lemma mixedZeroPre_step {E : Type*} [DecidableEq E] {S : Finset E} {ej : E} (hej : ej ∉ S)
    (P : MvPolynomial (Option E) ℝ) :
    mixedZeroPre (insert ej S) (mixedStepOp ej P) =
      mixedZeroPre {ej} (mixedStepOp ej (mixedZeroPre S P)) := by
  have hcomp : mixedZeroPre (insert ej S) = (mixedZeroPre {ej}).comp (mixedZeroPre S) :=
    MvPolynomial.algHom_ext <| Option.rec (by simp) fun e => by
      by_cases he : e = ej <;> by_cases hS : e ∈ S <;> simp [he, hS, hej]
  rw [mixedStepOp, mixedStepOp, hcomp, AlgHom.comp_apply, map_add, pderiv_mixedZeroPre,
    ite_eq_right hej]

private lemma mixedZeroPre_det_step {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    {S : Finset E} {ej : E} (hej : ej ∉ S) {T : Finset E} (hejT : ej ∉ T) :
    mixedZeroPre {ej} (mixedStepOp ej (mixedPartialMat d₀ edge t S T).det) =
      MvPolynomial.C (1 - t ej) * (mixedPartialMat d₀ edge t (insert ej S) T).det +
      MvPolynomial.C (t ej) * (mixedPartialMat d₀ edge t (insert ej S) (insert ej T)).det := by
  let P := MvPolynomial (Option E) ℝ
  let Ms : Matrix V V P := (MvPolynomial.X none : P) • 1 - (Matrix.diagonal d₀).map MvPolynomial.C +
    (∑ e ∈ S, (edgeMat (edge e) (decide (e ∈ T))).map MvPolynomial.C) +
    ∑ e ∈ (insert ej S)ᶜ, (MvPolynomial.X (some e) : P) • (mixedCmat edge t e).map MvPolynomial.C
  let B (b : Bool) := (edgeMat (edge ej) b).map (MvPolynomial.C (σ := Option E))
  let D := (mixedCmat edge t ej).map (MvPolynomial.C (σ := Option E))
  let Q (U : Finset V) := (Matrix.of fun i j => if j ∈ U then D i j else Ms i j).det
  have hq_eq (U : Finset V) : mixedZeroPre {ej} (Q U) = Q U := by
    rw [ringHomClass_map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => if hU : b ∈ U then by simp [hU, D] else ?_)
    simp only [Matrix.map_apply, Matrix.of_apply, hU, ↓reduceIte, Ms, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul,
      map_add, map_sub, map_sum, map_mul, mixedZeroPre_C, mixedZeroPre_X_none,
      mixedZeroPre_X_some, mem_singleton, apply_ite (mixedZeroPre {ej}), map_zero, map_one]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [ite_eq_right fun (h : x = ej) => mem_compl.mp hx (h ▸ mem_insert_self ej S)]
  have hmat (T' : Finset E) (hT' : ∀ e ∈ S, decide (e ∈ T') = decide (e ∈ T)) :
      mixedPartialMat d₀ edge t (insert ej S) T' = Ms + (1 : P) • B (decide (ej ∈ T')) := by
    dsimp only [mixedPartialMat, Ms, B]
    rw [one_smul, sum_insert hej, sum_congr rfl fun e he => by rw [hT' e he]]
    abel
  have hsplit : mixedPartialMat d₀ edge t S T = Ms + (MvPolynomial.X (some ej) : P) • D := by
    dsimp only [mixedPartialMat, Ms, D]
    rw [← insert_erase (mem_compl.mpr hej), ← compl_insert, sum_insert (by simp)]
    abel
  rw [hsplit, det_add_smul, mixedStepOp, map_add, map_sum, map_sum, map_sum, ← sum_add_distrib,
    hmat T (fun _ _ => rfl), hmat (insert ej T) (fun e he => by simp [show e ≠ ej from
      fun h => hej (h ▸ he)]), decide_eq_false hejT, decide_eq_true (mem_insert_self ej T),
    det_add_smul, det_add_smul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  have hp0 : MvPolynomial.pderiv (some ej) (Q U) = 0 := by
    rw [← hq_eq U, pderiv_mixedZeroPre, ite_eq_left (mem_singleton_self ej)]
  dsimp only [Q] at hq_eq hp0
  rcases hcard : U.card with _ | _ | k
  · rw [pow_zero, one_mul, hq_eq, hp0, card_eq_zero.mp hcard]
    simp
    ring
  · obtain ⟨j, rfl⟩ := card_eq_one.mp hcard
    have h1 (A : Matrix V V P) :
        (Matrix.of fun i k => if k ∈ ({j} : Finset V) then A i k else Ms i k) =
        Ms.updateCol j (A · j) := Matrix.ext fun _ k => by by_cases hk : k = j <;> simp [hk]
    simp only [zero_add, pow_one, one_mul, map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_eq_same, hp0, mul_zero, add_zero, hq_eq, mixedZeroPre_X_some, mem_singleton_self,
      ↓reduceIte, zero_mul, zero_add]
    rw [h1, h1, h1, show (D · j) = MvPolynomial.C (σ := Option E) (1 - t ej) • (B false · j) +
        MvPolynomial.C (σ := Option E) (t ej) • (B true · j) from funext fun i => by
          rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          simp [D, B, mixedCmat],
      Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
  · have hBr (b : Bool) : B b = Matrix.vecMulVec (fun a => MvPolynomial.C (edgeVec (edge ej) b a))
        (fun a => MvPolynomial.C (edgeVec (edge ej) b a)) :=
      Matrix.ext fun _ _ => by simp [B, edgeMat, Matrix.vecMulVec_apply]
    simp [hBr, det_mix_vecMulVec_eq_zero Ms _ _ (by omega : 1 < U.card), pow_succ]

private lemma mixedZeroPre_Piter_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    (l : List E) (hl : l.Nodup) :
    mixedZeroPre l.toFinset (mixedPiter d₀ edge t l) =
      ∑ T ∈ l.toFinset.powerset,
        MvPolynomial.C (∏ e ∈ l.toFinset, if e ∈ T then t e else 1 - t e) *
          (mixedPartialMat d₀ edge t l.toFinset T).det := by
  induction l with
  | nil => simp [mixedPiter, show mixedZeroPre (∅ : Finset E) = AlgHom.id ℝ _ from
      MvPolynomial.algHom_ext <| Option.rec (by simp) fun _ => by simp]
  | cons ej l ih =>
    have ⟨hej, hl'⟩ : ej ∉ l.toFinset ∧ l.Nodup := by simpa using List.nodup_cons.mp hl
    rw [List.toFinset_cons, mixedPiter, mixedZeroPre_step hej, ih hl', mixedStepOp, map_add,
      map_sum, map_sum, map_sum, ← sum_add_distrib, sum_congr
        (g := fun T => MvPolynomial.C (∏ e ∈ l.toFinset, if e ∈ T then t e else 1 - t e) *
          mixedZeroPre {ej} (mixedStepOp ej (mixedPartialMat d₀ edge t l.toFinset T).det)) rfl
        fun _ _ => by simp only [mixedStepOp, map_add, map_mul, MvPolynomial.pderiv_C_mul,
          mixedZeroPre_C, mul_add],
      powerset_insert, sum_union (disjoint_left.mpr fun _ h1 h2 =>
        let ⟨_, _, h⟩ := mem_image.mp h2
        hej (mem_powerset.mp h1 (h ▸ mem_insert_self ej _))),
      sum_image fun T₁ h₁ T₂ h₂ h => by
        simpa [erase_insert fun hm => hej (mem_powerset.mp h₁ hm),
          erase_insert fun hm => hej (mem_powerset.mp h₂ hm)] using congrArg (·.erase ej) h,
      ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hejT : ej ∉ T := fun h => hej (mem_powerset.mp hT h)
    rw [mixedZeroPre_det_step d₀ edge t hej hejT, mul_add, prod_insert hej, prod_insert hej,
      ite_eq_right hejT, ite_eq_left (mem_insert_self ej T),
      prod_congr (f := fun e => if e ∈ insert ej T then t e else 1 - t e)
        (g := fun e => if e ∈ T then t e else 1 - t e) rfl fun e he => by
        simp [show e ≠ ej from fun h => hej (h ▸ he)], map_mul, map_mul]
    ring

/-- **Weighted signed-adjacency characteristic polynomial splits over `ℝ`**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
for any finite simple graph `G` (without regularity assumptions) and any edge probability vector
`t : E → [0, 1]`, the product-weighted expectation of `(signedAdjMatrix G s).charpoly` over all
signings `s : E → Bool` is monic of degree `|V|` and splits completely over `ℝ`. -/
public theorem weighted_signedAdj_charpoly_roots_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ) (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
      if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
    let Q : Polynomial ℝ :=
      ∑ s : E → Bool,
        Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
          (signedAdjMatrix G (extSign s)).charpoly
    Q.Monic ∧ Q.natDegree = Fintype.card V ∧ Q.roots.card = Fintype.card V := by
  intro E extSign Q
  let d₀ : V → ℝ := fun v => (G.degree v : ℝ)
  let l : List E := (univ : Finset E).toList
  let Pfinal := mixedPiter d₀ Subtype.val t l
  let evFinal : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Option.elim' X (fun _ : E => (0 : Polynomial ℝ)))
  have hmap : evFinal Pfinal = ((MvPolynomial.optionEquivLeft ℝ E) Pfinal).map
      (MvPolynomial.aeval (R := ℝ) (0 : E → ℝ)).toRingHom := AlgHom.congr_fun (φ₁ := evFinal)
    (φ₂ := (mapAlgHom (MvPolynomial.aeval (R := ℝ) (0 : E → ℝ))).comp
      (MvPolynomial.optionEquivLeft ℝ E).toAlgHom)
    (MvPolynomial.algHom_ext fun j => by cases j <;> simp [evFinal]) Pfinal
  obtain ⟨hmon, hdeg⟩ := mixedPiter_monic_deg d₀ Subtype.val t l
  have hmon' : (evFinal Pfinal).Monic := hmap ▸ hmon.map _
  have hdeg' : (evFinal Pfinal).natDegree = Fintype.card V :=
    hmap ▸ (hmon.natDegree_map _).trans hdeg
  have hq₀_line : evFinal Pfinal = Cslib.RealStable.mvLine Pfinal none 0 := by
    simpa only [evFinal, Cslib.RealStable.mvLine, MvPolynomial.aeval_def,
      MvPolynomial.coe_eval₂Hom, algebraMap_eq] using
      congrArg (MvPolynomial.eval₂ C · Pfinal) (funext fun j => by cases j <;> simp)
  suffices hq₀_eq : evFinal Pfinal = Q from hq₀_eq ▸ ⟨hmon', hdeg',
    (splits_iff_card_roots.mp (hq₀_line ▸ Cslib.RealStable.splits_of_upperHalf_ne_zero
      (Cslib.RealStable.mvLine_upperHalf_ne_zero (mixedPiter_isRealStable d₀ _ t ht0 ht1 l)
        none 0 (hq₀_line ▸ hmon'.ne_zero)))).trans hdeg'⟩
  rw [show evFinal = evFinal.comp (mixedZeroPre l.toFinset) from MvPolynomial.algHom_ext fun j =>
      by cases j <;> simp [evFinal, l, toList_toFinset], AlgHom.comp_apply,
    mixedZeroPre_Piter_eq d₀ _ t l (nodup_toList _), toList_toFinset, map_sum]
  refine sum_nbij' (fun T e => decide (e ∈ T)) (fun s => univ.filter (s · = true))
    (fun _ _ => mem_univ _) (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun _ _ => Finset.ext fun _ => by simp)
    (fun _ _ => funext fun _ => by simp only [mem_filter, mem_univ, true_and, Bool.decide_eq_true])
    fun T _ => ?_
  rw [map_mul, ringHomClass_map_det, Matrix.charpoly, Matrix.charmatrix]
  refine congrArg₂ (· * ·) (by
      simpa only [evFinal, MvPolynomial.aeval_C, algebraMap_eq] using
        congrArg C (prod_congr rfl fun e _ => by by_cases h : e ∈ T <;> simp [h]))
    (congrArg Matrix.det (Matrix.ext fun a b => ?_))
  have hsum_e : ∑ e : E, edgeMat e.val (decide (e ∈ T)) a b =
      (Matrix.diagonal d₀ - signedAdjMatrix G (extSign fun e => decide (e ∈ T))) a b := by
    rw [← sum_edgeMat_eq_degDiag_sub_signedAdj, Matrix.sum_apply]
    exact sum_congr rfl fun e _ => by simp only [extSign, e.property, ↓reduceDIte, Subtype.eta]
  simp only [Matrix.map_apply, mixedPartialMat, compl_univ, sum_empty, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul, evFinal,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, algebraMap_eq, Option.elim'_none]
  rw [← map_sum C, hsum_e]
  by_cases hab : a = b <;> simp [hab]

end RealStability

end Cslib.Ramanujan
