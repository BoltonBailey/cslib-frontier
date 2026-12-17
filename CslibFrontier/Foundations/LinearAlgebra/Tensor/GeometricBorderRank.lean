/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, geometric border rank in fixed tensor formats)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import Mathlib.Tactic.Ring

/-!
# Geometric border rank and flattening minors

A tensor has geometric border rank at most `r` if its image over the algebraic closure lies in
the affine Zariski closure of the tensors of rank at most `r`. Both the decompositions and
the polynomial equations are taken over the algebraic closure, including for a finite base field.

Every order-`h` degeneration of a rank-`≤ r` tensor (`IsDegen h T S` with `Rank r S`) has
geometric border rank at most `r` (`IsDegen.geometricBorderRankLE`): over `AlgebraicClosure K`,
evaluating the polynomial degeneration at every nonzero scalar `c` yields a rank-`≤ r` tensor
`T + c • E(c)`, so every polynomial in the vanishing ideal vanishes on the infinite set of
nonzero scalars and hence at `c = 0`.

A nonzero minor gives a lower bound whenever the corresponding matrices of tensors in the rank
locus have rank at most `r`. For rectangular matrix multiplication the three choices of output leg
give the product of each pair of side lengths. These are the three flattening terms of
[OpenAI][OpenAI2026MatrixExponentNineFourths], Corollary 1.3 and §2.4, pp. 2 and 10.
The additional term `(abc) ^ (3/4)` in that corollary uses the square exponent lower bound.
-/

public section

namespace Cslib.Tensor

/-- Form a matrix by selecting a tensor coordinate for each of its entries. -/
@[expose] def coordinateMatrix {R X Y Z I J : Type*} (T : Tensor R X Y Z)
    (e : I → J → X × Y × Z) : Matrix I J R :=
  Matrix.of fun i j => let (x, y, z) := e i j; T x y z

variable {K X Y Z : Type*} [Field K]

/-- The geometric border rank is at most `r` when the tensor lies in the Zariski closure of the
rank-at-most-`r` locus after extending scalars to the algebraic closure. The body is exposed
so callers can apply `MvPolynomial.mem_zeroLocus_iff` to obtain the vanishing equations. -/
@[expose] def GeometricBorderRankLE (r : ℕ) (T : Tensor K X Y Z) : Prop :=
  (fun ⟨x, y, z⟩ => algebraMap K (AlgebraicClosure K) (T x y z)) ∈
    MvPolynomial.zeroLocus (AlgebraicClosure K) (MvPolynomial.vanishingIdeal (AlgebraicClosure K)
      {v : X × Y × Z → AlgebraicClosure K | Rank r (fun x y z => v (x, y, z))})

theorem Rank.geometricBorderRankLE {r : ℕ} {T : Tensor K X Y Z} (h : Rank r T) :
    GeometricBorderRankLE r T :=
  MvPolynomial.zeroLocus_vanishingIdeal_le _ (h.map (algebraMap K (AlgebraicClosure K)))

/-- Any order-`h` degeneration of a rank-`≤ r` tensor `S` to `T` has geometric border rank at most
`r`: over `L = AlgebraicClosure K`, evaluating the polynomial degeneration at nonzero scalars
`c : L` gives tensors `T_L + c • E(c)` of rank `≤ r`, so every polynomial vanishing on the
rank-`≤ r` locus vanishes along the line `c ↦ T_L + c • E(c)` and hence at `c = 0`. -/
theorem IsDegen.geometricBorderRankLE {X' Y' Z' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] {h r : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hD : IsDegen h T S) (hS : Rank r S) :
    GeometricBorderRankLE r T := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  obtain ⟨α, β, γ, E, hE⟩ := hD
  have hS_L : Rank r (S.map ι) := hS.map ι
  rw [GeometricBorderRankLE, MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hP
  let vPoly : X × Y × Z → Polynomial L :=
    fun p => Polynomial.C (ι (T p.1 p.2.1 p.2.2)) +
      Polynomial.X * (E p.1 p.2.1 p.2.2).map ι
  let q : Polynomial L := MvPolynomial.aeval vPoly P
  have hq_eval (c : L) : q.eval c = MvPolynomial.aeval (fun p => (vPoly p).eval c) P := by
    rw [← Polynomial.coe_aeval_eq_eval]
    exact AlgHom.congr_fun
      (MvPolynomial.algHom_ext (f := (Polynomial.aeval c).comp (MvPolynomial.aeval vPoly))
        (g := MvPolynomial.aeval fun p => (vPoly p).eval c) fun p => by
          simp [Polynomial.coe_aeval_eq_eval]) P
  have hq_root (c : L) (hc : c ≠ 0) : q.IsRoot c := by
    rw [Polynomial.IsRoot, hq_eval]
    let ev : Polynomial K →+* L := Polynomial.eval₂RingHom ι c
    let T_c : Tensor L X Y Z := fun x y z => ι (T x y z) + c * (E x y z).eval₂ ι c
    have hT_c : IsRestriction T_c (S.map ι) := by
      refine ⟨α.map ev, β.map ev, (c ^ h)⁻¹ • γ.map ev, ?_⟩
      funext x y z
      have hval := congrArg (fun M : Tensor (Polynomial K) X Y Z => ev (M x y z)) hE
      have hres : ev (restrict α β γ (S.map Polynomial.C) x y z) =
          restrict (α.map ev) (β.map ev) (γ.map ev) (S.map ι) x y z := by
        have hm := congrFun (congrFun (congrFun (map_restrict ev α β γ (S.map Polynomial.C)) x) y) z
        have hSmap : (S.map Polynomial.C).map ev = S.map ι := by
          funext x' y' z'
          simp [Tensor.map_apply, ev]
        simpa [Tensor.map_apply, hSmap] using hm
      have hrhs : ev (((Polynomial.X ^ h : Polynomial K) • T.map Polynomial.C +
            (Polynomial.X ^ (h + 1) : Polynomial K) • E) x y z) = c ^ h * T_c x y z := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, ev,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, T_c]
        ring
      have hscale : restrict (α.map ev) (β.map ev) ((c ^ h)⁻¹ • γ.map ev) (S.map ι) x y z =
          (c ^ h)⁻¹ * restrict (α.map ev) (β.map ev) (γ.map ev) (S.map ι) x y z := by
        simp only [restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hscale, ← hres, hval, hrhs, inv_mul_cancel_left₀ (pow_ne_zero h hc)]
    have hv_eq : (fun p : X × Y × Z => (vPoly p).eval c) = fun p => T_c p.1 p.2.1 p.2.2 := by
      funext ⟨x, y, z⟩
      simp [vPoly, T_c, Polynomial.eval_map]
    rw [hv_eq]
    exact hP (fun p => T_c p.1 p.2.1 p.2.2) (hT_c.trans hS_L)
  have hinf : ({c : L | q.IsRoot c}).Infinite :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono fun c hc =>
      hq_root c (by simpa using hc)
  have h0 := congrArg (Polynomial.eval 0) (Polynomial.eq_zero_of_infinite_isRoot q hinf)
  rw [hq_eval 0, Polynomial.eval_zero] at h0
  simpa [vPoly, ι] using h0

/-- A nonzero coordinate minor gives a geometric border-rank lower bound if the same coordinate
matrices have rank at most `r` on the rank-at-most-`r` locus over the algebraic closure. -/
theorem GeometricBorderRankLE.card_le_of_minor {r : ℕ} {T : Tensor K X Y Z}
    (h : GeometricBorderRankLE r T) {I : Type*} [Fintype I] [DecidableEq I]
    (e : I → I → X × Y × Z)
    (hdet : (coordinateMatrix T e).det ≠ 0)
    (hrank : ∀ S : Tensor (AlgebraicClosure K) X Y Z, Rank r S →
      (coordinateMatrix S e).rank ≤ r) :
    Fintype.card I ≤ r := by
  classical
  by_contra! hsmall
  let A : Matrix I I (MvPolynomial (X × Y × Z) (AlgebraicClosure K)) :=
    Matrix.of fun i j => MvPolynomial.X (e i j)
  have eval_det (v : X × Y × Z → AlgebraicClosure K) :
      MvPolynomial.aeval v A.det = (Matrix.of fun i j => v (e i j)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    exact MvPolynomial.aeval_X _ _
  have hz := h A.det (by
    intro v hv
    rw [eval_det]
    by_contra hne
    have hle := hrank (fun x y z => v (x, y, z)) hv
    exact hsmall.not_ge ((Matrix.rank_of_det_ne_zero hne) ▸ hle))
  rw [eval_det] at hz
  apply hdet
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_zero, RingHom.map_det]
  exact hz

/-- Each pair of side lengths bounds the geometric border rank of rectangular matrix
multiplication from below whenever the third dimension is positive. -/
theorem pairProducts_le_of_geometricBorderRank_mm {p q t r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) (h : GeometricBorderRankLE r (mm p q t : Tensor K _ _ _)) :
    max (p * q) (max (q * t) (p * t)) ≤ r := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin q := ⟨0, hq⟩
  let k₀ : Fin t := ⟨0, ht⟩
  have minor {I : Type} [Fintype I] [DecidableEq I]
      (e : I → I → (Fin p × Fin q) × (Fin q × Fin t) × (Fin p × Fin t))
      (he : coordinateMatrix (mm p q t : Tensor K _ _ _) e = (1 : Matrix I I K))
      (hr : ∀ S : Tensor (AlgebraicClosure K) (Fin p × Fin q) (Fin q × Fin t) (Fin p × Fin t),
        Rank r S →
        (coordinateMatrix S e).rank ≤ r) :
      Fintype.card I ≤ r :=
    h.card_le_of_minor e (by rw [he, Matrix.det_one]; exact one_ne_zero) hr
  apply max_le _ (max_le _ _)
  · have hle := minor (fun i j : Fin p × Fin q => (i, (j.2, k₀), (j.1, k₀))) (by
      ext i j
      simp only [coordinateMatrix, Matrix.of_apply, mm_apply, Matrix.one_apply]
      grind [Prod.ext_iff]) fun S hr => hr.swap13.rank_flattening_submatrix_le id _ _
    simpa using hle
  · have hle := minor (fun i j : Fin q × Fin t => ((i₀, j.1), i, (i₀, j.2))) (by
      ext i j
      simp only [coordinateMatrix, Matrix.of_apply, mm_apply, Matrix.one_apply]
      grind [Prod.ext_iff]) fun S hr => hr.swap23.rank_flattening_submatrix_le id _ _
    simpa using hle
  · have hle := minor (fun i j : Fin p × Fin t => ((j.1, j₀), (j₀, j.2), i))
      (mm_output_minor p q t j₀) fun S hr => hr.rank_flattening_submatrix_le id _ _
    simpa using hle

end Cslib.Tensor
