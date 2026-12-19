/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Basic
public import Mathlib.Algebra.Order.Field.Rat

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational polyhedra and the Hoffman–Kruskal / Veinott–Dantzig theorem

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`) theory of
integral rational polyhedra for totally unimodular integer matrices:

* `inRatPolyhedron`, `IsPolyhedronExtremePt`: standard rational polyhedron
  `{x ∈ ℚ^n | 0 ≤ x ∧ A x ≤ b}` and its extreme points.
* `inRatBoxPolyhedron`, `IsBoxPolyhedronExtremePt`, `IsIntegralVec`: two-sided rational box
  polyhedron `{x ∈ ℚ^n | l ≤ x ≤ u ∧ c ≤ A x ≤ d}`, its extreme points, and integer-valued rational
  vectors.
* `hoffman_kruskal_integral_polyhedra_iff`: A. J. Hoffman and J. B. Kruskal's (1956) and
  A. F. Veinott and G. B. Dantzig's (1968) integral polyhedra characterization (`iff`) over `ℚ`
  together with rational-to-integral box feasibility.

## References

* A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in *Linear
  Inequalities and Related Systems*, *Ann. of Math. Studies* 38, Princeton Univ. Press, 1956,
  pp. 223–246.
* A. F. Veinott, Jr. and G. B. Dantzig, *Integral extreme points*, *SIAM Rev.* 10(3) (1968),
  371–372.
* [Schrijver1986], Chapter 19, Theorem 19.1.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

/-- Membership in the standard rational polyhedron `P(A, b) = {x ∈ ℚ^n | 0 ≤ x ∧ A x ≤ b}`. -/
@[expose] def inRatPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧
    ∀ i : Fin m, (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (b i : ℚ)

/-- Extreme point of `P(A, b)`: a feasible point not equal to the midpoint of two distinct
feasible points. -/
@[expose] def IsPolyhedronExtremePt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  inRatPolyhedron A b x ∧
    ∀ y z : Fin n → ℚ, inRatPolyhedron A b y → inRatPolyhedron A b z →
      (∀ j : Fin n, x j = (1 / 2 : ℚ) * (y j + z j)) → y = x ∧ z = x

/-- Membership in the two-sided rational box polyhedron
`{x ∈ ℚ^n | l ≤ x ≤ u ∧ c ≤ A x ≤ d}`. -/
@[expose] def inRatBoxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  (∀ j : Fin n, (l j : ℚ) ≤ x j ∧ x j ≤ (u j : ℚ)) ∧
    ∀ i : Fin m,
      (c i : ℚ) ≤ (A.map (Int.cast : ℤ → ℚ)).mulVec x i ∧
      (A.map (Int.cast : ℤ → ℚ)).mulVec x i ≤ (d i : ℚ)

/-- Extreme point of the two-sided rational box polyhedron `inRatBoxPolyhedron A l u c d`. -/
@[expose] def IsBoxPolyhedronExtremePt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) : Prop :=
  inRatBoxPolyhedron A l u c d x ∧
    ∀ y z : Fin n → ℚ,
      inRatBoxPolyhedron A l u c d y → inRatBoxPolyhedron A l u c d z →
      (∀ j : Fin n, x j = (1 / 2 : ℚ) * (y j + z j)) → y = x ∧ z = x

/-- Predicate asserting that every coordinate of `x : Fin n → ℚ` is the cast of an integer. -/
@[expose] def IsIntegralVec {n : ℕ} (x : Fin n → ℚ) : Prop :=
  ∀ j : Fin n, ∃ z : ℤ, x j = (z : ℚ)

private theorem exists_nonsing_tight_submatrix {κ : Type*} {n : ℕ}
    (M : Matrix κ (Fin n) ℚ) (T : Finset κ)
    (htriv : ∀ d : Fin n → ℚ, (∀ i ∈ T, M.mulVec d i = 0) → d = 0) :
    ∃ r : Fin n → κ, (∀ k, r k ∈ T) ∧ (M.submatrix r id).det ≠ 0 := by
  let MT : Matrix T (Fin n) ℚ := M.submatrix Subtype.val id
  have hinj : Function.Injective MT.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun d hd =>
      htriv d fun i hi => congrFun hd ⟨i, hi⟩)
  have hrank : MT.rank = n := by
    rw [← Matrix.finrank_range_mulVecLin,
      (LinearEquiv.ofInjective MT.mulVecLin hinj).symm.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨r', c', _, hc', hdet⟩ := MT.exists_submatrix_det_ne_zero
  let e : Fin n ≃ Fin MT.rank := (finCongr hrank).symm
  let σ : Fin n ≃ Fin n :=
    Equiv.ofBijective (c' ∘ e) (Finite.injective_iff_bijective.mp (hc'.comp e.injective))
  refine ⟨fun k => (r' (e k)).val, fun k => (r' (e k)).property, ?_⟩
  have hsub : (M.submatrix (fun k => (r' (e k)).val) id).submatrix (Equiv.refl _) σ =
      (MT.submatrix r' c').submatrix e e := rfl
  have hdet' : ((M.submatrix (fun k => (r' (e k)).val) id).submatrix (Equiv.refl _) σ).det ≠ 0 := by
    rwa [hsub, Matrix.det_submatrix_equiv_self]
  intro h0
  apply hdet'
  have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ
    (M.submatrix (fun k => (r' (e k)).val) id)
  rw [h0, abs_zero, abs_eq_zero] at habs
  exact habs

private theorem isVertex_integral_of_tu {κ : Type*} [Fintype κ] {n : ℕ}
    {M : Matrix κ (Fin n) ℤ} (hM : _root_.Matrix.IsTotallyUnimodular M)
    {rhs : κ → ℤ} {x : Fin n → ℚ}
    (hv : _root_.Matrix.IsVertex (M.map (Int.cast : ℤ → ℚ)) (fun i => (rhs i : ℚ)) x) :
    IsIntegralVec x := by
  let MQ : Matrix κ (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  obtain ⟨r, hrT, hdetQ⟩ := exists_nonsing_tight_submatrix MQ
    (_root_.Matrix.tightRows MQ (fun i => (rhs i : ℚ)) x) ((_root_.Matrix.isVertex_iff.mp hv).2)
  let B : Matrix (Fin n) (Fin n) ℤ := M.submatrix r id
  have hBdet_cast : ((B.det : ℤ) : ℚ) = (MQ.submatrix r id).det :=
    (Int.castRingHom ℚ).map_det B
  have hBdet_ne : B.det ≠ 0 := fun h0 => hdetQ (by rw [← hBdet_cast, h0, Int.cast_zero])
  obtain ⟨s, hs⟩ := (_root_.Matrix.isTotallyUnimodular_iff M).mp hM n r id
  have hs' : (s : ℤ) = B.det := hs
  have hB_sq : B.det * B.det = 1 := by
    cases s <;> simp [← hs'] at hBdet_ne ⊢
  have hBx : (B.map (Int.castRingHom ℚ)).mulVec x =
      fun k => (Int.castRingHom ℚ) ((rhs ∘ r) k) :=
    funext fun k => _root_.Matrix.mem_tightRows.mp (hrT k)
  have hcramer := _root_.Matrix.map_cramer_eq_det_smul (Int.castRingHom ℚ) hBx
  intro j
  refine ⟨B.det * B.cramer (rhs ∘ r) j, ?_⟩
  have hj : (B.cramer (rhs ∘ r) j : ℚ) = (B.det : ℚ) * x j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hcramer j
  calc x j = ((B.det * B.det : ℤ) : ℚ) * x j := by rw [hB_sq, Int.cast_one, one_mul]
    _ = (B.det : ℚ) * ((B.det : ℚ) * x j) := by
      push_cast
      ring
    _ = ((B.det * B.cramer (rhs ∘ r) j : ℤ) : ℚ) := by rw [← hj, Int.cast_mul]

private abbrev BoxRowIdx (m n : ℕ) : Type := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

private def boxSysMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (BoxRowIdx m n) (Fin n) ℤ :=
  Matrix.fromRows (Matrix.fromRows A (-A)) (Matrix.fromRows 1 (-1))

private def boxSysRhs {m n : ℕ} (l u : Fin n → ℤ) (c d : Fin m → ℤ) :
    BoxRowIdx m n → ℤ :=
  Sum.elim (Sum.elim d (-c)) (Sum.elim u (-l))

private theorem boxSysMat_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) : _root_.Matrix.IsTotallyUnimodular (boxSysMat A) := by
  have hAm := (isTotallyUnimodular_iff_ordered_and_mathlib A).2.2.1.mp hTU
  have hAA : _root_.Matrix.IsTotallyUnimodular (Matrix.fromRows A A) := by
    have heq : Matrix.fromRows A A = A.submatrix (Sum.elim id id) id := by
      ext (i | i) j <;> rfl
    exact heq ▸ hAm.submatrix _ _
  let eRow : BoxRowIdx m n ≃ (((Fin m ⊕ Fin m) ⊕ Fin n) ⊕ Fin n) :=
    (Equiv.sumAssoc (Fin m ⊕ Fin m) (Fin n) (Fin n)).symm
  let M₀ := (Matrix.fromRows (Matrix.fromRows (Matrix.fromRows A A) 1) 1).submatrix eRow id
  have hM₀ : _root_.Matrix.IsTotallyUnimodular M₀ := hAA.fromRows_one.fromRows_one.submatrix eRow id
  let sgn : BoxRowIdx m n → SignType :=
    Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (Sum.elim (fun _ => 1) (fun _ => -1))
  have hbox_eq : boxSysMat A = fun r j => (sgn r : ℤ) * M₀ r j := by
    ext ((i | i) | (j₁ | j₁)) j <;>
      simp [boxSysMat, M₀, eRow, sgn]
  rw [hbox_eq]
  intro k r c hr hc
  have hsub : Matrix.submatrix (fun r₀ j => (sgn r₀ : ℤ) * M₀ r₀ j) r c =
      Matrix.of fun a b : Fin k => (sgn (r a) : ℤ) * (M₀.submatrix r c) a b := rfl
  rw [hsub, Matrix.det_mul_column]
  obtain ⟨s, hs⟩ := hM₀ k r c hr hc
  refine ⟨(∏ a : Fin k, sgn (r a)) * s, ?_⟩
  rw [SignType.coe_mul, hs]
  congr 1
  exact map_prod (SignType.castHom : SignType →*₀ ℤ) (fun a => sgn (r a)) Finset.univ

private theorem boxSys_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) :
    ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x ≤ (fun i => (boxSysRhs l u c d i : ℚ)) ↔
      inRatBoxPolyhedron A l u c d x := by
  have hmap : (boxSysMat A).map (Int.cast : ℤ → ℚ) =
      Matrix.fromRows (Matrix.fromRows (A.map (Int.cast : ℤ → ℚ)) (-(A.map (Int.cast : ℤ → ℚ))))
        (Matrix.fromRows 1 (-1)) := by
    ext ((i | i) | (j | j)) j' <;> simp [boxSysMat, Matrix.one_apply]
  have hrhs : (fun i => (boxSysRhs l u c d i : ℚ)) =
      Sum.elim (Sum.elim (fun i => (d i : ℚ)) (-(fun i => (c i : ℚ))))
        (Sum.elim (fun j => (u j : ℚ)) (-(fun j => (l j : ℚ)))) := by
    ext ((i | i) | (j | j)) <;> simp [boxSysRhs]
  rw [hmap, hrhs, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec,
    Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    Sum.elim_le_elim_iff, Sum.elim_le_elim_iff, Sum.elim_le_elim_iff,
    neg_le_neg_iff, neg_le_neg_iff]
  simp only [Pi.le_def, inRatBoxPolyhedron, and_comm, forall_and]

private theorem mulVec_submatrix_of_off_range {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin k → Fin m) {c : Fin k → Fin n} (hc : Function.Injective c) {q : Fin n → ℚ}
    (hq : ∀ j, j ∉ Set.range c → q j = 0) (a : Fin k) :
    (A.map (Int.cast : ℤ → ℚ)).mulVec q (r a) =
      ((A.submatrix r c).map (Int.cast : ℤ → ℚ)).mulVec (q ∘ c) a := by
  have hq_ext : q = Function.extend c (q ∘ c) 0 := funext fun j => by
    by_cases hj : j ∈ Set.range c
    · obtain ⟨t, rfl⟩ := hj
      exact (hc.extend_apply (q ∘ c) 0 t).symm
    · rw [hq j hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply]
  conv_lhs => rw [hq_ext, Matrix.mulVec_extend_zero hc]
  rfl

private theorem inv_col_integral_of_std_poly_extreme {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hext_int : ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x)
    {r : Fin k → Fin m} {c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c)
    (hMQ_unit : IsUnit ((A.submatrix r c).map (Int.cast : ℤ → ℚ)).det) (s₀ : Fin k) :
    ∀ t₀ : Fin k, ∃ z : ℤ, ((A.submatrix r c).map (Int.cast : ℤ → ℚ))⁻¹ t₀ s₀ = (z : ℚ) := by
  let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  let MQ : Matrix (Fin k) (Fin k) ℚ := M.map (Int.cast : ℤ → ℚ)
  let v : Fin k → ℚ := fun t => MQ⁻¹ t s₀
  let w : Fin k → ℤ := fun t => max 0 ⌈-v t⌉
  let u : Fin k → ℚ := fun t => (w t : ℚ) + v t
  let bI : Fin k → ℤ := fun a => M.mulVec w a + if a = s₀ then 1 else 0
  have hMu (a : Fin k) : MQ.mulVec u a = (bI a : ℚ) := by
    have hMv : MQ.mulVec v = Pi.single s₀ 1 := by
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MQ hMQ_unit, Matrix.one_mulVec] using
        congrArg MQ.mulVec (show v = MQ⁻¹.mulVec (Pi.single s₀ 1) from funext fun _ => by simp [v])
    have hMw : MQ.mulVec (fun t => (w t : ℚ)) a = (M.mulVec w a : ℚ) :=
      ((Int.castRingHom ℚ).map_mulVec M w a).symm
    change MQ.mulVec ((fun t => (w t : ℚ)) + v) a = (bI a : ℚ)
    rw [Matrix.mulVec_add, Pi.add_apply, hMw, hMv]
    simp [bI, Pi.single_apply, eq_comm]
  let x : Fin n → ℚ := Function.extend c u 0
  have hx_c (t : Fin k) : x (c t) = u t := hc.extend_apply u 0 t
  have hx_off (j : Fin n) (hj : j ∉ Set.range c) : x j = 0 := Function.extend_apply' _ _ _ hj
  let b : Fin m → ℤ := Function.extend r bI fun i => ⌈(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌉
  have hbr (a : Fin k) : b (r a) = bI a := hr.extend_apply bI _ a
  have hx_ext : IsPolyhedronExtremePt A b x := by
    refine ⟨⟨fun j => if hj : j ∈ Set.range c then
        hj.elim fun t ht => ht ▸ (hx_c t).symm ▸
          by linarith [Int.le_ceil (-v t), Int.cast_le (R := ℚ).mpr (le_max_right 0 ⌈-v t⌉)]
      else (hx_off j hj).ge, fun i => ?_⟩, fun y z hy hz hmid => ?_⟩
    · by_cases hi : i ∈ Set.range r
      · obtain ⟨a, rfl⟩ := hi
        rw [hbr a, mulVec_submatrix_of_off_range _ r hc hx_off a, show x ∘ c = u from funext hx_c]
        exact (hMu a).le
      · exact (show b i = ⌈(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌉ from
          Function.extend_apply' _ _ _ hi) ▸ Int.le_ceil _
    · have hoff (j : Fin n) (hj : j ∉ Set.range c) : y j = 0 ∧ z j = 0 :=
        ⟨by linarith [hy.1 j, hz.1 j, hx_off j hj, hmid j],
         by linarith [hy.1 j, hz.1 j, hx_off j hj, hmid j]⟩
      have hmid_vec : MQ.mulVec u = (1 / 2 : ℚ) • (MQ.mulVec (y ∘ c) + MQ.mulVec (z ∘ c)) := by
        rw [← Matrix.mulVec_add, ← Matrix.mulVec_smul]
        exact congrArg MQ.mulVec (funext fun t => by simpa [hx_c t] using hmid (c t))
      have hle {q : Fin n → ℚ} (hq : ∀ j, j ∉ Set.range c → q j = 0) (hqf : inRatPolyhedron A b q)
          (a : Fin k) : MQ.mulVec (q ∘ c) a ≤ MQ.mulVec u a := by
        simpa only [hbr a, ← hMu a, mulVec_submatrix_of_off_range _ r hc hq a] using hqf.2 (r a)
      have hMy_eq : MQ.mulVec (y ∘ c) = MQ.mulVec u := funext fun a => by
        linarith [hle (fun j hj => (hoff j hj).1) hy a, hle (fun j hj => (hoff j hj).2) hz a,
          show MQ.mulVec u a = (1 / 2 : ℚ) * (MQ.mulVec (y ∘ c) a + MQ.mulVec (z ∘ c) a) from
            congrFun hmid_vec a]
      have hyc_eq : y ∘ c = u := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MQ hMQ_unit] using
          congrArg MQ⁻¹.mulVec hMy_eq
      have hy_eq : y = x := funext fun j =>
        if hj : j ∈ Set.range c then
          hj.elim fun t ht => ht ▸ (congrFun hyc_eq t).trans (hx_c t).symm
        else (hoff j hj).1.trans (hx_off j hj).symm
      exact ⟨hy_eq, funext fun j => by linarith [hmid j, congrFun hy_eq j]⟩
  intro t₀
  obtain ⟨z₀, hz₀⟩ := hext_int b x hx_ext (c t₀)
  exact ⟨z₀ - w t₀, by
    have hu₀ : (w t₀ : ℚ) + MQ⁻¹ t₀ s₀ = (z₀ : ℚ) := by simpa [hx_c t₀, u, v] using hz₀
    rw [Int.cast_sub]
    linarith⟩

private theorem std_poly_extreme_to_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hext_int : ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x) :
    IsTotallyUnimodular A := by
  intro k r c hr hc
  let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  by_cases hdet0 : M.det = 0
  · rw [hdet0]
    exact Or.inr (Or.inl rfl)
  let MQ : Matrix (Fin k) (Fin k) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hMQ_det : MQ.det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
  have hMQ_unit : IsUnit MQ.det :=
    isUnit_iff_ne_zero.mpr (hMQ_det ▸ Int.cast_ne_zero.mpr hdet0)
  have hinv_int : ∀ t s : Fin k, ∃ z : ℤ, MQ⁻¹ t s = (z : ℚ) :=
    fun t s => inv_col_integral_of_std_poly_extreme A hext_int hr hc hMQ_unit s t
  choose N₀ hN using hinv_int
  let N : Matrix (Fin k) (Fin k) ℤ := Matrix.of N₀
  have hMN_Q : (M * N).map (Int.cast : ℤ → ℚ) = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    have hmul : (M * N).map (Int.cast : ℤ → ℚ) = MQ * N.map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun i j => by simp [MQ, Matrix.mul_apply]
    have hN_eq : N.map (Int.cast : ℤ → ℚ) = MQ⁻¹ := Matrix.ext fun t s => (hN t s).symm
    rw [hmul, hN_eq, Matrix.mul_nonsing_inv MQ hMQ_unit]
  have hMN_Z : M * N = 1 := Matrix.ext fun a b => Int.cast_injective (α := ℚ) (by
    simpa [Matrix.one_apply] using congrArg (fun X => X a b) hMN_Q)
  have hdet_mul : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN_Z, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul with h1 | hm1
  · exact Or.inr (Or.inr h1)
  · exact Or.inl hm1

/-- A. J. Hoffman and J. B. Kruskal's (1956) and A. F. Veinott and G. B. Dantzig's (1968) integral
polyhedra theorem (`iff`) over `ℚ`: total unimodularity of `A` is equivalent to integrality of all
extreme points of `{x ≥ 0 | A x ≤ b}` for all `b : Fin m → ℤ`, equivalent to integrality of all
extreme points of `{x | l ≤ x ≤ u ∧ c ≤ A x ≤ d}` for all `l, u, c, d`, and implies integer
feasibility whenever a bounded rational box polyhedron is nonempty. -/
theorem hoffman_kruskal_integral_polyhedra_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔
      ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x) ∧
    (IsTotallyUnimodular A ↔
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x) ∧
    (IsTotallyUnimodular A →
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ),
        (∃ x : Fin n → ℚ, inRatBoxPolyhedron A l u c d x) →
        ∃ z : Fin n → ℤ, inRatBoxPolyhedron A l u c d (fun j => (z j : ℚ))) := by
  have hbox_fwd : IsTotallyUnimodular A →
      ∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x := by
    intro hTU l u c d x hext
    have hv := Cslib.ForMathlib.Matrix.isVertex_of_midpoint_extreme
      ((boxSys_le_iff A l u c d x).mpr hext.1)
      fun y z hy hz hmid => (hext.2 y z ((boxSys_le_iff A l u c d y).mp hy)
        ((boxSys_le_iff A l u c d z).mp hz) fun j => (congrFun hmid j).symm).1
    exact isVertex_integral_of_tu (boxSysMat_tu hTU) hv
  have hstd_of_box :
      (∀ (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ),
        IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x) →
      ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x := by
    intro hbox b x hext
    let l : Fin n → ℤ := fun _ => 0
    let u : Fin n → ℤ := fun j => ⌈x j⌉
    let c : Fin m → ℤ := fun i => ⌊(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌋
    refine hbox l u c b x ⟨⟨fun j => ⟨by simpa [l] using hext.1.1 j, Int.le_ceil (x j)⟩,
      fun i => ⟨Int.floor_le _, hext.1.2 i⟩⟩, fun y z hy hz hmid => hext.2 y z
      ⟨fun j => by simpa [l] using (hy.1 j).1, fun i => (hy.2 i).2⟩
      ⟨fun j => by simpa [l] using (hz.1 j).1, fun i => (hz.2 i).2⟩ hmid⟩
  refine ⟨⟨fun hTU => hstd_of_box (hbox_fwd hTU), std_poly_extreme_to_tu A⟩,
    ⟨hbox_fwd, fun hbox => std_poly_extreme_to_tu A (hstd_of_box hbox)⟩, ?_⟩
  intro hTU l u c d ⟨x₀, hx₀⟩
  obtain ⟨x_ext, hv⟩ := Cslib.ForMathlib.Matrix.exists_isVertex_of_mulVec_eq_zero
    (A := (boxSysMat A).map (Int.cast : ℤ → ℚ)) (b := fun i => (boxSysRhs l u c d i : ℚ))
    (fun v hv => funext fun j => by
      simpa [boxSysMat, Matrix.mulVec, dotProduct, Matrix.one_apply] using
        congrFun hv (.inr (.inl j)))
    ((boxSys_le_iff A l u c d x₀).mpr hx₀)
  choose z hz using isVertex_integral_of_tu (boxSysMat_tu hTU) hv
  refine ⟨z, ?_⟩
  simp_rw [← hz]
  exact (boxSys_le_iff A l u c d x_ext).mp hv.mulVec_le

end Cslib.Matrix.TotalUnimodularity
