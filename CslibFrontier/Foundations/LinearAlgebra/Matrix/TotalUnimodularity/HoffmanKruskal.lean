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
  have hrank : MT.rank = n := by
    rw [← Matrix.finrank_range_mulVecLin, (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp <|
      LinearMap.ker_eq_bot'.mpr fun d hd =>
        htriv d fun i hi => congrFun hd ⟨i, hi⟩)).symm.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨r', c', _, hc', hdet⟩ := MT.exists_submatrix_det_ne_zero
  let e := (finCongr hrank).symm
  let σ := Equiv.ofBijective (c' ∘ e) (Finite.injective_iff_bijective.mp (hc'.comp e.injective))
  refine ⟨fun k => (r' (e k)).val, fun k => (r' (e k)).property,
    fun h0 => hdet <| abs_eq_zero.mp ?_⟩
  have h1 := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin n)) σ
    (M.submatrix (fun k => (r' (e k)).val) id)
  rwa [show (M.submatrix (fun k => (r' (e k)).val) id).submatrix (Equiv.refl (Fin n)) σ =
      (MT.submatrix r' c').submatrix e e from Matrix.ext fun _ _ => rfl,
    Matrix.det_submatrix_equiv_self, h0, abs_zero] at h1

private theorem isVertex_integral_of_tu {κ : Type*} [Fintype κ] {n : ℕ}
    {M : Matrix κ (Fin n) ℤ} (hM : _root_.Matrix.IsTotallyUnimodular M)
    {rhs : κ → ℤ} {x : Fin n → ℚ}
    (hv : _root_.Matrix.IsVertex (M.map (Int.cast : ℤ → ℚ)) (fun i => (rhs i : ℚ)) x) :
    IsIntegralVec x := by
  obtain ⟨r, hrT, hdetQ⟩ := exists_nonsing_tight_submatrix (M.map (Int.cast : ℤ → ℚ))
    (_root_.Matrix.tightRows _ _ x) (_root_.Matrix.isVertex_iff.mp hv).2
  let B := M.submatrix r id
  obtain ⟨s, hs⟩ := (_root_.Matrix.isTotallyUnimodular_iff M).mp hM n r id
  have hB_sq : B.det * B.det = 1 := by
    have : B.det ≠ 0 := fun h0 => hdetQ <| ((Int.castRingHom ℚ).map_det B).symm.trans (by simp [h0])
    cases s <;> simp [B, ← hs] at this ⊢
  have hcramer := congrFun <| _root_.Matrix.map_cramer_eq_det_smul (Int.castRingHom ℚ)
    (A := B) (b := rhs ∘ r) (y := x) (funext fun k => _root_.Matrix.mem_tightRows.mp (hrT k))
  exact fun j => ⟨B.det * B.cramer (rhs ∘ r) j, by
    rw [Int.cast_mul, (by simpa using hcramer j : (B.cramer (rhs ∘ r) j : ℚ) = (B.det : ℚ) * x j),
      ← mul_assoc, ← Int.cast_mul, hB_sq, Int.cast_one, one_mul]⟩

private abbrev BoxRowIdx (m n : ℕ) : Type := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

private def boxSysMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (BoxRowIdx m n) (Fin n) ℤ :=
  Matrix.fromRows (Matrix.fromRows A (-A)) (Matrix.fromRows 1 (-1))

private def boxSysRhs {m n : ℕ} (l u : Fin n → ℤ) (c d : Fin m → ℤ) :
    BoxRowIdx m n → ℤ :=
  Sum.elim (Sum.elim d (-c)) (Sum.elim u (-l))

private theorem boxSysMat_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) : _root_.Matrix.IsTotallyUnimodular (boxSysMat A) := by
  let M₀ := (((A.submatrix (Sum.elim id id) id).fromRows 1).fromRows 1).submatrix
    (Equiv.sumAssoc (Fin m ⊕ Fin m) (Fin n) (Fin n)).symm id
  let sgn : BoxRowIdx m n → SignType :=
    Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (Sum.elim (fun _ => 1) (fun _ => -1))
  intro k r c hr hc
  obtain ⟨s, hs⟩ := ((((isTotallyUnimodular_iff_ordered_and_mathlib A).2.2.1.mp hTU).submatrix
    (Sum.elim id id) id).fromRows_one.fromRows_one.submatrix _ id) k r c hr hc
  refine ⟨(∏ a : Fin k, sgn (r a)) * s, ?_⟩
  rw [show (boxSysMat A).submatrix r c =
      Matrix.of fun a b => (sgn (r a) : ℤ) * (M₀.submatrix r c) a b from Matrix.ext fun a b => by
        rcases h : r a with (i | i) | (j | j) <;> simp [h, boxSysMat, M₀, sgn],
    Matrix.det_mul_column, SignType.coe_mul, hs]
  exact congrArg (· * _) (map_prod (SignType.castHom : SignType →*₀ ℤ) (fun a => sgn (r a)) _)

private theorem boxSys_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (l u : Fin n → ℤ) (c d : Fin m → ℤ) (x : Fin n → ℚ) :
    ((boxSysMat A).map (Int.cast : ℤ → ℚ)).mulVec x ≤ (fun i => (boxSysRhs l u c d i : ℚ)) ↔
      inRatBoxPolyhedron A l u c d x := by
  simp only [Pi.le_def, inRatBoxPolyhedron, Sum.forall, boxSysMat, boxSysRhs, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.neg_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Int.cast_ite, Int.cast_one, Int.cast_zero, neg_le_neg_iff,
    forall_and, and_comm]

private theorem mulVec_submatrix_of_off_range {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin k → Fin m) {c : Fin k → Fin n} (hc : Function.Injective c) {q : Fin n → ℚ}
    (hq : ∀ j, j ∉ Set.range c → q j = 0) (a : Fin k) :
    (A.map (Int.cast : ℤ → ℚ)).mulVec q (r a) =
      ((A.submatrix r c).map (Int.cast : ℤ → ℚ)).mulVec (q ∘ c) a := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c))
    fun j _ hj => by simp [hq j (by simpa using hj)], Finset.sum_image fun _ _ _ _ h => hc h]
  rfl

private theorem inv_col_integral_of_std_poly_extreme {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hext_int : ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x)
    {r : Fin k → Fin m} {c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c)
    (hMQ_unit : IsUnit ((A.submatrix r c).map (Int.cast : ℤ → ℚ)).det) (s₀ : Fin k) :
    ∀ t₀ : Fin k, ∃ z : ℤ, ((A.submatrix r c).map (Int.cast : ℤ → ℚ))⁻¹ t₀ s₀ = (z : ℚ) := by
  let M := A.submatrix r c
  let MQ := M.map (Int.cast : ℤ → ℚ)
  let w : Fin k → ℤ := fun t => ⌈-MQ⁻¹ t s₀⌉
  let u : Fin k → ℚ := fun t => (w t : ℚ) + MQ⁻¹ t s₀
  let x : Fin n → ℚ := Function.extend c u 0
  have hx_c (t) : x (c t) = u t := hc.extend_apply u 0 t
  have hx_off (j) (hj : j ∉ Set.range c) : x j = 0 := Function.extend_apply' _ _ _ hj
  let b : Fin m → ℤ := Function.extend r (fun a => M.mulVec w a + if a = s₀ then 1 else 0)
    fun i => ⌈(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌉
  have hMu (a : Fin k) : MQ.mulVec u a = (b (r a) : ℚ) := by
    rw [show b (r a) = M.mulVec w a + if a = s₀ then 1 else 0 from hr.extend_apply _ _ a,
      show u = (fun t => (w t : ℚ)) + fun t => MQ⁻¹ t s₀ from rfl,
      Matrix.mulVec_add, Pi.add_apply, show MQ.mulVec (fun t => (w t : ℚ)) a = (M.mulVec w a : ℚ)
        from ((Int.castRingHom ℚ).map_mulVec M w a).symm,
      show MQ.mulVec (fun t => MQ⁻¹ t s₀) a = (MQ * MQ⁻¹) a s₀ from rfl,
      Matrix.mul_nonsing_inv MQ hMQ_unit]
    simp [Matrix.one_apply]
  have hx_ext : IsPolyhedronExtremePt A b x := by
    refine ⟨⟨fun j => (em (j ∈ Set.range c)).elim
          (fun ⟨t, ht⟩ => ht ▸ (hx_c t).symm ▸ by grind [Int.le_ceil (-MQ⁻¹ t s₀)])
          fun hj => (hx_off j hj).ge,
        fun i => (em (i ∈ Set.range r)).elim (fun ⟨a, ha⟩ => ha ▸ by
            simpa only [mulVec_submatrix_of_off_range _ r hc hx_off a,
              show x ∘ c = u from funext hx_c] using (hMu a).le)
          fun hi => (show b i = _ from Function.extend_apply' _ _ _ hi) ▸ Int.le_ceil _⟩,
      fun y z hy hz hmid => ?_⟩
    have hoff (j) (hj : j ∉ Set.range c) : y j = 0 ∧ z j = 0 := by
      grind [hy.1 j, hz.1 j, hx_off j hj, hmid j]
    have hle {q} (hq : ∀ j ∉ Set.range c, q j = 0) (hqf : inRatPolyhedron A b q) (a) :
        MQ.mulVec (q ∘ c) a ≤ MQ.mulVec u a := by
      simpa only [← hMu a, mulVec_submatrix_of_off_range _ r hc hq a] using hqf.2 (r a)
    have hyc : y ∘ c = u := by
      have hMy : MQ.mulVec (y ∘ c) = MQ.mulVec u := funext fun a => by
        have hm : MQ.mulVec u a =
            (1 / 2 : ℚ) * MQ.mulVec (y ∘ c) a + (1 / 2 : ℚ) * MQ.mulVec (z ∘ c) a := by
          simpa [Matrix.mulVec_smul, Matrix.mulVec_add] using congrArg (fun f => MQ.mulVec f a)
            (funext fun t => by simpa [hx_c t] using hmid (c t) : u = (1 / 2 : ℚ) • (y ∘ c + z ∘ c))
        grind [hle (fun j hj => (hoff j hj).1) hy a, hle (fun j hj => (hoff j hj).2) hz a]
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MQ hMQ_unit] using
        congrArg MQ⁻¹.mulVec hMy
    have hy_eq : y = x := funext fun j => (em (j ∈ Set.range c)).elim
      (fun ⟨t, ht⟩ => ht ▸ (congrFun hyc t).trans (hx_c t).symm)
      fun hj => (hoff j hj).1.trans (hx_off j hj).symm
    exact ⟨hy_eq, funext fun j => by grind [hmid j, congrFun hy_eq j]⟩
  intro t₀
  obtain ⟨z₀, hz₀⟩ := hext_int b x hx_ext (c t₀)
  exact ⟨z₀ - w t₀, by
    grind [show (w t₀ : ℚ) + MQ⁻¹ t₀ s₀ = z₀ by simpa [hx_c t₀, u] using hz₀, Int.cast_sub]⟩

private theorem std_poly_extreme_to_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hext_int : ∀ (b : Fin m → ℤ) (x : Fin n → ℚ), IsPolyhedronExtremePt A b x → IsIntegralVec x) :
    IsTotallyUnimodular A := fun k r c hr hc => by
  let M := A.submatrix r c
  by_cases hdet0 : M.det = 0
  · exact hdet0 ▸ Or.inr (Or.inl rfl)
  let MQ := M.map (Int.cast : ℤ → ℚ)
  have hMQ_unit : IsUnit MQ.det := isUnit_iff_ne_zero.mpr <|
    ((Int.castRingHom ℚ).map_det M).symm ▸ Int.cast_ne_zero.mpr hdet0
  choose N₀ hN using fun t s => inv_col_integral_of_std_poly_extreme A hext_int hr hc hMQ_unit s t
  have hdet1 : M.det * (Matrix.of N₀).det = 1 := Int.cast_injective (α := ℚ) <| by
    have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv MQ hMQ_unit)
    rw [Matrix.det_mul, ← show (Matrix.of N₀).map (Int.cast : ℤ → ℚ) = MQ⁻¹ from
      Matrix.ext fun t s => (hN t s).symm, Matrix.det_one] at h1
    rw [Int.cast_mul, Int.cast_one, show (M.det : ℚ) = MQ.det from (Int.castRingHom ℚ).map_det M,
      show ((Matrix.of N₀).det : ℚ) = ((Matrix.of N₀).map (Int.cast : ℤ → ℚ)).det from
        (Int.castRingHom ℚ).map_det _]
    exact h1
  grind [Int.eq_one_or_neg_one_of_mul_eq_one hdet1]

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
  have hbox_fwd (hTU : IsTotallyUnimodular A) (l u c d x)
      (hext : IsBoxPolyhedronExtremePt A l u c d x) :=
    isVertex_integral_of_tu (boxSysMat_tu hTU) <|
      Cslib.ForMathlib.Matrix.isVertex_of_midpoint_extreme
      ((boxSys_le_iff A l u c d x).mpr hext.1) fun y z hy hz hmid => (hext.2 y z
        ((boxSys_le_iff A l u c d y).mp hy) ((boxSys_le_iff A l u c d z).mp hz)
        fun j => (congrFun hmid j).symm).1
  have hstd_of_box (hbox : ∀ l u c d x, IsBoxPolyhedronExtremePt A l u c d x → IsIntegralVec x)
      (b x) (hext : IsPolyhedronExtremePt A b x) :=
    hbox 0 (fun j => ⌈x j⌉) (fun i => ⌊(A.map (Int.cast : ℤ → ℚ)).mulVec x i⌋) b x
      ⟨⟨fun j => ⟨by simpa using hext.1.1 j, Int.le_ceil _⟩, fun i => ⟨Int.floor_le _, hext.1.2 i⟩⟩,
        fun y z hy hz hmid => hext.2 y z ⟨fun j => by simpa using (hy.1 j).1, fun i => (hy.2 i).2⟩
          ⟨fun j => by simpa using (hz.1 j).1, fun i => (hz.2 i).2⟩ hmid⟩
  refine ⟨⟨fun hTU => hstd_of_box (hbox_fwd hTU), std_poly_extreme_to_tu A⟩,
    ⟨hbox_fwd, fun hbox => std_poly_extreme_to_tu A (hstd_of_box hbox)⟩,
    fun hTU l u c d ⟨x₀, hx₀⟩ => ?_⟩
  obtain ⟨x_ext, hv⟩ := Cslib.ForMathlib.Matrix.exists_isVertex_of_mulVec_eq_zero
    (fun v hv => funext fun j => by
      simpa [boxSysMat, Matrix.mulVec, dotProduct, Matrix.one_apply] using
        congrFun hv (.inr (.inl j)))
    ((boxSys_le_iff A l u c d x₀).mpr hx₀)
  choose z hz using isVertex_integral_of_tu (boxSysMat_tu hTU) hv
  exact ⟨z, by simpa only [← hz] using (boxSys_le_iff A l u c d x_ext).mp hv.mulVec_le⟩

end Cslib.Matrix.TotalUnimodularity
