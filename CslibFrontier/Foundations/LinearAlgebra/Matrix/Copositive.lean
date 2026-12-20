/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Copositive.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Rat.ClearDenom
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Tactic.SumRing
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Copositive Matrices and Polynomial-Size Integer Witnesses

A symmetric integer or rational matrix `M` is *copositive* if `x ⬝ᵥ M *ᵥ x ≥ 0` for all
entrywise nonnegative vectors `x`. By minimizing the quadratic form `x ⬝ᵥ M *ᵥ x` over the
compact standard simplex (`Convexity.StdSimplex`), KKT stationarity forces `M *ᵥ x*` to be
constant and strictly negative on the support of any negative minimizer `x*`. Applying
`Matrix.exists_int_nonneg_mulVec_eq` to the principal submatrix on that support produces a
nonnegative integer vector `p` with `p ⬝ᵥ M *ᵥ p < 0` whose entries are singly exponentially
bounded in the dimension and entry bit-length, hence of polynomial bit-length.

As a consequence, copositivity over `ℝ`, `ℚ`, and `ℕ` coincides for symmetric rational matrices.
[MurtyKabadi1987] is cited at paper level from bibliographic metadata only without inspecting
the published text; the KKT + `Matrix.exists_int_nonneg_mulVec_eq` proof and the explicit witness
bound `Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V`
are original to this library.

## Main definitions

- `Matrix.IsCopositive`: entrywise nonnegative vectors have nonnegative quadratic form.

## Main results

- `Matrix.dotProduct_add_smul_symm`: expansion of `x ⬝ᵥ M *ᵥ x` along `x + t • d` for
  symmetric matrices.
- `Matrix.dotProduct_submatrix_equiv`, `Matrix.IsCopositive.submatrix_equiv_iff`: quadratic
  form and copositivity invariance under simultaneous row-and-column equivalence reindexing.
- `Matrix.exists_nonneg_dotProduct_lt_zero_iff_stdSimplex`: non-copositivity is witnessed on
  `Convexity.StdSimplex`.
- `Matrix.dotProduct_scale_of_eq`, `Matrix.intCast_dotProduct_mulVec_nat`,
  `Rat.clearDenom_entry`: quadratic form scaling and rational denominator clearing.
- `Matrix.exists_nat_dotProduct_lt_zero_of_isSymm`: a non-copositive symmetric integer matrix has
  a bounded nonnegative integer certificate `p` with `p ⬝ᵥ M *ᵥ p < 0`.
- `Matrix.isCopositive_int_real_iff_nat`: copositivity over `ℝ` and `ℕ` coincide for symmetric
  integer matrices.
- `Matrix.exists_nat_dotProduct_lt_zero_of_rat`: rational version via a cleared common denominator.
- `Matrix.isCopositive_rat_iff_map_real`: copositivity over `ℚ` and `ℝ` coincide for symmetric
  rational matrices.
- `Matrix.isCopositive_rat_iff_nat`: copositivity over `ℚ` and `ℕ` coincide for symmetric
  rational matrices.

## References

- [MurtyKabadi1987] K. G. Murty and S. N. Kabadi, *Some NP-complete problems in quadratic and
  nonlinear programming*, Mathematical Programming 39(2), 1987, 117–129 (bibliographic metadata
  only; the published article text is uninspected, and no internal theorem numbers are claimed).
-/

public section

namespace Matrix

open Matrix

/-- A square matrix `M` over an ordered commutative semiring is *copositive* if `x ⬝ᵥ M *ᵥ x ≥ 0`
for every entrywise nonnegative vector `x`. -/
@[expose] def IsCopositive {V K : Type*} [Fintype V] [CommSemiring K] [PartialOrder K]
    (M : Matrix V V K) : Prop :=
  ∀ x : V → K, (∀ v, 0 ≤ x v) → 0 ≤ x ⬝ᵥ M *ᵥ x

/-- Expansion of the quadratic form of a symmetric matrix along `x + t • d`. -/
theorem dotProduct_add_smul_symm {V K : Type*} [Fintype V] [CommRing K]
    {M : Matrix V V K} (hSymm : M.IsSymm) (x d : V → K) (t : K) :
    (x + t • d) ⬝ᵥ (M *ᵥ (x + t • d)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * t * (d ⬝ᵥ (M *ᵥ x)) + t ^ 2 * (d ⬝ᵥ (M *ᵥ d)) := by
  rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    ← dotProduct_transpose_mulVec M d x, hSymm]
  ring

/-- Reindexing the quadratic form of a matrix along an equivalence `e : W ≃ V`. -/
theorem dotProduct_submatrix_equiv {V W K : Type*} [Fintype V] [Fintype W] [CommSemiring K]
    (M : Matrix V V K) (e : W ≃ V) (x : W → K) :
    x ⬝ᵥ (M.submatrix e e *ᵥ x) = (x ∘ e.symm) ⬝ᵥ (M *ᵥ (x ∘ e.symm)) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by
    rw [Equiv.symm_apply_apply]
    exact congrArg (x i * ·) (Fintype.sum_equiv e _ _ fun _ => by rw [Equiv.symm_apply_apply])

/-- Copositivity is invariant under simultaneous row-and-column reindexing by an equivalence. -/
theorem IsCopositive.submatrix_equiv_iff {V W K : Type*} [Fintype V] [Fintype W]
    [CommSemiring K] [PartialOrder K] (M : Matrix V V K) (e : W ≃ V) :
    (M.submatrix e e).IsCopositive ↔ M.IsCopositive := by
  refine ⟨fun hcop x hx => ?_, fun hcop x hx =>
    (dotProduct_submatrix_equiv M e x).symm ▸ hcop (x ∘ e.symm) fun v => hx (e.symm v)⟩
  simpa [dotProduct_submatrix_equiv, Function.comp_assoc] using hcop (x ∘ e) fun w => hx (e w)

/-- Non-copositivity over a linearly ordered field is witnessed on the standard simplex
`Convexity.StdSimplex K V`. -/
theorem exists_nonneg_dotProduct_lt_zero_iff_stdSimplex {V K : Type*} [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (M : Matrix V V K) :
    (∃ x : V → K, (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ (M *ᵥ x) < 0) ↔
      ∃ x : Convexity.StdSimplex K V,
        (x.weights : V → K) ⬝ᵥ (M *ᵥ (x.weights : V → K)) < 0 := by
  refine ⟨fun ⟨x, hx0, hlt⟩ => ?_, fun ⟨x, hlt⟩ => ⟨_, x.weights_nonneg, hlt⟩⟩
  have hsum_pos : 0 < ∑ v, x v := (Finset.sum_nonneg fun v _ => hx0 v).lt_of_ne fun h0 =>
    hlt.not_ge (by simp [dotProduct, (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hx0 w).1 h0.symm])
  refine ⟨Convexity.StdSimplex.ofFintype ((∑ v, x v)⁻¹ • x)
    (fun v => mul_nonneg (inv_nonneg.2 hsum_pos.le) (hx0 v))
    (by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']), ?_⟩
  change ((∑ v, x v)⁻¹ • x) ⬝ᵥ (M *ᵥ ((∑ v, x v)⁻¹ • x)) < 0
  simpa [mulVec_smul, dotProduct_smul, smul_dotProduct, ← mul_assoc] using
    mul_neg_of_pos_of_neg (mul_pos (inv_pos.2 hsum_pos) (inv_pos.2 hsum_pos)) hlt

/-- Scaling a quadratic form when `c * M₁ i j = M₂ i j` entrywise. -/
theorem dotProduct_scale_of_eq {V K : Type*} [Fintype V] [CommSemiring K]
    {c : K} {M₁ M₂ : Matrix V V K} (hM : ∀ i j, c * M₁ i j = M₂ i j) (x : V → K) :
    c * (x ⬝ᵥ (M₁ *ᵥ x)) = x ⬝ᵥ (M₂ *ᵥ x) := by
  sum_ring [dotProduct, mulVec, ← hM]

/-- Casting an integer quadratic form evaluated on a `ℕ`-vector to any ring `K`. -/
theorem intCast_dotProduct_mulVec_nat {V K : Type*} [Fintype V] [Ring K]
    (M : Matrix V V ℤ) (p : V → ℕ) :
    (((fun i => (p i : ℤ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℤ)) : ℤ) : K) =
      (fun i => (p i : K)) ⬝ᵥ (M.map (Int.cast : ℤ → K) *ᵥ fun i => (p i : K)) := by
  simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

private theorem kkt_stationarity_on_simplex {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hSymm : M.IsSymm) {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hmin : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → x ⬝ᵥ M *ᵥ x ≤ y ⬝ᵥ M *ᵥ y)
    {j : V} (hj : 0 < x j) :
    (M *ᵥ x) j = x ⬝ᵥ M *ᵥ x := by
  classical
  have hle {i j : V} (hj : 0 < x j) : (M *ᵥ x) j ≤ (M *ᵥ x) i := by
    by_contra hlt
    push Not at hlt
    let d : V → ℝ := Pi.single i 1 - Pi.single j 1
    set t : ℝ := min (x j) (((M *ᵥ x) j - (M *ᵥ x) i) / (|d ⬝ᵥ M *ᵥ d| + 1))
    have ht_pos : 0 < t := lt_min hj (div_pos (by linarith) (by positivity))
    have ht_le : t ≤ x j := min_le_left _ _
    have hmin_y := hmin (x + t • d) (fun k => by
        have := hx0 k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> subst_vars <;> linarith) (by
        simp [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1])
    rw [dotProduct_add_smul_symm hSymm x d t, show d ⬝ᵥ M *ᵥ x = (M *ᵥ x) i - (M *ᵥ x) j by
      simp [d, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]] at hmin_y
    have htc : t * (|d ⬝ᵥ M *ᵥ d| + 1) ≤ (M *ᵥ x) j - (M *ᵥ x) i :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have htc' : t * (d ⬝ᵥ M *ᵥ d) ≤ (M *ᵥ x) j - (M *ᵥ x) i := by
      nlinarith [le_abs_self (d ⬝ᵥ M *ᵥ d)]
    nlinarith
  have hterm (i) : x i * (M *ᵥ x) i = x i * (M *ᵥ x) j := by
    rcases (hx0 i).eq_or_lt with h0 | hi
    · simp [← h0]
    · rw [le_antisymm (hle hi) (hle hj)]
  simp only [dotProduct, hterm, ← Finset.sum_mul, hx1, one_mul]

/-- If a symmetric integer matrix `M` has a nonnegative real vector with negative quadratic form,
then it has a nonnegative integer vector `p` with `p ⬝ᵥ M *ᵥ p < 0` and entries bounded by
`Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V`, where
`B` bounds `|M i j|`. (The KKT + `Matrix.exists_int_nonneg_mulVec_eq` proof and this explicit
bound are this library's formulation, not verified against [MurtyKabadi1987].) -/
theorem exists_nat_dotProduct_lt_zero_of_isSymm {V : Type*} [Fintype V] {B : ℕ} {M : Matrix V V ℤ}
    (hSymm : M.IsSymm) (hB : ∀ i j, |M i j| ≤ (B : ℤ))
    (hnc : ¬ (M.map (Int.cast : ℤ → ℝ)).IsCopositive) :
    ∃ p : V → ℕ,
      (∀ v, p v ≤
          Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V) ∧
        (fun v => (p v : ℤ)) ⬝ᵥ (M *ᵥ fun v => (p v : ℤ)) < 0 := by
  classical
  obtain ⟨y₀, hy₀_neg⟩ :=
    (exists_nonneg_dotProduct_lt_zero_iff_stdSimplex (M.map (Int.cast : ℤ → ℝ))).1 (by
      simpa only [IsCopositive, not_forall, not_le, exists_prop] using hnc)
  set MR : Matrix V V ℝ := M.map Int.cast
  have hw : Continuous fun y : Convexity.StdSimplex ℝ V => (y.weights : V → ℝ) :=
    continuous_pi (Convexity.StdSimplex.continuous_weights_apply ℝ)
  obtain ⟨xStd, _, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨y₀, Set.mem_univ _⟩
    (hw.dotProduct (continuous_const.matrix_mulVec hw)).continuousOn
  set lam : ℝ := (xStd.weights : V → ℝ) ⬝ᵥ (MR *ᵥ (xStd.weights : V → ℝ))
  have hlam_neg : lam < 0 := lt_of_le_of_lt (hxmin (Set.mem_univ y₀)) hy₀_neg
  let S : Finset V := xStd.weights.support
  obtain ⟨d, pS, hd_pos, hpS_nonneg, hAp, _, hpS_le⟩ := Matrix.exists_int_nonneg_mulVec_eq (K := ℝ)
    (A := M.submatrix Subtype.val Subtype.val) (b := fun _ : S => (-1 : ℤ)) (B := max B 1)
    (fun i j => (hB i.val j.val).trans (by exact_mod_cast le_max_left B 1)) (fun _ => by simp)
    (x := fun j => (-lam)⁻¹ * xStd.weights j.val)
    (fun j => mul_nonneg (inv_nonneg.2 (neg_pos.2 hlam_neg).le) (xStd.weights_nonneg j.val)) <| by
      ext i
      simp only [mulVec, dotProduct, map_apply, submatrix_apply, mul_left_comm _ (-lam)⁻¹,
        ← Finset.mul_sum, Int.cast_neg, Int.cast_one]
      rw [(Finset.sum_coe_sort S fun j => (M i.val j : ℝ) * xStd.weights j).trans
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
            simp [S, Finsupp.notMem_support_iff.1 hj]),
        show ∑ j, (M i.val j : ℝ) * xStd.weights j = lam from
          kkt_stationarity_on_simplex (hSymm.map _) xStd.weights_nonneg xStd.total_of_fintype
            (fun y hy0 hy1 => hxmin (Set.mem_univ (Convexity.StdSimplex.ofFintype y hy0 hy1)))
            ((xStd.weights_nonneg i.val).lt_of_ne' (Finsupp.mem_support_iff.1 i.property))]
      field_simp [hlam_neg.ne]
  let p : V → ℕ := fun i => if hi : i ∈ S then (pS ⟨i, hi⟩).toNat else 0
  refine ⟨p, fun i => ?_, ?_⟩
  · dsimp only [p]
    split_ifs with hi
    · have hcard : Fintype.card S ≤ Fintype.card V := by simpa using S.card_le_univ
      refine Int.toNat_le.2 ((hpS_le ⟨i, hi⟩).trans (Int.ofNat_le.2 ?_))
      gcongr
      omega
    · exact Nat.zero_le _
  · have hsum (f : V → ℤ) : ∑ j, (p j : ℤ) * f j = ∑ j : S, pS j * f j := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [p, hj],
        ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun j _ => by
        simp [p, j.property, Int.toNat_of_nonneg (hpS_nonneg j)]
    have hpos : 0 < ∑ i : S, pS i :=
      (Finset.sum_nonneg fun i _ => hpS_nonneg i).lt_of_ne fun h0 => by
        have hp0 : pS = 0 := funext fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpS_nonneg j).1 h0.symm i (Finset.mem_univ i)
        obtain ⟨i₀, hi₀⟩ : S.Nonempty :=
          Finsupp.support_nonempty_iff.2 fun h => by simp [lam, h] at hlam_neg
        rw [hp0, mulVec_zero] at hAp
        exact hd_pos.ne' (by simpa [smul_eq_mul] using (congrFun hAp ⟨i₀, hi₀⟩).symm)
    rw [show (fun i => (p i : ℤ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℤ)) =
        pS ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ pS) by
      simp only [dotProduct, mulVec, hsum, submatrix_apply, mul_comm (M _ _)], hAp]
    simpa [dotProduct, ← Finset.sum_mul] using mul_neg_of_pos_of_neg hpos (neg_lt_zero.2 hd_pos)

/-- For a symmetric integer matrix, copositivity over `ℝ` coincides with nonnegativity on all
nonnegative integer vectors. -/
theorem isCopositive_int_real_iff_nat {V : Type*} [Fintype V] {M : Matrix V V ℤ}
    (hSymm : M.IsSymm) :
    (M.map (Int.cast : ℤ → ℝ)).IsCopositive ↔
      ∀ p : V → ℕ, 0 ≤ (fun i => (p i : ℤ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℤ)) :=
  ⟨fun hcop p => (Int.cast_nonneg_iff (R := ℝ)).1 <|
      (intCast_dotProduct_mulVec_nat (K := ℝ) M p).symm ▸
      hcop (fun i => (p i : ℝ)) fun i => Nat.cast_nonneg (p i),
    fun hnat => by_contra fun hnc => by
      obtain ⟨p, _, hp_neg⟩ := exists_nat_dotProduct_lt_zero_of_isSymm hSymm
        (B := Finset.univ.sup fun q : V × V => (M q.1 q.2).natAbs)
        (fun i j => Int.natCast_natAbs _ ▸ Int.ofNat_le.2
          (Finset.le_sup (f := fun q : V × V => (M q.1 q.2).natAbs) (Finset.mem_univ (i, j)))) hnc
      exact (hnat p).not_gt hp_neg⟩

private theorem isCopositive_of_map_real {V : Type*} [Fintype V] {M : Matrix V V ℚ}
    (hcopR : (M.map (Rat.cast : ℚ → ℝ)).IsCopositive) : M.IsCopositive := fun x hx =>
  (Rat.cast_nonneg (K := ℝ)).1 (by
    simpa only [dotProduct, mulVec, map_apply, Rat.cast_sum, Rat.cast_mul] using
      hcopR (fun i => ((x i : ℚ) : ℝ)) fun i => Rat.cast_nonneg.2 (hx i))

private theorem exists_rat_clearDenom {V : Type*} [Finite V] (M : Matrix V V ℚ) :
    ∃ (d B : ℕ) (M_Z : Matrix V V ℤ),
      0 < d ∧ (∀ i j, (d : ℚ) * M i j = (M_Z i j : ℚ)) ∧ ∀ i j, |M_Z i j| ≤ (B : ℤ) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let d : ℕ := Finset.univ.prod fun p : V × V => (M p.1 p.2).den
  let M_Z : Matrix V V ℤ := Matrix.of fun i j => (M i j).num * ((d / (M i j).den : ℕ) : ℤ)
  refine ⟨d, Finset.univ.sup fun p : V × V => (M_Z p.1 p.2).natAbs, M_Z,
    Finset.prod_pos fun p _ => (M p.1 p.2).pos, fun i j => Rat.clearDenom_entry
      (Finset.dvd_prod_of_mem (fun p : V × V => (M p.1 p.2).den) (Finset.mem_univ (i, j))),
    fun i j => Int.natCast_natAbs _ ▸ Int.ofNat_le.2
      (Finset.le_sup (f := fun p : V × V => (M_Z p.1 p.2).natAbs) (Finset.mem_univ (i, j)))⟩

private theorem exists_nat_dotProduct_lt_zero_of_rat_real {V : Type*} [Fintype V] {d B : ℕ}
    {M : Matrix V V ℚ} {M_Z : Matrix V V ℤ}
    (hd : 0 < d) (hSymm : M.IsSymm) (hMZ : ∀ i j, (d : ℚ) * M i j = (M_Z i j : ℚ))
    (hB : ∀ i j, |M_Z i j| ≤ (B : ℤ)) (hnc : ¬ (M.map (Rat.cast : ℚ → ℝ)).IsCopositive) :
    ∃ p : V → ℕ,
      (∀ i, p i ≤
          Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V) ∧
        (fun i => (p i : ℚ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℚ)) < 0 := by
  obtain ⟨p, hp_le, hp_negZ⟩ := exists_nat_dotProduct_lt_zero_of_isSymm
    (Matrix.ext fun i j => Int.cast_injective (α := ℚ) <| by
      rw [transpose_apply, ← hMZ j i, ← hMZ i j, hSymm.apply i j]) hB fun hcopZ => hnc fun x hx =>
    (mul_nonneg_iff_of_pos_left (Nat.cast_pos.2 hd)).1 <|
      (dotProduct_scale_of_eq (c := (d : ℝ)) (fun i j => by
        simpa only [map_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
          congrArg (Rat.cast : ℚ → ℝ) (hMZ i j)) x).symm ▸ hcopZ x hx
  refine ⟨p, hp_le, lt_of_not_ge fun h => (mul_nonneg (Nat.cast_nonneg d) h).not_gt ?_⟩
  rw [dotProduct_scale_of_eq (M₂ := M_Z.map (Int.cast : ℤ → ℚ))
      (fun i j => by simpa only [map_apply] using hMZ i j),
    ← intCast_dotProduct_mulVec_nat (K := ℚ)]
  exact Int.cast_lt_zero.2 hp_negZ

/-- Given a symmetric rational matrix `M` and an integer scaling `(d : ℚ) * M = M_Z` with `0 < d`
and `|M_Z i j| ≤ B`, non-copositivity of `M` yields a nonnegative integer certificate `p` with
`p ⬝ᵥ M *ᵥ p < 0` and entries bounded by
`Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V`
(library proof and bound, not verified against [MurtyKabadi1987]). -/
theorem exists_nat_dotProduct_lt_zero_of_rat {V : Type*} [Fintype V] {d B : ℕ}
    {M : Matrix V V ℚ} {M_Z : Matrix V V ℤ}
    (hd : 0 < d) (hSymm : M.IsSymm) (hMZ : ∀ i j, (d : ℚ) * M i j = (M_Z i j : ℚ))
    (hB : ∀ i j, |M_Z i j| ≤ (B : ℤ)) (hnc : ¬ M.IsCopositive) :
    ∃ p : V → ℕ,
      (∀ i, p i ≤
          Nat.factorial (Fintype.card V) * (Fintype.card V * (max B 1) ^ 2 + 1) ^ Fintype.card V) ∧
        (fun i => (p i : ℚ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℚ)) < 0 :=
  exists_nat_dotProduct_lt_zero_of_rat_real hd hSymm hMZ hB fun hreal =>
    hnc (isCopositive_of_map_real hreal)

/-- For a symmetric rational matrix, copositivity over `ℚ` and over `ℝ` coincide. -/
theorem isCopositive_rat_iff_map_real {V : Type*} [Fintype V] {M : Matrix V V ℚ}
    (hSymm : M.IsSymm) :
    M.IsCopositive ↔ (M.map (Rat.cast : ℚ → ℝ)).IsCopositive :=
  ⟨fun hcop => by_contra fun hncR => by
    obtain ⟨d, B, M_Z, hd, hMZ, hB⟩ := exists_rat_clearDenom M
    obtain ⟨p, _, hp_neg⟩ := exists_nat_dotProduct_lt_zero_of_rat_real hd hSymm hMZ hB hncR
    exact (hcop (fun i => (p i : ℚ)) fun i => Nat.cast_nonneg (p i)).not_gt hp_neg,
    isCopositive_of_map_real⟩

/-- For a symmetric rational matrix, copositivity over `ℚ` coincides with nonnegativity on all
nonnegative integer vectors. -/
theorem isCopositive_rat_iff_nat {V : Type*} [Fintype V] {M : Matrix V V ℚ} (hSymm : M.IsSymm) :
    M.IsCopositive ↔ ∀ p : V → ℕ, 0 ≤ (fun i => (p i : ℚ)) ⬝ᵥ (M *ᵥ fun i => (p i : ℚ)) :=
  ⟨fun hcop p => hcop (fun i => (p i : ℚ)) fun i => Nat.cast_nonneg (p i),
    fun hnat => by_contra fun hnc => by
      obtain ⟨d, B, M_Z, hd, hMZ, hB⟩ := exists_rat_clearDenom M
      obtain ⟨p, _, hp_neg⟩ := exists_nat_dotProduct_lt_zero_of_rat hd hSymm hMZ hB hnc
      exact (hnat p).not_gt hp_neg⟩

end Matrix
