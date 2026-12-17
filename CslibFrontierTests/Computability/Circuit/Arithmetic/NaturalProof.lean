/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.NaturalProof
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Tests: algebraic natural proofs, border transfer, degree barriers, and rank methods

Concrete non-vacuous witnesses exercising every main theorem of
`CslibFrontier.Computability.Circuit.Arithmetic.NaturalProof`:

1. **Rank-method algebraic natural proof**: the `2 × 2` bilinear flattening map separates
   `X 0 * X 1 + X 2 * X 3` (rank `2`) from all rank-`1` bilinear forms over `ℚ`, yielding an
   explicit nonzero, degree-`≤ 2`, polynomial-size `minorPoly` distinguisher.
2. **Unconditional border-closure transfer (`VP` → `VPBar`)**: over `ℚ`, the degree-`2`
   coefficient distinguisher vanishes on all `ComputedWithin · 1` polynomials, hence vanishes on
   every `ApproximatedWithin · 1` polynomial (including a genuinely `ε`-dependent approximation of
   `C 3`) and rules out `ApproximatedWithin (X 0 * X 1) 1`.
3. **Unconditional degree barrier and finite-field Schwartz–Zippel largeness**: a degree-`2`
   distinguisher over `ℚ` fails to vanish on all `2`-sparse / `ComputedWithin · 13` polynomials;
   over `ZMod 5`, a degree-`1` distinguisher in `MonomialIndex 1 1` is nonzero on at least `20`
   of the `25` coefficient vectors (density at least `4 / 5`).
4. **Succinct hitting-set barrier**: the `3`-point set `{coeffVec 0, coeffVec 1, coeffVec (X 0)}`
   is a `{f | ComputedWithin f 1}`-succinct hitting set for all degree-`≤ 1` distinguishers in
   `MonomialIndex 1 1` over `ℚ`, ruling out any degree-`≤ 1` algebraic natural proof; and
   `HasVPSuccinctHittingSets (ZMod 2) id id` fails.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ArithmeticNaturalProof

open Cslib.Circuits.Arithmetic Finset MvPolynomial
open scoped LaurentSeries

/-! ### 1. Rank-method witness: `X 0 * X 1 + X 2 * X 3` vs. rank-1 bilinear forms -/

/-- Row variable indices `{0, 2}` inside `Fin 4`. -/
private def rowVar : Fin 2 → Fin 4 := ![0, 2]

/-- Column variable indices `{1, 3}` inside `Fin 4`. -/
private def colVar : Fin 2 → Fin 4 := ![1, 3]

/-- Exponent vector of `X (rowVar i) * X (colVar j)` in `Fin 4 →₀ ℕ`. -/
private noncomputable def bilinearExp (i j : Fin 2) : Fin 4 →₀ ℕ :=
  Finsupp.single (rowVar i) 1 + Finsupp.single (colVar j) 1

/-- The `2 × 2` bilinear flattening matrix linear map on `MvPolynomial (Fin 4) ℚ`. -/
private noncomputable def bilinearMat :
    MvPolynomial (Fin 4) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun f := Matrix.of fun i j => f.coeff (bilinearExp i j)
  map_add' f g := by
    ext i j
    simp [AddMonoidAlgebra.coeff_add]
  map_smul' c f := by
    ext i j
    simp

/-- Rank-1 bilinear forms in `{X 0, X 2} × {X 1, X 3}` over `ℚ`. -/
private def rankOneBilinear : Set (MvPolynomial (Fin 4) ℚ) :=
  {f | ∃ (u v : Fin 2 → ℚ),
    f = (∑ i : Fin 2, C (u i) * X (rowVar i)) * (∑ j : Fin 2, C (v j) * X (colVar j))}

private theorem bilinearExp_inj {i₁ j₁ i₂ j₂ : Fin 2}
    (h : bilinearExp i₁ j₁ = bilinearExp i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp only [and_self, true_and]
  all_goals
    exfalso
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    have h3 := DFunLike.congr_fun h 3
    simp [bilinearExp, rowVar, colVar] at h0 h1 h2 h3

private theorem bilinearExp_ne {i₁ j₁ i₂ j₂ : Fin 2} (h : (i₁, j₁) ≠ (i₂, j₂)) :
    bilinearExp i₁ j₁ ≠ bilinearExp i₂ j₂ := fun heq => by
  have ⟨hi, hj⟩ := bilinearExp_inj heq
  exact h (Prod.ext hi hj)

private theorem bilinearMat_rankOne (u v : Fin 2 → ℚ) :
    bilinearMat ((∑ i : Fin 2, C (u i) * X (rowVar i)) * (∑ j : Fin 2, C (v j) * X (colVar j))) =
      Matrix.vecMulVec u v := by
  classical
  ext i j
  have hexp : (∑ a : Fin 2, C (u a) * X (rowVar a)) * (∑ b : Fin 2, C (v b) * X (colVar b)) =
      ∑ a : Fin 2, ∑ b : Fin 2, MvPolynomial.monomial (bilinearExp a b) (u a * v b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show C (u a) * X (rowVar a) * (C (v b) * X (colVar b)) =
      (C (u a) * C (v b)) * (X (rowVar a) * X (colVar b)) by ring,
      ← C_mul, X, X, MvPolynomial.monomial_mul_monomial, one_mul, C_mul_monomial, mul_one,
      bilinearExp]
  simp only [bilinearMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.vecMulVec_apply,
    hexp, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [ite_eq_right fun h => hbj (bilinearExp_inj h.symm).2]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right fun h => hai (bilinearExp_inj h.symm).1]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

private theorem bilinearMat_target :
    bilinearMat (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ) = 1 := by
  have h : (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ) =
      MvPolynomial.monomial (bilinearExp 0 0) 1 + MvPolynomial.monomial (bilinearExp 1 1) 1 := by
    simp only [bilinearExp, rowVar, colVar, Matrix.cons_val_zero, Matrix.cons_val_one,
      X, MvPolynomial.monomial_mul_monomial, one_mul]
  ext i j
  simp only [bilinearMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, h,
    AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial]
  fin_cases i <;> fin_cases j
  · simp [(bilinearExp_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0))).symm]
  · simp [(bilinearExp_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1))).symm,
      (bilinearExp_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1))).symm]
  · simp [(bilinearExp_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0))).symm,
      (bilinearExp_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (1, 0))).symm]
  · simp [(bilinearExp_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1))).symm]

private theorem totalDegree_target_le :
    (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

/-- Rank-method reduction produces a nonzero, degree-`≤ 2`, polynomial-size algebraic natural
proof separating `X 0 * X 1 + X 2 * X 3` from all rank-1 bilinear forms over `ℚ`. -/
example :
    ∃ (I J : Fin 2 → Fin 2),
      IsAlgebraicNatural
        (boundedDistinguishers ℚ 4 2
          (3 * 2 ^ 4 + 3 * 2 ^ 2 * Fintype.card (MonomialIndex 4 2) +
            Fintype.card (MonomialIndex 4 2) + 5))
        rankOneBilinear
        (minorPoly (d := 2) bilinearMat I J) := by
  refine exists_isAlgebraicNatural_of_rank_separation bilinearMat ?_ ?_
  · rintro f ⟨u, v, rfl⟩ _
    rw [bilinearMat_rankOne]
    have hle : (Matrix.vecMulVec u v).rank ≤ 1 := by
      exact_mod_cast Matrix.rank_vecMulVec_le u v
    omega
  · refine ⟨X 0 * X 1 + X 2 * X 3, totalDegree_target_le, ?_⟩
    rw [bilinearMat_target, Matrix.rank_one, Fintype.card_fin]

/-- Explicit minor evaluation witness: `minorPoly bilinearMat id id` evaluates to `1 ≠ 0` on
`X 0 * X 1 + X 2 * X 3`, certifying `X 0 * X 1 + X 2 * X 3 ∉ rankOneBilinear`. -/
example :
    MvPolynomial.eval (coeffVec (d := 2) (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ))
        (minorPoly (d := 2) bilinearMat id id) = 1 ∧
      (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ) ∉ rankOneBilinear := by
  have hev : MvPolynomial.eval
      (coeffVec (d := 2) (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ))
      (minorPoly (d := 2) bilinearMat id id) = 1 := by
    rw [eval_coeffVec_minorPoly bilinearMat id id totalDegree_target_le, bilinearMat_target]
    simp
  refine ⟨hev, fun hmem => ?_⟩
  obtain ⟨u, v, huv⟩ := hmem
  have h1 : (bilinearMat (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) ℚ)).rank = 2 := by
    rw [bilinearMat_target, Matrix.rank_one, Fintype.card_fin]
  rw [huv, bilinearMat_rankOne] at h1
  have hle : (Matrix.vecMulVec u v).rank ≤ 1 := by
    exact_mod_cast Matrix.rank_vecMulVec_le u v
  omega

/-! ### 2. Border-closure transfer (`VP` → `VPBar`) witness over `ℚ` -/

/-- The degree-`2` monomial index `X 0 * X 1` inside `MonomialIndex 2 2`. -/
private noncomputable def idx11 : MonomialIndex 2 2 :=
  ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]⟩

private theorem idx11_deg : idx11.val.sum (fun _ e => e) = 2 := by
  simp only [idx11]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

private theorem eval_X_idx11_eq_zero_of_computedWithin_one (f : MvPolynomial (Fin 2) ℚ)
    (hf : ComputedWithin f 1) :
    MvPolynomial.eval (coeffVec (d := 2) f)
      (MvPolynomial.X idx11 : MvPolynomial (MonomialIndex 2 2) ℚ) = 0 := by
  obtain ⟨l, hsteps, k, hk, rfl⟩ := hf.exists_steps
  have hk0 : k = 0 := by omega
  subst hk0
  rw [eval_X, coeffVec]
  rcases hsteps 0 (by omega) with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
  · rw [hi]
    refine coeff_eq_zero_of_totalDegree_lt ?_
    change (X i : MvPolynomial (Fin 2) ℚ).totalDegree < idx11.val.sum (fun _ e => e)
    have h1 : (X i : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have h2 : idx11.val.sum (fun _ e => e) = 2 := idx11_deg
    omega
  · rw [ha]
    refine coeff_eq_zero_of_totalDegree_lt ?_
    change (C a : MvPolynomial (Fin 2) ℚ).totalDegree < idx11.val.sum (fun _ e => e)
    have h1 : (C a : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := totalDegree_C a
    have h2 : idx11.val.sum (fun _ e => e) = 2 := idx11_deg
    omega
  · omega
  · omega

/-- Unconditional border transfer witness: `X idx11` vanishes on every `ComputedWithin · 1`
polynomial over `ℚ`, so it transfers to the genuinely `ε`-dependent border approximation `3 + ε`
of `C 3` and rules out `ApproximatedWithin (X 0 * X 1) 1`. -/
example :
    ApproximatedWithin (C 3 : MvPolynomial (Fin 2) ℚ) 1 ∧
      MvPolynomial.eval (coeffVec (d := 2) (C 3 : MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.X idx11 : MvPolynomial (MonomialIndex 2 2) ℚ) = 0 ∧
      ¬ ApproximatedWithin (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 1 := by
  have happrox3 : ApproximatedWithin (C 3 : MvPolynomial (Fin 2) ℚ) 1 := by
    refine ⟨C (HahnSeries.C (3 : ℚ) + HahnSeries.single 1 1), ?_, computedWithin_C _⟩
    intro d i hi
    classical
    rw [coeff_C, coeff_C]
    split_ifs with hd h0
    · subst h0
      rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single,
        HahnSeries.coeff_single]
      simp
    · rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single,
        HahnSeries.coeff_single, ite_eq_right h0, ite_eq_right (by omega), add_zero]
    · simp
    · simp
  refine ⟨happrox3,
    eval_coeffVec_eq_zero_of_approximatedWithin eval_X_idx11_eq_zero_of_computedWithin_one happrox3,
    fun happrox => ?_⟩
  have h0 := eval_coeffVec_eq_zero_of_approximatedWithin
    eval_X_idx11_eq_zero_of_computedWithin_one happrox
  rw [eval_X, coeffVec] at h0
  have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).coeff idx11.val = 1 := by
    simp only [idx11, X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial, ite_true]
  rw [h1] at h0
  exact one_ne_zero h0

/-! ### 3. Degree barrier over `ℚ` and Schwartz–Zippel largeness over `ZMod 5` -/

/-- Constant monomial index `0` inside `MonomialIndex 1 1`. -/
private def idx10 : MonomialIndex 1 1 := ⟨0, by simp⟩

/-- Linear monomial index `X 0` inside `MonomialIndex 1 1`. -/
private noncomputable def idx1x : MonomialIndex 1 1 := ⟨Finsupp.single 0 1, by simp⟩

private theorem idx10_ne_idx1x : idx10 ≠ idx1x := by
  intro h
  have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
  simp [idx10, idx1x] at h0

private theorem univ_monomialIndex_one_one :
    (Finset.univ : Finset (MonomialIndex 1 1)) = {idx10, idx1x} := by
  ext α
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hle : α.val 0 ≤ 1 := by
    have hsum := α.property
    by_cases h0 : (0 : Fin 1) ∈ α.val.support
    · exact (Finset.single_le_sum (f := fun j => α.val j)
        (fun _ _ => Nat.zero_le _) h0).trans hsum
    · rw [Finsupp.notMem_support_iff.1 h0]
      exact Nat.zero_le _
  interval_cases h : α.val 0
  · left
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    fin_cases i
    simpa [idx10] using h
  · right
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    fin_cases i
    simpa [idx1x] using h

private theorem card_monomialIndex_one_one : Fintype.card (MonomialIndex 1 1) = 2 := by
  rw [← Finset.card_univ, univ_monomialIndex_one_one, Finset.card_pair idx10_ne_idx1x]

/-- Concrete degree-barrier witness: `X idx10 * X idx1x` has degree `2`, so it cannot vanish on
all `2`-sparse polynomials of degree `≤ 1` and is not algebraically useful against
`{f | ComputedWithin f 13}`. -/
example :
    (∃ f : MvPolynomial (Fin 1) ℚ,
      f.totalDegree ≤ 1 ∧ f.support.card ≤ 2 ∧
        MvPolynomial.eval (coeffVec (d := 1) f)
          (MvPolynomial.X idx10 * MvPolynomial.X idx1x : MvPolynomial (MonomialIndex 1 1) ℚ) ≠ 0) ∧
      ¬ IsAlgebraicUseful {f : MvPolynomial (Fin 1) ℚ | ComputedWithin f 13}
        (MvPolynomial.X idx10 * MvPolynomial.X idx1x : MvPolynomial (MonomialIndex 1 1) ℚ) := by
  have hne : (MvPolynomial.X idx10 * MvPolynomial.X idx1x :
      MvPolynomial (MonomialIndex 1 1) ℚ) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero idx10) (MvPolynomial.X_ne_zero idx1x)
  have hdeg : (MvPolynomial.X idx10 * MvPolynomial.X idx1x :
      MvPolynomial (MonomialIndex 1 1) ℚ).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  exact ⟨not_vanishes_on_sparse_of_totalDegree_le hne hdeg,
    not_isAlgebraicUseful_computedWithin_of_totalDegree_le hdeg (by omega)⟩

/-- Concrete finite-field Schwartz–Zippel largeness witness over `ZMod 5`: `X idx10` is nonzero
on at least `20` of the `25` coefficient vectors (density at least `4 / 5`). -/
example :
    20 ≤ (Finset.univ.filter fun c : MonomialIndex 1 1 → ZMod 5 =>
      MvPolynomial.eval c (MvPolynomial.X idx10 : MvPolynomial (MonomialIndex 1 1) (ZMod 5)) ≠
        0).card ∧
      (4 : ℚ) / 5 ≤
        ((Finset.univ.filter fun c : MonomialIndex 1 1 → ZMod 5 =>
          MvPolynomial.eval c (MvPolynomial.X idx10 : MvPolynomial (MonomialIndex 1 1) (ZMod 5)) ≠
            0).card : ℚ) / 25 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : (MvPolynomial.X idx10 : MvPolynomial (MonomialIndex 1 1) (ZMod 5)) ≠ 0 :=
    MvPolynomial.X_ne_zero idx10
  have hdeg : (MvPolynomial.X idx10 : MvPolynomial (MonomialIndex 1 1) (ZMod 5)).totalDegree = 1 :=
    totalDegree_X idx10
  have hcnt := card_filter_eval_ne_zero_ge_of_ne_zero hne
  have hdens := one_sub_totalDegree_div_card_le_density_eval_ne_zero hne
  rw [ZMod.card, card_monomialIndex_one_one, hdeg] at hcnt hdens
  refine ⟨le_trans (by norm_num) hcnt, ?_⟩
  calc (4 : ℚ) / 5 = 1 - (1 : ℚ) / 5 := by norm_num
    _ ≤ _ := by simpa only [Nat.cast_one, Nat.cast_ofNat, show (5 : ℚ) ^ 2 = 25 by norm_num]
      using hdens

/-! ### 4. Succinct hitting-set barrier witness over `ℚ` -/

private theorem eq_affine_of_totalDegree_le_one {D : MvPolynomial (MonomialIndex 1 1) ℚ}
    (hDdeg : D.totalDegree ≤ 1) :
    D = MvPolynomial.C (D.coeff 0) +
      MvPolynomial.C (D.coeff (Finsupp.single idx10 1)) * MvPolynomial.X idx10 +
      MvPolynomial.C (D.coeff (Finsupp.single idx1x 1)) * MvPolynomial.X idx1x := by
  ext m
  have h0s10 : (0 : MonomialIndex 1 1 →₀ ℕ) ≠ Finsupp.single idx10 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have h0s1x : (0 : MonomialIndex 1 1 →₀ ℕ) ≠ Finsupp.single idx1x 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have hs10_ne_s1x :
      (Finsupp.single idx10 1 : MonomialIndex 1 1 →₀ ℕ) ≠ Finsupp.single idx1x 1 := by
    intro heq
    have h := congrArg (fun f : MonomialIndex 1 1 →₀ ℕ => f idx10) heq
    simp [idx10_ne_idx1x] at h
  by_cases hm : m.sum (fun _ e => e) ≤ 1
  · have huniv : ∀ α : MonomialIndex 1 1, α = idx10 ∨ α = idx1x := fun α => by
      have hmem : α ∈ ({idx10, idx1x} : Finset (MonomialIndex 1 1)) := by
        rw [← univ_monomialIndex_one_one]
        exact Finset.mem_univ α
      simpa using hmem
    have htot : m idx10 + m idx1x ≤ 1 := by
      have heq : m.sum (fun _ e => e) = ∑ α : MonomialIndex 1 1, m α :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      rw [heq, univ_monomialIndex_one_one, Finset.sum_pair idx10_ne_idx1x] at hm
      exact hm
    have hm_cases : (m idx10 = 0 ∧ m idx1x = 0) ∨ (m idx10 = 1 ∧ m idx1x = 0) ∨
        (m idx10 = 0 ∧ m idx1x = 1) := by omega
    have hcase : m = 0 ∨ m = Finsupp.single idx10 1 ∨ m = Finsupp.single idx1x 1 := by
      rcases hm_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        ext α
        rcases huniv α with rfl | rfl <;> simp [ha, hb]
      · right
        left
        ext α
        rcases huniv α with rfl | rfl
        · simp [ha]
        · simp [hb, idx10_ne_idx1x.symm]
      · right
        right
        ext α
        rcases huniv α with rfl | rfl
        · simp [ha, idx10_ne_idx1x]
        · simp [hb]
    rcases hcase with rfl | rfl | rfl
    · simp [AddMonoidAlgebra.coeff_add, coeff_C, coeff_C_mul, coeff_X, h0s10, h0s1x]
    · simp [AddMonoidAlgebra.coeff_add, coeff_C, coeff_C_mul, coeff_X, h0s10.symm, hs10_ne_s1x]
    · simp [AddMonoidAlgebra.coeff_add, coeff_C, coeff_C_mul, coeff_X, h0s1x.symm, hs10_ne_s1x.symm]
  · have hzero : D.coeff m = 0 :=
      coeff_eq_zero_of_totalDegree_lt (hDdeg.trans_lt (lt_of_not_ge hm))
    have hm0 : m ≠ 0 := fun h => hm (by simp [h])
    have hm1 : m ≠ Finsupp.single idx10 1 := fun h => hm (by simp [h])
    have hm2 : m ≠ Finsupp.single idx1x 1 := fun h => hm (by simp [h])
    simp [hzero, AddMonoidAlgebra.coeff_add, coeff_C, coeff_C_mul, coeff_X,
      hm0, hm1, hm2]

/-- The `3`-point set `{coeffVec 0, coeffVec 1, coeffVec (X 0)}` is a
`{f | ComputedWithin f 1}`-succinct hitting set for all degree-`≤ 1` distinguishers in
`MonomialIndex 1 1` over `ℚ`, blocking every degree-`≤ 1` algebraic natural proof. -/
example :
    ∃ H : Finset (MonomialIndex 1 1 → ℚ),
      IsSuccinctHittingSet H
        {f : MvPolynomial (Fin 1) ℚ | ComputedWithin f 1}
        {D : MvPolynomial (MonomialIndex 1 1) ℚ | D.totalDegree ≤ 1} ∧
      ∀ D : MvPolynomial (MonomialIndex 1 1) ℚ,
        ¬ IsAlgebraicNatural
          {D : MvPolynomial (MonomialIndex 1 1) ℚ | D.totalDegree ≤ 1}
          {f : MvPolynomial (Fin 1) ℚ | ComputedWithin f 1}
          D := by
  classical
  let p0 : MonomialIndex 1 1 → ℚ := coeffVec (d := 1) (0 : MvPolynomial (Fin 1) ℚ)
  let p1 : MonomialIndex 1 1 → ℚ := coeffVec (d := 1) (C 1 : MvPolynomial (Fin 1) ℚ)
  let px : MonomialIndex 1 1 → ℚ := coeffVec (d := 1) (X 0 : MvPolynomial (Fin 1) ℚ)
  let H : Finset (MonomialIndex 1 1 → ℚ) := {p0, p1, px}
  have hsucc : IsSuccinctHittingSet H
      {f : MvPolynomial (Fin 1) ℚ | ComputedWithin f 1}
      {D : MvPolynomial (MonomialIndex 1 1) ℚ | D.totalDegree ≤ 1} := by
    refine ⟨fun a ha => ?_, fun D hDdeg hDne => ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨0, show ComputedWithin (0 : MvPolynomial (Fin 1) ℚ) 1 by
          simpa only [map_zero] using computedWithin_C (0 : ℚ), by simp, rfl⟩
      · exact ⟨C 1, computedWithin_C (1 : ℚ), by simp, rfl⟩
      · exact ⟨X 0, computedWithin_X 0, by simp [totalDegree_X], rfl⟩
    · by_contra hall
      push Not at hall
      have h0 : MvPolynomial.eval p0 D = 0 := hall p0 (by simp [H])
      have h1 : MvPolynomial.eval p1 D = 0 := hall p1 (by simp [H])
      have hx : MvPolynomial.eval px D = 0 := hall px (by simp [H])
      have hD_sum := eq_affine_of_totalDegree_le_one hDdeg
      have hp0_val : p0 idx10 = 0 ∧ p0 idx1x = 0 := by simp [p0, coeffVec]
      have hp1_val : p1 idx10 = 1 ∧ p1 idx1x = 0 := by
        have h0ne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.2 one_ne_zero).symm
        constructor
        · simp [p1, coeffVec, idx10]
        · simp only [p1, coeffVec, idx1x, map_one, coeff_one, ite_eq_right h0ne.symm]
      have hpx_val : px idx10 = 0 ∧ px idx1x = 1 := by
        have h0ne : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by simp
        simp [px, coeffVec, idx10, idx1x, coeff_X, h0ne.symm]
      rw [hD_sum] at h0 h1 hx
      simp only [map_add, map_mul, eval_C, eval_X, hp0_val.1, hp0_val.2, hp1_val.1, hp1_val.2,
        hpx_val.1, hpx_val.2, mul_zero, mul_one, add_zero] at h0 h1 hx
      have hc0 : D.coeff 0 = 0 := h0
      have hc1 : D.coeff (Finsupp.single idx10 1) = 0 := by linarith
      have hcx : D.coeff (Finsupp.single idx1x 1) = 0 := by linarith
      rw [hc0, hc1, hcx] at hD_sum
      simp only [map_zero, zero_mul, add_zero] at hD_sum
      exact hDne hD_sum
  exact ⟨H, hsucc, not_isAlgebraicNatural_of_isSuccinctHittingSet hsucc⟩

/-- Finite-field obstruction witness: `HasVPSuccinctHittingSets` fails over `ZMod 2`. -/
example : ¬ HasVPSuccinctHittingSets (ZMod 2) id id :=
  not_hasVPSuccinctHittingSets_of_finite id id

end CslibFrontierTests.ArithmeticNaturalProof
