/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2FpPrincipalSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd Weil Half-Representation of `SL₂(𝔽_p)` (`p ≡ 1 (mod 4)`)

Constructs the finite-field Weil representation of `SL₂(𝔽_p)` on `ZMod p → ℂ` using Mathlib's
additive characters and quadratic Gauss sums (`Mathlib.NumberTheory.GaussSum`), restricts it to the
`((p - 1) / 2)`-dimensional odd subspace `{f : ZMod p → ℂ | ∀ x, f (-x) = -f x}`, and proves that
for every prime `p ≡ 1 (mod 4)` the resulting representation is faithful with `ρ (-1) = -id`
(yielding e.g. `D_faith(SL₂(𝔽₅)) ≤ 2`).
-/

public section

namespace Cslib.GroupTheory

private noncomputable def weilAddChar (p : ℕ) [hp : Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one

private lemma weilAddChar_isPrimitive (p : ℕ) [hp : Fact p.Prime] :
    (weilAddChar p).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)

private noncomputable def weilGaussSum (p : ℕ) [Fact p.Prime] : ℂ :=
  gaussSum (quadCharComplex p) (weilAddChar p)

private lemma weilGaussSum_ne_zero {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) :
    weilGaussSum p ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (by simpa [ZMod.card] using hp.out.ne_zero)
    (quadCharComplex_ne_one p h2) (weilAddChar_isPrimitive p)

private lemma sl2_upper_diag_ne_zero {p : ℕ} [Fact p.Prime] {g : SL2ZMod p}
    (hc : g.val 1 0 = 0) : g.val 0 0 * g.val 1 1 = 1 ∧ g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have hd : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
    Matrix.det_fin_two g.val ▸ g.prop
  rw [hc, mul_zero, sub_zero] at hd
  exact ⟨hd, left_ne_zero_of_mul_eq_one hd, right_ne_zero_of_mul_eq_one hd⟩

private def sl2S (p : ℕ) : SL2ZMod p :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private def sl2U (p : ℕ) (s : ZMod p) : SL2ZMod p :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

private noncomputable def weilOp (p : ℕ) [Fact p.Prime] (g : SL2ZMod p) :
    (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ) where
  toFun f x :=
    if g.val 1 0 = 0 then
      quadCharComplex p (g.val 0 0) * weilAddChar p (g.val 0 0 * g.val 0 1 * x ^ 2) *
        f (g.val 0 0 * x)
    else
      quadCharComplex p (g.val 1 0) / weilGaussSum p *
        ∑ y : ZMod p,
          weilAddChar p ((g.val 1 0)⁻¹ * (g.val 0 0 * x ^ 2 - 2 * x * y + g.val 1 1 * y ^ 2)) *
            f y
  map_add' _ _ := funext fun x => by
    by_cases hc : g.val 1 0 = 0 <;> simp [hc, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun x => by
    by_cases hc : g.val 1 0 = 0
    · simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · sum_ring [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private lemma weilOp_mul_left_upper {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 = 0) : weilOp p (g₁ * g₂) = weilOp p g₁ * weilOp p g₂ := by
  refine LinearMap.ext fun f => funext fun x => ?_
  obtain ⟨hd₁, ha₁, hd₁0⟩ := sl2_upper_diag_ne_zero hc₁
  have ha : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (g₁ * g₂).val 0 1 = g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : (g₁ * g₂).val 1 0 = g₁.val 1 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁]
  have hd : (g₁ * g₂).val 1 1 = g₁.val 1 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁]
  by_cases hc₂ : g₂.val 1 0 = 0
  · obtain ⟨hd₂, _, _⟩ := sl2_upper_diag_ne_zero hc₂
    have hc0 : (g₁ * g₂).val 1 0 = 0 := by rw [hc, hc₂, mul_zero]
    have ha0 : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by rw [ha, hc₂, mul_zero, add_zero]
    have hexp : (g₁ * g₂).val 0 0 * (g₁ * g₂).val 0 1 * x ^ 2 =
        g₁.val 0 0 * g₁.val 0 1 * x ^ 2 + g₂.val 0 0 * g₂.val 0 1 * (g₁.val 0 0 * x) ^ 2 := by
      rw [ha0, hb]
      linear_combination g₁.val 0 0 * g₁.val 0 1 * x ^ 2 * hd₂
    simp only [mul_apply_eq_comp, weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, hc₁, hc₂,
      ↓reduceIte]
    rw [hexp, ha0, AddChar.map_add_eq_mul, map_mul,
      show g₂.val 0 0 * (g₁.val 0 0 * x) = g₁.val 0 0 * g₂.val 0 0 * x by ring]
    ring
  · have hc0 : (g₁ * g₂).val 1 0 ≠ 0 := hc ▸ mul_ne_zero hd₁0 hc₂
    have hχ : quadCharComplex p (g₁.val 1 1) = quadCharComplex p (g₁.val 0 0) :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (quadCharComplex_sq p ha₁)) <| by
        rw [← map_mul, hd₁, map_one, quadCharComplex_sq p ha₁]
    simp only [mul_apply_eq_comp, weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc₁, hc₂, hc0,
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hexp : ((g₁ * g₂).val 1 0)⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * y +
        (g₁ * g₂).val 1 1 * y ^ 2) = g₁.val 0 0 * g₁.val 0 1 * x ^ 2 +
        (g₂.val 1 0)⁻¹ * (g₂.val 0 0 * (g₁.val 0 0 * x) ^ 2 - 2 * (g₁.val 0 0 * x) * y +
          g₂.val 1 1 * y ^ 2) := by
      rw [hc, ha, hd]
      field_simp [hd₁0, hc₂]
      linear_combination (2 * x * y - g₁.val 0 0 * g₂.val 0 0 * x ^ 2 -
        g₁.val 0 1 * g₂.val 1 0 * x ^ 2) * hd₁
    rw [hexp, AddChar.map_add_eq_mul, hc, map_mul, hχ]
    ring

private lemma weilOp_mul_right_upper {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₂ : g₂.val 1 0 = 0) : weilOp p (g₁ * g₂) = weilOp p g₁ * weilOp p g₂ := by
  by_cases hc₁ : g₁.val 1 0 = 0
  · exact weilOp_mul_left_upper hc₁
  · refine LinearMap.ext fun f => funext fun x => ?_
    obtain ⟨hd₂, ha₂, _⟩ := sl2_upper_diag_ne_zero hc₂
    have ha : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
    have hc : (g₁ * g₂).val 1 0 = g₁.val 1 0 * g₂.val 0 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
    have hd : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hc0 : (g₁ * g₂).val 1 0 ≠ 0 := hc ▸ mul_ne_zero hc₁ ha₂
    simp only [mul_apply_eq_comp, weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc₁, hc₂, hc0,
      ↓reduceIte, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft₀ (g₂.val 0 0) ha₂) _ _ fun z => ?_).symm
    have hexp : ((g₁ * g₂).val 1 0)⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * (g₂.val 0 0 * z) +
        (g₁ * g₂).val 1 1 * (g₂.val 0 0 * z) ^ 2) =
        (g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2) +
          g₂.val 0 0 * g₂.val 0 1 * z ^ 2 := by
      rw [hc, ha, hd]
      field_simp [hc₁, ha₂]
      linear_combination g₁.val 1 1 * z ^ 2 * hd₂
    simp only [Equiv.mulLeft₀_apply]
    rw [hexp, AddChar.map_add_eq_mul, hc, map_mul (quadCharComplex p)]
    ring

private lemma weilOp_one (p : ℕ) [Fact p.Prime] : weilOp p 1 = 1 :=
  LinearMap.ext fun f => funext fun x => by simp [weilOp, map_one, AddChar.map_zero_eq_one]

private lemma weilOp_S_apply {p : ℕ} [Fact p.Prime] (h : ZMod p → ℂ) (u : ZMod p) :
    weilOp p (sl2S p) h u =
      (1 / weilGaussSum p) * ∑ y : ZMod p, weilAddChar p (-(2 * u * y)) * h y := by
  simp [weilOp, sl2S, map_one]

private lemma weilOp_S_mul_S {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    weilOp p (sl2S p * sl2S p) = weilOp p (sl2S p) * weilOp p (sl2S p) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne hp)
  have hSS : (sl2S p * sl2S p).val = !![-1, 0; 0, -1] := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [sl2S, Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs : (weilOp p (sl2S p) * weilOp p (sl2S p)) f x =
      1 / weilGaussSum p ^ 2 * ∑ z : ZMod p, f z *
        ∑ y : ZMod p, weilAddChar p (y * (-2 * (x + z))) := by
    rw [show (weilOp p (sl2S p) * weilOp p (sl2S p)) f x =
        ∑ z : ZMod p, ∑ y : ZMod p, 1 / weilGaussSum p ^ 2 * f z *
          (weilAddChar p (-(2 * x * y)) * weilAddChar p (-(2 * y * z))) by
      sum_ring [mul_apply_eq_comp, weilOp_S_apply, div_eq_mul_inv]]
    simp_rw [← AddChar.map_add_eq_mul,
      show ∀ y z : ZMod p, -(2 * x * y) + -(2 * y * z) = y * (-2 * (x + z)) from fun _ _ => by ring]
    sum_ring
  have hinner (z : ZMod p) :
      ∑ y : ZMod p, weilAddChar p (y * (-2 * (x + z))) = if z = -x then (p : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (weilAddChar_isPrimitive p), ZMod.card]
    have hiff : -2 * (x + z) = 0 ↔ z = -x := by
      rw [mul_eq_zero, or_iff_right (neg_ne_zero.mpr h2ne), add_eq_zero_iff_eq_neg']
    simp only [hiff, apply_ite Nat.cast, Nat.cast_zero]
  rw [hrhs]
  simp_rw [hinner, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, weilOp, LinearMap.coe_mk,
    AddHom.coe_mk, hSS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, neg_one_mul]
  have hgs : weilGaussSum p ^ 2 = quadCharComplex p (-1) * (p : ℂ) := by
    simpa [weilGaussSum, ZMod.card] using gaussSum_sq (quadCharComplex_ne_one p hp)
      (quadCharComplex_isQuadratic p) (weilAddChar_isPrimitive p)
  have hχneg := quadCharComplex_sq p (neg_ne_zero.mpr one_ne_zero)
  rw [hgs]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, left_ne_zero_of_mul_eq_one hχneg]
  linear_combination f (-x) * hχneg

private lemma weilOp_S_mul_unip_mul_S {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {s : ZMod p}
    (hs : s ≠ 0) :
    weilOp p (sl2S p * sl2U p s * sl2S p) =
      weilOp p (sl2S p) * weilOp p (sl2U p s) * weilOp p (sl2S p) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).trans_ne hp
  have hSuS : (sl2S p * sl2U p s * sl2S p).val = !![-1, 0; s, -1] := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [sl2S, sl2U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_app (h : ZMod p → ℂ) (u : ZMod p) :
      weilOp p (sl2U p s) h u = weilAddChar p (s * u ^ 2) * h u := by
    simp [weilOp, sl2U, map_one]
  have hrhs : (weilOp p (sl2S p) * weilOp p (sl2U p s) * weilOp p (sl2S p)) f x =
      1 / weilGaussSum p ^ 2 * ∑ z : ZMod p, f z *
        ∑ y : ZMod p, weilAddChar p (s * y ^ 2 + (-2 * (x + z)) * y) := by
    rw [show (weilOp p (sl2S p) * weilOp p (sl2U p s) * weilOp p (sl2S p)) f x =
        ∑ z : ZMod p, ∑ y : ZMod p, 1 / weilGaussSum p ^ 2 * f z *
          (weilAddChar p (-(2 * x * y)) *
            (weilAddChar p (s * y ^ 2) * weilAddChar p (-(2 * y * z)))) by
      sum_ring [mul_apply_eq_comp, weilOp_S_apply, hU_app, div_eq_mul_inv]]
    simp_rw [← AddChar.map_add_eq_mul,
      show ∀ y z : ZMod p, -(2 * x * y) + (s * y ^ 2 + -(2 * y * z)) =
        s * y ^ 2 + (-2 * (x + z)) * y from fun _ _ => by ring]
    sum_ring
  have hsq : ∑ w : ZMod p, weilAddChar p (s * w ^ 2) = quadCharComplex p s * weilGaussSum p := by
    rw [← Finset.sum_fiberwise Finset.univ (fun w : ZMod p => w ^ 2)
      (fun w => weilAddChar p (s * w ^ 2))]
    have hfib (t : ZMod p) :
        ∑ w ∈ Finset.univ.filter (fun w : ZMod p => w ^ 2 = t), weilAddChar p (s * w ^ 2) =
          weilAddChar p (s * t) + quadCharComplex p t * weilAddChar p (s * t) := by
      rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2],
        Finset.sum_const, nsmul_eq_mul]
      have hcard := congrArg (Int.cast (R := ℂ)) (quadraticChar_card_sqrts (F := ZMod p) hchar t)
      simp only [Set.toFinset_ofPred, Int.cast_natCast, Int.cast_add, Int.cast_one] at hcard
      rw [hcard, add_comm, add_mul, one_mul, quadCharComplex, MulChar.ringHomComp_apply, eq_intCast]
    simp_rw [hfib, Finset.sum_add_distrib]
    have hsum0 : ∑ t : ZMod p, weilAddChar p (s * t) = 0 := by
      simp_rw [mul_comm s]
      simpa [hs] using AddChar.sum_mulShift (R' := ℂ) s (weilAddChar_isPrimitive p)
    rw [hsum0, zero_add, show ∑ t : ZMod p, quadCharComplex p t * weilAddChar p (s * t) =
        gaussSum (quadCharComplex p) ((weilAddChar p).mulShift s) from
      Finset.sum_congr rfl fun t _ => by simp [AddChar.mulShift_apply, mul_comm],
      ← Units.val_mk0 hs, gaussSum_mulShift_eq, (quadCharComplex_isQuadratic p).inv,
      Units.val_mk0, weilGaussSum]
  rw [hrhs]
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hSuS, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, hs, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcomp (w : ZMod p) :
      s * (w + (x + z) / s) ^ 2 + (-2 * (x + z)) * (w + (x + z) / s) =
      s⁻¹ * (-1 * x ^ 2 - 2 * x * z + -1 * z ^ 2) + s * w ^ 2 := by
    field_simp [hs]
    ring
  rw [← Fintype.sum_equiv (Equiv.addRight ((x + z) / s)) _ _ fun _ => rfl]
  simp_rw [Equiv.coe_addRight, hcomp, AddChar.map_add_eq_mul, ← Finset.mul_sum, hsq]
  field_simp [weilGaussSum_ne_zero hp]

private theorem weilOp_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g₁ g₂ : SL2ZMod p) :
    weilOp p (g₁ * g₂) = weilOp p g₁ * weilOp p g₂ := by
  by_cases hc₁ : g₁.val 1 0 = 0
  · exact weilOp_mul_left_upper hc₁
  by_cases hc₂ : g₂.val 1 0 = 0
  · exact weilOp_mul_right_upper hc₂
  have hbruhat {g : SL2ZMod p} (hc : g.val 1 0 ≠ 0) :
      ∃ u v : SL2ZMod p, u.val 1 0 = 0 ∧ v.val 1 0 = 0 ∧ g = u * sl2S p * v := by
    let u : SL2ZMod p := sl2U p (g.val 0 0 * (g.val 1 0)⁻¹)
    let v : SL2ZMod p :=
      ⟨!![g.val 1 0, g.val 1 1; 0, (g.val 1 0)⁻¹], by simp [Matrix.det_fin_two, hc]⟩
    refine ⟨u, v, rfl, rfl, Subtype.ext ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
      Matrix.det_fin_two g.val ▸ g.prop
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, v, sl2S, sl2U, Matrix.mul_apply, Fin.sum_univ_two, hc]
    linear_combination -(g.val 1 0)⁻¹ * hdet - g.val 0 1 * mul_inv_cancel₀ hc
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := hbruhat hc₁
  obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := hbruhat hc₂
  set b := v₁ * u₂
  have hb : b.val 1 0 = 0 := by
    simp [b, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hv₁, hu₂]
  obtain ⟨hd, _, _⟩ := sl2_upper_diag_ne_zero hb
  let D₁ : SL2ZMod p := ⟨!![b.val 0 0, 0; 0, b.val 1 1], by simp [Matrix.det_fin_two, hd]⟩
  let D₂ : SL2ZMod p := ⟨!![b.val 1 1, 0; 0, b.val 0 0], by simp [Matrix.det_fin_two, mul_comm, hd]⟩
  let s : ZMod p := b.val 1 1 * b.val 0 1
  have hb_eq : b = D₁ * sl2U p s := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul D₁ (sl2U p s)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D₁, sl2U, s, Matrix.mul_apply, Fin.sum_univ_two, hb]
    linear_combination -b.val 0 1 * hd
  have hSD : sl2S p * D₁ = D₂ * sl2S p := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2S, D₁, D₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hSuS_op : weilOp p (sl2S p * sl2U p s * sl2S p) =
      weilOp p (sl2S p) * weilOp p (sl2U p s) * weilOp p (sl2S p) := by
    by_cases hs : s = 0
    · rw [show sl2U p s = 1 from Subtype.ext <| Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [sl2U, hs],
        mul_one, weilOp_one, mul_one, weilOp_S_mul_S hp]
    · exact weilOp_S_mul_unip_mul_S hp hs
  have hprod : u₁ * sl2S p * v₁ * (u₂ * sl2S p * v₂) =
      u₁ * (D₂ * ((sl2S p * sl2U p s * sl2S p) * v₂)) := by
    simp only [mul_assoc]
    rw [← mul_assoc v₁ u₂, show v₁ * u₂ = b from rfl, hb_eq, mul_assoc D₁,
      ← mul_assoc (sl2S p) D₁, hSD]
    simp only [mul_assoc]
  have hSD_op : weilOp p D₂ * weilOp p (sl2S p) = weilOp p (sl2S p) * weilOp p D₁ :=
    (weilOp_mul_left_upper (g₁ := D₂) rfl).symm.trans (hSD ▸ weilOp_mul_right_upper (g₂ := D₁) rfl)
  have hb_op : weilOp p D₁ * weilOp p (sl2U p s) = weilOp p v₁ * weilOp p u₂ :=
    (weilOp_mul_left_upper (g₁ := D₁) rfl).symm.trans (hb_eq ▸ weilOp_mul_left_upper hv₁)
  rw [hprod, weilOp_mul_left_upper hu₁, weilOp_mul_left_upper (g₁ := D₂) rfl,
    weilOp_mul_right_upper hv₂, hSuS_op, mul_assoc u₁, mul_assoc u₂, weilOp_mul_left_upper hu₁,
    weilOp_mul_right_upper hv₁, weilOp_mul_left_upper hu₂, weilOp_mul_right_upper hv₂]
  simp only [mul_assoc]
  rw [← mul_assoc (weilOp p D₂), hSD_op, mul_assoc (weilOp p (sl2S p)),
    ← mul_assoc (weilOp p D₁), hb_op]
  simp only [mul_assoc]

private noncomputable def weilRep (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Representation ℂ (SL2ZMod p) (ZMod p → ℂ) where
  toFun := weilOp p
  map_one' := weilOp_one p
  map_mul' := weilOp_mul hp

private def oddFunSubmodule (p : ℕ) : Submodule ℂ (ZMod p → ℂ) where
  carrier := {f | ∀ x, f (-x) = -f x}
  add_mem' {f g} hf hg x := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢
    rw [hf, hg, neg_add]
  zero_mem' _ := by simp
  smul_mem' r {f} hf x := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
    rw [hf]
    ring

private noncomputable def oddWeilSubrep (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Subrepresentation (weilRep p hp) where
  toSubmodule := oddFunSubmodule p
  apply_mem_toSubmodule g f hf x := by
    have hodd : ∀ y, f (-y) = -f y := hf
    change weilOp p g f (-x) = -weilOp p g f x
    by_cases hc : g.val 1 0 = 0
    · simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, neg_sq, mul_neg, hodd]
    · simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun y => ?_).symm
      simp only [Equiv.neg_apply, neg_sq, mul_neg, neg_mul, sub_neg_eq_add, hodd]
      rw [show g.val 0 0 * x ^ 2 + -(2 * x * y) + g.val 1 1 * y ^ 2 =
        g.val 0 0 * x ^ 2 - 2 * x * y + g.val 1 1 * y ^ 2 by ring]

private def oddFunEquiv (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    oddFunSubmodule p ≃ₗ[ℂ] (Fin ((p - 1) / 2) → ℂ) :=
  have hpodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h2
  { toFun f i := f.val ((i.val + 1 : ℕ) : ZMod p)
    invFun v := ⟨fun x =>
      if hx0 : x.val = 0 then 0
      else if hx : x.val ≤ (p - 1) / 2 then v ⟨x.val - 1, by omega⟩
      else -v ⟨p - x.val - 1, by have := ZMod.val_lt x; omega⟩, fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · have : NeZero x := ⟨hx⟩
          have hx0 : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hx
          have hnx0 : (-x).val ≠ 0 := (ZMod.val_eq_zero (-x)).not.mpr (neg_ne_zero.mpr hx)
          have hval : (-x).val = p - x.val := ZMod.val_neg_of_ne_zero x
          have hlt : x.val < p := ZMod.val_lt x
          by_cases hle : x.val ≤ (p - 1) / 2
          · simp only [hx0, hnx0, hle, show ¬(-x).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
            exact congrArg (fun i => -v i) (Fin.ext (by dsimp only; omega))
          · simp only [hx0, hnx0, hle, show (-x).val ≤ (p - 1) / 2 by omega, ↓reduceDIte, neg_neg]
            exact congrArg v (Fin.ext (by dsimp only; omega))⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv f := Subtype.ext <| funext fun x => by
      have hlt : x.val < p := ZMod.val_lt x
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        have hf0 : f.val 0 = 0 :=
          CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using f.prop 0)
        simp [hx, hf0]
      · by_cases hle : x.val ≤ (p - 1) / 2
        · simp only [hx0, hle, ↓reduceDIte, Nat.sub_add_cancel (show 1 ≤ x.val by omega),
            ZMod.natCast_zmod_val]
        · have : NeZero x := ⟨(ZMod.val_eq_zero x).not.mp hx0⟩
          simp only [hx0, hle, ↓reduceDIte]
          rw [Nat.sub_add_cancel (by omega), ← ZMod.val_neg_of_ne_zero x, ZMod.natCast_zmod_val,
            f.prop, neg_neg]
    right_inv v := funext fun i => by
      have hval : (((i.val + 1 : ℕ) : ZMod p)).val = i.val + 1 := ZMod.val_natCast_of_lt (by omega)
      simp only [show (((i.val + 1 : ℕ) : ZMod p)).val ≠ 0 by omega,
        show (((i.val + 1 : ℕ) : ZMod p)).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; omega)) }

private def oddDeltaFun (p : ℕ) : oddFunSubmodule p :=
  ⟨fun x => (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0),
    fun x => by simp [neg_eq_iff_eq_neg]⟩

/-- For every prime `p ≡ 1 (mod 4)`, the odd Weil half-representation gives a faithful
`((p - 1) / 2)`-dimensional complex representation of `SL₂(𝔽_p)` with `ρ (-1) = -id`. -/
theorem exists_weilOdd_faithful_rep (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ ρ : Representation ℂ (SL2ZMod p) (Fin ((p - 1) / 2) → ℂ),
      Function.Injective ρ ∧ ∀ v, ρ (-1) v = -v := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2p : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne h2p)
  have hχneg : quadCharComplex p (-1) = 1 := by
    simp [quadCharComplex, quadraticChar_neg_one ((ZMod.ringChar_zmod_n p).trans_ne h2p),
      ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]
  let eW := oddFunEquiv p h2p
  let ρW := (oddWeilSubrep p h2p).toRepresentation
  refine ⟨transportRep ρW eW, transportRep_injective eW <| (injective_iff_map_eq_one _).mpr
      fun g hg => ?_, fun v => ?_⟩
  · have h1ne : (1 : ZMod p) ≠ -1 := fun h => h2ne (by linear_combination h)
    have hδ1 : (oddDeltaFun p).val 1 = 1 := by simp [oddDeltaFun, h1ne]
    have hfix (x : ZMod p) : weilOp p g (oddDeltaFun p).val x = (oddDeltaFun p).val x :=
      congrArg (fun φ : oddFunSubmodule p →ₗ[ℂ] oddFunSubmodule p => (φ (oddDeltaFun p)).val x) hg
    have hc0 : g.val 1 0 = 0 := by
      by_contra hc
      have h2v := hfix 2
      have h2n1 : (2 : ZMod p) ≠ -1 := fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        ((ZMod.natCast_eq_zero_iff 3 p).mp
          (by simpa using show (3 : ZMod p) = 0 by linear_combination h))
      simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, oddDeltaFun,
        show (2 : ZMod p) ≠ 1 from fun h => one_ne_zero (by linear_combination h), h2n1,
        sub_self, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ] at h2v
      rw [← mul_sub] at h2v
      have hdiff := sub_eq_zero.mp ((mul_eq_zero.mp h2v).resolve_left
        (div_ne_zero (left_ne_zero_of_mul_eq_one (quadCharComplex_sq p hc))
          (weilGaussSum_ne_zero h2p)))
      have h8 : weilAddChar p ((g.val 1 0)⁻¹ * 8) = 1 := by
        have h1 := (mul_inv_eq_one₀ ((weilAddChar p).val_isUnit _).ne_zero).mpr hdiff.symm
        rw [← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul] at h1
        convert h1 using 2
        ring
      exact inv_ne_zero hc ((mul_eq_zero.mp
        (((weilAddChar_isPrimitive p).zmod_char_eq_one_iff p _).mp h8)).resolve_right
          (by simpa [show (8 : ZMod p) = 2 ^ 3 by ring] using pow_ne_zero 3 h2ne))
    obtain ⟨hd, _⟩ := sl2_upper_diag_ne_zero hc0
    have h1 := hfix 1
    simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceIte, one_pow, mul_one,
      hδ1] at h1
    by_cases ha1 : g.val 0 0 = 1
    · have hb0 : g.val 0 1 = 0 := ((weilAddChar_isPrimitive p).zmod_char_eq_one_iff p _).mp <| by
        simpa only [ha1, map_one, one_mul, hδ1, mul_one] using h1
      exact Subtype.ext <| Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, (one_mul _).symm.trans (ha1 ▸ hd)]
    · by_cases ham1 : g.val 0 0 = -1
      · have hpow := congrArg (· ^ p) (show weilAddChar p (-g.val 0 1) = -1 by
          simp only [ham1, hχneg, one_mul, neg_one_mul, oddDeltaFun, h1ne.symm, ↓reduceIte,
            zero_sub] at h1
          linear_combination -h1)
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one,
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at hpow
        norm_num at hpow
      · simp [oddDeltaFun, ha1, ham1] at h1
  · have hneg : ρW (-1) (eW.symm v) = -(eW.symm v) := Subtype.ext <| funext fun x => by
      change weilOp p (-1) (eW.symm v).val x = -(eW.symm v).val x
      simpa [weilOp, hχneg, AddChar.map_zero_eq_one] using (eW.symm v).prop x
    change eW (ρW (-1) (eW.symm v)) = -v
    rw [hneg, map_neg, LinearEquiv.apply_symm_apply]

end Cslib.GroupTheory
