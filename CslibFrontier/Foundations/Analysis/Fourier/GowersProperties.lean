/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gowers Uniformity Norm Algebra, Cauchy–Schwarz–Gowers, Phase Invariance, and `U^2` Inverse Theory

Builds on `CslibFrontier.Foundations.Analysis.Fourier.GowersNorm` (`gowersNormPow`, `gowersNorm`,
`mulDeriv`, `iterMulDeriv`, `iterAddDeriv`) to establish the foundational algebraic, multilinear,
and Fourier-analytic theory of Gowers uniformity norms over finite abelian groups [Gowers2001]:

1. **Gowers box inner product and Cauchy–Schwarz–Gowers inequality:** defines the `2^d`-linear
   Gowers box inner product `gowersInner d f`, proves exact diagonal agreement
   `gowersInner d (fun _ => f) = gowersNormPow d f`, and proves the general Cauchy–Schwarz–Gowers
   inequality `‖gowersInner d f‖ ≤ ∏ ω, gowersNorm d (f ω)`.
2. **Gowers norm algebra and triangle inequality:** establishes the Gowers triangle inequality
   `gowersNorm d (f + g) ≤ gowersNorm d f + gowersNorm d g`, expectation control
   `‖𝔼 x, f x‖ ≤ gowersNorm d f`, homogeneity, negation/conjugation/translation invariance,
   constant and boundedness laws, and non-degeneracy `gowersNorm d f = 0 ↔ f = 0` for `d ≥ 2`.
3. **Unitary additive-character polynomial phase invariance:** for any additive character
   `ψ : AddChar G ℂ` of constant modulus `1` and any phase `P : V → G` annihilated by `d`-fold
   `iterAddDeriv`, proves `iterMulDeriv_mul_phase`, `gowersNorm_mul_phase`, and the correlation
   bound `‖𝔼 x, f x * conj (ψ (P x))‖ ≤ gowersNorm d f`, together with vanishing of `d`-fold
   `iterAddDeriv` on ring monomials `x ↦ x ^ k` for `k < d`.
4. **Exact `U^2` inverse theorem:** using the normalized finite abelian Fourier transform
   `Cslib.Fourier.fourierCoeff` from `CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian`,
   establishes the exact fourth-moment identity `gowersNorm 2 f ^ 4 = ∑ χ, ‖fourierCoeff f χ‖ ^ 4`,
   and derives the exact `U^2` inverse theorem (`exists_addChar_gowersNorm_two_pow_four_le`,
   `exists_fourierCoeff_ge_of_gowersNorm_two`, and
   `exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one`).

## Main definitions

* `Cslib.Fourier.gowersInner`: the `2^d`-fold Gowers box inner product `⟨(f_ω)⟩_{U^d}`.

## Main results

* `Cslib.Fourier.gowersInner_const`: diagonal agreement
  `gowersInner d (fun _ => f) = gowersNormPow d f`.
* `Cslib.Fourier.norm_gowersInner_le_prod_gowersNorm`: general Cauchy–Schwarz–Gowers inequality.
* `Cslib.Fourier.gowersNorm_add_le`: Gowers triangle inequality for all `d : ℕ`.
* `Cslib.Fourier.gowersNorm_eq_zero_iff`: non-degeneracy `gowersNorm d f = 0 ↔ f = 0` for `2 ≤ d`.
* `Cslib.Fourier.gowersNorm_mul_phase`, `Cslib.Fourier.norm_expect_mul_phase_le_gowersNorm`:
  unitary-character polynomial phase invariance and correlation control.
* `Cslib.Fourier.gowersNormPow_two_eq_sum_fourier_pow_four`,
  `Cslib.Fourier.gowersNorm_two_pow_four_eq_sum_fourier_pow_four`: exact `U^2` = Fourier `L^4`
  identity over any finite abelian group.
* `Cslib.Fourier.exists_addChar_gowersNorm_two_pow_four_le`,
  `Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two`,
  `Cslib.Fourier.exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one`: exact `U^2` inverse
  theorems over any finite abelian group.

## References

* [W. T. Gowers, *A New Proof of Szemerédi's Theorem*][Gowers2001]
-/

public section

open scoped BigOperators

namespace Cslib.Fourier

section GowersInnerAndCSG

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Conditional complex conjugation driven by a `Prop` with decidable parity. -/
private def conjIfOdd (n : ℕ) : ℂ →+* ℂ :=
  if Odd n then starRingEnd ℂ else RingHom.id ℂ

private theorem conjIfOdd_succ (n : ℕ) (z : ℂ) :
    conjIfOdd (n + 1) z = starRingEnd ℂ (conjIfOdd n z) := by
  simp only [conjIfOdd, ← Nat.not_even_iff_odd, Nat.even_add_one]
  split_ifs <;> simp

/-- The `2^d`-fold Gowers box inner product of a cube-indexed family `f : (Fin d → Bool) → V → ℂ`:
`𝔼_{h ∈ V^d} 𝔼_{x ∈ V} ∏_{ω ∈ {0,1}^d} C^{|ω|} f_ω(x + ω · h)` [Gowers2001]. -/
noncomputable def gowersInner (d : ℕ) (f : (Fin d → Bool) → V → ℂ) : ℂ :=
  𝔼 h : Fin d → V, 𝔼 x : V,
    ∏ ω : Fin d → Bool,
      if Odd (Finset.univ.filter fun i : Fin d => ω i = true).card then
        starRingEnd ℂ (f ω (x + ∑ i : Fin d, if ω i then h i else 0))
      else
        f ω (x + ∑ i : Fin d, if ω i then h i else 0)

theorem gowersInner_eq (d : ℕ) (f : (Fin d → Bool) → V → ℂ) :
    gowersInner d f =
      𝔼 h : Fin d → V, 𝔼 x : V,
        ∏ ω : Fin d → Bool,
          if Odd (Finset.univ.filter fun i : Fin d => ω i = true).card then
            starRingEnd ℂ (f ω (x + ∑ i : Fin d, if ω i then h i else 0))
          else
            f ω (x + ∑ i : Fin d, if ω i then h i else 0) := by
  rfl

/-- Cube product integrand of `gowersInner`, written with `conjIfOdd`. -/
private def innerCubeProd {d : ℕ} (f : (Fin d → Bool) → V → ℂ) (x : V) (h : Fin d → V) : ℂ :=
  ∏ ω : Fin d → Bool,
    conjIfOdd (Finset.univ.filter fun i : Fin d => ω i = true).card
      (f ω (x + ∑ i : Fin d, if ω i then h i else 0))

private theorem gowersInner_eq_expect_cubeProd (d : ℕ) (f : (Fin d → Bool) → V → ℂ) :
    gowersInner d f = 𝔼 h : Fin d → V, 𝔼 x : V, innerCubeProd f x h := by
  refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun x _ =>
    Finset.prod_congr rfl fun ω _ => ?_
  dsimp only [conjIfOdd]
  split_ifs <;> rfl

/-- Splitting `innerCubeProd` along any coordinate `k : Fin d`. -/
private def sliceProd {d : ℕ} (k : Fin d) (b : Bool) (f : (Fin d → Bool) → V → ℂ)
    (h' : {j : Fin d // j ≠ k} → V) (y : V) : ℂ :=
  ∏ ω' : {j : Fin d // j ≠ k} → Bool,
    conjIfOdd (Finset.univ.filter fun j : {j : Fin d // j ≠ k} => ω' j = true).card
      (f ((Equiv.funSplitAt k Bool).symm (b, ω'))
        (y + ∑ j : {j : Fin d // j ≠ k}, if ω' j then h' j else 0))

omit [Fintype V] in
private theorem innerCubeProd_splitAt {d : ℕ} (k : Fin d) (f : (Fin d → Bool) → V → ℂ)
    (x : V) (h : Fin d → V) :
    innerCubeProd f x h =
      sliceProd k false f (fun j => h j.val) x *
        starRingEnd ℂ (sliceProd k true f (fun j => h j.val) (x + h k)) := by
  have hcard (b : Bool) (ω' : {j : Fin d // j ≠ k} → Bool) :
      (Finset.univ.filter fun i : Fin d => (Equiv.funSplitAt k Bool).symm (b, ω') i = true).card =
        (if b then 1 else 0) +
          (Finset.univ.filter fun j : {j : Fin d // j ≠ k} => ω' j = true).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    simp only [Equiv.funSplitAt_symm_apply, ↓reduceDIte]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [j.property]
  have hsum (b : Bool) (ω' : {j : Fin d // j ≠ k} → Bool) :
      (∑ i : Fin d, if (Equiv.funSplitAt k Bool).symm (b, ω') i then h i else 0) =
        (if b then h k else 0) + ∑ j : {j : Fin d // j ≠ k}, if ω' j then h j.val else 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    simp only [Equiv.funSplitAt_symm_apply, ↓reduceDIte]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [j.property]
  unfold innerCubeProd sliceProd
  rw [← (Equiv.funSplitAt k Bool).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    mul_comm, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun ω' _ => ?_
  · simp only [hcard false ω', hsum false ω', Bool.false_eq_true, ↓reduceIte, zero_add]
  · simp only [hcard true ω', hsum true ω', ↓reduceIte, add_comm 1, ← add_assoc, conjIfOdd_succ]

/-- Coordinate-split expectation identity for `gowersInner`. -/
private theorem gowersInner_eq_expect_slice {d : ℕ} (k : Fin d) (f : (Fin d → Bool) → V → ℂ) :
    gowersInner d f =
      𝔼 h' : {j : Fin d // j ≠ k} → V,
        (𝔼 x : V, sliceProd k false f h' x) *
          starRingEnd ℂ (𝔼 y : V, sliceProd k true f h' y) := by
  rw [gowersInner_eq_expect_cubeProd,
    Fintype.expect_equiv (Equiv.funSplitAt k V) _
      (fun p : V × ({j : Fin d // j ≠ k} → V) =>
        𝔼 x : V, sliceProd k false f p.2 x * starRingEnd ℂ (sliceProd k true f p.2 (x + p.1)))
      (fun h => Finset.expect_congr rfl fun x _ => innerCubeProd_splitAt k f x h),
    Fintype.expect_prod_type, Finset.expect_comm]
  refine Finset.expect_congr rfl fun h' _ => ?_
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect,
    Fintype.expect_add_left (fun y => starRingEnd ℂ (sliceProd k true f h' y)), ← Finset.expect_mul]
  congr 1
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

/-- Reflect/duplicate the `b`-face of `f` across coordinate `k`. -/
private def dupCoord {d : ℕ} (k : Fin d) (b : Bool) (f : (Fin d → Bool) → V → ℂ) :
    (Fin d → Bool) → V → ℂ :=
  fun ω => f (Function.update ω k b)

omit [AddCommGroup V] [Fintype V] in
private theorem dupCoord_funSplitAt_symm {d : ℕ} (k : Fin d) (b b' : Bool)
    (f : (Fin d → Bool) → V → ℂ) (ω' : {j : Fin d // j ≠ k} → Bool) :
    dupCoord k b f ((Equiv.funSplitAt k Bool).symm (b', ω')) =
      f ((Equiv.funSplitAt k Bool).symm (b, ω')) := by
  refine congrArg f (funext fun j => ?_)
  by_cases hj : j = k <;> simp [Equiv.funSplitAt, hj]

/-- One-coordinate Cauchy–Schwarz step for `gowersInner`. -/
private theorem norm_gowersInner_sq_le_dupCoord {d : ℕ} (k : Fin d)
    (f : (Fin d → Bool) → V → ℂ) :
    ‖gowersInner d f‖ ^ 2 ≤
      ‖gowersInner d (dupCoord k false f)‖ * ‖gowersInner d (dupCoord k true f)‖ := by
  let S (b : Bool) (h' : {j : Fin d // j ≠ k} → V) : ℂ := 𝔼 x : V, sliceProd k b f h' x
  have hle : ‖gowersInner d f‖ ≤ 𝔼 h', ‖S false h'‖ * ‖S true h'‖ := by
    rw [gowersInner_eq_expect_slice k]
    exact (RCLike.norm_expect_le (K := ℝ)).trans_eq <|
      Finset.expect_congr rfl fun _ _ => by simp only [S, norm_mul, RCLike.norm_conj]
  have hdup (b : Bool) : ‖gowersInner d (dupCoord k b f)‖ = 𝔼 h', ‖S b h'‖ ^ 2 := by
    rw [gowersInner_eq_expect_slice k]
    have hslice (b' : Bool) (h' : {j : Fin d // j ≠ k} → V) (y : V) :
        sliceProd k b' (dupCoord k b f) h' y = sliceProd k b f h' y :=
      Finset.prod_congr rfl fun _ _ => by rw [dupCoord_funSplitAt_symm]
    simp_rw [hslice, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_expect]
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  rw [hdup false, hdup true]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

omit [Fintype V] in
/-- Pointwise hypercube expansion relating `innerCubeProd` on a constant family to
`iterMulDeriv`. -/
private theorem innerCubeProd_const :
    ∀ {d : ℕ} (f : V → ℂ) (x : V) (h : Fin d → V),
      innerCubeProd (fun _ => f) x h = conjIfOdd d (iterMulDeriv h f x)
  | 0, f, x, h => by
    simp [innerCubeProd, iterMulDeriv_zero, conjIfOdd]
  | d + 1, f, x, h => by
    have hconj (z : ℂ) : starRingEnd ℂ (conjIfOdd d (starRingEnd ℂ z)) = conjIfOdd d z := by
      dsimp only [conjIfOdd]
      split_ifs <;> simp
    unfold innerCubeProd
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => Bool).prod_comp, Fintype.prod_prod_type,
      Fintype.prod_bool, iterMulDeriv_succ, mulDeriv_apply, conjIfOdd_succ, map_mul, map_mul,
      hconj, ← innerCubeProd_const f (x + h 0) (fun i => h i.succ),
      ← innerCubeProd_const f x (fun i => h i.succ)]
    unfold innerCubeProd
    simp_rw [Finset.card_filter, Fin.consEquiv_apply]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte,
      zero_add, add_comm 1, ← add_assoc, conjIfOdd_succ, map_prod]

/-- For `d ≥ 1`, the real part of `gowersNormPow d f` is nonnegative. -/
theorem gowersNormPow_re_nonneg {d : ℕ} (hd : 1 ≤ d) (f : V → ℂ) :
    0 ≤ (gowersNormPow d f).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  rw [gowersNormPow_succ_eq_expect_norm_sq, Complex.ofReal_re]
  positivity

/-- For `d ≥ 1`, `gowersNormPow d f` is a nonnegative real number embedded in `ℂ`, hence equals
`(‖gowersNormPow d f‖ : ℂ)`. -/
theorem gowersNormPow_eq_ofReal_norm {d : ℕ} (hd : 1 ≤ d) (f : V → ℂ) :
    gowersNormPow d f = (‖gowersNormPow d f‖ : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  rw [gowersNormPow_succ_eq_expect_norm_sq, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private theorem gowersNormPow_eq_expect (d : ℕ) (f : V → ℂ) :
    gowersNormPow d f = 𝔼 h : Fin d → V, 𝔼 x : V, iterMulDeriv h f x := by
  rw [gowersNormPow_eq]
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, div_div, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, pow_succ']

/-- Diagonal agreement: `gowersInner d` applied to the constant family `fun _ => f` equals
`gowersNormPow d f` for every `d : ℕ`. -/
theorem gowersInner_const (d : ℕ) (f : V → ℂ) :
    gowersInner d (fun _ => f) = gowersNormPow d f := by
  have hpull : (𝔼 h : Fin d → V, 𝔼 x : V, conjIfOdd d (iterMulDeriv h f x)) =
      conjIfOdd d (gowersNormPow d f) := by
    rw [gowersNormPow_eq_expect]
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  rw [gowersInner_eq_expect_cubeProd]
  simp_rw [innerCubeProd_const]
  rw [hpull]
  cases d with
  | zero => simp [conjIfOdd]
  | succ m =>
    rw [gowersNormPow_eq_ofReal_norm (Nat.succ_pos m) f]
    dsimp only [conjIfOdd]
    split_ifs <;> simp

/-- Product doubling identity for `dupCoord`: multiplying the face-norm products of
`dupCoord k false f` and `dupCoord k true f` squares the face-norm product of `f`. -/
private theorem prod_gowersNorm_dupCoord {d : ℕ} (k : Fin d) (f : (Fin d → Bool) → V → ℂ) :
    (∏ ω : Fin d → Bool, gowersNorm d (dupCoord k false f ω)) *
      (∏ ω : Fin d → Bool, gowersNorm d (dupCoord k true f ω)) =
    (∏ ω : Fin d → Bool, gowersNorm d (f ω)) ^ 2 := by
  have hside (b : Bool) :
      (∏ ω : Fin d → Bool, gowersNorm d (dupCoord k b f ω)) =
        (∏ ω' : {j : Fin d // j ≠ k} → Bool,
          gowersNorm d (f ((Equiv.funSplitAt k Bool).symm (b, ω')))) ^ 2 := by
    rw [← (Equiv.funSplitAt k Bool).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, sq]
    simp_rw [dupCoord_funSplitAt_symm]
  rw [hside false, hside true, ← mul_pow, ← (Equiv.funSplitAt k Bool).symm.prod_comp,
    Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]

/-- Induction core for Cauchy–Schwarz–Gowers: if `f` depends only on coordinates `< m`, then
`‖gowersInner d f‖ ≤ ∏ ω, gowersNorm d (f ω)`. -/
private theorem norm_gowersInner_le_of_prefix {d : ℕ} :
    ∀ (m : ℕ), m ≤ d →
      ∀ (f : (Fin d → Bool) → V → ℂ),
        (∀ ω₁ ω₂ : Fin d → Bool, (∀ i : Fin d, i.val < m → ω₁ i = ω₂ i) → f ω₁ = f ω₂) →
        ‖gowersInner d f‖ ≤ ∏ ω : Fin d → Bool, gowersNorm d (f ω)
  | 0, _, f, hdep => by
    have hf : f = fun _ => f (fun _ => false) :=
      funext fun ω => hdep ω (fun _ => false) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rw [hf, gowersInner_const, ← gowersNorm_pow_two_pow]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, le_rfl]
  | m + 1, hm, f, hdep => by
    let k : Fin d := ⟨m, hm⟩
    have hdep_dup (b : Bool) (ω₁ ω₂ : Fin d → Bool)
        (hEq : ∀ i : Fin d, i.val < m → ω₁ i = ω₂ i) :
        dupCoord k b f ω₁ = dupCoord k b f ω₂ := by
      refine hdep _ _ fun i hi => ?_
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, hEq i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Fin.val_ne_of_ne hik))]
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (Finset.prod_nonneg fun _ _ => gowersNorm_nonneg _ _) ?_
    rw [← prod_gowersNorm_dupCoord k f]
    exact (norm_gowersInner_sq_le_dupCoord k f).trans <|
      mul_le_mul (norm_gowersInner_le_of_prefix m (Nat.le_of_succ_le hm) _ (hdep_dup false))
        (norm_gowersInner_le_of_prefix m (Nat.le_of_succ_le hm) _ (hdep_dup true))
        (norm_nonneg _) (Finset.prod_nonneg fun _ _ => gowersNorm_nonneg _ _)

/-- **General Cauchy–Schwarz–Gowers inequality** [Gowers2001, Lemma 3.9]:
`‖⟨(f_ω)⟩_{U^d}‖ ≤ ∏_{ω ∈ {0,1}^d} ‖f_ω‖_{U^d}` for every `d : ℕ` and every finite abelian group
`V`. -/
theorem norm_gowersInner_le_prod_gowersNorm (d : ℕ) (f : (Fin d → Bool) → V → ℂ) :
    ‖gowersInner d f‖ ≤ ∏ ω : Fin d → Bool, gowersNorm d (f ω) :=
  norm_gowersInner_le_of_prefix d le_rfl f fun _ _ h =>
    congrArg f (funext fun i => h i i.isLt)

end GowersInnerAndCSG

section GowersNormAlgebra

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- `‖f‖_{U^0} = ‖𝔼_{x ∈ V} f(x)‖`. -/
theorem gowersNorm_order_zero (f : V → ℂ) :
    gowersNorm 0 f = ‖𝔼 x : V, f x‖ := by
  rw [gowersNorm_eq, gowersNormPow_eq]
  simp only [pow_zero, zero_add, pow_one, div_one, Real.rpow_one, Fintype.sum_unique,
    iterMulDeriv_zero, Fintype.expect_eq_sum_div_card]

/-- Expectation control: `‖𝔼_{x ∈ V} f(x)‖ ≤ ‖f‖_{U^d}` for every `d : ℕ`. -/
theorem norm_expect_le_gowersNorm (d : ℕ) (f : V → ℂ) :
    ‖𝔼 x : V, f x‖ ≤ gowersNorm d f := by
  rw [← gowersNorm_order_zero]
  exact gowersNorm_mono (Nat.zero_le d) f

/-- **Gowers triangle inequality** [Gowers2001]: `‖f + g‖_{U^d} ≤ ‖f‖_{U^d} + ‖g‖_{U^d}` for every
`d : ℕ` (seminorm for `d = 0, 1` and norm for `d ≥ 2`). -/
theorem gowersNorm_add_le (d : ℕ) (f g : V → ℂ) :
    gowersNorm d (f + g) ≤ gowersNorm d f + gowersNorm d g := by
  have hexpand :
      gowersInner d (fun _ => f + g) =
        ∑ c : (Fin d → Bool) → Bool, gowersInner d (fun ω => if c ω then f else g) := by
    simp only [gowersInner_eq_expect_cubeProd, innerCubeProd]
    simp_rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun x _ => ?_
    rw [← Fintype.prod_sum fun (ω : Fin d → Bool) (b : Bool) =>
      conjIfOdd (Finset.univ.filter fun i : Fin d => ω i = true).card
        ((if b then f else g) (x + ∑ i : Fin d, if ω i then h i else 0))]
    refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_bool, Pi.add_apply, map_add, ↓reduceIte, Bool.false_eq_true]
  refine le_of_pow_le_pow_left₀ (pow_ne_zero d two_ne_zero)
    (add_nonneg (gowersNorm_nonneg d f) (gowersNorm_nonneg d g)) ?_
  calc gowersNorm d (f + g) ^ (2 ^ d)
      = ‖∑ c : (Fin d → Bool) → Bool, gowersInner d (fun ω => if c ω then f else g)‖ := by
        rw [gowersNorm_pow_two_pow, ← gowersInner_const, hexpand]
    _ ≤ ∑ c : (Fin d → Bool) → Bool, ∏ ω, gowersNorm d (if c ω then f else g) :=
        (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => norm_gowersInner_le_prod_gowersNorm d _)
    _ = (gowersNorm d f + gowersNorm d g) ^ (2 ^ d) := by
        rw [← Fintype.prod_sum fun (_ : Fin d → Bool) (b : Bool) =>
          gowersNorm d (if b then f else g)]
        simp

omit [Fintype V] in
private theorem iterMulDeriv_const_succ :
    ∀ (m : ℕ) (c : ℂ) (h : Fin (m + 1) → V) (x : V),
      iterMulDeriv h (fun _ => c) x = ((‖c‖ ^ (2 ^ (m + 1)) : ℝ) : ℂ)
  | 0, c, _, _ => by
    simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, show (2 : ℕ) ^ (0 + 1) = 2 by decide]
  | m + 1, c, h, x => by
    rw [iterMulDeriv_succ, mulDeriv_apply, iterMulDeriv_const_succ, iterMulDeriv_const_succ,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, ← pow_mul, ← pow_succ]

/-- Homogeneity of Gowers uniformity norms: `‖c • f‖_{U^d} = ‖c‖ * ‖f‖_{U^d}`. -/
theorem gowersNorm_const_smul (d : ℕ) (c : ℂ) (f : V → ℂ) :
    gowersNorm d (c • f) = ‖c‖ * gowersNorm d f := by
  cases d with
  | zero =>
    simp only [gowersNorm_order_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect, norm_mul]
  | succ m =>
    refine (pow_left_inj₀ (gowersNorm_nonneg _ _)
      (mul_nonneg (norm_nonneg _) (gowersNorm_nonneg _ _))
      (pow_ne_zero (m + 1) two_ne_zero)).mp ?_
    rw [gowersNorm_pow_two_pow, mul_pow, gowersNorm_pow_two_pow, gowersNormPow_eq_expect,
      gowersNormPow_eq_expect]
    have hsmul (h : Fin (m + 1) → V) (x : V) :
        iterMulDeriv h (c • f) x = ((‖c‖ ^ (2 ^ (m + 1)) : ℝ) : ℂ) * iterMulDeriv h f x := by
      change iterMulDeriv h (fun y => c * f y) x = _
      rw [iterMulDeriv_mul, iterMulDeriv_const_succ]
    simp_rw [hsmul, ← Finset.mul_expect]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg c) _)]

/-- Negation invariance: `‖-f‖_{U^d} = ‖f‖_{U^d}`. -/
theorem gowersNorm_neg (d : ℕ) (f : V → ℂ) :
    gowersNorm d (-f) = gowersNorm d f := by
  simpa [neg_one_smul] using gowersNorm_const_smul d (-1 : ℂ) f

omit [Fintype V] in
private theorem iterMulDeriv_conj :
    ∀ {d : ℕ} (h : Fin d → V) (f : V → ℂ) (x : V),
      iterMulDeriv h (fun y => starRingEnd ℂ (f y)) x = starRingEnd ℂ (iterMulDeriv h f x)
  | 0, _, _, _ => by simp only [iterMulDeriv_zero]
  | _ + 1, h, f, x => by
    simp only [iterMulDeriv_succ, mulDeriv_apply, map_mul, Complex.conj_conj]
    rw [iterMulDeriv_conj (fun i => h i.succ), iterMulDeriv_conj (fun i => h i.succ),
      Complex.conj_conj]

/-- Complex-conjugation invariance: `‖conj ∘ f‖_{U^d} = ‖f‖_{U^d}`. -/
theorem gowersNorm_conj (d : ℕ) (f : V → ℂ) :
    gowersNorm d (fun x => starRingEnd ℂ (f x)) = gowersNorm d f := by
  rw [gowersNorm_eq, gowersNorm_eq, gowersNormPow_eq, gowersNormPow_eq]
  rw [← RCLike.norm_conj (K := ℂ) ((∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x) /
    ((Fintype.card V : ℂ) ^ (d + 1)))]
  congr 2
  simp only [map_div₀, map_sum, map_pow, map_natCast, iterMulDeriv_conj]

omit [Fintype V] in
private theorem iterMulDeriv_translate :
    ∀ {d : ℕ} (h : Fin d → V) (f : V → ℂ) (a x : V),
      iterMulDeriv h (fun y => f (y + a)) x = iterMulDeriv h f (x + a)
  | 0, _, _, _, _ => by simp only [iterMulDeriv_zero]
  | _ + 1, h, f, a, x => by
    simp only [iterMulDeriv_succ, mulDeriv_apply]
    rw [iterMulDeriv_translate (fun i => h i.succ), iterMulDeriv_translate (fun i => h i.succ),
      add_right_comm]

/-- Translation invariance: `‖x ↦ f (x + a)‖_{U^d} = ‖f‖_{U^d}`. -/
theorem gowersNorm_translate (d : ℕ) (f : V → ℂ) (a : V) :
    gowersNorm d (fun x => f (x + a)) = gowersNorm d f := by
  rw [gowersNorm_eq, gowersNorm_eq, gowersNormPow_eq, gowersNormPow_eq]
  congr 3
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [iterMulDeriv_translate]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- Zero function has vanishing Gowers uniformity norm: `‖0‖_{U^d} = 0`. -/
@[simp]
theorem gowersNorm_zero (d : ℕ) :
    gowersNorm d (0 : V → ℂ) = 0 := by
  simpa [zero_smul] using gowersNorm_const_smul d (0 : ℂ) (0 : V → ℂ)

/-- Constant functions satisfy `‖fun _ => c‖_{U^d} = ‖c‖` for every `d : ℕ`. -/
theorem gowersNorm_const (d : ℕ) (c : ℂ) :
    gowersNorm d (fun _ : V => c) = ‖c‖ := by
  cases d with
  | zero => simp [gowersNorm_order_zero]
  | succ m =>
    refine (pow_left_inj₀ (gowersNorm_nonneg _ _) (norm_nonneg _)
      (pow_ne_zero (m + 1) two_ne_zero)).mp ?_
    rw [gowersNorm_pow_two_pow, gowersNormPow_eq_expect]
    simp only [iterMulDeriv_const_succ, Fintype.expect_const, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg c) _)]

omit [Fintype V] in
private theorem norm_iterMulDeriv_le :
    ∀ {d : ℕ} (h : Fin d → V) {f : V → ℂ} {M : ℝ},
      (∀ x : V, ‖f x‖ ≤ M) → ∀ x : V, ‖iterMulDeriv h f x‖ ≤ M ^ (2 ^ d)
  | 0, _, _, _, hf, x => by simpa [iterMulDeriv_zero] using hf x
  | d + 1, h, f, M, hf, x => by
    rw [iterMulDeriv_succ, mulDeriv_apply, norm_mul, RCLike.norm_conj, pow_succ, pow_mul, sq]
    exact mul_le_mul (norm_iterMulDeriv_le (fun i => h i.succ) hf (x + h 0))
      (norm_iterMulDeriv_le (fun i => h i.succ) hf x) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg (f 0)).trans (hf 0)) _)

/-- Uniform `L^∞` upper bound: if `‖f x‖ ≤ M` for all `x`, then `‖f‖_{U^d} ≤ M`. -/
theorem gowersNorm_le_of_norm_le (d : ℕ) {f : V → ℂ} {M : ℝ} (hf : ∀ x : V, ‖f x‖ ≤ M) :
    gowersNorm d f ≤ M := by
  refine le_of_pow_le_pow_left₀ (pow_ne_zero d two_ne_zero) ((norm_nonneg (f 0)).trans (hf 0)) ?_
  rw [gowersNorm_pow_two_pow, gowersNormPow_eq_expect]
  exact (RCLike.norm_expect_le (K := ℝ)).trans <|
    Finset.expect_le Finset.univ_nonempty fun h _ =>
      (RCLike.norm_expect_le (K := ℝ)).trans <|
        Finset.expect_le Finset.univ_nonempty fun x _ => norm_iterMulDeriv_le h hf x

/-- Every `1`-bounded function satisfies `‖f‖_{U^d} ≤ 1`. -/
theorem gowersNorm_le_one_of_norm_le_one (d : ℕ) {f : V → ℂ} (hf : ∀ x : V, ‖f x‖ ≤ 1) :
    gowersNorm d f ≤ 1 :=
  gowersNorm_le_of_norm_le d hf

/-- **Non-degeneracy of Gowers uniformity norms (`d ≥ 2`):** `‖f‖_{U^d} = 0` iff `f = 0`.
Together with `gowersNorm_nonneg`, `gowersNorm_const_smul`, and `gowersNorm_add_le`, this shows
that `gowersNorm d` is a genuine norm on `V → ℂ` for every `d ≥ 2`. -/
theorem gowersNorm_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (f : V → ℂ) :
    gowersNorm d f = 0 ↔ f = 0 := by
  refine ⟨fun h0 => ?_, fun h => h ▸ gowersNorm_zero d⟩
  have h2 : gowersNorm 2 f = 0 :=
    le_antisymm ((gowersNorm_mono hd f).trans h0.le) (gowersNorm_nonneg 2 f)
  have hpow : ‖gowersNormPow 2 f‖ = 0 := by
    rw [← gowersNorm_pow_two_pow, h2, zero_pow (by decide)]
  rw [gowersNormPow_succ_eq_expect_norm_sq 1 f, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_eq_zero_iff] at hpow
  have h0term := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    (hpow.resolve_right (by positivity)) (fun _ => 0) (Finset.mem_univ _)
  simp only [sq_eq_zero_iff, norm_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero,
    Fintype.card_ne_zero, or_false, iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply,
    add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero] at h0term
  funext x
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0term x
    (Finset.mem_univ x)

end GowersNormAlgebra

section PolynomialPhaseInvariance

private theorem addChar_conj_eq_neg {G : Type*} [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) (g : G) :
    starRingEnd ℂ (ψ g) = ψ (-g) := by
  rw [AddChar.map_neg_eq_inv]
  exact (RCLike.inv_eq_conj (hψ g)).symm

/-- Multiplicative derivative of a unitary additive-character phase `x ↦ ψ(P(x))` equals
`ψ(fwdDiff h P x)`. -/
theorem mulDeriv_addChar_comp {V G : Type*} [AddCommMonoid V] [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) (h : V) (P : V → G) (x : V) :
    mulDeriv h (fun y => ψ (P y)) x = ψ (fwdDiff h P x) := by
  rw [mulDeriv_apply, fwdDiff, sub_eq_add_neg, AddChar.map_add_eq_mul, addChar_conj_eq_neg ψ hψ]

/-- Iterated multiplicative derivative of a unitary additive-character phase `x ↦ ψ(P(x))` equals
`ψ(iterAddDeriv h P x)`. -/
theorem iterMulDeriv_addChar_comp {V G : Type*} [AddCommMonoid V] [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) :
    ∀ {d : ℕ} (h : Fin d → V) (P : V → G) (x : V),
      iterMulDeriv h (fun y => ψ (P y)) x = ψ (iterAddDeriv h P x)
  | 0, _, _, _ => by simp only [iterMulDeriv_zero, iterAddDeriv_zero]
  | _ + 1, h, P, x => by
    rw [iterMulDeriv_succ, iterAddDeriv_succ, ← mulDeriv_addChar_comp ψ hψ]
    exact congrFun (congrArg (mulDeriv (h 0))
      (funext (iterMulDeriv_addChar_comp ψ hψ (fun i => h i.succ) P))) x

/-- If `iterAddDeriv h P` vanishes identically, multiplying `f` by the unitary phase `ψ ∘ P`
leaves `iterMulDeriv h f` unchanged. -/
theorem iterMulDeriv_mul_phase {V G : Type*} [AddCommMonoid V] [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) {d : ℕ} (h : Fin d → V)
    (f : V → ℂ) (P : V → G) (hP : ∀ x : V, iterAddDeriv h P x = 0) :
    iterMulDeriv h (fun x => f x * ψ (P x)) = iterMulDeriv h f := by
  funext x
  rw [iterMulDeriv_mul, iterMulDeriv_addChar_comp ψ hψ, hP x, AddChar.map_zero_eq_one, mul_one]

/-- Polynomial phase invariance for `gowersNormPow`: multiplying `f` by any unitary phase `ψ ∘ P`
whose `d`-fold iterated additive derivative vanishes preserves `gowersNormPow d`. -/
theorem gowersNormPow_mul_phase {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) {d : ℕ} (f : V → ℂ) (P : V → G)
    (hP : ∀ (h : Fin d → V) (x : V), iterAddDeriv h P x = 0) :
    gowersNormPow d (fun x => f x * ψ (P x)) = gowersNormPow d f := by
  simp only [gowersNormPow_eq]
  simp_rw [fun h => congrFun (iterMulDeriv_mul_phase ψ hψ h f P (hP h))]

/-- **Polynomial phase invariance for `gowersNorm`:** multiplying `f` by any unitary character
phase `ψ ∘ P` with vanishing `d`-fold `iterAddDeriv` preserves `‖f‖_{U^d}`. -/
theorem gowersNorm_mul_phase {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G]
    (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) {d : ℕ} (f : V → ℂ) (P : V → G)
    (hP : ∀ (h : Fin d → V) (x : V), iterAddDeriv h P x = 0) :
    gowersNorm d (fun x => f x * ψ (P x)) = gowersNorm d f := by
  rw [gowersNorm_eq, gowersNorm_eq, gowersNormPow_mul_phase ψ hψ f P hP]

/-- **Phase correlation bound:** `‖𝔼_{x ∈ V} f(x) conj(ψ(P(x)))‖ ≤ ‖f‖_{U^d}` whenever `P` has
vanishing `d`-fold iterated additive derivative. -/
theorem norm_expect_mul_phase_le_gowersNorm {V G : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup G] (ψ : AddChar G ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) {d : ℕ}
    (f : V → ℂ) (P : V → G) (hP : ∀ (h : Fin d → V) (x : V), iterAddDeriv h P x = 0) :
    ‖𝔼 x : V, f x * starRingEnd ℂ (ψ (P x))‖ ≤ gowersNorm d f := by
  have hrew : (fun x : V => f x * starRingEnd ℂ (ψ (P x))) = fun x => f x * ψ ((-P) x) :=
    funext fun x => by rw [Pi.neg_apply, addChar_conj_eq_neg ψ hψ]
  rw [hrew]
  exact (norm_expect_le_gowersNorm d _).trans_eq <|
    gowersNorm_mul_phase ψ hψ f (-P) fun h x => by
      rw [iterAddDeriv_neg, Pi.neg_apply, hP h x, neg_zero]

private theorem iterAddDeriv_finset_sum {V G ι : Type*} [AddCommMonoid V] [AddCommGroup G]
    (s : Finset ι) :
    ∀ {d : ℕ} (h : Fin d → V) (g : ι → V → G),
      iterAddDeriv h (fun x => ∑ i ∈ s, g i x) = fun x => ∑ i ∈ s, iterAddDeriv h (g i) x
  | 0, _, _ => by simp only [iterAddDeriv_zero]
  | _ + 1, h, g => by
    rw [iterAddDeriv_succ, iterAddDeriv_finset_sum s (fun i => h i.succ) g,
      show (fun x => ∑ i ∈ s, iterAddDeriv (fun j => h j.succ) (g i) x) =
        ∑ i ∈ s, iterAddDeriv (fun j => h j.succ) (g i) from
          funext fun _ => (Finset.sum_apply _ _ _).symm,
      fwdDiff_finsetSum]
    funext x
    simp only [Finset.sum_apply, iterAddDeriv_succ]

/-- Over any commutative ring `R`, the `d`-fold iterated additive derivative annihilates every
monomial `x ↦ x ^ k` of degree `k < d`. -/
theorem iterAddDeriv_pow_eq_zero {R : Type*} [CommRing R] :
    ∀ {d k : ℕ}, k < d → ∀ (h : Fin d → R), iterAddDeriv h (fun x : R => x ^ k) = 0
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | d + 1, 0, _, h => by simpa only [pow_zero] using iterAddDeriv_const h (1 : R)
  | d + 1, k + 1, hk, h => by
    rw [iterAddDeriv_succ, ← iterAddDeriv_fwdDiff]
    have hexpand : fwdDiff (h 0) (fun x : R => x ^ (k + 1)) =
        fun x : R => ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (k + 1) j : R) * h 0 ^ (k + 1 - j)) • x ^ j := funext fun x => by
      rw [fwdDiff, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
        Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eq_mul]
      ring
    rw [hexpand, iterAddDeriv_finset_sum]
    funext x
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjd : j < d :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.lt_of_succ_lt_succ hk)
    change iterAddDeriv (fun i => h i.succ)
        (((Nat.choose (k + 1) j : R) * h 0 ^ (k + 1 - j)) • fun y : R => y ^ j) x = 0
    rw [iterAddDeriv_const_smul, iterAddDeriv_pow_eq_zero hjd, smul_zero, Pi.zero_apply]

end PolynomialPhaseInvariance

section FiniteAbelianFourierAndU2Inverse

variable {V : Type*} [AddCommGroup V] [Fintype V]

private theorem gowersNormPow_two_eq_expect_mulDeriv (f : V → ℂ) :
    gowersNormPow 2 f = ((𝔼 d : V, ‖𝔼 x : V, mulDeriv d f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersNormPow_succ_eq_expect_norm_sq 1 f]
  congr 1
  simp only [pow_one, Fintype.expect_eq_sum_div_card]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun h => ?_
  simp only [iterMulDeriv_succ, iterMulDeriv_zero, Equiv.funUnique_apply, Fin.eq_zero default]

/-- `U^2` norm fourth-power formula on a finite abelian group:
`‖f‖_{U^2}^4 = 𝔼 d, ‖𝔼 x, mulDeriv d f x‖ ^ 2`. -/
theorem gowersNorm_two_pow_four_eq_expect_mulDeriv (f : V → ℂ) :
    gowersNorm 2 f ^ 4 = 𝔼 d : V, ‖𝔼 x : V, mulDeriv d f x‖ ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, gowersNorm_pow_two_pow,
    gowersNormPow_two_eq_expect_mulDeriv, Complex.norm_real,
    Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]

/-- **Exact `U^2` = Fourier `L^4` identity** over any finite abelian group `V` (`ℂ`-valued form):
`gowersNormPow 2 f = ∑_{χ ∈ V̂} ‖f̂(χ)‖⁴`. -/
theorem gowersNormPow_two_eq_sum_fourier_pow_four (f : V → ℂ) :
    gowersNormPow 2 f = ((∑ χ : AddChar V ℂ, ‖fourierCoeff f χ‖ ^ 4 : ℝ) : ℂ) := by
  rw [gowersNormPow_two_eq_expect_mulDeriv,
    ← sum_norm_sq_fourierCoeff (fun h => 𝔼 x, mulDeriv h f x)]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  have hg : (fun h : V => 𝔼 x : V, mulDeriv h f x) =
      fun h => ∑ ψ : AddChar V ℂ, ((‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) * ψ h := funext fun h => by
    simpa only [mulDeriv_apply, add_zero, AddChar.map_zero_eq_one, map_one, mul_one] using
      expect_translate_mul_conj f h 0
  rw [hg, fourierCoeff_sum_mul_char, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  ring

/-- Real-valued exact `U^2` = Fourier `L^4` identity:
`‖f‖_{U^2}^4 = ∑_{χ ∈ V̂} ‖f̂(χ)‖⁴`. -/
theorem gowersNorm_two_pow_four_eq_sum_fourier_pow_four (f : V → ℂ) :
    gowersNorm 2 f ^ 4 = ∑ χ : AddChar V ℂ, ‖fourierCoeff f χ‖ ^ 4 := by
  change gowersNorm 2 f ^ (2 ^ 2) = _
  rw [gowersNorm_pow_two_pow, gowersNormPow_two_eq_sum_fourier_pow_four, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]

/-- Every additive character `χ : AddChar V ℂ` has unit `U^2` norm `‖χ‖_{U^2} = 1`. -/
theorem gowersNorm_two_addChar (χ : AddChar V ℂ) :
    gowersNorm 2 (fun x => χ x) = 1 := by
  refine (pow_left_inj₀ (gowersNorm_nonneg 2 _) zero_le_one (by decide : 4 ≠ 0)).mp ?_
  rw [gowersNorm_two_pow_four_eq_sum_fourier_pow_four, one_pow]
  simp only [fourierCoeff_char, apply_ite norm, norm_one, norm_zero,
    apply_ite (· ^ 4), one_pow, zero_pow (by decide : 4 ≠ 0), Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

omit [Fintype V] in
private theorem iterAddDeriv_id_eq_zero :
    ∀ {d : ℕ}, 2 ≤ d → ∀ (h : Fin d → V) (x : V), iterAddDeriv h (id : V → V) x = 0
  | 0, hd, _, _ => absurd hd (by decide)
  | 1, hd, _, _ => absurd hd (by decide)
  | 2, _, h, x => by
    simp only [iterAddDeriv_succ, iterAddDeriv_zero, fwdDiff, id_eq]
    abel
  | d + 3, _, h, x => by
    rw [iterAddDeriv_succ, fwdDiff]
    simp only [iterAddDeriv_id_eq_zero (by omega : 2 ≤ d + 2), sub_self]

/-- Linear phase invariance (`d ≥ 2`): multiplying `f` by any additive character `χ : AddChar V ℂ`
preserves `‖f‖_{U^d}`. -/
theorem gowersNorm_mul_addChar {d : ℕ} (hd : 2 ≤ d) (f : V → ℂ) (χ : AddChar V ℂ) :
    gowersNorm d (fun x => f x * χ x) = gowersNorm d f :=
  gowersNorm_mul_phase χ χ.norm_apply f id (iterAddDeriv_id_eq_zero hd)

/-- Every Fourier coefficient is bounded by every Gowers norm of order `d ≥ 2`:
`‖f̂(χ)‖ ≤ ‖f‖_{U^d}` (converse to the `U^2` inverse theorem). -/
theorem norm_fourierCoeff_le_gowersNorm {d : ℕ} (hd : 2 ≤ d) (f : V → ℂ)
    (χ : AddChar V ℂ) :
    ‖fourierCoeff f χ‖ ≤ gowersNorm d f := by
  rw [fourierCoeff_apply]
  exact norm_expect_mul_phase_le_gowersNorm χ χ.norm_apply f id (iterAddDeriv_id_eq_zero hd)

/-- **Exact `U^2` inverse inequality (division-free master form):** for every `f : V → ℂ` on a
finite abelian group `V`, there exists a character `χ : AddChar V ℂ` such that
`‖f‖_{U^2}^4 ≤ ‖f̂(χ)‖² · 𝔼_{x ∈ V} ‖f(x)‖²`. -/
theorem exists_addChar_gowersNorm_two_pow_four_le (f : V → ℂ) :
    ∃ χ : AddChar V ℂ,
      gowersNorm 2 f ^ 4 ≤ ‖fourierCoeff f χ‖ ^ 2 * 𝔼 x : V, ‖f x‖ ^ 2 := by
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (AddChar V ℂ))
    (fun ψ => ‖fourierCoeff f ψ‖) Finset.univ_nonempty
  refine ⟨χ, ?_⟩
  rw [gowersNorm_two_pow_four_eq_sum_fourier_pow_four, ← sum_norm_sq_fourierCoeff f, Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ => ?_
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  gcongr
  exact hmax ψ (Finset.mem_univ ψ)

/-- **Exact `U^2` inverse theorem (`L^2`-normalized form):** for every nonzero `f : V → ℂ` on a
finite abelian group `V`, there exists a character `χ : AddChar V ℂ` with
`‖f̂(χ)‖ ≥ ‖f‖_{U^2}² / √(𝔼_{x ∈ V} ‖f(x)‖²)`. -/
theorem exists_fourierCoeff_ge_of_gowersNorm_two {f : V → ℂ} (hf : f ≠ 0) :
    ∃ χ : AddChar V ℂ,
      gowersNorm 2 f ^ 2 / Real.sqrt (𝔼 x : V, ‖f x‖ ^ 2) ≤ ‖fourierCoeff f χ‖ := by
  have hL2_pos : 0 < 𝔼 x : V, ‖f x‖ ^ 2 :=
    Fintype.expect_sq_pos (f := fun x => ‖f x‖) fun h =>
      hf <| funext fun x => norm_eq_zero.mp (congrFun h x)
  obtain ⟨χ, hχ⟩ := exists_addChar_gowersNorm_two_pow_four_le f
  refine ⟨χ, (div_le_iff₀ (Real.sqrt_pos.mpr hL2_pos)).mpr <|
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  rw [mul_pow, Real.sq_sqrt hL2_pos.le, ← pow_mul]
  exact hχ

/-- **Exact `U^2` inverse theorem (`L^2`-bounded form):** whenever `𝔼_{x ∈ V} ‖f(x)‖² ≤ 1`
(in particular whenever `∀ x, ‖f x‖ ≤ 1`), there exists a character `χ : AddChar V ℂ` with
`‖f̂(χ)‖ ≥ ‖f‖_{U^2}²`. -/
theorem exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one {f : V → ℂ}
    (hL2 : 𝔼 x : V, ‖f x‖ ^ 2 ≤ 1) :
    ∃ χ : AddChar V ℂ, gowersNorm 2 f ^ 2 ≤ ‖fourierCoeff f χ‖ := by
  obtain ⟨χ, hχ⟩ := exists_addChar_gowersNorm_two_pow_four_le f
  refine ⟨χ, le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_⟩
  rw [← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
  exact hχ.trans (mul_le_of_le_one_right (sq_nonneg _) hL2)

end FiniteAbelianFourierAndU2Inverse

end Cslib.Fourier
