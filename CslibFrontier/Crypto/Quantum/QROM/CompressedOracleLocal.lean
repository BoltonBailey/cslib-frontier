/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleRange
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict

/-!
# Single-Slot Compression Unitary and Stability Lemma

This module constructs Zhandry's single-slot Householder compression involution `localDecomp` on
`ℂ^{Option Y}` and the single-slot compressed phase oracle `compPhaseStep`, proving the single-slot
recording error bound and the Master Single-Slot Compressed-Oracle Stability Lemma.

## Main definitions

* `Cslib.Crypto.QROM.uniformSome`, `Cslib.Crypto.QROM.decompDiff`: uniform superposition `|+⟩` over
  populated entries `some y` and the Householder reflection axis `|none⟩ - |+⟩`.
* `Cslib.Crypto.QROM.localDecomp`: single-slot Householder compression involution on `ℂ^{Option Y}`
  exchanging `|none⟩` and `|+⟩ = |Y|^{-1/2} ∑_y |some y⟩`.
* `Cslib.Crypto.QROM.phaseOpt`, `Cslib.Crypto.QROM.compPhaseStep`: diagonal phase unitary on
  `Option Y` and single-slot compressed phase oracle `localDecomp ∘ phaseOpt R u ∘ localDecomp`.

## Main results

* `Cslib.Crypto.QROM.norm_sq_projOutcomes_ne_localDecomp_ket_some`: single-slot recording error
  `‖P_{≠ some y} (localDecomp |some y⟩)‖² ≤ 2 / |Y|`.
* `Cslib.Crypto.QROM.norm_sq_projOutcomes_ne_compPhaseStep_ket_some`: off-diagonal transition bound
  `‖P_{≠ some y₀} (compPhaseStep R u |some y₀⟩)‖² ≤ 6 / |Y|`.
* `Cslib.Crypto.QROM.compPhaseStep_transition_norm_le`: Master Single-Slot Stability Lemma
  `‖P_P (compPhaseStep R u ψ)‖ ≤ √(6 * |F| / |Y|) * ‖ψ‖`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Section 4.1 (`Comp_x`), PDF p. 9; Section 4.3, Lemma 4.3, Figure 1,
  and eq. (8), PDF pp. 11-12; Section 5.2.1, Theorem 5.17, PDF p. 17).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Single-slot compression unitary `localDecomp` -/

section LocalDecomp

variable (Y : Type*) [Fintype Y]

/-- Uniform superposition `|+⟩ = |Y|^{-1/2} ∑_{y : Y} |some y⟩` over populated database entries. -/
noncomputable def uniformSome : EuclideanSpace ℂ (Option Y) :=
  WithLp.toLp 2 fun d =>
    match d with
    | none => 0
    | some _ => (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)

/-- Value of `uniformSome Y` at `none`. -/
@[simp] theorem uniformSome_apply_none : (uniformSome Y).ofLp none = 0 := by rfl

/-- Value of `uniformSome Y` at `some y`. -/
@[simp] theorem uniformSome_apply_some (y : Y) :
    (uniformSome Y).ofLp (some y) = (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by rfl

/-- `uniformSome Y` is a unit vector for nonempty `Y`. -/
theorem norm_uniformSome [Nonempty Y] : ‖uniformSome Y‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp [Real.sq_sqrt (Nat.cast_nonneg _)]

variable [DecidableEq Y]

/-- `|none⟩` and `uniformSome Y` are orthogonal. -/
theorem inner_ket_none_uniformSome :
    inner ℂ (ket (none : Option Y)) (uniformSome Y) = 0 := by
  simp [ket, EuclideanSpace.inner_single_left]

/-- `uniformSome Y` and `|none⟩` are orthogonal. -/
theorem inner_uniformSome_ket_none :
    inner ℂ (uniformSome Y) (ket (none : Option Y)) = 0 := by
  rw [← inner_conj_symm, inner_ket_none_uniformSome, map_zero]

/-- Reflection axis `|none⟩ - |+⟩` of norm squared `2`. -/
noncomputable def decompDiff : EuclideanSpace ℂ (Option Y) :=
  ket (none : Option Y) - uniformSome Y

/-- Defining formula for `decompDiff Y`. -/
theorem decompDiff_eq : decompDiff Y = ket (none : Option Y) - uniformSome Y := by
  rfl

/-- `⟨decompDiff Y, decompDiff Y⟩ = 2`. -/
theorem inner_decompDiff_self [Nonempty Y] : inner ℂ (decompDiff Y) (decompDiff Y) = 2 := by
  rw [decompDiff_eq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_ket_none_uniformSome, inner_uniformSome_ket_none, inner_self_eq_norm_sq_to_K,
    norm_ket, norm_uniformSome]
  norm_num

/-- **Zhandry's single-slot compression involution (`localDecomp`)**: the Householder reflection
`ψ ↦ ψ - ⟨|none⟩ - |+⟩, ψ⟩ • (|none⟩ - |+⟩)` exchanging `|none⟩ ↔ |+⟩` and fixing their orthogonal
complement. -/
noncomputable def localDecomp [Nonempty Y] :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) where
  toFun ψ := ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y
  invFun ψ := ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y
  map_add' ψ₁ ψ₂ := by
    rw [inner_add_right, add_smul]
    abel
  map_smul' c ψ := by
    simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
  left_inv ψ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_decompDiff_self]
    module
  right_inv ψ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_decompDiff_self]
    module
  norm_map' ψ := by
    have hd : ‖decompDiff Y‖ ^ 2 = 2 := by
      have h := congrArg RCLike.re (inner_decompDiff_self Y)
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, RCLike.re_to_complex] at h
      simpa using h
    have hre : RCLike.re (inner ℂ ψ (inner ℂ (decompDiff Y) ψ • decompDiff Y)) =
        ‖inner ℂ (decompDiff Y) ψ‖ ^ 2 := by
      rw [inner_smul_right, RCLike.re_to_complex, ← inner_conj_symm ψ (decompDiff Y),
        Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y‖ ^ 2 = ‖ψ‖ ^ 2
    rw [@norm_sub_sq ℂ, norm_smul, mul_pow, hd, hre]
    ring

variable [Nonempty Y]

/-- Explicit formula for `localDecomp Y ψ`. -/
theorem localDecomp_apply_eq (ψ : EuclideanSpace ℂ (Option Y)) :
    localDecomp Y ψ = ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y := by
  rfl

/-- `localDecomp Y` is its own inverse. -/
@[simp] theorem localDecomp_symm_eq : (localDecomp Y).symm = localDecomp Y := by
  rfl

/-- `localDecomp Y` is involutive. -/
@[simp] theorem localDecomp_involutive (ψ : EuclideanSpace ℂ (Option Y)) :
    localDecomp Y (localDecomp Y ψ) = ψ :=
  (localDecomp Y).left_inv ψ

/-- `localDecomp Y` is self-adjoint. -/
theorem inner_localDecomp (φ ψ : EuclideanSpace ℂ (Option Y)) :
    inner ℂ φ (localDecomp Y ψ) = inner ℂ (localDecomp Y φ) ψ := by
  simpa only [localDecomp_involutive] using (localDecomp Y).inner_map_map (localDecomp Y φ) ψ

/-- `localDecomp Y` maps `|none⟩` to `|+⟩`. -/
@[simp] theorem localDecomp_ket_none :
    localDecomp Y (ket (none : Option Y)) = uniformSome Y := by
  simp [localDecomp_apply_eq, decompDiff_eq, inner_sub_left, inner_self_eq_norm_sq_to_K,
    inner_uniformSome_ket_none]

/-- `localDecomp Y` maps `|+⟩` to `|none⟩`. -/
@[simp] theorem localDecomp_uniformSome :
    localDecomp Y (uniformSome Y) = ket (none : Option Y) := by
  rw [← localDecomp_ket_none, localDecomp_involutive]

/-- `localDecomp Y` fixes any vector orthogonal to both `|none⟩` and `|+⟩`. -/
theorem localDecomp_of_orth {v : EuclideanSpace ℂ (Option Y)}
    (h1 : inner ℂ (ket (none : Option Y)) v = 0) (h2 : inner ℂ (uniformSome Y) v = 0) :
    localDecomp Y v = v := by
  rw [localDecomp_apply_eq, decompDiff_eq, inner_sub_left, h1, h2, sub_self, zero_smul, sub_zero]

/-- Explicit action of `localDecomp Y` on `|some y⟩`. -/
theorem localDecomp_ket_some (y : Y) :
    localDecomp Y (ket (some y)) =
      ket (some y) + (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) • decompDiff Y := by
  simp [localDecomp_apply_eq, decompDiff_eq, inner_sub_left, ket,
    EuclideanSpace.inner_single_right, sub_neg_eq_add]

/-- **Single-slot Zhandry Recording Error**: applying `localDecomp` to `|some y⟩` places squared
norm at most `2 / |Y|` on basis states other than `|some y⟩`. -/
theorem norm_sq_projOutcomes_ne_localDecomp_ket_some (y : Y) :
    ‖projOutcomes (· ≠ some y) (localDecomp Y (ket (some y)))‖ ^ 2 ≤
      2 / (Fintype.card Y : ℝ) := by
  have hdiag : (localDecomp Y (ket (some y))).ofLp (some y) =
      ((1 - (Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [localDecomp_ket_some, decompDiff_eq, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), sub_eq_add_neg]
  rw [norm_projOutcomes_sq,
    show univ.filter (· ≠ some y) = ({some y} : Finset (Option Y))ᶜ from
      Finset.ext fun _ => by simp,
    measureProb_compl, (localDecomp Y).norm_map, norm_ket, one_pow, measureProb, sum_singleton,
    hdiag, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
  nlinarith [sq_nonneg ((Fintype.card Y : ℝ)⁻¹)]

end LocalDecomp

/-! ### Compressed phase step & Master Single-Slot Stability Lemma -/

section CompPhaseStep

variable {Y : Type*} [Fintype Y] [AddCommGroup Y] (R : QromRange Y)

/-- Diagonal phase unitary on `Option Y` for frequency `u : Y`: `none ↦ 1`, `some h ↦ R.char u h`.
-/
noncomputable def phaseOpt (u : Y) :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) where
  toFun ψ := WithLp.toLp 2 fun d =>
    match d with
    | none => ψ.ofLp none
    | some h => R.char u h * ψ.ofLp (some h)
  invFun ψ := WithLp.toLp 2 fun d =>
    match d with
    | none => ψ.ofLp none
    | some h => star (R.char u h) * ψ.ofLp (some h)
  map_add' ψ₁ ψ₂ := by
    ext d
    cases d <;> simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    ext d
    cases d
    · rfl
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext d
    cases d with
    | none => rfl
    | some h =>
      change star (R.char u h) * (R.char u h * ψ.ofLp (some h)) = ψ.ofLp (some h)
      rw [← mul_assoc, R.star_char_mul_char, one_mul]
  right_inv ψ := by
    ext d
    cases d with
    | none => rfl
    | some h =>
      change R.char u h * (star (R.char u h) * ψ.ofLp (some h)) = ψ.ofLp (some h)
      rw [← mul_assoc, R.char_mul_star_char, one_mul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_option,
      Fintype.sum_option]
    congr 1
    exact sum_congr rfl fun h _ => by
      change ‖R.char u h * ψ.ofLp (some h)‖ ^ 2 = ‖ψ.ofLp (some h)‖ ^ 2
      simp only [norm_mul, R.norm_char, one_mul]

/-- Value of `phaseOpt R u ψ` at `none`. -/
@[simp] theorem phaseOpt_apply_none (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) :
    (phaseOpt R u ψ).ofLp none = ψ.ofLp none := by rfl

/-- Value of `phaseOpt R u ψ` at `some h`. -/
@[simp] theorem phaseOpt_apply_some (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) (h : Y) :
    (phaseOpt R u ψ).ofLp (some h) = R.char u h * ψ.ofLp (some h) := by rfl

/-- At frequency `u = 0`, `phaseOpt R 0` is the identity. -/
@[simp] theorem phaseOpt_zero (ψ : EuclideanSpace ℂ (Option Y)) :
    phaseOpt R 0 ψ = ψ := by
  ext (_ | h) <;> simp [R.char_zero_left]

/-- The inverse of `phaseOpt R u` is `phaseOpt R (-u)`. -/
theorem phaseOpt_symm_eq_neg (u : Y) : (phaseOpt R u).symm = phaseOpt R (-u) := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  ext (_ | h)
  · rfl
  · exact congrArg (· * ψ.ofLp (some h)) (R.char_neg_left u h)

private theorem inner_uniformSome_phaseOpt_uniformSome {u : Y} (hu : u ≠ 0) :
    inner ℂ (uniformSome Y) (phaseOpt R u (uniformSome Y)) = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [uniformSome_apply_none, uniformSome_apply_some, phaseOpt_apply_some,
    RCLike.inner_apply', map_zero, zero_mul, zero_add, Complex.conj_ofReal,
    mul_left_comm _ (R.char u _), ← sum_mul, R.sum_char_eq_zero u hu, zero_mul]

variable [DecidableEq Y]

/-- `phaseOpt R u` fixes `|none⟩`. -/
@[simp] theorem phaseOpt_ket_none (u : Y) :
    phaseOpt R u (ket (none : Option Y)) = ket (none : Option Y) := by
  ext (_ | h) <;> simp

/-- `phaseOpt R u` multiplies `|some h⟩` by `R.char u h`. -/
@[simp] theorem phaseOpt_ket_some (u h : Y) :
    phaseOpt R u (ket (some h)) = R.char u h • ket (some h) := by
  ext (_ | h')
  · simp
  · by_cases hh : h' = h <;> simp [hh]

/-- Single-slot compressed phase oracle `localDecomp ∘ phaseOpt R u ∘ localDecomp`. -/
noncomputable def compPhaseStep (u : Y) :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) :=
  (localDecomp Y).trans ((phaseOpt R u).trans (localDecomp Y))

/-- Unfolding lemma for `compPhaseStep R u ψ`. -/
theorem compPhaseStep_eq (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) :
    compPhaseStep R u ψ = localDecomp Y (phaseOpt R u (localDecomp Y ψ)) := by
  rfl

/-- At frequency `u = 0`, `compPhaseStep R 0` is the identity. -/
@[simp] theorem compPhaseStep_zero (ψ : EuclideanSpace ℂ (Option Y)) :
    compPhaseStep R 0 ψ = ψ := by
  simp only [compPhaseStep, LinearIsometryEquiv.trans_apply, phaseOpt_zero, localDecomp_involutive]

/-- The inverse of `compPhaseStep R u` is `compPhaseStep R (-u)`. -/
theorem compPhaseStep_symm_eq_neg (u : Y) :
    (compPhaseStep R u).symm = compPhaseStep R (-u) := by
  refine LinearIsometryEquiv.ext fun ψ => (compPhaseStep R u).injective ?_
  simp [compPhaseStep, ← phaseOpt_symm_eq_neg]

/-- Adjoint identity for `compPhaseStep`. -/
theorem inner_compPhaseStep (u : Y) (φ ψ : EuclideanSpace ℂ (Option Y)) :
    inner ℂ φ (compPhaseStep R u ψ) = inner ℂ (compPhaseStep R (-u) φ) ψ := by
  have h := (compPhaseStep R u).inner_map_map ((compPhaseStep R u).symm φ) ψ
  rwa [LinearIsometryEquiv.apply_symm_apply, compPhaseStep_symm_eq_neg] at h

private theorem compPhaseStep_ket_some_decomp {u : Y} (hu : u ≠ 0) (y₀ : Y) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    compPhaseStep R u (ket (some y₀)) =
      R.char u y₀ • ket (some y₀) +
        ((R.char u y₀ * c) • ket (none : Option Y) +
          ((1 - R.char u y₀) * c) • uniformSome Y -
          c • phaseOpt R u (uniformSome Y)) := by
  intro c
  have hv : localDecomp Y (phaseOpt R u (uniformSome Y)) = phaseOpt R u (uniformSome Y) :=
    localDecomp_of_orth Y (by simp [ket, EuclideanSpace.inner_single_left])
      (inner_uniformSome_phaseOpt_uniformSome R hu)
  simp only [c, compPhaseStep, LinearIsometryEquiv.trans_apply, localDecomp_ket_some, decompDiff_eq,
    map_add, map_smul, map_sub, phaseOpt_ket_some, phaseOpt_ket_none, localDecomp_ket_none, hv]
  module

/-- **Core Zhandry transition estimate**: for any frequency `u : Y` and any `y₀ : Y`, the component
of `compPhaseStep R u |some y₀⟩` off the diagonal `d ≠ some y₀` has squared norm at most
`6 / |Y|`. -/
theorem norm_sq_projOutcomes_ne_compPhaseStep_ket_some (u y₀ : Y) :
    ‖projOutcomes (· ≠ some y₀) (compPhaseStep R u (ket (some y₀)))‖ ^ 2 ≤
      6 / (Fintype.card Y : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [compPhaseStep_zero, norm_projOutcomes_sq, measureProb_ket, mem_filter, mem_univ,
      ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    positivity
  let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
  let v := phaseOpt R u (uniformSome Y)
  let w := (R.char u y₀ * c) • ket (none : Option Y) +
    ((1 - R.char u y₀) * c) • uniformSome Y - c • v
  have hproj : projOutcomes (· ≠ some y₀) (compPhaseStep R u (ket (some y₀))) =
      projOutcomes (· ≠ some y₀) w := by
    rw [show compPhaseStep R u (ket (some y₀)) = R.char u y₀ • ket (some y₀) + w from
        compPhaseStep_ket_some_decomp R hu y₀, map_add,
      show projOutcomes (· ≠ some y₀) (R.char u y₀ • ket (some y₀)) = 0 from
        PiLp.ext fun d => by by_cases hd : d = some y₀ <;> simp [hd], zero_add]
  have hnv : inner ℂ (ket (none : Option Y)) v = 0 := by
    simp [v, ket, EuclideanSpace.inner_single_left]
  have hw_sq : ‖w‖ ^ 2 = (2 + ‖1 - R.char u y₀‖ ^ 2) * (Fintype.card Y : ℝ)⁻¹ := by
    simp only [w, @norm_sub_sq ℂ, @norm_add_sq ℂ, inner_add_left, inner_smul_left,
      inner_smul_right, hnv, inner_ket_none_uniformSome, v,
      inner_uniformSome_phaseOpt_uniformSome R hu, mul_zero, add_zero, map_zero, sub_zero,
      norm_smul, norm_ket, norm_uniformSome, (phaseOpt R u).norm_map, mul_one, norm_mul,
      mul_pow, R.norm_char, one_pow, one_mul, c, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) (hproj ▸ norm_projOutcomes_le _ w) 2).trans ?_
  rw [hw_sq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [norm_sub_le (1 : ℂ) (R.char u y₀), norm_one (α := ℂ), R.norm_char u y₀,
      norm_nonneg (1 - R.char u y₀)]) (by positivity)

private theorem inner_projOutcomes_left_eq {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (φ ψ : EuclideanSpace ℂ ι) (hψ : ∀ x, ¬ p x → ψ.ofLp x = 0) :
    inner ℂ (projOutcomes p φ) ψ = inner ℂ φ ψ := by
  rw [← inner_projOutcomes_right]
  exact congrArg (inner ℂ φ) (PiLp.ext fun x => by by_cases hx : p x <;> simp [hx, hψ])

private theorem compPhaseStep_transition_of_bad_sub
    (P : Option Y → Prop) [DecidablePred P] (F : Finset Y)
    (hbad_sub : ∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ P d)
    (u : Y) (ψ : EuclideanSpace ℂ (Option Y))
    (hsupp : ∀ d : Option Y, P d → ψ.ofLp d = 0) :
    ‖projOutcomes P (compPhaseStep R u ψ)‖ ≤
      Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb]
  have hsub : univ.filter P ⊆ F.image Option.some := fun d hd => by
    by_contra hnot
    exact hbad_sub d (fun y hy hdy => hnot (mem_image.mpr ⟨y, hy, hdy.symm⟩)) (mem_filter.mp hd).2
  have hsum : ∑ d ∈ univ.filter P, ‖(compPhaseStep R u ψ).ofLp d‖ ^ 2 ≤
      ((univ.filter P).card : ℝ) * ((6 / (Fintype.card Y : ℝ)) * ‖ψ‖ ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨y₀, _, rfl⟩ := mem_image.mp (hsub hd)
    rw [show (compPhaseStep R u ψ).ofLp (some y₀) =
        inner ℂ (projOutcomes (· ≠ some y₀) (compPhaseStep R (-u) (ket (some y₀)))) ψ by
      rw [inner_projOutcomes_left_eq (· ≠ some y₀) _ ψ
        (by simpa using hsupp _ (mem_filter.mp hd).2), ← inner_compPhaseStep]
      simp [ket, EuclideanSpace.inner_single_left]]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans <|
      (mul_pow _ _ 2).trans_le <| mul_le_mul_of_nonneg_right
        (norm_sq_projOutcomes_ne_compPhaseStep_ket_some R (-u) y₀) (sq_nonneg _)
  have hcard : ((univ.filter P).card : ℝ) ≤ F.card :=
    Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)
  exact hsum.trans <| (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

/-- **Master Single-Slot Compressed-Oracle Stability Lemma**:
If `P : Option Y → Prop` is constant on `{d : Option Y | ∀ y ∈ F, d ≠ some y}`, then for every
frequency `u : Y` and every vector `ψ` supported on `{d | ¬ P d}`,
`‖projOutcomes P (compPhaseStep R u ψ)‖ ≤ √(6 * F.card / |Y|) * ‖ψ‖`. -/
theorem compPhaseStep_transition_norm_le
    (P : Option Y → Prop) [DecidablePred P] (F : Finset Y)
    (hstable :
      (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ P d) ∨
      (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → P d))
    (u : Y) (ψ : EuclideanSpace ℂ (Option Y))
    (hsupp : ∀ d : Option Y, P d → ψ.ofLp d = 0) :
    ‖projOutcomes P (compPhaseStep R u ψ)‖ ≤
      Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖ψ‖ := by
  rcases hstable with hbad_sub | hgood_sub
  · exact compPhaseStep_transition_of_bad_sub R P F hbad_sub u ψ hsupp
  · set φ := projOutcomes P (compPhaseStep R u ψ)
    have hdual := compPhaseStep_transition_of_bad_sub R (fun d => ¬ P d) F
      (fun d hd hnd => hnd (hgood_sub d hd)) (-u) φ fun d hd => by simp [φ, hd]
    have hself : inner ℂ φ φ =
        inner ℂ (projOutcomes (fun d => ¬ P d) (compPhaseStep R (-u) φ)) ψ := by
      rw [inner_projOutcomes_left_eq _ _ ψ (fun d hd => hsupp d (not_not.mp hd)),
        ← inner_compPhaseStep]
      dsimp only [φ]
      rw [inner_projOutcomes_right, projOutcomes_idem]
    have hsq : ‖φ‖ ^ 2 ≤ Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ * ‖ψ‖ := by
      rw [show ‖φ‖ ^ 2 = ‖inner ℂ (projOutcomes (fun d => ¬ P d) (compPhaseStep R (-u) φ)) ψ‖ by
        simpa [inner_self_eq_norm_sq_to_K] using congrArg norm hself]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdual (norm_nonneg _))
    nlinarith [show 0 ≤ Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖ψ‖ by positivity]

end CompPhaseStep

/-! ### Non-vacuity witnesses -/

/-- Non-vacuous `BitString 3` (`|Y| = 8`) single-slot recording and stability bounds `< 1`, and
`ZMod 7` (`|Y| = 7`) off-diagonal transition bound `< 1`. -/
private example :
    ‖projOutcomes (· ≠ some (0 : BitString 3))
        (localDecomp (BitString 3) (ket (some 0)))‖ ^ 2 < 1 ∧
    ‖projOutcomes (· = some (0 : BitString 3))
        (compPhaseStep (bitStringQromRange 3) (fun _ => true)
          (ket (none : Option (BitString 3))))‖ < 1 ∧
    ‖projOutcomes (· ≠ some (0 : ZMod 7))
        (compPhaseStep (zModQromRange 7) 1 (ket (some 0)))‖ ^ 2 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_sq_projOutcomes_ne_localDecomp_ket_some (BitString 3) 0).trans_lt
      (by norm_num [Cslib.BitString.card])
  · refine (compPhaseStep_transition_norm_le (bitStringQromRange 3) (· = some (0 : BitString 3)) {0}
      (Or.inl fun d hd hEq => hd 0 (mem_singleton_self 0) hEq) (fun _ => true)
      (ket (none : Option (BitString 3))) fun d hd => by simp [hd]).trans_lt ?_
    rw [norm_ket, mul_one, card_singleton]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num [Cslib.BitString.card])
  · exact (norm_sq_projOutcomes_ne_compPhaseStep_ket_some (zModQromRange 7) 1 0).trans_lt
      (by norm_num [ZMod.card])

end Cslib.Crypto.QROM
