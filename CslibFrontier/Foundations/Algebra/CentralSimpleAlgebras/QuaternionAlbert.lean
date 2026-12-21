/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.BrauerGroup
public import Mathlib.Algebra.QuaternionBasis

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Generalized Quaternion Algebras and Albert's Biquaternion Division Criterion

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
theory of generalized quaternion algebras `ℍ[K, a, b]` and A. A. Albert's (1932) biquaternion
criterion over an arbitrary field `K`:

1. **Central simplicity and reduced norm (`quaternionAlgebra_csa_and_norm_mul`):** for
   `(2 : K) ≠ 0` and `a, b ≠ 0`, `ℍ[K, a, b]` is a central simple `K`-algebra with multiplicative
   reduced norm `(x * star x).re`.
2. **Characteristic-`2` counterexample (`quaternionAlgebra_char_two_comm`):** `ℍ[ZMod 2, 1, 1]`
   is commutative and not central.
3. **Four-way division/split dichotomy (`quaternionAlgebra_four_way_dichotomy`):** `ℍ[K, a, b]` is
   a division ring iff its reduced norm is anisotropic iff `b` is not represented by `u² - a v²`
   iff `ℍ[K, a, b] ≇ₐ[K] M_2(K)`.
4. **Brauer 2-torsion, symmetry, Hilbert-symbol bilinearity, and `ℍ[ℚ]`
   (`quaternionAlgebra_brauer_two_torsion_and_bilinear`, `hamiltonRatQuat_brauer_ne_one`):**
   `[ℍ[K, a, b₁]] ^ 2 = 1`, `[ℍ[K, a, b₁]] = [ℍ[K, b₁, a]]`,
   `[ℍ[K, a, b₁ * b₂]] = [ℍ[K, a, b₁]] * [ℍ[K, a, b₂]]`, and `[ℍ[ℚ]] ≠ 1` in `BrauerGroup ℚ`.
5. **Albert's (1932) 6-variable biquaternion criterion (`albertBiquatForm`,
   `albert_biquaternion_division_iff`):** `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` is a division ring if and
   only if the 6-variable quadratic form
   `(a u₀² + b u₁² - a b u₂²) - (c u₃² + d u₄² - c d u₅²)` is anisotropic over `K`.

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.albertBiquatForm`: Albert's 6-variable quadratic form
  comparing squares of pure quaternions in `ℍ[K, a, b]` and `ℍ[K, c, d]`.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_csa_and_norm_mul`,
  `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_char_two_comm`,
  `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_four_way_dichotomy`,
  `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_brauer_two_torsion_and_bilinear`,
  `Cslib.Algebra.BrauerAndCentralSimple.hamiltonRatQuat_brauer_ne_one`,
  `Cslib.Algebra.BrauerAndCentralSimple.albert_biquaternion_division_iff`.

## Implementation notes

* `quatLift` is `protected` so `Frobenius.lean` reuses the anticommuting-generator lift into an
  arbitrary `K`-algebra.
* Conjugation-by-generator identities (`quat_conj_i`, `quat_conj_j`) keep the simplicity proof of
  `ℍ[K, a, b]` coordinate-light, and the coordinate-free expansion of `(x₀ + x₁ p)² - c (y₀ + p)²`
  via `quat_pure_sq` avoids large coordinate `simp` walls in Albert's criterion.
* `albert_biquaternion_division_iff` is structured into three mathematical stages:
  `albert_anisotropic_of_isDivisionRing` (`→`), `albert_commuting_pair_isotropic` (the pure
  commuting-pair identity inside `ℍ[K, a, b]`), and `albert_isDivisionRing_of_anisotropic` (`←`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators Quaternion

universe u v

/-! ### Quaternion arithmetic helpers -/

section QuaternionHelpers

variable {K : Type u} [CommRing K] {a b : K}

/-- Build a `K`-algebra homomorphism out of Mathlib's `ℍ[K,a,b]` from anticommuting generators
`I, J` with `I * I = a` and `J * J = b` via `QuaternionAlgebra.Basis.liftHom`. -/
@[expose] protected def quatLift {R : Type v} [Ring R] [Algebra K R]
    (I J : R) (hI : I * I = algebraMap K R a) (hJ : J * J = algebraMap K R b)
    (hIJ : J * I = -(I * J)) : ℍ[K,a,b] →ₐ[K] R :=
  QuaternionAlgebra.Basis.liftHom
    { i := I
      j := J
      k := I * J
      i_mul_i := by rw [hI, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
      j_mul_j := by rw [hJ, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hIJ, zero_smul, zero_sub] }

/-- Explicit coordinate formula for `(x * star x).re` in `ℍ[K, a, b]`. -/
private theorem quat_normSq_eq (x : ℍ[K,a,b]) :
    (x * star x).re = x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2 := by
  rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- Square of a pure quaternion `p` (`p.re = 0`) in `ℍ[K, a, b]`. -/
private theorem quat_pure_sq (p : ℍ[K,a,b]) (hp : p.re = 0) :
    p * p = algebraMap K (ℍ[K,a,b]) (a * p.imI ^ 2 + b * p.imJ ^ 2 - a * b * p.imK ^ 2) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hp] <;> ring

/-- Scalar coordinate equation for a pure quaternion `p` (`p.re = 0`) with `p * p = s`. -/
private theorem quat_pure_sq_re {s : K} {p : ℍ[K,a,b]} (hp : p.re = 0)
    (hsq : p * p = algebraMap K ℍ[K,a,b] s) :
    a * p.imI ^ 2 + b * p.imJ ^ 2 - a * b * p.imK ^ 2 = s := by
  have h := congrArg QuaternionAlgebra.re ((quat_pure_sq p hp).symm.trans hsq)
  simpa only [QuaternionAlgebra.algebraMap_eq] using h

/-- Orthogonal pure quaternions in `ℍ[K, a, b]` anticommute. -/
private theorem quat_pure_anticomm (p q : ℍ[K,a,b])
    (hp : p.re = 0) (hq : q.re = 0)
    (horth : a * p.imI * q.imI + b * p.imJ * q.imJ - a * b * p.imK * q.imK = 0) :
    p * q = -(q * p) := by
  ext
  · rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_mul, hp, hq]
    linear_combination 2 * horth
  all_goals
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, hp, hq]
    ring

/-- Conjugation by the `i`-generator `⟨0, 1, 0, 0⟩` flips signs of `imJ` and `imK` and scales by
`a`. -/
private theorem quat_conj_i (y : ℍ[K,a,b]) :
    (⟨0, 1, 0, 0⟩ : ℍ[K,a,b]) * y * ⟨0, 1, 0, 0⟩ =
      ⟨a * y.re, a * y.imI, -(a * y.imJ), -(a * y.imK)⟩ := by
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

/-- Conjugation by the `j`-generator `⟨0, 0, 1, 0⟩` flips signs of `imI` and `imK` and scales by
`b`. -/
private theorem quat_conj_j (y : ℍ[K,a,b]) :
    (⟨0, 0, 1, 0⟩ : ℍ[K,a,b]) * y * ⟨0, 0, 1, 0⟩ =
      ⟨b * y.re, -(b * y.imI), b * y.imJ, -(b * y.imK)⟩ := by
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

end QuaternionHelpers

/-! ### Generalized quaternion algebras `ℍ[K, a, b]` -/

section QuaternionAlgebras

variable {K : Type u} [Field K]

/-- If `a` is a nonzero square `r ^ 2 = a` (`2 ≠ 0`), then every `b : K` is represented by the
quadratic norm `u ^ 2 - a * v ^ 2 = b`. -/
private theorem exists_norm_rep_of_sq_eq {a b r : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hr : r ^ 2 = a) :
    ∃ u v : K, u ^ 2 - a * v ^ 2 = b := by
  have hr0 : r ≠ 0 := fun h0 => ha (by rw [← hr, h0, zero_pow (by decide)])
  refine ⟨(b + 1) / 2, (b - 1) / (2 * r), ?_⟩
  have h2r : 2 * r ≠ 0 := mul_ne_zero h2 hr0
  field_simp [h2, h2r]
  linear_combination (b - 1) ^ 2 * hr

/-- If `q ^ 2` is a scalar `s` in `ℍ[K, a, b]` (`2 ≠ 0`) and `q.re ≠ 0`, then `q.re ^ 2 = s`. -/
private theorem quat_re_sq_of_sq_eq_algebraMap {a b s : K}
    (h2 : (2 : K) ≠ 0) {q : ℍ[K,a,b]} (hq2 : q * q = algebraMap K (ℍ[K,a,b]) s)
    (hre : q.re ≠ 0) : q.re ^ 2 = s := by
  have h2re : 2 * q.re ≠ 0 := mul_ne_zero h2 hre
  have hi0 : q.imI = 0 := (mul_eq_zero.mp (by
    have h := congrArg QuaternionAlgebra.imI hq2
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h : 2 * q.re * q.imI = 0)).resolve_left h2re
  have hj0 : q.imJ = 0 := (mul_eq_zero.mp (by
    have h := congrArg QuaternionAlgebra.imJ hq2
    simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h : 2 * q.re * q.imJ = 0)).resolve_left h2re
  have hk0 : q.imK = 0 := (mul_eq_zero.mp (by
    have h := congrArg QuaternionAlgebra.imK hq2
    simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h : 2 * q.re * q.imK = 0)).resolve_left h2re
  have h := congrArg QuaternionAlgebra.re hq2
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.algebraMap_eq, hi0, hj0, hk0] at h
  linear_combination h

/-- Central simplicity and reduced-norm multiplicativity of Mathlib's `ℍ[K, a, b]` whenever
`(2 : K) ≠ 0`, `a ≠ 0`, and `b ≠ 0`. -/
theorem quaternionAlgebra_csa_and_norm_mul {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSimpleRing ℍ[K,a,b] ∧
      Algebra.IsCentral K ℍ[K,a,b] ∧
      (∀ x y : ℍ[K,a,b], ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re) := by
  have hnorm_mul (x y : ℍ[K,a,b]) :
      ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re := by
    rw [quat_normSq_eq, quat_normSq_eq, quat_normSq_eq, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  let qI : ℍ[K,a,b] := ⟨0, 1, 0, 0⟩
  let qJ : ℍ[K,a,b] := ⟨0, 0, 1, 0⟩
  let qK : ℍ[K,a,b] := ⟨0, 0, 0, 1⟩
  -- Centrality: commutation with `qI` and `qJ` forces `imI = imJ = imK = 0`.
  have hcent : Algebra.IsCentral K ℍ[K,a,b] :=
    BrauerAndCentralSimple.isCentral_iff_forall_comm.mpr fun z =>
      ⟨fun hz => by
        have hzi := hz qI
        have hzj := hz qJ
        have himJ0 : z.imJ = 0 := (mul_eq_zero.mp (by
          have h := congrArg QuaternionAlgebra.imK hzi
          simp only [QuaternionAlgebra.imK_mul, qI] at h
          linear_combination -h : (2 : K) * z.imJ = 0)).resolve_left h2
        have himK0 : z.imK = 0 := (mul_eq_zero.mp (by
          have h := congrArg QuaternionAlgebra.imJ hzi
          simp only [QuaternionAlgebra.imJ_mul, qI] at h
          linear_combination -h : (2 : K) * a * z.imK = 0)).resolve_left (mul_ne_zero h2 ha)
        have himI0 : z.imI = 0 := (mul_eq_zero.mp (by
          have h := congrArg QuaternionAlgebra.imK hzj
          simp only [QuaternionAlgebra.imK_mul, qJ] at h
          linear_combination h : (2 : K) * z.imI = 0)).resolve_left h2
        exact ⟨z.re, by ext <;> simp [QuaternionAlgebra.algebraMap_eq, himI0, himJ0, himK0]⟩,
      fun ⟨c, hc⟩ x => hc ▸ Algebra.commutes c x⟩
  -- Simplicity: project any nonzero ideal element to a nonzero scalar via `qI`- and `qJ`-averages.
  have hsimp : IsSimpleRing ℍ[K,a,b] :=
    isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => by
      by_cases h0 : ∀ x ∈ I, x = 0
      · exact Or.inl (eq_bot_iff.mpr h0)
      · right
        push Not at h0
        obtain ⟨x, hxI, hx0⟩ := h0
        have hex_re : ∃ y ∈ I, y.re ≠ 0 := by
          by_cases hre : x.re ≠ 0
          · exact ⟨x, hxI, hre⟩
          · by_cases hi : x.imI ≠ 0
            · exact ⟨x * qI, hI.mul_mem_of_left qI hxI, by simp [qI, ha, hi]⟩
            · by_cases hj : x.imJ ≠ 0
              · exact ⟨x * qJ, hI.mul_mem_of_left qJ hxI, by simp [qJ, hb, hj]⟩
              · push Not at hre hi hj
                have hk : x.imK ≠ 0 := fun hk0 => hx0 (QuaternionAlgebra.ext hre hi hj hk0)
                exact ⟨x * qK, hI.mul_mem_of_left qK hxI, by simp [qK, ha, hb, hk]⟩
        obtain ⟨y, hyI, hy_re⟩ := hex_re
        have hsmul (c : K) (z : ℍ[K,a,b]) (hz : z ∈ I) : c • z ∈ I :=
          Algebra.smul_def c z ▸ I.mul_mem_left _ hz
        let y₁ := y + a⁻¹ • (qI * y * qI)
        let y₂ := y₁ + b⁻¹ • (qJ * y₁ * qJ)
        have hy1_I : y₁ ∈ I :=
          I.add_mem hyI (hsmul a⁻¹ _ (hI.mul_mem_of_left qI (I.mul_mem_left qI hyI)))
        have hy2_I : y₂ ∈ I :=
          I.add_mem hy1_I (hsmul b⁻¹ _ (hI.mul_mem_of_left qJ (I.mul_mem_left qJ hy1_I)))
        have hy1_eq : y₁ = ⟨2 * y.re, 2 * y.imI, 0, 0⟩ := by
          dsimp only [y₁, qI]
          rw [quat_conj_i y]
          ext <;> simp [mul_neg, inv_mul_cancel_left₀ ha, two_mul]
        have hy2_eq : y₂ = algebraMap K ℍ[K,a,b] (4 * y.re) := by
          dsimp only [y₂, qJ]
          rw [hy1_eq, quat_conj_j, QuaternionAlgebra.algebraMap_eq]
          ext <;> simp [mul_neg, inv_mul_cancel_left₀ hb, show (2 : K) * y.re + 2 * y.re = 4 * y.re
            by ring]
        have h4re : (4 : K) * y.re ≠ 0 := by
          rw [show (4 : K) = 2 * 2 by ring]
          exact mul_ne_zero (mul_ne_zero h2 h2) hy_re
        have h1I : (1 : ℍ[K,a,b]) ∈ I := by
          have h := hsmul (4 * y.re)⁻¹ y₂ hy2_I
          rwa [hy2_eq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h4re, map_one] at h
        exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one⟩
  exact ⟨hsimp, hcent, hnorm_mul⟩

/-- Characteristic-`2` counterexample: `ℍ[ZMod 2, 1, 1]` is commutative and NOT central. -/
theorem quaternionAlgebra_char_two_comm :
    (∀ x y : ℍ[ZMod 2,(1 : ZMod 2),(1 : ZMod 2)], x * y = y * x) ∧
      ¬ Algebra.IsCentral (ZMod 2) ℍ[ZMod 2,(1 : ZMod 2),(1 : ZMod 2)] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hneg : ∀ c : ZMod 2, -c = c := by decide
  have hcomm_all : ∀ x y : ℍ[ZMod 2,(1 : ZMod 2),(1 : ZMod 2)], x * y = y * x :=
    open QuaternionAlgebra in fun x y => by
      ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, sub_eq_add_neg, hneg] <;> ring
  refine ⟨hcomm_all, fun hcent => ?_⟩
  obtain ⟨c, hc⟩ :=
    (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp hcent ⟨0, 1, 0, 0⟩).mp (hcomm_all _)
  exact zero_ne_one (show (0 : ZMod 2) = 1 by
    simpa [QuaternionAlgebra.algebraMap_eq] using congrArg QuaternionAlgebra.imI hc)

/-- Splitting `K`-algebra homomorphism `ℍ[K, a, b] →ₐ[K] Matrix (Fin 2) (Fin 2) K` whenever
`u ^ 2 - a * v ^ 2 = b`. -/
private def quatSplitHom {a b u v : K} (huv : u ^ 2 - a * v ^ 2 = b) :
    ℍ[K,a,b] →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  BrauerAndCentralSimple.quatLift (!![0, a; 1, 0] : Matrix (Fin 2) (Fin 2) K) !![u, -(a * v); v, -u]
    (by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, Fin.sum_univ_two])
    (by
      rw [Matrix.mul_fin_two, Matrix.algebraMap_eq_diagonal]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
        first | linear_combination huv | ring)
    (by
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        ring)

/-- Bijectivity of `quatSplitHom` when `(2 : K) ≠ 0`, `a ≠ 0`, and `b ≠ 0`. -/
private theorem quatSplitHom_bijective {a b u v : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (huv : u ^ 2 - a * v ^ 2 = b) :
    Function.Bijective (quatSplitHom huv) := by
  have : IsSimpleRing ℍ[K,a,b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).left
  have : Nontrivial (Matrix (Fin 2) (Fin 2) K) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := K) (by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h)⟩⟩
  have hinj : Function.Injective (quatSplitHom huv) := (quatSplitHom huv).toRingHom.injective
  have hdim : Module.finrank K ℍ[K,a,b] = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, BrauerAndCentralSimple.finrank_matrix_eq,
      Module.finrank_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (quatSplitHom huv).toLinearMap) hdim).mp hinj⟩

/-- Explicit `K`-algebra isomorphism `ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K` whenever
`u ^ 2 - a * v ^ 2 = b`. -/
private noncomputable def quatSplitEquiv {a b u v : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (huv : u ^ 2 - a * v ^ 2 = b) :
    ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  AlgEquiv.ofBijective (quatSplitHom huv) (quatSplitHom_bijective h2 ha hb huv)

/-- **Four-way quaternion division/split dichotomy:** for `(2 : K) ≠ 0`, `a ≠ 0`, `b ≠ 0`,
`ℍ[K, a, b]` is a division ring iff `(x * star x).re` is anisotropic iff `b` is not in the norm
image `{u² - a v²}` iff `ℍ[K, a, b]` is not `K`-algebra isomorphic to `M_2(K)`. -/
theorem quaternionAlgebra_four_way_dichotomy {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (IsDivisionRingProp ℍ[K,a,b] ↔
      ∀ x : ℍ[K,a,b], (x * star x).re = 0 → x = 0) ∧
    (IsDivisionRingProp ℍ[K,a,b] ↔
      ∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b) ∧
    (IsDivisionRingProp ℍ[K,a,b] ↔
      ¬ Nonempty (ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)) := by
  -- Equivalence 1 ↔ 2: division ring iff reduced norm is anisotropic.
  have h12 : IsDivisionRingProp ℍ[K,a,b] ↔
      ∀ x : ℍ[K,a,b], (x * star x).re = 0 → x = 0 := by
    refine ⟨fun hdiv x hx => by_contra fun hxne => ?_,
      fun haniso => ⟨inferInstance, fun x hx => ?_⟩⟩
    · have hmul : x * star x = 0 :=
        (QuaternionAlgebra.mul_star_eq_coe x).trans (by rw [hx, QuaternionAlgebra.coe_zero])
      exact hxne (star_eq_zero.mp ((hdiv.isUnit_of_ne_zero x hxne).mul_right_eq_zero.mp hmul))
    · set nx := (x * star x).re with hnx_def
      have hnx : nx ≠ 0 := fun h0 => hx (haniso x h0)
      have hscale (z : ℍ[K,a,b]) (hz : z = algebraMap K ℍ[K,a,b] nx) : nx⁻¹ • z = 1 := by
        rw [hz, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hnx, map_one]
      have hre : (star x * x).re = nx := by
        rw [hnx_def, quat_normSq_eq, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
          QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
        ring
      refine ⟨⟨x, nx⁻¹ • star x, ?_, ?_⟩, rfl⟩
      · rw [Algebra.mul_smul_comm]
        exact hscale _ (QuaternionAlgebra.mul_star_eq_coe x)
      · rw [Algebra.smul_mul_assoc]
        exact hscale _ ((QuaternionAlgebra.star_mul_eq_coe x).trans (congrArg _ hre))
  -- Equivalence 2 ↔ 3: anisotropic reduced norm iff `b` is not in the norm image `u² - a v²`.
  have h23 : (∀ x : ℍ[K,a,b], (x * star x).re = 0 → x = 0) ↔
      ∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b := by
    refine ⟨fun haniso u v huv => one_ne_zero (congrArg QuaternionAlgebra.imJ
      (haniso ⟨u, v, 1, 0⟩ (by
        rw [quat_normSq_eq]
        linear_combination huv))), fun hno x hx => ?_⟩
    by_contra hxne
    rw [quat_normSq_eq] at hx
    set c := x.imJ ^ 2 - a * x.imK ^ 2
    by_cases hc : c = 0
    · have h1 : x.re ^ 2 - a * x.imI ^ 2 = 0 := by linear_combination hx + b * hc
      have hsqrt (u v : K) (huv : u ^ 2 - a * v ^ 2 = 0) (hv : v ≠ 0) : (u / v) ^ 2 = a := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hv)]
        linear_combination huv
      have hex_r : ∃ r : K, r ^ 2 = a := by
        by_cases hk : x.imK ≠ 0
        · exact ⟨_, hsqrt x.imJ x.imK hc hk⟩
        · push Not at hk
          have hj : x.imJ = 0 := sq_eq_zero_iff.mp (by linear_combination hc + a * hk * x.imK)
          have hi : x.imI ≠ 0 := fun hi0 => hxne (QuaternionAlgebra.ext
            (sq_eq_zero_iff.mp (by linear_combination h1 + a * hi0 * x.imI)) hi0 hj hk)
          exact ⟨_, hsqrt x.re x.imI h1 hi⟩
      obtain ⟨r, hr⟩ := hex_r
      obtain ⟨u, v, huv⟩ := exists_norm_rep_of_sq_eq (b := b) h2 ha hr
      exact hno u v huv
    · apply hno ((x.re * x.imJ - a * x.imI * x.imK) / c) ((x.re * x.imK - x.imI * x.imJ) / c)
      rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 hc)]
      linear_combination c * hx
  -- Equivalence 3 ↔ 4: not representing `b` iff not split over `K`.
  have h34 : (∀ u v : K, u ^ 2 - a * v ^ 2 ≠ b) ↔
      ¬ Nonempty (ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
    refine ⟨fun hno ⟨e⟩ => ?_, fun hnsplit u v huv => hnsplit ⟨quatSplitEquiv h2 ha hb huv⟩⟩
    have hdiv : IsDivisionRingProp ℍ[K,a,b] := h12.mpr (h23.mpr hno)
    let e00 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
    let e11 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
    have h00 : e.symm e00 ≠ 0 := fun h0 => one_ne_zero (α := K) (by
      simpa [e00] using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) (congrArg e h0))
    have h11 : e.symm e11 ≠ 0 := fun h0 => one_ne_zero (α := K) (by
      simpa [e11] using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) (congrArg e h0))
    have hprod : e00 * e11 = 0 := by
      rw [Matrix.mul_fin_two]
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    have hmul0 : e.symm e00 * e.symm e11 = 0 := by rw [← map_mul, hprod, map_zero]
    exact h11 ((hdiv.isUnit_of_ne_zero _ h00).mul_right_eq_zero.mp hmul0)
  exact ⟨h12, h12.trans h23, (h12.trans h23).trans h34⟩

/-- Hilbert-symbol bilinearity in `BrauerGroup K`:
`[ℍ[K, a, b₁ * b₂]] = [ℍ[K, a, b₁]] * [ℍ[K, a, b₂]]`, via the explicit isomorphism
`ℍ[K, a, b₁ * b₂] ⊗_K ℍ[K, b₂, -a² b₂] ≃ₐ[K] ℍ[K, a, b₁] ⊗_K ℍ[K, a, b₂]`. -/
private theorem quat_brauer_bilinear {a b₁ b₂ : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb₂ : b₂ ≠ 0)
    [IsSimpleRing ℍ[K,a,b₁]] [Algebra.IsCentral K ℍ[K,a,b₁]]
    [IsSimpleRing ℍ[K,a,b₂]] [Algebra.IsCentral K ℍ[K,a,b₂]]
    [IsSimpleRing ℍ[K,a,b₁ * b₂]] [Algebra.IsCentral K ℍ[K,a,b₁ * b₂]] :
    brauerClass K ℍ[K,a,b₁ * b₂] =
      brauerClass K ℍ[K,a,b₁] * brauerClass K ℍ[K,a,b₂] := by
  -- Construct two commuting quaternion subalgebras inside `ℍ[K,a,b₁] ⊗_K ℍ[K,a,b₂]`.
  let i₁ : ℍ[K,a,b₁] := ⟨0, 1, 0, 0⟩
  let j₁ : ℍ[K,a,b₁] := ⟨0, 0, 1, 0⟩
  let j₂ : ℍ[K,a,b₂] := ⟨0, 0, 1, 0⟩
  let k₂ : ℍ[K,a,b₂] := ⟨0, 0, 0, 1⟩
  have hi1sq : i₁ * i₁ = algebraMap K _ a := (quat_pure_sq i₁ rfl).trans (congrArg _ (by ring))
  have hj1sq : j₁ * j₁ = algebraMap K _ b₁ := (quat_pure_sq j₁ rfl).trans (congrArg _ (by ring))
  have hj2sq : j₂ * j₂ = algebraMap K _ b₂ := (quat_pure_sq j₂ rfl).trans (congrArg _ (by ring))
  have hk2sq : k₂ * k₂ = algebraMap K _ (-(a * b₂)) :=
    (quat_pure_sq k₂ rfl).trans (congrArg _ (by ring))
  have hji1 : j₁ * i₁ = -(i₁ * j₁) := quat_pure_anticomm j₁ i₁ rfl rfl (by ring)
  have hkj2 : k₂ * j₂ = -(j₂ * k₂) := quat_pure_anticomm k₂ j₂ rfl rfl (by ring)
  let I₁ : TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] := i₁ ⊗ₜ[K] (1 : ℍ[K,a,b₂])
  let J₁ : TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] := j₁ ⊗ₜ[K] j₂
  let I₂ : TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] := (1 : ℍ[K,a,b₁]) ⊗ₜ[K] j₂
  let J₂ : TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] := i₁ ⊗ₜ[K] k₂
  have htmul_alg (r s : K) :
      (algebraMap K ℍ[K,a,b₁] r) ⊗ₜ[K] (algebraMap K ℍ[K,a,b₂] s) =
        algebraMap K (TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂]) (r * s) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hI1 : I₁ * I₁ = algebraMap K _ a := by
    simpa only [I₁, Algebra.TensorProduct.tmul_mul_tmul, hi1sq, one_mul, map_one, mul_one] using
      htmul_alg a 1
  have hJ1 : J₁ * J₁ = algebraMap K _ (b₁ * b₂) := by
    simpa only [J₁, Algebra.TensorProduct.tmul_mul_tmul, hj1sq, hj2sq] using htmul_alg b₁ b₂
  have hJI1 : J₁ * I₁ = -(I₁ * J₁) := by
    simp only [I₁, J₁, Algebra.TensorProduct.tmul_mul_tmul, hji1, mul_one, one_mul,
      TensorProduct.neg_tmul]
  have hI2 : I₂ * I₂ = algebraMap K _ b₂ := by
    simpa only [I₂, Algebra.TensorProduct.tmul_mul_tmul, hj2sq, one_mul, map_one] using
      htmul_alg 1 b₂
  have hJ2 : J₂ * J₂ = algebraMap K _ (-(a ^ 2 * b₂)) := by
    simpa only [J₂, Algebra.TensorProduct.tmul_mul_tmul, hi1sq, hk2sq,
      show a * -(a * b₂) = -(a ^ 2 * b₂) by ring] using htmul_alg a (-(a * b₂))
  have hJI2 : J₂ * I₂ = -(I₂ * J₂) := by
    simp only [I₂, J₂, Algebra.TensorProduct.tmul_mul_tmul, hkj2, mul_one, one_mul,
      TensorProduct.tmul_neg]
  let φ₁ : ℍ[K,a,b₁ * b₂] →ₐ[K] TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] :=
    BrauerAndCentralSimple.quatLift I₁ J₁ hI1 hJ1 hJI1
  let φ₂ : ℍ[K,b₂,-(a ^ 2 * b₂)] →ₐ[K] TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂] :=
    BrauerAndCentralSimple.quatLift I₂ J₂ hI2 hJ2 hJI2
  have h12 : Commute I₁ I₂ := by
    simp only [Commute, SemiconjBy, I₁, I₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h12' : Commute I₁ J₂ := by
    simp only [Commute, SemiconjBy, I₁, J₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h21 : Commute J₁ I₂ := by
    simp only [Commute, SemiconjBy, J₁, I₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h22 : Commute J₁ J₂ := by
    simp only [Commute, SemiconjBy, J₁, J₂, Algebra.TensorProduct.tmul_mul_tmul, hji1, hkj2,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have hcomm_all (x : ℍ[K,a,b₁ * b₂]) (y : ℍ[K,b₂,-(a ^ 2 * b₂)]) : Commute (φ₁ x) (φ₂ y) := by
    have halg (c : K) (v : TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂]) :
        Commute (algebraMap K _ c) v := Algebra.commutes c v
    have hcomm_r (u) (hu1 : Commute u I₂) (hu2 : Commute u J₂) : Commute u (φ₂ y) :=
      ((((halg y.re u).symm.add_right (hu1.smul_right y.imI)).add_right
        (hu2.smul_right y.imJ)).add_right ((hu1.mul_right hu2).smul_right y.imK))
    exact show Commute (algebraMap K _ x.re + x.imI • I₁ + x.imJ • J₁ + x.imK • (I₁ * J₁)) (φ₂ y)
      from ((((halg x.re (φ₂ y)).add_left ((hcomm_r I₁ h12 h12').smul_left _)).add_left
        ((hcomm_r J₁ h21 h22).smul_left _)).add_left
        ((hcomm_r (I₁ * J₁) (h12.mul_left h21) (h12'.mul_left h22)).smul_left _))
  -- Lift to an isomorphism and split the second factor `ℍ[K,b₂,-a² b₂] ≃ₐ[K] M_2(K)`.
  let Φ := Algebra.TensorProduct.lift φ₁ φ₂ hcomm_all
  have hna2b2 : -(a ^ 2 * b₂) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) hb₂)
  have : IsSimpleRing ℍ[K,b₂,-(a ^ 2 * b₂)] :=
    (quaternionAlgebra_csa_and_norm_mul h2 hb₂ hna2b2).left
  have : IsSimpleRing (TensorProduct K ℍ[K,a,b₁ * b₂] ℍ[K,b₂,-(a ^ 2 * b₂)]) :=
    isSimpleRing_tensorProduct
  have : IsSimpleRing (TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂]) := isSimpleRing_tensorProduct
  have hΦ_inj : Function.Injective Φ := Φ.toRingHom.injective
  have hdim : Module.finrank K
      (TensorProduct K ℍ[K,a,b₁ * b₂] ℍ[K,b₂,-(a ^ 2 * b₂)]) =
      Module.finrank K (TensorProduct K ℍ[K,a,b₁] ℍ[K,a,b₂]) := by
    simp only [Module.finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four]
  let eΦ := AlgEquiv.ofBijective Φ
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦ_inj⟩
  let eSplit := quatSplitEquiv (u := 0) (v := a) h2 hb₂ hna2b2 (by ring)
  rw [(brauerGroup_ops_and_eq_one_iff (K := K) ℍ[K,a,b₁] ℍ[K,a,b₂]).right.left]
  exact Quotient.sound ⟨2, 1, by decide, one_ne_zero,
    ⟨(((BrauerAndCentralSimple.tensorMatrixEquivMatrix 2).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl eSplit.symm)).trans eΦ).trans
      (BrauerAndCentralSimple.matrixOneEquiv K _).symm⟩⟩

/-- **2-torsion, symmetry, and Hilbert-symbol bilinearity in `BrauerGroup K`:**
`[ℍ[K, a, b₁]] ^ 2 = 1`, `[ℍ[K, a, b₁]] = [ℍ[K, b₁, a]]`, and
`[ℍ[K, a, b₁ * b₂]] = [ℍ[K, a, b₁]] * [ℍ[K, a, b₂]]`. -/
theorem quaternionAlgebra_brauer_two_torsion_and_bilinear {a b₁ b₂ : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    let _ : IsSimpleRing ℍ[K,a,b₁] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).left
    let _ : Algebra.IsCentral K ℍ[K,a,b₁] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb₁).right.left
    let _ : IsSimpleRing ℍ[K,a,b₂] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).left
    let _ : Algebra.IsCentral K ℍ[K,a,b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb₂).right.left
    let _ : IsSimpleRing ℍ[K,b₁,a] := (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).left
    let _ : Algebra.IsCentral K ℍ[K,b₁,a] :=
      (quaternionAlgebra_csa_and_norm_mul h2 hb₁ ha).right.left
    let _ : IsSimpleRing ℍ[K,a,b₁ * b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).left
    let _ : Algebra.IsCentral K ℍ[K,a,b₁ * b₂] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb₁ hb₂)).right.left
    brauerClass K ℍ[K,a,b₁] ^ 2 = 1 ∧
      brauerClass K ℍ[K,a,b₁] = brauerClass K ℍ[K,b₁,a] ∧
      brauerClass K ℍ[K,a,b₁ * b₂] = brauerClass K ℍ[K,a,b₁] * brauerClass K ℍ[K,a,b₂] := by
  intro _ _ _ _ _ _ _ _
  have htor : brauerClass K ℍ[K,a,b₁] ^ 2 = 1 := by
    have hinv : brauerClass K ℍ[K,a,b₁] = (brauerClass K ℍ[K,a,b₁])⁻¹ := by
      rw [(brauerGroup_ops_and_eq_one_iff (K := K) ℍ[K,a,b₁] ℍ[K,a,b₁]).right.right.left]
      exact Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv
        QuaternionAlgebra.starAe)
    rw [sq]
    conv_lhs =>
      arg 2
      rw [hinv]
    exact mul_inv_cancel _
  have hsym : brauerClass K ℍ[K,a,b₁] = brauerClass K ℍ[K,b₁,a] := by
    let eSwap : ℍ[K,a,b₁] ≃ₐ[K] ℍ[K,b₁,a] :=
      { toFun := fun x => ⟨x.re, x.imJ, x.imI, -x.imK⟩
        invFun := fun y => ⟨y.re, y.imJ, y.imI, -y.imK⟩
        left_inv := fun x => by ext <;> simp
        right_inv := fun y => by ext <;> simp
        map_mul' := fun x y => by
          ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        map_add' := fun _ _ => QuaternionAlgebra.ext rfl rfl rfl (neg_add _ _)
        map_smul' := fun c x => by ext <;> simp }
    exact Quotient.sound (BrauerAndCentralSimple.isBrauerEquivalent_of_algEquiv eSwap)
  exact ⟨htor, hsym, quat_brauer_bilinear h2 ha hb₂⟩

/-- **Hamilton's rational quaternions `ℍ[ℚ]`** form a central simple algebra over `ℚ` whose class
in Mathlib's `BrauerGroup ℚ` is nontrivial (`≠ 1`). -/
theorem hamiltonRatQuat_brauer_ne_one :
    IsSimpleRing ℍ[ℚ] ∧
      Algebra.IsCentral ℚ ℍ[ℚ] ∧
      ∀ (_ : IsSimpleRing ℍ[ℚ]) (_ : Algebra.IsCentral ℚ ℍ[ℚ]),
        brauerClass ℚ ℍ[ℚ] ≠ 1 := by
  have h2 : (2 : ℚ) ≠ 0 := by decide
  have hm1 : (-1 : ℚ) ≠ 0 := by decide
  obtain ⟨hsimp, hcent, _⟩ := quaternionAlgebra_csa_and_norm_mul h2 hm1 hm1
  refine ⟨hsimp, hcent, fun _ _ h1 => ?_⟩
  obtain ⟨n, hn, ⟨e⟩⟩ :=
    (brauerGroup_ops_and_eq_one_iff (K := ℚ) ℍ[ℚ] ℚ).right.right.right.mp h1
  have hdim : 4 = n * n := by
    have hfin := e.toLinearEquiv.finrank_eq
    rw [QuaternionAlgebra.finrank_eq_four, BrauerAndCentralSimple.finrank_matrix_eq,
      Module.finrank_self, mul_one] at hfin
    exact hfin
  have hn2 : n = 2 := by nlinarith
  subst hn2
  have hdiv : IsDivisionRingProp ℍ[ℚ] := ⟨inferInstance, fun x hx => isUnit_iff_ne_zero.mpr hx⟩
  exact ((quaternionAlgebra_four_way_dichotomy h2 hm1 hm1).right.right.mp hdiv) ⟨e⟩

end QuaternionAlgebras

/-! ### A. A. Albert's (1932) biquaternion division criterion -/

section AlbertBiquaternion

variable {K : Type u} [Field K]

/-- Any split quaternion algebra `ℍ[K, r, s]` with `u² - r v² = s` contains a nonzero pure
square-zero element. -/
private theorem quat_exists_pure_nilp_of_split {r s u v : K}
    (h2 : (2 : K) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (huv : u ^ 2 - r * v ^ 2 = s) :
    ∃ p : ℍ[K,r,s], p ≠ 0 ∧ p.re = 0 ∧ p * p = 0 := by
  set e := quatSplitEquiv h2 hr hs huv
  set p : ℍ[K,r,s] := e.symm !![0, 1; 0, 0]
  have hp_ne : p ≠ 0 := fun h0 =>
    one_ne_zero (congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1)
      (by simpa [p] using congrArg e h0))
  have hp_sq0 : p * p = 0 := by
    apply e.injective
    rw [map_mul, map_zero]
    simp only [p, AlgEquiv.apply_symm_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hp_re : p.re = 0 := by_contra fun hre =>
    hre (sq_eq_zero_iff.mp (quat_re_sq_of_sq_eq_algebraMap h2 (by simpa using hp_sq0) hre))
  exact ⟨p, hp_ne, hp_re, hp_sq0⟩

/-- **A. A. Albert's (1932) 6-variable biquaternion quadratic form**
`(a u₀² + b u₁² - a b u₂²) - (c u₃² + d u₄² - c d u₅²)` comparing squares of pure quaternions in
`ℍ[K, a, b]` and `ℍ[K, c, d]`. -/
@[expose] def albertBiquatForm {K : Type u} [CommRing K] (a b c d : K) (u : Fin 6 → K) : K :=
  a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2 -
    c * u 3 ^ 2 - d * u 4 ^ 2 + c * d * u 5 ^ 2

/-- Forward direction of Albert's criterion: if `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` is a division ring,
then `albertBiquatForm a b c d` is anisotropic (an isotropic vector produces a zero divisor
`(p ⊗ 1 - 1 ⊗ q)(p ⊗ 1 + 1 ⊗ q) = 0`). -/
private theorem albert_anisotropic_of_isDivisionRing {a b c d : K}
    (hdiv : IsDivisionRingProp (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]))
    (u : Fin 6 → K) (hu : albertBiquatForm a b c d u = 0) : u = 0 := by
  by_contra hune
  let p : ℍ[K,a,b] := ⟨0, u 0, u 1, u 2⟩
  let q : ℍ[K,c,d] := ⟨0, u 3, u 4, u 5⟩
  have hp_sq : p * p = algebraMap K (ℍ[K,a,b])
      (a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2) := quat_pure_sq p rfl
  have hq_sq : q * q = algebraMap K (ℍ[K,c,d])
      (c * u 3 ^ 2 + d * u 4 ^ 2 - c * d * u 5 ^ 2) := quat_pure_sq q rfl
  have hs_eq : a * u 0 ^ 2 + b * u 1 ^ 2 - a * b * u 2 ^ 2 =
      c * u 3 ^ 2 + d * u 4 ^ 2 - c * d * u 5 ^ 2 := by
    dsimp only [albertBiquatForm] at hu
    linear_combination hu
  have hdom (x y : TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) (hxy : x * y = 0) : x = 0 ∨ y = 0 :=
    or_iff_not_imp_left.mpr fun hx => (hdiv.isUnit_of_ne_zero x hx).mul_right_eq_zero.mp hxy
  let x₁ : TensorProduct K ℍ[K,a,b] ℍ[K,c,d] :=
    p ⊗ₜ[K] (1 : ℍ[K,c,d]) - (1 : ℍ[K,a,b]) ⊗ₜ[K] q
  let x₂ : TensorProduct K ℍ[K,a,b] ℍ[K,c,d] :=
    p ⊗ₜ[K] (1 : ℍ[K,c,d]) + (1 : ℍ[K,a,b]) ⊗ₜ[K] q
  have hprod0 : x₁ * x₂ = 0 := by
    simp only [x₁, x₂, sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hp_sq, hq_sq,
      ← hs_eq, mul_one, one_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    abel
  -- Pure tensors `r ⊗ 1` and `1 ⊗ s` are linearly independent via the real-part functionals.
  have hlin_zero (r : ℍ[K,a,b]) (s : ℍ[K,c,d]) (hr : r.re = 0) (hs : s.re = 0)
      (h0 : r ⊗ₜ[K] (1 : ℍ[K,c,d]) + (1 : ℍ[K,a,b]) ⊗ₜ[K] s = 0) : r = 0 ∧ s = 0 := by
    let α₁ : ℍ[K,a,b] →ₗ[K] K := ⟨⟨fun z => z.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let α₂ : ℍ[K,c,d] →ₗ[K] K := ⟨⟨fun z => z.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ψ₂ := TensorProduct.lift (LinearMap.lsmul K ℍ[K,c,d] |>.comp α₁)
    let ψ₁ := TensorProduct.lift (LinearMap.lsmul K ℍ[K,a,b] |>.comp α₂).flip
    exact ⟨by simpa [ψ₁, α₂, hs] using congrArg ψ₁ h0,
      by simpa [ψ₂, α₁, hr] using congrArg ψ₂ h0⟩
  have hzero : p = 0 → q = 0 → False := fun hp0 hq0 => hune <| funext fun i => by
    fin_cases i <;>
      first | exact congrArg QuaternionAlgebra.imI hp0 | exact congrArg QuaternionAlgebra.imJ hp0
            | exact congrArg QuaternionAlgebra.imK hp0 | exact congrArg QuaternionAlgebra.imI hq0
            | exact congrArg QuaternionAlgebra.imJ hq0 | exact congrArg QuaternionAlgebra.imK hq0
  rcases hdom x₁ x₂ hprod0 with h1 | h2'
  · have hneg : p ⊗ₜ[K] (1 : ℍ[K,c,d]) + (1 : ℍ[K,a,b]) ⊗ₜ[K] (-q) = 0 := by
      simpa only [x₁, TensorProduct.tmul_neg, sub_eq_add_neg] using h1
    obtain ⟨hp0, hq0⟩ := hlin_zero p (-q) rfl
      (by simp only [q, QuaternionAlgebra.re_neg, neg_zero]) hneg
    exact hzero hp0 (neg_eq_zero.mp hq0)
  · obtain ⟨hp0, hq0⟩ := hlin_zero p q rfl rfl h2'
    exact hzero hp0 hq0

/-- Albert's commuting-pair core lemma: given commuting `α, β ∈ ℍ[K, a, b]` satisfying
`α * α - c • (β * β) = d` (when `ℍ[K, c, d]` is a division ring), `albertBiquatForm a b c d`
admits a nonzero isotropic vector. -/
private theorem albert_commuting_pair_isotropic {a b c d : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hQ2_div : IsDivisionRingProp ℍ[K,c,d])
    (α β : ℍ[K,a,b])
    (hαβ_eq : α * α - algebraMap K ℍ[K,a,b] c * (β * β) = algebraMap K ℍ[K,a,b] d)
    (hαβ_comm : α * β = β * α) :
    ∃ u : Fin 6 → K, u ≠ 0 ∧ albertBiquatForm a b c d u = 0 := by
  by_cases hβ_scal : β.imI = 0 ∧ β.imJ = 0 ∧ β.imK = 0
  · -- Case 1: `β = y` is a scalar, so `α² = c y² + d` forces `α` pure.
    set y := β.re
    have hβ_eq : β = algebraMap K ℍ[K,a,b] y := by
      ext <;> simp [y, hβ_scal.left, hβ_scal.right.left, hβ_scal.right.right]
    have hα2 : α * α = algebraMap K ℍ[K,a,b] (c * y ^ 2 + d) := by
      rw [eq_add_of_sub_eq hαβ_eq, hβ_eq, ← map_mul, ← map_mul, ← map_add, sq, add_comm]
    have hα_re : α.re = 0 := by_contra fun hre =>
      (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mp hQ2_div α.re y
        (by linear_combination quat_re_sq_of_sq_eq_algebraMap h2 hα2 hre)
    refine ⟨![α.imI, α.imJ, α.imK, y, 1, 0], fun h0 => one_ne_zero (congrFun h0 4), ?_⟩
    have h := quat_pure_sq_re hα_re hα2
    simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  · -- Case 2: `β` has a nonzero pure part `p`; commutation makes `α = x₀ + x₁ • p`.
    let p : ℍ[K,a,b] := ⟨0, β.imI, β.imJ, β.imK⟩
    have hp_ne : p ≠ 0 := fun h0 => hβ_scal ⟨congrArg QuaternionAlgebra.imI h0,
      congrArg QuaternionAlgebra.imJ h0, congrArg QuaternionAlgebra.imK h0⟩
    have hαp_comm : α * p = p * α := by
      have hβ_dec : β = algebraMap K ℍ[K,a,b] β.re + p := by ext <;> simp [p]
      rw [hβ_dec, mul_add, add_mul, Algebra.commutes β.re α] at hαβ_comm
      exact add_left_cancel hαβ_comm
    have hcross : α.imJ * p.imK = α.imK * p.imJ ∧
        α.imI * p.imK = α.imK * p.imI ∧ α.imI * p.imJ = α.imJ * p.imI := by
      have h1 := congrArg QuaternionAlgebra.imI hαp_comm
      have h2' := congrArg QuaternionAlgebra.imJ hαp_comm
      have h3 := congrArg QuaternionAlgebra.imK hαp_comm
      simp only [p, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul] at h1 h2' h3
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 :
          (2 * b) * (α.imJ * β.imK - α.imK * β.imJ) = 0)).resolve_left (mul_ne_zero h2 hb)),
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h2' :
          (2 * a) * (α.imI * β.imK - α.imK * β.imI) = 0)).resolve_left (mul_ne_zero h2 ha)),
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3 :
          (2 : K) * (α.imI * β.imJ - α.imJ * β.imI) = 0)).resolve_left h2)⟩
    have hratio (x y u v : K) (h : x * v = y * u) (hv : v ≠ 0) : x = (y / v) * u := by
      rw [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ hv]
    have hex_x1 : ∃ x₁ : K, α.imI = x₁ * p.imI ∧ α.imJ = x₁ * p.imJ ∧ α.imK = x₁ * p.imK := by
      by_cases hi : p.imI ≠ 0
      · exact ⟨α.imI / p.imI, (div_mul_cancel₀ _ hi).symm,
          hratio _ _ _ _ hcross.2.2.symm hi, hratio _ _ _ _ hcross.2.1.symm hi⟩
      · by_cases hj : p.imJ ≠ 0
        · exact ⟨α.imJ / p.imJ, hratio _ _ _ _ hcross.2.2 hj,
            (div_mul_cancel₀ _ hj).symm, hratio _ _ _ _ hcross.1.symm hj⟩
        · push Not at hi hj
          have hk : p.imK ≠ 0 := fun hk0 => hp_ne (QuaternionAlgebra.ext rfl hi hj hk0)
          exact ⟨α.imK / p.imK, hratio _ _ _ _ hcross.2.1 hk,
            hratio _ _ _ _ hcross.1 hk, (div_mul_cancel₀ _ hk).symm⟩
    obtain ⟨x₁, hxI, hxJ, hxK⟩ := hex_x1
    -- Expand `α² - c β²` algebraically in the commutative subalgebra `K[p]` (`p² = t`).
    let x₀ := α.re
    let y₀ := β.re
    let t : K := a * p.imI ^ 2 + b * p.imJ ^ 2 - a * b * p.imK ^ 2
    have hp_sq : p * p = algebraMap K ℍ[K,a,b] t := quat_pure_sq p rfl
    have hα_dec : α = algebraMap K ℍ[K,a,b] x₀ + x₁ • p := by
      ext <;> simp [x₀, p, hxI, hxJ, hxK]
    have hβ_dec : β = algebraMap K ℍ[K,a,b] y₀ + (1 : K) • p := by ext <;> simp [y₀, p]
    have hquad_exp (r₁ r₂ : K) :
        (algebraMap K ℍ[K,a,b] r₁ + r₂ • p) * (algebraMap K ℍ[K,a,b] r₁ + r₂ • p) =
          algebraMap K ℍ[K,a,b] (r₁ ^ 2 + t * r₂ ^ 2) + (2 * r₁ * r₂) • p := by
      rw [mul_add, add_mul, add_mul, ← map_mul, ← sq, ← Algebra.commutes r₁ (r₂ • p),
        ← Algebra.smul_def, smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        hp_sq, Algebra.smul_def (r₂ * r₂), ← map_mul, ← sq, mul_comm (r₂ ^ 2) t, map_add,
        show (2 * r₁ * r₂) • p = (r₁ * r₂) • p + (r₁ * r₂) • p by
          rw [← add_smul, show 2 * r₁ * r₂ = r₁ * r₂ + r₁ * r₂ by ring]]
      abel
    have hexpand : α * α - algebraMap K ℍ[K,a,b] c * (β * β) =
        algebraMap K ℍ[K,a,b] ((x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t)) +
          (2 * (x₀ * x₁ - c * y₀)) • p := by
      rw [hα_dec, hβ_dec, hquad_exp x₀ x₁, hquad_exp y₀ 1, mul_add, ← map_mul, ← Algebra.smul_def,
        smul_smul, map_sub, one_pow, mul_one,
        show 2 * (x₀ * x₁ - c * y₀) = 2 * x₀ * x₁ - c * (2 * y₀ * 1) by ring, sub_smul]
      abel
    have hre_eq : (x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t) = d := by
      simpa only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.algebraMap_eq, show p.re = 0 from rfl, smul_zero, add_zero] using
        congrArg QuaternionAlgebra.re (hexpand.symm.trans hαβ_eq)
    have him_eq : x₀ * x₁ = c * y₀ := by
      rw [hexpand, hre_eq] at hαβ_eq
      have h_all : (2 * (x₀ * x₁ - c * y₀)) • p = 0 :=
        add_left_cancel (by simpa only [add_zero] using hαβ_eq :
          algebraMap K ℍ[K,a,b] d + _ = algebraMap K ℍ[K,a,b] d + 0)
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp ((smul_eq_zero.mp h_all).resolve_right hp_ne)).resolve_left h2)
    let s : K := x₁ ^ 2 - c
    let u : Fin 6 → K := ![s * p.imI, s * p.imJ, s * p.imK, y₀ * x₁ - x₀, x₁, 1]
    refine ⟨u, fun h0 => one_ne_zero (congrFun h0 5), ?_⟩
    have hal_id : albertBiquatForm a b c d u =
        (x₁ ^ 2 - c) * ((x₀ ^ 2 + t * x₁ ^ 2) - c * (y₀ ^ 2 + t) - d) -
          (x₀ * x₁ - c * y₀) ^ 2 := by
      simp only [albertBiquatForm, u, s, t, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hal_id, hre_eq, him_eq]
    ring

/-- Given a `2`-dimensional module `V` over the division quaternion algebra `ℍ[K,a,b]` carrying a
commuting left action of `ℍ[K,a,b] ⊗_K ℍ[K,c,d]`, the action of the generators `i₂, j₂ ∈ ℍ[K,c,d]`
produces a nonzero isotropic vector of `albertBiquatForm a b c d`. -/
private theorem albert_rank2_module_isotropic {a b c d : K} {V : Type u}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hQ1_div : IsDivisionRingProp ℍ[K,a,b]) (hQ2_div : IsDivisionRingProp ℍ[K,c,d])
    (hc_nsq : ∀ r : K, r ^ 2 ≠ c)
    [AddCommGroup V] [Module K V]
    [Module (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) V]
    [IsScalarTower K (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) V]
    (hfinKV : Module.finrank K V = 8) :
    ∃ u : Fin 6 → K, u ≠ 0 ∧ albertBiquatForm a b c d u = 0 := by
  classical
  let invQ1 (x : ℍ[K,a,b]) : ℍ[K,a,b] :=
    if h : x = 0 then 0 else ((hQ1_div.isUnit_of_ne_zero x h).unit⁻¹ : ℍ[K,a,b]ˣ)
  let instDivQ1 : DivisionRing ℍ[K,a,b] :=
    { (inferInstance : Ring ℍ[K,a,b]) with
      inv := invQ1
      exists_pair_ne := hQ1_div.nontrivial.exists_pair_ne
      mul_inv_cancel := fun x hx =>
        (congrArg (x * ·) (by simp only [invQ1, hx, ↓reduceDIte])).trans
          (hQ1_div.isUnit_of_ne_zero x hx).mul_val_inv
      inv_zero := by simp only [invQ1, ↓reduceDIte]
      nnqsmul := _
      qsmul := _ }
  let : Module ℍ[K,a,b] V := Module.compHom V
    (Algebra.TensorProduct.includeLeft :
      ℍ[K,a,b] →ₐ[K] TensorProduct K ℍ[K,a,b] ℍ[K,c,d]).toRingHom
  have : IsScalarTower K ℍ[K,a,b] V :=
    ⟨fun r q v => (congrArg (· • v) (TensorProduct.smul_tmul' r q (1 : ℍ[K,c,d])).symm).trans
      (smul_assoc r (q ⊗ₜ[K] (1 : ℍ[K,c,d])) v)⟩
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K V)
  have : FiniteDimensional ℍ[K,a,b] V := Module.Finite.of_restrictScalars_finite K ℍ[K,a,b] V
  have hfinQ1V : Module.finrank ℍ[K,a,b] V = 2 := Nat.mul_left_cancel (by decide : 0 < 4) <| by
    rw [← QuaternionAlgebra.finrank_eq_four a 0 b, Module.finrank_mul_finrank, hfinKV,
      QuaternionAlgebra.finrank_eq_four a 0 b]
  -- Analyze the commuting action of `i₂, j₂ ∈ ℍ[K,c,d]` on the rank-2 `ℍ[K,a,b]`-space `V`.
  let i₂ : ℍ[K,c,d] := ⟨0, 1, 0, 0⟩
  let j₂ : ℍ[K,c,d] := ⟨0, 0, 1, 0⟩
  let act2 (q : ℍ[K,c,d]) (v : V) : V := ((1 : ℍ[K,a,b]) ⊗ₜ[K] q) • v
  have hact2_Q1 (q₁ : ℍ[K,a,b]) (q₂ : ℍ[K,c,d]) (v : V) : act2 q₂ (q₁ • v) = q₁ • act2 q₂ v :=
    show ((1 : ℍ[K,a,b]) ⊗ₜ[K] q₂) • ((q₁ ⊗ₜ[K] (1 : ℍ[K,c,d])) • v) =
      (q₁ ⊗ₜ[K] (1 : ℍ[K,c,d])) • (((1 : ℍ[K,a,b]) ⊗ₜ[K] q₂) • v) by
      simp only [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hact2_mul (q₂ q₂' : ℍ[K,c,d]) (v : V) : act2 (q₂ * q₂') v = act2 q₂ (act2 q₂' v) := by
    simp only [act2, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hact2_add (q₂) (v w : V) : act2 q₂ (v + w) = act2 q₂ v + act2 q₂ w := smul_add _ v w
  have hact2_scal (r : K) (v : V) :
      act2 (algebraMap K ℍ[K,c,d] r) v = (algebraMap K ℍ[K,a,b] r) • v :=
    show ((1 : ℍ[K,a,b]) ⊗ₜ[K] algebraMap K ℍ[K,c,d] r) • v =
      ((algebraMap K ℍ[K,a,b] r) ⊗ₜ[K] (1 : ℍ[K,c,d])) • v by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hi2_sq : i₂ * i₂ = algebraMap K ℍ[K,c,d] c :=
    (quat_pure_sq i₂ rfl).trans (congrArg _ (by ring))
  have hj2_sq : j₂ * j₂ = algebraMap K ℍ[K,c,d] d :=
    (quat_pure_sq j₂ rfl).trans (congrArg _ (by ring))
  have hji2 : j₂ * i₂ = -(i₂ * j₂) := quat_pure_anticomm j₂ i₂ rfl rfl (by ring)
  obtain ⟨v₀, hv₀⟩ := @exists_ne V (Module.nontrivial_of_finrank_pos (R := K) (by omega)) 0
  by_cases hdep : ∃ q : ℍ[K,a,b], act2 i₂ v₀ = q • v₀
  · -- Subcase A: `v₀` is an `i₂`-eigenvector, giving pure `q` with `q² = c`.
    obtain ⟨q, hq⟩ := hdep
    have hq2_eq : q * q = algebraMap K ℍ[K,a,b] c :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, sub_eq_zero, mul_smul, ← hq, ← hact2_Q1, ← hq, ← hact2_mul, hi2_sq,
          hact2_scal] : (q * q - algebraMap K ℍ[K,a,b] c) • v₀ = 0)).resolve_right hv₀)
    have hq_re : q.re = 0 := by_contra fun hre =>
      hc_nsq q.re (quat_re_sq_of_sq_eq_algebraMap h2 hq2_eq hre)
    refine ⟨![q.imI, q.imJ, q.imK, 1, 0, 0], fun h0 => one_ne_zero (congrFun h0 3), ?_⟩
    simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination quat_pure_sq_re hq_re hq2_eq
  · -- Subcase B: `{v₀, act2 i₂ v₀}` is a `ℍ[K,a,b]`-basis of `V`; `j₂` yields commuting `(α, β)`.
    let w₀ : V := act2 i₂ v₀
    have hind : LinearIndependent ℍ[K,a,b] ![v₀, w₀] :=
      Fintype.linearIndependent_iff.mpr fun g hg => by
        rw [Fin.sum_univ_two] at hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv₀
          exact fun i => by fin_cases i <;> assumption
        · refine absurd ⟨-((g 1)⁻¹ * g 0), ?_⟩ hdep
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_smul,
            inv_mul_cancel₀ hg1, one_smul, smul_neg, neg_smul, mul_neg] using
            congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    let basV := basisOfLinearIndependentOfCardEqFinrank hind (Fintype.card_fin 2 ▸ hfinQ1V.symm)
    let α := basV.repr (act2 j₂ v₀) 0
    let β := basV.repr (act2 j₂ v₀) 1
    have hj2v : act2 j₂ v₀ = α • v₀ + β • w₀ := by
      simpa only [Fin.sum_univ_two, basV, α, β, coe_basisOfLinearIndependentOfCardEqFinrank,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        (basV.sum_repr (act2 j₂ v₀)).symm
    have hj2w : act2 j₂ w₀ = (-(algebraMap K ℍ[K,a,b] c * β)) • v₀ + (-α) • w₀ := by
      have hneg : act2 j₂ w₀ = -act2 i₂ (act2 j₂ v₀) := by
        rw [← hact2_mul, hji2]
        simp only [act2, TensorProduct.tmul_neg, neg_smul, ← mul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hneg, hj2v, hact2_add, hact2_Q1, hact2_Q1, ← hact2_mul, hi2_sq, hact2_scal, smul_smul,
        neg_add, ← neg_smul, ← neg_smul, add_comm, Algebra.commutes]
    have hrel : (α * α - algebraMap K ℍ[K,a,b] c * (β * β) -
          algebraMap K ℍ[K,a,b] d) • v₀ + (α * β - β * α) • w₀ = 0 := by
      have hexp : act2 j₂ (act2 j₂ v₀) =
          (α * α - algebraMap K ℍ[K,a,b] c * (β * β)) • v₀ + (α * β - β * α) • w₀ := by
        conv_lhs => rw [hj2v]
        rw [hact2_add, hact2_Q1, hact2_Q1, hj2v, hj2w, smul_add, smul_add,
          smul_smul, smul_smul, smul_smul, smul_smul, mul_neg, mul_neg,
          ← mul_assoc, ← Algebra.commutes c β, mul_assoc, sub_smul, sub_smul, neg_smul, neg_smul]
        abel
      rw [sub_smul, ← add_sub_right_comm, ← hexp, ← hact2_mul, hj2_sq, hact2_scal, sub_self]
    have hlin0 := Fintype.linearIndependent_iff.mp hind
      ![α * α - algebraMap K ℍ[K,a,b] c * (β * β) - algebraMap K ℍ[K,a,b] d, α * β - β * α]
      (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] using hrel)
    exact albert_commuting_pair_isotropic h2 ha hb hc hd hQ2_div α β
      (sub_eq_zero.mp (hlin0 0)) (sub_eq_zero.mp (hlin0 1))

/-- Backward direction of Albert's criterion: if `albertBiquatForm a b c d` is anisotropic over
`K`, then `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` is a division ring. -/
private theorem albert_isDivisionRing_of_anisotropic {a b c d : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    [IsSimpleRing ℍ[K,a,b]] [Algebra.IsCentral K ℍ[K,a,b]]
    [IsSimpleRing ℍ[K,c,d]] [Algebra.IsCentral K ℍ[K,c,d]]
    (haniso : ∀ u : Fin 6 → K, albertBiquatForm a b c d u = 0 → u = 0) :
    IsDivisionRingProp (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) := by
  have hfinT : Module.finrank K (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) = 16 := by
    rw [Module.finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four a 0 b,
      QuaternionAlgebra.finrank_eq_four c 0 d]
  have : IsSimpleRing (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) := isSimpleRing_tensorProduct
  have : Algebra.IsCentral K (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) := isCentral_tensorProduct
  -- Anisotropy of the 6-variable form forces both quaternion factors to be division rings.
  have hQ1_div : IsDivisionRingProp ℍ[K,a,b] :=
    (quaternionAlgebra_four_way_dichotomy h2 ha hb).right.left.mpr fun u v huv => by
      obtain ⟨p, hp_ne, hp_re, hp_sq0⟩ := quat_exists_pure_nilp_of_split h2 ha hb huv
      have hu0 := haniso ![p.imI, p.imJ, p.imK, 0, 0, 0] <| by
        have h := quat_pure_sq_re hp_re (hp_sq0.trans (map_zero _).symm)
        simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination h
      exact hp_ne (QuaternionAlgebra.ext hp_re (congrFun hu0 0) (congrFun hu0 1) (congrFun hu0 2))
  have hQ2_div : IsDivisionRingProp ℍ[K,c,d] :=
    (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mpr fun u v huv => by
      obtain ⟨q, hq_ne, hq_re, hq_sq0⟩ := quat_exists_pure_nilp_of_split h2 hc hd huv
      have hu0 := haniso ![0, 0, 0, q.imI, q.imJ, q.imK] <| by
        have h := quat_pure_sq_re hq_re (hq_sq0.trans (map_zero _).symm)
        simp only [albertBiquatForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -h
      exact hq_ne (QuaternionAlgebra.ext hq_re (congrFun hu0 3) (congrFun hu0 4) (congrFun hu0 5))
  have hc_nsq (r : K) (hr : r ^ 2 = c) : False := by
    obtain ⟨u, v, huv⟩ := exists_norm_rep_of_sq_eq (b := d) h2 hc hr
    exact (quaternionAlgebra_four_way_dichotomy h2 hc hd).right.left.mp hQ2_div u v huv
  -- Apply Wedderburn to `T`: `T ≃ₐ[K] M_n(Δ)` with `n ^ 2 * finrank K Δ = 16`.
  obtain ⟨Δ, instΔ, instAlgΔ, n, rest⟩ :=
    wedderburn_csa_structure (K := K) (A := TensorProduct K ℍ[K,a,b] ℍ[K,c,d])
  obtain ⟨hn1, _, hΔfd, ⟨eT⟩⟩ := rest
  let : DivisionRing Δ := instΔ
  let : Algebra K Δ := instAlgΔ
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    let e1 : TensorProduct K ℍ[K,a,b] ℍ[K,c,d] ≃ₐ[K] Δ :=
      eT.trans (BrauerAndCentralSimple.matrixOneEquiv K Δ)
    refine ⟨inferInstance, fun x hx => ?_⟩
    have hx' : e1 x ≠ 0 := (map_ne_zero_iff e1 e1.injective).mpr hx
    exact ⟨⟨x, e1.symm (e1 x)⁻¹,
      e1.injective (by simp [mul_inv_cancel₀ hx']),
      e1.injective (by simp [inv_mul_cancel₀ hx'])⟩, rfl⟩
  · -- If `n ≥ 2`, build an `8`-dimensional `T`-module `V` (`finrank ℍ[K,a,b] V = 2`).
    exfalso
    have hdim_eq : n * n * Module.finrank K Δ = 16 := by
      have h := eT.toLinearEquiv.finrank_eq
      rw [hfinT, BrauerAndCentralSimple.finrank_matrix_eq] at h
      linarith
    have hΔpos : 1 ≤ Module.finrank K Δ := Module.finrank_pos
    have hn_le4 : n ≤ 4 := by nlinarith
    have hn_ge2 : 2 ≤ n := by omega
    let m : ℕ := if n = 2 then 1 else 2
    have hmn : m * n * Module.finrank K Δ = 8 := by
      dsimp only [m]
      interval_cases n <;> norm_num <;> omega
    let V : Type u := Fin m → Fin n → Δ
    let : Module (Matrix (Fin n) (Fin n) Δ) (Fin n → Δ) := Matrix.Module.matrixModule
    let : Module (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) V := Module.compHom V eT.toRingHom
    have : IsScalarTower K (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) V :=
      ⟨fun r t v => funext fun k =>
        (congrArg (·.mulVec (v k)) (map_smul eT r t)).trans (Matrix.smul_mulVec r (eT t) (v k))⟩
    have hfinKV : Module.finrank K V = 8 := by
      simp only [V, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      linarith
    obtain ⟨u, hu_ne, hal0⟩ :=
      albert_rank2_module_isotropic (V := V) h2 ha hb hc hd hQ1_div hQ2_div hc_nsq hfinKV
    exact hu_ne (haniso u hal0)

/-- **Albert's Biquaternion Division Criterion (1932, `iff`):** for `(2 : K) ≠ 0` and
`a, b, c, d ≠ 0`, the central simple biquaternion algebra `ℍ[K, a, b] ⊗_K ℍ[K, c, d]` is a
division ring iff `albertBiquatForm a b c d` is anisotropic over `K`. -/
theorem albert_biquaternion_division_iff {a b c d : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    IsDivisionRingProp (TensorProduct K ℍ[K,a,b] ℍ[K,c,d]) ↔
      ∀ u : Fin 6 → K, albertBiquatForm a b c d u = 0 → u = 0 := by
  have : IsSimpleRing ℍ[K,a,b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).left
  have : Algebra.IsCentral K ℍ[K,a,b] := (quaternionAlgebra_csa_and_norm_mul h2 ha hb).right.left
  have : IsSimpleRing ℍ[K,c,d] := (quaternionAlgebra_csa_and_norm_mul h2 hc hd).left
  have : Algebra.IsCentral K ℍ[K,c,d] := (quaternionAlgebra_csa_and_norm_mul h2 hc hd).right.left
  exact ⟨albert_anisotropic_of_isDivisionRing,
    albert_isDivisionRing_of_anisotropic h2 ha hb hc hd⟩

end AlbertBiquaternion

end Cslib.Algebra.BrauerAndCentralSimple
