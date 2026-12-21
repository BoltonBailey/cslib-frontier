/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.FactorizationNorm.Approx
public import CslibFrontier.Computability.Communication.FactorizationNorm.Duality
public import CslibFrontier.Computability.Communication.PatternMatrix
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linial–Shraibman Approximate Factorization Norm (`γ₂^α`) and Sherstov Pattern-Matrix Lifting

This module re-exports the weighted spectral/trace-norm duality (`Duality`) and approximate
factorization norm `γ₂^α` / randomized lower bounds (`Approx`) from `FactorizationNorm/`, and proves
Sherstov's `γ₂^α`-pattern-matrix lifting theorem and explicit lower bounds for Inner Product,
Minsky–Papert `AC⁰` Tribes, and Set Disjointness:

1. **Sherstov (2011) `γ₂^α`-Pattern-Matrix Lifting Theorem
   (`gamma2Approx_patternFun_ge_of_isDualPoly`,
   `gamma2Approx_patternFun_ge_of_not_isApproxByDegree`,
   [Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix]):**
   Combining `gamma2Approx_dual_l2_opNorm_lower_bound` ([LinialShraibman2009]) with canonical
   `patternFun`, `patternMatrix`, `IsDualPoly`, `IsApproxByDegree`,
   `exists_isDualPoly_of_not_isApproxByDegree`, and `l2_opNorm_patternMatrix_eq` from
   `PatternMatrix.lean` proves for every `1 ≤ k`, `α : ℝ`, and `¬ IsApproxByDegree d γ f`:
   `ENNReal.ofReal ((((α + 1) / 2) γ - ((α - 1) / 2)) · √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
2. **Explicit `γ₂^α` lower bounds for Inner Product, Minsky–Papert `AC⁰` Tribes, and Set
   Disjointness:**
   - `sqrt_two_pow_le_gamma2Approx_dotProduct`:
     `ENNReal.ofReal (√(2 ^ n)) ≤ γ₂^α(signMatrix ℝ (dotProduct_n))`.
   - `gamma2Approx_patternFun_tribes_ge`:
     `ENNReal.ofReal ((1 / 2) · 2 ^ m) ≤ γ₂^α(signMatrix ℝ (patternFun (4 m³) 4 (tribes ...)))`.
   - `not_isApproxByDegree_nor`, `gamma2Approx_disjointness_ge`,
     `gamma2Approx_three_disjointness_ge`, and
     `PublicCoin.sqrt_disjointness_le_ecomplexityFun_via_gamma2`: Nisan–Szegedy `Ω(√n)` approximate
     degree lower bound for `NOR_n`, pattern-matrix lifting and embedding into `disjointness N`
     (`8 n ≤ N`), yielding `ENNReal.ofReal ((1 / 2) · 2 ^ (Nat.sqrt (N / 80))) ≤ γ₂^3(DISJ_N)` and
     `R_{1/3}(DISJ_N) = Ω(√N)`.

The primary journal text of [LinialShraibman2009] was not directly consulted for theorem-level
locators; the statements below are presented as self-contained formalizations in this library's
exact models.

## Main definitions

* `Cslib.Communication.IsGamma2Approx`: re-exported `α`-approximate factorization witness.
* `Cslib.Communication.gamma2Approx`: re-exported Linial–Shraibman approximate factorization norm.

## Main results

* `Cslib.Communication.gamma2Approx_patternFun_ge_of_isDualPoly`,
  `Cslib.Communication.gamma2Approx_patternFun_ge_of_not_isApproxByDegree`:
  Sherstov's `γ₂^α`-pattern-matrix lifting theorem.
* `Cslib.Communication.not_isApproxByDegree_nor`: Nisan–Szegedy `Ω(√n)` approximate-degree lower
  bound for `NOR_n`.
* `Cslib.Communication.sqrt_two_pow_le_gamma2Approx_dotProduct`,
  `Cslib.Communication.gamma2Approx_patternFun_tribes_ge`,
  `Cslib.Communication.gamma2Approx_disjointness_ge`,
  `Cslib.Communication.gamma2Approx_three_disjointness_ge`,
  `Cslib.Communication.PublicCoin.sqrt_disjointness_le_ecomplexityFun_via_gamma2`: explicit `γ₂^α`
  lower bounds for Inner Product, Minsky–Papert `AC⁰` Tribes, and Set Disjointness.

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
* [M. Minsky and S. Papert, *Perceptrons*][MinskyPapert1969]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

/-- On nonempty domains, `α < 1` makes the band `1 ≤ A x y * M x y ≤ α` empty, so
`gamma2Approx α A = ⊤`. -/
private theorem gamma2Approx_eq_top_of_lt_one {X Y : Type*} [Nonempty X] [Nonempty Y]
    {α : ℝ} (hα : α < 1) (A : Matrix X Y ℝ) : gamma2Approx α A = ⊤ := by
  refine gamma2Approx_eq_top_iff.mpr fun ⟨_, _, _, hbd⟩ => ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  linarith [(hbd x y).1, (hbd x y).2]

/-! ### Sherstov (2011) `γ₂^α`-Pattern-Matrix Lifting Theorem -/

/-- **Sherstov's `γ₂^α`-Pattern-Matrix Lifting Theorem (dual-polynomial form)**
[Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix] (combining
`gamma2Approx_dual_l2_opNorm_lower_bound` [LinialShraibman2009] with
`l2_opNorm_patternMatrix_eq`, Theorem 4.3): if `f : (Fin n → Bool) → Bool` admits a dual
polynomial `ψ` orthogonal to degree `≤ d` with advantage `γ`, then for every `1 ≤ k` and `α : ℝ`,
`ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
-/
theorem gamma2Approx_patternFun_ge_of_isDualPoly {n k d : ℕ} (hk : 1 ≤ k) {α γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ) :
    ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1))) ≤
      gamma2Approx α (signMatrix ℝ (patternFun n k f)) := by
  rcases lt_or_ge α 1 with hα | hα
  · have : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0, hk⟩⟩
    rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Ψ := patternMatrix n k ψ
  have hA : ∀ x y, signMatrix ℝ (patternFun n k f) x y = 1 ∨
      signMatrix ℝ (patternFun n k f) x y = -1 := fun x y => by
    rw [signMatrix_apply_eq_signVal]; cases patternFun n k f x y <;> simp [signVal]
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hcorr :
      γ * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) ≤
        ∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y := by
    have h := sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))
    have hrew : ∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y =
        (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n * ∑ z, ψ z * signVal (f z) := by
      rw [← h]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [Ψ, patternMatrix, patternFun, Matrix.of_apply, signMatrix_apply_eq_signVal]
      ring
    rw [hrew]
    nlinarith [hdual.corr_ge, show (0 : ℝ) ≤ (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n by positivity]
  have hspec_max :
      patternSpectralMax n k ψ ≤ (1 / (2 : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    have h1 := patternSpectralMax_le_of_pure_high_degree (d := d + 1) hk ψ
      fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS)
    have hexp : 𝔼 z : Fin n → Bool, |ψ z| = 1 / (2 : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card, hdual.l1_eq_one]
      simp
    rwa [hexp] at h1
  obtain ⟨hcardX, hcardY⟩ := card_patternSides_real n k
  have hspec_prod :
      Real.sqrt ((Fintype.card (Fin n → Fin k → Bool) : ℝ) *
        (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ)) * ‖Ψ‖ ≤
      ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    rw [hcardX, hcardY, l2_opNorm_patternMatrix_eq hk ψ, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
    calc (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * patternSpectralMax n k ψ
        ≤ (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n *
            ((1 / (2 : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) :=
          mul_le_mul_of_nonneg_left hspec_max (by positivity)
      _ = ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
          rw [mul_pow]; field_simp
  have hdual_lb := gamma2Approx_dual_l2_opNorm_lower_bound (α := α) hA Ψ
  have hlhs_ge :
      (((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) ≤
      ((α + 1) / 2) * (∑ x, ∑ y, signMatrix ℝ (patternFun n k f) x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x, ∑ y, |Ψ x y|) := by
    rw [hnorm_eq]
    have h1 := mul_le_mul_of_nonneg_left hcorr (by linarith : (0 : ℝ) ≤ (α + 1) / 2)
    linarith
  have hpos_q : (0 : ℝ) < ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    positivity
  have hcomb :
      ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n)) ≤
        gamma2Approx α (signMatrix ℝ (patternFun n k f)) *
          ENNReal.ofReal (((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) :=
    (ENNReal.ofReal_le_ofReal hlhs_ge).trans
      (hdual_lb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hspec_prod) _))
  have hdiv := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos_q)
    ENNReal.ofReal_ne_top).mpr hcomb
  rw [← ENNReal.ofReal_div_of_pos hpos_q] at hdiv
  have hsimp :
      (((α + 1) / 2) * γ - ((α - 1) / 2)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) /
          (((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / Real.sqrt ((k : ℝ) ^ (d + 1))) =
        (((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1)) := by
    field_simp
  rwa [hsimp] at hdiv

/-- **Sherstov's `γ₂^α`-Pattern-Matrix Lifting Theorem (approximate-degree form)**
[Sherstov, Theorem 1.1][Sherstov2011PatternMatrix]: if `¬ IsApproxByDegree d γ f`, then for every
`1 ≤ k` and `α : ℝ`,
`ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * √(k ^ (d + 1))) ≤ γ₂^α(patternFun n k f)`.
-/
theorem gamma2Approx_patternFun_ge_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {α γ : ℝ} {f : (Fin n → Bool) → Bool}
    (hnot : ¬ IsApproxByDegree d γ f) :
    ENNReal.ofReal ((((α + 1) / 2) * γ - ((α - 1) / 2)) * Real.sqrt ((k : ℝ) ^ (d + 1))) ≤
      gamma2Approx α (signMatrix ℝ (patternFun n k f)) := by
  rcases lt_or_ge α 1 with hα | hα
  · have : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0, hk⟩⟩
    rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  by_cases hγ : 0 ≤ γ
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hγ hnot
    exact gamma2Approx_patternFun_ge_of_isDualPoly hk hdual
  · have hcoef : ((α + 1) / 2) * γ - ((α - 1) / 2) ≤ 0 := by nlinarith
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hcoef (Real.sqrt_nonneg _))]
    exact zero_le

/-! ### Explicit `γ₂^α` Lower Bounds (`IP_n`, `AC⁰` Tribes, and `DISJ_N`) -/

/-- **Inner Product mod 2 (`2 ^ Ω(n)`)**: for every `n : ℕ` and every `α : ℝ`,
`ENNReal.ofReal (√(2 ^ n)) ≤ γ₂^α(signMatrix ℝ (dotProduct_n))`. -/
theorem sqrt_two_pow_le_gamma2Approx_dotProduct (n : ℕ) (α : ℝ) :
    ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ n)) ≤
      gamma2Approx α (signMatrix ℝ (fun x y : BitString n => x ⬝ᵥ y)) := by
  have h1 : Real.sqrt ((2 : ℝ) ^ n) ≤
      marginComplexity (fun x y : BitString n => x ⬝ᵥ y) := by
    simpa [Fintype.card_fin] using sqrt_two_pow_le_marginComplexity_dotProduct (ι := Fin n)
  exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx α _)

private theorem half_mul_two_pow_le_gamma2Approx_patternFun_four {n d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d (1 - 1 / (α + 1)) f) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (d + 1)) ≤
      gamma2Approx α (signMatrix ℝ (patternFun n 4 f)) := by
  have hα1 : (0 : ℝ) < α + 1 := by linarith
  have hlift := gamma2Approx_patternFun_ge_of_not_isApproxByDegree (k := 4) (by omega) (α := α)
    hnot
  have hcoef : ((α + 1) / 2) * (1 - 1 / (α + 1)) - (α - 1) / 2 = 1 / 2 := by
    field_simp
    ring
  have hpow : Real.sqrt (((4 : ℕ) : ℝ) ^ (d + 1)) = (2 : ℝ) ^ (d + 1) := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (d + 1), pow_mul,
      Real.sqrt_sq (by positivity)]
  rwa [hcoef, hpow] at hlift

/-- **Minsky–Papert `AC⁰` Tribes (`2 ^ Ω(m) = 2 ^ Ω(N^{1/3})`)**: for every `m : ℕ` and `α : ℝ`,
`ENNReal.ofReal ((1 / 2) * 2 ^ m) ≤ γ₂^α(signMatrix ℝ (patternFun (4 m³) 4 (tribes (4 m²) m)))`. -/
theorem gamma2Approx_patternFun_tribes_ge (m : ℕ) (α : ℝ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
      gamma2Approx α
        (signMatrix ℝ (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m))) := by
  rcases lt_or_ge α 1 with hα | hα
  · rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, mul_one]
    have h1 : (1 / 2 : ℝ) ≤ marginComplexity
        (patternFun (0 * (4 * 0 ^ 2)) 4 (BitString.tribes (4 * 0 ^ 2) 0)) := by
      linarith [one_le_marginComplexity
        (f := patternFun (0 * (4 * 0 ^ 2)) 4 (BitString.tribes (4 * 0 ^ 2) 0))]
    exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx α _)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hγ_lt : 1 - 1 / (α + 1) < 1 := by
      linarith [div_pos one_pos (by linarith : (0 : ℝ) < α + 1)]
    have hnot_ptf : ¬ BitString.IsPTF (m - 1) (BitString.tribes (4 * m ^ 2) m) :=
      BitString.not_isPTF_minskyPapert_of_lt (by omega)
    have hlift := half_mul_two_pow_le_gamma2Approx_patternFun_four (d := m - 1) hα
      (not_isApproxByDegree_of_not_isPTF hγ_lt hnot_ptf)
    rwa [Nat.sub_add_cancel hm1] at hlift

/-- **Nisan–Szegedy `Ω(√n)` approximate-degree lower bound for `NOR_n`** [NisanSzegedy1994]:
if `2 * d ^ 2 < (1 - ε) * n`, then `NOR_n` cannot be `ε`-approximated by any real polynomial of
degree at most `d`. -/
theorem not_isApproxByDegree_nor {n d : ℕ} {ε : ℝ}
    (hd : 2 * (d : ℝ) ^ 2 < (1 - ε) * n) :
    ¬ IsApproxByDegree d ε (fun z : BitString n => decide (∀ i : Fin n, z i = false)) := by
  intro ⟨p, hp_deg, hp_err⟩
  let q : BitString n → ℝ := (1 / 2 : ℝ) • (p + fun _ => (1 : ℝ))
  have hq_deg : q ∈ BitString.lowDegree ℝ (Fin n) d :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hp_deg (BitString.const_mem_lowDegree d 1))
  have hq_err (z : BitString n) :
      |q z - BitString.bitVal ℝ (threshold n 1 z)| ≤ ε / 2 := by
    have hnot : decide (∀ i : Fin n, z i = false) = !threshold n 1 z := by
      rw [threshold_one_right, ← decide_not, decide_eq_decide]
      simp
    have hsign : signVal (decide (∀ i : Fin n, z i = false)) =
        2 * BitString.bitVal ℝ (threshold n 1 z) - 1 := by
      rw [hnot]
      cases threshold n 1 z <;> norm_num [signVal]
    have herr := hp_err z
    rw [hsign, abs_sub_comm] at herr
    have hsub : q z - BitString.bitVal ℝ (threshold n 1 z) =
        (p z - (2 * BitString.bitVal ℝ (threshold n 1 z) - 1)) / 2 := by
      simp only [q, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hns := QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree hq_deg hq_err
  rw [QueryComplexity.blockSensitivity_threshold_one_right] at hns
  linarith

/-- Coordinate equivalence flattening `(Fin n, Fin 4, Fin 2)` onto `Fin (8 * n)` via
`finProdFinEquiv`. -/
private def disjCoordEquiv (n : ℕ) : Fin n × (Fin 4 × Fin 2) ≃ Fin (8 * n) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv |>.trans finProdFinEquiv).trans (finCongr (by ring))

private def disjEmbed {n N : ℕ} (g : Fin n → Fin 4 → Fin 2 → Bool) : BitString N :=
  fun idx =>
    if hlt : idx.val < 8 * n then
      let c := (disjCoordEquiv n).symm ⟨idx.val, hlt⟩
      g c.1 c.2.1 c.2.2
    else false

private def disjEmbedAlice {n N : ℕ} (x : Fin n → Fin 4 → Bool) : BitString N :=
  disjEmbed fun i j c => x i j == decide (c = 1)

private def disjEmbedBob {n N : ℕ} (y : (Fin n → Fin 4) × (Fin n → Bool)) : BitString N :=
  disjEmbed fun i j c => (j == y.1 i) && (decide (c = 1) == !y.2 i)

private theorem disjointness_disjEmbed {n N : ℕ} (h : 8 * n ≤ N)
    (x : Fin n → Fin 4 → Bool) (y : (Fin n → Fin 4) × (Fin n → Bool)) :
    disjointness (disjEmbedAlice (N := N) x) (disjEmbedBob (N := N) y) =
      patternFun n 4 (fun z : BitString n => decide (∀ i : Fin n, z i = false)) x y := by
  unfold disjointness patternFun patternProj
  refine decide_eq_decide.mpr ⟨fun hall i => ?_, fun hall idx => ?_⟩
  · let c : Fin 2 := if !y.2 i then 1 else 0
    let idx : Fin N := Fin.castLE h (disjCoordEquiv n (i, y.1 i, c))
    have hlt : idx.val < 8 * n := (disjCoordEquiv n (i, y.1 i, c)).isLt
    have hidx := hall idx
    simp only [disjEmbedAlice, disjEmbedBob, disjEmbed, hlt, ↓reduceDIte] at hidx
    rw [show (disjCoordEquiv n).symm ⟨idx.val, hlt⟩ = (i, y.1 i, c) from
      (disjCoordEquiv n).symm_apply_apply (i, y.1 i, c)] at hidx
    cases hx : x i (y.1 i) <;> cases hw : y.2 i <;> simp_all [c]
  · by_cases hlt : idx.val < 8 * n
    · simp only [disjEmbedAlice, disjEmbedBob, disjEmbed, hlt, ↓reduceDIte]
      set c := (disjCoordEquiv n).symm ⟨idx.val, hlt⟩
      by_cases hj : c.2.1 = y.1 c.1
      · have hi := hall c.1
        rw [hj]
        cases hb : decide (c.2.2 = 1) <;>
          cases hx : x c.1 (y.1 c.1) <;> cases hw : y.2 c.1 <;> simp_all
      · simp [hj]
    · simp [disjEmbedAlice, disjEmbed, hlt]

/-- **Set Disjointness `γ₂^α` lower bound (general `α : ℝ`)**: for any `α : ℝ` and `d, N : ℕ`
with `2 * (α + 1) * d ^ 2 < N / 8`,
`ENNReal.ofReal ((1 / 2) * 2 ^ (d + 1)) ≤ γ₂^α(signMatrix ℝ (disjointness : BitString N → ...))`. -/
theorem gamma2Approx_disjointness_ge {N d : ℕ} {α : ℝ}
    (hd : 2 * (α + 1) * (d : ℝ) ^ 2 < (N / 8 : ℕ)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (d + 1)) ≤
      gamma2Approx α (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)) := by
  rcases lt_or_ge α 1 with hα | hα
  · rw [gamma2Approx_eq_top_of_lt_one hα]
    exact le_top
  set n := N / 8
  have hfit : 8 * n ≤ N := Nat.mul_div_le N 8
  have hd_nor : 2 * (d : ℝ) ^ 2 < (1 - (1 - 1 / (α + 1))) * n := by
    rw [sub_sub_cancel, one_div_mul_eq_div, lt_div_iff₀ (by linarith : (0 : ℝ) < α + 1)]
    linarith
  have hlift :=
    half_mul_two_pow_le_gamma2Approx_patternFun_four hα (not_isApproxByDegree_nor hd_nor)
  have hsubmat :
      signMatrix ℝ (patternFun n 4 (fun z : BitString n => decide (∀ i : Fin n, z i = false))) =
      (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)).submatrix
        (disjEmbedAlice (N := N)) (disjEmbedBob (N := N)) := by
    ext x y
    simp only [Matrix.submatrix_apply, signMatrix_apply_eq_signVal, disjointness_disjEmbed hfit]
  exact hlift.trans
    (hsubmat ▸ gamma2Approx_comp_le (disjEmbedAlice (N := N)) (disjEmbedBob (N := N)))

/-- **Closed-form `γ₂^3(DISJ_N) ≥ (1 / 2) * 2 ^ √(N / 80)` lower bound for all `N : ℕ`**
[Sherstov2011PatternMatrix][LinialShraibman2009]: immediately gives `2 ^ Ω(√N)` approximate
factorization norm for Set Disjointness, matching Razborov (2003) / Sherstov (2011). -/
theorem gamma2Approx_three_disjointness_ge (N : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (Nat.sqrt (N / 80))) ≤
      gamma2Approx 3 (signMatrix ℝ (disjointness : BitString N → BitString N → Bool)) := by
  by_cases hN : N < 80
  · have hq : N / 80 = 0 := Nat.div_eq_of_lt hN
    rw [hq, Nat.sqrt_zero, pow_zero, mul_one]
    have h1 : (1 / 2 : ℝ) ≤ marginComplexity (disjointness : BitString N → BitString N → Bool) := by
      linarith [one_le_marginComplexity (f := (disjointness : BitString N → BitString N → Bool))]
    exact (ENNReal.ofReal_le_ofReal h1).trans (marginComplexity_le_gamma2Approx 3 _)
  · push Not at hN
    set s := Nat.sqrt (N / 80)
    have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    set d := s - 1
    have hd_succ : d + 1 = s := Nat.sub_add_cancel hs_pos
    have hd_lt : 2 * (3 + 1 : ℝ) * (d : ℝ) ^ 2 < ((N / 8 : ℕ) : ℝ) := by
      have hd_nat : 8 * d ^ 2 < N / 8 := by
        have hlt_s : d < s := by omega
        have hsq_s : s * s ≤ N / 80 := Nat.sqrt_le (N / 80)
        have hsq_d : d ^ 2 < N / 80 := by nlinarith
        omega
      cast_linarith [hd_nat]
    simpa only [hd_succ] using gamma2Approx_disjointness_ge (N := N) (d := d) (α := 3) hd_lt

/-- **End-to-end `γ₂^3` lower bound on public-coin Set Disjointness (`R_{1/3}(DISJ_N) = Ω(√N)`)**:
combining `gamma2Approx_three_disjointness_ge` with
`PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le`. -/
theorem PublicCoin.sqrt_disjointness_le_ecomplexityFun_via_gamma2 {N c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString N → BitString N → Bool) ≤ c) :
    (2 : ℝ) ^ (Nat.sqrt (N / 80)) ≤ 6 * Real.sqrt ((2 : ℝ) ^ c) := by
  have hlb := gamma2Approx_three_disjointness_ge N
  have hub := PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le hc
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hub)
  linarith

end Cslib.Communication
