/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.ThresholdDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold

/-!
# Generalized Discrepancy and Approximate-Degree LP Duality

Defines the `ℓ¹`-normalized distribution `absPMF` of a nonzero real matrix and proves the
generalized discrepancy bound for two-party deterministic, public-coin, and private-coin
protocols (`Protocol.generalized_discrepancy_bound`, `PublicCoin.generalized_discrepancy_bound`,
`PrivateCoin.generalized_discrepancy_bound`), together with `IsApproxByDegree`, `IsDualPoly`,
and the LP-duality theorem `exists_isDualPoly_of_not_isApproxByDegree`
[Sherstov, Fact 2.1, Theorem 2.4][Sherstov2011PatternMatrix].

## Main definitions

* `Cslib.Communication.absPMF`: `ℓ¹`-normalized distribution `|Ψ x y| / ‖Ψ‖₁` of a nonzero matrix.
* `Cslib.Communication.IsApproxByDegree`: `ε`-approximation in `ℓ^∞` by degree-`d` polynomials.
* `Cslib.Communication.IsDualPoly`: a degree-`d` dual polynomial with advantage `γ`.

## Main results

* `Cslib.Communication.Protocol.generalized_discrepancy_bound`,
  `Cslib.Communication.PublicCoin.generalized_discrepancy_bound`,
  `Cslib.Communication.PrivateCoin.generalized_discrepancy_bound`: generalized discrepancy method
  bounds.
* `Cslib.Communication.isPTF_of_isApproxByDegree`: relation between PTFs and `IsApproxByDegree`.
* `Cslib.Communication.exists_isDualPoly_of_not_isApproxByDegree`: dual polynomial existence via
  Hahn–Banach separation.

## References

* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix].
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators

/-! ### Generalized discrepancy method -/

/-- Normalize a nonzero real matrix `Ψ` to the probability mass function `|Ψ x y| / ‖Ψ‖₁`. -/
@[expose]
noncomputable def absPMF {X Y : Type*} [Fintype X] [Fintype Y] (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) : PMF (X × Y) :=
  PMF.ofFintype (fun q : X × Y => ENNReal.ofReal (|Ψ q.1 q.2| / ∑ x, ∑ y, |Ψ x y|)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (abs_nonneg _) hnorm.le),
      Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.sum_div]
    rw [div_self hnorm.ne', ENNReal.ofReal_one]

private theorem absPMF_toReal {X Y : Type*} [Fintype X] [Fintype Y] (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) (x : X) (y : Y) :
    (absPMF Ψ hnorm (x, y)).toReal = |Ψ x y| / ∑ a, ∑ b, |Ψ a b| := by
  simp only [absPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hnorm.le)

/-- **Generalized discrepancy bound for deterministic protocols**
[Sherstov, Theorem 2.4][Sherstov2011PatternMatrix]: if `Ψ` has positive `ℓ¹` norm, correlation at
least `γ * ‖Ψ‖₁` with `f`, and rectangle sums bounded by `D * ‖Ψ‖₁`, then any deterministic
protocol `P` erring with probability at most `ε` under `|Ψ| / ‖Ψ‖₁` satisfies
`γ - 2 * ε ≤ 2 ^ P.depth * D`. -/
theorem Protocol.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Protocol X Y Bool) (f : X → Y → Bool) (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (herr : P.distributionalError (absPMF Ψ hnorm) (fun x y b => f x y = b) ≤ ε) :
    γ - 2 * ε ≤ (2 : ℝ) ^ P.depth * D := by
  classical
  set Z : ℝ := ∑ x, ∑ y, |Ψ x y|
  let ν := absPMF Ψ hnorm
  let g : X → Y → Bool := fun x y => decide (Ψ x y < 0)
  have hνg (x : X) (y : Y) : (ν (x, y)).toReal * signVal (g x y) = Ψ x y / Z := by
    rw [absPMF_toReal]
    by_cases h : Ψ x y < 0
    · simp only [g, decide_eq_true h, signVal_true, abs_of_neg h, Z]
      ring
    · simp only [g, decide_eq_false h, signVal_false, abs_of_nonneg (not_lt.mp h), mul_one, Z]
  have hdisc : discrepancy ν g ≤ D := ciSup_le fun S => by
    simp_rw [hνg, ← Finset.sum_div, abs_div, abs_of_pos hnorm]
    exact (div_le_iff₀ hnorm).mpr (hrect S.1 S.2)
  have hupper : |∑ x, ∑ y, (Ψ x y / Z) * signVal (P.run x y)| ≤ (2 : ℝ) ^ P.depth * D := by
    have h1 := P.abs_sum_mul_signVal_le ν g
    simp_rw [hνg] at h1
    have hleaf : (P.leafCount : ℝ) ≤ (2 : ℝ) ^ P.depth := by
      exact_mod_cast P.leafCount_le_two_pow_depth
    exact h1.trans <| (mul_le_mul_of_nonneg_left hdisc (Nat.cast_nonneg _)).trans <|
      mul_le_mul_of_nonneg_right hleaf (discrepancy_nonneg.trans hdisc)
  have herr_sum : ∑ x, ∑ y, (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤ ε := by
    rw [Protocol.distributionalError, PMF.errorProb_eq_sum, Fintype.sum_prod_type] at herr
    refine le_trans (le_of_eq ?_) herr
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : f x y = P.run x y <;> simp [h, absPMF_toReal, Z]
  have hpt (x : X) (y : Y) :
      Ψ x y / Z * signVal (f x y) - 2 * (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤
        Ψ x y / Z * signVal (P.run x y) := by
    by_cases h : f x y = P.run x y
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have hneg : signVal (P.run x y) = -signVal (f x y) := by
        cases hf : f x y <;> cases hp : P.run x y <;> simp_all
      rw [hneg, mul_neg]
      have h1 : Ψ x y / Z * signVal (f x y) ≤ |Ψ x y| / Z := by
        calc Ψ x y / Z * signVal (f x y) ≤ |Ψ x y / Z * signVal (f x y)| := le_abs_self _
          _ = |Ψ x y| / Z := by rw [abs_mul, abs_signVal, mul_one, abs_div, abs_of_pos hnorm]
      linarith
  have hsum_pt :
      (∑ x, ∑ y, Ψ x y / Z * signVal (f x y)) -
        2 * ∑ x, ∑ y, (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤
        ∑ x, ∑ y, Ψ x y / Z * signVal (P.run x y) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) fun x _ =>
        Finset.sum_le_sum (s := Finset.univ) fun y _ => hpt x y
  have hcorr' : γ ≤ ∑ x, ∑ y, Ψ x y / Z * signVal (f x y) := by
    have : ∑ x, ∑ y, Ψ x y / Z * signVal (f x y) = (∑ x, ∑ y, Ψ x y * signVal (f x y)) / Z := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, le_div_iff₀ hnorm]
    exact hcorr
  exact (by linarith : γ - 2 * ε ≤ ∑ x, ∑ y, Ψ x y / Z * signVal (P.run x y)).trans
    ((le_abs_self _).trans hupper)

/-- **Generalized discrepancy bound for public-coin randomized protocols**
[Sherstov, Theorem 2.4][Sherstov2011PatternMatrix]: if `μ` solves `f` with worst-case error at
most `ε` and depth at most `c`, then `γ - 2 * ε ≤ 2 ^ c * D`. -/
theorem PublicCoin.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PublicCoin X Y Bool} {c : ℕ} {f : X → Y → Bool} (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (hsol : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    γ - 2 * ε ≤ (2 : ℝ) ^ c * D := by
  obtain ⟨P, hPmem, hPerr⟩ := hsol.exists_distributionalError_le (absPMF Ψ hnorm) (by simp)
  have hPdepth : P.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_depth hPmem).trans hdepth)
  have hD_nn : 0 ≤ D := by
    have := le_trans (abs_nonneg _) (hrect ∅ ∅)
    nlinarith
  calc γ - 2 * ε ≤ (2 : ℝ) ^ P.depth * D :=
        P.generalized_discrepancy_bound f Ψ hnorm hcorr hrect hPerr
    _ ≤ (2 : ℝ) ^ c * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hPdepth) hD_nn

/-- **Generalized discrepancy bound for private-coin randomized protocols**: follows immediately
from the public-coin bound via `PrivateCoin.toPublicCoin`. -/
theorem PrivateCoin.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {a b c : ℕ} {P : PrivateCoin a b X Y Bool} {f : X → Y → Bool} (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (hsol : P.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : P.depth ≤ c) :
    γ - 2 * ε ≤ (2 : ℝ) ^ c * D := by
  refine PublicCoin.generalized_discrepancy_bound (μ := P.toPublicCoin) Ψ hnorm hcorr hrect
    hsol.toPublicCoin ?_
  calc P.toPublicCoin.depth ≤ P.depth := PrivateCoin.depth_toPublicCoin_le P
    _ ≤ c := Nat.cast_le.mpr hdepth

/-! ### Approximate degree and LP duality -/

/-- A Boolean function `f : (Fin n → Bool) → Bool` is `ε`-approximated in `ℓ^∞` by degree-`d`
real polynomials when there exists `p ∈ BitString.lowDegree ℝ (Fin n) d` with
`|signVal (f z) - p z| ≤ ε` for every `z` [Sherstov, Section 2.1][Sherstov2011PatternMatrix]. -/
@[expose]
def IsApproxByDegree {n : ℕ} (d : ℕ) (ε : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ p : (Fin n → Bool) → ℝ, p ∈ lowDegree ℝ (Fin n) d ∧ ∀ z, |signVal (f z) - p z| ≤ ε

/-- A *dual polynomial* of pure high degree `> d` and advantage `γ` for `f : (Fin n → Bool) → Bool`
is a real function `ψ` orthogonal to all degree-`≤ d` characters, with `∑ z, |ψ z| = 1` and
`γ ≤ ∑ z, ψ z * signVal (f z)` [Sherstov, Fact 2.1][Sherstov2011PatternMatrix]. -/
structure IsDualPoly {n : ℕ} (d : ℕ) (γ : ℝ) (f : (Fin n → Bool) → Bool)
    (ψ : (Fin n → Bool) → ℝ) : Prop where
  /-- Orthogonality to all characters of degree at most `d`. -/
  orth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0
  /-- `ℓ¹` normalization `∑ z, |ψ z| = 1`. -/
  l1_eq_one : ∑ z, |ψ z| = 1
  /-- Correlation with `signVal ∘ f` is at least `γ`. -/
  corr_ge : γ ≤ ∑ z, ψ z * signVal (f z)

/-- If `f` is `ε`-approximated by a degree-`d` polynomial with `ε < 1`, then `f` is a polynomial
threshold function of degree at most `d` (`BitString.IsPTF d f`). -/
theorem isPTF_of_isApproxByDegree {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : ε < 1) (h : IsApproxByDegree d ε f) : IsPTF d f := by
  obtain ⟨p, hpdeg, hperr⟩ := h
  refine isPTF_iff.mpr ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.mp hpdeg, fun z => ?_⟩
  have h1 := hperr z
  have h2 : signVal (f z) * (signVal (f z) - p z) ≤ ε := by
    calc signVal (f z) * (signVal (f z) - p z)
        ≤ |signVal (f z) * (signVal (f z) - p z)| := le_abs_self _
      _ = |signVal (f z) - p z| := by rw [abs_mul, abs_signVal, one_mul]
      _ ≤ ε := h1
  have h3 : signVal (f z) * (signVal (f z) - p z) = 1 - signVal (f z) * p z := by
    rw [mul_sub, signVal_mul_self]
  linarith

/-- Contrapositive: if `¬ IsPTF d f`, then `f` cannot be `ε`-approximated by any degree-`d`
polynomial for any `ε < 1`. -/
theorem not_isApproxByDegree_of_not_isPTF {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : ε < 1) (h : ¬ IsPTF d f) : ¬ IsApproxByDegree d ε f :=
  fun happrox => h (isPTF_of_isApproxByDegree hε happrox)

/-- **Approximate-degree LP duality** [Sherstov, Fact 2.1][Sherstov2011PatternMatrix]: if `f`
cannot be `ε`-approximated by a degree-`d` real polynomial (`0 ≤ ε`), then there exists a dual
polynomial `ψ` orthogonal to all degree-`≤ d` characters with `∑ z, |ψ z| = 1` and correlation
strictly greater than `ε` (hence `IsDualPoly d ε f ψ`). -/
theorem exists_isDualPoly_of_not_isApproxByDegree {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : 0 ≤ ε) (hnot : ¬ IsApproxByDegree d ε f) :
    ∃ ψ : (Fin n → Bool) → ℝ, IsDualPoly d ε f ψ ∧ ε < ∑ z, ψ z * signVal (f z) := by
  have hnot_bit : ¬ ∃ q ∈ lowDegree ℝ (Fin n) d, ∀ z, |q z - bitVal ℝ (f z)| ≤ ε / 2 := by
    rintro ⟨q, hq, hq_err⟩
    refine hnot ⟨1 - (2 : ℝ) • q,
      one_sub_mem_lowDegree (Submodule.smul_mem _ (2 : ℝ) hq), fun z => ?_⟩
    rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, signVal_eq_one_sub_two_mul_bitVal]
    have hqz := hq_err z
    rw [show 1 - 2 * bitVal ℝ (f z) - (1 - 2 * q z) = 2 * (q z - bitVal ℝ (f z)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨w, hw⟩ := Cslib.BooleanAnalysis.exists_hasApproxDual_of_not_exists_approx
    (by linarith : 0 ≤ ε / 2) hnot_bit
  obtain ⟨ψ, hψ, hl1⟩ := hw.exists_norm_one
  have hdeg := hψ.pureHighDegree.neg
  have hcorr : ε < ∑ z, (-ψ z) * signVal (f z) := by
    have hs := hψ.pureHighDegree.sum_signVal_mul_eq_neg_two_mul_bitVal (f := f)
    have hgt := hψ.corr_gt
    rw [hl1, mul_one] at hgt
    have h1 : (∑ z, (-ψ z) * signVal (f z)) = 2 * ∑ z, bitVal ℝ (f z) * ψ z := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, mul_comm (ψ _)]
      linarith
    linarith
  refine ⟨fun z => -ψ z, ⟨Cslib.BooleanAnalysis.hasPureHighDegree_iff.1 hdeg, ?_, hcorr.le⟩, hcorr⟩
  simpa only [abs_neg] using hl1


end Cslib.Communication
