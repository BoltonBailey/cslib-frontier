/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Folding
public import CslibFrontier.Crypto.Protocols.ZK.Folding
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.BundleIOPPSoundness
public import CslibFrontier.Foundations.Data.Code.ReedSolomon

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Constrained Reed–Solomon Codes and Affine Sumcheck Folding for WHIR

This module formalizes Constrained Reed–Solomon (`CRS`) codes, hypercube weight functionals,
evaluation-as-weight embeddings (`powWeight` and canonical `Cslib.BitString.indicatorWeight`),
affine 2-to-1 polynomial/word folding,
degree-2 sumcheck round polynomials, multi-constraint batching, and a companion two-to-one affine
CRS batch-folding `Cslib.Crypto.Protocols.ZK.FoldingScheme` at fixed weight `w`
([ArnonChiesaFenziYogev2025], locator not verified).

## Architecture and Canonical Reuse

* **Reed–Solomon codes:** `constrainedRS` is defined directly as a subcode of
  `Cslib.Code.reedSolomon`, inheriting MDS distance bounds
  (`Cslib.Code.le_hammingNorm_of_mem_reedSolomon`).
* **Boolean hypercube indexing:** `hypercubeWeightSum` indexes polynomial coefficients directly via
  the canonical little-endian equivalence `Cslib.BitString.equivFin`.
* **Multilinear extensions:** `hypercubeWeightSum m (Cslib.BitString.indicatorWeight r) f`
  coincides identically with
  `Cslib.Code.Capacity.mleEval m f r` from
  `CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.BundleIOPPSoundness`, while
  `hypercubeWeightSum m (powWeight m x) f` coincides with univariate evaluation `f.eval x` for all
  polynomials of degree `< 2 ^ m`.
* **Coset folding:** `affineFoldWord g ω u z = (1 - z) • fold2Even u + z • fold2Odd g ω u` reuses
  `Cslib.Crypto.Protocols.FRI.fold2Even`, `fold2Odd`, `polyComp`, `reconstructPoly`, and
  `cosetPoint`, and rewrites directly as the affine line
  `fold2Even u + z • (fold2Odd g ω u - fold2Even u)` for Reed–Solomon proximity-gap reuse.
* **Folding scheme bridge:** `whirCRSFoldingScheme` instantiates
  `Cslib.Crypto.Protocols.ZK.FoldingScheme` for two-to-one affine CRS batch-folding at fixed
  hypercube weight `w` (combining two `CRSInstance`s sharing weight `w` via `(1 - z, z)`, distinct
  from WHIR's 2-to-1 domain-halving sumcheck-folding step) with completeness, `2`-special
  soundness, and interactive soundness `≤ 1 / |F|`.

## Main definitions

* `Cslib.Crypto.Protocols.WHIR.hypercubeWeightSum`,
  `Cslib.Crypto.Protocols.WHIR.hypercubeWeightLinear`: weighted hypercube sum functional on `F[X]`.
* `Cslib.Crypto.Protocols.WHIR.powWeight`: univariate power-evaluation weight (multilinear equality
  weight reuses `Cslib.BitString.indicatorWeight`).
* `Cslib.Crypto.Protocols.WHIR.weightEven`, `Cslib.Crypto.Protocols.WHIR.weightOdd`,
  `Cslib.Crypto.Protocols.WHIR.foldWeight`: even/odd splitting and affine folding of weight tables.
* `Cslib.Crypto.Protocols.WHIR.affineFoldPoly`, `Cslib.Crypto.Protocols.WHIR.affineFoldFiber`,
  `Cslib.Crypto.Protocols.WHIR.affineFoldWord`: affine 2-to-1 polynomial, fiber, and coset-word
  folding operators.
* `Cslib.Crypto.Protocols.WHIR.sumcheckRoundPoly`: degree-`≤ 2` WHIR sumcheck round polynomial.
* `Cslib.Crypto.Protocols.WHIR.constrainedRS`: Constrained Reed–Solomon code `CRS[F, α, m, w, σ]`.
* `Cslib.Crypto.Protocols.WHIR.combineWeights`, `Cslib.Crypto.Protocols.WHIR.combineTargets`,
  `Cslib.Crypto.Protocols.WHIR.constraintMismatchPoly`: power-batching of base weight constraints
  with out-of-domain and shift evaluation claims.
* `Cslib.Crypto.Protocols.WHIR.whirCRSFoldingScheme`,
  `Cslib.Crypto.Protocols.WHIR.whirCRSExtract`: two-to-one affine CRS batch-folding
  `ZK.FoldingScheme` at fixed weight `w`.

## Main results

* `Cslib.Crypto.Protocols.WHIR.hypercubeWeightSum_eqWeight`: exact equality with
  `Cslib.Code.Capacity.mleEval`.
* `Cslib.Crypto.Protocols.WHIR.hypercubeWeightSum_powWeight`: univariate evaluation equals
  `powWeight` hypercube sum for `f.degree < 2 ^ m`.
* `Cslib.Crypto.Protocols.WHIR.sumcheckRoundPoly_eval`,
  `Cslib.Crypto.Protocols.WHIR.sumcheckRoundPoly_eval_zero_add_one`: exact sumcheck folding and
  hypercube-sum identities.
* `Cslib.Crypto.Protocols.WHIR.affineFoldWord_eval`,
  `Cslib.Crypto.Protocols.WHIR.affineFoldWord_mem_reedSolomon`,
  `Cslib.Crypto.Protocols.WHIR.affineFoldWord_mem_constrainedRS`: exact evaluation commutation and
  Reed–Solomon / CRS folding closure.
* `Cslib.Crypto.Protocols.WHIR.le_hammingDist_of_mem_constrainedRS`: MDS distance lower bound for
  `constrainedRS`.
* `Cslib.Crypto.Protocols.WHIR.hypercubeWeightSum_combineWeights_sub`: exact polynomial discrepancy
  identity for batched OOD/shift constraints.
* `Cslib.Crypto.Protocols.WHIR.whirCRSFoldingScheme_complete`,
  `Cslib.Crypto.Protocols.WHIR.whirCRSFoldingScheme_twoSpecialSoundness`,
  `Cslib.Crypto.Protocols.WHIR.whirCRSFoldingScheme_soundness`: completeness, `2`-special soundness,
  and `1 / |F|` folding soundness of affine CRS folding.

## References

* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025 / ePrint 2024/1586, locator not
  verified).
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.WHIR

open Finset Polynomial Cslib.Code Cslib.Code.Capacity Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FRI
open scoped BigOperators NNReal

/-! ### Section 1: Boolean Hypercube Indexing and Weight Functionals -/

section HypercubeWeights

variable {F : Type*} [CommSemiring F]

/-- Weighted hypercube sum functional
`∑_{b ∈ {0,1}^m} w(b) * f.coeff (BitString.equivFin m b)`. -/
def hypercubeWeightSum (m : ℕ) (w : (Fin m → Bool) → F) (f : F[X]) : F :=
  ∑ b : Fin m → Bool, w b * f.coeff (BitString.equivFin m b)

/-- Bundled `F`-linear map `f ↦ hypercubeWeightSum m w f`. -/
def hypercubeWeightLinear (m : ℕ) (w : (Fin m → Bool) → F) : F[X] →ₗ[F] F where
  toFun := hypercubeWeightSum m w
  map_add' f g := by
    simp only [hypercubeWeightSum, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [hypercubeWeightSum, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

@[simp, scoped grind =]
theorem hypercubeWeightLinear_apply (m : ℕ) (w : (Fin m → Bool) → F) (f : F[X]) :
    hypercubeWeightLinear m w f = hypercubeWeightSum m w f := rfl

@[simp, scoped grind =]
theorem hypercubeWeightSum_zero_weight (m : ℕ) (f : F[X]) :
    hypercubeWeightSum m (0 : (Fin m → Bool) → F) f = 0 := by
  simp [hypercubeWeightSum]

@[simp, scoped grind =]
theorem hypercubeWeightSum_zero_poly (m : ℕ) (w : (Fin m → Bool) → F) :
    hypercubeWeightSum m w (0 : F[X]) = 0 := by
  simp [hypercubeWeightSum]

theorem hypercubeWeightSum_add_weight (m : ℕ) (w₁ w₂ : (Fin m → Bool) → F) (f : F[X]) :
    hypercubeWeightSum m (fun b => w₁ b + w₂ b) f =
      hypercubeWeightSum m w₁ f + hypercubeWeightSum m w₂ f := by
  simp only [hypercubeWeightSum, add_mul, Finset.sum_add_distrib]

theorem hypercubeWeightSum_smul_weight (m : ℕ) (c : F) (w : (Fin m → Bool) → F) (f : F[X]) :
    hypercubeWeightSum m (fun b => c * w b) f = c * hypercubeWeightSum m w f := by
  simp only [hypercubeWeightSum, mul_assoc, ← Finset.mul_sum]

/-- Power-evaluation weight `b ↦ ∏ j, if b j then x ^ (2 ^ j) else 1` embedding univariate
evaluation `f.eval x` into a WHIR hypercube weight constraint. -/
def powWeight (m : ℕ) (x : F) (b : Fin m → Bool) : F :=
  ∏ j : Fin m, if b j then x ^ (2 ^ j.val) else 1

/-- `powWeight m x b` equals `x ^ (BitString.equivFin m b : ℕ)`. -/
theorem powWeight_eq_pow_equivFin (m : ℕ) (x : F) (b : Fin m → Bool) :
    powWeight m x b = x ^ (BitString.equivFin m b : ℕ) := by
  rw [powWeight, BitString.val_equivFin_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases b j <;> simp

/-- **Univariate evaluation as a hypercube weight constraint:** for every polynomial `f` with
`f.degree < 2 ^ m`, `hypercubeWeightSum m (powWeight m x) f = f.eval x`. -/
theorem hypercubeWeightSum_powWeight (m : ℕ) (x : F) {f : F[X]} (hf : f.degree < (2 ^ m : ℕ)) :
    hypercubeWeightSum m (powWeight m x) f = f.eval x := by
  unfold hypercubeWeightSum
  simp_rw [powWeight_eq_pow_equivFin]
  have hsum : ∑ b : Fin m → Bool, x ^ (BitString.equivFin m b : ℕ) *
        f.coeff (BitString.equivFin m b) =
      ∑ n : Fin (2 ^ m), f.coeff n.val * x ^ n.val :=
    Fintype.sum_equiv (BitString.equivFin m) _ _ fun b => mul_comm _ _
  rw [hsum, Fin.sum_univ_eq_sum_range (fun n => f.coeff n * x ^ n) (2 ^ m), Polynomial.eval_eq_sum,
    Polynomial.sum_def]
  symm
  refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr ?_) fun n _ hnot => ?_
  · exact Nat.lt_of_not_ge fun hge =>
      Polynomial.mem_support_iff.mp hn
        (Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (Nat.cast_le.mpr hge)))
  · rw [Polynomial.notMem_support_iff.mp hnot, zero_mul]

/-- Even slice `b' ↦ w (false :: b')` of an `(m + 1)`-variable hypercube weight table. -/
def weightEven {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (b' : Fin m → Bool) : F :=
  w (Fin.cons (α := fun _ => Bool) false b')

/-- Odd slice `b' ↦ w (true :: b')` of an `(m + 1)`-variable hypercube weight table. -/
def weightOdd {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (b' : Fin m → Bool) : F :=
  w (Fin.cons (α := fun _ => Bool) true b')

omit [CommSemiring F] in
@[simp, scoped grind =]
theorem weightEven_apply {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (b' : Fin m → Bool) :
    weightEven w b' = w (Fin.cons (α := fun _ => Bool) false b') := rfl

omit [CommSemiring F] in
@[simp, scoped grind =]
theorem weightOdd_apply {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (b' : Fin m → Bool) :
    weightOdd w b' = w (Fin.cons (α := fun _ => Bool) true b') := rfl

private theorem coeff_even_odd_split {R : Type*} [CommSemiring R] (f₀ f₁ : R[X]) (e : ℕ) :
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e) = f₀.coeff e ∧
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e + 1) = f₁.coeff e := by
  have he : ∀ (g : R[X]) (n : ℕ), (g.comp (X ^ 2)).coeff (2 * n) = g.coeff n := fun g n => by
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand two_pos]
    simp [Nat.mul_div_cancel_left n two_pos]
  have ho : ∀ (g : R[X]) (n : ℕ), (g.comp (X ^ 2)).coeff (2 * n + 1) = 0 := fun g n => by
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand two_pos]
    rw [ite_eq_right (by omega)]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_add, he]
    cases e with
    | zero => simp
    | succ e' => rw [show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega, Polynomial.coeff_X_mul, ho,
        add_zero]
  · rw [Polynomial.coeff_add, ho, zero_add, Polynomial.coeff_X_mul, he]

/-- **Exact hypercube-sum decomposition along even/odd polynomial splitting:**
`hypercubeWeightSum (m + 1) w (f₀(X^2) + X * f₁(X^2))` splits into the even and odd weight sums
`hypercubeWeightSum m (weightEven w) f₀ + hypercubeWeightSum m (weightOdd w) f₁`. -/
theorem hypercubeWeightSum_even_odd_split (m : ℕ) (w : (Fin (m + 1) → Bool) → F)
    (f₀ f₁ : F[X]) :
    hypercubeWeightSum (m + 1) w (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) =
      hypercubeWeightSum m (weightEven w) f₀ + hypercubeWeightSum m (weightOdd w) f₁ := by
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  unfold hypercubeWeightSum
  rw [← Fintype.sum_equiv e
      (fun p => w (e p) *
        (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (BitString.equivFin (m + 1) (e p)))
      _ (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [e, Fin.consEquiv_apply, BitString.val_equivFin_cons, Bool.toNat_false, zero_add,
      weightEven_apply, (coeff_even_odd_split f₀ f₁ _).1]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [e, Fin.consEquiv_apply, BitString.val_equivFin_cons, Bool.toNat_true, add_comm 1,
      weightOdd_apply, (coeff_even_odd_split f₀ f₁ _).2]

end HypercubeWeights

section RingWeights

variable {F : Type*} [CommRing F]

/-- Affine folding of an `(m + 1)`-variable weight table at challenge `z : F`:
`foldWeight w z b' = (1 - z) * w(false :: b') + z * w(true :: b')`. -/
def foldWeight {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (z : F) (b' : Fin m → Bool) : F :=
  (1 - z) * weightEven w b' + z * weightOdd w b'

@[simp, scoped grind =]
theorem foldWeight_apply {m : ℕ} (w : (Fin (m + 1) → Bool) → F) (z : F) (b' : Fin m → Bool) :
    foldWeight w z b' = (1 - z) * weightEven w b' + z * weightOdd w b' := rfl

@[simp, scoped grind =]
theorem foldWeight_zero {m : ℕ} (w : (Fin (m + 1) → Bool) → F) :
    foldWeight w (0 : F) = weightEven w := by
  funext b'; simp [foldWeight]

@[simp, scoped grind =]
theorem foldWeight_one {m : ℕ} (w : (Fin (m + 1) → Bool) → F) :
    foldWeight w (1 : F) = weightOdd w := by
  funext b'; simp [foldWeight]

/-- **WHIR degree-`≤ 2` sumcheck round polynomial** for weight `w` and even/odd polynomial pair
`(f₀, f₁)`: `h(Y) = ⟨(1 - Y) w₀ + Y w₁, (1 - Y) f₀ + Y f₁⟩`. -/
noncomputable def sumcheckRoundPoly (m : ℕ) (w : (Fin (m + 1) → Bool) → F)
    (f₀ f₁ : F[X]) : F[X] :=
  C (hypercubeWeightSum m (weightEven w) f₀) * (1 - X) ^ 2 +
    C (hypercubeWeightSum m (weightEven w) f₁ + hypercubeWeightSum m (weightOdd w) f₀) *
      ((1 - X) * X) +
    C (hypercubeWeightSum m (weightOdd w) f₁) * X ^ 2

/-- `sumcheckRoundPoly m w f₀ f₁` always has degree at most `2`. -/
theorem degree_sumcheckRoundPoly_le (m : ℕ) (w : (Fin (m + 1) → Bool) → F) (f₀ f₁ : F[X]) :
    (sumcheckRoundPoly m w f₀ f₁).degree ≤ 2 := by
  unfold sumcheckRoundPoly
  compute_degree!

/-- **Exact sumcheck evaluation identity:** evaluating `sumcheckRoundPoly m w f₀ f₁` at `z`
equals the folded hypercube sum `hypercubeWeightSum m (foldWeight w z) (C (1 - z) * f₀ + C z * f₁)`.
-/
theorem sumcheckRoundPoly_eval (m : ℕ) (w : (Fin (m + 1) → Bool) → F) (f₀ f₁ : F[X]) (z : F) :
    (sumcheckRoundPoly m w f₀ f₁).eval z =
      hypercubeWeightSum m (foldWeight w z) (C (1 - z) * f₀ + C z * f₁) := by
  have hlin : hypercubeWeightSum m (foldWeight w z) (C (1 - z) * f₀ + C z * f₁) =
      (1 - z) * hypercubeWeightSum m (foldWeight w z) f₀ +
        z * hypercubeWeightSum m (foldWeight w z) f₁ := by
    change hypercubeWeightLinear m (foldWeight w z) (C (1 - z) * f₀ + C z * f₁) = _
    rw [map_add, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hypercubeWeightLinear_apply, hypercubeWeightLinear_apply]
  have hfw : ∀ g : F[X], hypercubeWeightSum m (foldWeight w z) g =
      (1 - z) * hypercubeWeightSum m (weightEven w) g +
        z * hypercubeWeightSum m (weightOdd w) g := fun g => by
    change hypercubeWeightSum m (fun b' => (1 - z) * weightEven w b' + z * weightOdd w b') g = _
    rw [hypercubeWeightSum_add_weight, hypercubeWeightSum_smul_weight,
      hypercubeWeightSum_smul_weight]
  rw [hlin, hfw f₀, hfw f₁]
  simp only [sumcheckRoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- **Exact sumcheck consistency identity:** `h(0) + h(1)` equals the parent hypercube weight sum
`hypercubeWeightSum (m + 1) w (f₀(X^2) + X * f₁(X^2))`. -/
theorem sumcheckRoundPoly_eval_zero_add_one (m : ℕ) (w : (Fin (m + 1) → Bool) → F)
    (f₀ f₁ : F[X]) :
    (sumcheckRoundPoly m w f₀ f₁).eval 0 + (sumcheckRoundPoly m w f₀ f₁).eval 1 =
      hypercubeWeightSum (m + 1) w (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) := by
  rw [sumcheckRoundPoly_eval, sumcheckRoundPoly_eval, foldWeight_zero, foldWeight_one,
    hypercubeWeightSum_even_odd_split]
  simp

end RingWeights

/-! ### Section 2: Bridge to Canonical `mleEval`, Affine Folding, and `constrainedRS` -/

section ConstrainedRSDefs

variable {F : Type*} [Field F]

/-- **Exact bridge to `BundleIOPPSoundness.lean`:**
`hypercubeWeightSum m (BitString.indicatorWeight r) f` coincides identically with
`Cslib.Code.Capacity.mleEval m f r`. -/
theorem hypercubeWeightSum_eqWeight (m : ℕ) (r : Fin m → F) (f : F[X]) :
    hypercubeWeightSum m (BitString.indicatorWeight r) f = mleEval m f r := by
  unfold hypercubeWeightSum BitString.indicatorWeight mleEval
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [BitString.val_equivFin_eq_sum, mul_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  cases b j <;> simp

/-- Affine 2-to-1 polynomial folding `C (1 - z) * polyComp 2 f 0 + C z * polyComp 2 f 1`. -/
noncomputable def affineFoldPoly (f : F[X]) (z : F) : F[X] :=
  C (1 - z) * polyComp 2 f 0 + C z * polyComp 2 f 1

/-- Local affine 2-to-1 fiber folding `(1 - z) * even + z * odd` on a negation pair `(yPos, yNeg)`
at `(xPos, -xPos)`. -/
def affineFoldFiber (yPos yNeg xPos z : F) : F :=
  (1 - z) * ((yPos + yNeg) / 2) + z * ((yPos - yNeg) / (2 * xPos))

/-- Affine 2-to-1 coset-word folding `(1 - z) • fold2Even u + z • fold2Odd g ω u`. -/
def affineFoldWord (g ω : F) {N : ℕ} (u : Fin (2 * N) → F) (z : F) : Fin N → F :=
  (1 - z) • fold2Even u + z • fold2Odd g ω u

@[simp, scoped grind =]
theorem affineFoldWord_apply (g ω : F) {N : ℕ} (u : Fin (2 * N) → F) (z : F) (j : Fin N) :
    affineFoldWord g ω u z j =
      affineFoldFiber (u ⟨j.val, by omega⟩) (u ⟨j.val + N, by omega⟩)
        (cosetPoint g ω (2 * N) ⟨j.val, by omega⟩) z := by
  simp [affineFoldWord, affineFoldFiber, fold2Even, fold2Odd]

/-- **Affine-line identity:** `affineFoldWord g ω u z` is an ordinary affine line
`fold2Even u + z • (fold2Odd g ω u - fold2Even u)`, enabling direct BCIKS20 proximity-gap reuse. -/
theorem affineFoldWord_eq_line (g ω : F) {N : ℕ} (u : Fin (2 * N) → F) (z : F) :
    affineFoldWord g ω u z = fold2Even u + z • (fold2Odd g ω u - fold2Even u) := by
  ext j
  simp only [affineFoldWord, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Degree bound for affine combinations `C (1 - z) * g₀ + C z * g₁`. -/
theorem degree_affineComb_lt {k : ℕ} {g₀ g₁ : F[X]} (hg₀ : g₀.degree < k) (hg₁ : g₁.degree < k)
    (z : F) : (C (1 - z) * g₀ + C z * g₁).degree < k :=
  (Polynomial.degree_add_le _ _).trans_lt
    (max_lt ((Polynomial.smul_eq_C_mul (1 - z) ▸ Polynomial.degree_smul_le (1 - z) g₀).trans_lt hg₀)
      ((Polynomial.smul_eq_C_mul z ▸ Polynomial.degree_smul_le z g₁).trans_lt hg₁))

/-- Degree bound for `affineFoldPoly`: `f.degree < 2 * k` implies `(affineFoldPoly f z).degree < k`.
-/
theorem degree_affineFoldPoly_lt {k : ℕ} {f : F[X]} (hf : f.degree < (2 * k : ℕ)) (z : F) :
    (affineFoldPoly f z).degree < k :=
  degree_affineComb_lt (degree_polyComp_lt two_pos hf 0) (degree_polyComp_lt two_pos hf 1) z

/-- Reconstruction of `f` from `polyComp 2 f 0` and `polyComp 2 f 1` in even/odd form. -/
theorem even_odd_polyComp_eq (f : F[X]) :
    (polyComp 2 f 0).comp (X ^ 2) + X * (polyComp 2 f 1).comp (X ^ 2) = f := by
  have hrec := reconstructPoly_polyComp (a := 2) two_pos f
  simpa only [reconstructPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul,
    pow_one] using hrec

/-- **Commutation of `affineFoldWord` with polynomial evaluation** on the squared coset
`cosetPoint (g ^ 2) (ω ^ 2) N`. -/
theorem affineFoldWord_eval {g ω : F} {N : ℕ} (hg : g ≠ 0) (h2 : (2 : F) ≠ 0)
    (hω : IsPrimitiveRoot ω (2 * N)) (f : F[X]) (z : F) :
    affineFoldWord g ω (fun i => f.eval (cosetPoint g ω (2 * N) i)) z =
      fun j => (affineFoldPoly f z).eval (cosetPoint (g ^ 2) (ω ^ 2) N j) := by
  cases N with
  | zero =>
    ext j
    exact Fin.elim0 j
  | succ N' =>
    have hN : 0 < N' + 1 := Nat.succ_pos N'
    have h2' : ((2 : ℕ) : F) ≠ 0 := by simpa using h2
    have heven := foldComp_eval (a := 2) hg h2' hN hω f ⟨0, by omega⟩
    have hodd := foldComp_eval (a := 2) hg h2' hN hω f ⟨1, by omega⟩
    have heven' : ∀ j : Fin (N' + 1),
        fold2Even (fun i => f.eval (cosetPoint g ω (2 * (N' + 1)) i)) j =
          (polyComp 2 f 0).eval (cosetPoint (g ^ 2) (ω ^ 2) (N' + 1) j) := fun j => by
      rw [fold2Even_eq_foldComp (g := g) (ω := ω)]; exact heven j
    have hodd' : ∀ j : Fin (N' + 1),
        fold2Odd g ω (fun i => f.eval (cosetPoint g ω (2 * (N' + 1)) i)) j =
          (polyComp 2 f 1).eval (cosetPoint (g ^ 2) (ω ^ 2) (N' + 1) j) := fun j => by
      rw [fold2Odd_eq_foldComp hN hω]; exact hodd j
    ext j
    simp only [affineFoldWord, affineFoldPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, heven' j, hodd' j]

/-- **Reed–Solomon closure of affine 2-to-1 coset folding.** -/
theorem affineFoldWord_mem_reedSolomon {g ω : F} {N k : ℕ} (hg : g ≠ 0) (h2 : (2 : F) ≠ 0)
    (hω : IsPrimitiveRoot ω (2 * N)) {u : Fin (2 * N) → F}
    (hu : u ∈ reedSolomon (cosetPoint g ω (2 * N)) (2 * k)) (z : F) :
    affineFoldWord g ω u z ∈ reedSolomon (cosetPoint (g ^ 2) (ω ^ 2) N) k := by
  obtain ⟨f, hf, rfl⟩ := mem_reedSolomon.mp hu
  rw [affineFoldWord_eval hg h2 hω f z]
  exact eval_mem_reedSolomon _ (degree_affineFoldPoly_lt hf z)

/-- **Constrained Reed–Solomon code `CRS[F, α, m, w, σ]`** ([ArnonChiesaFenziYogev2025], locator
not verified): words `u : ι → F` evaluated from polynomials `f` of degree `< 2 ^ m` satisfying the
hypercube weight constraint `hypercubeWeightSum m w f = σ`. -/
def constrainedRS {ι : Type*} (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F) (σ : F) :
    Set (ι → F) :=
  {u | ∃ f : F[X], f.degree < (2 ^ m : ℕ) ∧ (∀ i, f.eval (α i) = u i) ∧
    hypercubeWeightSum m w f = σ}

/-- Every codeword of `constrainedRS α m w σ` belongs to `Cslib.Code.reedSolomon α (2 ^ m)`. -/
theorem constrainedRS_subset_reedSolomon {ι : Type*} (α : ι → F) (m : ℕ)
    (w : (Fin m → Bool) → F) (σ : F) :
    constrainedRS α m w σ ⊆ (reedSolomon α (2 ^ m) : Set (ι → F)) := fun _ ⟨f, hf, hev, _⟩ =>
  mem_reedSolomon.mpr ⟨f, hf, funext hev⟩

/-- With zero weight and zero target, `constrainedRS` coincides with `Cslib.Code.reedSolomon`. -/
theorem constrainedRS_zero_eq_reedSolomon {ι : Type*} (α : ι → F) (m : ℕ) :
    constrainedRS α m (0 : (Fin m → Bool) → F) 0 = (reedSolomon α (2 ^ m) : Set (ι → F)) := by
  ext u
  simp only [constrainedRS, Set.mem_ofPred_eq, hypercubeWeightSum_zero_weight, and_true,
    SetLike.mem_coe, mem_reedSolomon]
  exact ⟨fun ⟨f, hf, hev⟩ => ⟨f, hf, funext hev⟩,
    fun ⟨f, hf, hev⟩ => ⟨f, hf, fun i => congrFun hev i⟩⟩

/-- **Evaluation constraint characterization:** `constrainedRS α m (powWeight m x) y` enforces
univariate evaluation `f.eval x = y`. -/
theorem mem_constrainedRS_powWeight_iff {ι : Type*} (α : ι → F) (m : ℕ) (x y : F) (u : ι → F) :
    u ∈ constrainedRS α m (powWeight m x) y ↔
      ∃ f : F[X], f.degree < (2 ^ m : ℕ) ∧ (∀ i, f.eval (α i) = u i) ∧ f.eval x = y := by
  constructor
  · rintro ⟨f, hf, hev, hsum⟩
    exact ⟨f, hf, hev, (hypercubeWeightSum_powWeight m x hf).symm.trans hsum⟩
  · rintro ⟨f, hf, hev, hx⟩
    exact ⟨f, hf, hev, (hypercubeWeightSum_powWeight m x hf).trans hx⟩

/-- **Multilinear evaluation constraint characterization:**
`constrainedRS α m (BitString.indicatorWeight r) σ` enforces
`Cslib.Code.Capacity.mleEval m f r = σ`. -/
theorem mem_constrainedRS_eqWeight_iff {ι : Type*} (α : ι → F) (m : ℕ) (r : Fin m → F) (σ : F)
    (u : ι → F) :
    u ∈ constrainedRS α m (BitString.indicatorWeight r) σ ↔
      ∃ f : F[X], f.degree < (2 ^ m : ℕ) ∧ (∀ i, f.eval (α i) = u i) ∧ mleEval m f r = σ := by
  simp only [constrainedRS, Set.mem_ofPred_eq, hypercubeWeightSum_eqWeight]

/-- **MDS distance lower bound for Constrained Reed–Solomon codes:** any two distinct codewords of
`constrainedRS α m w σ` on injective points `α` differ in at least `|ι| - 2 ^ m + 1` coordinates. -/
theorem le_hammingDist_of_mem_constrainedRS {ι : Type*} [Fintype ι] [DecidableEq F] {α : ι → F}
    (hα : Function.Injective α) {m : ℕ} {w : (Fin m → Bool) → F} {σ : F} {u v : ι → F}
    (hu : u ∈ constrainedRS α m w σ) (hv : v ∈ constrainedRS α m w σ) (hne : u ≠ v) :
    Fintype.card ι - 2 ^ m + 1 ≤ hammingDist u v := by
  have hsub : u - v ∈ reedSolomon α (2 ^ m) :=
    (reedSolomon α (2 ^ m)).sub_mem (constrainedRS_subset_reedSolomon α m w σ hu)
      (constrainedRS_subset_reedSolomon α m w σ hv)
  have hnorm : hammingNorm (u - v) = hammingDist u v := by
    simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
  rw [← hnorm]
  exact le_hammingNorm_of_mem_reedSolomon hα hsub (sub_ne_zero.mpr hne)

/-- **Exact CRS closure under WHIR affine sumcheck folding:** folding a codeword `u` of
`CRS[cosetPoint g ω (2 * N), m + 1, w, σ]` with challenge `z` lands in
`CRS[cosetPoint (g^2) (ω^2) N, m, foldWeight w z, h.eval z]` for the honest sumcheck polynomial
`h = sumcheckRoundPoly m w (polyComp 2 f 0) (polyComp 2 f 1)`. -/
theorem affineFoldWord_mem_constrainedRS {g ω : F} {N m : ℕ} (hg : g ≠ 0) (h2 : (2 : F) ≠ 0)
    (hω : IsPrimitiveRoot ω (2 * N)) (w : (Fin (m + 1) → Bool) → F)
    {f : F[X]} (hf : f.degree < (2 ^ (m + 1) : ℕ)) (z : F) :
    let h := sumcheckRoundPoly m w (polyComp 2 f 0) (polyComp 2 f 1)
    affineFoldWord g ω (fun i => f.eval (cosetPoint g ω (2 * N) i)) z ∈
      constrainedRS (cosetPoint (g ^ 2) (ω ^ 2) N) m (foldWeight w z) (h.eval z) := by
  refine ⟨affineFoldPoly f z, degree_affineFoldPoly_lt (by simpa [pow_succ'] using hf) z,
    fun j => (congrFun (affineFoldWord_eval hg h2 hω f z) j).symm, ?_⟩
  exact (sumcheckRoundPoly_eval m w (polyComp 2 f 0) (polyComp 2 f 1) z).symm

/-! ### Section 3: Multi-Constraint Power Batching (`combineWeights` / `combineTargets`) -/

/-- Batch a base hypercube weight `w₀` with `c` point-evaluation constraints `pts : Fin c → F`
using powers `γ ^ 1, …, γ ^ c`: `w_comb(b) = w₀(b) + ∑ j, γ ^ (j + 1) * powWeight m (pts j) b`. -/
def combineWeights (m : ℕ) (w₀ : (Fin m → Bool) → F) {c : ℕ} (pts : Fin c → F) (γ : F)
    (b : Fin m → Bool) : F :=
  w₀ b + ∑ j : Fin c, γ ^ (j.val + 1) * powWeight m (pts j) b

/-- Batched target sum `σ₀ + ∑ j, γ ^ (j + 1) * vals j` matching `combineWeights`. -/
def combineTargets (σ₀ : F) {c : ℕ} (vals : Fin c → F) (γ : F) : F :=
  σ₀ + ∑ j : Fin c, γ ^ (j.val + 1) * vals j

/-- Univariate discrepancy polynomial in `γ` of degree `≤ c` measuring constraint violations of `f`
against `(w₀, σ₀)` and evaluation claims `(pts, vals)`. -/
noncomputable def constraintMismatchPoly (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) (f : F[X]) : F[X] :=
  C (hypercubeWeightSum m w₀ f - σ₀) +
    ∑ j : Fin c, C (f.eval (pts j) - vals j) * X ^ (j.val + 1)

/-- `constraintMismatchPoly` has degree at most `c`. -/
theorem degree_constraintMismatchPoly_le (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) (f : F[X]) :
    (constraintMismatchPoly m w₀ σ₀ pts vals f).degree ≤ c := by
  unfold constraintMismatchPoly
  compute_degree!
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  compute_degree!
  exact WithBot.coe_le_coe.mpr j.isLt

/-- **Exact polynomial discrepancy identity:** for every `f` with `f.degree < 2 ^ m`, the batched
constraint residual equals `(constraintMismatchPoly m w₀ σ₀ pts vals f).eval γ`. -/
theorem hypercubeWeightSum_combineWeights_sub (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) {f : F[X]} (hf : f.degree < (2 ^ m : ℕ)) (γ : F) :
    hypercubeWeightSum m (combineWeights m w₀ pts γ) f - combineTargets σ₀ vals γ =
      (constraintMismatchPoly m w₀ σ₀ pts vals f).eval γ := by
  have hsum : hypercubeWeightSum m (combineWeights m w₀ pts γ) f =
      hypercubeWeightSum m w₀ f + ∑ j : Fin c, γ ^ (j.val + 1) * f.eval (pts j) := by
    unfold combineWeights hypercubeWeightSum
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← hypercubeWeightSum, hypercubeWeightSum_powWeight m (pts j) hf]
  rw [hsum, combineTargets, constraintMismatchPoly, Polynomial.eval_add, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- If `f` satisfies `(w₀, σ₀)` and all evaluation claims `(pts, vals)`, then `f` satisfies the
batched constraint for every combining scalar `γ`. -/
theorem hypercubeWeightSum_combineWeights_eq (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) {f : F[X]} (hf : f.degree < (2 ^ m : ℕ))
    (hw₀ : hypercubeWeightSum m w₀ f = σ₀) (heval : ∀ j : Fin c, f.eval (pts j) = vals j)
    (γ : F) :
    hypercubeWeightSum m (combineWeights m w₀ pts γ) f = combineTargets σ₀ vals γ := by
  rw [← sub_eq_zero, hypercubeWeightSum_combineWeights_sub m w₀ σ₀ pts vals hf γ]
  simp [constraintMismatchPoly, hw₀, heval]

/-- If `f` fails either the base weight constraint or some evaluation claim, then
`constraintMismatchPoly` is a nonzero polynomial. -/
theorem constraintMismatchPoly_ne_zero (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) (f : F[X])
    (hfail : hypercubeWeightSum m w₀ f ≠ σ₀ ∨ ∃ j : Fin c, f.eval (pts j) ≠ vals j) :
    constraintMismatchPoly m w₀ σ₀ pts vals f ≠ 0 := by
  intro h0
  rcases hfail with hbase | ⟨j₀, hj₀⟩
  · have hc0 := congrArg (fun p : F[X] => p.coeff 0) h0
    simp only [constraintMismatchPoly, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc0
    have hsum0 : ∑ j : Fin c, (if 0 = j.val + 1 then f.eval (pts j) - vals j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (Nat.zero_ne_add_one j.val)]
    rw [hsum0, add_zero] at hc0
    exact hbase (sub_eq_zero.mp hc0)
  · have hcj := congrArg (fun p : F[X] => p.coeff (j₀.val + 1)) h0
    simp only [constraintMismatchPoly, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcj
    rw [Finset.sum_eq_single j₀ (fun j _ hne => by
        rw [ite_eq_right (fun heq => hne (Fin.ext (Nat.succ.inj heq)).symm)])
      (fun h => absurd (Finset.mem_univ j₀) h), ite_eq_left rfl] at hcj
    exact hj₀ (sub_eq_zero.mp hcj)

end ConstrainedRSDefs

/-! ### Section 4: Two-to-One Affine CRS Folding as a `ZK.FoldingScheme` -/

section CRSFoldingScheme

variable {F ι : Type*} [Field F]

/-- Instance of a Constrained Reed–Solomon claim `(u, σ)` relative to fixed evaluation points `α`
and weight table `w`. -/
@[ext] structure CRSInstance (F ι : Type*) where
  /-- Claimed codeword word `u : ι → F`. -/
  word : ι → F
  /-- Claimed hypercube weight sum target `σ : F`. -/
  target : F

/-- Two-to-one affine batch-folding `ZK.FoldingScheme` for `CRS[F, α, m, w, ·]` at fixed hypercube
weight `w`: folds two CRS instances `(u₁, σ₁)` and `(u₂, σ₂)` sharing weight `w` with challenge `z`
into `((1 - z) • u₁ + z • u₂, (1 - z) * σ₁ + z * σ₂)` and witness `C (1 - z) * p₁ + C z * p₂`
(distinct from WHIR's 2-to-1 domain-halving sumcheck-folding step). -/
noncomputable def whirCRSFoldingScheme (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F) :
    ZK.FoldingScheme (CRSInstance F ι) F[X] Unit F Unit where
  Rel U p := p.degree < (2 ^ m : ℕ) ∧ (∀ i, p.eval (α i) = U.word i) ∧
    hypercubeWeightSum m w p = U.target
  proverMsg _ _ _ _ _ := ()
  foldInstance U₁ U₂ _ z :=
    ⟨(1 - z) • U₁.word + z • U₂.word, (1 - z) * U₁.target + z * U₂.target⟩
  foldWitness _ _ p₁ p₂ _ z := C (1 - z) * p₁ + C z * p₂
  foldVerify U₁ U₂ _ z U :=
    U = ⟨(1 - z) • U₁.word + z • U₂.word, (1 - z) * U₁.target + z * U₂.target⟩

@[simp, scoped grind =]
theorem whirCRSFoldingScheme_foldInstance (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F)
    (U₁ U₂ : CRSInstance F ι) (msg : Unit) (z : F) :
    (whirCRSFoldingScheme α m w).foldInstance U₁ U₂ msg z =
      ⟨(1 - z) • U₁.word + z • U₂.word, (1 - z) * U₁.target + z * U₂.target⟩ := rfl

@[simp, scoped grind =]
theorem whirCRSFoldingScheme_foldWitness (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F)
    (U₁ U₂ : CRSInstance F ι) (p₁ p₂ : F[X]) (rand : Unit) (z : F) :
    (whirCRSFoldingScheme α m w).foldWitness U₁ U₂ p₁ p₂ rand z =
      C (1 - z) * p₁ + C z * p₂ := rfl

@[simp, scoped grind =]
theorem whirCRSFoldingScheme_foldVerify (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F)
    (U₁ U₂ : CRSInstance F ι) (msg : Unit) (z : F) (U : CRSInstance F ι) :
    (whirCRSFoldingScheme α m w).foldVerify U₁ U₂ msg z U ↔
      U = ⟨(1 - z) • U₁.word + z • U₂.word, (1 - z) * U₁.target + z * U₂.target⟩ := Iff.rfl

/-- Two-point affine Vandermonde extractor for `whirCRSFoldingScheme`. -/
noncomputable def whirCRSExtract (_ _ : CRSInstance F ι) (_ : Unit) (chals : Fin 2 → F)
    (resps : Fin 2 → ZK.FoldedPair (CRSInstance F ι) F[X]) : ZK.WitnessPair F[X] :=
  let d := C (chals 1 - chals 0)⁻¹ * ((resps 1).wit - (resps 0).wit)
  let p₁ := (resps 0).wit - C (chals 0) * d
  ⟨p₁, p₁ + d⟩

/-- **Completeness of `whirCRSFoldingScheme`.** -/
theorem whirCRSFoldingScheme_complete (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F) :
    (whirCRSFoldingScheme α m w).FoldingComplete := by
  intro U₁ U₂ p₁ p₂ ⟨hd₁, he₁, hs₁⟩ ⟨hd₂, he₂, hs₂⟩ _ z
  refine ⟨rfl, degree_affineComb_lt hd₁ hd₂ z, fun i => ?_, ?_⟩
  · simp only [whirCRSFoldingScheme_foldWitness, whirCRSFoldingScheme_foldInstance,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, he₁ i, he₂ i,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · change hypercubeWeightLinear m w (C (1 - z) * p₁ + C z * p₂) =
      (1 - z) * U₁.target + z * U₂.target
    rw [map_add, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hypercubeWeightLinear_apply, hypercubeWeightLinear_apply, hs₁, hs₂]

/-- **`2`-special soundness of `whirCRSFoldingScheme`**: two distinct accepting challenges extract
valid CRS witnesses for both input instances `(U₁, U₂)`. -/
theorem whirCRSFoldingScheme_twoSpecialSoundness (α : ι → F) (m : ℕ) (w : (Fin m → Bool) → F) :
    (whirCRSFoldingScheme α m w).FoldingKSpecialSoundness 2 whirCRSExtract := by
  intro U₁ U₂ _ chals resps hinj hacc
  have hne : chals 1 - chals 0 ≠ 0 :=
    sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have ⟨hv₀, hd₀, he₀, hs₀⟩ := hacc 0
  have ⟨hv₁, hd₁, he₁, hs₁⟩ := hacc 1
  simp only [whirCRSFoldingScheme_foldVerify] at hv₀ hv₁
  set d := C (chals 1 - chals 0)⁻¹ * ((resps 1).wit - (resps 0).wit)
  have hdeg_d : d.degree < (2 ^ m : ℕ) :=
    (Polynomial.smul_eq_C_mul (chals 1 - chals 0)⁻¹ ▸
      Polynomial.degree_smul_le (chals 1 - chals 0)⁻¹ _).trans_lt
      ((Polynomial.degree_sub_le _ _).trans_lt (max_lt hd₁ hd₀))
  have hdeg₁ : (whirCRSExtract U₁ U₂ () chals resps).left.degree < (2 ^ m : ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt hd₀ ((Polynomial.smul_eq_C_mul (chals 0) ▸
        Polynomial.degree_smul_le (chals 0) d).trans_lt hdeg_d))
  have hdeg₂ : (whirCRSExtract U₁ U₂ () chals resps).right.degree < (2 ^ m : ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg₁ hdeg_d)
  have hlin : ∀ (L : F[X] →ₗ[F] F) (a₁ a₂ : F),
      L (resps 0).wit = (1 - chals 0) * a₁ + chals 0 * a₂ →
      L (resps 1).wit = (1 - chals 1) * a₁ + chals 1 * a₂ →
      L (whirCRSExtract U₁ U₂ () chals resps).left = a₁ ∧
      L (whirCRSExtract U₁ U₂ () chals resps).right = a₂ := by
    intro L a₁ a₂ h0 h1
    have hLd : L d = a₂ - a₁ := by
      dsimp only [d]
      rw [← Polynomial.smul_eq_C_mul, map_smul, map_sub, smul_eq_mul, h1, h0]
      have hdiff : (1 - chals 1) * a₁ + chals 1 * a₂ - ((1 - chals 0) * a₁ + chals 0 * a₂) =
          (chals 1 - chals 0) * (a₂ - a₁) := by ring
      rw [hdiff, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hL1 : L (whirCRSExtract U₁ U₂ () chals resps).left = a₁ := by
      change L ((resps 0).wit - C (chals 0) * d) = a₁
      rw [map_sub, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, h0, hLd]
      ring
    refine ⟨hL1, ?_⟩
    change L ((whirCRSExtract U₁ U₂ () chals resps).left + d) = a₂
    rw [map_add, hL1, hLd]
    ring
  have hev : ∀ i, (whirCRSExtract U₁ U₂ () chals resps).left.eval (α i) = U₁.word i ∧
      (whirCRSExtract U₁ U₂ () chals resps).right.eval (α i) = U₂.word i := fun i =>
    hlin (Polynomial.leval (α i)) (U₁.word i) (U₂.word i)
      (by simpa [hv₀] using he₀ i) (by simpa [hv₁] using he₁ i)
  have hsum := hlin (hypercubeWeightLinear m w) U₁.target U₂.target
    (by simpa [hv₀] using hs₀) (by simpa [hv₁] using hs₁)
  exact ⟨⟨hdeg₁, fun i => (hev i).1, hsum.1⟩, ⟨hdeg₂, fun i => (hev i).2, hsum.2⟩⟩

/-- **Interactive folding soundness `≤ 1 / |F|` in `ℝ≥0`** for `whirCRSFoldingScheme`. -/
theorem whirCRSFoldingScheme_soundness [Fintype F] (α : ι → F) (m : ℕ)
    (w : (Fin m → Bool) → F) :
    (whirCRSFoldingScheme α m w).FoldingSoundness ((1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) := by
  simpa only [Nat.reduceSub, Nat.cast_one] using
    ZK.FoldingScheme.kSpecialSoundness_implies_soundness
      (whirCRSFoldingScheme_twoSpecialSoundness α m w)

end CRSFoldingScheme

/-! ### Concrete Non-Vacuity Witnesses over `ZMod 17` -/

private example :
    ∃ _ : Fact (Nat.Prime 17),
      let f : (ZMod 17)[X] := C 1 + C 3 * X + C 5 * X ^ 2 + C 2 * X ^ 3
      let α8 : Fin 8 → ZMod 17 := cosetPoint (1 : ZMod 17) (2 : ZMod 17) 8
      let u : Fin 8 → ZMod 17 := fun i => f.eval (α8 i)
      hypercubeWeightSum 2 (powWeight 2 (5 : ZMod 17)) f = f.eval 5 ∧
      hypercubeWeightSum 2 (BitString.indicatorWeight ![3, 7]) f =
        Cslib.Code.Capacity.mleEval 2 f ![3, 7] ∧
      u ∈ constrainedRS α8 2 (powWeight 2 5) (f.eval 5) ∧
      u ∈ Cslib.Code.reedSolomon α8 4 ∧
      u ∉ constrainedRS α8 2 (powWeight 2 5) (f.eval 5 + 1) := by
  have hprim8 : IsPrimitiveRoot (2 : ZMod 17) 8 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h1_ne : (1 : ZMod 17) ≠ 0 := by decide
  have h01_ne : (0 : ZMod 17) ≠ 1 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, ?_⟩
  intro f α8 u
  have hinj8 : Function.Injective α8 := cosetPoint_injective h1_ne hprim8
  have hdeg : f.degree < (2 ^ 2 : ℕ) := by
    dsimp only [f]
    have hd0 : (C (1 : ZMod 17)).degree < ((4 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans_lt (by decide)
    have hd1 : (C (3 : ZMod 17) * X).degree < ((4 : ℕ) : WithBot ℕ) :=
      (Polynomial.smul_eq_C_mul (3 : ZMod 17) ▸ Polynomial.degree_smul_le (3 : ZMod 17) _).trans_lt
        (Polynomial.degree_X_le.trans_lt (by decide))
    have hd2 : (C (5 : ZMod 17) * X ^ 2).degree < ((4 : ℕ) : WithBot ℕ) :=
      (Polynomial.smul_eq_C_mul (5 : ZMod 17) ▸ Polynomial.degree_smul_le (5 : ZMod 17) _).trans_lt
        ((Polynomial.degree_X_pow_le 2).trans_lt (by decide))
    have hd3 : (C (2 : ZMod 17) * X ^ 3).degree < ((4 : ℕ) : WithBot ℕ) :=
      (Polynomial.smul_eq_C_mul (2 : ZMod 17) ▸ Polynomial.degree_smul_le (2 : ZMod 17) _).trans_lt
        ((Polynomial.degree_X_pow_le 3).trans_lt (by decide))
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_add_le _ _).trans_lt
        (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt hd0 hd1)) hd2)) hd3)
  refine ⟨hypercubeWeightSum_powWeight 2 5 hdeg, hypercubeWeightSum_eqWeight 2 ![3, 7] f,
    ⟨f, hdeg, fun _ => rfl, hypercubeWeightSum_powWeight 2 5 hdeg⟩,
    Cslib.Code.eval_mem_reedSolomon α8 hdeg, ?_⟩
  rintro ⟨g, hg_deg, hg_ev, hg_sum⟩
  have heq : g = f := by
    by_contra hne
    have hsub_ne : g - f ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (g - f).natDegree < (Finset.univ.image α8).card := by
      rw [Finset.card_image_of_injective _ hinj8, Finset.card_univ, Fintype.card_fin]
      exact ((Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr
        ((Polynomial.degree_sub_le _ _).trans_lt (max_lt hg_deg hdeg))).trans (by decide)
    exact hsub_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (g - f)
      (Finset.univ.image α8) (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [Polynomial.eval_sub, hg_ev i, u, sub_self]) hdeg_sub)
  rw [heq, hypercubeWeightSum_powWeight 2 5 hdeg] at hg_sum
  exact h01_ne (add_left_cancel (by simpa only [add_zero] using hg_sum))

private example :
    ∃ _ : Fact (Nat.Prime 17),
      ∀ (w : (Fin 2 → Bool) → ZMod 17) (w₁ : (Fin 1 → Bool) → ZMod 17) (z : ZMod 17),
        let f : (ZMod 17)[X] := C 1 + C 3 * X
        let α8 : Fin 8 → ZMod 17 := cosetPoint (1 : ZMod 17) (2 : ZMod 17) 8
        let α4 : Fin 4 → ZMod 17 := cosetPoint ((1 : ZMod 17) ^ 2) ((2 : ZMod 17) ^ 2) 4
        let h := sumcheckRoundPoly 1 w (polyComp 2 f 0) (polyComp 2 f 1)
        h.degree ≤ 2 ∧
        h.eval 0 + h.eval 1 = hypercubeWeightSum 2 w f ∧
        affineFoldWord (1 : ZMod 17) (2 : ZMod 17) (fun i => f.eval (α8 i)) z ∈
          constrainedRS α4 1 (foldWeight w z) (h.eval z) ∧
        (whirCRSFoldingScheme α4 1 w₁).FoldingComplete ∧
        (whirCRSFoldingScheme α4 1 w₁).FoldingSoundness ((1 : ℝ≥0) / 17) := by
  have hprim8 : IsPrimitiveRoot (2 : ZMod 17) 8 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h1_ne : (1 : ZMod 17) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, fun w w₁ z => ?_⟩
  have hdeg : (C (1 : ZMod 17) + C 3 * X).degree < ((2 ^ 2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt (Polynomial.degree_C_le.trans_lt (by decide))
      ((Polynomial.smul_eq_C_mul (3 : ZMod 17) ▸ Polynomial.degree_smul_le (3 : ZMod 17) _).trans_lt
        (Polynomial.degree_X_le.trans_lt (by decide))))
  refine ⟨degree_sumcheckRoundPoly_le 1 w _ _, ?_, ?_, whirCRSFoldingScheme_complete _ 1 w₁, ?_⟩
  · rw [sumcheckRoundPoly_eval_zero_add_one, even_odd_polyComp_eq]
  · exact affineFoldWord_mem_constrainedRS h1_ne h2_ne hprim8 w hdeg z
  · simpa only [ZMod.card, Nat.cast_ofNat] using whirCRSFoldingScheme_soundness
      (cosetPoint ((1 : ZMod 17) ^ 2) ((2 : ZMod 17) ^ 2) 4) 1 w₁

end Cslib.Crypto.Protocols.WHIR
