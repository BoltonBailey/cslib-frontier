/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Welch Bounds and Gerzon's Equiangular Lines Bounds

For any finite family of unit vectors `v : ι → EuclideanSpace 𝕜 κ` (`[RCLike 𝕜]`, `N = |ι|`,
`d = |κ|`), this module proves the first-order and general `k`-th moment **Welch bounds**
([Welch1974]), **Gerzon's bound** on real equiangular lines ([LemmensSeidel1973]), and the complex
`d ^ 2` equiangular lines bound ([DelsarteGoethalsSeidel1975]):

1. **First-order Welch bound & tight-frame equality characterization (`welchBound_sq`,
   `welchBound_sq_eq_iff_tightFrame`):**
   `N ^ 2 / d ≤ ∑ i, ∑ j, ‖inner 𝕜 (v i) (v j)‖ ^ 2`, with equality (expressed in modern
   tight-frame terminology) iff the frame operator `∑ i, vecMulVec (v i).ofLp (star (v i).ofLp)`
   equals `(N / d) • 1`.
2. **Welch coherence lower bound & equiangular tight frame (ETF) equality characterization
   (`welchBound_coherence`, `welchBound_coherence_eq_iff_etf`):** Whenever `d < N`, there exist
   `i ≠ j` with `√((N - d) / (d * (N - 1))) ≤ ‖inner 𝕜 (v i) (v j)‖`, and all off-diagonal
   overlaps are bounded by this threshold iff `{v i}` is an ETF (in modern frame terminology).
3. **General `k`-th moment Welch bound (`welchBound_pow`, `welchBound_coherence_pow`):**
   Via the multinomial symmetric-power lift `φ_k : EuclideanSpace 𝕜 κ → EuclideanSpace 𝕜 (Sym κ k)`
   satisfying `inner 𝕜 (φ_k u) (φ_k w) = (inner 𝕜 u w) ^ k` (`Finset.sum_pow`,
   `Sym.card_sym_eq_choose`), for every `k : ℕ`:
   `N ^ 2 / Nat.choose (d + k - 1) k ≤ ∑ i, ∑ j, ‖inner 𝕜 (v i) (v j)‖ ^ (2 * k)`,
   together with the corresponding `2 * k`-th moment off-diagonal coherence lower bound whenever
   `Nat.choose (d + k - 1) k < N`.
4. **Real and complex equiangular lines bounds (`gerzon_card_le_real`, `gerzon_card_le_complex`):**
   Any family of unit vectors with constant off-diagonal overlap `α < 1` satisfies
   `N ≤ d * (d + 1) / 2` over `ℝ` ([LemmensSeidel1973], reusing `symLift 2` into `Sym κ 2`) and
   `N ≤ d ^ 2` over `ℂ` ([DelsarteGoethalsSeidel1975], mapping `v_i ↦ v_i v_iᴴ` into real
   Hermitian coordinates), both via `Cslib.ForMathlib.Fintype.card_le_of_dotProduct_eq_ite`.

## Scope

The formalization covers finite-dimensional real and complex Euclidean spaces (`[RCLike 𝕜]`,
`EuclideanSpace 𝕜 κ`) with `0` new public definitions. Quaternionic Welch bounds and explicit
algebraic constructions of infinite ETF / SIC-POVM families (Zauner's conjecture) are outside the
scope of this module.

## Main results

* `Cslib.ForMathlib.Matrix.welchBound_sq`,
  `Cslib.ForMathlib.Matrix.welchBound_sq_eq_iff_tightFrame`: first-order Welch bound
  ([Welch1974]) and modern tight-frame equality characterization.
* `Cslib.ForMathlib.Matrix.welchBound_coherence`,
  `Cslib.ForMathlib.Matrix.welchBound_coherence_eq_iff_etf`: sharp coherence lower bound
  ([Welch1974]) and modern equiangular tight frame equality characterization.
* `Cslib.ForMathlib.Matrix.welchBound_pow`, `Cslib.ForMathlib.Matrix.welchBound_coherence_pow`:
  general `k`-th moment Welch bounds with denominator `Nat.choose (d + k - 1) k` ([Welch1974]).
* `Cslib.ForMathlib.Matrix.gerzon_card_le_real`: Gerzon's `d * (d + 1) / 2` real equiangular lines
  bound ([LemmensSeidel1973]).
* `Cslib.ForMathlib.Matrix.gerzon_card_le_complex`: the `d ^ 2` complex equiangular lines bound
  ([DelsarteGoethalsSeidel1975]).

## References

* [P. Delsarte, J. M. Goethals, J. J. Seidel, *Bounds for Systems of Lines, and Jacobi
  Polynomials*][DelsarteGoethalsSeidel1975]
* [P. W. H. Lemmens, J. J. Seidel, *Equiangular Lines*][LemmensSeidel1973]
* [L. R. Welch, *Lower Bounds on the Maximum Cross Correlation of Signals*][Welch1974]
-/

public section

open Matrix Finset
open Cslib.ForMathlib.Fintype (card_le_of_dotProduct_eq_ite)
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

/-! ### 1. First-order Welch bound and tight-frame equality -/

private theorem norm_sq_eq_re_star_mul {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (‖z‖ ^ 2 : ℝ) = RCLike.re (star z * z) := by
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Trace of the frame operator `F = ∑ i, v_i v_iᴴ` of unit vectors equals `|ι|`. -/
private theorem frameOperator_trace_re {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) :
    ∑ a : κ, RCLike.re ((∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)) a a) =
      (Fintype.card ι : ℝ) := by
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, map_sum]
  rw [Finset.sum_comm]
  calc ∑ i : ι, ∑ a : κ, RCLike.re ((v i).ofLp a * star ((v i).ofLp a))
      = ∑ i : ι, ∑ a : κ, ‖(v i).ofLp a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm, ← norm_sq_eq_re_star_mul]
    _ = ∑ i : ι, ‖v i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (v i)).symm
    _ = (Fintype.card ι : ℝ) := by simp [hv]

/-- Squared Frobenius norm of the frame operator equals `∑ i, ∑ j, ‖⟨v_i, v_j⟩‖ ^ 2`. -/
private theorem frameOperator_frob_sq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) :
    ∑ a : κ, ∑ b : κ, ‖(∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)) a b‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 := by
  let F : Matrix κ κ 𝕜 := ∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)
  change ∑ a : κ, ∑ b : κ, ‖F a b‖ ^ 2 = _
  have hF_herm (a b : κ) : star (F a b) = F b a := by
    simp only [F, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
      mul_comm]
  have hinner (i j : ι) :
      (‖inner 𝕜 (v i) (v j)‖ ^ 2 : ℝ) =
        RCLike.re ((∑ a : κ, (v i).ofLp a * star ((v j).ofLp a)) *
          (∑ b : κ, star ((v i).ofLp b) * (v j).ofLp b)) := by
    rw [norm_sq_eq_re_star_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, star_sum, star_mul', RCLike.star_def, starRingEnd_self_apply]
    congr 1
    exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  calc ∑ a : κ, ∑ b : κ, ‖F a b‖ ^ 2
      = ∑ a : κ, ∑ b : κ, RCLike.re (F b a * F a b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [norm_sq_eq_re_star_mul, hF_herm]
    _ = RCLike.re (∑ a : κ, ∑ b : κ, F b a * F a b) := by simp only [map_sum]
    _ = RCLike.re (∑ i : ι, ∑ j : ι,
          (∑ a : κ, (v i).ofLp a * star ((v j).ofLp a)) *
          (∑ b : κ, star ((v i).ofLp b) * (v j).ofLp b)) := by
          congr 1
          sum_ring [F, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    _ = ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 := by
          simp only [map_sum, hinner]

/-- Exact Frobenius-norm defect identity for the frame operator `F = ∑ i, v_i v_iᴴ`:
`∑ a, ∑ b, ‖(F - (N / d) • 1) a b‖ ^ 2 = (∑ i, ∑ j, ‖⟨v_i, v_j⟩‖ ^ 2) - N ^ 2 / d` for `d > 0`. -/
private theorem frameOperator_defect_sq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1)
    (hd : 0 < Fintype.card κ) :
    let F : Matrix κ κ 𝕜 := ∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)
    let c : ℝ := (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)
    ∑ a : κ, ∑ b : κ, ‖(F - (c : 𝕜) • (1 : Matrix κ κ 𝕜)) a b‖ ^ 2 =
      (∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2) -
        (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) := by
  intro F c
  have hterm (a b : κ) :
      ‖(F - (c : 𝕜) • (1 : Matrix κ κ 𝕜)) a b‖ ^ 2 =
        ‖F a b‖ ^ 2 - (if a = b then 2 * c * RCLike.re (F a a) - c ^ 2 else 0) := by
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        ↓reduceIte]
      rw [norm_sq_eq_re_star_mul, star_sub, RCLike.star_def, RCLike.conj_ofReal, sub_mul, mul_sub,
        mul_sub, map_sub, map_sub, map_sub, ← RCLike.star_def, ← norm_sq_eq_re_star_mul,
        show RCLike.re (star (F a a) * (c : 𝕜)) = c * RCLike.re (F a a) by
          rw [mul_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_re],
        show RCLike.re ((c : 𝕜) * F a a) = c * RCLike.re (F a a) by rw [RCLike.re_ofReal_mul],
        show RCLike.re ((c : 𝕜) * (c : 𝕜)) = c ^ 2 by
          rw [← sq, ← RCLike.ofReal_pow, RCLike.ofReal_re]]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul,
        mul_zero, sub_zero, hab, ↓reduceIte]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfrob : ∑ a : κ, ∑ b : κ, ‖F a b‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 :=
    frameOperator_frob_sq v
  rw [hfrob]
  have hdiag :
      (∑ a : κ, ∑ b : κ, if a = b then 2 * c * RCLike.re (F a a) - c ^ 2 else 0) =
        (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) := by
    have hinner_sum (a : κ) :
        (∑ b : κ, if a = b then 2 * c * RCLike.re (F a a) - c ^ 2 else 0) =
          2 * c * RCLike.re (F a a) - c ^ 2 := by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    have htrace : ∑ a : κ, RCLike.re (F a a) = (Fintype.card ι : ℝ) := frameOperator_trace_re v hv
    simp_rw [hinner_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hd_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    dsimp only [c]
    field_simp [hd_ne]
    ring
  rw [hdiag]

/-- **First-order Welch bound** ([Welch1974]): for any finite family of unit vectors
`v : ι → EuclideanSpace 𝕜 κ` in a nonempty finite-dimensional space `κ`,
`|ι| ^ 2 / |κ| ≤ ∑ i, ∑ j, ‖inner 𝕜 (v i) (v j)‖ ^ 2`. -/
theorem welchBound_sq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Nonempty κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) ≤
      ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 := by
  classical
  have hdef := frameOperator_defect_sq v hv Fintype.card_pos
  have hnonneg :
      0 ≤ ∑ a : κ, ∑ b : κ,
        ‖((∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)) -
          (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) : ℝ) : 𝕜) •
            (1 : Matrix κ κ 𝕜)) a b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Tight-frame equality characterization** (characterizing equality in the `k = 1` bound of
[Welch1974] in modern frame terminology): for a nonempty finite-dimensional space `κ`, equality
holds in the first-order Welch bound iff the frame operator `∑ i, v_i v_iᴴ` equals
`(|ι| / |κ|) • 1`. -/
theorem welchBound_sq_eq_iff_tightFrame {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) :
    ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 =
        (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) ↔
      ∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp) =
        (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) := by
  have hdef := frameOperator_defect_sq v hv Fintype.card_pos
  let D : Matrix κ κ 𝕜 :=
    (∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp)) -
      (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜)
  have hsub :
      (∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 =
        (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ)) ↔
      ∑ a : κ, ∑ b : κ, ‖D a b‖ ^ 2 = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    have hD : D = 0 := by
      ext a b
      have hb := h a (mem_univ a)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hb
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hb b (mem_univ b)))
    exact sub_eq_zero.mp hD
  · intro h a _
    have hD : D = 0 := sub_eq_zero.mpr h
    simp [hD]

/-! ### 2. Welch coherence lower bound and equiangular tight frames -/

/-- Helper splitting `∑ i, ∑ j, ‖⟨v_i, v_j⟩‖ ^ 2` into diagonal `|ι|` plus off-diagonal pairs. -/
private theorem sum_inner_sq_eq_card_add_offDiag {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) :
    ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 =
      (Fintype.card ι : ℝ) +
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 := by
  classical
  have hdiag (i : ι) : ‖inner 𝕜 (v i) (v i)‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv i]
    norm_num
  have hsplit (i : ι) :
      ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ 2 =
        1 + ∑ j : ι, if i ≠ j then ‖inner 𝕜 (v i) (v j)‖ ^ 2 else 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), hdiag i]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [eq_comm]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  congr 1
  have hoff : (Finset.univ : Finset ι).offDiag =
      ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)).filter fun p => p.1 ≠ p.2 := by
    ext ⟨a, b⟩
    simp
  rw [hoff, Finset.sum_filter, Finset.sum_product]

/-- If a nonempty family of unit vectors exists in `EuclideanSpace 𝕜 κ`, then `0 < |κ|`. -/
private theorem card_pos_of_unit_exists {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) (hpos : 0 < Fintype.card ι) :
    0 < Fintype.card κ := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  by_contra h0
  have hκ : IsEmpty κ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
  have hvi : ‖v i‖ = 0 := by simp [EuclideanSpace.norm_eq]
  linarith [hv i]

/-- Shared off-diagonal Welch setup when `|κ| < |ι|`: the Welch coherence squared `μ ≥ 0`,
`offDiag.Nonempty`, `offDiag.card * μ = |ι| ^ 2 / |κ| - |ι|`, and
`offDiag.card * μ ≤ ∑_{i ≠ j} ‖⟨v_i, v_j⟩‖ ^ 2`. -/
private theorem offDiag_welch_setup {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1)
    (hN : Fintype.card κ < Fintype.card ι) :
    let μ : ℝ :=
      ((Fintype.card ι : ℝ) - Fintype.card κ) /
        ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1))
    0 ≤ μ ∧ (Finset.univ : Finset ι).offDiag.Nonempty ∧
      ((Finset.univ : Finset ι).offDiag.card : ℝ) * μ =
        (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) - (Fintype.card ι : ℝ) ∧
      ((Finset.univ : Finset ι).offDiag.card : ℝ) * μ ≤
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 := by
  classical
  intro μ
  have hd : 0 < Fintype.card κ := card_pos_of_unit_exists v hv (Nat.zero_lt_of_lt hN)
  have : Nonempty κ := Fintype.card_pos_iff.mp hd
  have hN2 : 2 ≤ Fintype.card ι := by omega
  have hd_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hd
  have hN1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by cast_linarith
  have hμ_nonneg : 0 ≤ μ := div_nonneg (by cast_linarith) (by positivity)
  have hoff_card :
      ((Finset.univ : Finset ι).offDiag.card : ℝ) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (by nlinarith : Fintype.card ι ≤ _),
      Nat.cast_mul]
    ring
  have hmul : ((Finset.univ : Finset ι).offDiag.card : ℝ) * μ =
      (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) - (Fintype.card ι : ℝ) := by
    rw [hoff_card]
    dsimp only [μ]
    field_simp [hd_pos.ne', hN1_pos.ne']
  have hne : (Finset.univ : Finset ι).offDiag.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hc : (Finset.univ : Finset ι).offDiag.card = 0 := by
      rw [hemp]
      rfl
    rw [hc, Nat.cast_zero] at hoff_card
    nlinarith
  have hw := welchBound_sq v hv
  rw [sum_inner_sq_eq_card_add_offDiag v hv] at hw
  exact ⟨hμ_nonneg, hne, hmul, by linarith⟩

/-- **Welch coherence lower bound** ([Welch1974]): for any `N > d` unit vectors in `𝕜^d`, there
exist distinct `i ≠ j` with `√((N - d) / (d * (N - 1))) ≤ ‖inner 𝕜 (v i) (v j)‖`. -/
theorem welchBound_coherence {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1)
    (hN : Fintype.card κ < Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧
      Real.sqrt (((Fintype.card ι : ℝ) - Fintype.card κ) /
        ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1))) ≤
        ‖inner 𝕜 (v i) (v j)‖ := by
  classical
  set μ : ℝ :=
    ((Fintype.card ι : ℝ) - Fintype.card κ) /
      ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1))
  obtain ⟨hμ_nonneg, hne, _, hoff_ge⟩ := offDiag_welch_setup v hv hN
  by_contra hlt
  push Not at hlt
  have hstrict :
      ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 <
        ∑ _p ∈ (Finset.univ : Finset ι).offDiag, μ := by
    refine Finset.sum_lt_sum_of_nonempty hne fun p hp => ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have h1 := hlt p.1 p.2 hpne
    have hsq : ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 < (Real.sqrt μ) ^ 2 :=
      pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hμ_nonneg] at hsq
  rw [Finset.sum_const, nsmul_eq_mul] at hstrict
  linarith

/-- **Equiangular tight frame (ETF) equality characterization** (characterizing equality in the
`k = 1` coherence bound of [Welch1974] in modern ETF terminology): for `N > d` unit vectors in
`𝕜^d`, all off-diagonal overlaps are bounded by `√((N - d) / (d * (N - 1)))` iff the family is a
tight frame AND every off-diagonal overlap equals that Welch bound. -/
theorem welchBound_coherence_eq_iff_etf {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1)
    (hN : Fintype.card κ < Fintype.card ι) :
    (∀ i j : ι, i ≠ j →
        ‖inner 𝕜 (v i) (v j)‖ ≤
          Real.sqrt (((Fintype.card ι : ℝ) - Fintype.card κ) /
            ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1)))) ↔
      (∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp) =
          (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) ∧
       ∀ i j : ι, i ≠ j →
         ‖inner 𝕜 (v i) (v j)‖ =
           Real.sqrt (((Fintype.card ι : ℝ) - Fintype.card κ) /
             ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1)))) := by
  classical
  set μ : ℝ :=
    ((Fintype.card ι : ℝ) - Fintype.card κ) /
      ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - 1))
  obtain ⟨hμ_nonneg, _, hmul, hoff_ge⟩ := offDiag_welch_setup v hv hN
  constructor
  · intro hle
    have hsq_le (p : ι × ι) (hp : p ∈ (Finset.univ : Finset ι).offDiag) :
        ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 ≤ μ := by
      have h1 := hle p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      calc ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2
          ≤ (Real.sqrt μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = μ := Real.sq_sqrt hμ_nonneg
    have hsum_le :
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 ≤
          ∑ _p ∈ (Finset.univ : Finset ι).offDiag, μ :=
      Finset.sum_le_sum hsq_le
    have hconst_val :
        ∑ _p ∈ (Finset.univ : Finset ι).offDiag, μ =
          (Fintype.card ι : ℝ) ^ 2 / (Fintype.card κ : ℝ) - (Fintype.card ι : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hmul]
    have hsum_eq :
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2 =
          ∑ _p ∈ (Finset.univ : Finset ι).offDiag, μ := by
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le ⊢
      linarith
    have htight :
        ∑ i : ι, vecMulVec (v i).ofLp (star (v i).ofLp) =
          (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) : ℝ) : 𝕜) • (1 : Matrix κ κ 𝕜) := by
      have : Nonempty κ :=
        Fintype.card_pos_iff.mp (card_pos_of_unit_exists v hv (Nat.zero_lt_of_lt hN))
      rw [← welchBound_sq_eq_iff_tightFrame v hv, sum_inner_sq_eq_card_add_offDiag v hv, hsum_eq,
        hconst_val]
      ring
    refine ⟨htight, fun i j hij => ?_⟩
    have hdiff_zero :
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, (μ - ‖inner 𝕜 (v p.1) (v p.2)‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun p hp => sub_nonneg.mpr (hsq_le p hp))] at hdiff_zero
    have hp_eq := sub_eq_zero.mp (hdiff_zero (i, j) (Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
      hij⟩))
    have hsq_eq : ‖inner 𝕜 (v i) (v j)‖ ^ 2 = (Real.sqrt μ) ^ 2 := by
      rw [Real.sq_sqrt hμ_nonneg]
      exact hp_eq.symm
    nlinarith [norm_nonneg (inner 𝕜 (v i) (v j)), Real.sqrt_nonneg μ]
  · rintro ⟨_, heq⟩ i j hij
    exact (heq i j hij).le

/-! ### 3. General `k`-th moment Welch bounds via multinomial symmetric-power lift -/

/-- Multinomial symmetric-power lift `φ_k : EuclideanSpace 𝕜 κ → EuclideanSpace 𝕜 (Sym κ k)`
with coordinates `φ_k(u)_s = √(countPerms s) * ∏_{r ∈ s} u_r`. -/
private noncomputable def symLift {𝕜 κ : Type*} [RCLike 𝕜] [DecidableEq κ] (k : ℕ)
    (u : EuclideanSpace 𝕜 κ) : EuclideanSpace 𝕜 (Sym κ k) :=
  WithLp.toLp 2 fun s : Sym κ k =>
    ((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) * (s.val.map u.ofLp).prod

/-- The multinomial symmetric-power lift satisfies `⟨φ_k(u), φ_k(w)⟩ = ⟨u, w⟩ ^ k`. -/
private theorem inner_symLift {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] (k : ℕ)
    (u w : EuclideanSpace 𝕜 κ) :
    inner 𝕜 (symLift k u) (symLift k w) = inner 𝕜 u w ^ k := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsym_univ : (Finset.univ : Finset κ).sym k = Finset.univ := by
    ext s
    simp
  rw [Finset.sum_pow, hsym_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [RCLike.inner_apply, symLift, WithLp.ofLp_toLp, map_mul, RCLike.conj_ofReal]
  have hsqrt :
      ((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) *
        ((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) = (s.val.countPerms : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), RCLike.ofReal_natCast]
  have hconj :
      (starRingEnd 𝕜) (s.val.map u.ofLp).prod =
        (s.val.map fun r => (starRingEnd 𝕜) (u.ofLp r)).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  calc ((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) * (s.val.map w.ofLp).prod *
        (((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) * (starRingEnd 𝕜) (s.val.map u.ofLp).prod)
      = (((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜) *
          ((Real.sqrt (s.val.countPerms : ℝ) : ℝ) : 𝕜)) *
        ((s.val.map w.ofLp).prod * (starRingEnd 𝕜) (s.val.map u.ofLp).prod) := by ring
    _ = (s.val.countPerms : 𝕜) *
        (s.val.map fun r => w.ofLp r * (starRingEnd 𝕜) (u.ofLp r)).prod := by
        rw [hsqrt, hconj, Multiset.prod_map_mul]

/-- The symmetric-power lift preserves unit vectors. -/
private theorem norm_symLift {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] (k : ℕ)
    {u : EuclideanSpace 𝕜 κ} (hu : ‖u‖ = 1) : ‖symLift k u‖ = 1 := by
  have hsq : ‖symLift k u‖ ^ 2 = 1 := by
    have h1 := inner_symLift k u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu] at h1
    have hre := congrArg RCLike.re h1
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at hre
    simpa using hre
  nlinarith [norm_nonneg (symLift k u)]

/-- **General `k`-th moment Welch bound** ([Welch1974]): for every `k : ℕ` and finite family of
unit vectors `v : ι → EuclideanSpace 𝕜 κ` in a nonempty finite-dimensional space `κ`,
`|ι| ^ 2 / Nat.choose (|κ| + k - 1) k ≤ ∑ i, ∑ j, ‖inner 𝕜 (v i) (v j)‖ ^ (2 * k)`. -/
theorem welchBound_pow {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Nonempty κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) (k : ℕ) :
    (Fintype.card ι : ℝ) ^ 2 / (Nat.choose (Fintype.card κ + k - 1) k : ℝ) ≤
      ∑ i : ι, ∑ j : ι, ‖inner 𝕜 (v i) (v j)‖ ^ (2 * k) := by
  classical
  have : Nonempty (Sym κ k) := ⟨Sym.replicate k (Classical.arbitrary κ)⟩
  have h := welchBound_sq (fun i => symLift k (v i)) (fun i => norm_symLift k (hv i))
  rw [Sym.card_sym_eq_choose] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner_symLift, norm_pow, ← pow_mul, mul_comm k 2]

/-- **General `k`-th moment Welch coherence lower bound** ([Welch1974]): whenever
`Nat.choose (|κ| + k - 1) k < |ι|`, there exist distinct `i ≠ j` with
`(|ι| - C(|κ| + k - 1, k)) / (C(|κ| + k - 1, k) * (|ι| - 1)) ≤ ‖inner 𝕜 (v i) (v j)‖ ^ (2 * k)`.
-/
theorem welchBound_coherence_pow {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace 𝕜 κ) (hv : ∀ i, ‖v i‖ = 1) (k : ℕ)
    (hN : Nat.choose (Fintype.card κ + k - 1) k < Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧
      ((Fintype.card ι : ℝ) - (Nat.choose (Fintype.card κ + k - 1) k : ℝ)) /
        ((Nat.choose (Fintype.card κ + k - 1) k : ℝ) * ((Fintype.card ι : ℝ) - 1)) ≤
        ‖inner 𝕜 (v i) (v j)‖ ^ (2 * k) := by
  classical
  have hN' : Fintype.card (Sym κ k) < Fintype.card ι := by rwa [Sym.card_sym_eq_choose]
  obtain ⟨i, j, hij, hle⟩ :=
    welchBound_coherence (fun r => symLift k (v r)) (fun r => norm_symLift k (hv r)) hN'
  rw [Sym.card_sym_eq_choose, inner_symLift, norm_pow] at hle
  refine ⟨i, j, hij, ?_⟩
  have hnum_nonneg : 0 ≤ (Fintype.card ι : ℝ) - (Nat.choose (Fintype.card κ + k - 1) k : ℝ) := by
    cast_linarith
  have hden_nonneg :
      0 ≤ (Nat.choose (Fintype.card κ + k - 1) k : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    have h1nat : 1 ≤ Fintype.card ι := by omega
    exact mul_nonneg (Nat.cast_nonneg _) (by cast_linarith)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (div_nonneg hnum_nonneg hden_nonneg), ← pow_mul, mul_comm k 2] at hsq
  exact hsq

/-! ### 4. Real and complex equiangular lines bounds -/

/-- Uniform-Gram rank bound specialized to real vectors with Gram matrix
`(1 - α²) I + α² J` for `0 ≤ α < 1`. -/
private theorem card_le_of_equiangular_gram {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (P : ι → γ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1)
    (hdot : ∀ i j, P i ⬝ᵥ P j = if i = j then 1 else α ^ 2) :
    Fintype.card ι ≤ Fintype.card γ := by
  have hdc : (1 : ℝ) ≠ α ^ 2 := by nlinarith
  have hm : (1 : ℝ) - α ^ 2 + (Fintype.card ι : ℝ) * α ^ 2 ≠ 0 := by
    have hcard_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hα_sq : α ^ 2 < 1 := by nlinarith
    nlinarith [mul_nonneg hcard_nonneg (sq_nonneg α)]
  exact card_le_of_dotProduct_eq_ite P 1 (α ^ 2) hdot hdc hm

/-- **Gerzon's bound for real equiangular lines** ([LemmensSeidel1973]): any family of unit vectors
in `ℝ^d` with constant off-diagonal inner-product magnitude `α < 1` has cardinality at most
`d * (d + 1) / 2`. -/
theorem gerzon_card_le_real {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ = 1)
    {α : ℝ} (hα : α < 1) (heq : ∀ i j : ι, i ≠ j → |inner ℝ (v i) (v j)| = α) :
    Fintype.card ι ≤ Fintype.card κ * (Fintype.card κ + 1) / 2 := by
  classical
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge2
  · interval_cases hcard : Fintype.card ι
    · exact Nat.zero_le _
    · have hd : 0 < Fintype.card κ := card_pos_of_unit_exists v hv (by omega)
      have h1 : 2 ≤ Fintype.card κ * (Fintype.card κ + 1) := by nlinarith
      omega
  · obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    have hα0 : 0 ≤ α := heq i₀ j₀ hij₀ ▸ abs_nonneg _
    let P : ι → Sym κ 2 → ℝ := fun i s => (symLift 2 (v i)).ofLp s
    have hdot (i j : ι) : P i ⬝ᵥ P j = if i = j then 1 else α ^ 2 := by
      have hsq : P i ⬝ᵥ P j = inner ℝ (v i) (v j) ^ 2 := by
        have h := inner_symLift 2 (v i) (v j)
        rw [PiLp.inner_apply] at h
        simpa only [dotProduct, P, RCLike.inner_apply, conj_trivial, mul_comm] using h
      rw [hsq]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, real_inner_self_eq_norm_sq, hv i]
        norm_num
      · simp only [hij, ↓reduceIte]
        rw [← sq_abs, heq i j hij]
    have hle := card_le_of_equiangular_gram P hα0 hα hdot
    rw [Sym.card_sym_eq_choose] at hle
    have hchoose : Nat.choose (Fintype.card κ + 2 - 1) 2 =
        Fintype.card κ * (Fintype.card κ + 1) / 2 := by
      rw [show Fintype.card κ + 2 - 1 = Fintype.card κ + 1 by omega, Nat.choose_two_right]
      simp [Nat.mul_comm]
    rwa [hchoose] at hle

/-- Real Hermitian-coordinate embedding of `v vᴴ` into `ℝ^(d × d)`. -/
private noncomputable def complexHermitianEmbed {d : ℕ} (w : Fin d → ℂ) : Fin d × Fin d → ℝ :=
  fun p =>
    let z := w p.1 * star (w p.2)
    if p.1 = p.2 then z.re
    else if p.1 < p.2 then Real.sqrt 2 * z.re
    else Real.sqrt 2 * z.im

/-- Pairwise symmetry identity for `complexHermitianEmbed` on `(a, b)` and `(b, a)`. -/
private theorem complexHermitianEmbed_pair_add {d : ℕ} (w₁ w₂ : Fin d → ℂ) (a b : Fin d) :
    complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b) +
      complexHermitianEmbed w₁ (b, a) * complexHermitianEmbed w₂ (b, a) =
      (w₁ a * star (w₁ b) * star (w₂ a * star (w₂ b))).re +
        (w₁ b * star (w₁ a) * star (w₂ b * star (w₂ a))).re := by
  have hlt_case (x y : Fin d) (hlt : x < y) :
      complexHermitianEmbed w₁ (x, y) * complexHermitianEmbed w₂ (x, y) +
        complexHermitianEmbed w₁ (y, x) * complexHermitianEmbed w₂ (y, x) =
        (w₁ x * star (w₁ y) * star (w₂ x * star (w₂ y))).re +
          (w₁ y * star (w₁ x) * star (w₂ y * star (w₂ x))).re := by
    have hz_conj (w : Fin d → ℂ) : w y * star (w x) = star (w x * star (w y)) := by
      simp [mul_comm]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : x ≠ y := ne_of_lt hlt
    have hnot : ¬ y < x := not_lt.mpr hlt.le
    simp only [complexHermitianEmbed, hne, hne.symm, hlt, hnot, ↓reduceIte]
    rw [hz_conj w₁, hz_conj w₂]
    generalize w₁ x * star (w₁ y) = z₁
    generalize w₂ x * star (w₂ y) = z₂
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re]
    calc Real.sqrt 2 * z₁.re * (Real.sqrt 2 * z₂.re) +
          Real.sqrt 2 * -z₁.im * (Real.sqrt 2 * -z₂.im)
        = (Real.sqrt 2 * Real.sqrt 2) * (z₁.re * z₂.re + z₁.im * z₂.im) := by ring
      _ = 2 * (z₁.re * z₂.re + z₁.im * z₂.im) := by rw [h2]
      _ = _ := by ring
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt_case a b hlt
  · have h1 : (w₁ a * star (w₁ a)).im = 0 := by simp [Complex.mul_conj]
    have h2 : (w₂ a * star (w₂ a)).im = 0 := by simp [Complex.mul_conj]
    simp only [complexHermitianEmbed, ↓reduceIte]
    generalize w₁ a * star (w₁ a) = z₁ at h1 ⊢
    generalize w₂ a * star (w₂ a) = z₂ at h2 ⊢
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]
    ring
  · rw [add_comm, add_comm (w₁ a * star (w₁ b) * star (w₂ a * star (w₂ b))).re]
    exact hlt_case b a hgt

/-- `complexHermitianEmbed` is an isometry from rank-one projectors to `ℝ^(d × d)`:
`complexHermitianEmbed w₁ ⬝ᵥ complexHermitianEmbed w₂ = ‖∑ a, w₂ a * star (w₁ a)‖ ^ 2`. -/
private theorem complexHermitianEmbed_dotProduct {d : ℕ} (w₁ w₂ : Fin d → ℂ) :
    complexHermitianEmbed w₁ ⬝ᵥ complexHermitianEmbed w₂ =
      ‖∑ a : Fin d, w₂ a * star (w₁ a)‖ ^ 2 := by
  let z₁ : Fin d → Fin d → ℂ := fun a b => w₁ a * star (w₁ b)
  let z₂ : Fin d → Fin d → ℂ := fun a b => w₂ a * star (w₂ b)
  have hre_sum : complexHermitianEmbed w₁ ⬝ᵥ complexHermitianEmbed w₂ =
      ∑ a : Fin d, ∑ b : Fin d, (z₁ a b * star (z₂ a b)).re := by
    rw [dotProduct, Fintype.sum_prod_type]
    have hswap1 :
        ∑ a : Fin d, ∑ b : Fin d,
          complexHermitianEmbed w₁ (b, a) * complexHermitianEmbed w₂ (b, a) =
          ∑ a : Fin d, ∑ b : Fin d,
            complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b) := Finset.sum_comm
    have hswap2 :
        ∑ a : Fin d, ∑ b : Fin d, (z₁ b a * star (z₂ b a)).re =
          ∑ a : Fin d, ∑ b : Fin d, (z₁ a b * star (z₂ a b)).re := Finset.sum_comm
    have hdouble :
        2 * (∑ a : Fin d, ∑ b : Fin d,
          complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b)) =
          2 * (∑ a : Fin d, ∑ b : Fin d, (z₁ a b * star (z₂ a b)).re) := by
      calc 2 * (∑ a : Fin d, ∑ b : Fin d,
            complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b))
          = (∑ a : Fin d, ∑ b : Fin d,
              complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b)) +
            (∑ a : Fin d, ∑ b : Fin d,
              complexHermitianEmbed w₁ (b, a) * complexHermitianEmbed w₂ (b, a)) := by
              rw [hswap1]
              ring
        _ = ∑ a : Fin d, ∑ b : Fin d,
              (complexHermitianEmbed w₁ (a, b) * complexHermitianEmbed w₂ (a, b) +
               complexHermitianEmbed w₁ (b, a) * complexHermitianEmbed w₂ (b, a)) := by
              simp only [Finset.sum_add_distrib]
        _ = ∑ a : Fin d, ∑ b : Fin d,
              ((z₁ a b * star (z₂ a b)).re + (z₁ b a * star (z₂ b a)).re) :=
              Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => complexHermitianEmbed_pair_add w₁ w₂ a b
        _ = (∑ a : Fin d, ∑ b : Fin d, (z₁ a b * star (z₂ a b)).re) +
            (∑ a : Fin d, ∑ b : Fin d, (z₁ b a * star (z₂ b a)).re) := by
              simp only [Finset.sum_add_distrib]
        _ = 2 * (∑ a : Fin d, ∑ b : Fin d, (z₁ a b * star (z₂ a b)).re) := by
              rw [hswap2]
              ring
    linarith
  rw [hre_sum]
  simp_rw [← Complex.re_sum]
  have hfact :
      ∑ a : Fin d, ∑ b : Fin d, z₁ a b * star (z₂ a b) =
        star (∑ a : Fin d, w₂ a * star (w₁ a)) * (∑ b : Fin d, w₂ b * star (w₁ b)) := by
    sum_ring [z₁, z₂, star_sum, star_mul', star_star]
  rw [hfact, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **Absolute bound for complex equiangular lines (SIC-POVM ceiling)**
([DelsarteGoethalsSeidel1975], complex Hermitian analogue of Gerzon's bound): any family of unit
vectors in `ℂ^d` with constant off-diagonal inner-product magnitude `α < 1` has cardinality at most
`d ^ 2`. -/
theorem gerzon_card_le_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℂ κ) (hv : ∀ i, ‖v i‖ = 1)
    {α : ℝ} (hα : α < 1) (heq : ∀ i j : ι, i ≠ j → ‖inner ℂ (v i) (v j)‖ = α) :
    Fintype.card ι ≤ Fintype.card κ ^ 2 := by
  classical
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge2
  · interval_cases hcard : Fintype.card ι
    · exact Nat.zero_le _
    · have hd : 0 < Fintype.card κ := card_pos_of_unit_exists v hv (by omega)
      nlinarith
  · obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    have hα0 : 0 ≤ α := heq i₀ j₀ hij₀ ▸ norm_nonneg _
    let w : ι → Fin (Fintype.card κ) → ℂ := fun i a => (v i).ofLp ((Fintype.equivFin κ).symm a)
    let P : ι → Fin (Fintype.card κ) × Fin (Fintype.card κ) → ℝ :=
      fun i => complexHermitianEmbed (w i)
    have hdot (i j : ι) : P i ⬝ᵥ P j = if i = j then 1 else α ^ 2 := by
      have hinner_w : ∑ a : Fin (Fintype.card κ), w j a * star (w i a) = inner ℂ (v i) (v j) := by
        rw [PiLp.inner_apply]
        simpa only [RCLike.inner_apply, Complex.star_def] using
          Fintype.sum_equiv (Fintype.equivFin κ).symm (fun a => w j a * star (w i a))
            (fun b => (v j).ofLp b * star ((v i).ofLp b)) (fun _ => rfl)
      rw [complexHermitianEmbed_dotProduct, hinner_w]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hv i]
        norm_num
      · simp only [hij, ↓reduceIte, heq i j hij]
    have hle := card_le_of_equiangular_gram P hα0 hα hdot
    simpa only [Fintype.card_prod, Fintype.card_fin, sq] using hle

end Cslib.ForMathlib.Matrix
