/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OrientedIncidence
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Batson–Spielman–Srivastava Twice-Ramanujan spectral sparsifiers

This module formalizes the deterministic barrier-potential spectral sparsification theorem of
[BatsonSpielmanSrivastava2012]:

1. **Twice-Ramanujan isotropic sparsification** ([BatsonSpielmanSrivastava2012]):
   given any finite family `v : Fin m → (ι → ℝ)` in isotropic position
   `∑ i, vecMulVec (v i) (v i) = 1` in dimension `d = Fintype.card ι ≥ 1` and any integer
   `T > d`, there exist nonnegative weights `s : Fin m → ℝ` supported on at most `T` indices such
   that `1 ⪯ ∑ i, s i • vecMulVec (v i) (v i) ⪯ ((√(T / d) + 1) / (√(T / d) - 1))² • 1`
   (`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_isotropic`). Rescaling with `T = ⌈4 d / ε²⌉₊`
   (`0 < ε < 1`)
   yields a `(1 ± ε)` isotropic sparsifier
   (`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_isotropic_eps`).
2. **General PSD rank-1 sum sparsification**: projecting any finite rank-1 sum
   `L = ∑ i, vecMulVec (b i) (b i)` onto the nonzero eigenspace of `L` via the spectral theorem
   reduces `L` to isotropic position in dimension `L.rank`, yielding a deterministic
   Twice-Ramanujan sparsifier for every real `d > 1` supported on at most `⌈d * L.rank⌉₊` terms
   with condition number `((√d + 1) / (√d - 1))²`
   (`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan`), and the
   `(1 ± ε)` corollary
   with at most `⌈4 * L.rank / ε²⌉₊` terms
   (`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_posSemidef_sum`).
3. **Linear-size graph Laplacian spectral sparsifiers** ([BatsonSpielmanSrivastava2012]):
   applying the PSD reduction to a nonnegative edge-weighted graph Laplacian (bridged to
   `(Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w).laplacian` and Mathlib's
   `SimpleGraph.lapMatrix ℝ`), whose rank is at most `|V| - 1`, yields for every real `d > 1` a
   deterministic Twice-Ramanujan sparsifier supported on at most `⌈d * (|V| - 1)⌉₊` edges with
   condition number `((√d + 1) / (√d - 1))²`
   (`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan`,
   `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_lapMatrix_twiceRamanujan`), together with the
   `(1 ± ε)`
   corollaries (`d = 4 / ε²`, `⌈4 * (|V| - 1) / ε²⌉₊` edges:
   `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_weightedLaplacian`,
   `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_lapMatrix`).

The proof is completely deterministic and elementary: it combines the Sherman–Morrison rank-1
inverse and trace updates with the upper and lower barrier potentials
`Φ^u(A) = Tr((u • 1 - A)⁻¹)` and `Φ_l(A) = Tr((A - l • 1)⁻¹)` and the Cauchy–Schwarz averaging
step of [BatsonSpielmanSrivastava2012].

## Scope

This module formalizes the existence of deterministic Twice-Ramanujan isotropic sparsifiers,
general PSD rank-1 sum sparsifiers for every real `d > 1`, and weighted and unweighted graph
Laplacian sparsifiers for every real `d > 1` with at most `⌈d * (n - 1)⌉₊` edges, together with
their `(1 ± ε)` rescaled corollaries (`⌈4 * (n - 1) / ε²⌉₊` edges). It does not analyze the
polynomial-time running-time complexity of the greedy barrier-update algorithm.

## Main definitions

* `Cslib.ForMathlib.Matrix.edgeLaplacian`: the rank-1 elementary Laplacian `(e_u - e_v)(e_u - e_v)ᵀ`
  of an
  undirected edge `e : Sym2 V` (evaluated via `Cslib.ForMathlib.Matrix.edgeLaplacian_mk`).

## Main results

* `Cslib.ForMathlib.Matrix.edgeLaplacian_mk`: evaluation of `Cslib.ForMathlib.Matrix.edgeLaplacian`
  on `s(u, v)`.
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_isotropic`: Twice-Ramanujan isotropic
  sparsification
  ([BatsonSpielmanSrivastava2012]).
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_isotropic_eps`: `(1 ± ε)` isotropic
  sparsification corollary
  with at most `⌈4 * |ι| / ε²⌉₊` vectors.
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan`: Twice-Ramanujan
  spectral
  sparsification of any finite rank-1 PSD sum for every real `d > 1` with at most `⌈d * L.rank⌉₊`
  terms.
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_posSemidef_sum`: `(1 ± ε)` spectral
  sparsification corollary of
  any finite rank-1 PSD sum with at most `⌈4 * L.rank / ε²⌉₊` terms.
* `Cslib.ForMathlib.Matrix.sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix`: identifies the
  weighted sum of
  elementary edge Laplacians with
  `(Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w).laplacian`.
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan`:
  Twice-Ramanujan spectral
  sparsification of any nonnegative weighted graph Laplacian for every real `d > 1` with at most
  `⌈d * (|V| - 1)⌉₊` edges ([BatsonSpielmanSrivastava2012]).
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_weightedLaplacian`: `(1 ± ε)` weighted graph
  Laplacian
  sparsification corollary with at most `⌈4 * (|V| - 1) / ε²⌉₊` edges.
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_lapMatrix_twiceRamanujan`: Twice-Ramanujan
  spectral
  sparsification of Mathlib's `SimpleGraph.lapMatrix ℝ` for every real `d > 1` with at most
  `⌈d * (|V| - 1)⌉₊` edges ([BatsonSpielmanSrivastava2012]).
* `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_lapMatrix`: `(1 ± ε)` spectral sparsification
  corollary of
  Mathlib's `SimpleGraph.lapMatrix ℝ` with at most `⌈4 * (|V| - 1) / ε²⌉₊` edges.

## References

* [J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan
  Sparsifiers*][BatsonSpielmanSrivastava2012]
-/

public section

namespace Cslib.ForMathlib.Matrix

open Finset _root_.Matrix
open Cslib.ForMathlib.SimpleGraph (weightedAdjMatrix lapMatrix_eq_laplacian_weightedAdjMatrix
  orientedIncMatrix_map_mul_diagonal_mul_transpose)
open scoped BigOperators

section RealSymmHelpers

variable {ι : Type*}

private theorem dotProduct_vecMulVec_mulVec [Fintype ι] (v x : ι → ℝ) :
    x ⬝ᵥ (vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm x v, sq]

private theorem sum_dotProduct_mulVec_of_isotropic [Fintype ι] [DecidableEq ι] {m : ℕ}
    {v : Fin m → (ι → ℝ)} (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1) (B : Matrix ι ι ℝ) :
    ∑ i : Fin m, v i ⬝ᵥ (B *ᵥ v i) = B.trace := by
  calc ∑ i : Fin m, v i ⬝ᵥ (B *ᵥ v i)
      = ∑ i : Fin m, (B * vecMulVec (v i) (v i)).trace :=
        Finset.sum_congr rfl fun i _ => (trace_mul_vecMulVec_self B (v i)).symm
    _ = (B * ∑ i : Fin m, vecMulVec (v i) (v i)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = B.trace := by rw [hv, mul_one]

private theorem dotProduct_sq_mulVec_eq [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : ι → ℝ) : v ⬝ᵥ ((M * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [← mulVec_mulVec]
  simpa using hM.star_dotProduct_mulVec_comm v (M *ᵥ v)

private theorem isHermitian_sum_smul_vecMulVec {m : ℕ} (s : Fin m → ℝ) (v : Fin m → (ι → ℝ)) :
    (∑ i : Fin m, s i • vecMulVec (v i) (v i)).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star (v i)).1.smul (IsSelfAdjoint.all (s i))

private theorem trace_inv_smul_one [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    ((c • (1 : Matrix ι ι ℝ))⁻¹).trace = c⁻¹ * Fintype.card ι := by
  have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, inv_mul_cancel₀ hc])
  rw [hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

end RealSymmHelpers

section ShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cauchy–Schwarz for a real positive definite quadratic form:
`(v ⬝ᵥ x)² ≤ (v ⬝ᵥ M⁻¹ v) * (x ⬝ᵥ M x)`. -/
private theorem sq_dotProduct_le_posDef_mul {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v x : ι → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ (M⁻¹ *ᵥ v)) * (x ⬝ᵥ (M *ᵥ x)) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · set y : ι → ℝ := M⁻¹ *ᵥ v
    set a : ℝ := v ⬝ᵥ y
    set b : ℝ := v ⬝ᵥ x
    have ha : 0 < a := by simpa [a, y] using hM.inv.dotProduct_mulVec_pos hv
    have hMy : M *ᵥ y = v := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM.det_pos.ne'),
        one_mulVec]
    have hyMx : y ⬝ᵥ (M *ᵥ x) = b := by
      simpa [hMy, dotProduct_comm] using hM.1.star_dotProduct_mulVec_comm y x
    have hnn := hM.posSemidef.dotProduct_mulVec_nonneg (a • x - b • y)
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hMy, hyMx, dotProduct_comm x v,
      dotProduct_comm y v] at hnn
    nlinarith

private theorem shermanMorrison_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v : ι → ℝ) {t : ℝ} (ht : 0 < 1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))) :
    (M + t • vecMulVec v v).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hM.1.add ((posSemidef_vecMulVec_self_star v).1.smul (IsSelfAdjoint.all t)),
    fun x hx => ?_⟩
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_vecMulVec_mulVec]
  have hxM : 0 < x ⬝ᵥ (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
  rcases le_or_gt 0 t with ht0 | ht0
  · nlinarith [sq_nonneg (v ⬝ᵥ x)]
  · nlinarith [sq_dotProduct_le_posDef_mul hM v x]

private theorem shermanMorrison_inv {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v : ι → ℝ) {t : ℝ} (ht : 0 < 1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))) :
    (M + t • vecMulVec v v)⁻¹ =
      M⁻¹ - (t / (1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v)))) • vecMulVec (M⁻¹ *ᵥ v) (M⁻¹ *ᵥ v) := by
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
  set denom : ℝ := 1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))
  set u : ι → ℝ := M⁻¹ *ᵥ v
  have h1 : M * vecMulVec u u = vecMulVec v u := by
    rw [Matrix.mul_vecMulVec, mulVec_mulVec, hM_mul_inv, one_mulVec]
  have h2 : vecMulVec v v * M⁻¹ = vecMulVec v u := by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      show (M⁻¹)ᵀ = M⁻¹ by
        simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.inv.1]
  have h3 : vecMulVec v v * vecMulVec u u = (v ⬝ᵥ u) • vecMulVec v u := by
    ext i j
    sum_ring [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  refine Matrix.inv_eq_right_inv ?_
  rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hM_mul_inv, h1, h2, h3]
  have hcoef : t - t / denom - t * (t / denom) * (v ⬝ᵥ u) = 0 := by
    field_simp [ht.ne']
    simp only [denom, u]
    ring
  rw [show (1 : Matrix ι ι ℝ) - (t / denom) • vecMulVec v u +
      (t • vecMulVec v u - (t * (t / denom)) • (v ⬝ᵥ u) • vecMulVec v u) =
      1 + (t - t / denom - t * (t / denom) * (v ⬝ᵥ u)) • vecMulVec v u by
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring, hcoef, zero_smul, add_zero]

/-- **Sherman–Morrison rank-1 PosDef preservation and trace update**:
if `M ≻ 0` and `0 < 1 + t * (v ⬝ᵥ M⁻¹ v)`, then `M + t • v vᵀ ≻ 0` and
`Tr((M + t • v vᵀ)⁻¹) = Tr(M⁻¹) - t * (v ⬝ᵥ M⁻² v) / (1 + t * (v ⬝ᵥ M⁻¹ v))`. -/
private theorem shermanMorrison_posDef_and_trace {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v : ι → ℝ) {t : ℝ} (ht : 0 < 1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))) :
    (M + t • vecMulVec v v).PosDef ∧
      ((M + t • vecMulVec v v)⁻¹).trace =
        M⁻¹.trace - t * (v ⬝ᵥ ((M⁻¹ * M⁻¹) *ᵥ v)) / (1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))) := by
  refine ⟨shermanMorrison_posDef hM v ht, ?_⟩
  rw [shermanMorrison_inv hM v ht]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec]
  rw [← dotProduct_sq_mulVec_eq hM.inv.1 v]
  ring

end ShermanMorrison

section SpectralPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_inv_and_sq_of_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ k, f (hA.eigenvalues k) ≠ 0) :
    (cfc f A)⁻¹.trace = ∑ k : ι, (f (hA.eigenvalues k))⁻¹ ∧
      ((cfc f A)⁻¹ * (cfc f A)⁻¹).trace = ∑ k : ι, (f (hA.eigenvalues k))⁻¹ ^ 2 := by
  have hinv := hA.inv_cfc hf
  refine ⟨(congrArg Matrix.trace hinv).trans (hA.re_trace_cfc _), ?_⟩
  rw [hinv, ← sq, ← cfc_pow (fun x : ℝ => (f x)⁻¹) 2 A
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)]
  exact hA.re_trace_cfc (fun x : ℝ => (f x)⁻¹ ^ 2)

omit [DecidableEq ι] in
private theorem sum_inv_sub_pos [Nonempty ι] {a b : ι → ℝ} (ha : ∀ k, 0 < a k)
    (hab : ∀ k, a k < b k) : 0 < (∑ k : ι, (a k)⁻¹) - ∑ k : ι, (b k)⁻¹ := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
  exact sub_pos.2 ((inv_lt_inv₀ (lt_trans (ha k) (hab k)) (ha k)).2 (hab k))

omit [DecidableEq ι] in
/-- Upper barrier drop inequality: `δ * ∑ (u + δ - λ_k)⁻² ≤ ∑ (u - λ_k)⁻¹ - ∑ (u + δ - λ_k)⁻¹`. -/
private theorem bss_upper_barrier_drop {lam : ι → ℝ} {u δ : ℝ} (hδ : 0 < δ)
    (hlam : ∀ k, lam k < u) :
    δ * (∑ k : ι, (u + δ - lam k)⁻¹ ^ 2) ≤
      (∑ k : ι, (u - lam k)⁻¹) - ∑ k : ι, (u + δ - lam k)⁻¹ := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have ha : 0 < u - lam k := sub_pos.2 (hlam k)
  have hb : 0 < u + δ - lam k := by linarith
  have hdiff : (u - lam k)⁻¹ - (u + δ - lam k)⁻¹ = δ / ((u - lam k) * (u + δ - lam k)) := by
    field_simp [ha.ne', hb.ne']
    ring
  rw [hdiff, inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos ha hb) (by nlinarith)) hδ.le

omit [DecidableEq ι] in
/-- Scalar Cauchy–Schwarz inequality underlying the lower barrier shift bound. -/
private theorem sum_sq_div_one_add_le {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (hsum1 : ∑ k : ι, w k / (1 + w k) ≤ 1) :
    (∑ k : ι, w k ^ 2 / (1 + w k)) + (∑ k : ι, w k ^ 2 / (1 + w k)) ^ 2 ≤
      ∑ k : ι, w k ^ 2 := by
  have h1w (k : ι) : 0 < 1 + w k := by linarith [hw k]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun k => Real.sqrt (w k / (1 + w k))) (fun k => Real.sqrt (w k ^ 3 / (1 + w k)))
  have hprod (k : ι) :
      Real.sqrt (w k / (1 + w k)) * Real.sqrt (w k ^ 3 / (1 + w k)) = w k ^ 2 / (1 + w k) := by
    rw [← Real.sqrt_mul (div_nonneg (hw k).le (h1w k).le),
      show w k / (1 + w k) * (w k ^ 3 / (1 + w k)) = (w k ^ 2 / (1 + w k)) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg (sq_nonneg _) (h1w k).le)]
  simp_rw [hprod, fun k => Real.sq_sqrt (div_nonneg (hw k).le (h1w k).le),
    fun k => Real.sq_sqrt (div_nonneg (pow_nonneg (hw k).le 3) (h1w k).le)] at hcs
  have hsum3_nn : 0 ≤ ∑ k : ι, w k ^ 3 / (1 + w k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (hw k).le 3) (h1w k).le
  have hsq_le := hcs.trans (mul_le_of_le_one_left hsum3_nn hsum1)
  refine (add_le_add le_rfl hsq_le).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [(h1w k).ne']

omit [DecidableEq ι] in
/-- Lower barrier shift inequality: `1 / δ + ΔL ≤ (∑ (λ_k - l')⁻²) / ΔL`. -/
private theorem bss_lower_barrier_bound [Nonempty ι] {lam : ι → ℝ} {l δ : ℝ} (hδ : 0 < δ)
    (hlam' : ∀ k, l + δ < lam k) (hsum_le : δ * ∑ k : ι, (lam k - l)⁻¹ ≤ 1) :
    let ΔL := (∑ k : ι, (lam k - (l + δ))⁻¹) - ∑ k : ι, (lam k - l)⁻¹
    1 / δ + ΔL ≤ (∑ k : ι, (lam k - (l + δ))⁻¹ ^ 2) / ΔL := by
  intro ΔL
  have hΔL_pos : 0 < ΔL :=
    sum_inv_sub_pos (fun k => sub_pos.2 (hlam' k)) (fun k => by linarith)
  set w : ι → ℝ := fun k => δ * (lam k - (l + δ))⁻¹
  have hw_pos : ∀ k, 0 < w k := fun k => mul_pos hδ (inv_pos.2 (sub_pos.2 (hlam' k)))
  have h1w_pos : ∀ k, 0 < 1 + w k := fun k => by linarith [hw_pos k]
  have hrel (k : ι) : (lam k - l)⁻¹ = (lam k - (l + δ))⁻¹ / (1 + w k) := by
    have ha : 0 < lam k - (l + δ) := sub_pos.2 (hlam' k)
    have hb : 0 < lam k - l := by linarith
    simp only [w]
    field_simp [ha.ne', hb.ne', (h1w_pos k).ne']
    ring
  have hδΔL : δ * ΔL = ∑ k : ι, w k ^ 2 / (1 + w k) := by
    rw [show ΔL = (∑ k : ι, (lam k - (l + δ))⁻¹) - ∑ k : ι, (lam k - l)⁻¹ from rfl,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha : 0 < lam k - (l + δ) := sub_pos.2 (hlam' k)
    rw [hrel k]
    simp only [w]
    field_simp [ha.ne', (h1w_pos k).ne']
    ring
  have hsum_w1 : ∑ k : ι, w k / (1 + w k) ≤ 1 := by
    refine (Finset.sum_congr rfl fun k _ => ?_).trans_le
      ((Finset.mul_sum Finset.univ (fun k => (lam k - l)⁻¹) δ).symm ▸ hsum_le)
    rw [hrel k]
    simp only [w]
    ring
  have hadd_le : δ * ΔL + (δ * ΔL) ^ 2 ≤ δ ^ 2 * ∑ k : ι, (lam k - (l + δ))⁻¹ ^ 2 :=
    hδΔL ▸ (sum_sq_div_one_add_le hw_pos hsum_w1).trans_eq (by sum_ring [w])
  rw [le_div_iff₀ hΔL_pos]
  exact le_of_mul_le_mul_left
    ((show δ ^ 2 * ((1 / δ + ΔL) * ΔL) = δ * ΔL + (δ * ΔL) ^ 2 by field_simp [hδ.ne']).symm ▸
      hadd_le) (sq_pos_of_pos hδ)

omit [DecidableEq ι] in
private theorem bss_barrier_step_pick_index {m : ℕ} {v : Fin m → (ι → ℝ)}
    {MU ML : Matrix ι ι ℝ} (hMU_pd : MU.PosDef) {ΔU ΔL : ℝ}
    (hstrict :
      (∑ i : Fin m, ((v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i))) <
        ∑ i : Fin m, ((v i ⬝ᵥ ((ML * ML) *ᵥ v i)) / ΔL - v i ⬝ᵥ (ML *ᵥ v i))) :
    ∃ i : Fin m,
      (v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i) <
        (v i ⬝ᵥ ((ML * ML) *ᵥ v i)) / ΔL - v i ⬝ᵥ (ML *ᵥ v i) ∧
      0 < v i ⬝ᵥ (MU *ᵥ v i) ∧
      0 < v i ⬝ᵥ ((MU * MU) *ᵥ v i) := by
  have ⟨i, hi_lt⟩ : ∃ i : Fin m,
      (v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i) <
        (v i ⬝ᵥ ((ML * ML) *ᵥ v i)) / ΔL - v i ⬝ᵥ (ML *ᵥ v i) := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hstrict (Finset.sum_le_sum fun i _ => hall i)
  have hvi_ne : v i ≠ 0 := fun h0 => by simp [h0] at hi_lt
  have hMU_pos : 0 < v i ⬝ᵥ (MU *ᵥ v i) := by simpa using hMU_pd.dotProduct_mulVec_pos hvi_ne
  have hMU2_pos : 0 < v i ⬝ᵥ ((MU * MU) *ᵥ v i) := by
    have hne : MU *ᵥ v i ≠ 0 := fun h0 => by
      rw [h0, dotProduct_zero] at hMU_pos
      exact lt_irrefl 0 hMU_pos
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    rw [dotProduct_sq_mulVec_eq hMU_pd.1, dotProduct]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, mem_univ k, mul_self_pos.2 hk⟩
  exact ⟨i, hi_lt, hMU_pos, hMU2_pos⟩

private theorem bss_barrier_step_update_upper {A : Matrix ι ι ℝ} {u u' ε_U : ℝ}
    (hhi' : (u' • 1 - A).PosDef) (hΦU : ((u • 1 - A)⁻¹).trace ≤ ε_U)
    (v : ι → ℝ) {ΔU : ℝ} (hΔU_def : ΔU = ((u • 1 - A)⁻¹).trace - ((u' • 1 - A)⁻¹).trace)
    (hΔU_pos : 0 < ΔU)
    (hMU_pos : 0 < v ⬝ᵥ ((u' • 1 - A)⁻¹ *ᵥ v))
    (hMU2_pos : 0 < v ⬝ᵥ (((u' • 1 - A)⁻¹ * (u' • 1 - A)⁻¹) *ᵥ v)) :
    let t := ((v ⬝ᵥ (((u' • 1 - A)⁻¹ * (u' • 1 - A)⁻¹) *ᵥ v)) / ΔU +
      v ⬝ᵥ ((u' • 1 - A)⁻¹ *ᵥ v))⁻¹
    0 < t ∧
      (u' • 1 - (A + t • vecMulVec v v)).PosDef ∧
      (((u' • 1 - (A + t • vecMulVec v v))⁻¹).trace ≤ ε_U) := by
  set MU := (u' • 1 - A)⁻¹
  set ua := (v ⬝ᵥ ((MU * MU) *ᵥ v)) / ΔU + v ⬝ᵥ (MU *ᵥ v)
  have hua_pos : 0 < ua := add_pos (div_pos hMU2_pos hΔU_pos) hMU_pos
  set t := ua⁻¹
  have ht_pos : 0 < t := inv_pos.2 hua_pos
  have hden : 1 + (-t) * (v ⬝ᵥ (MU *ᵥ v)) = t * ((v ⬝ᵥ ((MU * MU) *ᵥ v)) / ΔU) := by
    have h1 : t * ua = 1 := inv_mul_cancel₀ hua_pos.ne'
    simp only [ua] at h1
    linarith
  have hcond : 0 < 1 + (-t) * (v ⬝ᵥ (MU *ᵥ v)) := hden ▸ mul_pos ht_pos (div_pos hMU2_pos hΔU_pos)
  have hsm := shermanMorrison_posDef_and_trace hhi' v (t := -t) hcond
  have heq : u' • 1 - (A + t • vecMulVec v v) = (u' • 1 - A) + (-t) • vecMulVec v v := by
    rw [neg_smul, sub_add_eq_sub_sub, sub_eq_add_neg]
  refine ⟨ht_pos, heq ▸ hsm.1, ?_⟩
  rw [heq, hsm.2, hden]
  have hval : MU.trace - (-t) * (v ⬝ᵥ ((MU * MU) *ᵥ v)) / (t * (v ⬝ᵥ ((MU * MU) *ᵥ v) / ΔU)) =
      ((u • 1 - A)⁻¹).trace := by
    field_simp [hMU2_pos.ne', ht_pos.ne', hΔU_pos.ne']
    linarith
  linarith

private theorem bss_barrier_step_update_lower {A : Matrix ι ι ℝ} {l l' ε_L : ℝ}
    (hlo' : (A - l' • 1).PosDef) (hΦL : ((A - l • 1)⁻¹).trace ≤ ε_L)
    (v : ι → ℝ) {t ΔL : ℝ} (ht_pos : 0 < t)
    (hΔL_def : ΔL = ((A - l' • 1)⁻¹).trace - ((A - l • 1)⁻¹).trace)
    (hΔL_pos : 0 < ΔL)
    (hstep : 1 < t * ((v ⬝ᵥ (((A - l' • 1)⁻¹ * (A - l' • 1)⁻¹) *ᵥ v)) / ΔL -
      v ⬝ᵥ ((A - l' • 1)⁻¹ *ᵥ v))) :
    ((A + t • vecMulVec v v) - l' • 1).PosDef ∧
      ((((A + t • vecMulVec v v) - l' • 1)⁻¹).trace ≤ ε_L) := by
  set ML := (A - l' • 1)⁻¹
  have hML_nn : 0 ≤ v ⬝ᵥ (ML *ᵥ v) := by
    simpa using hlo'.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hcond : 0 < 1 + t * (v ⬝ᵥ (ML *ᵥ v)) := by nlinarith
  have hsm := shermanMorrison_posDef_and_trace hlo' v (t := t) hcond
  have heq : (A + t • vecMulVec v v) - l' • 1 = (A - l' • 1) + t • vecMulVec v v := by abel
  refine ⟨heq ▸ hsm.1, ?_⟩
  rw [heq, hsm.2]
  have hfrac : ΔL ≤ t * (v ⬝ᵥ ((ML * ML) *ᵥ v)) / (1 + t * (v ⬝ᵥ (ML *ᵥ v))) := by
    rw [le_div_iff₀ hcond]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 1 + t * (v ⬝ᵥ (ML *ᵥ v)) ≤ t * ((v ⬝ᵥ ((ML * ML) *ᵥ v)) / ΔL)) hΔL_pos.le
    have hsimp : ΔL * (t * (v ⬝ᵥ ((ML * ML) *ᵥ v) / ΔL)) = t * (v ⬝ᵥ ((ML * ML) *ᵥ v)) := by
      field_simp [hΔL_pos.ne']
    linarith
  linarith

private structure BarrierInv (A : Matrix ι ι ℝ) (l u ε_U ε_L : ℝ) : Prop where
  lo : (A - l • 1).PosDef
  hi : (u • 1 - A).PosDef
  phiU : ((u • 1 - A)⁻¹).trace ≤ ε_U
  phiL : ((A - l • 1)⁻¹).trace ≤ ε_L

private theorem bss_shifted_barriers [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {l u ε_L δ_U δ_L : ℝ} (hδU : 0 < δ_U) (hδL : 0 < δ_L) (hεL_lt : ε_L < 1 / δ_L)
    (hlo : (A - l • 1).PosDef) (hhi : (u • 1 - A).PosDef)
    (hΦL : ((A - l • 1)⁻¹).trace ≤ ε_L) :
    let MU := ((u + δ_U) • 1 - A)⁻¹
    let ML := (A - (l + δ_L) • 1)⁻¹
    let ΔU := ((u • 1 - A)⁻¹).trace - MU.trace
    let ΔL := ML.trace - ((A - l • 1)⁻¹).trace
    ((u + δ_U) • 1 - A).PosDef ∧ (A - (l + δ_L) • 1).PosDef ∧
      0 < ΔU ∧ 0 < ΔL ∧
      δ_U * (MU * MU).trace ≤ ΔU ∧
      1 / δ_L + ΔL ≤ (ML * ML).trace / ΔL := by
  set lam : ι → ℝ := hA.eigenvalues
  have h_sub (x : ℝ) : A - x • (1 : Matrix ι ι ℝ) = cfc (fun t : ℝ => t - x) A := by
    have h := (hA.cfc_affine (-x) 1).symm
    rw [show (fun t : ℝ => -x + 1 * t) = fun t : ℝ => t - x from funext fun _ => by ring] at h
    simpa [sub_eq_add_neg, add_comm] using h
  have h_rsub (x : ℝ) : x • (1 : Matrix ι ι ℝ) - A = cfc (fun t : ℝ => x - t) A := by
    have h := (hA.cfc_affine x (-1)).symm
    rw [show (fun t : ℝ => x + -1 * t) = fun t : ℝ => x - t from funext fun _ => by ring] at h
    simpa [sub_eq_add_neg] using h
  have hlam_gt_l : ∀ k, l < lam k := fun k => sub_pos.1 (hA.posDef_cfc_iff.1 (h_sub l ▸ hlo) k)
  have hlam_lt_u : ∀ k, lam k < u := fun k => sub_pos.1 (hA.posDef_cfc_iff.1 (h_rsub u ▸ hhi) k)
  have hΦU_eq : ((u • (1 : Matrix ι ι ℝ) - A)⁻¹).trace = ∑ k : ι, (u - lam k)⁻¹ :=
    h_rsub u ▸ (trace_inv_and_sq_of_cfc hA (f := fun t => u - t) fun k =>
      sub_ne_zero.2 (hlam_lt_u k).ne').1
  have hΦL_eq : ((A - l • (1 : Matrix ι ι ℝ))⁻¹).trace = ∑ k : ι, (lam k - l)⁻¹ :=
    h_sub l ▸ (trace_inv_and_sq_of_cfc hA (f := fun t => t - l) fun k =>
      sub_ne_zero.2 (hlam_gt_l k).ne').1
  have hlam_gt_l' (k : ι) : l + δ_L < lam k := by
    have hterm := Finset.single_le_sum (f := fun j => (lam j - l)⁻¹)
      (fun j _ => inv_nonneg.2 (sub_pos.2 (hlam_gt_l j)).le) (mem_univ k)
    have hlt : (lam k - l)⁻¹ < 1 / δ_L := (hterm.trans (hΦL_eq ▸ hΦL)).trans_lt hεL_lt
    rw [one_div, inv_lt_inv₀ (sub_pos.2 (hlam_gt_l k)) hδL] at hlt
    linarith
  have hlam_lt_u' : ∀ k, lam k < u + δ_U := fun k => by linarith [hlam_lt_u k]
  obtain ⟨hMU_tr, hMU2_tr⟩ := trace_inv_and_sq_of_cfc hA (f := fun t => u + δ_U - t)
    fun k => sub_ne_zero.2 (hlam_lt_u' k).ne'
  obtain ⟨hML_tr, hML2_tr⟩ := trace_inv_and_sq_of_cfc hA (f := fun t => t - (l + δ_L))
    fun k => sub_ne_zero.2 (hlam_gt_l' k).ne'
  rw [← h_rsub (u + δ_U)] at hMU_tr hMU2_tr
  rw [← h_sub (l + δ_L)] at hML_tr hML2_tr
  refine ⟨h_rsub (u + δ_U) ▸ hA.posDef_cfc_iff.2 fun k => sub_pos.2 (hlam_lt_u' k),
    h_sub (l + δ_L) ▸ hA.posDef_cfc_iff.2 fun k => sub_pos.2 (hlam_gt_l' k),
    hΦU_eq.symm ▸ hMU_tr.symm ▸
      sum_inv_sub_pos (fun k => sub_pos.2 (hlam_lt_u k)) (fun k => by linarith),
    hML_tr.symm ▸ hΦL_eq.symm ▸
      sum_inv_sub_pos (fun k => sub_pos.2 (hlam_gt_l' k)) (fun k => by linarith),
    hΦU_eq.symm ▸ hMU_tr.symm ▸ hMU2_tr.symm ▸ bss_upper_barrier_drop hδU hlam_lt_u, ?_⟩
  rw [hML_tr, hΦL_eq, hML2_tr]
  exact bss_lower_barrier_bound hδL hlam_gt_l'
    (hΦL_eq ▸ (mul_le_mul_of_nonneg_left hΦL hδL.le).trans ((lt_div_iff₀' hδL).1 hεL_lt).le)

/-- **Single deterministic barrier step** ([BatsonSpielmanSrivastava2012]):
given `A` strictly between `l • 1` and `u • 1` with `Φ^u(A) ≤ ε_U`, `Φ_l(A) ≤ ε_L`, and
`1 / δ_U + ε_U ≤ 1 / δ_L - ε_L`, there exist `i : Fin m` and `t > 0` such that
`A + t • v_i v_iᵀ` stays strictly between `(l + δ_L) • 1` and `(u + δ_U) • 1` with
`Φ^{u + δ_U}(A + t • v_i v_iᵀ) ≤ ε_U` and `Φ_{l + δ_L}(A + t • v_i v_iᵀ) ≤ ε_L`. -/
private theorem bss_barrier_step [Nonempty ι] {m : ℕ} {v : Fin m → (ι → ℝ)}
    (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {l u ε_U ε_L δ_U δ_L : ℝ} (hεU : 0 < ε_U) (hδU : 0 < δ_U) (hδL : 0 < δ_L)
    (hslack : 1 / δ_U + ε_U ≤ 1 / δ_L - ε_L) (hInv : BarrierInv A l u ε_U ε_L) :
    ∃ (i : Fin m) (t : ℝ), 0 < t ∧
      BarrierInv (A + t • vecMulVec (v i) (v i)) (l + δ_L) (u + δ_U) ε_U ε_L := by
  have hεL_lt : ε_L < 1 / δ_L := by
    have : 0 < 1 / δ_U + ε_U := by positivity
    linarith
  set MU := ((u + δ_U) • 1 - A)⁻¹
  set ML := (A - (l + δ_L) • 1)⁻¹
  set ΔU : ℝ := ((u • 1 - A)⁻¹).trace - MU.trace
  set ΔL : ℝ := ML.trace - ((A - l • 1)⁻¹).trace
  obtain ⟨hhi', hlo', hrest⟩ :=
    bss_shifted_barriers hA hδU hδL hεL_lt hInv.lo hInv.hi hInv.phiL
  obtain ⟨hΔU_pos, hΔL_pos, hΔU_ge, hΔL_bound⟩ := hrest
  have hstrict :
      (∑ i : Fin m, ((v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i))) <
        ∑ i : Fin m, ((v i ⬝ᵥ ((ML * ML) *ᵥ v i)) / ΔL - v i ⬝ᵥ (ML *ᵥ v i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      sum_dotProduct_mulVec_of_isotropic hv]
    have h1 : (MU * MU).trace / ΔU ≤ 1 / δ_U := by
      rw [div_le_div_iff₀ hΔU_pos hδU, one_mul, mul_comm]
      exact hΔU_ge
    linarith [hInv.phiU, hInv.phiL]
  obtain ⟨i, hi_lt, hMU_pos, hMU2_pos⟩ := bss_barrier_step_pick_index hhi'.inv hstrict
  obtain ⟨ht_pos, hhi_new, hΦU_new⟩ :=
    bss_barrier_step_update_upper hhi' hInv.phiU (v i) rfl hΔU_pos hMU_pos hMU2_pos
  have hua_pos : 0 < (v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i) :=
    add_pos (div_pos hMU2_pos hΔU_pos) hMU_pos
  have hstep : 1 < ((v i ⬝ᵥ ((MU * MU) *ᵥ v i)) / ΔU + v i ⬝ᵥ (MU *ᵥ v i))⁻¹ *
      ((v i ⬝ᵥ ((ML * ML) *ᵥ v i)) / ΔL - v i ⬝ᵥ (ML *ᵥ v i)) := by
    rwa [← inv_mul_cancel₀ hua_pos.ne', mul_lt_mul_iff_right₀ (inv_pos.2 hua_pos)]
  obtain ⟨hlo_new, hΦL_new⟩ :=
    bss_barrier_step_update_lower hlo' hInv.phiL (v i) ht_pos rfl hΔL_pos hstep
  exact ⟨i, _, ht_pos, ⟨hlo_new, hhi_new, hΦU_new, hΦL_new⟩⟩

end SpectralPotential

section IsotropicMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem card_filter_mul_ne_zero_le {α : Type*} (t : Finset α) (s : α → ℝ) (c : ℝ) :
    #{i ∈ t | c * s i ≠ 0} ≤ #{i ∈ t | s i ≠ 0} :=
  Finset.card_le_card fun _ hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun h0 => hi.2 (by simp [h0])⟩

private theorem bss_barrier_iter [Nonempty ι] {m : ℕ} {v : Fin m → (ι → ℝ)}
    (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1)
    {ε_U ε_L δ_U δ_L : ℝ} (hεU : 0 < ε_U) (hεL : 0 < ε_L) (hδU : 0 < δ_U) (hδL : 0 < δ_L)
    (hslack : 1 / δ_U + ε_U ≤ 1 / δ_L - ε_L) (k : ℕ) :
    let l₀ := -((Fintype.card ι : ℝ) / ε_L)
    let u₀ := (Fintype.card ι : ℝ) / ε_U
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ k ∧
      BarrierInv (∑ i : Fin m, s i • vecMulVec (v i) (v i))
        (l₀ + k * δ_L) (u₀ + k * δ_U) ε_U ε_L := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set l₀ : ℝ := -(d / ε_L)
  set u₀ : ℝ := d / ε_U
  induction k with
  | zero =>
    have hl0_pos : 0 < -l₀ := by simp only [l₀, neg_neg]; positivity
    have hu0_pos : 0 < u₀ := by positivity
    have hlo0 : (∑ i : Fin m, (0 : Fin m → ℝ) i • vecMulVec (v i) (v i)) -
        (l₀ + ((0 : ℕ) : ℝ) * δ_L) • (1 : Matrix ι ι ℝ) = (-l₀) • 1 := by simp
    have hhi0 : (u₀ + ((0 : ℕ) : ℝ) * δ_U) • (1 : Matrix ι ι ℝ) -
        ∑ i : Fin m, (0 : Fin m → ℝ) i • vecMulVec (v i) (v i) = u₀ • 1 := by simp
    refine ⟨0, fun _ => le_rfl, by simp,
      ⟨hlo0 ▸ (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).smul hl0_pos,
       hhi0 ▸ (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).smul hu0_pos, ?_, ?_⟩⟩
    · rw [hhi0, trace_inv_smul_one hu0_pos.ne']
      exact (by simp only [u₀]; field_simp [hd_pos.ne', hεU.ne'] : u₀⁻¹ * d = ε_U).le
    · rw [hlo0, trace_inv_smul_one hl0_pos.ne']
      exact (by simp only [l₀, neg_neg]; field_simp [hd_pos.ne', hεL.ne'] : (-l₀)⁻¹ * d = ε_L).le
  | succ k ih =>
    obtain ⟨s, hs_nonneg, hs_card, hInv⟩ := ih
    set A : Matrix ι ι ℝ := ∑ i : Fin m, s i • vecMulVec (v i) (v i)
    obtain ⟨i₀, t, ht_pos, hInv'⟩ :=
      bss_barrier_step hv (isHermitian_sum_smul_vecMulVec s v) hεU hδU hδL hslack hInv
    let s' : Fin m → ℝ := Function.update s i₀ (s i₀ + t)
    have hA' : ∑ i : Fin m, s' i • vecMulVec (v i) (v i) = A + t • vecMulVec (v i₀) (v i₀) := by
      rw [Finset.sum_apply_update_of_mem (mem_univ i₀) (fun i c => c • vecMulVec (v i) (v i)),
        add_smul, add_right_comm,
        Finset.add_sum_erase Finset.univ (fun j => s j • vecMulVec (v j) (v j)) (mem_univ i₀)]
    have hs'_nonneg (i : Fin m) : 0 ≤ s' i := by
      by_cases hi : i = i₀
      · subst hi
        simp only [s', Function.update_self]
        linarith [hs_nonneg i]
      · simp [s', Function.update_of_ne hi, hs_nonneg i]
    have hs'_card : #{i : Fin m | s' i ≠ 0} ≤ k + 1 := by
      have hsub : (Finset.univ.filter fun i : Fin m => s' i ≠ 0) ⊆
          insert i₀ (Finset.univ.filter fun i : Fin m => s i ≠ 0) := fun i hi => by
        rw [Finset.mem_filter] at hi
        by_cases h : i = i₀
        · exact h ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (Finset.mem_filter.2 ⟨mem_univ _, by
            simpa [s', Function.update_of_ne h] using hi.2⟩)
      exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
        (Nat.add_le_add_right hs_card 1)
    have hl_succ : l₀ + ((k + 1 : ℕ) : ℝ) * δ_L = l₀ + (k : ℝ) * δ_L + δ_L := by push_cast; ring
    have hu_succ : u₀ + ((k + 1 : ℕ) : ℝ) * δ_U = u₀ + (k : ℝ) * δ_U + δ_U := by push_cast; ring
    exact ⟨s', hs'_nonneg, hs'_card, by rwa [hA', hl_succ, hu_succ]⟩

/-- **Batson–Spielman–Srivastava Twice-Ramanujan isotropic sparsification**
([BatsonSpielmanSrivastava2012]): given any finite family `v : Fin m → (ι → ℝ)` in isotropic
position `∑ i, vecMulVec (v i) (v i) = 1` in dimension `d = Fintype.card ι ≥ 1` and any integer
`T > d`, there exist nonnegative weights `s : Fin m → ℝ` supported on at most `T` vectors
satisfying `1 ⪯ ∑ i, s i • vecMulVec (v i) (v i) ⪯ ((√(T / d) + 1) / (√(T / d) - 1))² • 1`. -/
theorem batsonSpielmanSrivastava_isotropic {m : ℕ} (v : Fin m → (ι → ℝ))
    (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1) {T : ℕ} (hd : 0 < Fintype.card ι)
    (hT : Fintype.card ι < T) :
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ T ∧
      (∑ i : Fin m, s i • vecMulVec (v i) (v i) - 1).PosSemidef ∧
      ((((Real.sqrt ((T : ℝ) / Fintype.card ι) + 1) /
          (Real.sqrt ((T : ℝ) / Fintype.card ι) - 1)) ^ 2) • (1 : Matrix ι ι ℝ) -
        ∑ i : Fin m, s i • vecMulVec (v i) (v i)).PosSemidef := by
  have : Nonempty ι := Fintype.card_pos_iff.1 hd
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 hd
  have hc_gt : 1 < (T : ℝ) / d := (one_lt_div hd_pos).2 (Nat.cast_lt.2 hT)
  set r : ℝ := Real.sqrt ((T : ℝ) / d)
  have hr_gt : 1 < r := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hc_gt
  have hr_pos : 0 < r := by linarith
  have hr_sub_pos : 0 < r - 1 := sub_pos.2 hr_gt
  have hr_add_pos : 0 < r + 1 := by linarith
  set δ_L : ℝ := 1
  set δ_U : ℝ := (r + 1) / (r - 1)
  set ε_L : ℝ := 1 / r
  set ε_U : ℝ := (r - 1) / (r * (r + 1))
  have hslack : 1 / δ_U + ε_U ≤ 1 / δ_L - ε_L :=
    (show 1 / δ_U + ε_U = 1 / δ_L - ε_L by
      simp only [δ_U, ε_U, δ_L, ε_L]
      field_simp [hr_pos.ne', hr_sub_pos.ne', hr_add_pos.ne']).le
  obtain ⟨s, hs_nonneg, hs_card, hInv⟩ :=
    bss_barrier_iter hv (div_pos hr_sub_pos (mul_pos hr_pos hr_add_pos))
      (div_pos zero_lt_one hr_pos) (div_pos hr_add_pos hr_sub_pos) zero_lt_one hslack T
  set lT : ℝ := -(d / ε_L) + (T : ℝ) * δ_L
  set uT : ℝ := d / ε_U + (T : ℝ) * δ_U
  have hTd : (T : ℝ) = d * r ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    field_simp [hd_pos.ne']
  have hlT_eq : lT = d * r * (r - 1) := by
    simp only [lT, δ_L, ε_L, hTd]
    field_simp [hr_pos.ne']
    ring
  have hlT_pos : 0 < lT := by rw [hlT_eq]; positivity
  have huT_div_lT : uT / lT = ((r + 1) / (r - 1)) ^ 2 := by
    rw [hlT_eq]
    simp only [uT, δ_U, ε_U, hTd]
    field_simp [hd_pos.ne', hr_pos.ne', hr_sub_pos.ne', hr_add_pos.ne']
    ring
  have hsum_scale : ∑ i : Fin m, (lT⁻¹ * s i) • vecMulVec (v i) (v i) =
      lT⁻¹ • ∑ i : Fin m, s i • vecMulVec (v i) (v i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_smul lT⁻¹ _ _
  refine ⟨fun i => lT⁻¹ * s i, fun i => mul_nonneg (inv_nonneg.2 hlT_pos.le) (hs_nonneg i),
    (card_filter_mul_ne_zero_le Finset.univ s lT⁻¹).trans hs_card, ?_, ?_⟩
  · rw [show (∑ i : Fin m, (lT⁻¹ * s i) • vecMulVec (v i) (v i)) - 1 =
        lT⁻¹ • ((∑ i : Fin m, s i • vecMulVec (v i) (v i)) - lT • 1) by
      rw [hsum_scale, smul_sub, smul_smul, inv_mul_cancel₀ hlT_pos.ne', one_smul]]
    exact hInv.lo.posSemidef.smul (inv_nonneg.2 hlT_pos.le)
  · rw [show ((r + 1) / (r - 1)) ^ 2 • (1 : Matrix ι ι ℝ) -
        ∑ i : Fin m, (lT⁻¹ * s i) • vecMulVec (v i) (v i) =
        lT⁻¹ • (uT • (1 : Matrix ι ι ℝ) - ∑ i : Fin m, s i • vecMulVec (v i) (v i)) by
      rw [hsum_scale, smul_sub, smul_smul, ← div_eq_inv_mul, huT_div_lT]]
    exact hInv.hi.posSemidef.smul (inv_nonneg.2 hlT_pos.le)

/-- Antitonicity of the Twice-Ramanujan spectral factor `r ↦ ((r + 1) / (r - 1))²` on `(1, ∞)`. -/
private theorem twiceRamanujan_factor_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ((b + 1) / (b - 1)) ^ 2 ≤ ((a + 1) / (a - 1)) ^ 2 := by
  have ha1 : 0 < a - 1 := sub_pos.2 ha
  have hb1 : 0 < b - 1 := by linarith
  exact pow_le_pow_left₀ (div_nonneg (by linarith) hb1.le)
    ((div_le_div_iff₀ hb1 ha1).2 (by nlinarith)) 2

/-- Real-parameter (`d > 1`) Twice-Ramanujan isotropic sparsification, covering `|ι| = 0`. -/
private theorem batsonSpielmanSrivastava_isotropic_real {m : ℕ} (v : Fin m → (ι → ℝ))
    (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1) {d : ℝ} (hd : 1 < d) :
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ ⌈d * (Fintype.card ι : ℝ)⌉₊ ∧
      (∑ i : Fin m, s i • vecMulVec (v i) (v i) - 1).PosSemidef ∧
      ((((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2) • (1 : Matrix ι ι ℝ) -
        ∑ i : Fin m, s i • vecMulVec (v i) (v i)).PosSemidef := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk0 | hk
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk0
    have hEmpty (M : Matrix ι ι ℝ) : M.PosSemidef :=
      posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i => isEmptyElim i, fun _ => by simp⟩
    exact ⟨0, fun _ => le_rfl, by simp, hEmpty _, hEmpty _⟩
  · set T : ℕ := ⌈d * (Fintype.card ι : ℝ)⌉₊
    have hk_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hk
    have hT_ge : d * (Fintype.card ι : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    obtain ⟨s, hs_nonneg, hs_card, hlo, hhi⟩ :=
      batsonSpielmanSrivastava_isotropic v hv hk (Nat.cast_lt (α := ℝ).1 (by nlinarith))
    set κ : ℝ := ((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2
    set κ' : ℝ :=
      ((Real.sqrt ((T : ℝ) / Fintype.card ι) + 1) / (Real.sqrt ((T : ℝ) / Fintype.card ι) - 1)) ^ 2
    have hκ_le : κ' ≤ κ := twiceRamanujan_factor_antitone
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hd)
      (Real.sqrt_le_sqrt ((le_div_iff₀ hk_pos).2 hT_ge))
    refine ⟨s, hs_nonneg, hs_card, hlo, ?_⟩
    rw [show κ • (1 : Matrix ι ι ℝ) - ∑ i : Fin m, s i • vecMulVec (v i) (v i) =
        (κ' • (1 : Matrix ι ι ℝ) - ∑ i : Fin m, s i • vecMulVec (v i) (v i)) +
          (κ - κ') • (1 : Matrix ι ι ℝ) by rw [sub_smul, add_comm, sub_add_sub_cancel]]
    exact hhi.add ((Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef).smul (by linarith))

/-- Centering a Twice-Ramanujan spectral approximation at `d = 4 / ε²` yields a `(1 ± ε)`
spectral approximation via the scalar rescaling `α = 2 / (1 + κ)`. -/
private theorem rescale_eps_sum {α V : Type*} (t : Finset α)
    (wt : α → ℝ) (A : α → Matrix V V ℝ) {L : Matrix V V ℝ} (hL : L.PosSemidef)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlo : (∑ i ∈ t, wt i • A i - L).PosSemidef)
    (hhi : ((((Real.sqrt (4 / ε ^ 2) + 1) / (Real.sqrt (4 / ε ^ 2) - 1)) ^ 2) • L -
      ∑ i ∈ t, wt i • A i).PosSemidef) :
    ∃ c : ℝ, 0 < c ∧
      (∑ i ∈ t, (c * wt i) • A i - (1 - ε) • L).PosSemidef ∧
      ((1 + ε) • L - ∑ i ∈ t, (c * wt i) • A i).PosSemidef := by
  rw [show Real.sqrt (4 / ε ^ 2) = 2 / ε by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq hε0.le]] at hhi
  set S : Matrix V V ℝ := ∑ i ∈ t, wt i • A i
  set κ : ℝ := ((2 / ε + 1) / (2 / ε - 1)) ^ 2
  have h2eps : 1 < 2 / ε := (one_lt_div hε0).2 (by linarith)
  have hκ_pos : 0 < κ := sq_pos_of_pos (div_pos (by linarith) (by linarith))
  set c : ℝ := 2 / (1 + κ)
  have hc_pos : 0 < c := div_pos two_pos (by linarith)
  have h2sub : 2 - ε ≠ 0 := by linarith
  have h4eps : 4 + ε ^ 2 ≠ 0 := by positivity
  have hκ_eq : κ = ((2 + ε) / (2 - ε)) ^ 2 := by
    simp only [κ]
    congr 1
    field_simp [hε0.ne', h2sub, (by linarith : 2 / ε - 1 ≠ 0)]
  have h1κ : 1 + ((2 + ε) / (2 - ε)) ^ 2 ≠ 0 := by positivity
  have hc_eq : c = 1 - 4 * ε / (4 + ε ^ 2) := by
    simp only [c, hκ_eq]
    field_simp [h2sub, h4eps, h1κ]
    ring
  have hcκ_eq : c * κ = 1 + 4 * ε / (4 + ε ^ 2) := by
    simp only [c, hκ_eq]
    field_simp [h2sub, h4eps, h1κ]
    ring
  have hbound : 4 * ε / (4 + ε ^ 2) ≤ ε :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg ε])
  have hsum_c : ∑ i ∈ t, (c * wt i) • A i = c • S := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul c (wt i) _
  refine ⟨c, hc_pos, ?_, ?_⟩
  · rw [hsum_c, show c • S - (1 - ε) • L = c • (S - L) + (c - (1 - ε)) • L by
      rw [smul_sub, sub_smul c (1 - ε) L]
      abel]
    exact (hlo.smul hc_pos.le).add (hL.smul (by linarith))
  · rw [hsum_c, show (1 + ε) • L - c • S = c • (κ • L - S) + ((1 + ε) - c * κ) • L by
      rw [smul_sub, smul_smul, sub_smul (1 + ε) (c * κ) L]
      abel]
    exact (hhi.smul hc_pos.le).add (hL.smul (by linarith))

/-- **`(1 ± ε)` isotropic spectral sparsification** (corollary of
[BatsonSpielmanSrivastava2012]): for any finite family `v : Fin m → (ι → ℝ)` with
`∑ i, vecMulVec (v i) (v i) = 1` and any `ε ∈ (0, 1)`, there exist nonnegative weights supported on
at most `⌈4 * |ι| / ε²⌉₊` vectors with
`(1 - ε) • 1 ⪯ ∑ i, s i • vecMulVec (v i) (v i) ⪯ (1 + ε) • 1`. -/
theorem batsonSpielmanSrivastava_isotropic_eps {m : ℕ} (v : Fin m → (ι → ℝ))
    (hv : ∑ i : Fin m, vecMulVec (v i) (v i) = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ ⌈4 * (Fintype.card ι : ℝ) / ε ^ 2⌉₊ ∧
      (∑ i : Fin m, s i • vecMulVec (v i) (v i) - (1 - ε) • 1).PosSemidef ∧
      ((1 + ε) • (1 : Matrix ι ι ℝ) - ∑ i : Fin m, s i • vecMulVec (v i) (v i)).PosSemidef := by
  have hd : 1 < 4 / ε ^ 2 := by rw [one_lt_div (sq_pos_of_pos hε0)]; nlinarith
  obtain ⟨s, hs_nonneg, hs_card, hlo, hhi⟩ := batsonSpielmanSrivastava_isotropic_real v hv hd
  obtain ⟨c, hc_pos, hlo', hhi'⟩ :=
    rescale_eps_sum Finset.univ s (fun i => vecMulVec (v i) (v i))
      (Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef) hε0 hε1 hlo hhi
  have hceil : ⌈4 / ε ^ 2 * (Fintype.card ι : ℝ)⌉₊ = ⌈4 * (Fintype.card ι : ℝ) / ε ^ 2⌉₊ := by
    congr 1; ring
  exact ⟨fun i => c * s i, fun i => mul_nonneg hc_pos.le (hs_nonneg i),
    (card_filter_mul_ne_zero_le Finset.univ s c).trans (hceil ▸ hs_card), hlo', hhi'⟩

end IsotropicMain

section GeneralPSDAndLaplacian

variable {V : Type*} [Fintype V]

private theorem sum_filter_eq_sum_subtype (p : V → Prop) [DecidablePred p]
    (f : V → ℝ) (hf0 : ∀ k, ¬ p k → f k = 0) :
    ∑ k : V, f k = ∑ k : {k : V // p k}, f k.val := by
  rw [(Finset.sum_subset (Finset.filter_subset p Finset.univ) fun k _ hk =>
    hf0 k (by simpa [mem_filter] using hk)).symm]
  exact (Finset.sum_bij (fun (k : {k : V // p k}) _ => k.val)
    (fun k _ => mem_filter.2 ⟨mem_univ _, k.property⟩) (fun _ _ _ _ h => Subtype.ext h)
    (fun k hk => ⟨⟨k, (mem_filter.1 hk).2⟩, mem_univ _, rfl⟩) fun _ _ => rfl).symm

private theorem eigenbasis_sum_vecMulVec [DecidableEq V] {m : ℕ} (b : Fin m → (V → ℝ)) :
    let L : Matrix V V ℝ := ∑ i : Fin m, vecMulVec (b i) (b i)
    have hL_psd : L.PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (b i)
    let U := hL_psd.1.eigenvectorUnitary
    let lam := hL_psd.1.eigenvalues
    let c : Fin m → (V → ℝ) := fun i => star (U : Matrix V V ℝ) *ᵥ b i
    star (U : Matrix V V ℝ) * L * (U : Matrix V V ℝ) = diagonal lam ∧
      (∑ i : Fin m, vecMulVec (c i) (c i) = diagonal lam) ∧
      ∀ (i : Fin m) (k : V), lam k = 0 → c i k = 0 := by
  intro L hL_psd U lam c
  have hU_star_mul : star (U : Matrix V V ℝ) * (U : Matrix V V ℝ) = 1 := by simp
  have hspec : L = (U : Matrix V V ℝ) * diagonal lam * star (U : Matrix V V ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hL_psd.1.spectral_theorem
  have hdiag : star (U : Matrix V V ℝ) * L * (U : Matrix V V ℝ) = diagonal lam := by
    rw [hspec]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star (U : Matrix V V ℝ)) (U : Matrix V V ℝ),
      hU_star_mul, one_mul, mul_one]
  have hsum_c : ∑ i : Fin m, vecMulVec (c i) (c i) = diagonal lam := by
    have hterm (i : Fin m) :
        vecMulVec (c i) (c i) =
          star (U : Matrix V V ℝ) * vecMulVec (b i) (b i) * (U : Matrix V V ℝ) := by
      ext k₁ k₂
      rw [vecMulVec_apply, mul_comm]
      sum_ring [c, vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Matrix.star_apply,
        star_trivial]
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
    exact hdiag
  refine ⟨hdiag, hsum_c, fun i k hk => ?_⟩
  have hdiag_k := congrFun (congrFun hsum_c k) k
  simp only [Matrix.sum_apply, vecMulVec_apply, diagonal_apply_eq, hk] at hdiag_k
  exact mul_self_eq_zero.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (c j k)).1 hdiag_k i (mem_univ i)

omit [Fintype V] in
private theorem isotropic_of_eigenbasis_vecs [DecidableEq V] {m : ℕ}
    {lam : V → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) {c : Fin m → (V → ℝ)}
    (hsum_c : ∑ i : Fin m, vecMulVec (c i) (c i) = diagonal lam) :
    let v : Fin m → ({k : V // lam k ≠ 0} → ℝ) :=
      fun i k => (Real.sqrt (lam k.val))⁻¹ * c i k.val
    ∑ i : Fin m, vecMulVec (v i) (v i) = 1 := by
  intro v
  ext k₁ k₂
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply]
  have hpull :
      (∑ i : Fin m, (Real.sqrt (lam k₁.val))⁻¹ * c i k₁.val *
        ((Real.sqrt (lam k₂.val))⁻¹ * c i k₂.val)) =
        (Real.sqrt (lam k₁.val))⁻¹ * (Real.sqrt (lam k₂.val))⁻¹ *
          ∑ i : Fin m, c i k₁.val * c i k₂.val := by sum_ring
  have hentry := congrFun (congrFun hsum_c k₁.val) k₂.val
  simp only [Matrix.sum_apply, vecMulVec_apply, diagonal_apply] at hentry
  rw [hpull, hentry]
  by_cases h : k₁ = k₂
  · subst h
    have hpos : 0 < lam k₁.val := lt_of_le_of_ne (hlam_nn k₁.val) (Ne.symm k₁.property)
    simp only [ite_true]
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [h, Subtype.coe_ne_coe.2 h]

private theorem quad_form_pullback_eigenbasis [DecidableEq V] {m : ℕ}
    {L : Matrix V V ℝ} (U : unitaryGroup V ℝ) {lam : V → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hdiag : star (U : Matrix V V ℝ) * L * (U : Matrix V V ℝ) =
      diagonal lam)
    (b : Fin m → (V → ℝ))
    (hc_zero : ∀ (i : Fin m) (k : V), lam k = 0 → (star (U : Matrix V V ℝ) *ᵥ b i) k = 0)
    (x : V → ℝ) :
    let I := {k : V // lam k ≠ 0}
    let v : Fin m → (I → ℝ) :=
      fun i k => (Real.sqrt (lam k.val))⁻¹ * (star (U : Matrix V V ℝ) *ᵥ b i) k.val
    let y : I → ℝ := fun k => Real.sqrt (lam k.val) * (star (U : Matrix V V ℝ) *ᵥ x) k.val
    x ⬝ᵥ (L *ᵥ x) = y ⬝ᵥ y ∧ ∀ i : Fin m, b i ⬝ᵥ x = v i ⬝ᵥ y := by
  classical
  intro I v y
  have hU_star_mul : star (U : Matrix V V ℝ) * (U : Matrix V V ℝ) = 1 := by simp
  have hU_mul_star : (U : Matrix V V ℝ) * star (U : Matrix V V ℝ) = 1 := by simp
  set z : V → ℝ := star (U : Matrix V V ℝ) *ᵥ x
  have hUz (w : V → ℝ) : (U : Matrix V V ℝ) *ᵥ (star (U : Matrix V V ℝ) *ᵥ w) = w := by
    rw [mulVec_mulVec, hU_mul_star, one_mulVec]
  have hdotU (w₁ w₂ : V → ℝ) :
      ((U : Matrix V V ℝ) *ᵥ w₁) ⬝ᵥ ((U : Matrix V V ℝ) *ᵥ w₂) = w₁ ⬝ᵥ w₂ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, mulVec_mulVec, hU_star_mul, one_mulVec]
  constructor
  · calc x ⬝ᵥ (L *ᵥ x)
        = ((U : Matrix V V ℝ) *ᵥ z) ⬝ᵥ ((U : Matrix V V ℝ) *ᵥ
            ((star (U : Matrix V V ℝ) * L * (U : Matrix V V ℝ)) *ᵥ z)) := by
          rw [show (U : Matrix V V ℝ) *ᵥ z = x from hUz x, mulVec_mulVec, Matrix.mul_assoc,
            ← Matrix.mul_assoc (U : Matrix V V ℝ) (star (U : Matrix V V ℝ)), hU_mul_star, one_mul,
            ← mulVec_mulVec, hUz x]
      _ = ∑ k : V, lam k * (z k) ^ 2 := by
          rw [hdotU, hdiag, dotProduct]
          exact Finset.sum_congr rfl fun k _ => by simp [mulVec_diagonal]; ring
      _ = ∑ k : I, lam k.val * (z k.val) ^ 2 :=
          sum_filter_eq_sum_subtype (fun k => lam k ≠ 0) _ fun k hk => by simp [not_not.1 hk]
      _ = y ⬝ᵥ y := Finset.sum_congr rfl fun k _ => by
          simp only [y, z]
          conv_lhs => rw [← Real.mul_self_sqrt (hlam_nn k.val)]
          ring
  · intro i
    set c_i : V → ℝ := star (U : Matrix V V ℝ) *ᵥ b i
    calc b i ⬝ᵥ x
        = ∑ k : V, c_i k * z k := by rw [← dotProduct, ← hdotU c_i z, hUz (b i), hUz x]
      _ = ∑ k : I, c_i k.val * z k.val :=
          sum_filter_eq_sum_subtype (fun k => lam k ≠ 0) _ fun k hk => by
            rw [show c_i k = 0 from hc_zero i k (not_not.1 hk), zero_mul]
      _ = v i ⬝ᵥ y := Finset.sum_congr rfl fun k _ => by
          have hsq : Real.sqrt (lam k.val) ≠ 0 :=
            (Real.sqrt_pos.2 (lt_of_le_of_ne (hlam_nn k.val) (Ne.symm k.property))).ne'
          simp only [v, y, z, c_i]
          field_simp [hsq]

private theorem posSemidef_pullback_rankOne {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {b : Fin m → (V → ℝ)} {v : Fin m → (I → ℝ)}
    (s : Fin m → ℝ)
    (hquad : ∀ x : V → ℝ, ∃ y : I → ℝ, x ⬝ᵥ (L *ᵥ x) = y ⬝ᵥ y ∧ ∀ i : Fin m, b i ⬝ᵥ x = v i ⬝ᵥ y)
    {α β : ℝ}
    (hI : (α • (∑ i : Fin m, s i • vecMulVec (v i) (v i)) + β • (1 : Matrix I I ℝ)).PosSemidef) :
    (α • (∑ i : Fin m, s i • vecMulVec (b i) (b i)) + β • L).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨((isHermitian_sum_smul_vecMulVec s b).smul (IsSelfAdjoint.all α)).add
    (hL.smul (IsSelfAdjoint.all β)), fun x => ?_⟩
  obtain ⟨y, hL_q, hb_q⟩ := hquad x
  have hy := hI.dotProduct_mulVec_nonneg y
  simp only [star_trivial, add_mulVec, sum_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec] at hy ⊢
  simpa only [hL_q, hb_q] using hy

omit [Fintype V] in
/-- **General Twice-Ramanujan spectral sparsification for finite PSD rank-1 sums**:
for any finite family `b : Fin m → (V → ℝ)` with `L = ∑ i, vecMulVec (b i) (b i)` and any
real `d > 1`, there exist nonnegative weights `s : Fin m → ℝ` supported on at most
`⌈d * L.rank⌉₊` indices such that
`L ⪯ ∑ i, s i • vecMulVec (b i) (b i) ⪯ ((√d + 1) / (√d - 1))² • L`. -/
theorem batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan [Finite V] {m : ℕ}
    (b : Fin m → (V → ℝ)) {d : ℝ} (hd : 1 < d) :
    let L : Matrix V V ℝ := ∑ i : Fin m, vecMulVec (b i) (b i)
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ ⌈d * (L.rank : ℝ)⌉₊ ∧
      (∑ i : Fin m, s i • vecMulVec (b i) (b i) - L).PosSemidef ∧
      ((((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2) • L -
        ∑ i : Fin m, s i • vecMulVec (b i) (b i)).PosSemidef := by
  classical
  have := Fintype.ofFinite V
  intro L
  have hL_psd : L.PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (b i)
  set U := hL_psd.1.eigenvectorUnitary
  set lam : V → ℝ := hL_psd.1.eigenvalues
  obtain ⟨hdiag, hsum_c, hc_zero⟩ := eigenbasis_sum_vecMulVec b
  let I := {k : V // lam k ≠ 0}
  let v : Fin m → (I → ℝ) :=
    fun i k => (Real.sqrt (lam k.val))⁻¹ * (star (U : Matrix V V ℝ) *ᵥ b i) k.val
  obtain ⟨s, hs_nonneg, hs_card, hlo_v, hhi_v⟩ := batsonSpielmanSrivastava_isotropic_real v
    (isotropic_of_eigenbasis_vecs (fun k => hL_psd.eigenvalues_nonneg k) hsum_c) hd
  rw [hL_psd.1.rank_eq_card_non_zero_eigs.symm] at hs_card
  have hquad (x : V → ℝ) :=
    quad_form_pullback_eigenbasis U (fun k => hL_psd.eigenvalues_nonneg k) hdiag b hc_zero x
  refine ⟨s, hs_nonneg, hs_card, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← one_smul ℝ (∑ i : Fin m, s i • vecMulVec (b i) (b i)),
      ← neg_one_smul ℝ L]
    exact posSemidef_pullback_rankOne hL_psd.1 s (fun x => ⟨_, hquad x⟩) (α := 1) (β := -1) <| by
      rwa [one_smul, neg_one_smul, ← sub_eq_add_neg]
  · set κ : ℝ := ((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2
    rw [sub_eq_add_neg, add_comm, ← neg_one_smul ℝ (∑ i : Fin m, s i • vecMulVec (b i) (b i))]
    exact posSemidef_pullback_rankOne hL_psd.1 s (fun x => ⟨_, hquad x⟩) (α := -1) (β := κ) <| by
      rwa [neg_one_smul, add_comm, ← sub_eq_add_neg]

omit [Fintype V] in
/-- **General `(1 ± ε)` spectral sparsification for finite PSD rank-1 sums** (corollary of
`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan` at `d = 4 / ε²`):
for any finite family `b : Fin m → (V → ℝ)` with `L = ∑ i, vecMulVec (b i) (b i)` and any
`ε ∈ (0, 1)`, there exist nonnegative weights `s : Fin m → ℝ` supported on at most
`⌈4 * L.rank / ε²⌉₊` indices such that
`(1 - ε) • L ⪯ ∑ i, s i • vecMulVec (b i) (b i) ⪯ (1 + ε) • L`. -/
theorem batsonSpielmanSrivastava_posSemidef_sum [Finite V] {m : ℕ} (b : Fin m → (V → ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let L : Matrix V V ℝ := ∑ i : Fin m, vecMulVec (b i) (b i)
    ∃ s : Fin m → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin m | s i ≠ 0} ≤ ⌈4 * (L.rank : ℝ) / ε ^ 2⌉₊ ∧
      (∑ i : Fin m, s i • vecMulVec (b i) (b i) - (1 - ε) • L).PosSemidef ∧
      ((1 + ε) • L - ∑ i : Fin m, s i • vecMulVec (b i) (b i)).PosSemidef := by
  intro L
  have hL_psd : L.PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (b i)
  have hd : 1 < 4 / ε ^ 2 := by rw [one_lt_div (sq_pos_of_pos hε0)]; nlinarith
  obtain ⟨s, hs_nonneg, hs_card, hlo, hhi⟩ :=
    batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan b hd
  obtain ⟨c, hc_pos, hlo', hhi'⟩ :=
    rescale_eps_sum Finset.univ s (fun i => vecMulVec (b i) (b i)) hL_psd hε0 hε1 hlo hhi
  have hceil : ⌈4 / ε ^ 2 * (L.rank : ℝ)⌉₊ = ⌈4 * (L.rank : ℝ) / ε ^ 2⌉₊ := by
    congr 1; ring
  exact ⟨fun i => c * s i, fun i => mul_nonneg hc_pos.le (hs_nonneg i),
    (card_filter_mul_ne_zero_le Finset.univ s c).trans (hceil ▸ hs_card), hlo', hhi'⟩

omit [Fintype V] in
/-- The elementary rank-1 Laplacian `(e_u - e_v)(e_u - e_v)ᵀ` of an undirected edge `e : Sym2 V`.
This is invariant under swapping `u` and `v` since `(-(e_u - e_v))(-(e_u - e_v))ᵀ =
(e_u - e_v)(e_u - e_v)ᵀ`. -/
def edgeLaplacian [DecidableEq V] (e : Sym2 V) : Matrix V V ℝ :=
  Sym2.lift ⟨fun u v =>
    vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1) (Pi.single u 1 - Pi.single v 1),
    fun u v => by
      ext i j
      simp only [vecMulVec_apply, Pi.sub_apply]
      ring⟩ e

omit [Fintype V] in
/-- Evaluation of `Cslib.ForMathlib.Matrix.edgeLaplacian` on an edge `s(u, v)`. -/
@[simp] theorem edgeLaplacian_mk [DecidableEq V] (u v : V) :
    edgeLaplacian s(u, v) =
      vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1) (Pi.single u 1 - Pi.single v 1) := by
  rfl

private theorem edgeLaplacian_mulVec_one [DecidableEq V] (e : Sym2 V) :
    edgeLaplacian e *ᵥ 1 = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeLaplacian_mk, Matrix.vecMulVec_mulVec]
    simp [dotProduct, Pi.single_apply]

/-- Every matrix `M` annihilating the all-ones vector has `M.rank ≤ |V| - 1`. -/
private theorem rank_le_card_sub_one_of_mulVec_one_eq_zero {M : Matrix V V ℝ}
    (h1 : M *ᵥ 1 = 0) : M.rank ≤ Fintype.card V - 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    simp [show M = 0 from Matrix.ext fun i => isEmptyElim i]
  · obtain ⟨v₀⟩ := Fintype.card_pos_iff.1 hpos
    have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
      have : Nontrivial (LinearMap.ker M.mulVecLin) :=
        ⟨⟨⟨1, h1⟩, ⟨0, Submodule.zero_mem _⟩, fun h => by
          simpa using congrFun (congrArg Subtype.val h) v₀⟩⟩
      exact Module.finrank_pos
    have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at hnull
    omega

omit [Fintype V] in
private theorem edgeLaplacian_posSemidef [DecidableEq V] (e : Sym2 V) :
    (edgeLaplacian e).PosSemidef := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeLaplacian_mk]
    simpa using posSemidef_vecMulVec_self_star (Pi.single u (1 : ℝ) - Pi.single v 1 : V → ℝ)

private theorem sum_edgeFinset_equivFin (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → Matrix V V ℝ) :
    ∑ i : Fin G.edgeFinset.card, f (G.edgeFinset.equivFin.symm i).val =
      ∑ e ∈ G.edgeFinset, f e :=
  Finset.sum_bij (fun i _ => (G.edgeFinset.equivFin.symm i).val)
    (fun i _ => (G.edgeFinset.equivFin.symm i).property)
    (fun _ _ _ _ h => G.edgeFinset.equivFin.symm.injective (Subtype.ext h))
    (fun e he => ⟨G.edgeFinset.equivFin ⟨e, he⟩, mem_univ _, by simp⟩)
    (fun _ _ => rfl)

private theorem weightedLaplacian_edgeVec_rankOne [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wt : Sym2 V → ℝ) (hwt : ∀ e ∈ G.edgeFinset, 0 ≤ wt e) :
    let eEquiv := G.edgeFinset.equivFin
    let edgeVec (e : Sym2 V) : V → ℝ :=
      Pi.single (Quot.out e).1 (1 : ℝ) - Pi.single (Quot.out e).2 1
    let b : Fin G.edgeFinset.card → (V → ℝ) := fun i =>
      Real.sqrt (wt (eEquiv.symm i).val) • edgeVec (eEquiv.symm i).val
    (∀ i, vecMulVec (b i) (b i) = wt (eEquiv.symm i).val • edgeLaplacian (eEquiv.symm i).val) ∧
      ∑ i, vecMulVec (b i) (b i) = ∑ e ∈ G.edgeFinset, wt e • edgeLaplacian e := by
  intro eEquiv edgeVec b
  have hedgeVec_eq (e : Sym2 V) : vecMulVec (edgeVec e) (edgeVec e) = edgeLaplacian e := by
    conv_rhs => rw [← Quot.out_eq e, edgeLaplacian_mk]
  have hterm (i : Fin G.edgeFinset.card) :
      vecMulVec (b i) (b i) = wt (eEquiv.symm i).val • edgeLaplacian (eEquiv.symm i).val := by
    rw [← hedgeVec_eq]
    ext u v
    simp only [b, vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show Real.sqrt (wt (eEquiv.symm i).val) * edgeVec (eEquiv.symm i).val u *
        (Real.sqrt (wt (eEquiv.symm i).val) * edgeVec (eEquiv.symm i).val v) =
        (Real.sqrt (wt (eEquiv.symm i).val) * Real.sqrt (wt (eEquiv.symm i).val)) *
          (edgeVec (eEquiv.symm i).val u * edgeVec (eEquiv.symm i).val v) by ring,
      Real.mul_self_sqrt (hwt _ (eEquiv.symm i).property)]
  refine ⟨hterm, ?_⟩
  simp_rw [hterm]
  exact sum_edgeFinset_equivFin G fun e => wt e • edgeLaplacian e

private theorem weightedLaplacian_card_support_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wt : Sym2 V → ℝ) (s : Fin G.edgeFinset.card → ℝ) :
    let w : Sym2 V → ℝ := fun e =>
      if he : e ∈ G.edgeFinset then s (G.edgeFinset.equivFin ⟨e, he⟩) * wt e else 0
    #{e ∈ G.edgeFinset | w e ≠ 0} ≤ #{i : Fin G.edgeFinset.card | s i ≠ 0} := by
  intro w
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · simp [hemp]
  · refine Finset.card_le_card_of_injOn
      (fun e => if he : e ∈ G.edgeFinset then G.edgeFinset.equivFin ⟨e, he⟩
        else G.edgeFinset.equivFin ⟨e₀, he₀⟩) ?_ ?_
    · intro e he
      obtain ⟨heG, hwne⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      simp only [dite_eq_left heG, Finset.mem_coe, Finset.mem_filter, mem_univ, true_and]
      exact fun hs0 => hwne (by simp [w, hs0])
    · intro e₁ he₁ e₂ he₂ heq
      have he₁G := (Finset.mem_filter.1 (Finset.mem_coe.1 he₁)).1
      have he₂G := (Finset.mem_filter.1 (Finset.mem_coe.1 he₂)).1
      simp only [dite_eq_left he₁G, dite_eq_left he₂G] at heq
      exact congrArg Subtype.val (G.edgeFinset.equivFin.injective heq)

/-- **Deterministic Twice-Ramanujan weighted graph Laplacian spectral sparsifier**
([BatsonSpielmanSrivastava2012]): for any finite graph `G` with nonnegative edge weights
`wt : Sym2 V → ℝ` and any real `d > 1`, there exist nonnegative weights `w : Sym2 V → ℝ`
supported on at most `⌈d * (|V| - 1)⌉₊` edges of `G` such that
`L_G ⪯ ∑_{e ∈ E} w e • edgeLaplacian e ⪯ ((√d + 1) / (√d - 1))² • L_G`, where
`L_G = ∑_{e ∈ E} wt e • edgeLaplacian e = (weightedAdjMatrix G wt).laplacian`. -/
theorem batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wt : Sym2 V → ℝ)
    (hwt : ∀ e ∈ G.edgeFinset, 0 ≤ wt e) {d : ℝ} (hd : 1 < d) :
    let L : Matrix V V ℝ := ∑ e ∈ G.edgeFinset, wt e • edgeLaplacian e
    ∃ w : Sym2 V → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ ⌈d * ((Fintype.card V - 1 : ℕ) : ℝ)⌉₊ ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - L).PosSemidef ∧
      ((((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2) • L -
        ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  intro L
  let eEquiv := G.edgeFinset.equivFin
  let edgeVec (e : Sym2 V) : V → ℝ :=
    Pi.single (Quot.out e).1 (1 : ℝ) - Pi.single (Quot.out e).2 1
  let b : Fin G.edgeFinset.card → (V → ℝ) := fun i =>
    Real.sqrt (wt (eEquiv.symm i).val) • edgeVec (eEquiv.symm i).val
  obtain ⟨hterm, hsum_b⟩ := weightedLaplacian_edgeVec_rankOne G wt hwt
  obtain ⟨s, hs_nonneg, hs_card, hlo, hhi⟩ :=
    batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan b hd
  rw [hsum_b] at hs_card hlo hhi
  have hrank : L.rank ≤ Fintype.card V - 1 :=
    rank_le_card_sub_one_of_mulVec_one_eq_zero <| by
      simp only [L, sum_mulVec, smul_mulVec, edgeLaplacian_mulVec_one, smul_zero,
        Finset.sum_const_zero]
  have hceil : ⌈d * (L.rank : ℝ)⌉₊ ≤ ⌈d * ((Fintype.card V - 1 : ℕ) : ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hrank) (by linarith))
  let w : Sym2 V → ℝ := fun e =>
    if he : e ∈ G.edgeFinset then s (eEquiv ⟨e, he⟩) * wt e else 0
  have hsum_w :
      ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e = ∑ i, s i • vecMulVec (b i) (b i) := by
    rw [← sum_edgeFinset_equivFin G fun e => w e • edgeLaplacian e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i, smul_smul]
    dsimp only [w, eEquiv]
    rw [dite_eq_left (G.edgeFinset.equivFin.symm i).property, Equiv.apply_symm_apply]
  refine ⟨w, fun e => ?_, fun e he => by simp only [w, dite_eq_right he],
    (weightedLaplacian_card_support_le G wt s).trans (hs_card.trans hceil),
    by rwa [hsum_w], by rwa [hsum_w]⟩
  simp only [w]
  split_ifs with he
  · exact mul_nonneg (hs_nonneg _) (hwt e he)
  · exact le_rfl

/-- **Deterministic `(1 ± ε)` weighted graph Laplacian spectral sparsifier** (corollary of
`Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan` /
[BatsonSpielmanSrivastava2012] at `d = 4 / ε²`): for any finite graph `G` with nonnegative edge
weights `wt : Sym2 V → ℝ` and any `ε ∈ (0, 1)`, there exist nonnegative weights `w : Sym2 V → ℝ`
supported on at most `⌈4 * (|V| - 1) / ε²⌉₊` edges of `G` such that
`(1 - ε) • L_G ⪯ ∑_{e ∈ E} w e • edgeLaplacian e ⪯ (1 + ε) • L_G`. -/
theorem batsonSpielmanSrivastava_weightedLaplacian [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wt : Sym2 V → ℝ) (hwt : ∀ e ∈ G.edgeFinset, 0 ≤ wt e)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let L : Matrix V V ℝ := ∑ e ∈ G.edgeFinset, wt e • edgeLaplacian e
    ∃ w : Sym2 V → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ ⌈4 * ((Fintype.card V - 1 : ℕ) : ℝ) / ε ^ 2⌉₊ ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - (1 - ε) • L).PosSemidef ∧
      ((1 + ε) • L - ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  intro L
  have hL_psd : L.PosSemidef :=
    Matrix.posSemidef_sum _ fun e he => (edgeLaplacian_posSemidef e).smul (hwt e he)
  have hd : 1 < 4 / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε0)).2 (by nlinarith)
  obtain ⟨w, hw_nonneg, hw_out, hrest⟩ :=
    batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan G wt hwt hd
  obtain ⟨hw_card, hlo, hhi⟩ := hrest
  obtain ⟨c, hc_pos, hlo', hhi'⟩ :=
    rescale_eps_sum G.edgeFinset w edgeLaplacian hL_psd hε0 hε1 hlo hhi
  have hceil : ⌈4 / ε ^ 2 * ((Fintype.card V - 1 : ℕ) : ℝ)⌉₊ =
      ⌈4 * ((Fintype.card V - 1 : ℕ) : ℝ) / ε ^ 2⌉₊ := congrArg Nat.ceil (by ring)
  exact ⟨fun e => c * w e, fun e => mul_nonneg hc_pos.le (hw_nonneg e),
    fun e he => by simp [hw_out e he],
    (card_filter_mul_ne_zero_le G.edgeFinset w c).trans (hceil ▸ hw_card), hlo', hhi'⟩

/-- The weighted sum of elementary edge Laplacians equals the Laplacian of the weighted adjacency
matrix `Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w`, bridging
`Cslib.ForMathlib.Matrix.edgeLaplacian` to
`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_map_mul_diagonal_mul_transpose`. -/
theorem sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e = (weightedAdjMatrix G w).laplacian := by
  rw [← orientedIncMatrix_map_mul_diagonal_mul_transpose w]
  ext u v
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, map_apply, transpose_apply]
  have hcast (x : V) (e : G.edgeSet) :
      (Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G x e : ℝ) =
        ((Pi.single (e : Sym2 V).out.1 (1 : ℝ) -
          Pi.single (e : Sym2 V).out.2 (1 : ℝ) : V → ℝ) x) := by
    simp [Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_apply, Pi.single_apply]
  rw [← Finset.sum_coe_sort G.edgeFinset (fun e => w e * edgeLaplacian e u v)]
  refine Finset.sum_bij (fun e _ => ⟨e.val, SimpleGraph.mem_edgeFinset.1 e.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun e _ => ⟨⟨e.val, SimpleGraph.mem_edgeFinset.2 e.property⟩, mem_univ _, rfl⟩) fun e _ => ?_
  let e' : G.edgeSet := ⟨e.val, SimpleGraph.mem_edgeFinset.1 e.property⟩
  have hedge : edgeLaplacian (e : Sym2 V) u v =
      (Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G u e' : ℝ) *
        (Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G v e' : ℝ) := by
    conv_lhs => rw [← Sym2.mk_fst_out_snd_out (e : Sym2 V), edgeLaplacian_mk]
    simp only [vecMulVec_apply, hcast, e']
  rw [hedge]
  ring

/-- **Deterministic Twice-Ramanujan spectral sparsifier for Mathlib's `SimpleGraph.lapMatrix ℝ`**
([BatsonSpielmanSrivastava2012]): for every finite simple graph `G` on `V` and every real `d > 1`,
there exist nonnegative edge weights `w : Sym2 V → ℝ` supported on at most `⌈d * (|V| - 1)⌉₊`
edges of `G` with `G.lapMatrix ℝ ⪯ ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e` and
`∑ e ∈ G.edgeFinset, w e • edgeLaplacian e ⪯ ((√d + 1) / (√d - 1))² • G.lapMatrix ℝ`. -/
theorem batsonSpielmanSrivastava_lapMatrix_twiceRamanujan [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : 1 < d) :
    ∃ w : Sym2 V → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ ⌈d * ((Fintype.card V - 1 : ℕ) : ℝ)⌉₊ ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - G.lapMatrix ℝ).PosSemidef ∧
      ((((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2) • G.lapMatrix ℝ -
        ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  simpa only [sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix,
    ← lapMatrix_eq_laplacian_weightedAdjMatrix ℝ] using
    batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan G (fun _ => 1)
      (fun _ _ => zero_le_one) hd

/-- **Deterministic `(1 ± ε)` spectral sparsifier for Mathlib's `SimpleGraph.lapMatrix ℝ`**
(corollary of `Cslib.ForMathlib.Matrix.batsonSpielmanSrivastava_lapMatrix_twiceRamanujan` /
[BatsonSpielmanSrivastava2012] at `d = 4 / ε²`): every finite simple graph `G` on `V` admits
nonnegative edge weights `w : Sym2 V → ℝ` supported on at most `⌈4 * (|V| - 1) / ε²⌉₊` edges of
`G` such that
`(1 - ε) • G.lapMatrix ℝ ⪯ ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e ⪯ (1 + ε) • G.lapMatrix ℝ`. -/
theorem batsonSpielmanSrivastava_lapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : Sym2 V → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ ⌈4 * ((Fintype.card V - 1 : ℕ) : ℝ) / ε ^ 2⌉₊ ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - (1 - ε) • G.lapMatrix ℝ).PosSemidef ∧
      ((1 + ε) • G.lapMatrix ℝ - ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  simpa only [sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix,
    ← lapMatrix_eq_laplacian_weightedAdjMatrix ℝ] using
    batsonSpielmanSrivastava_weightedLaplacian G (fun _ => 1) (fun _ _ => zero_le_one) hε0 hε1

end GeneralPSDAndLaplacian

end Cslib.ForMathlib.Matrix
