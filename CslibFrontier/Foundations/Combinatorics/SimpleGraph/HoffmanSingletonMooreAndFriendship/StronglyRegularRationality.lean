/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tier 1 Strongly Regular Graph Rationality and Multiplicity Integrality

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of the Bose (1963) eigenvalue rationality and
multiplicity integrality dichotomy for strongly regular graphs.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`
  (`.rationality_and_multiplicity_integrality`):
  every connected non-complete `SRG(v, k, λ, μ)` (`1 ≤ k`, `k + 1 < v`, `1 ≤ μ`) has positive
  discriminant `1 ≤ srgDiscriminant k lam mu`, and either has non-square discriminant with
  conference parameters `(4μ + 1, 2μ, μ - 1, μ)` (`srgTraceOrth = 0`) or has square discriminant
  `d ^ 2` with positive integer multiplicities `mp + mm = v - 1` satisfying
  `d * (mp - mm) = srgTraceOrth v k lam mu`.

## Implementation notes

* The proof avoids `Real` entirely by restricting the shifted adjacency operator
  `M = 2 A + (μ - λ) I` over `ℚ` to the zero-sum hyperplane `1^⊥` in coordinates
  `B i j = M i j - M i v₀` (`i, j ≠ v₀`), giving `B² = Δ • I` and `trace B = srgTraceOrth`.
* When `Δ` is not a square in `ℤ` (hence not in `ℚ`), `p = X² - Δ` is irreducible in `ℚ[X]` and
  `B.charpoly * (-B).charpoly = p ^ (v - 1)`, forcing `B.charpoly = p ^ k` and therefore
  `B.trace = -B.charpoly.nextCoeff = 0`.
* When `Δ = d ^ 2`, the rational spectral idempotent `P = (2d)⁻¹ (dI + B)` satisfies
  `P.trace = Module.finrank ℚ (LinearMap.range P.mulVecLin)`, yielding integer multiplicities
  directly.

## References

* R. C. Bose, *Strongly regular graphs, partial geometries and partially balanced designs* (1963).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. Pure-`ℚ` involution trace and spectral idempotent lemmas -/

private theorem trace_zero_of_sq_eq_smul_of_not_isSquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℚ) {Δ : ℚ} (hnotSq : ¬ IsSquare Δ)
    (hSq : B * B = Δ • (1 : Matrix ι ι ℚ)) : B.trace = 0 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C Δ
  have hp_monic : p.Monic := by
    simpa only [p] using Polynomial.monic_X_pow_sub_C Δ (by omega : 2 ≠ 0)
  have hp_deg : p.natDegree = 2 := by
    simpa only [p] using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := Δ)
  have hp_irred : Irreducible p :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (hp_deg.symm ▸ (by decide : 2 ∈ Finset.Icc 1 3)) fun x hx =>
      hnotSq ⟨x, by
        simp only [Polynomial.IsRoot, p, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at hx
        linear_combination -hx⟩
  have hprod : B.charpoly * (-B).charpoly = p ^ Fintype.card ι := by
    rw [Matrix.charpoly, Matrix.charpoly, ← Matrix.det_mul]
    have hcm : B.charmatrix * (-B).charmatrix = Matrix.scalar ι p := by
      have hcomm : Matrix.scalar ι (Polynomial.X : Polynomial ℚ) *
          (Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix B =
          (Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix B * Matrix.scalar ι Polynomial.X := by
        apply Matrix.ext
        intro i j
        simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
      have hCC : (Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix (Δ • (1 : Matrix ι ι ℚ)) =
          Matrix.scalar ι (Polynomial.C Δ) := by
        apply Matrix.ext
        intro i j
        by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
      rw [Matrix.charmatrix, Matrix.charmatrix, map_neg, sub_neg_eq_add, sub_mul, mul_add, mul_add,
        ← map_mul, ← map_mul, hSq, hCC, hcomm, ← sq, map_sub]
      abel
    rw [hcm, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow hp_irred.prime _).mp ⟨(-B).charpoly, hprod.symm⟩
  have hchar : B.charpoly = p ^ k :=
    Polynomial.eq_of_monic_of_associated B.charpoly_monic (hp_monic.pow k) hk
  have hp_next : p.nextCoeff = 0 := by
    simp [Polynomial.nextCoeff, hp_deg, p, Polynomial.coeff_X_pow]
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hchar, hp_monic.nextCoeff_pow, hp_next, smul_zero,
    neg_zero]

private theorem trace_and_mult_of_sq_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℚ) {d : ℕ} (hd : 1 ≤ d)
    (hSq : B * B = ((d : ℚ) ^ 2) • (1 : Matrix ι ι ℚ)) :
    ∃ mp mm : ℕ, mp + mm = Fintype.card ι ∧
      (d : ℚ) * ((mp : ℚ) - (mm : ℚ)) = B.trace := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d0 : 2 * (d : ℚ) ≠ 0 := mul_ne_zero two_ne_zero hd0
  let P : Matrix ι ι ℚ := (2 * (d : ℚ))⁻¹ • ((d : ℚ) • 1 + B)
  have hPP : P * P = P := by
    have h1 : ((d : ℚ) • 1 + B) * ((d : ℚ) • 1 + B) = (2 * (d : ℚ)) • ((d : ℚ) • 1 + B) := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        one_mul, one_mul, mul_one, hSq, sq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [P, smul_mul_smul_comm, h1, smul_smul]
    congr 1
    field_simp [h2d0]
  have hPid : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin * P.mulVecLin = P.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hPP]
  let mp := Module.finrank ℚ (LinearMap.range P.mulVecLin)
  have hmp_le : mp ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
  have htr : (mp : ℚ) = (2 * (d : ℚ))⁻¹ * ((d : ℚ) * (Fintype.card ι : ℚ) + B.trace) := by
    have h1 : P.trace = (mp : ℚ) := by
      rw [← Matrix.trace_mulVecLin_eq, (LinearMap.IsIdempotentElem.isProj_range _ hPid).trace]
    rw [← h1]
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  refine ⟨mp, Fintype.card ι - mp, Nat.add_sub_of_le hmp_le, ?_⟩
  rw [Nat.cast_sub hmp_le]
  field_simp [h2d0] at htr
  linarith

/-! ### 2. Hyperplane reduction and Bose's (1963) rationality theorem -/

section StronglyRegularRationality

variable {V : Type u} [Fintype V]

/-- Constructs the coordinate matrix `B i j = M i j - M i v₀` (`i, j ≠ v₀`) of the shifted
adjacency operator `M = 2 A + (μ - λ) I` restricted to the zero-sum hyperplane `1^⊥`. -/
private theorem srg_orth_hyperplane_operator [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (v₀ : V) :
    ∃ B : Matrix {u : V // u ≠ v₀} {u : V // u ≠ v₀} ℚ,
      B * B = (srgDiscriminant k lam mu : ℚ) • 1 ∧
      B.trace = (srgTraceOrth v k lam mu : ℚ) := by
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ => (1 : ℚ)
  let M : Matrix V V ℚ := (2 : ℚ) • A + ((mu : ℚ) - (lam : ℚ)) • 1
  have hMsq : M * M = (srgDiscriminant k lam mu : ℚ) • 1 + (4 * (mu : ℚ)) • J := by
    have hAsq := hG.adjMatrix_sq_eq ℚ
    have h1 : M * M = (4 : ℚ) • (A * A) + (4 * ((mu : ℚ) - (lam : ℚ))) • A +
        (((mu : ℚ) - (lam : ℚ)) ^ 2) • 1 := by
      simp only [M, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, hAsq]
    ext i j
    simp only [srgDiscriminant, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hMcol : ∀ j : V, ∑ i : V, M i j = 2 * (k : ℚ) + (mu : ℚ) - (lam : ℚ) := fun j => by
    have hAcol : ∑ i : V, A i j = (k : ℚ) := by
      simpa only [A, SimpleGraph.adjMatrix_apply, G.adj_comm] using
        MooreAndFriendship.adjMatrix_row_sum hG.regular j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hAcol, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_ne : ∀ f : V → ℚ, f v₀ = 0 → ∑ u : {u : V // u ≠ v₀}, f u.val = ∑ u : V, f u :=
    fun f hf => by
      rw [← Finset.sum_subtype (Finset.univ.erase v₀) (by simp),
        Finset.sum_erase_eq_sub (Finset.mem_univ v₀), hf, sub_zero]
  let B : Matrix {u : V // u ≠ v₀} {u : V // u ≠ v₀} ℚ :=
    Matrix.of fun i j => M i.val j.val - M i.val v₀
  refine ⟨B, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    change ∑ u : {u : V // u ≠ v₀}, (M i.val u.val - M i.val v₀) * (M u.val j.val - M u.val v₀) = _
    rw [hsum_ne (fun u => (M i.val u - M i.val v₀) * (M u j.val - M u v₀)) (by simp)]
    have hexp : ∑ u : V, (M i.val u - M i.val v₀) * (M u j.val - M u v₀) =
        (M * M) i.val j.val - (M * M) i.val v₀ := by
      have hmul : ∀ u : V, (M i.val u - M i.val v₀) * (M u j.val - M u v₀) =
          M i.val u * M u j.val - M i.val u * M u v₀ -
            M i.val v₀ * M u j.val + M i.val v₀ * M u v₀ := fun u => by ring
      simp only [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Matrix.mul_apply, hMcol]
      ring
    rw [hexp, hMsq]
    simp only [J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, i.property, ↓reduceIte, Subtype.ext_iff]
    split_ifs <;> ring
  · rw [Matrix.trace]
    change ∑ i : {u : V // u ≠ v₀}, (M i.val i.val - M i.val v₀) = _
    rw [hsum_ne (fun i => M i i - M i v₀) (sub_self _)]
    have hdiag : ∀ i : V, M i i = (mu : ℚ) - (lam : ℚ) := fun i => by
      simp [M, A, SimpleGraph.adjMatrix_apply]
    simp only [Finset.sum_sub_distrib, hdiag, Finset.sum_const, Finset.card_univ, hG.card_eq,
      nsmul_eq_mul, hMcol v₀]
    push_cast [srgTraceOrth]
    ring

/-- In the rational-discriminant case `d² = Δ`, both restricted eigenvalue multiplicities `mp` and
`mm` are strictly positive. -/
private theorem srg_mult_pos_of_trace_eq {v k lam mu d mp mm : ℕ}
    (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu_le_k : mu ≤ k)
    (hd_ge1 : 1 ≤ d) (hd_sq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu)
    (hmpmm : mp + mm = v - 1)
    (htr_int : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth v k lam mu) :
    1 ≤ mp ∧ 1 ≤ mm := by
  have hd_ge : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
    rw [hd_sq, srgDiscriminant]
    omega
  refine ⟨?_, ?_⟩
  · by_contra hmp0
    have h2k : 2 * (k : ℤ) = ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ) + (d : ℤ)) := by
      have : (mp : ℤ) = 0 := by omega
      have : (mm : ℤ) = (v : ℤ) - 1 := by omega
      simp only [srgTraceOrth] at htr_int
      nlinarith
    have hsum1 : (mu : ℤ) - (lam : ℤ) + (d : ℤ) = 1 := by
      have hlo : 1 ≤ (mu : ℤ) - (lam : ℤ) + (d : ℤ) := by nlinarith
      have hhi : (mu : ℤ) - (lam : ℤ) + (d : ℤ) < 2 := by nlinarith
      omega
    have hodd : 2 * (d : ℤ) - 1 = 4 * ((k : ℤ) - (mu : ℤ)) := by
      have hml : (lam : ℤ) - (mu : ℤ) = (d : ℤ) - 1 := by omega
      rw [srgDiscriminant, hml] at hd_sq
      linarith
    omega
  · by_contra hmm0
    have h2k : 2 * (k : ℤ) = ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ) - (d : ℤ)) := by
      have : (mm : ℤ) = 0 := by omega
      have : (mp : ℤ) = (v : ℤ) - 1 := by omega
      simp only [srgTraceOrth] at htr_int
      nlinarith
    have hdiff_le : (mu : ℤ) - (lam : ℤ) - (d : ℤ) ≤ 0 := by nlinarith
    nlinarith

/-- Vanishing hyperplane trace `srgTraceOrth v k lam mu = 0` together with rectangular counting
forces conference parameters `(4μ + 1, 2μ, μ - 1, μ)`. -/
private theorem srg_conference_params_of_trace_zero {v k lam mu : ℕ}
    (hk : 1 ≤ k) (hkv : k + 1 < v) (hrect : k * (k - lam - 1) = (v - k - 1) * mu)
    (htr_int0 : srgTraceOrth v k lam mu = 0) :
    v = 4 * mu + 1 ∧ k = 2 * mu ∧ lam + 1 = mu := by
  have htr_exp : ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ)) = 2 * (k : ℤ) := by
    simp only [srgTraceOrth] at htr_int0
    linarith
  have hml_eq1 : (mu : ℤ) - (lam : ℤ) = 1 := by
    have hlo : 1 ≤ (mu : ℤ) - (lam : ℤ) := by nlinarith
    have hhi : (mu : ℤ) - (lam : ℤ) < 2 := by nlinarith
    omega
  have hv_sub : v - k - 1 = k := by
    rw [hml_eq1, mul_one] at htr_exp
    omega
  rw [hv_sub] at hrect
  have hkc : k - lam - 1 = mu := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hrect
  omega

/-- **Tier 1 — Pure-`ℚ`/`ℤ` SRG rationality and eigenvalue-multiplicity integrality theorem:**
every connected non-complete `SRG(v, k, λ, μ)` (`1 ≤ k`, `k + 1 < v`, `1 ≤ μ`) satisfies
`1 ≤ srgDiscriminant k lam mu`, and either has irrational discriminant with conference parameters
`v = 4 * mu + 1`, `k = 2 * mu`, `lam + 1 = mu` (`srgTraceOrth = 0`), or has square discriminant
`d ^ 2` with positive integer multiplicities `mp + mm = v - 1`. -/
theorem IsStronglyRegular.rationality_and_multiplicity_integrality
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu) :
    1 ≤ srgDiscriminant k lam mu ∧
      ((¬ IsSquare (srgDiscriminant k lam mu) ∧
          srgTraceOrth v k lam mu = 0 ∧ v = 4 * mu + 1 ∧ k = 2 * mu ∧ lam + 1 = mu) ∨
        ∃ d mp mm : ℕ, 1 ≤ d ∧ 1 ≤ mp ∧ 1 ≤ mm ∧
          (d : ℤ) ^ 2 = srgDiscriminant k lam mu ∧
          mp + mm = v - 1 ∧
          (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth v k lam mu) := by
  classical
  have _ := hmu
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨⟨v₀, _, _⟩, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  have hΔ_pos : 1 ≤ srgDiscriminant k lam mu := by
    unfold srgDiscriminant
    by_cases hkm : mu = k <;> nlinarith
  refine ⟨hΔ_pos, ?_⟩
  obtain ⟨B, hBsq, hBtrace⟩ := srg_orth_hyperplane_operator hG v₀
  have hcard_sub : Fintype.card {u : V // u ≠ v₀} = v - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hG.card_eq]
  by_cases hSqΔ : IsSquare (srgDiscriminant k lam mu)
  · right
    obtain ⟨dℤ, hdℤ⟩ := hSqΔ
    let d : ℕ := dℤ.natAbs
    have hd_sq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu := by
      rw [Int.natCast_natAbs, sq_abs, sq, ← hdℤ]
    have hd_ge1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      rw [hd_eq0] at hd_sq
      omega
    have hBsq_d : B * B = ((d : ℚ) ^ 2) • 1 := by
      have hcast : ((d : ℚ) ^ 2) = (srgDiscriminant k lam mu : ℚ) := by exact_mod_cast hd_sq
      rw [hcast, hBsq]
    obtain ⟨mp, mm, hmpmm, htr_mp⟩ := trace_and_mult_of_sq_eq_smul B hd_ge1 hBsq_d
    rw [hcard_sub] at hmpmm
    rw [hBtrace] at htr_mp
    have htr_int : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth v k lam mu := by
      exact_mod_cast htr_mp
    obtain ⟨hmp_pos, hmm_pos⟩ :=
      srg_mult_pos_of_trace_eq hk hkv hmu_le_k hd_ge1 hd_sq hmpmm htr_int
    exact ⟨d, mp, mm, hd_ge1, hmp_pos, hmm_pos, hd_sq, hmpmm, htr_int⟩
  · left
    have hBtr0 : B.trace = 0 :=
      trace_zero_of_sq_eq_smul_of_not_isSquare B (Rat.isSquare_intCast_iff.not.mpr hSqΔ) hBsq
    rw [hBtrace] at hBtr0
    have htr_int0 : srgTraceOrth v k lam mu = 0 := by exact_mod_cast hBtr0
    obtain ⟨hv_eq, hk_eq, hlam_eq⟩ := srg_conference_params_of_trace_zero hk hkv hrect htr_int0
    exact ⟨hSqΔ, htr_int0, hv_eq, hk_eq, hlam_eq⟩

end StronglyRegularRationality

end Cslib.Combinatorics.MooreAndFriendship
