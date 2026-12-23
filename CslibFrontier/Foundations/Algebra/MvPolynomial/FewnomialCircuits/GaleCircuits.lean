/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gale Logarithmic Master Functions and Real Fewnomial Simplex/Circuit Bounds

This module proves elementary, Sard-free, degree-independent upper bounds on the number of
Jacobian-nondegenerate positive common zeros of real-exponent and polynomial fewnomial systems in
simplex (`n + 1` monomials) and circuit (`n + 2` monomials) support configurations.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.fewnomialJacMatrix`: formal Jacobian matrix on `ℝ_{>0}^n` of a
  real-exponent fewnomial system.
* `Cslib.ForMathlib.MvPolynomial.galeLogMasterZeros`: zero set in the open positivity chamber of a
  1D Gale logarithmic master function.
* `Cslib.ForMathlib.MvPolynomial.fewnomialNondegPosZeros`: Jacobian-nondegenerate positive zero set
  of a real-exponent fewnomial system.
* `Cslib.ForMathlib.MvPolynomial.mvPolyNondegPosZeros`: Jacobian-nondegenerate positive zero set of
  a system in `MvPolynomial (Fin n) ℝ`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.ncard_zeros_galeLogMaster_le`: every non-stationary 1D Gale
  logarithmic master function on the positivity chamber of `n + 1` affine forms has at most `n + 1`
  zeros.
* `Cslib.ForMathlib.MvPolynomial.galeLogMaster_deriv_ne_zero_of_ncard_eq`: when a non-stationary 1D
  Gale logarithmic master function attains `n + 1` zeros, every zero is simple.
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le`: `n` real-exponent
  fewnomials supported on `n + 1` monomials have at most `1` Jacobian-nondegenerate positive zero.
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le`: `n` real-exponent
  fewnomials supported on `n + 2` monomials have at most `n + 1` Jacobian-nondegenerate positive
  zeros.
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le`: `n` polynomials in
  `MvPolynomial (Fin n) ℝ` with joint support of cardinality at most `n + 2` have at most `n + 1`
  Jacobian-nondegenerate positive zeros.

## Implementation notes

The zero-set predicates `galeLogMasterZeros`, `fewnomialNondegPosZeros`, and `mvPolyNondegPosZeros`
are declared as exposed reducible `abbrev`s so callers retain definitional equality with the
expanded set comprehensions while theorem statements avoid inline `let` bindings.

The circuit bound factors out the linear-algebraic Gale duality construction at a base
nondegenerate zero (`exists_galeDuality_witness`), reducing the `n`-dimensional nondegenerate zero
set injectively to the zero set of a 1D non-stationary Gale logarithmic master function.

## References

* A. G. Khovanskii, *Dokl. Akad. Nauk SSSR* 1980 [exact locator not verified offline].
* F. Bihan, *J. London Math. Soc.* 75(1):116-132, 2007 (arXiv:math/0509219, Theorem A p. 2 and
  Proposition 2.1 p. 7).
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-- Formal Jacobian matrix on `ℝ_{>0}^n` of a real-exponent fewnomial system. -/
@[expose] noncomputable def fewnomialJacMatrix {n q : ℕ}
    (Cmat : Fin n → Fin q → ℝ) (α : Fin q → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i r =>
    ∑ j : Fin q, Cmat i j * α j r * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (α j s)

/-- Zero set in the open positivity chamber `{t | ∀ j, 0 < b j + a j * t}` of a 1D Gale
logarithmic master function `c + ∑ j, w j * log (b j + a j * t)`. -/
noncomputable abbrev galeLogMasterZeros {n : ℕ}
    (a b w : Fin (n + 1) → ℝ) (c : ℝ) : Set ℝ :=
  {t : ℝ | (∀ j, 0 < b j + a j * t) ∧
    c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * t) = 0}

/-- Jacobian-nondegenerate strictly positive zero set of a real-exponent fewnomial system. -/
noncomputable abbrev fewnomialNondegPosZeros {n q : ℕ}
    (Cmat : Fin n → Fin q → ℝ) (α : Fin q → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ r, 0 < x r) ∧
    (∀ i, ∑ j : Fin q, Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) = 0) ∧
    (fewnomialJacMatrix Cmat α x).det ≠ 0}

/-- Jacobian-nondegenerate strictly positive zero set of a multivariate polynomial system. -/
noncomputable abbrev mvPolyNondegPosZeros {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
    ((jacobianMatrix P).map (eval x)).det ≠ 0}

/-- Real-exponent monomial `∏ r, (x r) ^ (α j r)` evaluated at `x`. -/
@[expose] noncomputable def fewnomialMonom {n q : ℕ}
    (α : Fin q → Fin n → ℝ) (j : Fin q) (x : Fin n → ℝ) : ℝ :=
  ∏ r : Fin n, (x r) ^ (α j r)

/-- Trailing coefficient matrix `(Cmat i j.succ)` obtained by omitting the `0`-th monomial. -/
@[expose] def fewnomialTailCoeffMatrix {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => Cmat i j.succ

/-- Shifted exponent-difference matrix `(α j.succ r - α 0 r)` relative to the `0`-th monomial. -/
@[expose] def fewnomialShiftExpMatrix {n m : ℕ}
    (α : Fin (m + 1) → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j r => α j.succ r - α 0 r

/-- Positive vector of normalized monomial ratios `exp ((B *ᵥ log x) j)` at `x ∈ ℝ_{>0}^n`. -/
@[expose] noncomputable def fewnomialLogMonomVec {n m : ℕ}
    (α : Fin (m + 1) → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => Real.exp ((fewnomialShiftExpMatrix α).mulVec (fun r => Real.log (x r)) j)

/-! ### 1D Gale logarithmic master functions -/

section GaleLogMaster

variable {n : ℕ} (a b w : Fin (n + 1) → ℝ)

private noncomputable def galeDerivPoly : Polynomial ℝ :=
  ∑ j : Fin (n + 1), Polynomial.C (w j * a j) *
    ∏ i ∈ Finset.univ.erase j, (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)

private lemma galeDerivPoly_eval (t : ℝ) (ht : ∀ j : Fin (n + 1), 0 < b j + a j * t) :
    Polynomial.eval t (galeDerivPoly a b w) =
      (∏ i : Fin (n + 1), (b i + a i * t)) *
        ∑ j : Fin (n + 1), w j * a j / (b j + a j * t) := by
  unfold galeDerivPoly
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_prod]
  have hprod :
      (∏ i ∈ Finset.univ.erase j,
          (Polynomial.evalRingHom t) (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)) =
        ∏ i ∈ Finset.univ.erase j, (b i + a i * t) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [hprod]
  have herase :
      (b j + a j * t) * ∏ i ∈ Finset.univ.erase j, (b i + a i * t) =
        ∏ i : Fin (n + 1), (b i + a i * t) :=
    Finset.mul_prod_erase Finset.univ (fun i => b i + a i * t) (Finset.mem_univ j)
  have hne : b j + a j * t ≠ 0 := ne_of_gt (ht j)
  rw [← herase, mul_comm (b j + a j * t),
    mul_assoc (∏ i ∈ Finset.univ.erase j, (b i + a i * t)),
    mul_div_cancel₀ (w j * a j) hne]
  ring

private lemma galeDerivPoly_natDegree_le :
    (galeDerivPoly a b w).natDegree ≤ n := by
  unfold galeDerivPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hlin : ∀ i ∈ Finset.univ.erase j,
      (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X).natDegree ≤ 1 := by
    intro i _
    compute_degree!
  refine (Finset.sum_le_sum hlin).trans ?_
  simp

private lemma galeDerivPoly_ne_zero_of_nonstat
    (hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin (n + 1), w j * a j / (b j + a j * t₀) ≠ 0) :
    galeDerivPoly a b w ≠ 0 := by
  obtain ⟨t₀, ht₀_pos, ht₀_ne⟩ := hstat
  intro hQ0
  have hev := galeDerivPoly_eval a b w t₀ ht₀_pos
  rw [hQ0, Polynomial.eval_zero] at hev
  have hprod_pos : 0 < ∏ i : Fin (n + 1), (b i + a i * t₀) :=
    Finset.prod_pos fun i _ => ht₀_pos i
  exact mul_ne_zero (ne_of_gt hprod_pos) ht₀_ne hev.symm

private lemma hasDerivAt_galeLogMaster (c t : ℝ)
    (ht : ∀ j : Fin (n + 1), 0 < b j + a j * t) :
    HasDerivAt (fun s => c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * s))
      (∑ j : Fin (n + 1), w j * a j / (b j + a j * t)) t := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt (fun s => w j * Real.log (b j + a j * s))
        (w j * a j / (b j + a j * t)) t := by
    intro j _
    have hlin : HasDerivAt (fun s => b j + a j * s) (a j) t := by
      simpa using ((hasDerivAt_id t).const_mul (a j)).const_add (b j)
    have hlog := hlin.log (ne_of_gt (ht j))
    convert hlog.const_mul (w j) using 1
    ring
  simpa using (HasDerivAt.fun_sum hterm).const_add c

private lemma pos_chamber_mem_of_Icc {a b : Fin (n + 1) → ℝ} {u v t : ℝ}
    (hu : ∀ j, 0 < b j + a j * u) (hv : ∀ j, 0 < b j + a j * v)
    (ht : t ∈ Set.Icc u v) (j : Fin (n + 1)) :
    0 < b j + a j * t := by
  rcases ht with ⟨htu, htv⟩
  rcases le_total 0 (a j) with ha | ha
  · nlinarith [hu j]
  · nlinarith [hv j]

private lemma exists_galeLogMaster_crit_between (c : ℝ) {u v : ℝ}
    (huv : u < v) (hu : u ∈ galeLogMasterZeros a b w c) (hv : v ∈ galeLogMasterZeros a b w c) :
    ∃ ξ ∈ Set.Ioo u v,
      (∀ j, 0 < b j + a j * ξ) ∧
        ∑ j : Fin (n + 1), w j * a j / (b j + a j * ξ) = 0 := by
  rcases hu with ⟨hu_pos, hu_zero⟩
  rcases hv with ⟨hv_pos, hv_zero⟩
  have hderiv : ∀ t ∈ Set.Icc u v,
      HasDerivAt (fun s => c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * s))
        (∑ j : Fin (n + 1), w j * a j / (b j + a j * t)) t :=
    fun t ht => hasDerivAt_galeLogMaster a b w c t (pos_chamber_mem_of_Icc hu_pos hv_pos ht)
  have hcont : ContinuousOn (fun s => c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * s))
      (Set.Icc u v) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero huv hcont (hu_zero.trans hv_zero.symm)
    (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  exact ⟨ξ, hξ_mem, pos_chamber_mem_of_Icc hu_pos hv_pos (Set.Ioo_subset_Icc_self hξ_mem), hξ_zero⟩

private lemma exists_galeLogMaster_crit_seq {m : ℕ} (c : ℝ)
    (ζ : Fin (m + 1) ↪o ℝ) (hζ : ∀ k, ζ k ∈ galeLogMasterZeros a b w c) :
    ∃ ξ : Fin m → ℝ, StrictMono ξ ∧
      (∀ r, ξ r ∈ Set.Ioo (ζ r.castSucc) (ζ r.succ)) ∧
      (∀ r, Polynomial.eval (ξ r) (galeDerivPoly a b w) = 0) := by
  have hex : ∀ r : Fin m, ∃ ξ ∈ Set.Ioo (ζ r.castSucc) (ζ r.succ),
      (∀ j, 0 < b j + a j * ξ) ∧ ∑ j : Fin (n + 1), w j * a j / (b j + a j * ξ) = 0 := fun r =>
    exists_galeLogMaster_crit_between a b w c (ζ.strictMono Fin.castSucc_lt_succ)
      (hζ r.castSucc) (hζ r.succ)
  refine ⟨fun r => Classical.choose (hex r), ?_, fun r => (Classical.choose_spec (hex r)).1,
    fun r => ?_⟩
  · intro r₁ r₂ hlt
    exact lt_of_lt_of_le (Classical.choose_spec (hex r₁)).1.2
      (le_trans (ζ.strictMono.monotone (hlt : r₁.succ ≤ r₂.castSucc))
        (le_of_lt (Classical.choose_spec (hex r₂)).1.1))
  · rcases Classical.choose_spec (hex r) with ⟨_, hpos, hzero⟩
    rw [galeDerivPoly_eval a b w _ hpos, hzero, mul_zero]

/-- On the open positivity chamber of `n + 1` affine forms, any non-stationary logarithmic master
function has at most `n + 1` zeros (after F. Bihan, *J. London Math. Soc.* 2007,
arXiv:math/0509219, §2, Proposition 2.1, p. 7). -/
theorem ncard_zeros_galeLogMaster_le (c : ℝ)
    (hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin (n + 1), w j * a j / (b j + a j * t₀) ≠ 0) :
    (galeLogMasterZeros a b w c).Finite ∧ (galeLogMasterZeros a b w c).ncard ≤ n + 1 := by
  let Q := galeDerivPoly a b w
  have hQ_ne : Q ≠ 0 := galeDerivPoly_ne_zero_of_nonstat a b w hstat
  refine Set.encard_le_coe_iff_finite_ncard_le.mp
    (Set.encard_le_coe_iff_forall_finset.mpr fun F hFZ => ?_)
  by_contra hlt
  have hcard_le : n + 2 ≤ F.card := by omega
  obtain ⟨G, hGF, hGcard⟩ := Finset.exists_subset_card_eq hcard_le
  let g := G.orderEmbOfFin hGcard
  obtain ⟨ξ, hξ_mono, _, hξ_roots⟩ := exists_galeLogMaster_crit_seq a b w c g fun s =>
    hFZ (hGF (G.orderEmbOfFin_mem hGcard s))
  let R : Finset ℝ := Finset.univ.map ⟨ξ, hξ_mono.injective⟩
  have hR_roots : ∀ x ∈ R, Polynomial.eval x Q = 0 := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx
    exact hξ_roots s
  have hR_le := (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQ_ne hR_roots).trans
    (galeDerivPoly_natDegree_le a b w)
  have hR_card : R.card = n + 1 := by simp [R]
  omega

/-- If a non-stationary 1D Gale logarithmic master function on `n + 1` affine forms attains the
sharp bound of `n + 1` zeros, then every zero is simple (its derivative does not vanish). -/
lemma galeLogMaster_deriv_ne_zero_of_ncard_eq (c : ℝ)
    (hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin (n + 1), w j * a j / (b j + a j * t₀) ≠ 0)
    (hcard : (galeLogMasterZeros a b w c).ncard = n + 1)
    {s : ℝ} (hs : s ∈ galeLogMasterZeros a b w c) :
    ∑ j : Fin (n + 1), w j * a j / (b j + a j * s) ≠ 0 := by
  classical
  let Z := galeLogMasterZeros a b w c
  let Q := galeDerivPoly a b w
  have hQ_ne : Q ≠ 0 := galeDerivPoly_ne_zero_of_nonstat a b w hstat
  have hZ_fin : Z.Finite := (ncard_zeros_galeLogMaster_le a b w c hstat).1
  have hF_card : hZ_fin.toFinset.card = n + 1 := by
    rw [← Set.ncard_eq_toFinset_card Z hZ_fin]
    exact hcard
  let ζ := hZ_fin.toFinset.orderEmbOfFin hF_card
  have hζ_mem : ∀ k : Fin (n + 1), ζ k ∈ Z := fun k =>
    hZ_fin.mem_toFinset.mp (hZ_fin.toFinset.orderEmbOfFin_mem hF_card k)
  have hs_range : s ∈ Set.range ζ := by
    have hs_fin : s ∈ (hZ_fin.toFinset : Set ℝ) := hZ_fin.mem_toFinset.mpr hs
    rw [← Finset.range_orderEmbOfFin hZ_fin.toFinset hF_card] at hs_fin
    exact hs_fin
  obtain ⟨ν₀, rfl⟩ := hs_range
  intro hsum0
  -- Rolle produces `n` interleaved roots of `Q` strictly disjoint from `ζ ν₀`.
  obtain ⟨ξ, hξ_mono, hξ_ioo, hξ_roots⟩ := exists_galeLogMaster_crit_seq a b w c ζ hζ_mem
  let R₀ : Finset ℝ := Finset.univ.map ⟨ξ, hξ_mono.injective⟩
  have hnot_mem : ζ ν₀ ∉ R₀ := by
    intro hmem
    obtain ⟨r, _, hξeq⟩ := Finset.mem_map.mp hmem
    rcases hξ_ioo r with ⟨hlo, hhi⟩
    dsimp only [Function.Embedding.coeFn_mk] at hξeq
    rw [hξeq] at hlo hhi
    have h1 : r.val < ν₀.val := ζ.strictMono.lt_iff_lt.mp hlo
    have h2 : ν₀.val < r.val + 1 := ζ.strictMono.lt_iff_lt.mp hhi
    omega
  let R : Finset ℝ := insert (ζ ν₀) R₀
  have hR_card : R.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem]
    simp [R₀]
  have hR_roots : ∀ x ∈ R, Polynomial.eval x Q = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx₀
    · change Polynomial.eval (ζ ν₀) (galeDerivPoly a b w) = 0
      rw [galeDerivPoly_eval a b w (ζ ν₀) (hζ_mem ν₀).1, hsum0, mul_zero]
    · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx₀
      exact hξ_roots r
  have hR_le := (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQ_ne hR_roots).trans
    (galeDerivPoly_natDegree_le a b w)
  omega

end GaleLogMaster

/-! ### Logarithmic factorization of fewnomial systems and Jacobians -/

section FewnomialFactorization

/-- A real-exponent monomial is strictly positive on the positive orthant `ℝ_{>0}^n`. -/
lemma fewnomialMonom_pos {n q : ℕ} (α : Fin q → Fin n → ℝ) (j : Fin q)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) :
    0 < fewnomialMonom α j x :=
  Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (hx r) (α j r)

/-- Relative to the `0`-th monomial, each trailing monomial factors as
`fewnomialMonom α 0 x * exp ((B *ᵥ log x) j)`. -/
lemma fewnomialMonom_succ_eq {n m : ℕ} (α : Fin (m + 1) → Fin n → ℝ)
    (j : Fin m) {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) :
    fewnomialMonom α j.succ x =
      fewnomialMonom α 0 x *
        Real.exp (∑ r : Fin n, (α j.succ r - α 0 r) * Real.log (x r)) := by
  have hexp : ∀ k : Fin (m + 1),
      fewnomialMonom α k x = Real.exp (∑ r : Fin n, α k r * Real.log (x r)) := by
    intro k
    unfold fewnomialMonom
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.rpow_def_of_pos (hx r), mul_comm]
  rw [hexp j.succ, hexp 0, ← Real.exp_add]
  congr 1
  sum_ring

private lemma fewnomial_sum_eq_mul_add_mulVec {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) (i : Fin n) :
    (∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x) =
      fewnomialMonom α 0 x *
        (Cmat i 0 + (fewnomialTailCoeffMatrix Cmat).mulVec (fewnomialLogMonomVec α x) i) := by
  rw [Fin.sum_univ_succ]
  have htail :
      (∑ j : Fin m, Cmat i j.succ * fewnomialMonom α j.succ x) =
        fewnomialMonom α 0 x *
          (fewnomialTailCoeffMatrix Cmat).mulVec (fewnomialLogMonomVec α x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := fewnomialMonom_succ_eq α j hx
    have hy : fewnomialLogMonomVec α x j =
        Real.exp (∑ r : Fin n, (α j.succ r - α 0 r) * Real.log (x r)) := by
      simp only [fewnomialLogMonomVec, fewnomialShiftExpMatrix, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
    rw [hm, ← hy]
    simp only [fewnomialTailCoeffMatrix, Matrix.of_apply]
    ring
  rw [htail]
  ring

private lemma fewnomialJacMatrix_eq_at_zero {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r)
    (hzero : ∀ i, ∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x = 0) :
    fewnomialJacMatrix Cmat α x =
      fewnomialMonom α 0 x •
        (((fewnomialTailCoeffMatrix Cmat *
            Matrix.diagonal (fewnomialLogMonomVec α x) *
            fewnomialShiftExpMatrix α)) *
          Matrix.diagonal fun r => (x r)⁻¹) := by
  ext i r
  have hz := hzero i
  have hsub :
      (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) =
        ∑ j : Fin (m + 1),
          Cmat i j * (α j r - α 0 r) * (x r)⁻¹ * fewnomialMonom α j x := by
    have hmul0 :
        α 0 r * (x r)⁻¹ * (∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x) = 0 := by
      rw [hz, mul_zero]
    calc
      _ = (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) -
            α 0 r * (x r)⁻¹ * (∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x) := by
          rw [hmul0, sub_zero]
      _ = _ := by sum_ring
  change (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) = _
  rw [hsub, Fin.sum_univ_succ]
  have h0 : Cmat i 0 * (α 0 r - α 0 r) * (x r)⁻¹ * fewnomialMonom α 0 x = 0 := by ring
  rw [h0, zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  have hm := fewnomialMonom_succ_eq α j hx
  have hy : fewnomialLogMonomVec α x j =
      Real.exp (∑ s : Fin n, (α j.succ s - α 0 s) * Real.log (x s)) := by
    simp only [fewnomialLogMonomVec, fewnomialShiftExpMatrix, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
  rw [hm, ← hy]
  simp only [fewnomialTailCoeffMatrix, fewnomialShiftExpMatrix, Matrix.of_apply]
  ring

/-- At a positive zero `x` of a real-exponent fewnomial system, nondegeneracy of the formal
Jacobian is equivalent to invertibility of `M * diag(y) * B`. -/
lemma fewnomialJacMatrix_det_ne_zero_iff {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r)
    (hzero : ∀ i, ∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x = 0) :
    (fewnomialJacMatrix Cmat α x).det ≠ 0 ↔
      (fewnomialTailCoeffMatrix Cmat *
        Matrix.diagonal (fewnomialLogMonomVec α x) *
        fewnomialShiftExpMatrix α).det ≠ 0 := by
  rw [fewnomialJacMatrix_eq_at_zero Cmat α hx hzero, Matrix.det_smul, Matrix.det_mul,
    Matrix.det_diagonal, Fintype.card_fin]
  have hm_pos : 0 < fewnomialMonom α 0 x := fewnomialMonom_pos α 0 hx
  have hpow_ne : fewnomialMonom α 0 x ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hm_pos)
  have hinv_ne : (∏ r : Fin n, (x r)⁻¹) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun r _ => inv_pos.mpr (hx r))
  constructor
  · intro hdet h0
    rw [h0, zero_mul, mul_zero] at hdet
    exact hdet rfl
  · intro hdet
    exact mul_ne_zero hpow_ne (mul_ne_zero hdet hinv_ne)

private lemma fewnomialTailCoeffMatrix_mulVec_sub_eq_zero {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x₁ x₂ : Fin n → ℝ} (hx₁_pos : ∀ r, 0 < x₁ r) (hx₂_pos : ∀ r, 0 < x₂ r)
    (hx₁_zero : ∀ i, ∑ j, Cmat i j * fewnomialMonom α j x₁ = 0)
    (hx₂_zero : ∀ i, ∑ j, Cmat i j * fewnomialMonom α j x₂ = 0) :
    (fewnomialTailCoeffMatrix Cmat).mulVec
      (fewnomialLogMonomVec α x₁ - fewnomialLogMonomVec α x₂) = 0 := by
  ext i
  rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
  have h1 := fewnomial_sum_eq_mul_add_mulVec Cmat α hx₁_pos i
  have h2 := fewnomial_sum_eq_mul_add_mulVec Cmat α hx₂_pos i
  rw [hx₁_zero i] at h1
  rw [hx₂_zero i] at h2
  have hc₁ := (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx₁_pos))
  have hc₂ := (mul_eq_zero.mp h2.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx₂_pos))
  linarith

end FewnomialFactorization

/-! ### Simplex (`≤ 1`) and circuit (`≤ n + 1`) real-exponent fewnomial bounds -/

/-- `n` real-exponent fewnomials in `n` positive variables supported on `n + 1` real exponent
vectors have at most `1` Jacobian-nondegenerate common zero in `ℝ_{>0}^n`. -/
theorem ncard_nondegPosZeros_fewnomialSimplex_le {n : ℕ} (hn : 1 ≤ n)
    (Cmat : Fin n → Fin (n + 1) → ℝ) (α : Fin (n + 1) → Fin n → ℝ) :
    (fewnomialNondegPosZeros Cmat α).Finite ∧ (fewnomialNondegPosZeros Cmat α).ncard ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let m := k + 1
  have hsub : (fewnomialNondegPosZeros Cmat α).Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    rcases hx₁ with ⟨hx₁_pos, hx₁_zero, hx₁_det⟩
    rcases hx₂ with ⟨hx₂_pos, hx₂_zero, _⟩
    let M := fewnomialTailCoeffMatrix Cmat
    let B := fewnomialShiftExpMatrix α
    let u₁ : Fin m → ℝ := fun r => Real.log (x₁ r)
    let u₂ : Fin m → ℝ := fun r => Real.log (x₂ r)
    let y₁ := fewnomialLogMonomVec α x₁
    let y₂ := fewnomialLogMonomVec α x₂
    have hJ₁ : (M * Matrix.diagonal y₁ * B).det ≠ 0 :=
      (fewnomialJacMatrix_det_ne_zero_iff Cmat α hx₁_pos hx₁_zero).mp hx₁_det
    rw [Matrix.det_mul, Matrix.det_mul] at hJ₁
    have hM_det : M.det ≠ 0 := fun h0 => hJ₁ (by rw [h0, zero_mul, zero_mul])
    have hB_det : B.det ≠ 0 := fun h0 => hJ₁ (by rw [h0, mul_zero])
    -- `M *ᵥ (y₁ - y₂) = 0` with `M` invertible forces `y₁ = y₂`.
    have hMy : M.mulVec (y₁ - y₂) = 0 :=
      fewnomialTailCoeffMatrix_mulVec_sub_eq_zero Cmat α hx₁_pos hx₂_pos hx₁_zero hx₂_zero
    have hy_eq : y₁ = y₂ := sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit (A := M)).mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM_det))
        (by rw [hMy, Matrix.mulVec_zero]))
    -- `B *ᵥ (u₁ - u₂) = 0` with `B` invertible forces `log x₁ = log x₂`, hence `x₁ = x₂`.
    have hBu : B.mulVec (u₁ - u₂) = 0 := by
      ext j
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
      have hyj : Real.exp (B.mulVec u₁ j) = Real.exp (B.mulVec u₂ j) := congr_fun hy_eq j
      linarith [Real.exp_injective hyj]
    have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit (A := B)).mpr
        ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_det))
        (by rw [hBu, Matrix.mulVec_zero]))
    ext r
    have hur : Real.log (x₁ r) = Real.log (x₂ r) := congr_fun hu_eq r
    rw [← Real.exp_log (hx₁_pos r), ← Real.exp_log (hx₂_pos r), hur]
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with hZ | ⟨x₀, hZ⟩
  · rw [hZ]
    simp
  · rw [hZ]
    simp

/-- Linear-algebraic Gale duality witness at a nondegenerate zero of an `m × (m + 1)` circuit:
`a` spans `ker M`, `w` defines the hyperplane `range B = ker (dot w)`, `B` is injective, and
`∑ j, w j * a j / b j ≠ 0`. -/
private structure GaleDualityWitness {m : ℕ}
    (M : Matrix (Fin m) (Fin (m + 1)) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (b a w : Fin (m + 1) → ℝ) : Prop where
  b_inj : Function.Injective B.mulVecLin
  a_span : ∀ z ∈ LinearMap.ker M.mulVecLin, ∃ t : ℝ, z = t • a
  range_eq_orth : ∀ z : Fin (m + 1) → ℝ,
    z ∈ LinearMap.range B.mulVecLin ↔ ∑ j : Fin (m + 1), w j * z j = 0
  nonstat : ∑ j : Fin (m + 1), w j * a j / b j ≠ 0

private lemma exists_galeDuality_witness {m : ℕ}
    (M : Matrix (Fin m) (Fin (m + 1)) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (b : Fin (m + 1) → ℝ) (hb_pos : ∀ j, 0 < b j)
    (hJ₀_det : (M * Matrix.diagonal b * B).det ≠ 0) :
    ∃ a w : Fin (m + 1) → ℝ, GaleDualityWitness M B b a w := by
  let D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal b
  let J₀ : Matrix (Fin m) (Fin m) ℝ := M * D₀ * B
  have hJ₀_unit : IsUnit J₀.det := isUnit_iff_ne_zero.mpr hJ₀_det
  have hJ₀_inj : Function.Injective J₀.mulVec :=
    (Matrix.mulVec_injective_iff_isUnit (A := J₀)).mpr
      ((Matrix.isUnit_iff_isUnit_det J₀).mpr hJ₀_unit)
  -- Phase 1: `B` is injective and `M` is surjective from invertibility of `J₀ = M D₀ B`.
  have hB_inj : Function.Injective B.mulVecLin := fun v₁ v₂ hv =>
    hJ₀_inj <| by
      change ((M * D₀) * B).mulVec v₁ = ((M * D₀) * B).mulVec v₂
      rw [← Matrix.mulVec_mulVec v₁ (M * D₀) B, ← Matrix.mulVec_mulVec v₂ (M * D₀) B]
      exact congrArg (M * D₀).mulVec hv
  have hM_surj : Function.Surjective M.mulVecLin := fun z =>
    ⟨(D₀ * B).mulVec (J₀⁻¹.mulVec z), by
      change M.mulVec ((D₀ * B).mulVec (J₀⁻¹.mulVec z)) = z
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J₀ hJ₀_unit, Matrix.one_mulVec]⟩
  -- Phase 2: extract generator `a` of the 1D kernel of `M` and normal `w` to `range B`.
  have hkerM_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [LinearMap.range_eq_top.mpr hM_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  obtain ⟨⟨a, ha_ker⟩, ha_ne', ha_span'⟩ := finrank_eq_one_iff'.mp hkerM_dim
  have ha_ne : a ≠ 0 := fun h0 => ha_ne' (Subtype.ext h0)
  have ha_span : ∀ z ∈ LinearMap.ker M.mulVecLin, ∃ t : ℝ, z = t • a := fun z hz =>
    let ⟨t, ht⟩ := ha_span' ⟨z, hz⟩
    ⟨t, (congr_arg Subtype.val ht).symm⟩
  have hkerBt_ne : LinearMap.ker B.transpose.mulVecLin ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker B.transpose.mulVecLin
    have hle : Module.finrank ℝ (LinearMap.range B.transpose.mulVecLin) ≤ m := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (LinearMap.range B.transpose.mulVecLin)
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at hrn
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerBt_ne
  let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ j : Fin (m + 1), w j * z j
      map_add' := fun z₁ z₂ => by sum_ring [Pi.add_apply]
      map_smul' := fun c z => by sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (m + 1), w j ≠ 0 := Function.ne_iff.mp hw_ne
    intro c
    refine ⟨fun j => if j = j₀ then c / w j₀ else 0, ?_⟩
    change ∑ j : Fin (m + 1), w j * (if j = j₀ then c / w j₀ else 0) = c
    rw [Finset.sum_eq_single j₀ (fun j _ hne => by simp [hne]) (by simp)]
    simp [mul_div_cancel₀ c hj₀]
  have hrangeB_le : LinearMap.range B.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ j : Fin (m + 1), w j * B.mulVec v j = 0
    have hBt : B.transpose.mulVec w = 0 := LinearMap.mem_ker.mp hw_ker
    calc
      (∑ j : Fin (m + 1), w j * B.mulVec v j) =
          ∑ r : Fin m, B.transpose.mulVec w r * v r := by
        sum_ring [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      _ = 0 := by simp [hBt]
  have hrangeB_eq : LinearMap.range B.mulVecLin = LinearMap.ker φ := by
    have hrB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hB_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrB
    have hrφ := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrφ
    exact Submodule.eq_of_le_of_finrank_eq hrangeB_le (by omega)
  -- Phase 3: nondegeneracy of `J₀` ensures `∑ j, w j * a j / b j ≠ 0`.
  have hnonstat : ∑ j : Fin (m + 1), w j * a j / b j ≠ 0 := by
    intro hsum0
    let z : Fin (m + 1) → ℝ := fun j => a j / b j
    have hz_ker : z ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      change ∑ j : Fin (m + 1), w j * (a j / b j) = 0
      convert hsum0 using 2 with j
      ring
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (hrangeB_eq.symm ▸ hz_ker)
    have hDBv : (D₀ * B).mulVec v = a := by
      ext j
      have hBv : B.mulVec v = z := hv
      rw [← Matrix.mulVec_mulVec, hBv]
      simp [D₀, Matrix.mulVec_diagonal, z, mul_div_cancel₀ (a j) (hb_pos j).ne']
    have hv0 : v = 0 := hJ₀_inj (by
      change ((M * D₀) * B).mulVec v = J₀.mulVec 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDBv, Matrix.mulVec_zero]
      exact LinearMap.mem_ker.mp ha_ker)
    exact ha_ne (by rw [← hDBv, hv0, Matrix.mulVec_zero])
  exact ⟨a, w, hB_inj, ha_span, fun z => by rw [hrangeB_eq, LinearMap.mem_ker]; rfl, hnonstat⟩

/-- **Zero-Sard Bihan `n + 1` real-exponent fewnomial circuit theorem in `ℝ_{>0}^n`:** `n` real
fewnomials in `n` positive variables supported on `n + 2` real exponent vectors have at most
`n + 1` Jacobian-nondegenerate common zeros in `ℝ_{>0}^n`, completely independent of the exponents
(after Khovanskii 1980 (locator not verified) and Bihan, *J. London Math. Soc.* 2007,
arXiv:math/0509219, Theorem A p. 2 & Proposition 2.1 p. 7). -/
theorem ncard_nondegPosZeros_fewnomialCircuit_le {n : ℕ} (hn : 1 ≤ n)
    (Cmat : Fin n → Fin (n + 2) → ℝ) (α : Fin (n + 2) → Fin n → ℝ) :
    (fewnomialNondegPosZeros Cmat α).Finite ∧
      (fewnomialNondegPosZeros Cmat α).ncard ≤ n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let m := k + 1
  let Z := fewnomialNondegPosZeros Cmat α
  by_cases hZ : Z.Nonempty
  · obtain ⟨x₀, hx₀_pos, hx₀_zero, hx₀_det⟩ := hZ
    let M := fewnomialTailCoeffMatrix Cmat
    let B := fewnomialShiftExpMatrix α
    let b := fewnomialLogMonomVec α x₀
    have hb_pos : ∀ j, 0 < b j := fun j => Real.exp_pos _
    have hJ₀_det : (M * Matrix.diagonal b * B).det ≠ 0 :=
      (fewnomialJacMatrix_det_ne_zero_iff Cmat α hx₀_pos hx₀_zero).mp hx₀_det
    -- Phase 1: apply linear-algebraic Gale duality at the base nondegenerate zero `x₀`.
    obtain ⟨a, w, hgd⟩ := exists_galeDuality_witness M B b hb_pos hJ₀_det
    have hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
        ∑ j : Fin (m + 1), w j * a j / (b j + a j * t₀) ≠ 0 :=
      ⟨0, fun j => by simpa only [mul_zero, add_zero] using hb_pos j,
        by simpa only [mul_zero, add_zero] using hgd.nonstat⟩
    let ZΦ := galeLogMasterZeros a b w 0
    rcases ncard_zeros_galeLogMaster_le a b w 0 hstat with ⟨hZΦ_fin, hZΦ_le⟩
    -- Phase 2: map each zero `x ∈ Z` to the unique scalar `t ∈ ZΦ` along the line `b + t • a`.
    have hex_t : ∀ x : Z, ∃ t : ℝ,
        ∀ j : Fin (m + 1), fewnomialLogMonomVec α x.val j = b j + a j * t := by
      intro x
      rcases x.property with ⟨hx_pos, hx_zero, _⟩
      let yx := fewnomialLogMonomVec α x.val
      have hker_yx : yx - b ∈ LinearMap.ker M.mulVecLin :=
        LinearMap.mem_ker.mpr <|
          fewnomialTailCoeffMatrix_mulVec_sub_eq_zero Cmat α hx_pos hx₀_pos hx_zero hx₀_zero
      obtain ⟨t, ht⟩ := hgd.a_span (yx - b) hker_yx
      refine ⟨t, fun j => ?_⟩
      have htj : yx j - b j = t * a j := congr_fun ht j
      linarith
    let τ : Z → ZΦ := fun x =>
      ⟨Classical.choose (hex_t x), by
        have ht := Classical.choose_spec (hex_t x)
        refine ⟨fun j => ?_, ?_⟩
        · rw [← ht j]
          exact Real.exp_pos _
        · rw [zero_add]
          have hlog :
              (∑ j : Fin (m + 1), w j * Real.log (b j + a j * Classical.choose (hex_t x))) =
                ∑ j : Fin (m + 1), w j * B.mulVec (fun r => Real.log (x.val r)) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ht j]
            simp only [fewnomialLogMonomVec, B, Real.log_exp]
          rw [hlog]
          exact (hgd.range_eq_orth _).mp ⟨fun r => Real.log (x.val r), rfl⟩⟩
    -- Phase 3: injectivity of `τ` transfers finiteness and the `≤ m + 1` cardinality bound.
    have hτ_inj : Function.Injective τ := by
      intro x₁ x₂ hτ
      have ht₁ := Classical.choose_spec (hex_t x₁)
      have ht₂ := Classical.choose_spec (hex_t x₂)
      have hval : (τ x₁).val = (τ x₂).val := congr_arg Subtype.val hτ
      have hBu :
          B.mulVecLin (fun r => Real.log (x₁.val r)) =
            B.mulVecLin (fun r => Real.log (x₂.val r)) := by
        ext j
        apply Real.exp_injective
        change fewnomialLogMonomVec α x₁.val j = fewnomialLogMonomVec α x₂.val j
        rw [ht₁ j, ht₂ j]
        change b j + a j * (τ x₁).val = b j + a j * (τ x₂).val
        rw [hval]
      have hu_eq := hgd.b_inj hBu
      rcases x₁.property with ⟨hx₁_pos, _, _⟩
      rcases x₂.property with ⟨hx₂_pos, _, _⟩
      apply Subtype.ext
      ext r
      have hur : Real.log (x₁.val r) = Real.log (x₂.val r) := congr_fun hu_eq r
      rw [← Real.exp_log (hx₁_pos r), ← Real.exp_log (hx₂_pos r), hur]
    have : Finite ZΦ := hZΦ_fin
    have : Finite Z := Finite.of_injective τ hτ_inj
    have hZ_fin : Z.Finite := Set.toFinite Z
    refine ⟨hZ_fin, ?_⟩
    rw [Set.ncard_def Z]
    rw [Set.ncard_def ZΦ] at hZΦ_le
    exact (Nat.card_le_card_of_injective τ hτ_inj).trans hZΦ_le
  · rw [Set.not_nonempty_iff_eq_empty] at hZ
    change Z.Finite ∧ Z.ncard ≤ m + 1
    rw [hZ]
    exact ⟨Set.finite_empty, by simp⟩

/-! ### `MvPolynomial` circuit upper bound -/

section MvPolyCircuit

/-- Evaluation of a monomial `monomial d c` as a real-exponent product `c * ∏ r, (x r) ^ (d r)`. -/
lemma eval_monomial_eq_rpow_prod {n : ℕ} (d : Fin n →₀ ℕ) (c : ℝ) (x : Fin n → ℝ) :
    eval x (monomial d c) = c * ∏ r : Fin n, (x r) ^ (d r : ℝ) := by
  rw [eval_monomial, Finsupp.prod]
  congr 1
  have hsub :
      (∏ r ∈ d.support, x r ^ d r) = ∏ r : Fin n, x r ^ d r := by
    refine Finset.prod_subset (Finset.subset_univ d.support) fun r _ hr => ?_
    rw [Finsupp.mem_support_iff, not_not] at hr
    rw [hr, pow_zero]
  rw [hsub]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact (Real.rpow_natCast (x r) (d r)).symm

/-- Evaluation of `pderiv r (monomial d c)` at any point with `x r ≠ 0` in real-exponent fewnomial
form. -/
lemma eval_pderiv_monomial_eq_rpow {n : ℕ} (d : Fin n →₀ ℕ) (c : ℝ) (r : Fin n)
    {x : Fin n → ℝ} (hx : x r ≠ 0) :
    eval x (pderiv r (monomial d c)) =
      c * (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ) := by
  have hmul :
      x r * eval x (pderiv r (monomial d c)) =
        (d r : ℝ) * eval x (monomial d c) := by
    calc
      x r * eval x (pderiv r (monomial d c))
          = eval x (X r * pderiv r (monomial d c)) := by
            rw [map_mul, eval_X]
      _ = eval x (d r • monomial d c) := by
            rw [X_mul_pderiv_monomial]
      _ = (d r : ℝ) * eval x (monomial d c) := by
            rw [map_nsmul, nsmul_eq_mul]
  rw [eval_monomial_eq_rpow_prod d c x] at hmul
  calc
    eval x (pderiv r (monomial d c))
        = (x r)⁻¹ * (x r * eval x (pderiv r (monomial d c))) := by
          field_simp [hx]
    _ = (x r)⁻¹ * ((d r : ℝ) * (c * ∏ s : Fin n, (x s) ^ (d s : ℝ))) := by
          rw [hmul]
    _ = c * (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ) := by
          ring

/-- **Degree-independent `n + 1` positive zero bound for `MvPolynomial` circuits:** holds for
arbitrary polynomial degrees whenever the joint monomial support across `P 0, …, P (n - 1)` is
contained in a finset `S` of cardinality at most `n + 2`. -/
theorem ncard_nondegPosZeros_mvPolyCircuit_le {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin n →₀ ℕ)) (hsupp : ∀ i, (P i).support ⊆ S) (hcard : S.card ≤ n + 2) :
    (mvPolyNondegPosZeros P).Finite ∧ (mvPolyNondegPosZeros P).ncard ≤ n + 1 := by
  classical
  -- Phase 1: embed the support finset `S` into `Fin (n + 2)` to obtain a real-exponent circuit.
  let e : S ≃ Fin S.card := S.equivFin
  let dOf : Fin (n + 2) → (Fin n →₀ ℕ) := fun j =>
    if hj : j.val < S.card then (e.symm ⟨j.val, hj⟩).val else 0
  let Cmat : Fin n → Fin (n + 2) → ℝ := fun i j =>
    if hj : j.val < S.card then (P i).coeff (e.symm ⟨j.val, hj⟩).val else 0
  let α : Fin (n + 2) → Fin n → ℝ := fun j r => (dOf j r : ℝ)
  have hPi_sum : ∀ i : Fin n, P i = ∑ d ∈ S, monomial d ((P i).coeff d) := by
    intro i
    conv_lhs => rw [as_sum (P i)]
    refine Finset.sum_subset (hsupp i) fun d _ hd => ?_
    rw [notMem_support_iff] at hd
    rw [hd, monomial_zero]
  have hsum_eq : ∀ (f : (Fin n →₀ ℕ) → ℝ) (i : Fin n),
      (∑ d ∈ S, (P i).coeff d * f d) =
        ∑ j : Fin (n + 2), Cmat i j * f (dOf j) := by
    intro f i
    let emb : Fin S.card ↪ Fin (n + 2) := Fin.castLEEmb hcard
    have hsplit :
        (∑ j : Fin (n + 2), Cmat i j * f (dOf j)) =
          ∑ j ∈ Finset.univ.map emb, Cmat i j * f (dOf j) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      have hnot : ¬ j.val < S.card := by
        intro hlt
        apply hj
        rw [Finset.mem_map]
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp only [Cmat, hnot, ↓reduceDIte, zero_mul]
    rw [hsplit, Finset.sum_map]
    have hcoe :
        (∑ d ∈ S, (P i).coeff d * f d) = ∑ s : S, (P i).coeff s.val * f s.val :=
      (Finset.sum_coe_sort S fun d => (P i).coeff d * f d).symm
    rw [hcoe, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (emb k).val < S.card := k.isLt
    have hemb : (⟨(emb k).val, hk⟩ : Fin S.card) = k := Fin.ext rfl
    simp only [Cmat, dOf, hk, ↓reduceDIte, hemb]
  -- Phase 2: identify polynomial evaluations and Jacobians with the real-exponent circuit.
  have heval_eq : ∀ (x : Fin n → ℝ) (i : Fin n),
      eval x (P i) = ∑ j : Fin (n + 2), Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) := by
    intro x i
    rw [hPi_sum i, map_sum]
    have h1 :
        (∑ d ∈ S, eval x (monomial d ((P i).coeff d))) =
          ∑ d ∈ S, (P i).coeff d * ∏ r : Fin n, (x r) ^ (d r : ℝ) :=
      Finset.sum_congr rfl fun d _ => eval_monomial_eq_rpow_prod d ((P i).coeff d) x
    rw [h1]
    exact hsum_eq (fun d => ∏ r : Fin n, (x r) ^ (d r : ℝ)) i
  have hjac_eq : ∀ {x : Fin n → ℝ}, (∀ r, 0 < x r) →
      (jacobianMatrix P).map (eval x) = fewnomialJacMatrix Cmat α x := by
    intro x hx
    ext i r
    simp only [Matrix.map_apply, jacobianMatrix, fewnomialJacMatrix, Matrix.of_apply]
    rw [hPi_sum i, map_sum, map_sum]
    have h1 :
        (∑ d ∈ S, eval x (pderiv r (monomial d ((P i).coeff d)))) =
          ∑ d ∈ S, (P i).coeff d *
            ((d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval_pderiv_monomial_eq_rpow d ((P i).coeff d) r (hx r).ne']
      ring
    rw [h1, hsum_eq (fun d => (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ)) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [α]
    ring
  have hZ_eq : mvPolyNondegPosZeros P = fewnomialNondegPosZeros Cmat α := by
    ext x
    constructor
    · rintro ⟨hx_pos, hx_zero, hx_det⟩
      refine ⟨hx_pos, fun i => ?_, ?_⟩
      · rw [← heval_eq x i]
        exact hx_zero i
      · rw [← hjac_eq hx_pos]
        exact hx_det
    · rintro ⟨hx_pos, hx_zero, hx_det⟩
      refine ⟨hx_pos, fun i => ?_, ?_⟩
      · rw [heval_eq x i]
        exact hx_zero i
      · rw [hjac_eq hx_pos]
        exact hx_det
  rw [hZ_eq]
  exact ncard_nondegPosZeros_fewnomialCircuit_le hn Cmat α

end MvPolyCircuit

end Cslib.ForMathlib.MvPolynomial

end
