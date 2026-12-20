/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Polynomial

/-!
# Approximate isotropic position

Let `U : Matrix X (Fin d) ℝ` list `|X| = m` vectors `U x ∈ ℝᵈ` in *general position*: every `d`
of them are linearly independent, i.e. every `d × d` submatrix `U.submatrix e id` with
`e : Fin d ↪ X` is invertible. Forster's isotropic-position lemma [Forster, 2002][Forster2002],
in the form [Alon, Moran and Yehudayoff, Lemma 26][AlonMoranYehudayoff2016], says that some
invertible `B` puts them in isotropic position, `∑ₓ (B uₓ)(B uₓ)ᵀ / ‖B uₓ‖² = (m / d) I`.
Writing `A = ∑ₓ pₓ uₓ uₓᵀ` with `pₓ = 1 / ‖B uₓ‖²`, this is the statement that the *leverages*
`pₓ · uₓᵀ A⁻¹ uₓ` all equal `d / m` (they always sum to `d`, the trace of the identity).

`Matrix.exists_isotropic_weights` proves this up to an arbitrary `ε > 0`: for each `ε > 0` there
are positive weights `p` with `A = ∑ₓ pₓ uₓ uₓᵀ` positive definite and every leverage
`pₓ · uₓᵀ A⁻¹ uₓ ≤ d / m + ε`. This approximate form is what the applications (Forster's
sign-rank bound in `Cslib.Communication.Forster`) use; the exact (`ε = 0`) lemma, which
requires a compactness or minimizer-existence argument, is not formalized here.

The proof is a potential-function argument. With `A(t) = ∑ₓ exp(tₓ) uₓ uₓᵀ`, the function
`φ(t) = log det A(t) - (d / m) ∑ₓ tₓ` is bounded below: for each of the `m` cyclic windows
`e : Fin d ↪ X` the matrix `A(t)` dominates `∑ᵢ exp(t_{e i}) u_{e i} u_{e i}ᵀ`, whose determinant
is `det(U_e)² exp(∑ᵢ t_{e i})` (`Matrix.det_le_det_add_sum_smul_vecMulVec`), and the windows
cover every point `d` times. At a point `t` with `φ(t) < inf φ + δ²`, lowering one coordinate
`tₓ` by `δ` changes `det A` by the factor `1 + (e^{-δ} - 1) qₓ`, where `qₓ` is the leverage
(`Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec`, the matrix determinant lemma), and
near-minimality forces `qₓ < d / m + ε` for `δ = ε / (1 + d / m + ε)`.

General position is generic: `Matrix.eventually_det_submatrix_add_smul_ne_zero` shows that
perturbing `U` by `ε` times a Vandermonde-type matrix makes every `d × d` submatrix invertible
for all small `ε ≠ 0`, because each such determinant is a polynomial in `ε` whose top
coefficient is a nonzero Vandermonde determinant.

## Main results

* `Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec`: the matrix determinant lemma for
  `B + c • u vᵀ`.
* `Matrix.posDef_sum_smul_vecMulVec`: a positive combination of `uᵢ uᵢᵀ` over spanning vectors
  is positive definite.
* `Matrix.det_le_det_add_sum_smul_vecMulVec`: adding positive semidefinite rank-one terms to a
  positive definite matrix does not decrease the determinant.
* `Matrix.exists_isotropic_weights`: approximate isotropic position.
* `Matrix.eventually_det_submatrix_add_smul_ne_zero`: a generic perturbation is in general
  position.

## References

* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
-/

open Finset Filter Topology

public section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The bilinear form of a weighted sum of rank-one matrices `vᵢ vᵢᵀ`. -/
theorem dotProduct_sum_smul_vecMulVec_mulVec {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (c : ι → R) (v : ι → n → R) (u w : n → R) :
    u ⬝ᵥ ((∑ i ∈ s, c i • vecMulVec (v i) (v i)) *ᵥ w) =
      ∑ i ∈ s, c i * (v i ⬝ᵥ u) * (v i ⬝ᵥ w) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, vecMulVec_mulVec, dotProduct_smul,
    dotProduct_comm u (v _), smul_eq_mul, op_smul_eq_mul, mul_assoc]

omit [Fintype n] in
/-- A weighted sum of rank-one matrices `wᵢ • vᵢ vᵢᵀ` over `Fin d` is `Wᵀ (diagonal w) W`, where
`W` has rows `vᵢ`. -/
theorem sum_smul_vecMulVec_eq_transpose_mul_diagonal_mul {R : Type*} [CommSemiring R] {d : ℕ}
    (w : Fin d → R) (W : Matrix (Fin d) n R) :
    ∑ i, w i • vecMulVec (W i) (W i) = Wᵀ * diagonal w * W := by
  ext j k
  simp [Matrix.sum_apply, Matrix.mul_apply, diagonal_apply, vecMulVec_apply, mul_assoc,
    mul_comm (W _ j)]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix determinant lemma** for a rank-one update written with `vecMulVec`:
`det (B + c • u vᵀ) = det B · (1 + c · vᵀ B⁻¹ u)` for invertible `B`. -/
theorem det_add_smul_vecMulVec {R : Type*} [CommRing R] {B : Matrix n n R} (hB : IsUnit B.det)
    (c : R) (u v : n → R) :
    (B + c • vecMulVec u v).det = B.det * (1 + c * (v ⬝ᵥ (B⁻¹ *ᵥ u))) := by
  rw [show c • vecMulVec u v = replicateCol (Fin 1) (c • u) * replicateRow (Fin 1) v from
      ext fun _ _ => by simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc]]
  refine (det_add_replicateCol_mul_replicateRow hB (c • u) v).trans ?_
  simp [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, mulVec, mul_sum]

end Cslib.ForMathlib.Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A positive combination of the rank-one matrices `vᵢ vᵢᵀ` is positive definite when the `vᵢ`
span `ℝⁿ`, i.e. only the zero vector is orthogonal to all of them. -/
theorem posDef_sum_smul_vecMulVec {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 < c i) (v : ι → n → ℝ)
    (hv : ∀ w : n → ℝ, (∀ i ∈ s, v i ⬝ᵥ w = 0) → w = 0) :
    (∑ i ∈ s, c i • vecMulVec (v i) (v i)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (posSemidef_sum s fun i hi => by
    simpa using (posSemidef_vecMulVec_self_star (v i)).smul (hc i hi).le).isHermitian fun w hw => ?_
  rw [star_trivial, dotProduct_sum_smul_vecMulVec_mulVec]
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, v i ⬝ᵥ w ≠ 0 :=
    by_contra fun h => hw (hv w fun i hi => by_contra fun hne => h ⟨i, hi, hne⟩)
  simp_rw [mul_assoc]
  exact sum_pos' (fun j hj => mul_nonneg (hc j hj).le (mul_self_nonneg _))
    ⟨i, hi, mul_pos (hc i hi) (mul_self_pos.mpr hne)⟩

/-- Adding nonnegative multiples of rank-one matrices `vᵢ vᵢᵀ` to a positive definite matrix
does not decrease its determinant. -/
theorem det_le_det_add_sum_smul_vecMulVec {ι : Type*} (s : Finset ι) {B : Matrix n n ℝ}
    (hB : B.PosDef) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (v : ι → n → ℝ) :
    B.det ≤ (B + ∑ i ∈ s, c i • vecMulVec (v i) (v i)).det := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, ← add_assoc]
    refine le_trans ?_ (ih (hB.add_posSemidef (by
      simpa using (posSemidef_vecMulVec_self_star (v a)).smul (hc a (mem_insert_self a s))))
      fun i hi => hc i (mem_insert_of_mem hi))
    rw [Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec hB.det_pos.ne'.isUnit]
    exact le_mul_of_one_le_right hB.det_pos.le (le_add_of_nonneg_right (mul_nonneg
      (hc a (mem_insert_self a s))
      (by simpa using hB.inv.posSemidef.dotProduct_mulVec_nonneg (v a))))

/-- **One window bounds `log det` below.** If the rows of `U` indexed by a window `e` are linearly
independent, then `log det(U_e)² + ∑ᵢ t_{e i} ≤ log det (∑ₓ exp(tₓ) uₓ uₓᵀ)`: the window's own
terms have determinant `det(U_e)² exp(∑ᵢ t_{e i})`, and the remaining terms do not decrease it. -/
private theorem log_det_submatrix_sq_add_sum_le {X : Type*} [Fintype X] {d : ℕ}
    (U : Matrix X (Fin d) ℝ) (t : X → ℝ) (e : Fin d ↪ X) (hUe : (U.submatrix e id).det ≠ 0) :
    Real.log ((U.submatrix e id).det ^ 2) + ∑ i, t (e i) ≤
      Real.log (∑ x, Real.exp (t x) • vecMulVec (U x) (U x)).det := by
  classical
  rw [← sum_add_sum_compl (univ.map e), sum_map, ← Real.log_exp (∑ i, t (e i)),
    ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
  refine Real.log_le_log (by positivity) ((le_of_eq ?_).trans
    (det_le_det_add_sum_smul_vecMulVec (univ.map e)ᶜ (posDef_sum_smul_vecMulVec univ
      (fun i => Real.exp (t (e i))) (fun _ _ => Real.exp_pos _) (U.submatrix e id) fun w hw =>
        eq_zero_of_mulVec_eq_zero hUe (funext fun i => hw i (mem_univ _)))
      (fun x => Real.exp (t x)) (fun _ _ => (Real.exp_pos _).le) U))
  rw [sum_smul_vecMulVec_eq_transpose_mul_diagonal_mul, det_mul, det_mul, det_transpose,
    det_diagonal, Real.exp_sum, mul_right_comm, ← sq]

/-- **The potential is bounded below.** For rows in general position with `d ≤ m = |X|`, the
potential `log det (∑ₓ exp(tₓ) uₓ uₓᵀ) - (d / m) ∑ₓ tₓ` is bounded below: averaging the window bound
`log_det_submatrix_sq_add_sum_le` over the `m` cyclic windows `x ↦ x + k`, which cover every point
exactly `d` times. -/
private theorem exists_le_log_det_sub {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (U : Matrix X (Fin d) ℝ) (hU : ∀ e : Fin d ↪ X, (U.submatrix e id).det ≠ 0)
    (hd : d ≤ Fintype.card X) :
    BddBelow (Set.range fun t : X → ℝ =>
      Real.log (∑ x, Real.exp (t x) • vecMulVec (U x) (U x)).det -
        d / Fintype.card X * ∑ x, t x) := by
  set m := Fintype.card X
  have : NeZero m := ⟨Fintype.card_pos.ne'⟩
  let σ := Fintype.equivFin X
  let e (k : Fin m) : Fin d ↪ X := ⟨fun i => σ.symm (k + Fin.castLE hd i), fun i j h =>
    Fin.castLE_injective hd (add_left_cancel (σ.symm.injective h))⟩
  refine ⟨(∑ k, Real.log ((U.submatrix (e k) id).det ^ 2)) / m, Set.forall_mem_range.2 fun t => ?_⟩
  have hsum := sum_le_sum fun k (_ : k ∈ univ) =>
    log_det_submatrix_sq_add_sum_le U t (e k) (hU (e k))
  rw [sum_add_distrib, sum_comm (f := fun k i => t (e k i))] at hsum
  simp only [show ∀ i : Fin d, ∑ k : Fin m, t (e k i) = ∑ x, t x from fun i =>
    (Fintype.sum_equiv (Equiv.addRight (Fin.castLE hd i)) _ _ fun _ => rfl).trans
      (σ.symm.sum_comp _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ (by positivity), sub_mul, mul_right_comm (d / m : ℝ),
    div_mul_cancel₀ _ (by positivity)]
  linarith

/-- **Approximate isotropic position** (Forster's lemma up to `ε`). If the `m = |X|` rows of
`U : Matrix X (Fin d) ℝ` are in general position (every `d × d` submatrix is invertible) and
`d ≤ m`, then for every `ε > 0` there are positive weights `p` such that
`A = ∑ₓ pₓ • uₓ uₓᵀ` is positive definite and every leverage `pₓ · uₓᵀ A⁻¹ uₓ` is at most
`d / m + ε`. The exact (`ε = 0`) statement is [Alon, Moran and Yehudayoff, Lemma 26]
[AlonMoranYehudayoff2016], due to [Forster][Forster2002]; this approximate form suffices for
Forster's sign-rank bound. -/
theorem exists_isotropic_weights {X : Type*} [Fintype X] {d : ℕ} (U : Matrix X (Fin d) ℝ)
    (hU : ∀ e : Fin d ↪ X, (U.submatrix e id).det ≠ 0) (hd : d ≤ Fintype.card X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : X → ℝ, (∀ x, 0 < p x) ∧ (∑ x, p x • vecMulVec (U x) (U x)).PosDef ∧
      ∀ x, p x * (U x ⬝ᵥ ((∑ z, p z • vecMulVec (U z) (U z))⁻¹ *ᵥ U x)) ≤
        d / Fintype.card X + ε := by
  classical
  let A (t : X → ℝ) := ∑ x, Real.exp (t x) • vecMulVec (U x) (U x)
  have hApd t : (A t).PosDef := posDef_sum_smul_vecMulVec univ _ (fun _ _ => Real.exp_pos _) U
    fun w hw => let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (by simpa using hd)
      eq_zero_of_mulVec_eq_zero (hU e) (funext fun i => hw (e i) (mem_univ _))
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨fun _ => 1, fun _ => one_pos, by simpa [A] using hApd 0, isEmptyElim⟩
  set r : ℝ := d / Fintype.card X
  set φ : (X → ℝ) → ℝ := fun t => Real.log (A t).det - r * ∑ x, t x
  set δ : ℝ := ε / (1 + r + ε)
  obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf φ) (by positivity : 0 < δ ^ 2))
  refine ⟨fun x => Real.exp (t x), fun _ => Real.exp_pos _, hApd t, fun x => ?_⟩
  set q := Real.exp (t x) * (U x ⬝ᵥ (A t)⁻¹ *ᵥ U x)
  set t' := Function.update t x (t x - δ)
  have hdet' : (A t').det = (A t).det * (1 + (Real.exp (-δ) - 1) * q) := by
    rw [show A t' = _ from sum_apply_update_eq_add_sub_of_mem (mem_univ x)
        (fun z s => Real.exp s • vecMulVec (U z) (U z)) t _, ← sub_smul,
      Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec (hApd t).det_pos.ne'.isUnit,
      sub_eq_add_neg (t x), Real.exp_add]
    ring
  have hy := pos_of_mul_pos_right (hdet' ▸ (hApd t').det_pos) (hApd t).det_pos.le
  have hinf : (⨅ t, φ t) ≤ φ t' := ciInf_le (exists_le_log_det_sub U hU hd) t'
  simp only [φ, hdet', Real.log_mul (hApd t).det_pos.ne' hy.ne', t',
    sum_apply_update_eq_add_sub_of_mem (mem_univ x) (fun _ s => s) t (t x - δ)] at hinf
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (Real.exp_nonneg (-δ))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hexp
  have hq' : q ≤ (r + δ) * (1 + δ) := by
    nlinarith [show 0 < δ by positivity, mul_lt_mul_of_pos_left
      (by linarith [Real.log_le_sub_one_of_pos hy] : -δ ^ 2 < (Real.exp (-δ) - 1) * q + r * δ)
      (by positivity : 0 < 1 + δ), mul_le_mul_of_nonneg_right
        (by linarith : (1 + δ) * (Real.exp (-δ) - 1) ≤ -δ) (mul_nonneg (Real.exp_pos (t x)).le
        (by simpa using (hApd t).inv.posSemidef.dotProduct_mulVec_nonneg (U x)))]
  nlinarith [show 0 < δ by positivity, div_mul_cancel₀ ε (by positivity : 1 + r + ε ≠ 0),
    div_lt_self hε (by linarith [show 0 ≤ r by positivity] : 1 < 1 + r + ε)]

/-- **General position is generic.** For any `U : Matrix X (Fin d) ℝ` there is a matrix `W` such
that for all sufficiently small `ε ≠ 0` every `d × d` submatrix of `U + ε • W` is invertible.
(`W` has rows `(1, k, k², …)` for distinct `k`, so each such determinant is a polynomial in `ε`
with a nonzero Vandermonde leading coefficient.) -/
theorem eventually_det_submatrix_add_smul_ne_zero {X : Type*} [Finite X] {d : ℕ}
    (U : Matrix X (Fin d) ℝ) :
    ∃ W : Matrix X (Fin d) ℝ,
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ e : Fin d ↪ X, ((U + ε • W).submatrix e id).det ≠ 0 := by
  classical
  have := Fintype.ofFinite X
  let σ := Fintype.equivFin X
  refine ⟨fun x j => ((σ x : ℕ) : ℝ) ^ (j : ℕ), eventually_all.2 fun e => ?_⟩
  let W : Matrix (Fin d) (Fin d) ℝ := vandermonde fun i => ((σ (e i) : ℕ) : ℝ)
  have hP : (det ((Polynomial.X : Polynomial ℝ) • W.map Polynomial.C +
      (U.submatrix e id).map Polynomial.C)) ≠ 0 := fun h =>
    (det_vandermonde_ne_zero_iff.2 fun i j h =>
      e.injective (σ.injective (Fin.ext (Nat.cast_injective h)))) <| by
      simpa [h, eq_comm] using Polynomial.coeff_det_X_add_C_card W (U.submatrix e id)
  refine ((Polynomial.eventually_eval_ne_zero_cofinite hP).filter_mono
    (nhdsNE_le_cofinite 0)).mono fun ε hε => ?_
  rwa [← Polynomial.coe_evalRingHom, RingHom.map_det, add_comm,
    show (Polynomial.evalRingHom ε).mapMatrix _ =
        (U + ε • (Matrix.of fun x (j : Fin d) => ((σ x : ℕ) : ℝ) ^ (j : ℕ))).submatrix e id from
      ext fun i j => by simp [W]] at hε

end Matrix

end
