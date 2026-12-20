/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Quadratically penalized Lovász-theta invariant and Frank–Wolfe approximation

This module provides the analytic and invariant-level foundation toward É. Tardos's exponential
monotone-vs-`P` circuit separation [Tardos1988, pp. 141–142]. It defines an ellipsoid-free,
pure-integer-approximable monotone graph invariant `penalizedTheta` sandwiched between the clique
number `ω(G)` and `χ(G) + 1/16`, together with a deterministic matrix-power linear maximization
oracle, diagonal-dominance integer PSD rounding, and triangular-weighted Frank–Wolfe convergence
[FrankWolfe1956]. It does not formalize the polynomial-time Turing-machine implementation or the
monotone circuit lower-bound bridge to Tardos's separation, which live in subsequent modules.

Rather than running Grötschel–Lovász–Schrijver's ellipsoid method
[GrotschelLovaszSchrijver1988, Section 9.3] on exact Lovász `ϑ(Ḡ)`
[Lovasz1979Shannon, Section III], we maximize the concave quadratic penalty objective

`penalizedObj G X = ∑ i j, X i j - (4 n^4) * ∑_{i ≠ j, ¬G.Adj i j} (X i j)^2`

over the real spectraplex `IsSpectraplex X` (`X.PosSemidef ∧ X.trace = 1`).

1. **Clique–coloring sandwich and monotonicity:**
   * `clique_le_penalizedTheta`: every `k`-clique `S` gives `(1/k) • 1_S 1_Sᵀ` with zero penalty,
     so `k ≤ penalizedTheta G`.
   * `penalizedTheta_le_colorable`: for every proper `r`-coloring, the elementary
     positive-semidefinite identity `r ∑_a u_aᵀ X u_a - 1ᵀ X 1 ≥ 0` and completing the square on
     same-color off-diagonal pairs yield `penalizedTheta G ≤ r + 1/16`.
   * `penalizedTheta_mono`: adding edges only removes penalty terms, so
     `G ≤ H → penalizedTheta G ≤ penalizedTheta H`.
2. **Exact-power linear maximization oracle (`lmo_power_spec`):** for symmetric `A` with
   `‖A‖_F ≤ M` and `A.trace = n`, shifting `B = A + M • 1` and taking the normalized `2 ^ r`-th
   matrix power `Y = B^(2^r) / Tr(B^(2^r))` gives `IsSpectraplex Y` and
   `⟨A, Z⟩ - ⟨A, Y⟩ ≤ 2 n M / (2^r + 1)` for every `Z` in the spectraplex, proved via
   `Matrix.IsHermitian.spectral_theorem` and the elementary telescoping bound
   `(2^r + 1) x^(2^r) (1 - x) ≤ 1 - x^(2^r + 1) ≤ 1`.
3. **Diagonal-dominance integer PSD rounding (`roundIntMatrix_spec`):** flooring each entry of
   `D • P / Tr(P)` (`D = 384 n^9`), adding `n` to every diagonal entry, and adding the nonnegative
   slack `s = (D + n^2) - Tr(Q) < n` to `(0, 0)` yields a diagonally dominant error `Δ ≽ 0`, so
   `Q' / (D + n^2)` stays strictly inside the spectraplex with entrywise error `≤ 4 n^2 / D`.
4. **Triangular-weighted Frank–Wolfe convergence (`frankWolfe_gap_lt`):** using step size
   `γ_{t+1} = (t + 2) / triWeight (t + 1) = 2 / (t + 3)` and `T = 512 n^6` iterations with
   `δ ≤ 1 / (4 n^2)` LMO error gives `penalizedTheta G - penalizedObj G X_T < 1 / (2 n^2)`.

## Main definitions

* `Cslib.Circuits.Monotone.Tardos.penaltyCoeff`,
  `Cslib.Circuits.Monotone.Tardos.shiftCoeff`,
  `Cslib.Circuits.Monotone.Tardos.powerSteps`,
  `Cslib.Circuits.Monotone.Tardos.roundScale`,
  `Cslib.Circuits.Monotone.Tardos.roundDenom`,
  `Cslib.Circuits.Monotone.Tardos.fwSteps`,
  `Cslib.Circuits.Monotone.Tardos.triWeight`: explicit polynomial parameter schedule.
* `Cslib.Circuits.Monotone.Tardos.IsSpectraplex`,
  `Cslib.Circuits.Monotone.Tardos.matInner`,
  `Cslib.Circuits.Monotone.Tardos.frobSq`,
  `Cslib.Circuits.Monotone.Tardos.penalizedObj`,
  `Cslib.Circuits.Monotone.Tardos.penalizedGrad`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta`: the spectraplex and penalized Lovász-theta
  invariant.
* `Cslib.Circuits.Monotone.Tardos.roundBaseInt`,
  `Cslib.Circuits.Monotone.Tardos.roundIntMatrix`: diagonal-dominance integer PSD rounding.

## Main results

* `Cslib.Circuits.Monotone.Tardos.clique_le_penalizedTheta`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta_le_colorable`,
  `Cslib.Circuits.Monotone.Tardos.penalizedTheta_mono`: clique–coloring sandwich and monotonicity.
* `Cslib.Circuits.Monotone.Tardos.lmo_power_spec`: deterministic matrix-power LMO bound.
* `Cslib.Circuits.Monotone.Tardos.roundIntMatrix_spec`: exact spectraplex preservation and error
  bound for integer rounding.
* `Cslib.Circuits.Monotone.Tardos.rounded_power_lmo_gap`: combined integer power-LMO and rounding
  gap bound (`≤ 1 / (4 n^2)`).
* `Cslib.Circuits.Monotone.Tardos.frankWolfe_gap_lt`: `< 1 / (2 n^2)` Frank–Wolfe suboptimality
  after `fwSteps n` iterations.

## References

* [M. Frank, P. Wolfe, *An Algorithm for Quadratic Programming*, Naval Research Logistics
  Quarterly 3(1–2), 1956, pp. 95–110][FrankWolfe1956]
* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Section 9.3][GrotschelLovaszSchrijver1988]
* [L. Lovász, *On the Shannon Capacity of a Graph*, Section III][Lovasz1979Shannon]
* [É. Tardos, *The Gap Between Monotone and Non-Monotone Circuit Complexity is Exponential*,
  Combinatorica 8(1), 1988, pp. 141–142][Tardos1988]
-/

public section

namespace Cslib.Circuits.Monotone.Tardos

open Matrix Finset

/-! ### Explicit polynomial parameter schedule -/

/-- Quadratic non-edge penalty coefficient `λ = 4 * n ^ 4`. -/
@[expose] def penaltyCoeff (n : ℕ) : ℕ := 4 * n ^ 4

/-- Frobenius-norm shift `M = 12 * n ^ 4` making `G + M • 1` positive semidefinite. -/
@[expose] def shiftCoeff (n : ℕ) : ℕ := 12 * n ^ 4

/-- Number of matrix squarings `r = ⌈log₂ (192 * n ^ 7)⌉` for the power-method LMO. -/
@[expose] def powerSteps (n : ℕ) : ℕ := Nat.clog 2 (192 * n ^ 7)

/-- Pre-shift integer rounding grid `D = 384 * n ^ 9`. -/
@[expose] def roundScale (n : ℕ) : ℕ := 384 * n ^ 9

/-- Exact fixed denominator `D' = D + n ^ 2 = 384 * n ^ 9 + n ^ 2` of rounded PSD matrices. -/
@[expose] def roundDenom (n : ℕ) : ℕ := roundScale n + n ^ 2

/-- Number of Frank–Wolfe iterations `T = 512 * n ^ 6`. -/
@[expose] def fwSteps (n : ℕ) : ℕ := 512 * n ^ 6

/-- Triangular cumulative weight `S_t = (t + 1) * (t + 2) / 2` for Frank–Wolfe iterates. -/
@[expose] def triWeight (t : ℕ) : ℕ := (t + 1) * (t + 2) / 2

theorem triWeight_succ (t : ℕ) : triWeight (t + 1) = triWeight t + (t + 2) := by
  rw [triWeight, triWeight,
    show (t + 1 + 1) * (t + 1 + 2) = (t + 1) * (t + 2) + (t + 2) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide)]

theorem triWeight_pos (t : ℕ) : 0 < triWeight t :=
  Nat.div_pos (Nat.mul_le_mul (Nat.succ_pos t) (show 2 ≤ t + 2 by omega)) (by decide)

private theorem two_mul_triWeight (t : ℕ) : 2 * triWeight t = (t + 1) * (t + 2) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self (t + 1)).two_dvd

private theorem roundScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < roundScale n := by
  unfold roundScale
  positivity

theorem roundDenom_pos {n : ℕ} (hn : 1 ≤ n) : 0 < roundDenom n := by
  unfold roundDenom roundScale
  positivity

/-! ### Spectraplex, inner product, and penalized Lovász objective -/

/-- The real spectraplex: symmetric positive semidefinite matrices of trace `1`. -/
@[expose] def IsSpectraplex {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1

/-- Frobenius inner product `⟨A, B⟩ = ∑ i j, A i j * B i j`. -/
@[expose] def matInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i j, (A i j)^2`. -/
@[expose] def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matInner A A

/-- Quadratic penalty term `Q_G(H) = λ * ∑_{i ≠ j, ¬G.Adj i j} (H i j)^2`. -/
private noncomputable def penaltyQuad {n : ℕ} (G : SimpleGraph (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open scoped Classical in
  (penaltyCoeff n : ℝ) *
    ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ¬ G.Adj i j then H i j ^ 2 else 0

/-- Penalized Lovász-theta objective `F_G(X) = ∑ i j, X i j - Q_G(X)`. -/
noncomputable def penalizedObj {n : ℕ} (G : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, X i j) - penaltyQuad G X

/-- Exact gradient matrix `∇F_G(X)` of `penalizedObj G` at `X`. -/
noncomputable def penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  open scoped Classical in
  Matrix.of fun i j =>
    if i ≠ j ∧ ¬ G.Adj i j then 1 - 2 * (penaltyCoeff n : ℝ) * X i j else 1

/-- Monotone graph invariant `Φ(G) = sup { penalizedObj G X | IsSpectraplex X }`. -/
noncomputable def penalizedTheta {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (penalizedObj G '' {X | IsSpectraplex X})

/-- Diagonal entries of `penalizedGrad G X` are `1`. -/
theorem penalizedGrad_apply_diag {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    penalizedGrad G X i i = 1 := by
  simp [penalizedGrad]

/-- Edge entries of `penalizedGrad G X` are `1`. -/
theorem penalizedGrad_apply_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    penalizedGrad G X i j = 1 := by
  simp [penalizedGrad, hadj]

/-- Off-diagonal non-edge entries of `penalizedGrad G X` are `1 - 2 * penaltyCoeff n * X i j`. -/
theorem penalizedGrad_apply_nonEdge {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hne : i ≠ j) (hnot : ¬ G.Adj i j) :
    penalizedGrad G X i j = 1 - 2 * (penaltyCoeff n : ℝ) * X i j := by
  simp [penalizedGrad, hne, hnot]

/-- Explicit formula for `penalizedObj G X` when `G.Adj` is decidable. -/
theorem penalizedObj_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (Fin n) (Fin n) ℝ) :
    penalizedObj G X =
      (∑ i : Fin n, ∑ j : Fin n, X i j) -
        (penaltyCoeff n : ℝ) *
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ¬ G.Adj i j then X i j ^ 2 else 0 := by
  unfold penalizedObj penaltyQuad
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ ¬ G.Adj i j <;> simp [h]

/-! ### Elementary spectraplex and Frobenius bounds -/

private theorem matInner_eq_trace_transpose_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = (Aᵀ * B).trace := by
  simp only [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem matInner_eq_trace_mul_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℝ) :
    matInner A B = (A * B).trace := by
  rw [matInner_eq_trace_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

private theorem matInner_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matInner A (B - C) = matInner A B - matInner A C := by
  simp only [matInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem matInner_smul_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matInner A (c • B) = c * matInner A B := by
  sum_ring [matInner, Matrix.smul_apply, smul_eq_mul]

private theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq A := by
  unfold frobSq matInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem matInner_sq_le_frobSq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matInner A B) ^ 2 ≤ frobSq A * frobSq B := by
  have htr (X Y : Matrix (Fin n) (Fin n) ℝ) : matInner X Y = (X * Yᵀ).trace := by
    rw [matInner_eq_trace_transpose_mul, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  simpa only [frobSq, htr, RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.sq_re_trace_mul_conjTranspose_le A B

private theorem abs_matInner_le_of_sq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : frobSq A ≤ a ^ 2) (hB : frobSq B ≤ b ^ 2) :
    |matInner A B| ≤ a * b := by
  have hsq : |matInner A B| ^ 2 ≤ (a * b) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact (matInner_sq_le_frobSq A B).trans (mul_le_mul hA hB (frobSq_nonneg B) (sq_nonneg a))
  nlinarith [abs_nonneg (matInner A B), mul_nonneg ha hb]

/-- For every real PSD matrix `X`, each `2 × 2` principal minor is nonnegative:
`(X i j)^2 ≤ X i i * X j j`. -/
private theorem posSemidef_entry_sq_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (i j : Fin n) : X i j ^ 2 ≤ X i i * X j j := by
  obtain ⟨w, hw⟩ := hX.exists_gram_vectors (Equiv.refl _)
  rw [← hw i j, ← hw i i, ← hw j j, sq]
  exact real_inner_mul_inner_self_le (w i) (w j)

/-- Every matrix in the spectraplex has `‖X‖_F^2 ≤ 1`. -/
private theorem isSpectraplex_frobSq_le_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSpectraplex X) : frobSq X ≤ 1 := by
  calc frobSq X = ∑ i : Fin n, ∑ j : Fin n, X i j ^ 2 := by simp [frobSq, matInner, sq]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, X i i * X j j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => posSemidef_entry_sq_le hX.1 i j
    _ = X.trace * X.trace := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
    _ = 1 := by rw [hX.2, mul_one]

/-- Every entry of a spectraplex matrix has absolute value at most `1`. -/
private theorem isSpectraplex_abs_entry_le_one {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSpectraplex X) (i j : Fin n) : |X i j| ≤ 1 := by
  have hdiag (k : Fin n) : X k k ≤ 1 :=
    hX.2 ▸ Finset.single_le_sum (f := fun m => X m m) (fun _ _ => hX.1.diag_nonneg)
      (Finset.mem_univ k)
  nlinarith [posSemidef_entry_sq_le hX.1 i j, sq_abs (X i j), abs_nonneg (X i j),
    hX.1.diag_nonneg (i := i), hX.1.diag_nonneg (i := j), hdiag i, hdiag j]

/-- The scaled identity `(1 / n) • 1` belongs to the spectraplex whenever `n ≥ 1`. -/
theorem isSpectraplex_inv_smul_one {n : ℕ} (hn : 1 ≤ n) :
    IsSpectraplex ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp [hn'.ne']

/-- The spectraplex is convex. -/
theorem isSpectraplex_convex_comb {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hX : IsSpectraplex X) (hY : IsSpectraplex Y) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsSpectraplex ((1 - γ) • X + γ • Y) := by
  refine ⟨(hX.1.smul (by linarith)).add (hY.1.smul hγ0), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2, smul_eq_mul, smul_eq_mul]
  ring

private theorem penalizedObj_inv_smul_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    penalizedObj G ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  classical
  have hpen : penaltyQuad G ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 :=
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      split_ifs with h
      · simp [h.1]
      · rfl)
  simp only [penalizedObj, hpen, sub_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hn).ne']

private theorem penalizedTheta_zero (G : SimpleGraph (Fin 0)) : penalizedTheta G = 0 := by
  have hempty : {X : Matrix (Fin 0) (Fin 0) ℝ | IsSpectraplex X} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hX => by simpa [Matrix.trace] using hX.2
  simp [penalizedTheta, hempty]

/-! ### Clique–coloring sandwich and monotonicity for `penalizedTheta` -/

/-- Elementary PSD Cauchy–Schwarz over a partition of vectors `u : Fin r → Fin n → ℝ`:
`(∑ a, u a)ᵀ X (∑ a, u a) ≤ r * ∑ a, (u a)ᵀ X (u a)`. -/
private theorem sum_dotProduct_mulVec_le {n r : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (u : Fin r → Fin n → ℝ) :
    (∑ a : Fin r, u a) ⬝ᵥ X *ᵥ (∑ a : Fin r, u a) ≤
      (r : ℝ) * ∑ a : Fin r, u a ⬝ᵥ X *ᵥ u a := by
  have hdiff : 0 ≤ ∑ a : Fin r, ∑ b : Fin r, (u a - u b) ⬝ᵥ X *ᵥ (u a - u b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      simpa [star_trivial] using hX.dotProduct_mulVec_nonneg (u a - u b)
  have hexpand : ∑ a : Fin r, ∑ b : Fin r, (u a - u b) ⬝ᵥ X *ᵥ (u a - u b) =
      2 * ((r : ℝ) * ∑ a : Fin r, u a ⬝ᵥ X *ᵥ u a -
        (∑ a : Fin r, u a) ⬝ᵥ X *ᵥ (∑ a : Fin r, u a)) := by
    have hswap : ∑ a : Fin r, ∑ b : Fin r, u b ⬝ᵥ X *ᵥ u a =
        ∑ a : Fin r, ∑ b : Fin r, u a ⬝ᵥ X *ᵥ u b := Finset.sum_comm
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, hswap]
    sum_ring [Matrix.mulVec_sum, dotProduct_sum, sum_dotProduct, Finset.card_univ,
      Fintype.card_fin]
  linarith

private theorem sum_color_indicators_quad {n r : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → Fin r) :
    (∑ a : Fin r, (fun i => if c i = a then (1 : ℝ) else 0) ⬝ᵥ
        X *ᵥ (fun i => if c i = a then (1 : ℝ) else 0)) =
      X.trace + ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ c i = c j then X i j else 0 := by
  have hclass : (∑ a : Fin r, (fun i => if c i = a then (1 : ℝ) else 0) ⬝ᵥ
        X *ᵥ (fun i => if c i = a then (1 : ℝ) else 0)) =
      ∑ i : Fin n, ∑ j : Fin n, if c i = c j then X i j else 0 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun j _ => by simp [ite_mul, mul_ite, eq_comm]
  rw [hclass, Matrix.trace, show ∑ i : Fin n, Matrix.diag X i =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then X i j else 0 by simp [Matrix.diag],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]).trans
      Finset.sum_add_distrib

/-- Coloring upper bound on `penalizedObj`: if `G` is `r`-colorable, then every spectraplex
matrix `X` has `penalizedObj G X ≤ r + 1 / 16`. -/
private theorem penalizedObj_le_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) (hcol : G.Colorable r) :
    penalizedObj G X ≤ (r : ℝ) + 1 / 16 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hX.2 (by simp [Matrix.trace])
  by_cases hrn : r ≤ n
  · obtain ⟨c⟩ := hcol
    have hpsd := sum_dotProduct_mulVec_le hX.1 (fun a i => if c i = a then (1 : ℝ) else 0)
    rw [show (∑ a : Fin r, fun i => if c i = a then (1 : ℝ) else 0) = fun _ => 1 from
        funext fun _ => by simp,
      show (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ X *ᵥ (fun _ : Fin n => (1 : ℝ)) =
        ∑ i : Fin n, ∑ j : Fin n, X i j by simp [dotProduct, mulVec],
      sum_color_indicators_quad X c, hX.2, mul_add, mul_one] at hpsd
    have hlam_pos : (0 : ℝ) < penaltyCoeff n := by
      unfold penaltyCoeff
      positivity
    have hnn : (0 : ℝ) ≤ (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) := by positivity
    have hpen_le :
        (r : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ c i = c j then X i j else 0) -
          penaltyQuad G X ≤ 1 / 16 := by
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) := by
            simp only [penaltyQuad, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs with h1 h2
            · rw [le_div_iff₀' (by positivity)]
              nlinarith [sq_nonneg (2 * (penaltyCoeff n : ℝ) * X i j - (r : ℝ))]
            · exact absurd ⟨h1.1, fun hadj => c.valid hadj h1.2⟩ h2
            · linarith [mul_nonneg hlam_pos.le (sq_nonneg (X i j))]
            · simpa using hnn
        _ = (n : ℝ) ^ 2 * (r : ℝ) ^ 2 / (4 * (penaltyCoeff n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ 1 / 16 := by
            rw [div_le_iff₀ (by positivity)]
            unfold penaltyCoeff
            push_cast
            nlinarith [show (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 by exact_mod_cast Nat.pow_le_pow_left hrn 2,
              sq_nonneg ((n : ℝ) ^ 2)]
    unfold penalizedObj
    linarith
  · exact (penalizedObj_le_colorable hX ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩).trans
      (add_le_add (Nat.cast_le.mpr (Nat.le_of_not_ge hrn)) le_rfl)

/-- `penalizedObj G` is bounded above on the spectraplex (by `n + 1 / 16`). -/
private theorem penalizedObj_bddAbove {n : ℕ} (G : SimpleGraph (Fin n)) :
    BddAbove (penalizedObj G '' {X | IsSpectraplex X}) :=
  ⟨(n : ℝ) + 1 / 16, by
    rintro _ ⟨X, hX, rfl⟩
    exact penalizedObj_le_colorable hX ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩

/-- Every spectraplex matrix evaluates to at most `penalizedTheta G`. -/
theorem penalizedObj_le_penalizedTheta {n : ℕ} (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) :
    penalizedObj G X ≤ penalizedTheta G :=
  le_csSup (penalizedObj_bddAbove G) ⟨X, hX, rfl⟩

/-- Coloring upper bound on `penalizedTheta`: every `r`-colorable graph on `Fin n` satisfies
`penalizedTheta G ≤ r + 1 / 16`. -/
theorem penalizedTheta_le_colorable {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable r) :
    penalizedTheta G ≤ (r : ℝ) + 1 / 16 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [penalizedTheta_zero]
    positivity
  · refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    exact penalizedObj_le_colorable hX hcol

/-- Clique lower bound on `penalizedTheta`: if `G` contains a `k`-clique, then
`k ≤ penalizedTheta G`. -/
theorem clique_le_penalizedTheta {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hcliq : ∃ s : Finset (Fin n), G.IsNClique k s) :
    (k : ℝ) ≤ penalizedTheta G := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [penalizedTheta_zero]
    · rw [Nat.cast_zero]
      linarith [penalizedObj_inv_smul_one hn G,
        penalizedObj_le_penalizedTheta G (isSpectraplex_inv_smul_one hn)]
  · obtain ⟨s, hs⟩ := hcliq
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    let v : Fin n → ℝ := fun i => if i ∈ s then 1 else 0
    let X : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • Matrix.vecMulVec v (star v)
    have hXspec : IsSpectraplex X :=
      ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity), by
        rw [Matrix.trace_smul, smul_eq_mul,
          show (Matrix.vecMulVec v (star v)).trace = (k : ℝ) by
            simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, v, hs.card_eq]]
        field_simp [hk'.ne']⟩
    have hpen0 : penaltyQuad G X = 0 :=
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with hij
        · simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, v]
          split_ifs with hi hj
          · exact absurd (hs.isClique hi hj hij.1) hij.2
          all_goals simp
        · rfl)
    have hobj : penalizedObj G X = (k : ℝ) := by
      rw [penalizedObj, hpen0, sub_zero]
      simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, v, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hs.card_eq]
      field_simp [hk'.ne']
    exact hobj ▸ penalizedObj_le_penalizedTheta G hXspec

/-- Monotonicity of `penalizedTheta`: adding edges can only increase `penalizedTheta`. -/
theorem penalizedTheta_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H) :
    penalizedTheta G ≤ penalizedTheta H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [penalizedTheta_zero, penalizedTheta_zero]
  · refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_) (by positivity)) _).trans
      (penalizedObj_le_penalizedTheta H hX)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, fun h => h1.2 (hGH h)⟩ h2
    · positivity
    · exact le_rfl

/-! ### Exact quadratic calculus for `penalizedObj` -/

/-- Exact quadratic expansion of `penalizedObj G` along a convex combination. -/
private theorem penalizedObj_convex_comb {n : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    penalizedObj G ((1 - γ) • X + γ • Y) =
      penalizedObj G X + γ * matInner (penalizedGrad G X) (Y - X) -
        γ ^ 2 * penaltyQuad G (Y - X) := by
  unfold penalizedObj penaltyQuad matInner penalizedGrad
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
    ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Concavity inequality: `penalizedObj G Y - penalizedObj G X ≤ ⟨∇F_G(X), Y - X⟩`. -/
private theorem penalizedObj_sub_le_matInner {n : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    penalizedObj G Y - penalizedObj G X ≤ matInner (penalizedGrad G X) (Y - X) := by
  have h := penalizedObj_convex_comb G X Y 1
  simp only [sub_self, zero_smul, zero_add, one_smul, one_mul, one_pow] at h
  have hq : 0 ≤ penaltyQuad G (Y - X) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity)
  linarith

/-- Curvature bound on the spectraplex: `penaltyQuad G (Y - X) ≤ 4 * penaltyCoeff n`. -/
private theorem penaltyQuad_sub_le {n : ℕ} (G : SimpleGraph (Fin n))
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) (hY : IsSpectraplex Y) :
    penaltyQuad G (Y - X) ≤ 4 * (penaltyCoeff n : ℝ) := by
  classical
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      (if i ≠ j ∧ ¬ G.Adj i j then (Y - X) i j ^ 2 else 0) ≤ 2 * frobSq Y + 2 * frobSq X := by
    unfold frobSq matInner
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp only [Matrix.sub_apply]
      nlinarith [sq_nonneg (Y i j + X i j)]
    · nlinarith [sq_nonneg (Y i j), sq_nonneg (X i j)]
  unfold penaltyQuad
  nlinarith [isSpectraplex_frobSq_le_one hX, isSpectraplex_frobSq_le_one hY,
    Nat.cast_nonneg (α := ℝ) (penaltyCoeff n)]

/-- `penalizedGrad G X` is symmetric whenever `X` is symmetric. -/
private theorem isHermitian_penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    (penalizedGrad G X).IsHermitian := by
  ext i j
  have hsym : X j i = X i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, penalizedGrad, Matrix.of_apply, hsym]
  by_cases h : i ≠ j ∧ ¬ G.Adj i j <;> simp [h, ne_comm, G.adj_comm]

/-- Trace of `penalizedGrad G X` is always `n`. -/
private theorem trace_penalizedGrad {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (penalizedGrad G X).trace = (n : ℝ) := by
  simp [Matrix.trace, Matrix.diag, penalizedGrad]

/-- Frobenius norm bound on `penalizedGrad G X` over the spectraplex:
`frobSq (penalizedGrad G X) ≤ (shiftCoeff n)^2`. -/
private theorem frobSq_penalizedGrad_le {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X) :
    frobSq (penalizedGrad G X) ≤ (shiftCoeff n : ℝ) ^ 2 := by
  have hsum : frobSq (penalizedGrad G X) ≤ 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 := by
    calc frobSq (penalizedGrad G X)
        = ∑ i : Fin n, ∑ j : Fin n, penalizedGrad G X i j ^ 2 := by simp [frobSq, matInner, sq]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * X i j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            simp only [penalizedGrad, Matrix.of_apply]
            split_ifs
            · nlinarith [sq_nonneg (1 + 2 * (penaltyCoeff n : ℝ) * X i j)]
            · nlinarith [sq_nonneg ((penaltyCoeff n : ℝ) * X i j)]
      _ = 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 * frobSq X := by
          sum_ring [Finset.card_univ, Fintype.card_fin, frobSq, matInner]
      _ ≤ 2 * (n : ℝ) ^ 2 + 8 * (penaltyCoeff n : ℝ) ^ 2 := by
          nlinarith [isSpectraplex_frobSq_le_one hX, sq_nonneg (penaltyCoeff n : ℝ)]
  refine hsum.trans ?_
  unfold penaltyCoeff shiftCoeff
  push_cast
  nlinarith [one_le_pow₀ (n := 6) (by exact_mod_cast hn : (1 : ℝ) ≤ n),
    sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 4)]

/-! ### Deterministic matrix-power linear maximization oracle -/

/-- Homogeneous telescoping inequality: for `0 ≤ μ ≤ μmax`,
`μ ^ m * (μmax - μ) ≤ μmax ^ (m + 1) / (m + 1)`. -/
private theorem pow_mul_sub_le (m : ℕ) {μ μmax : ℝ} (h0 : 0 ≤ μ) (hle : μ ≤ μmax) :
    μ ^ m * (μmax - μ) ≤ μmax ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have hsum : ((m + 1 : ℕ) : ℝ) * μ ^ m ≤ ∑ i ∈ Finset.range (m + 1), μmax ^ i * μ ^ (m - i) :=
    (by simp : ((m + 1 : ℕ) : ℝ) * μ ^ m = ∑ _i ∈ Finset.range (m + 1), μ ^ m) ▸
      Finset.sum_le_sum fun i hi => by
        rw [show μ ^ m = μ ^ i * μ ^ (m - i) by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle i) (pow_nonneg h0 _)
  have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 hle)
  have hgeom := geom_sum₂_mul μmax μ (m + 1)
  simp only [Nat.add_sub_cancel] at hgeom
  rw [hgeom] at hmul
  nlinarith [pow_nonneg h0 (m + 1)]

private theorem eigenvalues_abs_le_of_frobSq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hfrob : frobSq A ≤ M ^ 2) (i : Fin n) :
    |hA.eigenvalues i| ≤ M := by
  have hsum_sq : ∑ j : Fin n, hA.eigenvalues j ^ 2 = frobSq A := by
    rw [frobSq, matInner_eq_trace_mul_of_isHermitian hA A]
    simpa only [RCLike.re_to_real] using hA.re_trace_mul_self_eq_sum_eigenvalues_sq.symm
  have hi : hA.eigenvalues i ^ 2 ≤ M ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)).trans
      (hsum_sq.le.trans hfrob)
  nlinarith [sq_abs (hA.eigenvalues i), abs_nonneg (hA.eigenvalues i)]

private theorem shifted_pow_eq_cfc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (M : ℝ) (k : ℕ) :
    (A + M • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ k = cfc (fun x : ℝ => (x + M) ^ k) A := by
  have hshift : A + M • (1 : Matrix (Fin n) (Fin n) ℝ) = cfc (fun x : ℝ => x + M) A := by
    simpa [add_comm, one_mul] using (hA.cfc_affine M 1).symm
  rw [hshift, ← cfc_pow (fun x : ℝ => x + M) k A
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)]

private theorem matInner_le_max_eigenvalue {n : ℕ} {A Z : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hZ : IsSpectraplex Z) {μmax M : ℝ}
    (hge : ∀ i : Fin n, hA.eigenvalues i + M ≤ μmax) :
    matInner A Z ≤ μmax - M := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let W := star U * Z * U
  have hW_psd : W.PosSemidef := hZ.1.conjTranspose_mul_mul_same U
  have hW_tr : W.trace = 1 := by
    rw [Matrix.trace_mul_cycle, show U * star U = 1 from Unitary.coe_mul_star_self _,
      Matrix.one_mul, hZ.2]
  rw [matInner_eq_trace_mul_of_isHermitian hA Z,
    show A = U * diagonal hA.eigenvalues * star U by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem,
    Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm,
    Matrix.mul_assoc (diagonal _), Matrix.mul_assoc (diagonal _)]
  calc (diagonal hA.eigenvalues * W).trace
      = ∑ i : Fin n, hA.eigenvalues i * W i i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    _ ≤ ∑ i : Fin n, (μmax - M) * W i i :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by linarith [hge i]) hW_psd.diag_nonneg
    _ = μmax - M := by
        rw [← Finset.mul_sum, show ∑ i : Fin n, W i i = W.trace from rfl, hW_tr, mul_one]

/-- **Deterministic matrix-power LMO**: for a symmetric `n × n` matrix `A` (`n ≥ 1`) with
`frobSq A ≤ M^2` (`M > 0`) and `A.trace = n`, let `B = A + M • 1` and `P = B ^ (2 ^ r)`.
Then `P.trace > 0`, `Y = (1 / P.trace) • P` lies in the spectraplex, and for every `Z` in the
spectraplex, `⟨A, Z⟩ - ⟨A, Y⟩ ≤ 2 * n * M / (2 ^ r + 1)`. -/
theorem lmo_power_spec {n r : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hfrob : frobSq A ≤ M ^ 2) (htr : A.trace = (n : ℝ)) :
    let B := A + M • (1 : Matrix (Fin n) (Fin n) ℝ)
    let P := B ^ (2 ^ r)
    0 < P.trace ∧
      IsSpectraplex ((1 / P.trace) • P) ∧
      ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner A Z - matInner A ((1 / P.trace) • P) ≤
          2 * (n : ℝ) * M / ((2 ^ r + 1 : ℕ) : ℝ) := by
  intro B P
  let μ : Fin n → ℝ := fun i => hA.eigenvalues i + M
  have hγ_abs := eigenvalues_abs_le_of_frobSq hA hM.le hfrob
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => by linarith [(abs_le.1 (hγ_abs i)).1]
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image Finset.univ μ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let μmax := μ iMax
  have hμmax_ge : ∀ i : Fin n, μ i ≤ μmax := fun i => hiMax i (Finset.mem_univ i)
  have hμmax_pos : 0 < μmax := by
    have hsum_γ : ∑ i : Fin n, hA.eigenvalues i = (n : ℝ) := by
      simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
    have hle_sum : (n : ℝ) * (M + 1) ≤ (n : ℝ) * μmax :=
      (show (n : ℝ) * (M + 1) = ∑ i : Fin n, μ i by
        simp only [μ, Finset.sum_add_distrib, hsum_γ, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring) ▸ (Finset.sum_le_sum fun i _ => hμmax_ge i).trans_eq (by simp)
    linarith [le_of_mul_le_mul_left hle_sum (Nat.cast_pos.mpr hn)]
  have hB_pow_trace (k : ℕ) : (B ^ k).trace = ∑ i : Fin n, μ i ^ k :=
    (congrArg Matrix.trace (shifted_pow_eq_cfc hA M k)).trans (hA.re_trace_cfc _)
  have hPtr_ge : μmax ^ (2 ^ r) ≤ P.trace :=
    (hB_pow_trace (2 ^ r)) ▸
      Finset.single_le_sum (fun i _ => pow_nonneg (hμ_nonneg i) _) (Finset.mem_univ iMax)
  have hPtr_pos : 0 < P.trace := (pow_pos hμmax_pos _).trans_le hPtr_ge
  have hY_spec : IsSpectraplex ((1 / P.trace) • P) :=
    ⟨((Matrix.nonneg_iff_posSemidef.mp <| by
        rw [show P = cfc (fun x : ℝ => (x + M) ^ (2 ^ r)) A from shifted_pow_eq_cfc hA M (2 ^ r),
          ← cfc_zero (R := ℝ) (A := Matrix (Fin n) (Fin n) ℝ) A]
        exact hA.cfc_le_cfc_iff.mpr fun i => pow_nonneg (hμ_nonneg i) _).smul (by positivity)),
      by rw [Matrix.trace_smul, smul_eq_mul, one_div_mul_cancel hPtr_pos.ne']⟩
  have hAY : matInner A ((1 / P.trace) • P) = (∑ i : Fin n, μ i ^ (2 ^ r + 1)) / P.trace - M := by
    have hB_herm : B.IsHermitian := hA.add (by simp [Matrix.IsHermitian])
    have hBY : matInner B ((1 / P.trace) • P) = (∑ i : Fin n, μ i ^ (2 ^ r + 1)) / P.trace := by
      rw [matInner_smul_right, matInner_eq_trace_mul_of_isHermitian hB_herm P,
        show B * P = B ^ (2 ^ r + 1) from (pow_succ' B (2 ^ r)).symm,
        hB_pow_trace (2 ^ r + 1), one_div, inv_mul_eq_div]
    rw [← hBY, matInner_eq_trace_mul_of_isHermitian hB_herm,
      matInner_eq_trace_mul_of_isHermitian hA,
      show B * ((1 / P.trace) • P) = A * ((1 / P.trace) • P) + M • ((1 / P.trace) • P) by
        rw [show B = A + M • 1 from rfl, add_mul, Matrix.smul_mul, Matrix.one_mul],
      Matrix.trace_add, Matrix.trace_smul, hY_spec.2, smul_eq_mul, mul_one, add_sub_cancel_right]
  have hnum : μmax * P.trace - ∑ i : Fin n, μ i ^ (2 ^ r + 1) ≤
      (n : ℝ) * (μmax ^ (2 ^ r + 1) / ((2 ^ r + 1 : ℕ) : ℝ)) :=
    (show μmax * P.trace - ∑ i : Fin n, μ i ^ (2 ^ r + 1) =
        ∑ i : Fin n, μ i ^ (2 ^ r) * (μmax - μ i) by
      rw [show P.trace = ∑ i : Fin n, μ i ^ (2 ^ r) from hB_pow_trace (2 ^ r),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_comm _ μmax, ← pow_succ]) ▸
    (Finset.sum_le_sum fun i _ =>
      pow_mul_sub_le (2 ^ r) (hμ_nonneg i) (hμmax_ge i)).trans_eq (by simp)
  have hray : μmax - M - matInner A ((1 / P.trace) • P) ≤
      2 * (n : ℝ) * M / ((2 ^ r + 1 : ℕ) : ℝ) := by
    rw [hAY, sub_sub_sub_cancel_right, ← mul_div_cancel_right₀ μmax hPtr_pos.ne', ← sub_div]
    refine (((div_le_div_of_nonneg_right hnum hPtr_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hμmax_pos _) hPtr_ge)).trans_eq <|
      show _ = (n : ℝ) * μmax / ((2 ^ r + 1 : ℕ) : ℝ) by
        rw [pow_succ]
        field_simp [(pow_pos hμmax_pos _).ne']).trans <|
      div_le_div_of_nonneg_right
        (by nlinarith [(abs_le.1 (hγ_abs iMax)).2, Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  exact ⟨hPtr_pos, hY_spec, fun Z hZ => by linarith [matInner_le_max_eigenvalue hA hZ hμmax_ge]⟩

/-! ### Diagonal-dominance integer PSD rounding -/

/-- Pre-slack floored + diagonally-shifted integer matrix for rounding `P / Tr(P)`. -/
@[expose] def roundBaseInt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (roundScale n : ℤ) * P i j / P.trace + if i = j then (n : ℤ) else 0

/-- Diagonal-dominance rounded integer matrix with exact trace `roundDenom n`: adds the slack
`roundDenom n - Tr(roundBaseInt P)` to entry `(0, 0)`. -/
@[expose] def roundIntMatrix {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  let base := roundBaseInt P
  let slack := (roundDenom n : ℤ) - base.trace
  Matrix.of fun i j => base i j + if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then slack else 0

private theorem roundIntMatrix_apply {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    roundIntMatrix hn P i j =
      (roundScale n : ℤ) * P i j / P.trace + (if i = j then (n : ℤ) else 0) +
        if i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩ then (roundDenom n : ℤ) - (roundBaseInt P).trace else 0 :=
  rfl

private theorem roundIntMatrix_ediv_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace) (i j : Fin n) :
    (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) ≤
        (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) ∧
      (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) - 1 <
        (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) := by
  have hW_posR : (0 : ℝ) < P.trace := by exact_mod_cast hW_pos
  have hdivR : (P.trace : ℝ) * (((roundScale n : ℤ) * P i j / P.trace : ℤ) : ℝ) +
      (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) = (roundScale n : ℝ) * (P i j : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod ((roundScale n : ℤ) * P i j) P.trace
  have hmod0R : (0 : ℝ) ≤ (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg ((roundScale n : ℤ) * P i j) hW_pos.ne'
  have hmodltR : (((roundScale n : ℤ) * P i j % P.trace : ℤ) : ℝ) < (P.trace : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos ((roundScale n : ℤ) * P i j) hW_pos
  rw [show (roundScale n : ℝ) * (((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)) i j) =
      (roundScale n : ℝ) * (P i j : ℝ) / (P.trace : ℝ) by simp; ring]
  exact ⟨(le_div_iff₀ hW_posR).2 (by linarith),
    (sub_lt_iff_lt_add.trans (div_lt_iff₀ hW_posR)).2 (by linarith)⟩

private theorem roundIntMatrix_slack_bounds {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hW_pos : 0 < P.trace)
    (hY_tr : ((1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ)).trace = 1) :
    0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace ∧
      (roundDenom n : ℤ) - (roundBaseInt P).trace < (n : ℤ) ∧
      (roundIntMatrix hn P).trace = (roundDenom n : ℤ) := by
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  have hed := fun i => roundIntMatrix_ediv_bounds (n := n) hW_pos i i
  have hslack_eq : (((roundDenom n : ℤ) - (roundBaseInt P).trace : ℤ) : ℝ) =
      ∑ i : Fin n,
        ((roundScale n : ℝ) * Y i i - (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ)) := by
    rw [Int.cast_sub, Int.cast_natCast,
      show (roundDenom n : ℝ) = (roundScale n : ℝ) * Y.trace + (n : ℝ) ^ 2 by
        rw [show Y.trace = 1 from hY_tr, mul_one]
        simp [roundDenom],
      show ((roundBaseInt P).trace : ℝ) =
          ∑ i : Fin n, ((((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + (n : ℝ)) by
        simp [roundBaseInt, Matrix.trace, Matrix.diag]]
    sum_ring [Matrix.trace, Matrix.diag, Finset.card_univ, Fintype.card_fin]
  refine ⟨by exact_mod_cast hslack_eq ▸ Finset.sum_nonneg fun i _ => by linarith [(hed i).1],
    by exact_mod_cast (show (((roundDenom n : ℤ) - (roundBaseInt P).trace : ℤ) : ℝ) < (n : ℝ) by
      rw [hslack_eq, show (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) by simp]
      exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => by
        linarith [(hed i).2]),
    by
      simp only [roundIntMatrix, Matrix.trace, Matrix.diag, Matrix.of_apply,
        Finset.sum_add_distrib, and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring⟩

private theorem roundIntMatrix_err_bounds {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP_sym : ∀ i j : Fin n, P j i = P i j) (hW_pos : 0 < P.trace)
    (hslack_nonneg : 0 ≤ (roundDenom n : ℤ) - (roundBaseInt P).trace)
    (hslack_lt : (roundDenom n : ℤ) - (roundBaseInt P).trace < (n : ℤ)) :
    let Δ : Matrix (Fin n) (Fin n) ℝ :=
      (1 / (roundScale n : ℝ)) • (roundIntMatrix hn P).map Int.cast -
        (1 / (P.trace : ℝ)) • P.map Int.cast
    Δ.PosSemidef ∧ ∀ i j : Fin n, |Δ i j| ≤ 2 * (n : ℝ) / (roundScale n : ℝ) := by
  intro Δ
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
  have hΔ_eq (i j : Fin n) : Δ i j =
      ((roundIntMatrix hn P i j : ℝ) - (roundScale n : ℝ) * Y i j) / (roundScale n : ℝ) := by
    simp only [Δ, Y, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    field_simp [hD_posR.ne']
  have hoff {i j : Fin n} (hij : i ≠ j) : |Δ i j| ≤ 1 / (roundScale n : ℝ) := by
    have hed := roundIntMatrix_ediv_bounds (n := n) hW_pos i j
    rw [hΔ_eq, show roundIntMatrix hn P i j = (roundScale n : ℤ) * P i j / P.trace by
        simp [roundIntMatrix_apply, hij,
          show ¬(i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩) from fun h => hij (h.1.trans h.2.symm)],
      abs_div, abs_of_pos hD_posR]
    exact div_le_div_of_nonneg_right
      (abs_le.2 ⟨by linarith [hed.2], by linarith [hed.1]⟩) hD_posR.le
  have hdiag (i : Fin n) :
      ((n - 1 : ℕ) : ℝ) / (roundScale n : ℝ) ≤ Δ i i ∧
        |Δ i i| ≤ 2 * (n : ℝ) / (roundScale n : ℝ) := by
    have hQ : (roundScale n : ℤ) * P i i / P.trace + (n : ℤ) ≤ roundIntMatrix hn P i i ∧
        roundIntMatrix hn P i i ≤ (roundScale n : ℤ) * P i i / P.trace + 2 * (n : ℤ) := by
      simp only [roundIntMatrix_apply, ↓reduceIte]
      split_ifs <;> omega
    have hQ1 : (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + (n : ℝ) ≤
        roundIntMatrix hn P i i := by
      exact_mod_cast hQ.1
    have hQ2 : (roundIntMatrix hn P i i : ℝ) ≤
        (((roundScale n : ℤ) * P i i / P.trace : ℤ) : ℝ) + 2 * (n : ℝ) := by
      exact_mod_cast hQ.2
    have hed := roundIntMatrix_ediv_bounds (n := n) hW_pos i i
    rw [hΔ_eq, Nat.cast_sub hn, Nat.cast_one, abs_div, abs_of_pos hD_posR]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hed.2]) hD_posR.le,
      div_le_div_of_nonneg_right (abs_le.2
        ⟨by linarith [hed.2, show (1 : ℝ) ≤ n by exact_mod_cast hn], by linarith [hed.1]⟩)
        hD_posR.le⟩
  refine ⟨Matrix.posSemidef_of_diagDominant (by
      ext i j
      simp only [Δ, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        roundIntMatrix_apply, hP_sym i j, eq_comm (a := j) (b := i),
        and_comm (a := j = ⟨0, hn⟩)])
      fun i => ?_, fun i j => by
        by_cases hij : i = j
        · exact hij ▸ (hdiag i).2
        · exact (hoff hij).trans (div_le_div_of_nonneg_right
            (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hD_posR.le)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  refine (Finset.sum_le_sum fun j hj => by
      simpa [(Finset.ne_of_mem_erase hj).symm] using hoff (Finset.ne_of_mem_erase hj).symm).trans ?_
  simpa [Finset.card_erase_of_mem, mul_one_div, div_eq_mul_inv] using (hdiag i).1

/-- **Diagonal-dominance rounding specification**: for any symmetric PSD integer matrix `P`
(`P.map Int.cast` PSD) with `0 < P.trace` and `n ≥ 1`, `Q = roundIntMatrix hn P` satisfies:
1. `(1 / roundDenom n) • Q.map Int.cast` lies strictly in the spectraplex;
2. every entry approximates `P i j / P.trace` to within `4 * n ^ 2 / roundScale n`;
3. every integer entry satisfies `|Q i j| ≤ roundDenom n`. -/
theorem roundIntMatrix_spec {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP_psd : (P.map (Int.cast : ℤ → ℝ)).PosSemidef) (hW_pos : 0 < P.trace) :
    let Q := roundIntMatrix hn P
    let Y : Matrix (Fin n) (Fin n) ℝ := (1 / (P.trace : ℝ)) • P.map Int.cast
    let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / (roundDenom n : ℝ)) • Q.map Int.cast
    IsSpectraplex Y' ∧
      (∀ i j : Fin n, |Y' i j - Y i j| ≤ 4 * (n : ℝ) ^ 2 / (roundScale n : ℝ)) ∧
      (∀ i j : Fin n, |Q i j| ≤ (roundDenom n : ℤ)) := by
  intro Q Y Y'
  have hW_posR : (0 : ℝ) < P.trace := by exact_mod_cast hW_pos
  have hD_posR : (0 : ℝ) < roundScale n := by exact_mod_cast roundScale_pos hn
  have hD'_posR : (0 : ℝ) < roundDenom n := by exact_mod_cast roundDenom_pos hn
  have hY_spec : IsSpectraplex Y := ⟨hP_psd.smul (by positivity), by
    rw [Matrix.trace_smul, smul_eq_mul,
      show (P.map (Int.cast : ℤ → ℝ)).trace = (P.trace : ℝ) by simp [Matrix.trace, Matrix.diag]]
    field_simp [hW_posR.ne']⟩
  have hP_sym : ∀ i j : Fin n, P j i = P i j := fun i j => by
    exact_mod_cast show (P j i : ℝ) = P i j by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_psd.1 i) j
  obtain ⟨hslack_nonneg, hslack_lt, hQ_tr⟩ := roundIntMatrix_slack_bounds hn hW_pos hY_spec.2
  obtain ⟨hΔ_psd, hΔ_bound⟩ := roundIntMatrix_err_bounds hn hP_sym hW_pos hslack_nonneg hslack_lt
  have hY'_spec : IsSpectraplex Y' := by
    refine ⟨?_, ?_⟩
    · have hQ_eq : Q.map (Int.cast : ℤ → ℝ) =
          (roundScale n : ℝ) • (Y + ((1 / (roundScale n : ℝ)) • Q.map Int.cast - Y)) := by
        rw [add_sub_cancel, smul_smul, mul_one_div_cancel hD_posR.ne', one_smul]
      dsimp only [Y']
      rw [hQ_eq]
      exact ((hY_spec.1.add hΔ_psd).smul hD_posR.le).smul (by positivity)
    · rw [Matrix.trace_smul, smul_eq_mul,
        show (Q.map (Int.cast : ℤ → ℝ)).trace = (roundDenom n : ℝ) by
          simpa [Matrix.trace, Matrix.diag] using congrArg (Int.cast : ℤ → ℝ) hQ_tr]
      field_simp [hD'_posR.ne']
  refine ⟨hY'_spec, fun i j => ?_, fun i j => ?_⟩
  · set Δ : Matrix (Fin n) (Fin n) ℝ := (1 / (roundScale n : ℝ)) • Q.map Int.cast - Y
    have hscale_le : |Y' i j - (Y i j + Δ i j)| ≤ (n : ℝ) ^ 2 / (roundScale n : ℝ) := by
      rw [show Y' i j - (Y i j + Δ i j) = -((n : ℝ) ^ 2 / (roundScale n : ℝ)) * Y' i j by
          simp only [Y', Δ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
          field_simp [hD_posR.ne', hD'_posR.ne']
          simp only [roundDenom, Nat.cast_add, Nat.cast_pow]
          ring,
        abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (isSpectraplex_abs_entry_le_one hY'_spec i j)
        (by positivity)).trans_eq (mul_one _)
    have htri := (show Y' i j - Y i j = (Y' i j - (Y i j + Δ i j)) + Δ i j by ring) ▸
      abs_add_le (Y' i j - (Y i j + Δ i j)) (Δ i j)
    have h4 : ((n : ℝ) ^ 2 + 2 * (n : ℝ)) / (roundScale n : ℝ) ≤
        4 * (n : ℝ) ^ 2 / (roundScale n : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hD_posR.le
    rw [add_div] at h4
    linarith [hΔ_bound i j]
  · have hleR : |(Q i j : ℝ)| ≤ (roundDenom n : ℝ) := (div_le_one hD'_posR).mp <| by
      simpa [Y', one_div, inv_mul_eq_div, abs_div, abs_of_pos hD'_posR] using
        isSpectraplex_abs_entry_le_one hY'_spec i j
    exact_mod_cast hleR

private theorem rounded_power_frob_gap {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X Y Y' : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X)
    (herr : ∀ i j : Fin n, |Y' i j - Y i j| ≤ 4 * (n : ℝ) ^ 2 / (roundScale n : ℝ)) :
    |matInner (penalizedGrad G X) (Y - Y')| ≤ 1 / (8 * (n : ℝ) ^ 2) := by
  have hfrob_diff : frobSq (Y - Y') ≤ (4 * (n : ℝ) ^ 3 / (roundScale n : ℝ)) ^ 2 :=
    (show frobSq (Y - Y') = ∑ i : Fin n, ∑ j : Fin n, |Y' i j - Y i j| ^ 2 by
      simp only [frobSq, matInner, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sq_abs]
      ring) ▸
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (herr i j) 2).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring)
  refine (abs_matInner_le_of_sq (Nat.cast_nonneg _) (by positivity)
    (frobSq_penalizedGrad_le hn G hX) hfrob_diff).trans ?_
  unfold shiftCoeff roundScale
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 12 * (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 3) * (8 * (n : ℝ) ^ 2) =
    1 * (384 * (n : ℝ) ^ 9) by ring]

/-- Combined LMO gap of exact integer matrix squaring followed by diagonal-dominance rounding:
given `X` in the spectraplex (`n ≥ 1`), the rounded matrix `Y'` satisfies
`⟨∇F_G(X), Z⟩ - ⟨∇F_G(X), Y'⟩ ≤ 1 / (4 * n ^ 2)` for every `Z` in the spectraplex. -/
theorem rounded_power_lmo_gap {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsSpectraplex X)
    {P : Matrix (Fin n) (Fin n) ℤ} {c : ℝ} (hc : 0 < c)
    (hP_eq : P.map (Int.cast : ℤ → ℝ) =
      c • (penalizedGrad G X + (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^
        (2 ^ powerSteps n)) :
    0 < P.trace ∧
      let Q := roundIntMatrix hn P
      let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / (roundDenom n : ℝ)) • Q.map Int.cast
      IsSpectraplex Y' ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G X) Z - matInner (penalizedGrad G X) Y' ≤
          1 / (4 * (n : ℝ) ^ 2)) ∧
      (∀ i j : Fin n, |Q i j| ≤ (roundDenom n : ℤ)) := by
  have hM_pos : (0 : ℝ) < shiftCoeff n := by
    unfold shiftCoeff
    positivity
  obtain ⟨hBtr_pos, hY_spec, hpow_gap⟩ := lmo_power_spec hn
    (isHermitian_penalizedGrad G hX.1.1) hM_pos
    (frobSq_penalizedGrad_le hn G hX) (trace_penalizedGrad G X)
  set Bp := (penalizedGrad G X + (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^
    (2 ^ powerSteps n)
  have hPtrR : (P.trace : ℝ) = c * Bp.trace := by
    rw [← show (P.map (Int.cast : ℤ → ℝ)).trace = (P.trace : ℝ) by simp [Matrix.trace, Matrix.diag],
      hP_eq, Matrix.trace_smul, smul_eq_mul]
  have hP_trace_pos : 0 < P.trace := by
    exact_mod_cast show (0 : ℝ) < P.trace by
      rw [hPtrR]
      positivity
  have hP_psd : (P.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    rw [hP_eq, show Bp = Bp.trace • ((1 / Bp.trace) • Bp) by
      rw [smul_smul, mul_one_div_cancel hBtr_pos.ne', one_smul]]
    exact (hY_spec.1.smul hBtr_pos.le).smul hc.le
  obtain ⟨hY'_spec, hY'_err, hQ_bound⟩ := roundIntMatrix_spec hn hP_psd hP_trace_pos
  have hY_eq : (1 / (P.trace : ℝ)) • P.map (Int.cast : ℤ → ℝ) = (1 / Bp.trace) • Bp := by
    rw [hP_eq, hPtrR, smul_smul]
    congr 1
    field_simp [hc.ne', hBtr_pos.ne']
  refine ⟨hP_trace_pos, hY'_spec, fun Z hZ => ?_, hQ_bound⟩
  have h1 : matInner (penalizedGrad G X) Z - matInner (penalizedGrad G X) ((1 / Bp.trace) • Bp) ≤
      1 / (8 * (n : ℝ) ^ 2) := (hpow_gap Z hZ).trans <| by
    have hr : 192 * (n : ℝ) ^ 7 ≤ (2 : ℝ) ^ powerSteps n := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (192 * n ^ 7)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold shiftCoeff
    push_cast
    linarith [show 2 * (n : ℝ) * (12 * (n : ℝ) ^ 4) * (8 * (n : ℝ) ^ 2) = 192 * (n : ℝ) ^ 7 by ring]
  have h2 := rounded_power_frob_gap hn G hX fun i j => by simpa only [hY_eq] using hY'_err i j
  linarith [(abs_le.1 h2).2,
    matInner_sub_right (penalizedGrad G X) ((1 / Bp.trace) • Bp)
      ((1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map Int.cast),
    show 1 / (8 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) by ring]

/-! ### Triangular-weighted Frank–Wolfe convergence -/

private theorem frankWolfe_step_recurrence {n t : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {Xt Xnext Y : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hXt : IsSpectraplex Xt) (hY : IsSpectraplex Y)
    (hLMO : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
      matInner (penalizedGrad G Xt) Z - matInner (penalizedGrad G Xt) Y ≤ δ)
    (hXsucc : Xnext = ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • Xt +
      (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y) :
    IsSpectraplex Xnext ∧
      (triWeight (t + 1) : ℝ) * (penalizedTheta G - penalizedObj G Xnext) ≤
        (triWeight t : ℝ) * (penalizedTheta G - penalizedObj G Xt) +
          ((t + 2 : ℕ) : ℝ) * δ + 8 * (penaltyCoeff n : ℝ) := by
  let S0 : ℝ := (triWeight t : ℝ)
  let S1 : ℝ := (triWeight (t + 1) : ℝ)
  let γ : ℝ := ((t + 2 : ℕ) : ℝ) / S1
  have hS1_pos : 0 < S1 := Nat.cast_pos.mpr (triWeight_pos (t + 1))
  have hS1_eq : S1 = S0 + ((t + 2 : ℕ) : ℝ) := by
    dsimp only [S0, S1]
    exact_mod_cast triWeight_succ t
  have hS1γ : γ * S1 = ((t + 2 : ℕ) : ℝ) := div_mul_cancel₀ _ hS1_pos.ne'
  have h1mγ : 1 - γ = S0 / S1 := by
    field_simp [γ, hS1_pos.ne']
    linarith
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := (div_le_one hS1_pos).2 (by linarith [Nat.cast_nonneg (α := ℝ) (triWeight t)])
  have hXsucc' : Xnext = (1 - γ) • Xt + γ • Y := by rw [hXsucc, h1mγ]
  have hsup : penalizedTheta G ≤
      penalizedObj G Xt + matInner (penalizedGrad G Xt) (Y - Xt) + δ := by
    refine csSup_le ⟨_, _, isSpectraplex_inv_smul_one hn, rfl⟩ ?_
    rintro _ ⟨Z, hZ, rfl⟩
    linarith [penalizedObj_sub_le_matInner G Xt Z, hLMO Z hZ,
      matInner_sub_right (penalizedGrad G Xt) Z Xt, matInner_sub_right (penalizedGrad G Xt) Y Xt]
  have hstep_gap : penalizedTheta G - penalizedObj G Xnext ≤
      (1 - γ) * (penalizedTheta G - penalizedObj G Xt) + γ * δ +
        γ ^ 2 * (4 * (penaltyCoeff n : ℝ)) := by
    nlinarith [hXsucc' ▸ penalizedObj_convex_comb G Xt Y γ,
      penaltyQuad_sub_le G hXt hY, sq_nonneg γ]
  have hγ2S1 : γ ^ 2 * S1 ≤ 2 := by
    have h2S1 : 2 * S1 = ((t + 2 : ℕ) : ℝ) * ((t + 3 : ℕ) : ℝ) := by
      dsimp only [S1]
      exact_mod_cast two_mul_triWeight (t + 1)
    rw [show γ ^ 2 * S1 = ((t + 2 : ℕ) : ℝ) ^ 2 / S1 by
        dsimp [γ]
        field_simp [hS1_pos.ne'],
      div_le_iff₀ hS1_pos]
    nlinarith [show ((t + 2 : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ (t + 2)]
  refine ⟨hXsucc' ▸ isSpectraplex_convex_comb hXt hY hγ0 hγ1, ?_⟩
  have hS11mγ : (1 - γ) * S1 = S0 := by linarith
  linarith [mul_le_mul_of_nonneg_left hstep_gap hS1_pos.le,
    mul_le_mul_of_nonneg_right hγ2S1 (show (0 : ℝ) ≤ 4 * (penaltyCoeff n : ℝ) by positivity),
    show S1 * ((1 - γ) * (penalizedTheta G - penalizedObj G Xt) + γ * δ +
        γ ^ 2 * (4 * (penaltyCoeff n : ℝ))) =
      S0 * (penalizedTheta G - penalizedObj G Xt) + ((t + 2 : ℕ) : ℝ) * δ +
        (γ ^ 2 * S1) * (4 * (penaltyCoeff n : ℝ)) by
      linear_combination (penalizedTheta G - penalizedObj G Xt) * hS11mγ + δ * hS1γ]

/-- **Frank–Wolfe convergence for `penalizedObj`** (cf. [FrankWolfe1956]): starting from
`X 0 = (1 / n) • 1` and taking triangular-weighted steps
`X (t + 1) = (S_t / S_{t+1}) • X t + ((t + 2) / S_{t+1}) • Y_{t+1}` with
`δ = 1 / (4 n^2)` approximate LMO matrices `Y_{t+1}`, after `T = fwSteps n = 512 n^6` steps we
have `IsSpectraplex (X T)` and `penalizedTheta G - penalizedObj G (X T) < 1 / (2 * n ^ 2)`. -/
theorem frankWolfe_gap_lt {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hX0 : X 0 = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hstep : ∀ t < fwSteps n, ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      IsSpectraplex Y ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G (X t)) Z - matInner (penalizedGrad G (X t)) Y ≤
          1 / (4 * (n : ℝ) ^ 2)) ∧
      X (t + 1) = ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • X t +
        (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y) :
    IsSpectraplex (X (fwSteps n)) ∧
      penalizedTheta G - penalizedObj G (X (fwSteps n)) < 1 / (2 * (n : ℝ) ^ 2) := by
  let δ : ℝ := 1 / (4 * (n : ℝ) ^ 2)
  let h : ℕ → ℝ := fun t => penalizedTheta G - penalizedObj G (X t)
  have hinv : ∀ t ≤ fwSteps n,
      IsSpectraplex (X t) ∧
        (triWeight t : ℝ) * h t ≤
          h 0 + ((triWeight t : ℝ) - 1) * δ + (t : ℝ) * (8 * (penaltyCoeff n : ℝ)) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hX0 ▸ isSpectraplex_inv_smul_one hn, by simp [triWeight]⟩
    | succ t ih =>
      intro ht
      obtain ⟨hXt, hprev⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨Y, hY, hLMO, hXsucc⟩ := hstep t (Nat.lt_of_succ_le ht)
      obtain ⟨hXt1, hmul⟩ := frankWolfe_step_recurrence hn G hXt hY hLMO hXsucc
      have hS1_eq : (triWeight (t + 1) : ℝ) = (triWeight t : ℝ) + ((t + 2 : ℕ) : ℝ) := by
        exact_mod_cast triWeight_succ t
      refine ⟨hXt1, ?_⟩
      push_cast
      linarith [show ((triWeight (t + 1) : ℝ) - 1) * δ =
          ((triWeight t : ℝ) - 1) * δ + ((t + 2 : ℕ) : ℝ) * δ by linear_combination δ * hS1_eq]
  obtain ⟨hXT, hbound⟩ := hinv (fwSteps n) le_rfl
  refine ⟨hXT, ?_⟩
  set T := fwSteps n
  have h0_le : h 0 ≤ (n : ℝ) := by
    linarith [penalizedTheta_le_colorable (G := G) ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩,
      hX0 ▸ penalizedObj_inv_smul_one hn G]
  have hST_gt : (512 * (n : ℝ) ^ 6) ^ 2 < 2 * (triWeight T : ℝ) := by
    have : T ^ 2 < 2 * triWeight T := by
      rw [two_mul_triWeight]
      nlinarith only
    have hR : (T : ℝ) ^ 2 < 2 * (triWeight T : ℝ) := by exact_mod_cast this
    simpa [T, fwSteps] using hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrhs : 32768 * (n : ℝ) ^ 10 < ((triWeight T : ℝ) + 1) * δ := by
    rw [show ((triWeight T : ℝ) + 1) * δ = ((triWeight T : ℝ) + 1) / (4 * (n : ℝ) ^ 2) by
        simp [δ, div_eq_mul_inv],
      lt_div_iff₀ (by positivity)]
    nlinarith only [hST_gt, pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) 10]
  have hfinal : h 0 + ((triWeight T : ℝ) - 1) * δ + (T : ℝ) * (8 * (penaltyCoeff n : ℝ)) <
      (triWeight T : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) := by
    have hTlam : (T : ℝ) * (8 * (penaltyCoeff n : ℝ)) = 16384 * (n : ℝ) ^ 10 := by
      simp [T, fwSteps, penaltyCoeff]
      ring
    have hdiff : (triWeight T : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) - ((triWeight T : ℝ) - 1) * δ =
        ((triWeight T : ℝ) + 1) * δ := by
      dsimp [δ]
      ring
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 10 := by nlinarith only [hn1, one_le_pow₀ (n := 9) hn1]
    linarith only [h0_le, hn_le, hrhs, hdiff, hTlam]
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hbound hfinal) (Nat.cast_nonneg (triWeight T))

end Cslib.Circuits.Monotone.Tardos
