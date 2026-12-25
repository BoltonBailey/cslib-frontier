/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Two-Projector Jordan Decomposition and Marriott–Watrous Alternating Measurements

This module formalizes the linear-algebraic engine behind **Marriott–Watrous witness-preserving
strong error reduction for `QMA`** ([MarriottWatrous2005], Section 3, Theorem 3.3, pp. 9-13;
[Watrous2008], Section V.3).

Given two orthogonal projections `P0, P1 : H →L[ℂ] H` on a finite-dimensional complex inner
product space `H` (`Cslib.Quantum.ProjectorPair`), consider the acceptance operator
`Q = P0 * P1 * P0` (`ProjectorPair.acceptOp`) and the alternating projective measurement chain
`altChain a` (`ProjectorPair.altChain`), which applies `{P1, I - P1}` on even `0`-indexed steps
`t.val` and `{P0, I - P0}` on odd `0`-indexed steps `t.val`. Define the parity-transition bit
string `transitionBits a` by `Y_0 = (a 0 == true)` and `Y_{t+1} = (a (t + 1) == a t)`.

1. **Division-free two-projector Jordan invariant** (`ProjectorPair.norm_sq_altChain_eigenvec`):
   for every unit eigenvector `ψ ∈ Im(P0)` of `Q` with eigenvalue `p ∈ [0, 1]`, working in the
   unnormalized Jordan generators `{ψ, (I - P0) P1 ψ}` and `{P1 ψ, (I - P1) ψ}` avoids any
   division by `√p` or `√(1 - p)` (handling `p ∈ {0, 1}` uniformly) and proves that
   `‖altChain a ψ‖² = p ^ w * (1 - p) ^ (T - w)`, where `w` is the Hamming weight of
   `transitionBits a`.
2. **Pairwise orthogonality of Jordan blocks** (`ProjectorPair.inner_altChain_eq_zero_of_orthog`):
   orthogonal eigenvectors `ψ₁, ψ₂ ∈ Im(P0)` of `Q` generate mutually orthogonal `{P0, P1}`-
   invariant subspaces, so `⟪altChain a ψ₁, altChain a ψ₂⟫_ℂ = 0` for every outcome `a`.
3. **Exact spectral Bernoulli mixture and majority-vote amplification**
   (`ProjectorPair.exists_spectral_altChain_mixture`,
   `ProjectorPair.sum_norm_sq_altChain_le_of_sound`,
   `ProjectorPair.exists_one_sub_le_sum_norm_sq_altChain`):
   for an arbitrary witness `ξ ∈ Im(P0)`, `‖altChain a ξ‖²` is the exact spectral convex mixture
   of `p_k ^ w * (1 - p_k) ^ (T - w)` over the eigenbasis of `Q` on `Im(P0)`. Combining this with
   `Cslib.sum_prod_le_of_card_filter_le` yields exponential soundness `(8 / 9) ^ r * ‖ξ‖²` on every
   witness and exponential completeness `1 - (8 / 9) ^ r` on an optimal unit eigenstate in the
   exact same witness space `Im(P0)`.

## Main definitions

* `Cslib.Quantum.ProjectorPair`: a pair of orthogonal projections `P0, P1` on a complex Hilbert
  space.
* `Cslib.Quantum.ProjectorPair.acceptOp`: the positive acceptance operator `P0 * P1 * P0`.
* `Cslib.Quantum.ProjectorPair.stepOp`, `Cslib.Quantum.ProjectorPair.altChain`: single-step and
  iterated alternating projective measurement operators (0-indexed: `P1` on even steps, `P0` on
  odd steps).
* `Cslib.Quantum.transitionBits`: parity-transition indicators `Y_0 = a 0` and
  `Y_{t+1} = (a (t + 1) == a t)`.

## Main results

* `Cslib.Quantum.transitionBits_bijective`: `transitionBits` is a bijection on `Fin T → Bool`.
* `Cslib.Quantum.ProjectorPair.inner_altChain_eq_zero_of_orthog`: Jordan subspace orthogonality.
* `Cslib.Quantum.ProjectorPair.norm_sq_altChain_eigenvec`: exact i.i.d. `Bernoulli(p)` law on
  each eigenstate of `Q` (including `p ∈ {0, 1}`).
* `Cslib.Quantum.ProjectorPair.exists_spectral_altChain_mixture`: exact convex spectral mixture
  law for arbitrary witnesses in `Im(P0)`.
* `Cslib.Quantum.ProjectorPair.sum_norm_sq_altChain_le_of_sound`,
  `Cslib.Quantum.ProjectorPair.exists_one_sub_le_sum_norm_sq_altChain`: witness-preserving
  `(8 / 9) ^ r` soundness and completeness amplification.

## References

* [C. Marriott, J. Watrous, *Quantum Arthur-Merlin games*][MarriottWatrous2005], Section 3,
  Theorem 3.3 (pp. 9-13).
* [J. Watrous, *Quantum computational complexity*][Watrous2008], Section V.3.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-- Parity-transition indicators of a 0-indexed measurement record `a : Fin T → Bool`:
`Y_0 = a 0` (comparing against implicit initial outcome `a_{-1} = true`) and
`Y_{t+1} = (a (t + 1) == a t)`. -/
@[expose] def transitionBits {T : ℕ} (a : Fin T → Bool) : Fin T → Bool :=
  fun t => if h : t.val = 0 then a t else (a t == a ⟨t.val - 1, by omega⟩)

/-- Inverse of `transitionBits`: recovers `a` from its transition bits `y` by cumulative
XNOR starting from `true`. -/
private def invTransitionBitsAux {T : ℕ} (y : Fin T → Bool) : (k : ℕ) → k < T → Bool
  | 0, hk => y ⟨0, hk⟩
  | k + 1, hk => (invTransitionBitsAux y k (by omega) == y ⟨k + 1, hk⟩)

private theorem invTransitionBitsAux_transitionBits {T : ℕ} (a : Fin T → Bool) :
    ∀ (k : ℕ) (hk : k < T), invTransitionBitsAux (transitionBits a) k hk = a ⟨k, hk⟩
  | 0, _ => by simp [invTransitionBitsAux, transitionBits]
  | k + 1, hk => by
    simp only [invTransitionBitsAux, invTransitionBitsAux_transitionBits a k (by omega),
      transitionBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    cases a ⟨k, by omega⟩ <;> cases a ⟨k + 1, hk⟩ <;> rfl

private theorem transitionBits_invTransitionBitsAux {T : ℕ} (y : Fin T → Bool) :
    ∀ t : Fin T, transitionBits (fun i : Fin T => invTransitionBitsAux y i.val i.isLt) t = y t
  | ⟨0, _⟩ => by simp [transitionBits, invTransitionBitsAux]
  | ⟨k + 1, hk⟩ => by
    simp only [transitionBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
      invTransitionBitsAux]
    cases invTransitionBitsAux y k (by omega) <;> cases y ⟨k + 1, hk⟩ <;> rfl

/-- `transitionBits` is a bijection on `Fin T → Bool`. -/
theorem transitionBits_bijective (T : ℕ) :
    Function.Bijective (transitionBits (T := T)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y t => invTransitionBitsAux y t.val t.isLt,
      fun a => funext fun t => invTransitionBitsAux_transitionBits a t.val t.isLt,
      fun y => funext fun t => transitionBits_invTransitionBitsAux y t⟩

/-- A pair of orthogonal projections `P0, P1` on a complex Hilbert space `H`. -/
structure ProjectorPair (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Initial-subspace projection `Π₀`. -/
  P0 : H →L[ℂ] H
  /-- Accepting-subspace projection `Π₁`. -/
  P1 : H →L[ℂ] H
  /-- Idempotence of `Π₀`. -/
  isIdemp_P0 : P0 * P0 = P0
  /-- Self-adjointness of `Π₀`. -/
  isSelfAdjoint_P0 : IsSelfAdjoint P0
  /-- Idempotence of `Π₁`. -/
  isIdemp_P1 : P1 * P1 = P1
  /-- Self-adjointness of `Π₁`. -/
  isSelfAdjoint_P1 : IsSelfAdjoint P1

namespace ProjectorPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive acceptance operator `Q = Π₀ Π₁ Π₀`. -/
@[expose] noncomputable def acceptOp (π : ProjectorPair H) : H →L[ℂ] H :=
  π.P0 * π.P1 * π.P0

/-- The `t`-th alternating measurement projector (0-indexed: `{Π₁, I - Π₁}` on even `t`,
`{Π₀, I - Π₀}` on odd `t`). -/
@[expose] noncomputable def stepOp (π : ProjectorPair H) (t : ℕ) (b : Bool) : H →L[ℂ] H :=
  if t % 2 = 0 then
    if b then π.P1 else 1 - π.P1
  else
    if b then π.P0 else 1 - π.P0

/-- Iterated alternating measurement operator for a 0-indexed outcome sequence
`a : Fin T → Bool`. -/
@[expose] noncomputable def altChain (π : ProjectorPair H) :
    {T : ℕ} → (Fin T → Bool) → H →L[ℂ] H
  | 0, _ => 1
  | T + 1, a => π.stepOp T (a (Fin.last T)) * π.altChain (fun i : Fin T => a i.castSucc)

@[simp] theorem altChain_zero (π : ProjectorPair H) (a : Fin 0 → Bool) :
    π.altChain a = 1 := rfl

@[simp] theorem altChain_succ (π : ProjectorPair H) {T : ℕ} (a : Fin (T + 1) → Bool) :
    π.altChain a = π.stepOp T (a (Fin.last T)) * π.altChain (fun i : Fin T => a i.castSucc) := rfl

private theorem P0_P0 (π : ProjectorPair H) (v : H) : π.P0 (π.P0 v) = π.P0 v :=
  congrArg (fun f : H →L[ℂ] H => f v) π.isIdemp_P0

private theorem P1_P1 (π : ProjectorPair H) (v : H) : π.P1 (π.P1 v) = π.P1 v :=
  congrArg (fun f : H →L[ℂ] H => f v) π.isIdemp_P1

private theorem inner_P0_left (π : ProjectorPair H) (u v : H) :
    ⟪π.P0 u, v⟫_ℂ = ⟪u, π.P0 v⟫_ℂ := by
  simpa [show ContinuousLinearMap.adjoint π.P0 = π.P0 from π.isSelfAdjoint_P0] using
    (ContinuousLinearMap.adjoint_inner_right π.P0 u v).symm

private theorem inner_P1_left (π : ProjectorPair H) (u v : H) :
    ⟪π.P1 u, v⟫_ℂ = ⟪u, π.P1 v⟫_ℂ := by
  simpa [show ContinuousLinearMap.adjoint π.P1 = π.P1 from π.isSelfAdjoint_P1] using
    (ContinuousLinearMap.adjoint_inner_right π.P1 u v).symm

private theorem P0_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    π.P0 (π.P1 ψ) = (p : ℂ) • ψ := by
  simpa [acceptOp, hP0] using hQ

private theorem inner_P1_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ⟪ψ, π.P1 ψ⟫_ℂ = (p : ℂ) * ⟪ψ, ψ⟫_ℂ := by
  conv_lhs => rw [← hP0]
  rw [π.inner_P0_left, show π.P0 (π.P1 (π.P0 ψ)) = (p : ℂ) • ψ from hQ, inner_smul_right]

private theorem norm_sq_P1_sub_smul_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) (c : ℝ) :
    ‖π.P1 ψ - (c : ℂ) • ψ‖ ^ 2 = (c ^ 2 - 2 * c * p + p) * ‖ψ‖ ^ 2 := by
  have hinner : ⟪π.P1 ψ - (c : ℂ) • ψ, π.P1 ψ - (c : ℂ) • ψ⟫_ℂ =
      ((c ^ 2 - 2 * c * p + p : ℝ) : ℂ) * ⟪ψ, ψ⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      π.inner_P1_left, π.P1_P1, π.inner_P1_eigen hP0 hQ, Complex.conj_ofReal, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`, `‖P1 ψ‖² = p * ‖ψ‖²`. -/
theorem norm_sq_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖π.P1 ψ‖ ^ 2 = p * ‖ψ‖ ^ 2 := by
  simpa using π.norm_sq_P1_sub_smul_of_eigen hP0 hQ 0

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`, `‖(I - P1) ψ‖² = (1 - p) * ‖ψ‖²`. -/
theorem norm_sq_one_sub_P1_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖(1 - π.P1) ψ‖ ^ 2 = (1 - p) * ‖ψ‖ ^ 2 := by
  have h : (1 - π.P1) ψ = -(π.P1 ψ - ((1 : ℝ) : ℂ) • ψ) := by simp [sub_eq_add_neg]
  rw [h, norm_neg, π.norm_sq_P1_sub_smul_of_eigen hP0 hQ 1]
  ring

/-- On an eigenstate `ψ ∈ Im(P0)` of `Q` with eigenvalue `p`,
`‖(I - P0) (P1 ψ)‖² = p * (1 - p) * ‖ψ‖²`. -/
private theorem norm_sq_v0_of_eigen (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ‖π.P1 ψ - (p : ℂ) • ψ‖ ^ 2 = p * (1 - p) * ‖ψ‖ ^ 2 :=
  (π.norm_sq_P1_sub_smul_of_eigen hP0 hQ p).trans (by ring)

/-- Every eigenvalue `p` of `Q = P0 * P1 * P0` on a nonzero eigenvector in `Im(P0)` lies in
`[0, 1]`. -/
theorem eigenval_mem_Icc (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hψ : ψ ≠ 0) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    0 ≤ p ∧ p ≤ 1 := by
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  exact ⟨by nlinarith [π.norm_sq_P1_of_eigen hP0 hQ, sq_nonneg ‖π.P1 ψ‖],
    by nlinarith [π.norm_sq_one_sub_P1_of_eigen hP0 hQ, sq_nonneg ‖(1 - π.P1) ψ‖]⟩

/-! ### Division-free Jordan 2D block invariant and orthogonality -/

/-- Unnormalized Jordan basis vector for step parity `even` and last measurement outcome `b`:
`(true, true) ↦ ψ`, `(true, false) ↦ P1 ψ - p • ψ`, `(false, true) ↦ P1 ψ`,
`(false, false) ↦ (1 - P1) ψ`. -/
private noncomputable def jordanBasis (π : ProjectorPair H) (ψ : H) (p : ℝ) :
    Bool → Bool → H
  | true, true => ψ
  | true, false => π.P1 ψ - (p : ℂ) • ψ
  | false, true => π.P1 ψ
  | false, false => (1 - π.P1) ψ

/-- Squared norm factor of `jordanBasis π ψ p even b` when `‖ψ‖ = 1`. -/
private def jordanScale (p : ℝ) : Bool → Bool → ℝ
  | true, true => 1
  | true, false => p * (1 - p)
  | false, true => p
  | false, false => 1 - p

/-- Scalar transition factor `stepOp` applies to `jordanBasis π ψ p even bPrev` when obtaining
outcome `bCur`. -/
private def jordanCoeff (p : ℝ) : Bool → Bool → Bool → ℝ
  | true, true, _ => 1
  | true, false, true => 1 - p
  | true, false, false => -p
  | false, true, true => p
  | false, true, false => 1
  | false, false, true => 1 - p
  | false, false, false => -1

private theorem jordanBasis_norm_sq (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    (even b : Bool) :
    ‖π.jordanBasis ψ p even b‖ ^ 2 = jordanScale p even b := by
  cases even <;> cases b <;>
    simp only [jordanBasis, jordanScale, π.norm_sq_P1_of_eigen hP0 hQ,
      π.norm_sq_one_sub_P1_of_eigen hP0 hQ, π.norm_sq_v0_of_eigen hP0 hQ, hnorm, one_pow, mul_one]

private theorem jordanBasis_mem_span (π : ProjectorPair H) (ψ : H) (p : ℝ) (even b : Bool) :
    ∃ α β : ℂ, π.jordanBasis ψ p even b = α • ψ + β • π.P1 ψ := by
  cases even <;> cases b
  · exact ⟨1, -1, by simp [jordanBasis, sub_eq_add_neg]⟩
  · exact ⟨0, 1, by simp [jordanBasis]⟩
  · exact ⟨-(p : ℂ), 1, by simp [jordanBasis, sub_eq_add_neg, add_comm]⟩
  · exact ⟨1, 0, by simp [jordanBasis]⟩

private theorem stepOp_jordanBasis (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    (T : ℕ) (bPrev bCur : Bool) :
    π.stepOp T bCur (π.jordanBasis ψ p (decide (T % 2 = 0)) bPrev) =
      (jordanCoeff p (decide (T % 2 = 0)) bPrev bCur : ℂ) •
        π.jordanBasis ψ p (decide ((T + 1) % 2 = 0)) bCur ∧
    (jordanCoeff p (decide (T % 2 = 0)) bPrev bCur) ^ 2 *
        jordanScale p (decide ((T + 1) % 2 = 0)) bCur =
      jordanScale p (decide (T % 2 = 0)) bPrev *
        (if (bCur == bPrev) = true then p else 1 - p) := by
  have hP0P1 : π.P0 (π.P1 ψ) = (p : ℂ) • ψ := π.P0_P1_of_eigen hP0 hQ
  have hpar1 : decide ((T + 1) % 2 = 0) = !decide (T % 2 = 0) := by
    by_cases h : T % 2 = 0 <;> simp [h, show ((T + 1) % 2 = 0) ↔ T % 2 ≠ 0 by omega]
  by_cases hpar : T % 2 = 0 <;> cases bPrev <;> cases bCur <;>
    refine ⟨?_, by
      simp only [hpar1, hpar, decide_true, decide_false, Bool.not_true, Bool.not_false, jordanCoeff,
        jordanScale, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      ring⟩
  all_goals simp only [stepOp, hpar1, hpar, decide_true, decide_false, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, jordanBasis, jordanCoeff, sub_apply,
    one_apply_eq_self, map_sub, map_smul, π.P1_P1, hP0, hP0P1, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_sub, neg_smul, one_smul, smul_sub, sub_smul]
  all_goals abel

private theorem card_filter_transitionBits_succ {T : ℕ} (a : Fin (T + 1) → Bool) (val : Bool) :
    let aPrev : Fin T → Bool := fun i => a i.castSucc
    let lastBit : Bool := if h : T = 0 then true else aPrev ⟨T - 1, by omega⟩
    (univ.filter fun t : Fin (T + 1) => transitionBits a t = val).card =
      (univ.filter fun t : Fin T => transitionBits aPrev t = val).card +
        if (a (Fin.last T) == lastBit) = val then 1 else 0 := by
  intro aPrev lastBit
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hcast (i : Fin T) : transitionBits a i.castSucc = transitionBits aPrev i := by
    by_cases hi : i.val = 0 <;> simp [transitionBits, hi, aPrev]
  have hlast : transitionBits a (Fin.last T) = (a (Fin.last T) == lastBit) := by
    by_cases hT : T = 0 <;> simp [transitionBits, hT, lastBit, aPrev, Fin.last]
  simp only [hcast, hlast]

/-- Division-free Jordan state invariant for `altChain a ψ` on any eigenvector `ψ ∈ Im(P0)` of `Q`
with eigenvalue `p`. Works uniformly for all `p ∈ [0, 1]` including `p ∈ {0, 1}`. -/
private theorem altChain_eigenvec_form (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ) :
    ∀ (T : ℕ) (a : Fin T → Bool),
      let w := (univ.filter fun t : Fin T => transitionBits a t = true).card
      let z := (univ.filter fun t : Fin T => transitionBits a t = false).card
      let lastBit : Bool := if h : T = 0 then true else a ⟨T - 1, by omega⟩
      ∃ c : ℝ,
        π.altChain a ψ = (c : ℂ) • π.jordanBasis ψ p (decide (T % 2 = 0)) lastBit ∧
        c ^ 2 * jordanScale p (decide (T % 2 = 0)) lastBit = p ^ w * (1 - p) ^ z
  | 0, _ => ⟨1, by simp [jordanBasis], by simp [jordanScale]⟩
  | T + 1, a => by
    let aPrev : Fin T → Bool := fun i => a i.castSucc
    let bPrev : Bool := if h : T = 0 then true else aPrev ⟨T - 1, by omega⟩
    let bCur : Bool := a (Fin.last T)
    obtain ⟨c, hc_vec, hc_norm⟩ := π.altChain_eigenvec_form hP0 hQ T aPrev
    obtain ⟨hstep_vec, hstep_norm⟩ := π.stepOp_jordanBasis hP0 hQ T bPrev bCur
    have hlast : (if h : T + 1 = 0 then true else a ⟨T + 1 - 1, by omega⟩) = bCur := by
      simp [bCur, Fin.last]
    refine ⟨c * jordanCoeff p (decide (T % 2 = 0)) bPrev bCur, ?_, ?_⟩
    · rw [hlast]
      change π.stepOp T bCur (π.altChain aPrev ψ) = _
      rw [hc_vec, map_smul, hstep_vec, Complex.ofReal_mul, mul_smul]
    · rw [hlast, card_filter_transitionBits_succ a true, card_filter_transitionBits_succ a false]
      calc (c * jordanCoeff p (decide (T % 2 = 0)) bPrev bCur) ^ 2 *
              jordanScale p (decide ((T + 1) % 2 = 0)) bCur
          = (c ^ 2 * jordanScale p (decide (T % 2 = 0)) bPrev) *
              (if (bCur == bPrev) = true then p else 1 - p) := by
                linear_combination c ^ 2 * hstep_norm
        _ = _ := by
            rw [hc_norm]
            cases bCur == bPrev <;> simp [pow_succ] <;> ring

/-- **Marriott–Watrous exact i.i.d. `Bernoulli(p)` trajectory law** ([MarriottWatrous2005],
Section 3, Theorem 3.3, pp. 9-13): for every unit eigenvector `ψ ∈ Im(P0)` of `Q = P0 * P1 * P0`
with eigenvalue `p` (including `p = 0` and `p = 1`), the squared norm of `altChain a ψ` equals
`p ^ w * (1 - p) ^ (T - w)` where `w` is the weight of `transitionBits a`. -/
theorem norm_sq_altChain_eigenvec (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    {T : ℕ} (a : Fin T → Bool) :
    ‖π.altChain a ψ‖ ^ 2 =
      p ^ (univ.filter fun t => transitionBits a t = true).card *
      (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card := by
  obtain ⟨c, hc_vec, hc_norm⟩ := π.altChain_eigenvec_form hP0 hQ T a
  rw [hc_vec, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    π.jordanBasis_norm_sq hnorm hP0 hQ, hc_norm]

/-- Every alternating measurement chain maps an eigenstate `ψ ∈ Im(P0)` of `Q` into
`span {ψ, P1 ψ}`. -/
private theorem altChain_eigenvec_mem_span (π : ProjectorPair H) {ψ : H} {p : ℝ}
    (hP0 : π.P0 ψ = ψ) (hQ : π.acceptOp ψ = (p : ℂ) • ψ)
    {T : ℕ} (a : Fin T → Bool) :
    ∃ α β : ℂ, π.altChain a ψ = α • ψ + β • π.P1 ψ := by
  obtain ⟨c, hc_vec, -⟩ := π.altChain_eigenvec_form hP0 hQ T a
  obtain ⟨α, β, hspan⟩ := π.jordanBasis_mem_span ψ p _ _
  exact ⟨(c : ℂ) * α, (c : ℂ) * β, by rw [hc_vec, hspan, smul_add, mul_smul, mul_smul]⟩

/-- **Jordan 2D subspace orthogonality**: orthogonal eigenvectors `ψ₁, ψ₂ ∈ Im(P0)` of `Q`
generate mutually orthogonal `{P0, P1}`-invariant subspaces, so `altChain a ψ₁ ⊥ altChain a ψ₂`
for every outcome sequence `a`. -/
theorem inner_altChain_eq_zero_of_orthog (π : ProjectorPair H) {ψ₁ ψ₂ : H} {p₁ p₂ : ℝ}
    (hP0₁ : π.P0 ψ₁ = ψ₁) (hP0₂ : π.P0 ψ₂ = ψ₂)
    (hQ₁ : π.acceptOp ψ₁ = (p₁ : ℂ) • ψ₁) (hQ₂ : π.acceptOp ψ₂ = (p₂ : ℂ) • ψ₂)
    (horth : ⟪ψ₁, ψ₂⟫_ℂ = 0) {T : ℕ} (a : Fin T → Bool) :
    ⟪π.altChain a ψ₁, π.altChain a ψ₂⟫_ℂ = 0 := by
  obtain ⟨α₁, β₁, h1⟩ := π.altChain_eigenvec_mem_span hP0₁ hQ₁ a
  obtain ⟨α₂, β₂, h2⟩ := π.altChain_eigenvec_mem_span hP0₂ hQ₂ a
  have h12 : ⟪ψ₁, π.P1 ψ₂⟫_ℂ = 0 := by
    rw [← hP0₁, π.inner_P0_left, π.P0_P1_of_eigen hP0₂ hQ₂, inner_smul_right, horth, mul_zero]
  rw [h1, h2]
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, h12,
    π.inner_P1_left, π.P1_P1]

/-! ### Exact spectral Bernoulli mixture and witness-preserving amplification -/

/-- The self-adjoint restriction of `Q = P0 * P1 * P0` to `S0 = range P0`. -/
private noncomputable def acceptOpOnRange (π : ProjectorPair H) :
    LinearMap.range π.P0.toLinearMap →ₗ[ℂ] LinearMap.range π.P0.toLinearMap where
  toFun v := ⟨π.acceptOp v.val, ⟨π.P1 (π.P0 v.val), rfl⟩⟩
  map_add' u v := Subtype.ext (map_add π.acceptOp u.val v.val)
  map_smul' c u := Subtype.ext (map_smul π.acceptOp c u.val)

private theorem isSymmetric_acceptOpOnRange (π : ProjectorPair H) :
    (π.acceptOpOnRange).IsSymmetric := by
  intro u v
  change ⟪π.P0 (π.P1 (π.P0 u.val)), v.val⟫_ℂ = ⟪u.val, π.P0 (π.P1 (π.P0 v.val))⟫_ℂ
  rw [π.inner_P0_left, π.inner_P1_left, π.inner_P0_left]

/-- **Spectral Bernoulli mixture theorem** ([MarriottWatrous2005], Section 3, Theorem 3.3,
pp. 9-13): on a finite-dimensional Hilbert space `H`, `Im(P0)` admits an orthonormal eigenbasis
`{ψ_k}` of `Q` with eigenvalues `p_k ∈ [0, 1]` such that for **every** `ξ ∈ Im(P0)` and **every**
outcome sequence `a : Fin T → Bool`,
`‖altChain a ξ‖² = ∑ k, ‖⟪ψ_k, ξ⟫‖² * p_k ^ w * (1 - p_k) ^ (T - w)`. -/
theorem exists_spectral_altChain_mixture [FiniteDimensional ℂ H] (π : ProjectorPair H) :
    ∃ (d : ℕ) (ψ : Fin d → H) (p : Fin d → ℝ),
      (∀ k, ‖ψ k‖ = 1) ∧
      (∀ k, π.P0 (ψ k) = ψ k) ∧
      (∀ k, π.acceptOp (ψ k) = (p k : ℂ) • ψ k) ∧
      (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧
      (∀ ξ : H, π.P0 ξ = ξ →
        (∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 = ‖ξ‖ ^ 2) ∧
        (∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * p k = ‖π.P1 ξ‖ ^ 2) ∧
        ∀ {T : ℕ} (a : Fin T → Bool),
          ‖π.altChain a ξ‖ ^ 2 =
            ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 *
              (p k ^ (univ.filter fun t => transitionBits a t = true).card *
               (1 - p k) ^ (univ.filter fun t => transitionBits a t = false).card)) := by
  let S0 : Submodule ℂ H := LinearMap.range π.P0.toLinearMap
  let d : ℕ := Module.finrank ℂ S0
  have hsym := π.isSymmetric_acceptOpOnRange
  let b : OrthonormalBasis (Fin d) ℂ S0 := hsym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hsym.eigenvalues rfl
  let ψ : Fin d → H := fun k => (b k : H)
  have hnorm (k : Fin d) : ‖ψ k‖ = 1 := b.orthonormal.1 k
  have hP0 (k : Fin d) : π.P0 (ψ k) = ψ k := by
    obtain ⟨w, hw⟩ := (b k).property
    change π.P0 (b k : H) = (b k : H)
    rw [← hw]
    exact π.P0_P0 w
  have hQ (k : Fin d) : π.acceptOp (ψ k) = (ev k : ℂ) • ψ k :=
    congrArg Subtype.val (hsym.apply_eigenvectorBasis rfl k)
  have horth {j k : Fin d} (hjk : j ≠ k) : ⟪ψ j, ψ k⟫_ℂ = 0 := b.orthonormal.2 hjk
  refine ⟨d, ψ, ev, hnorm, hP0, hQ,
    fun k => π.eigenval_mem_Icc (norm_ne_zero_iff.mp (hnorm k ▸ one_ne_zero)) (hP0 k) (hQ k),
    fun ξ hξ0 => ?_⟩
  let ξS : S0 := ⟨ξ, ⟨ξ, hξ0⟩⟩
  have hexp : ξ = ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • ψ k := by
    simpa [ψ, ξS] using (congrArg Subtype.val (b.sum_repr' ξS)).symm
  have hsum_P1 : ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * ev k = ‖π.P1 ξ‖ ^ 2 := by
    have hinner : ⟪ξ, π.acceptOp ξ⟫_ℂ = ∑ k : Fin d, (‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 : ℂ) * (ev k : ℂ) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, hQ, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single_of_mem j (mem_univ j) fun k _ hkj => by simp [horth hkj],
        inner_self_eq_norm_sq_to_K, hnorm j, RCLike.ofReal_one, one_pow, mul_one, mul_left_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]
    have hlhs : (⟪ξ, π.acceptOp ξ⟫_ℂ).re = ‖π.P1 ξ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), π.inner_P1_left, π.P1_P1, RCLike.re_to_complex]
      congr 1
      change ⟪ξ, π.P0 (π.P1 (π.P0 ξ))⟫_ℂ = ⟪ξ, π.P1 ξ⟫_ℂ
      rw [hξ0, ← π.inner_P0_left, hξ0]
    simpa [hlhs, Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using
      (congrArg Complex.re hinner).symm
  refine ⟨by simpa [ψ, ξS] using b.sum_sq_norm_inner_right ξS, hsum_P1, fun {T} a => ?_⟩
  have hpyth : ‖∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)‖ ^ 2 =
      ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem j (mem_univ j) fun k _ hkj => by
      simp [inner_smul_left, inner_smul_right,
        π.inner_altChain_eq_zero_of_orthog (hP0 j) (hP0 k) (hQ j) (hQ k) (horth hkj.symm) a],
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show π.altChain a ξ = ∑ k : Fin d, ⟪ψ k, ξ⟫_ℂ • π.altChain a (ψ k) by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul], hpyth]
  exact Finset.sum_congr rfl fun k _ => by
    rw [norm_smul, mul_pow, π.norm_sq_altChain_eigenvec (hnorm k) (hP0 k) (hQ k) a]

/-- Helper for `sum_bernoulli_gt_half_le` and `one_sub_le_sum_bernoulli_gt_half`: applies
`Cslib.sum_prod_le_of_card_filter_le` to the Bernoulli distribution `b ↦ if b then p else 1 - p`. -/
private theorem sum_prod_bernoulli_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (target : Bool)
    (hG : 2 ≤ 3 * (if target then p else 1 - p)) (r : ℕ) :
    (∑ y : Fin (2 * r) → Bool with (univ.filter fun i => y i ∈ ({target} : Finset Bool)).card ≤ r,
      ∏ i : Fin (2 * r), (if y i then p else 1 - p)) ≤ (8 / 9 : ℝ) ^ r :=
  Cslib.sum_prod_le_of_card_filter_le (fun b => if b then p else 1 - p)
    (fun b => by cases b <;> simp <;> linarith) (by simp) {target} (by simpa using hG) r

private theorem sum_bernoulli_transitionBits (p : ℝ) (r : ℕ) :
    (∑ a : Fin (2 * r) → Bool with
        r < (univ.filter fun t => transitionBits a t = true).card,
      p ^ (univ.filter fun t => transitionBits a t = true).card *
      (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) =
    ∑ y : Fin (2 * r) → Bool with r < (univ.filter fun i => y i = true).card,
      ∏ i : Fin (2 * r), (if y i then p else 1 - p) :=
  Finset.sum_equiv (Equiv.ofBijective transitionBits (transitionBits_bijective (2 * r)))
    (by simp) (fun _ _ => by simp [prod_ite, prod_const])

/-- **Bernoulli majority-vote bound (upper tail)** for `p ≤ 1 / 3` over `2 r` trials. -/
private theorem sum_bernoulli_gt_half_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 3) (r : ℕ) :
    ∑ a : Fin (2 * r) → Bool with
        r < (univ.filter fun t => transitionBits a t = true).card,
      (p ^ (univ.filter fun t => transitionBits a t = true).card *
       (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) ≤
      (8 / 9 : ℝ) ^ r := by
  rw [sum_bernoulli_transitionBits]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
    fun y _ _ => Finset.prod_nonneg fun i _ => by cases y i <;> simp <;> linarith).trans
    (sum_prod_bernoulli_le hp0 (by linarith) false (by simp; linarith) r)
  simp only [mem_filter, mem_univ, true_and, mem_singleton] at hy ⊢
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
    (fun t => y t = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at htot
  omega

/-- **Bernoulli majority-vote bound (lower tail)** for `2 / 3 ≤ p ≤ 1` over `2 r` trials. -/
private theorem one_sub_le_sum_bernoulli_gt_half {p : ℝ} (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    1 - (8 / 9 : ℝ) ^ r ≤
      ∑ a : Fin (2 * r) → Bool with
          r < (univ.filter fun t => transitionBits a t = true).card,
        (p ^ (univ.filter fun t => transitionBits a t = true).card *
         (1 - p) ^ (univ.filter fun t => transitionBits a t = false).card) := by
  rw [sum_bernoulli_transitionBits]
  have hbad := sum_prod_bernoulli_le (by linarith) hp1 true (by simp; linarith) r
  simp only [mem_singleton] at hbad
  have htot : ∑ y : Fin (2 * r) → Bool, ∏ i : Fin (2 * r), (if y i then p else 1 - p) = 1 := by
    rw [← Fintype.sum_pow (fun b : Bool => if b then p else 1 - p) (2 * r)]
    simp
  rw [← sum_filter_add_sum_filter_not univ
    (fun y : Fin (2 * r) → Bool => r < (univ.filter fun i => y i = true).card)] at htot
  simp only [not_lt] at htot
  linarith

/-- **Marriott–Watrous witness-preserving soundness amplification**: if every unit state in
`Im(P0)` has `‖P1 ψ‖² ≤ 1 / 3`, then for **every** `ξ ∈ Im(P0)`, the strict-majority acceptance
probability over `2 r` alternating projective measurements is at most `(8 / 9) ^ r * ‖ξ‖²`. -/
theorem sum_norm_sq_altChain_le_of_sound [FiniteDimensional ℂ H] (π : ProjectorPair H)
    (hsound : ∀ ψ : H, ‖ψ‖ = 1 → π.P0 ψ = ψ → ‖π.P1 ψ‖ ^ 2 ≤ 1 / 3)
    (r : ℕ) {ξ : H} (hξ0 : π.P0 ξ = ξ) :
    ∑ a : Fin (2 * r) → Bool with
        r < (univ.filter fun t => transitionBits a t = true).card,
      ‖π.altChain a ξ‖ ^ 2 ≤ (8 / 9 : ℝ) ^ r * ‖ξ‖ ^ 2 := by
  obtain ⟨d, ψ, p, hnorm, hP0, hQ, hIcc, hmix⟩ := π.exists_spectral_altChain_mixture
  obtain ⟨hsum_norm, _, halt⟩ := hmix ξ hξ0
  simp_rw [halt]
  rw [Finset.sum_comm]
  calc _ = ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * _ :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ k : Fin d, ‖⟪ψ k, ξ⟫_ℂ‖ ^ 2 * (8 / 9 : ℝ) ^ r :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_bernoulli_gt_half_le (hIcc k).1
          (by
            have h1 := (π.norm_sq_P1_of_eigen (hP0 k) (hQ k)).symm.trans_le
              (hsound (ψ k) (hnorm k) (hP0 k))
            simpa [hnorm k] using h1) r) (sq_nonneg _)
    _ = (8 / 9 : ℝ) ^ r * ‖ξ‖ ^ 2 := by rw [← Finset.sum_mul, hsum_norm, mul_comm]

/-- **Marriott–Watrous witness-preserving completeness amplification**: if some unit state in
`Im(P0)` has `2 / 3 ≤ ‖P1 ψ‖²`, then there exists a unit state `ψ* ∈ Im(P0)` (in the exact
same witness space!) accepted by the strict-majority `2 r`-step alternating protocol with
probability at least `1 - (8 / 9) ^ r`. -/
theorem exists_one_sub_le_sum_norm_sq_altChain [FiniteDimensional ℂ H] (π : ProjectorPair H)
    {ψ : H} (hnorm : ‖ψ‖ = 1) (hP0 : π.P0 ψ = ψ) (hcomp : 2 / 3 ≤ ‖π.P1 ψ‖ ^ 2) (r : ℕ) :
    ∃ ψStar : H, ‖ψStar‖ = 1 ∧ π.P0 ψStar = ψStar ∧
      1 - (8 / 9 : ℝ) ^ r ≤
        ∑ a : Fin (2 * r) → Bool with
            r < (univ.filter fun t => transitionBits a t = true).card,
          ‖π.altChain a ψStar‖ ^ 2 := by
  obtain ⟨d, e, p, he_norm, he_P0, he_Q, he_Icc, hmix⟩ := π.exists_spectral_altChain_mixture
  obtain ⟨hsum_norm, hsum_P1, _⟩ := hmix ψ hP0
  rw [hnorm, one_pow] at hsum_norm
  obtain ⟨k0, hk0⟩ : ∃ k : Fin d, 2 / 3 ≤ p k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k0, -, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_norm.symm ▸ one_ne_zero)
    have hpos : 0 < ‖⟪e k0, ψ⟫_ℂ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk0)
    have := Finset.sum_lt_sum (f := fun k => ‖⟪e k, ψ⟫_ℂ‖ ^ 2 * p k)
      (fun k _ => mul_le_mul_of_nonneg_left (hlt k).le (sq_nonneg _))
      ⟨k0, mem_univ k0, mul_lt_mul_of_pos_left (hlt k0) hpos⟩
    rw [← Finset.sum_mul, hsum_norm, one_mul, hsum_P1] at this
    linarith
  refine ⟨e k0, he_norm k0, he_P0 k0, ?_⟩
  simp_rw [π.norm_sq_altChain_eigenvec (he_norm k0) (he_P0 k0) (he_Q k0)]
  exact one_sub_le_sum_bernoulli_gt_half hk0 (he_Icc k0).2 r

end ProjectorPair

end Cslib.Quantum
