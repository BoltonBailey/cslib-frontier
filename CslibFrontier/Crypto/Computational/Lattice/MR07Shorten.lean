/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.Potential
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.LinarithCast

/-!
# Finite lattice basis shortening step for `GIVP` from `IncGDD`

This module formalizes the finite geometric shortening step, exact executable rational orthogonal
target construction, Hadamard potential-drop iteration bound, and deterministic oracle-loop
soundness underlying [MicciancioRegev2007], Lemma 5.10 (December 27, 2005 author's copy, §5.3,
p. 24).

Given a full-rank family `S` of `n = rank L` linearly independent vectors in a lattice `L`, either
`S` already solves `GIVP^φ_{8γ}` (`‖S‖ ≤ 8γ φ(L)`), or `(L, S, ‖S‖ / 8)` is a valid instance of
`IncGDD^φ_{γ, 8}` (`isSolution_givp_or_isValidInstance_incGDD`). Selecting a longest vector `S i*`
(`‖S i*‖ = ‖S‖`) and a target `t` orthogonal to `{S j : j ≠ i*}` with
`(1/2) ‖S‖ ≤ ‖t‖ ≤ (9/16) ‖S‖`, any `IncGDD^φ_{γ, 8}` solution `u ∈ L` (`‖u - t‖ ≤ (1/4) ‖S‖`)
preserves linear independence, never increases `‖S‖`, and shrinks `sqNormProd S = ∏ j, ‖S j‖²` by
at least `(13/16)²` (`shortenStep_of_incGDD`).

When `L` has integral inner products (`∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z`, as discharged for
integer-span lattices by `Cslib.Algorithms.LatticeReduction.exists_int_inner_of_mem_span`),
Hadamard's inequality via `Cslib.Algorithms.LatticeReduction.one_le_gramPrefixDet` bounds
`sqNormProd S ≥ 1`, so any chain of shortening steps starting from `‖S₀ i‖² ≤ B` has length
strictly less than `shortenRoundBound n B = 2 * n * (Nat.log 2 B + 1)`
(`shortenSteps_lt_bound`). For rational families `S : Fin (m + 1) → Fin (m + 1) → ℚ`,
`ratOrthoTarget` computes a valid rational target without square roots using
`Cslib.LinearAlgebra.ratKernelBasis` and `Nat.sqrt` (`ratOrthoTarget_spec`).

Both a halting round-indexed oracle loop (`shortenLoop`, `shortenLoop_isSolution_givp`) and an
unconditional fixed-iteration guarded step (`shortenGuardedStep`, `shortenGuardedStep_invariants`,
`shortenGuardedStep_of_incGDD`, `shortenGuardedIter_isSolution_givp`) are provided for downstream
randomized PPT reductions. This module proves the finite deterministic/guarded shortening steps
only; probabilistic amplification, strict-PPT accounting, and the asymptotic `GIVP`/`SIVP` to
`SIS` reduction are separate work.

## Main definitions

* `Cslib.Crypto.MR07Shorten.sqNormProd`: product of squared norms `∏ j, ‖S j‖²`.
* `Cslib.Crypto.MR07Shorten.shortenRoundBound`: explicit round bound `2 * n * (Nat.log 2 B + 1)`.
* `Cslib.Crypto.MR07Shorten.sqNormRat`, `Cslib.Crypto.MR07Shorten.toEuclidean`,
  `Cslib.Crypto.MR07Shorten.maxSqNormIndex`, `Cslib.Crypto.MR07Shorten.ratOrthoScale`,
  `Cslib.Crypto.MR07Shorten.omitRowTable`, `Cslib.Crypto.MR07Shorten.ratOrthoTarget`: executable
  irrational-free rational orthogonal target construction.
* `Cslib.Crypto.MR07Shorten.ValidTargetOracle`, `Cslib.Crypto.MR07Shorten.shortenLoopFrom`,
  `Cslib.Crypto.MR07Shorten.shortenLoop`, `Cslib.Crypto.MR07Shorten.shortenGuardedStep`:
  round-indexed oracle loop and unconditional guarded shortening step.

## Main results

* `Cslib.Crypto.MR07Shorten.shortenStep_norm_le`, `Cslib.Crypto.MR07Shorten.shortenStep_pi_norm_le`,
  `Cslib.Crypto.MR07Shorten.shortenStep_sqNormProd_le`,
  `Cslib.Crypto.MR07Shorten.shortenStep_linearIndependent`,
  `Cslib.Crypto.MR07Shorten.shortenStep_of_incGDD`: one-round shortening invariants.
* `Cslib.Crypto.MR07Shorten.isSolution_givp_or_isValidInstance_incGDD`: dichotomy between solving
  `GIVP^φ_{8γ}` and forming a valid `IncGDD^φ_{γ, 8}` instance.
* `Cslib.Crypto.MR07Shorten.one_le_sqNormProd`, `Cslib.Crypto.MR07Shorten.shortenSteps_lt_bound`:
  Hadamard lower bound and finite iteration cap.
* `Cslib.Crypto.MR07Shorten.ratOrthoTarget_spec`: orthogonality and `(1/2, 9/16]` norm bounds for
  `ratOrthoTarget`.
* `Cslib.Crypto.MR07Shorten.shortenLoop_isSolution_givp`,
  `Cslib.Crypto.MR07Shorten.shortenGuardedStep_invariants`,
  `Cslib.Crypto.MR07Shorten.shortenGuardedStep_of_incGDD`,
  `Cslib.Crypto.MR07Shorten.shortenGuardedIter_isSolution_givp`: finite deterministic and
  fixed-iteration guarded shortening loop soundness.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Lemma 5.10 (December 27, 2005 author's copy, §5.3, p. 24).
-/

public section

open Cslib.Algorithms.LatticeReduction InnerProductSpace Module
open scoped RealInnerProductSpace

namespace Cslib.Crypto

namespace MR07Shorten

/-! ### 1. Abstract Euclidean One-Round Shortening Geometry -/

section NormedGeometry

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-- Product of squared Euclidean norms of a family of vectors, used as the shortening potential. -/
@[expose] noncomputable def sqNormProd (S : Fin n → E) : ℝ :=
  ∏ j : Fin n, ‖S j‖ ^ 2

/-- The squared-norm product is nonnegative. -/
theorem sqNormProd_nonneg (S : Fin n → E) : 0 ≤ sqNormProd S :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- If every vector has squared norm at most `B`, then `sqNormProd S ≤ B ^ n`. -/
theorem sqNormProd_le_pow {S : Fin n → E} {B : ℝ} (hB : ∀ i, ‖S i‖ ^ 2 ≤ B) :
    sqNormProd S ≤ B ^ n := by
  simpa [sqNormProd] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => sq_nonneg _) fun j _ => hB j

private theorem pi_norm_update_le {S : Fin n → E} {i : Fin n} {u : E} (hu : ‖u‖ ≤ ‖S‖) :
    ‖Function.update S i u‖ ≤ ‖S‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg S)).2
    ((Function.forall_update_iff S fun _ v => ‖v‖ ≤ ‖S‖).2 ⟨hu, fun j _ => norm_le_pi_norm S j⟩)

/-- The replacement vector `u` has norm at most `(13 / 16) * ‖S‖`. -/
theorem shortenStep_norm_le {S : Fin n → E} {t u : E}
    (ht_hi : ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖)
    (hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖) :
    ‖u‖ ≤ (13 / 16 : ℝ) * ‖S‖ :=
  (sub_add_cancel u t ▸ norm_add_le (u - t) t).trans (by linarith)

/-- Monotone norm invariant: replacing `S i` by `u` never increases `‖S‖`. -/
theorem shortenStep_pi_norm_le {S : Fin n → E} {i : Fin n} {t u : E}
    (ht_hi : ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖)
    (hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖) :
    ‖Function.update S i u‖ ≤ ‖S‖ :=
  pi_norm_update_le (by linarith [shortenStep_norm_le ht_hi hu_dist, norm_nonneg S])

/-- Strict potential drop: replacing a longest vector `S i` (`‖S i‖ = ‖S‖`) multiplies
`sqNormProd S` by at most `(13 / 16) ^ 2`. -/
theorem shortenStep_sqNormProd_le {S : Fin n → E} {i : Fin n} {t u : E}
    (hi : ‖S i‖ = ‖S‖)
    (ht_hi : ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖)
    (hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖) :
    sqNormProd (Function.update S i u) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd S := by
  rw [sqNormProd, sqNormProd,
    Finset.prod_apply_update_of_mem (Finset.mem_univ i) (fun _ (v : E) => ‖v‖ ^ 2),
    ← Finset.mul_prod_erase _ (fun j => ‖S j‖ ^ 2) (Finset.mem_univ i), ← mul_assoc, ← mul_pow, hi]
  have := shortenStep_norm_le ht_hi hu_dist
  gcongr

/-- Dichotomy: a full-rank family `S` in `L` either already solves `GIVP^φ_{8γ}` or forms a valid
`IncGDD^φ_{γ, 8}` instance at radius `r = ‖S‖ / 8`. -/
theorem isSolution_givp_or_isValidInstance_incGDD [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (L : Submodule ℤ E) (S : Fin (finrank ℤ L) → E)
    (hS_li : LinearIndependent ℝ S) (hS_mem : ∀ j, S j ∈ L) :
    GIVP.IsSolution φ (8 * γ) L S ∨ IncGDD.IsValidInstance φ γ L S (‖S‖ / 8) :=
  (lt_or_ge (γ * φ L) (‖S‖ / 8)).elim (fun h => Or.inr ⟨hS_li, hS_mem, h⟩) fun h =>
    Or.inl ⟨hS_li, hS_mem, fun j => (norm_le_pi_norm S j).trans (by linarith)⟩

end NormedGeometry

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private theorem pi_norm_pos_of_linearIndependent {S : Fin n → E} (hS : LinearIndependent ℝ S)
    (i : Fin n) : 0 < ‖S‖ :=
  lt_of_lt_of_le (norm_pos_iff.mpr (hS.ne_zero i)) (norm_le_pi_norm S i)

/-- Replacing the longest vector `S i*` by any vector `u` within `(1 / 4) * ‖S‖` of a target `t`
orthogonal to `{S j : j ≠ i*}` of norm `‖t‖ ≥ (1 / 2) * ‖S‖` preserves linear independence. -/
theorem shortenStep_linearIndependent {S : Fin n → E} (hS : LinearIndependent ℝ S)
    {i : Fin n} {t u : E}
    (ht_orth : ∀ j, j ≠ i → ⟪t, S j⟫ = 0)
    (ht_lo : (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖)
    (hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖) :
    LinearIndependent ℝ (Function.update S i u) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have hci : c i = 0 := (mul_eq_zero.mp <| by
    simpa only [inner_sum, inner_smul_right, inner_zero_right,
      Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun j v => c j * ⟪t, v⟫),
      Finset.sum_eq_zero (s := Finset.univ.erase i) (f := fun j => c j * ⟪t, S j⟫) fun j hj => by
        rw [ht_orth j (Finset.ne_of_mem_erase hj), mul_zero], add_zero]
      using congrArg (inner ℝ t) hc).resolve_right fun horth => by
    nlinarith [norm_sub_sq_real u t, real_inner_comm t u, sq_nonneg ‖u‖, norm_nonneg t,
      norm_nonneg (u - t), pi_norm_pos_of_linearIndependent hS i]
  exact Fintype.linearIndependent_iff.1 hS c (hc ▸ Finset.sum_congr rfl fun j _ => by
    rcases eq_or_ne j i with rfl | hji <;> simp [*])

/-- Bridge from `IncGDD.IsSolution 8 L S t (‖S‖ / 8) u` to the one-round shortening invariants. -/
theorem shortenStep_of_incGDD {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E}
    (hS_li : LinearIndependent ℝ S) (hS_mem : ∀ j, S j ∈ L)
    {i : Fin (finrank ℤ L)} (hi : ‖S i‖ = ‖S‖) {t u : E}
    (ht_orth : ∀ j, j ≠ i → ⟪t, S j⟫ = 0)
    (ht_lo : (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖)
    (ht_hi : ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖)
    (hu : IncGDD.IsSolution 8 L S t (‖S‖ / 8) u) :
    LinearIndependent ℝ (Function.update S i u) ∧
      (∀ j, Function.update S i u j ∈ L) ∧
      ‖Function.update S i u‖ ≤ ‖S‖ ∧
      sqNormProd (Function.update S i u) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd S := by
  have hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖ := by linarith [hu.dist_le]
  exact ⟨shortenStep_linearIndependent hS_li ht_orth ht_lo hu_dist,
    (Function.forall_update_iff S fun _ v => v ∈ L).2 ⟨hu.mem, fun j _ => hS_mem j⟩,
    shortenStep_pi_norm_le ht_hi hu_dist, shortenStep_sqNormProd_le hi ht_hi hu_dist⟩

/-! ### 2. Hadamard Potential Lower Bound & Finite Iteration Bound -/

/-- Hadamard lower bound for linearly independent families with integral Gram matrix,
proved via `Cslib.Algorithms.LatticeReduction.one_le_gramPrefixDet`. -/
theorem one_le_sqNormProd {S : Fin n → E} (hS : LinearIndependent ℝ S)
    (hGram : HasIntegralGram S) : 1 ≤ sqNormProd S := by
  have hdet : 1 ≤ gramPrefixDet S n := one_le_gramPrefixDet hS hGram le_rfl
  rw [gramPrefixDet, Finset.filter_true_of_mem fun j _ => j.isLt] at hdet
  exact hdet.trans <| Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ S j) 2

end InnerProductGeometry

/-- Explicit polynomial iteration cap `2 * n * (Nat.log 2 B + 1)` on shortening rounds. -/
@[expose] def shortenRoundBound (n B : ℕ) : ℕ :=
  2 * n * (Nat.log 2 B + 1)

/-- In dimension zero, `shortenRoundBound 0 B = 0`. -/
theorem shortenRoundBound_zero_left (B : ℕ) : shortenRoundBound 0 B = 0 := by
  simp [shortenRoundBound]

/-- After `shortenRoundBound n B` contractions by `(13 / 16) ^ 2`, a potential of at most `B ^ n`
drops below `1`. -/
theorem pow_shortenRoundBound_mul_lt_one {n B : ℕ} (hn : 0 < n) :
    ((13 / 16 : ℝ) ^ 2) ^ (shortenRoundBound n B) * (B : ℝ) ^ n < 1 := by
  have h1 : (((13 / 16 : ℝ) ^ 2) ^ 2) ^ (Nat.log 2 B + 1) * (B : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by norm_num : ((13 / 16 : ℝ) ^ 2) ^ 2 ≤ 1 / 2) _) (Nat.cast_nonneg B)).trans_lt <|
      (mul_lt_mul_of_pos_left
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two B :
          (B : ℝ) < (2 : ℝ) ^ (Nat.log 2 B + 1))
        (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
  simpa only [shortenRoundBound, mul_pow, ← pow_mul, mul_assoc, mul_comm (Nat.log 2 B + 1)] using
    pow_lt_one₀ (by positivity) h1 hn.ne'

/-- Pure `ℕ`-exponent potential-drop bound: a chain of shortening steps starting from `S₀` with
`∀ i, ‖S₀ i‖ ^ 2 ≤ B` has length strictly less than `shortenRoundBound n B` whenever `0 < n`. -/
theorem shortenSteps_lt_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n B k : ℕ} (hn : 0 < n) {seq : ℕ → Fin n → E}
    (hB : ∀ i, ‖seq 0 i‖ ^ 2 ≤ (B : ℝ))
    (hstep : ∀ j < k, sqNormProd (seq (j + 1)) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd (seq j))
    (hli : LinearIndependent ℝ (seq k)) (hGram : HasIntegralGram (seq k)) :
    k < shortenRoundBound n B := by
  by_contra! hge
  have hchain : ∀ m ≤ k, sqNormProd (seq m) ≤ ((13 / 16 : ℝ) ^ 2) ^ m * sqNormProd (seq 0) :=
    Nat.rec (fun _ => by simp) fun m ih hm => (hstep m (Nat.lt_of_succ_le hm)).trans <|
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by positivity)).trans_eq
        (by rw [Nat.succ_eq_add_one]; ring)
  linarith [(hchain k le_rfl).trans <| mul_le_mul
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hge) (sqNormProd_le_pow hB)
      (sqNormProd_nonneg _) (by positivity),
    pow_shortenRoundBound_mul_lt_one (B := B) hn, one_le_sqNormProd hli hGram]

/-! ### 3. Exact Executable Rational Orthogonal Target (`BareissElimination.ratKernelBasis`) -/

section RationalTarget

/-- Squared Euclidean norm of a rational vector `v : Fin n → ℚ`. -/
@[expose] def sqNormRat {n : ℕ} (v : Fin n → ℚ) : ℚ :=
  ∑ k : Fin n, (v k) ^ 2

/-- Embedding of `Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def toEuclidean {n : ℕ} (v : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => (v k : ℝ))

/-- Casting `sqNormRat v` to `ℝ` equals `‖toEuclidean v‖ ^ 2`. -/
theorem sqNormRat_cast_eq_norm_sq {n : ℕ} (v : Fin n → ℚ) :
    (sqNormRat v : ℝ) = ‖toEuclidean v‖ ^ 2 := by
  simp only [sqNormRat, toEuclidean, EuclideanSpace.norm_sq_eq,
    Rat.cast_sum, Rat.cast_pow, Real.norm_eq_abs, sq_abs]

/-- Every nonzero rational vector has strictly positive `sqNormRat`. -/
theorem sqNormRat_pos_of_ne_zero {n : ℕ} {v : Fin n → ℚ} (hv : v ≠ 0) : 0 < sqNormRat v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

/-- Computable exact rational index maximizing squared Euclidean norm among
`S : Fin (m + 1) → Fin (m + 1) → ℚ`. -/
@[expose] def maxSqNormIndex {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ) : Fin (m + 1) :=
  (List.finRange (m + 1)).foldl
    (fun best j => if sqNormRat (S best) < sqNormRat (S j) then j else best) 0

private theorem sqNormRat_le_foldl {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ) :
    ∀ (l : List (Fin (m + 1))) (init x : Fin (m + 1)), x ∈ init :: l →
      sqNormRat (S x) ≤ sqNormRat (S (l.foldl
        (fun best j => if sqNormRat (S best) < sqNormRat (S j) then j else best) init))
  | [], _, _, hx => by simp_all
  | a :: l, init, x, hx => by
    by_cases h : x ∈ l
    · exact sqNormRat_le_foldl S l _ x (List.mem_cons_of_mem _ h)
    · exact le_trans (by
        rcases (by simp_all : x = init ∨ x = a) with rfl | rfl <;>
          dsimp only <;> split_ifs <;> linarith)
        (sqNormRat_le_foldl S l _ _ List.mem_cons_self)

/-- Every vector in `S` has squared norm at most that of `S (maxSqNormIndex S)`. -/
theorem sqNormRat_le_maxSqNormIndex {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ)
    (j : Fin (m + 1)) :
    sqNormRat (S j) ≤ sqNormRat (S (maxSqNormIndex S)) :=
  sqNormRat_le_foldl S _ 0 j (List.mem_cons_of_mem _ (List.mem_finRange j))

/-- The vector selected by `maxSqNormIndex S` attains the Pi supremum norm `‖S‖`. -/
theorem norm_maxSqNormIndex_eq_pi_norm {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ) :
    ‖toEuclidean (S (maxSqNormIndex S))‖ = ‖fun j => toEuclidean (S j)‖ := by
  refine le_antisymm (norm_le_pi_norm (fun j => toEuclidean (S j)) (maxSqNormIndex S))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  cast_nlinarith [sqNormRat_le_maxSqNormIndex S j, sqNormRat_cast_eq_norm_sq (S j),
    sqNormRat_cast_eq_norm_sq (S (maxSqNormIndex S)), norm_nonneg (toEuclidean (S j)),
    norm_nonneg (toEuclidean (S (maxSqNormIndex S)))]

/-- Irrational-free rational scaling factor `ρ = (Nat.sqrt (64 * p * d) + 1) / (16 * d)` where
`p / d = sqS / sqV`, unconditionally satisfying
`(1 / 4) * (sqS / sqV) < ρ ^ 2 ≤ (9 / 16) ^ 2 * (sqS / sqV)`. -/
@[expose] def ratOrthoScale (sqS sqV : ℚ) : ℚ :=
  let q := sqS / sqV
  let p := q.num.toNat
  let d := q.den
  ((Nat.sqrt (64 * p * d) + 1 : ℕ) : ℚ) / (16 * (d : ℚ))

/-- Exact rational sandwich on `(ratOrthoScale sqS sqV) ^ 2` for positive rational squared norms. -/
theorem ratOrthoScale_sq_bounds {sqS sqV : ℚ} (hS : 0 < sqS) (hV : 0 < sqV) :
    (1 / 4 : ℚ) * (sqS / sqV) < (ratOrthoScale sqS sqV) ^ 2 ∧
      (ratOrthoScale sqS sqV) ^ 2 ≤ (9 / 16 : ℚ) ^ 2 * (sqS / sqV) := by
  dsimp only [ratOrthoScale]
  set q : ℚ := sqS / sqV
  set p : ℕ := q.num.toNat
  set d : ℕ := q.den
  have hnum : 0 < q.num := Rat.num_pos.mpr (div_pos hS hV)
  have hd : (0 : ℚ) < d := Nat.cast_pos.mpr q.den_nz.bot_lt
  have hpd : (1 : ℚ) ≤ p * d := by exact_mod_cast Nat.mul_pos (by omega : 0 < p) q.den_nz.bot_lt
  set s := Nat.sqrt (64 * p * d)
  have hlo : (64 * p * d : ℚ) < (s + 1 : ℚ) * (s + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt (64 * p * d)
  have hhi : (s : ℚ) * s ≤ 64 * p * d := by exact_mod_cast Nat.sqrt_le (64 * p * d)
  rw [div_pow, show q = (p : ℚ) / d by
    rw [← Rat.num_div_den q, ← Int.toNat_of_nonneg hnum.le, Int.cast_natCast]]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩ <;>
    · push_cast
      field_simp
      nlinarith [sq_nonneg ((s : ℚ) - 8)]

/-- `m × (m + 1)` `RatTable` whose rows are `{S j : j ≠ i}` ordered by `i.succAbove`. -/
@[expose] def omitRowTable {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ) (i : Fin (m + 1)) :
    Cslib.LinearAlgebra.RatTable :=
  Cslib.RowTable.ofMatrix (Matrix.of fun a k => S (i.succAbove a) k)

/-- Entry evaluation of `omitRowTable S i`. -/
theorem omitRowTable_toMatrix_apply {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ)
    (i : Fin (m + 1)) (a : Fin m) (k : Fin (m + 1)) :
    (omitRowTable S i).toMatrix a k = S (i.succAbove a) k := by
  simp [omitRowTable]

/-- Executable rational orthogonal target `t = ρ • v ∈ ℚ^{m+1}` computed via `ratKernelBasis` on
`omitRowTable S (maxSqNormIndex S)` and scaled by `ratOrthoScale`. -/
@[expose] def ratOrthoTarget {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ) : Fin (m + 1) → ℚ :=
  let iStar := maxSqNormIndex S
  let M := omitRowTable S iStar
  let vList := (Cslib.LinearAlgebra.ratKernelBasis M).headD []
  let v : Fin (m + 1) → ℚ := fun k => vList.getD k.val 0
  let ρ := ratOrthoScale (sqNormRat (S iStar)) (sqNormRat v)
  fun k => ρ * v k

/-- Specification of `ratOrthoTarget`: for any linearly independent rational family
`S : Fin (m + 1) → Fin (m + 1) → ℚ`, `t := toEuclidean (ratOrthoTarget S)` is orthogonal to every
`S j` with `j ≠ maxSqNormIndex S` and satisfies `(1 / 2) * ‖S‖ < ‖t‖ ≤ (9 / 16) * ‖S‖`. -/
theorem ratOrthoTarget_spec {m : ℕ} (S : Fin (m + 1) → Fin (m + 1) → ℚ)
    (hS : LinearIndependent ℝ (fun j => toEuclidean (S j))) :
    (∀ j, j ≠ maxSqNormIndex S →
      ⟪toEuclidean (ratOrthoTarget S), toEuclidean (S j)⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖fun j => toEuclidean (S j)‖ < ‖toEuclidean (ratOrthoTarget S)‖ ∧
    ‖toEuclidean (ratOrthoTarget S)‖ ≤ (9 / 16 : ℝ) * ‖fun j => toEuclidean (S j)‖ := by
  set iStar := maxSqNormIndex S
  let M := omitRowTable S iStar
  obtain ⟨_, _, _, _, hrank_eq, _, _, _, _, _, hker_len, hli, hspan⟩ :=
    Cslib.LinearAlgebra.rationalElim_spec M
  have hker_pos : 0 < (Cslib.LinearAlgebra.rationalElim M).kernelBasis.length :=
    hker_len.symm ▸ Nat.sub_pos_of_lt (hrank_eq.symm ▸ Nat.lt_succ_of_le
      (by simpa [M, omitRowTable] using Matrix.rank_le_card_height M.toMatrix))
  let v : Fin (m + 1) → ℚ := fun k => ((Cslib.LinearAlgebra.ratKernelBasis M).headD []).getD k.val 0
  have hv_eq : v = fun k =>
      ((Cslib.LinearAlgebra.rationalElim M).kernelBasis[0]'hker_pos).getD k.val 0 := by
    simp [v, Cslib.LinearAlgebra.ratKernelBasis, List.head?_eq_getElem?,
      List.getElem?_eq_getElem hker_pos]
  have hv_ker : M.toMatrix.mulVec v = 0 :=
    (LinearMap.mem_ker (f := M.toMatrix.mulVecLin)).mp <|
      hspan ▸ Submodule.subset_span ⟨⟨0, hker_pos⟩, hv_eq.symm⟩
  have hv_pos : 0 < sqNormRat v := sqNormRat_pos_of_ne_zero <| hv_eq ▸
    (show LinearIndependent ℚ
      (fun idx : Fin (Cslib.LinearAlgebra.rationalElim M).kernelBasis.length =>
      fun k : Fin (m + 1) => (Cslib.LinearAlgebra.rationalElim M).kernelBasis[idx.val].getD k.val 0)
      from hli).ne_zero ⟨0, hker_pos⟩
  obtain ⟨hlo_q, hhi_q⟩ := ratOrthoScale_sq_bounds
    (sqNormRat_pos_of_ne_zero (v := S iStar) fun h0 =>
      hS.ne_zero iStar (by ext k; simp [toEuclidean, h0])) hv_pos
  set ρ := ratOrthoScale (sqNormRat (S iStar)) (sqNormRat v)
  have hsq : sqNormRat (ratOrthoTarget S) = ρ ^ 2 * sqNormRat v := by
    simp [ratOrthoTarget, iStar, M, v, ρ, sqNormRat, mul_pow, ← Finset.mul_sum]
  simp only [← mul_div_assoc, div_lt_iff₀ hv_pos, le_div_iff₀ hv_pos, ← hsq] at hlo_q hhi_q
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [toEuclidean, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ratOrthoTarget, ← Rat.cast_mul, ← Rat.cast_sum]
    exact mod_cast (show ∑ k, S (iStar.succAbove a) k * (ρ * v k) =
        ρ * ((omitRowTable S iStar).toMatrix.mulVec v a) by
      simp only [Matrix.mulVec, dotProduct, omitRowTable,
        Cslib.RowTable.toMatrix_ofMatrix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..).trans
      (by
        rw [show (omitRowTable S iStar).toMatrix.mulVec v a = 0 from congr_fun hv_ker a,
          mul_zero])
  · rw [← norm_maxSqNormIndex_eq_pi_norm S]
    constructor <;> cast_nlinarith [hlo_q, hhi_q, sqNormRat_cast_eq_norm_sq (ratOrthoTarget S),
      sqNormRat_cast_eq_norm_sq (S iStar), norm_nonneg (toEuclidean (ratOrthoTarget S)),
      norm_nonneg (toEuclidean (S iStar))]

end RationalTarget

/-! ### 4. Finite Deterministic Oracle-Loop & Guarded-Step Reductions (MR07 Lemma 5.10) -/

section ShortenLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate that `stepTarget S = (i*, t)` supplies a valid orthogonal shortening target for
any linearly independent family `S` in `L`. -/
@[expose] def ValidTargetOracle (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E) : Prop :=
  ∀ S : Fin (finrank ℤ L) → E, LinearIndependent ℝ S → (∀ j, S j ∈ L) →
    let (i, t) := stepTarget S
    ‖S i‖ = ‖S‖ ∧ (∀ j, j ≠ i → ⟪t, S j⟫ = 0) ∧
      (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖ ∧ ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖

/-- Finite shortening loop starting at round index `r` with `fuel` rounds remaining.
At round `r`, queries `oracles r` on the current family `S`, target `(stepTarget S).2`, and radius
`‖S‖ / 8`; if the returned candidate `u` lies in `L` and satisfies `‖u - t‖ ≤ (1 / 4) * ‖S‖`,
replaces `S i` by `u` and advances to round `r + 1`; otherwise halts and returns `S`.

Passing round-indexed `oracles : ℕ → ...` supports both deterministic single-oracle loops
(`fun _ => oracle`) and randomized independent-round reductions (where round `r` depends only on
the state reached after rounds `0, …, r - 1` and fresh randomness at round `r`). -/
@[expose] noncomputable def shortenLoopFrom (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracles : ℕ → (Fin (finrank ℤ L) → E) → E → ℝ → Option E) :
    ℕ → ℕ → (Fin (finrank ℤ L) → E) → (Fin (finrank ℤ L) → E)
  | _, 0, S => S
  | r, fuel + 1, S =>
    let (i, t) := stepTarget S
    match oracles r S t (‖S‖ / 8) with
    | some u =>
      haveI := Classical.propDecidable (u ∈ L ∧ ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖)
      if u ∈ L ∧ ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖ then
        shortenLoopFrom L stepTarget oracles (r + 1) fuel (Function.update S i u)
      else
        S
    | none => S

/-- Finite shortening loop starting from round `0` for at most `fuel` rounds. -/
noncomputable abbrev shortenLoop (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracles : ℕ → (Fin (finrank ℤ L) → E) → E → ℝ → Option E)
    (fuel : ℕ) (S : Fin (finrank ℤ L) → E) : Fin (finrank ℤ L) → E :=
  shortenLoopFrom L stepTarget oracles 0 fuel S

private theorem shortenLoopFrom_invariant (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracles : ℕ → (Fin (finrank ℤ L) → E) → E → ℝ → Option E)
    (hTarget : ValidTargetOracle L stepTarget) :
    ∀ (fuel r : ℕ) (S : Fin (finrank ℤ L) → E),
      LinearIndependent ℝ S → (∀ j, S j ∈ L) →
      let Sout := shortenLoopFrom L stepTarget oracles r fuel S
      LinearIndependent ℝ Sout ∧ (∀ j, Sout j ∈ L) ∧ ‖Sout‖ ≤ ‖S‖ ∧
      ((∃ k < fuel,
          let Sk := shortenLoopFrom L stepTarget oracles r k S
          Sout = Sk ∧
          match oracles (r + k) Sk (stepTarget Sk).2 (‖Sk‖ / 8) with
          | some u => ¬ (u ∈ L ∧ ‖u - (stepTarget Sk).2‖ ≤ (1 / 4 : ℝ) * ‖Sk‖)
          | none => True) ∨
        sqNormProd Sout ≤ ((13 / 16 : ℝ) ^ 2) ^ fuel * sqNormProd S)
  | 0, _, _, hli, hmem => ⟨hli, hmem, le_rfl, Or.inr (by simp [shortenLoopFrom])⟩
  | fuel + 1, r, S, hli, hmem => by
    have ⟨hi, horth, hlo, hhi⟩ := hTarget S hli hmem
    cases hcall : oracles r S (stepTarget S).2 (‖S‖ / 8) with
    | none =>
      simp only [shortenLoopFrom, hcall]
      exact ⟨hli, hmem, le_rfl,
        Or.inl ⟨0, Nat.zero_lt_succ _, rfl, by simp [shortenLoopFrom, hcall]⟩⟩
    | some u =>
      by_cases hvalid : u ∈ L ∧ ‖u - (stepTarget S).2‖ ≤ (1 / 4 : ℝ) * ‖S‖
      · have hstep m : shortenLoopFrom L stepTarget oracles r (m + 1) S =
            shortenLoopFrom L stepTarget oracles (r + 1) m
              (Function.update S (stepTarget S).1 u) := by
          simp only [shortenLoopFrom, hcall, hvalid, and_self, ↓reduceIte]
        obtain ⟨hli', hmem', hnorm', hpot'⟩ :=
          shortenStep_of_incGDD hli hmem hi horth hlo hhi ⟨hvalid.1, by linarith [hvalid.2]⟩
        obtain ⟨hli_o, hmem_o, hnorm_o, hor⟩ :=
          shortenLoopFrom_invariant L stepTarget oracles hTarget fuel (r + 1) _ hli' hmem'
        simp only [hstep]
        exact ⟨hli_o, hmem_o, hnorm_o.trans hnorm', hor.elim
          (fun ⟨k, hk, heq, hhalt⟩ => Or.inl ⟨k + 1, Nat.succ_lt_succ hk, by rwa [hstep],
            by rwa [hstep, show r + (k + 1) = r + 1 + k by omega]⟩)
          (fun hpot_o => Or.inr <| hpot_o.trans <|
            (mul_le_mul_of_nonneg_left hpot' (by positivity)).trans_eq (by ring))⟩
      · simp only [shortenLoopFrom, hcall, hvalid, ↓reduceIte]
        exact ⟨hli, hmem, le_rfl, Or.inl ⟨0, Nat.zero_lt_succ _, rfl,
          by simpa only [add_zero, shortenLoopFrom, hcall] using hvalid⟩⟩

/-- Finite round-by-round soundness of the MR07 Lemma 5.10 shortening loop: starting from a
full-rank family `S₀` in a lattice `L` with integral inner products (`∀ x ∈ L, ∀ y ∈ L,
∃ z : ℤ, ⟪x, y⟫ = z`) and `∀ j, ‖S₀ j‖ ^ 2 ≤ B`, if for every round `k < shortenRoundBound
(finrank ℤ L) B` the `k`-th oracle succeeds on the visited state `S_k := shortenLoop ... k S₀`
whenever `S_k` is a valid `IncGDD^φ_{γ, 8}` instance, then `shortenLoop` outputs a `GIVP^φ_{8γ}`
solution `S_out` with `‖S_out‖ ≤ ‖S₀‖`.

Quantifying `hOracle` solely over the single visited state `S_k` at each round `k` supports
union-bounding per-round failure probability directly across independent coin tapes. -/
theorem shortenLoop_isSolution_givp (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (oracles : ℕ → (Fin (finrank ℤ L) → E) → E → ℝ → Option E)
    (hTarget : ValidTargetOracle L stepTarget)
    (hL_gram : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z)
    (B : ℕ) (S₀ : Fin (finrank ℤ L) → E)
    (hS₀_li : LinearIndependent ℝ S₀) (hS₀_mem : ∀ j, S₀ j ∈ L)
    (hB : ∀ j, ‖S₀ j‖ ^ 2 ≤ (B : ℝ))
    (hOracle : ∀ k < shortenRoundBound (finrank ℤ L) B,
      let Sk := shortenLoop L stepTarget oracles k S₀
      IncGDD.IsValidInstance φ γ L Sk (‖Sk‖ / 8) →
      ∃ u, oracles k Sk (stepTarget Sk).2 (‖Sk‖ / 8) = some u ∧
        IncGDD.IsSolution 8 L Sk (stepTarget Sk).2 (‖Sk‖ / 8) u) :
    let S_out := shortenLoop L stepTarget oracles (shortenRoundBound (finrank ℤ L) B) S₀
    GIVP.IsSolution φ (8 * γ) L S_out ∧ ‖S_out‖ ≤ ‖S₀‖ := by
  by_cases hn : finrank ℤ L = 0
  · simp only [hn, shortenRoundBound_zero_left, shortenLoop, shortenLoopFrom]
    exact ⟨⟨hS₀_li, hS₀_mem, fun j => absurd j.isLt (by omega)⟩, le_rfl⟩
  · obtain ⟨hli_o, hmem_o, hnorm_o, hor⟩ := shortenLoopFrom_invariant L stepTarget oracles
      hTarget (shortenRoundBound (finrank ℤ L) B) 0 S₀ hS₀_li hS₀_mem
    refine ⟨hor.elim (fun ⟨k, hk, heq, hhalt⟩ =>
      (isSolution_givp_or_isValidInstance_incGDD φ γ L _ hli_o hmem_o).resolve_right fun hval => by
        obtain ⟨u, hcall, hsol⟩ := hOracle k hk (by rwa [heq] at hval)
        rw [zero_add, hcall] at hhalt
        exact hhalt ⟨hsol.mem, by linarith [hsol.dist_le]⟩)
      fun hpot_o => by
        linarith [one_le_sqNormProd hli_o fun i j => hL_gram _ (hmem_o i) _ (hmem_o j),
          hpot_o.trans (mul_le_mul_of_nonneg_left (sqNormProd_le_pow hB) (by positivity)),
          pow_shortenRoundBound_mul_lt_one (B := B) (Nat.pos_of_ne_zero hn)], hnorm_o⟩

/-- Unconditional guarded shortening step for fixed-iteration loops (`IsPPTOn.iterateWith_spec`):
replaces `S i` by `u` when `u ∈ L`, `‖u‖ < ‖S i‖`, and `Function.update S i u` is linearly
independent, and otherwise leaves `S` unchanged. -/
@[expose] noncomputable def shortenGuardedStep (L : Submodule ℤ E) (S : Fin (finrank ℤ L) → E)
    (i : Fin (finrank ℤ L)) (u : E) : Fin (finrank ℤ L) → E :=
  haveI := Classical.propDecidable
    (u ∈ L ∧ ‖u‖ < ‖S i‖ ∧ LinearIndependent ℝ (Function.update S i u))
  if u ∈ L ∧ ‖u‖ < ‖S i‖ ∧ LinearIndependent ℝ (Function.update S i u) then
    Function.update S i u
  else
    S

/-- Unconditional support invariants of `shortenGuardedStep`: holds for every candidate `u : E`. -/
theorem shortenGuardedStep_invariants {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E}
    (hS_li : LinearIndependent ℝ S) (hS_mem : ∀ j, S j ∈ L)
    (i : Fin (finrank ℤ L)) (u : E) :
    let S' := shortenGuardedStep L S i u
    LinearIndependent ℝ S' ∧ (∀ j, S' j ∈ L) ∧ ‖S'‖ ≤ ‖S‖ := by
  dsimp only [shortenGuardedStep]
  split_ifs with h
  · exact ⟨h.2.2, (Function.forall_update_iff S fun _ v => v ∈ L).2 ⟨h.1, fun j _ => hS_mem j⟩,
      pi_norm_update_le (h.2.1.le.trans (norm_le_pi_norm S i))⟩
  · exact ⟨hS_li, hS_mem, le_rfl⟩

/-- On every valid `IncGDD` shortening candidate, `shortenGuardedStep` accepts and contracts
`sqNormProd` by at most `(13 / 16) ^ 2`. -/
theorem shortenGuardedStep_of_incGDD {L : Submodule ℤ E} {S : Fin (finrank ℤ L) → E}
    (hS_li : LinearIndependent ℝ S)
    {i : Fin (finrank ℤ L)} (hi : ‖S i‖ = ‖S‖) {t u : E}
    (ht_orth : ∀ j, j ≠ i → ⟪t, S j⟫ = 0)
    (ht_lo : (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖)
    (ht_hi : ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖)
    (hu : IncGDD.IsSolution 8 L S t (‖S‖ / 8) u) :
    shortenGuardedStep L S i u = Function.update S i u ∧
      sqNormProd (shortenGuardedStep L S i u) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd S := by
  have hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖ := by linarith [hu.dist_le]
  have heq : shortenGuardedStep L S i u = Function.update S i u :=
    ite_eq_left ⟨hu.mem,
      by linarith [shortenStep_norm_le ht_hi hu_dist, pi_norm_pos_of_linearIndependent hS_li i],
      shortenStep_linearIndependent hS_li ht_orth ht_lo hu_dist⟩
  exact ⟨heq, heq ▸ shortenStep_sqNormProd_le hi ht_hi hu_dist⟩

/-- Fixed-iteration guarded-loop soundness (tailored for `IsPPTOn.iterateWith_spec`):
any sequence `seq` stepping by `shortenGuardedStep` from `S₀` preserves `LinearIndependent`,
membership in `L`, and `‖seq k‖ ≤ ‖S₀‖` unconditionally at every step, and reaches a
`GIVP^φ_{8γ}` solution by step `K = shortenRoundBound (finrank ℤ L) B` whenever every valid
`IncGDD` round `k < K` receives an `IncGDD.IsSolution`. -/
theorem shortenGuardedIter_isSolution_givp (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (L : Submodule ℤ E)
    (stepTarget : (Fin (finrank ℤ L) → E) → Fin (finrank ℤ L) × E)
    (hTarget : ValidTargetOracle L stepTarget)
    (hL_gram : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z)
    (B : ℕ) (seq : ℕ → Fin (finrank ℤ L) → E) (cand : ℕ → E)
    (hS₀_li : LinearIndependent ℝ (seq 0)) (hS₀_mem : ∀ j, seq 0 j ∈ L)
    (hB : ∀ j, ‖seq 0 j‖ ^ 2 ≤ (B : ℝ))
    (hstep : ∀ k < shortenRoundBound (finrank ℤ L) B,
      seq (k + 1) = shortenGuardedStep L (seq k) (stepTarget (seq k)).1 (cand k))
    (hGood : ∀ k < shortenRoundBound (finrank ℤ L) B,
      IncGDD.IsValidInstance φ γ L (seq k) (‖seq k‖ / 8) →
      IncGDD.IsSolution 8 L (seq k) (stepTarget (seq k)).2 (‖seq k‖ / 8) (cand k)) :
    let K := shortenRoundBound (finrank ℤ L) B
    GIVP.IsSolution φ (8 * γ) L (seq K) ∧ ‖seq K‖ ≤ ‖seq 0‖ := by
  set K := shortenRoundBound (finrank ℤ L) B
  have hinv : ∀ k ≤ K,
      LinearIndependent ℝ (seq k) ∧ (∀ j, seq k j ∈ L) ∧ ∀ a ≤ k, ‖seq k‖ ≤ ‖seq a‖ :=
    Nat.rec (fun _ => ⟨hS₀_li, hS₀_mem, fun a ha => by rw [Nat.le_zero.mp ha]⟩) fun k ih hk =>
      let ⟨hli, hmem, hmono⟩ := ih (Nat.le_of_succ_le hk)
      let ⟨hli', hmem', hnorm'⟩ :=
        shortenGuardedStep_invariants hli hmem (stepTarget (seq k)).1 (cand k)
      ⟨hstep k (Nat.lt_of_succ_le hk) ▸ hli', hstep k (Nat.lt_of_succ_le hk) ▸ hmem', fun a ha =>
        (eq_or_lt_of_le ha).elim (· ▸ le_rfl) fun hlt =>
          (hstep k (Nat.lt_of_succ_le hk) ▸ hnorm').trans (hmono a (Nat.le_of_lt_succ hlt))⟩
  obtain ⟨hliK, hmemK, hmonoK⟩ := hinv K le_rfl
  refine ⟨?_, hmonoK 0 (Nat.zero_le K)⟩
  by_cases hn : finrank ℤ L = 0
  · exact ⟨hliK, hmemK, fun j => absurd j.isLt (by omega)⟩
  · by_contra hnot
    refine Nat.lt_irrefl K (shortenSteps_lt_bound (Nat.pos_of_ne_zero hn) hB (fun k hk => ?_) hliK
      fun i j => hL_gram _ (hmemK i) _ (hmemK j))
    obtain ⟨hlik, hmemk, _⟩ := hinv k hk.le
    have ⟨hi, horth, hlo, hhi⟩ := hTarget (seq k) hlik hmemk
    rw [hstep k hk]
    exact (shortenGuardedStep_of_incGDD hlik hi horth hlo hhi (hGood k hk <|
      (isSolution_givp_or_isValidInstance_incGDD φ γ L (seq k) hlik hmemk).resolve_left fun hsol =>
        hnot ⟨hliK, hmemK, fun j => (norm_le_pi_norm (seq K) j).trans <| (hmonoK k hk.le).trans <|
          (pi_norm_le_iff_of_nonneg
            ((norm_nonneg _).trans (hsol.norm_le ⟨0, Nat.pos_of_ne_zero hn⟩))).2
            hsol.norm_le⟩)).2

end ShortenLoop

end MR07Shorten

end Cslib.Crypto
