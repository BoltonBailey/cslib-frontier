/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Small-Exponent and Random-Linear-Combination Batch Verification

This module formalizes an algebraic and exact-`PMF` core for random-linear-combination and
small-exponent batch verification motivated by Bellare, Garay, and Rabin (*Fast Batch Verification
for Modular Exponentiation and Digital Signatures*, EUROCRYPT 1998), together with instantiations to
batch Schnorr verification and batch bilinear-pairing (BLS-style) verification.

## Overview

1. **Additive full-scalar `ZMod q` batch check (`batchCheckAdd`):**
   Over any `[AddCommGroup G] [Module (ZMod q) G]`, `batchCheckAdd s lhs rhs` checks
   `∑ i, s i • lhs i = ∑ i, s i • rhs i`.
   - When every claim holds (`∀ i, lhs i = rhs i`), every scalar vector passes
     (`batchCheckAdd_of_forall_eq`).
   - When `q` is prime (`[Fact q.Prime]`) and `∃ i, lhs i ≠ rhs i`, scalar vectors that pass and
     agree away from coordinate `i` agree at `i`, giving `card ≤ q ^ (m - 1)` and false-accept
     probability `≤ (q : ℝ≥0∞)⁻¹` in any `ZMod q`-vector space. When `dim G > 1` the inequality
     can be strict.
   - When all discrepancies lie in the span of `lhs i - rhs i` — in particular whenever
     `Fintype.card G = q` (a prime-order cyclic group) — the check is the vanishing of a nonzero
     linear functional on `Fin m → ZMod q`, so the false-accept probability is exactly
     `(q : ℝ≥0∞)⁻¹` and `card = q ^ (m - 1)`, independent of the batch size `m`. This is
     `Cslib.Probability.uniformOfFintype_map_linearComb` from
     `CslibFrontier/Probability/LinearCombination.lean`, the library's shared statement that a
     nonzero linear functional of a uniform field vector is uniform.

2. **Multiplicative small-exponent batch check (`batchCheckMul`, `batchCheckMulPos`):**
   Over any `[CommGroup G]` and exponent bound `L` (`[NeZero L]`, covering `L = 2 ^ ℓ`),
   `batchCheckMul s lhs rhs` checks `∏ i, lhs i ^ (s i).val = ∏ i, rhs i ^ (s i).val` for
   `s : Fin m → Fin L`.
   - Under `NoSmallOrder L (lhs i * (rhs i)⁻¹)` (meaning `e ^ d ≠ 1` for all `0 < d < L`,
     equivalently `orderOf e = 0 ∨ L ≤ orderOf e`, which holds for prime group order `q ≥ L` with
     `e ≠ 1`, for infinite-order `e` with `orderOf e = 0`, and for finite-order `e ≠ 1` with
     `orderOf e ≠ 0` when all prime divisors of `orderOf e` are `≥ L`), at most `L ^ (m - 1)`
     exponent tuples pass, giving false-accept probability `≤ (L : ℝ≥0∞)⁻¹`.
   - For `m = 1`, `s = 0` is the unique passing exponent, establishing exact tightness
     (`card = 1`, `Pr = L⁻¹`).
   - The shifted positive-exponent variant `batchCheckMulPos` (`1 + (s i).val ∈ {1, ..., L}`) keeps
     the `≤ L⁻¹` bound for every `m` and eliminates all false accepts at `m = 1` when
     `NoSmallOrder (L + 1) (lhs 0 * (rhs 0)⁻¹)`.

3. **Concrete protocol instantiations (`SchnorrEntry`, `PairingEntry`):**
   - `batchVerifySchnorr` checks `(∑ s_i * z_i) • g = ∑ s_i • R_i + ∑ (s_i * c_i) • pk_i` and
     `batchVerifySchnorrSmall` uses small exponents `s : Fin m → Fin L` (`L ≤ q`), reducing directly
     to `batchCheckAdd` and `batchCheckMul` (via `Multiplicative G`) to inherit `≤ q⁻¹` (exact `q⁻¹`
     when `Fintype.card G = q`) and `≤ L⁻¹`.
   - `batchVerifyPairing` collapses `2m` pairings to `m + 1` pairings
     (`pair (∑ s_i • σ_i) g₂ = ∑ s_i • pair H_i pk_i`), and `batchVerifyPairingShared` collapses
     shared-public-key batches to `2` pairings total
     (`pair (∑ s_i • σ_i) g₂ = pair (∑ s_i • H_i) pk`), both reducing directly to `batchCheckAdd` in
     the target group `GT`.

## Main definitions

* `Cslib.Crypto.Protocols.BatchVerify.batchCheckAdd`: random-linear-combination batch check over a
  `ZMod q`-module.
* `Cslib.Crypto.Protocols.BatchVerify.NoSmallOrder`: absence of nontrivial exponents `0 < d < L`
  killing a group element `e`.
* `Cslib.Crypto.Protocols.BatchVerify.batchCheckMul`: small-exponent multiplicative batch check
  with exponents in `{0, ..., L - 1}`.
* `Cslib.Crypto.Protocols.BatchVerify.batchCheckMulPos`: positive small-exponent multiplicative
  batch check with exponents in `{1, ..., L}`.
* `Cslib.Crypto.Protocols.BatchVerify.SchnorrEntry`,
  `Cslib.Crypto.Protocols.BatchVerify.SchnorrEntry.valid`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifySchnorr`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifySchnorrSmall`: full-scalar and small-exponent batch
  Schnorr verification.
* `Cslib.Crypto.Protocols.BatchVerify.PairingEntry`,
  `Cslib.Crypto.Protocols.BatchVerify.PairingEntry.valid`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairing`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairingShared`: multi-key and shared-public-key
  batch bilinear-pairing (BLS-style) verification.

## Main results

* `Cslib.Crypto.Protocols.BatchVerify.batchCheckAdd_iff_sum_sub_eq_zero`,
  `Cslib.Crypto.Protocols.BatchVerify.batchCheckAdd_of_forall_eq`: `batchCheckAdd` in terms of the
  discrepancies, and its completeness.
* `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckAdd_le`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckAdd_le_inv_q`: `≤ 1 / q` soundness over any
  `ZMod q`-vector space.
* `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckAdd_eq_inv_q_of_mem_span`,
  `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckAdd_eq`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckAdd_eq_inv_q`: exact `= 1 / q` false-accept
  law when discrepancies lie in a 1D span (in particular when `Fintype.card G = q`).
* `Cslib.Crypto.Protocols.BatchVerify.noSmallOrder_iff`,
  `Cslib.Crypto.Protocols.BatchVerify.noSmallOrder_of_prime_card`,
  `Cslib.Crypto.Protocols.BatchVerify.noSmallOrder_of_minFac`: `NoSmallOrder` as a condition on
  `orderOf`, and two sufficient conditions.
* `Cslib.Crypto.Protocols.BatchVerify.batchCheckMul_iff_prod_mul_inv_eq_one`,
  `Cslib.Crypto.Protocols.BatchVerify.batchCheckMul_of_forall_eq`,
  `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckMul_le`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckMul_le_inv`: completeness and `≤ 1 / L`
  small-exponent soundness.
* `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckMul_singleton_eq_one`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckMul_singleton_eq_inv`: exact `1 / L` tightness
  at `m = 1`.
* `Cslib.Crypto.Protocols.BatchVerify.batchCheckMulPos_iff_prod_mul_inv_eq_one`,
  `Cslib.Crypto.Protocols.BatchVerify.batchCheckMulPos_of_forall_eq`,
  `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckMulPos_le`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchCheckMulPos_le_inv`,
  `Cslib.Crypto.Protocols.BatchVerify.card_filter_batchCheckMulPos_singleton_eq_zero`: positive
  small-exponent completeness, `≤ 1 / L` soundness, and exact `0` error at `m = 1`.
* `Cslib.Crypto.Protocols.BatchVerify.batchVerifySchnorr_iff_batchCheckAdd`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifySchnorr_of_forall_valid`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifySchnorr_le_inv_q`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifySchnorr_eq_inv_q`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifySchnorrSmall_iff_batchCheckMul`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifySchnorrSmall_le_inv`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifySchnorrSmall_le_inv_q_add_inv`: batch Schnorr
  completeness and soundness.
* `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairing_iff_batchCheckAdd`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairing_of_forall_valid`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifyPairing_le_inv_q`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifyPairing_eq_inv_q`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairingShared_iff_batchCheckAdd`,
  `Cslib.Crypto.Protocols.BatchVerify.batchVerifyPairingShared_of_forall_valid`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifyPairingShared_le_inv_q`,
  `Cslib.Crypto.Protocols.BatchVerify.eval_batchVerifyPairingShared_eq_inv_q`: batch pairing
  completeness and soundness.

## Scope

This module is a standalone algebraic and exact finite-`PMF` core for random-linear-combination and
small-exponent batch verification, together with reductions to batch Schnorr and batch pairing
equations. Bellare, Garay, and Rabin (EUROCRYPT 1998) serve as background motivation: no
primary-source theorem, section, or page locators in BGR98 are claimed, and no cited BGR98
endpoint is registered in `CslibFrontierResults`. Beyond BGR98's `{0, 1}^ℓ` (`L = 2 ^ ℓ`)
prime-order exponentiation test (`batchCheckMul` and `batchVerifySchnorrSmall`), this module
includes the positive-exponent `{1, ..., L}` extension (`batchCheckMulPos`) and the additive/pairing
extensions (`batchCheckAdd`, `batchVerifyPairing`, `batchVerifyPairingShared`). Multi-exponentiation
algorithms, computational cost models, Fiat–Shamir or random-oracle derivation of batching scalars,
subgroup-membership testing algorithms, and signature unforgeability or malleability games are out
of scope.

## References

* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998.
-/

public section

namespace Cslib.Crypto.Protocols.BatchVerify

open Cslib.Probability
open scoped ENNReal

/-! ### Private counting and `PMF` helpers -/

/-- If any two tuples satisfying `P` that agree away from coordinate `i` also agree at `i`, then at
most `|α| ^ (m - 1)` tuples in `Fin m → α` satisfy `P`. -/
private theorem card_filter_le_of_agree_off {α : Type*} [Fintype α] {m : ℕ} (i : Fin m)
    (P : (Fin m → α) → Prop) [DecidablePred P]
    (h : ∀ s s' : Fin m → α, P s → P s' → (∀ j, j ≠ i → s j = s' j) → s i = s' i) :
    (Finset.univ.filter P).card ≤ Fintype.card α ^ (m - 1) := by
  have hinj : Set.InjOn (fun (s : Fin m → α) (j : {j // j ≠ i}) => s j)
      (Finset.univ.filter P : Finset (Fin m → α)) := by
    intro s hs s' hs' hss'
    have hoff : ∀ j, j ≠ i → s j = s' j := fun j hj => congrFun hss' ⟨j, hj⟩
    have hi := h s s' (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).right
      (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).right hoff
    funext j
    by_cases hj : j = i
    · rw [hj, hi]
    · exact hoff j hj
  have hcard := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fin] at hcard

/-- If at most `k ^ (m - 1)` of the tuples in `Fin m → α` satisfy `P`, where `k = |α|` and `m` is
positive, a uniform tuple satisfies `P` with probability at most `1 / k`. -/
private theorem uniform_map_decide_le_inv {α : Type*} [Fintype α] [Nonempty α] {m k : ℕ}
    (hk : Fintype.card α = k) (i : Fin m) (P : (Fin m → α) → Prop) [DecidablePred P]
    (h : (Finset.univ.filter P).card ≤ k ^ (m - 1)) :
    ((PMF.uniformOfFintype (Fin m → α)).map fun s => decide (P s)) true ≤ (k : ℝ≥0∞)⁻¹ := by
  subst hk
  have hle : Fintype.card α * (Finset.univ.filter P).card ≤ 1 * Fintype.card (Fin m → α) := by
    rw [one_mul, Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card α * (Finset.univ.filter P).card
        ≤ Fintype.card α * Fintype.card α ^ (m - 1) := Nat.mul_le_mul_left _ h
      _ = Fintype.card α ^ m := by rw [← pow_succ', Nat.sub_add_cancel i.pos]
  have hpr := PMF.toOuterMeasure_uniformOfFintype_le_div (P := P) Fintype.card_pos hle
  rw [PMF.map_decide_apply_true]
  rwa [Nat.cast_one, one_div] at hpr

/-- Cancellation identity `k ^ n * (k ^ (n + 1))⁻¹ = k⁻¹` in `ℝ≥0∞` for nonzero `k : ℕ`. -/
private theorem pow_mul_pow_succ_inv {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    ((k ^ n : ℕ) : ℝ≥0∞) * ((k ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = (k : ℝ≥0∞)⁻¹ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hpn0 : (k : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n hk0
  have hpnt : (k : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top hkt
  rw [Nat.cast_pow, Nat.cast_pow, pow_succ, ENNReal.mul_inv (Or.inl hpn0) (Or.inl hpnt),
    ← mul_assoc, ENNReal.mul_inv_cancel hpn0 hpnt, one_mul]

/-- Transporting `PMF.map` probability across pointwise equivalent decidable predicates. -/
private theorem uniform_map_decide_congr {β : Type*} [Fintype β] [Nonempty β]
    {P Q : β → Prop} [DecidablePred P] [DecidablePred Q] (hiff : ∀ x, P x ↔ Q x) :
    ((PMF.uniformOfFintype β).map fun x => decide (P x)) true =
      ((PMF.uniformOfFintype β).map fun x => decide (Q x)) true := by
  have hfun : (fun x : β => decide (P x)) = fun x => decide (Q x) :=
    funext fun x => decide_eq_decide.mpr (hiff x)
  rw [hfun]

/-! ### Additive full-scalar `ZMod q` batch verification -/

section AdditiveBatch

variable {q m : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Random-linear-combination batch check over a `ZMod q`-module: checks
`∑ i, s i • lhs i = ∑ i, s i • rhs i`. -/
@[expose] def batchCheckAdd (s : Fin m → ZMod q) (lhs rhs : Fin m → G) : Prop :=
  ∑ i, s i • lhs i = ∑ i, s i • rhs i

/-- Decidability of `batchCheckAdd`. -/
instance instDecidableBatchCheckAdd [DecidableEq G] (s : Fin m → ZMod q) (lhs rhs : Fin m → G) :
    Decidable (batchCheckAdd s lhs rhs) :=
  inferInstanceAs (Decidable (∑ i, s i • lhs i = ∑ i, s i • rhs i))

/-- Reformulation of `batchCheckAdd` in terms of per-claim discrepancies `lhs i - rhs i`. -/
theorem batchCheckAdd_iff_sum_sub_eq_zero (s : Fin m → ZMod q) (lhs rhs : Fin m → G) :
    batchCheckAdd s lhs rhs ↔ ∑ i, s i • (lhs i - rhs i) = 0 := by
  simp only [batchCheckAdd, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]

/-- **Completeness of `batchCheckAdd`**: if every claim `lhs i = rhs i` holds, then every scalar
vector `s : Fin m → ZMod q` passes. -/
theorem batchCheckAdd_of_forall_eq {lhs rhs : Fin m → G} (h : ∀ i, lhs i = rhs i)
    (s : Fin m → ZMod q) :
    batchCheckAdd s lhs rhs := by
  rw [batchCheckAdd]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

end AdditiveBatch

section AdditivePrimeOrder

variable {q m : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Cardinality soundness of `batchCheckAdd` (arbitrary `ZMod q`-vector space)**: if some claim
fails (`lhs i ≠ rhs i`), at most `q ^ (m - 1)` scalar tuples pass `batchCheckAdd`. -/
theorem card_filter_batchCheckAdd_le [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, lhs i ≠ rhs i) :
    (Finset.univ.filter fun s : Fin m → ZMod q => batchCheckAdd s lhs rhs).card ≤ q ^ (m - 1) := by
  obtain ⟨i, hi⟩ := hbad
  have hagree : ∀ s s' : Fin m → ZMod q, batchCheckAdd s lhs rhs → batchCheckAdd s' lhs rhs →
      (∀ j, j ≠ i → s j = s' j) → s i = s' i := by
    intro s s' hs hs' hoff
    rw [batchCheckAdd_iff_sum_sub_eq_zero] at hs hs'
    have hsub : ∑ j, (s j - s' j) • (lhs j - rhs j) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hs, hs', sub_self]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoff j hj, sub_self, zero_smul])
      (fun hni => absurd (Finset.mem_univ i) hni)] at hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hi))
  simpa only [ZMod.card] using
    card_filter_le_of_agree_off i (fun s : Fin m → ZMod q => batchCheckAdd s lhs rhs) hagree

/-- **Soundness of `batchCheckAdd` in `ℝ≥0∞` (arbitrary `ZMod q`-vector space)**: if some claim
fails, uniform `s : Fin m → ZMod q` passes with probability at most `(q : ℝ≥0∞)⁻¹`, independent of
the batch size `m`. -/
theorem eval_batchCheckAdd_le_inv_q [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, lhs i ≠ rhs i) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s => decide (batchCheckAdd s lhs rhs)) true ≤
      (q : ℝ≥0∞)⁻¹ :=
  hbad.elim fun i _ =>
    uniform_map_decide_le_inv (ZMod.card q) i _ (card_filter_batchCheckAdd_le hbad)

/-- **Exact `PMF` law when all discrepancies lie in a 1D span**: if `lhs i ≠ rhs i` and every
discrepancy `lhs j - rhs j` is a `ZMod q`-multiple `c j • (lhs i - rhs i)`, then `batchCheckAdd`
is the vanishing of the linear functional `s ↦ ∑ j, s j * c j` with `c i ≠ 0`, which is uniform on
`ZMod q` by `Cslib.Probability.uniformOfFintype_map_linearComb`. So uniform `s` passes with
probability exactly `(q : ℝ≥0∞)⁻¹`, independent of `m`. -/
theorem eval_batchCheckAdd_eq_inv_q_of_mem_span [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, lhs i ≠ rhs i ∧ ∀ j : Fin m, ∃ c : ZMod q,
      lhs j - rhs j = c • (lhs i - rhs i)) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s => decide (batchCheckAdd s lhs rhs)) true =
      (q : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi, hspan⟩ := hbad
  have he : lhs i - rhs i ≠ 0 := sub_ne_zero.mpr hi
  choose c hc using hspan
  have hci : c i ≠ 0 := fun h0 => he (by rw [hc i, h0, zero_smul])
  have hiff (s : Fin m → ZMod q) : batchCheckAdd s lhs rhs ↔ ∑ j, s j * c j = 0 := by
    have hsum : ∑ j, s j • (lhs j - rhs j) = (∑ j, s j * c j) • (lhs i - rhs i) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul, ← hc j]
    rw [batchCheckAdd_iff_sum_sub_eq_zero, hsum, smul_eq_zero, or_iff_left he]
  rw [uniform_map_decide_congr hiff]
  change ((PMF.uniformOfFintype (Fin m → ZMod q)).map
    ((fun y : ZMod q => decide (y = 0)) ∘ fun s => ∑ j, s j * c j)) true = _
  rw [← PMF.map_comp, uniformOfFintype_map_linearComb hci, PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, ZMod.card]

/-- **Exact cardinality law when all discrepancies lie in a 1D span**: if `lhs i ≠ rhs i` and every
discrepancy `lhs j - rhs j` is a `ZMod q`-multiple of `lhs i - rhs i`, then exactly `q ^ (m - 1)`
scalar tuples pass `batchCheckAdd`. -/
private theorem card_filter_batchCheckAdd_eq_of_mem_span [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, lhs i ≠ rhs i ∧ ∀ j : Fin m, ∃ c : ZMod q,
      lhs j - rhs j = c • (lhs i - rhs i)) :
    (Finset.univ.filter fun s : Fin m → ZMod q => batchCheckAdd s lhs rhs).card = q ^ (m - 1) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hpr := eval_batchCheckAdd_eq_inv_q_of_mem_span hbad
  obtain ⟨i, -⟩ := hbad
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← pow_mul_pow_succ_inv hq n] at hpr
  have hinv0 : ((q ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hinvt : ((q ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ hq))
  simpa only [Nat.add_sub_cancel, Set.mem_ofPred_eq] using
    Nat.cast_injective ((ENNReal.mul_left_inj hinv0 hinvt).mp hpr)

/-- In a group of prime order `q`, every discrepancy is a multiple of any nonzero one. -/
private theorem exists_ne_and_forall_smul_of_card_eq [Fintype G] (hcard : Fintype.card G = q)
    {lhs rhs : Fin m → G} (hbad : ∃ i : Fin m, lhs i ≠ rhs i) :
    ∃ i : Fin m, lhs i ≠ rhs i ∧ ∀ j : Fin m, ∃ c : ZMod q,
      lhs j - rhs j = c • (lhs i - rhs i) := by
  obtain ⟨i, hi⟩ := hbad
  have hbij := ZMod.smul_left_bijective_of_card_eq hcard (sub_ne_zero.mpr hi)
  exact ⟨i, hi, fun j => (hbij.surjective (lhs j - rhs j)).imp fun _ hc => hc.symm⟩

/-- **Exact cardinality law in a prime-order cyclic group (`Fintype.card G = q`)**: if some claim
fails, exactly `q ^ (m - 1)` scalar tuples pass `batchCheckAdd`. -/
theorem card_filter_batchCheckAdd_eq [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {lhs rhs : Fin m → G} (hbad : ∃ i : Fin m, lhs i ≠ rhs i) :
    (Finset.univ.filter fun s : Fin m → ZMod q => batchCheckAdd s lhs rhs).card = q ^ (m - 1) :=
  card_filter_batchCheckAdd_eq_of_mem_span (exists_ne_and_forall_smul_of_card_eq hcard hbad)

/-- **Exact `PMF` false-accept probability `= 1 / q` in a prime-order cyclic group**: when
`Fintype.card G = q` and some claim fails, uniform `s : Fin m → ZMod q` passes with exact
probability `(q : ℝ≥0∞)⁻¹`, independent of `m`. -/
theorem eval_batchCheckAdd_eq_inv_q [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q)
    {lhs rhs : Fin m → G} (hbad : ∃ i : Fin m, lhs i ≠ rhs i) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s => decide (batchCheckAdd s lhs rhs)) true =
      (q : ℝ≥0∞)⁻¹ :=
  eval_batchCheckAdd_eq_inv_q_of_mem_span (exists_ne_and_forall_smul_of_card_eq hcard hbad)

end AdditivePrimeOrder

/-! ### Multiplicative small-exponent batch verification -/

section MultiplicativeBatch

variable {G : Type*} [CommGroup G]

/-- Small-order-free condition at exponent bound `L`: no exponent `0 < d < L` kills `e`. -/
@[expose] def NoSmallOrder (L : ℕ) (e : G) : Prop :=
  ∀ d : ℕ, 0 < d → d < L → e ^ d ≠ 1

/-- `NoSmallOrder L e` says that `e` has infinite order (`orderOf e = 0`) or order at least
`L`. -/
theorem noSmallOrder_iff {L : ℕ} {e : G} :
    NoSmallOrder L e ↔ orderOf e = 0 ∨ L ≤ orderOf e := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_le] at hcon
    exact h (orderOf e) (Nat.pos_of_ne_zero hcon.left) hcon.right (pow_orderOf_eq_one e)
  · intro hord d hdPos hdLt hpow
    rcases hord with h0 | hle
    · have hpos : 0 < orderOf e :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hdPos, hpow⟩)
      omega
    · have hle' : orderOf e ≤ d := orderOf_le_of_pow_eq_one hdPos hpow
      omega

/-- In a finite group of prime order `q` with `L ≤ q`, every non-identity element satisfies
`NoSmallOrder L e`. -/
theorem noSmallOrder_of_prime_card [Fintype G] {q L : ℕ} [Fact q.Prime]
    (hcard : Fintype.card G = q) (hL : L ≤ q) {e : G} (he : e ≠ 1) :
    NoSmallOrder L e := by
  have hdvd : orderOf e ∣ q := hcard ▸ orderOf_dvd_card
  have hne1 : orderOf e ≠ 1 := by
    intro h1
    exact he (orderOf_eq_one_iff.mp h1)
  have heq : orderOf e = q := ((Fact.out : q.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  exact noSmallOrder_iff.mpr (Or.inr (heq ▸ hL))

/-- If `e ≠ 1` and, whenever `e` has finite order (`orderOf e ≠ 0`), every prime divisor of
`orderOf e` is at least `L`, then `NoSmallOrder L e` (handling infinite-order `orderOf e = 0`
without vacuity). -/
theorem noSmallOrder_of_minFac {L : ℕ} {e : G} (he : e ≠ 1)
    (hprime : orderOf e ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ orderOf e → L ≤ p) :
    NoSmallOrder L e := by
  by_cases h0 : orderOf e = 0
  · exact noSmallOrder_iff.mpr (Or.inl h0)
  · have hne1 : orderOf e ≠ 1 := fun h1 => he (orderOf_eq_one_iff.mp h1)
    have hmp : (orderOf e).minFac.Prime := Nat.minFac_prime hne1
    have hmdvd : (orderOf e).minFac ∣ orderOf e := Nat.minFac_dvd (orderOf e)
    have hleOrd : (orderOf e).minFac ≤ orderOf e := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hmdvd
    exact noSmallOrder_iff.mpr (Or.inr ((hprime h0 _ hmp hmdvd).trans hleOrd))

/-- Small-exponent multiplicative batch check: for exponents `s : Fin m → Fin L` in
`{0, ..., L - 1}`, checks `∏ i, lhs i ^ (s i).val = ∏ i, rhs i ^ (s i).val`. -/
@[expose] def batchCheckMul {m L : ℕ} (s : Fin m → Fin L) (lhs rhs : Fin m → G) : Prop :=
  ∏ i, lhs i ^ (s i).val = ∏ i, rhs i ^ (s i).val

/-- Decidability of `batchCheckMul`. -/
instance instDecidableBatchCheckMul [DecidableEq G] {m L : ℕ} (s : Fin m → Fin L)
    (lhs rhs : Fin m → G) :
    Decidable (batchCheckMul s lhs rhs) :=
  inferInstanceAs (Decidable (∏ i, lhs i ^ (s i).val = ∏ i, rhs i ^ (s i).val))

/-- Reformulation of `batchCheckMul` via per-claim discrepancies `lhs i * (rhs i)⁻¹`. -/
theorem batchCheckMul_iff_prod_mul_inv_eq_one {m L : ℕ} (s : Fin m → Fin L)
    (lhs rhs : Fin m → G) :
    batchCheckMul s lhs rhs ↔ ∏ i, (lhs i * (rhs i)⁻¹) ^ (s i).val = 1 := by
  simp only [batchCheckMul, mul_pow, inv_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    mul_inv_eq_one]

/-- **Completeness of `batchCheckMul`**: if every claim holds, every exponent tuple passes. -/
theorem batchCheckMul_of_forall_eq {m L : ℕ} {lhs rhs : Fin m → G} (h : ∀ i, lhs i = rhs i)
    (s : Fin m → Fin L) :
    batchCheckMul s lhs rhs := by
  rw [batchCheckMul]
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

/-- Under `NoSmallOrder L e`, two exponents `a, b : Fin L` producing the same `e ^ (k + a.val)`
must be equal. -/
private theorem fin_eq_of_pow_shift_eq {L : ℕ} {e : G} (hord : NoSmallOrder L e) (shift : ℕ)
    {a b : Fin L} (heq : e ^ (shift + a.val) = e ^ (shift + b.val)) :
    a = b := by
  have hlt_absurd : ∀ x y : Fin L, x.val < y.val →
      e ^ (shift + x.val) = e ^ (shift + y.val) → False := by
    intro x y hxy hpow
    have hsplit : shift + y.val = (shift + x.val) + (y.val - x.val) := by omega
    conv_rhs at hpow => rw [hsplit, pow_add]
    rw [left_eq_mul] at hpow
    exact hord (y.val - x.val) (by omega) (by omega) hpow
  rcases lt_trichotomy a.val b.val with hlt | heqv | hgt
  · exact (hlt_absurd a b hlt heq).elim
  · exact Fin.ext heqv
  · exact (hlt_absurd b a hgt heq.symm).elim

/-- Counting bound shared by `batchCheckMul` (`shift = 0`) and `batchCheckMulPos` (`shift = 1`):
if `P s` says that the discrepancies raised to the exponents `shift + (s i).val` multiply to `1`
and some discrepancy satisfies `NoSmallOrder L`, at most `L ^ (m - 1)` exponent tuples satisfy
`P`. -/
private theorem card_filter_le_of_iff_prod_pow_shift {m L : ℕ} (shift : ℕ) {lhs rhs : Fin m → G}
    (P : (Fin m → Fin L) → Prop) [DecidablePred P]
    (hP : ∀ s, P s ↔ ∏ i, (lhs i * (rhs i)⁻¹) ^ (shift + (s i).val) = 1)
    (hbad : ∃ i : Fin m, NoSmallOrder L (lhs i * (rhs i)⁻¹)) :
    (Finset.univ.filter P).card ≤ L ^ (m - 1) := by
  obtain ⟨i, hi⟩ := hbad
  have hagree : ∀ s s' : Fin m → Fin L, P s → P s' → (∀ j, j ≠ i → s j = s' j) → s i = s' i := by
    intro s s' hs hs' hoff
    have hs₁ := (hP s).mp hs
    have hs₂ := (hP s').mp hs'
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hs₁ hs₂
    have herase : ∏ j ∈ Finset.univ.erase i, (lhs j * (rhs j)⁻¹) ^ (shift + (s j).val) =
        ∏ j ∈ Finset.univ.erase i, (lhs j * (rhs j)⁻¹) ^ (shift + (s' j).val) :=
      Finset.prod_congr rfl fun j hj => by rw [hoff j (Finset.ne_of_mem_erase hj)]
    rw [herase] at hs₁
    exact fin_eq_of_pow_shift_eq hi shift (mul_right_cancel (hs₁.trans hs₂.symm))
  simpa only [Fintype.card_fin] using card_filter_le_of_agree_off i P hagree

/-- **Small-exponent cardinality soundness**: if some claim's discrepancy `lhs i * (rhs i)⁻¹`
satisfies `NoSmallOrder L`, at most `L ^ (m - 1)` tuples in `Fin m → Fin L` pass `batchCheckMul`.
-/
theorem card_filter_batchCheckMul_le [DecidableEq G] {m L : ℕ} {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, NoSmallOrder L (lhs i * (rhs i)⁻¹)) :
    (Finset.univ.filter fun s : Fin m → Fin L => batchCheckMul s lhs rhs).card ≤ L ^ (m - 1) :=
  card_filter_le_of_iff_prod_pow_shift 0 _
    (fun s => by simpa only [zero_add] using batchCheckMul_iff_prod_mul_inv_eq_one s lhs rhs) hbad

/-- **Small-exponent `PMF` soundness (`ℝ≥0∞`)**: if some claim's discrepancy satisfies
`NoSmallOrder L`, uniform `s : Fin m → Fin L` passes `batchCheckMul` with probability at most
`(L : ℝ≥0∞)⁻¹`. -/
theorem eval_batchCheckMul_le_inv {m L : ℕ} [NeZero L] [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, NoSmallOrder L (lhs i * (rhs i)⁻¹)) :
    ((PMF.uniformOfFintype (Fin m → Fin L)).map fun s => decide (batchCheckMul s lhs rhs)) true ≤
      (L : ℝ≥0∞)⁻¹ :=
  hbad.elim fun i _ =>
    uniform_map_decide_le_inv (Fintype.card_fin L) i _ (card_filter_batchCheckMul_le hbad)

/-- **Tightness of `batchCheckMul` at `m = 1` (cardinality)**: when `NoSmallOrder L` holds for the
sole claim, `s = fun _ => 0` is the unique passing exponent tuple (`card = 1 = L ^ 0`). -/
theorem card_filter_batchCheckMul_singleton_eq_one {L : ℕ} [NeZero L] [DecidableEq G]
    {lhs rhs : Fin 1 → G} (hbad : NoSmallOrder L (lhs 0 * (rhs 0)⁻¹)) :
    (Finset.univ.filter fun s : Fin 1 → Fin L => batchCheckMul s lhs rhs).card = 1 := by
  have hset : (Finset.univ.filter fun s : Fin 1 → Fin L => batchCheckMul s lhs rhs) =
      {fun _ => (0 : Fin L)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      batchCheckMul_iff_prod_mul_inv_eq_one, Fin.prod_univ_one]
    constructor
    · intro hs
      funext j
      fin_cases j
      have hpow : (lhs 0 * (rhs 0)⁻¹) ^ (0 + (s 0).val) =
          (lhs 0 * (rhs 0)⁻¹) ^ (0 + (0 : Fin L).val) := by
        simpa only [zero_add, Fin.val_zero, pow_zero] using hs
      exact fin_eq_of_pow_shift_eq hbad 0 hpow
    · intro hs
      rw [hs]
      simp only [Fin.val_zero, pow_zero]
  rw [hset, Finset.card_singleton]

/-- **Tightness of `batchCheckMul` at `m = 1` (`PMF`)**: the false-accept probability equals
`(L : ℝ≥0∞)⁻¹` exactly (matching the upper bound `eval_batchCheckMul_le_inv`). -/
theorem eval_batchCheckMul_singleton_eq_inv {L : ℕ} [NeZero L] [DecidableEq G]
    {lhs rhs : Fin 1 → G} (hbad : NoSmallOrder L (lhs 0 * (rhs 0)⁻¹)) :
    ((PMF.uniformOfFintype (Fin 1 → Fin L)).map fun s => decide (batchCheckMul s lhs rhs)) true =
      (L : ℝ≥0∞)⁻¹ := by
  simp only [PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, Set.mem_ofPred_eq,
    card_filter_batchCheckMul_singleton_eq_one hbad, Fintype.card_fun, Fintype.card_fin,
    pow_one, Nat.cast_one, one_mul]

/-- Positive small-exponent multiplicative batch check: for `s : Fin m → Fin L`, uses exponents
`1 + (s i).val ∈ {1, ..., L}`. -/
@[expose] def batchCheckMulPos {m L : ℕ} (s : Fin m → Fin L) (lhs rhs : Fin m → G) : Prop :=
  ∏ i, lhs i ^ (1 + (s i).val) = ∏ i, rhs i ^ (1 + (s i).val)

/-- Decidability of `batchCheckMulPos`. -/
instance instDecidableBatchCheckMulPos [DecidableEq G] {m L : ℕ} (s : Fin m → Fin L)
    (lhs rhs : Fin m → G) :
    Decidable (batchCheckMulPos s lhs rhs) :=
  inferInstanceAs (Decidable (∏ i, lhs i ^ (1 + (s i).val) = ∏ i, rhs i ^ (1 + (s i).val)))

/-- Reformulation of `batchCheckMulPos` via per-claim discrepancies `lhs i * (rhs i)⁻¹`. -/
theorem batchCheckMulPos_iff_prod_mul_inv_eq_one {m L : ℕ} (s : Fin m → Fin L)
    (lhs rhs : Fin m → G) :
    batchCheckMulPos s lhs rhs ↔ ∏ i, (lhs i * (rhs i)⁻¹) ^ (1 + (s i).val) = 1 := by
  simp only [batchCheckMulPos, mul_pow, inv_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    mul_inv_eq_one]

/-- **Completeness of `batchCheckMulPos`**. -/
theorem batchCheckMulPos_of_forall_eq {m L : ℕ} {lhs rhs : Fin m → G} (h : ∀ i, lhs i = rhs i)
    (s : Fin m → Fin L) :
    batchCheckMulPos s lhs rhs := by
  rw [batchCheckMulPos]
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

/-- **Soundness of `batchCheckMulPos` (cardinality)**: at most `L ^ (m - 1)` exponent tuples pass
whenever some discrepancy satisfies `NoSmallOrder L`. -/
theorem card_filter_batchCheckMulPos_le [DecidableEq G] {m L : ℕ} {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, NoSmallOrder L (lhs i * (rhs i)⁻¹)) :
    (Finset.univ.filter fun s : Fin m → Fin L => batchCheckMulPos s lhs rhs).card ≤
      L ^ (m - 1) :=
  card_filter_le_of_iff_prod_pow_shift 1 _
    (fun s => batchCheckMulPos_iff_prod_mul_inv_eq_one s lhs rhs) hbad

/-- **Soundness of `batchCheckMulPos` (`ℝ≥0∞`)**: false-accept probability is at most
`(L : ℝ≥0∞)⁻¹`. -/
theorem eval_batchCheckMulPos_le_inv {m L : ℕ} [NeZero L] [DecidableEq G] {lhs rhs : Fin m → G}
    (hbad : ∃ i : Fin m, NoSmallOrder L (lhs i * (rhs i)⁻¹)) :
    ((PMF.uniformOfFintype (Fin m → Fin L)).map fun s =>
      decide (batchCheckMulPos s lhs rhs)) true ≤ (L : ℝ≥0∞)⁻¹ :=
  hbad.elim fun i _ =>
    uniform_map_decide_le_inv (Fintype.card_fin L) i _ (card_filter_batchCheckMulPos_le hbad)

/-- **Zero false accepts for `batchCheckMulPos` at `m = 1`**: since `1 + (s 0).val ∈ {1, ..., L}`,
`NoSmallOrder (L + 1)` eliminates every false accept when batching a single equation. -/
theorem card_filter_batchCheckMulPos_singleton_eq_zero {L : ℕ} [DecidableEq G]
    {lhs rhs : Fin 1 → G} (hbad : NoSmallOrder (L + 1) (lhs 0 * (rhs 0)⁻¹)) :
    (Finset.univ.filter fun s : Fin 1 → Fin L => batchCheckMulPos s lhs rhs).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  have h1 : (lhs 0 * (rhs 0)⁻¹) ^ (1 + (s 0).val) = 1 := by
    simpa only [Fin.prod_univ_one] using (batchCheckMulPos_iff_prod_mul_inv_eq_one s lhs rhs).mp hs
  exact hbad (1 + (s 0).val) (by omega) (by omega) h1

end MultiplicativeBatch

/-! ### Batch Schnorr verification -/

/-- A single Schnorr verification entry `(pk, R, c, z)` over an additive `ZMod q`-module `G`. -/
structure SchnorrEntry (q : ℕ) (G : Type*) where
  /-- Signer/prover public key `pk`. -/
  pk : G
  /-- Commitment / nonce group element `R`. -/
  R : G
  /-- Challenge scalar `c`. -/
  c : ZMod q
  /-- Response scalar `z`. -/
  z : ZMod q

section SchnorrBatch

variable {q m : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Individual Schnorr verification equation `e.z • g = e.R + e.c • e.pk`. -/
@[expose] def SchnorrEntry.valid (g : G) (e : SchnorrEntry q G) : Prop :=
  e.z • g = e.R + e.c • e.pk

/-- Decidability of `SchnorrEntry.valid`. -/
instance instDecidableSchnorrValid [DecidableEq G] (g : G) (e : SchnorrEntry q G) :
    Decidable (e.valid g) :=
  inferInstanceAs (Decidable (e.z • g = e.R + e.c • e.pk))

/-- Full-scalar batch Schnorr verification: checks
`(∑ i, s i * (entries i).z) • g = (∑ i, s i • (entries i).R) +
  ∑ i, (s i * (entries i).c) • (entries i).pk`. -/
@[expose] def batchVerifySchnorr (g : G) (s : Fin m → ZMod q)
    (entries : Fin m → SchnorrEntry q G) : Prop :=
  (∑ i, s i * (entries i).z) • g =
    (∑ i, s i • (entries i).R) + ∑ i, (s i * (entries i).c) • (entries i).pk

/-- Decidability of `batchVerifySchnorr`. -/
instance instDecidableBatchVerifySchnorr [DecidableEq G] (g : G) (s : Fin m → ZMod q)
    (entries : Fin m → SchnorrEntry q G) :
    Decidable (batchVerifySchnorr g s entries) :=
  inferInstanceAs (Decidable ((∑ i, s i * (entries i).z) • g =
    (∑ i, s i • (entries i).R) + ∑ i, (s i * (entries i).c) • (entries i).pk))

/-- Exact equivalence between `batchVerifySchnorr` and `batchCheckAdd`. -/
theorem batchVerifySchnorr_iff_batchCheckAdd (g : G) (s : Fin m → ZMod q)
    (entries : Fin m → SchnorrEntry q G) :
    batchVerifySchnorr g s entries ↔
      batchCheckAdd s (fun i => (entries i).z • g)
        (fun i => (entries i).R + (entries i).c • (entries i).pk) := by
  simp only [batchVerifySchnorr, batchCheckAdd, Finset.sum_smul, smul_add, Finset.sum_add_distrib,
    smul_smul]

/-- **Completeness of `batchVerifySchnorr`**: if every entry satisfies `valid g`, every scalar
vector passes. -/
theorem batchVerifySchnorr_of_forall_valid (g : G) {entries : Fin m → SchnorrEntry q G}
    (h : ∀ i, (entries i).valid g) (s : Fin m → ZMod q) :
    batchVerifySchnorr g s entries :=
  (batchVerifySchnorr_iff_batchCheckAdd g s entries).mpr (batchCheckAdd_of_forall_eq h s)

/-- **Soundness of `batchVerifySchnorr` (arbitrary `ZMod q`-vector space, `q` prime)**: if any
entry is invalid, uniform `s : Fin m → ZMod q` passes with probability at most `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifySchnorr_le_inv_q [Fact q.Prime] [DecidableEq G] (g : G)
    {entries : Fin m → SchnorrEntry q G} (hbad : ∃ i : Fin m, ¬ (entries i).valid g) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifySchnorr g s entries)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr (fun s => batchVerifySchnorr_iff_batchCheckAdd g s entries)]
  exact eval_batchCheckAdd_le_inv_q hbad

/-- **Exact soundness of `batchVerifySchnorr` in a prime-order cyclic group
(`Fintype.card G = q`)**: if any entry is invalid, false-accept probability equals `(q : ℝ≥0∞)⁻¹`.
-/
theorem eval_batchVerifySchnorr_eq_inv_q [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (g : G) {entries : Fin m → SchnorrEntry q G}
    (hbad : ∃ i : Fin m, ¬ (entries i).valid g) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifySchnorr g s entries)) true = (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr (fun s => batchVerifySchnorr_iff_batchCheckAdd g s entries)]
  exact eval_batchCheckAdd_eq_inv_q hcard hbad

/-- Small-exponent batch Schnorr verification for `s : Fin m → Fin L`: checks
`(∑ i, (s i).val • (entries i).z) • g = (∑ i, (s i).val • (entries i).R) +
  ∑ i, ((s i).val • (entries i).c) • (entries i).pk`. -/
@[expose] def batchVerifySchnorrSmall {L : ℕ} (g : G) (s : Fin m → Fin L)
    (entries : Fin m → SchnorrEntry q G) : Prop :=
  (∑ i, (s i).val • (entries i).z) • g =
    (∑ i, (s i).val • (entries i).R) + ∑ i, ((s i).val • (entries i).c) • (entries i).pk

/-- Decidability of `batchVerifySchnorrSmall`. -/
instance instDecidableBatchVerifySchnorrSmall [DecidableEq G] {L : ℕ} (g : G) (s : Fin m → Fin L)
    (entries : Fin m → SchnorrEntry q G) :
    Decidable (batchVerifySchnorrSmall g s entries) :=
  inferInstanceAs (Decidable ((∑ i, (s i).val • (entries i).z) • g =
    (∑ i, (s i).val • (entries i).R) + ∑ i, ((s i).val • (entries i).c) • (entries i).pk))

/-- Exact equivalence between `batchVerifySchnorrSmall` and `batchCheckMul` in
`Multiplicative G`. -/
theorem batchVerifySchnorrSmall_iff_batchCheckMul {L : ℕ} (g : G) (s : Fin m → Fin L)
    (entries : Fin m → SchnorrEntry q G) :
    batchVerifySchnorrSmall g s entries ↔
      batchCheckMul s (fun i => Multiplicative.ofAdd ((entries i).z • g))
        (fun i => Multiplicative.ofAdd ((entries i).R + (entries i).c • (entries i).pk)) := by
  rw [batchVerifySchnorrSmall, batchCheckMul]
  simp only [← ofAdd_nsmul, ← ofAdd_sum, EmbeddingLike.apply_eq_iff_eq, Finset.sum_smul,
    smul_add, Finset.sum_add_distrib, smul_assoc]

/-- **Small-exponent batch Schnorr soundness**: for prime `q` and `L ≤ q`, if any entry is invalid,
uniform `s : Fin m → Fin L` passes `batchVerifySchnorrSmall` with probability at most
`(L : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifySchnorrSmall_le_inv [Fact q.Prime] {L : ℕ} [NeZero L] [DecidableEq G]
    (hL : L ≤ q) (g : G) {entries : Fin m → SchnorrEntry q G}
    (hbad : ∃ i : Fin m, ¬ (entries i).valid g) :
    ((PMF.uniformOfFintype (Fin m → Fin L)).map fun s =>
      decide (batchVerifySchnorrSmall g s entries)) true ≤ (L : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr (fun s => batchVerifySchnorrSmall_iff_batchCheckMul g s entries)]
  rcases hbad with ⟨i, hi⟩
  refine eval_batchCheckMul_le_inv ⟨i, fun d hdPos hdLt hpow => ?_⟩
  have hzero : d • ((entries i).z • g - ((entries i).R + (entries i).c • (entries i).pk)) = 0 :=
    Multiplicative.ofAdd.injective <| by
      simpa only [ofAdd_sub, ofAdd_nsmul, div_eq_mul_inv, ofAdd_zero] using hpow
  have hzmod : (d : ZMod q) •
      ((entries i).z • g - ((entries i).R + (entries i).c • (entries i).pk)) = 0 :=
    (Nat.cast_smul_eq_nsmul (ZMod q) d _).trans hzero
  have hdNe : (d : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdPos (hdLt.trans_le hL)
  exact sub_ne_zero.mpr hi ((smul_eq_zero.mp hzmod).resolve_left hdNe)

/-- **Unconditional small-exponent batch Schnorr soundness**: for prime `q` and any `L > 0`
(even when `L > q`), if any entry is invalid, uniform `s : Fin m → Fin L` passes
`batchVerifySchnorrSmall` with probability at most `(q : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifySchnorrSmall_le_inv_q_add_inv [Fact q.Prime] {L : ℕ} [NeZero L]
    [DecidableEq G] (g : G) {entries : Fin m → SchnorrEntry q G}
    (hbad : ∃ i : Fin m, ¬ (entries i).valid g) :
    ((PMF.uniformOfFintype (Fin m → Fin L)).map fun s =>
      decide (batchVerifySchnorrSmall g s entries)) true ≤ (q : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ := hbad
  have hiff : ∀ s : Fin m → Fin L, batchVerifySchnorrSmall g s entries ↔
      ∑ j, ((s j).val : ZMod q) •
        ((entries j).z • g - ((entries j).R + (entries j).c • (entries j).pk)) = 0 := fun s => by
    rw [← batchCheckAdd_iff_sum_sub_eq_zero, ← batchVerifySchnorr_iff_batchCheckAdd]
    simp only [batchVerifySchnorrSmall, batchVerifySchnorr, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul (ZMod q)]
  let f : (Fin m → Fin L) → ({j : Fin m // j ≠ i} → Fin L) × Fin (L / q + 1) :=
    fun s => (fun j => s j.val,
      ⟨(s i).val / q, Nat.lt_succ_of_le (Nat.div_le_div_right (s i).isLt.le)⟩)
  have hinj : Set.InjOn f
      (Finset.univ.filter fun s : Fin m → Fin L => batchVerifySchnorrSmall g s entries :
        Finset (Fin m → Fin L)) := by
    intro s hs s' hs' hss'
    have hoff : ∀ j, j ≠ i → s j = s' j := fun j hj => congrFun (congrArg Prod.fst hss') ⟨j, hj⟩
    have hs0 := (hiff s).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).right
    have hs'0 := (hiff s').mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).right
    have hsub : ∑ j, (((s j).val : ZMod q) - ((s' j).val : ZMod q)) •
        ((entries j).z • g - ((entries j).R + (entries j).c • (entries j).pk)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hs0, hs'0, sub_self]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoff j hj, sub_self, zero_smul])
      (fun hni => absurd (Finset.mem_univ i) hni)] at hsub
    have hmod : (s i).val % q = (s' i).val % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val
        (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hi)))
    have hdiv : (s i).val / q = (s' i).val / q := congrArg Fin.val (congrArg Prod.snd hss')
    have hsi : s i = s' i := Fin.ext <| by
      rw [← Nat.div_add_mod (s i).val q, ← Nat.div_add_mod (s' i).val q, hdiv, hmod]
    exact funext fun j => if hj : j = i then hj ▸ hsi else hoff j hj
  have hcard : (Finset.univ.filter fun s : Fin m → Fin L =>
      batchVerifySchnorrSmall g s entries).card ≤ L ^ (m - 1) * (L / q + 1) := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  have hL0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hLm0 : (L : ℝ≥0∞) ^ (m - 1) ≠ 0 := pow_ne_zero _ hL0
  have hLmt : (L : ℝ≥0∞) ^ (m - 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top L)
  have hdivLe : ((L / q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ ≤ (q : ℝ≥0∞)⁻¹ := by
    have hmul : ((L / q : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) ≤ (L : ℝ≥0∞) := by
      exact_mod_cast Nat.div_mul_le_self L q
    calc ((L / q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹
        = ((L / q : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc _ (q : ℝ≥0∞), ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top q),
              mul_one]
      _ ≤ (L : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)⁻¹ := by gcongr
      _ = (q : ℝ≥0∞)⁻¹ := by
            rw [mul_right_comm, ENNReal.mul_inv_cancel hL0 (ENNReal.natCast_ne_top L), one_mul]
  simp only [PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, Set.mem_ofPred_eq,
    Fintype.card_fun, Fintype.card_fin]
  have hpow : (L ^ m : ℝ≥0∞) = (L : ℝ≥0∞) ^ (m - 1) * (L : ℝ≥0∞) := by
    rw [← pow_succ, Nat.sub_add_cancel i.pos]
  calc ((Finset.univ.filter fun s : Fin m → Fin L =>
          batchVerifySchnorrSmall g s entries).card : ℝ≥0∞) * ((L ^ m : ℕ) : ℝ≥0∞)⁻¹
      ≤ ((L ^ (m - 1) * (L / q + 1) : ℕ) : ℝ≥0∞) * ((L ^ m : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = ((L / q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_pow, hpow,
            ENNReal.mul_inv (Or.inl hLm0) (Or.inl hLmt), mul_mul_mul_comm,
            ENNReal.mul_inv_cancel hLm0 hLmt, one_mul, add_mul, one_mul]
    _ ≤ (q : ℝ≥0∞)⁻¹ + (L : ℝ≥0∞)⁻¹ := by gcongr

end SchnorrBatch

/-! ### Batch bilinear-pairing (BLS-style) verification -/

/-- A single pairing-based (BLS-style) verification entry `(sig, msgHash, pk)`. -/
structure PairingEntry (G₁ G₂ : Type*) where
  /-- Candidate signature `sig : G₁`. -/
  sig : G₁
  /-- Hashed message group element `msgHash : G₁`. -/
  msgHash : G₁
  /-- Signer public key `pk : G₂`. -/
  pk : G₂

section PairingBatch

variable {q m : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Individual pairing-based verification equation `pair e.sig g₂ = pair e.msgHash e.pk`. -/
@[expose] def PairingEntry.valid (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂)
    (e : PairingEntry G₁ G₂) : Prop :=
  pair e.sig g₂ = pair e.msgHash e.pk

/-- Decidability of `PairingEntry.valid`. -/
instance instDecidablePairingValid [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₂ : G₂) (e : PairingEntry G₁ G₂) :
    Decidable (e.valid pair g₂) :=
  inferInstanceAs (Decidable (pair e.sig g₂ = pair e.msgHash e.pk))

/-- Multi-key batch pairing verification (`m + 1` pairings instead of `2m`): checks
`pair (∑ i, s i • (entries i).sig) g₂ = ∑ i, s i • pair (entries i).msgHash (entries i).pk`. -/
@[expose] def batchVerifyPairing (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂)
    (s : Fin m → ZMod q) (entries : Fin m → PairingEntry G₁ G₂) : Prop :=
  pair (∑ i, s i • (entries i).sig) g₂ = ∑ i, s i • pair (entries i).msgHash (entries i).pk

/-- Decidability of `batchVerifyPairing`. -/
instance instDecidableBatchVerifyPairing [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₂ : G₂) (s : Fin m → ZMod q) (entries : Fin m → PairingEntry G₁ G₂) :
    Decidable (batchVerifyPairing pair g₂ s entries) :=
  inferInstanceAs (Decidable (pair (∑ i, s i • (entries i).sig) g₂ =
    ∑ i, s i • pair (entries i).msgHash (entries i).pk))

/-- Exact equivalence between `batchVerifyPairing` and `batchCheckAdd` in `GT`. -/
theorem batchVerifyPairing_iff_batchCheckAdd (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂)
    (s : Fin m → ZMod q) (entries : Fin m → PairingEntry G₁ G₂) :
    batchVerifyPairing pair g₂ s entries ↔
      batchCheckAdd s (fun i => pair (entries i).sig g₂)
        (fun i => pair (entries i).msgHash (entries i).pk) := by
  simp only [batchVerifyPairing, batchCheckAdd, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- **Completeness of `batchVerifyPairing`**. -/
theorem batchVerifyPairing_of_forall_valid (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂)
    {entries : Fin m → PairingEntry G₁ G₂} (h : ∀ i, (entries i).valid pair g₂)
    (s : Fin m → ZMod q) :
    batchVerifyPairing pair g₂ s entries :=
  (batchVerifyPairing_iff_batchCheckAdd pair g₂ s entries).mpr (batchCheckAdd_of_forall_eq h s)

/-- **Soundness of `batchVerifyPairing` (arbitrary `ZMod q`-module `GT`, `q` prime)**: false-accept
probability is at most `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifyPairing_le_inv_q [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂) {entries : Fin m → PairingEntry G₁ G₂}
    (hbad : ∃ i : Fin m, ¬ (entries i).valid pair g₂) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifyPairing pair g₂ s entries)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr (fun s => batchVerifyPairing_iff_batchCheckAdd pair g₂ s entries)]
  exact eval_batchCheckAdd_le_inv_q hbad

/-- **Exact soundness of `batchVerifyPairing` when `Fintype.card GT = q`**: false-accept
probability equals `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifyPairing_eq_inv_q [Fact q.Prime] [Fintype GT] [DecidableEq GT]
    (hcard : Fintype.card GT = q) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ : G₂)
    {entries : Fin m → PairingEntry G₁ G₂} (hbad : ∃ i : Fin m, ¬ (entries i).valid pair g₂) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifyPairing pair g₂ s entries)) true = (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr (fun s => batchVerifyPairing_iff_batchCheckAdd pair g₂ s entries)]
  exact eval_batchCheckAdd_eq_inv_q hcard hbad

/-- Shared-public-key batch pairing verification (`2` pairings total instead of `2m`): checks
`pair (∑ i, s i • sigs i) g₂ = pair (∑ i, s i • msgHashes i) pk`. -/
@[expose] def batchVerifyPairingShared (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ pk : G₂)
    (s : Fin m → ZMod q) (sigs msgHashes : Fin m → G₁) : Prop :=
  pair (∑ i, s i • sigs i) g₂ = pair (∑ i, s i • msgHashes i) pk

/-- Decidability of `batchVerifyPairingShared`. -/
instance instDecidableBatchVerifyPairingShared [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ pk : G₂) (s : Fin m → ZMod q)
    (sigs msgHashes : Fin m → G₁) :
    Decidable (batchVerifyPairingShared pair g₂ pk s sigs msgHashes) :=
  inferInstanceAs (Decidable (pair (∑ i, s i • sigs i) g₂ = pair (∑ i, s i • msgHashes i) pk))

/-- Exact equivalence between `batchVerifyPairingShared` and `batchCheckAdd` in `GT`. -/
theorem batchVerifyPairingShared_iff_batchCheckAdd (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₂ pk : G₂) (s : Fin m → ZMod q) (sigs msgHashes : Fin m → G₁) :
    batchVerifyPairingShared pair g₂ pk s sigs msgHashes ↔
      batchCheckAdd s (fun i => pair (sigs i) g₂) (fun i => pair (msgHashes i) pk) := by
  simp only [batchVerifyPairingShared, batchCheckAdd, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- **Completeness of `batchVerifyPairingShared`**. -/
theorem batchVerifyPairingShared_of_forall_valid (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₂ pk : G₂) {sigs msgHashes : Fin m → G₁}
    (h : ∀ i, pair (sigs i) g₂ = pair (msgHashes i) pk) (s : Fin m → ZMod q) :
    batchVerifyPairingShared pair g₂ pk s sigs msgHashes :=
  (batchVerifyPairingShared_iff_batchCheckAdd pair g₂ pk s sigs msgHashes).mpr
    (batchCheckAdd_of_forall_eq h s)

/-- **Soundness of `batchVerifyPairingShared` (arbitrary `ZMod q`-module `GT`, `q` prime)**:
false-accept probability is at most `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifyPairingShared_le_inv_q [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ pk : G₂) {sigs msgHashes : Fin m → G₁}
    (hbad : ∃ i : Fin m, pair (sigs i) g₂ ≠ pair (msgHashes i) pk) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifyPairingShared pair g₂ pk s sigs msgHashes)) true ≤ (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr
    (fun s => batchVerifyPairingShared_iff_batchCheckAdd pair g₂ pk s sigs msgHashes)]
  exact eval_batchCheckAdd_le_inv_q hbad

/-- **Exact soundness of `batchVerifyPairingShared` when `Fintype.card GT = q`**: false-accept
probability equals `(q : ℝ≥0∞)⁻¹`. -/
theorem eval_batchVerifyPairingShared_eq_inv_q [Fact q.Prime] [Fintype GT] [DecidableEq GT]
    (hcard : Fintype.card GT = q) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₂ pk : G₂)
    {sigs msgHashes : Fin m → G₁}
    (hbad : ∃ i : Fin m, pair (sigs i) g₂ ≠ pair (msgHashes i) pk) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).map fun s =>
      decide (batchVerifyPairingShared pair g₂ pk s sigs msgHashes)) true = (q : ℝ≥0∞)⁻¹ := by
  rw [uniform_map_decide_congr
    (fun s => batchVerifyPairingShared_iff_batchCheckAdd pair g₂ pk s sigs msgHashes)]
  exact eval_batchCheckAdd_eq_inv_q hcard hbad

end PairingBatch

end Cslib.Crypto.Protocols.BatchVerify
