/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import Mathlib.Algebra.Polynomial.OfFn

/-!
# VOLE multiplication checks: single, batched, and scalar-challenge QuickSilver

This module develops information-theoretic multiplication checks over authenticated field wires:

1. **Single multiplication check:** for authenticated values `x`, `y`, `z`, the receiver checks
   `w_x * w_y - w_z * delta = a * delta + b` for arbitrary sender-chosen coefficients `a`, `b`.
   If `x * y ≠ z`, this is a nonzero quadratic in the hidden key `delta`, accepting with
   probability at most `2 / |F|`.
2. **Independent-weight batching:** the sender fixes wire values and masks before a uniform public
   weight vector `r : ι → F` is sampled and may choose arbitrary randomized affine coefficients
   depending on `r`. A false batch cancels with probability `1 / |F|` and otherwise fails with
   probability at most `2 / |F|`, giving `1 / |F| + (1 - 1 / |F|) * (2 / |F|) ≤ 3 / |F|`.
3. **Scalar-challenge QuickSilver checks:** for `t` multiplication claims, a single public scalar
   `chi` weights gate `i : Fin t` by `chi ^ (i.val + 1)` (matching `[t] = {1, ..., t}`) with
   source-order replies `(U, V)` (constant then linear) and verification equation
   `W = U + V * delta`, together with single-coordinate VOLE masking
   (`Bstar = A0star + A1star * delta`). QuickSilver types wire values over a base field `F_p` and
   MAC masks, tags, and the global key over an extension field `F_{p^r}`; this API places all
   elements in one field `F`, formalizing the source equation after embedding wire values into the
   extension field without formalizing that embedding, its image, or subfield-membership
   conditions. Scalar cancellation occurs with probability at most `t / |F|`, giving the
   sequential `(t + 2) / |F|` soundness bound from [YangSarkarWengWang2021], Section 3.1
   (pp. 6–7), Section 4.2 / Figure 5 (pp. 12–13), and the soundness argument on p. 14 (locator not
   verified); see also [BaumEtAl2023FAEST], Section 2.3.2 (pp. 12–13). Concrete FAEST v2/v3
   universal-hash checks ([BaumEtAl2025FAEST], [BaumEtAl2026FAEST]) are not formalized here.

These are algebraic single-round soundness results in an ideal hidden-key model, without zero
knowledge, VOLE-in-the-head security, or runtime certificates.

## Main definitions

* `quickSilverWeight`: the exact one-based scalar challenge weight.
* `quickSilverMulCheckReply`: the unmasked source-order pair `(U, V)`.
* `quickSilverMaskedReply`: the source-order pair with one VOLE mask.
* `quickSilverMulCheckValue`, `quickSilverMaskedValue`: the corresponding verifier values.

## Main results

* `card_filter_voleMulCheck_le_two`, `toOuterMeasure_voleMulCheck_le`,
  `toOuterMeasure_voleMulCheck_bind_le`: single-check `2 / |F|` soundness bounds.
* `voleMulCheck_sum_sub_eq`, `voleMulCheck_sum`, `toOuterMeasure_voleMulCheck_sum_le`,
  `toOuterMeasure_voleMulCheck_batch_le`, `toOuterMeasure_voleMulCheck_batch_bind_le`,
  `toOuterMeasure_voleMulCheck_batch_bind_le_three_div`: independent-weight batch completeness and
  mixture / `3 / |F|` soundness bounds.
* `quickSilverMulCheck_sub_eq`, `quickSilverMulCheck_complete`, `quickSilverMaskedReply_correct`:
  scalar-weighted degree-two identity and unmasked/masked completeness.
* `toOuterMeasure_quickSilverWeight_sum_eq_zero_le`, `toOuterMeasure_quickSilverMulCheck_key_le`,
  `toOuterMeasure_quickSilverMulCheck_le`, `toOuterMeasure_quickSilverMulCheck_bind_le`:
  `t / |F|` cancellation, `2 / |F|` hidden-key, and `(t + 2) / |F|` sequential bounds.

## References

* [K. Yang, P. Sarkar, C. Weng, X. Wang, *QuickSilver: Efficient and Affordable Zero-Knowledge
  Proofs for Circuits and Polynomials over Any Field*][YangSarkarWengWang2021] (locator not
  verified)
* [C. Baum et al., *FAEST: Algorithm Specifications*, version 1.0][BaumEtAl2023FAEST]
* [C. Baum et al., *FAEST v2: Algorithm Specifications*, version 2.0][BaumEtAl2025FAEST]
* [C. Baum et al., *FAEST v3: Algorithm Specifications*, version 3.0][BaumEtAl2026FAEST]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

section SingleMulCheck

open Probability Polynomial
open scoped ENNReal

universe u

variable {F : Type u} [Field F]

/-- A false multiplication check with arbitrary fixed affine coefficients accepts at at most
two secret keys. Values, masks and coefficients are all fixed before varying the key. -/
theorem card_filter_voleMulCheck_le_two [Fintype F] [DecidableEq F]
    {x y z : F} (v_x v_y v_z a b : F) (hfalse : x * y ≠ z) :
    (Finset.univ.filter fun delta : F =>
      (x * delta + v_x) * (y * delta + v_y) - (z * delta + v_z) * delta =
        a * delta + b).card ≤ 2 := by
  let p : Polynomial F := C (x * y - z) * X ^ 2 +
    C (voleMulCrossTerm x v_x y v_y v_z - a) * X + C (voleMulConstTerm v_x v_y - b)
  have hp : p ≠ 0 := fun h => by
    have hd : p.natDegree = 2 := natDegree_quadratic (sub_ne_zero.mpr hfalse)
    simp [h] at hd
  refine (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hp fun delta hdelta => ?_).trans
    natDegree_quadratic_le
  have hc := (Finset.mem_filter.mp hdelta).2
  have hid := voleMulCheck_sub_eq (x := x) (y := y) (z := z)
    (v_x := v_x) (v_y := v_y) (v_z := v_z) (delta := delta) rfl rfl rfl
  simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hid.symm + hc

/-- A false multiplication with arbitrary fixed affine coefficients passes the check under a
uniform secret key with probability at most `2 / |F|`. -/
theorem toOuterMeasure_voleMulCheck_le [Fintype F]
    {x y z : F} (v_x v_y v_z a b : F) (hfalse : x * y ≠ z) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {delta | (x * delta + v_x) * (y * delta + v_y) - (z * delta + v_z) * delta =
        a * delta + b} ≤ 2 / (Fintype.card F : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  exact_mod_cast card_filter_voleMulCheck_le_two v_x v_y v_z a b hfalse

/-- Soundness for an arbitrary randomized sender. Its state `s` determines the values, masks,
and claimed affine coefficients before an independent uniform key is sampled. The bad event
includes the failed multiplication constraint, so no assumption on the sender's support is needed.
This experiment gives the sender no receiver key or tags before fixing its claim. -/
theorem toOuterMeasure_voleMulCheck_bind_le [Fintype F] {S : Type u} (sender : PMF S)
    (x y z v_x v_y v_z a b : S → F) :
    (do
      let s ← sender
      let delta ← PMF.uniformOfFintype F
      return (s, delta)).toOuterMeasure
      {r | x r.1 * y r.1 ≠ z r.1 ∧
        (x r.1 * r.2 + v_x r.1) * (y r.1 * r.2 + v_y r.1) -
          (z r.1 * r.2 + v_z r.1) * r.2 = a r.1 * r.2 + b r.1} ≤
        2 / (Fintype.card F : ℝ≥0∞) := by
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.toOuterMeasure_bind_apply]
  refine PMF.tsum_mul_le_of_forall_le sender fun s => ?_
  change ((PMF.uniformOfFintype F).map (fun delta => (s, delta))).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hfalse : x s * y s ≠ z s
  · exact (toOuterMeasure_voleMulCheck_le (v_x s) (v_y s) (v_z s) (a s) (b s) hfalse).trans'
      (MeasureTheory.measure_mono fun _ h => h.2)
  · simp [hfalse]

end SingleMulCheck

section BatchMulCheck

open Probability
open scoped BigOperators ENNReal

variable {ι F : Type} [Fintype ι]

/-- The weighted multiplication check has leading coefficient equal to the weighted residual. -/
theorem voleMulCheck_sum_sub_eq [CommRing F]
    (r x y z v_x v_y v_z : ι → F) (delta : F) :
    ∑ i, r i * ((x i * delta + v_x i) * (y i * delta + v_y i) -
      (z i * delta + v_z i) * delta) =
      (∑ i, r i * (x i * y i - z i)) * delta ^ 2 +
        (∑ i, r i * voleMulCrossTerm (x i) (v_x i) (y i) (v_y i) (v_z i)) * delta +
        ∑ i, r i * voleMulConstTerm (v_x i) (v_y i) := by
  simp_rw [voleMulCheck_sub_eq rfl rfl rfl]
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- With nonzero weighted residual, arbitrary affine coefficients pass the weighted check for
an independent uniform key with probability at most `2 / |F|`. -/
theorem toOuterMeasure_voleMulCheck_sum_le [Field F] [Fintype F]
    (r x y z v_x v_y v_z : ι → F) (a b : F)
    (hne : ∑ i, r i * (x i * y i - z i) ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {delta | ∑ i, r i * ((x i * delta + v_x i) * (y i * delta + v_y i) -
        (z i * delta + v_z i) * delta) = a * delta + b} ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  have hkey := toOuterMeasure_voleMulCheck_le
    (x := ∑ i, r i * (x i * y i - z i)) (y := 1) (z := 0) 0 0 0
    (a - ∑ i, r i * voleMulCrossTerm (x i) (v_x i) (y i) (v_y i) (v_z i))
    (b - ∑ i, r i * voleMulConstTerm (v_x i) (v_y i)) (by simpa using hne)
  refine (MeasureTheory.measure_mono ?_).trans hkey
  intro delta hdelta
  rw [Set.mem_ofPred_eq, voleMulCheck_sum_sub_eq] at hdelta
  change (_ * delta + 0) * (1 * delta + 0) - (0 * delta + 0) * delta = _
  linear_combination hdelta

/-- Honest affine coefficients accept every weighted batch of true multiplication constraints,
including the empty batch and every key. -/
theorem voleMulCheck_sum [CommRing F]
    (r x y z v_x v_y v_z : ι → F) (delta : F) (htrue : ∀ i, x i * y i = z i) :
    ∑ i, r i * ((x i * delta + v_x i) * (y i * delta + v_y i) -
      (z i * delta + v_z i) * delta) =
        (∑ i, r i * voleMulCrossTerm (x i) (v_x i) (y i) (v_y i) (v_z i)) * delta +
        ∑ i, r i * voleMulConstTerm (v_x i) (v_y i) := by
  rw [voleMulCheck_sum_sub_eq]
  simp [htrue]

variable [Field F] [Fintype F] [DecidableEq F] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem reply_key_le (r x y z v_x v_y v_z : ι → F) (reply : PMF (F × F))
    (hne : ∑ i, r i * (x i * y i - z i) ≠ 0) :
    (do
      let ab ← reply
      let delta ← PMF.uniformOfFintype F
      return decide (∑ i, r i * ((x i * delta + v_x i) * (y i * delta + v_y i) -
        (z i * delta + v_z i) * delta) = ab.1 * delta + ab.2)).toOuterMeasure {true} ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.toOuterMeasure_bind_apply]
  refine PMF.tsum_mul_le_of_forall_le reply fun ab => ?_
  change ((PMF.uniformOfFintype F).map (fun delta => decide _)).toOuterMeasure {true} ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono ?_).trans
    (toOuterMeasure_voleMulCheck_sum_le r x y z v_x v_y v_z ab.1 ab.2 hne)
  intro delta hdelta
  exact of_decide_eq_true hdelta

/-- A false batch with an arbitrary randomized affine reply depending on the public weight
vector passes with probability at most `1 / |F| + (1 - 1 / |F|) * (2 / |F|)`. Wire values and
masks are fixed before the weights; the receiver key is independent of the weights and reply. -/
theorem toOuterMeasure_voleMulCheck_batch_le
    (x y z v_x v_y v_z : ι → F) (reply : (ι → F) → PMF (F × F))
    (hfalse : ∃ i, x i * y i ≠ z i) :
    (do
      let r ← PMF.uniformOfFintype (ι → F)
      let ab ← reply r
      let delta ← PMF.uniformOfFintype F
      return decide (∑ i, r i * ((x i * delta + v_x i) * (y i * delta + v_y i) -
        (z i * delta + v_z i) * delta) = ab.1 * delta + ab.2)).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) :=
  let ⟨i, hi⟩ := hfalse
  toOuterMeasure_uniform_linearBatch_le (fun j => x j * y j - z j)
    ⟨i, sub_ne_zero.mpr hi⟩ _ {true} fun r hr =>
      reply_key_le r x y z v_x v_y v_z (reply r) hr

/-- An arbitrary randomized sender fixes all wire values and masks before the public weights.
Its randomized reply may depend on the entire sender state and those weights, but the hidden
key remains independent. The bad event contains a false constraint; for an empty index type it
is empty. There is no hypothesis on the sender's support or its probability of cheating. -/
theorem toOuterMeasure_voleMulCheck_batch_bind_le {S : Type} (sender : PMF S)
    (x y z v_x v_y v_z : S → ι → F) (reply : S → (ι → F) → PMF (F × F)) :
    (do
      let s ← sender
      let r ← PMF.uniformOfFintype (ι → F)
      let ab ← reply s r
      let delta ← PMF.uniformOfFintype F
      return decide ((∃ i, x s i * y s i ≠ z s i) ∧
        ∑ i, r i * ((x s i * delta + v_x s i) * (y s i * delta + v_y s i) -
          (z s i * delta + v_z s i) * delta) = ab.1 * delta + ab.2)).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) := by
  rw [PMF.monad_bind_eq_bind, PMF.toOuterMeasure_bind_apply]
  refine PMF.tsum_mul_le_of_forall_le sender fun s => ?_
  by_cases hfalse : ∃ i, x s i * y s i ≠ z s i
  · simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hfalse, true_and] using
      toOuterMeasure_voleMulCheck_batch_le (x s) (y s) (z s) (v_x s) (v_y s) (v_z s)
        (reply s) hfalse
  · simp [hfalse]

/-- The simpler `3 / |F|` bound for the same randomized sender and adaptive affine reply. -/
theorem toOuterMeasure_voleMulCheck_batch_bind_le_three_div {S : Type} (sender : PMF S)
    (x y z v_x v_y v_z : S → ι → F) (reply : S → (ι → F) → PMF (F × F)) :
    (do
      let s ← sender
      let r ← PMF.uniformOfFintype (ι → F)
      let ab ← reply s r
      let delta ← PMF.uniformOfFintype F
      return decide ((∃ i, x s i * y s i ≠ z s i) ∧
        ∑ i, r i * ((x s i * delta + v_x s i) * (y s i * delta + v_y s i) -
          (z s i * delta + v_z s i) * delta) = ab.1 * delta + ab.2)).toOuterMeasure {true} ≤
      3 / (Fintype.card F : ℝ≥0∞) := by
  refine (toOuterMeasure_voleMulCheck_batch_bind_le sender x y z v_x v_y v_z reply).trans ?_
  calc
    _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ + 1 * (2 / (Fintype.card F : ℝ≥0∞)) := by
      gcongr
      exact tsub_le_self
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; ring

end BatchMulCheck

section ScalarMulCheck

open Probability
open scoped BigOperators ENNReal

variable {F : Type} {t : ℕ}

/-- The scalar challenge weight of gate `i`, whose source index is `i.val + 1`. -/
@[expose]
def quickSilverWeight [Monoid F] (chi : F) (i : Fin t) : F :=
  chi ^ (i.val + 1)

/-- The verifier's scalar-weighted multiplication-check value. -/
@[expose]
def quickSilverMulCheckValue [CommRing F] (x y z v_x v_y v_z : Fin t → F)
    (chi delta : F) : F :=
  ∑ i, quickSilverWeight chi i *
    ((x i * delta + v_x i) * (y i * delta + v_y i) -
      (z i * delta + v_z i) * delta)

/-- The honest unmasked reply in QuickSilver source order `(constant, linear)`. -/
@[expose]
def quickSilverMulCheckReply [CommRing F] (x y v_x v_y v_z : Fin t → F)
    (chi : F) : F × F :=
  (∑ i, quickSilverWeight chi i * voleMulConstTerm (v_x i) (v_y i),
    ∑ i, quickSilverWeight chi i *
      voleMulCrossTerm (x i) (v_x i) (y i) (v_y i) (v_z i))

/-- The source-order reply masked by `A0star` and `A1star`. A valid VOLE coordinate supplies
`A0star = v 0`, `A1star = u 0`, and `Bstar = w 0`. -/
@[expose]
def quickSilverMaskedReply [CommRing F] (x y v_x v_y v_z : Fin t → F) (chi : F)
    (maskLinear maskConstant : F) : F × F :=
  let reply := quickSilverMulCheckReply x y v_x v_y v_z chi
  (reply.1 + maskConstant, reply.2 + maskLinear)

/-- The verifier value masked by the receiver's tag `Bstar`. -/
@[expose]
def quickSilverMaskedValue [CommRing F] (x y z v_x v_y v_z : Fin t → F)
    (chi delta maskTag : F) : F :=
  quickSilverMulCheckValue x y z v_x v_y v_z chi delta + maskTag

/-- The scalar-weighted check has leading coefficient equal to the scalar-weighted residual.
The remaining coefficients are exactly the source-order reply, reversed when written as a
polynomial in `delta`. -/
theorem quickSilverMulCheck_sub_eq [CommRing F] (x y z v_x v_y v_z : Fin t → F)
    (chi delta : F) :
    quickSilverMulCheckValue x y z v_x v_y v_z chi delta =
      (∑ i, quickSilverWeight chi i * (x i * y i - z i)) * delta ^ 2 +
        (quickSilverMulCheckReply x y v_x v_y v_z chi).2 * delta +
        (quickSilverMulCheckReply x y v_x v_y v_z chi).1 := by
  simpa only [quickSilverMulCheckValue, quickSilverMulCheckReply] using
    voleMulCheck_sum_sub_eq (fun i => quickSilverWeight chi i) x y z v_x v_y v_z delta

/-- Honest multiplication claims satisfy the unmasked source equation `W = U + V * delta`. -/
theorem quickSilverMulCheck_complete [CommRing F] (x y z v_x v_y v_z : Fin t → F)
    (chi delta : F) (htrue : ∀ i, x i * y i = z i) :
    quickSilverMulCheckValue x y z v_x v_y v_z chi delta =
      (quickSilverMulCheckReply x y v_x v_y v_z chi).1 +
        (quickSilverMulCheckReply x y v_x v_y v_z chi).2 * delta := by
  rw [quickSilverMulCheck_sub_eq]
  simp only [htrue, sub_self, mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
  ring

/-- A valid fresh VOLE coordinate preserves the masked source equation. The sender-side
components `u 0` and `v 0` enter the reply, while the receiver-side component `w 0` enters the
verifier value. -/
theorem quickSilverMaskedReply_correct [CommRing F] (x y z v_x v_y v_z : Fin t → F)
    (chi : F) (mask : VOLECorrelation F 1) (hmask : mask.Valid)
    (htrue : ∀ i, x i * y i = z i) :
    quickSilverMaskedValue x y z v_x v_y v_z chi mask.delta (mask.w 0) =
      (quickSilverMaskedReply x y v_x v_y v_z chi (mask.u 0) (mask.v 0)).1 +
        (quickSilverMaskedReply x y v_x v_y v_z chi (mask.u 0) (mask.v 0)).2 *
          mask.delta := by
  have hbase := quickSilverMulCheck_complete x y z v_x v_y v_z chi mask.delta htrue
  simp only [quickSilverMaskedValue, quickSilverMaskedReply]
  rw [hbase, hmask 0]
  ring

section Soundness

variable [Field F] [DecidableEq F]

private def quickSilverResidualPolynomial (residual : Fin t → F) : Polynomial F :=
  Polynomial.ofFn (t + 1) (Fin.cons 0 residual)

private theorem quickSilverResidualPolynomial_eval (residual : Fin t → F) (chi : F) :
    (quickSilverResidualPolynomial residual).eval chi =
      ∑ i, quickSilverWeight chi i * residual i := by
  rw [quickSilverResidualPolynomial, Polynomial.ofFn_eq_sum_monomial]
  change Polynomial.evalRingHom chi
    (∑ i : Fin (t + 1),
      Polynomial.monomial i ((Fin.cons (α := fun _ => F) (0 : F) residual) i)) = _
  rw [map_sum, Fin.sum_univ_succ]
  simp [quickSilverWeight, Polynomial.eval_monomial, mul_comm]

private theorem quickSilverResidualPolynomial_ne_zero (residual : Fin t → F)
    (hne : ∃ i, residual i ≠ 0) : quickSilverResidualPolynomial residual ≠ 0 := by
  intro hp
  have hv : Fin.cons 0 residual = 0 :=
    Polynomial.injective_ofFn (t + 1) <| by
      rw [quickSilverResidualPolynomial] at hp
      simpa only [Polynomial.ofFn_zero] using hp
  obtain ⟨i, hi⟩ := hne
  have hvi := congrFun hv i.succ
  simp only [Fin.cons_succ, Pi.zero_apply] at hvi
  exact hi hvi

private theorem quickSilverResidualPolynomial_natDegree_le (residual : Fin t → F) :
    (quickSilverResidualPolynomial residual).natDegree ≤ t := by
  rw [quickSilverResidualPolynomial]
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) (Fin.cons 0 residual))

variable [Fintype F]

omit [DecidableEq F] in
/-- If at least one fixed residual is nonzero, the scalar-power weighted sum vanishes for a
uniform challenge with probability at most `t / |F|`. The residuals are fixed before `chi` is
sampled. The bound includes the unavoidable cancellation at `chi = 0` for every nonempty batch. -/
theorem toOuterMeasure_quickSilverWeight_sum_eq_zero_le (residual : Fin t → F)
    (hne : ∃ i, residual i ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {chi | ∑ i, quickSilverWeight chi i * residual i = 0} ≤
      (t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (quickSilverResidualPolynomial_ne_zero residual hne)
    (quickSilverResidualPolynomial_natDegree_le residual) (by simp) ?_
  intro chi hchi
  rw [quickSilverResidualPolynomial_eval]
  simpa only [Polynomial.eval_zero, Set.mem_ofPred_eq] using hchi

omit [DecidableEq F] in
/-- Conditional on a nonzero scalar-weighted residual, an arbitrary source-order affine reply
passes the multiplication check for an independent uniform hidden key with probability at most
`2 / |F|`. -/
theorem toOuterMeasure_quickSilverMulCheck_key_le (x y z v_x v_y v_z : Fin t → F)
    (chi : F) (reply : F × F)
    (hne : ∑ i, quickSilverWeight chi i * (x i * y i - z i) ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {delta | quickSilverMulCheckValue x y z v_x v_y v_z chi delta =
        reply.1 + reply.2 * delta} ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  simpa only [quickSilverMulCheckValue, add_comm] using
    toOuterMeasure_voleMulCheck_sum_le (fun i => quickSilverWeight chi i)
      x y z v_x v_y v_z reply.2 reply.1 hne

private theorem quickSilver_reply_key_le (x y z v_x v_y v_z : Fin t → F) (chi : F)
    (reply : PMF (F × F))
    (hne : ∑ i, quickSilverWeight chi i * (x i * y i - z i) ≠ 0) :
    (do
      let uv ← reply
      let delta ← PMF.uniformOfFintype F
      return decide (quickSilverMulCheckValue x y z v_x v_y v_z chi delta =
        uv.1 + uv.2 * delta)).toOuterMeasure {true} ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le reply _ {true} fun uv => ?_
  change ((PMF.uniformOfFintype F).map (fun delta => decide _)).toOuterMeasure {true} ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono fun _ h => of_decide_eq_true h).trans
    (toOuterMeasure_quickSilverMulCheck_key_le x y z v_x v_y v_z chi uv hne)

/-- A false fixed batch, followed by a uniform scalar challenge, an arbitrary randomized reply
depending on that challenge, and an independent uniform hidden key, accepts with probability at
most `(t + 2) / |F|`. The two summands are the scalar-cancellation and hidden-key failures. -/
theorem toOuterMeasure_quickSilverMulCheck_le (x y z v_x v_y v_z : Fin t → F)
    (reply : F → PMF (F × F)) (hfalse : ∃ i, x i * y i ≠ z i) :
    (do
      let chi ← PMF.uniformOfFintype F
      let uv ← reply chi
      let delta ← PMF.uniformOfFintype F
      return decide (quickSilverMulCheckValue x y z v_x v_y v_z chi delta =
        uv.1 + uv.2 * delta)).toOuterMeasure {true} ≤
      ((t + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨i, hi⟩ := hfalse
  refine (PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype F) _
    {chi | ∑ j, quickSilverWeight chi j * (x j * y j - z j) = 0} {true}
    (2 / (Fintype.card F : ℝ≥0∞)) fun chi _ hchi =>
      quickSilver_reply_key_le x y z v_x v_y v_z chi (reply chi) hchi).trans ?_
  calc
    _ ≤ (t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + 2 / (Fintype.card F : ℝ≥0∞) := by
        gcongr
        exact toOuterMeasure_quickSilverWeight_sum_eq_zero_le _ ⟨i, sub_ne_zero.mpr hi⟩
    _ = _ := by
        rw [← ENNReal.add_div, Nat.cast_add, Nat.cast_ofNat]

/-- An arbitrary randomized sender fixes all wires and masks before the scalar challenge. Its
reply may depend on its state and on `chi`, but not on the subsequently sampled hidden key. The
bad event includes a false multiplication claim, so it is empty for `t = 0`. -/
theorem toOuterMeasure_quickSilverMulCheck_bind_le {S : Type} (sender : PMF S)
    (x y z v_x v_y v_z : S → Fin t → F) (reply : S → F → PMF (F × F)) :
    (do
      let s ← sender
      let chi ← PMF.uniformOfFintype F
      let uv ← reply s chi
      let delta ← PMF.uniformOfFintype F
      return decide ((∃ i, x s i * y s i ≠ z s i) ∧
        quickSilverMulCheckValue (x s) (y s) (z s) (v_x s) (v_y s) (v_z s) chi delta =
          uv.1 + uv.2 * delta)).toOuterMeasure {true} ≤
      ((t + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le sender _ {true} fun s => ?_
  by_cases hfalse : ∃ i, x s i * y s i ≠ z s i
  · simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hfalse, true_and] using
      toOuterMeasure_quickSilverMulCheck_le (x s) (y s) (z s) (v_x s) (v_y s) (v_z s)
        (reply s) hfalse
  · simp [hfalse]

end Soundness

end ScalarMulCheck

end Cslib.Crypto.Protocols.VOLE
