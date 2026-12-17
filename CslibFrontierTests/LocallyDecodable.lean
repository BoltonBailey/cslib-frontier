/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

import CslibFrontier.Computability.LocallyDecodable.Hadamard
import CslibFrontier.Computability.LocallyDecodable.LinearTwoQuery
import CslibFrontier.Computability.LocallyDecodable.LowerBound
import CslibFrontier.Computability.LocallyDecodable.OneQuery
import CslibFrontier.Computability.LocallyDecodable.Relaxed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Locally decodable codes: tightness, impossibility, and adaptivity witnesses

* 1-bit repetition code attaining the one-query bound with equality and smoothing to `(1, 3, 1/6)`.
* Impossibility of binary 1-query `(1, 1, 1/2)` smooth / `(1, 1/4, 1/4)` LDC and linear-rate
  2-query LDC.
* `adaptiveTwoQuery` and `adaptiveMarginalThreeQuery` (matching non-adaptive 1-coordinate marginals
  yet rejected by joint-trace `IsNonadaptive`).
* 2-bit linear Hadamard code `hadamard2` attaining equality in `linear_two_wldc_lower_bound`.
-/

namespace CslibFrontierTests.LocallyDecodable

open Cslib Cslib.Code Cslib.BitString Probability

/-! ### Repetition code tightness and impossibility -/

-- Perfect correction on a singleton image cannot certify a positive message dimension.
example (q : ℕ) (δ s : ℝ) :
    ¬ IsNonadaptiveLCC (fun _ : Fin 1 → Bool => fun _ : Fin 1 => false) q δ s := by
  intro h
  have heq : (fun _ : Fin 1 => false) = (fun _ : Fin 1 => true) := h.1 rfl
  exact Bool.false_ne_true (congrFun heq 0)

-- Even negative relative radius gives absolute radius zero on the empty block.
example (C : (Unit → Bool) → Fin 0 → Bool) (q : ℕ) :
    ¬ IsLocallyDecodable C q (-1) (1 / 4) := by
  rintro ⟨A, hA⟩
  let y : Fin 0 → Bool := Fin.elim0
  have hdist (x : Unit → Bool) :
      (hammingDist y (C x) : ℝ) ≤ -1 * Fintype.card (Fin 0) := by
    rw [Subsingleton.elim (C x) y]
    simp
  have h₀ := hA.correct (fun _ => false) y () (hdist _)
  have h₁ := hA.correct (fun _ => true) y () (hdist _)
  have hs := toReal_decodeLaw_add_not y (A ()) true
  rw [Bool.not_true] at hs
  linarith

private def repetition : (Unit → Bool) → Fin 3 → Bool := fun x _ => x ()

private noncomputable def repetitionDecoder : LocalDecoder Unit (Fin 3) Bool := fun _ =>
  nonadaptive (ProbComp.uniform (Fin 3)) (fun r => ![r]) (fun _ a => a 0)

private theorem isSmoothDecoder_repetitionDecoder :
    IsSmoothDecoder repetition 1 1 (1 / 2) repetitionDecoder := by
  have h := isSmoothDecoder_nonadaptive_of_uniform (C := repetition) (ε := 1 / 2)
    (fun _ => ProbComp.uniform (Fin 3)) (fun _ r => ![r]) (fun _ _ a => a 0)
    (fun _ k => by rw [ProbComp.eval_uniform]; fin_cases k; exact PMF.map_id _)
    (fun x _ => by
      rw [decodeLaw_nonadaptive, ProbComp.eval_uniform]
      have hconst : (fun r : Fin 3 => (fun (_ : Fin 3) (a : Fin 1 → Bool) => a 0) r
          (repetition x ∘ ![r])) = Function.const _ (x ()) := rfl
      rw [hconst, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]; norm_num)
  rw [Nat.cast_one] at h; exact h

-- One-query bound attained with equality for 1 bit; impossible for 2 bits (smooth) or 100 bits
-- (LDC).
example {P : Type} [Fintype P] [DecidableEq P] (C₂ : (Fin 2 → Bool) → P → Bool)
    (C₁₀₀ : (Fin 100 → Bool) → P → Bool) :
    4 * Fintype.card Unit * (1 / 2 : ℝ) ^ 2 ≤ 1 ^ 2 * (Fintype.card Bool - 1) ∧
    4 * Fintype.card Unit * (1 / 2 : ℝ) ^ 2 = 1 ^ 2 * (Fintype.card Bool - 1) ∧
    ¬ IsSmoothCode C₂ 1 1 (1 / 2) ∧
    ¬ IsLocallyDecodable C₁₀₀ 1 (1 / 4) (1 / 4) := by
  refine ⟨isSmoothDecoder_repetitionDecoder.four_mul_card_mul_sq_le (by norm_num), by norm_num,
    fun hC => ?_, fun hC => ?_⟩
  · obtain ⟨A, hA⟩ := isSmoothCode_iff.mp hC
    have h := hA.four_mul_card_mul_sq_le (by norm_num); norm_num at h
  · obtain ⟨A, hA⟩ := isLocallyDecodable_iff.mp hC
    have h := hA.four_mul_sq_mul_card_mul_sq_le (by norm_num) (by norm_num); norm_num at h

-- No linear-rate (`n = k = 10^7`) binary code is a `(2, 1/4, 1/4)` LDC (Katz–Trevisan).
example (C : (Fin 10000000 → Bool) → Fin 10000000 → Bool) :
    ¬ IsLocallyDecodable C 2 (1 / 4) (1 / 4) := by
  intro hC
  have h := hC.rpow_le_card le_rfl (by decide) (by norm_num) (by norm_num)
  have hlog : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  rw [hlog, Fintype.card_bool, Fintype.card_fin] at h
  have hexp1 : (1 / (((2 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  have hexp2 : (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 2 := by norm_num
  rw [hexp1, hexp2, Real.rpow_one, Real.rpow_two] at h
  norm_num at h

/-! ### Adaptivity separation witnesses -/

private def adaptiveTwoQuery : ProbOracleComp (fun _ : Fin 3 => Bool) Bool := do
  let a ← ProbOracleComp.query (0 : Fin 3)
  if a then ProbOracleComp.query (1 : Fin 3) else ProbOracleComp.query (2 : Fin 3)

private theorem isQueryBounded_adaptiveTwoQuery : adaptiveTwoQuery.IsQueryBounded 2 := by
  have h : adaptiveTwoQuery.IsQueryBounded (1 + 1) :=
    (ProbOracleComp.IsQueryBounded.query (0 : Fin 3)).bind fun a => by
      cases a
      · exact ProbOracleComp.IsQueryBounded.query (2 : Fin 3)
      · exact ProbOracleComp.IsQueryBounded.query (1 : Fin 3)
  exact h.mono (by omega)

-- `nonadaptivize` attenuates probability `1` to `3/4`, and `IsNonadaptive` rejects
-- `adaptiveTwoQuery`.
example (x : Unit → Bool) :
    (decodeLaw (nonadaptivize 2 adaptiveTwoQuery isQueryBounded_adaptiveTwoQuery)
      (repetition x) (x ())).toReal = 3 / 4 ∧
    ¬ IsNonadaptive 2 adaptiveTwoQuery := by
  refine ⟨?_, fun hna => ?_⟩
  · rw [toReal_decodeLaw_nonadaptivize]
    have hlaw : decodeLaw adaptiveTwoQuery (repetition x) = PMF.pure (x ()) := by
      simp only [adaptiveTwoQuery, decodeLaw_bind, decodeLaw_query, PMF.pure_bind]
      cases hx : x () <;> simp [repetition, hx]
    rw [hlaw, PMF.pure_apply_self, ENNReal.toReal_one]; norm_num
  · have hobl := hna.hasObliviousReads.expectedReads_eq
      ![false, false, false] ![true, false, false] (1 : Fin 3)
    have h0 : expectedReads adaptiveTwoQuery ![false, false, false] (1 : Fin 3) = 0 := by
      simp [adaptiveTwoQuery, expectedReads_bind, expectedReads_query]
    have h1 : expectedReads adaptiveTwoQuery ![true, false, false] (1 : Fin 3) = 1 := by
      simp [adaptiveTwoQuery, expectedReads_bind, expectedReads_query]
    rw [h0, h1] at hobl; exact zero_ne_one hobl

-- Adaptive 3-query program whose 1-coordinate marginals are oblivious yet joint trace is adaptive.
private noncomputable def adaptiveMarginalThreeQuery :
    ProbOracleComp (fun _ : Fin 5 => Bool) Bool := do
  let a ← ProbOracleComp.query (0 : Fin 5)
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  if a then
    if b then
      let _ ← ProbOracleComp.query (1 : Fin 5)
      let _ ← ProbOracleComp.query (3 : Fin 5)
      pure a
    else
      let _ ← ProbOracleComp.query (2 : Fin 5)
      let _ ← ProbOracleComp.query (4 : Fin 5)
      pure a
  else
    if b then
      let _ ← ProbOracleComp.query (1 : Fin 5)
      let _ ← ProbOracleComp.query (2 : Fin 5)
      pure a
    else
      let _ ← ProbOracleComp.query (3 : Fin 5)
      let _ ← ProbOracleComp.query (4 : Fin 5)
      pure a

example : ¬ IsNonadaptive 3 adaptiveMarginalThreeQuery := by
  intro hna
  have htr := congrArg PMF.support
    (hna.map_fst_decodeTraceLaw_eq (fun _ => false) (fun _ => true))
  have hmem : ([(0 : Fin 5), 1, 2] : List (Fin 5)) ∈
      ((decodeTraceLaw adaptiveMarginalThreeQuery (fun _ => false)).map Prod.fst).support := by
    simp [adaptiveMarginalThreeQuery, ProbComp.eval_uniform]
  rw [htr] at hmem
  simp [adaptiveMarginalThreeQuery, ProbComp.eval_uniform] at hmem

/-! ### Linear 2-query weak LDC equality (`hadamard2`) -/

private def hadamard2 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun b := ![0, b 0, b 1, b 0 + b 1]
  map_add' b c := by funext v; fin_cases v <;> simp [add_assoc, add_left_comm]
  map_smul' r b := by funext v; fin_cases v <;> simp [mul_add]

private theorem isLinearWeakLDC_hadamard2 : IsLinearWeakLDC hadamard2 2 (1 / 2) := by
  rw [isLinearWeakLDC_iff]
  refine ⟨![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}], ?_, ?_, ?_, ?_⟩
  · intro i e he
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl <;> decide
  · intro i
    fin_cases i <;> intro e₁ h₁ e₂ h₂ hne <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ <;>
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · have h0 : ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).card = 2 := by decide
    have h1 : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))).card = 2 := by decide
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    norm_num
  · have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    intro i e he b
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl
    · rw [Finset.sum_pair (by decide)]; simp [hadamard2]
    · rw [Finset.sum_pair (by decide)]
      simp only [hadamard2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
      rw [add_left_comm, h2, add_zero]; rfl
    · rw [Finset.sum_pair (by decide)]; simp [hadamard2]
    · rw [Finset.sum_pair (by decide)]
      simp only [hadamard2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
      rw [← add_assoc, h2, zero_add]; rfl

example : (2 : ℝ) ^ (2 * (1 / 2 : ℝ) * (2 : ℕ)) ≤ (4 : ℕ) ∧
    (2 : ℝ) ^ (2 * (1 / 2 : ℝ) * (2 : ℕ)) = (4 : ℕ) :=
  ⟨linear_two_wldc_lower_bound hadamard2 (by decide) isLinearWeakLDC_hadamard2, by norm_num⟩

end CslibFrontierTests.LocallyDecodable
