/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.FormulaMagnification
import CslibFrontier.Computability.MCSP.FormulaMagnification.Locality
import CslibFrontier.Computability.MCSP.FormulaMagnification.Subexponential
import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.MCSP.FormulaMagnification.SublinearAverageCase
import CslibFrontier.Computability.MCSP.FormulaMagnification.AverageCase
import CslibFrontier.Computability.MCSP.FormulaMagnification.StretchedExponential
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Foundations.Analysis.Asymptotics.Exponential

/-!
# Formula magnification tests

Consolidated concrete evaluation, locality, subexponential, average-case,
and stretched-exponential tests for formula magnification.
-/

/-! ## Tests: Oliveira–Santhanam (2018) Formula Magnification -/
namespace Section_FormulaMagnification
namespace CslibFrontierTests.FormulaMagnification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

-- Encoded bit length 44, `succinctWord` length and leafSize ≤ 1, evaluation on `![true, false]`,
-- and Adleman's exponential inequality.
example :
    SuccinctMCSP.ofFunctionEncLength 1 2 1 = 44 ∧
    (succinctWord 1 Finset.univ 1).length = 44 ∧
    ((succinctWord 1 Finset.univ 1).map Formula.leafSize).all (· ≤ 1) = true ∧
    evalWord (succinctWord 1 Finset.univ 1) ![true, false] =
      SuccinctMCSP.enc
        (SuccinctMCSP.Instance.ofFunction ((MCSP.truthTable 1).symm ![true, false])
          Finset.univ 1) ∧
    2 ^ 2 * (3 - 1) ^ (3 * (2 + 1)) < 3 ^ (3 * (2 + 1)) := by
  decide

-- Non-vacuity of `exists_seed_tuple_of_one_sided_error` on `Ω = Bool`, `N = 1`, `k = 2`.
example :
    ∃ ωs : Fin (2 * (1 + 1)) → Bool,
      ∀ T ∈ (Finset.univ : Finset (BitString 1)),
        ∃ j : Fin (2 * (1 + 1)), T 0 = ωs j := by
  refine exists_seed_tuple_of_one_sided_error (by decide) Finset.univ (fun T ω => T 0 = ω) ?_
  intro T _
  cases h : T 0 <;> decide

private theorem eq_proj_of_mem_computableFunctions_zero {g : BooleanFunction 1}
    (hg : g ∈ computableFunctions 1 0) : g = fun x : BitString 1 => x 0 := by
  rw [Boolean.mem_computableFunctions] at hg
  obtain ⟨c, hc, hsize⟩ := hg
  have h0 : c.size = 0 := Nat.le_zero.mp hsize
  funext x
  rw [← Circuit.computes_single_iff.mp hc x]
  cases hw : c.outputs 0 with
  | input i =>
    fin_cases i
    simp [Circuit.eval, hw]
  | gate k =>
    exact (Fin.cast h0 k).elim0

private theorem card_computableFunctions_one_zero_le :
    (computableFunctions 1 0).ncard ≤ 2 ^ 1 := by
  have hsub : computableFunctions 1 0 ⊆ {fun x : BitString 1 => x 0} := fun g hg =>
    Set.mem_singleton_iff.mpr (eq_proj_of_mem_computableFunctions_zero hg)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

-- Clearing the denominator at zero would make even an exact match a no-instance.
example {s : ℕ → ℕ} {n : ℕ} (T : BitString (2 ^ n)) :
    List.ofFn T ∉ ApproxMCSP.noSet s (fun _ => 0) := by
  rw [ApproxMCSP.ofFn_mem_noSet_iff]
  simp

-- Concrete check of `ApproxMCSP.noSet`: the 1-input constant `true` truth table `![true, true]`
-- belongs to `ApproxMCSP.noSet (fun _ => 0) (fun _ => 2)` because the sole 0-gate function
-- `x ↦ x 0` agrees with `true` on only 1 of the 2 inputs (`2 * 1 ≤ (2 - 1) * 2 ^ 1`).
private theorem const_true_mem_approxMCSP_noSet :
    List.ofFn (![true, true] : BitString (2 ^ 1)) ∈
      ApproxMCSP.noSet (fun _ => 0) (fun _ => 2) := by
  refine (ApproxMCSP.ofFn_mem_noSet_iff (n := 1)).mpr ⟨by decide, ?_⟩
  intro g hg
  rw [eq_proj_of_mem_computableFunctions_zero hg]
  decide

-- Concrete end-to-end instantiation of `exists_formula_separating_approxMCSP_of_succinctMCSP`
-- at `n = 1, s₁ = 0, s₂ = 0, k = 2, M = 1`, verifying that the produced formula has leaf size at
-- most `(2 ^ 1 + 1) * L = 3 * L` and rejects the concrete no-instance `![true, true]`.
open Classical in
example :
    let L := (Finset.range (2 * (1 + 2) + 1)).sup fun m =>
      formulaSize (Language.slice (SuccinctMCSP.enc '' SuccinctMCSP)
        (SuccinctMCSP.ofFunctionEncLength 1 m 0))
    ∃ F : Formula signature (2 ^ 1),
      F.leafSize ≤ (2 ^ 1 + 1) * L ∧
      (∀ T : BitString (2 ^ 1), List.ofFn T ∈ GapMCSP.yesSet (fun _ => 0) →
        F.eval interpretation T = true) ∧
      F.eval interpretation ![true, true] = false := by
  intro L
  obtain ⟨F, hleaf, hyes, hno⟩ :=
    exists_formula_separating_approxMCSP_of_succinctMCSP
      (s₁ := fun _ => 0) (s₂ := fun _ => 0) (k := fun _ => 2) (n := 1) (M := 1) (L := L)
      (by decide) card_computableFunctions_one_zero_le
      (fun m hm => Finset.le_sup (f := fun m =>
        formulaSize (Language.slice (SuccinctMCSP.enc '' SuccinctMCSP)
          (SuccinctMCSP.ofFunctionEncLength 1 m 0)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  exact ⟨F, hleaf, hyes, hno ![true, true] const_true_mem_approxMCSP_noSet⟩

-- Concrete checks of `PartialMCSP.Instance.restrictTable`, `FormulaPoly`, `FormulaPolyOn`,
-- `card_filter_agreesOn_eq_two_pow`, `computableFunctionsLogBound`, and Lemma 26.
open Classical in
example :
    (PartialMCSP.Instance.restrictTable (n := 1) ![true, false] {![false]} 1).partialFunction
      ![false] = some true ∧
    (PartialMCSP.Instance.restrictTable (n := 1) ![true, false] {![false]} 1).partialFunction
      ![true] = none ∧
    (0 : Language Bool) ∈ FormulaPoly ∧
    (⊤ : Language Bool) ∈ FormulaPoly ∧
    ((0 : Language Bool) : Set (List Bool)) ∈ FormulaPolyOn encBits ∧
    (Finset.univ.filter fun T : BitString (2 ^ 1) =>
      ∀ y ∈ ({![false]} : Finset (BitString 1)),
        (MCSP.truthTable 1).symm T y = y 0).card = 2 ∧
    (Finset.univ.filter fun T : BitString (2 ^ 1) =>
      SuccinctMCSP.Instance.ofFunction
        ((MCSP.truthTable 1).symm T) Finset.univ 0 ∈ SuccinctMCSP).card ≤ 2 ∧
    computableFunctionsLogBound 2 3 = 36 ∧
    computableFunctionsLogBound 4 0 + 1 ≤ 2 ^ 4 := by
  have hle := card_filter_ofFunction_mem_succinctMCSP_le 1 Finset.univ 0
  have hcard : (Finset.univ : Finset (BitString 1)).card = 2 ^ 1 := by simp [BitString]
  rw [hcard, Nat.sub_self, pow_zero, mul_one] at hle
  exact ⟨by decide, by decide, FormulaPoly.zero_mem, FormulaPoly.top_mem,
    mem_FormulaPolyOn_encBits_iff.mpr FormulaPoly.zero_mem,
    by simpa using card_filter_agreesOn_eq_two_pow 1 {![false]} (fun x => x 0),
    hle.trans card_computableFunctions_one_zero_le, by decide, by decide⟩

open Classical in
example :
    ∃ F : Formula signature (2 ^ 4),
      F.leafSize ≤
        formulaSize (Language.slice (SuccinctMCSP.enc '' SuccinctMCSP)
          (avgCaseMCSPQueryEncLength 4 0 1)) ∧
      (∀ T : BitString (2 ^ 4), List.ofFn T ∈ GapMCSP.yesSet (fun _ => 0) →
        F.eval interpretation T = true) ∧
      (Finset.univ.filter fun T : BitString (2 ^ 4) =>
        F.eval interpretation T = true).card ≤ 2 ^ (2 ^ 4 - 1) :=
  exists_formula_zero_error_average_case_of_succinctMCSP (s := fun _ => 0) (n := 4) (r := 1)
    (by decide)

-- Direct check of `exists_formula_ofFunction_SuccinctMCSP_of_agrees` with an explicit agreeing
-- language (`SuccinctMCSP.enc '' SuccinctMCSP`).
open Classical in
example :
    ∃ F : Formula signature (2 ^ 1),
      (∀ T : BitString (2 ^ 1),
        F.eval interpretation T =
          decide (SuccinctMCSP.Instance.ofFunction
            ((MCSP.truthTable 1).symm T) Finset.univ 0 ∈ SuccinctMCSP)) ∧
      F.leafSize ≤
        formulaSize (Language.slice (SuccinctMCSP.enc '' SuccinctMCSP)
          (SuccinctMCSP.ofFunctionEncLength 1 (Finset.univ : Finset (BitString 1)).card 0)) :=
  exists_formula_ofFunction_SuccinctMCSP_of_agrees
    (fun _ => SuccinctMCSP.enc.injective.mem_set_image.symm) 1 Finset.univ 0

end CslibFrontierTests.FormulaMagnification
end Section_FormulaMagnification

/-! ## Tests: locality of the Oliveira–Santhanam construction -/
namespace Section_FormulaMagnificationLocality
namespace CslibFrontierTests.FormulaMagnificationLocality

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Two oracle gates side by side: one reads the first input twice, the other reads the second. -/
private def twoQueries : OracleFormula 2 :=
  OracleFormula.all [OracleFormula.query [.input 0, .input 0], OracleFormula.query [.input 1]]

example : twoQueries.queryCount = 2 ∧ twoQueries.maxQueryArity = 2 ∧
    twoQueries.adaptivity ≤ 1 ∧ twoQueries.leafSize = 3 := by
  refine ⟨by simp [twoQueries], ?_, ?_, by simp [twoQueries]⟩
  · simp [twoQueries, OracleFormula.all]
  · refine OracleFormula.adaptivity_all_le fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl <;> simp

/-- The words beginning with `true`. -/
private def headTrue : Language Bool := {w | w.head? = some true}

private theorem mem_headTrue {w : List Bool} : w ∈ headTrue ↔ w.head? = some true := Iff.rfl

/-- Under `headTrue`, the formula is the conjunction of its two inputs: it accepts
`![true, true]`. -/
example : twoQueries.eval (oracleInterpretation headTrue) ![true, true] = true := by
  rw [twoQueries, OracleFormula.eval_all, decide_eq_true_eq]
  intro E hE
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl <;> simp [OracleFormula.eval_query_eq_true_iff, mem_headTrue]

/-- ... and rejects `![true, false]`, since the second gate reads `[false]`. -/
example : twoQueries.eval (oracleInterpretation headTrue) ![true, false] = false := by
  rw [twoQueries, OracleFormula.eval_all, decide_eq_false_iff_not]
  intro h
  have := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp [OracleFormula.eval_query_eq_true_iff, mem_headTrue] at this

/-- Non-vacuity at `n = s = 20`, `k = 2`: the fan-in bound is below `2 ^ 20`. -/
example : approxMCSPQueryEncLength 20 20 2 < 2 ^ 20 := by
  have h : Nat.clog 2 (20 + 20 + 1) ≤ 6 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
  simp only [approxMCSPQueryEncLength, computableFunctionsLogBound,
    SuccinctMCSP.ofFunctionEncLength] at h ⊢
  norm_num at h ⊢
  omega

/-- The explicit polynomial bound applies at those parameters. -/
example : approxMCSPQueryEncLength 20 20 2 ≤ 98 * (2 * (20 + 1)) ^ 3 :=
  approxMCSPQueryEncLength_le_poly le_rfl (by decide)

/-- The class form is inhabited at concrete parameters. -/
example : LocalFormulaClass (fun m => m)
    (fun m => approxMCSPQueryEncLength (Nat.log 2 m) (Nat.log 2 m) 2) (fun _ => 1)
    (fun m => m * approxMCSPQueryEncLength (Nat.log 2 m) (Nat.log 2 m) 2)
    (GapMCSP.yesSet id) (ApproxMCSP.noSet id fun _ => 2) :=
  localFormulaClass_approxMCSP (s₁ := id) (s₂ := id) (k := fun _ => 2) fun _ => le_rfl

/-- The real-error form at `δ = 1 / 4` and `s = id`: fan-in `98 * (4 * (n + 1)) ^ 3`, where
`n = log₂ m`. -/
example : LocalFormulaClass (fun m => m) (fun m => 98 * (4 * (Nat.log 2 m + 1)) ^ 3) (fun _ => 1)
    (fun m => m * (98 * (4 * (Nat.log 2 m + 1)) ^ 3))
    (GapMCSP.yesSet id) (ApproxMCSP.noSetReal id fun _ => 1 / 4) := by
  have h : ⌈(1 : ℝ) / (1 / 4)⌉₊ = 4 := by norm_num
  simpa only [h, id_eq] using
    localFormulaClass_approxMCSP_real_poly (s := id) (δ := fun _ => 1 / 4) (fun _ => by norm_num)
      fun _ => le_rfl

end CslibFrontierTests.FormulaMagnificationLocality
end Section_FormulaMagnificationLocality

/-! ## Tests for subexponential formula magnification -/
namespace Section_FormulaMagnificationSubexponential
namespace CslibFrontierTests.FormulaMagnificationSubexponential

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter

private theorem sqrtRate_subexp : SubexponentiallyBounded (fun n => 2 ^ Nat.sqrt n) := by
  intro c
  filter_upwards [eventually_ge_atTop ((2 * c + 1) ^ 2)] with n hn
  have hc : 2 * c + 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hn
  have hsquare := Nat.sqrt_le' n
  have hlog : Nat.clog 2 (2 ^ Nat.sqrt n + 1) ≤ Nat.sqrt n + 1 := by
    apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := Nat.sqrt n)
    omega
  have hmul := Nat.mul_le_mul_left c hlog
  nlinarith

-- An enormous exceptional value at zero does not change the asymptotic condition.
example : SubexponentiallyBounded
    (fun n => if n = 0 then 2 ^ 10000 else (n + 1) ^ 3) := by
  apply ((SubexponentiallyBounded.id.add (.const 1)).pow 3).mono
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [show n ≠ 0 by omega]

-- Polynomially bounded schedules use the existing polynomial-growth API.
example : SubexponentiallyBounded (fun n => 7 * (n + 1) ^ 4 + 11) := by
  apply PolynomiallyBounded.subexponentiallyBounded
  fun_prop

-- A full exponential must not satisfy the new predicate.
example : ¬ SubexponentiallyBounded (fun n => 2 ^ n) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h 2)
  have hn := hN (N + 1) (by omega)
  change 2 * Nat.clog 2 (2 ^ (N + 1) + 1) ≤ N + 1 at hn
  have hlog : N + 1 ≤ Nat.clog 2 (2 ^ (N + 1) + 1) := by
    calc
      N + 1 = Nat.clog 2 (2 ^ (N + 1)) := (Nat.clog_pow 2 (N + 1) one_lt_two).symm
      _ ≤ Nat.clog 2 (2 ^ (N + 1) + 1) := Nat.clog_mono_right 2 (Nat.le_succ _)
  omega

-- The actual encoding remains subexponential with a stretched-exponential size threshold.
example : SubexponentiallyBounded
    (fun n => approxMCSPQueryEncLength n (2 ^ Nat.sqrt n) ((n + 1) ^ 2)) :=
  subexponentiallyBounded_approxMCSPQueryEncLength sqrtRate_subexp
    ((SubexponentiallyBounded.id.add (.const 1)).pow 2)

-- End-to-end client: stretched-exponential parameters give the usual real-exponent bound.
example (hmem : SuccinctMCSP ∈ FormulaPolyOn SuccinctMCSP.enc) :
    ∀ᶠ n in atTop, ∃ F : Formula signature (2 ^ n),
      (F.leafSize : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (1 + (1 / 10 : ℝ)) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.yesSet (fun n => 2 ^ Nat.sqrt n) →
        F.eval interpretation T = true) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ ApproxMCSP.noSet (fun n => 2 ^ Nat.sqrt n)
          (fun n => 2 ^ Nat.sqrt n) → F.eval interpretation T = false) :=
  eventually_exists_formula_separating_approxMCSP_rpow_of_mem_FormulaPolyOn
    (fun _ => le_rfl) sqrtRate_subexp sqrtRate_subexp
    hmem (by norm_num)

end CslibFrontierTests.FormulaMagnificationSubexponential
end Section_FormulaMagnificationSubexponential

/-! ## Clients of Theorem 5 with a rounded threshold and ternary devices -/
namespace Section_FormulaMagnificationSublinearAverageCase
namespace CslibFrontierTests.FormulaMagnificationSublinearAverageCase

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter Asymptotics

-- The rounding is exact at perfect squares: `⌊2 ^ √16⌋₊ = 16`.
example : MCSP.sqrtThreshold 16 = 16 :=
  MCSP.sqrtThreshold_sq 4

-- Away from perfect squares the floor matters: `⌊2 ^ √3⌋₊ = 3`, as `3 ^ 5 ≤ 2 ^ 8 ≤ 2 ^ (5 √3)`
-- and `√3 < 2`.
example : MCSP.sqrtThreshold 3 = 3 := by
  have hpos : (0 : ℝ) < 2 ^ Real.sqrt 3 := by positivity
  rw [MCSP.sqrtThreshold, Nat.cast_ofNat, Nat.floor_eq_iff hpos.le]
  constructor
  · have h8 : (8 : ℝ) ≤ Real.sqrt 3 * 5 := by
      have : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt' (by norm_num) |>.mpr (by norm_num)
      linarith
    have h5 : (3 : ℝ) ^ 5 ≤ (2 ^ Real.sqrt 3) ^ 5 := by
      rw [← Real.rpow_natCast (2 ^ Real.sqrt 3) 5, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ^ 5 ≤ 2 ^ (8 : ℝ) := by norm_num
        _ ≤ 2 ^ (Real.sqrt 3 * ((5 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    exact_mod_cast (pow_le_pow_iff_left₀ (by norm_num) hpos.le (by norm_num)).mp h5
  · have h2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    calc (2 : ℝ) ^ Real.sqrt 3 < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
      _ = (3 : ℕ) + 1 := by norm_num

-- The threshold lies between `2 ^ ⌊√n⌋` and `2 ^ (⌊√n⌋ + 1)`.
example (n : ℕ) : 2 ^ Nat.sqrt n ≤ MCSP.sqrtThreshold n ∧
    MCSP.sqrtThreshold n ≤ 2 ^ (Nat.sqrt n + 1) :=
  ⟨MCSP.two_pow_sqrt_le_sqrtThreshold n, MCSP.sqrtThreshold_le n⟩

open Classical in
-- Nonvacuity of the device notion: the exact decider solves `MCSP[s]` at every nontrivial unknown
-- fraction `2 ≤ k n`.
example {s k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    MCSP.SolvesOnAverage s k fun _ T => some (decide (List.ofFn T ∈ GapMCSP.yesSet s)) := by
  rw [MCSP.solvesOnAverage_iff]
  filter_upwards [hk] with n hkn
  exact MCSP.isZeroErrorDecider_decide hkn

-- Nontriviality across *all* `k`: the `0`-leaf constant-`none` device `ofMask (.const true)` is
-- rejected for every `k` (including `k = 0` and `k = 1`, where unguarded clearing of `1 / k`
-- previously made `hhard` false).
example (s k : ℕ → ℕ) :
    ¬ MCSP.SolvesOnAverage s k fun n =>
      (ZeroErrorFormula.ofMask (N := 2 ^ n) (.const true)).eval := by
  intro h
  obtain ⟨n, hdec⟩ := (MCSP.solvesOnAverage_iff.mp h).exists
  have hk := hdec.two_le
  have hcard := hdec.card_unknown_le
  simp only [ZeroErrorFormula.eval_eq_none_iff, ZeroErrorFormula.unknown_ofMask, Formula.eval_const,
    Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hcard
  have hpos : 0 < 2 ^ 2 ^ n := by positivity
  nlinarith

-- Every family of formula devices of unrestricted size can solve MCSP exactly: the size bound
-- `o(N)` is what makes the hypothesis of Theorem 5 meaningful.
example {s k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 2 ≤ k n) : ∃ D : ∀ n, ZeroErrorFormula (2 ^ n),
    MCSP.SolvesOnAverage s k fun n => (D n).eval := by
  classical
  choose F hF using fun n => Formula.exists_computes
    (fun T : BitString (2 ^ n) => decide (List.ofFn T ∈ GapMCSP.yesSet s))
  refine ⟨fun n => ⟨Formula.const false, F n⟩, MCSP.solvesOnAverage_iff.mpr ?_⟩
  filter_upwards [hk] with n hkn
  refine ⟨hkn, fun T b h => ?_, ?_⟩
  · simp only [ZeroErrorFormula.eval_eq_some_iff, Formula.eval_const, true_and] at h
    rw [← h, hF n T, decide_eq_true_iff]
  · simp

open Classical in
-- A checked instance at `n = 8`: the one-sided formula of the finite projection, for an actual
-- agreeing NP language, gives a zero-error decider with unknown fraction at most `1 / 8`.
example : ∃ D : ZeroErrorFormula (2 ^ 8),
    MCSP.IsZeroErrorDecider (fun _ => 1) 8 8 D.eval := by
  obtain ⟨L, -, hag⟩ := SuccinctMCSP.exists_language_mem_NP
  obtain ⟨F, -, hyes, hcard⟩ := exists_formula_zero_error_average_case_of_agrees
    (s := fun _ => 1) (n := 8) (r := 8) hag (by decide)
  exact ⟨ZeroErrorFormula.ofMask F,
    isZeroErrorDecider_ofMask hyes hcard (by decide) (by decide) (by decide)⟩

end CslibFrontierTests.FormulaMagnificationSublinearAverageCase
end Section_FormulaMagnificationSublinearAverageCase

/-! ## Clients of zero-error average-case formula magnification -/
namespace Section_FormulaMagnificationAverageCase
namespace CslibFrontierTests.FormulaMagnificationAverageCase

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter

example : SubexponentiallyBounded (fun n => avgCaseMCSPQueryEncLength n (n ^ 2 + 1) n) :=
  subexponentiallyBounded_avgCaseMCSPQueryEncLength
    ((SubexponentiallyBounded.id.pow 2).add (.const 1)) SubexponentiallyBounded.id

-- Zero thresholds and zero loss also use the same query encoding and growth API.
example : SubexponentiallyBounded (fun n => avgCaseMCSPQueryEncLength n 0 0) :=
  subexponentiallyBounded_avgCaseMCSPQueryEncLength (.const 0) (.const 0)

open Classical in
example : ∃ F : Formula signature (2 ^ 8),
    (∀ T : BitString (2 ^ 8), F.eval interpretation T = false →
      List.ofFn T ∉ GapMCSP.yesSet (fun _ => 1)) ∧
    8 * (Finset.univ.filter fun T : BitString (2 ^ 8) =>
      F.eval interpretation T = true).card ≤ 2 ^ (2 ^ 8) := by
  obtain ⟨L, -, hag⟩ := SuccinctMCSP.exists_language_mem_NP
  obtain ⟨F, -, hyes, hcard⟩ := exists_formula_zero_error_average_case_of_agrees
    (s := fun _ => 1) (n := 8) (r := 8) hag (by decide)
  refine ⟨F, fun T hfalse hsmall => ?_, ?_⟩
  · have htrue := hyes T hsmall
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue
  · calc
      8 * (Finset.univ.filter fun T : BitString (2 ^ 8) =>
          F.eval interpretation T = true).card
          ≤ 2 ^ 8 * 2 ^ (2 ^ 8 - 8) := Nat.mul_le_mul (by decide) hcard
      _ = 2 ^ (2 ^ 8) := by norm_num

-- The forward theorem instantiates directly with a fixed reciprocal exponent and loss r=n.
example {L : Language Bool} (hag : ∀ x, x ∈ SuccinctMCSP ↔ SuccinctMCSP.enc x ∈ L)
    (hL : L ∈ FormulaPoly) :
    ∀ᶠ n in atTop, ∃ F : Formula signature (2 ^ n),
      F.leafSize ≤ 2 ^ (n / 2) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet (fun n => n ^ 2 + 1) →
        F.eval interpretation T = true) ∧
      (Finset.univ.filter fun T : BitString (2 ^ n) =>
        F.eval interpretation T = true).card ≤ 2 ^ (2 ^ n - n) :=
  eventually_exists_formula_zero_error_average_case_of_mem_FormulaPoly
    ((SubexponentiallyBounded.id.pow 2).add (.const 1)) SubexponentiallyBounded.id
    hag hL 2 (by decide)

-- Boundary at `n = 0`: the `0`-leaf constant-`true` formula satisfies the one-sided cap
-- `2 ^ (2 ^ 0 - 0) = 2`, so `n = 0` cannot witness a nonzero lower bound.
example (s : ℕ → ℕ) :
    (Formula.const true : Formula signature (2 ^ 0)).leafSize = 0 ∧
    (∀ T : BitString (2 ^ 0), List.ofFn T ∈ GapMCSP.yesSet s →
      (Formula.const true).eval interpretation T = true) ∧
    (Finset.univ.filter fun T : BitString (2 ^ 0) =>
      (Formula.const true).eval interpretation T = true).card ≤ 2 ^ (2 ^ 0 - 0) :=
  ⟨rfl, fun _ _ => rfl, by decide⟩

-- Negative witness for `1 ≤ n`: the trivial `0`-leaf constant-`true` formula violates the
-- one-sided acceptance cap `2 ^ (2 ^ n - n)`.
example {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Finset.univ.filter fun T : BitString (2 ^ n) =>
      (Formula.const true).eval interpretation T = true).card ≤ 2 ^ (2 ^ n - n) := by
  simp only [Formula.eval_const, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  exact not_le_of_gt (Nat.pow_lt_pow_right one_lt_two (Nat.sub_lt (by positivity) hn))

end CslibFrontierTests.FormulaMagnificationAverageCase
end Section_FormulaMagnificationAverageCase

/-! ## Tests for stretched-exponential formula magnification -/
namespace Section_FormulaMagnificationStretchedExponential
namespace CslibFrontierTests.FormulaMagnificationStretchedExponential

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Asymptotics Filter
open Cslib.ForMathlib.Asymptotics.IsLittleO (eventually_mul_natCeil_two_rpow_le)

-- The exponent is chosen before the constants, and a large value at zero is harmless.
example :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 ≤ C → ∀ a : ℕ,
      ∀ᶠ n in atTop,
        ((a * ⌈C * (2 : ℝ) ^
          (((if n = 0 then 10 ^ 6 else 3 * n ^ 2 + 7 : ℕ) : ℝ) ^ δ)⌉₊ : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
  let p : ℕ → ℕ := fun n => if n = 0 then 10 ^ 6 else 3 * n ^ 2 + 7
  have hp : PolynomiallyBounded p := by
    apply (show PolynomiallyBounded (fun n => 3 * n ^ 2 + 7) by fun_prop).mono
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [p, show n ≠ 0 by omega]
  obtain ⟨δ, hδ, he⟩ := hp.exists_pos_rpow_isLittleO
  refine ⟨δ, hδ, fun C hC a => ?_⟩
  simpa only [p, one_div, inv_mul_eq_div] using
    eventually_mul_natCeil_two_rpow_le he C hC a (ε := 1 / 2) (by norm_num)

-- The ceiling really rounds 5 * 2^(-1) up to 3; negative exponents are allowed.
example :
    ⌈(5 : ℝ) * (2 : ℝ) ^ (-1 : ℝ)⌉₊ = 3 ∧
      ∀ᶠ n : ℕ in atTop, (9 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
  have hceil : ⌈(5 : ℝ) * (2 : ℝ) ^ (-1 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num [Real.rpow_neg_one]
  have he : (fun _ : ℕ => (-1 : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def, Real.norm_eq_abs, Nat.abs_cast] using
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨hceil, ?_⟩
  simpa only [hceil, Nat.reduceMul, Nat.cast_ofNat, one_div, inv_mul_eq_div] using
    eventually_mul_natCeil_two_rpow_le he 5 (by norm_num) 3 (ε := 1 / 4) (by norm_num)

-- A concrete polynomial schedule gives N^(3/2) separators, including an actual yes-table.
example :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Language Bool,
      (∀ x, x ∈ SuccinctMCSP ↔ SuccinctMCSP.enc x ∈ L) →
      ((fun m => (formulaSize (L.slice m) : ℝ))
        =O[atTop] (fun m => (2 : ℝ) ^ ((m : ℝ) ^ δ))) →
      ∀ᶠ n in atTop, ∃ F : Formula signature (2 ^ n),
        (F.leafSize : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (3 / 2 : ℝ) ∧
        F.eval interpretation (fun _ => true) = true ∧
        (∀ T : BitString (2 ^ n),
          List.ofFn T ∈ ApproxMCSP.noSet (fun n => n ^ 2 + 1) (fun n => n + 2) →
          F.eval interpretation T = false) := by
  have hpoly : PolynomiallyBounded
      (fun n => approxMCSPQueryEncLength n (n ^ 2 + 1) (n + 2)) :=
    polynomiallyBounded_approxMCSPQueryEncLength (by fun_prop) (by fun_prop)
  obtain ⟨δ, hδ, hquery⟩ := hpoly.exists_pos_rpow_isLittleO
  refine ⟨δ, hδ, fun L hag hsize => ?_⟩
  have h := eventually_exists_formula_separating_approxMCSP_of_isBigO
    (s₁ := fun _ => 1) (s₂ := fun n => n ^ 2 + 1) (k := fun n => n + 2)
    (fun _ => by omega) hδ.le hquery hag hsize
    (ε := 1 / 2) (by norm_num)
  filter_upwards [h] with n ⟨F, hF, hyes, hno⟩
  refine ⟨F, ?_, hyes _ ?_, hno⟩
  · simpa only [show 1 + (1 / 2 : ℝ) = 3 / 2 by norm_num] using hF
  · apply GapMCSP.ofFn_mem_yesSet_iff.mpr
    change complexity interpretation (single fun _ : BitString n => true) ≤ 1
    simp only [complexity_const, le_refl]

end CslibFrontierTests.FormulaMagnificationStretchedExponential
end Section_FormulaMagnificationStretchedExponential
