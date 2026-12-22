/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumFunctions

/-!
# Bin outputs from a clamped row

Only three relative exponent cases matter for routing a nonzero bin. When the bin
exponent is at most the stage plus one, all copies receive an equal fraction. At an
offset of two, the routing switch has thresholds two and four in the bin's units.
At bigger offsets, only the primary copy receives the entry. The evaluator selects
these cases using bounded comparisons of the exponents.

## Main definitions

* `BinRouting`: the arithmetic cases for routing a nonzero bin.
* `copyBinRouting`: the routing case of a copy bin, from its stage and exponent.
* `binEntryExpr`: the expression of a bin entry from the row output inputs.

## Main results

* `binEntryExpr_spec`: the bin entry expression is normalized, at most `1 / 2` in absolute value,
  and represents the bin function of the clamped first signal in the output unit.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

/-- The arithmetic cases for routing a nonzero bin. -/
inductive BinRouting where
  /-- A plain bin with no copies. -/
  | unrouted
  /-- Split the entry uniformly across the copies. -/
  | uniform
  /-- Evaluate the switch on the bin argument, and choose the primary or secondary share. -/
  | transition (primary : Bool)
  /-- Assign the whole entry to the primary copy. -/
  | onlyPrimary (primary : Bool)
  deriving DecidableEq, Fintype

/-- Determine the routing formula from the stage and bin exponents. -/
def copyBinRouting (stage k : ℕ) (primary : Bool) : BinRouting :=
  if k ≤ stage + 1 then .uniform
  else if k = stage + 2 then .transition primary else .onlyPrimary primary

private noncomputable def BinRouting.factor (m : ℕ) (x : ℝ) : BinRouting → ℝ
  | .unrouted => 1
  | .uniform => 1 / (m + 1)
  | .transition primary =>
    if primary then 1 - m / (m + 1) * polynomialSwitch4 2 4 x
    else polynomialSwitch4 2 4 x / (m + 1)
  | .onlyPrimary primary => if primary then 1 else 0

private noncomputable def binArgument (k : ℕ) (x : ℝ) : ℝ :=
  min (if k = 0 then entryCap concreteParams else 16) (max 0 x)

private noncomputable def binOutputWeight (k : ℕ) (x : ℝ) : ℝ :=
  cutoff x - if k = 0 then 0 else polynomialSwitch4 8 16 x

private theorem scaled_switch {u : ℝ} (hu : 0 < u) {α β : ℝ} (h : α < β) (x : ℝ) :
    polynomialSwitch4 α β (x / u) = polynomialSwitch4 (α * u) (β * u) x := by
  unfold polynomialSwitch4
  congr 1
  have h₁ : β - α ≠ 0 := (sub_pos.mpr h).ne'
  have h₂ : β * u - α * u ≠ 0 := (sub_pos.mpr (mul_lt_mul_of_pos_right h hu)).ne'
  field_simp [hu.ne', h₁, h₂]

private theorem weight_eq (k : ℕ) (x : ℝ) :
    binWeight cutoff rate k (rate k * x) = binOutputWeight k x := by
  cases k with
  | zero =>
    simp [binWeight, binOutputWeight, mul_comm, (rate_pos 0).ne']
  | succ k =>
    have h : rate (k + 1) * x / rate k = x / 16 := by
      rw [rate_succ k]
      field_simp [(rate_pos (k + 1)).ne']
    simp only [binWeight, binOutputWeight, Nat.succ_ne_zero, ↓reduceIte, h]
    rw [mul_comm (rate (k + 1)) x, mul_div_cancel_right₀ _ (rate_pos _).ne']
    have hs := scaled_switch (u := 16) (by norm_num) (α := 1 / 2) (β := 1) (by norm_num) x
    norm_num at hs
    rw [show cutoff (x / 16) = polynomialSwitch4 8 16 x from hs]

private theorem fine_weight_zero {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : 16 ≤ x) :
    binOutputWeight k x = 0 := by
  unfold binOutputWeight
  rw [ite_eq_right hk, cutoff_of_one_le (by linarith),
    polynomialSwitch4_of_ge (by norm_num) hx, sub_self]

private theorem weight_zero_of_le_half (k : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) :
    binOutputWeight k x = 0 := by
  unfold binOutputWeight
  rw [cutoff_of_le_half hx, polynomialSwitch4_of_le (by norm_num) (show x ≤ 8 by linarith)]
  split_ifs <;> exact sub_self _

private theorem binFn_eq_factors (k : ℕ) (x : ℝ) (route : ℝ → ℝ) :
    binFn concreteParams k route x = binArgument k x * binOutputWeight k (binArgument k x) *
      route (rate k * binArgument k x) := by
  by_cases hk : k = 0
  · rw [binFn, boundedRoutedBinCutoff, ite_eq_left hk, routedBinCutoff, weight_eq, binArgument,
      ite_eq_left hk]
  rw [binFn, boundedRoutedBinCutoff, ite_eq_right hk, binArgument, ite_eq_right hk]
  by_cases hn : x < 0
  · simp [hn, max_eq_left hn.le]
  rw [ite_eq_right hn, max_eq_right (not_lt.mp hn), routedBinCutoff, weight_eq]
  by_cases h : x ≤ 16
  · rw [min_eq_right h]
  rw [min_eq_left (not_le.mp h).le, fine_weight_zero hk (not_le.mp h).le,
    fine_weight_zero hk le_rfl]
  simp

private theorem copy_switch_full {k l : ℕ} (hk : k ≤ l + 1) {x : ℝ} (hx : 1 / 2 < x) :
    concreteParams.χ (rate k * x / rate l) = 1 := by
  rw [concreteParams, concrete_χ]
  apply polynomialSwitch4_of_ge (by norm_num)
  apply (le_div_iff₀ (rate_pos l)).2
  have hr := rate_antitone hk
  have hrate := rate_succ l
  have hx' : rate k * (1 / 2) ≤ rate k * x :=
    mul_le_mul_of_nonneg_left hx.le (rate_pos k).le
  nlinarith

private theorem copy_switch_transition (l : ℕ) (x : ℝ) :
    concreteParams.χ (rate (l + 2) * x / rate l) = polynomialSwitch4 2 4 x := by
  have hr : rate l = 256 * rate (l + 2) := by
    have h₀ := rate_succ l
    have h₁ := rate_succ (l + 1)
    linarith
  have harg : rate (l + 2) * x / rate l = x / 256 := by
    rw [hr]
    field_simp [(rate_pos (l + 2)).ne']
  rw [concreteParams, concrete_χ, harg]
  have hs := scaled_switch (u := 256) (by norm_num) (α := 1 / 128) (β := 1 / 64) (by norm_num) x
  norm_num at hs ⊢
  exact hs

private theorem copy_switch_zero {k l : ℕ} (hk : l + 3 ≤ k) {x : ℝ} (hx : x ≤ 16) :
    concreteParams.χ (rate k * x / rate l) = 0 := by
  rw [concreteParams, concrete_χ]
  apply polynomialSwitch4_of_le (by norm_num)
  apply (div_le_iff₀ (rate_pos l)).2
  have hr := rate_antitone hk
  have hrate : rate l = 4096 * rate (l + 3) := by
    have h₀ := rate_succ l
    have h₁ := rate_succ (l + 1)
    have h₂ := rate_succ (l + 2)
    linarith
  have hx' : rate k * x ≤ rate k * 16 := mul_le_mul_of_nonneg_left hx (rate_pos k).le
  nlinarith [rate_pos (l + 3)]

private theorem copyBinRouting_factor (stage k : ℕ) (x : ℝ)
    (j : Fin (concreteParams.m + 1)) (hw : binOutputWeight k (binArgument k x) ≠ 0) :
    (copyBinRouting stage k (decide (j = 0))).factor concreteParams.m (binArgument k x) =
      copyRoute concreteParams stage j (rate k * binArgument k x) := by
  have hx : 1 / 2 < binArgument k x :=
    lt_of_not_ge (fun h => hw (weight_zero_of_le_half k h))
  have hcut : concreteParams.copyCutoff (rate stage) = fun v => concreteParams.χ (v / rate stage) :=
    funext (concreteParams.copyCutoff_apply (rate stage))
  unfold copyBinRouting
  split_ifs with h₁ h₂
  · have hc := copy_switch_full h₁ hx
    simpa only [BinRouting.factor, copyRoute, hcut] using
      (copyFraction_of_eq_one (χ := fun v => concreteParams.χ (v / rate stage)) hc j).symm
  · subst k
    unfold BinRouting.factor copyRoute
    rw [hcut]
    unfold copyFraction
    simp only [copy_switch_transition, decide_eq_true_eq]
  · have hk : stage + 3 ≤ k := by omega
    have hmax : binArgument k x ≤ 16 := by
      unfold binArgument
      rw [ite_eq_right (by omega : k ≠ 0)]
      exact min_le_left _ _
    have hc := copy_switch_zero hk hmax
    simpa only [BinRouting.factor, copyRoute, hcut, decide_eq_true_eq] using
      (copyFraction_of_eq_zero (χ := fun v => concreteParams.χ (v / rate stage)) hc j).symm

private def binArgExpr (s rounds : ℕ) (top : Bool) : NumExpr RowOutputInput :=
  .minimum (.const (if top then rounds + 1 else 16) (2 ^ s))
    (.maximum (.const 0 1) (.leaf .first))

private def binWeightExpr (s : ℕ) (top : Bool) (x : NumExpr RowOutputInput) :
    NumExpr RowOutputInput :=
  let enter := NumExpr.switch (1 / 2) 1 s x
  if top then enter else .add 1 1 enter (.neg (.switch 8 16 s x))

private def BinRouting.expr (s m : ℕ) (x : NumExpr RowOutputInput) :
    BinRouting → NumExpr RowOutputInput
  | .unrouted => .const 1 1
  | .uniform => .const 1 (m + 1)
  | .transition primary =>
    let χ := NumExpr.switch 2 4 s x
    if primary then .compl (.mul (.const m (m + 1)) χ) else .mul (.const 1 (m + 1)) χ
  | .onlyPrimary primary => .const (if primary then 1 else 0) 1

/-- A bin entry in the output unit. Only the top-bin bit and the routing case select
the expression. The exponents themselves do not occur in its constants. -/
def binEntryExpr (s c rounds copies : ℕ) (top : Bool) (routing : BinRouting) :
    NumExpr RowOutputInput :=
  let arg := binArgExpr s rounds top
  .scale (2 ^ s / 2 ^ c) (.mul (.mul arg (binWeightExpr s top arg)) (routing.expr s copies arg))

variable {a : RowOutputInput → ℝ} {s : ℕ} {arg : NumExpr RowOutputInput}

/-- A switch between thresholds in `[0, 16]` of an argument in units of `2 ^ s` is valid and
evaluates to the polynomial switch. -/
private theorem switch_spec (hs : (16 : ℚ) ≤ 2 ^ s) (harg : arg.Valid a) {α β : ℚ}
    (h : α < β := by norm_num) (hα : 0 ≤ α := by norm_num) (hβ : β ≤ 16 := by norm_num) :
    (NumExpr.switch α β s arg).Valid a ∧
      (NumExpr.switch α β s arg).eval a =
        polynomialSwitch4 (α : ℝ) β ((2 : ℝ) ^ s * arg.eval a) := by
  refine ⟨NumExpr.valid_switch harg h ?_ ?_, by exact_mod_cast NumExpr.eval_switch h s arg⟩
  · rw [abs_of_nonneg hα]
    linarith
  · rw [pow_succ]
    linarith

private theorem binWeightExpr_spec (k : ℕ) (hs : (16 : ℚ) ≤ 2 ^ s) (harg : arg.Valid a) :
    (binWeightExpr s (decide (k = 0)) arg).Valid a ∧
      (binWeightExpr s (decide (k = 0)) arg).eval a = binOutputWeight k (2 ^ s * arg.eval a) := by
  obtain ⟨he, heval⟩ := switch_spec (α := 1 / 2) (β := 1) hs harg
  by_cases hk : k = 0
  · simp only [binWeightExpr, decide_eq_true_eq, hk, ↓reduceIte, binOutputWeight, sub_zero,
      cutoff]
    exact ⟨he, by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using heval⟩
  obtain ⟨hl, hlval⟩ := switch_spec (α := 8) (β := 16) hs harg
  simp only [binWeightExpr, decide_eq_true_eq, hk, ↓reduceIte, NumExpr.Valid, binOutputWeight,
    NumExpr.eval, pow_one, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, heval, hlval, cutoff,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ← sub_eq_add_neg]
  exact ⟨⟨he, hl, le_rfl, abs_sub_le_of_nonneg_of_le (polynomialSwitch4_nonneg _ _ _)
    (polynomialSwitch4_le_one _ _ _) (polynomialSwitch4_nonneg _ _ _)
    (polynomialSwitch4_le_one _ _ _)⟩, trivial⟩

private theorem BinRouting.expr_spec (routing : BinRouting) (m : ℕ)
    (hs : (16 : ℚ) ≤ 2 ^ s) (harg : arg.Valid a) :
    (routing.expr s m arg).Valid a ∧
      (routing.expr s m arg).eval a = routing.factor m (2 ^ s * arg.eval a) := by
  have hc : (NumExpr.const 1 (m + 1)).Valid a := ⟨by omega, by omega⟩
  have hd : (NumExpr.const m (m + 1)).Valid a := ⟨by omega, by omega⟩
  cases routing with
  | unrouted => exact ⟨⟨le_rfl, by decide⟩, by norm_num [expr, NumExpr.eval, factor]⟩
  | uniform => exact ⟨hc, by simp only [expr, NumExpr.eval, Nat.cast_one, Nat.cast_add, factor]⟩
  | onlyPrimary b =>
    cases b <;> exact ⟨⟨by decide, by decide⟩, by norm_num [expr, NumExpr.eval, factor]⟩
  | transition primary =>
    let χ := NumExpr.switch 2 4 s arg
    obtain ⟨hχ, hχVal⟩ := switch_spec (α := 2) (β := 4) hs harg
    simp only [Rat.cast_ofNat] at hχVal
    cases primary
    · refine ⟨⟨hc, hχ⟩, ?_⟩
      change ((1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * χ.eval a = _
      rw [hχVal, factor]
      push_cast
      ring
    · have hpos : 0 ≤ (.mul (.const m (m + 1)) χ : NumExpr RowOutputInput).eval a := by
        rw [NumExpr.eval, hχVal]
        change 0 ≤ (m : ℝ) / ↑(m + 1) * _
        exact mul_nonneg (by positivity) (polynomialSwitch4_nonneg _ _ _)
      refine ⟨NumExpr.valid_compl ⟨hd, hχ⟩ hpos, ?_⟩
      change (NumExpr.compl (.mul (.const m (m + 1)) χ)).eval a = _
      rw [NumExpr.eval_compl, NumExpr.eval, hχVal, factor]
      simp only [NumExpr.eval, Nat.cast_add, Nat.cast_one, ite_true]

/-- The selected expression equals the plain or copy-routed bin, with enough room in
the output unit for the clipped-denominator row decoder. -/
theorem binEntryExpr_spec (s c stage k : ℕ) (symbol : Option (Fin (concreteParams.m + 1)))
    {a : RowOutputInput → ℝ} (hx : |a .first| ≤ 1)
    (hs : max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ s)
    (hc : 2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c) :
    let routing := symbol.elim BinRouting.unrouted fun j => copyBinRouting stage k (decide (j = 0))
    let entry := binEntryExpr s c concreteParams.k concreteParams.m (decide (k = 0)) routing
    let route := symbol.elim (fun _ : ℝ => 1) (copyRoute concreteParams stage)
    entry.Valid a ∧ |entry.eval a| ≤ 1 / 2 ∧
      (2 : ℝ) ^ c * entry.eval a = binFn concreteParams k route (2 ^ s * a .first) := by
  intro routing entry route
  let top := decide (k = 0)
  let arg := binArgExpr s concreteParams.k top
  let x := (2 : ℝ) ^ s * a .first
  let B := max (entryCap concreteParams) 16
  have hs₁ : (16 : ℚ) ≤ 2 ^ s := by exact_mod_cast (le_max_right _ _).trans hs
  have hcap : (if top then concreteParams.k + 1 else 16) ≤ 2 ^ s := by
    have h := (le_max_left (entryCap concreteParams) (16 : ℝ)).trans hs
    unfold entryCap at h
    split
    exacts [by exact_mod_cast h, by exact_mod_cast hs₁]
  have harg : arg.Valid a := ⟨⟨hcap, by positivity⟩, ⟨by decide, by decide⟩, hx⟩
  have hargVal : (2 : ℝ) ^ s * arg.eval a = binArgument k x := by
    simp only [arg, binArgExpr, NumExpr.eval, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, zero_div, mul_min_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ) ^ s),
      mul_max_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ) ^ s), mul_zero, binArgument, x]
    rw [mul_div_cancel₀ _ (by positivity)]
    by_cases hk : k = 0 <;> simp [top, hk, entryCap]
  obtain ⟨hw, hwVal⟩ := binWeightExpr_spec k hs₁ harg
  obtain ⟨hr, hrVal⟩ := routing.expr_spec concreteParams.m hs₁ harg
  let inner := (arg.mul (binWeightExpr s top arg)).mul (routing.expr s concreteParams.m arg)
  have hinner : inner.Valid a := ⟨⟨harg, hw⟩, hr⟩
  have hinnerVal : (2 : ℝ) ^ s * inner.eval a = binFn concreteParams k route x := by
    simp only [inner, NumExpr.eval]
    rw [hwVal, hrVal, ← mul_assoc, ← mul_assoc, hargVal, binFn_eq_factors]
    by_cases hweight : binOutputWeight k (binArgument k x) = 0
    · simp [hweight]
    · cases symbol with
      | none => simp [routing, route, BinRouting.factor]
      | some j => exact congrArg (_ * ·) (copyBinRouting_factor stage k x j hweight)
  have hroute : ∀ v, route v ∈ Set.Icc 0 1 := by
    cases symbol with
    | none => exact fun _ => ⟨zero_le_one, le_rfl⟩
    | some j => exact fun _ => copyRoute_mem concreteParams stage j _
  have hmem : binFn concreteParams k route x ∈ Set.Icc 0 B := binFn_mem concreteParams k hroute x
  exact NumExpr.scale_two_pow_spec hinner hinnerVal (by linarith [abs_of_nonneg hmem.1, hmem.2, hc])

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
