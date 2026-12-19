/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.BindFailure

/-!
# Accumulating bad-event probability with two query costs

A stateful oracle may have two independently bounded kinds of calls, where each channel can charge
against its own growing bad-event budget (`toOuterMeasure_bad_le_two_budgets`), or where one
channel charges against a growing budget and the other charges a fixed error
(`toOuterMeasure_bad_le_two`). This extends the single-cost bound in
`CslibFrontier/Languages/Probabilistic/UntilBad.lean` without introducing a cryptographic protocol
dependency.

## Main results

* `Cslib.OracleComp.toOuterMeasure_bad_le_two_budgets`: bound the probability of a bad final state
  by `k₁ * (budget₁ s + k₁ * δ₁₁ + k₂ * δ₁₂) + k₂ * (budget₂ s + k₁ * δ₂₁ + k₂ * δ₂₂)` for two
  query-cost budgets `k₁` and `k₂` with growing per-channel budgets `budget₁` and `budget₂`.
* `Cslib.OracleComp.toOuterMeasure_bad_le_two`: specialization when the second channel charges a
  constant per-call error `ε`.
* `Cslib.OracleComp.toOuterMeasure_bad_le_const`: single-cost specialization with constant per-call
  error `ε` and no separate total query bound.
-/

public section

namespace Cslib.OracleComp

open scoped ENNReal

/-- **Two-channel accumulated bad-state probability with two growing budgets**: let each call `q`
from a good state `¬bad s` turn bad with probability at most
`cost₁ q * budget₁ s + cost₂ q * budget₂ s`, raising `budget₁` by at most
`cost₁ q * δ₁₁ + cost₂ q * δ₁₂` and `budget₂` by at most `cost₁ q * δ₂₁ + cost₂ q * δ₂₂`. Then a
program with `IsCostBounded cost₁ program k₁` and `IsCostBounded cost₂ program k₂`, started in a
good state `s`, ends in a bad state with probability at most
`k₁ * (budget₁ s + k₁ * δ₁₁ + k₂ * δ₁₂) + k₂ * (budget₂ s + k₁ * δ₂₁ + k₂ * δ₂₂)`. -/
theorem toOuterMeasure_bad_le_two_budgets {ι σ β : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost₁ cost₂ : ι → ℕ) (budget₁ budget₂ : σ → ℝ≥0∞) (δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤ cost₁ q * budget₁ s + cost₂ q * budget₂ s)
    (hgrow₁ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      budget₁ x.2 ≤ budget₁ s + cost₁ q * δ₁₁ + cost₂ q * δ₁₂)
    (hgrow₂ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      budget₂ x.2 ≤ budget₂ s + cost₁ q * δ₂₁ + cost₂ q * δ₂₂)
    {program : OracleComp spec β} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded cost₁ program k₁) (hk₂ : IsCostBounded cost₂ program k₂)
    {s : σ} (hs : ¬bad s) :
    ((OracleComp.interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (k₁ : ℝ≥0∞) * (budget₁ s + (k₁ : ℝ≥0∞) * δ₁₁ + (k₂ : ℝ≥0∞) * δ₁₂) +
        (k₂ : ℝ≥0∞) * (budget₂ s + (k₁ : ℝ≥0∞) * δ₂₁ + (k₂ : ℝ≥0∞) * δ₂₂) := by
  induction hk₁ generalizing s k₂ with
  | pure a k₁ =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (a, s) ∉ {x : β × σ | bad x.2} from hs),
      zero_le]
  | liftBind q cont k₁ _ ih =>
    obtain ⟨hle₂, hcont₂⟩ := IsCostBounded.liftBind_iff.mp hk₂
    have hbudget (b : σ → ℝ≥0∞) (δ δ' : ℝ≥0∞) (t : σ)
        (hb : b t ≤ b s + (cost₁ q : ℝ≥0∞) * δ + (cost₂ q : ℝ≥0∞) * δ') :
        b t + (k₁ : ℝ≥0∞) * δ + ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) * δ' ≤
          b s + ((k₁ + cost₁ q : ℕ) : ℝ≥0∞) * δ + (k₂ : ℝ≥0∞) * δ' := by
      refine (add_le_add (add_le_add hb le_rfl) le_rfl).trans_eq ?_
      have hk₂ : ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) + (cost₂ q : ℝ≥0∞) = (k₂ : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel hle₂
      simp only [Nat.cast_add]
      conv_rhs => rw [← hk₂]
      ring
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    set B₁ : ℝ≥0∞ := budget₁ s + ((k₁ + cost₁ q : ℕ) : ℝ≥0∞) * δ₁₁ + (k₂ : ℝ≥0∞) * δ₁₂
    set B₂ : ℝ≥0∞ := budget₂ s + ((k₁ + cost₁ q : ℕ) : ℝ≥0∞) * δ₂₁ + (k₂ : ℝ≥0∞) * δ₂₂
    set K : ℝ≥0∞ := (k₁ : ℝ≥0∞) * B₁ + ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) * B₂
    calc _ ≤ (handler q s).toOuterMeasure {x | bad x.2} + K :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.1 (hcont₂ y.1) hy).trans <| add_le_add
              (mul_le_mul_of_nonneg_left
                (hbudget budget₁ δ₁₁ δ₁₂ y.2 (hgrow₁ q s hs y hmem hy)) zero_le)
              (mul_le_mul_of_nonneg_left
                (hbudget budget₂ δ₂₁ δ₂₂ y.2 (hgrow₂ q s hs y hmem hy)) zero_le)
      _ ≤ ((cost₁ q : ℝ≥0∞) * B₁ + (cost₂ q : ℝ≥0∞) * B₂) + K :=
          add_le_add ((hstep q s hs).trans (add_le_add
            (mul_le_mul_of_nonneg_left (le_self_add.trans le_self_add) zero_le)
            (mul_le_mul_of_nonneg_left (le_self_add.trans le_self_add) zero_le))) le_rfl
      _ = ((k₁ + cost₁ q : ℕ) : ℝ≥0∞) * B₁ + (k₂ : ℝ≥0∞) * B₂ := by
          have hk₂ : ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) + (cost₂ q : ℝ≥0∞) = (k₂ : ℝ≥0∞) := by
            exact_mod_cast Nat.sub_add_cancel hle₂
          simp only [K, Nat.cast_add]
          conv_rhs => rw [← hk₂]
          ring

/-- **Two-channel accumulated bad-state probability**: let each call `q` from a good state `¬bad s`
turn bad with probability at most `cost₁ q * budget s + cost₂ q * ε`, and raise `budget` by at most
`cost₁ q * δ₁ + cost₂ q * δ₂`. Then a program with `IsCostBounded cost₁ program k₁` and
`IsCostBounded cost₂ program k₂`, started in a good state `s`, ends in a bad state with probability
at most
`k₁ * (budget s + k₁ * δ₁ + k₂ * δ₂) + k₂ * ε`. -/
theorem toOuterMeasure_bad_le_two {ι σ β : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost₁ cost₂ : ι → ℕ) (budget : σ → ℝ≥0∞) (δ₁ δ₂ ε : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤ cost₁ q * budget s + cost₂ q * ε)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      budget x.2 ≤ budget s + cost₁ q * δ₁ + cost₂ q * δ₂)
    {program : OracleComp spec β} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded cost₁ program k₁) (hk₂ : IsCostBounded cost₂ program k₂)
    {s : σ} (hs : ¬bad s) :
    ((OracleComp.interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (k₁ : ℝ≥0∞) * (budget s + (k₁ : ℝ≥0∞) * δ₁ + (k₂ : ℝ≥0∞) * δ₂) + (k₂ : ℝ≥0∞) * ε := by
  simpa only [mul_zero, add_zero] using
    toOuterMeasure_bad_le_two_budgets cost₁ cost₂ budget (fun _ => ε) δ₁ δ₂ 0 0 hstep hgrow
      (fun _ _ _ _ _ _ => by simp) hk₁ hk₂ hs

/-- **Constant per-cost bad-state probability** without a separate total query bound: if each call
`q` from a good state turns bad with probability at most `cost q * ε`, then any program with
`IsCostBounded cost program k`, started in a good state `s`, ends in a bad state with probability
at most `k * ε`. -/
theorem toOuterMeasure_bad_le_const {ι σ β : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost : ι → ℕ) (ε : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → (handler q s).toOuterMeasure {x | bad x.2} ≤ cost q * ε)
    {program : OracleComp spec β} {k : ℕ} (hk : IsCostBounded cost program k)
    {s : σ} (hs : ¬bad s) :
    ((OracleComp.interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (k : ℝ≥0∞) * ε := by
  simpa only [mul_zero, add_zero, Nat.cast_zero] using
    toOuterMeasure_bad_le_two cost (fun _ => 0) (fun _ => ε) 0 0 0
      (fun q s hs => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hstep q s hs)
      (fun _ _ _ _ _ _ => by simp) hk (IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) program)
      hs

end Cslib.OracleComp
