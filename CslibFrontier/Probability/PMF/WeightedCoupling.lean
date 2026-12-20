/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Weighted support sums and good-event coupling bounds

Shared `PMF` machinery for coupling proofs that weight good states by an extension factor `w s`
(such as `(Fintype.card α) ^ |table|` for a lazy random oracle or partial permutation table):

* `Cslib.Probability.PMF.abs_sub_le_of_good_le`: if a coupled distribution `pCoupled` has first
  marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
  `|pReal true - pIdeal true| ≤ Pr[bad]`.
* `Cslib.Probability.PMF.toOuterMeasure_good_le_of_weighted`: derive `Pr[out = b ∧ ¬bad] ≤
  (μ.bind realRun) b` for a fixed outcome `b : α` from per-state extension lower bounds and
  weighted pointwise bounds at `b`.
* `Cslib.Probability.PMF.weightedSupportSum` and combinators (`_pure`, `_univ_eq`, `_mono`,
  `_map`, `_bind_le`, `_uniformOfFintype_map_le`): algebraic composition rules for weighted support
  sums across `PMF.pure`, `PMF.map`, `PMF.bind`, and uniform distributions.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two-sided distinguishing bound from one-sided good-event dominance: if `pCoupled` has first
marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
`|(pReal true).toReal - (pIdeal true).toReal| ≤ (pCoupled.toOuterMeasure {x | bad x.2}).toReal`. -/
theorem abs_sub_le_of_good_le {σ : Type*}
    (pReal pIdeal : _root_.PMF Bool) (pCoupled : _root_.PMF (Bool × σ)) (bad : σ → Prop)
    (hmarg : pCoupled.map Prod.fst = pIdeal)
    (hdom : ∀ b : Bool, pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ pReal b) :
    |(pReal true).toReal - (pIdeal true).toReal| ≤
      (pCoupled.toOuterMeasure {x | bad x.2}).toReal := by
  have hbound (b : Bool) :
      (pIdeal b).toReal ≤ (pReal b).toReal + (pCoupled.toOuterMeasure {x | bad x.2}).toReal := by
    rw [← hmarg, map_apply_eq_toOuterMeasure]
    exact (toOuterMeasure_toReal_le_add pCoupled (s := {x | x.1 = b ∧ ¬bad x.2})
      (t := {x | bad x.2}) fun x hx => by by_cases hb : bad x.2 <;> tauto).trans
      (add_le_add (by ennreal_to_real using hdom b) le_rfl)
  exact abs_sub_le_iff.mpr <| by
    constructor <;> linarith [hbound true, hbound false,
      toReal_true_add_toReal_false pReal, toReal_true_add_toReal_false pIdeal]

open scoped Classical in
/-- One-sided good-event dominance from weighted pointwise consistency over a random object
`μ : PMF ι`: for a fixed outcome `b : α`, if every good supported `(b, s)` has extension weight
`(w s)⁻¹` against `μ`, and for every `f : ι` the weighted sum over good `f`-consistent states is at
most `realRun f b`, then `Pr[out = b ∧ ¬bad] ≤ (μ.bind realRun) b`. -/
theorem toOuterMeasure_good_le_of_weighted {α ι σ : Type*}
    (μ : _root_.PMF ι) (realRun : ι → _root_.PMF α) (pCoupled : _root_.PMF (α × σ))
    (bad : σ → Prop) (agrees : ι → σ → Prop) (w : σ → ℝ≥0∞) (b : α)
    (hext : ∀ s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hpoint : ∀ f,
      (∑' s : σ, if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) ≤ realRun f b) :
    pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ (μ.bind realRun) b := by
  rw [_root_.PMF.toOuterMeasure_apply, tsum_prod',
    tsum_eq_single b fun b' hb' => by simp [hb'], _root_.PMF.bind_apply]
  refine (tsum_le_tsum fun s => ?_).trans
    ((tsum_comm.trans (tsum_congr fun f => ENNReal.tsum_mul_left)).trans_le
      (tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hpoint f) zero_le))
  by_cases h : ¬bad s ∧ (b, s) ∈ pCoupled.support
  · have hle := mul_le_mul_of_nonneg_left (hext s h.2 h.1) (zero_le (a := pCoupled (b, s)))
    rw [mul_one, _root_.PMF.toOuterMeasure_apply, ← mul_assoc, ← ENNReal.tsum_mul_left] at hle
    refine (by simp [h.1] : Set.indicator {x | x.1 = b ∧ ¬bad x.2} pCoupled (b, s) = _).trans_le
      (hle.trans_eq (tsum_congr fun f => by by_cases hf : agrees f s <;> simp [h.1, hf, mul_comm]))
  · by_cases hs : bad s
    · simp [hs]
    · simp [hs, (_root_.PMF.apply_eq_zero_iff _ _).mpr fun hsupp => h ⟨hs, hsupp⟩]

open scoped Classical in
/-- Sum of `p a * w a` over outcomes `a` satisfying `Q a`. -/
@[expose] noncomputable def weightedSupportSum {α : Type*} (p : _root_.PMF α) (Q : α → Prop)
    (w : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : α, p a * (if Q a then w a else 0)

open scoped Classical in
/-- Weighted support sum under a point mass evaluates `w a` when `Q a` holds and `0` otherwise. -/
@[simp]
theorem weightedSupportSum_pure {α : Type*} (a : α) (Q : α → Prop) (w : α → ℝ≥0∞) :
    weightedSupportSum (_root_.PMF.pure a) Q w = if Q a then w a else 0 :=
  tsum_pure_mul a (fun x => if Q x then w x else 0)

/-- Weighted support sum with the trivial predicate is the full weighted sum `∑' a, p a * w a`. -/
theorem weightedSupportSum_univ_eq {α : Type*} (p : _root_.PMF α) (w : α → ℝ≥0∞) :
    weightedSupportSum p (fun _ => True) w = ∑' a : α, p a * w a := by
  simp [weightedSupportSum]

/-- Monotonicity of `weightedSupportSum` under support-restricted predicate and weight bounds. -/
theorem weightedSupportSum_mono {α : Type*} {p : _root_.PMF α} {Q₁ Q₂ : α → Prop}
    {w₁ w₂ : α → ℝ≥0∞}
    (hQ : ∀ a ∈ p.support, Q₁ a → Q₂ a)
    (hw : ∀ a ∈ p.support, Q₁ a → w₁ a ≤ w₂ a) :
    weightedSupportSum p Q₁ w₁ ≤ weightedSupportSum p Q₂ w₂ := by
  classical
  exact tsum_mul_mono_support p fun a ha => by split_ifs <;> grind [zero_le]

/-- Push a `weightedSupportSum` back along `PMF.map f`. -/
theorem weightedSupportSum_map {α β : Type*} (p : _root_.PMF α) (f : α → β)
    (Q : β → Prop) (w : β → ℝ≥0∞) :
    weightedSupportSum (p.map f) Q w =
      weightedSupportSum p (fun a => Q (f a)) (fun a => w (f a)) := by
  classical exact tsum_map_mul p f (fun b => if Q b then w b else 0)

/-- Pull a `weightedSupportSum` across `p.bind k` via backwards predicate propagation
`hback : a ∈ p.support → b ∈ (k a).support → Q b → P a` and per-branch bound `hg`. -/
theorem weightedSupportSum_bind_le {α β : Type*} (p : _root_.PMF α) (k : α → _root_.PMF β)
    (P : α → Prop) (Q : β → Prop) (w : β → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hback : ∀ a ∈ p.support, ∀ b ∈ (k a).support, Q b → P a)
    (hg : ∀ a ∈ p.support, P a → weightedSupportSum (k a) Q w ≤ g a) :
    weightedSupportSum (p.bind k) Q w ≤ weightedSupportSum p P g := by
  classical
  rw [weightedSupportSum, weightedSupportSum, tsum_bind_mul]
  refine tsum_mul_mono_support p fun a ha => ?_
  split_ifs with hpa
  · exact hg a ha hpa
  · exact (tsum_mul_eq_const_of_support (k a) fun b hb =>
      ite_eq_right fun hqb => hpa (hback a ha b hb hqb)).le

/-- Single-branch weighted sum over `(PMF.uniformOfFintype α).map F` when only `v₀` can land in
`Q`, bounded by `R * (Fintype.card α : ℝ≥0∞)` -> `R`. -/
theorem weightedSupportSum_uniformOfFintype_map_le {α β : Type*} [Fintype α] [Nonempty α]
    (F : α → β) (Q : β → Prop) (w : β → ℝ≥0∞) (v₀ : α) (R : ℝ≥0∞)
    (honly : ∀ v, v ≠ v₀ → ¬Q (F v))
    (hgood : Q (F v₀) → w (F v₀) ≤ R * (Fintype.card α : ℝ≥0∞)) :
    weightedSupportSum ((uniformOfFintype α).map F) Q w ≤ R := by
  classical
  rw [weightedSupportSum_map, weightedSupportSum,
    tsum_eq_single v₀ fun v hv => by simp [honly v hv], uniformOfFintype_apply]
  split_ifs with hv
  · exact (mul_le_mul_of_nonneg_left (hgood hv) zero_le).trans_eq <| by
      rw [mul_left_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  · simp

end Cslib.Probability.PMF
