/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Real expectation on closed probabilistic programs

Finite branching ensures finite support even for programs with infinite output types.
Signed scores therefore admit linear expectation, the tower law and factorization on
independent coordinates without summability hypotheses on the score.
`expectReal_pi_coord` and `expectReal_pi_two_coords` evaluate single- and two-coordinate
scores on independent draws using their marginal laws.
-/

public section

namespace Cslib.ProbComp
open scoped ENNReal BigOperators

/-- The outputs of a closed computation admit a finite cover. -/
private theorem exists_support_cover {α : Type} (p : ProbComp α) :
    ∃ s : Finset α, ∀ a ∈ p.support, a ∈ s := by
  obtain ⟨s, hs⟩ := (support_finite p).exists_finset
  exact ⟨s, fun a => (hs a).mpr⟩

private theorem eval_eq_zero_off_cover {α : Type} (p : ProbComp α) {s : Finset α}
    (hs : ∀ a ∈ p.support, a ∈ s) {a : α} (ha : a ∉ s) : p.eval a = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun h => ha (hs a (support_eval p ▸ h))

/-- The expected positive score minus the expected negative score. Both expectations are
finite because a closed program has finite support. -/
noncomputable def expectReal {α : Type} (p : ProbComp α) (f : α → ℝ) : ℝ :=
  (p.expect fun a => ENNReal.ofReal (f a)).toReal -
    (p.expect fun a => ENNReal.ofReal (-f a)).toReal

private theorem expect_eq_finset_sum {α : Type} (p : ProbComp α) (s : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ s) (g : α → ℝ≥0∞) :
    p.expect g = ∑ a ∈ s, p.eval a * g a := by
  unfold expect
  exact tsum_eq_sum fun a ha => mul_eq_zero_of_left (eval_eq_zero_off_cover p hs ha) _

private theorem ofReal_sub_ofReal_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  simpa only [ENNReal.toReal_ofReal'] using max_zero_sub_max_neg_zero_eq_self r

/-- A finite cover of the support suffices to compute real expectation. -/
theorem expectReal_eq_finset_sum {α : Type} (p : ProbComp α) (s : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ s) (f : α → ℝ) :
    p.expectReal f = ∑ a ∈ s, (p.eval a).toReal * f a := by
  unfold expectReal
  rw [expect_eq_finset_sum p s hs, expect_eq_finset_sum p s hs]
  ennreal_to_real
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ofReal_sub_ofReal_neg]

/-- Real expectation is the mass-weighted sum of the signed scores. -/
theorem expectReal_eq_tsum {α : Type} (p : ProbComp α) (f : α → ℝ) :
    p.expectReal f = ∑' a, (p.eval a).toReal * f a := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  rw [expectReal_eq_finset_sum p s hs]
  exact (tsum_eq_sum fun a ha => by simp [eval_eq_zero_off_cover p hs ha]).symm

/-- Pointwise comparison of scores on the support bounds their expectations. -/
theorem expectReal_mono_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : p.expectReal f ≤ p.expectReal g := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  rw [expectReal_eq_finset_sum p s hs, expectReal_eq_finset_sum p s hs]
  exact Probability.PMF.sum_toReal_mul_mono_support_on p.eval s
    (fun a _ ha => h a (support_eval p ▸ ha))

/-- Real expectation depends on the scores at possible outputs. -/
theorem expectReal_congr_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : p.expectReal f = p.expectReal g :=
  le_antisymm (expectReal_mono_on_support fun a ha => (h a ha).le)
    (expectReal_mono_on_support fun a ha => (h a ha).ge)

/-- Real expectation distributes over pointwise subtraction. -/
theorem expectReal_sub {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a - g a) = p.expectReal f - p.expectReal g := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  simp only [expectReal_eq_finset_sum p s hs, mul_sub, Finset.sum_sub_distrib]

/-- A real scalar can be moved outside the expectation. -/
theorem expectReal_mul_left {α : Type} (p : ProbComp α) (c : ℝ) (f : α → ℝ) :
    p.expectReal (fun a => c * f a) = c * p.expectReal f := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  simp only [expectReal_eq_finset_sum p s hs, mul_left_comm _ c, Finset.mul_sum]

private theorem expect_ofReal_ne_top {α : Type} (p : ProbComp α) (f : α → ℝ) :
    p.expect (fun a => ENNReal.ofReal (f a)) ≠ ⊤ := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  rw [expect_eq_finset_sum p s hs]
  exact ENNReal.sum_ne_top.mpr (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ a) ENNReal.ofReal_ne_top)

/-- For a score finite on the support, the real and nonnegative expectations agree. -/
theorem expectReal_toReal {α : Type} (p : ProbComp α) (g : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, g a ≠ ⊤) :
    p.expectReal (fun a => (g a).toReal) = (p.expect g).toReal := by
  unfold expectReal
  have hh : p.expect (fun a => ENNReal.ofReal (g a).toReal) = p.expect g :=
    expect_congr_on_support fun a ha => ENNReal.ofReal_toReal (h a ha)
  simp only [hh, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg),
    expect_zero, ENNReal.toReal_zero, sub_zero]

/-- Average the conditional real expectations to evaluate a probabilistic bind. -/
theorem expectReal_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (f : β → ℝ) :
    (p >>= k).expectReal f = p.expectReal (fun a => (k a).expectReal f) := by
  conv_lhs => unfold expectReal
  rw [expect_bind, expect_bind]
  conv_rhs => enter [2, a]; unfold expectReal
  rw [expectReal_sub, expectReal_toReal _ _ (fun a _ => expect_ofReal_ne_top (k a) f),
    expectReal_toReal _ _ (fun a _ => expect_ofReal_ne_top (k a) (fun b => -f b))]

/-- A deterministic postprocessing map composes into the score function. -/
theorem expectReal_map {α β : Type} (p : ProbComp α) (f : α → β) (g : β → ℝ) :
    (f <$> p).expectReal g = p.expectReal (fun a => g (f a)) := by
  simp only [expectReal, expect_map]

/-- The expectation of a point mass is its score. -/
theorem expectReal_pure {α : Type} (a : α) (f : α → ℝ) :
    (pure a : ProbComp α).expectReal f = f a := by
  simp only [expectReal, expect_pure, ofReal_sub_ofReal_neg]

/-- Constant scores have the same expectation under every output law. -/
theorem expectReal_const {α : Type} (p : ProbComp α) (c : ℝ) :
    p.expectReal (fun _ => c) = c := by
  simp only [expectReal, expect_const, ofReal_sub_ofReal_neg]

/-- An indicator score that never holds on the support has zero real expectation. -/
theorem expectReal_indicator_eq_zero {α : Type} {p : ProbComp α} {P : α → Prop}
    [DecidablePred P] (h : ∀ a ∈ p.support, ¬ P a) :
    p.expectReal (fun a => if P a then 1 else 0) = 0 :=
  (expectReal_congr_on_support fun a ha => ite_eq_right (h a ha)).trans (expectReal_const p 0)

/-- A product of coordinate scores on independent draws has the product expectation. -/
theorem expectReal_pi_prod :
    ∀ {k : ℕ} {α : Fin k → Type} (programs : ∀ i, ProbComp (α i)) (score : ∀ i, α i → ℝ),
      expectReal (OracleComp.pi programs) (fun values => ∏ i, score i (values i)) =
        ∏ i, (programs i).expectReal (score i)
  | 0, _, _, _ => by simp [expectReal_pure]
  | k + 1, α, programs, score => by
    simp only [OracleComp.pi_succ, expectReal_bind, expectReal_map, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, expectReal_mul_left,
      expectReal_pi_prod (fun j => programs j.succ) (fun j => score j.succ)]
    conv_lhs => arg 2; ext a; rw [mul_comm]
    rw [expectReal_mul_left, mul_comm]

/-- A score depending on one coordinate of independent draws has its coordinate expectation. -/
theorem expectReal_pi_coord {n : ℕ} {α : Fin n → Type} (programs : ∀ i, ProbComp (α i))
    (i : Fin n) (score : α i → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => score (v i)) = (programs i).expectReal score := by
  rw [← expectReal_map]
  simp only [expectReal, expect, eval_map, eval_pi_eq_piFin, Probability.PMF.piFin_map_eval]

/-- The product of scores on two distinct independent coordinates has the product expectation. -/
theorem expectReal_pi_two_coords {n : ℕ} {α : Fin n → Type}
    (programs : ∀ i, ProbComp (α i)) {j1 j2 : Fin n} (hne : j1 ≠ j2)
    (f1 : α j1 → ℝ) (f2 : α j2 → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => f1 (v j1) * f2 (v j2)) =
      (programs j1).expectReal f1 * (programs j2).expectReal f2 := by
  let sc : ∀ i, α i → ℝ := fun i a =>
    if h1 : i = j1 then f1 (h1 ▸ a) else if h2 : i = j2 then f2 (h2 ▸ a) else 1
  have hmul (g : Fin n → ℝ) (hg : ∀ i, i ≠ j1 ∧ i ≠ j2 → g i = 1) : ∏ i, g i = g j1 * g j2 :=
    Finset.prod_eq_mul j1 j2 hne (fun i _ h => hg i h) (by simp) (by simp)
  have hprod (v : ∀ i, α i) : (∏ i, sc i (v i)) = f1 (v j1) * f2 (v j2) := by
    rw [hmul _ fun i ⟨a, b⟩ => by simp [sc, a, b]]
    simp [sc, hne.symm]
  have hterm : (∏ i, (programs i).expectReal (sc i)) =
      (programs j1).expectReal f1 * (programs j2).expectReal f2 := by
    rw [hmul _ fun i ⟨a, b⟩ => by simp [sc, a, b, expectReal_const]]
    simp [sc, hne.symm]
  simpa only [hprod, hterm] using expectReal_pi_prod programs sc

/-- Real expectation distributes over pointwise addition. -/
theorem expectReal_add {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a + g a) = p.expectReal f + p.expectReal g := by
  obtain ⟨s, hs⟩ := exists_support_cover p
  simp only [expectReal_eq_finset_sum p s hs, mul_add, Finset.sum_add_distrib]

/-- Real expectation commutes with finite sums. -/
theorem expectReal_sum {α ι : Type} (p : ProbComp α) (s : Finset ι) (f : ι → α → ℝ) :
    p.expectReal (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.expectReal (f i) := by
  obtain ⟨t, ht⟩ := exists_support_cover p
  simp only [expectReal_eq_finset_sum p t ht, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonnegative scores on the support have the same real and nonnegative expectations. -/
theorem ofReal_expectReal {α : Type} (p : ProbComp α) (f : α → ℝ)
    (hf : ∀ a ∈ p.support, 0 ≤ f a) :
    ENNReal.ofReal (p.expectReal f) = p.expect (fun a => ENNReal.ofReal (f a)) := by
  have hzero : p.expect (fun a => ENNReal.ofReal (-f a)) = 0 :=
    (expect_congr_on_support fun a ha => ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hf a ha))).trans
      (expect_zero p)
  simp only [expectReal, hzero, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (expect_ofReal_ne_top p f)]

end Cslib.ProbComp
