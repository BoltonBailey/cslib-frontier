/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.ToReal

/-!
# Average conditional min-entropy

This module defines the average conditional min-entropy `H̃_∞(X | Y)` of a discrete joint
distribution `joint : PMF (α × β)` (the second component given the first, matching the
`(Side × Input)` convention of `Cslib.Probability.PMF.conditionalSnd` and
`Cslib.Probability.PMF.conditionalEntropy`):

  `averageMinEntropy joint = -log₂ (∑' a : α, ⨆ b : β, (joint (a, b)).toReal)`.

This matches [DodisOstrovskyReyzinSmith2008], Section 2.4 (unnumbered inline definition, pp. 9-10
of `arXiv:cs/0602007v4`), and [FullerMengReyzin2020], Section 2. No finiteness assumption is
required on either `α` or `β` except in the finite-side-information chain rule
(`minEntropy_sub_logb_card_le_averageMinEntropy`).

## Main definitions

* `Cslib.Probability.PMF.averageMinEntropy`: average conditional min-entropy `H̃_∞(X | Y)` of the
  second component given the first.

## Main results

* `Cslib.Probability.PMF.iSup_toReal_eq_rpow_neg_minEntropy`: the maximum outcome probability of a
  `PMF` equals `2 ^ (-minEntropy p)`.
* `Cslib.Probability.PMF.le_averageMinEntropy_iff`: `k ≤ averageMinEntropy joint` iff the optimal
  guessing probability `∑' a, ⨆ b, (joint (a, b)).toReal` is at most `2 ^ (-k)`.
* `Cslib.Probability.PMF.averageMinEntropy_eq_neg_logb_conditional`: equivalence to the textbook
  formula `-log₂ (∑' a, Pr[Y = a] · 2 ^ (-H_∞(X | Y = a)))`.
* `Cslib.Probability.PMF.averageMinEntropy_map_const`,
  `Cslib.Probability.PMF.averageMinEntropy_map_diag`,
  `Cslib.Probability.PMF.averageMinEntropy_map_fst_of_injective`: constant, identity, and
  injectively relabeled side information.
* `Cslib.Probability.PMF.minEntropy_sub_logb_card_le_averageMinEntropy`: finite-side-information
  chain rule `H_∞(X) - log₂ |Y| ≤ H̃_∞(X | Y)` ([DodisOstrovskyReyzinSmith2008], Lemma 2.2(b)).
* `Cslib.Probability.PMF.tsum_mul_ofReal_sqrt_collisionProbability_conditionalSnd_le`:
  Cauchy-Schwarz bound `∑' a, Pr[Y = a] · √CP(X | Y = a) ≤ √(2 ^ (-H̃_∞(X | Y)))` over arbitrary
  (possibly infinite) side information.

## References

* [Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys
  from Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008], Section 2.4 (unnumbered
  inline definition and Lemma 2.2(b), pp. 9-10 of `arXiv:cs/0602007v4`).
* [B. Fuller, X. Meng, and L. Reyzin, *Computational Fuzzy Extractors*][FullerMengReyzin2020],
  Section 2.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β γ : Type*}

/-- The maximum outcome probability of `p` equals `2 ^ (-minEntropy p)`. -/
theorem iSup_toReal_eq_rpow_neg_minEntropy (p : PMF α) :
    (⨆ a : α, (p a).toReal) = 2 ^ (-minEntropy p) := by
  have : Nonempty α := ⟨p.support_nonempty.choose⟩
  have hbdd : BddAbove (Set.range fun a : α => (p a).toReal) :=
    ⟨1, by rintro _ ⟨a, rfl⟩; exact toReal_apply_le_one p a⟩
  apply le_antisymm
  · exact ciSup_le fun a => toReal_apply_le_rpow_neg_minEntropy p a
  · obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    have hMpos : 0 < ⨆ a : α, (p a).toReal :=
      lt_of_lt_of_le (ENNReal.toReal_pos ha₀ (PMF.apply_ne_top _ _)) (le_ciSup hbdd a₀)
    have hlog : -Real.logb 2 (⨆ a : α, (p a).toReal) ≤ minEntropy p := by
      rw [le_minEntropy_iff]
      intro a
      rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hMpos]
      exact le_ciSup hbdd a
    calc (2 : ℝ) ^ (-minEntropy p)
        ≤ 2 ^ (-(-Real.logb 2 (⨆ a : α, (p a).toReal))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hlog)
      _ = ⨆ a : α, (p a).toReal := by
          rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hMpos]

/-- Average conditional min-entropy `H̃_∞(X | Y)` of the second component given the first in a
discrete joint distribution `joint : PMF (α × β)` ([DodisOstrovskyReyzinSmith2008], Section 2.4;
[FullerMengReyzin2020], Section 2): `-log₂ (∑' a, ⨆ b, (joint (a, b)).toReal)`, matching the
`(Side × Input)` coordinate convention of `conditionalSnd` and `conditionalEntropy` and agreeing
with `-log₂ (∑' a, Pr[Y = a] · 2 ^ (-H_∞(X | Y = a)))`
(`averageMinEntropy_eq_neg_logb_conditional`). -/
@[expose] noncomputable def averageMinEntropy (joint : PMF (α × β)) : ℝ :=
  -Real.logb 2 (∑' a : α, ⨆ b : β, (joint (a, b)).toReal)

private theorem bddAbove_apply_toReal (joint : PMF (α × β)) (a : α) :
    BddAbove (Set.range fun b : β => (joint (a, b)).toReal) :=
  ⟨1, by rintro _ ⟨b, rfl⟩; exact toReal_apply_le_one joint (a, b)⟩

private theorem iSup_apply_toReal_le_fst (joint : PMF (α × β)) (a : α) :
    (⨆ b : β, (joint (a, b)).toReal) ≤ ((joint.map Prod.fst) a).toReal := by
  have : Nonempty β := ⟨joint.support_nonempty.choose.2⟩
  exact ciSup_le fun b =>
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (apply_le_map_fst joint a b)

private theorem summable_iSup_apply_toReal (joint : PMF (α × β)) :
    Summable fun a : α => ⨆ b : β, (joint (a, b)).toReal :=
  (summable_toReal (joint.map Prod.fst)).of_nonneg_of_le
    (fun _ => Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg)
    (iSup_apply_toReal_le_fst joint)

private theorem tsum_iSup_apply_toReal_pos (joint : PMF (α × β)) :
    0 < ∑' a : α, ⨆ b : β, (joint (a, b)).toReal := by
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := joint.support_nonempty
  have hpos : 0 < (joint (a₀, b₀)).toReal := ENNReal.toReal_pos h₀ (PMF.apply_ne_top _ _)
  have hle₁ : (joint (a₀, b₀)).toReal ≤ ⨆ b : β, (joint (a₀, b)).toReal :=
    le_ciSup (bddAbove_apply_toReal joint a₀) b₀
  have hle₂ : (⨆ b : β, (joint (a₀, b)).toReal) ≤ ∑' a : α, ⨆ b : β, (joint (a, b)).toReal :=
    (summable_iSup_apply_toReal joint).le_tsum a₀ fun _ _ =>
      Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  exact lt_of_lt_of_le hpos (hle₁.trans hle₂)

private theorem iSup_apply_toReal_eq_conditional (joint : PMF (α × β)) (a : α) :
    (⨆ b : β, (joint (a, b)).toReal) =
      ((joint.map Prod.fst) a).toReal * 2 ^ (-minEntropy (conditionalSnd joint a)) := by
  have : Nonempty β := ⟨joint.support_nonempty.choose.2⟩
  rw [← iSup_toReal_eq_rpow_neg_minEntropy, Real.mul_iSup_of_nonneg ENNReal.toReal_nonneg]
  exact iSup_congr fun b => by rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- Average conditional min-entropy is at least `k` iff the optimal guessing probability
`∑' a, ⨆ b, (joint (a, b)).toReal` is at most `2 ^ (-k)`. -/
theorem le_averageMinEntropy_iff (joint : PMF (α × β)) {k : ℝ} :
    k ≤ averageMinEntropy joint ↔ (∑' a : α, ⨆ b : β, (joint (a, b)).toReal) ≤ 2 ^ (-k) := by
  rw [averageMinEntropy, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (tsum_iSup_apply_toReal_pos joint)]

/-- Textbook conditional-min-entropy formula: `averageMinEntropy joint` equals
`-log₂ (∑' a, Pr[Y = a] · 2 ^ (-H_∞(X | Y = a)))`. -/
theorem averageMinEntropy_eq_neg_logb_conditional (joint : PMF (α × β)) :
    averageMinEntropy joint =
      -Real.logb 2 (∑' a : α, ((joint.map Prod.fst) a).toReal *
        2 ^ (-minEntropy (conditionalSnd joint a))) := by
  rw [averageMinEntropy]
  congr 2
  exact tsum_congr (iSup_apply_toReal_eq_conditional joint)

/-- Constant side information preserves min-entropy: `H̃_∞(X | a) = H_∞(X)`. -/
@[simp] theorem averageMinEntropy_map_const (p : PMF β) (a : α) :
    averageMinEntropy (p.map (a, ·)) = minEntropy p := by
  classical
  have happly (x : α) (b : β) :
      ((p.map (a, ·)) (x, b)).toReal = if x = a then (p b).toReal else 0 := by
    have henn : (p.map (a, ·)) (x, b) = if x = a then p b else 0 := by
      rw [PMF.map_apply]
      by_cases hx : x = a
      · subst hx
        rw [ite_eq_left rfl, tsum_eq_single b]
        · simp only [↓reduceIte]
        · intro b' hb'
          simp only [Prod.mk.injEq, hb'.symm, and_false, ↓reduceIte]
      · rw [ite_eq_right hx]
        exact tsum_eq_zero_iff.mpr fun b' => by
          simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte]
    rw [henn]
    split_ifs <;> simp
  have htsum : (∑' x : α, ⨆ b : β, ((p.map (a, ·)) (x, b)).toReal) = ⨆ b : β, (p b).toReal := by
    have hcongr (x : α) : (⨆ b : β, ((p.map (a, ·)) (x, b)).toReal) =
        if x = a then ⨆ b : β, (p b).toReal else 0 := by
      simp_rw [happly]
      by_cases hx : x = a <;> simp [hx]
    simp_rw [hcongr]
    exact tsum_ite_eq a _
  rw [averageMinEntropy, htsum, iSup_toReal_eq_rpow_neg_minEntropy,
    Real.logb_rpow two_pos (by norm_num), neg_neg]

/-- Revealing the source completely leaves zero average conditional min-entropy:
`H̃_∞(X | X) = 0`. -/
@[simp] theorem averageMinEntropy_map_diag (p : PMF α) :
    averageMinEntropy (p.map fun a => (a, a)) = 0 := by
  classical
  have happly (x y : α) :
      ((p.map fun a => (a, a)) (x, y)).toReal = if y = x then (p x).toReal else 0 := by
    have henn : (p.map fun a => (a, a)) (x, y) = if y = x then p x else 0 := by
      rw [PMF.map_apply]
      by_cases hxy : y = x
      · subst hxy
        rw [ite_eq_left rfl, tsum_eq_single y]
        · simp only [↓reduceIte]
        · intro a ha
          simp only [Prod.mk.injEq, ha.symm, and_self, ↓reduceIte]
      · rw [ite_eq_right hxy]
        exact tsum_eq_zero_iff.mpr fun a => by
          have hne : (x, y) ≠ (a, a) := fun h => hxy (by
            simp only [Prod.mk.injEq] at h
            exact h.2.trans h.1.symm)
          simp only [hne, ↓reduceIte]
    rw [henn]
    split_ifs <;> simp
  have hsup (x : α) : (⨆ y : α, ((p.map fun a => (a, a)) (x, y)).toReal) = (p x).toReal := by
    simp_rw [happly]
    have : Nonempty α := ⟨x⟩
    apply le_antisymm
    · exact ciSup_le fun y => by by_cases hy : y = x <;> simp [hy, ENNReal.toReal_nonneg]
    · have hbdd : BddAbove (Set.range fun y : α => if y = x then (p x).toReal else 0) :=
        ⟨(p x).toReal, by
          rintro _ ⟨y, rfl⟩
          by_cases hy : y = x <;> simp [hy, ENNReal.toReal_nonneg]⟩
      simpa only [↓reduceIte] using le_ciSup hbdd x
  rw [averageMinEntropy]
  simp_rw [hsup]
  rw [tsum_toReal, Real.logb_one, neg_zero]

/-- Injectively relabeling the side-information coordinate preserves average conditional
min-entropy. -/
theorem averageMinEntropy_map_fst_of_injective (joint : PMF (α × β)) {g : α → γ}
    (hg : Function.Injective g) :
    averageMinEntropy (joint.map fun p => (g p.1, p.2)) = averageMinEntropy joint := by
  classical
  have happly_img (a : α) (b : β) :
      (joint.map fun p => (g p.1, p.2)) (g a, b) = joint (a, b) := by
    rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp only [↓reduceIte]
    · intro p hp
      have hne : (g a, b) ≠ (g p.1, p.2) := fun h => hp (by
        rcases p with ⟨a', b'⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (hg h.1).symm h.2.symm)
      simp only [hne, ↓reduceIte]
  have happly_out (c : γ) (hc : c ∉ Set.range g) (b : β) :
      (joint.map fun p => (g p.1, p.2)) (c, b) = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun p => ?_
    have hne : (c, b) ≠ (g p.1, p.2) := fun h => hc ⟨p.1, (Prod.mk.inj h).1.symm⟩
    simp only [hne, ↓reduceIte]
  rw [averageMinEntropy, averageMinEntropy]
  congr 2
  refine (hg.tsum_eq
      (f := fun c => ⨆ b : β, ((joint.map fun p => (g p.1, p.2)) (c, b)).toReal) ?_).symm.trans ?_
  · intro c hc
    by_contra hc'
    have : Nonempty β := ⟨joint.support_nonempty.choose.2⟩
    exact hc (by simp [happly_out c hc'])
  · exact tsum_congr fun a => iSup_congr fun b => by rw [happly_img a b]

/-- **Finite-side-information chain rule** ([DodisOstrovskyReyzinSmith2008], Lemma 2.2(b)):
revealing an observation in a finite type `α` reduces min-entropy by at most `log₂ |α|`, so
`H_∞(X) - log₂ |α| ≤ H̃_∞(X | Y)`. -/
theorem minEntropy_sub_logb_card_le_averageMinEntropy [Fintype α] (joint : PMF (α × β)) :
    minEntropy (joint.map Prod.snd) - Real.logb 2 (Fintype.card α) ≤
      averageMinEntropy joint := by
  have : Nonempty α := ⟨joint.support_nonempty.choose.1⟩
  have : Nonempty β := ⟨joint.support_nonempty.choose.2⟩
  have hα_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [le_averageMinEntropy_iff, tsum_fintype]
  calc ∑ a : α, ⨆ b : β, (joint (a, b)).toReal
      ≤ ∑ _a : α, (2 : ℝ) ^ (-minEntropy (joint.map Prod.snd)) :=
        Finset.sum_le_sum fun a _ => ciSup_le fun b =>
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply joint Prod.snd (a, b))).trans
            (toReal_apply_le_rpow_neg_minEntropy (joint.map Prod.snd) b)
    _ = (Fintype.card α : ℝ) * 2 ^ (-minEntropy (joint.map Prod.snd)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 ^ (-(minEntropy (joint.map Prod.snd) - Real.logb 2 (Fintype.card α))) := by
        rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos,
          Real.rpow_logb two_pos (by norm_num) hα_pos]

/-- **Cauchy-Schwarz bound for average conditional collision probability.** For any discrete joint
distribution `joint : PMF (α × β)` (without finiteness on `α` or `β`), the observation-weighted
expectation of `√CP(X | Y = a)` in `ℝ≥0∞` is at most `√(2 ^ (-averageMinEntropy joint))`. -/
theorem tsum_mul_ofReal_sqrt_collisionProbability_conditionalSnd_le (joint : PMF (α × β)) :
    (∑' a : α, (joint.map Prod.fst) a *
      ENNReal.ofReal (Real.sqrt (collisionProbability (conditionalSnd joint a)))) ≤
      ENNReal.ofReal (Real.sqrt (2 ^ (-averageMinEntropy joint))) := by
  let side := joint.map Prod.fst
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hF : ∑ a ∈ F, side a *
      ENNReal.ofReal (Real.sqrt (collisionProbability (conditionalSnd joint a))) =
      ENNReal.ofReal (∑ a ∈ F, (side a).toReal *
        Real.sqrt (collisionProbability (conditionalSnd joint a))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (side.apply_ne_top a)]
  rw [hF]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun a => Real.sqrt (side a).toReal)
    (fun a => Real.sqrt ((side a).toReal * collisionProbability (conditionalSnd joint a)))
  have hprod : ∑ a ∈ F, Real.sqrt (side a).toReal *
      Real.sqrt ((side a).toReal * collisionProbability (conditionalSnd joint a)) =
      ∑ a ∈ F, (side a).toReal * Real.sqrt (collisionProbability (conditionalSnd joint a)) :=
    Finset.sum_congr rfl fun a _ => by
      rw [Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_assoc,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h1 : ∑ a ∈ F, Real.sqrt (side a).toReal ^ 2 ≤ 1 := by
    calc ∑ a ∈ F, Real.sqrt (side a).toReal ^ 2
        = ∑ a ∈ F, (side a).toReal :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt ENNReal.toReal_nonneg
      _ ≤ ∑' a, (side a).toReal :=
          (summable_toReal side).sum_le_tsum F fun _ _ => ENNReal.toReal_nonneg
      _ = 1 := tsum_toReal side
  have h2 : ∑ a ∈ F, Real.sqrt ((side a).toReal *
      collisionProbability (conditionalSnd joint a)) ^ 2 ≤ 2 ^ (-averageMinEntropy joint) := by
    calc ∑ a ∈ F, Real.sqrt ((side a).toReal *
            collisionProbability (conditionalSnd joint a)) ^ 2
        = ∑ a ∈ F, (side a).toReal * collisionProbability (conditionalSnd joint a) :=
          Finset.sum_congr rfl fun a _ =>
            Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (collisionProbability_nonneg _))
      _ ≤ ∑ a ∈ F, (side a).toReal * 2 ^ (-minEntropy (conditionalSnd joint a)) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (collisionProbability_le_rpow_neg_minEntropy _)
              ENNReal.toReal_nonneg
      _ = ∑ a ∈ F, ⨆ b : β, (joint (a, b)).toReal :=
          Finset.sum_congr rfl fun a _ => (iSup_apply_toReal_eq_conditional joint a).symm
      _ ≤ ∑' a : α, ⨆ b : β, (joint (a, b)).toReal :=
          (summable_iSup_apply_toReal joint).sum_le_tsum F fun _ _ =>
            Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 2 ^ (-averageMinEntropy joint) := by
          rw [averageMinEntropy, neg_neg,
            Real.rpow_logb two_pos (by norm_num) (tsum_iSup_apply_toReal_pos joint)]
  rw [hprod] at hcs
  calc (∑ a ∈ F, (side a).toReal * Real.sqrt (collisionProbability (conditionalSnd joint a))) ^ 2
      ≤ (∑ a ∈ F, Real.sqrt (side a).toReal ^ 2) *
          ∑ a ∈ F, Real.sqrt ((side a).toReal *
            collisionProbability (conditionalSnd joint a)) ^ 2 := hcs
    _ ≤ 1 * 2 ^ (-averageMinEntropy joint) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = 2 ^ (-averageMinEntropy joint) := one_mul _

end Cslib.Probability.PMF
