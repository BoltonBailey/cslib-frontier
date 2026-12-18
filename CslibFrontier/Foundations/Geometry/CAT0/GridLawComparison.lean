/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawProfile

/-!
# Bounded profiles that violate an energy comparison

A coordinate profile records the distances obtained by varying one letter in a random grid.
A positive gap between its mean variance and a multiple of its mean energy forces a positive
mean indicator of bounded profiles with a similar gap, provided the large distances contribute
little to the variance. We bound this contribution by a moment of order at least two.

An empty active set or an empty background space contributes zero to each profile average.

## Main results

* `profE_badProf_ge` bounds the mean indicator of `BadProf` from below in terms of the mean
  variance, weighted energy and moment of order `q ≥ 2`.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.3.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

private theorem profE_mono (L : GridLaw M ι A) {Φ Ψ : (A → A → ℝ) → ℝ}
    (h : ∀ d : A → A → ℝ, (∀ a b, 0 ≤ d a b) → Φ d ≤ Ψ d) : L.profE Φ ≤ L.profE Ψ :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
      h _ fun _ _ => dist_nonneg) (L.p_nonneg ω)

private theorem profE_add (L : GridLaw M ι A) (Φ Ψ : (A → A → ℝ) → ℝ) :
    L.profE (fun d => Φ d + Ψ d) = L.profE Φ + L.profE Ψ := by
  simp only [profE, E, expect_add_distrib, mul_add, sum_add_distrib]

private theorem profE_mul (L : GridLaw M ι A) (a : ℝ) (Φ : (A → A → ℝ) → ℝ) :
    L.profE (fun d => a * Φ d) = a * L.profE Φ := by
  simp only [profE, E, ← Finset.mul_expect, Finset.mul_sum, mul_left_comm (L.p _) a]

/-- The pair variance of a profile. -/
@[expose] noncomputable def profVar (d : A → A → ℝ) : ℝ := 𝔼 a, 𝔼 b, d a b ^ 2

/-- The energy of a profile with weights `w`. -/
@[expose] noncomputable def profEnergy (w : A → A → ℝ) (d : A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, w a b * d a b ^ 2

/-- The moment of order `q` of a profile. -/
@[expose] noncomputable def profMoment (q : ℝ) (d : A → A → ℝ) : ℝ := ∑ a, ∑ b, d a b ^ q

/-- The profiles bounded by `R` whose variance exceeds `C₀` times the energy by at least `κ`. -/
@[expose] def BadProf (w : A → A → ℝ) (C₀ κ R : ℝ) (d : A → A → ℝ) : Prop :=
  C₀ * profEnergy w d + κ ≤ profVar d ∧ ∀ a b, d a b ≤ R

/-- Nonnegative weights give nonnegative energy on every real table. -/
theorem profEnergy_nonneg {w : A → A → ℝ} (hw : ∀ a b, 0 ≤ w a b) (d : A → A → ℝ) :
    0 ≤ profEnergy w d :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hw a b) (sq_nonneg _)

private theorem continuous_profVar : Continuous (profVar : (A → A → ℝ) → ℝ) := by
  unfold profVar
  simp only [Finset.expect_eq_sum_div_card]
  fun_prop

private theorem continuous_profEnergy (w : A → A → ℝ) : Continuous (profEnergy w) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (((continuous_apply b).comp (continuous_apply a)).pow 2)

/-- The set of bounded profiles violating the comparison is closed. -/
theorem isClosed_badProf (w : A → A → ℝ) (C₀ κ R : ℝ) :
    IsClosed {d : A → A → ℝ | (∀ a b, 0 ≤ d a b) ∧ BadProf w C₀ κ R d} := by
  simp only [BadProf, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le continuous_const ((continuous_apply b).comp (continuous_apply a))
  · exact isClosed_le ((continuous_const.mul (continuous_profEnergy w)).add continuous_const)
      continuous_profVar
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le ((continuous_apply b).comp (continuous_apply a)) continuous_const

omit [Fintype ι] [DecidableEq ι] in
/-- The pointwise comparison behind the lower bound for bad profiles. -/
private theorem profVar_sub_le (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ κ R q : ℝ} (hC₀ : 0 ≤ C₀)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hq : 2 ≤ q) [DecidablePred (BadProf w C₀ κ R)] (d : A → A → ℝ)
    (hd : ∀ a b, 0 ≤ d a b) :
    profVar d - C₀ * profEnergy w d ≤
      κ + R ^ 2 * (if BadProf w C₀ κ R d then 1 else 0) + profMoment q d / R ^ (q - 2) := by
  have hE := profEnergy_nonneg hw d
  have hMo : 0 ≤ profMoment q d / R ^ (q - 2) := div_nonneg
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (hd a b) _)
    (Real.rpow_nonneg hR.le _)
  rcases isEmpty_or_nonempty A with hA | hA
  · simp only [profVar, Finset.univ_eq_empty, expect_empty, profEnergy, sum_of_isEmpty,
      mul_zero, sub_zero]
    have : 0 ≤ R ^ 2 * (if BadProf w C₀ κ R d then (1 : ℝ) else 0) :=
      mul_nonneg (sq_nonneg _) (ite_nonneg zero_le_one le_rfl)
    exact add_nonneg (add_nonneg hκ this) hMo
  -- the largest entry
  obtain ⟨p₁, -, hp₁⟩ := Finset.exists_max_image (univ : Finset (A × A)) (fun p => d p.1 p.2)
    Finset.univ_nonempty
  have hVle : profVar d ≤ d p₁.1 p₁.2 ^ 2 := by
    unfold profVar
    calc 𝔼 a, 𝔼 b, d a b ^ 2 ≤ 𝔼 a : A, 𝔼 b : A, d p₁.1 p₁.2 ^ 2 :=
          Finset.expect_le_expect fun a _ => Finset.expect_le_expect fun b _ =>
            pow_le_pow_left₀ (hd a b) (hp₁ (a, b) (Finset.mem_univ _)) 2
      _ = _ := by rw [Finset.expect_const Finset.univ_nonempty,
          Finset.expect_const Finset.univ_nonempty]
  split_ifs with hK
  · -- a bad profile: its variance is at most `R²`
    have : d p₁.1 p₁.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hd _ _) (hK.2 _ _) 2
    nlinarith
  · unfold BadProf at hK
    push Not at hK
    by_cases hv : C₀ * profEnergy w d + κ ≤ profVar d
    · obtain ⟨a₀, b₀, hab⟩ := hK hv
      have hbig : R < d p₁.1 p₁.2 := hab.trans_le (hp₁ (a₀, b₀) (Finset.mem_univ _))
      have hd₁ : 0 < d p₁.1 p₁.2 := hR.trans hbig
      -- `d₁² ≤ d₁^q / R^(q-2)`
      have h1 : d p₁.1 p₁.2 ^ 2 * R ^ (q - 2) ≤ d p₁.1 p₁.2 ^ q := by
        have hsplit : d p₁.1 p₁.2 ^ q = d p₁.1 p₁.2 ^ (2 : ℝ) * d p₁.1 p₁.2 ^ (q - 2) := by
          rw [← Real.rpow_add hd₁]; ring_nf
        rw [hsplit, Real.rpow_two]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR.le hbig.le (by linarith)) (sq_nonneg _)
      have h2 : d p₁.1 p₁.2 ^ q ≤ profMoment q d := by
        unfold profMoment
        calc d p₁.1 p₁.2 ^ q ≤ ∑ b, d p₁.1 b ^ q :=
              Finset.single_le_sum (f := fun b => d p₁.1 b ^ q)
                (fun b _ => Real.rpow_nonneg (hd _ _) _) (Finset.mem_univ _)
          _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, d a b ^ q)
                (fun a _ => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (hd _ _) _)
                (Finset.mem_univ _)
      have hRq : 0 < R ^ (q - 2) := Real.rpow_pos_of_pos hR _
      have h3 : d p₁.1 p₁.2 ^ 2 ≤ profMoment q d / R ^ (q - 2) := by
        rw [le_div_iff₀ hRq]; linarith
      nlinarith
    · push Not at hv
      nlinarith

/-- **Bad profiles are frequent** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: if the
mean profile variance is `V₁`, the mean energy `E₀` and the mean `q`-moment `Mq`, then
`V₁ - C₀ E₀ - κ - Mq / R^{q-2} ≤ R² · profE(1_bad)`. -/
theorem profE_badProf_ge (L : GridLaw M ι A)
    (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ κ R q : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hR : 0 < R) (hq : 2 ≤ q) [DecidablePred (BadProf w C₀ κ R)] :
    L.profE profVar - C₀ * L.profE (profEnergy w) - κ - L.profE (profMoment q) / R ^ (q - 2) ≤
      R ^ 2 * L.profE (fun d => if BadProf w C₀ κ R d then 1 else 0) := by
  have h := L.profE_mono (Φ := fun d => profVar d - C₀ * profEnergy w d)
    (Ψ := fun d => (R ^ 2) * (if BadProf w C₀ κ R d then 1 else 0) +
      (1 / R ^ (q - 2)) * profMoment q d + κ) fun d hd => by
    have := profVar_sub_le w hw hC₀ hκ hR hq d hd
    simpa only [one_div, div_eq_inv_mul, mul_one, add_comm κ, add_assoc] using this
  have hc : L.profE (fun _ => κ) ≤ κ := by
    calc _ ≤ ∑ ω, L.p ω * κ := by
           refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
           by_cases hi : (L.act ω).Nonempty
           · refine expect_le hi fun _ _ => ?_
             rcases isEmpty_or_nonempty (ι → A) with hA | hA
             · simpa only [Finset.univ_eq_empty, expect_empty] using hκ
             · exact (expect_const univ_nonempty κ).le
           · simpa [not_nonempty_iff_eq_empty.mp hi] using hκ
      _ = κ := by rw [← sum_mul, L.p_sum, one_mul]
  simp only [sub_eq_add_neg, ← neg_mul, profE_add, profE_mul] at h
  rw [← sub_eq_add_neg q, one_div, ← div_eq_inv_mul] at h
  linarith

end Cslib.CAT0.GridLaw
