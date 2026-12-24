/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.L2Uniformity

/-!
# Collision probability

The collision probability of a discrete distribution is the probability that two independent
samples agree, equivalently the sum of the squared masses. This quantity lets extraction bounds
avoid logarithms: a pointwise mass bound also bounds collision probability. The ambient type
may be infinite, including the type of binary words used by the computational definitions.

The distance-to-uniform estimate is the Cauchy–Schwarz step in the leftover hash lemma.

## Main definitions

* `Cslib.Probability.PMF.collisionProbability`: sum of squared probability masses.

## Main results

* `Cslib.Probability.PMF.collisionProbability_eq_probability`: independent-sample experiment.
* `Cslib.Probability.PMF.collisionProbability_prod`,
  `Cslib.Probability.PMF.collisionProbability_piFin`: multiplicativity over independent pairs and
  `Fin`-indexed independent product families.
* `Cslib.Probability.PMF.collisionProbability_le_of_mass_le`: pointwise mass upper bounds.
* `Cslib.Probability.PMF.exists_le_toReal_of_le_collisionProbability`: a heavy point from a lower
  bound on the collision probability.
* `Cslib.Probability.PMF.collisionProbability_pos`, `collisionProbability_le_one`,
  `toReal_le_sqrt_of_collisionProbability_le`: elementary bounds.
* `Cslib.Probability.PMF.collisionProbability_sq_le_sum_pow_three`: Jensen, `‖p‖₂⁴ ≤ ‖p‖₃³`.
* `Cslib.Probability.PMF.four_mul_dist_sq_le_card_mul_sum_sq`: Cauchy–Schwarz between
  statistical distance and `ℓ₂` distance.
* `Cslib.Probability.PMF.dist_uniform_le`: distance to uniform from excess collisions.
* `Cslib.Probability.PMF.collisionProbability_eq_one_iff`,
  `Cslib.Probability.PMF.collisionProbability_eq_inv_card_iff`: the bounds `1` and `1/n` are
  reached exactly by point masses and by the uniform distribution, as Bauer states for the
  expected Kappa of two texts from one source [Bauer, §16.1.3, p. 304][Bauer2002].

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 3.3, proof of Lemma 1, equation (2).
* [F. L. Bauer, *Decrypted Secrets*][Bauer2002]

Adapted from Probability/Collision.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the upstream statistical-distance metric.
-/

@[expose] public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- The probability that two independent samples from a discrete distribution agree. -/
noncomputable def collisionProbability (p : PMF α) : ℝ := ∑' a, (p a).toReal ^ 2

/-- For a finite ambient type, collision probability is a finite sum. -/
theorem collisionProbability_eq_sum [Fintype α] (p : PMF α) :
    collisionProbability p = ∑ a, (p a).toReal ^ 2 := tsum_fintype _

/-- The collision probability is nonnegative. -/
theorem collisionProbability_nonneg (p : PMF α) : 0 ≤ collisionProbability p :=
  tsum_nonneg (fun _ => sq_nonneg _)

/-- The squared probability masses of a `PMF` are summable. -/
theorem summable_collision (p : PMF α) : Summable (fun a => (p a).toReal ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (summable_toReal p)
  intro a
  nlinarith [ENNReal.toReal_nonneg (a := p a), toReal_apply_le_one p a]

/-- The sum of squared masses is exactly the success probability of comparing independent draws,
using any equality decision procedure. -/
theorem collisionProbability_eq_probability [DecidableEq α] (p : PMF α) :
    collisionProbability p =
      ((p.bind (fun a => p.map (fun b => decide (a = b)))) true).toReal := by
  have hmap (a : α) : (p.map (fun b => decide (a = b))) true = p a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  simp only [collisionProbability, bind_apply_toReal_tsum, hmap, sq]

/-- The collision probability of a uniform source is its reciprocal cardinality. -/
@[simp] theorem collisionProbability_uniform [Fintype α] [Nonempty α] :
    collisionProbability (PMF.uniformOfFintype α) = (Fintype.card α : ℝ)⁻¹ := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [collisionProbability_eq_sum, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Independent sources multiply their collision probabilities. Both types may be infinite. -/
theorem collisionProbability_prod (p : PMF α) (q : PMF β) :
    collisionProbability (p.bind (fun a => q.map (a, ·))) =
      collisionProbability p * collisionProbability q := by
  have hmul : Summable fun x : α × β => (p x.1).toReal ^ 2 * (q x.2).toReal ^ 2 :=
    (summable_collision p).mul_of_nonneg (summable_collision q)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hcongr : (fun x : α × β => ((p.bind (fun a => q.map (a, ·))) x).toReal ^ 2) =
      fun x => (p x.1).toReal ^ 2 * (q x.2).toReal ^ 2 := funext fun ⟨a, b⟩ => by
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, mul_pow]
  rw [collisionProbability, hcongr, hmul.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, collisionProbability]

/-- A bound on each individual mass also bounds the probability of a collision. -/
theorem collisionProbability_le_of_mass_le (p : PMF α) {bound : ℝ}
    (h : ∀ a, (p a).toReal ≤ bound) : collisionProbability p ≤ bound := by
  calc
    _ ≤ ∑' a, (p a).toReal * bound := by
      apply Summable.tsum_le_tsum _ (summable_collision p) ((summable_toReal p).mul_right bound)
      intro a
      simpa only [sq] using mul_le_mul_of_nonneg_left (h a) (ENNReal.toReal_nonneg (a := p a))
    _ = bound := by rw [tsum_mul_right, tsum_toReal, one_mul]

/-- The collision probability is at most `1`. -/
theorem collisionProbability_le_one (p : PMF α) : collisionProbability p ≤ 1 :=
  collisionProbability_le_of_mass_le p fun a => toReal_apply_le_one p a

/-- Some point has mass at least any lower bound on the collision probability. -/
theorem exists_le_toReal_of_le_collisionProbability (p : PMF α) {c : ℝ}
    (h : c ≤ collisionProbability p) : ∃ a, c ≤ (p a).toReal := by
  by_contra hlt
  simp only [not_exists, not_le] at hlt
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hpos : 0 < (p a₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p a₀).mp ha₀) (p.apply_ne_top a₀)
  have hle (a : α) : (p a).toReal ^ 2 ≤ c * (p a).toReal := by
    nlinarith [hlt a, ENNReal.toReal_nonneg (a := p a)]
  have hlt₀ : (p a₀).toReal ^ 2 < c * (p a₀).toReal := by nlinarith [hlt a₀]
  have hsum : collisionProbability p < ∑' a, c * (p a).toReal :=
    (summable_collision p).tsum_lt_tsum hle hlt₀ ((summable_toReal p).mul_left c)
  rw [tsum_mul_left, tsum_toReal, mul_one] at hsum
  exact (h.trans_lt hsum).false

/-- The squared mass of each point is at most the collision probability. -/
theorem toReal_sq_le_collisionProbability (p : PMF α) (a : α) :
    (p a).toReal ^ 2 ≤ collisionProbability p :=
  (summable_collision p).le_tsum a fun _ _ => sq_nonneg _

/-- Every mass is at most the square root of a bound on the collision probability. -/
theorem toReal_le_sqrt_of_collisionProbability_le (p : PMF α) {b : ℝ}
    (hb : collisionProbability p ≤ b) (a : α) : (p a).toReal ≤ Real.sqrt b :=
  Real.le_sqrt_of_sq_le ((toReal_sq_le_collisionProbability p a).trans hb)

/-- The collision probability is positive. -/
theorem collisionProbability_pos (p : PMF α) : 0 < collisionProbability p := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hpos : 0 < (p a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p a).mp ha) (p.apply_ne_top a)
  exact (pow_pos hpos 2).trans_le (toReal_sq_le_collisionProbability p a)

/-- **Jensen's inequality** for the collision probability: `‖p‖₂⁴ ≤ ‖p‖₃³`, since the variance of
`p(a)` for `a` drawn from `p` is nonnegative. -/
theorem collisionProbability_sq_le_sum_pow_three [Fintype α] (p : PMF α) :
    collisionProbability p ^ 2 ≤ ∑ a, (p a).toReal ^ 3 := by
  have key (s : ℝ) : ∑ a, (p a).toReal * ((p a).toReal - s) ^ 2 =
      ∑ a, (p a).toReal ^ 3 - 2 * s * ∑ a, (p a).toReal ^ 2 + s ^ 2 * ∑ a, (p a).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h0 : 0 ≤ ∑ a, (p a).toReal * ((p a).toReal - ∑ b, (p b).toReal ^ 2) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [key, sum_toReal] at h0
  rw [collisionProbability_eq_sum]
  nlinarith

/-- A deterministic image collides exactly when the original samples have the same image. -/
theorem collisionProbability_map [Fintype α] [DecidableEq β] (p : PMF α) (f : α → β) :
    collisionProbability (p.map f) =
      ∑ a, ∑ b, if f a = f b then (p a).toReal * (p b).toReal else 0 := by
  rw [collisionProbability_eq_probability]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, bind_apply_toReal,
    map_apply_toReal, true_eq_decide_iff, Finset.mul_sum, mul_ite, mul_zero]

/-- An injective encoding does not change collision probability. Both types may be infinite. -/
theorem collisionProbability_map_of_injective (p : PMF α)
    (f : α → β) (hf : Function.Injective f) :
    collisionProbability (p.map f) = collisionProbability p := by
  classical
  simp [collisionProbability_eq_probability, PMF.map, Function.comp_def, hf.eq_iff]

/-- Independent `Fin`-indexed sources multiply their collision probabilities. The coordinate types
may be dependent and infinite. -/
theorem collisionProbability_piFin :
    ∀ {k : ℕ} {α : Fin k → Type*} (p : (i : Fin k) → PMF (α i)),
      collisionProbability (piFin p) = ∏ i, collisionProbability (p i)
  | 0, _, _ => by
    rw [collisionProbability, Fin.prod_univ_zero, tsum_eq_single (fun i => i.elim0)
      (fun f hf => absurd (Subsingleton.elim f _) hf), piFin, PMF.pure_apply_self]
    simp
  | _ + 1, α, p => by
    have hmap : piFin p =
        ((p 0).bind fun a => (piFin fun j => p j.succ).map (a, ·)).map
          (fun pair : α 0 × ((j : Fin _) → α j.succ) => Fin.cons (α := α) pair.1 pair.2) := by
      simp only [piFin, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hinj : Function.Injective
        (fun pair : α 0 × ((j : Fin _) → α j.succ) => Fin.cons (α := α) pair.1 pair.2) := by
      rintro ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ h
      exact Prod.ext
        (by simpa only [Fin.cons_zero] using congrFun h 0)
        (funext fun j => by simpa only [Fin.cons_succ] using congrFun h j.succ)
    rw [hmap, collisionProbability_map_of_injective _ _ hinj, collisionProbability_prod,
      collisionProbability_piFin (fun j => p j.succ), Fin.prod_univ_succ]

/-- A uniform input conditioned on its image has collision probability reciprocal to the
size of that image's fiber, even when different images have different fiber sizes. -/
theorem collisionProbability_conditionalSnd_uniform_map [Fintype α] [Nonempty α]
    (f : α → β) (b : β) [Nonempty {a // f a = b}] :
    collisionProbability
      (conditionalSnd ((PMF.uniformOfFintype α).map (fun a => (f a, a))) b) =
        (Nat.card {a // f a = b} : ℝ)⁻¹ := by
  classical
  rw [conditionalSnd_uniform_map, collisionProbability_map_of_injective _ _ Subtype.val_injective,
    collisionProbability_uniform, Nat.card_eq_fintype_card]

/-- **Cauchy–Schwarz between `ℓ₁` and `ℓ₂`.** On `n` points, `4 dist(p, q)² ≤ n ‖p - q‖₂²`. -/
theorem four_mul_dist_sq_le_card_mul_sum_sq [Fintype α] (p q : PMF α) :
    4 * dist p q ^ 2 ≤ Fintype.card α * ∑ a, ((p a).toReal - (q a).toReal) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |(p a).toReal - (q a).toReal|)
    (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [dist_eq]
  nlinarith

/-- Squared distance to uniform is controlled by the excess collision probability. -/
theorem dist_uniform_sq_le [Fintype α] [Nonempty α] (p : PMF α) :
    4 * dist p (PMF.uniformOfFintype α) ^ 2 ≤
      Fintype.card α * collisionProbability p - 1 := by
  have h := Cslib.Probability.sq_l1_sub_uniform_le (fun a => (p a).toReal) (sum_toReal p)
  have hdist : 2 * dist p (PMF.uniformOfFintype α) =
      ∑ a, |(p a).toReal - 1 / (Fintype.card α : ℝ)| := by
    rw [dist_eq]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    ring
  rw [collisionProbability_eq_sum]
  have hsq : 4 * dist p (PMF.uniformOfFintype α) ^ 2 =
      (2 * dist p (PMF.uniformOfFintype α)) ^ 2 := by ring
  rw [hsq, hdist]
  exact h

/-- Cauchy–Schwarz bounds distance to uniform by the square root of excess collisions. -/
theorem dist_uniform_le [Fintype α] [Nonempty α] (p : PMF α) :
    dist p (PMF.uniformOfFintype α) ≤
      Real.sqrt (Fintype.card α * collisionProbability p - 1) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply Real.le_sqrt_of_sq_le
  nlinarith [dist_uniform_sq_le p]

/-! ### When the bounds are reached -/

/-- **The collision probability is `1` exactly for a point mass.** The type may be infinite. -/
theorem collisionProbability_eq_one_iff (p : PMF α) :
    collisionProbability p = 1 ↔ ∃ a, p = _root_.PMF.pure a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_le_toReal_of_le_collisionProbability p h.ge
    have hpa : p a = 1 := by
      rw [← ENNReal.toReal_eq_one_iff]
      exact le_antisymm (toReal_apply_le_one p a) ha
    refine ⟨a, PMF.ext fun b => ?_⟩
    rw [_root_.PMF.pure_apply]
    split_ifs with hb
    · rw [hb, hpa]
    · exact (PMF.apply_eq_zero_iff p b).2 (by rw [(PMF.apply_eq_one_iff p a).1 hpa]; simpa using hb)
  · rintro ⟨a, rfl⟩
    rw [collisionProbability, tsum_eq_single a (fun b hb => by simp [_root_.PMF.pure_apply, hb])]
    simp

/-- **The collision probability is `1/n` exactly for the uniform distribution.** -/
theorem collisionProbability_eq_inv_card_iff [Fintype α] [Nonempty α] (p : PMF α) :
    collisionProbability p = (Fintype.card α : ℝ)⁻¹ ↔ p = PMF.uniformOfFintype α := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    have hd := dist_uniform_sq_le p
    rw [h, mul_inv_cancel₀ hn.ne', sub_self] at hd
    exact dist_eq_zero.1 (by nlinarith [dist_nonneg (x := p) (y := PMF.uniformOfFintype α)])
  · rintro rfl
    exact collisionProbability_uniform

end Cslib.Probability.PMF
