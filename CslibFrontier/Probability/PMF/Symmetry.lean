/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map

/-!
# Symmetry and Orbit-Averaging Bounds for Finite Discrete Distributions

Symmetry invariance, equal-fiber counting, pushforward uniformity, constant-mass inversion, and
orbit-averaging fiber bounds for finite `PMF`s.

## Main results

* `Cslib.Probability.PMF.card_mul_card_filter_eq_of_equiv`: equal-fiber counting
  `#t * #{ω ∈ s | f ω = y} = #s` when bijections preserving `s` carry every `z`-fiber (`z ∈ t`)
  to the `y`-fiber.
* `Cslib.Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv`: pushforward uniformity
  `(uniformOfFintype Ω).map f = uniformOfFinset t ht` from bijections linking every pair of fibers
  in `t`.
* `Cslib.Probability.PMF.toReal_map_apply_equiv`: pushforward point masses are invariant under an
  equivariant bijection preserving real point masses of the source distribution.
* `Cslib.Probability.PMF.toReal_eq_inv_card_of_const`: a finite `PMF` with constant real point
  mass has mass `(Fintype.card β : ℝ)⁻¹` everywhere.
* `Cslib.Probability.PMF.eq_uniformOfFintype_of_forall_eq`: a law giving every value the same mass
  is uniform.
* `Cslib.Probability.PMF.toReal_map_pair_le_div_of_orbit_bound`,
  `Cslib.Probability.PMF.toReal_map_pair_le_div_nat_of_orbit_bound`: orbit-averaging fiber bounds
  `Pr[obs = o, tgt = t] ≤ Pr[obs = o] / M` from a finite family of mass-preserving bijections.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

/-- Equal-fiber symmetry counting: if `f` maps a finite set `s` into a finite set `t` and every
value `z ∈ t` is carried to `y` by a bijection `e : Ω ≃ Ω` preserving `s` and transporting the
`z`-fiber of `f` to the `y`-fiber, then `#t * #{ω ∈ s | f ω = y} = #s`. -/
theorem card_mul_card_filter_eq_of_equiv {Ω β : Type*} [DecidableEq β]
    (s : Finset Ω) (f : Ω → β) (t : Finset β)
    (hf : ∀ ω ∈ s, f ω ∈ t) (y : β)
    (hsym : ∀ z ∈ t, ∃ e : Ω ≃ Ω,
      (∀ ω, e ω ∈ s ↔ ω ∈ s) ∧ (∀ ω, f (e ω) = y ↔ f ω = z)) :
    t.card * (s.filter fun ω => f ω = y).card = s.card := by
  have hfib (z : β) (hz : z ∈ t) :
      (s.filter fun ω => f ω = z).card = (s.filter fun ω => f ω = y).card := by
    obtain ⟨e, hes, hef⟩ := hsym z hz
    refine Finset.card_equiv e fun ω => ?_
    simp only [Finset.mem_filter, hes, hef]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := t) hf,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Pushforward uniformity onto a finite set by symmetry: if `f : Ω → β` maps `Ω` into a nonempty
finset `t` and every pair `y₁, y₂ ∈ t` is linked by a bijection `e : Ω ≃ Ω` carrying the
`y₁`-fiber of `f` to the `y₂`-fiber, then `(uniformOfFintype Ω).map f = uniformOfFinset t ht`. -/
theorem uniformOfFintype_map_eq_uniformOfFinset_of_equiv {Ω β : Type*}
    [Fintype Ω] [Nonempty Ω]
    (f : Ω → β) (t : Finset β) (ht : t.Nonempty)
    (hf : ∀ ω, f ω ∈ t)
    (hsym : ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∃ e : Ω ≃ Ω, ∀ ω, f (e ω) = y₂ ↔ f ω = y₁) :
    (uniformOfFintype Ω).map f = uniformOfFinset t ht := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, uniformOfFinset_apply]
  simp only [uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hy
  · have hpart := card_mul_card_filter_eq_of_equiv Finset.univ f t (fun ω _ => hf ω) y
      fun z hz => let ⟨e, he⟩ := hsym z hz y hy; ⟨e, fun _ => by simp, he⟩
    have hfilt : (Finset.univ.filter fun ω => y = f ω) = Finset.univ.filter fun ω => f ω = y :=
      Finset.filter_congr fun _ _ => eq_comm
    have hcardΩ : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcardt : (t.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_pos.ne'
    rw [Finset.card_univ] at hpart
    rw [hfilt]
    have hpartE : (t.card : ℝ≥0∞) * ((Finset.univ.filter fun ω => f ω = y).card : ℝ≥0∞) =
        (Fintype.card Ω : ℝ≥0∞) := by exact_mod_cast hpart
    rw [← ENNReal.mul_right_inj hcardt (ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel hcardt (ENNReal.natCast_ne_top _), ← mul_assoc, hpartE,
      ENNReal.mul_inv_cancel hcardΩ (ENNReal.natCast_ne_top _)]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ (h : y = f ω) =>
      hy (h ▸ hf ω)), Nat.cast_zero, zero_mul]

/-- Pushforward invariance under an equivariant bijection preserving real point masses of `μ`. -/
theorem toReal_map_apply_equiv {Ω β : Type*} [Finite Ω]
    (μ : PMF Ω) (f : Ω → β) (eΩ : Ω ≃ Ω) (eβ : β ≃ β)
    (hμ : ∀ ω, (μ (eΩ ω)).toReal = (μ ω).toReal)
    (hcomm : ∀ ω, f (eΩ ω) = eβ (f ω)) (b : β) :
    ((μ.map f) (eβ b)).toReal = ((μ.map f) b).toReal := by
  classical
  let _ := Fintype.ofFinite Ω
  rw [map_apply_toReal, map_apply_toReal, ← eΩ.sum_comp]
  exact Finset.sum_congr rfl fun ω _ => by simp [hμ ω, hcomm ω, eβ.injective.eq_iff]

/-- A finite `PMF` with constant real point mass has mass `(Fintype.card β)⁻¹` everywhere. -/
theorem toReal_eq_inv_card_of_const {β : Type*} [Fintype β] (q : PMF β)
    (hconst : ∀ y₁ y₂, (q y₁).toReal = (q y₂).toReal) (y₀ : β) :
    (q y₀).toReal = (Fintype.card β : ℝ)⁻¹ := by
  have hsum := sum_toReal q
  simp_rw [fun y => hconst y y₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

/-- A law that gives every value of a nonempty finite type the same mass is the uniform law. -/
theorem eq_uniformOfFintype_of_forall_eq {α : Type*} [Fintype α] [Nonempty α] {p : PMF α}
    (h : ∀ a b, p a = p b) : p = uniformOfFintype α := by
  ext a
  rw [uniformOfFintype_apply]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [← PMF.tsum_coe p, tsum_fintype, Finset.sum_congr rfl fun b _ => h b a, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem toReal_map_mul_card_of_equiv_on {Ω β G : Type*} [Fintype Ω] [Fintype G]
    [DecidableEq β] (μ : PMF Ω) (act : G → Ω ≃ Ω) (f : Ω → β) (b : β)
    (hf : ∀ γ ω, f (act γ ω) = b → (μ (act γ ω)).toReal = (μ ω).toReal) :
    ((μ.map f) b).toReal * (Fintype.card G : ℝ) =
      ∑ ω, (μ ω).toReal * ((Finset.univ.filter fun γ : G => f (act γ ω) = b).card : ℝ) := by
  have hstep (γ : G) : ((μ.map f) b).toReal =
      ∑ ω, (μ ω).toReal * (if f (act γ ω) = b then 1 else 0) := by
    rw [map_apply_toReal, ← Equiv.sum_comp (act γ)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : f (act γ ω) = b
    · simp [h, hf γ ω h]
    · simp [h, Ne.symm h]
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun γ _ => hstep γ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, Finset.card_filter]; push_cast; rfl

/-- Orbit-averaging fiber bound: if a finite family of bijections `act : G → Ω ≃ Ω` preserves
`μ`-masses on the `obs = o` fiber and, for every `ω ∈ μ.support`, at least `M` times as many
`γ : G` satisfy `obs (act γ ω) = o` as satisfy `(obs (act γ ω), tgt (act γ ω)) = (o, t)`, then
`Pr[obs = o, tgt = t] ≤ Pr[obs = o] / M`. -/
theorem toReal_map_pair_le_div_of_orbit_bound {Ω Obs Tgt G : Type*} [Finite Ω] [Fintype G]
    [Nonempty G] [DecidableEq Obs] [DecidableEq Tgt]
    (μ : PMF Ω) (obs : Ω → Obs) (tgt : Ω → Tgt) (o : Obs) (t : Tgt)
    (act : G → Ω ≃ Ω) {M : ℝ} (hM : 0 < M)
    (hμ : ∀ γ ω, obs (act γ ω) = o → (μ (act γ ω)).toReal = (μ ω).toReal)
    (horbit : ∀ ω ∈ μ.support,
      ((Finset.univ.filter fun γ : G => obs (act γ ω) = o ∧ tgt (act γ ω) = t).card : ℝ) * M ≤
        ((Finset.univ.filter fun γ : G => obs (act γ ω) = o).card : ℝ)) :
    ((μ.map fun ω => (obs ω, tgt ω)) (o, t)).toReal ≤ ((μ.map obs) o).toReal / M := by
  let _ := Fintype.ofFinite Ω
  rw [le_div_iff₀ hM]
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card G)
  rw [mul_right_comm,
    toReal_map_mul_card_of_equiv_on μ act (fun ω => (obs ω, tgt ω)) (o, t)
      fun γ ω h => hμ γ ω (Prod.mk.inj h).1,
    toReal_map_mul_card_of_equiv_on μ act obs o hμ, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ μ.support
  · simp only [Prod.mk.injEq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (horbit ω hω) ENNReal.toReal_nonneg
  · simp [(_root_.PMF.apply_eq_zero_iff μ ω).mpr hω]

/-- Natural-number orbit-averaging fiber bound: specializes
`toReal_map_pair_le_div_of_orbit_bound` to a positive integer denominator `M` and discharges
outcomes whose orbit misses `(obs, tgt) = (o, t)`. -/
theorem toReal_map_pair_le_div_nat_of_orbit_bound {Ω Obs Tgt G : Type*}
    [Finite Ω] [Fintype G] [Nonempty G] [DecidableEq Obs] [DecidableEq Tgt]
    (μ : PMF Ω) (obs : Ω → Obs) (tgt : Ω → Tgt) (o : Obs) (t : Tgt)
    (act : G → Ω ≃ Ω) {M : ℕ} (hM : 0 < M)
    (hμ : ∀ γ ω, obs (act γ ω) = o → (μ (act γ ω)).toReal = (μ ω).toReal)
    (horbit : ∀ ω ∈ μ.support, (∃ γ : G, obs (act γ ω) = o ∧ tgt (act γ ω) = t) →
      (Finset.univ.filter fun γ : G => obs (act γ ω) = o ∧ tgt (act γ ω) = t).card * M ≤
        (Finset.univ.filter fun γ : G => obs (act γ ω) = o).card) :
    ((μ.map fun ω => (obs ω, tgt ω)) (o, t)).toReal ≤ ((μ.map obs) o).toReal / (M : ℝ) := by
  refine toReal_map_pair_le_div_of_orbit_bound μ obs tgt o t act (Nat.cast_pos.mpr hM) hμ
    fun ω hω => ?_
  by_cases hex : ∃ γ : G, obs (act γ ω) = o ∧ tgt (act γ ω) = t
  · exact_mod_cast horbit ω hω hex
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ _ h => hex ⟨γ, h⟩),
      Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _

end Cslib.Probability.PMF
