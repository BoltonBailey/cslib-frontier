/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform distributions on finite function spaces

Collision probabilities when sampling a uniformly random function `f : ι → α`: a fixed coordinate
matches a constant `v` with probability `(Fintype.card α)⁻¹` (`eval_uniformOfFintype_pi_eq_const`),
and two distinct coordinates `r₀ ≠ r₁` agree with probability `(Fintype.card α)⁻¹`
(`eval_uniformOfFintype_pi_eq_pair`).

## Main results

* `Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_const`: probability that a uniform random
  function matches a constant at a given input.
* `Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_pair`: probability that a uniform random
  function collides on two distinct inputs.
* `Cslib.Probability.PMF.bind_uniformOfFintype_comp`,
  `Cslib.Probability.PMF.bind_uniformOfFintype_comp_prod`: transporting a `PMF.bind` through a
  uniform-preserving map (including into a product of two uniform draws).
* `Cslib.Probability.PMF.bind_uniformOfFintype_pi_eval`: sampling one coordinate of a uniform
  random function agrees with a single uniform draw.
* `Cslib.Probability.PMF.bind_uniformOfFintype_pi_pair`: sampling two distinct coordinates of a
  uniform random function agrees with two independent uniform draws.
* `Cslib.Probability.PMF.bind_uniformOfFintype_pi_triple`: sampling three distinct coordinates of a
  uniform random function agrees with three independent uniform draws.
* `Cslib.Probability.PMF.uniformOfFintype_fin_succ`: splitting a uniform distribution on
  `Fin (d + 1) → α` into its head coordinate and tail.
* `Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le`: birthday collision
  upper bound `C(|ι|, 2) / |α|` in `ℝ≥0∞` (complementing the real-valued
  `Cslib.Probability.prob_not_injective_uniform_le`).
* `Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_pos`: strict positivity of
  the collision event whenever `2 ≤ |ι|`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le`: union bound for a
  uniform random function hitting a per-coordinate target list.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Testing whether a uniformly random function `f : ι → α` agrees with a fixed value `v` at
coordinate `r` accepts with probability `(Fintype.card α)⁻¹`. -/
theorem eval_uniformOfFintype_pi_eq_const {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [DecidableEq α] (r : ι) (v : α) :
    ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (v = f r))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let e : Unit ↪ ι := ⟨fun _ => r, fun _ _ _ => rfl⟩
  have hmap : ((PMF.uniformOfFintype (ι → α)).map (fun f => f r)) = PMF.uniformOfFintype α := by
    calc (PMF.uniformOfFintype (ι → α)).map (fun f => f r)
        = ((PMF.uniformOfFintype (ι → α)).map (fun f u => f (e u))).map
            (Equiv.funUnique Unit α) := by
            rw [PMF.map_comp]; rfl
      _ = (PMF.uniformOfFintype (Unit → α)).map (Equiv.funUnique Unit α) := by
            rw [uniformOfFintype_pi_map_comp_embedding e]
      _ = PMF.uniformOfFintype α := uniformOfFintype_map_equiv _
  have heq : ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (v = f r))) =
      ((PMF.uniformOfFintype α).bind fun x => PMF.pure (decide (v = x))) := by
    rw [← hmap, PMF.bind_map]
    rfl
  rw [heq, uniformOfFintype_bind_decide_eq_apply_true]

/-- Transport a `PMF.bind` over `PMF.uniformOfFintype α` through a uniform-preserving map `g`. -/
theorem bind_uniformOfFintype_comp {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {g : α → β}
    (hg : (PMF.uniformOfFintype α).map g = PMF.uniformOfFintype β) (f : β → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => f (g a)) = (PMF.uniformOfFintype β).bind f := by
  rw [← hg, PMF.bind_map]
  rfl

/-- Transport a `PMF.bind` over `PMF.uniformOfFintype α` through a uniform-preserving map into a
product `β × γ`, splitting the result into two independent uniform draws. -/
theorem bind_uniformOfFintype_comp_prod {α β γ δ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] {g : α → β × γ}
    (hg : (PMF.uniformOfFintype α).map g = PMF.uniformOfFintype (β × γ)) (f : β → γ → PMF δ) :
    ((PMF.uniformOfFintype α).bind fun a => f (g a).1 (g a).2) =
      (PMF.uniformOfFintype β).bind fun b => (PMF.uniformOfFintype γ).bind fun c => f b c := by
  rw [bind_uniformOfFintype_comp hg (fun p => f p.1 p.2), ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_map]
  rfl

/-- Binding one coordinate `r` of a uniform random function `g : ι → α` agrees with binding a
single uniform draw from `α`. -/
theorem bind_uniformOfFintype_pi_eval {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (r : ι) (f : α → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r)) =
      (PMF.uniformOfFintype α).bind f := by
  rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : ι => α) r, PMF.bind_map]
  rfl

/-- Binding two distinct coordinates `r₀ ≠ r₁` of a uniform random function `g : ι → α` agrees
with binding two independent uniform draws from `α`. -/
theorem bind_uniformOfFintype_pi_pair {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {r₀ r₁ : ι} (hne : r₀ ≠ r₁) (f : α → α → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁)) =
      (PMF.uniformOfFintype α).bind fun x₀ =>
        (PMF.uniformOfFintype α).bind fun x₁ => f x₀ x₁ := by
  let e : Bool ↪ ι := ⟨fun b => bif b then r₁ else r₀, fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h hne | exact absurd h.symm hne⟩
  have hmap : ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁)) =
      (PMF.uniformOfFintype (Bool → α)).bind fun g => f (g false) (g true) := by
    rw [← uniformOfFintype_pi_map_comp_embedding e, PMF.bind_map]
    rfl
  rw [hmap]
  relabel_uniform (Equiv.boolArrowEquivProd α)

/-- Testing whether two distinct coordinates `r₀ ≠ r₁` of a uniformly random function `f : ι → α`
agree accepts with probability `(Fintype.card α)⁻¹`. -/
theorem eval_uniformOfFintype_pi_eq_pair {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [DecidableEq α] {r₀ r₁ : ι} (hne : r₀ ≠ r₁) :
    ((PMF.uniformOfFintype (ι → α)).bind fun f => PMF.pure (decide (f r₀ = f r₁))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [bind_uniformOfFintype_pi_pair hne (fun x₀ x₁ => PMF.pure (decide (x₀ = x₁)))]
  exact bind_apply_of_forall _ uniformOfFintype_bind_decide_eq_apply_true

/-- Splitting a uniform distribution on `Fin (d + 1) → α` into its head coordinate and tail. -/
theorem uniformOfFintype_fin_succ {α : Type*} [Fintype α] [Nonempty α] (d : ℕ) :
    PMF.uniformOfFintype (Fin (d + 1) → α) =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype (Fin d → α)).map (Fin.cons a) := by
  relabel_uniform (Fin.consEquiv fun _ : Fin (d + 1) => α)

/-- Binding three distinct coordinates `r₀, r₁, r₂` of a uniform random function `g : ι → α`
agrees with binding three independent uniform draws from `α`. -/
theorem bind_uniformOfFintype_pi_triple {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {r₀ r₁ r₂ : ι} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (f : α → α → α → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁) (g r₂)) =
      (PMF.uniformOfFintype α).bind fun x₀ =>
        (PMF.uniformOfFintype α).bind fun x₁ =>
          (PMF.uniformOfFintype α).bind fun x₂ => f x₀ x₁ x₂ := by
  let e : Fin 3 ↪ ι :=
    ⟨fun | 0 => r₀ | 1 => r₁ | 2 => r₂, fun a b h => by
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd h h01 | exact absurd h.symm h01 | exact absurd h h02 |
          exact absurd h.symm h02 | exact absurd h h12 | exact absurd h.symm h12⟩
  have hmap : ((PMF.uniformOfFintype (ι → α)).bind fun g => f (g r₀) (g r₁) (g r₂)) =
      (PMF.uniformOfFintype (Fin 3 → α)).bind fun g => f (g 0) (g 1) (g 2) := by
    rw [← uniformOfFintype_pi_map_comp_embedding e, PMF.bind_map]
    rfl
  let e3 : (Fin 3 → α) ≃ α × α × α :=
    { toFun := fun g => (g 0, g 1, g 2)
      invFun := fun p => fun | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun g => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [hmap]
  relabel_uniform e3

/-- **Birthday collision bound in `ℝ≥0∞`**: a uniformly random function `f : ι → α` fails to be
injective with probability at most `C(|ι|, 2) / |α|`. -/
theorem toOuterMeasure_not_injective_uniformOfFintype_le (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] :
    (PMF.uniformOfFintype (ι → α)).toOuterMeasure {f | ¬ Function.Injective f} ≤
      ((Fintype.card ι).choose 2 : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [div_eq_mul_inv, ← Finset.card_univ]
  refine (MeasureTheory.measure_mono fun f hf => ?_).trans
    (toOuterMeasure_exists_pair_le (PMF.uniformOfFintype (ι → α)) Finset.univ
      (fun f i j => f i = f j) (fun _ _ _ => Eq.symm) fun i _ j _ hne => ?_)
  · simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hf ⊢
    obtain ⟨i, j, heq, hne⟩ := hf
    exact ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hne, heq⟩
  · rw [← bind_pure_decide_apply_true]
    exact (eval_uniformOfFintype_pi_eq_pair hne).le

/-- Whenever `2 ≤ |ι|`, a uniformly random function `f : ι → α` collides with strictly positive
probability (witnessed by any constant function). -/
theorem toOuterMeasure_not_injective_uniformOfFintype_pos (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (hι : 2 ≤ Fintype.card ι) :
    0 < (PMF.uniformOfFintype (ι → α)).toOuterMeasure {f | ¬ Function.Injective f} := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hmem : (fun _ : ι => a₀) ∈ {f : ι → α | ¬ Function.Injective f} :=
    fun hinj => hij (hinj rfl)
  have hpos : 0 < (PMF.uniformOfFintype (ι → α)) (fun _ => a₀) := by
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  refine hpos.trans_le ?_
  rw [← PMF.toOuterMeasure_apply_singleton]
  exact (PMF.uniformOfFintype _).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hmem)

/-- Union bound for a uniformly random function `f : ι → α` hitting a per-coordinate target list
`targets i`: the probability that `∃ i, f i ∈ targets i` is at most
`(∑ i : ι, (targets i).length) / |α|`. -/
theorem toOuterMeasure_uniformOfFintype_pi_exists_mem_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (targets : ι → List α) :
    (PMF.uniformOfFintype (ι → α)).toOuterMeasure {f | ∃ i : ι, f i ∈ targets i} ≤
      (∑ i : ι, ((targets i).length : ℝ≥0∞)) / Fintype.card α := by
  classical
  let μ := PMF.uniformOfFintype (ι → α)
  let B : ι → Set (ι → α) := fun i => {f | f i ∈ targets i}
  have hsub : {f : ι → α | ∃ i : ι, f i ∈ targets i} ⊆ ⋃ i ∈ Finset.univ, B i :=
    fun _ ⟨i, hi⟩ => Set.mem_biUnion (Finset.mem_univ i) hi
  refine (μ.toOuterMeasure.mono hsub).trans
    ((MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) Finset.univ B).trans ?_)
  have hterm : ∀ i : ι,
      μ.toOuterMeasure (B i) ≤ ((targets i).length : ℝ≥0∞) / Fintype.card α := fun i => by
    rw [show B i = (fun f : ι → α => f i) ⁻¹' {a | a ∈ targets i} from rfl,
      ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval]
    simpa only [one_div, ← div_eq_mul_inv] using
      toOuterMeasure_uniformOfFintype_mem_list_le (targets i)
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [← div_eq_mul_inv]; exact hterm i

end Cslib.Probability.PMF
