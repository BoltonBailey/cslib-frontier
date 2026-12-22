/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Uniform
public import Mathlib.MeasureTheory.Measure.Prod

import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Subtracting a fixed mask from a uniform draw

On a finite group, `x ↦ x - c` and `x ↦ c - x` are bijections, so they leave a uniform draw
uniform, and an experiment that reads its uniform draw through either one is unchanged. These are
the subtraction forms of the one-time-pad lemmas `uniformOfFintype_map_add_right`,
`uniformOfFintype_map_add_left`, `uniformOfFintype_bind_add_right` and
`uniformOfFintype_bind_add_left` in `CslibFrontier.Probability.Uniform`, which this module
re-exports. They are kept in this leaf module because that file has many importers.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_sub_right`,
  `Cslib.Probability.PMF.uniformOfFintype_map_sub_left`: subtracting a fixed mask leaves a uniform
  group element uniform.
* `Cslib.Probability.PMF.uniformOfFintype_bind_sub_right`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_sub_left`: an experiment that reads its uniform
  draw as `x - c` or `c - x` is unchanged.
* `Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right`: subtracting a function of a
  second independent draw leaves a uniform group element unchanged.
* `Cslib.Probability.PMF.uniformOfFintype_bind_shifted_add_uniform`: drawing `(v, r)` independently
  and uniformly makes `s (v - f r) + r` uniform for arbitrary `f : G → H` and `s : H → G`.
* `Cslib.Probability.PMF.prod_uniform_add_map`: pushing `(uniformOfFintype α).toMeasure.prod ρ`
  forward along `(a, x, y) ↦ (a + x, y)` yields
  `(uniformOfFintype α).toMeasure.prod (ρ.map Prod.snd)`.
-/

public section

namespace Cslib.Probability.PMF

variable {G : Type*} [AddGroup G] [Fintype G]

/-- Subtracting a fixed mask from a uniform element of a finite group leaves it uniform. -/
theorem uniformOfFintype_map_sub_right (c : G) :
    (PMF.uniformOfFintype G).map (· - c) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.subRight c)

/-- Subtracting a uniform element of a finite group from a fixed value, `x ↦ c - x`, leaves it
uniform. -/
theorem uniformOfFintype_map_sub_left (c : G) :
    (PMF.uniformOfFintype G).map (c - ·) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.subLeft c)

/-- Unmasking a uniform draw on the right does not change an experiment that consumes it. -/
theorem uniformOfFintype_bind_sub_right {β : Type*} (c : G) (f : G → PMF β) :
    (PMF.uniformOfFintype G).bind (fun x => f (x - c)) = (PMF.uniformOfFintype G).bind f := by
  conv_rhs => rw [← uniformOfFintype_map_sub_right c, PMF.bind_map]
  rfl

/-- Reading a uniform draw as `c - x` does not change an experiment that consumes it. -/
theorem uniformOfFintype_bind_sub_left {β : Type*} (c : G) (f : G → PMF β) :
    (PMF.uniformOfFintype G).bind (fun x => f (c - x)) = (PMF.uniformOfFintype G).bind f := by
  conv_rhs => rw [← uniformOfFintype_map_sub_left c, PMF.bind_map]
  rfl

/-- Subtracting a function of a second independent draw leaves a uniform group element
unchanged. -/
theorem uniformOfFintype_bind_bind_sub_right {H β : Type*}
    (p : PMF H) (g : H → G) (f : G → H → PMF β) :
    ((PMF.uniformOfFintype G).bind fun x => p.bind fun y => f (x - g y) y) =
      (PMF.uniformOfFintype G).bind fun x => p.bind fun y => f x y := by
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  exact congrArg _ (funext fun y => uniformOfFintype_bind_sub_right (g y) (fun x => f x y))

/-- For any functions `f : G → H` and `s : H → G` between finite additive groups, drawing `(v, r)`
independently and uniformly makes `s (v - f r) + r` uniform on `G`. -/
theorem uniformOfFintype_bind_shifted_add_uniform {H : Type*} [AddGroup H] [Fintype H]
    (f : G → H) (s : H → G) :
    ((PMF.uniformOfFintype H).bind fun v =>
        (PMF.uniformOfFintype G).map fun r => s (v - f r) + r) =
      PMF.uniformOfFintype G := by
  have h := uniformOfFintype_bind_bind_sub_right (PMF.uniformOfFintype G) f
    (fun v r => PMF.pure (s v + r))
  simp_rw [show ∀ g : G → G, (fun r => PMF.pure (g r)) = PMF.pure ∘ g from fun _ => rfl,
    PMF.bind_pure_comp, uniformOfFintype_map_add_left, PMF.bind_const] at h
  exact h

/-- One-time masking on a product measure: adding a `PMF.uniformOfFintype α` first factor to the
`α` component of an `SFinite` measure `ρ : Measure (α × β)` leaves the first factor uniform and
independent of the `β` marginal `ρ.map Prod.snd`. -/
theorem prod_uniform_add_map {α β : Type*} [Fintype α] [AddGroup α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (ρ : MeasureTheory.Measure (α × β)) [MeasureTheory.SFinite ρ] :
    let μ := (PMF.uniformOfFintype α).toMeasure
    (μ.prod ρ).map (fun ⟨u, a, b⟩ => (u + a, b)) =
      μ.prod (ρ.map Prod.snd) := by
  intro μ
  have hm1 : Measurable fun p : α × (α × β) => (p.1 + p.2.1, p.2.2) :=
    ((measurable_of_countable (fun q : α × α => q.1 + q.2)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  rw [← MeasureTheory.Measure.prod_swap (μ := ρ) (ν := μ),
    MeasureTheory.Measure.map_map hm1 measurable_swap,
    MeasureTheory.Measure.map_prod_eq_bind ρ μ (hm1.comp measurable_swap)]
  symm
  rw [← MeasureTheory.Measure.prod_swap (μ := ρ.map Prod.snd) (ν := μ),
    MeasureTheory.Measure.map_map_prod_left ρ μ measurable_snd measurable_swap,
    MeasureTheory.Measure.map_prod_eq_bind ρ μ
      (by fun_prop : Measurable fun x : (α × β) × α => (x.1.2, x.2).swap)]
  refine MeasureTheory.Measure.bind_congr_right (.of_forall fun x => ?_)
  dsimp only [μ]
  change MeasureTheory.Measure.map (fun b => (b, x.2)) (PMF.uniformOfFintype α).toMeasure =
    MeasureTheory.Measure.map (fun b => (b + x.1, x.2)) (PMF.uniformOfFintype α).toMeasure
  conv_lhs => rw [← uniformOfFintype_map_add_right x.1]
  have hmx : Measurable fun b : α => (b, x.2) := measurable_id.prodMk measurable_const
  rw [← _root_.PMF.toMeasure_map _ _ (measurable_of_countable _),
    MeasureTheory.Measure.map_map hmx (measurable_of_countable _)]
  rfl

end Cslib.Probability.PMF
