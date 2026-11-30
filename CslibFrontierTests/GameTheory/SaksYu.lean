/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.SaksYu
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Saks–Yu theorem

Checked nonvacuous witnesses exercising `CslibFrontier.GameTheory.Mechanism.SaksYu`:

* **Non-affine convex-domain WMON rule (`quadPriceRule`):** a two-agent, three-outcome social choice
  function on the convex domains `V 0 = {v | ∀ a, v a ∈ [0, 1]}` and `V 1 = {v | ∀ a, v a = v 0}`
  whose outcome depends quadratically on agent `1`'s constant valuation (and takes all three
  outcomes on concrete inputs). Direct verification of `IsWeaklyMonotoneOn` yields both
  `IsImplementableOn` and `IsCyclicallyMonotoneOn` via the Saks–Yu theorem
  (`IsWeaklyMonotoneOn.isImplementableOn`, `IsWeaklyMonotoneOn.isCyclicallyMonotoneOn`), plus a
  concrete 3-cycle check.
* **Unrestricted-domain equivalence (`isImplementable_iff_isWeaklyMonotone`):** a concrete
  non-monotone `argmin` rule on `Fin 3` fails both weak monotonicity and implementability, whereas
  a welfare-maximizing rule on `Fin 3` satisfies both.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.SaksYu

open Cslib.GameTheory Cslib.GameTheory.Mechanism Set

/-! ### Non-affine WMON rule on restricted convex domains -/

private noncomputable def pickMax (s : Fin 3 → ℝ) : Fin 3 :=
  if s 0 ≥ s 1 ∧ s 0 ≥ s 2 then 0 else if s 1 ≥ s 2 then 1 else 2

private theorem le_pickMax (s : Fin 3 → ℝ) (k : Fin 3) : s k ≤ s (pickMax s) := by
  unfold pickMax
  split_ifs with h0 h1
  · match k with
    | 0 => exact le_rfl
    | 1 => exact h0.1
    | 2 => exact h0.2
  · match k with
    | 0 => by_contra hlt; exact h0 ⟨by linarith, by linarith⟩
    | 1 => exact le_rfl
    | 2 => exact h1
  · match k with
    | 0 => by_contra hlt; exact h0 ⟨by linarith, by linarith⟩
    | 1 => linarith
    | 2 => exact le_rfl

/-- Agent `0` has valuations in the unit cube `[0, 1]^3`; agent `1` has constant valuations. -/
private def mixedConvexDomains : Fin 2 → Set (Fin 3 → ℝ)
  | 0 => {v | ∀ a, v a ∈ Icc (0 : ℝ) 1}
  | 1 => {v | ∀ a, v a = v 0}

private theorem mixedConvexDomains_convex : ∀ i : Fin 2, Convex ℝ (mixedConvexDomains i) := by
  intro i
  fin_cases i
  · intro u hu v hv a b ha hb hab ω
    simp only [mixedConvexDomains, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mem_Icc] at hu hv ⊢
    exact ⟨by nlinarith [(hu ω).1, (hv ω).1], by nlinarith [(hu ω).2, (hv ω).2]⟩
  · intro u hu v hv a b ha hb hab ω
    simp only [mixedConvexDomains, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hu hv ⊢
    rw [hu ω, hv ω]

private def quadMenu (c : ℝ) : Fin 3 → ℝ := ![0, c ^ 2, 2 * c ^ 2]

/-- Two-agent, three-outcome rule maximizing `b 0 a - quadMenu (b 1 0) a`. -/
private noncomputable def quadPriceRule (b : Fin 2 → Fin 3 → ℝ) : Fin 3 :=
  pickMax fun a => b 0 a - quadMenu (b 1 0) a

private theorem quadPriceRule_isWeaklyMonotoneOn :
    IsWeaklyMonotoneOn quadPriceRule mixedConvexDomains := by
  intro i b v v' _ hv hv'
  fin_cases i
  · change v' (quadPriceRule (Function.update b 0 v)) -
        v' (quadPriceRule (Function.update b 0 v')) ≤
      v (quadPriceRule (Function.update b 0 v)) -
        v (quadPriceRule (Function.update b 0 v'))
    have h1 := le_pickMax (fun a => v a - quadMenu (b 1 0) a)
      (quadPriceRule (Function.update b 0 v'))
    have h2 := le_pickMax (fun a => v' a - quadMenu (b 1 0) a)
      (quadPriceRule (Function.update b 0 v))
    have hu1 : Function.update b 0 v 1 0 = b 1 0 := by simp
    have hu2 : Function.update b 0 v' 1 0 = b 1 0 := by simp
    simp only [quadPriceRule, Function.update_self, hu1, hu2] at h1 h2 ⊢
    linarith
  · change v' (quadPriceRule (Function.update b 1 v)) -
        v' (quadPriceRule (Function.update b 1 v')) ≤
      v (quadPriceRule (Function.update b 1 v)) -
        v (quadPriceRule (Function.update b 1 v'))
    have hv1 : ∀ a : Fin 3, v a = v 0 := hv
    have hv1' : ∀ a : Fin 3, v' a = v' 0 := hv'
    rw [hv1 (quadPriceRule _), hv1 (quadPriceRule _), hv1' (quadPriceRule _),
      hv1' (quadPriceRule _)]
    linarith

/-- `quadPriceRule` takes all three outcomes on concrete valid profiles in `mixedConvexDomains`. -/
theorem quadPriceRule_nondegenerate :
    quadPriceRule ![![1, 0, 0], ![1 / 2, 1 / 2, 1 / 2]] = 0 ∧
    quadPriceRule ![![0, 1, 0], ![1 / 2, 1 / 2, 1 / 2]] = 1 ∧
    quadPriceRule ![![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2]] = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [quadPriceRule, pickMax, quadMenu] <;> norm_num

/-- Nonvacuous Saks–Yu witness: `quadPriceRule` is DSIC-implementable and cyclically monotone on
the convex domains `mixedConvexDomains` (even though its dependence on `b 1` is quadratic). -/
theorem quadPriceRule_implementable_and_cyclic :
    IsImplementableOn quadPriceRule mixedConvexDomains ∧
      IsCyclicallyMonotoneOn quadPriceRule mixedConvexDomains :=
  ⟨quadPriceRule_isWeaklyMonotoneOn.isImplementableOn mixedConvexDomains_convex,
    quadPriceRule_isWeaklyMonotoneOn.isCyclicallyMonotoneOn mixedConvexDomains_convex⟩

/-- Concrete 3-cycle check deduced from Saks–Yu cyclic monotonicity on `mixedConvexDomains`. -/
theorem quadPriceRule_three_cycle_nonneg :
    let b : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![1 / 2, 1 / 2, 1 / 2]]
    let v : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    0 ≤ ∑ t : Fin 3,
      (v t (quadPriceRule (Function.update b 0 (v t))) -
        v t (quadPriceRule (Function.update b 0 (v (t + 1))))) := by
  intro b v
  refine (quadPriceRule_isWeaklyMonotoneOn.isCyclicallyMonotoneOn mixedConvexDomains_convex)
    0 b (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · intro a; fin_cases a <;> rfl)
    2 v fun t a => ?_
  fin_cases t <;> fin_cases a <;> norm_num [v]

/-! ### Unrestricted-domain equivalence (`isImplementable_iff_isWeaklyMonotone`) -/

private noncomputable def argminRule (b : Fin 1 → Fin 3 → ℝ) : Fin 3 :=
  pickMax fun a => -b 0 a

/-- `argminRule` fails weak monotonicity on `ℝ^(Fin 3)` and therefore is not DSIC-implementable. -/
theorem not_isImplementable_argminRule : ¬ IsImplementable argminRule := by
  rw [isImplementable_iff_isWeaklyMonotone]
  intro hwmon
  let v : Fin 3 → ℝ := ![0, 1, 2]
  let v' : Fin 3 → ℝ := ![2, 1, 0]
  have h := hwmon 0 (fun _ => v) v v'
  have hv : argminRule (Function.update (fun _ => v) 0 v) = 0 := by
    simp only [argminRule, pickMax, Function.update_self, v]
    norm_num
  have hv' : argminRule (Function.update (fun _ => v) 0 v') = 2 := by
    simp only [argminRule, pickMax, Function.update_self, v']
    norm_num
  rw [hv, hv'] at h
  norm_num [v, v'] at h

/-- A 1-agent `argmax` rule on `Fin 3` is weakly monotone, hence DSIC-implementable on `ℝ^(Fin 3)`
via `isImplementable_iff_isWeaklyMonotone`. -/
theorem isImplementable_pickMax :
    IsImplementable (fun b : Fin 1 → Fin 3 → ℝ => pickMax (b 0)) := by
  rw [isImplementable_iff_isWeaklyMonotone]
  intro i b v v'
  fin_cases i
  change v' (pickMax (Function.update b 0 v 0)) - v' (pickMax (Function.update b 0 v' 0)) ≤
    v (pickMax (Function.update b 0 v 0)) - v (pickMax (Function.update b 0 v' 0))
  simp only [Function.update_self]
  linarith [le_pickMax v (pickMax v'), le_pickMax v' (pickMax v)]

end CslibFrontierTests.GameTheory.SaksYu
