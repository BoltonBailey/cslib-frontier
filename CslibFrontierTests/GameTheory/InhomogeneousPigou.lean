/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Congestion.InhomogeneousPigou
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Inhomogeneous Pigou tightness

Checked witnesses and boundary cases for
`CslibFrontier.GameTheory.Congestion.InhomogeneousPigou`:

* **No constant functions required**: for the constant-free inhomogeneous class
  `C = {x ↦ x + 1, x ↦ x ^ 2}`, `IsInhomogeneous C` holds via `x ↦ x + 1`, `pigouBound C` exceeds
  `3 / 2` (since `pigouRatio (· ^ 2) 1 (1 / 2) = 8 / 5`), and
  `exists_lt_cost_of_lt_pigouBound_of_inhomogeneous` produces a single-commodity `unionOfPaths`
  network using only latencies from `C` with price of anarchy strictly greater than `3 / 2`.
* **Necessity of inhomogeneity**: the homogeneous singleton class `{fun x => x}` fails
  `IsInhomogeneous`, has `pigouBound = 4 / 3`, yet every nonatomic congestion game whose latencies
  all equal `id` has price of anarchy at most `1 < 4 / 3`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.InhomogeneousPigou

open Cslib.GameTheory NonatomicCongestionGame Set
open scoped ENNReal

/-- A constant-free inhomogeneous class: `{x ↦ x + 1, x ↦ x ^ 2}`. -/
def shiftedLinearAndQuadratic : Set (ℝ → ℝ) :=
  {fun x => x + 1, fun x => x ^ 2}

theorem shiftedLinearAndQuadratic_no_const (a : ℝ) :
    (fun _ : ℝ => a) ∉ shiftedLinearAndQuadratic := by
  rintro (h | h)
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    linarith
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num at h0 h1
    linarith

theorem isInhomogeneous_shiftedLinearAndQuadratic :
    IsInhomogeneous shiftedLinearAndQuadratic :=
  ⟨fun x => x + 1, Or.inl rfl, by norm_num⟩

/-- Even with no constant functions in `shiftedLinearAndQuadratic`, some `unionOfPaths` network
with all latencies in `shiftedLinearAndQuadratic` has price of anarchy strictly above `3 / 2`. -/
example :
    ∃ (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) (f g : Fin (n + 1) → ℝ),
      c ∈ shiftedLinearAndQuadratic ∧ c₀ ∈ shiftedLinearAndQuadratic ∧
      (unionOfPaths q n p c c₀ r).IsWardrop f ∧
      (unionOfPaths q n p c c₀ r).IsFeasible g ∧
      0 < (unionOfPaths q n p c c₀ r).cost g ∧
      3 / 2 * (unionOfPaths q n p c c₀ r).cost g < (unionOfPaths q n p c c₀ r).cost f := by
  refine exists_lt_cost_of_lt_pigouBound_of_inhomogeneous
    (C := shiftedLinearAndQuadratic) ?_ ?_ ?_ isInhomogeneous_shiftedLinearAndQuadratic ?_
  · rintro c (rfl | rfl) x hx
    · linarith
    · exact sq_nonneg x
  · rintro c (rfl | rfl) x hx y hy hxy
    · linarith
    · nlinarith [mem_Ici.1 hx, mem_Ici.1 hy]
  · rintro c (rfl | rfl)
    · exact (continuous_id.add continuous_const).continuousOn
    · exact (continuous_pow 2).continuousOn
  · have hratio : ENNReal.ofReal (3 / 2) < pigouRatio (fun x : ℝ => x ^ 2) 1 (1 / 2) := by
      rw [pigouRatio, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    exact lt_of_lt_of_le hratio
      (pigouRatio_le_pigouBound (Or.inr rfl) zero_le_one (by norm_num))

/-- Boundary witness showing `IsInhomogeneous` is necessary: the homogeneous singleton class
`{fun x => x}` has `¬ IsInhomogeneous` and `pigouBound = 4 / 3`, yet every Wardrop equilibrium of
every game with latencies in `{fun x => x}` is already socially optimal (`cost f ≤ cost g`). -/
example :
    ¬ IsInhomogeneous ({fun x : ℝ => x} : Set (ℝ → ℝ)) ∧
      ENNReal.ofReal (4 / 3) ≤ pigouBound ({fun x : ℝ => x} : Set (ℝ → ℝ)) ∧
      ∀ (K P E : Type) [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (f g : P → ℝ),
        (∀ e, G.latency e ∈ ({fun x : ℝ => x} : Set (ℝ → ℝ))) →
        G.IsWardrop f → G.IsFeasible g → G.cost f ≤ G.cost g := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc, hpos⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact lt_irrefl 0 hpos
  · refine le_of_eq_of_le ?_
      (pigouRatio_le_pigouBound (C := {fun x : ℝ => x}) (x := 1 / 2) rfl zero_le_one (by norm_num))
    norm_num [pigouRatio]
  · intro K P E _ _ _ _ G f g hG hf hg
    have := Fintype.ofFinite E
    have hl : ∀ e x, G.latency e x = x := fun e x => by
      have h := Set.mem_singleton_iff.1 (hG e)
      exact congrFun h x
    have hvi := hf.cost_le_sum_mul_pathLatency hg
    simp only [pathLatency] at hvi
    rw [G.sum_mul_sum_resources g, G.cost_eq_sum_edgeFlow] at hvi
    rw [G.cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
    simp_rw [hl] at hvi ⊢
    have hsq : 0 ≤ ∑ e : E, (G.edgeFlow f e - G.edgeFlow g e) ^ 2 :=
      Finset.sum_nonneg fun e _ => sq_nonneg _
    have hexpand : ∑ e : E, (G.edgeFlow f e - G.edgeFlow g e) ^ 2 =
        (∑ e : E, G.edgeFlow f e * G.edgeFlow f e) -
          2 * (∑ e : E, G.edgeFlow g e * G.edgeFlow f e) +
          ∑ e : E, G.edgeFlow g e * G.edgeFlow g e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith

end CslibFrontierTests.GameTheory.InhomogeneousPigou
