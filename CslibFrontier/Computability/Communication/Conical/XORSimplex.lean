/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.XORRelaxation

/-!
# The assignment simplex for Max 3-XOR

The full simplex of distributions on assignments gives a common linear program for all
instances. A linear objective takes the expected score under the distribution, and hence
has the same maximum as the score over Boolean assignments.

## Main results

* `exists_xor_relaxation` gives a relaxation with `2 ^ N` inequalities and one equation.
  It works even for approximation factor one.
-/

public section

namespace Cslib.Communication.Conical

open Finset Matrix

/-- The assignment simplex gives a common relaxation with one nonnegativity constraint
per assignment, for every approximation factor at least one. -/
theorem exists_xor_relaxation (N : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ P : Set ((Fin N → Bool) → ℝ), ∃ V : (Fin N → Bool) → (Fin N → Bool) → ℝ,
      IsXORRelaxation P V r ∧ HasExtendedFormulation P (2 ^ N) := by
  let P := {z : (Fin N → Bool) → ℝ | 0 ≤ z ∧ ∑ y, z y = 1}
  refine ⟨P, fun y => Pi.single y 1, ⟨?_, ?_⟩, ?_⟩
  · intro y
    exact ⟨Pi.single_nonneg.mpr zero_le_one, by simp⟩
  · intro M _ T _ b
    refine ⟨score T b, 0, fun y => by rw [add_zero, dotProduct_single_one], ?_⟩
    obtain ⟨y, _, hy⟩ := exists_max_image univ (score T b) univ_nonempty
    have hnonneg : 0 ≤ score T b y := expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
    intro z hz
    refine ⟨y, le_trans ?_ (le_mul_of_one_le_left hnonneg hr)⟩
    rw [add_zero, dotProduct]
    calc
      _ ≤ ∑ x, score T b y * z x :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hy x hx) (hz.1 x)
      _ = score T b y := by rw [← mul_sum, hz.2, mul_one]
  · have h : IsExtendedFormulation P (-1 : Matrix (Fin N → Bool) _ ℝ)
        (0 : Matrix _ (Fin 0) ℝ) 0
        (of fun _ : Unit => 1) 0 1 := by
      intro z
      simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, neg_nonpos]
      exact ⟨fun hz => ⟨0, hz.1, funext fun _ => (one_dotProduct z).trans hz.2⟩,
        fun ⟨_, hz, he⟩ => ⟨hz, (one_dotProduct z).symm.trans (congrFun he ())⟩⟩
    simpa using h.hasExtendedFormulation

end Cslib.Communication.Conical
