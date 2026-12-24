/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Dichotomy
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse

/-!
# The normal form of `Σ₂`

[Fortnow2026, Section 6]. A problem `A` in `Σ₂ᵖ` is `x ∈ A ⇔ ∃ y, |y| = ℓ (|x|) ∧ f (x, y) ∉ SAT`
for a polynomial `ℓ` and a polynomial-time `f` whose outputs have length bounded by a polynomial
`m` in `|x|`: the universal quantifier is the unsatisfiability of a formula, by the Cook–Levin
theorem.

## Main results

* `Cslib.Complexity.TwoQueries.sigma_two_normal_form`: the normal form.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **The normal form of `Σ₂`** [Fortnow2026, Section 6]. A problem of bit strings in `Σ₂ᵖ` is
`x ∈ A ⇔ ∃ y, |y| = ℓ (|x|) ∧ f (x, y) ∉ SAT`, for a polynomial `ℓ` and a polynomial-time `f` whose
outputs on these `y` have length at most `m (|x|)`. -/
theorem sigma_two_normal_form {A : Set Str} (hA : A ∈ SigmaP 2 encBits) :
    ∃ (ℓ m : Polynomial ℕ) (f : Str × Str → Str),
      ComputableInPolyTime f (encProd encBits encBits) encBits ∧
      (∀ x y, y.length = ℓ.eval x.length → (f (x, y)).length ≤ m.eval x.length) ∧
      ∀ x, x ∈ A ↔ ∃ y, y.length = ℓ.eval x.length ∧ f (x, y) ∉ (encCNF '' SAT : Set Str) := by
  obtain ⟨p, B, hB, rfl⟩ := (mem_SigmaP_succ_iff (k := 1)).mp hA
  rw [PiP_one_eq_coNP] at hB
  obtain ⟨f, hf, hfB⟩ := npComplete_image_SAT.2 (encProd encBits encBits) Bᶜ hB
  obtain ⟨c, d, hbound⟩ := hf.polyBounded_length.exists_le
  refine ⟨p, .C c * (2 * .X + 1 + p + 1) ^ d, f, hf, fun x y hy => ?_, fun x => ?_⟩
  · have := hbound (x, y)
    simp only [length_encProd, encBits_apply, hy] at this
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, encBits_apply,
      Function.comp_apply] using this
  · simp only [Set.mem_ofPred_eq, encBits_apply]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    have h := hfB (x, y)
    simp only [Set.mem_compl_iff] at h
    rw [← not_iff_not, not_not]
    exact h

end Cslib.Complexity.TwoQueries
