/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The removal property

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open Cslib.Probability

variable {X Y : Type}

/-- **Definition 3.3.** Draw `y` from `μ` and then `x` from `C y`, and regard the possible pairs as
the edges of a weighted bipartite graph. If the edges between `A` and `B` have weight `θ`, then they
can be covered by vertices of weight `c₁ θ ^ c₂`. -/
def HasRemoval [Fintype Y] (μ : PMF Y) (C : Y → PMF X) (c₁ c₂ : ℝ) : Prop :=
  ∀ (A : Set X) (B : Set Y), ∃ (A₀ : Set X) (B₀ : Set Y),
    (∀ y ∈ μ.support, ∀ x ∈ (C y).support, x ∈ A → y ∈ B → x ∈ A₀ ∨ y ∈ B₀) ∧
    ((μ.bind C).toOuterMeasure A₀).toReal + (μ.toOuterMeasure B₀).toReal ≤
      c₁ * (PMF.expect μ fun y => ((C y).toOuterMeasure {x | x ∈ A ∧ y ∈ B}).toReal) ^ c₂

end MonotoneMatching

end Cslib.CryptoNotes
