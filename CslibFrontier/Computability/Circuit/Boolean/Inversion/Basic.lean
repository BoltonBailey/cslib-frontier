/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Descent ranks

A descent rank increases weakly when the supplied inputs increase, and increases strictly
whenever the target fails to increase. The rank is the invariant used in both directions of
Markov's inversion theorem: a circuit with `k` negations has a rank below `2 ^ k`, and such a
rank permits synthesis with `k` negations ([Jukna2012, §10.2, Theorem 10.5 and Remark 10.6];
originally [Markov1963] for multi-output systems).

## Main definitions

* `Cslib.Circuits.Boolean.IsDescentRank`: a rank separating every target decrease along
  comparable source values.

## References

* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012],
  §10.2, Theorem 10.5 and Remark 10.6, printed pp. 289–290 (with the p. 290 erratum);
  `bool-V7.pdf` pp. 283–284 (PDF pp. 290–291).
* [A. A. Markov, *On the Inversion Complexity of a System of Boolean Functions*][Markov1963]
  (original multi-output theorem; internal locators not verified at the Russian source).
-/

public section

namespace Cslib.Circuits.Boolean

/-- A natural-valued rank that increases with the supplied values, and makes the target
monotone between comparable points of equal rank. Thus every target decrease forces a strict
rank increase. Sources and targets may be vectors or any other preordered types. -/
structure IsDescentRank {X α β : Type*} [Preorder α] [Preorder β]
    (sources : X → α) (target : X → β) (rank : X → ℕ) : Prop where
  /-- Increasing source values cannot decrease the rank. -/
  monotone : ∀ ⦃x y⦄, sources x ≤ sources y → rank x ≤ rank y
  /-- At equal rank, increasing source values cannot decrease the target. -/
  preserves_eq : ∀ ⦃x y⦄, sources x ≤ sources y → rank x = rank y → target x ≤ target y

end Cslib.Circuits.Boolean
