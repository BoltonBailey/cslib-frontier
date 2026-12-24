/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# The win-win lemma

[Fortnow2026, Section 5, Lemma 10]. Let `R` be a sound proof system for unsatisfiability and `M` a
deterministic polynomial-space machine. For a fixed `d`, a polynomial-time algorithm with `NP`
requests, given an input `x`, a bound `h` and a power of two `L = 2 ^ ℓ` with
`h ^ d ≤ L ≤ h ^ (2 d)`, outputs one of: the value `M (x)`, a gap of `R` (an unsatisfiable formula
without a proof) of length at least `h`, or a string of `L` bits that is not the truth table of any
circuit of size `⌊h ^ (1/4)⌋`.

This file states the lemma as a proposition, `WinWin`, without proving it. The Section 6
assembly step in `SigmaTwoCollapse.lean`
(`Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin`,
`Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_pnpCollapse_of_winWin`) takes `WinWin` as a
hypothesis, while Theorem 1 of [Fortnow2026] itself remains open.

## Main definitions

* `Cslib.Complexity.TwoQueries.WinWin`: **Lemma 10** of [Fortnow2026].

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **Lemma 10 (the win-win lemma)** [Fortnow2026, Section 5]. For every sound proof system `E` for
unsatisfiability (a problem in `NP` that contains no satisfiable formula) and every problem `A` in
`PSPACE` there is `d₀` such that, for every `d ≥ d₀`, a polynomial-time algorithm with requests to
`SAT` and a polynomial `hmin` have the following property. On an instance `x`, a number `h` (in
unary) of at least `hmin (|x|)` and `ℓ` (in unary) with `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d)` it outputs
`(false, v, _)` with `v` the answer to `x ∈ A`, or `(true, false, u)` with `u` a gap of `E` (neither
satisfiable nor in `E`) of length at least `h`, or `(true, true, z)` with `z` of `2 ^ ℓ` bits and no
circuit of size `t` with `t ^ 4 ≤ h` (that is, of size `⌊h ^ (1/4)⌋`) having the truth table `z`.

The gap has length at least `h`, where the paper has exactly `h`: the lower bound is what Section 6
uses, and the exact length is not formalized. The lemma is recorded as a proposition. -/
def WinWin : Prop :=
  ∀ E : Set Str, E ∈ NP encBits → (∀ u ∈ E, u ∉ (encCNF '' SAT : Set Str)) →
    ∀ A : Set Str, A ∈ PSPACE encBits →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ (hmin : Polynomial ℕ) (alg : Str × ℕ × ℕ → Bool × Bool × Str),
        ComputableInPolyTimeWithOracle (encCNF '' SAT : Set Str) alg
          (encProd encBits (encProd encUnary encUnary))
          (encProd encBool (encProd encBool encBits)) ∧
        ∀ (x : Str) (h ℓ : ℕ), hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
          ∀ (o₁ o₂ : Bool) (u : Str), alg (x, h, ℓ) = (o₁, o₂, u) →
            (o₁ = false → (o₂ = true ↔ x ∈ A)) ∧
            (o₁ = true → o₂ = false → h ≤ u.length ∧ u ∉ (encCNF '' SAT : Set Str) ∧ u ∉ E) ∧
            (o₁ = true → o₂ = true → u.length = 2 ^ ℓ ∧ ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t u)

end Cslib.Complexity.TwoQueries
