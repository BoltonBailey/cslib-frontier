/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.AllCharacteristics
public import CslibFrontier.Computability.BranchingProgram.Algebraic
public import CslibFrontier.Computability.Circuit.Probabilistic
import CslibFrontier.Computability.BranchingProgram.AlgebraicArithmetic

/-!
# Read-once algebraic branching programs and probabilistic circuits, from the case bounds

This file does not prove Corollaries 4 and 5 of the manuscript of #8623
[Anonymous][Anonymous2026MonotoneCNF]. It proves the step that transfers the `2 ^ (N ^ δ)` bound of
`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds` to two more models, through the
linear-size simulations by syntactically multilinear circuits of Section 10:

* syntactic read-once algebraic branching programs agreeing with the incidence-graph 2-CNF on the
  cube (`Cslib.BranchingPrograms.ABP.exists_syntacticallyMultilinear`, `2 + 6 s` gates for `s`
  edges): `Cslib.Circuits.IncidenceCNF.exists_rpow_le_edgeCount_of_bounds`;
* decomposable probabilistic circuits computing a nonzero multiple of the 2-CNF on the cube, with
  weights of either sign (`Cslib.Circuits.Probabilistic.exists_syntacticallyMultilinear`, `5 s + 2`
  gates for `s` units):
  `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_probabilistic_of_bounds`.

Like `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`, both assume the bound of the ports
case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the dictionary bound of the no-ports case
(`Cslib.Circuits.NoPortsDictionaryBound`) over an infinite field `K` containing the field of the
model. These are steps of the proof of Theorem 1. For an infinite field without library field
ports, the no-ports bound is proved in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`; the ports case remains open
under #8623. The conclusions also differ from the corollaries: they
give some `δ > 0` rather than every `δ` below the exponent of Theorem 1, and the probabilistic bound
counts units where Corollary 5 counts edges.

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_edgeCount_of_bounds`: a step of Corollary 4.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_probabilistic_of_bounds`: a step of
  Corollary 5.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Corollaries 4 and 5 and Section 10][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter

/-- **Read-once algebraic branching programs, from either case bound.** This is not Corollary 4 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K` containing `F`, the
Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`), steps of the proof
of Theorem 1 (the no-ports bound is proved for an infinite field without library field ports in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`, and the ports case remains
open under #8623), and it gives some `δ > 0` rather than every `δ` below the exponent of Theorem 1.
From either, for some `δ > 0` and every large `n`, a syntactic read-once algebraic branching
program over `F` agreeing on the cube with the 2-CNF on `N = n + n (n - 1) / 2` bits, with `s`
edges, has `2 ^ (N ^ δ) ≤ 2 + 6 s`. Each path may read the coordinates in its own order. -/
theorem exists_rpow_le_edgeCount_of_bounds (F K : Type) [Field F] [Field K] [Algebra F K]
    [Infinite K] (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}
      (P : BranchingPrograms.ABP F (n + n.choose 2) k), P.IsReadOnce → P.AgreesWith (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 6 * P.edgeCount := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bounds F K h
  refine ⟨δ, hδ, h.mono fun n hn k P hP hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := P.exists_syntacticallyMultilinear hP hf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Decomposable probabilistic circuits, from either case bound.** This is not Corollary 5 of
[Anonymous][Anonymous2026MonotoneCNF]: it assumes, for an infinite field `K` containing `F`, the
Hamiltonian cycle bound of the ports case (`Cslib.Circuits.IncidenceCNF.PortsHCBound`) or the
dictionary bound of the no-ports case (`Cslib.Circuits.NoPortsDictionaryBound`), steps of the proof
of Theorem 1 (the no-ports bound is proved for an infinite field without library field ports in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`, and the ports case remains
open under #8623); it gives some `δ > 0` rather than every `δ` below the exponent of Theorem 1; and
it counts units where the corollary counts edges. From either,
for some `δ > 0` and every large `n`, a decomposable probabilistic circuit over `F` with `s` units
computing on the cube a nonzero multiple `k` of the 2-CNF on `N = n + n (n - 1) / 2` bits has
`2 ^ (N ^ δ) ≤ 5 s + 2`. The weights may have either sign. The manuscript states it over the reals,
where `K = F = ℝ`. -/
theorem exists_rpow_le_size_of_probabilistic_of_bounds (F K : Type) [Field F] [Field K]
    [Algebra F K] [Infinite K] (h : PortsHCBound K ∨ NoPortsDictionaryBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ c : Circuit (Probabilistic.signature F) (n + n.choose 2) 1,
        c.program.IsDecomposableAt (· = .mul) → ∀ k : F, k ≠ 0 →
          (∀ x, c.eval (Probabilistic.interpretation F) (BitString.bitPoint x) 0 =
            k * BitString.bitVal F (fn n x)) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 5 * c.size + 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size_of_bounds F K h
  refine ⟨δ, hδ, h.mono fun n hn c hc k hk hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := Probabilistic.exists_syntacticallyMultilinear hc hk hf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

end Cslib.Circuits.IncidenceCNF
