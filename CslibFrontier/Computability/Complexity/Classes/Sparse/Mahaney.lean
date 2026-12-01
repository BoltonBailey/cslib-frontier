/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Sparse.BoundedTruthTable
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# Mahaney's theorem

If a sparse problem is `NP`-hard under polynomial-time many-one reductions, then `P = NP`
(`Cslib.Complexity.NPHard.P_eq_NP_of_mem_SPARSE`) [Mahaney1982]. This is derived as a corollary of
the bounded truth-table theorem (`Cslib.Complexity.BTT.SAT_mem_P`) [OgiwaraWatanabe1991],
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992] by transferring the reduction
and sparseness along the target encoding `encB` to `encB '' S : Set (List Bool)`.

## Main results

* `Cslib.Complexity.Mahaney.SAT_mem_P`: if `SAT` reduces to a sparse problem, `SAT ∈ P`.
* `Cslib.Complexity.NPHard.P_eq_NP_of_mem_SPARSE`: **Mahaney's theorem**.

## References

* [S. R. Mahaney, *Sparse complete sets for NP: Solution of a conjecture of Berman and
  Hartmanis*][Mahaney1982]
* [M. Ogiwara, O. Watanabe, *On polynomial-time bounded truth-table reducibility of NP sets to
  sparse sets*][OgiwaraWatanabe1991]
* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace Mahaney

/-- **If `SAT` reduces to a sparse problem, then `SAT` is in `P`**, a corollary of
`Cslib.Complexity.BTT.SAT_mem_P` [Mahaney1982], [OgiwaraWatanabe1991]. -/
theorem SAT_mem_P {β : Type*} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeReducible encCNF encB SAT S) : SAT ∈ P encCNF := by
  obtain ⟨f, hf, hfS⟩ := h
  exact BTT.SAT_mem_P (image_mem_SPARSE_encBits_iff.mpr hS)
    (PolyTimeReducible.polyTimeBTTReducible
      ⟨fun φ => encB (f φ),
        (ComputableInPolyTime.of_eq (encIn := encB) (encOut := encBits) (f := fun b => encB b)
          fun _ => rfl).comp hf,
        fun φ => (hfS φ).trans encB.injective.mem_set_image.symm⟩)

end Mahaney

/-- **Mahaney's theorem:** if a sparse problem is `NP`-hard under polynomial-time many-one
reductions, then `P = NP`, for every encoding of instances [Mahaney1982]. -/
theorem NPHard.P_eq_NP_of_mem_SPARSE {β : Type*} {encB : β ↪ List Bool} {S : Set β}
    (hard : NPHard encB S) (hS : S ∈ SPARSE encB) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (Mahaney.SAT_mem_P hS (hard encCNF SAT SAT.mem_NP)) enc

end Cslib.Complexity
