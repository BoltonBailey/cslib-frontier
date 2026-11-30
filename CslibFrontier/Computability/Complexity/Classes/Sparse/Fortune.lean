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
# Fortune's theorem

If a sparse problem is `coNP`-hard under polynomial-time many-one reductions, then `P = NP`
(`Cslib.Complexity.coNPHard.P_eq_NP_of_mem_SPARSE`) [Fortune1979]. This is derived as a corollary
of the bounded truth-table theorem (`Cslib.Complexity.BTT.SAT_mem_P_of_UNSAT`)
[OgiwaraWatanabe1991], [Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992] by
transferring the reduction and sparseness along the target encoding `encB` to
`encB '' S : Set (List Bool)`.

## Main results

* `Cslib.Complexity.Fortune.SAT_mem_P`: if `UNSAT` reduces to a sparse problem, `SAT ∈ P`.
* `Cslib.Complexity.coNPHard.P_eq_NP_of_mem_SPARSE`: **Fortune's theorem**.

## References

* [S. Fortune, *A note on sparse complete sets*][Fortune1979]
* [M. Ogiwara, O. Watanabe, *On polynomial-time bounded truth-table reducibility of NP sets to
  sparse sets*][OgiwaraWatanabe1991]
* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace Fortune

/-- **If `UNSAT` reduces to a sparse problem, then `SAT` is in `P`**, a corollary of
`Cslib.Complexity.BTT.SAT_mem_P_of_UNSAT` [Fortune1979], [OgiwaraWatanabe1991]. -/
theorem SAT_mem_P {β : Type*} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeReducible encCNF encB UNSAT S) : SAT ∈ P encCNF := by
  obtain ⟨f, hf, hfS⟩ := h
  exact BTT.SAT_mem_P_of_UNSAT (image_mem_SPARSE_encBits_iff.mpr hS)
    (PolyTimeReducible.polyTimeBTTReducible
      ⟨fun φ => encB (f φ),
        (ComputableInPolyTime.of_eq (encIn := encB) (encOut := encBits) (f := fun b => encB b)
          fun _ => rfl).comp hf,
        fun φ => (hfS φ).trans encB.injective.mem_set_image.symm⟩)

end Fortune

/-- **Fortune's theorem:** if a sparse problem is `coNP`-hard under polynomial-time many-one
reductions, then `P = NP`, for every encoding of instances [Fortune1979]. -/
theorem coNPHard.P_eq_NP_of_mem_SPARSE {β : Type*} {encB : β ↪ List Bool} {S : Set β}
    (hard : coNPHard encB S) (hS : S ∈ SPARSE encB) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (Fortune.SAT_mem_P hS (hard encCNF UNSAT UNSAT_mem_coNP)) enc

end Cslib.Complexity
