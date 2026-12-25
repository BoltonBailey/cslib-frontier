/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Conjecture
public import CslibFrontier.Computability.Complexity.Reduction.Mitoticity
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction.Nontrivial

/-!
# Splitting NP-complete sets via mitoticity and paddability

Combines the native encoded-carrier equivalence between polynomial-time many-one autoreducibility
and mitoticity and the paddability bridge (`Paddable.polyTimeManyOneAutoreducible`,
`Paddable.polyTimeManyOneMitotic`) from
`CslibFrontier.Computability.Complexity.Reduction.Mitoticity` (crediting
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]) with `NP`-completeness.

Using `NPHard.compl_nonempty` from `CslibFrontier.Computability.Complexity.Reduction.Nontrivial`
(unconditional even when `P = NP`), every `PolyTimeManyOneMitotic`,
`PolyTimeManyOneAutoreducible`, or `Paddable` `NP`-complete set (including `SAT` and `ThreeSAT`
unconditionally, and all `NP`-complete bit-string sets under `BermanHartmanisConjecture`) splits
via a `P`-separator into two disjoint `NP`-complete sets.

## Source and adaptations

Credits the splitting framework of [Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]
(author manuscript, §3; journal pagination unchecked) in the native encoded-carrier multitape model.
In the literature, unconditional splitting for all nontrivial (`|L| ≥ 2` and `|Lᶜ| ≥ 2`)
`NP`-complete sets combines the autoreducibility-to-mitoticity construction with the earlier
theorem of Glaßer, Ogihara, Pavan, Selman, and Zhang that every nontrivial `NP`-complete set is
many-one autoreducible (under `P = NP` a singleton can be `NP`-complete and cannot split; under
`P ≠ NP`, `NPHard.nontrivial_of_P_ne_NP` in `Reduction.Nontrivial` discharges both bounds). Because
that general `NP`-completeness-to-autoreducibility theorem is not formalized here, the splitting
theorems below remain conditional on mitoticity, autoreducibility, paddability, or
`BermanHartmanisConjecture`, leaving unconditional splitting of all nontrivial `NP`-complete sets
open.

## Main results

* `Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneMitotic`,
  `Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneAutoreducible`,
  `Cslib.Complexity.NPComplete.exists_split_of_paddable`,
  `Cslib.Complexity.SAT_exists_split_NPComplete`,
  `Cslib.Complexity.ThreeSAT_exists_split_NPComplete`,
  `Cslib.Complexity.BermanHartmanisConjecture.NPComplete_exists_split`: `P`-separable splitting
  of `NP`-complete sets into two disjoint `NP`-complete sets.

## References

* [K. Ambos-Spies, *P-mitotic sets*][AmbosSpies1984]
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1975]
* [C. Gla{\ss}er, A. Pavan, A. L. Selman, L. Zhang, *Splitting NP-complete
  sets*][GlasserPavanSelmanZhang2008]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-! ### Splitting `NP`-complete sets -/

/-- **A polynomial-time many-one mitotic `NP`-complete set splits via a `P`-separator into two
disjoint `NP`-complete sets.** -/
theorem NPComplete.exists_split_of_polyTimeManyOneMitotic (hA : NPComplete encA A)
    (hmit : PolyTimeManyOneMitotic encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) := by
  obtain ⟨S, hS, ⟨hA1, -⟩, ⟨hA2, -⟩⟩ := hmit
  refine ⟨S, hS,
    ⟨inter_mem_NP hA.1 (P_subset_NP hS), hA.2.trans hA1⟩,
    ⟨Set.sdiff_eq A S ▸ inter_mem_NP hA.1 (P_subset_NP (compl_mem_P hS)), hA.2.trans hA2⟩⟩

/-- **Every polynomial-time many-one autoreducible `NP`-complete set splits via a `P`-separator
into two disjoint `NP`-complete sets** (using `NPHard.compl_nonempty` unconditionally; a
conditional step toward unconditional splitting of nontrivial `NP`-complete sets as in
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]). -/
theorem NPComplete.exists_split_of_polyTimeManyOneAutoreducible (hA : NPComplete encA A)
    (hauto : PolyTimeManyOneAutoreducible encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) :=
  hA.exists_split_of_polyTimeManyOneMitotic (hauto.polyTimeManyOneMitotic hA.2.compl_nonempty)

/-- **Every paddable `NP`-complete set splits via a `P`-separator into two disjoint `NP`-complete
sets** (derived from `Paddable.polyTimeManyOneMitotic` and `NPHard.compl_nonempty`). -/
theorem NPComplete.exists_split_of_paddable (hA : NPComplete encA A) (hpad : Paddable encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) :=
  hA.exists_split_of_polyTimeManyOneMitotic (hpad.polyTimeManyOneMitotic hA.2.compl_nonempty)

/-- `SAT` is polynomial-time many-one autoreducible. -/
theorem SAT_polyTimeManyOneAutoreducible : PolyTimeManyOneAutoreducible encCNF SAT :=
  SAT_paddable.polyTimeManyOneAutoreducible

/-- `SAT` is polynomial-time many-one mitotic. -/
theorem SAT_polyTimeManyOneMitotic : PolyTimeManyOneMitotic encCNF SAT :=
  SAT_paddable.polyTimeManyOneMitotic CookLevin.SAT_npComplete.2.compl_nonempty

/-- **`SAT` splits unconditionally via a `P`-separator into two disjoint `NP`-complete sets.** -/
theorem SAT_exists_split_NPComplete :
    ∃ S ∈ P encCNF, NPComplete encCNF (SAT ∩ S) ∧ NPComplete encCNF (SAT \ S) :=
  CookLevin.SAT_npComplete.exists_split_of_polyTimeManyOneMitotic SAT_polyTimeManyOneMitotic

/-- `ThreeSAT` is polynomial-time many-one autoreducible. -/
theorem ThreeSAT_polyTimeManyOneAutoreducible : PolyTimeManyOneAutoreducible encCNF ThreeSAT :=
  ThreeSAT_paddable.polyTimeManyOneAutoreducible

/-- `ThreeSAT` is polynomial-time many-one mitotic. -/
theorem ThreeSAT_polyTimeManyOneMitotic : PolyTimeManyOneMitotic encCNF ThreeSAT :=
  ThreeSAT_paddable.polyTimeManyOneMitotic ThreeSAT_npComplete.2.compl_nonempty

/-- **`ThreeSAT` splits unconditionally via a `P`-separator into two disjoint `NP`-complete
sets.** -/
theorem ThreeSAT_exists_split_NPComplete :
    ∃ S ∈ P encCNF, NPComplete encCNF (ThreeSAT ∩ S) ∧ NPComplete encCNF (ThreeSAT \ S) :=
  ThreeSAT_npComplete.exists_split_of_polyTimeManyOneMitotic ThreeSAT_polyTimeManyOneMitotic

/-- Under the Berman–Hartmanis conjecture, every `NP`-complete bit-string set is polynomial-time
many-one autoreducible, mitotic, and splits via a `P`-separator into two disjoint `NP`-complete
sets. -/
theorem BermanHartmanisConjecture.NPComplete_exists_split (hBH : BermanHartmanisConjecture)
    {L : Set (List Bool)} (hL : NPComplete encBits L) :
    PolyTimeManyOneAutoreducible encBits L ∧ PolyTimeManyOneMitotic encBits L ∧
      ∃ S ∈ P encBits, NPComplete encBits (L ∩ S) ∧ NPComplete encBits (L \ S) := by
  have hpad : Paddable encBits L := (bermanHartmanisConjecture_iff_paddable.mp hBH) L hL
  have hauto := hpad.polyTimeManyOneAutoreducible
  have hmit := hauto.polyTimeManyOneMitotic hL.2.compl_nonempty
  exact ⟨hauto, hmit, hL.exists_split_of_polyTimeManyOneMitotic hmit⟩

end Cslib.Complexity
