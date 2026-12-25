/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction.TruthTable.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Hemachandra's theorem: `P^{NP[O(log n)]} = P^{NP}_{tt}`

Formalizes the truth-table oracle class `P^{NP}_{tt}` (`Cslib.Complexity.PNPtt`), defined directly
from polynomial-time truth-table reducibility (`Cslib.Complexity.PolyTimeTruthTableReducible`), and
proves **Hemachandra's theorem** `P^{NP[O(log n)]} = P^{NP}_{tt}`
(`Cslib.Complexity.PNPLog_eq_PNPtt`) [Hemachandra1989] [BussHay1991] [Wagner1990]
[HemaspaandraOgihara2002, Section 1.2].

1. **List-based parallel queries equal truth-table reducibility
   (`Cslib.Complexity.PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible`):**
   For every oracle language `A : Set (List Bool)` and instance encoding `enc`, generating a
   polynomial-time list of query words (`Cslib.Complexity.PWithParallelQueries A enc`) is equivalent
   to generating a unary query count `r` and indexed query map `q`
   (`Cslib.Complexity.PolyTimeTruthTableReducible enc encBits · A`): a list generator supplies
   `r a = (gen a).length` and `q (a, i) = (gen a).getD i []`, while `(r, q)` tabulates
   `(List.range (r a)).map (fun i => q (a, i))`.
2. **Hemachandra's theorem (`Cslib.Complexity.PNPLog_eq_PNPtt`):**
   Combining the model bridge with the Buss–Hay collapse
   (`Cslib.Complexity.PNPLog_eq_PNPParallel`) gives `PNPLog enc = PNPtt enc` unconditionally over
   every instance encoding `enc`.
3. **Complete-oracle and `SAT` characterizations:**
   Through Cook–Levin (`Cslib.Complexity.CookLevin.SAT_npComplete`) and truth-table transitivity
   (`Cslib.Complexity.PolyTimeTruthTableReducible.trans`), `PNPLog enc` coincides with the problems
   truth-table reducible to any `NP`-complete language `B` under any encoding `encB`
   (`Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete`), and in particular
   to `SAT` (`Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT`) [BussHay1991].
   Query-preserving oracle monotonicity
   (`Cslib.Complexity.PolyTimeReducible.PWithOracleQueries_subset`)
   likewise collapses `PNPLog enc` to `O(log n)` adaptive queries to any single bitstring
   `NP`-complete oracle (`Cslib.Complexity.PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete`), and
   `PNPLog` is closed under polynomial-time truth-table reductions
   (`Cslib.Complexity.PolyTimeTruthTableReducible.mem_PNPLog`).

## Main definitions

* `Cslib.Complexity.PNPtt`: `P^{NP}_{tt}`, the class of problems polynomial-time truth-table
  reducible to some oracle language in `NP encBits`.

## Main results

* `Cslib.Complexity.PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible`: for every oracle
  language `A`, list-generated parallel queries coincide with polynomial-time truth-table
  reducibility to `A`.
* `Cslib.Complexity.PNPLog_eq_PNPtt`: **Hemachandra's theorem**, `P^{NP[O(log n)]} = P^{NP}_{tt}`.
* `Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete`,
  `Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT`: `P^{NP[O(log n)]}` equals
  polynomial-time truth-table reducibility to any `NP`-complete problem, and in particular to `SAT`.
* `Cslib.Complexity.PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete`: `P^{NP[O(log n)]}` equals
  `O(log n)` adaptive queries to any single bitstring `NP`-complete oracle.
* `Cslib.Complexity.PolyTimeTruthTableReducible.mem_PNPLog`: `P^{NP[O(log n)]}` is closed under
  polynomial-time truth-table reductions.

## References

* [S. R. Buss, L. Hay, *On Truth-Table Reducibility to SAT*][BussHay1991]
* [L. A. Hemachandra, *The Strong Exponential Hierarchy Collapses*][Hemachandra1989]
* [L. A. Hemaspaandra, M. Ogihara, *The Complexity Theory Companion*, Section
  1.2][HemaspaandraOgihara2002]
* [K. W. Wagner, *Bounded Query Classes*][Wagner1990]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

variable {α β : Type}

/-- **`P^{NP}_{tt}`**: problems polynomial-time truth-table reducible to some oracle language
in `NP encBits`. -/
@[expose] def PNPtt (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, {L | PolyTimeTruthTableReducible enc encBits L A}

/-- Membership in `PNPtt enc` unfolds to existence of an `NP encBits` oracle language to which `L`
is polynomial-time truth-table reducible. -/
theorem mem_PNPtt {enc : α ↪ List Bool} {L : Set α} :
    L ∈ PNPtt enc ↔ ∃ A ∈ NP encBits, PolyTimeTruthTableReducible enc encBits L A := by
  simp only [PNPtt, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- **Parallel-query and truth-table equivalence**: for every oracle language `A : Set (List Bool)`
and encoding `enc`, deciding a language with one polynomial-time list-generated round of parallel
queries to `A` coincides with polynomial-time truth-table reducibility to `A`. -/
theorem PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible
    (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithParallelQueries A enc = {L | PolyTimeTruthTableReducible enc encBits L A} := by
  classical
  ext L
  constructor
  · rintro ⟨gen, dec, hgen, hdec, hLspec⟩
    refine ⟨fun a => (gen a).length, fun x => (gen x.1).getD x.2 [], dec,
      ⟨by polytime, by polytime, hdec⟩, fun a => ?_⟩
    have hans : truthTableAnswers ((fun x : α × ℕ => (gen x.1).getD x.2 []) ⁻¹' A)
        (fun a => (gen a).length) a = (gen a).map fun q => decide (q ∈ A) := by
      refine List.ext_getElem (by simp [truthTableAnswers]) fun i _ hi₂ => ?_
      simp only [List.length_map] at hi₂
      simp only [truthTableAnswers, List.getElem_ofFn, Set.mem_preimage, List.getElem_map,
        List.getD_eq_getElem _ _ hi₂]
    rw [hLspec a, hans]
  · rintro ⟨r, q, d, ⟨hr, hq, hd⟩, hLspec⟩
    refine ⟨fun a => (List.range (r a)).map fun i => q (a, i), d,
      by polytime, hd, fun a => ?_⟩
    rw [hLspec a, truthTableAnswers_eq_map_range, List.map_map]
    rfl

/-- **Hemachandra's theorem (`P^{NP[O(log n)]} = P^{NP}_{tt}`):** polynomial time with `O(log n)`
adaptive `NP` queries coincides with polynomial-time truth-table reducibility to `NP`
[Hemachandra1989] [BussHay1991] [Wagner1990] [HemaspaandraOgihara2002, Section 1.2]. -/
theorem PNPLog_eq_PNPtt (enc : α ↪ List Bool) : PNPLog enc = PNPtt enc := by
  rw [PNPLog_eq_PNPParallel]
  exact Set.iUnion₂_congr fun A _ =>
    PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible A enc

/-- **`P^{NP[O(log n)]}` equals truth-table reducibility to any `NP`-complete problem:** for any
`NP`-complete problem `B` under any encoding `encB`, `PNPLog enc` is the set of problems
polynomial-time truth-table reducible to `B`. -/
theorem PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete
    {encB : β ↪ List Bool} {B : Set β} (hB : NPComplete encB B) (enc : α ↪ List Bool) :
    PNPLog enc = {L | PolyTimeTruthTableReducible enc encB L B} := by
  rw [PNPLog_eq_PNPtt]
  ext L
  rw [mem_PNPtt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, hLA⟩
    exact hLA.trans (hB.2 encBits A hA).polyTimeTruthTableReducible
  · intro hLB
    have hSAT : PolyTimeReducible encB encBits B (encCNF '' SAT) :=
      (CookLevin.SAT_npHard encB B hB.1).trans
        ⟨encCNF, .of_eq fun _ => rfl, fun φ => encCNF.injective.mem_set_image.symm⟩
    exact ⟨encCNF '' SAT, image_SAT_mem_NP, hLB.trans hSAT.polyTimeTruthTableReducible⟩

/-- **`P^{NP[O(log n)]}` equals truth-table reducibility to `SAT`** [BussHay1991]: a problem lies
in `PNPLog enc` if and only if it is polynomial-time truth-table reducible to `SAT`. -/
theorem PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT (enc : α ↪ List Bool) :
    PNPLog enc = {L | PolyTimeTruthTableReducible enc encCNF L SAT} :=
  PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete CookLevin.SAT_npComplete enc

/-- **`P^{NP[O(log n)]}` with a single `NP`-complete oracle:** for any bitstring `NP`-complete
oracle `B`, `PNPLog enc` coincides with `O(log n)` adaptive queries to `B` alone. -/
theorem PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete
    {B : Set (List Bool)} (hB : NPComplete encBits B) (enc : α ↪ List Bool) :
    PNPLog enc = ⋃ c : ℕ, PWithOracleQueries B (fun n => c * Nat.log 2 n + c) enc := by
  ext L
  simp only [mem_PNPLog, Set.mem_iUnion]
  exact ⟨fun ⟨A, hA, c, hL⟩ => ⟨c, (hB.2 encBits A hA).PWithOracleQueries_subset enc hL⟩,
    fun ⟨c, hL⟩ => ⟨B, hB.1, c, hL⟩⟩

/-- **`P^{NP[O(log n)]}` is closed under polynomial-time truth-table reductions** (`P^{Θ₂P}_{tt} =
Θ₂P`): if `L` truth-table reduces to `B ∈ PNPLog encB`, then `L ∈ PNPLog encA`. -/
theorem PolyTimeTruthTableReducible.mem_PNPLog
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hLB : PolyTimeTruthTableReducible encA encB L B) (hB : B ∈ PNPLog encB) :
    L ∈ PNPLog encA := by
  rw [PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT] at hB ⊢
  exact hLB.trans hB

end Cslib.Complexity
