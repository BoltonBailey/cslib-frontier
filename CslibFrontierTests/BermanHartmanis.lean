/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Conjecture
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.GraphProblems
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.NatPadding
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.NumberSetProblems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for the Berman–Hartmanis isomorphism theory

* A concrete use of the polynomial-time Cantor–Schröder–Bernstein theorem: words of even length
  and words of odd length are polynomial-time isomorphic, through `true :: w` and `List.tail`.
* A positive and a negative instance of paddability: the words of even length are paddable, a
  nonempty finite language is not.
* Concrete runs of the SAT padding: the padding clause, read-back, and the preservation of
  satisfiability on a satisfiable and an unsatisfiable formula.
* Client use of the SAT-variant isomorphisms through transitivity.
* Positive-number padding via `Paddable.of_nat` and client uses of the number and set
  isomorphisms.
* Concrete runs of the graph padding, with the boundary case that explains the undeclared vertex,
  and client use of the graph and cross-family isomorphisms.
-/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace CslibFrontierTests.BermanHartmanis

/-! ### Cantor–Schröder–Bernstein on a concrete pair of languages -/

theorem computableInPolyTime_cons_true :
    ComputableInPolyTime (fun w : List Bool => true :: w) encBits encBits :=
  (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
    ComputableInPolyTime.id')

theorem computableInPolyTime_tail : ComputableInPolyTime List.tail encBits encBits :=
  ComputableInPolyTime.bitsTail

/-- Words of even length. -/
def EvenWords : Set (List Bool) := {w | Even w.length}

/-- Words of odd length. -/
def OddWords : Set (List Bool) := {w | Odd w.length}

/-- Prepending `true` is a length-increasing invertible one-one reduction between even-length
and odd-length words, in either direction. -/
theorem consTrue_reduces (A B : Set (List Bool))
    (h : ∀ w : List Bool, w ∈ A ↔ (true :: w) ∈ B) :
    PolyTimeInvertibleLengthIncreasingOneOneReducible encBits encBits A B :=
  ⟨fun w => true :: w, ⟨List.tail, computableInPolyTime_cons_true, computableInPolyTime_tail,
    fun _ => rfl, fun w => by simp only [encBits_apply, List.length_cons, Nat.lt_add_one]⟩, h⟩

/-- Even-length and odd-length words are polynomial-time isomorphic, by the polynomial-time
Cantor–Schröder–Bernstein theorem: neither `true :: ·` is onto, but the chain construction still
produces a bijection. -/
theorem polyTimeIsomorphic_even_odd : PolyTimeIsomorphic encBits encBits EvenWords OddWords :=
  (consTrue_reduces _ _ fun w => by
      simp only [EvenWords, OddWords, Set.mem_ofPred_eq, List.length_cons, Nat.odd_add_one,
        Nat.not_odd_iff_even]).polyTimeIsomorphic
    (consTrue_reduces _ _ fun w => by
      simp only [EvenWords, OddWords, Set.mem_ofPred_eq, List.length_cons, Nat.even_add_one,
        Nat.not_even_iff_odd])

/-- The isomorphism produced by `polyTime_schroeder_bernstein` is either `true :: ·` or the
inverse of `true :: ·` at every word, so on the empty word, which has no preimage, it is
`[true]`. -/
example : ∃ e : List Bool ≃ List Bool, e [] = [true] := by
  obtain ⟨e, -, he⟩ := polyTime_schroeder_bernstein computableInPolyTime_cons_true
    computableInPolyTime_tail computableInPolyTime_cons_true computableInPolyTime_tail
    (fun _ => rfl) (fun _ => rfl) (fun w => by simp only [encBits_apply, List.length_cons,
      Nat.lt_add_one]) (fun w => by simp only [encBits_apply, List.length_cons, Nat.lt_add_one])
  refine ⟨e, ?_⟩
  rcases he [] with h | h
  · exact h
  · exact absurd h (List.cons_ne_nil _ _)

/-! ### Paddability: a positive and a negative instance -/

/-- The words of even length are paddable: append the doubled framed padding,
`delimit y ++ delimit y`, whose length is even. -/
theorem evenWords_paddable : Paddable encBits EvenWords := by
  refine ⟨fun w y => delimit y ++ delimit y ++ w, fun w => undelimit w, ?_,
    ComputableInPolyTime.undelimit, fun w y => by simp only [List.append_assoc,
      undelimit_delimit_append], fun w y => ?_⟩
  · have hy : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.2)
        (encProd encBits encBits) encBits :=
      ComputableInPolyTime.delimit.comp (ComputableInPolyTime.snd encBits encBits)
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hy hy)
      (ComputableInPolyTime.fst encBits encBits)
  · simp only [EvenWords, Set.mem_ofPred_eq, List.length_append, length_delimit]
    constructor
    · intro h
      rcases h with ⟨k, hk⟩
      exact ⟨k - (2 * y.length + 1), by omega⟩
    · intro h
      rcases h with ⟨k, hk⟩
      exact ⟨k + (2 * y.length + 1), by omega⟩

/-- A nonempty finite language is not paddable: padding a member is injective in the padding. -/
example : ¬Paddable encBits ({[]} : Set (List Bool)) := fun h =>
  (h.infinite ⟨[], rfl⟩) (Set.finite_singleton [])

/-- Padding the empty language is possible; together with the previous example, paddability
distinguishes `∅` from `{[]}`. -/
example : Paddable encBits (∅ : Set (List Bool)) :=
  ⟨fun _ y => y, id, ComputableInPolyTime.snd encBits encBits, ComputableInPolyTime.id',
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-! ### Concrete runs of the SAT padding -/

/-- Padding with `[true, false]` prepends the tautological clause on variable `5 = 0b101`. -/
example :
    SAT.pad [[(0, true)]] [true, false] = [[(5, true), (5, false), (5, true)], [(0, true)]] := by
  decide

/-- The padding is read back from the first clause. -/
example : SAT.unpad (SAT.pad [[(0, true)], [(1, false)]] [false, false, true, true, false]) =
    [false, false, true, true, false] := by
  decide

/-- A satisfiable formula stays satisfiable after padding. -/
example : SAT.pad [[(0, true)]] [true] ∈ SAT :=
  (SAT.satisfiable_pad _ _).2 ⟨fun _ => true, rfl⟩

/-- The empty clause stays unsatisfiable after padding. -/
example : SAT.pad [[]] [false, true] ∉ SAT := fun h =>
  absurd ((SAT.satisfiable_pad _ _).1 h) fun ⟨σ, hσ⟩ => by simp at hσ

/-- A width-four clause is not in `ThreeSAT`, and padding cannot change that. -/
example : SAT.pad [[(0, true), (1, true), (2, true), (3, true)]] [] ∉ ThreeSAT := fun h =>
  absurd (h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-! ### Clients of the SAT-variant isomorphisms -/

/-- `ThreeSAT` and `NAEThreeSAT` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encCNF encCNF ThreeSAT NAEThreeSAT :=
  polyTimeIsomorphic_SAT_ThreeSAT.symm.trans polyTimeIsomorphic_SAT_NAEThreeSAT

/-- `ThreeSAT ∈ P ↔ ExactThreeSAT ∈ P`, from the isomorphisms. -/
example : ThreeSAT ∈ P encCNF ↔ ExactThreeSAT ∈ P encCNF :=
  (polyTimeIsomorphic_SAT_ThreeSAT.symm.trans polyTimeIsomorphic_SAT_ExactThreeSAT).mem_P_iff

/-- `UNSAT` is paddable, and so is its word language read through the formula decoder. -/
example : Paddable encBits (cnfDecoder.decode ⁻¹' UNSAT) :=
  UNSAT_paddable.preimage_decode cnfDecoder

/-- The typed and word models of `SAT` are polynomial-time isomorphic. -/
example : PolyTimeIsomorphic encCNF encBits SAT (cnfDecoder.decode ⁻¹' SAT) :=
  SAT_paddable.polyTimeIsomorphic_preimage_decode cnfDecoder

/-- Under the Berman–Hartmanis conjecture, `NAEThreeSAT` is not in `P`. -/
example (h : BermanHartmanisConjecture) : NAEThreeSAT ∉ P encCNF := fun hN =>
  h.SAT_notMem_P (polyTimeIsomorphic_SAT_NAEThreeSAT.mem_P_iff.2 hN)

/-- The conjecture hypothesis applies directly to particular `NP`-complete word languages. -/
example (h : BermanHartmanisConjecture) :
    PolyTimeIsomorphic encBits encBits (cnfDecoder.decode ⁻¹' SAT)
      (cnfDecoder.decode ⁻¹' ThreeSAT) :=
  h _ _ (CookLevin.SAT_npComplete.preimage_decode cnfDecoder)
    (ThreeSAT_npComplete.preimage_decode cnfDecoder)

/-! ### Positive-number padding and clients of the number and set isomorphisms -/

/-- Positive-number padding applies `Paddable.of_nat` to languages where a positive prepended
element cannot collide with membership (here `0 ∈ l`), while prepending `0` would turn a
non-member into a member. -/
example : Paddable (encList encNat) {l : List ℕ | 0 ∈ l} :=
  .of_nat (pad := fun l n => n :: l) (unpad := fun l => l.headD 0)
    ((ComputableInPolyTime.cons encNat).comp (.pair (.snd _ _) (.fst _ _)))
    (ComputableInPolyTime.listHeadDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0))
    (fun _ _ _ => rfl) fun l n hn => by
      simp [Set.mem_ofPred_eq, Nat.ne_of_gt hn, eq_comm]

/-- Prepending `0` turns `[1] ∉ {l | 0 ∈ l}` into a member, showing positivity in
`Paddable.of_nat` is needed for this padding. -/
example : (0 : ℕ) ∉ ([1] : List ℕ) ∧ (0 : ℕ) ∈ (0 :: [1] : List ℕ) := by
  decide

/-- `SubsetSum` is infinite by paddability, witnessed from a concrete member. -/
example : SubsetSum.Infinite :=
  SubsetSum_paddable.infinite ⟨⟨[0], 0⟩, mem_SubsetSum_iff_sublist.2 ⟨[], List.nil_sublist _, rfl⟩⟩

/-- `SubsetSum` and `Partition` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encSubsetSum (encList encNat) SubsetSum Partition :=
  polyTimeIsomorphic_SAT_SubsetSum.symm.trans polyTimeIsomorphic_SAT_Partition

/-- `Knapsack` and `MaxCut` are in `P` together, from the isomorphisms. -/
example : Knapsack ∈ P encKnapsack ↔ MaxCut ∈ P encMaxCut :=
  (polyTimeIsomorphic_SAT_Knapsack.symm.trans polyTimeIsomorphic_SAT_MaxCut).mem_P_iff

/-- `HittingSet` and `ThreeExactCover` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encHittingSet encNatSetList HittingSet ThreeExactCover :=
  polyTimeIsomorphic_SAT_HittingSet.symm.trans polyTimeIsomorphic_SAT_ThreeExactCover

/-- `HittingSet` and `ThreeExactCover` lie in `P` together. -/
example : HittingSet ∈ P encHittingSet ↔ ThreeExactCover ∈ P encNatSetList :=
  (polyTimeIsomorphic_SAT_HittingSet.symm.trans polyTimeIsomorphic_SAT_ThreeExactCover).mem_P_iff

/-! ### Concrete runs of the graph padding and clients of the isomorphisms -/

/-- Padding a graph records `5` as a loop at the undeclared vertex `1 + 2 + 5`. -/
example : (⟨[1, 2], [(1, 2)]⟩ : Graph).pad 5 = ⟨[1, 2], [(8, 8), (1, 2)]⟩ ∧
    ((⟨[1, 2], [(1, 2)]⟩ : Graph).pad 5).unpad = 5 := by
  decide

/-- A loop at the declared vertex `5` is a directed Hamiltonian cycle, so a directed padding must
avoid the declared vertices. -/
example : (⟨[5], [(5, 5)]⟩ : Graph) ∈ DirHamCycle :=
  ⟨[5], by simp, by simp, by simp, by simp⟩

/-- `Graph.pad` does avoid them: recording `5` creates no directed Hamiltonian cycle. -/
example : (⟨[5], []⟩ : Graph).pad 5 ∉ DirHamCycle := by
  rintro ⟨p, -, hp, hne, hch⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = 5 := by simpa using hp a
  cases l <;> simp [ha, Graph.pad] at hch

/-- `Clique` and `SubsetSum` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encCliqueInstance encSubsetSum Clique SubsetSum :=
  polyTimeIsomorphic_SAT_Clique.symm.trans polyTimeIsomorphic_SAT_SubsetSum

/-- `HamCycle` and `ThreeExactCover` are in `P` together, from the isomorphisms. -/
example : HamCycle ∈ P encGraph ↔ ThreeExactCover ∈ P encNatSetList :=
  (polyTimeIsomorphic_SAT_HamCycle.symm.trans polyTimeIsomorphic_SAT_ThreeExactCover).mem_P_iff

end CslibFrontierTests.BermanHartmanis
