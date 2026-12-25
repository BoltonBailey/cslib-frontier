/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Shared brackets, certificate enumerators, and refutation for `WCS` reductions

Fix `kk` positions `u 0 < u 1 < ⋯ < u (kk - 1)` of an input of length `n`; the input with those
positions set is the input with weight `kk` they select (`selected`). A *bracket* is a list of
pairs `(j, s)`, read as "the `j`-th selected position is `s`". Both the `W[1]`-hardness reduction
to `Clique` and the `W[2]`-hardness reduction to `DominatingSet` enumerate bounded lists of
wire-value claims (`claimLists`), index-position brackets (`brackets`), and bounded index lists
(`indexLists`), and use Kleene refutation (`refutes`) and bracket consistency (`consistent`) to
reconstruct an increasing sequence of selected input positions (`exists_positions`,
`checks_of_not_refutes`).

Brackets, as lists of pairs, are this library's formulation. Certifying an unselected position by
the consecutive selected positions around it follows the classical gap technique of the standard
proof [DowneyFellows1999] [FlumGrohe2006]; the locators have not been checked.

`know kk P s` is what the bracket `P` tells about position `s`: `some true` when `P` names `s`,
`some false` when `P` names two consecutive selected positions around `s` (or the first selected
position after `s`, or the last before it), and `none` otherwise. When the bracket is correct
these answers are right (`know_sound`). For every set `S` of positions there is a set of at most
`2 * S.card` indices whose correct bracket knows every position of `S` (`exists_cover`).

Two brackets are *consistent* (`consistent`) when their pairs are pairwise compatible (`pairOk`):
equal indices name equal positions, and indices and positions are in the same order.

## Main definitions

* `Cslib.Complexity.WCS.ToClique.know`: what a bracket tells about a position.
* `Cslib.Complexity.WCS.ToClique.pairOk`, `Cslib.Complexity.WCS.ToClique.consistent`:
  compatibility of pairs and consistency of brackets.
* `Cslib.Complexity.WCS.ToClique.claimUniverse`, `Cslib.Complexity.WCS.ToClique.claimLists`: the
  bounded-length candidate claim lists.
* `Cslib.Complexity.WCS.ToClique.pairs`, `Cslib.Complexity.WCS.ToClique.brackets`,
  `Cslib.Complexity.WCS.ToClique.indexLists`, `Cslib.Complexity.WCS.ToClique.size`: the
  candidate brackets, index lists, and target size.
* `Cslib.Complexity.WCS.ToClique.knowList`, `Cslib.Complexity.WCS.ToClique.refutes`: partial input
  and refutation test for a bracket.
* `Cslib.Complexity.WCS.ToClique.Vertex`, `Cslib.Complexity.WCS.ToClique.label`,
  `Cslib.Complexity.WCS.ToClique.encBracket`, `Cslib.Complexity.WCS.ToClique.encVertex`: shared
  candidate vertex type, label projection, and binary encodings.
* `Cslib.Complexity.WCS.ToClique.selected`: the `n`-bit input selecting `kk` increasing positions.

## Main results

* `Cslib.Complexity.WCS.ToClique.know_sound`: a correct bracket answers correctly.
* `Cslib.Complexity.WCS.ToClique.exists_cover`: few indices let a correct bracket know every
  position of a set.
* `Cslib.Complexity.WCS.ToClique.size_le`: the target size is at most `(k + 1) ^ 2 ^ (d + 1) + 1`.
* `Cslib.Complexity.WCS.ToClique.exists_positions`: consistent brackets for all index lists
  describe one increasing selection of inputs.
* `Cslib.Complexity.WCS.ToClique.checks_of_not_refutes`: claims refuted by no correct bracket
  have checks holding on the selected input.
* `Cslib.Complexity.WCS.ToClique.computableInPolyTime_know`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_consistent`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_claimLists`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_brackets`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_indexLists`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_size`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_refutes`: polynomial-time bounds for the
  shared enumerators and tests.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

@[expose] public section

namespace Cslib.Complexity.WCS.ToClique

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo nodup_listsUpTo)
open WeftOne (encClaimList)

/-! ### What a bracket knows -/

/-- What the bracket `P` tells about position `s` when `kk` positions are selected: `some true`
when `P` names `s`, `some false` when `P` shows that `s` is not selected, and `none`
otherwise. -/
def know (kk : ℕ) (P : List (ℕ × ℕ)) (s : ℕ) : Option Bool :=
  if P.any (fun p => p.2 == s) then some true
  else if kk = 0 then some false
  else if P.any (fun p => p.1 == 0 && decide (s < p.2)) then some false
  else if P.any (fun p => p.1 + 1 == kk && decide (p.2 < s)) then some false
  else if P.any (fun p => P.any fun q => q.1 == p.1 + 1 && decide (p.2 < s) && decide (s < q.2))
    then some false
  else none

/-- **A correct bracket answers correctly.** If the `kk` selected positions `u 0 < ⋯ < u (kk - 1)`
increase and every pair of `P` is correct, every answer of `know kk P` is right. -/
theorem know_sound {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {s : ℕ} {b : Bool}
    (h : know kk P s = some b) : b = decide (∃ i < kk, u i = s) := by
  have hlt {i j} (hi : i < kk) (hj : j < kk) (h : u i < u j) : i < j := (hu.lt_iff_lt hi hj).1 h
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold know at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ <;> cases h <;>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at * <;>
    grind

/-- **Two indices suffice for one position.** For every position `s` there are at most two
indices whose correct pairs make `know kk P s` defined. -/
theorem exists_pair_know (kk : ℕ) (u : ℕ → ℕ) (s : ℕ) :
    ∃ J : Finset ℕ, J.card ≤ 2 ∧ (∀ j ∈ J, j < kk) ∧
      ∀ P : List (ℕ × ℕ), (∀ j ∈ J, (j, u j) ∈ P) → know kk P s ≠ none := by
  suffices ∃ J : Finset ℕ, J.card ≤ 2 ∧ (∀ j ∈ J, j < kk) ∧
      ((∃ i ∈ J, u i = s) ∨ kk = 0 ∨ (0 ∈ J ∧ s < u 0) ∨
        (kk - 1 ∈ J ∧ u (kk - 1) < s) ∨ (∃ j ∈ J, j + 1 ∈ J ∧ u j < s ∧ s < u (j + 1))) by
    obtain ⟨J, hcard, hlt, h⟩ := this
    refine ⟨J, hcard, hlt, fun P hP => ?_⟩
    unfold know
    split_ifs <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false]
    grind [List.any_eq_true]
  by_cases hhit : ∃ i < kk, u i = s
  · obtain ⟨i, hi, rfl⟩ := hhit
    exact ⟨{i}, by simp, by simpa using hi, by simp⟩
  rcases Nat.eq_zero_or_pos kk with rfl | hk
  · exact ⟨∅, by simp, by simp, by simp⟩
  by_cases hlow : s < u 0
  · exact ⟨{0}, by simp, by simpa using hk, by simp [hlow]⟩
  by_cases hhigh : u (kk - 1) < s
  · exact ⟨{kk - 1}, by simp, by grind, by simp [hhigh]⟩
  obtain ⟨j₁, -, hj₁_lt, hj₀_le, hj₁_gt⟩ := Nat.exists_not_and_succ (P := (s < u ·))
    (Nat.zero_le (kk - 1)) hlow (by grind)
  exact ⟨{j₁, j₁ + 1}, Finset.card_le_two, by grind, by grind⟩

/-- **Covering a set of positions.** For every set `S` of positions there is a set of at most
`2 * S.card` indices whose correct pairs make `know kk P s` defined for every `s ∈ S`. -/
theorem exists_cover (kk : ℕ) (u : ℕ → ℕ) (S : Finset ℕ) :
    ∃ J : Finset ℕ, J.card ≤ 2 * S.card ∧ (∀ j ∈ J, j < kk) ∧
      ∀ P : List (ℕ × ℕ), (∀ j ∈ J, (j, u j) ∈ P) → ∀ s ∈ S, know kk P s ≠ none := by
  classical
  choose J hJcard hJlt hJknow using fun s => exists_pair_know kk u s
  exact ⟨S.biUnion J,
    (Finset.card_biUnion_le_card_mul S J 2 fun s _ => hJcard s).trans_eq (mul_comm _ _),
    fun j hj => (Finset.mem_biUnion.1 hj).elim fun s hs => hJlt s j hs.2,
    fun P hP s hs => hJknow s P fun j hj => hP j (Finset.mem_biUnion.2 ⟨s, hs, hj⟩)⟩

/-! ### Consistency -/

/-- Two pairs are compatible: equal indices name equal positions, and indices and positions are
in the same order. -/
def pairOk (p q : ℕ × ℕ) : Bool :=
  ((p.1 == q.1) == (p.2 == q.2)) && (decide (p.1 < q.1) == decide (p.2 < q.2))

theorem pairOk_iff (p q : ℕ × ℕ) :
    pairOk p q = true ↔ (p.1 = q.1 ↔ p.2 = q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  grind [pairOk]

/-- Two brackets are consistent when all their pairs are compatible. -/
def consistent (P Q : List (ℕ × ℕ)) : Bool :=
  P.all fun p => Q.all fun q => pairOk p q

theorem pairOk_comm (p q : ℕ × ℕ) : pairOk p q = pairOk q p :=
  Bool.eq_iff_iff.2 (by grind [pairOk_iff])

theorem consistent_iff {P Q : List (ℕ × ℕ)} :
    consistent P Q = true ↔ ∀ p ∈ P, ∀ q ∈ Q, pairOk p q = true := by
  simp only [consistent, List.all_eq_true]

theorem consistent_comm (P Q : List (ℕ × ℕ)) : consistent P Q = consistent Q P :=
  Bool.eq_iff_iff.2 (by grind [consistent_iff, pairOk_comm])

/-! ### Enumerators and vertices -/

/-- The wire-value pairs of the wires of a gate list with `L` gates from `n` inputs. -/
def claimUniverse (n L : ℕ) : List (ℕ × Bool) :=
  (List.range (n + L)).flatMap fun w => [(w, true), (w, false)]

/-- The candidate lists of at most `2 ^ d` wire-value claims over `n` inputs and `L` gates. -/
def claimLists (d n L : ℕ) : List (List (ℕ × Bool)) :=
  listsUpTo (claimUniverse n L) (2 ^ d)

/-- The index-position pairs: `(j, s)` with `j < kk` and `s < n`. -/
def pairs (n kk : ℕ) : List (ℕ × ℕ) :=
  (List.range kk).flatMap fun j => (List.range n).map (j, ·)

/-- The brackets: lists of at most `2 ^ (d + 1)` index-position pairs. -/
def brackets (d n kk : ℕ) : List (List (ℕ × ℕ)) :=
  listsUpTo (pairs n kk) (2 ^ (d + 1))

/-- The index lists: lists of at most `2 ^ (d + 1)` indices below `kk`. -/
def indexLists (d kk : ℕ) : List (List ℕ) :=
  listsUpTo (List.range kk) (2 ^ (d + 1))

/-- The partial input that a bracket describes. -/
def knowList (n kk : ℕ) (P : List (ℕ × ℕ)) : List (Option Bool) :=
  (List.range n).map (know kk P)

/-- A bracket refutes a list of claims when Kleene evaluation from the partial input it describes
finds a check of a claim false. -/
def refutes (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (cl : List (ℕ × Bool))
    (P : List (ℕ × ℕ)) : Bool :=
  (cl.flatMap (WeftOne.claimChecks n gates)).any fun e =>
    (kleeneEval (knowList n kk P) gates).getD e.1 none == some (!e.2)

/-- A vertex: a certificate (`isCert = true`) with wire-value claims, or a bracket
(`isCert = false`) with `(index, position)` pairs. -/
structure Vertex where
  /-- `true` for a certificate vertex, `false` for a bracket vertex. -/
  isCert : Bool
  /-- The certificate's wire-value claims (empty for a bracket vertex). -/
  claims : List (ℕ × Bool)
  /-- The bracket's `(index, position)` pairs (empty for a certificate vertex). -/
  bracket : List (ℕ × ℕ)
  deriving DecidableEq

/-- The index list of a bracket vertex, and `none` for a certificate vertex. -/
def label (v : Vertex) : Option (List ℕ) :=
  if v.isCert then none else some (v.bracket.map Prod.fst)

/-- The target selection size for depth `d`, `n` inputs and weight `k`. -/
def size (d n k : ℕ) : ℕ :=
  (indexLists d (min (n + 1) k)).length + 1

/-! ### Membership and size bounds -/

theorem mem_claimUniverse {n L : ℕ} {c : ℕ × Bool} : c ∈ claimUniverse n L ↔ c.1 < n + L := by
  rcases c with ⟨w, _ | _⟩ <;> simp [claimUniverse]

theorem mem_claimLists {d n L : ℕ} {cl : List (ℕ × Bool)} :
    cl ∈ claimLists d n L ↔ cl.length ≤ 2 ^ d ∧ ∀ c ∈ cl, c.1 < n + L := by
  simp only [claimLists, mem_listsUpTo, mem_claimUniverse]

theorem mem_pairs {n kk : ℕ} {p : ℕ × ℕ} : p ∈ pairs n kk ↔ p.1 < kk ∧ p.2 < n := by
  simp [pairs, Prod.ext_iff]

theorem mem_brackets {d n kk : ℕ} {P : List (ℕ × ℕ)} :
    P ∈ brackets d n kk ↔ P.length ≤ 2 ^ (d + 1) ∧ ∀ p ∈ P, p.1 < kk ∧ p.2 < n := by
  simp only [brackets, mem_listsUpTo, mem_pairs]

theorem mem_indexLists {d kk : ℕ} {C : List ℕ} :
    C ∈ indexLists d kk ↔ C.length ≤ 2 ^ (d + 1) ∧ ∀ j ∈ C, j < kk := by
  simp only [indexLists, mem_listsUpTo, List.mem_range]

theorem nodup_indexLists (d kk : ℕ) : (indexLists d kk).Nodup :=
  nodup_listsUpTo List.nodup_range _

/-- **The target selection size is bounded in the weight and the depth**: at most
`(k + 1) ^ 2 ^ (d + 1) + 1`. -/
theorem size_le (d n k : ℕ) : size d n k ≤ (k + 1) ^ 2 ^ (d + 1) + 1 := by
  refine Nat.add_le_add_right ((ForMathlib.List.length_listsUpTo_le ..).trans ?_) 1
  rw [List.length_range]
  gcongr
  exact Nat.min_le_right _ _

/-! ### Refutation and selected inputs -/

theorem length_knowList (n kk : ℕ) (P : List (ℕ × ℕ)) : (knowList n kk P).length = n := by
  simp [knowList]

theorem getD_knowList {n kk : ℕ} (P : List (ℕ × ℕ)) {s : ℕ} (hs : s < n) :
    (knowList n kk P).getD s none = know kk P s := by
  simp [knowList, List.getD_eq_getElem?_getD, hs]

/-- A bracket whose partial input approximates `x` does not refute claims whose checks hold
on `x`. -/
theorem refutes_eq_false {n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} {P : List (ℕ × ℕ)}
    (hx : List.Forall₂ Approx (knowList n kk P) x) {cl : List (ℕ × Bool)}
    (hchecks : ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2) :
    refutes n kk gates cl P = false := by
  rw [refutes, List.any_eq_false]
  intro e he hbad
  have happ := approx_kleeneEval hx (length_eq_arity_of_isCodeFrom h) e.1
  rw [beq_iff_eq.1 hbad, approx_some, hchecks e he] at happ
  grind

/-- The partial input of a bracket approximates `x` when every defined answer is right. -/
theorem forall₂_knowList {n kk : ℕ} {P : List (ℕ × ℕ)} {x : List Bool} (hx : x.length = n)
    (h : ∀ s < n, ∀ b, know kk P s = some b → b = x.getD s false) :
    List.Forall₂ Approx (knowList n kk P) x := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [knowList, hx], fun i _ h₂ b hb => ?_⟩
  simp only [knowList, List.get_eq_getElem, List.getElem_map, List.getElem_range] at hb
  rw [h i (hx ▸ h₂) b hb, List.get_eq_getElem, List.getD_eq_getElem _ _ h₂]

/-- The input of length `n` whose ones are the positions `u 0, …, u (kk - 1)`. -/
def selected (n kk : ℕ) (u : ℕ → ℕ) : BitString n :=
  fun i => decide (∃ j < kk, u j = i.val)

/-- Selecting `kk` increasing positions below `n` gives an input with `kk` ones. -/
theorem weight_selected {n kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    (hun : ∀ j < kk, u j < n) : BitString.weight (selected n kk u) = kk :=
  (Finset.card_bij (s := Finset.range kk) (fun j hj => ⟨u j, hun j (Finset.mem_range.1 hj)⟩)
    (fun j hj => Finset.mem_filter.2
      ⟨Finset.mem_univ _, decide_eq_true ⟨j, Finset.mem_range.1 hj, rfl⟩⟩)
    (fun _ ha _ hb h => hu.injOn (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) (Fin.mk.inj h))
    fun _ hi => let ⟨j, hj, h⟩ := decide_eq_true_iff.1 (Finset.mem_filter.1 hi).2
      ⟨j, Finset.mem_range.2 hj, Fin.ext h⟩).symm.trans (Finset.card_range kk)

/-- Every input with `k` ones is the selected input of the increasing enumeration of its ones. -/
theorem exists_eq_selected {n k : ℕ} (x : BitString n) (hk : BitString.weight x = k) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧ x = selected n k u := by
  let e : Fin k ↪o Fin n := (Finset.univ.filter fun i : Fin n => x i = true).orderEmbOfFin hk
  refine ⟨fun j => if h : j < k then (e ⟨j, h⟩).val else 0,
    fun i hi j hj hij => by
      simpa only [Set.mem_Iio.1 hi, Set.mem_Iio.1 hj, dite_true] using
        show (e ⟨i, hi⟩).val < (e ⟨j, hj⟩).val from e.strictMono (Fin.mk_lt_mk.2 hij),
    fun j hj => by simp [hj], funext fun i => ?_⟩
  have hmem : i ∈ Set.range e ↔ x i = true := by
    simpa using Set.ext_iff.1 (Finset.range_orderEmbOfFin _ hk) i
  rw [Bool.eq_iff_iff, selected, decide_eq_true_eq, ← hmem]
  exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, by simp [j.isLt, hj]⟩,
    fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, Fin.ext (by simpa [hj] using h)⟩⟩

/-- Reading position `s < n` of the selected input. -/
private theorem getD_ofFn_selected {n kk : ℕ} (u : ℕ → ℕ) {s : ℕ} (hs : s < n) :
    (List.ofFn (selected n kk u)).getD s false = decide (∃ j < kk, u j = s) := by
  simp [List.getD_eq_getElem?_getD, hs, selected]

/-- A correct bracket refutes no claims whose checks hold on the selected input. -/
theorem refutes_selected_eq_false {n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {u : ℕ → ℕ}
    (hu : StrictMonoOn u (Set.Iio kk)) {P : List (ℕ × ℕ)}
    (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {cl : List (ℕ × Bool)}
    (hchecks : ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false (List.ofFn (selected n kk u)) gates).getD
        e.1 false = e.2) :
    refutes n kk gates cl P = false :=
  refutes_eq_false h (forall₂_knowList List.length_ofFn fun s hs b hb => by
    rw [know_sound hu hP hb, getD_ofFn_selected u hs]) hchecks

/-- The correct brackets of two lists of indices below `kk` are consistent when `u` increases. -/
theorem consistent_correct {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk)) {C C' : List ℕ}
    (hC : ∀ j ∈ C, j < kk) (hC' : ∀ j ∈ C', j < kk) :
    consistent (C.map fun j => (j, u j)) (C'.map fun j => (j, u j)) = true := by
  simp only [consistent_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, pairOk_iff]
  exact fun i hi j hj =>
    ⟨(hu.injOn.eq_iff (hC i hi) (hC' j hj)).symm, (hu.lt_iff_lt (hC i hi) (hC' j hj)).symm⟩

/-- **Consistent brackets describe positions.** If every list of indices has a bracket and
brackets of different lists are consistent, all of them are correct for some increasing
positions. -/
theorem exists_positions {d n kk : ℕ} {B : List ℕ → List (ℕ × ℕ)}
    (hB : ∀ C ∈ indexLists d kk, B C ∈ brackets d n kk ∧ (B C).map Prod.fst = C)
    (hcons : ∀ C ∈ indexLists d kk, ∀ C' ∈ indexLists d kk, C ≠ C' →
      consistent (B C) (B C') = true) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio kk) ∧ (∀ j < kk, u j < n) ∧
      ∀ C ∈ indexLists d kk, ∀ p ∈ B C, p.1 < kk ∧ p.2 = u p.1 := by
  have hsing : ∀ j < kk, [j] ∈ indexLists d kk := fun j hj =>
    mem_indexLists.2 ⟨by simp [Nat.one_le_two_pow], by simpa using hj⟩
  have hone : ∀ j < kk, ∃ s, B [j] = [(j, s)] ∧ s < n := fun j hj => by
    obtain ⟨hmem, hfst⟩ := hB [j] (hsing j hj)
    obtain ⟨⟨j', s⟩, hs, rfl⟩ := List.map_eq_singleton_iff.1 hfst
    exact ⟨s, hs, ((mem_brackets.1 hmem).2 _ (hs ▸ List.mem_singleton_self _)).2⟩
  choose! u hu hun using hone
  refine ⟨u, fun i hi j hj hij => ?_, hun, fun C hC p hp => ?_⟩
  · exact ((pairOk_iff _ _).1 (consistent_iff.1 (hcons _ (hsing i hi) _ (hsing j hj)
      (by simpa using hij.ne)) (i, u i) (hu i hi ▸ List.mem_singleton_self _) (j, u j)
      (hu j hj ▸ List.mem_singleton_self _))).2.1 hij
  · have hp1 : p.1 < kk := ((mem_brackets.1 (hB C hC).1).2 p hp).1
    refine ⟨hp1, ?_⟩
    by_cases hCp : C = [p.1]
    · rw [hCp, hu _ hp1] at hp
      exact congrArg Prod.snd (List.mem_singleton.1 hp)
    · exact ((pairOk_iff _ _).1 (consistent_iff.1 (hcons C hC _ (hsing _ hp1) hCp) p hp
        (p.1, u p.1) (hu _ hp1 ▸ List.mem_singleton_self _))).1.1 rfl

/-- **The certificate survives.** If claims with checks at small depth are not refuted by a correct
bracket of every list of indices, for positions `u` increasing on `[0, kk)`, every check of a claim
holds on the selected input. A check is determined by at most `2 ^ d` inputs
(`WeftOne.exists_determining`), which the bracket of some list of at most `2 ^ (d + 1)` indices
describes (`exists_cover`). -/
theorem checks_of_not_refutes {d n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates)
    {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk)) {cl : List (ℕ × Bool)}
    (hsmall : ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
      (WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d)
    (hcover : ∀ C ∈ indexLists d kk, ∃ P, (∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) ∧
      P.map Prod.fst = C ∧ refutes n kk gates cl P = false) :
    ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false (List.ofFn (selected n kk u)) gates).getD
        e.1 false = e.2 := by
  intro e he
  obtain ⟨S, hScard, hSlt, hSdet⟩ := WeftOne.exists_determining h (hsmall e he) le_rfl
  obtain ⟨J, hJcard, hJlt, hJknow⟩ := exists_cover kk u S
  obtain ⟨P, hPu, hPC, hnr⟩ := hcover J.toList (mem_indexLists.2
    ⟨(Finset.length_toList J).trans_le (hJcard.trans
      ((Nat.mul_le_mul_left 2 hScard).trans_eq (pow_succ' 2 d).symm)),
      fun j hj => hJlt j (Finset.mem_toList.1 hj)⟩)
  have hJP : ∀ j ∈ J, (j, u j) ∈ P := fun j hj => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hPC ▸ Finset.mem_toList.2 hj)
    rwa [← (hPu p hp).2]
  have hdet := hSdet (List.ofFn (selected n kk u)) (knowList n kk P) List.length_ofFn
      (length_knowList n kk P) fun s hs => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hJknow P hJP s hs)
    rw [getD_knowList P (hSlt s hs), getD_ofFn_selected u (hSlt s hs), hb, know_sound hu hPu hb]
  have hbad := List.any_eq_false.1 hnr e he
  rw [hdet, beq_iff_eq, Option.some.injEq] at hbad
  cases hb : e.2 <;> simp_all

/-! ### Polynomial time -/

/-- Binary encoding of bracket pair lists, with indices and positions in unary. -/
abbrev encBracket : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encUnary encUnary)

/-- The encoding of vertices, with wires, indices and positions in unary. -/
enc_structure encVertex : Vertex where
  isCert : encBool, claims : encClaimList, bracket : encBracket

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `know` is polynomial-time, with the count, the pairs and the position in unary. -/
theorem computableInPolyTime_know {kk s : γ → ℕ} {P : γ → List (ℕ × ℕ)}
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encProd encUnary encUnary)))
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => know (kk a) (P a) (s a)) encIn (encSilentOption encBool) := by
  simp only [know,
    show ∀ n : ℕ, (n = 0) = ((n == 0) = true) from fun _ => propext beq_iff_eq.symm]
  fun_prop

/-- Consistency of brackets is polynomial-time, with the pairs in unary. -/
theorem computableInPolyTime_consistent {P Q : γ → List (ℕ × ℕ)}
    (hP : ComputableInPolyTime P encIn (encList (encProd encUnary encUnary)))
    (hQ : ComputableInPolyTime Q encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun a => consistent (P a) (Q a)) encIn encBool := by
  fun_prop [consistent, pairOk]

/-- Listing candidate claim lists of length at most `2 ^ d` is polynomial-time. -/
theorem computableInPolyTime_claimLists (d : ℕ) {nf Lf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hL : ComputableInPolyTime Lf encIn encUnary) :
    ComputableInPolyTime (fun a => claimLists d (nf a) (Lf a)) encIn
      (encList encClaimList) :=
  ComputableInPolyTime.listsUpTo (encA := encProd encUnary encBool)
    (by fun_prop [claimUniverse]) _

/-- Listing the brackets of length at most `2 ^ (d + 1)` is polynomial-time. -/
theorem computableInPolyTime_brackets (d : ℕ) {nf kkf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hkk : ComputableInPolyTime kkf encIn encUnary) :
    ComputableInPolyTime (fun a => brackets d (nf a) (kkf a)) encIn (encList encBracket) :=
  ComputableInPolyTime.listsUpTo (encA := encProd encUnary encUnary)
    (by fun_prop [pairs]) _

/-- Listing the index lists of length at most `2 ^ (d + 1)` is polynomial-time. -/
theorem computableInPolyTime_indexLists (d : ℕ) {kkf : γ → ℕ}
    (hkk : ComputableInPolyTime kkf encIn encUnary) :
    ComputableInPolyTime (fun a => indexLists d (kkf a)) encIn (encList (encList encUnary)) :=
  ComputableInPolyTime.listsUpTo (encA := encUnary) (by fun_prop) _

/-- Computing the selection target size `size d n k` is polynomial-time in `n` (unary) and `k`
(binary). -/
theorem computableInPolyTime_size (d : ℕ) {nf kf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hk : ComputableInPolyTime kf encIn encNat) :
    ComputableInPolyTime (fun a => size d (nf a) (kf a)) encIn encNat := by
  have _ := computableInPolyTime_indexLists d (kkf := fun a => min (nf a + 1) (kf a))
    (by fun_prop)
  fun_prop [size]

attribute [local fun_prop] computableInPolyTime_know computableInPolyTime_consistent

/-- Refutation is polynomial-time. -/
theorem computableInPolyTime_refutes {n kk : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)}
    {cl : γ → List (ℕ × Bool)} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl : ComputableInPolyTime cl encIn encClaimList)
    (hP : ComputableInPolyTime P encIn encBracket) :
    ComputableInPolyTime (fun a => refutes (n a) (kk a) (gates a) (cl a) (P a)) encIn
      encBool := by
  have _ : ComputableInPolyTime (fun p : Option Bool × Bool => p.1 == some (!p.2))
      (encProd (encSilentOption encBool) encBool) encBool := .of_finite _
  have _ := ComputableInPolyTime.listGetD_binary
    (encIn := encProd encIn (encProd encNat encBool)) (encA := encSilentOption encBool)
    (encL := encList (encSilentOption encBool)) (i := fun p => p.2.1) none
    ((computableInPolyTime_kleeneEval (ρ := fun a => knowList (n a) (kk a) (P a))
      (by polytime [knowList]) hg).comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
  polytime [refutes]

end PolyTime

end Cslib.Complexity.WCS.ToClique
