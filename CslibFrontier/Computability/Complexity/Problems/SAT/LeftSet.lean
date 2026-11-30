/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.WitnessTree
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Lex

/-!
# The left set of `SAT`

The *left set* of a problem `A ∈ NP`, for a witness relation of `A`, consists of the pairs
`(x, w)` of an instance `x ∈ A` and a candidate witness `w` that is lexicographically at most the
largest witness of `x` [Arvind, Köbler and Mundhenk, Definition 2.3][ArvindKoblerMundhenk1992].
It is the device of Ogiwara and Watanabe's proof that sparse sets are not `NP`-hard under bounded
truth-table reductions unless `P = NP` [OgiwaraWatanabe1991]: the left-set members among the
candidate prefixes of a level of the search tree are exactly those at most the prefix of the
largest witness, so the boundary of the left set locates that prefix.

For `SAT`, a witness of a formula `φ` lists the values of a satisfying assignment at the literal
occurrences of `φ`, in order (`φ.vars`), as in the self-reduction of
`CslibFrontier/Computability/Complexity/Classes/NP/SelfReduction.lean`. So `⟨φ, w⟩ ∈ LeftSAT`
when `w` has one bit per occurrence and some satisfying assignment, read along the occurrences,
gives a word lexicographically at least `w` (`Cslib.Complexity.LeftSAT`). Words are compared in
Mathlib's lexicographic order on `List Bool`, with `false < true`.

The clauses `SAT.atLeast a` say that the values of the occurrences fixed by a list of literals `a`
are lexicographically at least the values `a` gives them (`Cslib.Complexity.SAT.eval_atLeast`):
for every position `j` where `a` has `true`, the assignment has `true` there or at an earlier
position where `a` has `false`. Adding them to `φ` reduces the left set to `SAT`
(`Cslib.Complexity.LeftSAT_polyTimeReducible_SAT`), so the left set is in `NP`
(`Cslib.Complexity.LeftSAT_mem_NP`). Conversely `SAT` reduces to its left set, by pairing a
formula with the all-`false` word (`Cslib.Complexity.SAT_polyTimeReducible_LeftSAT`).

The search procedures query the left set at prefixes: a node of the self-reduction tree fixes the
first occurrences of `φ`, and `SAT.atLeast a ++ φ` is satisfiable exactly when the values of the
node `a`, padded with `false`, form a member of the left set
(`Cslib.Complexity.SAT.atLeast_append_mem_SAT_iff_mem_LeftSAT`). For a fixed formula the members
form an initial segment of the words of the right length (`Cslib.Complexity.LeftSAT.mem_of_le`):
the words at most the largest witness. Its largest member is a witness
(`Cslib.Complexity.LeftSAT.exists_eq_map_of_maximal`), so membership queries find a satisfying
assignment, which is the search-to-decision property behind the left-set technique.

## Main definitions

* `Cslib.Complexity.SAT.atLeast`: clauses saying that an assignment is lexicographically at least
  the values of a list of literals.
* `Cslib.Complexity.LeftSATInstance`, `Cslib.Complexity.encLeftSAT`: formula-word instances and
  their encoding.
* `Cslib.Complexity.LeftSAT`: the left set of `SAT`.

## Main results

* `Cslib.Complexity.SAT.eval_atLeast`, `Cslib.Complexity.SAT.atLeast_append_mem_SAT_iff`: the
  meaning of `SAT.atLeast`.
* `Cslib.Complexity.mem_LeftSAT_iff_atLeast`,
  `Cslib.Complexity.SAT.atLeast_append_mem_SAT_iff_mem_LeftSAT`: membership in the left set, of
  words and of prefixes, as satisfiability.
* `Cslib.Complexity.LeftSAT.mem_of_le`, `Cslib.Complexity.LeftSAT.exists_eq_map_of_maximal`: the
  left set of a formula is an initial segment, and its largest member is a witness.
* `Cslib.Complexity.LeftSAT_polyTimeReducible_SAT`, `Cslib.Complexity.LeftSAT_mem_NP`,
  `Cslib.Complexity.SAT_polyTimeReducible_LeftSAT`: the left set and `SAT` reduce to each other,
  and the left set is in `NP`.
* `Cslib.Complexity.SAT.witnessTree`,
  `Cslib.Complexity.SAT.witnessTree_leftSet_polyTimeReducible_SAT`,
  `Cslib.Complexity.SAT.witnessTree_prefixSet_polyTimeReducible_SAT`: the binary witness tree of
  `SAT`, whose left set and prefix set both reduce to `SAT`.

## References

* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
* [M. Ogiwara, O. Watanabe, *On polynomial-time bounded truth-table reducibility of NP sets to
  sparse sets*][OgiwaraWatanabe1991]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace SAT

/-! ### Lexicographic lower bounds as clauses -/

/-- **The clauses saying that an assignment is lexicographically at least the values of `a`**,
read along the variables of `a`: for each position `j` where `a` has the value `true`, the clause
that one of the variables of `a` at a position before `j` with the value `false`, or the variable
at `j`, is true. -/
@[expose] def atLeast (a : List (Literal ℕ)) : CNF ℕ :=
  (a.zipIdx.filter fun ((_, b), _) => b).map fun ((v, _), j) =>
    ((a.take j).filter fun (_, b) => !b).map (fun (u, _) => (u, true)) ++ [(v, true)]

@[simp] theorem atLeast_nil : atLeast [] = [] := rfl

/-- A first position with the value `true` adds the unit clause of its variable. -/
theorem atLeast_cons_true (v : ℕ) (a : List (Literal ℕ)) :
    atLeast ((v, true) :: a) = [(v, true)] :: atLeast a := by
  simp only [atLeast, List.zipIdx_cons, List.zipIdx_succ, List.filter_cons, List.filter_map]
  simp [Function.comp_def, List.take_succ_cons]

/-- A first position with the value `false` adds its variable to every clause. -/
theorem atLeast_cons_false (v : ℕ) (a : List (Literal ℕ)) :
    atLeast ((v, false) :: a) = (atLeast a).map ((v, true) :: ·) := by
  simp only [atLeast, List.zipIdx_cons, List.zipIdx_succ, List.filter_cons, List.filter_map,
    List.map_map]
  simp [Function.comp_def, List.take_succ_cons]

/-- **`SAT.atLeast a` holds exactly when the assignment is lexicographically at least `a`**, read
along the variables of `a`. -/
theorem eval_atLeast (σ : ℕ → Bool) (a : List (Literal ℕ)) :
    (atLeast a).eval σ = true ↔ a.map Prod.snd ≤ a.map fun l => σ l.1 := by
  induction a with
  | nil => simp
  | cons l a ih =>
    obtain ⟨v, b⟩ := l
    simp only [List.map_cons, List.cons_le_cons_iff']
    cases b
    · rw [atLeast_cons_false, CNF.eval_eq_true_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Clause.eval_cons, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
      rw [← ih, CNF.eval_eq_true_iff]
      cases σ v <;> simp [show false < true by decide]
    · rw [atLeast_cons_true, CNF.eval_cons, Bool.and_eq_true, ih]
      cases h : σ v <;> simp [h, Clause.eval_cons, Literal.eval_mk, show ¬(true < false) by decide]

/-- **Satisfiability with a lexicographic lower bound:** `SAT.atLeast a ++ φ` is satisfiable
exactly when some satisfying assignment of `φ` is lexicographically at least `a`. -/
theorem atLeast_append_mem_SAT_iff {a : List (Literal ℕ)} {φ : CNF ℕ} :
    atLeast a ++ φ ∈ SAT ↔ ∃ σ, φ.eval σ = true ∧ a.map Prod.snd ≤ a.map fun l => σ l.1 := by
  simp only [mem_SAT, CNF.Satisfiable, CNF.eval_append, Bool.and_eq_true, eval_atLeast]
  exact exists_congr fun σ => and_comm

end SAT

/-! ### The left set -/

/-- An instance of the left set of `SAT`: a formula in conjunctive normal form paired with a
candidate witness prefix word. -/
structure LeftSATInstance where
  /-- The formula in conjunctive normal form. -/
  formula : CNF ℕ
  /-- The bit string compared lexicographically against satisfying witnesses. -/
  word : List Bool
  deriving DecidableEq, Repr

/-- Pairs of a formula and a bit string, encoded by `encCNF` and `encBits`. -/
enc_structure encLeftSAT : LeftSATInstance where
  formula : encCNF, word : encBits

/-- **The left set of `SAT`** [Arvind, Köbler and Mundhenk, Definition 2.3]
[ArvindKoblerMundhenk1992]: the instances `x : LeftSATInstance` of a formula `x.formula` and a
word `x.word` with one bit for each literal occurrence of `x.formula`, such that the values of
some satisfying assignment of `x.formula` at its occurrences, read in order, form a word
lexicographically at least `x.word`. The witnesses of `x.formula` are these words of values,
and `x.word` is in the left set exactly when it is at most the largest of them. -/
@[expose] def LeftSAT : Set LeftSATInstance :=
  {x | x.word.length = x.formula.vars.length ∧
    ∃ σ, x.formula.eval σ = true ∧ x.word ≤ x.formula.vars.map σ}

theorem mem_LeftSAT {φ : CNF ℕ} {w : List Bool} :
    ⟨φ, w⟩ ∈ LeftSAT ↔ w.length = φ.vars.length ∧ ∃ σ, φ.eval σ = true ∧ w ≤ φ.vars.map σ :=
  Iff.rfl

/-- The left set of a formula is an initial segment of the words of the right length. -/
theorem LeftSAT.mem_of_le {φ : CNF ℕ} {w w' : List Bool} (h : ⟨φ, w⟩ ∈ LeftSAT)
    (hlen : w'.length = w.length) (hle : w' ≤ w) : ⟨φ, w'⟩ ∈ LeftSAT := by
  obtain ⟨hw, σ, hσ, hwσ⟩ := h
  exact ⟨hlen.trans hw, σ, hσ, hle.trans hwσ⟩

/-- **The largest member of the left set of a formula is a witness**, so searching for it with
membership queries, for example bit by bit, finds a satisfying assignment. -/
theorem LeftSAT.exists_eq_map_of_maximal {φ : CNF ℕ} {w : List Bool} (h : ⟨φ, w⟩ ∈ LeftSAT)
    (hmax : ∀ w' : List Bool, w'.length = w.length → w < w' → ⟨φ, w'⟩ ∉ LeftSAT) :
    ∃ σ, φ.eval σ = true ∧ w = φ.vars.map σ := by
  obtain ⟨hw, σ, hσ, hwσ⟩ := h
  refine ⟨σ, hσ, (lt_or_eq_of_le hwσ).resolve_left fun hlt => hmax _ ?_ hlt ⟨?_, σ, hσ, le_rfl⟩⟩
  all_goals simp [hw]

/-- **Membership in the left set as satisfiability:** pair the occurrences of `φ` with the bits of
`w`, and require the assignment to be lexicographically at least them. -/
theorem mem_LeftSAT_iff_atLeast {φ : CNF ℕ} {w : List Bool} :
    ⟨φ, w⟩ ∈ LeftSAT ↔ w.length = φ.vars.length ∧ SAT.atLeast (φ.vars.zip w) ++ φ ∈ SAT := by
  rw [mem_LeftSAT, SAT.atLeast_append_mem_SAT_iff]
  refine and_congr_right fun hw => exists_congr fun σ => and_congr_right fun _ => ?_
  rw [List.map_snd_zip (by omega), show (fun l : ℕ × Bool => σ l.1) = σ ∘ Prod.fst from rfl,
    ← List.map_map, List.map_fst_zip (by omega)]

/-- **The search queries the left set at prefixes.** For a node `a` fixing the first occurrences of
`φ`, `SAT.atLeast a ++ φ` is satisfiable exactly when the values of `a`, padded with `false` to one
bit per occurrence, form a member of the left set. -/
theorem SAT.atLeast_append_mem_SAT_iff_mem_LeftSAT {φ : CNF ℕ} {a : List (Literal ℕ)}
    (ha : a.map Prod.fst = φ.vars.take a.length) :
    atLeast a ++ φ ∈ SAT ↔
      ⟨φ, a.map Prod.snd ++ List.replicate (φ.vars.length - a.length) false⟩ ∈ LeftSAT := by
  have hlen : a.length ≤ φ.vars.length := by grind [List.length_map, List.length_take]
  rw [atLeast_append_mem_SAT_iff, mem_LeftSAT, and_iff_right (by simp; omega)]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  have hval : (a.map fun l => σ l.1) = (φ.vars.map σ).take (a.map Prod.snd).length := by
    rw [List.length_map, ← List.map_take, ← ha, List.map_map]
    rfl
  simpa [hval] using (WitnessTree.append_replicate_false_le_iff (y := a.map Prod.snd)
    (v := φ.vars.map σ) (by simpa using hlen)).symm

/-! ### Reductions -/

/-- `SAT.atLeast` is polynomial-time. -/
@[fun_prop]
theorem SAT.computableInPolyTime_atLeast :
    ComputableInPolyTime atLeast (encList (encPair encNat encBool)) encCNF := by
  unfold atLeast encCNF
  fun_prop

/-- **The left set reduces to `SAT`:** an instance `x` with one bit per occurrence goes to
`x.formula` with the clauses saying that the assignment is at least `x.word`, and any other
instance to the unsatisfiable formula with an empty clause. -/
theorem LeftSAT_polyTimeReducible_SAT :
    PolyTimeReducible encLeftSAT encCNF LeftSAT SAT := by
  refine ⟨fun x =>
      if x.word.length = x.formula.vars.length then
        SAT.atLeast (x.formula.vars.zip x.word) ++ x.formula
      else [[]],
    ?_, fun ⟨φ, w⟩ => ?_⟩
  · have hφ : ComputableInPolyTime (fun x : LeftSATInstance => x.formula) encLeftSAT
        (encList (encList (encPair encNat encBool))) := by
      change ComputableInPolyTime LeftSATInstance.formula encLeftSAT encCNF
      fun_prop
    have hw : ComputableInPolyTime (fun x : LeftSATInstance => x.word) encLeftSAT
        (encList encBool) := ComputableInPolyTime.bitsToList.comp (by fun_prop)
    unfold encCNF
    fun_prop
  · rw [mem_LeftSAT_iff_atLeast]
    dsimp only
    split_ifs with h
    · exact and_iff_right h
    · exact iff_of_false (not_and_of_not_left _ h) fun ⟨_, hσ⟩ => by simp at hσ

/-- **The left set of `SAT` is in `NP`.** -/
theorem LeftSAT_mem_NP : LeftSAT ∈ NP encLeftSAT :=
  LeftSAT_polyTimeReducible_SAT.mem_NP SAT.mem_NP

/-- **`SAT` reduces to its left set:** pair a formula with the all-`false` word, which is at most
every witness. -/
theorem SAT_polyTimeReducible_LeftSAT :
    PolyTimeReducible encCNF encLeftSAT SAT LeftSAT := by
  refine ⟨fun φ => ⟨φ, List.replicate φ.vars.length false⟩, by fun_prop, fun φ => ?_⟩
  rw [mem_LeftSAT]
  refine ⟨fun ⟨σ, hσ⟩ => ⟨List.length_replicate .., σ, hσ, ?_⟩, fun ⟨_, σ, hσ, _⟩ => ⟨σ, hσ⟩⟩
  simpa using WitnessTree.replicate_false_le (w := φ.vars.map σ)

/-! ### The witness tree of `SAT` -/

namespace SAT

/-- Strict verifier for `SAT` matching `LeftSAT`: accepts `(φ, w)` iff `w` gives the values of a
satisfying assignment along `φ.vars` consistently across repeated occurrences. -/
@[expose] def strictVerifier (p : CNF ℕ × List Bool) : Bool :=
  verifier p && decide (p.2 = p.1.vars.map (assignment p.1 p.2))

private theorem strictVerifier_eq_true_iff {φ : CNF ℕ} {w : List Bool} :
    strictVerifier (φ, w) = true ↔ ∃ σ, φ.eval σ = true ∧ w = φ.vars.map σ := by
  simp only [strictVerifier, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hV, hw⟩ => ⟨assignment φ w, hV, hw⟩, ?_⟩
  rintro ⟨σ, hσ, rfl⟩
  have hcongr : ∀ v ∈ φ.vars, assignment φ (φ.vars.map σ) v = σ v :=
    fun v hv => assignment_vars_map φ σ hv
  exact ⟨(CNF.eval_congr hcongr).trans hσ,
    List.map_congr_left fun v hv => (hcongr v hv).symm⟩

private theorem computableInPolyTime_strictVerifier :
    ComputableInPolyTime strictVerifier (encPair encCNF encBits) encBool := by
  have hmap : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => p.1.vars.map (assignment p.1 p.2))
      (encPair encCNF encBits) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (by fun_prop) computableInPolyTime_assignment
  exact ComputableInPolyTime.bool_and' computableInPolyTime_verifier
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encCNF encBits) hmap)

/-- **The binary witness tree of `SAT`**, with witnesses `φ.vars.map σ` of length `φ.vars.length`
matching `LeftSAT`. -/
def witnessTree : WitnessTree encCNF SAT where
  len φ := φ.vars.length
  verify := strictVerifier
  len_polytime := computableInPolyTime_vars_length .id'
  verify_polytime := computableInPolyTime_strictVerifier
  mem_iff φ := by
    refine ⟨fun ⟨σ, hσ⟩ => ⟨φ.vars.map σ, List.length_map ..,
      strictVerifier_eq_true_iff.2 ⟨σ, hσ, rfl⟩⟩, ?_⟩
    rintro ⟨w, -, hw⟩
    obtain ⟨σ, hσ, -⟩ := strictVerifier_eq_true_iff.1 hw
    exact ⟨σ, hσ⟩

@[simp] theorem witnessTree_len (φ : CNF ℕ) : witnessTree.len φ = φ.vars.length := by rfl

@[simp] theorem witnessTree_verify : witnessTree.verify = strictVerifier := by rfl

/-- The left set of `SAT.witnessTree` is `LeftSAT`. -/
theorem mem_witnessTree_leftSet_iff {φ : CNF ℕ} {w : List Bool} :
    (φ, w) ∈ witnessTree.leftSet ↔ ⟨φ, w⟩ ∈ LeftSAT := by
  simp only [WitnessTree.leftSet, witnessTree, mem_LeftSAT, Set.mem_ofPred_eq,
    strictVerifier_eq_true_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, -, ⟨σ, hσ, rfl⟩, hle⟩
    exact ⟨σ, hσ, hle⟩
  · rintro ⟨σ, hσ, hle⟩
    exact ⟨φ.vars.map σ, List.length_map .., ⟨σ, hσ, rfl⟩, hle⟩

/-- **The left set of `SAT.witnessTree` reduces to `SAT`.** -/
theorem witnessTree_leftSet_polyTimeReducible_SAT :
    PolyTimeReducible (encPair encCNF encBits) encCNF witnessTree.leftSet SAT :=
  PolyTimeReducible.trans
    ⟨fun p : CNF ℕ × List Bool => ⟨p.1, p.2⟩,
      ComputableInPolyTime.of_eq fun p => (encLeftSAT_apply ⟨p.1, p.2⟩).symm,
      fun ⟨_, _⟩ => mem_witnessTree_leftSet_iff⟩
    LeftSAT_polyTimeReducible_SAT

/-- **The prefix set of `SAT.witnessTree` reduces to `SAT`:** fix the first `u.length` occurrences
of `φ` to the bits of `u` via unit clauses. -/
theorem witnessTree_prefixSet_polyTimeReducible_SAT :
    PolyTimeReducible (encPair encCNF encBits) encCNF witnessTree.prefixSet SAT := by
  refine ⟨fun p => if p.2.length ≤ p.1.vars.length then units (p.1.vars.zip p.2) ++ p.1 else [[]],
    ?_, fun ⟨φ, u⟩ => ?_⟩
  · have hφ : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.1) (encPair encCNF encBits)
        (encList (encList (encPair encNat encBool))) :=
      ComputableInPolyTime.fst encCNF encBits
    have hu : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.2) (encPair encCNF encBits)
        (encList encBool) := ComputableInPolyTime.bitsToList.comp (by fun_prop)
    unfold units encCNF
    fun_prop
  · simp only [WitnessTree.prefixSet, witnessTree, Set.mem_ofPred_eq, strictVerifier_eq_true_iff]
    split_ifs with hlen
    · refine (and_iff_right hlen).trans ?_
      rw [mem_SAT, CNF.Satisfiable]
      simp only [eval_units_append]
      constructor
      · rintro ⟨_, -, ⟨σ, hσ, rfl⟩, hpref⟩
        refine ⟨σ, fun l hl => ?_, hσ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        have hi' : i < u.length := by simp at hi; omega
        have htake : (φ.vars.map σ).take u.length = u := by
          obtain ⟨t, ht⟩ := hpref
          rw [← ht, List.take_left]
        have := congrArg (·[i]?) htake
        simp only [List.getElem?_take_of_lt hi', List.getElem?_map,
          List.getElem?_eq_getElem (hi'.trans_le hlen), List.getElem?_eq_getElem hi',
          Option.map_some, Option.some.injEq] at this
        simpa [List.getElem_zip] using this
      · rintro ⟨σ, hzip, hσ⟩
        refine ⟨φ.vars.map σ, List.length_map .., ⟨σ, hσ, rfl⟩, ?_⟩
        refine ⟨(φ.vars.map σ).drop u.length, ?_⟩
        have htake : (φ.vars.map σ).take u.length = u := by
          refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
          have hzi : i < (φ.vars.zip u).length := by simp; omega
          have hmem : (φ.vars.zip u)[i] ∈ φ.vars.zip u := List.getElem_mem hzi
          simpa [List.getElem_zip] using hzip _ hmem
        conv_rhs => rw [← List.take_append_drop u.length (φ.vars.map σ)]
        rw [htake]
    · exact iff_of_false (not_and_of_not_left _ hlen) fun ⟨_, hσ⟩ => by simp at hσ

end SAT

end Cslib.Complexity
