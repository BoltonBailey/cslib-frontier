/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Computability.Circuit.Boolean.Sparse
import CslibFrontier.Computability.Complexity.Classes.Sparse.BoundedTruthTable
import CslibFrontier.Computability.Complexity.Classes.Sparse.Conjunctive
import CslibFrontier.Computability.Complexity.Classes.Sparse.Fortune
import CslibFrontier.Computability.Complexity.Classes.Sparse.Mahaney
import CslibFrontier.Computability.Complexity.Classes.Sparse.OneQuery
import CslibFrontier.Computability.Complexity.Classes.Sparse.Prune
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Sparse problems and bounded truth-table tree pruning

Sparse and non-sparse problems; the left set and binary witness tree of `SAT` (including a
repeated-variable boundary witness for `SAT.strictVerifier`); `SEARCH-RIGHT`, `SEARCH-LEFT` and
`PRUNE` on concrete levels satisfying `Cslib.Complexity.BTT.mem_searchRight` and
`Cslib.Complexity.BTT.getElem_mem_prune`; Hausdorff decompositions of the parity truth table and
conjunctive tally reductions of Hausdorff sets; `Cslib.Complexity.BTT.accepts` and
`Cslib.Complexity.BTT.accepts_iff` on `SAT.witnessTree` (with both broken and valid queries); a
non-SAT `WitnessTree` built via `WitnessTree.ofWitnessSet` satisfying all hypotheses of
`Cslib.Complexity.BTT.mem_P_of_leftSet_polyTimeCTTReducible`; and the unified sparse-hardness
corollaries (Fortune, Mahaney — including universe polymorphism at `Type 1` — one-query,
conjunctive for `SAT` and `UNSAT`, and bounded truth-table for `SAT` and `UNSAT`).
-/

namespace CslibFrontierTests.SparseHardSets

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Sparse problems -/

/-- Words of even length consisting only of `true`s. -/
private def evenOnes : Set (List Bool) := {w | Even w.length ∧ ∀ b ∈ w, b = true}

example : evenOnes ∈ SPARSE encBits ∧ (evenOnes : Language Bool) ∈ Circuits.Boolean.PPoly :=
  ⟨mem_SPARSE_of_unary fun _ hw => hw.2,
    Circuits.Boolean.PPoly.of_mem_SPARSE (mem_SPARSE_of_unary fun _ hw => hw.2)⟩

/-- A finite problem over an infinite type with any encoding, and its subsets. -/
example (enc : ℕ ↪ List Bool) : ({0, 5, 7} : Set ℕ) ∈ SPARSE enc ∧ ({5} : Set ℕ) ∈ SPARSE enc :=
  let h : ({0, 5, 7} : Set ℕ) ∈ SPARSE enc := (Set.toFinite _).mem_SPARSE
  ⟨h, mem_SPARSE_of_subset (by simp) h⟩

/-- All words are not sparse, so neither are all formulas through their encodings. -/
example : (Set.univ : Set (List Bool)) ∉ SPARSE encBits ∧
    (Set.univ : Set (List Bool)) ∉ SPARSE (Function.Embedding.refl _) := by
  refine ⟨univ_notMem_SPARSE, fun h => univ_notMem_SPARSE ?_⟩
  simpa using image_mem_SPARSE_encBits_iff.mpr h

/-! ### The left set and witness tree of `SAT` -/

/-- The clauses of `SAT.atLeast`: one for each position with the value `true`, listing the
variables at earlier positions with the value `false` and its own. -/
example : SAT.atLeast [(0, true), (1, false), (2, true)] = [[(0, true)], [(1, true), (2, true)]] :=
  by decide

/-- `SAT.atLeast` compares lexicographically: the assignment `0 ↦ false, 1 ↦ true, 2 ↦ false`
reads `[false, true, false]` along `0, 1, 2`, which is below `[true, false, true]` and above
`[false, false, true]`. -/
example : (SAT.atLeast [(0, true), (1, false), (2, true)]).eval (· == 1) = false ∧
    (SAT.atLeast [(0, false), (1, false), (2, true)]).eval (· == 1) = true ∧
    ¬([true, false, true] ≤ [false, true, false]) ∧ [false, false, true] ≤ [false, true, false] :=
  by decide

/-- The only witness of `¬x₀ ∧ x₁` is `[false, true]`, so its left set contains `[false, false]`
and `[false, true]` but not `[true, false]`. -/
example : (⟨[[(0, false)], [(1, true)]], [false, false]⟩ : LeftSATInstance) ∈ LeftSAT ∧
    (⟨[[(0, false)], [(1, true)]], [false, true]⟩ : LeftSATInstance) ∈ LeftSAT ∧
    (⟨[[(0, false)], [(1, true)]], [true, false]⟩ : LeftSATInstance) ∉ LeftSAT := by
  refine ⟨⟨rfl, (· == 1), rfl, by decide⟩, ⟨rfl, (· == 1), rfl, by decide⟩, ?_⟩
  rintro ⟨-, σ, hσ, hle⟩
  have h0 : σ 0 = false := by
    simpa [CNF.eval, Clause.eval, Literal.eval] using (List.all_eq_true.1 hσ) _ List.mem_cons_self
  have hv : CNF.vars [[((0 : ℕ), false)], [(1, true)]] = [0, 1] := rfl
  rw [hv, List.map_cons, List.map_cons, List.map_nil, h0] at hle
  revert hle
  cases σ 1 <;> decide

/-- Boundary witness for repeated variables: in `¬x₀ ∧ ¬x₀`, `φ.vars = [0, 0]`, so `SAT.verifier`
ignores the second bit and accepts `[false, true]`, while `SAT.strictVerifier` requires consistent
values across repeated occurrences and rejects `[false, true]`. -/
example :
    SAT.verifier ([[(0, false)], [(0, false)]], [false, true]) = true ∧
    SAT.strictVerifier ([[(0, false)], [(0, false)]], [false, true]) = false ∧
    SAT.strictVerifier ([[(0, false)], [(0, false)]], [false, false]) = true := by
  decide

/-- `SAT` and its left/prefix sets reduce to each other, and `enc_structure` composes cleanly. -/
example : PolyTimeReducible encCNF encLeftSAT SAT LeftSAT ∧
    LeftSAT ∈ NP encLeftSAT ∧
    PolyTimeReducible (encProd encCNF encBits) encCNF SAT.witnessTree.leftSet SAT ∧
    PolyTimeReducible (encProd encCNF encBits) encCNF SAT.witnessTree.prefixSet SAT ∧
    ComputableInPolyTime
      (fun x : LeftSATInstance => (⟨x.formula, true :: x.word⟩ : LeftSATInstance))
      encLeftSAT encLeftSAT :=
  ⟨SAT_polyTimeReducible_LeftSAT, LeftSAT_mem_NP,
    SAT.witnessTree_leftSet_polyTimeReducible_SAT,
    SAT.witnessTree_prefixSet_polyTimeReducible_SAT, by fun_prop⟩

/-! ### `SEARCH-RIGHT`, `SEARCH-LEFT` and `PRUNE` -/

/-- `SEARCH-RIGHT` with the queries `n ↦ [n / 2]`: with the bound `1` it keeps `1`, whose successor
`2` asks the new query `1` while one query has been seen, and the last node; with the bound `2` it
also keeps `3`, whose successor asks the new query `2` while two have been seen. -/
example : BTT.searchRight (fun n : ℕ => [n / 2]) 1 [0, 1, 2, 3, 4, 5] = [1, 5] ∧
    BTT.searchRight (fun n : ℕ => [n / 2]) 2 [0, 1, 2, 3, 4, 5] = [1, 3, 5] := by
  decide

/-- `SEARCH-RIGHT` keeps the end of a run whose queries lie in a set with one member: the queries of
`0` and `1` are `0`, and `2` asks `1`. -/
example : 1 ∈ BTT.searchRight (fun n : ℕ => [n / 2]) 1 [0, 1, 2, 3, 4, 5] :=
  BTT.mem_searchRight (K := {0}) (A := [0]) (B := [2, 3, 4, 5])
    (fun T hT => (Finset.card_le_card (s := T) (t := {0}) fun u hu => by simpa using hT u hu).trans
      (by simp))
    (by decide) fun z hz => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact ⟨1, by decide, by simp⟩

/-- The sets `C 0 = {0, …, 6}`, `C 1 = {2, …, 6}`, `C 2 = {2, 3}` and `C 3 = ∅`, a Hausdorff
decomposition `(C 0 \ C 1) ∪ (C 2 \ C 3) = {0, 1, 2, 3}`. -/
private def hausdorff : ℕ → ℕ → Bool
  | 0, y => y ≤ 6
  | 1, y => 2 ≤ y && y ≤ 6
  | 2, y => 2 ≤ y && y ≤ 3
  | _, _ => false

/-- One query per node and set: `0` for the members of `C j`, and a query naming the node
otherwise, so that each `C j` reduces conjunctively to `{0}`. -/
private def hausdorffQueries (j y : ℕ) : List ℕ := [if hausdorff j y then 0 else y + 1]

/-- On the level `0, …, 7`: `SEARCH-RIGHT` from `0` keeps `6`, the end of the run in `C 0`, and the
last node; `SEARCH-LEFT` from `6` keeps `2`, the start of the run in `C 1`, and the first node;
`PRUNE` keeps `3`, the last node of `{0, 1, 2, 3}`. -/
example : BTT.searchRightFrom (hausdorffQueries 0) 1 (List.range 8) 0 = [6, 7] ∧
    BTT.searchLeftFrom (hausdorffQueries 1) 1 (List.range 8) 6 = [2, 0] ∧
    BTT.prune hausdorffQueries 1 2 (List.range 8) = [0, 1, 2, 3, 6, 7] := by
  decide

/-- The hypotheses of `BTT.getElem_mem_prune` hold for this decomposition, with the target `{0}`
and the bound `1`. -/
example : (List.range 8)[3] ∈ BTT.prune hausdorffQueries 1 2 (List.range 8) :=
  BTT.getElem_mem_prune (C := fun j y => hausdorff j y = true) (K := fun _ => {w | w = 0})
    (by decide) (fun j y _ h => by rcases j with _ | _ | _ | j <;> simp_all [hausdorff]; omega)
    (by decide) (by decide)
    fun _ _ T hT => Finset.card_le_one.2 fun a ha b hb => (hT a ha).trans (hT b hb).symm

/-! ### Hausdorff decompositions and bounded truth-table search -/

/-- The parity of the number of `true` answers. -/
private def parityTable (v : List Bool) : Bool := v.count true % 2 == 1

/-- Below the answers `11`, the chain `11 > 10` alternates from `false` to `true`, so `11` is in the
first Hausdorff set of the parity table; `10` is in the zeroth, where the parity is `true`. -/
example : BTT.Hausdorff parityTable [true, true] 1 ∧ BTT.Hausdorff parityTable [true, false] 0 :=
  ⟨⟨[true, true], [[true, false]], by unfold BTT.StepBelow; decide, rfl, by decide, by decide⟩,
    ⟨[true, false], [], by simp, rfl, by decide, by decide⟩⟩

/-- The Hausdorff decomposition of the parity table: the answers `10` lie in the zeroth set and
not the first one, and the answers `11` in no difference `C (2 d) \ C (2 d + 1)`. -/
example : (∃ d < 2, BTT.Hausdorff parityTable [true, false] (2 * d) ∧
      ¬BTT.Hausdorff parityTable [true, false] (2 * d + 1)) ∧
    ¬∃ d < 2, BTT.Hausdorff parityTable [true, true] (2 * d) ∧
      ¬BTT.Hausdorff parityTable [true, true] (2 * d + 1) :=
  ⟨(BTT.eq_true_iff_exists_hausdorff (by decide)).1 (by decide),
    fun h => absurd ((BTT.eq_true_iff_exists_hausdorff (by decide)).2 h) (by decide)⟩

/-- The Hausdorff sets of the identity one-query reduction of any set of natural numbers to itself
reduce conjunctively to tally problems. -/
example (B : Set ℕ) (j : ℕ) : ∃ A : Set ℕ, PolyTimeCTTReducible encUnary encUnary
    {n | BTT.Hausdorff (fun v => v.headD false)
      (truthTableAnswers ((fun p : ℕ × ℕ => p.1) ⁻¹' B) (fun _ => 1) n) j} A :=
  BTT.exists_polyTimeCTTReducible_hausdorff (k := 1) (d := fun p => p.2.headD false)
    ⟨B, .refl _ _⟩ (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => le_rfl) j

/-- Queries that do not come from a reduction break the procedure on `SAT`: with the queries
`[|p.1| + p.2.count true + j]` and bound `0`, `x₀ ∧ x₁` is accepted, `x₀ ∧ ¬x₁` is rejected, and
`x₀ ∧ ¬x₀` is rejected. -/
example :
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(1, true)]] = true ∧
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(1, false)]] = false ∧
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(0, false)]] = false := by
  decide

open Classical in
/-- The hypotheses of `BTT.accepts_iff` are satisfiable for `SAT.witnessTree`: `leftSet` is
`C 0 \ C 1` for `C 0 = leftSet` and `C j = ∅` otherwise, which reduce conjunctively to `∅`. -/
example (φ : CNF ℕ) :
    BTT.accepts SAT.witnessTree.len SAT.witnessTree.verify
      (fun j p => if j = 0 ∧ p ∈ SAT.witnessTree.leftSet then [] else [0]) 1 1 φ = true ↔
      φ ∈ SAT := by
  refine BTT.accepts_iff SAT.witnessTree (C := fun j p => j = 0 ∧ p ∈ SAT.witnessTree.leftSet)
    (K := fun _ => ∅) (M := 0) (fun j p h => absurd h.1 (by omega)) (fun p => ?_)
    (fun j _ p => ?_) (fun j _ u _ w hw => ?_) le_rfl
  · exact ⟨fun h => ⟨0, by omega, ⟨rfl, h⟩, fun h' => absurd h'.1 (by omega)⟩,
      fun ⟨_, _, ⟨_, h⟩, _⟩ => h⟩
  · split <;> simp_all
  · split at hw <;> simp_all

/-! ### Non-SAT `WitnessTree` instantiation of Arvind–Köbler–Mundhenk Theorem 3.4 -/

/-- A non-SAT verifier on unary numbers: witnesses of `n` are length-`n` bit strings containing at
least two `true` bits, verifying `{n : ℕ | 2 ≤ n}`. -/
private def twoTrueVerify (p : ℕ × List Bool) : Bool := decide (2 ≤ p.2.count true)

/-- The witness set of `twoTrueVerify`: length-`n` bit strings with at least two `true` bits. -/
private def twoTrueWitnesses : Set (ℕ × List Bool) :=
  {x | x.2.length = x.1 ∧ twoTrueVerify x = true}

private theorem computableInPolyTime_twoTrueVerify :
    ComputableInPolyTime twoTrueVerify (encProd encUnary encBits) encBool := by
  unfold twoTrueVerify
  fun_prop

private theorem twoTrueWitnesses_mem_P : twoTrueWitnesses ∈ P (encProd encUnary encBits) := by
  have := computableInPolyTime_twoTrueVerify
  exact ⟨fun x => decide (x.2.length = x.1) && twoTrueVerify x, by fun_prop,
    fun x => by simp [twoTrueWitnesses]⟩

private theorem length_eq_of_mem_twoTrueWitnesses :
    ∀ x ∈ twoTrueWitnesses, x.2.length = Polynomial.X.eval (encUnary x.1).length := fun x hx => by
  simpa using hx.1

private theorem image_fst_twoTrueWitnesses : Prod.fst '' twoTrueWitnesses = {n : ℕ | 2 ≤ n} := by
  refine Set.ext fun n => ⟨?_, fun hn => ⟨(n, List.replicate n true), ?_, rfl⟩⟩
  · rintro ⟨⟨m, w⟩, ⟨hlen, hw⟩, rfl⟩
    exact (of_decide_eq_true hw).trans ((List.count_le_length ..).trans_eq hlen)
  · simpa [twoTrueWitnesses, twoTrueVerify] using hn

/-- The witness tree of `{n : ℕ | 2 ≤ n}` constructed from its witness set. -/
private noncomputable def twoTrueTree : WitnessTree encUnary {n : ℕ | 2 ≤ n} :=
  WitnessTree.ofWitnessSet twoTrueWitnesses_mem_P length_eq_of_mem_twoTrueWitnesses
    image_fst_twoTrueWitnesses

/-- Concrete evaluation of `BTT.accepts` on the non-SAT witness tree `twoTrueTree`. -/
example :
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 1 = false ∧
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 2 = true ∧
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 3 = true := by
  decide

/-- Full non-vacuous instantiation of `BTT.mem_P_of_leftSet_polyTimeCTTReducible` on the non-SAT
`WitnessTree` `twoTrueTree`: its left set reduces by a `0`-query bounded truth-table reduction to
the empty sparse set, yielding `{n : ℕ | 2 ≤ n} ∈ P encUnary`. -/
example : {n : ℕ | 2 ≤ n} ∈ P encUnary := by
  refine BTT.mem_P_of_leftSet_polyTimeCTTReducible twoTrueTree (B := (∅ : Set ℕ))
    (S := (∅ : Set ℕ)) (encB := encUnary) (encC := encUnary)
    (Set.finite_empty.mem_SPARSE) (.refl encUnary ∅) ?_
  refine ⟨0, fun _ => 0, fun _ => 0,
    fun p => decide (p.1.2.length = p.1.1 ∧ 2 ≤ p.1.1),
    ⟨by fun_prop, by fun_prop, by fun_prop, fun _ => le_rfl⟩, fun ⟨n, w⟩ => ?_⟩
  simp only [WitnessTree.leftSet, twoTrueTree, WitnessTree.ofWitnessSet_len,
    WitnessTree.ofWitnessSet_verify, twoTrueWitnesses, Polynomial.eval_X, encUnary_apply,
    List.length_replicate, twoTrueVerify, decide_eq_true_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hw => ⟨?_, fun hn => ⟨List.replicate n true,
    List.length_replicate .., by simpa using hn, ?_⟩⟩
  · rintro ⟨v, rfl, hv, -⟩
    exact hv.2.trans (List.count_le_length ..)
  · clear hn
    induction w generalizing n with
    | nil => cases hw; exact le_rfl
    | cons b w ih =>
      cases n with
      | zero => simp at hw
      | succ n =>
        rw [List.replicate_succ, Cslib.ForMathlib.List.cons_le_cons_iff']
        cases b
        · exact .inl rfl
        · exact .inr ⟨rfl, ih n (by simpa using hw)⟩

/-! ### Unified sparse-hardness corollaries and universe polymorphism -/

/-- `Fortune.SAT_mem_P`, `Mahaney.SAT_mem_P`, `coNPHard.P_eq_NP_of_mem_SPARSE`, and
`NPHard.P_eq_NP_of_mem_SPARSE` preserve universe polymorphism (`β : Type 1`). -/
example {S : Set (ULift.{1} (List Bool))}
    (encU : ULift.{1} (List Bool) ↪ List Bool)
    (hS : S ∈ SPARSE encU) :
    (PolyTimeReducible encCNF encU UNSAT S → SAT ∈ P encCNF) ∧
    (PolyTimeReducible encCNF encU SAT S → SAT ∈ P encCNF) ∧
    (coNPHard encU S → P encCNF = NP encCNF) ∧
    (NPHard encU S → P encCNF = NP encCNF) :=
  ⟨Fortune.SAT_mem_P hS, Mahaney.SAT_mem_P hS,
    fun h => coNPHard.P_eq_NP_of_mem_SPARSE h hS encCNF,
    fun h => NPHard.P_eq_NP_of_mem_SPARSE h hS encCNF⟩

/-- Under `P ≠ NP`, no sparse set is hard for `NP` or `coNP` under many-one, one-query,
conjunctive, or bounded truth-table reductions. -/
example {S : Set (List Bool)} (hS : S ∈ SPARSE encBits) (hne : P encCNF ≠ NP encCNF) :
    ¬coNPHard encBits S ∧
    ¬NPHard encBits S ∧
    ¬PolyTimeKTruthTableReducible 1 encCNF encBits SAT S ∧
    ¬PolyTimeCTTReducible encCNF encBits SAT S ∧
    ¬PolyTimeCTTReducible encCNF encBits UNSAT S ∧
    ¬PolyTimeBTTReducible encCNF encBits SAT S ∧
    ¬PolyTimeBTTReducible encCNF encBits UNSAT S :=
  ⟨fun h => hne (coNPHard.P_eq_NP_of_mem_SPARSE h hS encCNF),
    fun h => hne (NPHard.P_eq_NP_of_mem_SPARSE h hS encCNF),
    fun h => hne (OneQuery.P_eq_NP_of_mem_SPARSE h hS encCNF),
    fun h => hne (Conjunctive.P_eq_NP_of_mem_SPARSE h hS encCNF),
    fun h => hne (Conjunctive.P_eq_NP_of_UNSAT_mem_SPARSE h hS encCNF),
    fun h => hne (BTT.P_eq_NP_of_mem_SPARSE h hS encCNF),
    fun h => hne (BTT.P_eq_NP_of_UNSAT_mem_SPARSE h hS encCNF)⟩

end CslibFrontierTests.SparseHardSets
