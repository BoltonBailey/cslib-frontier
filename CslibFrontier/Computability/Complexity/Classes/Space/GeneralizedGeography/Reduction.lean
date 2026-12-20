/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GeneralizedGeography
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PolyTime

/-!
# Generalized Geography is `PSPACE`-hard

The reduction of [Sipser, Theorem 8.14][Sipser2013] for the vertex version of Generalized
Geography [Lichtenstein and Sipser][LichtensteinSipser1980], which adapts Schaefer's reduction from
quantified formulas to geography games [Schaefer1978], starts from true quantified Boolean formulas
in alternating prenex conjunctive normal form (`Cslib.Complexity.TQBFCNF`)
`∃ x₀, ∀ x₁, ⋯, ∃ x_{n-2}, ∀ x_{n-1}, ψ`. The graph of such a formula
(`Cslib.Complexity.GeneralizedGeography.formulaGraph`) has a diamond for each quantifier `j`: an
arc from its top to each of two value nodes, the nodes of `false` and of `true`, an arc from each
value node to its bottom, and an arc from the bottom to the top of the next diamond. Three moves
cross a diamond, so the first player chooses the value at the tops of the diamonds of the
existential quantifiers and the second player at those of the universal quantifiers. After the
last diamond the first player moves to a chooser node, from which the second player picks a
clause, and from the node of a clause the first player may move to the value node of `¬b` in the
diamond of the last quantifier over `x`, for each literal `(x, b)` of the clause. That node is
unvisited exactly when the literal is true, and from it the second player can only move to the
bottom of the diamond, already visited, and loses. The first player starts on the top of the first
diamond.

So the first player wins exactly when the existential player wins the game in which the moves
choose the values of the quantified variables and the formula `ψ` must hold
(`Cslib.Complexity.GeneralizedGeography.geographyWins_formulaGraph`), which is the value of the
formula (`Cslib.Logic.PL.QBF.eval_rounds_eq_true_iff`). An instance whose formula is not closed is
mapped to a graph without arcs, where the first player loses
(`Cslib.Complexity.GeneralizedGeography.reduce`).

## Main definitions

* `Cslib.Complexity.GeneralizedGeography.formulaGraph`: the graph of a formula.
* `Cslib.Complexity.GeneralizedGeography.visOf`: the vertices visited after some diamonds.
* `Cslib.Complexity.GeneralizedGeography.reduce`: the reduction from `TQBFCNF`.

## Main results

* `Cslib.Complexity.GeneralizedGeography.mem_formulaArcs`: the arcs of the graph of a formula, and
  the arcs from each kind of vertex
  (`Cslib.Complexity.GeneralizedGeography.mk_topNode_mem_formulaArcs_iff`, …).
* `Cslib.Complexity.GeneralizedGeography.geographyWins_topNode_lt`,
  `Cslib.Complexity.GeneralizedGeography.geographyWins_topNode_length`: crossing a diamond, and the
  end of a play.
* `Cslib.Complexity.GeneralizedGeography.geographyWins_formulaGraph`: the first player wins on the
  graph of a formula exactly when the existential player wins the game of the formula.
* `Cslib.Complexity.GeneralizedGeography.updates_eq_getD_lastIdx`: a variable takes the value of
  its last quantifier.
* `Cslib.Complexity.GeneralizedGeography.reduce_mem_iff`,
  `Cslib.Complexity.GeneralizedGeography.computableInPolyTime_reduce`: the reduction is
  correct and polynomial-time.
* `Cslib.Complexity.polyTimeReducible_TQBFCNF_GeneralizedGeography`,
  `Cslib.Complexity.GeneralizedGeography_pspaceHard`: Generalized Geography is `PSPACE`-hard.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 8.14][Sipser2013]
* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
* [T. J. Schaefer, *On the complexity of some two-person perfect-information games*][Schaefer1978]
-/

public section

namespace Cslib.Complexity

namespace GeneralizedGeography

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### The graph of a formula -/

/-- The top of diamond `j`. -/
def topNode (j : ℕ) : ℕ := Nat.pair 0 j

/-- The node of the value `b` in diamond `j`. -/
def valueNode (j : ℕ) (b : Bool) : ℕ := Nat.pair 1 (Nat.pair j b.toNat)

/-- The bottom of diamond `j`. -/
def bottomNode (j : ℕ) : ℕ := Nat.pair 2 j

/-- The node from which the second player picks a clause. -/
def chooserNode : ℕ := Nat.pair 3 0

/-- The node of clause `i`. -/
def clauseNode (i : ℕ) : ℕ := Nat.pair 4 i

/-- The arcs of diamond `j`. -/
private def diamondArcs (j : ℕ) : List (ℕ × ℕ) :=
  [(topNode j, valueNode j false), (topNode j, valueNode j true),
    (valueNode j false, bottomNode j), (valueNode j true, bottomNode j),
    (bottomNode j, topNode (j + 1))]

/-- The position of the last quantifier over `x` in the list `xs` of quantified variables. -/
def lastIdx (xs : List ℕ) (x : ℕ) : ℕ := xs.length - 1 - xs.reverse.idxOf x

/-- The arcs from the node of clause `i`: to the value node of `¬b` in the diamond of the last
quantifier over `x`, for each literal `(x, b)` of the clause with a quantified variable. -/
private def literalArcs (xs : List ℕ) (i : ℕ) (c : Clause ℕ) : List (ℕ × ℕ) :=
  (c.filter fun l => decide (l.1 ∈ xs)).map fun l =>
    (clauseNode i, valueNode (lastIdx xs l.1) (!l.2))

/-- The arcs of the graph of a formula `ψ` with quantified variables `xs`. -/
def formulaArcs (xs : List ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range xs.length).flatMap diamondArcs ++ (topNode xs.length, chooserNode) ::
    ((List.range ψ.length).map fun i => (chooserNode, clauseNode i)) ++
      ψ.zipIdx.flatMap fun c => literalArcs xs c.2 c.1

/-- **The graph of a formula**: its arcs, and as vertices the top of the first diamond and the
targets of the arcs. -/
def formulaGraph (xs : List ℕ) (ψ : CNF ℕ) : Graph :=
  ⟨topNode 0 :: (formulaArcs xs ψ).map Prod.snd, formulaArcs xs ψ⟩

/-- **The reduction from `TQBFCNF`**: the graph of the formula, from the top of the first diamond,
when the formula is closed, and a graph without arcs otherwise. -/
def reduce (x : PrenexCNF) : GeneralizedGeographyInstance :=
  if x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.rounds)) then
    ⟨formulaGraph (QBF.roundVars x.rounds) x.matrix, topNode 0⟩
  else ⟨⟨[0], []⟩, 0⟩

/-! ### The arcs -/

section Arcs

variable {xs : List ℕ} {ψ : CNF ℕ} {u w : ℕ}

/-- **The arcs of the graph of a formula**: those of the diamonds `j < xs.length`, the arc from the
top of diamond `xs.length` to the chooser node, the arcs from the chooser node to the clause nodes,
and the arcs from the node of clause `i` to the value node of `!b` in the diamond of the last
quantifier over `x`, for each literal `(x, b)` of clause `i` with `x ∈ xs`. -/
theorem mem_formulaArcs :
    (u, w) ∈ formulaArcs xs ψ ↔
      (∃ j < xs.length, (u = topNode j ∧ ∃ b, w = valueNode j b) ∨
        (∃ b, u = valueNode j b ∧ w = bottomNode j) ∨ (u = bottomNode j ∧ w = topNode (j + 1))) ∨
      (u = topNode xs.length ∧ w = chooserNode) ∨
      (∃ i < ψ.length, u = chooserNode ∧ w = clauseNode i) ∨
      (∃ i, ∃ h : i < ψ.length, ∃ l ∈ ψ[i], l.1 ∈ xs ∧ u = clauseNode i ∧
        w = valueNode (lastIdx xs l.1) (!l.2)) := by
  have hd (j : ℕ) : (u, w) ∈ diamondArcs j ↔ (u = topNode j ∧ ∃ b, w = valueNode j b) ∨
      (∃ b, u = valueNode j b ∧ w = bottomNode j) ∨ (u = bottomNode j ∧ w = topNode (j + 1)) := by
    simp only [diamondArcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      Bool.exists_bool, and_or_left, or_assoc]
  have hl : (∃ c ∈ ψ.zipIdx, (u, w) ∈ literalArcs xs c.2 c.1) ↔ ∃ i, ∃ h : i < ψ.length,
      ∃ l ∈ ψ[i], l.1 ∈ xs ∧ u = clauseNode i ∧ w = valueNode (lastIdx xs l.1) (!l.2) := by
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, literalArcs, List.mem_map,
      List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, i⟩, ⟨hi, hc⟩, l, ⟨hl, hlx⟩, hu, hw⟩ =>
        ⟨i, hi, l, hc.symm ▸ hl, hlx, hu.symm, hw.symm⟩,
      fun ⟨i, hi, l, hl, hlx, hu, hw⟩ => ⟨(ψ[i], i), ⟨hi, rfl⟩, l, ⟨hl, hlx⟩, hu.symm, hw.symm⟩⟩
  simp only [formulaArcs, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_map, hd, hl, Prod.mk.injEq, or_assoc, @eq_comm _ chooserNode,
    @eq_comm _ (clauseNode _)]

theorem mk_topNode_mem_formulaArcs_iff {j : ℕ} :
    (topNode j, w) ∈ formulaArcs xs ψ ↔
      (j < xs.length ∧ ∃ b, w = valueNode j b) ∨ (j = xs.length ∧ w = chooserNode) := by
  simp [mem_formulaArcs, topNode, valueNode, bottomNode, chooserNode, clauseNode, Nat.pair_eq_pair]

theorem mk_valueNode_mem_formulaArcs_iff {j : ℕ} {b : Bool} (hj : j < xs.length) :
    (valueNode j b, w) ∈ formulaArcs xs ψ ↔ w = bottomNode j := by
  simp [mem_formulaArcs, topNode, valueNode, bottomNode, chooserNode, clauseNode, Nat.pair_eq_pair,
    hj]

theorem mk_bottomNode_mem_formulaArcs_iff {j : ℕ} (hj : j < xs.length) :
    (bottomNode j, w) ∈ formulaArcs xs ψ ↔ w = topNode (j + 1) := by
  simp [mem_formulaArcs, topNode, valueNode, bottomNode, chooserNode, clauseNode, Nat.pair_eq_pair,
    hj]

theorem mk_chooserNode_mem_formulaArcs_iff :
    (chooserNode, w) ∈ formulaArcs xs ψ ↔ ∃ i < ψ.length, w = clauseNode i := by
  simp [mem_formulaArcs, topNode, valueNode, bottomNode, chooserNode, clauseNode, Nat.pair_eq_pair]

theorem mk_clauseNode_mem_formulaArcs_iff {i : ℕ} :
    (clauseNode i, w) ∈ formulaArcs xs ψ ↔
      ∃ h : i < ψ.length, ∃ l ∈ ψ[i], l.1 ∈ xs ∧ w = valueNode (lastIdx xs l.1) (!l.2) := by
  simp only [mem_formulaArcs, clauseNode, topNode, valueNode, bottomNode, chooserNode,
    Nat.pair_eq_pair, Nat.reduceEqDiff, false_and, and_false, exists_false, false_or, true_and]
  exact ⟨fun ⟨_, hi, l, hl, hlx, h, hw⟩ => h ▸ ⟨hi, l, hl, hlx, hw⟩,
    fun ⟨hi, l, hl, hlx, hw⟩ => ⟨i, hi, l, hl, hlx, rfl, hw⟩⟩

end Arcs

/-! ### Visited vertices -/

section Visited

variable {z : List Bool} {j : ℕ}

/-- The vertices visited once the values `z` have been chosen in the first `z.length` diamonds,
with the token on the top of the next one. -/
def visOf (z : List Bool) : List ℕ :=
  (List.range (z.length + 1)).map topNode ++ (List.range z.length).map bottomNode ++
    (List.range z.length).map fun j => valueNode j (z.getD j false)

private theorem topNode_mem_visOf : topNode j ∈ visOf z ↔ j ≤ z.length := by
  simp [visOf, topNode, bottomNode, valueNode, Nat.pair_eq_pair]

private theorem bottomNode_mem_visOf : bottomNode j ∈ visOf z ↔ j < z.length := by
  simp [visOf, topNode, bottomNode, valueNode, Nat.pair_eq_pair]

private theorem chooserNode_notMem_visOf : chooserNode ∉ visOf z := by
  simp [visOf, topNode, bottomNode, valueNode, chooserNode, Nat.pair_eq_pair]

private theorem clauseNode_notMem_visOf {i : ℕ} : clauseNode i ∉ visOf z := by
  simp [visOf, topNode, bottomNode, valueNode, clauseNode, Nat.pair_eq_pair]

theorem valueNode_inj {i : ℕ} {b c : Bool} : valueNode j b = valueNode i c ↔ j = i ∧ b = c := by
  cases b <;> cases c <;> simp [valueNode, Nat.pair_eq_pair]

private theorem valueNode_mem_visOf {b : Bool} :
    valueNode j b ∈ visOf z ↔ j < z.length ∧ b = z.getD j false := by
  simp only [visOf, List.mem_append, List.mem_map, List.mem_range, topNode, bottomNode, valueNode,
    Nat.pair_eq_pair, Nat.reduceEqDiff, false_and, and_false, exists_false, false_or, true_and]
  exact ⟨fun ⟨a, ha, hja, hba⟩ => hja ▸ ⟨ha, by cases b <;> cases h : z.getD a false <;> simp_all⟩,
    fun ⟨hj, hb⟩ => ⟨j, hj, rfl, by simp [hb]⟩⟩

/-- Crossing a diamond visits its value node, its bottom and the next top. -/
private theorem mem_visOf_append {b : Bool} {u : ℕ} :
    u ∈ visOf (z ++ [b]) ↔
      u ∈ topNode (z.length + 1) :: bottomNode z.length :: valueNode z.length b :: visOf z := by
  have hval : (List.range z.length).map (fun j => valueNode j ((z ++ [b]).getD j false)) =
      (List.range z.length).map (fun j => valueNode j (z.getD j false)) :=
    List.map_congr_left fun j hj => by rw [List.getD_append _ _ _ _ (List.mem_range.1 hj)]
  have hlast : (z ++ [b]).getD z.length false = b := by simp
  simp only [visOf, List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton, hval, hlast, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact iff_of_eq (by ac_rfl)

end Visited

/-! ### The game on the graph of a formula -/

section Game

variable {xs : List ℕ} {ψ : CNF ℕ}

/-- On the graph of a formula every arc leads to a vertex. -/
theorem geographyWins_formulaGraph_iff {vis : List ℕ} {v : ℕ} :
    (formulaGraph xs ψ).GeographyWins vis v ↔ ∃ w, (v, w) ∈ formulaArcs xs ψ ∧ w ∉ vis ∧
      ¬(formulaGraph xs ψ).GeographyWins (w :: vis) w := by
  rw [Graph.geographyWins_iff]
  dsimp only [formulaGraph]
  refine exists_congr fun w => ⟨fun ⟨h, _, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, ?_, h'⟩⟩
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) h)

private theorem lastIdx_lt {x : ℕ} (hx : x ∈ xs) : lastIdx xs x < xs.length := by
  have := List.length_pos_of_mem hx
  unfold lastIdx
  omega

/-- From a value node whose bottom is visited, the player to move loses. -/
private theorem not_geographyWins_valueNode {vis : List ℕ} {j : ℕ} {c : Bool} (hj : j < xs.length)
    (hvis : bottomNode j ∈ vis) : ¬(formulaGraph xs ψ).GeographyWins vis (valueNode j c) := by
  rw [geographyWins_formulaGraph_iff]
  rintro ⟨w, hw, hwvis, -⟩
  exact hwvis ((mk_valueNode_mem_formulaArcs_iff hj).1 hw ▸ hvis)

/-- From the node of a clause, with every bottom visited, the first player wins exactly when the
value node of the negation of some literal of the clause is unvisited. -/
private theorem geographyWins_clauseNode {vis : List ℕ} {i : ℕ} (hi : i < ψ.length)
    (hvis : ∀ j < xs.length, bottomNode j ∈ vis) :
    (formulaGraph xs ψ).GeographyWins vis (clauseNode i) ↔
      ∃ l ∈ ψ[i], l.1 ∈ xs ∧ valueNode (lastIdx xs l.1) (!l.2) ∉ vis := by
  rw [geographyWins_formulaGraph_iff]
  constructor
  · rintro ⟨w, hw, hwvis, -⟩
    obtain ⟨hi', l, hl, hlx, rfl⟩ := mk_clauseNode_mem_formulaArcs_iff.1 hw
    exact ⟨l, hl, hlx, hwvis⟩
  · rintro ⟨l, hl, hlx, hvis'⟩
    exact ⟨_, mk_clauseNode_mem_formulaArcs_iff.2 ⟨hi, l, hl, hlx, rfl⟩, hvis',
      not_geographyWins_valueNode (lastIdx_lt hlx)
        (List.mem_cons_of_mem _ (hvis _ (lastIdx_lt hlx)))⟩

/-- **The end of a play**: after the last diamond, the first player wins exactly when the chosen
values satisfy the formula. -/
theorem geographyWins_topNode_length {z : List Bool} (hz : z.length = xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (formulaGraph xs ψ).GeographyWins (visOf z) (topNode xs.length) ↔
      ψ.eval (fun x => z.getD (lastIdx xs x) false) = true := by
  have hclause (i : ℕ) (hi : i < ψ.length) :
      (formulaGraph xs ψ).GeographyWins (clauseNode i :: chooserNode :: visOf z) (clauseNode i) ↔
        Clause.eval (fun x => z.getD (lastIdx xs x) false) ψ[i] = true := by
    rw [geographyWins_clauseNode hi fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (bottomNode_mem_visOf.2 (hz ▸ hj))), Clause.eval_eq_true_iff]
    refine exists_congr fun ⟨x, b⟩ => and_congr_right fun hl => ?_
    have hlx : x ∈ xs := hvars _ (List.getElem_mem hi) (x, b) hl
    have hlt : lastIdx xs x < z.length := hz ▸ lastIdx_lt hlx
    simp only [List.mem_cons, valueNode_mem_visOf, not_or, hlx, hlt, true_and]
    cases z.getD (lastIdx xs x) false <;> cases b <;>
      simp [valueNode, clauseNode, chooserNode, Nat.pair_eq_pair]
  have hcl_notMem (i : ℕ) : clauseNode i ∉ chooserNode :: visOf z :=
    mt List.mem_cons.1
      (not_or.2 ⟨by simp [clauseNode, chooserNode, Nat.pair_eq_pair], clauseNode_notMem_visOf⟩)
  rw [geographyWins_formulaGraph_iff]
  simp only [mk_topNode_mem_formulaArcs_iff, lt_irrefl, false_and, false_or, true_and,
    exists_eq_left, chooserNode_notMem_visOf, not_false_eq_true]
  rw [geographyWins_formulaGraph_iff, CNF.eval_eq_true_iff]
  simp only [mk_chooserNode_mem_formulaArcs_iff, not_exists, not_and, not_not]
  exact ⟨fun h c hc => let ⟨i, hi, hci⟩ := List.getElem_of_mem hc;
      hci ▸ (hclause i hi).1 (h _ ⟨i, hi, rfl⟩ (hcl_notMem i)),
    fun h _ ⟨i, hi, hw⟩ _ => hw ▸ (hclause i hi).2 (h _ (List.getElem_mem hi))⟩

/-- **Crossing a diamond**: from its top, the player to move wins exactly when some value leaves
the other player to move on the top of the next diamond in a losing position. -/
theorem geographyWins_topNode_lt {z : List Bool} (hj : z.length < xs.length) :
    (formulaGraph xs ψ).GeographyWins (visOf z) (topNode z.length) ↔
      ∃ b, ¬(formulaGraph xs ψ).GeographyWins (visOf (z ++ [b])) (topNode (z.length + 1)) := by
  have hstep (b : Bool) :
      ¬(formulaGraph xs ψ).GeographyWins (valueNode z.length b :: visOf z)
          (valueNode z.length b) ↔
        ¬(formulaGraph xs ψ).GeographyWins (visOf (z ++ [b])) (topNode (z.length + 1)) := by
    have hb : bottomNode z.length ∉ valueNode z.length b :: visOf z := by
      simp only [List.mem_cons, bottomNode_mem_visOf, lt_irrefl, or_false]
      simp [bottomNode, valueNode, Nat.pair_eq_pair]
    have ht : topNode (z.length + 1) ∉ bottomNode z.length :: valueNode z.length b :: visOf z := by
      simp only [List.mem_cons, topNode_mem_visOf, Nat.not_succ_le_self, or_false]
      simp [topNode, bottomNode, valueNode, Nat.pair_eq_pair]
    rw [geographyWins_formulaGraph_iff]
    simp only [mk_valueNode_mem_formulaArcs_iff hj, exists_eq_left, hb, not_false_eq_true,
      true_and, not_not]
    rw [geographyWins_formulaGraph_iff]
    simp only [mk_bottomNode_mem_formulaArcs_iff hj, exists_eq_left, ht, not_false_eq_true,
      true_and, Graph.geographyWins_congr (fun _ => mem_visOf_append.symm)]
  rw [geographyWins_formulaGraph_iff]
  simp only [mk_topNode_mem_formulaArcs_iff, hj, hj.ne, false_and, or_false, true_and]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, _, hlose⟩ => ⟨b, (hstep b).1 hlose⟩, fun ⟨b, h⟩ =>
    ⟨_, ⟨b, rfl⟩, fun h' => lt_irrefl _ (valueNode_mem_visOf.1 h').1, (hstep b).2 h⟩⟩

/-- **The game on the graph of a formula**, from the top of diamond `j` after the values `z` have
been chosen: the player to move, the first player when `j` is even, wins exactly when the
quantifiers over the remaining `k` variables, starting with `∃` when `j` is even, hold. -/
private theorem geographyWins_topNode (heven : Even xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    ∀ (k : ℕ) (z : List Bool), z.length + k = xs.length →
      ((formulaGraph xs ψ).GeographyWins (visOf z) (topNode z.length) ↔
        ((z.length % 2 == 0) = true ↔ Alternation (z.length % 2 == 0) (List.replicate k 1)
          fun z' => ψ.eval (fun x => (z ++ z').getD (lastIdx xs x) false) = true))
  | 0, z, hz => by
    have hz' : z.length = xs.length := by omega
    simpa [hz', Nat.even_iff.1 heven] using geographyWins_topNode_length hz' hvars
  | k + 1, z, hz => by
    have ih (b : Bool) := geographyWins_topNode heven hvars k (z ++ [b])
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at ih
    rw [geographyWins_topNode_lt (by omega), List.replicate_succ]
    rcases Nat.mod_two_eq_zero_or_one z.length with h | h <;>
      simp only [Nat.add_mod, h, Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, beq_self_eq_true,
        Bool.false_eq_true, true_iff, false_iff, alternation_true_one_cons,
        alternation_false_one_cons, ih, not_forall, not_not]

/-- **The first player wins on the graph of a formula** exactly when the existential player wins
the game of single-bit moves in which the moves choose the values of the quantified variables,
alternately existentially and universally, and the formula must hold, each variable taking the
value of its last quantifier. -/
theorem geographyWins_formulaGraph (heven : Even xs.length)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (formulaGraph xs ψ).GeographyWins [topNode 0] (topNode 0) ↔
      Alternation true (List.replicate xs.length 1)
        fun z => ψ.eval (fun x => z.getD (lastIdx xs x) false) = true := by
  simpa [visOf] using geographyWins_topNode heven hvars xs.length [] (by simp)

end Game

/-! ### The reduction -/

/-- A variable takes the value of its last update. -/
theorem updates_eq_getD_lastIdx (σ : ℕ → Bool) :
    ∀ (xs : List ℕ) (z : List Bool), z.length = xs.length → ∀ x ∈ xs,
      QBF.updates σ xs z x = z.getD (lastIdx xs x) false
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, [], hz, _, _ => absurd hz (by simp)
  | v :: vs, b :: bs, hz, x, hx => by
    rw [QBF.updates]
    by_cases hxs : x ∈ vs
    · have hlt : vs.reverse.idxOf x < vs.length := by
        simpa using List.idxOf_lt_length_of_mem (List.mem_reverse.2 hxs)
      rw [updates_eq_getD_lastIdx _ vs bs (Nat.succ.inj hz) x hxs, lastIdx, lastIdx,
        List.reverse_cons, List.idxOf_append_of_mem (List.mem_reverse.2 hxs), List.length_cons,
        show vs.length + 1 - 1 - vs.reverse.idxOf x = (vs.length - 1 - vs.reverse.idxOf x) + 1 by
          omega, List.getD_cons_succ]
    · obtain rfl : x = v := by simpa [hxs] using hx
      simp [QBF.updates_of_notMem hxs, lastIdx,
        List.idxOf_append_of_notMem (mt List.mem_reverse.1 hxs)]

/-- **The reduction is correct**: the first player wins on the graph of an instance exactly when
its formula is a true closed formula. -/
theorem reduce_mem_iff (x : PrenexCNF) :
    reduce x ∈ GeneralizedGeography ↔ x ∈ TQBFCNF := by
  obtain ⟨ps, ψ⟩ := x
  dsimp only [reduce]
  split_ifs with hall
  · have hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    have heven : Even (QBF.roundVars ps).length :=
      ⟨ps.length, (QBF.length_roundVars ps).trans (two_mul _)⟩
    rw [mem_GeneralizedGeography, geographyWins_formulaGraph heven hvars, mk_mem_TQBFCNF,
      mem_TQBF_iff_of_closed ((QBF.closed_rounds_ofCNF_iff ps ψ).2 hvars) (fun _ => false),
      QBF.eval_rounds_eq_true_iff, ← QBF.length_roundVars]
    refine alternation_congr_of_length fun z hz => ?_
    rw [QBF.eval_ofCNF]
    refine Eq.congr_left (CNF.eval_congr fun v hv => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    obtain ⟨c, hc, hlc⟩ := List.mem_flatten.1 hl
    exact (updates_eq_getD_lastIdx _ _ z
      (sum_replicate_one (QBF.roundVars ps).length ▸ hz) l.1 (hvars c hc l hlc)).symm
  · refine iff_of_false notMem_GeneralizedGeography_of_nil fun h => hall ?_
    simpa only [List.all_eq_true, decide_eq_true_eq] using
      (QBF.closed_rounds_ofCNF_iff ps ψ).1 (mk_mem_TQBFCNF.mp h).1

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem computableInPolyTime_topNode {j : γ → ℕ}
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => topNode (j x)) encIn encNat := by polytime [topNode]

@[fun_prop]
theorem computableInPolyTime_valueNode {j : γ → ℕ} {b : γ → Bool}
    (hj : ComputableInPolyTime j encIn encUnary)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => valueNode (j x) (b x)) encIn encNat := by polytime [valueNode]

@[fun_prop]
theorem computableInPolyTime_bottomNode {j : γ → ℕ}
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => bottomNode (j x)) encIn encNat := by polytime [bottomNode]

@[fun_prop]
theorem computableInPolyTime_clauseNode {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => clauseNode (i x)) encIn encNat := by polytime [clauseNode]

private theorem computableInPolyTime_diamondArcs {j : γ → ℕ}
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => diamondArcs (j x)) encIn
      (encList (encProd encNat encNat)) := by
  fun_prop [diamondArcs]

attribute [local fun_prop] computableInPolyTime_diamondArcs

@[fun_prop]
theorem computableInPolyTime_lastIdx {xs : γ → List ℕ} {v : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => lastIdx (xs x) (v x)) encIn encUnary := by
  fun_prop [lastIdx]

private theorem computableInPolyTime_literalArcs {xs : γ → List ℕ} {i : γ → ℕ}
    {c : γ → Clause ℕ} (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun x => literalArcs (xs x) (i x) (c x)) encIn
      (encList (encProd encNat encNat)) := by
  unfold literalArcs
  simp only [List.decide_mem_eq_any]
  fun_prop

attribute [local fun_prop] computableInPolyTime_literalArcs

/-- The graph of a formula is polynomial-time in its quantified variables and its clauses. -/
@[fun_prop]
theorem computableInPolyTime_formulaGraph {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => formulaGraph (xs x) (ψ x)) encIn encGraph := by
  fun_prop [formulaGraph, formulaArcs]

/-- **The reduction is polynomial-time.** -/
theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encPrenexCNF encGeneralizedGeography := by
  unfold reduce QBF.roundVars
  simp only [List.decide_mem_eq_any]
  polytime

end PolyTime

end GeneralizedGeography

open GeneralizedGeography Turing.MultiTapeTM

/-- **`TQBFCNF` reduces to Generalized Geography** [Sipser, Theorem 8.14][Sipser2013]
[LichtensteinSipser1980]. -/
theorem polyTimeReducible_TQBFCNF_GeneralizedGeography :
    PolyTimeReducible encPrenexCNF encGeneralizedGeography TQBFCNF GeneralizedGeography :=
  ⟨reduce, computableInPolyTime_reduce, fun x => (reduce_mem_iff x).symm⟩

/-- **Generalized Geography is `PSPACE`-hard** [Sipser, Theorem 8.14][Sipser2013]
[LichtensteinSipser1980]. -/
theorem GeneralizedGeography_pspaceHard :
    PSPACEHard encGeneralizedGeography GeneralizedGeography :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_GeneralizedGeography

end Cslib.Complexity
