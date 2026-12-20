/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import CslibFrontier.Foundations.Data.BitString.Graph
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Ramsey CNF formulas, query search problems, and tree-like resolution

This module defines the propositional Ramsey formula `RAMSEY_{N, k, l}` and the total query
search problem `RAMSEY(N, k, l)` over unordered edges `Cslib.BitString.Graph.Edge N` of the
complete graph `K_N`, connecting `Cslib.ForMathlib.SimpleGraph.ramseyNumber` to
`Cslib.Logic.PL.CNF`, `Cslib.DecisionTree.FindsFalsifiedClause`, and tree-like resolution
(`Cslib.Logic.PL.CNF.Derivation`):

1. **Computable edge-coloring correspondence (`graphOfColoring`, `coloringOfGraph`)**:
   - Reuses `Cslib.BitString.Graph.Edge N` (`{e : Sym2 (Fin N) // ¬e.IsDiag}`),
     `Cslib.BitString.Graph.edge`, `edge_comm`, `toFinset_edge`, and `edgeCount_eq_choose`.
   - Unlike `Cslib.BitString.Graph.graph` / `ofGraph` (which index coordinates through the
     `noncomputable` equivalence `edgeEquiv : Edge N ≃ Fin (edgeCount N)`), `graphOfColoring` and
     `coloringOfGraph` operate directly on computable edge colorings `Edge N → Bool`.
2. **Ramsey CNF formula and total query search problem**:
   - `Cslib.Complexity.Ramsey.ramseyFormula N k l`: the CNF forbidding red (`true`) `k`-cliques
     and blue (`false`) `l`-independent sets. It is satisfiable iff
     `N < Cslib.ForMathlib.SimpleGraph.ramseyNumber k l` (`ramseyFormula_satisfiable_iff`).
   - `Cslib.Complexity.Ramsey.RamseyWitness N` and
     `Cslib.Complexity.Ramsey.ramseyQueryProblem N k l`: given `x : Edge N → Bool`, find a
     monochromatic `k`-clique (`isRed = true`) or `l`-independent set (`isRed = false`), which is
     total whenever `Cslib.ForMathlib.SimpleGraph.ramseyNumber k l ≤ N`
     (`exists_ramseyQueryProblem`) and maps each witness to a falsified clause of
     `ramseyFormula N k l` (`ramseyQueryProblem_falsifies_clause`).
3. **Query decision trees and tree-like resolution refutations**:
   - Any decision tree `t : DecisionTree (Edge N) (RamseyWitness N)` solving
     `ramseyQueryProblem N k l` yields a DPLL search tree
     `t.map RamseyWitness.toClause` finding a falsified clause of `ramseyFormula N k l`
     (`findsFalsifiedClause_of_solves_ramseyQueryProblem`) and hence a tree-like resolution
     refutation with `d.size + 1 ≤ 2 * t.leafCount` and `d.toDecisionTree.rank ≤ t.rank`
     (`exists_derivation_of_solves_ramseyQueryProblem`).
   - Whenever `Cslib.ForMathlib.SimpleGraph.ramseyNumber k l ≤ N`, a decision tree of depth at most
     `N.choose 2` solves `ramseyQueryProblem N k l`
     (`exists_decisionTree_solves_ramseyQueryProblem`), and `ramseyFormula N k l` has a tree-like
     resolution refutation iff `Cslib.ForMathlib.SimpleGraph.ramseyNumber k l ≤ N`
     (`nonempty_derivation_ramseyFormula_iff`).

Exact small Ramsey thresholds (`R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18`) live
in `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Small`.

## Main definitions

* `Cslib.Complexity.Ramsey.graphOfColoring`, `Cslib.Complexity.Ramsey.coloringOfGraph`:
  computable correspondence between `Edge N → Bool` and `SimpleGraph (Fin N)`.
* `Cslib.Complexity.Ramsey.RamseyWitness`, `Cslib.Complexity.Ramsey.RamseyWitness.toClause`:
  monochromatic clique/independent-set witness and its corresponding clause.
* `Cslib.Complexity.Ramsey.ramseyFormula`: the CNF formula `RAMSEY_{N, k, l}`.
* `Cslib.Complexity.Ramsey.ramseyQueryProblem`: the query search problem `RAMSEY(N, k, l)`.

## Main results

* `Cslib.Complexity.Ramsey.ramseyFormula_satisfiable_iff`: satisfiability characterizes
  `N < Cslib.ForMathlib.SimpleGraph.ramseyNumber k l`.
* `Cslib.Complexity.Ramsey.exists_ramseyQueryProblem`: totality for `R(k, l) ≤ N`.
* `Cslib.Complexity.Ramsey.ramseyQueryProblem_falsifies_clause`: every solution yields a falsified
  clause of `ramseyFormula N k l`.
* `Cslib.Complexity.Ramsey.findsFalsifiedClause_of_solves_ramseyQueryProblem`,
  `Cslib.Complexity.Ramsey.exists_derivation_of_solves_ramseyQueryProblem`: decision trees solving
  `RAMSEY(N, k, l)` compile to DPLL trees and tree-like resolution refutations preserving leaf
  count and Ehrenfeucht–Haussler rank.
* `Cslib.Complexity.Ramsey.exists_decisionTree_solves_ramseyQueryProblem`,
  `Cslib.Complexity.Ramsey.nonempty_derivation_ramseyFormula_iff`: depth-`C(N, 2)` decision-tree
  solvability and exact tree-like refutability threshold `R(k, l) ≤ N`.
-/

public section

open Finset SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.BitString.Graph Cslib.Logic.PL

namespace Cslib.Complexity.Ramsey

/-! ### Clique edges and computable `SimpleGraph (Fin N)` correspondence -/

private theorem exists_endpoints {N : ℕ} (e : Edge N) :
    ∃ u v : Fin N, ∃ h : u ≠ v, e = edge h := by
  rcases e with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    exact ⟨u, v, hne, rfl⟩

/-- Simple graph on `Fin N` whose edges are the pairs colored `true` (red). Unlike
`Cslib.BitString.Graph.graph`, this takes a direct `Edge N → Bool` coloring without going through
`noncomputable edgeEquiv`. -/
@[expose] def graphOfColoring {N : ℕ} (x : Edge N → Bool) : SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, x (edge h) = true
  symm := ⟨fun u v ⟨h, hx⟩ => ⟨h.symm, by rwa [← edge_comm h]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelGraphOfColoring {N : ℕ} (x : Edge N → Bool) :
    DecidableRel (graphOfColoring x).Adj := fun u v =>
  if h : u = v then isFalse fun ⟨hne, _⟩ => hne h
  else if hx : x (edge h) = true then isTrue ⟨h, hx⟩
  else isFalse fun ⟨_, hx'⟩ => hx hx'

/-- Edge coloring `Edge N → Bool` induced by a simple graph on `Fin N`. -/
@[expose] def coloringOfGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Edge N → Bool := fun e =>
  e.val.lift ⟨fun u v => decide (G.Adj u v), fun u v => by simp [G.adj_comm]⟩

@[simp] theorem coloringOfGraph_edge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {u v : Fin N} (h : u ≠ v) :
    coloringOfGraph G (edge h) = decide (G.Adj u v) := rfl

@[simp] theorem graphOfColoring_coloringOfGraph {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    graphOfColoring (coloringOfGraph G) = G := by
  ext u v
  simp only [graphOfColoring, coloringOfGraph_edge, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩

@[simp] theorem coloringOfGraph_graphOfColoring {N : ℕ} (x : Edge N → Bool) :
    coloringOfGraph (graphOfColoring x) = x := by
  funext e
  obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
  rw [coloringOfGraph_edge]
  cases hx : x (edge hne)
  · exact decide_eq_false fun ⟨_, h⟩ => Bool.false_ne_true (hx.symm.trans h)
  · exact decide_eq_true ⟨hne, hx⟩

theorem isClique_graphOfColoring_iff {N : ℕ} (x : Edge N → Bool) (S : Finset (Fin N)) :
    (graphOfColoring x).IsClique (S : Set (Fin N)) ↔ ∀ e ∈ cliqueEdges S, x e = true := by
  constructor
  · intro h e he
    obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
    obtain ⟨hu, hv⟩ := (edge_mem_cliqueEdges hne).mp he
    exact (h hu hv hne).2
  · intro h u hu v hv hne
    exact ⟨hne, h (edge hne) ((edge_mem_cliqueEdges hne).mpr ⟨hu, hv⟩)⟩

theorem isIndepSet_graphOfColoring_iff {N : ℕ} (x : Edge N → Bool) (S : Finset (Fin N)) :
    (graphOfColoring x).IsIndepSet (S : Set (Fin N)) ↔ ∀ e ∈ cliqueEdges S, x e = false := by
  constructor
  · intro h e he
    obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
    obtain ⟨hu, hv⟩ := (edge_mem_cliqueEdges hne).mp he
    exact Bool.eq_false_iff.mpr fun ht => h hu hv hne ⟨hne, ht⟩
  · intro h u hu v hv hne ⟨_, ht⟩
    have hf := h (edge hne) ((edge_mem_cliqueEdges hne).mpr ⟨hu, hv⟩)
    exact Bool.false_ne_true (hf.symm.trans ht)

/-! ### The Ramsey CNF formula `RAMSEY_{N, k, l}` and search problem `RAMSEY(N, k, l)` -/

/-- The all-negative clause forbidding a red (`true`) clique on `S`. -/
@[expose] noncomputable def redCliqueClause {N : ℕ} (S : Finset (Fin N)) : Clause (Edge N) :=
  (cliqueEdges S).toList.map fun e => (e, false)

/-- The all-positive clause forbidding a blue (`false`) independent set on `T`. -/
@[expose] noncomputable def blueCliqueClause {N : ℕ} (T : Finset (Fin N)) : Clause (Edge N) :=
  (cliqueEdges T).toList.map fun e => (e, true)

/-- The Ramsey CNF formula `RAMSEY_{N, k, l}` over edge variables `Edge N`:
forbids every red `k`-clique and every blue `l`-independent set. -/
@[expose] noncomputable def ramseyFormula (N k l : ℕ) : CNF (Edge N) :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).toList.map redCliqueClause) ++
    ((Finset.powersetCard l (Finset.univ : Finset (Fin N))).toList.map blueCliqueClause)

private theorem eval_map_cliqueEdges_eq_false_iff {N : ℕ} (x : Edge N → Bool)
    (S : Finset (Fin N)) (pol : Bool) :
    Clause.eval x ((cliqueEdges S).toList.map fun e => (e, pol)) = false ↔
      ∀ e ∈ cliqueEdges S, x e = !pol := by
  rw [Clause.eval_eq_false_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

theorem mem_ramseyFormula_iff {N k l : ℕ} {c : Clause (Edge N)} :
    c ∈ ramseyFormula N k l ↔
      (∃ S : Finset (Fin N), #S = k ∧ c = redCliqueClause S) ∨
        (∃ T : Finset (Fin N), #T = l ∧ c = blueCliqueClause T) := by
  simp only [ramseyFormula, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor <;> rintro (⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩)
  · exact Or.inl ⟨S, hS, rfl⟩
  · exact Or.inr ⟨T, hT, rfl⟩
  · exact Or.inl ⟨S, hS, rfl⟩
  · exact Or.inr ⟨T, hT, rfl⟩

theorem redCliqueClause_mem_ramseyFormula {N k l : ℕ} {S : Finset (Fin N)} (hS : #S = k) :
    redCliqueClause S ∈ ramseyFormula N k l :=
  mem_ramseyFormula_iff.mpr (Or.inl ⟨S, hS, rfl⟩)

theorem blueCliqueClause_mem_ramseyFormula {N k l : ℕ} {T : Finset (Fin N)} (hT : #T = l) :
    blueCliqueClause T ∈ ramseyFormula N k l :=
  mem_ramseyFormula_iff.mpr (Or.inr ⟨T, hT, rfl⟩)

theorem eval_redCliqueClause_eq_false_iff {N : ℕ} (x : Edge N → Bool) (S : Finset (Fin N)) :
    (redCliqueClause S).eval x = false ↔ (graphOfColoring x).IsClique (S : Set (Fin N)) :=
  (eval_map_cliqueEdges_eq_false_iff x S false).trans (isClique_graphOfColoring_iff x S).symm

theorem eval_blueCliqueClause_eq_false_iff {N : ℕ} (x : Edge N → Bool) (T : Finset (Fin N)) :
    (blueCliqueClause T).eval x = false ↔ (graphOfColoring x).IsIndepSet (T : Set (Fin N)) :=
  (eval_map_cliqueEdges_eq_false_iff x T true).trans (isIndepSet_graphOfColoring_iff x T).symm

/-- `x` satisfies `ramseyFormula N k l` iff `graphOfColoring x` is `k`-clique-free and
`l`-independent-set-free. -/
theorem ramseyFormula_eval_iff {N k l : ℕ} (x : Edge N → Bool) :
    (ramseyFormula N k l).eval x = true ↔
      (graphOfColoring x).CliqueFree k ∧ (graphOfColoring x).IndepSetFree l := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun S hS => ?_, fun T hT => ?_⟩
    · have ht := h _ (redCliqueClause_mem_ramseyFormula hS.card_eq)
      have hf := (eval_redCliqueClause_eq_false_iff x S).mpr hS.isClique
      exact Bool.false_ne_true (hf.symm.trans ht)
    · have ht := h _ (blueCliqueClause_mem_ramseyFormula hT.card_eq)
      have hf := (eval_blueCliqueClause_eq_false_iff x T).mpr hT.isIndepSet
      exact Bool.false_ne_true (hf.symm.trans ht)
  · rintro ⟨hcf, hif⟩ c hc
    rcases mem_ramseyFormula_iff.mp hc with ⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩
    · cases hev : (redCliqueClause S).eval x
      · exact absurd ⟨(eval_redCliqueClause_eq_false_iff x S).mp hev, hS⟩ (hcf S)
      · rfl
    · cases hev : (blueCliqueClause T).eval x
      · exact absurd ⟨(eval_blueCliqueClause_eq_false_iff x T).mp hev, hT⟩ (hif T)
      · rfl

/-- `ramseyFormula N k l` is satisfiable iff
`N < Cslib.ForMathlib.SimpleGraph.ramseyNumber k l`. -/
theorem ramseyFormula_satisfiable_iff {N k l : ℕ} :
    (ramseyFormula N k l).Satisfiable ↔ N < ramseyNumber k l := by
  have hcard := card_lt_ramseyNumber_iff (V := Fin N) (k := k) (l := l)
  rw [Fintype.card_fin] at hcard
  rw [hcard]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨graphOfColoring x, (ramseyFormula_eval_iff x).mp hx⟩
  · rintro ⟨G, hcf, hif⟩
    classical
    refine ⟨coloringOfGraph G, (ramseyFormula_eval_iff _).mpr ?_⟩
    simpa [graphOfColoring_coloringOfGraph] using And.intro hcf hif

/-- A witness for the Ramsey search problem `RAMSEY(N, k, l)`: a vertex subset `verts` together
with its claimed monochromatic color (`isRed = true` for a red clique, `isRed = false` for a
blue independent set). -/
structure RamseyWitness (N : ℕ) where
  /-- The vertex subset forming the candidate clique or independent set. -/
  verts : Finset (Fin N)
  /-- Claimed color: `true` for a red clique, `false` for a blue independent set. -/
  isRed : Bool

/-- The axiom clause of `ramseyFormula` corresponding to a `RamseyWitness`. -/
@[expose] noncomputable def RamseyWitness.toClause {N : ℕ} (w : RamseyWitness N) :
    Clause (Edge N) :=
  if w.isRed then redCliqueClause w.verts else blueCliqueClause w.verts

/-- The Ramsey total query search problem `RAMSEY(N, k, l)`: given a `2`-coloring
`x : Edge N → Bool`, find a `RamseyWitness N` whose `verts` is either a red `k`-clique
(`isRed = true`) or a blue `l`-independent set (`isRed = false`). -/
@[expose] def ramseyQueryProblem (N k l : ℕ) (x : Edge N → Bool)
    (w : RamseyWitness N) : Prop :=
  (w.isRed = true ∧ (graphOfColoring x).IsNClique k w.verts) ∨
    (w.isRed = false ∧ (graphOfColoring x).IsNIndepSet l w.verts)

/-- Totality of `RAMSEY(N, k, l)` whenever
`Cslib.ForMathlib.SimpleGraph.ramseyNumber k l ≤ N`. -/
theorem exists_ramseyQueryProblem {N k l : ℕ} (hN : ramseyNumber k l ≤ N)
    (x : Edge N → Bool) :
    ∃ w : RamseyWitness N, ramseyQueryProblem N k l x w := by
  have h := exists_isNClique_or_isNIndepSet (graphOfColoring x)
    (by simpa [Fintype.card_fin] using hN)
  rcases h with ⟨S, hS⟩ | ⟨T, hT⟩
  · exact ⟨⟨S, true⟩, Or.inl ⟨rfl, hS⟩⟩
  · exact ⟨⟨T, false⟩, Or.inr ⟨rfl, hT⟩⟩

/-- Every valid `RAMSEY(N, k, l)` solution `w` yields a falsified axiom clause `w.toClause` of
`ramseyFormula N k l`. -/
theorem ramseyQueryProblem_falsifies_clause {N k l : ℕ} {x : Edge N → Bool}
    {w : RamseyWitness N} (hw : ramseyQueryProblem N k l x w) :
    w.toClause ∈ ramseyFormula N k l ∧ w.toClause.eval x = false := by
  rcases hw with ⟨h1, hcl⟩ | ⟨h0, hind⟩
  · simp only [RamseyWitness.toClause, h1, ↓reduceIte]
    exact ⟨redCliqueClause_mem_ramseyFormula hcl.card_eq,
      (eval_redCliqueClause_eq_false_iff x w.verts).mpr hcl.isClique⟩
  · simp only [RamseyWitness.toClause, h0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨blueCliqueClause_mem_ramseyFormula hind.card_eq,
      (eval_blueCliqueClause_eq_false_iff x w.verts).mpr hind.isIndepSet⟩

/-! ### Query decision trees and tree-like resolution refutations -/

private theorem rank_map {ι β γ : Type*} (f : β → γ) (t : DecisionTree ι β) :
    (t.map f).rank = t.rank := by
  induction t with
  | leaf => rfl
  | node _ _ _ ih₀ ih₁ => simp [DecisionTree.map, DecisionTree.rank, ih₀, ih₁]

/-- Every decision tree solving `RAMSEY(N, k, l)` compiles, by relabelling leaves via
`RamseyWitness.toClause`, to a DPLL search tree finding a falsified clause of
`ramseyFormula N k l`. -/
theorem findsFalsifiedClause_of_solves_ramseyQueryProblem {N k l : ℕ}
    {t : DecisionTree (Edge N) (RamseyWitness N)}
    (ht : ∀ x : Edge N → Bool, ramseyQueryProblem N k l x (t.eval x)) :
    (t.map RamseyWitness.toClause).FindsFalsifiedClause (ramseyFormula N k l) :=
  fun x => by
    simpa only [DecisionTree.eval_map] using ramseyQueryProblem_falsifies_clause (ht x)

/-- Every decision tree solving `RAMSEY(N, k, l)` yields a tree-like resolution refutation of
`ramseyFormula N k l` with fewer nodes than twice its leaf count and Ehrenfeucht–Haussler rank at
most that of the decision tree. -/
theorem exists_derivation_of_solves_ramseyQueryProblem {N k l : ℕ}
    {t : DecisionTree (Edge N) (RamseyWitness N)}
    (ht : ∀ x : Edge N → Bool, ramseyQueryProblem N k l x (t.eval x)) :
    ∃ d : (ramseyFormula N k l).Derivation [],
      d.size + 1 ≤ 2 * t.leafCount ∧ d.toDecisionTree.rank ≤ t.rank := by
  simpa only [DecisionTree.leafCount_map, rank_map] using
    (findsFalsifiedClause_of_solves_ramseyQueryProblem ht).exists_derivation_rank_le

/-- Whenever `R(k, l) ≤ N`, `RAMSEY(N, k, l)` is solved by a decision tree of depth at most
`N.choose 2`. -/
theorem exists_decisionTree_solves_ramseyQueryProblem {N k l : ℕ}
    (hN : ramseyNumber k l ≤ N) :
    ∃ t : DecisionTree (Edge N) (RamseyWitness N),
      (∀ x : Edge N → Bool, ramseyQueryProblem N k l x (t.eval x)) ∧ t.depth ≤ N.choose 2 := by
  classical
  let f : (Edge N → Bool) → RamseyWitness N := fun x => (exists_ramseyQueryProblem hN x).choose
  obtain ⟨t, ht, hdepth⟩ := DecisionTree.exists_computes f
  refine ⟨t, fun x => ?_, hdepth.trans_eq (edgeCount_eq_choose N)⟩
  rw [ht x]
  exact (exists_ramseyQueryProblem hN x).choose_spec

/-- `ramseyFormula N k l` has a tree-like resolution refutation iff
`Cslib.ForMathlib.SimpleGraph.ramseyNumber k l ≤ N`. -/
theorem nonempty_derivation_ramseyFormula_iff {N k l : ℕ} :
    Nonempty ((ramseyFormula N k l).Derivation []) ↔ ramseyNumber k l ≤ N := by
  constructor
  · rintro ⟨d⟩
    have hunsat : ¬ (ramseyFormula N k l).Satisfiable :=
      CNF.exists_refutableInSize_iff_not_satisfiable.mp ⟨d.size, d.refutableInSize⟩
    rw [ramseyFormula_satisfiable_iff] at hunsat
    omega
  · intro hN
    obtain ⟨t, ht, _⟩ := exists_decisionTree_solves_ramseyQueryProblem hN
    obtain ⟨d, _⟩ := exists_derivation_of_solves_ramseyQueryProblem ht
    exact ⟨d⟩

end Cslib.Complexity.Ramsey

end
