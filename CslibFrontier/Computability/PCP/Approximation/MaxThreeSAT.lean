/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.PolyTime

/-!
# MAX-3SAT is NP-hard to approximate

The **unsatisfiability value** `CNF.unsatVal φ` of a formula is the least proportion of its clauses
that an assignment falsifies (`CslibFrontier.Logics.Propositional.CNF.UnsatVal`), and
`1 - CNF.unsatVal φ` is its value as an instance of MAX-SAT. `GapThreeSAT s` is the gap problem of
MAX-3SAT with perfect completeness: its instances are formulas whose clauses have at most three
literals, its yes-instances are the satisfiable ones (`ThreeSAT`) and its no-instances those in
which every assignment satisfies at most the proportion `s` of the clauses.

A binary constraint on labels written in `k` bits is a conjunction of clauses of width `2 k`, one
excluding each pair of labels the constraint forbids [Arora and Barak, Chapter 11][AroraBarak09].
`Graph.toCNF` writes a constraint graph this way, and splitting the clauses to width three
(`Cslib.Complexity.toThreeSAT`) gives a gap-preserving reduction from MAX-2CSP to MAX-3SAT: every
violated edge leaves a falsified clause, and each edge produces at most
`|α| ^ 2 * max 1 (2 k - 2)` clauses.
From the gap of Dinur's construction (`Cslib.Complexity.GapTwoCSP_npHard`) over `128 = 2 ^ 7`
symbols, MAX-3SAT is NP-hard to approximate within `1 - 1 / (3 * 2 ^ 77)`: the loss is the factor
`128 ^ 2 * 12 = 3 * 2 ^ 16`. That MAX-3SAT is NP-hard to approximate within some constant is due to
Arora, Lund, Motwani, Sudan and Szegedy [AroraLundMotwaniSudanSzegedy1998].

## Main definitions

* `Cslib.PCP.Encoded.Graph.toCNF`: a constraint graph written as a formula.
* `Cslib.Complexity.GapThreeSAT`: the gap problem of MAX-3SAT with perfect completeness.

## Main results

* `Cslib.PCP.Encoded.Graph.div_le_unsatVal_toThreeSAT_toCNF`: the gap-preserving bound.
* `Cslib.Complexity.exists_linear_clause_reduction_GapTwoCSP_GapThreeSAT`: the gap reduction
  runs in polynomial time and produces at most a constant number of clauses per edge.
* `Cslib.Complexity.exists_polynomial_clause_reduction_SAT_GapThreeSAT`: the full arithmetic
  gap construction with a polynomial bound on its output clause count.
* `Cslib.Complexity.exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph`: a
  nearly linear constant-gap clause bound given a nearly linear graph with an inverse
  polylogarithmic gap.
* `Cslib.Complexity.GapThreeSAT_npHard`: distinguishing satisfiable 3CNF formulas from those in
  which every assignment satisfies at most the proportion `1 - 1 / (3 * 2 ^ 77)` of the clauses is
  NP-hard.

## References

* [S. Arora, C. Lund, R. Motwani, M. Sudan, M. Szegedy, *Proof verification and the hardness of
  approximation problems*][AroraLundMotwaniSudanSzegedy1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 11][AroraBarak09]
* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
-/

@[expose] public section

namespace Cslib.PCP.Encoded.Graph

open Cslib.Logic.PL Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {k : ℕ}

/-! ### Constraint graphs as formulas -/

/-- The clause excluding the label `p.1` at the vertex `u` and the label `p.2` at `v`. The label
of a vertex `u` is written in `k` bits, in the variables `Nat.pair u i` for `i < k`, along `e`. -/
def excludeClause (e : α ≃ (Fin k → Bool)) (u v : ℕ) (p : α × α) : Clause ℕ :=
  (List.finRange k).map (fun i : Fin k => (Nat.pair u i, !e p.1 i)) ++
    (List.finRange k).map (fun i : Fin k => (Nat.pair v i, !e p.2 i))

/-- One clause for each pair in the list `pairs` violating the constraint of the edge. -/
def edgeCNF (e : α ≃ (Fin k → Bool)) (pairs : List (α × α)) (d : Edge (α → α → Bool)) :
    CNF ℕ :=
  (pairs.filter fun p => !d.constraint p.1 p.2).map (excludeClause e d.src d.dst)

/-- A constraint graph written as a formula: one clause of width `2 k` for each edge and each pair
of labels, listed in `pairs`, that its constraint forbids. -/
def toCNF (e : α ≃ (Fin k → Bool)) (pairs : List (α × α)) (g : Graph (α → α → Bool)) : CNF ℕ :=
  g.edges.flatMap (edgeCNF e pairs)

/-- The label of the vertex `u` written by an assignment. -/
def readLabel (e : α ≃ (Fin k → Bool)) (τ : ℕ → Bool) (u : ℕ) : α :=
  e.symm fun i => τ (Nat.pair u i)

variable (e : α ≃ (Fin k → Bool)) (pairs : List (α × α))

/-- An assignment satisfies `excludeClause e u v p` exactly when it does not write the labels `p`
at `u` and `v`. -/
theorem eval_excludeClause_eq_true_iff (τ : ℕ → Bool) (u v : ℕ) (p : α × α) :
    (excludeClause e u v p).eval τ = true ↔ readLabel e τ u ≠ p.1 ∨ readLabel e τ v ≠ p.2 := by
  simp [excludeClause, Clause.eval_eq_true_iff, readLabel, Equiv.symm_apply_eq, funext_iff,
    Bool.eq_not, or_and_right, exists_or]

/-- Every clause of `toCNF` has width `2 k`. -/
theorem length_of_mem_toCNF {g : Graph (α → α → Bool)} {c : Clause ℕ}
    (hc : c ∈ toCNF e pairs g) :
    c.length = 2 * k := by
  obtain ⟨_, -, _, -, rfl⟩ := by
    simpa only [toCNF, edgeCNF, List.mem_flatMap, List.mem_map] using hc
  simp [excludeClause, two_mul]

/-- A labelling satisfying the constraint graph, written in bits, satisfies its formula. -/
theorem satisfiable_toCNF {g : Graph (α → α → Bool)} (h : (g.toGraph id).Satisfiable) :
    (toCNF e pairs g).Satisfiable := by
  obtain ⟨σ, hσ⟩ := h
  let τ : ℕ → Bool := fun n =>
    if hn : n.unpair.2 < k then e (σ n.unpair.1) ⟨n.unpair.2, hn⟩ else false
  have hτ (u : ℕ) : readLabel e τ u = σ u :=
    (Equiv.symm_apply_eq e).2 (funext fun i => by simp [τ, Nat.unpair_pair])
  refine ⟨τ, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
  obtain ⟨d, hd, ⟨a, b⟩, ⟨-, hp⟩, rfl⟩ := by
    simpa only [toCNF, edgeCNF, List.mem_flatMap, List.mem_map, List.mem_filter] using hc
  obtain ⟨i, rfl⟩ := List.get_of_mem hd
  rw [eval_excludeClause_eq_true_iff, hτ, hτ, ← not_and_or]
  rintro ⟨rfl, rfl⟩
  have hi : g.edges[i.val].constraint (σ g.edges[i.val].src) (σ g.edges[i.val].dst) = true := hσ i
  simp [hi] at hp

/-- **Every violated edge leaves a falsified clause**: an assignment falsifies at least as many
clauses of the formula as the labelling it writes violates edges, when `pairs` lists all pairs of
labels. -/
private theorem card_unsatEdges_le_countUnsat (hpairs : ∀ p, p ∈ pairs) (g : Graph (α → α → Bool))
    (τ : ℕ → Bool) :
    #((g.toGraph id).unsatEdges (readLabel e τ)) ≤ (toCNF e pairs g).countUnsat τ := by
  rw [card_unsatEdges_toGraph, CNF.countUnsat, toCNF, List.countP_flatMap]
  refine List.countP_le_sum_map fun d _ hd => List.countP_pos_iff.2
    ⟨excludeClause e d.src d.dst (readLabel e τ d.src, readLabel e τ d.dst),
      List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hpairs _, by simpa using hd⟩, rfl⟩,
      by simp [Bool.eq_false_iff, eval_excludeClause_eq_true_iff]⟩

/-- When `pairs` lists every pair of labels, the formula of a constraint graph is satisfiable
exactly when the graph is. An assignment satisfying the formula writes a labelling that violates
no edge. -/
theorem satisfiable_toCNF_iff (hpairs : ∀ p, p ∈ pairs) {g : Graph (α → α → Bool)} :
    (toCNF e pairs g).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  refine ⟨fun ⟨τ, hτ⟩ => ⟨readLabel e τ, ?_⟩, satisfiable_toCNF e pairs⟩
  simpa only [CNF.countUnsat_eq_zero_iff.2 hτ, Nat.le_zero, Finset.card_eq_zero,
    ConstraintGraph.unsatEdges_eq_empty_iff] using card_unsatEdges_le_countUnsat e pairs hpairs g τ

private theorem length_toThreeSAT_toCNF_le (g : Graph (α → α → Bool)) :
    (toThreeSAT (toCNF e pairs g)).length ≤
      g.edges.length * (pairs.length * max 1 (2 * k - 2)) := by
  rw [toThreeSAT, CNF.relabel, List.length_map, CNF.length_to3CNF,
    List.sum_map_eq_length_mul fun c hc => by rw [length_of_mem_toCNF e pairs hc],
    ← Nat.mul_assoc, toCNF, List.length_flatMap]
  exact Nat.mul_le_mul_right _ <| List.sum_map_le_length_mul fun _ _ =>
    (List.length_map _).trans_le (List.length_filter_le _ _)

/-- **MAX-2CSP reduces to MAX-3SAT, preserving the gap**: if every labelling of the constraint
graph violates the proportion `ε` of its edges, every assignment falsifies the proportion
`ε / (pairs.length * max 1 (2 k - 2))` of the clauses of its formula, split to width three. Labels
are written in `k` bits, along `e`, and `pairs` lists every pair of labels. -/
theorem div_le_unsatVal_toThreeSAT_toCNF (hpairs : ∀ p, p ∈ pairs) (g : Graph (α → α → Bool)) :
    (g.toGraph id).unsatVal / (pairs.length * max 1 (2 * k - 2) : ℕ) ≤
      (toThreeSAT (toCNF e pairs g)).unsatVal := by
  by_cases hφne : toThreeSAT (toCNF e pairs g) = []
  · have hsat : (g.toGraph id).Satisfiable :=
      (satisfiable_toCNF_iff e pairs hpairs).1 <| (mem_ThreeSAT_toThreeSAT_iff _).1 <|
        hφne.symm ▸ ⟨fun _ hc => absurd hc (by simp), ⟨fun _ => false, rfl⟩⟩
    simpa [(ConstraintGraph.unsatVal_eq_zero_iff _).2 hsat] using CNF.unsatVal_nonneg _
  refine (CNF.le_unsatVal_iff _).2 fun τ => ?_
  set φ := toCNF e pairs g
  set K := pairs.length * max 1 (2 * k - 2)
  set σ := readLabel e (τ ∘ splitVarToNat ∘ Sum.inl)
  have hcount : #((g.toGraph id).unsatEdges σ) ≤ (toThreeSAT φ).countUnsat τ :=
    (card_unsatEdges_le_countUnsat e pairs hpairs g _).trans <|
      (CNF.countUnsat_relabel ..).symm ▸
        CNF.countUnsat_comp_inl_le_countUnsat_to3CNF φ (τ ∘ splitVarToNat)
  have hL : (0 : ℝ) < (toThreeSAT φ).length := mod_cast List.length_pos_iff.mpr hφne
  have hLle : ((toThreeSAT φ).length : ℝ) ≤ g.edges.length * (K : ℕ) :=
    mod_cast length_toThreeSAT_toCNF_le e pairs g
  calc (g.toGraph id).unsatVal / (K : ℕ)
      ≤ #((g.toGraph id).unsatEdges σ) / (g.edges.length * (K : ℕ)) := by
        rw [← div_div]
        gcongr
        simpa [ConstraintGraph.unsatFrac] using (g.toGraph id).unsatVal_le σ
    _ ≤ (toThreeSAT φ).countUnsat τ / (toThreeSAT φ).length := by gcongr

/-! ### Polynomial time -/

variable [Fintype α]

/-- Writing a constraint graph as a formula is polynomial-time: for each edge, every pair in the
fixed list `pairs` is tested against its constraint table. -/
@[fun_prop]
theorem isPolyTime_toCNF :
    ComputableInPolyTime (toCNF e pairs) (encoding encConstraintTable) encCNF := by
  have hmapFilter (l : List (α × α)) : ComputableInPolyTime
      (fun d : Edge (α → α → Bool) =>
        (l.filter fun p => !d.constraint p.1 p.2).map (excludeClause e d.src d.dst))
      (Edge.encoding (encPi (encPi encBool))) encCNF := by
    induction l with
    | nil => exact const []
    | cons p l ih =>
      simp only [List.filter_cons, List.map_cons, apply_ite]
      polytime [excludeClause]
  exact flatMapWithInput (by polytime) ((hmapFilter pairs).comp (snd _ _))

end Cslib.PCP.Encoded.Graph

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- The gap problem of **MAX-3SAT** with perfect completeness and soundness `s`. The instances are
the formulas whose clauses have at most three literals; their value is the largest proportion of
the clauses, counted with multiplicity, that an assignment satisfies. The yes-instances have value
one, the no-instances value at most `s`. -/
noncomputable def GapThreeSAT (s : ℝ) : PromiseProblem (CNF ℕ) :=
  (PromiseProblem.gapMax (fun φ => 1 - φ.unsatVal) (fun _ => 1) (fun _ => s)).restrict
    {φ | ∀ c ∈ φ, c.length ≤ 3}

variable {s : ℝ} {φ : CNF ℕ}

/-- The yes-instances of `GapThreeSAT` are the members of `ThreeSAT`. -/
theorem yes_GapThreeSAT : (GapThreeSAT s).yes = ThreeSAT := by
  ext φ
  simp only [GapThreeSAT, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, ThreeSAT, ← CNF.unsatVal_eq_zero_iff]
  exact ⟨fun ⟨h, h3⟩ => ⟨h3, by linarith [φ.unsatVal_nonneg]⟩, fun ⟨h3, h⟩ => ⟨by linarith, h3⟩⟩

/-- For `s < 1`, the no-instances of `GapThreeSAT` are the formulas of width at most three in
which every assignment falsifies at least the proportion `1 - s` of the clauses. -/
theorem mem_no_GapThreeSAT (hs : s < 1) :
    φ ∈ (GapThreeSAT s).no ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ 1 - s ≤ φ.unsatVal := by
  simp only [GapThreeSAT, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs,
    Set.mem_ofPred_eq, sub_le_comm, and_comm]

/-- The polynomial-time gap reduction from MAX-2CSP to MAX-3SAT produces at most
`|α| ^ 2 * max 1 (2 k - 2)` clauses per edge. It writes labels in `k` bits along `e`,
uses `Cslib.PCP.Encoded.Graph.toCNF`, and splits the clauses to width three. -/
theorem exists_linear_clause_reduction_GapTwoCSP_GapThreeSAT {α : Type} [Fintype α] {k : ℕ}
    (e : α ≃ (Fin k → Bool)) :
    ∃ f : Graph (α → α → Bool) → CNF ℕ,
      ComputableInPolyTime f (Graph.encoding encConstraintTable) encCNF ∧
      Set.MapsTo f (GapTwoCSP α s).yes (GapThreeSAT
        (1 - (1 - s) / (Fintype.card α ^ 2 * max 1 (2 * k - 2) : ℕ))).yes ∧
      Set.MapsTo f (GapTwoCSP α s).no (GapThreeSAT
        (1 - (1 - s) / (Fintype.card α ^ 2 * max 1 (2 * k - 2) : ℕ))).no ∧
      ∀ g, (f g).length ≤ g.edges.length * (Fintype.card α ^ 2 * max 1 (2 * k - 2)) := by
  have : Nonempty α := ⟨e.symm fun _ => false⟩
  let pairs := (Finset.univ : Finset (α × α)).toList
  have hpairs (p) : p ∈ pairs := Finset.mem_toList.2 (Finset.mem_univ p)
  have hlen : pairs.length = Fintype.card α ^ 2 := by simp [pairs, Fintype.card_prod, sq]
  refine ⟨fun g => toThreeSAT (Graph.toCNF e pairs g),
    computableInPolyTime_toThreeSAT.comp (Graph.isPolyTime_toCNF e pairs),
    fun g hg => (yes_GapThreeSAT ▸ mem_ThreeSAT_toThreeSAT_iff _).2
      (Graph.satisfiable_toCNF e pairs (mem_yes_GapTwoCSP.1 hg)),
    fun g hg => ?_, fun g => hlen ▸ Graph.length_toThreeSAT_toCNF_le e pairs g⟩
  obtain ⟨hval, hs⟩ := PromiseProblem.mem_no_gapMax.1 hg
  have hK : (0 : ℝ) < (Fintype.card α ^ 2 * max 1 (2 * k - 2) : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (pow_pos Fintype.card_pos _) (by omega))
  refine (mem_no_GapThreeSAT (by linarith [div_pos (sub_pos.2 hs) hK])).2 ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    simpa using CNF.length_le_three_of_mem_to3CNF hd
  · rw [sub_sub_cancel, ← hlen]
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (Graph.div_le_unsatVal_toThreeSAT_toCNF e pairs hpairs g)

private theorem exists_arithmetic_clause_reduction :
    ∃ f : Graph (SelectedAlphabet → SelectedAlphabet → Bool) → CNF ℕ,
      ComputableInPolyTime f (Graph.encoding encConstraintTable) encCNF ∧
      Set.MapsTo f (GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).yes
        (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
      Set.MapsTo f (GapTwoCSP SelectedAlphabet (1 - 1 / 2 ^ 61)).no
        (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no ∧
      ∀ g, (f g).length ≤ g.edges.length * (3 * 2 ^ 16) := by
  have hred := exists_linear_clause_reduction_GapTwoCSP_GapThreeSAT (s := 1 - 1 / 2 ^ 61)
    (Fin.consEquiv fun _ : Fin 7 => Bool)
  norm_num [SelectedAlphabet, Fintype.card_prod] at hred ⊢
  exact hred

/-- The arithmetic construction reduces SAT to constant-gap MAX-3SAT with polynomial clause
growth in the clause count after width-three splitting. -/
theorem exists_polynomial_clause_reduction_SAT_GapThreeSAT :
    ∃ (f : CNF ℕ → CNF ℕ) (C d : ℕ),
      ComputableInPolyTime f encCNF encCNF ∧
      Set.MapsTo f SAT (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
      Set.MapsTo f SATᶜ (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no ∧
      ∀ φ, (f φ).length ≤ C * (φ.to3CNF.length + 1) ^ d := by
  obtain ⟨f, hf, hyes, hno, hlen⟩ := exists_arithmetic_clause_reduction
  obtain ⟨C, d, hsize⟩ := exists_edge_bound_gapGraph
  exact ⟨f ∘ gapGraph, 3 * 2 ^ 16 * C, d, by polytime,
    hyes.comp gapGraph_mapsTo_GapTwoCSP.1, hno.comp gapGraph_mapsTo_GapTwoCSP.2,
    fun φ => (hlen _).trans (by nlinarith [hsize φ])⟩

/-- Amplification and clause translation given an initial graph, as used after Lemma 8.3
of [Dinur2007]. The caller supplies the graph with a nearly linear edge bound and inverse
polylogarithmic unsatisfiability on no-instances. The algorithm computes the round budget from
the binary size measure and produces a nearly linear number of constant-gap clauses. -/
theorem exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph
    {Input : Type} {input : Input ↪ List Bool} {Q : PromiseProblem Input}
    {graph : Input → Graph (SelectedAlphabet → SelectedAlphabet → Bool)}
    {size : Input → ℕ} {A B a b : ℕ}
    (hgraph : ComputableInPolyTime graph input (Graph.encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hsize : ComputableInPolyTime size input encNat)
    (hedges : ∀ x, (graph x).edges.length ≤ A * (size x + 1) * ((size x).size + 1) ^ a)
    (hyes : ∀ x ∈ Q.yes, ((graph x).toGraph id).Satisfiable)
    (hno : ∀ x ∈ Q.no, 1 ≤ (B * ((size x).size + 1) ^ b : ℕ) *
      ((graph x).toGraph id).unsatVal) :
    ∃ (f : Input → CNF ℕ) (C d : ℕ),
      ComputableInPolyTime f input encCNF ∧
      Set.MapsTo f Q.yes (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
      Set.MapsTo f Q.no (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no ∧
      ∀ x, (f x).length ≤ C * (size x + 1) * ((size x).size + 1) ^ d := by
  obtain ⟨amplify, C, d, hamp, hsat, hgap, hlen⟩ :=
    Graph.exists_nearLinear_arithmeticAmplification_of_gap_budget hgraph hwellFormed
      (by polytime : ComputableInPolyTime (fun x => B * ((size x).size + 1) ^ b) input encUnary)
      (fun _ => le_rfl) hedges
  obtain ⟨translate, htranslate, htranslateYes, htranslateNo, htranslateLen⟩ :=
    exists_arithmetic_clause_reduction
  refine ⟨translate ∘ amplify, 3 * 2 ^ 16 * C, d, htranslate.comp hamp,
    fun x hx => htranslateYes (mem_yes_GapTwoCSP.2 ((hsat x).2 (hyes x hx))),
    fun x hx => htranslateNo <| (mem_no_GapTwoCSP (by norm_num)).2 <| by
      simpa [ConstraintGraph.Amplification.Arithmetic.gap] using
        hgap x (ConstraintGraph.Amplification.Arithmetic.gap_le_one.trans (hno x hx)),
    fun x => (htranslateLen _).trans (by nlinarith [hlen x])⟩

/-- **MAX-3SAT is NP-hard to approximate** [AroraLundMotwaniSudanSzegedy1998], [Arora and Barak,
Chapter 11][AroraBarak09]: distinguishing satisfiable formulas with at most three literals per
clause from those in which every assignment satisfies at most the proportion
`1 - 1 / (3 * 2 ^ 77)` of the clauses is NP-hard. The constant comes from Dinur's gap `2 ^ (-61)`
over `128 = 2 ^ 7` symbols, divided by `128 ^ 2 * 12 = 3 * 2 ^ 16` clauses per edge. -/
theorem GapThreeSAT_npHard : PromiseProblem.NPHard encCNF (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))) := by
  obtain ⟨f, -, -, hf, hyes, hno, -⟩ := exists_polynomial_clause_reduction_SAT_GapThreeSAT
  exact PromiseProblem.npHard_of_polyTimeReducible_SAT ⟨f, hf, hyes, hno⟩

/-- Unless `P = NP`, no polynomial-time algorithm distinguishes satisfiable 3CNF formulas from
those in which every assignment satisfies at most the proportion `1 - 1 / (3 * 2 ^ 77)` of the
clauses. -/
theorem GapThreeSAT_notMem_PromiseP {β : Type} {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapThreeSAT (1 - 1 / (3 * 2 ^ 77)) ∉ PromiseP encCNF :=
  GapThreeSAT_npHard.notMem_PromiseP h

end Cslib.Complexity
