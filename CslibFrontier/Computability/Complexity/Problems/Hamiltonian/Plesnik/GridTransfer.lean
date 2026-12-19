/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.CNF
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Degree
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridPlanarity
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PowerTransfer
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.SplitDrawing

/-!
# Grid embeddings and planar SH bounds for the Plesník reduction

The directed CNF construction after [Plesnik1979] and its undirected vertex split have
planar orthogonal drawings with both dimensions linear in the clause count. The quadratic
number of vertices yields power-exponential lower bounds under SH for the listed graphs.

The directed outputs are simple digraphs, so the hardness direction of [Plesnik1979]
also holds for the simple directed promise.
-/

public section

namespace Cslib.Complexity.Plesnik

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The directed Plesník reduction and its undirected split admit planar orthogonal
drawings in the stated linear-size grid rectangles. The split scales both sides by five. -/
theorem exists_reduce_grid (φ : CNF ℕ) (undirected : Bool) :
    let G := if undirected then (reduce φ).split else reduce φ
    let scale : ℕ := if undirected then 5 else 1
    ∃ d, G.IsPlanarOrthogonalDrawing d ∧
      Graph.drawingFits d (scale * (288 * max φ.length 2 + 106))
        (scale * (60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39)) := by
  obtain ⟨n, F, eq, clauses, varsBound⟩ := reduce_eq_directedGraph φ
  have planar := (Layout.gridDrawing_planar F).translate (6, 2)
  have fits := Graph.drawingFits_mono (Layout.gridDrawing_fits F)
    (show 288 * F.length + 106 ≤ 288 * max φ.length 2 + 106 by omega)
    (show 60 * F.length + 40 * n + 39 ≤
      60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39 by omega)
  cases undirected
  · simpa only [Bool.false_eq_true, ite_false, Nat.one_mul, eq] using
      (show ∃ d, (Layout.directedGraph F).IsPlanarOrthogonalDrawing d ∧
        Graph.drawingFits d (288 * max φ.length 2 + 106)
          (60 * max φ.length 2 + 40 * max (3 * φ.length) 1 + 39) from ⟨_, planar, fits⟩)
  · dsimp only [ite_true]
    rw [eq]
    exact planar.exists_split fits fun v hv =>
      (Degree.directedGraph_degree_pair F v hv).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

/-- The admissible class of the planar Hamiltonian cycle reduction. The
directed class has in- and outdegree at most two, and the undirected class
has degree at most three, counting listed edge occurrences. -/
@[expose] def AdmissibleGraph (undirected : Bool) (G : Graph) : Prop :=
  (∃ d : Graph.PolygonalDrawing G, d.IsEmbedding) ∧
    ∀ v ∈ G.vertices,
      if undirected then G.edges.countP (fun e => e.1 == v || e.2 == v) ≤ 3
      else G.edges.countP (fun e => e.1 == v) ≤ 2 ∧ G.edges.countP (fun e => e.2 == v) ≤ 2

-- The repeated edge gives vertex zero four listed incidences with three distinct neighbors.
private example : ¬AdmissibleGraph true
    { vertices := [0, 1, 2, 3], edges := [(0, 1), (0, 1), (2, 0), (0, 3)] } := by
  intro admissible
  exact (by decide : ¬4 ≤ 3) (admissible.2 0 (by decide))

private theorem directedGraph_degree_le_two {n : ℕ} (F : Formula n) (v : ℕ)
    (hv : v ∈ (Layout.directedGraph F).vertices) :
    (Layout.directedGraph F).edges.countP (fun e => e.1 == v) ≤ 2 ∧
    (Layout.directedGraph F).edges.countP (fun e => e.2 == v) ≤ 2 := by
  rcases Degree.directedGraph_degree_pair F v hv with ⟨ho, hi⟩ | ⟨ho, hi⟩ <;> omega

/-- Both compiler outputs meet their respective planar degree restrictions. -/
theorem reduce_admissible (φ : CNF ℕ) (undirected : Bool) :
    AdmissibleGraph undirected (if undirected then (reduce φ).split else reduce φ) := by
  obtain ⟨_, planar, _⟩ := exists_reduce_grid φ undirected
  refine ⟨⟨planar.polygonalDrawing, planar.isEmbedding_polygonalDrawing⟩, ?_⟩
  obtain ⟨n, F, eq, _, _⟩ := reduce_eq_directedGraph φ
  let G := Layout.directedGraph F
  cases undirected
  · intro v hv
    change v ∈ (reduce φ).vertices at hv
    rw [eq] at hv
    change (reduce φ).edges.countP (fun e => e.1 == v) ≤ 2 ∧
      (reduce φ).edges.countP (fun e => e.2 == v) ≤ 2
    rw [eq]
    exact directedGraph_degree_le_two F v hv
  · intro w hw
    change w ∈ (reduce φ).split.vertices at hw
    change (reduce φ).split.edges.countP (fun e => e.1 == w || e.2 == w) ≤ 3
    rw [eq] at hw ⊢
    change w ∈ G.split.vertices at hw
    change G.split.edges.countP (fun e => e.1 == w || e.2 == w) ≤ 3
    obtain ⟨v, hv, r, hr, rfl⟩ := Graph.mem_split_fst_iff.mp hw
    rw [G.split_count_incident (Layout.gridDrawing_planar F).labelsNodup v hv r hr]
    have deg : G.edges.countP (fun e => e.1 == v) ≤ 2 ∧
        G.edges.countP (fun e => e.2 == v) ≤ 2 := directedGraph_degree_le_two F v hv
    obtain ⟨outdegree, indegree⟩ := deg
    have slots : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases slots with rfl | rfl | rfl <;> simp <;> omega

/-- Hamiltonian cycle promised a degree-bounded planar input in the ordinary
listed-graph encoding. The Boolean chooses the undirected interpretation. -/
@[expose] def planarHamiltonian (undirected : Bool) : PromiseProblem Graph where
  yes := {G | G ∈ (if undirected then HamCycle else DirHamCycle) ∧ AdmissibleGraph undirected G}
  no := {G | G ∉ (if undirected then HamCycle else DirHamCycle) ∧ AdmissibleGraph undirected G}
  disjoint := Set.disjoint_left.mpr fun _ yes no => no.1 yes.1

private theorem npHard_planarHamiltonian_restrict (undirected : Bool) (S : Set Graph)
    (output : ∀ φ : CNF ℕ, (if undirected then (reduce φ).split else reduce φ) ∈ S) :
    PromiseProblem.NPHard encGraph ((planarHamiltonian undirected).restrict S) := by
  let f (φ : CNF ℕ) := if undirected then (reduce φ).split else reduce φ
  have time : ComputableInPolyTime f encCNF encGraph := by
    cases undirected
    · exact computableInPolyTime_reduce
    · exact Graph.computableInPolyTime_split.comp computableInPolyTime_reduce
  have correct (φ : CNF ℕ) :
      f φ ∈ (if undirected then HamCycle else DirHamCycle) ↔ φ ∈ ThreeSAT := by
    cases undirected
    · exact reduce_mem_iff φ
    · exact split_reduce_mem_iff φ
  refine (PromiseProblem.npHard_ofSet_iff.mpr ThreeSAT_npHard).trans ⟨f, time, ?_, ?_⟩
  · intro φ h
    rw [PromiseProblem.yes_restrict]
    exact ⟨⟨(correct φ).mpr h, reduce_admissible φ undirected⟩, output φ⟩
  · intro φ h
    rw [PromiseProblem.no_restrict]
    exact ⟨⟨fun yes => h ((correct φ).mp yes), reduce_admissible φ undirected⟩, output φ⟩

/-- Directed Hamiltonicity promised a planar simple digraph of in- and outdegree at most two.
A simple digraph has distinct vertex labels, distinct ordered arcs, declared endpoints, and no
loops. The encoding is the ordinary listed-graph encoding. -/
@[expose] def planarSimpleDirHamiltonian : PromiseProblem Graph :=
  (planarHamiltonian false).restrict {G | G.vertices.Nodup ∧ G.edges.Nodup ∧
    ∀ e ∈ G.edges, (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧ e.1 ≠ e.2}

-- A repeated arc violates the simple-digraph promise even within the directed degree bounds.
private example :
    let G : Graph := { vertices := [0, 1], edges := [(0, 1), (0, 1)] }
    G ∉ planarSimpleDirHamiltonian.yes ∧ G ∉ planarSimpleDirHamiltonian.no := by
  dsimp only [planarSimpleDirHamiltonian]
  rw [PromiseProblem.yes_restrict, PromiseProblem.no_restrict]
  have repeated : ¬([(0, 1), (0, 1)] : List (ℕ × ℕ)).Nodup := by decide
  exact ⟨fun h => repeated h.2.2.1, fun h => repeated h.2.2.1⟩

private theorem reduce_simple_digraph (φ : CNF ℕ) :
    let G := reduce φ
    G.vertices.Nodup ∧ G.edges.Nodup ∧
      ∀ e ∈ G.edges, (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧ e.1 ≠ e.2 := by
  obtain ⟨n, F, eq, _, _⟩ := reduce_eq_directedGraph φ
  dsimp only
  rw [eq]
  have drawing := Layout.gridDrawing_planar F
  exact ⟨drawing.labelsNodup, Layout.directedGraph_edges_nodup F,
    fun e h => ⟨drawing.endpointsDeclared e h, drawing.loopless e h⟩⟩

/-- The hardness direction of [Plesnik1979, §1–§2, pp. 199–201] for planar simple digraphs
of in- and outdegree at most two, stated as a promise problem with `encGraph`.
The polynomial-time reduction uses the fixed-width 3SAT compiler. -/
theorem planarDirHamiltonian_npHard :
    PromiseProblem.NPHard encGraph planarSimpleDirHamiltonian :=
  npHard_planarHamiltonian_restrict false _ reduce_simple_digraph

/-- Undirected Hamiltonicity promised a simple planar graph of maximum degree three.
Edges are compared as unordered pairs. The encoding is the ordinary listed-graph encoding. -/
@[expose] def planarSimpleUndirHamiltonian : PromiseProblem Graph :=
  (planarHamiltonian true).restrict {G | G.vertices.Nodup ∧
    (G.edges.map fun e => s(e.1, e.2)).Nodup ∧
    ∀ e ∈ G.edges, (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧ e.1 ≠ e.2}

-- Listing both orientations of an edge repeats an unordered edge.
private example :
    let G : Graph := { vertices := [0, 1], edges := [(0, 1), (1, 0)] }
    G ∉ planarSimpleUndirHamiltonian.yes ∧ G ∉ planarSimpleUndirHamiltonian.no := by
  dsimp only [planarSimpleUndirHamiltonian]
  rw [PromiseProblem.yes_restrict, PromiseProblem.no_restrict]
  have repeated : ¬([s(0, 1), s(1, 0)] : List (Sym2 ℕ)).Nodup := by decide
  exact ⟨fun h => repeated h.2.2.1, fun h => repeated h.2.2.1⟩

private theorem reduce_split_simple_graph (φ : CNF ℕ) :
    let G := (reduce φ).split
    G.vertices.Nodup ∧ (G.edges.map fun e => s(e.1, e.2)).Nodup ∧
      ∀ e ∈ G.edges, (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧ e.1 ≠ e.2 := by
  obtain ⟨_, drawing, _⟩ := exists_reduce_grid φ true
  obtain ⟨vertices, arcs, ends⟩ := reduce_simple_digraph φ
  exact ⟨drawing.labelsNodup,
    (reduce φ).split_unordered_edges_nodup vertices arcs (fun e h => (ends e h).1),
    fun e h => ⟨drawing.endpointsDeclared e h, drawing.loopless e h⟩⟩

/-- Hamiltonian cycle in simple planar graphs of maximum degree three is NP-hard as a
promise problem under the ordinary listed-graph encoding. -/
theorem planarUndirHamiltonian_npHard :
    PromiseProblem.NPHard encGraph planarSimpleUndirHamiltonian :=
  npHard_planarHamiltonian_restrict true _ reduce_split_simple_graph

/-- Both degree-bounded planar Hamiltonicity problems are in promise-NP by
the ordinary graph and cycle verifier. -/
theorem planarHamiltonian_mem_PromiseNP (undirected : Bool) :
    planarHamiltonian undirected ∈ PromiseNP encGraph := by
  refine ⟨if undirected then HamCycle else DirHamCycle, ?_, fun _ h => h.1, ?_⟩
  · cases undirected
    · exact DirHamCycle.mem_NP
    · exact HamCycle.mem_NP
  · exact Set.disjoint_left.mpr fun _ yes no => no.1 yes

private theorem planarHamiltonian_restrict_mem_PromiseNP (undirected : Bool) (S : Set Graph) :
    (planarHamiltonian undirected).restrict S ∈ PromiseNP encGraph := by
  refine (PromiseProblem.PolyTimeReducible.of_subset ?_ ?_).mem_PromiseNP
    (planarHamiltonian_mem_PromiseNP undirected)
  · rw [PromiseProblem.yes_restrict]
    exact Set.inter_subset_left
  · rw [PromiseProblem.no_restrict]
    exact Set.inter_subset_left

/-- The simple directed Hamiltonicity promise is in promise-NP by the cycle verifier. -/
theorem planarSimpleDirHamiltonian_mem_PromiseNP :
    planarSimpleDirHamiltonian ∈ PromiseNP encGraph :=
  planarHamiltonian_restrict_mem_PromiseNP false _

/-- The simple undirected Hamiltonicity promise is in promise-NP by the cycle verifier. -/
theorem planarSimpleUndirHamiltonian_mem_PromiseNP :
    planarSimpleUndirHamiltonian ∈ PromiseNP encGraph :=
  planarHamiltonian_restrict_mem_PromiseNP true _

private theorem not_decidableInPowerExpTime_planar_restrict_of_completion
    (hSH : SH) (undirected : Bool) (S : Set Graph)
    (output : ∀ φ : CNF ℕ, (if undirected then (reduce φ).split else reduce φ) ∈ S)
    {L : Set Graph} {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2)
    (yes : ((planarHamiltonian undirected).restrict S).yes ⊆ L)
    (no : Disjoint L ((planarHamiltonian undirected).restrict S).no) :
    ¬DecidableInPowerExpTime L encGraph (fun G => G.vertices.length) p := by
  rw [PromiseProblem.yes_restrict] at yes
  rw [PromiseProblem.no_restrict] at no
  apply not_decidableInPowerExpTime_of_agreesOn_outputs hSH L undirected hp hp₂
  intro φ
  have admissible := reduce_admissible φ undirected
  refine ⟨?_, fun mem => yes ⟨⟨mem, admissible⟩, output φ⟩⟩
  intro mem
  by_contra miss
  exact Set.disjoint_left.mp no mem ⟨⟨miss, admissible⟩, output φ⟩

/-- Under SH, every solver for Hamiltonian cycle on simple planar digraphs of in- and outdegree
at most two exceeds the power-exponential time bound at each vertex exponent below one half. -/
theorem not_decidableInPowerExpTime_planarSimpleDir_of_completion
    (hSH : SH) {L : Set Graph} {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2)
    (yes : planarSimpleDirHamiltonian.yes ⊆ L)
    (no : Disjoint L planarSimpleDirHamiltonian.no) :
    ¬DecidableInPowerExpTime L encGraph (fun G => G.vertices.length) p :=
  not_decidableInPowerExpTime_planar_restrict_of_completion hSH false _
    reduce_simple_digraph hp hp₂ yes no

/-- Under SH, every solver for Hamiltonian cycle on simple planar graphs of maximum degree three
exceeds the power-exponential time bound at each vertex exponent below one half. -/
theorem not_decidableInPowerExpTime_planarSimpleUndir_of_completion
    (hSH : SH) {L : Set Graph} {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2)
    (yes : planarSimpleUndirHamiltonian.yes ⊆ L)
    (no : Disjoint L planarSimpleUndirHamiltonian.no) :
    ¬DecidableInPowerExpTime L encGraph (fun G => G.vertices.length) p :=
  not_decidableInPowerExpTime_planar_restrict_of_completion hSH true _
    reduce_split_simple_graph hp hp₂ yes no

/-- Under SH, every language separating the yes- and no-instances of degree-bounded
planar Hamiltonicity requires more than power-exponential time at a fixed vertex
exponent below one half. The solver may answer arbitrarily outside the promise. -/
theorem not_decidableInPowerExpTime_planar_of_completion
    (hSH : SH) (undirected : Bool) {L : Set Graph} {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 1 / 2)
    (yes : (planarHamiltonian undirected).yes ⊆ L)
    (no : Disjoint L (planarHamiltonian undirected).no) :
    ¬DecidableInPowerExpTime L encGraph (fun G => G.vertices.length) p := by
  apply not_decidableInPowerExpTime_planar_restrict_of_completion hSH undirected Set.univ
    (fun _ => Set.mem_univ _) hp hp₂
  · rw [PromiseProblem.yes_restrict]
    exact Set.inter_subset_left.trans yes
  · rw [PromiseProblem.no_restrict]
    exact no.mono_right Set.inter_subset_left

/-- Under SH, the degree-bounded planar Hamiltonian-cycle languages admit no
power-exponential solver at a fixed vertex exponent below one half. -/
theorem not_decidableInPowerExpTime_planar
    (hSH : SH) (undirected : Bool) {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2) :
    ¬DecidableInPowerExpTime (planarHamiltonian undirected).yes
      encGraph (fun G => G.vertices.length) p :=
  not_decidableInPowerExpTime_planar_of_completion hSH undirected hp hp₂
    (fun _ h => h) (planarHamiltonian undirected).disjoint

end Cslib.Complexity.Plesnik
