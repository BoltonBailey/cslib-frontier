/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Graph coloring

`KColoring k` is the set of graphs, given by a list of vertices and a list of edges, whose
declared vertices can be colored with `k` colors so that adjacent vertices get different colors
[Karp1972]; `ThreeColoring` is `KColoring 3`. Graphs are read through
`Cslib.Complexity.Graph.toSimpleGraph` restricted to the declared vertices (`SimpleGraph.induce`),
and colorings through `SimpleGraph.Colorable`. Edges with an undeclared endpoint and self-loops
are therefore ignored. A graph without declared vertices belongs to every `KColoring k`, and for
`k = 0` these are the only members.

A certificate for `KColoring k` gives each declared vertex `k` bits, at the position of its first
occurrence; the color is the number of set bits, which must be below `k`.

The reduction `SAT.toThreeColoring` is the palette, variable and clause gadget construction for
3-colorability, a standard exercise [Sipser, Chapter 7][Sipser2013]. Three palette vertices `T`, `F`
and `B` form a triangle; the two literals of each variable form a triangle with `B`, so they take
the colors of `T` and `F` in some order. The gadget of a clause is a chain of OR gadgets: its stage
`0` is adjacent to `T` and `B`, hence colored like `F`; stage `j + 1` is a triangle attached to the
output of stage `j` and to the `j`-th literal, whose output can take the color of `T` exactly when
one of them does; and the output of the last stage is adjacent to `F` and `B`, hence colored like
`T`. Chaining handles clauses of every width, including the empty clause, so the reduction is from
`SAT`; it also reduces `ThreeSAT` after rejecting clauses with more than three literals.

For `k = m + 3` colors, `SAT.toKColoring m` adds `m` universal vertices adjacent to every vertex
and to each other. They take `m` colors of their own, and the gadget vertices are colored with the
remaining three, so `KColoring k` is `NP`-complete for every `k ≥ 3`.

## Main definitions

* `Cslib.Complexity.KColoring`, `Cslib.Complexity.ThreeColoring`.
* `Cslib.Complexity.KColoring.colorOf`, `Cslib.Complexity.KColoring.verifier`.
* `Cslib.Complexity.SAT.toThreeColoring`, `Cslib.Complexity.SAT.toKColoring`.

## Main results

* `Cslib.Complexity.mem_KColoring_iff`: membership as a bounded natural-number coloring.
* `Cslib.Complexity.KColoring.isVerifier`, `Cslib.Complexity.KColoring.mem_NP`:
  `KColoring k ∈ NP encGraph` for every `k`.
* `Cslib.Complexity.SAT.toThreeColoring_mem_iff`: `toThreeColoring φ ∈ ThreeColoring ↔ φ ∈ SAT`.
* `Cslib.Complexity.SAT.computableInPolyTime_toThreeColoring`: the reduction is
  polynomial-time.
* `Cslib.Complexity.polyTimeReducible_SAT_ThreeColoring`,
  `Cslib.Complexity.polyTimeReducible_ThreeSAT_ThreeColoring`,
  `Cslib.Complexity.ThreeColoring_npHard`, `Cslib.Complexity.ThreeColoring_npComplete`:
  `ThreeColoring` is `NP`-complete.
* `Cslib.Complexity.SAT.length_toThreeColoring_le`: the graph of the 3-coloring reduction has
  linearly many vertices and edges for clauses of bounded width.
* `Cslib.Complexity.SAT.toKColoring_mem_iff`: `toKColoring m φ ∈ KColoring (m + 3) ↔ φ ∈ SAT`.
* `Cslib.Complexity.polyTimeReducible_SAT_KColoring`, `Cslib.Complexity.KColoring_npHard`,
  `Cslib.Complexity.KColoring_npComplete`: `KColoring k` is `NP`-complete for `k ≥ 3`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The graphs whose declared vertices can be colored with `k` colors, adjacent vertices getting
different colors [Karp1972]. -/
def KColoring (k : ℕ) : Set Graph :=
  {G | (G.toSimpleGraph.induce {v | v ∈ G.vertices}).Colorable k}

/-- The graphs whose declared vertices can be colored with three colors, adjacent vertices getting
different colors [Sipser, Chapter 7][Sipser2013]. -/
abbrev ThreeColoring : Set Graph := KColoring 3

/-- Membership in `KColoring k` as a coloring by natural numbers below `k`. -/
theorem mem_KColoring_iff {k : ℕ} {G : Graph} :
    G ∈ KColoring k ↔ ∃ c : ℕ → ℕ, (∀ v ∈ G.vertices, c v < k) ∧
      ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v := by
  classical
  rw [KColoring, Set.mem_ofPred_eq, SimpleGraph.colorable_iff_exists_bdd_nat_coloring]
  exact ⟨fun ⟨C, hC⟩ => ⟨fun v => if h : v ∈ G.vertices then C ⟨v, h⟩ else 0,
      fun v hv => by simpa [hv] using hC ⟨v, hv⟩,
      fun u hu v hv huv => by simpa [hu, hv] using C.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv⟩,
    fun ⟨c, hc, hadj⟩ =>
      ⟨⟨fun v => c v, fun {u v} huv => hadj u u.property v v.property huv⟩,
        fun v => hc v v.property⟩⟩

namespace KColoring

/-! ### The verifier -/

/-- The color of `v` described by the certificate `w`: the number of set bits among the `k` bits
of `w` from position `k * i` on, where `i` is the first occurrence of `v` in `V`. -/
def colorOf (k : ℕ) (V : List ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range k).countP fun c => w.getD (k * V.idxOf v + c) false

/-- The verifier for `KColoring k`: every declared vertex gets a color below `k` from the
certificate, and no two adjacent declared vertices get the same color. -/
def verifier (k : ℕ) (x : Graph × List Bool) : Bool :=
  x.1.vertices.all fun u => decide (colorOf k x.1.vertices x.2 u < k) &&
    x.1.vertices.all fun v =>
      !(x.1.adjBool u v && decide (colorOf k x.1.vertices x.2 u = colorOf k x.1.vertices x.2 v))

/-- `KColoring.verifier k` verifies `KColoring k` with certificates of `k` bits per symbol of the
encoded graph. -/
theorem isVerifier (k : ℕ) :
    ∀ a, a ∈ KColoring k ↔
      ∃ w : List Bool, w.length = (Polynomial.C k * Polynomial.X).eval (encGraph a).length ∧
      (verifier k) (a, w) = true := by
  intro G
  simp only [mem_KColoring_iff, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    verifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Graph.adjBool_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨c, hc, hadj⟩
    have hcol : ∀ v ∈ G.vertices,
        colorOf k G.vertices (unaryBlocks k (k * (encGraph G).length)
          fun i => c (G.vertices.getD i 0)) v = c v := fun v hv => by
      have := List.idxOf_lt_length_iff.2 hv
      have := G.length_vertices_le_encGraph
      rw [colorOf, countP_unaryBlocks ((List.getD_idxOf hv 0).symm ▸ (hc v hv).le)
        (Nat.mul_le_mul_left k (by omega)), List.getD_idxOf hv]
    refine ⟨_, length_unaryBlocks .., fun u hu => ⟨hcol u hu ▸ hc u hu, fun v hv => ?_⟩⟩
    rw [hcol u hu, hcol v hv]
    grind
  · rintro ⟨w, -, hw⟩
    exact ⟨colorOf k G.vertices w, fun v hv => (hw v hv).1, fun u hu v hv huv => by grind⟩

/-- Reading a color from a certificate is polynomial-time, with the color in unary. -/
@[fun_prop]
theorem computableInPolyTime_colorOf (k : ℕ) :
    ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => colorOf k p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) encBits) encNat) encUnary :=
  countPWithInput (const (encOut := encList encUnary) (List.range k)) (by polytime)

private theorem computableInPolyTime_colorOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {k : ℕ} {V : γ → List ℕ} {w : γ → List Bool} {v : γ → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => colorOf k (V x) (w x) (v x)) enc encUnary :=
  (computableInPolyTime_colorOf k).comp
    (by polytime : ComputableInPolyTime (fun x => ((V x, w x), v x)) enc _)

attribute [local fun_prop] computableInPolyTime_colorOf_comp

/-- The `KColoring k` verifier is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifier (k : ℕ) :
    ComputableInPolyTime (verifier k) (encProd encGraph encBits) encBool := by
  polytime [verifier]

/-- `KColoring k` belongs to `NP`. -/
theorem mem_NP (k : ℕ) : KColoring k ∈ NP encGraph :=
  Cslib.Complexity.mem_NP.2 ⟨_, verifier k, (computableInPolyTime_verifier k), isVerifier k⟩

end KColoring

namespace SAT

/-! ### The gadget graph -/

/-- The palette vertex of color `c`: color `0` reads true, `1` reads false and `2` is the base
color. -/
def paletteVertex (c : ℕ) : ℕ := Nat.pair 0 c

/-- The vertex of a literal of `φ`, numbered by the first occurrence of its variable in `φ`. -/
def literalVertex (φ : CNF ℕ) (l : Literal ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair (φ.vars.idxOf l.1) l.2.toNat)

/-- Vertex `r` of stage `j` of the gadget of clause `i`; vertex `2` is the output of the stage. -/
def gadgetVertex (i j r : ℕ) : ℕ := Nat.pair 2 (Nat.pair i (Nat.pair j r))

/-- The edges between the two literals of the variable `x` and the base palette vertex. -/
def variableEdges (φ : CNF ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  [(literalVertex φ (x, true), literalVertex φ (x, false)),
    (literalVertex φ (x, true), paletteVertex 2), (literalVertex φ (x, false), paletteVertex 2)]

/-- Stage `j + 1` of the gadget of clause `i`: a triangle attached to the output of stage `j` and
to the literal `l`. -/
def stageEdges (φ : CNF ℕ) (i j : ℕ) (l : Literal ℕ) : List (ℕ × ℕ) :=
  [(gadgetVertex i (j + 1) 0, gadgetVertex i (j + 1) 1),
    (gadgetVertex i (j + 1) 1, gadgetVertex i (j + 1) 2),
    (gadgetVertex i (j + 1) 2, gadgetVertex i (j + 1) 0),
    (gadgetVertex i (j + 1) 0, gadgetVertex i j 2),
    (gadgetVertex i (j + 1) 1, literalVertex φ l)]

/-- The gadget of the clause `c` with index `i`: the output of stage `0` is adjacent to the true
and base palette vertices, one stage follows for each literal, and the output of the last stage is
adjacent to the false and base palette vertices. -/
def clauseEdges (φ : CNF ℕ) (i : ℕ) (c : Clause ℕ) : List (ℕ × ℕ) :=
  [(gadgetVertex i 0 2, paletteVertex 0), (gadgetVertex i 0 2, paletteVertex 2),
    (gadgetVertex i c.length 2, paletteVertex 1), (gadgetVertex i c.length 2, paletteVertex 2)] ++
    c.zipIdx.flatMap fun l => stageEdges φ i l.2 l.1

/-- The edges of the gadget graph of `φ`: the palette triangle, the variable triangles and the
clause gadgets. -/
def coloringEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  [(paletteVertex 0, paletteVertex 1), (paletteVertex 1, paletteVertex 2),
    (paletteVertex 2, paletteVertex 0)] ++
    φ.vars.flatMap (variableEdges φ) ++ φ.zipIdx.flatMap fun c => clauseEdges φ c.2 c.1

/-- The reduction from `SAT` to `ThreeColoring`: the gadget graph of `φ`, whose declared vertices
are the endpoints of its edges. -/
def toThreeColoring (φ : CNF ℕ) : Graph :=
  ⟨(coloringEdges φ).flatMap fun e => [e.1, e.2], coloringEdges φ⟩

/-! ### Correctness of the reduction -/

/-- No edge of the gadget graph is a self-loop. -/
private theorem ne_of_mem_coloringEdges {φ : CNF ℕ} {e : ℕ × ℕ} (he : e ∈ coloringEdges φ) :
    e.1 ≠ e.2 := by
  simp only [coloringEdges, clauseEdges, stageEdges, variableEdges, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (he | ⟨x, -, he⟩) | ⟨⟨cl, i⟩, -, he | ⟨⟨l, j⟩, -, he⟩⟩ <;>
    obtain rfl | rfl | rfl | rfl | rfl := he <;>
    simp [paletteVertex, literalVertex, gadgetVertex, Nat.pair_eq_pair]

private theorem mem_endpoints {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ E.flatMap (fun e => [e.1, e.2]) ∧ e.2 ∈ E.flatMap (fun e => [e.1, e.2]) :=
  ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩

/-- A proper 3-coloring of the gadget graph yields a satisfying assignment. -/
private theorem satisfiable_of_coloring {φ : CNF ℕ} {c : ℕ → ℕ}
    (hE : ∀ e ∈ coloringEdges φ, c e.1 ≠ c e.2 ∧ c e.1 < 3 ∧ c e.2 < 3) : φ ∈ SAT := by
  simp only [coloringEdges, clauseEdges, stageEdges, variableEdges, List.forall_mem_append,
    List.forall_mem_flatMap, List.forall_mem_cons] at hE
  obtain ⟨⟨⟨hTF, hFB, hBT, -⟩, hvar⟩, hcl⟩ := hE
  let σ : ℕ → Bool := fun x => decide (c (literalVertex φ (x, true)) = c (paletteVertex 0))
  refine ⟨σ, (CNF.eval_eq_true_iff _ _).2 fun cl hcl_mem => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl_mem
  obtain ⟨⟨hc0T, hc0B, hcnF, -⟩, hst⟩ :=
    hcl (φ[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
  dsimp only at hc0T hc0B hcnF
  rw [Clause.eval_eq_true_iff]
  by_contra hsat
  push Not at hsat
  suffices ∀ j ≤ φ[i].length, c (gadgetVertex i j 2) = c (paletteVertex 1) from
    hcnF.1 (this _ le_rfl)
  intro j
  induction j with
  | zero =>
    intro _
    omega
  | succ j ih =>
    intro hj
    have hj' : j < φ[i].length := hj
    have hlj : φ[i][j] ∈ φ[i] := List.getElem_mem hj'
    have hne := hsat _ hlj
    have hvi := hvar φ[i][j].1 (CNF.mem_vars.2 ⟨_, hcl_mem, _, hlj⟩)
    have hstj := hst (φ[i][j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp [hj']))
    have hout := ih hj'.le
    dsimp only at hstj
    rcases h : φ[i][j] with ⟨x, b⟩
    rw [h] at hne hvi hstj
    dsimp only at hvi
    cases b <;> by_cases hc : c (literalVertex φ (x, true)) = c (paletteVertex 0)
    all_goals first | omega | simp [σ, hc] at hne

/-- The color of a literal under `σ`: `0` when it holds and `1` otherwise. -/
private def literalColor (σ : ℕ → Bool) (l : Literal ℕ) : ℕ := if σ l.1 = l.2 then 0 else 1

/-- The color of the output of stage `j` of the gadget of the clause `c` under `σ`: `0` when one
of the first `j` literals of `c` holds and `1` otherwise. -/
private def outputColor (σ : ℕ → Bool) (c : Clause ℕ) (j : ℕ) : ℕ :=
  if (c.take j).any (Literal.eval σ) then 0 else 1

/-- The 3-coloring of the gadget graph read off an assignment `σ`, decoding vertex labels. -/
private def gadgetColoring (φ : CNF ℕ) (σ : ℕ → Bool) (n : ℕ) : ℕ :=
  match n.unpair.1 with
  | 0 => n.unpair.2 % 3
  | 1 => literalColor σ (φ.vars.getD n.unpair.2.unpair.1 0, decide (n.unpair.2.unpair.2 = 1))
  | _ =>
    let c := φ.getD n.unpair.2.unpair.1 []
    let j := n.unpair.2.unpair.2.unpair.1
    let a := outputColor σ c (j - 1)
    let b := literalColor σ (c.getD (j - 1) (0, false))
    match n.unpair.2.unpair.2.unpair.2 with
    | 0 => if a = 0 then 1 else if b = 0 then 2 else 0
    | 1 => if a ≠ 0 ∧ b = 0 then 1 else 2
    | _ => outputColor σ c j

/-- The coloring read off a satisfying assignment is proper on every edge of the gadget graph. -/
private theorem gadgetColoring_ne {φ : CNF ℕ} {σ : ℕ → Bool} (hσ : φ.eval σ = true) :
    ∀ e ∈ coloringEdges φ, gadgetColoring φ σ e.1 ≠ gadgetColoring φ σ e.2 := by
  intro e he
  simp only [coloringEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (he | ⟨x, hx, he⟩) | ⟨⟨cl, i⟩, hi, he⟩
  · rcases he with rfl | rfl | rfl <;> simp [gadgetColoring, paletteVertex]
  · simp only [variableEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp only [gadgetColoring, paletteVertex, literalVertex, Nat.unpair_pair,
        List.getD_idxOf hx, literalColor] <;> cases σ x <;> decide
  · obtain ⟨hilt, hcl⟩ :=
      List.getElem?_eq_some_iff.1 (by simpa using List.mem_zipIdx_iff_getElem?.1 hi)
    have hφi : φ.getD i [] = cl := by simp [List.getD_eq_getElem?_getD, hilt, hcl]
    have hmem : cl ∈ φ := hcl ▸ List.getElem_mem hilt
    have hsat : cl.any (Literal.eval σ) = true := (CNF.eval_eq_true_iff _ _).1 hσ cl hmem
    simp only [clauseEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with he | ⟨⟨l, j⟩, hj, he⟩
    · rcases he with rfl | rfl | rfl | rfl <;>
        simp only [gadgetColoring, paletteVertex, gadgetVertex, Nat.unpair_pair, outputColor,
          hφi, List.take_zero, List.take_length, List.any_nil, hsat] <;>
        decide
    · obtain ⟨hjlt, hl⟩ :=
        List.getElem?_eq_some_iff.1 (by simpa using List.mem_zipIdx_iff_getElem?.1 hj)
      have hlv : l.1 ∈ φ.vars := CNF.mem_vars.2 ⟨_, hmem, l.2, hl ▸ List.getElem_mem hjlt⟩
      have hgetD : cl.getD j (0, false) = l := by simp [List.getD_eq_getElem?_getD, hjlt, hl]
      have hnext : (cl.take (j + 1)).any (Literal.eval σ) =
          ((cl.take j).any (Literal.eval σ) || decide (σ l.1 = l.2)) := by
        simp [List.take_add_one, List.getElem?_eq_getElem hjlt, hl, Literal.eval, beq_eq_decide]
      simp only [stageEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        simp only [gadgetColoring, gadgetVertex, literalVertex, Nat.unpair_pair,
          Nat.add_sub_cancel, hφi, hgetD, List.getD_idxOf hlv, outputColor, literalColor, hnext] <;>
        cases (cl.take j).any (Literal.eval σ) <;> cases l.2 <;> cases σ l.1 <;> decide

private theorem gadgetColoring_lt {φ : CNF ℕ} {σ : ℕ → Bool} (n : ℕ) :
    gadgetColoring φ σ n < 3 := by
  unfold gadgetColoring literalColor outputColor
  grind

/-- **Correctness of the 3-coloring reduction.** A formula is satisfiable exactly when its gadget
graph is 3-colorable. -/
theorem toThreeColoring_mem_iff (φ : CNF ℕ) : toThreeColoring φ ∈ ThreeColoring ↔ φ ∈ SAT := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hlt, hadj⟩
    refine satisfiable_of_coloring (c := c) fun e he => ?_
    obtain ⟨h₁, h₂⟩ := mem_endpoints he
    exact ⟨hadj _ h₁ _ h₂ ((Graph.toSimpleGraph_adj ..).2 ⟨ne_of_mem_coloringEdges he, Or.inl he⟩),
      hlt _ h₁, hlt _ h₂⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨gadgetColoring φ σ, fun v _ => gadgetColoring_lt v, fun u _ v _ huv => ?_⟩
    rcases ((Graph.toSimpleGraph_adj ..).1 huv).2 with h | h
    · exact gadgetColoring_ne hσ _ h
    · exact (gadgetColoring_ne hσ _ h).symm

/-! ### Polynomial-time reduction -/

private theorem computableInPolyTime_literalVertex {γ : Type} {enc : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {l : γ → Literal ℕ}
    (hφ : ComputableInPolyTime φ enc encCNF)
    (hl : ComputableInPolyTime l enc (encProd encNat encBool)) :
    ComputableInPolyTime (fun x => literalVertex (φ x) (l x)) enc encNat := by
  polytime [literalVertex]

private theorem computableInPolyTime_gadgetVertex {γ : Type} {enc : γ ↪ List Bool}
    {i j r : γ → ℕ}
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => gadgetVertex (i x) (j x) (r x)) enc encNat := by
  polytime [gadgetVertex]

attribute [local fun_prop] computableInPolyTime_literalVertex computableInPolyTime_gadgetVertex

private theorem computableInPolyTime_coloringEdges :
    ComputableInPolyTime coloringEdges encCNF (encList (encProd encNat encNat)) := by
  polytime [coloringEdges, clauseEdges, stageEdges, variableEdges, encCNF]

attribute [local fun_prop] computableInPolyTime_coloringEdges

/-- The reduction `toThreeColoring` is computable in polynomial time: vertex labels are computed in
unary from clause, position and first-occurrence indices, then converted to binary. -/
@[fun_prop]
theorem computableInPolyTime_toThreeColoring :
    ComputableInPolyTime toThreeColoring encCNF encGraph := by
  unfold toThreeColoring
  fun_prop

/-! ### Size -/

/-- **The 3-coloring reduction has linear size.** On formulas with `m` clauses of at most `k`
literals, the graph of `SAT.toThreeColoring` has at most `(24 k + 12) m + 9` vertices and edges in
total, counted as listed. -/
theorem length_toThreeColoring_le {k : ℕ} {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (toThreeColoring φ).vertices.length + (toThreeColoring φ).edges.length ≤
      (24 * k + 12) * φ.length + 9 := by
  have hvars := CNF.length_vars_le_mul_length hφ
  have h₁ : (φ.vars.flatMap (variableEdges φ)).length ≤ φ.vars.length * 3 :=
    List.length_flatMap_le fun _ _ => by simp [variableEdges]
  have h₂ : (φ.zipIdx.flatMap fun c => clauseEdges φ c.2 c.1).length ≤
      φ.length * (5 * k + 4) := by
    simpa using List.length_flatMap_le (l := φ.zipIdx) fun c hc => by
      obtain ⟨hi, hcl⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hc)
      have hst := List.length_flatMap_le (l := c.1.zipIdx) (k := 5)
        (f := fun l => stageEdges φ c.2 l.2 l.1) fun _ _ => by simp [stageEdges]
      have := hcl ▸ hφ _ (List.getElem_mem hi)
      simp only [clauseEdges, List.length_append, List.length_cons, List.length_nil,
        List.length_zipIdx] at hst ⊢
      omega
  simp only [toThreeColoring, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [coloringEdges, List.length_append, List.length_cons, List.length_nil]
  nlinarith

/-! ### More colors -/

/-- The `r`-th universal vertex of the reduction to `KColoring (m + 3)`. -/
def universalVertex (r : ℕ) : ℕ := Nat.pair 3 r

/-- The edges of the gadget graph of `φ` together with `m` universal vertices, each adjacent to
every vertex of the gadget graph and to the other universal vertices. -/
def kColoringEdges (m : ℕ) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  coloringEdges φ ++ (List.range m).flatMap fun r =>
    ((coloringEdges φ).flatMap fun e => [e.1, e.2]).map (fun v => (universalVertex r, v)) ++
      (List.range r).map fun r' => (universalVertex r, universalVertex r')

/-- The reduction from `SAT` to `KColoring (m + 3)`: the gadget graph of `φ` with `m` universal
vertices, which take `m` colors of their own. -/
def toKColoring (m : ℕ) (φ : CNF ℕ) : Graph :=
  ⟨(kColoringEdges m φ).flatMap fun e => [e.1, e.2], kColoringEdges m φ⟩

/-- Gadget vertices are labelled with tags `0`, `1` and `2`. -/
private theorem unpair_fst_lt_of_mem_endpoints {φ : CNF ℕ} {v : ℕ}
    (hv : v ∈ (coloringEdges φ).flatMap fun e => [e.1, e.2]) : v.unpair.1 < 3 := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.1 hv
  simp only [coloringEdges, clauseEdges, stageEdges, variableEdges, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he hv
  rcases he with (he | ⟨x, -, he⟩) | ⟨⟨cl, i⟩, -, he | ⟨⟨l, j⟩, -, he⟩⟩ <;>
    obtain rfl | rfl | rfl | rfl | rfl := he <;> obtain rfl | rfl := hv <;>
    simp [paletteVertex, literalVertex, gadgetVertex]

private theorem mem_kColoringEdges {m : ℕ} {φ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ kColoringEdges m φ ↔ e ∈ coloringEdges φ ∨
      (∃ r < m, ∃ v ∈ (coloringEdges φ).flatMap (fun e => [e.1, e.2]),
        e = (universalVertex r, v)) ∨
      (∃ r < m, ∃ r' < r, e = (universalVertex r, universalVertex r')) := by
  simp only [kColoringEdges, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    and_or_left, exists_or, eq_comm (a := e)]

/-- **Correctness of the `(m + 3)`-coloring reduction.** A formula is satisfiable exactly when its
gadget graph with `m` universal vertices is `(m + 3)`-colorable. -/
theorem toKColoring_mem_iff (m : ℕ) (φ : CNF ℕ) :
    toKColoring m φ ∈ KColoring (m + 3) ↔ φ ∈ SAT := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hlt, hadj⟩
    have hE : ∀ e ∈ kColoringEdges m φ, e.1 ≠ e.2 →
        c e.1 ≠ c e.2 ∧ c e.1 < m + 3 ∧ c e.2 < m + 3 := fun e he hne =>
      match mem_endpoints he with
      | ⟨h₁, h₂⟩ =>
        ⟨hadj _ h₁ _ h₂ ((Graph.toSimpleGraph_adj ..).2 ⟨hne, Or.inl he⟩), hlt _ h₁, hlt _ h₂⟩
    have hUV {r v} (hr : r < m) (hv : v ∈ (coloringEdges φ).flatMap fun e => [e.1, e.2]) :=
      hE _ (mem_kColoringEdges.2 (Or.inr (Or.inl ⟨r, hr, v, hv, rfl⟩))) fun h => by
        dsimp only at h
        simpa [← h, universalVertex] using unpair_fst_lt_of_mem_endpoints hv
    have hTv : paletteVertex 0 ∈ (coloringEdges φ).flatMap fun e => [e.1, e.2] :=
      (mem_endpoints (e := (paletteVertex 0, paletteVertex 1)) (by simp [coloringEdges])).1
    set S := (Finset.range m).image fun r => c (universalVertex r)
    have hUU {r r'} (hr : r < m) (hr' : r' < r) : c (universalVertex r) ≠ c (universalVertex r') :=
      (hE _ (mem_kColoringEdges.2 (Or.inr (Or.inr ⟨r, hr, r', hr', rfl⟩)))
        (by simpa [universalVertex] using hr'.ne')).1
    have hcard : S.card = m :=
      (Finset.card_image_of_injOn fun r hr r' hr' h =>
        le_antisymm (not_lt.1 fun h' => hUU (Finset.mem_range.1 hr) h' h)
          (not_lt.1 fun h' => hUU (Finset.mem_range.1 hr') h' h.symm)).trans (Finset.card_range m)
    have hTcard : (Finset.range (m + 3) \ S).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.image_subset_iff.2 fun r hr =>
        Finset.mem_range.2 (hUV (Finset.mem_range.1 hr) hTv).2.1), Finset.card_range, hcard,
        Nat.add_sub_cancel_left]
    let e3 := (Finset.range (m + 3) \ S).equivFinOfCardEq hTcard
    have hmemT {v} (hv : v ∈ (coloringEdges φ).flatMap fun e => [e.1, e.2])
        (hvlt : c v < m + 3) : c v ∈ Finset.range (m + 3) \ S :=
      Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hvlt, fun hS =>
        (Finset.mem_image.1 hS).elim fun r ⟨hr, hrv⟩ => (hUV (Finset.mem_range.1 hr) hv).1 hrv⟩
    refine satisfiable_of_coloring
      (c := fun v => if h : c v ∈ Finset.range (m + 3) \ S then (e3 ⟨c v, h⟩).val else 0)
      fun e he => ?_
    obtain ⟨h₁, h₂⟩ := mem_endpoints he
    obtain ⟨hne, hlt₁, hlt₂⟩ := hE e (mem_kColoringEdges.2 (Or.inl he)) (ne_of_mem_coloringEdges he)
    simp only [hmemT h₁ hlt₁, hmemT h₂ hlt₂, dite_true]
    exact ⟨fun h => hne (congrArg Subtype.val (e3.injective (Fin.ext h))),
      (e3 _).isLt, (e3 _).isLt⟩
  · rintro ⟨σ, hσ⟩
    let c v := if v.unpair.1 = 3 then 3 + v.unpair.2 else gadgetColoring φ σ v
    have hcU (r : ℕ) : c (universalVertex r) = 3 + r := by simp [c, universalVertex]
    have hcg {v} (hv : v ∈ (coloringEdges φ).flatMap fun e => [e.1, e.2]) :
        c v = gadgetColoring φ σ v ∧ c v < 3 := by
      simp [c, (unpair_fst_lt_of_mem_endpoints hv).ne, gadgetColoring_lt]
    have hEc : ∀ e ∈ kColoringEdges m φ, c e.1 ≠ c e.2 ∧ c e.1 < m + 3 ∧ c e.2 < m + 3 := by
      intro e he
      rcases mem_kColoringEdges.1 he with he | ⟨r, hr, v, hv, rfl⟩ | ⟨r, hr, r', hr', rfl⟩
      · obtain ⟨h₁, h₂⟩ := mem_endpoints he
        exact ⟨(hcg h₁).1.symm ▸ (hcg h₂).1.symm ▸ gadgetColoring_ne hσ e he,
          Nat.lt_of_lt_of_le (hcg h₁).2 (Nat.le_add_left 3 m),
          Nat.lt_of_lt_of_le (hcg h₂).2 (Nat.le_add_left 3 m)⟩
      · have := (hcg hv).2
        simp only [hcU]
        omega
      · simp only [hcU]
        omega
    refine ⟨c, fun v hv => ?_, fun u _ v _ huv => ?_⟩
    · rcases List.mem_flatMap.1 hv with ⟨e, he, hv⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact (hEc e he).2.1
      · exact List.mem_singleton.1 hv ▸ (hEc e he).2.2
    · rcases ((Graph.toSimpleGraph_adj ..).1 huv).2 with h | h
      exacts [(hEc _ h).1, (hEc _ h).1.symm]

/-- The reduction `toKColoring m` is computable in polynomial time for every fixed `m`. -/
@[fun_prop]
theorem computableInPolyTime_toKColoring (m : ℕ) :
    ComputableInPolyTime (toKColoring m) encCNF encGraph := by
  have _ : ComputableInPolyTime universalVertex encUnary encNat := by polytime [universalVertex]
  polytime [toKColoring, kColoringEdges]

/-- On formulas with clauses of at most `k` literals, the `(m + 3)`-coloring gadget graph has at
most `(2 * m + 1) * ((24 * k + 12) * φ.length + 9) + 3 * m * m` vertices and edges in total,
counted as listed. -/
theorem length_toKColoring_le {k : ℕ} (m : ℕ) {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (toKColoring m φ).vertices.length + (toKColoring m φ).edges.length ≤
      (2 * m + 1) * ((24 * k + 12) * φ.length + 9) + 3 * m * m := by
  have h3 := length_toThreeColoring_le hφ
  have hU := List.length_flatMap_le (l := List.range m)
    (f := fun r =>
      ((coloringEdges φ).flatMap fun e => [e.1, e.2]).map (fun v => (universalVertex r, v)) ++
      (List.range r).map fun r' => (universalVertex r, universalVertex r'))
    (k := 2 * (coloringEdges φ).length + m) fun r hr => by
      have := List.mem_range.1 hr
      simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap,
        List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
      omega
  simp only [toKColoring, toThreeColoring, kColoringEdges, List.length_flatMap, List.length_append,
    List.length_cons, List.length_nil, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul] at h3 hU ⊢
  nlinarith

end SAT

/-- `SAT` reduces to `ThreeColoring` in polynomial time via `SAT.toThreeColoring`. -/
theorem polyTimeReducible_SAT_ThreeColoring :
    PolyTimeReducible encCNF encGraph SAT ThreeColoring :=
  ⟨SAT.toThreeColoring, SAT.computableInPolyTime_toThreeColoring,
    fun φ => (SAT.toThreeColoring_mem_iff φ).symm⟩

/-- `ThreeSAT` reduces to `ThreeColoring` in polynomial time: a formula with a clause of more than
three literals is mapped to the gadget graph of the empty clause, which is not 3-colorable. -/
theorem polyTimeReducible_ThreeSAT_ThreeColoring :
    PolyTimeReducible encCNF encGraph ThreeSAT ThreeColoring := by
  refine ⟨fun φ => if φ.all (fun c => decide (c.length ≤ 3)) then SAT.toThreeColoring φ
    else SAT.toThreeColoring [[]],
    (computableInPolyTime_all_length_le 3).ite SAT.computableInPolyTime_toThreeColoring (const _),
    fun φ => ?_⟩
  simp only [ThreeSAT, Set.mem_ofPred_eq]
  split_ifs with h <;> rw [SAT.toThreeColoring_mem_iff, mem_SAT] <;>
    simp_all [List.all_eq_true, CNF.Satisfiable]

/-- `ThreeColoring` is `NP`-hard. -/
theorem ThreeColoring_npHard : NPHard encGraph ThreeColoring :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_ThreeColoring

/-- **`ThreeColoring` is NP-complete** [Garey and Johnson][GareyJohnson1979]. -/
theorem ThreeColoring_npComplete : NPComplete encGraph ThreeColoring :=
  ⟨KColoring.mem_NP 3, ThreeColoring_npHard⟩

/-- For `k ≥ 3`, `SAT` reduces to `KColoring k` in polynomial time via `SAT.toKColoring (k - 3)`.
-/
theorem polyTimeReducible_SAT_KColoring {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encCNF encGraph SAT (KColoring k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact ⟨SAT.toKColoring m, (SAT.computableInPolyTime_toKColoring m),
    fun φ => (SAT.toKColoring_mem_iff m φ).symm⟩

/-- For `k ≥ 3`, `KColoring k` is `NP`-hard. -/
theorem KColoring_npHard {k : ℕ} (hk : 3 ≤ k) : NPHard encGraph (KColoring k) :=
  CookLevin.SAT_npHard.trans (polyTimeReducible_SAT_KColoring hk)

/-- **For `k ≥ 3`, `KColoring k` is NP-complete** [Garey and Johnson][GareyJohnson1979]. -/
theorem KColoring_npComplete {k : ℕ} (hk : 3 ≤ k) : NPComplete encGraph (KColoring k) :=
  ⟨KColoring.mem_NP k, KColoring_npHard hk⟩

end Cslib.Complexity
