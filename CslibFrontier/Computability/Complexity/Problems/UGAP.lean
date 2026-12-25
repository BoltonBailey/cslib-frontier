/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.LogSpace

/-!
# Edge-list undirected connectivity (`UGAP`) in logarithmic space

An instance of the undirected graph accessibility problem (`Cslib.Complexity.UGAPInstance`) is an
undirected graph given as a binary edge list `edges : List (ℕ × ℕ)` together with explicit binary
source and target vertices `s` and `t`. Its encoding (`Cslib.Complexity.encUGAP`) is the framed
binary edge list `Cslib.Complexity.encEdgeList` (`encList (encProd encNat encNat)`) followed by
framed binary `s` and binary `t`, with no separate vertex list and no unary vertex-count padding:
since `encProd` and `encList` delimit each left/element field (`2 * |w| + 1` bits), an instance `I`
uses `2 * |encEdgeList I.edges| + 2 * |encNat I.s| + |encNat I.t| + 2` bits, i.e.,
`∑ e ∈ I.edges, (8 * |encNat e.1| + 4 * |encNat e.2| + 6) + 2 * |encNat I.s| + |encNat I.t| + 2`
bits (where `|encNat x| = x.size`), or
`O(|E| * (log₂ (M + 2) + 1) + log₂ (s + 2) + log₂ (t + 2))` bits when all vertex identifiers are
at most `M`—retaining positive per-edge and terminal framing constants even when `M = s = t = 1` or
`0`. Its graph (`Cslib.Complexity.UGAPInstance.graph`) delegates directly to
`Cslib.Complexity.Graph.toSimpleGraph ⟨[], I.edges⟩` (`SimpleGraph.fromRel` of edge membership on
`ℕ`), so listed edges are symmetrized, self-loops and parallel or reversed edges are collapsed, and
`s = t` is always reachable even when `edges = []`. Membership in `Cslib.Complexity.UGAP` asks
whether `t` is reachable from `s` in `I.graph`.

We construct original native bidirectional deterministic structural logspace many-one reductions
between binary edge-list `UGAP` and adjacency-matrix `USTCON` (`Cslib.Complexity.encUSTCON`):

* **`UGAP ≤_L USTCON`** (`Cslib.Complexity.UGAPInstance.toUSTCON`,
  `Cslib.Complexity.UGAP_logSpaceReducible_USTCON`): an original `2 * |E| + 2`-slot
  endpoint-occurrence compression (`0` for `s`, `1` for `t`, `2 + 2 * i` and `2 + 2 * i + 1` for
  the two endpoints of `edges[i]`) connects distinct slots with equal binary vertex labels and
  connects the two slots of each edge. The vertex count is linear in `|E|`, hence polynomial in
  `|encUGAP I|` even when vertex identifiers are exponentially large, and the adjacency matrix
  streams in deterministic logarithmic space
  (`Cslib.Complexity.UGAPInstance.computableInLogSpace_toUSTCON`). Neither [Reingold2008] (which
  assumes adjacency-matrix input) nor [LewisPapadimitriou1982] supplies this endpoint-occurrence
  compression.
* **`USTCON ≤_L UGAP`** (`Cslib.Complexity.UGAPInstance.ofUSTCON`,
  `Cslib.Complexity.USTCON_logSpaceReducible_UGAP`): streams every upper-triangular edge `(u, v)`
  (`u < v`) with `I.adj u v = true` in binary via `flatMap_range_of_logSpace`, without invoking
  Reingold's theorem (`Cslib.Complexity.UGAPInstance.computableInLogSpace_ofUSTCON`).

Composing these original reductions with Reingold's `Cslib.Complexity.USTCON_mem_L`
[Reingold2008, §4, Theorem 4.1] and the native symmetric-logspace characterization
`Cslib.Complexity.USTCON_logSpaceHard_SL` [LewisPapadimitriou1982, §5, Theorem 6] yields the
source-backed endpoints `UGAP ∈ L` (`Cslib.Complexity.UGAP_mem_L`) and native `SL`-completeness of
`UGAP` (`Cslib.Complexity.UGAP_logSpaceComplete_SL`), alongside
`Cslib.Complexity.UGAP_logSpaceHard_SL`, `A ∈ SL ↔ A ≤_L UGAP` (`Cslib.Complexity.mem_SL_iff_UGAP`),
and `L`-completeness (`Cslib.Complexity.UGAP_logSpaceComplete_L`).

Relative to [Reingold2008, §4, Theorem 4.1] (which takes an adjacency matrix and two specified
vertices) and [LewisPapadimitriou1982, §2, pp. 163–165 and §5, Theorem 6, pp. 177–178] (which list
vertices and then edges with binary labels in `1, …, p` and fixed terminals `1` and `p` over
one-sided finitely supported symmetric Turing machines measuring maximum occupied work-tape
position), `UGAP` here omits a separate vertex list, uses explicit arbitrary binary terminals
`(s, t)`, symmetrizes listed edges while dropping loops, and uses the library's native `SL` model
(`Turing.MultiTapeSTM` with bi-infinite work tapes and summed visited work-tape cells).

## Main definitions

* `Cslib.Complexity.UGAPInstance`, `Cslib.Complexity.encUGAP`: edge-list undirected connectivity
  instances and their binary encoding.
* `Cslib.Complexity.UGAPInstance.graph`: the simple graph on `ℕ` defined by an edge list (via
  `Cslib.Complexity.Graph.toSimpleGraph`).
* `Cslib.Complexity.UGAP`: the set of edge-list instances in which `t` is reachable from `s`.
* `Cslib.Complexity.UGAPInstance.toUSTCON`: original endpoint-occurrence `USTCONInstance` on
  `2 * |E| + 2` vertices.
* `Cslib.Complexity.UGAPInstance.ofUSTCON`: structural conversion from an adjacency-matrix
  `USTCONInstance` to a binary edge-list `UGAPInstance`.

## Main results

* `Cslib.Complexity.UGAPInstance.graph_adj`: adjacency characterization for `UGAPInstance.graph`.
* `Cslib.Complexity.UGAPInstance.toUSTCON_mem_iff`,
  `Cslib.Complexity.UGAPInstance.computableInLogSpace_toUSTCON`: correctness and logspace
  computability of the original endpoint-occurrence reduction to `USTCON`.
* `Cslib.Complexity.UGAPInstance.ofUSTCON_mem_iff`,
  `Cslib.Complexity.UGAPInstance.computableInLogSpace_ofUSTCON`: correctness and logspace
  computability of the adjacency-matrix-to-edge-list conversion.
* `Cslib.Complexity.UGAP_logSpaceReducible_USTCON`,
  `Cslib.Complexity.USTCON_logSpaceReducible_UGAP`: original bidirectional structural logspace
  many-one reductions between edge-list `UGAP` and adjacency-matrix `USTCON`.
* `Cslib.Complexity.UGAP_mem_L`: edge-list `UGAP` is in `L` [Reingold2008].
* `Cslib.Complexity.UGAP_logSpaceHard_SL`, `Cslib.Complexity.UGAP_logSpaceComplete_SL`,
  `Cslib.Complexity.mem_SL_iff_UGAP`: `UGAP` is logspace-complete for native `SL`
  [LewisPapadimitriou1982].
* `Cslib.Complexity.UGAP_logSpaceComplete_L`: `UGAP` is logspace-complete for `L`.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*][LewisPapadimitriou1982]
* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInLogSpace

/-- An instance of the **undirected graph accessibility problem** (`UGAP`): an undirected graph
specified by a list of binary vertex pairs `edges` (with no separate vertex list), together with
explicit binary source `s` and target `t`. -/
@[ext]
structure UGAPInstance where
  /-- The undirected edges as pairs of natural-number vertex identifiers. -/
  edges : List (ℕ × ℕ)
  /-- The source vertex. -/
  s : ℕ
  /-- The target vertex. -/
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `UGAPInstance`: framed binary edge list `encEdgeList`
(`encList (encProd encNat encNat)`), framed binary source `s` (`encNat`), and binary target `t`
(`encNat`). -/
enc_structure encUGAP : UGAPInstance logspace where
  edges : encEdgeList,
  s : encNat,
  t : encNat

/-- The simple graph on `ℕ` determined by the edge list of `I`, delegating to
`Cslib.Complexity.Graph.toSimpleGraph`: distinct vertices `u ≠ v` are adjacent when `(u, v)` or
`(v, u)` appears in `I.edges`. -/
@[expose] def UGAPInstance.graph (I : UGAPInstance) : SimpleGraph ℕ :=
  Graph.toSimpleGraph ⟨[], I.edges⟩

/-- Adjacency in `I.graph`: distinct vertices `u ≠ v` are adjacent when `(u, v)` or `(v, u)`
appears in `I.edges`. It is not a `simp` lemma, matching
`Cslib.Complexity.Graph.toSimpleGraph_adj`. -/
theorem UGAPInstance.graph_adj {I : UGAPInstance} {u v : ℕ} :
    I.graph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ I.edges ∨ (v, u) ∈ I.edges) :=
  Graph.toSimpleGraph_adj

/-- **Edge-list undirected `s`–`t` connectivity** (`UGAP`): the binary edge-list instances in
which `t` is reachable from `s` in `I.graph`. -/
@[expose] def UGAP : Set UGAPInstance :=
  {I | I.graph.Reachable I.s I.t}

/-! ### Endpoint-occurrence reduction `UGAP ≤_L USTCON` -/

/-- Vertex identifier represented by occurrence slot `a < 2 * I.edges.length + 2`: `0` stands for
`I.s`, `1` for `I.t`, `2 + 2 * i` for `I.edges[i].1`, and `2 + 2 * i + 1` for `I.edges[i].2`. -/
private def slotVertex (I : UGAPInstance) (a : ℕ) : ℕ :=
  if a = 0 then I.s
  else if a = 1 then I.t
  else
    let e := (I.edges[(a - 2) / 2]?).getD (0, 0)
    if (a - 2) % 2 = 0 then e.1 else e.2

/-- Undirected slot-graph relation on `0, …, 2 * I.edges.length + 1`: identify slots carrying the
same binary vertex label, and join the two endpoint slots of each listed edge. -/
private def slotEdge (I : UGAPInstance) (a b : ℕ) : Bool :=
  decide (slotVertex I a = slotVertex I b) ||
    (decide (2 ≤ a) && (decide (2 ≤ b) && decide ((a - 2) / 2 = (b - 2) / 2)))

private theorem slotEdge_symm (I : UGAPInstance) (a b : ℕ) :
    slotEdge I a b = slotEdge I b a := by
  simp only [slotEdge]
  congr 1
  · simp [eq_comm]
  · rw [← Bool.and_assoc, Bool.and_comm (decide (2 ≤ a)), Bool.and_assoc]
    simp [eq_comm]

private theorem slotVertex_even (I : UGAPInstance) {i : ℕ} (hi : i < I.edges.length) :
    slotVertex I (2 + 2 * i) = I.edges[i].1 := by
  unfold slotVertex
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 + 2 * i - 2) / 2 = i by omega,
    show (2 + 2 * i - 2) % 2 = 0 by omega, List.getElem?_eq_getElem hi]
  rfl

private theorem slotVertex_odd (I : UGAPInstance) {i : ℕ} (hi : i < I.edges.length) :
    slotVertex I (2 + 2 * i + 1) = I.edges[i].2 := by
  unfold slotVertex
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 + 2 * i + 1 - 2) / 2 = i by omega,
    ite_eq_right (by omega), List.getElem?_eq_getElem hi]
  rfl

private theorem reachable_of_slotEdge {I : UGAPInstance} {a b : ℕ}
    (ha : a < 2 * I.edges.length + 2) (hab : slotEdge I a b = true) :
    I.graph.Reachable (slotVertex I a) (slotVertex I b) := by
  simp only [slotEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
  rcases hab with heq | ⟨ha2, hb2, hdiv⟩
  · rw [heq]
  · have hi : (a - 2) / 2 < I.edges.length := by omega
    have hemem : I.edges[(a - 2) / 2] ∈ I.edges := List.getElem_mem hi
    by_cases hsame : slotVertex I a = slotVertex I b
    · rw [hsame]
    · refine SimpleGraph.Adj.reachable (UGAPInstance.graph_adj.2 ⟨hsame, ?_⟩)
      have ha_eq : slotVertex I a =
          if (a - 2) % 2 = 0 then I.edges[(a - 2) / 2].1 else I.edges[(a - 2) / 2].2 := by
        simp [slotVertex, show a ≠ 0 by omega, show a ≠ 1 by omega, List.getElem?_eq_getElem hi]
      have hb_eq : slotVertex I b =
          if (b - 2) % 2 = 0 then I.edges[(a - 2) / 2].1 else I.edges[(a - 2) / 2].2 := by
        simp [slotVertex, show b ≠ 0 by omega, show b ≠ 1 by omega, ← hdiv,
          List.getElem?_eq_getElem hi]
      rw [ha_eq, hb_eq] at hsame ⊢
      split_ifs at hsame ⊢ <;> simp_all

namespace UGAPInstance

/-- **Endpoint-occurrence `USTCON` instance** of a binary edge-list `UGAP` instance: `2 * |E| + 2`
vertices (`0` for `I.s`, `1` for `I.t`, and two occurrence slots per edge), joining distinct slots
that share a binary vertex label as well as the two endpoint slots of each edge. -/
def toUSTCON (I : UGAPInstance) : USTCONInstance where
  n := 2 * I.edges.length + 2
  adj a b := decide (a ≠ b) && slotEdge I a.val b.val
  symm a b := by simp [slotEdge_symm, ne_comm]
  loopless a := by simp
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩

/-- The endpoint-occurrence `USTCON` instance has `2 * |E| + 2` vertices, independent of vertex
label magnitudes. -/
@[simp]
theorem toUSTCON_n (I : UGAPInstance) : I.toUSTCON.n = 2 * I.edges.length + 2 := by
  rfl

private theorem reachable_toUSTCON_of_slotVertex_eq (I : UGAPInstance)
    {a b : Fin I.toUSTCON.n} (h : slotVertex I a.val = slotVertex I b.val) :
    I.toUSTCON.graph.Reachable a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact .rfl
  · refine SimpleGraph.Adj.reachable ?_
    change (decide (a ≠ b) && slotEdge I a.val b.val) = true
    simp [hne, slotEdge, h]

/-- **The endpoint-occurrence `USTCON` instance preserves `s`–`t` connectivity.** -/
theorem toUSTCON_mem_iff (I : UGAPInstance) :
    I.toUSTCON ∈ USTCON ↔ I ∈ UGAP := by
  constructor
  · intro h
    exact h.map_of_adj_reachable (fun a => slotVertex I a.val) fun a _ hadj =>
      reachable_of_slotEdge a.isLt (Bool.and_eq_true_iff.mp hadj).2
  · intro h
    refine Cslib.ForMathlib.SimpleGraph.Reachable.lift_of_connected_fibers h
      (fun a : Fin I.toUSTCON.n => slotVertex I a.val) (by rfl) (by rfl)
      (fun _ _ => reachable_toUSTCON_of_slotVertex_eq I) fun u v hadj => ?_
    obtain ⟨_, hmem⟩ := UGAPInstance.graph_adj.1 hadj
    have hstep (i : ℕ) (hi : i < I.edges.length) :
        I.toUSTCON.graph.Adj ⟨2 + 2 * i, by simp; omega⟩ ⟨2 + 2 * i + 1, by simp; omega⟩ := by
      change (decide ((⟨2 + 2 * i, _⟩ : Fin I.toUSTCON.n) ≠ ⟨2 + 2 * i + 1, _⟩) &&
        slotEdge I (2 + 2 * i) (2 + 2 * i + 1)) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq, slotEdge, Bool.or_eq_true, ne_eq,
        Fin.mk.injEq]
      exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    rcases hmem with h | h <;> obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 h
    · exact ⟨⟨2 + 2 * i, by simp; omega⟩, ⟨2 + 2 * i + 1, by simp; omega⟩,
        by rw [slotVertex_even I hi, hei], by rw [slotVertex_odd I hi, hei],
        (hstep i hi).reachable⟩
    · exact ⟨⟨2 + 2 * i + 1, by simp; omega⟩, ⟨2 + 2 * i, by simp; omega⟩,
        by rw [slotVertex_odd I hi, hei], by rw [slotVertex_even I hi, hei],
        (hstep i hi).symm.reachable⟩

private theorem computableInLogSpace_slotVertex :
    ComputableInLogSpace (fun p : UGAPInstance × ℕ => slotVertex p.1 p.2)
      (encProd encUGAP encUnary) encNat := by
  have he : ComputableInLogSpace (fun p : UGAPInstance × ℕ =>
      (p.1.edges[(p.2 - 2) / 2]?).getD (0, 0))
      (encProd encUGAP encUnary) (encProd encNat encNat) := by logspace
  logspace [slotVertex]

private theorem computableInLogSpace_slotEdge :
    ComputableInLogSpace (fun z : UGAPInstance × ℕ × ℕ => slotEdge z.1 z.2.1 z.2.2)
      (encProd encUGAP (encProd encUnary encUnary)) encBool := by
  have hv (proj : UGAPInstance × ℕ × ℕ → ℕ)
      (hp : ComputableInLogSpace proj (encProd encUGAP (encProd encUnary encUnary)) encUnary) :
      ComputableInLogSpace (fun z => slotVertex z.1 (proj z))
        (encProd encUGAP (encProd encUnary encUnary)) encNat :=
    computableInLogSpace_slotVertex.comp' ((fst encUGAP _).pair hp)
  have _ := hv (fun z => z.2.1) (by logspace)
  have _ := hv (fun z => z.2.2) (by logspace)
  logspace [slotEdge]

/-- **`toUSTCON` is computable in logarithmic space**, streaming the `2 * |E| + 2`-vertex
adjacency matrix without storing intermediate vertex tables. -/
theorem computableInLogSpace_toUSTCON :
    ComputableInLogSpace toUSTCON encUGAP encUSTCON := by
  have hlen : ComputableInLogSpace (fun I : UGAPInstance => I.edges.length) encUGAP encUnary :=
    listLength.comp encUGAP_edges_logSpace
  have hN : ComputableInLogSpace (fun I : UGAPInstance => 2 * I.edges.length + 2)
      encUGAP encUnary :=
    ((const 2).unaryMul hlen).unaryAdd (const 2)
  let entry (I : UGAPInstance) (a b : ℕ) : Bool := !decide (a = b) && slotEdge I a b
  have hcell : ComputableInLogSpace (fun z : UGAPInstance × ℕ =>
      entry z.1 (z.2 / (2 * z.1.edges.length + 2)) (z.2 % (2 * z.1.edges.length + 2)))
      (encProd encUGAP encUnary) encBool := by
    have hN' : ComputableInLogSpace (fun z : UGAPInstance × ℕ => 2 * z.1.edges.length + 2)
        (encProd encUGAP encUnary) encUnary :=
      hN.comp' (fst encUGAP encUnary)
    have hslot := computableInLogSpace_slotEdge.comp' (encIn := encProd encUGAP encUnary)
      (f := fun z : UGAPInstance × ℕ =>
        (z.1, z.2 / (2 * z.1.edges.length + 2), z.2 % (2 * z.1.edges.length + 2)))
      (by logspace)
    logspace [entry]
  have hm : ComputableInLogSpace (fun I : UGAPInstance =>
      (List.range ((2 * I.edges.length + 2) * (2 * I.edges.length + 2))).map fun k =>
        entry I (k / (2 * I.edges.length + 2)) (k % (2 * I.edges.length + 2)))
      encUGAP encBits :=
    (hN.unaryMul hN).mapToBits_range hcell
  have hword : ComputableInLogSpace (fun I : UGAPInstance =>
      List.replicate (2 * I.edges.length + 2) true ++
        ([false, false, true, false] ++
          (List.range ((2 * I.edges.length + 2) * (2 * I.edges.length + 2))).map fun k =>
            entry I (k / (2 * I.edges.length + 2)) (k % (2 * I.edges.length + 2))))
      encUGAP encBits := by logspace
  refine hword.congr fun I => ?_
  have htable := I.toUSTCON.toSTCONInstance.matrix_eq_map_range (entry I) fun a b => by
    change (decide (a ≠ b) && slotEdge I a.val b.val) =
      (!decide (a.val = b.val) && slotEdge I a.val b.val)
    simp [ne_eq, Fin.ext_iff]
  change I.toUSTCON.toSTCONInstance.encode = _
  rw [STCONInstance.encode, htable]
  rfl

end UGAPInstance

/-- Membership in `UGAP` is decidable. -/
instance (I : UGAPInstance) : Decidable (I ∈ UGAP) :=
  decidable_of_iff (I.toUSTCON ∈ USTCON) I.toUSTCON_mem_iff

/-- **Binary edge-list `UGAP` reduces to adjacency-matrix `USTCON` in logarithmic space**, via an
original native `2 * |E| + 2`-vertex endpoint-occurrence compression (`UGAPInstance.toUSTCON`). -/
theorem UGAP_logSpaceReducible_USTCON :
    LogSpaceReducible encUGAP encUSTCON UGAP USTCON :=
  ⟨UGAPInstance.toUSTCON, UGAPInstance.computableInLogSpace_toUSTCON,
    fun I => I.toUSTCON_mem_iff.symm⟩

/-! ### Structural reduction `USTCON ≤_L UGAP` -/

namespace UGAPInstance

/-- **Structural conversion from adjacency-matrix `USTCON` to binary edge-list `UGAP`**: emit each
upper-triangular edge `(u, v)` (`u < v`) with `I.adj u v = true`, retaining terminals `I.s` and
`I.t`. -/
@[expose] def ofUSTCON (I : USTCONInstance) : UGAPInstance where
  edges := (List.range (I.n * I.n)).flatMap fun k =>
    if k / I.n < k % I.n && I.toSTCONInstance.matrix.getD k false then
      [(k / I.n, k % I.n)]
    else []
  s := I.s.val
  t := I.t.val

private theorem mem_edges_ofUSTCON_iff (I : USTCONInstance) (u v : ℕ) :
    (u, v) ∈ (ofUSTCON I).edges ↔
      ∃ (hu : u < I.n) (hv : v < I.n), u < v ∧ I.adj ⟨u, hu⟩ ⟨v, hv⟩ = true := by
  simp only [ofUSTCON, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, hmem⟩
    split_ifs at hmem with hcond
    · rw [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      have hu : k / I.n < I.n := Nat.div_lt_of_lt_mul hk
      have hv : k % I.n < I.n := Nat.mod_lt k I.n_pos
      obtain ⟨hlt, hbit⟩ := Bool.and_eq_true_iff.mp hcond
      refine ⟨hu, hv, of_decide_eq_true hlt, ?_⟩
      rw [← Nat.div_add_mod' k I.n] at hbit
      exact (I.toSTCONInstance.getD_matrix ⟨k / I.n, hu⟩ ⟨k % I.n, hv⟩).symm.trans hbit
    · cases hmem
  · rintro ⟨hu, hv, hlt, hadj⟩
    refine ⟨u * I.n + v, I.toSTCONInstance.mul_add_lt ⟨u, hu⟩ ⟨v, hv⟩, ?_⟩
    have hdiv : (u * I.n + v) / I.n = u := by
      rw [Nat.mul_comm, Nat.mul_add_div I.n_pos, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (u * I.n + v) % I.n = v := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    have hbit : I.toSTCONInstance.matrix.getD (u * I.n + v) false = true :=
      (I.toSTCONInstance.getD_matrix ⟨u, hu⟩ ⟨v, hv⟩).trans hadj
    simp only [hdiv, hmod, hlt, decide_true, Bool.true_and, hbit, ↓reduceIte, List.mem_singleton]

private theorem adj_ofUSTCON_iff (I : USTCONInstance) (u v : ℕ) :
    (ofUSTCON I).graph.Adj u v ↔
      ∃ (hu : u < I.n) (hv : v < I.n), I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [UGAPInstance.graph_adj, mem_edges_ofUSTCON_iff, mem_edges_ofUSTCON_iff]
  constructor
  · rintro ⟨_, ⟨hu, hv, _, hadj⟩ | ⟨hv, hu, _, hadj⟩⟩
    · exact ⟨hu, hv, hadj⟩
    · exact ⟨hu, hv, (I.symm ⟨u, hu⟩ ⟨v, hv⟩).trans hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    have hne : u ≠ v := fun h => by
      subst h
      exact Bool.false_ne_true ((I.loopless ⟨u, hu⟩).symm.trans hadj)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hu, hv, hlt, hadj⟩
    · exact Or.inr ⟨hv, hu, hgt, (I.symm ⟨v, hv⟩ ⟨u, hu⟩).trans hadj⟩

/-- **`ofUSTCON` preserves `s`–`t` connectivity.** -/
theorem ofUSTCON_mem_iff (I : USTCONInstance) :
    ofUSTCON I ∈ UGAP ↔ I ∈ USTCON := by
  constructor
  · rintro ⟨p⟩
    have hwalk : ∀ {a b : ℕ}, (ofUSTCON I).graph.Walk a b →
        ∀ (ha : a < I.n) (hb : b < I.n), I.graph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => exact fun _ _ => .rfl
      | @cons a b c hadj _ ih =>
        intro ha hc
        obtain ⟨_, hb, hab⟩ := (adj_ofUSTCON_iff I a b).1 hadj
        exact hab.reachable.trans (ih hb hc)
    exact hwalk p I.s.isLt I.t.isLt
  · intro h
    let hom : I.graph →g (ofUSTCON I).graph :=
      ⟨Fin.val, fun {a b} hab => (adj_ofUSTCON_iff I a.val b.val).2 ⟨a.isLt, b.isLt, hab⟩⟩
    exact h.map hom

/-- **`ofUSTCON` is computable in logarithmic space**, converting the unary-header adjacency matrix
directly into a binary edge list without deciding connectivity. -/
theorem computableInLogSpace_ofUSTCON :
    ComputableInLogSpace ofUSTCON encUSTCON encUGAP := by
  have htoSTCON : ComputableInLogSpace USTCONInstance.toSTCONInstance encUSTCON encSTCON :=
    .of_eq fun _ => rfl
  have hn : ComputableInLogSpace (fun I : USTCONInstance => I.n) encUSTCON encUnary :=
    STCONInstance.computableInLogSpace_n_unary htoSTCON
  have hs : ComputableInLogSpace (fun I : USTCONInstance => I.s.val) encUSTCON encNat :=
    (STCONInstance.computableInLogSpace_s_val_unary htoSTCON).unaryToBinary
  have ht : ComputableInLogSpace (fun I : USTCONInstance => I.t.val) encUSTCON encNat :=
    (STCONInstance.computableInLogSpace_t_val_unary htoSTCON).unaryToBinary
  have hmat : ComputableInLogSpace (fun I : USTCONInstance => I.toSTCONInstance.matrix)
      encUSTCON encBits :=
    STCONInstance.computableInLogSpace_matrix htoSTCON
  have hdiv : ComputableInLogSpace (fun p : USTCONInstance × ℕ => p.2 / p.1.n)
      (encProd encUSTCON encUnary) encNat :=
    (by logspace : ComputableInLogSpace (fun p : USTCONInstance × ℕ => p.2 / p.1.n)
      (encProd encUSTCON encUnary) encUnary).unaryToBinary
  have hmod : ComputableInLogSpace (fun p : USTCONInstance × ℕ => p.2 % p.1.n)
      (encProd encUSTCON encUnary) encNat :=
    (by logspace : ComputableInLogSpace (fun p : USTCONInstance × ℕ => p.2 % p.1.n)
      (encProd encUSTCON encUnary) encUnary).unaryToBinary
  have hbit : ComputableInLogSpace
      (fun p : USTCONInstance × ℕ => p.1.toSTCONInstance.matrix.getD p.2 false)
      (encProd encUSTCON encUnary) encBool :=
    (by logspace : ComputableInLogSpace
      (fun p : USTCONInstance × ℕ => (p.1.toSTCONInstance.matrix.drop p.2).headD false)
      (encProd encUSTCON encUnary) encBool).congr_fun fun p => by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
        cases (p.1.toSTCONInstance.matrix.drop p.2) <;> rfl
  have hstep : ComputableInLogSpace (fun p : USTCONInstance × ℕ =>
      if p.2 / p.1.n < p.2 % p.1.n && p.1.toSTCONInstance.matrix.getD p.2 false then
        [(p.2 / p.1.n, p.2 % p.1.n)]
      else []) (encProd encUSTCON encUnary) encEdgeList := by logspace
  have hedges : ComputableInLogSpace (fun I : USTCONInstance => (ofUSTCON I).edges)
      encUSTCON encEdgeList :=
    (hn.unaryMul hn).flatMap_range_of_logSpace hstep
  exact (hedges.pair (hs.pair ht)).congr fun _ => rfl

end UGAPInstance

/-- **Adjacency-matrix `USTCON` reduces to binary edge-list `UGAP` in logarithmic space**, via
the structural edge-list conversion `UGAPInstance.ofUSTCON` (independent of Reingold's theorem). -/
theorem USTCON_logSpaceReducible_UGAP :
    LogSpaceReducible encUSTCON encUGAP USTCON UGAP :=
  ⟨UGAPInstance.ofUSTCON, UGAPInstance.computableInLogSpace_ofUSTCON,
    fun I => (UGAPInstance.ofUSTCON_mem_iff I).symm⟩

/-! ### Complexity-class consequences -/

/-- **Reingold's theorem for edge-list `UGAP`**: undirected `s`–`t` connectivity in binary
edge-list encoding is in deterministic logarithmic space ([Reingold2008, §4, Theorem 4.1], via
`USTCON_mem_L` and `UGAP_logSpaceReducible_USTCON`). -/
theorem UGAP_mem_L : UGAP ∈ L encUGAP :=
  UGAP_logSpaceReducible_USTCON.mem_L USTCON_mem_L

/-- **Binary edge-list `UGAP` is logspace-hard for native `SL`** ([LewisPapadimitriou1982, §5,
Theorem 6] in the native `Turing.MultiTapeSTM` model): follows from `USTCON_logSpaceHard_SL` and
the original structural reduction `USTCON_logSpaceReducible_UGAP`. -/
theorem UGAP_logSpaceHard_SL : LogSpaceHard SL encUGAP UGAP :=
  USTCON_logSpaceHard_SL.trans USTCON_logSpaceReducible_UGAP

/-- **Binary edge-list `UGAP` is logspace-complete for native `SL`** (native-model counterpart of
[LewisPapadimitriou1982, §5, Theorem 6], with arbitrary explicit binary terminals `(s, t)`, omitted
vertex list, and `Turing.MultiTapeSTM` bi-infinite summed-cell space). -/
theorem UGAP_logSpaceComplete_SL : LogSpaceComplete SL encUGAP UGAP :=
  ⟨L_subset_SL UGAP_mem_L, UGAP_logSpaceHard_SL⟩

/-- Membership in native `SL` is equivalent to logspace many-one reducibility to binary edge-list
`UGAP` (native-model counterpart of [LewisPapadimitriou1982, Theorem 6]). -/
theorem mem_SL_iff_UGAP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SL enc ↔ LogSpaceReducible enc encUGAP A UGAP :=
  ⟨UGAP_logSpaceHard_SL enc A, fun h => h.mem_SL UGAP_logSpaceComplete_SL.1⟩

/-- **Binary edge-list `UGAP` is logspace-complete for `L`.** The content is `UGAP_mem_L`
[Reingold2008]; as for `USTCON`, logspace hardness for `L` is immediate once a problem with a
member and a non-member lies in `L`. -/
theorem UGAP_logSpaceComplete_L : LogSpaceComplete L encUGAP UGAP :=
  ⟨UGAP_mem_L, USTCON_logSpaceHard_L.trans USTCON_logSpaceReducible_UGAP⟩

end Cslib.Complexity
