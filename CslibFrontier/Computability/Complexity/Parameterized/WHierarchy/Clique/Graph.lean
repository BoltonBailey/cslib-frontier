/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Brackets
public import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj

/-!
# The graph of a circuit of weft one

This file builds, from a circuit of weft at most `1` and depth at most `d` and a weight `k`, a
graph and a clique size (`WCS.toClique`), and shows that the graph has a clique of that size
exactly when the circuit has a satisfying input with `k` ones (`WCS.toClique_mem_Clique_iff`).
This is the core of the `W[1]`-hardness of `Clique` [Cygan et al., Chapter 13][CyganEtAl2015]
[DowneyFellows1999]. The graph, with one certificate vertex built on the certificates of
`Cslib.Circuits.Boolean.Unbounded.WeftOne` and bracket vertices, is this library's formulation.
Certifying an unselected input by the consecutive selected inputs around it follows the classical
gap technique of the standard proof [DowneyFellows1999] [FlumGrohe2006]. The locators have not been
checked against the books.

Write `n` for the number of inputs and `kk = min (n + 1) k`. The vertices are of two kinds.

* A *certificate*: at most `2 ^ d` wire-value claims that are valid for the output
  (`WeftOne.claimsValid`).
* A *bracket*: at most `2 ^ (d + 1)` pairs `(j, s)` with `j < kk` and `s < n`, read as "the
  `j`-th selected input is `s`" (`WCS.ToClique.know`).

A certificate is adjacent to a bracket when Kleene evaluation from the partial input that the
bracket describes refutes no check of a claim. Two brackets are adjacent when they are consistent
(`WCS.ToClique.consistent`) and have different lists of indices. The clique size is one more than
the number of lists of at most `2 ^ (d + 1)` indices below `kk`.

A satisfying input with `k` ones gives a clique: its correct certificate, and the correct bracket
of every list of indices. Conversely, a clique of that size has one certificate and one bracket
for each list of indices. The brackets of the one-index lists select `k` increasing positions,
and every check of a claim is at small depth, so it is determined by at most `2 ^ d` inputs
(`WeftOne.exists_determining`), which the bracket of some list of at most `2 ^ (d + 1)` indices
describes (`WCS.ToClique.exists_cover`). The certificate is adjacent to that bracket, so the check
holds on the selected input, which therefore satisfies the circuit.

## Main definitions

* `Cslib.Complexity.WCS.ToClique.vertices`, `Cslib.Complexity.WCS.ToClique.vadj`: the vertices
  and adjacency of the graph.
* `Cslib.Complexity.WCS.toClique`: the graph and clique size of a circuit and a weight.

## Main results

* `Cslib.Complexity.WCS.toClique_mem_Clique_iff`: the graph has a clique of the size exactly
  when the circuit has a satisfying input with `k` ones.
* `Cslib.Complexity.WCS.ToClique.mem_Clique_of_eval`,
  `Cslib.Complexity.WCS.ToClique.satisfiableWithWeight_of_mem_Clique`: the two directions.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Chapter 13][CyganEtAl2015]
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

@[expose] public section

namespace Cslib.Complexity.WCS

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded

namespace ToClique

/-! ### The construction -/

/-- The certificates: lists of at most `2 ^ d` wire-value pairs that are valid for output `o`. -/
def certs (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) : List (List (ℕ × Bool)) :=
  (claimLists d n gates.length).filter (WeftOne.claimsValid d n gates o)

/-- The vertices: the certificates, then the brackets. -/
def vertices (d n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) : List Vertex :=
  (certs d n gates o).map (fun cl => ⟨true, cl, []⟩) ++
    (brackets d n kk).map (fun P => ⟨false, [], P⟩)

/-- Adjacency: a certificate and a bracket that does not refute it, or two consistent brackets
with different lists of indices. -/
def vadj (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (v w : Vertex) : Bool :=
  if v.isCert then !w.isCert && !refutes n kk gates v.claims w.bracket
  else !w.isCert && (v.bracket.map Prod.fst != w.bracket.map Prod.fst) &&
    consistent v.bracket w.bracket

/-- The graph of a gate list from `n` inputs with output `o`, for depth `d` and weight `k`. -/
def graph (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o k : ℕ) : Graph :=
  Graph.ofAdj (vertices d n (min (n + 1) k) gates o) (vadj n (min (n + 1) k) gates)

end ToClique

open ToClique

/-- **The graph of a circuit of weft one and a weight**, with its clique size. -/
def toClique {d : ℕ} (x : WCSInstance 1 d) : CliqueInstance :=
  ⟨graph d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
    (x.circuit.toCircuit.2.outputs 0).toNat x.weight, size d x.circuit.toCircuit.1 x.weight⟩

namespace ToClique

/-! ### Basic facts -/

theorem mem_certs {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)} {o : ℕ}
    {cl : List (ℕ × Bool)} :
    cl ∈ certs d n gates o ↔ cl.length ≤ 2 ^ d ∧ (∀ c ∈ cl, c.1 < n + gates.length) ∧
      WeftOne.claimsValid d n gates o cl = true := by
  simp only [certs, List.mem_filter, mem_claimLists, and_assoc]

theorem mem_vertices {d n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)} {o : ℕ} {v : Vertex} :
    v ∈ vertices d n kk gates o ↔
      (v.isCert = true ∧ v.bracket = [] ∧ v.claims ∈ certs d n gates o) ∨
      (v.isCert = false ∧ v.claims = [] ∧ v.bracket ∈ brackets d n kk) := by
  cases v
  simp only [vertices, List.mem_append, List.mem_map, Vertex.mk.injEq]
  grind

theorem vadj_self (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (v : Vertex) :
    vadj n kk gates v v = false := by
  cases h : v.isCert <;> simp [vadj, h]

theorem vadj_certs (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (cl cl' : List (ℕ × Bool))
    (P P' : List (ℕ × ℕ)) : vadj n kk gates ⟨true, cl, P⟩ ⟨true, cl', P'⟩ = false := by
  simp [vadj]

theorem vadj_cert_bracket (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (cl : List (ℕ × Bool)) (P : List (ℕ × ℕ)) :
    (vadj n kk gates ⟨true, cl, []⟩ ⟨false, [], P⟩ ||
      vadj n kk gates ⟨false, [], P⟩ ⟨true, cl, []⟩) = !refutes n kk gates cl P := by
  simp [vadj]

theorem vadj_brackets_iff (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (P Q : List (ℕ × ℕ)) :
    (vadj n kk gates ⟨false, [], P⟩ ⟨false, [], Q⟩ ||
      vadj n kk gates ⟨false, [], Q⟩ ⟨false, [], P⟩) = true ↔
      P.map Prod.fst ≠ Q.map Prod.fst ∧ consistent P Q = true := by
  grind [vadj, consistent_comm]

/-! ### Correctness -/

/-- The correct brackets `C.map (j, u j)` of two different lists of indices below `kk` are
adjacent when `u` increases. -/
private theorem vadj_correct_brackets {n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk)) {C C' : List ℕ} (hC : ∀ j ∈ C, j < kk)
    (hC' : ∀ j ∈ C', j < kk) (hCC : C ≠ C') :
    (vadj n kk gates ⟨false, [], C.map fun j => (j, u j)⟩
        ⟨false, [], C'.map fun j => (j, u j)⟩ ||
      vadj n kk gates ⟨false, [], C'.map fun j => (j, u j)⟩
        ⟨false, [], C.map fun j => (j, u j)⟩) = true := by
  rw [vadj_brackets_iff, List.map_map, List.map_map]
  exact ⟨by simpa [Function.comp_def] using hCC, consistent_correct hu hC hC'⟩

/-- **Completeness of the graph.** A satisfying input with `k` ones of a circuit of weft at most
`1` and depth at most `d` gives a clique of the size. -/
theorem mem_Clique_of_eval {d n : ℕ} (c : Circuit Unbounded.signature n 1) (hw : c.weft ≤ 1)
    (hd : c.depth ≤ d) {k : ℕ} (x : BitString n) (hk : BitString.weight x = k)
    (hx : c.eval Unbounded.interpretation x 0 = true) :
    (⟨graph d n c.code.1 (c.outputs 0).toNat k, size d n k⟩ : CliqueInstance) ∈ Clique := by
  classical
  obtain ⟨u, hu, hun, rfl⟩ := exists_eq_selected x hk
  obtain ⟨cl, hcllen, hclcorr, hclvalid⟩ := WeftOne.exists_claimsValid_circuit c hw hd _ hx
  have hcl := mem_certs.2 ⟨hcllen, fun e he => (hclcorr e he).1, hclvalid⟩
  let B : List ℕ → List (ℕ × ℕ) := fun C => C.map fun j => (j, u j)
  have hB : ∀ C ∈ indexLists d k, B C ∈ brackets d n k := fun C hC =>
    mem_brackets.2 ⟨by simpa [B] using (mem_indexLists.1 hC).1, by grind [mem_indexLists]⟩
  have hnoref : ∀ C ∈ indexLists d k, refutes n k c.code.1 cl (B C) = false := fun C hC =>
    refutes_selected_eq_false c.isCodeFrom_code hu (by grind [mem_indexLists])
      (WeftOne.checks_correct c.isCodeFrom_code List.length_ofFn fun e he => (hclcorr e he).2)
  rw [ToClique.graph, size,
    min_eq_right ((hk ▸ BitString.weight_le_length _).trans (Nat.le_succ n)),
    Graph.mem_Clique_ofAdj_iff_entries (vadj_self _ _ _)]
  refine ⟨insert (⟨true, cl, []⟩ : Vertex)
      ((indexLists d k).toFinset.image fun C => (⟨false, [], B C⟩ : Vertex)),
    ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ fun C C' h => by
        simpa [B, Function.comp_def] using congrArg (fun v : Vertex => v.bracket.map Prod.fst) h,
      List.toFinset_card_of_nodup (nodup_indexLists d k)]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hv
    rcases hv with rfl | ⟨C, hC, rfl⟩ <;> simp [mem_vertices, *]
  · intro v hv w hw hvw
    simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hv hw
    rcases hv with rfl | ⟨C, hC, rfl⟩ <;> rcases hw with rfl | ⟨C', hC', rfl⟩
    · exact absurd rfl hvw
    · simp [vadj_cert_bracket, hnoref C' hC']
    · simp [Bool.or_comm, vadj_cert_bracket, hnoref C hC]
    · exact vadj_correct_brackets hu (mem_indexLists.1 hC).2 (mem_indexLists.1 hC').2
        fun h => hvw (h ▸ rfl)

/-- Adjacent vertices have different labels: certificates are never adjacent to each other, and
adjacent brackets have different lists of indices. -/
private theorem label_ne_of_adj {n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)} {v w : Vertex}
    (h : (vadj n kk gates v w || vadj n kk gates w v) = true) : label v ≠ label w := by
  grind [vadj, label]

/-- **The shape of a clique of the size.** Labels are injective on a clique and take at most
`(indexLists d kk).length + 1` values, so a clique of that size contains a certificate and,
for every list of indices, a bracket with that list. -/
private theorem clique_shape {d n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)} {o : ℕ}
    {T : Finset Vertex} (hTcard : T.card = (indexLists d kk).length + 1)
    (hTv : ∀ v ∈ T, v ∈ vertices d n kk gates o)
    (hTadj : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (vadj n kk gates v w || vadj n kk gates w v) = true) :
    (∃ cl, (⟨true, cl, []⟩ : Vertex) ∈ T ∧ cl ∈ certs d n gates o) ∧
      ∀ C ∈ indexLists d kk, ∃ P, (⟨false, [], P⟩ : Vertex) ∈ T ∧ P.map Prod.fst = C := by
  classical
  have hinj : Set.InjOn label T := fun v hv w hw hvw =>
    of_not_not fun hne => label_ne_of_adj (hTadj v hv w hw hne) hvw
  have hsub : T.image label ⊆ insert none ((indexLists d kk).toFinset.image some) := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hl
    rcases mem_vertices.1 (hTv v hv) with ⟨h1, -, -⟩ | ⟨h1, -, hP⟩
    · simp [label, h1]
    · simp only [label, h1, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, reduceCtorEq,
        Finset.mem_image, List.mem_toFinset, Option.some.injEq, exists_eq_right, false_or]
      exact mem_indexLists.2 ⟨by simpa using (mem_brackets.1 hP).1, by grind [mem_brackets]⟩
  have himg : T.image label = insert none ((indexLists d kk).toFinset.image some) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hinj, hTcard, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _),
        List.toFinset_card_of_nodup (nodup_indexLists d kk)])
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨⟨_ | _, cl, P⟩, hv, hl⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_insert_self none _) <;>
      grind [label, mem_vertices.1 (hTv _ hv)]
  · obtain ⟨⟨_ | _, cl, P⟩, hv, hl⟩ := Finset.mem_image.1 (himg ▸
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hC))) <;>
      grind [label, mem_vertices.1 (hTv _ hv)]

/-- **Soundness of the graph.** If the graph of a circuit has a clique of the size, the circuit
has a satisfying input with `k` ones. -/
theorem satisfiableWithWeight_of_mem_Clique {d n : ℕ} (c : Circuit Unbounded.signature n 1)
    {k : ℕ}
    (h : (⟨graph d n c.code.1 (c.outputs 0).toNat k, size d n k⟩ : CliqueInstance) ∈ Clique) :
    c.SatisfiableWithWeight Unbounded.interpretation k := by
  classical
  set kk := min (n + 1) k with hkk
  rw [ToClique.graph, size, ← hkk, Graph.mem_Clique_ofAdj_iff_entries (vadj_self _ _ _)] at h
  obtain ⟨T, hTcard, hTv, hTadj⟩ := h
  obtain ⟨⟨cl, hclT, hcl⟩, hcover⟩ := clique_shape hTcard hTv hTadj
  choose! B hBT hBC using hcover
  obtain ⟨u, hmono, hun, hpairs⟩ := exists_positions (B := B) (d := d) (n := n) (kk := kk)
    (fun C hC => ⟨((mem_vertices.1 (hTv _ (hBT C hC))).resolve_left (by simp)).2.2, hBC C hC⟩)
    fun C hC C' hC' hne => ((vadj_brackets_iff ..).1 (hTadj _ (hBT C hC) _ (hBT C' hC')
      fun h => hne (by rw [← hBC C hC, ← hBC C' hC', (Vertex.mk.inj h).2.2]))).2
  have hkk' : kk = k := by
    have := (weight_selected hmono hun).symm.trans_le (BitString.weight_le_length _)
    omega
  refine ⟨selected n kk u, hkk' ▸ weight_selected hmono hun,
    WeftOne.eval_of_claimsValid_circuit c (mem_certs.1 hcl).2.2 _
      (checks_of_not_refutes c.isCodeFrom_code hmono
        (WeftOne.smallDepths_le_of_claimsValidFor (mem_certs.1 hcl).2.2)
        fun C hC => ⟨B C, hpairs C hC, hBC C hC, ?_⟩)⟩
  simpa [vadj_cert_bracket] using hTadj _ hclT _ (hBT C hC) (by simp)

end ToClique

/-- **Correctness of the graph construction.** The graph of a circuit of weft at most `1` and
depth at most `d` has a clique of the size exactly when the circuit has a satisfying input with
`k` ones. -/
theorem toClique_mem_Clique_iff {d : ℕ} (x : WCSInstance 1 d) :
    toClique x ∈ Clique ↔ x ∈ WCS 1 d :=
  ⟨satisfiableWithWeight_of_mem_Clique x.circuit.toCircuit.2,
    fun ⟨y, hy, hc⟩ => mem_Clique_of_eval _ x.circuit.weft_le x.circuit.depth_le y hy hc⟩

end Cslib.Complexity.WCS
