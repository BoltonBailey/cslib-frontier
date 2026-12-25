/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Certificate
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Selection

/-!
# The graph of a circuit of weft two

`WCS.toDominatingSet` maps a circuit of weft at most `2` and depth at most `d` with a weight `k` to
a graph and a number bounded in `k` and `d`, such that the graph has a dominating set of that many
vertices exactly when the circuit has a satisfying input with `k` ones
(`WCS.toDominatingSet_mem_iff`). The graph is the selection graph
(`DominatingSet.selectionGraph`) of the following selection problem.

The candidates are the outer certificates of the circuit and the brackets of
`WCS.ToClique.brackets`, lists of index-position pairs that describe the selected input. One outer
certificate and, for every list of at most `2 ^ (d + 1)` indices, one bracket with that list are
selected, as in the graph for `Clique`. There are two kinds of constraints besides those that keep
the labels apart:

* for a bracket `P` and a list of indices `C`, the selected bracket for `C` is consistent with `P`,
  unless `P` is not selected; so the selected brackets describe one input;
* for an outer certificate and one of its refuters, some selected bracket refutes the refuter,
  unless the certificate is not selected; so the checks of the selected certificate hold.

Domination asks for a selection that meets every constraint by some selected vertex. This matches
the shape of the certificates for weft two: some outer certificate is such that every refuter is
refuted by some bracket. The construction is this library's formulation for exact-`k`
`DominatingSet` and straight-line `WCS 2 d` circuits; the classical proof goes through a normal
form for circuits (cf. [Cygan et al., Section 13.3, Theorem 13.21, p. 439][CyganEtAl2015] in the
authors' May 30, 2016 PDF; [DowneyFellows1999]; [FlumGrohe2006], book locators not checked).

## Main definitions

* `Cslib.Complexity.WCS.ToDominatingSet.Constraint`,
  `Cslib.Complexity.WCS.ToDominatingSet.candidates`,
  `Cslib.Complexity.WCS.ToDominatingSet.constraints`,
  `Cslib.Complexity.WCS.ToDominatingSet.meets`: the selection problem.
* `Cslib.Complexity.WCS.toDominatingSet`: the instance of `DominatingSet`.

## Main results

* `Cslib.Complexity.WCS.toDominatingSet_mem_iff`: correctness of the reduction.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Section 13.3, Theorem 13.21, p. 439][CyganEtAl2015]
  (classical normal-form background; authors' May 30, 2016 PDF)
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity.WCS

open Circuits Circuits.Boolean ToClique

namespace ToDominatingSet

/-! ### The selection problem -/

/-- The constraints of the selection problem: a label to select, an outer certificate paired with
one of its refuters, or a bracket paired with an index list. -/
inductive Constraint : Type where
  /-- A label constraint demanding a selected candidate with label `value`. -/
  | label (value : Option (List ℕ))
  /-- A refutation constraint pairing an outer certificate `cert` with a refuter `refuter`. -/
  | refute (cert : List (ℕ × Bool)) (refuter : List (ℕ × Bool))
  /-- A compatibility constraint pairing a bracket `bracket` with an index list `indices`. -/
  | compat (bracket : List (ℕ × ℕ)) (indices : List ℕ)
  deriving DecidableEq

/-- Whether a candidate meets a constraint. A label is met by the candidates with that label. An
outer certificate with a refuter is met by the other certificates and by the brackets that refute
the refuter. A bracket `P` with a list of indices `C` is met by the brackets for `C` that are
consistent with `P`, and by the other brackets for the indices of `P`. -/
@[expose]
def meets (n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (c : Constraint) (v : Vertex) : Bool :=
  match c with
  | .label l => ToClique.label v == l
  | .refute cl cl' => if v.isCert then v.claims != cl else refutes n kk gates cl' v.bracket
  | .compat P C => !v.isCert &&
      (v.bracket.map Prod.fst == C && consistent P v.bracket ||
        v.bracket.map Prod.fst == P.map Prod.fst && v.bracket != P)

/-- The candidates: the outer certificates, then the brackets. -/
@[expose]
def candidates (d n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) : List Vertex :=
  (outerCerts d n gates o).map (fun cl => ⟨true, cl, []⟩) ++
    (brackets d n kk).map (fun P => ⟨false, [], P⟩)

/-- The labels of the candidates: `none` for certificates, and the lists of indices. -/
@[expose]
def labels (d kk : ℕ) : List (Option (List ℕ)) :=
  none :: (indexLists d kk).map some

/-- The constraints: every label, every outer certificate with its refuters, and every bracket with
every list of indices. -/
@[expose]
def constraints (d n kk : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) : List Constraint :=
  (labels d kk).map .label ++
    ((outerCerts d n gates o).flatMap fun cl =>
      (refuters d n gates cl).map (.refute cl)) ++
    (brackets d n kk).flatMap fun P => (indexLists d kk).map (.compat P)

/-- The graph of a gate list from `n` inputs with output `o`, for depth `d` and weight `k`. -/
@[expose]
def graph (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o k : ℕ) : Graph :=
  DominatingSet.selectionGraph (candidates d n (min (n + 1) k) gates o)
    (constraints d n (min (n + 1) k) gates o) (meets n (min (n + 1) k) gates)

end ToDominatingSet

open ToDominatingSet

/-- **The graph of a circuit of weft two and a weight**, with the number of its vertices to
choose. -/
@[expose]
def toDominatingSet {d : ℕ} (x : WCSInstance 2 d) : DominatingSetInstance :=
  ⟨ToDominatingSet.graph d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
    (x.circuit.toCircuit.2.outputs 0).toNat x.weight, size d x.circuit.toCircuit.1 x.weight⟩

namespace ToDominatingSet

variable {d n kk : ℕ} {gates : List (Unbounded.Op × List ℕ)} {o : ℕ}

private theorem mem_candidates {v : Vertex} :
    v ∈ candidates d n kk gates o ↔
      (∃ cl ∈ outerCerts d n gates o, v = ⟨true, cl, []⟩) ∨
        ∃ P ∈ brackets d n kk, v = ⟨false, [], P⟩ := by
  simp only [candidates, List.mem_append, List.mem_map, eq_comm (a := v)]

private theorem forall_mem_constraints {p : Constraint → Prop} :
    (∀ c ∈ constraints d n kk gates o, p c) ↔ (∀ l ∈ labels d kk, p (.label l)) ∧
      (∀ cl ∈ outerCerts d n gates o, ∀ cl' ∈ refuters d n gates cl, p (.refute cl cl')) ∧
      ∀ P ∈ brackets d n kk, ∀ C ∈ indexLists d kk, p (.compat P C) := by
  simp only [constraints, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    and_assoc]

private theorem forall_mem_labels {p : Option (List ℕ) → Prop} :
    (∀ l ∈ labels d kk, p l) ↔ p none ∧ ∀ C ∈ indexLists d kk, p (some C) := by
  simp only [labels, List.forall_mem_cons, List.forall_mem_map]

/-- The dominating sets of the graph are the solutions of the selection problem. -/
private theorem graph_mem_iff (k : ℕ) (hkk : kk = min (n + 1) k) :
    (⟨graph d n gates o k, size d n k⟩ : DominatingSetInstance) ∈ DominatingSet ↔
      ∃ f : Option (List ℕ) → Vertex,
        (∀ l ∈ labels d kk, f l ∈ candidates d n kk gates o ∧ label (f l) = l) ∧
        ∀ c ∈ constraints d n kk gates o, ∃ l ∈ labels d kk, meets n kk gates c (f l) = true := by
  subst hkk
  rw [show size d n k = (labels d (min (n + 1) k)).length by simp [size, labels]]
  exact DominatingSet.selectionGraph_mem_iff (own := Constraint.label) (by simp [labels])
    (List.nodup_cons.2 ⟨by simp, (nodup_indexLists ..).map (Option.some_injective _)⟩)
    (fun _ _ h => by cases h; rfl) (forall_mem_constraints.1 fun _ => id).1 fun l v _ h => by
      simpa [meets] using h

/-- **Completeness of the graph.** A satisfying input with `k` ones of a circuit of weft at most
`2` and depth at most `d` gives a dominating set of the size. -/
private theorem mem_DominatingSet_of_eval (c : Circuit Unbounded.signature n 1) (hw : c.weft ≤ 2)
    (hd : c.depth ≤ d) {k : ℕ} (x : BitString n) (hk : BitString.weight x = k)
    (hx : c.eval Unbounded.interpretation x 0 = true) :
    (⟨graph d n c.code.1 (c.outputs 0).toNat k, size d n k⟩ : DominatingSetInstance) ∈
      DominatingSet := by
  obtain ⟨u, hu, hun, rfl⟩ := exists_eq_selected x hk
  obtain ⟨cl, hcl, hfail⟩ := exists_outerCert c hw hd _ hx
  let B (C : List ℕ) : List (ℕ × ℕ) := C.map fun j => (j, u j)
  have hBfst (C) : (B C).map Prod.fst = C := by simp [B, Function.comp_def]
  have hBu : ∀ C ∈ indexLists d k, ∀ p ∈ B C, p.1 < k ∧ p.2 = u p.1 := fun C hC p hp => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact ⟨(mem_indexLists.1 hC).2 j hj, rfl⟩
  have hB : ∀ C ∈ indexLists d k, B C ∈ brackets d n k := fun C hC =>
    mem_brackets.2 ⟨by simpa [B] using (mem_indexLists.1 hC).1, fun p hp =>
      have ⟨h₁, h₂⟩ := hBu C hC p hp
      ⟨h₁, h₂ ▸ hun _ h₁⟩⟩
  rw [graph_mem_iff k
    (min_eq_right ((hk ▸ BitString.weight_le_length _).trans (Nat.le_succ n))).symm]
  refine ⟨fun l => l.elim ⟨true, cl, []⟩ fun C => ⟨false, [], B C⟩, forall_mem_labels.2
    ⟨⟨mem_candidates.2 (.inl ⟨cl, hcl, rfl⟩), rfl⟩, fun C hC =>
      ⟨mem_candidates.2 (.inr ⟨_, hB C hC, rfl⟩), congrArg some (hBfst C)⟩⟩,
    forall_mem_constraints.2 ⟨forall_mem_labels.2 ⟨⟨none, by simp [labels], rfl⟩, fun C hC =>
      ⟨some C, by simpa [labels] using hC, by simp [meets, label, hBfst]⟩⟩,
      fun cl₀ _ cl' hcl' => ?_, fun P hP C hC => ?_⟩⟩
  · by_cases hcl₀ : cl = cl₀
    · subst hcl₀
      by_contra! hno
      refine hfail cl' hcl' (checks_of_not_refutes c.isCodeFrom_code hu
        (smallDepths_le_of_mem_refuters hcl') fun C hC => ⟨B C, hBu C hC, hBfst C, ?_⟩)
      simpa [meets] using hno (some C) (by simpa [labels] using hC)
    · exact ⟨none, by simp [labels], by simpa [meets] using hcl₀⟩
  · have hPC : P.map Prod.fst ∈ indexLists d k := mem_indexLists.2
      ⟨by simpa using (mem_brackets.1 hP).1,
        List.forall_mem_map.2 fun p hp => ((mem_brackets.1 hP).2 p hp).1⟩
    by_cases hP' : B (P.map Prod.fst) = P
    · refine ⟨some C, by simpa [labels] using hC, ?_⟩
      have := consistent_correct hu (mem_indexLists.1 hPC).2 (mem_indexLists.1 hC).2
      dsimp only [B] at hP'
      rw [hP'] at this
      simp [meets, B, Function.comp_def, this]
    · exact ⟨some (P.map Prod.fst), by simpa [labels] using hPC, by simp [meets, hBfst, hP']⟩

/-- A solution of the selection problem consists of an outer certificate and, for every list of
indices, a bracket; the brackets of different lists are consistent, and every refuter of the
certificate is refuted by one of them. -/
private theorem selection_shape {f : Option (List ℕ) → Vertex}
    (hf : ∀ l ∈ labels d kk, f l ∈ candidates d n kk gates o ∧ label (f l) = l)
    (hmeets : ∀ c ∈ constraints d n kk gates o, ∃ l ∈ labels d kk,
      meets n kk gates c (f l) = true) :
    ∃ cl ∈ outerCerts d n gates o, ∃ B : List ℕ → List (ℕ × ℕ),
      (∀ C ∈ indexLists d kk, B C ∈ brackets d n kk ∧ (B C).map Prod.fst = C) ∧
      (∀ C ∈ indexLists d kk, ∀ C' ∈ indexLists d kk, consistent (B C) (B C') = true) ∧
      ∀ cl' ∈ refuters d n gates cl, ∃ C ∈ indexLists d kk,
        refutes n kk gates cl' (B C) = true := by
  obtain ⟨⟨hnone, hnone'⟩, hsome⟩ := forall_mem_labels.1 hf
  obtain ⟨-, hrefute, hcons⟩ := forall_mem_constraints.1 hmeets
  obtain ⟨cl, hcl, hfcl⟩ : ∃ cl ∈ outerCerts d n gates o, f none = ⟨true, cl, []⟩ :=
    (mem_candidates.1 hnone).resolve_right fun ⟨P, _, h⟩ => by simp [h, label] at hnone'
  have hbracket : ∀ C ∈ indexLists d kk, ∃ P, f (some C) = ⟨false, [], P⟩ ∧
      P ∈ brackets d n kk ∧ P.map Prod.fst = C := fun C hC => by
    obtain ⟨hmem, hlabel⟩ := hsome C hC
    rcases mem_candidates.1 hmem with ⟨cl, -, h⟩ | ⟨P, hP, h⟩
    · simp [h, label] at hlabel
    · exact ⟨P, h, hP, by simpa [h, label] using hlabel⟩
  choose! B hfB hB hBC using hbracket
  have hexists {c : Constraint} (h : ∃ l ∈ labels d kk, meets n kk gates c (f l) = true) :
      meets n kk gates c ⟨true, cl, []⟩ = true ∨
        ∃ C ∈ indexLists d kk, meets n kk gates c ⟨false, [], B C⟩ = true := by
    obtain ⟨l, hl, hp⟩ := h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact .inl (hfcl ▸ hp)
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      exact .inr ⟨C, hC, hfB C hC ▸ hp⟩
  refine ⟨cl, hcl, B, fun C hC => ⟨hB C hC, hBC C hC⟩, fun C hC C' hC' => ?_, fun cl' hcl' => ?_⟩
  · rcases hexists (hcons (B C) (hB C hC) C' hC') with h | ⟨D, hD, h⟩
    · simp [meets] at h
    · simp only [meets, hBC D hD, hBC C hC, Bool.not_false, Bool.true_and,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact h
      · exact absurd rfl h
  · rcases hexists (hrefute cl hcl cl' hcl') with h | ⟨C, hC, h⟩
    · simp [meets] at h
    · exact ⟨C, hC, by simpa [meets] using h⟩

/-- **Soundness of the graph.** If the graph of a circuit has a dominating set of the size, the
circuit has a satisfying input with `k` ones. -/
private theorem satisfiableWithWeight_of_mem_DominatingSet (c : Circuit Unbounded.signature n 1)
    {k : ℕ} (h : (⟨graph d n c.code.1 (c.outputs 0).toNat k, size d n k⟩ :
      DominatingSetInstance) ∈ DominatingSet) :
    c.SatisfiableWithWeight Unbounded.interpretation k := by
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = min (n + 1) k := ⟨_, rfl⟩
  obtain ⟨f, hf, hmeets⟩ := (graph_mem_iff k hkk).1 h
  obtain ⟨cl, hcl, B, hB, hcons, hrefute⟩ := selection_shape hf hmeets
  obtain ⟨u, hmono, hun, hpairs⟩ := exists_positions hB fun C hC C' hC' _ => hcons C hC C' hC'
  have hkk' : kk = k := by
    have := (weight_selected hmono hun).symm.trans_le (BitString.weight_le_length _)
    omega
  refine ⟨selected n kk u, hkk' ▸ weight_selected hmono hun,
    eval_of_forall_refuter c hcl _ fun cl' hcl' hchecks => ?_⟩
  obtain ⟨C, hC, hr⟩ := hrefute cl' hcl'
  exact Bool.false_ne_true
    ((refutes_selected_eq_false c.isCodeFrom_code hmono (hpairs C hC) hchecks).symm.trans hr)

end ToDominatingSet

/-- **Correctness of the graph construction.** The graph of a circuit of weft at most `2` and depth
at most `d` has a dominating set of the size exactly when the circuit has a satisfying input with
`k` ones. -/
theorem toDominatingSet_mem_iff {d : ℕ} (x : WCSInstance 2 d) :
    toDominatingSet x ∈ DominatingSet ↔ x ∈ WCS 2 d :=
  ⟨satisfiableWithWeight_of_mem_DominatingSet x.circuit.toCircuit.2,
    fun ⟨y, hy, hc⟩ => mem_DominatingSet_of_eval _ x.circuit.weft_le x.circuit.depth_le y hy hc⟩

end Cslib.Complexity.WCS
