/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
import CslibFrontier.Computability.Complexity.Problems.Graph.OfAdj
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Selection problems as dominating set problems

In a *selection problem* every candidate has a label, and one candidate of every label must be
selected so that every constraint is met by a selected candidate. `DominatingSet.selectionGraph` is
a graph with a dominating set of as many vertices as there are labels exactly when the selection
problem has a solution (`DominatingSet.selectionGraph_mem_iff`). Its vertices are the candidates,
which are pairwise adjacent, and two copies of every constraint, adjacent to the candidates that
meet it.

Given a nonempty, duplicate-free list of labels, every label must have a distinguished
constraint that is pairwise distinct across labels and met only by candidates of that label. Its two
copies need a selected vertex each, and distinct constraints of different labels keep those vertices
distinct across labels. With as many vertices as labels, one vertex then serves both copies, so it
is a candidate. This use of two copies replaces the usual gadget that forces a vertex in every group
of candidates; the formulation is this library's.

## Main definitions

* `Cslib.Complexity.DominatingSet.selectionGraph`: the graph of a selection problem.

## Main results

* `Cslib.Complexity.DominatingSet.selectionGraph_mem_iff`: its dominating sets with one vertex for
  every label are the solutions of the selection problem.
* `Cslib.Complexity.DominatingSet.vertices_selectionGraph`: the vertex list of `selectionGraph`.
* `Cslib.Complexity.DominatingSet.computableInPolyTime_selectionGraph`: building the graph is
  polynomial-time.
-/

public section

namespace Cslib.Complexity.DominatingSet

open Turing.MultiTapeTM

variable {V C L : Type}

/-- The vertices of the selection graph: the candidates, then two copies of every constraint. -/
private def selectionVertices (vs : List V) (cs : List C) : List (V ⊕ C × Bool) :=
  vs.map .inl ++ cs.flatMap fun c => [.inr (c, false), .inr (c, true)]

/-- Adjacency in the selection graph: any two candidates, and a copy of a constraint with a
candidate that meets it. -/
private def selectionAdj (meets : C → V → Bool) (a b : V ⊕ C × Bool) : Bool :=
  b.elim (fun v => a.elim (fun _ => true) fun c => meets c.1 v) fun _ => false

/-- The graph of the selection problem with candidates `vs` and constraints `cs`. -/
def selectionGraph (vs : List V) (cs : List C) (meets : C → V → Bool) : Graph :=
  Graph.ofAdj (selectionVertices vs cs) (selectionAdj meets)

/-- The vertices of `selectionGraph vs cs meets` are `List.range (vs.length + 2 * cs.length)`. -/
theorem vertices_selectionGraph (vs : List V) (cs : List C) (meets : C → V → Bool) :
    (selectionGraph vs cs meets).vertices = List.range (vs.length + 2 * cs.length) := by
  have hlen : (selectionVertices vs cs).length = vs.length + 2 * cs.length := by
    simp only [selectionVertices, List.length_append, List.length_map, List.length_flatMap]
    induction cs with
    | nil => simp
    | cons _ _ ih => simp; omega
  simp [selectionGraph, Graph.ofAdj, hlen]

private theorem inl_mem_selectionVertices {vs : List V} {cs : List C} {v : V} :
    .inl v ∈ selectionVertices vs cs ↔ v ∈ vs := by
  simp [selectionVertices]

private theorem inr_mem_selectionVertices {vs : List V} {cs : List C} {c : C} {b : Bool} :
    .inr (c, b) ∈ selectionVertices vs cs ↔ c ∈ cs := by
  cases b <;> simp [selectionVertices]

/-- Domination in the selection graph, through the entries at the positions of its vertices. -/
private theorem selectionGraph_mem_iff_positions {vs : List V} {cs : List C}
    {meets : C → V → Bool} {k : ℕ} :
    (⟨selectionGraph vs cs meets, k⟩ : DominatingSetInstance) ∈ DominatingSet ↔
      ∃ S : Finset ℕ, (∀ s ∈ S, s < (selectionVertices vs cs).length) ∧
        (∀ i a, (selectionVertices vs cs)[i]? = some a → i ∈ S ∨ ∃ s ∈ S, i ≠ s ∧
          ∃ b, (selectionVertices vs cs)[s]? = some b ∧
            (selectionAdj meets a b || selectionAdj meets b a) = true) ∧ S.card = k := by
  rw [mem_DominatingSet_iff]
  refine exists_congr fun S => and_congr (by simp [selectionGraph, Graph.ofAdj])
    (and_congr_left' ⟨fun h i a hi => ?_, fun h i hi => ?_⟩)
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    refine (h i (by simpa [selectionGraph, Graph.ofAdj] using hlt)).imp_right ?_
    rintro ⟨s, hs, hadj⟩
    obtain ⟨hne, _, hlt', hadj⟩ := Graph.ofAdj_adj.1 hadj
    exact ⟨s, hs, hne, _, List.getElem?_eq_getElem hlt', by simpa using hadj⟩
  · have hlt : i < (selectionVertices vs cs).length := by
      simpa [selectionGraph, Graph.ofAdj] using hi
    refine (h i _ (List.getElem?_eq_getElem hlt)).imp_right ?_
    rintro ⟨s, hs, hne, b, hb, hadj⟩
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.1 hb
    exact ⟨s, hs, Graph.ofAdj_adj.2 ⟨hne, hlt, hlt', by simpa using hadj⟩⟩

/-- A solution of the selection problem gives a dominating set. -/
private theorem selectionGraph_mem_of_selection {vs : List V} {cs : List C}
    {meets : C → V → Bool} {labels : List L} {label : V → L} (hne : labels ≠ [])
    (hnd : labels.Nodup) {f : L → V} (hf : ∀ l ∈ labels, f l ∈ vs ∧ label (f l) = l)
    (hmeets : ∀ c ∈ cs, ∃ l ∈ labels, meets c (f l) = true) :
    (⟨selectionGraph vs cs meets, labels.length⟩ : DominatingSetInstance) ∈ DominatingSet := by
  classical
  rw [selectionGraph_mem_iff_positions]
  set E := selectionVertices vs cs
  have hE (l) (hl : l ∈ labels) : E[E.idxOf (.inl (f l))]? = some (.inl (f l)) :=
    List.getElem?_idxOf (inl_mem_selectionVertices.2 (hf l hl).1)
  refine ⟨labels.toFinset.image fun l => E.idxOf (.inl (f l)), ?_, fun i a hi => ?_, ?_⟩
  · simp only [Finset.mem_image, List.mem_toFinset]
    rintro _ ⟨l, hl, rfl⟩
    exact (List.getElem?_eq_some_iff.1 (hE l hl)).1
  · obtain ⟨l, hl, hadj⟩ : ∃ l ∈ labels, selectionAdj meets a (.inl (f l)) = true := by
      rcases a with v | ⟨c, b⟩
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨l, hl, rfl⟩
      · exact hmeets c (inr_mem_selectionVertices.1 (List.mem_of_getElem? hi))
    have hmem := Finset.mem_image_of_mem (fun l => E.idxOf (.inl (f l))) (List.mem_toFinset.2 hl)
    by_cases h : i = E.idxOf (.inl (f l))
    · exact .inl (h ▸ hmem)
    · exact .inr ⟨_, hmem, h, _, hE l hl, by rw [hadj, Bool.true_or]⟩
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd]
    intro l hl l' hl' h
    rw [Finset.mem_coe, List.mem_toFinset] at hl hl'
    have := (hE l hl).symm.trans ((congrArg (E[·]?) h).trans (hE l' hl'))
    rw [← (hf l hl).2, ← (hf l' hl').2, Sum.inl.inj (Option.some.inj this)]

/-- A dominating set with one vertex for every label gives a solution of the selection problem. -/
private theorem exists_selection {vs : List V} {cs : List C} {meets : C → V → Bool}
    {labels : List L} {label : V → L} {own : L → C} (hne : labels ≠ [])
    (hnd : labels.Nodup) (hinj : Function.Injective own) (hown : ∀ l ∈ labels, own l ∈ cs)
    (hlabel : ∀ l, ∀ v ∈ vs, meets (own l) v = true → label v = l)
    (h : (⟨selectionGraph vs cs meets, labels.length⟩ : DominatingSetInstance) ∈ DominatingSet) :
    ∃ f : L → V, (∀ l ∈ labels, f l ∈ vs ∧ label (f l) = l) ∧
      ∀ c ∈ cs, ∃ l ∈ labels, meets c (f l) = true := by
  classical
  rw [selectionGraph_mem_iff_positions] at h
  set E := selectionVertices vs cs
  obtain ⟨S, -, hdom, hcard⟩ := h
  have hcopy (c) (hc : c ∈ cs) (b : Bool) : ∃ s ∈ S, E[s]? = some (.inr (c, b)) ∨
      ∃ v ∈ vs, E[s]? = some (.inl v) ∧ meets c v = true := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
      ((inr_mem_selectionVertices (vs := vs) (b := b)).2 hc)
    rcases hdom i _ hi with hS | ⟨s, hs, -, v | c', hv, hadj⟩
    · exact ⟨i, hS, .inl hi⟩
    · exact ⟨s, hs, .inr ⟨v, inl_mem_selectionVertices.1 (List.mem_of_getElem? hv), hv,
        by simpa [selectionAdj] using hadj⟩⟩
    · simp [selectionAdj] at hadj
  let region (l : L) (s : ℕ) : Prop :=
    (∃ b, E[s]? = some (.inr (own l, b))) ∨ ∃ v ∈ vs, E[s]? = some (.inl v) ∧ label v = l
  have hregion {l l' s} (hl : region l s) (hl' : region l' s) : l = l' := by
    rcases hl with ⟨b, hb⟩ | ⟨v, -, hv, rfl⟩ <;> rcases hl' with ⟨b', hb'⟩ | ⟨v', -, hv', rfl⟩ <;>
      grind
  have hcopy' (l) (hl : l ∈ labels) (b : Bool) : ∃ s ∈ S, region l s ∧
      E[s]? ≠ some (.inr (own l, !b)) := by
    obtain ⟨s, hs, h | ⟨v, hv, h, hm⟩⟩ := hcopy _ (hown l hl) b
    · exact ⟨s, hs, .inl ⟨b, h⟩, by simp [h]⟩
    · exact ⟨s, hs, .inr ⟨v, hv, h, hlabel l v hv hm⟩, by simp [h]⟩
  choose! g hgS hg _ using fun l hl => hcopy' l hl true
  have himage : labels.toFinset.image g = S := by
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
      exact hgS l (List.mem_toFinset.1 hl)
    · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd, hcard]
      intro l hl l' hl' h
      rw [Finset.mem_coe, List.mem_toFinset] at hl hl'
      exact hregion (hg l hl) (h ▸ hg l' hl')
  have huniq {l s} (hs : s ∈ S) (hl : region l s) : l ∈ labels ∧ s = g l := by
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (himage ▸ hs)
    rw [List.mem_toFinset] at hl'
    obtain rfl := hregion hl (hg l' hl')
    exact ⟨hl', rfl⟩
  have hcand (l) (hl : l ∈ labels) : ∃ v ∈ vs, E[g l]? = some (.inl v) ∧ label v = l := by
    refine (hg l hl).resolve_left ?_
    rintro ⟨b, hb⟩
    obtain ⟨s, hs, hls, hsb⟩ := hcopy' l hl (!b)
    rw [Bool.not_not, (huniq hs hls).2] at hsb
    exact hsb hb
  have : Nonempty V := (List.exists_mem_of_ne_nil _ hne).elim fun l hl => (hcand l hl).nonempty
  choose! f hf hfE hfl using hcand
  refine ⟨f, fun l hl => ⟨hf l hl, hfl l hl⟩, fun c hc => ?_⟩
  obtain ⟨s, hs, hsc⟩ := hcopy c hc true
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (himage ▸ hs)
  rw [List.mem_toFinset] at hl
  refine ⟨l, hl, ?_⟩
  rcases hsc with h | ⟨v, -, h, hm⟩ <;> rw [hfE l hl] at h
  · cases h
  · exact Sum.inl.inj (Option.some.inj h) ▸ hm

/-- **Selection as domination.** Given a nonempty, duplicate-free list of labels `labels`
(`labels ≠ []`, `labels.Nodup`) such that every label `l` has a distinguished constraint
`own l ∈ cs`, pairwise distinct across labels (`Function.Injective own`), that only candidates of
label `l` meet, the selection graph has a dominating set with as many vertices as there are labels
(`labels.length`) exactly when one candidate of every label can be selected so that every
constraint is met by a selected candidate. -/
theorem selectionGraph_mem_iff {vs : List V} {cs : List C} {meets : C → V → Bool}
    {labels : List L} {label : V → L} {own : L → C} (hne : labels ≠ []) (hnd : labels.Nodup)
    (hinj : Function.Injective own) (hown : ∀ l ∈ labels, own l ∈ cs)
    (hlabel : ∀ l, ∀ v ∈ vs, meets (own l) v = true → label v = l) :
    (⟨selectionGraph vs cs meets, labels.length⟩ : DominatingSetInstance) ∈ DominatingSet ↔
      ∃ f : L → V, (∀ l ∈ labels, f l ∈ vs ∧ label (f l) = l) ∧
        ∀ c ∈ cs, ∃ l ∈ labels, meets c (f l) = true :=
  ⟨exists_selection hne hnd hinj hown hlabel,
    fun ⟨_, hf, hmeets⟩ => selectionGraph_mem_of_selection hne hnd hf hmeets⟩

variable {γ : Type} {encIn : γ ↪ List Bool} {encV : V ↪ List Bool} {encC : C ↪ List Bool}

/-- **Building the selection graph is polynomial-time**, for candidates, constraints and a test
computed in polynomial time. -/
theorem computableInPolyTime_selectionGraph {vs : γ → List V} {cs : γ → List C}
    {meets : γ → C → V → Bool} (hvs : ComputableInPolyTime vs encIn (encList encV))
    (hcs : ComputableInPolyTime cs encIn (encList encC))
    (hmeets : ComputableInPolyTime (fun p : γ × (C × V) => meets p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encC encV)) encBool) :
    ComputableInPolyTime (fun a => selectionGraph (vs a) (cs a) (meets a)) encIn encGraph := by
  refine Graph.computableInPolyTime_ofAdj (encV := encSum encV (encProd encC encBool)) ?_ ?_
  · unfold selectionVertices
    fun_prop
  · unfold selectionAdj
    refine .sumElimWithInput (by fun_prop) (.sumElimWithInput (by fun_prop) (.const true) ?_)
      (.const false)
    exact hmeets.comp (g := fun p : ((γ × ((V ⊕ C × Bool) × (V ⊕ C × Bool))) × V) × (C × Bool) =>
      (p.1.1.1, (p.2.1, p.1.2))) (by fun_prop)

end Cslib.Complexity.DominatingSet
