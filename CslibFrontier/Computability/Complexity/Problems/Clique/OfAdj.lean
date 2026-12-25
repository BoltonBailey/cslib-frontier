/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Graph.OfAdj

/-!
# Cliques in graphs from an adjacency test

`Graph.ofAdj vs adj` (defined in `CslibFrontier/Computability/Complexity/Problems/Graph/OfAdj.lean`)
is the graph whose vertices are the positions of the list `vs`, with an edge from `i` to `j` when
`adj vs[i] vs[j]` holds. Its cliques are the sets of positions whose entries are pairwise adjacent
in some direction (`Graph.mem_Clique_ofAdj_iff`). For an irreflexive test they are the sets of
entries of `vs` that are pairwise adjacent (`Graph.mem_Clique_ofAdj_iff_entries`).

## Main results

* `Cslib.Complexity.Graph.mem_Clique_ofAdj_iff`,
  `Cslib.Complexity.Graph.mem_Clique_ofAdj_iff_entries`: the cliques of `Graph.ofAdj vs adj`.
-/

public section

namespace Cslib.Complexity.Graph

variable {V : Type}

/-- The cliques of `ofAdj vs adj`: sets of positions whose entries are pairwise adjacent in some
direction. -/
theorem mem_Clique_ofAdj_iff {vs : List V} {adj : V → V → Bool} {m : ℕ} :
    (⟨ofAdj vs adj, m⟩ : CliqueInstance) ∈ Clique ↔
      ∃ S : Finset ℕ, S.card = m ∧ (∀ i ∈ S, i < vs.length) ∧
        ∀ i ∈ S, ∀ j ∈ S, ∀ (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
          (adj vs[i] vs[j] || adj vs[j] vs[i]) = true := by
  rw [mem_Clique_iff]
  exact ⟨fun ⟨S, hS, hc⟩ => ⟨S, hc.card_eq, fun i hi => by simpa [ofAdj] using hS i hi,
    fun _ hi _ hj _ _ hne => (ofAdj_adj.1 (hc.isClique hi hj hne)).2.choose_spec.choose_spec⟩,
    fun ⟨S, hc, hlt, hadj⟩ => ⟨S, fun i hi => by simpa [ofAdj] using hlt i hi,
      ⟨fun i hi j hj hne => ofAdj_adj.2 ⟨hne, hlt i hi, hlt j hj, hadj i hi j hj _ _ hne⟩, hc⟩⟩⟩

/-- The cliques of `ofAdj vs adj` for an irreflexive test: sets of entries of `vs` that are
pairwise adjacent in some direction. -/
theorem mem_Clique_ofAdj_iff_entries {vs : List V} {adj : V → V → Bool}
    (hirr : ∀ v, adj v v = false) {m : ℕ} :
    (⟨ofAdj vs adj, m⟩ : CliqueInstance) ∈ Clique ↔
      ∃ T : Finset V, T.card = m ∧ (∀ v ∈ T, v ∈ vs) ∧
        ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (adj v w || adj w v) = true := by
  classical
  rw [mem_Clique_ofAdj_iff]
  refine ⟨fun ⟨S, hcard, hlt, hadj⟩ =>
      ⟨S.attach.image fun i => vs[i.val]'(hlt _ i.property), ?_, ?_, ?_⟩,
    fun ⟨T, hcard, hmem, hadj⟩ => ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_attach, hcard]
    intro i j hij
    by_contra hne
    have h := hadj i.val i.property j.val j.property (hlt _ i.property) (hlt _ j.property)
      fun e => hne (Subtype.ext e)
    simp only at hij
    simp [hij, hirr] at h
  · intro _ hv
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hv
    exact List.getElem_mem _
  · intro v hv w hw hvw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact hadj i.val i.property j.val j.property _ _ fun h => hvw (by simp [h])
  · refine ⟨T.image vs.idxOf, by rw [Finset.card_image_of_injOn
      (fun v hv _ _ h => (List.idxOf_inj (hmem v hv)).1 h), hcard], ?_, ?_⟩
    · intro _ hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact List.idxOf_lt_length_of_mem (hmem v hv)
    · intro _ hi _ hj _ _ hij
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hj
      rw [List.getElem_idxOf, List.getElem_idxOf]
      exact hadj v hv w hw fun h => hij (h ▸ rfl)

end Cslib.Complexity.Graph
