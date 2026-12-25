/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Foundations.Data.BitString.Weight

/-!
# Bit strings as sets of declared vertices

A bit string `x : BitString G.distinctVertices.length` selects a finite subset of the declared
vertices of `G` (`Cslib.Complexity.Graph.selectedVertices`), placing vertex `G.distinctVertices[i]`
in the set when bit `i` is `true`.

## Main definitions

* `Cslib.Complexity.Graph.selectedVertices`: the set of declared vertices that an input selects.

## Main results

* `Cslib.Complexity.Graph.mem_selectedVertices`: membership in `G.selectedVertices x`.
* `Cslib.Complexity.Graph.exists_selectedVertices_iff`: existential quantification over bit strings
  of Hamming weight `k` corresponds to quantification over `k`-element sets of declared vertices.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.BitString

/-- The declared vertices of `G` at the positions where `x` is `true`. -/
@[expose]
def selectedVertices (G : Graph) (x : BitString G.distinctVertices.length) : Finset ℕ :=
  (Finset.univ.filter fun i => x i = true).map
    ⟨fun i => G.distinctVertices[i.val], fun _ _ h =>
      Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 h)⟩

/-- A declared vertex is selected when the input is `true` at its position. -/
theorem mem_selectedVertices {G : Graph} {x : BitString G.distinctVertices.length} {v : ℕ} :
    v ∈ G.selectedVertices x ↔
      v ∈ G.vertices ∧ (List.ofFn x).getD (G.distinctVertices.idxOf v) false = true := by
  simp only [selectedVertices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Graph.mem_distinctVertices.1 (List.getElem_mem _), ?_⟩
    change (List.ofFn x).getD (G.distinctVertices.idxOf G.distinctVertices[i.val]) false = true
    rw [G.nodup_distinctVertices.idxOf_getElem _ i.isLt]
    simpa using hi
  · rintro ⟨hv, hx⟩
    have hlt := List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 hv)
    exact ⟨⟨_, hlt⟩, by simpa [hlt] using hx, List.getElem_idxOf _⟩

/-- The inputs with `k` ones select exactly the sets of `k` declared vertices. -/
theorem exists_selectedVertices_iff {G : Graph} {k : ℕ} {p : Finset ℕ → Prop} :
    (∃ x, BitString.weight x = k ∧ p (G.selectedVertices x)) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧ p S ∧ S.card = k := by
  refine ⟨fun ⟨x, hk, hx⟩ => ⟨_, fun _ hv => (mem_selectedVertices.1 hv).1, hx,
    (Finset.card_map _).trans hk⟩, fun ⟨S, hS, hp, hk⟩ => ?_⟩
  have hsel : G.selectedVertices (fun i => decide (G.distinctVertices[i.val] ∈ S)) = S := by
    ext v
    rw [mem_selectedVertices]
    refine ⟨fun ⟨hv, hx⟩ => ?_, fun hv => ⟨hS v hv, ?_⟩⟩
    · simpa [List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 hv)] using hx
    · simpa [List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 (hS v hv))] using hv
  exact ⟨_, (Finset.card_map _).symm.trans ((congrArg Finset.card hsel).trans hk),
    hsel.symm ▸ hp⟩

end Cslib.Complexity.Graph
