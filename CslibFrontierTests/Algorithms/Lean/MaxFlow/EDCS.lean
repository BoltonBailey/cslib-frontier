/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.MaxFlow.EDCS

/-!
# Tests for `CslibFrontier.Algorithms.Lean.MaxFlow.EDCS`

Concrete boundary witnesses exercising the combinatorial EDCS approximation and sparsity bounds,
the `3/2` extremal sharpness family, a non-EDCS failing instance, truncated Hopcroft–Karp, and
lazy epoch preservation.
-/

namespace CslibFrontierTests.Algorithms.Lean.MaxFlow.EDCS

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.EDCS

public section

/-- On the `k = 1` extremal `3 × 3` graph, `extremalSubgraph 1` is a `(3, 2)`-EDCS with maximum
matchings `M_G` (`|M_G| = 3`) and `M_H` (`|M_H| = 2`) witnessing the `3/2` tightness ratio,
satisfying the EDCS approximation inequality `2 * 2 * |M| ≤ (2 * 3 + 2) * |M_H|` for every
matching `M` of `extremalGraph 1`, and satisfying the König sparsity bound
`|E(H)| ≤ 3 * |M_G|`. -/
theorem extremal_one_witness :
    IsEDCS (extremalGraph 1) (extremalSubgraph 1) 3 2 ∧
    ∃ M_G M_H,
      IsMaxMatching (extremalGraph 1) M_G ∧ M_G.card = 3 ∧
      IsMaxMatching (extremalSubgraph 1) M_H ∧ M_H.card = 2 ∧
      (∀ M, IsMatching (extremalGraph 1) M → 2 * 2 * M.card ≤ (2 * 3 + 2) * M_H.card) ∧
      (edgeSet (extremalSubgraph 1)).card ≤ 3 * M_G.card := by
  obtain ⟨hEDCS, ⟨M_G, hMG, hcardG⟩, ⟨M_H, hMH, hcardH⟩⟩ := edcs_extremal_three_half_tight 1
  exact ⟨hEDCS, M_G, M_H, hMG, hcardG, hMH, hcardH,
    fun _ hM => edcs_matching_approx hEDCS (by decide : 2 ≤ 3) hMH hM,
    edcs_card_le hEDCS hMG⟩

/-- Failing EDCS witness: the empty subgraph of a single-edge `1 × 1` graph fails `IsEDCS` for
every upper threshold `beta` and every positive lower threshold `betaLo ≥ 1`. -/
theorem not_isEDCS_empty_subgraph {beta betaLo : ℕ} (hlo : 1 ≤ betaLo) :
    ¬ IsEDCS (fun _ : Fin 1 × Fin 1 => true) (fun _ : Fin 1 × Fin 1 => false) beta betaLo := by
  intro h
  have hbound := h.lower 0 0 rfl rfl
  have hdeg : degLeft (fun _ : Fin 1 × Fin 1 => false) 0 +
      degRight (fun _ : Fin 1 × Fin 1 => false) 0 = 0 := by decide
  omega

/-- Running `K = 2` phases of truncated Hopcroft–Karp on a `3 × 3` matching graph produces a
matching `M₀` satisfying `2 * |M'| ≤ 3 * |M₀|` for every matching `M'`, forcing `|M₀| ≥ 2`. -/
theorem truncated_hk_witness :
    let G : Fin 3 × Fin 3 → Bool := fun p => decide (p.1 = p.2)
    let adj : Fin 3 → List (Fin 3) := fun u => [u]
    let res := hkLoop G adj 2 0 (Vector.replicate 3 none)
    IsMatching G (mateMatching res.mate) ∧
      (∀ M' : Finset (Fin 3 × Fin 3), IsMatching G M' →
        2 * M'.card ≤ 3 * (mateMatching res.mate).card) ∧
      2 ≤ (mateMatching res.mate).card := by
  intro G adj res
  have hadj : BipAdjValid G adj := by
    intro u v
    simp [G, adj, eq_comm]
  obtain ⟨hM, hbound⟩ := truncated_hk_approx hadj 2
  let M3 : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  have hM3 : IsMatching G M3 := by decide
  have hcard3 : M3.card = 3 := by decide
  have hle : 2 * M3.card ≤ 3 * (mateMatching res.mate).card := hbound M3 hM3
  exact ⟨hM, hbound, by omega⟩

/-- Concrete lazy-epoch witness: starting from a tight `3/2`-approximate matching `M₀` of size `4`
on a `6`-edge matching graph `G₀` (`Fin 7 × Fin 7`), applying either `d = 1` edge insertion
(`G_ins`, inserting `(6, 6)`) or `d = 1` edge deletion (`G_del`, deleting `(3, 3)` so
`M₀ ∩ edgeSet G_del = M_del` has size `3`) with `epochR = 4` certifies both
`IsMatching G_curr (M₀ ∩ edgeSet G_curr)` and `6 * |M'| ≤ 14 * |M₀ ∩ edgeSet G_curr|`. -/
theorem epoch_approx_witness :
    let G₀ : Fin 7 × Fin 7 → Bool := fun ⟨u, v⟩ => decide (u = v ∧ u.val < 6)
    let M₀ : Finset (Fin 7 × Fin 7) := {(0, 0), (1, 1), (2, 2), (3, 3)}
    let G_ins : Fin 7 × Fin 7 → Bool := fun p => G₀ p || decide (p = (6, 6))
    let G_del : Fin 7 × Fin 7 → Bool := fun p => G₀ p && decide (p ≠ (3, 3))
    let M_del : Finset (Fin 7 × Fin 7) := {(0, 0), (1, 1), (2, 2)}
    M₀ ∩ edgeSet G_ins = M₀ ∧
      IsMatching G_ins (M₀ ∩ edgeSet G_ins) ∧
      (edgeSet G_ins \ edgeSet G₀).card = 1 ∧ (edgeSet G₀ \ edgeSet G_ins).card = 0 ∧
      (∀ M' : Finset (Fin 7 × Fin 7), IsMatching G_ins M' →
        2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M₀.card) ∧
    M₀ ∩ edgeSet G_del = M_del ∧
      IsMatching G_del (M₀ ∩ edgeSet G_del) ∧
      (edgeSet G_del \ edgeSet G₀).card = 0 ∧ (edgeSet G₀ \ edgeSet G_del).card = 1 ∧
      (∀ M' : Finset (Fin 7 × Fin 7), IsMatching G_del M' →
        2 * (4 - 1) * M'.card ≤ (4 * 3 + 2) * M_del.card) := by
  intro G₀ M₀ G_ins G_del M_del
  have hM0 : IsMatching G₀ M₀ := by decide
  have hM0_card : M₀.card = 4 := by decide
  have hG0_card : (edgeSet G₀).card = 6 := by decide
  have hIns_eq : M₀ ∩ edgeSet G_ins = M₀ := by decide
  have hDel_eq : M₀ ∩ edgeSet G_del = M_del := by decide
  have hIns_add : (edgeSet G_ins \ edgeSet G₀).card = 1 := by decide
  have hIns_del : (edgeSet G₀ \ edgeSet G_ins).card = 0 := by decide
  have hDel_add : (edgeSet G_del \ edgeSet G₀).card = 0 := by decide
  have hDel_del : (edgeSet G₀ \ edgeSet G_del).card = 1 := by decide
  have hEp0 : ∀ M'' : Finset (Fin 7 × Fin 7), IsMatching G₀ M'' → 2 * M''.card ≤ 3 * M₀.card := by
    intro M'' hM''
    have hsub : M'' ⊆ edgeSet G₀ := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM''.1 e he⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨hMins, hAins⟩ := epoch_approx_preserved (G₀ := G₀) (G_curr := G_ins) (M₀ := M₀)
    (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) hM0 (by omega) (by omega) (by omega) hEp0
  obtain ⟨hMdel, hAdel⟩ := epoch_approx_preserved (G₀ := G₀) (G_curr := G_del) (M₀ := M₀)
    (A := 2) (B := 3) (epochR := 4) (d := 1) (by decide) hM0 (by omega) (by omega) (by omega) hEp0
  exact ⟨hIns_eq, hMins, hIns_add, hIns_del, fun M' hM' => hIns_eq ▸ hAins M' hM',
    hDel_eq, hMdel, hDel_add, hDel_del, fun M' hM' => hDel_eq ▸ hAdel M' hM'⟩

/-- Concrete dynamic in-epoch `delete (0, 0)` + `insert (0, 0)` witness for
`epoch_approx_preserved_of_subset`: after lazily deleting `(0, 0)` from `M₀` and re-inserting
`(0, 0)` into the graph (`G_reins = G₀`), the lazily maintained matching `M_curr = M₀ \ {(0, 0)}`
is a strict subset of `M₀ ∩ edgeSet G_reins` (`M_curr ≠ M₀ ∩ edgeSet G_reins`), yet satisfies the
subset-inclusion invariant (`M_curr ⊆ M₀ ∩ edgeSet G_reins`, `|M₀| ≤ |M_curr| + 2`,
`|E(G_reins) \ E(G₀)| = 0 ≤ 2`) and certifies both `IsMatching G_reins M_curr` and the preserved
approximation inequality at `d = 2`, `epochR = 2`. -/
theorem epoch_approx_reinsert_witness :
    let G₀ : Fin 4 × Fin 4 → Bool := fun ⟨u, v⟩ => decide (u = v)
    let M₀ : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}
    let G_del : Fin 4 × Fin 4 → Bool := fun p => G₀ p && decide (p ≠ (0, 0))
    let G_reins : Fin 4 × Fin 4 → Bool := fun p => G_del p || decide (p = (0, 0))
    let M_curr : Finset (Fin 4 × Fin 4) := {(1, 1), (2, 2), (3, 3)}
    M_curr ⊆ M₀ ∩ edgeSet G_reins ∧
      M_curr ≠ M₀ ∩ edgeSet G_reins ∧
      IsMatching G_reins M_curr ∧
      (∀ M' : Finset (Fin 4 × Fin 4), IsMatching G_reins M' →
        1 * (2 - 1) * M'.card ≤ (2 * 1 + 1) * M_curr.card) := by
  intro G₀ M₀ G_del G_reins M_curr
  have hM0 : IsMatching G₀ M₀ := by decide
  have hsub : M_curr ⊆ M₀ ∩ edgeSet G_reins := by decide
  have hne : M_curr ≠ M₀ ∩ edgeSet G_reins := by decide
  have hM0_card : M₀.card = 4 := by decide
  have hMcurr_card : M_curr.card = 3 := by decide
  have hadd : (edgeSet G_reins \ edgeSet G₀).card = 0 := by decide
  have hEp0 : ∀ M'' : Finset (Fin 4 × Fin 4), IsMatching G₀ M'' → 1 * M''.card ≤ 1 * M₀.card := by
    intro M'' hM''
    have hle := hM''.card_le_card_left
    have hfin : Fintype.card (Fin 4) = 4 := by decide
    omega
  obtain ⟨hMcurr, hApprox⟩ := epoch_approx_preserved_of_subset
    (G₀ := G₀) (G_curr := G_reins) (M₀ := M₀) (M_curr := M_curr)
    (A := 1) (B := 1) (epochR := 2) (d := 2)
    (by decide) hM0 hsub (by omega) (by omega) (by omega) hEp0
  exact ⟨hsub, hne, hMcurr, hApprox⟩

/-- Hypothesis-tightness witness for `hM₀ : IsMatching G₀ M₀` in `epoch_approx_preserved` at
`d = 0`, `epochR = 2`:
1. Without vertex-disjointness (`M_bad ⊆ edgeSet G₁` sharing left vertex `0`), lazy pruning
   `M_bad ∩ edgeSet G₁` fails `IsMatching G₁`.
2. Without graph membership (`IsMatching (fun _ => true) M_off` vertex-disjoint of size `2` outside
   `edgeSet G₂`, where `G₂` has a single edge `(0, 0)`), every initial-epoch hypothesis holds yet
   `M_off ∩ edgeSet G₂ = ∅` violates the preserved approximation bound against `M' = {(0, 0)}`. -/
theorem not_epoch_approx_without_isMatching :
    let G₁ : Fin 2 × Fin 2 → Bool := fun ⟨u, _⟩ => decide (u = 0)
    let M_bad : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
    let G₂ : Fin 3 × Fin 3 → Bool := fun p => decide (p = (0, 0))
    let M_off : Finset (Fin 3 × Fin 3) := {(1, 1), (2, 2)}
    let M' : Finset (Fin 3 × Fin 3) := {(0, 0)}
    (M_bad ⊆ edgeSet G₁ ∧
       (∀ M'' : Finset (Fin 2 × Fin 2), IsMatching G₁ M'' → 1 * M''.card ≤ 1 * M_bad.card) ∧
       ¬ IsMatching G₁ (M_bad ∩ edgeSet G₁)) ∧
    (IsMatching (fun _ => true) M_off ∧
       (∀ M'' : Finset (Fin 3 × Fin 3), IsMatching G₂ M'' → 2 * M''.card ≤ 1 * M_off.card) ∧
       IsMatching G₂ M' ∧
       ¬ (2 * (2 - 1) * M'.card ≤ (2 * 1 + 2) * (M_off ∩ edgeSet G₂).card)) := by
  intro G₁ M_bad G₂ M_off M'
  refine ⟨⟨by decide, fun M'' hM'' => ?_, by decide⟩,
    ⟨by decide, fun M'' hM'' => ?_, by decide, by decide⟩⟩
  · have hle := hM''.card_le_card_left
    have hcard : M_bad.card = 2 := by decide
    have hfin : Fintype.card (Fin 2) = 2 := by decide
    omega
  · have hsub : M'' ⊆ edgeSet G₂ := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM''.1 e he⟩
    have hle := Finset.card_le_card hsub
    have hG2 : (edgeSet G₂).card = 1 := by decide
    have hMoff : M_off.card = 2 := by decide
    omega

end

end CslibFrontierTests.Algorithms.Lean.MaxFlow.EDCS
