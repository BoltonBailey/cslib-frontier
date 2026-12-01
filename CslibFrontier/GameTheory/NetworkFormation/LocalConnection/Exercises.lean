/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Path instability, non-star equilibria, and large-`α` trees in local connection games

Complements `CslibFrontier.GameTheory.NetworkFormation.LocalConnection` and
`CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Bounds` with the remaining unilateral
exercises of [TardosWexler2007], Section 19.2 (Exercises 19.4, 19.6, and 19.7, p. 513):

* **Long paths are never unilateral equilibria (Exercise 19.4, p. 513):** for every `n ≥ 6` and
  every `α ≥ 0`, `SimpleGraph.pathGraph n` is not a stable network
  (`not_isStableNetwork_pathGraph`). For `α > 0`, whoever owns the middle edge `(2, 3)` profitably
  swaps it for `(2, 4)` (if owned by `2`) or `(1, 3)` (if owned by `3`), leaving the edge count
  unchanged while strictly decreasing total distance regardless of `α`. The threshold `n = 6` is
  sharp: `pathGraph 4` is stable for `α ≥ 2` and `pathGraph 5` is stable for `α ≥ 4`.
* **Non-star pure Nash equilibria for all `α ≥ 2` (Exercise 19.6, p. 513):** the internal-sponsored
  4-path `path4Profile` (`1` buys `{0, 2}`, `2` buys `{3}`) forms `pathGraph 4`, is not a star, and
  is a pure Nash equilibrium for every `α ≥ 2` (`isPureNash_path4Profile`,
  `exists_nonStar_isPureNash`).
* **Tree equilibria and constant PoA for `α > n²` (Exercise 19.7, p. 513):** when
  `α > (n - 1)(n - 2)` (in particular when `α > n²`), deleting any non-bridge edge saves `α` while
  increasing the owner's distance sum by at most `(n - 1)(n - 2)`, so every pure Nash equilibrium
  forms a tree (`IsPureNash.isTree_of_lt_alpha`, `IsPureNash.isTree_of_card_sq_lt`) and therefore
  satisfies `PoA ≤ 5` via `IsPureNash.socialECost_le_five_mul_of_isTree`
  (`IsPureNash.socialECost_le_five_mul_of_card_sq_lt`).

## Main definitions

* `Cslib.GameTheory.LocalConnection.path4Profile`: internal-sponsored strategy profile on `Fin 4`
  forming `SimpleGraph.pathGraph 4`.

## Main results

* `Cslib.GameTheory.LocalConnection.not_isStableNetwork_pathGraph` ([TardosWexler2007],
  Exercise 19.4, p. 513): for `n ≥ 6` and `α ≥ 0`, `pathGraph n` is not a stable network.
* `Cslib.GameTheory.LocalConnection.isPureNash_path4Profile`,
  `Cslib.GameTheory.LocalConnection.exists_nonStar_isPureNash` ([TardosWexler2007], Exercise 19.6,
  p. 513): for every `α ≥ 2`, there exists a pure Nash equilibrium whose formed graph is not a star.
* `Cslib.GameTheory.LocalConnection.IsPureNash.isTree_of_lt_alpha`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.isTree_of_card_sq_lt`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.socialECost_le_five_mul_of_card_sq_lt`
  ([TardosWexler2007], Exercise 19.7, p. 513): for `α > n²`, every pure Nash equilibrium is a tree
  and has social cost at most `5` times optimal.

## References

* [FabrikantLuthraManevaPapadimitriouShenker2003]
* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Exercise 19.4: Long paths are never stable -/

section PathInstability

/-- Exact distance in `pathGraph n`: `dist i j = (j - i) + (i - j)`. -/
private theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = ((j : ℕ) - i + (i - j)) := by
  have hconn : (pathGraph n).Reachable i j :=
    (connected_pathGraph.mpr (by have := i.isLt; omega)) i j
  have hed := edist_pathGraph i j
  rw [← hconn.coe_dist_eq_edist] at hed
  exact Nat.cast_injective hed

/-- Walk along consecutive vertices of `pathGraph n` inside a graph `H` that retains every path edge
between `a` and `b` (`a ≤ b`). -/
private theorem reachable_and_dist_le_of_path_segment {n : ℕ} {H : SimpleGraph (Fin n)}
    {a b : Fin n} (hab : a.val ≤ b.val)
    (hseg : ∀ k : ℕ, a.val ≤ k → (hk : k + 1 ≤ b.val) →
      H.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩) :
    H.Reachable a b ∧ H.dist a b ≤ b.val - a.val := by
  suffices ∀ d : ℕ, ∀ (hd : a.val + d ≤ b.val),
      H.Reachable a ⟨a.val + d, by omega⟩ ∧ H.dist a ⟨a.val + d, by omega⟩ ≤ d by
    have h := this (b.val - a.val) (by omega)
    have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
    rwa [heq] at h
  intro d
  induction d with
  | zero =>
    intro _
    have heq : (⟨a.val + 0, by omega⟩ : Fin n) = a := Fin.ext (by simp)
    rw [heq]
    exact ⟨Reachable.rfl, by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨hr, hdist⟩ := ih (by omega)
    have hadj : H.Adj ⟨a.val + d, by omega⟩ ⟨a.val + (d + 1), by omega⟩ :=
      hseg (a.val + d) (by omega) (by omega)
    refine ⟨hr.trans hadj.reachable, ?_⟩
    have htri := hr.dist_triangle_left ⟨a.val + (d + 1), by omega⟩
    have h1 : H.dist ⟨a.val + d, by omega⟩ ⟨a.val + (d + 1), by omega⟩ = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    omega

/-- Swapping an owned edge `(u, v)` to a non-owned target `w ≠ u` preserves player `u`'s edge count.
-/
private theorem card_swap_eq {V : Type*} [DecidableEq V] {s : Profile V} {u v w : V}
    (hv : v ∈ s u) (hw : w ∉ s u) (hwu : w ≠ u) :
    (LinkSet.ofFinset u (insert w ((s u).neighbors.erase v))).neighbors.card =
      (s u).neighbors.card := by
  have hwnot : w ∉ (s u).neighbors.erase v := fun h => hw (mem_of_mem_erase h)
  rw [LinkSet.neighbors_ofFinset, erase_insert_of_ne hwu,
    erase_eq_of_notMem (fun h => (s u).notMem_self (mem_of_mem_erase h)),
    card_insert_of_notMem hwnot, card_erase_add_one hv]

/-- Reversing vertex indices via `Fin.rev` induces a profile forming the reversed graph. -/
private def revProfile {n : ℕ} (s : Profile (Fin n)) : Profile (Fin n) :=
  fun u =>
    { neighbors := (s u.rev).neighbors.image Fin.rev
      notMem_self := fun h => by
        obtain ⟨w, hw, hweq⟩ := mem_image.mp h
        have : w = u.rev := Fin.rev_injective (by simpa [Fin.rev_rev] using hweq)
        exact (s u.rev).notMem_self (this ▸ hw) }

private theorem formedGraph_revProfile_adj {n : ℕ} (s : Profile (Fin n)) (u v : Fin n) :
    (formedGraph (revProfile s)).Adj u v ↔ (formedGraph s).Adj u.rev v.rev := by
  simp only [formedGraph_adj, revProfile, LinkSet.mem_iff, mem_image]
  constructor
  · rintro (⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩)
    · left; simpa [← hweq, Fin.rev_rev] using hw
    · right; simpa [← hweq, Fin.rev_rev] using hw
  · rintro (h | h)
    · left; exact ⟨v.rev, h, Fin.rev_rev v⟩
    · right; exact ⟨u.rev, h, Fin.rev_rev u⟩

private theorem formedGraph_revProfile_pathGraph {n : ℕ} {s : Profile (Fin n)}
    (hG : formedGraph s = pathGraph n) : formedGraph (revProfile s) = pathGraph n := by
  ext u v
  rw [formedGraph_revProfile_adj, hG, pathGraph_adj, pathGraph_adj]
  simp only [Fin.val_rev]
  have hu := u.isLt; have hv := v.isLt; omega

private theorem dist_iso_revProfile {n : ℕ} (s : Profile (Fin n)) (u v : Fin n) :
    (formedGraph (revProfile s)).edist u v = (formedGraph s).edist u.rev v.rev := by
  let iso : formedGraph (revProfile s) ≃g formedGraph s :=
    { toEquiv := Fin.revPerm
      map_rel_iff' := fun {a b} => (formedGraph_revProfile_adj s a b).symm }
  exact (iso.edist_eq u v).symm

private theorem isPureNash_revProfile {n : ℕ} {α : ℝ} {s : Profile (Fin n)} (hs : IsPureNash α s) :
    IsPureNash α (revProfile s) := by
  intro u a
  let a' : LinkSet (Fin n) u.rev :=
    { neighbors := a.neighbors.image Fin.rev
      notMem_self := fun h => by
        obtain ⟨w, hw, hweq⟩ := mem_image.mp h
        exact a.notMem_self (Fin.rev_injective hweq ▸ hw) }
  have hrev_upd : revProfile (Function.update s u.rev a') = Function.update (revProfile s) u a := by
    funext x
    ext y
    by_cases hxu : x = u
    · subst hxu
      simp only [revProfile, Function.update_self, a', mem_image]
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩; rwa [Fin.rev_rev]
      · intro hy; exact ⟨y.rev, ⟨y, hy, rfl⟩, Fin.rev_rev y⟩
    · have hxr : x.rev ≠ u.rev := fun h => hxu (Fin.rev_injective h)
      simp only [revProfile, Function.update_of_ne hxr, Function.update_of_ne hxu]
  have hcard_s : ((revProfile s u).neighbors.card) = (s u.rev).neighbors.card :=
    card_image_of_injective _ Fin.rev_injective
  have hcard_a : a.neighbors.card = a'.neighbors.card :=
    (card_image_of_injective _ Fin.rev_injective).symm
  have hecost_s : playerECost α (revProfile s) u = playerECost α s u.rev := by
    rw [playerECost_def, playerECost_def, hcard_s]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun v _ => by
      simp only [Fin.revPerm_apply, dist_iso_revProfile, Fin.rev_rev]
  have hecost_a : playerECost α (Function.update (revProfile s) u a) u =
      playerECost α (Function.update s u.rev a') u.rev := by
    rw [← hrev_upd, playerECost_def, playerECost_def]
    have hcard_u : ((revProfile (Function.update s u.rev a') u).neighbors.card) =
        ((Function.update s u.rev a' u.rev).neighbors.card) :=
      card_image_of_injective _ Fin.rev_injective
    rw [hcard_u]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun v _ => by
      simp only [Fin.revPerm_apply, dist_iso_revProfile, Fin.rev_rev]
  rw [hecost_s, hecost_a]
  exact hs u.rev a'

/-- Core swap obstruction for Exercise 19.4: in a pure Nash equilibrium forming `pathGraph n` with
`α > 0`, vertex `k` cannot own the forward edge `(k, k + 1)` whenever `k + 3 < n`, because swapping
it for `(k, k + 2)` keeps the edge count fixed while strictly lowering total distance. -/
private theorem not_mem_forward_edge_pathGraph {n : ℕ} {α : ℝ} (hα_pos : 0 < α)
    {s : Profile (Fin n)} (hG : formedGraph s = pathGraph n) (hs : IsPureNash α s)
    {k : ℕ} (hk : k + 3 < n) (hown : (⟨k + 1, by omega⟩ : Fin n) ∈ s ⟨k, by omega⟩) : False := by
  let vk : Fin n := ⟨k, by omega⟩
  let vk1 : Fin n := ⟨k + 1, by omega⟩
  let vk2 : Fin n := ⟨k + 2, by omega⟩
  let vk3 : Fin n := ⟨k + 3, by omega⟩
  have hvk2_not : vk2 ∉ s vk := fun h => by
    have ha : (pathGraph n).Adj vk vk2 := hG ▸ formedGraph_adj.mpr (Or.inl h)
    rw [pathGraph_adj] at ha; dsimp only [vk, vk2] at ha; omega
  let a : LinkSet (Fin n) vk := LinkSet.ofFinset vk (insert vk2 ((s vk).neighbors.erase vk1))
  let s' : Profile (Fin n) := Function.update s vk a
  let H := formedGraph s'
  have hcard : (s' vk).neighbors.card = (s vk).neighbors.card := by
    simpa only [s', Function.update_self] using
      card_swap_eq hown hvk2_not (by simp [vk2, Fin.ext_iff])
  have hH_adj : H.Adj vk vk2 := by
    rw [formedGraph_adj]; left
    simp only [s', Function.update_self, a, LinkSet.mem_ofFinset, mem_insert, true_or,
      and_true, vk, vk2, ne_eq, Fin.mk.injEq]
    omega
  have hH_keep : ∀ j : ℕ, (hj : j + 1 < n) → j ≠ k → H.Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
    intro j hj hjk
    have hne1 : (⟨j, by omega⟩ : Fin n) ≠ vk := by simp [vk, Fin.ext_iff]; omega
    have hpa : (formedGraph s).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
      rw [hG, pathGraph_adj]; left; rfl
    rw [formedGraph_adj] at hpa ⊢
    rcases eq_or_ne (⟨j + 1, hj⟩ : Fin n) vk with hjp | hjp
    · rcases hpa with h1 | h2
      · left; simpa only [s', Function.update_of_ne hne1] using h1
      · right
        rw [hjp] at h2 ⊢
        simp only [s', Function.update_self, a, LinkSet.mem_ofFinset, mem_insert, mem_erase]
        refine ⟨hne1, Or.inr ⟨?_, h2⟩⟩
        have hjk1 : j + 1 = k := congrArg Fin.val hjp
        simp [vk1, Fin.ext_iff]; omega
    · simpa only [s', Function.update_of_ne hne1, Function.update_of_ne hjp] using hpa
  have hpoint : ∀ x : Fin n, H.Reachable vk x ∧
      H.dist vk x ≤ (pathGraph n).dist vk x +
        (if x = vk1 then 1 else 0) - (if k + 2 ≤ x.val then 1 else 0) := by
    intro x
    rw [dist_pathGraph]
    by_cases hxk : x.val ≤ k
    · obtain ⟨hr, hd⟩ := reachable_and_dist_le_of_path_segment (H := H) (a := x) (b := vk)
        hxk (fun j _ hj => hH_keep j (by omega) (by dsimp only [vk] at hj; omega))
      have hx_ne1 : x ≠ vk1 := fun h => by subst h; dsimp only [vk1] at hxk; omega
      refine ⟨hr.symm, ?_⟩
      rw [SimpleGraph.dist_comm] at hd
      simp only [hx_ne1, ↓reduceIte, show ¬ k + 2 ≤ x.val by omega, add_zero, Nat.sub_zero]
      dsimp only [vk] at hd ⊢; omega
    · by_cases hx1 : x = vk1
      · subst hx1
        have h21 : H.Adj vk2 vk1 := (hH_keep (k + 1) (by omega) (by omega)).symm
        refine ⟨hH_adj.reachable.trans h21.reachable, ?_⟩
        have hd : H.dist vk vk1 ≤ 2 := by
          simpa only [Walk.length_cons, Walk.length_nil] using
            H.dist_le (Walk.cons hH_adj (Walk.cons h21 Walk.nil))
        dsimp only [vk, vk1] at hd ⊢
        simp only [↓reduceIte, show ¬ (k + 2 ≤ k + 1) by omega, Nat.sub_zero]
        omega
      · have hx2 : k + 2 ≤ x.val := by
          have : x.val ≠ k + 1 := fun h => hx1 (Fin.ext h)
          omega
        obtain ⟨hr2, hd2⟩ := reachable_and_dist_le_of_path_segment (H := H) (a := vk2) (b := x)
          hx2 (fun j hj1 _ => hH_keep j (by omega) (by dsimp only [vk2] at hj1; omega))
        refine ⟨hH_adj.reachable.trans hr2, ?_⟩
        have htri := hH_adj.reachable.dist_triangle_left x
        have h1 : H.dist vk vk2 = 1 := dist_eq_one_iff_adj.mpr hH_adj
        simp only [hx1, ↓reduceIte, hx2, add_zero]
        dsimp only [vk, vk2] at hd2 htri h1 ⊢; omega
  have hle_cost := hs.playerCost_le hα_pos.le (fun x => (hpoint x).1)
  rw [playerCost_def, playerCost_def, hcard, hG] at hle_cost
  have hstrict : (∑ x : Fin n, H.dist vk x) < ∑ x : Fin n, (pathGraph n).dist vk x := by
    have hsum_le : (∑ x : Fin n, H.dist vk x) +
        (∑ x : Fin n, if k + 2 ≤ x.val then 1 else 0) ≤
        (∑ x : Fin n, (pathGraph n).dist vk x) + (∑ x : Fin n, if x = vk1 then 1 else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have hp := (hpoint x).2
      have hge1 : k + 2 ≤ x.val → 1 ≤ (pathGraph n).dist vk x := fun hx2 => by
        rw [dist_pathGraph]; dsimp only [vk]; omega
      split_ifs at hp ⊢ <;> omega
    have hsub_ge : 2 ≤ ∑ x : Fin n, if k + 2 ≤ x.val then (1 : ℕ) else 0 := by
      calc 2 = ∑ _x ∈ ({vk2, vk3} : Finset (Fin n)), (1 : ℕ) := by
            rw [sum_pair (by simp [vk2, vk3, Fin.ext_iff])]
        _ = ∑ x ∈ ({vk2, vk3} : Finset (Fin n)), if k + 2 ≤ x.val then 1 else 0 :=
            sum_congr rfl fun x hx => by
              rcases mem_insert.mp hx with rfl | hx3
              · simp [vk2]
              · rw [mem_singleton.mp hx3]; simp [vk3]
        _ ≤ ∑ x : Fin n, if k + 2 ≤ x.val then 1 else 0 :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hadd_eq : (∑ x : Fin n, if x = vk1 then (1 : ℕ) else 0) = 1 := by simp
    omega
  have hstrictR : (∑ x : Fin n, (H.dist vk x : ℝ)) <
      ∑ x : Fin n, ((pathGraph n).dist vk x : ℝ) := by exact_mod_cast hstrict
  dsimp only [H] at hstrictR
  linarith

/-- **Long paths are never unilateral pure Nash equilibria** ([TardosWexler2007], Exercise 19.4,
p. 513): for every `n ≥ 6` and every `α ≥ 0`, `SimpleGraph.pathGraph n` cannot be formed by a pure
Nash equilibrium of the local connection game. -/
theorem not_isStableNetwork_pathGraph {n : ℕ} (hn : 6 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    ¬ IsStableNetwork α (pathGraph n) := by
  rintro ⟨s, hG, hs⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have htop : pathGraph n = ⊤ := hG ▸ hs.formedGraph_eq_top_of_lt_one le_rfl zero_lt_one
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [htop]; simp [Fin.ext_iff]
    rw [pathGraph_adj] at hadj
    simp at hadj
  · have hadj23 : (formedGraph s).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      rw [hG, pathGraph_adj]; left; rfl
    rcases formedGraph_adj.mp hadj23 with hv3 | hv2
    · exact not_mem_forward_edge_pathGraph hα_pos hG hs (k := 2) (by omega) hv3
    · have hown_rev : (⟨(n - 4) + 1, by omega⟩ : Fin n) ∈ revProfile s ⟨n - 4, by omega⟩ := by
        simp only [revProfile, LinkSet.mem_iff, mem_image]
        have hrev3 : (⟨n - 4, by omega⟩ : Fin n).rev = ⟨3, by omega⟩ := Fin.ext (by simp; omega)
        refine ⟨⟨2, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        rw [hrev3]
        exact hv2
      exact not_mem_forward_edge_pathGraph hα_pos (formedGraph_revProfile_pathGraph hG)
        (isPureNash_revProfile hs) (k := n - 4) (by omega) hown_rev

end PathInstability

/-! ### Exercise 19.6: Non-star pure Nash equilibrium for all `α ≥ 2` -/

section NonStarEquilibrium

/-- Internal-sponsored strategy profile on `Fin 4` forming the 4-vertex path `0 — 1 — 2 — 3`:
player `1` buys `{0, 2}`, player `2` buys `{3}`, and the leaves `0, 3` buy nothing. -/
def path4Profile : Profile (Fin 4)
  | 0 => ∅
  | 1 => LinkSet.ofFinset 1 {0, 2}
  | 2 => LinkSet.ofFinset 2 {3}
  | 3 => ∅

@[simp]
theorem formedGraph_path4Profile : formedGraph path4Profile = pathGraph 4 := by
  ext u v
  rw [formedGraph_adj, pathGraph_adj]
  fin_cases u <;> fin_cases v <;> simp [path4Profile]

/-- `pathGraph 4` is not a star graph `starGraph r` for any center `r : Fin 4`. -/
theorem pathGraph_four_ne_starGraph (r : Fin 4) : pathGraph 4 ≠ starGraph r := by
  intro h
  fin_cases r
  · have ha : (pathGraph 4).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
    rw [h, starGraph_adj] at ha; exact absurd ha (by decide)
  · have ha : (pathGraph 4).Adj 2 3 := by rw [pathGraph_adj]; left; rfl
    rw [h, starGraph_adj] at ha; exact absurd ha (by decide)
  · have ha : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
    rw [h, starGraph_adj] at ha; exact absurd ha (by decide)
  · have ha : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
    rw [h, starGraph_adj] at ha; exact absurd ha (by decide)

private theorem sum_dist_ge_three_fin4 {H : SimpleGraph (Fin 4)} {u : Fin 4}
    (hr : ∀ v : Fin 4, H.Reachable u v) :
    (3 : ℝ) ≤ ∑ v : Fin 4, (H.dist u v : ℝ) := by
  rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, Nat.cast_zero, add_zero]
  have hcard : (univ.erase u).card = 3 := by fin_cases u <;> decide
  calc (3 : ℝ) = ∑ _v ∈ univ.erase u, (1 : ℝ) := by
        rw [sum_const, hcard, nsmul_eq_mul, mul_one]; norm_num
    _ ≤ ∑ v ∈ univ.erase u, (H.dist u v : ℝ) := sum_le_sum fun v hv => by
        exact_mod_cast (hr v).pos_dist_of_ne (ne_of_mem_erase hv).symm

private theorem sum_dist_ge_four_of_nonadj_fin4 {H : SimpleGraph (Fin 4)} {u w : Fin 4}
    (hr : ∀ v : Fin 4, H.Reachable u v) (huw : u ≠ w) (hnadj : ¬ H.Adj u w) :
    (4 : ℝ) ≤ ∑ v : Fin 4, (H.dist u v : ℝ) := by
  have hw_mem : w ∈ univ.erase u := mem_erase.mpr ⟨huw.symm, mem_univ w⟩
  have hcard2 : ((univ.erase u).erase w).card = 2 := by
    rw [card_erase_of_mem hw_mem]; fin_cases u <;> decide
  have hw2 : (2 : ℝ) ≤ (H.dist u w : ℝ) := by
    exact_mod_cast (hr w).one_lt_dist_of_ne_of_not_adj huw hnadj
  have hrest : (2 : ℝ) ≤ ∑ v ∈ (univ.erase u).erase w, (H.dist u v : ℝ) :=
    calc (2 : ℝ) = ∑ _v ∈ (univ.erase u).erase w, (1 : ℝ) := by
          rw [sum_const, hcard2, nsmul_eq_mul, mul_one]; norm_num
      _ ≤ _ := sum_le_sum fun v hv => by
          exact_mod_cast (hr v).pos_dist_of_ne (ne_of_mem_erase (mem_erase.mp hv).2).symm
  rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, Nat.cast_zero, add_zero,
    ← sum_erase_add _ _ hw_mem]
  linarith

private theorem exists_nonadj_of_deg_le_two_fin4 {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
    {u : Fin 4} (hdeg : (H.neighborFinset u).card ≤ 2) :
    ∃ w : Fin 4, u ≠ w ∧ ¬ H.Adj u w := by
  have hlt : (H.neighborFinset u).card < (univ.erase u).card := by
    have : (univ.erase u).card = 3 := by fin_cases u <;> decide
    omega
  obtain ⟨w, hw_erase, hw_not⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨w, (ne_of_mem_erase hw_erase).symm, by rwa [mem_neighborFinset] at hw_not⟩

private theorem path4_playerECost_le {α : ℝ} (hα₀ : 0 ≤ α) (u : Fin 4) (a : LinkSet (Fin 4) u)
    (h : (∀ v : Fin 4, (formedGraph (Function.update path4Profile u a)).Reachable u v) →
      α * ((path4Profile u).neighbors.card : ℝ) + ∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ) ≤
        α * (a.neighbors.card : ℝ) +
          ∑ v : Fin 4, ((formedGraph (Function.update path4Profile u a)).dist u v : ℝ)) :
    playerECost α path4Profile u ≤ playerECost α (Function.update path4Profile u a) u := by
  have hconn : (formedGraph path4Profile).Connected := by
    rw [formedGraph_path4Profile]
    exact connected_pathGraph.mpr (by decide)
  let s' := Function.update path4Profile u a
  by_cases htop : playerECost α s' u = ⊤
  · rw [htop]; exact le_top
  · have hr' : ∀ v : Fin 4, (formedGraph s').Reachable u v := playerECost_ne_top_iff.mp htop
    rw [playerECost_eq_ofReal_of_connected hα₀ hconn u,
      playerECost_eq_ofReal_of_forall_reachable hα₀ hr',
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα₀ s' u),
      playerCost_def, playerCost_def, formedGraph_path4Profile]
    simpa only [s', Function.update_self] using h hr'

private theorem path4_leaf_mem_of_reachable (u l : Fin 4) (hul : u ≠ l) (hl0 : path4Profile l = ∅)
    (hin : ∀ w : Fin 4, w ≠ u → l ∉ path4Profile w) (a : LinkSet (Fin 4) u)
    (hr : (formedGraph (Function.update path4Profile u a)).Reachable u l) :
    l ∈ a.neighbors := by
  obtain ⟨q⟩ := hr.symm
  cases q with
  | nil => exact absurd rfl hul
  | @cons _ w _ hadj _ =>
    rw [formedGraph_adj] at hadj
    rcases hadj with hlw | hwl
    · simp only [Function.update_of_ne hul.symm, hl0, LinkSet.notMem_empty] at hlw
    · by_cases hwu : w = u
      · subst hwu
        simpa only [Function.update_self, LinkSet.mem_iff] using hwl
      · simp only [Function.update_of_ne hwu] at hwl
        exact False.elim (hin w hwu hwl)

private theorem path4_leaf_equilibrium {α : ℝ} (hα : 2 ≤ α) (u nb : Fin 4)
    (h0 : path4Profile u = ∅) (hcur : (∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ)) = 6)
    (hin : ∀ v : Fin 4, v ≠ u → u ∈ path4Profile v → v = nb) (a : LinkSet (Fin 4) u) :
    playerECost α path4Profile u ≤ playerECost α (Function.update path4Profile u a) u := by
  refine path4_playerECost_le (by linarith) u a fun hr' => ?_
  let s' := Function.update path4Profile u a
  rw [hcur, h0]
  simp only [LinkSet.neighbors_empty, card_empty, Nat.cast_zero, mul_zero, zero_add]
  rcases Nat.lt_trichotomy a.neighbors.card 1 with hlt1 | h1 | h2
  · have ha : a = ∅ := LinkSet.ext (card_eq_zero.mp (by omega))
    have heq : s' = path4Profile := by
      funext x; by_cases hxu : x = u
      · subst hxu; simp [s', ha, h0]
      · simp [s', hxu]
    have hG' : formedGraph (Function.update path4Profile u a) = pathGraph 4 := by
      rw [show Function.update path4Profile u a = s' from rfl, heq, formedGraph_path4Profile]
    rw [hG', hcur, show a.neighbors.card = 0 by omega, Nat.cast_zero, mul_zero, zero_add]
  · have hdeg : ((formedGraph s').neighborFinset u).card ≤ 2 := by
      have hsub : (formedGraph s').neighborFinset u ⊆ insert nb a.neighbors := by
        intro v hv
        rw [mem_neighborFinset, formedGraph_adj] at hv
        rcases hv with hva | huv
        · simp only [s', Function.update_self, LinkSet.mem_iff] at hva
          exact mem_insert_of_mem hva
        · have hvu : v ≠ u := (LinkSet.ne_of_mem huv).symm
          simp only [s', Function.update_of_ne hvu] at huv
          exact mem_insert.mpr (Or.inl (hin v hvu huv))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    obtain ⟨w, hne, hnadj⟩ := exists_nonadj_of_deg_le_two_fin4 hdeg
    have h4 := sum_dist_ge_four_of_nonadj_fin4 hr' hne hnadj
    rw [h1, Nat.cast_one, mul_one]
    linarith
  · have ha2 : (2 : ℝ) ≤ (a.neighbors.card : ℝ) := by exact_mod_cast h2
    have h3 := sum_dist_ge_three_fin4 hr'
    nlinarith

private theorem path4_inner_equilibrium {α : ℝ} (hα : 2 ≤ α) (u l : Fin 4) (hul : u ≠ l)
    (hl0 : path4Profile l = ∅) (hin : ∀ w : Fin 4, w ≠ u → l ∉ path4Profile w)
    (hcur : (∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ)) = 4) (a : LinkSet (Fin 4) u)
    (hstep : (∀ v : Fin 4, (formedGraph (Function.update path4Profile u a)).Reachable u v) →
      l ∈ a.neighbors →
      (path4Profile u).neighbors.card ≤ a.neighbors.card ∧
        ((path4Profile u).neighbors.card = a.neighbors.card →
          (4 : ℝ) ≤ ∑ v : Fin 4,
            ((formedGraph (Function.update path4Profile u a)).dist u v : ℝ))) :
    playerECost α path4Profile u ≤ playerECost α (Function.update path4Profile u a) u := by
  refine path4_playerECost_le (by linarith) u a fun hr' => ?_
  have hl_mem : l ∈ a.neighbors := path4_leaf_mem_of_reachable u l hul hl0 hin a (hr' l)
  obtain ⟨hge, heq_dist⟩ := hstep hr' hl_mem
  rw [hcur]
  rcases eq_or_lt_of_le hge with heq | hlt
  · have h4 := heq_dist heq
    rw [heq]
    linarith
  · have hcard : ((path4Profile u).neighbors.card : ℝ) + 1 ≤ (a.neighbors.card : ℝ) := by
      exact_mod_cast hlt
    have h3d := sum_dist_ge_three_fin4 hr'
    nlinarith

private theorem path4_dist_sum (u : Fin 4) :
    (∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ)) = if u = 0 ∨ u = 3 then 6 else 4 := by
  fin_cases u <;> (rw [Fin.sum_univ_four]; simp only [dist_pathGraph]; norm_num)

/-- **`path4Profile` is a pure Nash equilibrium for all `α ≥ 2`** ([TardosWexler2007],
Exercise 19.6, p. 513). -/
theorem isPureNash_path4Profile {α : ℝ} (hα : 2 ≤ α) : IsPureNash α path4Profile := by
  intro u
  match u with
  | 0 =>
    exact path4_leaf_equilibrium hα 0 1 rfl (by simpa using path4_dist_sum 0)
      (fun v _ hv => by fin_cases v <;> simp [path4Profile] at hv ⊢)
  | 1 =>
    -- Player `1`: owns `{0, 2}`, current cost `2α + 4`.
    intro a
    refine path4_inner_equilibrium hα 1 0 (by decide) rfl
      (fun w hw => by fin_cases w <;> simp [path4Profile] at hw ⊢)
      (by simpa using path4_dist_sum 1) a fun hr' h0_mem => ?_
    let s' := Function.update path4Profile 1 a
    have h23_mem : (2 : Fin 4) ∈ a.neighbors ∨ (3 : Fin 4) ∈ a.neighbors := by
      by_contra hnot
      push Not at hnot
      obtain ⟨q⟩ := hr' 2
      obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart ({0, 1} : Set (Fin 4))
        (by simp) (by simp)
      have hda := d.adj
      rw [formedGraph_adj] at hda
      rcases hd1 with h10 | h11
      · rcases d with ⟨⟨x, y⟩, _⟩
        dsimp only at h10 hd2 hda
        subst h10
        fin_cases y <;> simp [path4Profile] at hd2 hda
      · rcases d with ⟨⟨x, y⟩, _⟩
        dsimp only at h11 hd2 hda
        subst h11
        fin_cases y <;> simp [path4Profile, hnot.1, hnot.2] at hd2 hda
    have hcard1 : (path4Profile 1).neighbors.card = 2 := by simp [path4Profile]
    rw [hcard1]
    refine ⟨?_, fun h2 => ?_⟩
    · rcases h23_mem with h2 | h3
      · calc 2 = ({0, 2} : Finset (Fin 4)).card := by decide
          _ ≤ a.neighbors.card := card_le_card (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
      · calc 2 = ({0, 3} : Finset (Fin 4)).card := by decide
          _ ≤ a.neighbors.card := card_le_card (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
    · have hdeg : ((formedGraph s').neighborFinset 1).card ≤ 2 := by
        have hsub : (formedGraph s').neighborFinset 1 ⊆ a.neighbors := by
          intro v hv
          rw [mem_neighborFinset, formedGraph_adj] at hv
          rcases hv with hva | huv
          · simpa only [s', Function.update_self, LinkSet.mem_iff] using hva
          · have hv1 : v ≠ 1 := by intro h; subst h; exact (s' 1).notMem_self huv
            simp only [s', Function.update_of_ne hv1] at huv
            fin_cases v <;> simp [path4Profile] at huv
        exact (card_le_card hsub).trans (by omega)
      obtain ⟨w, hne, hnadj⟩ := exists_nonadj_of_deg_le_two_fin4 hdeg
      exact sum_dist_ge_four_of_nonadj_fin4 hr' hne hnadj
  | 2 =>
    -- Player `2`: owns `{3}`, current cost `α + 4`.
    intro a
    refine path4_inner_equilibrium hα 2 3 (by decide) rfl
      (fun w hw => by fin_cases w <;> simp [path4Profile] at hw ⊢)
      (by simpa using path4_dist_sum 2) a fun _ h3_mem => ?_
    have hcard2 : (path4Profile 2).neighbors.card = 1 := by simp [path4Profile]
    rw [hcard2]
    refine ⟨card_pos.mpr ⟨3, h3_mem⟩, fun h1 => ?_⟩
    have ha_eq : a.neighbors = {3} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr h3_mem) (by simp [← h1])).symm
    have ha : a = path4Profile 2 := LinkSet.ext (by simp [ha_eq, path4Profile])
    have heq : Function.update path4Profile 2 a = path4Profile := by
      funext x; fin_cases x <;> simp [ha, path4Profile]
    rw [heq, formedGraph_path4Profile]
    simpa using (path4_dist_sum 2).ge
  | 3 =>
    exact path4_leaf_equilibrium hα 3 2 rfl (by simpa using path4_dist_sum 3)
      (fun v _ hv => by fin_cases v <;> simp [path4Profile] at hv ⊢)

/-- **Non-star pure Nash equilibrium for all `α ≥ 2`** ([TardosWexler2007], Exercise 19.6, p. 513):
for every `α ≥ 2`, there exists a pure Nash equilibrium on `Fin 4` whose formed network is not a
star. -/
theorem exists_nonStar_isPureNash {α : ℝ} (hα : 2 ≤ α) :
    ∃ s : Profile (Fin 4), IsPureNash α s ∧ ∀ r : Fin 4, formedGraph s ≠ starGraph r :=
  ⟨path4Profile, isPureNash_path4Profile hα, fun r => by
    rw [formedGraph_path4Profile]; exact pathGraph_four_ne_starGraph r⟩

end NonStarEquilibrium

/-! ### Exercise 19.7: Large-`α` Nash equilibria are trees with constant PoA -/

section LargeAlphaTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- In any finite connected graph on `V`, distances are at most `|V| - 1`. -/
private theorem dist_le_card_sub_one {G : SimpleGraph V} (hc : G.Connected) (u w : V) :
    G.dist u w ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp_path, hp_len⟩ := hc.exists_path_of_dist u w
  have hlen : p.support.length ≤ Fintype.card V :=
    (List.Nodup.length_le_card hp_path.support_nodup).trans (by simp)
  have hsup := p.length_support
  omega

/-- **Sharp large-`α` tree characterization** ([TardosWexler2007], Exercise 19.7, p. 513): if
`α > (n - 1)(n - 2)` on a nonempty `n`-vertex set, every pure Nash equilibrium forms a tree. -/
theorem IsPureNash.isTree_of_lt_alpha [Nonempty V] {α : ℝ} {s : Profile V} (hs : IsPureNash α s)
    (hα : ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) < α) :
    (formedGraph s).IsTree := by
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  have hc : (formedGraph s).Connected := hs.connected
  refine ⟨hc, ?_⟩
  by_contra hnot_acyc
  rw [SimpleGraph.IsAcyclic] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨u₀, p, hp⟩ := hnot_acyc
  have hne_edges : p.edges ≠ [] := fun h => by
    have := hp.three_le_length
    have := p.length_edges
    rw [h] at this; simp at this; omega
  obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil p.edges hne_edges
  have he_edge : e ∈ (formedGraph s).edgeSet := p.edges_subset_edgeSet he_mem
  have hnot_br : ¬ (formedGraph s).IsBridge e := fun hbr =>
    (isBridge_iff_forall_cycle_notMem he_edge).mp hbr p hp he_mem
  induction e using Sym2.ind with
  | h a b =>
    have hab_adj : (formedGraph s).Adj a b := (mem_edgeSet _).mp he_edge
    have howner : ∃ u v : V, v ∈ s u ∧ ¬ (formedGraph s).IsBridge s(u, v) :=
      (formedGraph_adj.mp hab_adj).elim
        (fun h => ⟨a, b, h, hnot_br⟩)
        (fun h => ⟨b, a, h, by rwa [Sym2.eq_swap]⟩)
    obtain ⟨u, v, hv, hnb⟩ := howner
    have hnd : NoDoubleEdges s := hs.noDoubleEdges hα_pos
    let s' := Function.update s u ((s u).erase v)
    have hG' : formedGraph s' = (formedGraph s).deleteEdges {s(u, v)} :=
      formedGraph_update_erase_eq_deleteEdges hnd hv
    have hc' : (formedGraph s').Connected :=
      hG' ▸ hc.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hcard_ge2 : 2 ≤ Fintype.card V := by
      have : Nontrivial V := ⟨⟨u, v, (LinkSet.ne_of_mem hv).symm⟩⟩
      exact Fintype.one_lt_card
    have hdist_diff : (∑ w : V, ((formedGraph s').dist u w : ℝ)) -
        (∑ w : V, ((formedGraph s).dist u w : ℝ)) ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
      rw [← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self,
        SimpleGraph.dist_self, sub_self, add_zero]
      calc ∑ w ∈ univ.erase u, (((formedGraph s').dist u w : ℝ) - ((formedGraph s).dist u w : ℝ))
          ≤ ∑ _w ∈ univ.erase u, ((Fintype.card V - 2 : ℕ) : ℝ) := sum_le_sum fun w hw => by
            have hwu : u ≠ w := (ne_of_mem_erase hw).symm
            have h1 : 1 ≤ (formedGraph s).dist u w := hc.pos_dist_of_ne hwu
            have h2 : (formedGraph s').dist u w ≤ Fintype.card V - 1 :=
              dist_le_card_sub_one hc' u w
            have hnat :
                (formedGraph s').dist u w ≤ (formedGraph s).dist u w + (Fintype.card V - 2) := by
              omega
            have hcast : ((formedGraph s').dist u w : ℝ) ≤
                ((formedGraph s).dist u w : ℝ) + ((Fintype.card V - 2 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith
        _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
            rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul]
    have hcard_er : ((s' u).neighbors.card : ℝ) = ((s u).neighbors.card : ℝ) - 1 := by
      simp only [s', Function.update_self, LinkSet.neighbors_erase, card_erase_of_mem hv]
      rw [Nat.cast_sub (card_pos.mpr ⟨v, hv⟩), Nat.cast_one]
    have hle := hs.playerCost_le hα_pos.le (hc' u)
    rw [playerCost_def, playerCost_def, hcard_er] at hle
    linarith

/-- **Exercise 19.7 (tree structure)** ([TardosWexler2007], p. 513): when `α > n²` on a nonempty
`n`-vertex set, every pure Nash equilibrium of the local connection game forms a tree. -/
theorem IsPureNash.isTree_of_card_sq_lt [Nonempty V] {α : ℝ} {s : Profile V} (hs : IsPureNash α s)
    (hα : (Fintype.card V : ℝ) ^ 2 < α) :
    (formedGraph s).IsTree := by
  refine hs.isTree_of_lt_alpha (lt_of_le_of_lt ?_ hα)
  have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  have h2 : ((Fintype.card V - 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 2
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V - 1),
    Nat.cast_nonneg (α := ℝ) (Fintype.card V - 2)]

/-- **Exercise 19.7 (constant Price of Anarchy)** ([TardosWexler2007], p. 513;
[FabrikantLuthraManevaPapadimitriouShenker2003], Theorem 2): when `α > n²`, every pure Nash
equilibrium of the local connection game has social cost at most `5` times optimal. -/
theorem IsPureNash.socialECost_le_five_mul_of_card_sq_lt [Nonempty V] {α : ℝ} {s : Profile V}
    (hs : IsPureNash α s) (hα : (Fintype.card V : ℝ) ^ 2 < α) (s' : Profile V) :
    socialECost α s ≤ 5 * socialECost α s' :=
  hs.socialECost_le_five_mul_of_isTree (le_of_lt (lt_of_le_of_lt (sq_nonneg _) hα))
    (hs.isTree_of_card_sq_lt hα) s'

end LargeAlphaTrees

end Cslib.GameTheory.LocalConnection
