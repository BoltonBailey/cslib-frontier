/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.State

/-!
# Zero-Weight Inner-Blossom Expansion

This module implements zero-weight inner-blossom expansion (`expandStep`) for Edmonds' weighted
blossom algorithm on complete graphs `Fin n` ([Edmonds1965]; [KorteVygen2018], Chapter 11),
proving preservation of `PhaseState.Valid δ` and `exposedCount` together with strict decrease of
`PhaseState.potential`.

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.PhaseState.expandStep`: unwrap a zero-weight `inner` blossom
  into an alternating path of sub-blossoms plus matched `free` off-path sub-blossoms.

## Main results

* `PhaseState.exposedCount_expandStep`: expansion preserves `exposedCount`.
* `PhaseState.potential_expandStep_lt`: expansion strictly decreases `potential`.
* `PhaseState.valid_expandStep`: expansion preserves `Valid δ`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

namespace PhaseState

/-! ### Blossom expansion (`expandStep`) -/

/-- Build the alternating sub-blossom path along an odd-length slice of cycle slots, stepping
between consecutive odd/even slots via `stepEdge`. -/
private def expandWalk
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    (u v : Fin n) : List (BlossomSlot (Blossom n) n) → List (ForestEntry n)
  | [] => []
  | [s₀] => [⟨s₀.sub, .inner, some (u, v)⟩]
  | [s₁, s₀] => [⟨s₁.sub, .inner, some (u, v)⟩, ⟨s₀.sub, .inner, some (u, v)⟩]
  | s₀ :: s₁ :: s₂ :: rest =>
      let e := stepEdge s₁ s₂
      ⟨s₀.sub, .inner, some (u, v)⟩ ::
      ⟨s₁.sub, .outer, some (s₀.sub.base, s₁.sub.base)⟩ ::
      expandWalk stepEdge e.1 e.2 (s₂ :: rest)

private def expandOnPath (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) (u v : Fin n) (j : ℕ) : List (ForestEntry n) :=
  let ring := head :: tail
  if j % 2 = 0 then
    expandWalk (fun _ s₂ => (s₂.edge.nextEntry, s₂.edge.exitVert)) u v (ring.take (j + 1)).reverse
  else
    expandWalk (fun s₁ _ => (s₁.edge.exitVert, s₁.edge.nextEntry)) u v (ring.drop j ++ [head])

private def expandOffPath (tail : List (BlossomSlot (Blossom n) n)) (j : ℕ) :
    List (ForestEntry n) :=
  if j % 2 = 0 then (tail.drop j).map fun s => ⟨s.sub, .free, none⟩
  else (tail.take (j - 1)).map fun s => ⟨s.sub, .free, none⟩

/-- Expand a zero-weight `inner` blossom at `st.entries[idx]` (`Blossom.node 0 head tail` entered
by parent edge `(u, v)`): replaces `st.entries[idx]` in-place by the odd-length alternating
sub-blossom path from the entry slot to `head`, moves the remaining cycle slots to `free`, and
adds `Blossom.oddSlotEdges tail` to `extMatch`. -/
def expandStep (st : PhaseState n) (idx : ℕ) : PhaseState n :=
  match st.entries[idx]? with
  | some ⟨.node 0 head tail, .inner, some (u, v)⟩ =>
      let j := (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts)
      { vertexPot := st.vertexPot
        entries := st.entries.take idx ++ expandOnPath head tail u v j ++
          st.entries.drop (idx + 1) ++ expandOffPath tail j
        extMatch := Blossom.oddSlotEdges tail ++ st.extMatch }
  | _ => st

/-! ### Alternating-walk and cycle-slice specifications -/

private theorem expandWalk_map_blossom
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    (u v : Fin n) (l : List (BlossomSlot (Blossom n) n)) :
    (expandWalk stepEdge u v l).map ForestEntry.blossom = l.map BlossomSlot.sub := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | s₀ :: s₁ :: s₂ :: rest =>
    simp only [expandWalk, List.map_cons]
    exact congrArg (s₀.sub :: s₁.sub :: ·)
      (expandWalk_map_blossom stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2 (s₂ :: rest))

private theorem expandWalk_length
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    (u v : Fin n) (l : List (BlossomSlot (Blossom n) n)) :
    (expandWalk stepEdge u v l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (expandWalk_map_blossom stepEdge u v l)

private theorem expandWalk_getElem_blossom
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    (u v : Fin n) (l : List (BlossomSlot (Blossom n) n)) {t : ℕ}
    (ht : t < (expandWalk stepEdge u v l).length) :
    (expandWalk stepEdge u v l)[t].blossom =
      (l[t]'(expandWalk_length stepEdge u v l ▸ ht)).sub := by
  have h := congrArg (fun xs => xs[t]?) (expandWalk_map_blossom stepEdge u v l)
  simp only [List.getElem?_map, List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem (expandWalk_length stepEdge u v l ▸ ht),
    Option.map_some, Option.some.injEq] at h
  exact h

private theorem oddSlotEdges_pairMatched_even :
    ∀ {l : List (BlossomSlot (Blossom n) n)}, Blossom.OddSlotsMatched l →
      ∀ (k : ℕ) (hk : 2 * k + 1 < l.length),
        PairMatched (Blossom.oddSlotEdges l) l[2 * k].sub.base l[2 * k + 1].sub.base
  | [], _, _, hk => by simp at hk
  | [_], h, _, _ => by cases h
  | s₁ :: s₂ :: rest, ⟨h1, h2, hrest⟩, 0, _ => by
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ,
      Blossom.oddSlotEdges, PairMatched, CycleEdge.toPair, h1, h2]
    exact Or.inl List.mem_cons_self
  | s₁ :: s₂ :: rest, ⟨_, _, hrest⟩, k + 1, hk => by
    have hk' : 2 * k + 1 < rest.length := by
      simp only [List.length_cons] at hk
      omega
    have ih := oddSlotEdges_pairMatched_even hrest k hk'
    have heq1 : (s₁ :: s₂ :: rest)[2 * (k + 1)]'(by omega) = rest[2 * k]'(by omega) := by
      simp [show 2 * (k + 1) = 2 * k + 2 by omega]
    have heq2 : (s₁ :: s₂ :: rest)[2 * (k + 1) + 1]'hk = rest[2 * k + 1]'hk' := by
      simp [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    rw [heq1, heq2]
    exact ih.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem expandWalk_getElem_spec
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    (u v : Fin n) (l : List (BlossomSlot (Blossom n) n)) (hodd : l.length % 2 = 1)
    {M : List (Fin n × Fin n)} {d : OddSetDual n} {δ : Fin n → Fin n → ℕ}
    (hmatch : ∀ (r : ℕ) (hr : 2 * r + 1 < l.length),
      PairMatched M l[2 * r].sub.base l[2 * r + 1].sub.base)
    (hstep : ∀ (r : ℕ) (hr : 2 * r + 2 < l.length),
      let e := stepEdge (l[2 * r + 1]'(by omega)) (l[2 * r + 2]'hr)
      e.1 ∈ (l[2 * r + 1]'(by omega)).sub.verts ∧
      e.2 ∈ (l[2 * r + 2]'hr).sub.verts ∧
      d.edgeDual e = 2 * (δ e.1 e.2 : ℤ)) :
    let res := expandWalk stepEdge u v l
    (∀ h : 0 < res.length, res[0].label = .inner ∧ res[0].parentEdge = some (u, v)) ∧
    (∀ (k : ℕ) (hk : k < res.length), k % 2 = 0 → res[k].label = .inner) ∧
    (∀ (k : ℕ) (hk : k < res.length), k % 2 = 1 →
      res[k].label = .outer ∧
      res[k].parentEdge = some ((res[k - 1]'(by omega)).blossom.base, res[k].blossom.base) ∧
      PairMatched M (res[k - 1]'(by omega)).blossom.base res[k].blossom.base) ∧
    (∀ (k : ℕ) (hk : k < res.length), 0 < k → k % 2 = 0 →
      ∃ p, res[k].parentEdge = some p ∧
        p.1 ∈ (res[k - 1]'(by omega)).blossom.verts ∧
        p.2 ∈ res[k].blossom.verts ∧
        d.edgeDual p = 2 * (δ p.1 p.2 : ℤ)) := by
  match l with
  | [] => simp at hodd
  | [s₀] =>
    refine ⟨fun _ => ⟨rfl, rfl⟩,
      fun k hk _ => by
        have hk0 : k = 0 := by
          simp only [expandWalk, List.length_singleton] at hk
          omega
        subst hk0
        rfl,
      fun k hk ho => by
        simp only [expandWalk, List.length_singleton] at hk
        omega,
      fun k hk hpos _ => by
        simp only [expandWalk, List.length_singleton] at hk
        omega⟩
  | [_, _] => simp at hodd
  | s₀ :: s₁ :: s₂ :: rest =>
    have hodd' : (s₂ :: rest).length % 2 = 1 := by
      simp only [List.length_cons] at hodd ⊢
      omega
    have hm' : ∀ (r : ℕ) (hr : 2 * r + 1 < (s₂ :: rest).length),
        PairMatched M (s₂ :: rest)[2 * r].sub.base (s₂ :: rest)[2 * r + 1].sub.base := by
      intro r hr
      simpa [show 2 * (r + 1) = 2 * r + 2 by omega,
        show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using
        hmatch (r + 1) (by simp only [List.length_cons] at hr ⊢; omega)
    have hs' : ∀ (r : ℕ) (hr : 2 * r + 2 < (s₂ :: rest).length),
        let e := stepEdge ((s₂ :: rest)[2 * r + 1]'(by omega)) ((s₂ :: rest)[2 * r + 2]'hr)
        e.1 ∈ ((s₂ :: rest)[2 * r + 1]'(by omega)).sub.verts ∧
        e.2 ∈ ((s₂ :: rest)[2 * r + 2]'hr).sub.verts ∧
        d.edgeDual e = 2 * (δ e.1 e.2 : ℤ) := by
      intro r hr
      simpa [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega,
        show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using
        hstep (r + 1) (by simp only [List.length_cons] at hr ⊢; omega)
    obtain ⟨hih0, hiheven, hihodd, hihstep⟩ :=
      expandWalk_getElem_spec stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2 (s₂ :: rest)
        hodd' hm' hs'
    have hlen_sub : 0 < (expandWalk stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2
        (s₂ :: rest)).length := by
      rw [expandWalk_length]
      simp
    refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro k hk hev
      match k with
      | 0 => rfl
      | 1 => omega
      | k + 2 =>
        simp only [expandWalk, List.getElem_cons_succ]
        exact hiheven k (by simp only [expandWalk, List.length_cons] at hk; omega) (by omega)
    · intro k hk hodd_k
      match k with
      | 0 => omega
      | 1 => exact ⟨rfl, rfl, by simpa [expandWalk] using hmatch 0 (by simp)⟩
      | k + 2 =>
        simp only [expandWalk, List.getElem_cons_succ]
        have hk' : k < (expandWalk stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2
            (s₂ :: rest)).length := by
          simp only [expandWalk, List.length_cons] at hk
          omega
        have hk_sub : k + 2 - 1 = (k - 1) + 2 := by omega
        simpa only [hk_sub, List.getElem_cons_succ] using hihodd k hk' (by omega)
    · intro k hk hpos hev
      match k with
      | 0 => omega
      | 1 => omega
      | 2 =>
        have h0 := hih0 hlen_sub
        have hs0 := hstep 0 (by simp)
        simp only [expandWalk, List.getElem_cons_succ, List.getElem_cons_zero]
        have hbm : (expandWalk stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2
            (s₂ :: rest))[0].blossom = s₂.sub :=
          expandWalk_getElem_blossom stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2
            (s₂ :: rest) hlen_sub
        exact ⟨stepEdge s₁ s₂, h0.2, hs0.1, hbm ▸ hs0.2.1, hs0.2.2⟩
      | k + 3 =>
        have hk' : k + 1 < (expandWalk stepEdge (stepEdge s₁ s₂).1 (stepEdge s₁ s₂).2
            (s₂ :: rest)).length := by
          simp only [expandWalk, List.length_cons] at hk
          omega
        have hk_sub : k + 3 - 1 = k + 2 := by omega
        simp only [expandWalk, List.getElem_cons_succ]
        simpa only [hk_sub, List.getElem_cons_succ, Nat.add_sub_cancel] using
          hihstep (k + 1) hk' (by omega) (by omega)

private theorem pairMatched_in_even_slice {l : List (BlossomSlot (Blossom n) n)}
    (hmatch : Blossom.OddSlotsMatched l) {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hsub : a + b ≤ l.length) :
    ∀ s ∈ (l.drop a).take b, ∃ t ∈ (l.drop a).take b,
      PairMatched (Blossom.oddSlotEdges l) s.sub.base t.sub.base := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
  have hlen : ((l.drop a).take b).length = b := by
    simp only [List.length_take, List.length_drop]
    omega
  by_cases hkev : k % 2 = 0
  · have hk1 : k + 1 < ((l.drop a).take b).length := by omega
    refine ⟨((l.drop a).take b)[k + 1]'hk1, List.getElem_mem hk1, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    have hpm := oddSlotEdges_pairMatched_even hmatch ((a + k) / 2) (by omega)
    have he1 : l[2 * ((a + k) / 2)]'(by omega) = l[a + k]'(by omega) := by congr 1; omega
    have he2 : l[2 * ((a + k) / 2) + 1]'(by omega) = l[a + (k + 1)]'(by omega) := by congr 1; omega
    rwa [he1, he2] at hpm
  · have hk1 : k - 1 < ((l.drop a).take b).length := by omega
    refine ⟨((l.drop a).take b)[k - 1]'hk1, List.getElem_mem hk1, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    have hpm := (oddSlotEdges_pairMatched_even hmatch ((a + k - 1) / 2) (by omega)).symm
    have he1 : l[2 * ((a + k - 1) / 2)]'(by omega) = l[a + (k - 1)]'(by omega) := by congr 1; omega
    have he2 : l[2 * ((a + k - 1) / 2) + 1]'(by omega) = l[a + k]'(by omega) := by congr 1; omega
    rwa [he1, he2] at hpm

private theorem expand_slots_perm (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) (j : ℕ) :
    let ring := head :: tail
    ((if j % 2 = 0 then (ring.take (j + 1)).reverse else ring.drop j ++ [head]) ++
      (if j % 2 = 0 then tail.drop j else tail.take (j - 1))).Perm ring := by
  set ring := head :: tail
  dsimp only
  split_ifs with hj
  · have hsplit : ring.take (j + 1) ++ tail.drop j = ring := by
      have hdrop : ring.drop (j + 1) = tail.drop j := by simp [ring]
      rw [← hdrop, List.take_append_drop]
    exact ((List.reverse_perm _).append_right _).trans (List.Perm.of_eq hsplit)
  · have hdrop : ring.drop j = tail.drop (j - 1) := by
      have hj1 : j = (j - 1) + 1 := by omega
      rw [hj1]
      rfl
    have hsplit : tail.take (j - 1) ++ tail.drop (j - 1) = tail := List.take_append_drop _ _
    have hp1 : (tail.drop (j - 1) ++ ([head] ++ tail.take (j - 1))).Perm
        (([head] ++ tail.take (j - 1)) ++ tail.drop (j - 1)) := List.perm_append_comm
    rw [hdrop, List.append_assoc]
    simpa only [List.cons_append, List.nil_append, List.append_assoc, hsplit, ring] using hp1

/-- Unconditional blossom-list permutation for `expandOnPath ++ expandOffPath`. -/
private theorem expand_blossom_perm (head : BlossomSlot (Blossom n) n)
    (tail : List (BlossomSlot (Blossom n) n)) (u v : Fin n) (j : ℕ) :
    ((expandOnPath head tail u v j ++ expandOffPath tail j).map ForestEntry.blossom).Perm
      ((head :: tail).map BlossomSlot.sub) := by
  have hslots := expand_slots_perm head tail j
  dsimp only [expandOnPath, expandOffPath] at hslots ⊢
  split_ifs with hj
  · rw [List.map_append, expandWalk_map_blossom]
    simp only [List.map_map, Function.comp_def, ← List.map_append]
    simpa only [hj, ↓reduceIte] using hslots.map BlossomSlot.sub
  · rw [List.map_append, expandWalk_map_blossom]
    simp only [List.map_map, Function.comp_def, ← List.map_append]
    simpa only [hj, ↓reduceIte] using hslots.map BlossomSlot.sub

/-- Specification of the `(onPath, offPath)` entries produced by one branch of `expandStep`. -/
private structure ExpandBranchSpec (d : OddSetDual n) (δ : Fin n → Fin n → ℕ)
    (head : BlossomSlot (Blossom n) n) (tail : List (BlossomSlot (Blossom n) n))
    (u v : Fin n) (onPath offPath : List (ForestEntry n)) : Prop where
  onOdd : onPath.length % 2 = 1
  on0 : ∀ h : 0 < onPath.length, v ∈ onPath[0].blossom.verts ∧
    onPath[0].label = .inner ∧ onPath[0].parentEdge = some (u, v)
  onLast : ∀ _h : 0 < onPath.length, (onPath[onPath.length - 1]'(by omega)).blossom = head.sub
  onEven : ∀ (k : ℕ) (hk : k < onPath.length), k % 2 = 0 → onPath[k].label = .inner
  onOddStep : ∀ (k : ℕ) (hk : k < onPath.length), k % 2 = 1 →
    onPath[k].label = .outer ∧
    onPath[k].parentEdge =
      some ((onPath[k - 1]'(by omega)).blossom.base, onPath[k].blossom.base) ∧
    PairMatched (Blossom.oddSlotEdges tail)
      (onPath[k - 1]'(by omega)).blossom.base onPath[k].blossom.base
  onStep : ∀ (k : ℕ) (hk : k < onPath.length), 0 < k → k % 2 = 0 →
    ∃ p, onPath[k].parentEdge = some p ∧
      p.1 ∈ (onPath[k - 1]'(by omega)).blossom.verts ∧
      p.2 ∈ onPath[k].blossom.verts ∧
      d.edgeDual p = 2 * (δ p.1 p.2 : ℤ)
  offSpec : ∀ fe ∈ offPath, fe.label = .free ∧ fe.parentEdge = none ∧
    ∃ partner ∈ offPath, partner.label = .free ∧
      PairMatched (Blossom.oddSlotEdges tail) fe.blossom.base partner.blossom.base

/-- Shared specification builder for one expansion branch (`slots`, `offSlots`, `stepEdge`). -/
private theorem expand_branch_of_slots {d : OddSetDual n} {δ : Fin n → Fin n → ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (stepEdge : BlossomSlot (Blossom n) n → BlossomSlot (Blossom n) n → Fin n × Fin n)
    {u v : Fin n} (slots offSlots : List (BlossomSlot (Blossom n) n))
    (hodd : slots.length % 2 = 1)
    (hfirst : ∀ h : 0 < slots.length, v ∈ slots[0].sub.verts)
    (hlast : ∀ _h : 0 < slots.length, slots[slots.length - 1]'(by omega) = head)
    (hmatch : ∀ (r : ℕ) (hr : 2 * r + 1 < slots.length),
      PairMatched (Blossom.oddSlotEdges tail) slots[2 * r].sub.base slots[2 * r + 1].sub.base)
    (hstep : ∀ (r : ℕ) (hr : 2 * r + 2 < slots.length),
      let e := stepEdge (slots[2 * r + 1]'(by omega)) (slots[2 * r + 2]'hr)
      e.1 ∈ (slots[2 * r + 1]'(by omega)).sub.verts ∧
      e.2 ∈ (slots[2 * r + 2]'hr).sub.verts ∧
      d.edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (hoff : ∀ s ∈ offSlots, ∃ t ∈ offSlots,
      PairMatched (Blossom.oddSlotEdges tail) s.sub.base t.sub.base) :
    ExpandBranchSpec d δ head tail u v (expandWalk stepEdge u v slots)
      (offSlots.map fun s => ⟨s.sub, .free, none⟩) := by
  obtain ⟨h0, hev_l, hodd_l, hstep_l⟩ :=
    expandWalk_getElem_spec stepEdge u v slots hodd hmatch hstep
  have hlen : (expandWalk stepEdge u v slots).length = slots.length :=
    expandWalk_length stepEdge u v slots
  refine ⟨hlen.symm ▸ hodd, ?_, ?_, hev_l, hodd_l, hstep_l, ?_⟩
  · intro hpos
    rw [expandWalk_getElem_blossom stepEdge u v slots hpos]
    exact ⟨hfirst (hlen ▸ hpos), h0 hpos⟩
  · intro hpos
    rw [expandWalk_getElem_blossom stepEdge u v slots (by omega)]
    have hidx : (expandWalk stepEdge u v slots).length - 1 = slots.length - 1 := by omega
    exact congrArg BlossomSlot.sub (by simpa only [hidx] using hlast (hlen ▸ hpos))
  · intro fe hfe
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨t, ht, hpm⟩ := hoff s hs
    exact ⟨rfl, rfl, ⟨t.sub, .free, none⟩, List.mem_map_of_mem ht, rfl, hpm⟩

private theorem expand_branch_even {d : OddSetDual n} {δ : Fin n → Fin n → ℕ}
    (hsym : ∀ a b, δ a b = δ b a)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb : (Blossom.node 0 head tail).StructValid)
    (htight : ∀ e ∈ (Blossom.node 0 head tail).allEdges, d.edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    {u v : Fin n} {j : ℕ} (hj_lt : j < (head :: tail).length) (hj_ev : j % 2 = 0)
    (hv_j : v ∈ (head :: tail)[j].sub.verts) :
    ExpandBranchSpec d δ head tail u v
      (expandWalk (fun _ s₂ => (s₂.edge.nextEntry, s₂.edge.exitVert)) u v
        (((head :: tail).take (j + 1)).reverse))
      ((tail.drop j).map fun s => ⟨s.sub, .free, none⟩) := by
  obtain ⟨_, _, _, halign, hmatched⟩ := (Blossom.structValid_node_iff 0 head tail).mp hb
  have htail_ev : tail.length % 2 = 0 := Nat.even_iff.mp hmatched.even_length
  set ring := head :: tail
  set slots := (ring.take (j + 1)).reverse
  have hslots_len : slots.length = j + 1 := by
    simp only [slots, List.length_reverse, List.length_take]
    omega
  have hslots_get : ∀ (t : ℕ) (ht : t < slots.length), slots[t]'ht = ring[j - t]'(by omega) := by
    intro t ht
    simp only [slots, List.getElem_reverse, List.getElem_take, List.length_take]
    congr 1
    omega
  refine expand_branch_of_slots (fun _ s₂ => (s₂.edge.nextEntry, s₂.edge.exitVert))
    slots (tail.drop j) (by omega)
    (fun h => by rw [hslots_get 0 h]; simpa using hv_j)
    (fun _ => by
      rw [hslots_get _ (by omega)]
      have hget0 : ring[j - (slots.length - 1)]'(by omega) =
          ring[0]'(Nat.zero_lt_succ tail.length) := by
        congr 1
        omega
      exact hget0)
    (fun r hr => by
      rw [hslots_get (2 * r) (by omega), hslots_get (2 * r + 1) hr]
      have hring_len : ring.length = tail.length + 1 := rfl
      have hg1 : ring[j - 2 * r]'(by omega) = tail[j - 2 * r - 1]'(by omega) := by
        change (head :: tail)[j - 2 * r]'(by omega) =
          (head :: tail)[(j - 2 * r - 1) + 1]'(by simp only [List.length_cons]; omega)
        congr 1
        omega
      have hg2 : ring[j - (2 * r + 1)]'(by omega) = tail[j - 2 * r - 2]'(by omega) := by
        change (head :: tail)[j - (2 * r + 1)]'(by omega) =
          (head :: tail)[(j - 2 * r - 2) + 1]'(by simp only [List.length_cons]; omega)
        congr 1
        omega
      rw [hg1, hg2]
      have hpm := (oddSlotEdges_pairMatched_even hmatched ((j - 2 * r - 2) / 2) (by omega)).symm
      have he1 : tail[2 * ((j - 2 * r - 2) / 2)]'(by omega) =
          tail[j - 2 * r - 2]'(by omega) := by congr 1; omega
      have he2 : tail[2 * ((j - 2 * r - 2) / 2) + 1]'(by omega) =
          tail[j - 2 * r - 1]'(by omega) := by congr 1; omega
      rwa [he1, he2] at hpm)
    (fun r hr => by
      dsimp only
      rw [hslots_get (2 * r + 2) hr, hslots_get (2 * r + 1) (by omega)]
      set k := j - (2 * r + 2)
      have hk_lt : k < ring.length := by omega
      have ha := halign k hk_lt
      have hk1 : (k + 1) % ring.length = j - (2 * r + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hk1] at ha
      have he_mem : ring[k].edge.toPair ∈ (Blossom.node 0 head tail).allEdges := by
        rw [Blossom.allEdges_node, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨ring[k], List.getElem_mem hk_lt, rfl⟩)
      refine ⟨ha.2, ha.1, ?_⟩
      rw [OddSetDual.edgeDual_swap, hsym]
      exact htight _ he_mem)
    (fun s hs => by
      have hslice : tail.drop j = (tail.drop j).take (tail.length - j) := by
        rw [List.take_of_length_le (by simp)]
      rw [hslice] at hs ⊢
      exact pairMatched_in_even_slice hmatched hj_ev
        (by simp only [ring, List.length_cons] at hj_lt; omega)
        (by simp only [ring, List.length_cons] at hj_lt; omega) s hs)

private theorem expand_branch_odd {d : OddSetDual n} {δ : Fin n → Fin n → ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb : (Blossom.node 0 head tail).StructValid)
    (htight : ∀ e ∈ (Blossom.node 0 head tail).allEdges, d.edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    {u v : Fin n} {j : ℕ} (hj_lt : j < (head :: tail).length) (hj_odd : j % 2 = 1)
    (hv_j : v ∈ (head :: tail)[j].sub.verts) :
    ExpandBranchSpec d δ head tail u v
      (expandWalk (fun s₁ _ => (s₁.edge.exitVert, s₁.edge.nextEntry)) u v
        ((head :: tail).drop j ++ [head]))
      ((tail.take (j - 1)).map fun s => ⟨s.sub, .free, none⟩) := by
  obtain ⟨_, _, _, halign, hmatched⟩ := (Blossom.structValid_node_iff 0 head tail).mp hb
  have htail_ev : tail.length % 2 = 0 := Nat.even_iff.mp hmatched.even_length
  set ring := head :: tail
  have hring_len : ring.length = tail.length + 1 := rfl
  have hdrop_len : (ring.drop j).length = ring.length - j := by simp
  set slots := ring.drop j ++ [head]
  have hslots_len : slots.length = ring.length - j + 1 := by simp [slots]
  have hslots_lt : ∀ (t : ℕ) (ht : t < ring.length - j),
      slots[t]'(by omega) = ring[j + t]'(by omega) := fun t ht => by
    simp only [slots, List.getElem_append_left (by omega : t < (ring.drop j).length),
      List.getElem_drop]
  refine expand_branch_of_slots (fun s₁ _ => (s₁.edge.exitVert, s₁.edge.nextEntry))
    slots (tail.take (j - 1)) (by omega)
    (fun _ => by rw [hslots_lt 0 (by omega)]; simpa using hv_j)
    (fun _ => by
      have hlast_idx : slots.length - 1 = (ring.drop j).length := by simp [slots]
      simp only [hlast_idx, slots, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton])
    (fun r hr => by
      have hlt1 : 2 * r + 1 < ring.length - j := by omega
      rw [hslots_lt (2 * r) (by omega), hslots_lt (2 * r + 1) hlt1]
      have h1 : j + 2 * r = (j - 1 + 2 * r) + 1 := by omega
      have h2 : j + (2 * r + 1) = (j - 1 + 2 * r + 1) + 1 := by omega
      simp only [ring, h1, h2, List.getElem_cons_succ]
      have hpm := oddSlotEdges_pairMatched_even hmatched ((j - 1 + 2 * r) / 2) (by omega)
      have he1 : tail[2 * ((j - 1 + 2 * r) / 2)]'(by omega) =
          tail[j - 1 + 2 * r]'(by omega) := by congr 1; omega
      have he2 : tail[2 * ((j - 1 + 2 * r) / 2) + 1]'(by omega) =
          tail[j - 1 + 2 * r + 1]'(by omega) := by congr 1; omega
      rwa [he1, he2] at hpm)
    (fun r hr => by
      dsimp only
      have hlt1 : 2 * r + 1 < ring.length - j := by omega
      rw [hslots_lt (2 * r + 1) hlt1]
      set k := j + (2 * r + 1)
      have hk_lt : k < ring.length := by omega
      have ha := halign k hk_lt
      have he_mem : ring[k].edge.toPair ∈ (Blossom.node 0 head tail).allEdges := by
        rw [Blossom.allEdges_node, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨ring[k], List.getElem_mem hk_lt, rfl⟩)
      have hnext : slots[2 * r + 2]'hr =
          ring[(k + 1) % ring.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hlast : 2 * r + 2 < ring.length - j
        · rw [hslots_lt (2 * r + 2) hlast]
          have hmod : (k + 1) % ring.length = j + (2 * r + 2) := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          simp [hmod]
        · have hmod : (k + 1) % ring.length = 0 := by
            have : k + 1 = ring.length := by omega
            rw [this, Nat.mod_self]
          have hge : (ring.drop j).length ≤ 2 * r + 2 := by omega
          have hsub0 : 2 * r + 2 - (ring.drop j).length = 0 := by omega
          simp only [slots, List.getElem_append_right hge, hsub0, List.getElem_singleton,
            hmod, ring]
          rfl
      rw [hnext]
      exact ⟨ha.1, ha.2, htight _ he_mem⟩)
    (fun s hs => by
      have hslice : tail.take (j - 1) = (tail.drop 0).take (j - 1) := by simp
      rw [hslice] at hs ⊢
      exact pairMatched_in_even_slice hmatched (by omega) (by omega) (by omega) s hs)

/-! ### Permutation, partition, and matching helpers for `expandStep` -/

private theorem take_append_getElem_cons_drop {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) : l.take i ++ l[i] :: l.drop (i + 1) = l := by
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

private theorem expandEntries_perm {st : PhaseState n} {idx : ℕ} (hidx : idx < st.entries.length)
    (onPath offPath : List (ForestEntry n)) :
    (st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath).Perm
      ((onPath ++ offPath) ++ (st.entries.take idx ++ st.entries.drop (idx + 1))) ∧
    st.entries.Perm (st.entries[idx] :: (st.entries.take idx ++ st.entries.drop (idx + 1))) := by
  refine ⟨?_, ?_⟩
  · simp only [List.append_assoc]
    have h1 : (onPath ++ (st.entries.drop (idx + 1) ++ offPath)).Perm
        ((onPath ++ offPath) ++ st.entries.drop (idx + 1)) := by
      simp only [List.append_assoc]
      exact List.perm_append_comm.append_left onPath
    exact (h1.append_left _).trans <| by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := st.entries.take idx) (l₂ := onPath ++ offPath)).append_right _
  · conv_lhs => rw [← take_append_getElem_cons_drop st.entries hidx]
    exact List.perm_middle

private theorem entry_eq_node_inner {fe : ForestEntry n}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {u v : Fin n} (hb : fe.blossom = .node 0 head tail) (hl : fe.label = .inner)
    (hp : fe.parentEdge = some (u, v)) :
    fe = ⟨.node 0 head tail, .inner, some (u, v)⟩ := by
  cases fe
  simp only at hb hl hp
  subst hb
  subst hl
  subst hp
  rfl

private theorem isPartition_expandStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    {entries' : List (ForestEntry n)}
    (hperm : (entries'.map ForestEntry.blossom).Perm
      ((head :: tail).map BlossomSlot.sub ++
        (st.entries.take idx ++ st.entries.drop (idx + 1)).map ForestEntry.blossom)) :
    (PhaseState.mk st.vertexPot entries'
      (Blossom.oddSlotEdges tail ++ st.extMatch)).toDualState.IsPartition := by
  have hvalid_b : (Blossom.node 0 head tail).StructValid :=
    hb_eq ▸ hv.entry_structValid (List.getElem_mem hidx)
  obtain ⟨_, hsub_valid, hsub_disj, _, _⟩ := (Blossom.structValid_node_iff 0 head tail).mp hvalid_b
  have hperm_orig_e := (expandEntries_perm hidx [] []).2
  have hperm_orig : (st.entries.map ForestEntry.blossom).Perm
      (Blossom.node 0 head tail ::
        (st.entries.take idx ++ st.entries.drop (idx + 1)).map ForestEntry.blossom) := by
    simpa only [hb_eq, List.map_cons] using hperm_orig_e.map ForestEntry.blossom
  have hpw_orig :=
    (hperm_orig.pairwise_iff (R := fun b₁ b₂ : Blossom n => Disjoint b₁.verts b₂.verts)
      fun {_ _} h => h.symm).mp
      (by simpa only [List.pairwise_map] using hv.pairwise_disjoint)
  rw [List.pairwise_cons] at hpw_orig
  have hpw_combined :
      ((head :: tail).map BlossomSlot.sub ++
        (st.entries.take idx ++ st.entries.drop (idx + 1)).map ForestEntry.blossom).Pairwise
        fun b₁ b₂ => Disjoint b₁.verts b₂.verts := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr hsub_disj, hpw_orig.2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb₁
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      Finset.disjoint_left.mp (hpw_orig.1 b₂ hb₂) (Blossom.mem_verts_node_iff.mpr ⟨s, hs, hv₁⟩) hv₂
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    rcases List.mem_append.mp (hperm.subset (List.mem_map_of_mem hfe)) with h | h
    · obtain ⟨s, hs, heq⟩ := List.mem_map.mp h
      exact heq ▸ hsub_valid s hs
    · obtain ⟨fe', hfe', heq⟩ := List.mem_map.mp h
      exact heq ▸ hv.entry_structValid (hperm_orig_e.symm.subset (List.mem_cons_of_mem _ hfe'))
  · simpa only [toDualState, List.pairwise_map] using
      (hperm.symm.pairwise_iff (R := fun b₁ b₂ : Blossom n => Disjoint b₁.verts b₂.verts)
        fun {_ _} h => h.symm).mp hpw_combined
  · intro v
    obtain ⟨lb, hlb, hvlb⟩ := hv.isPart.2.2 v
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    have hex_b : ∃ b ∈ entries'.map ForestEntry.blossom, v ∈ b.verts := by
      rcases List.mem_cons.mp (hperm_orig.subset (List.mem_map_of_mem hfe)) with hfe_b | hrest
      · rw [hfe_b] at hvlb
        obtain ⟨s, hs, hvs⟩ := Blossom.mem_verts_node_iff.mp hvlb
        exact ⟨s.sub, hperm.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hs)), hvs⟩
      · exact ⟨fe.blossom, hperm.symm.subset (List.mem_append_right _ hrest), hvlb⟩
    obtain ⟨b, hb_mem, hvb⟩ := hex_b
    obtain ⟨fe', hfe', rfl⟩ := List.mem_map.mp hb_mem
    exact ⟨⟨fe'.blossom, fe'.label⟩, List.mem_map_of_mem hfe', hvb⟩

private theorem expand_extMatch_nodup {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail) :
    (endpoints (Blossom.oddSlotEdges tail ++ st.extMatch)).Nodup := by
  have hvalid_b : (Blossom.node 0 head tail).StructValid :=
    hb_eq ▸ hv.entry_structValid (List.getElem_mem hidx)
  obtain ⟨_, _, hsub_disj, _, hmatched⟩ := (Blossom.structValid_node_iff 0 head tail).mp hvalid_b
  rw [endpoints_append, Blossom.endpoints_oddSlotEdges hmatched, List.nodup_append]
  have htail_disj : tail.Pairwise fun s₁ s₂ => Disjoint s₁.sub.verts s₂.sub.verts :=
    (List.pairwise_cons.mp hsub_disj).2
  have htail_nd : (tail.map fun s => s.sub.base).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine htail_disj.imp fun {s₁ s₂} hdisj (hbase : s₁.sub.base = s₂.sub.base) => ?_
    exact Finset.disjoint_left.mp hdisj (Blossom.base_mem_verts _)
      (hbase ▸ Blossom.base_mem_verts _)
  refine ⟨htail_nd, hv.extNodup, fun x hx₁ y hy₂ heq => ?_⟩
  subst heq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx₁
  obtain ⟨fe, hfe_mem, hfe_base⟩ := hv.extBases s.sub.base hy₂
  have hvs_b : s.sub.base ∈ st.entries[idx].blossom.verts := by
    rw [hb_eq, Blossom.mem_verts_node_iff]
    exact ⟨s, List.mem_cons_of_mem _ hs, Blossom.base_mem_verts _⟩
  have hfe_eq : fe = st.entries[idx] :=
    hv.unique_entry_of_mem hfe_mem (List.getElem_mem hidx) (hfe_base ▸ Blossom.base_mem_verts _)
      hvs_b
  have hbase_eq : head.sub.base = s.sub.base := by
    rw [← hfe_base, hfe_eq, hb_eq, Blossom.base_node]
  exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hsub_disj).1 s hs)
    (Blossom.base_mem_verts _) (hbase_eq ▸ Blossom.base_mem_verts _)

/-! ### Index-shift transport for `outerChildSpec` and `innerSpec` under expansion -/

/-- Monotone index map sending old `st.entries` indices `m` into
`st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath` (`idx` maps to the end of
`onPath`, where `head.sub` sits as an `inner` entry with the same base as `st.entries[idx]`). -/
private def expandShift (idx onLen m : ℕ) : ℕ :=
  if m < idx then m else m + onLen - 1

private theorem expandShift_lt_entries {entries onPath offPath : List (ForestEntry n)}
    {idx m : ℕ} (hidx : idx < entries.length) (hon : 0 < onPath.length) (hm : m < entries.length) :
    expandShift idx onPath.length m <
      (entries.take idx ++ onPath ++ entries.drop (idx + 1) ++ offPath).length := by
  simp only [expandShift, List.length_append, List.length_take, List.length_drop]
  split_ifs <;> omega

private theorem expandShift_strictMono {idx onLen m₁ m₂ : ℕ} (hon : 0 < onLen) (hlt : m₁ < m₂) :
    expandShift idx onLen m₁ < expandShift idx onLen m₂ := by
  simp only [expandShift]
  split_ifs <;> omega

private theorem getElem_expandEntries_shift {entries onPath offPath : List (ForestEntry n)}
    {idx m : ℕ} (hidx : idx < entries.length) (hon : 0 < onPath.length) (hm : m < entries.length)
    (hne : m ≠ idx) :
    (entries.take idx ++ onPath ++ entries.drop (idx + 1) ++ offPath)[
      expandShift idx onPath.length m]'(expandShift_lt_entries hidx hon hm) = entries[m]'hm := by
  simp only [expandShift]
  split_ifs with hlt
  · have hlt_pre : m < (entries.take idx).length := by
      simp only [List.length_take]
      omega
    simp only [List.append_assoc, List.getElem_append_left hlt_pre, List.getElem_take]
  · have hge1 : (entries.take idx).length ≤ m + onPath.length - 1 := by
      simp only [List.length_take]
      omega
    have hge2 : onPath.length ≤ m + onPath.length - 1 - (entries.take idx).length := by
      simp only [List.length_take]
      omega
    have hlt3 : m + onPath.length - 1 - (entries.take idx).length - onPath.length <
        (entries.drop (idx + 1)).length := by
      simp only [List.length_take, List.length_drop]
      omega
    simp only [List.append_assoc, List.getElem_append_right hge1, List.getElem_append_right hge2,
      List.getElem_append_left hlt3, List.getElem_drop]
    congr 1
    simp only [List.length_take]
    omega

private theorem getElem_expandEntries_on {entries onPath offPath : List (ForestEntry n)}
    {idx t : ℕ} (hidx : idx < entries.length) (ht : t < onPath.length) :
    (entries.take idx ++ onPath ++ entries.drop (idx + 1) ++ offPath)[idx + t]'(by
      simp only [List.length_append, List.length_take]
      omega) = onPath[t]'ht := by
  have hpre : (entries.take idx).length = idx := by
    simp only [List.length_take]
    omega
  have hge : (entries.take idx).length ≤ idx + t := by omega
  simp only [List.append_assoc, List.getElem_append_right hge, hpre, Nat.add_sub_cancel_left,
    List.getElem_append_left ht]

private theorem expand_outerChildSpec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {u v : Fin n} (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    {onPath offPath : List (ForestEntry n)}
    (hbs : ExpandBranchSpec (st.toDualState.toOddSetDual hv.isPart) δ head tail u v
      onPath offPath) :
    let entries' := st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath
    let extMatch' := Blossom.oddSlotEdges tail ++ st.extMatch
    ∀ (i : ℕ) (hi : i < entries'.length), entries'[i].label = .outer →
      ∀ p, entries'[i].parentEdge = some p →
        ∃ (j : ℕ) (hj : j < i), entries'[j].label = .inner ∧
          p = (entries'[j].blossom.base, entries'[i].blossom.base) ∧
          PairMatched extMatch' p.1 p.2 := by
  intro entries' extMatch' i hi houter p hpar_i
  have hon_pos : 0 < onPath.length := by have := hbs.onOdd; omega
  have hpre_len : (st.entries.take idx).length = idx := by
    simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
  have hpost_len : (st.entries.drop (idx + 1)).length = st.entries.length - (idx + 1) := by simp
  have hshift_par : ∀ (jp : ℕ) (hjp : jp < st.entries.length), st.entries[jp].label = .inner →
      (entries'[expandShift idx onPath.length jp]'(expandShift_lt_entries hidx hon_pos hjp)).label =
        .inner ∧
      (entries'[expandShift idx onPath.length jp]'(
        expandShift_lt_entries hidx hon_pos hjp)).blossom.base =
        st.entries[jp].blossom.base := by
    intro jp hjp hjp_in
    by_cases hjeq : jp = idx
    · subst hjeq
      have hsh : expandShift jp onPath.length jp = jp + (onPath.length - 1) := by
        simp only [expandShift, lt_self_iff_false, ↓reduceIte]
        omega
      have hget := getElem_expandEntries_on (entries := st.entries) (onPath := onPath)
        (offPath := offPath) hidx (by omega : onPath.length - 1 < onPath.length)
      simp only [entries', hsh, hget]
      exact ⟨hbs.onEven _ (by omega) (by have := hbs.onOdd; omega),
        by rw [hbs.onLast hon_pos, hb_eq, Blossom.base_node]⟩
    · rw [getElem_expandEntries_shift hidx hon_pos hjp hjeq]
      exact ⟨hjp_in, rfl⟩
  have hretained : ∀ (i₀ : ℕ) (hi0 : i₀ < st.entries.length) (hne : i₀ ≠ idx),
      expandShift idx onPath.length i₀ = i →
      ∃ (j : ℕ) (hj : j < i), entries'[j].label = .inner ∧
        p = (entries'[j].blossom.base, entries'[i].blossom.base) ∧
        PairMatched extMatch' p.1 p.2 := by
    intro i₀ hi0 hne hsh
    have hi_eq : entries'[i]'hi = st.entries[i₀]'hi0 := by
      simpa only [hsh] using getElem_expandEntries_shift (offPath := offPath) hidx hon_pos hi0 hne
    rw [hi_eq] at houter hpar_i ⊢
    obtain ⟨jp, hjp_lt, hjp_in, hp_eq, hpm⟩ := hv.outerChildSpec i₀ hi0 houter p hpar_i
    obtain ⟨hjl, hjb⟩ := hshift_par jp (by omega) hjp_in
    exact ⟨expandShift idx onPath.length jp, hsh ▸ expandShift_strictMono hon_pos hjp_lt, hjl,
      hjb.symm ▸ hp_eq, hpm.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  by_cases hi1 : i < idx
  · exact hretained i (by omega) (by omega) (by simp [expandShift, hi1])
  · by_cases hi2 : i < idx + onPath.length
    · set t := i - idx
      have hi_eq : entries'[i]'hi = onPath[t]'(by omega) := by
        simpa only [entries', t, show idx + (i - idx) = i by omega] using
          getElem_expandEntries_on (entries := st.entries) (onPath := onPath) (offPath := offPath)
            hidx (t := t) (by omega)
      rw [hi_eq] at houter hpar_i ⊢
      have ht_odd : t % 2 = 1 := by
        by_contra hnot
        exact absurd (houter.symm.trans (hbs.onEven t (by omega) (by omega))) (by decide)
      obtain ⟨_, hp_eq, hpm⟩ := hbs.onOddStep t (by omega) ht_odd
      obtain rfl := Option.some.inj (hpar_i.symm.trans hp_eq)
      have hprev : entries'[i - 1]'(by omega) = onPath[t - 1]'(by omega) := by
        simpa only [entries', t, show idx + (i - idx - 1) = i - 1 by omega] using
          getElem_expandEntries_on (entries := st.entries) (onPath := onPath) (offPath := offPath)
            hidx (t := t - 1) (by omega)
      exact ⟨i - 1, by omega, hprev.symm ▸ hbs.onEven (t - 1) (by omega) (by omega),
        by rw [hprev], hpm.imp (List.mem_append_left _) (List.mem_append_left _)⟩
    · by_cases hi3 : i < idx + onPath.length + (st.entries.drop (idx + 1)).length
      · exact hretained (i - onPath.length + 1) (by omega) (by omega)
          (by simp only [expandShift]; split_ifs <;> omega)
      · have hoff_mem : entries'[i]'hi ∈ offPath := by
          simp only [entries', List.getElem_append_right
            (by simp only [List.length_append, hpre_len]; omega :
              (st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1)).length ≤ i)]
          exact List.getElem_mem _
        exact absurd (houter.symm.trans (hbs.offSpec _ hoff_mem).1) (by decide)

private theorem expand_innerSpec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    (hinner : st.entries[idx].label = .inner)
    {u v : Fin n} (hpar_idx : st.entries[idx].parentEdge = some (u, v))
    {onPath offPath : List (ForestEntry n)}
    (hbs : ExpandBranchSpec (st.toDualState.toOddSetDual hv.isPart) δ head tail u v
      onPath offPath) :
    let entries' := st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath
    let extMatch' := Blossom.oddSlotEdges tail ++ st.extMatch
    ∀ (i : ℕ) (hi : i < entries'.length), entries'[i].label = .inner →
      (∃ p, entries'[i].parentEdge = some p ∧
        ∃ (j : ℕ) (hj : j < i), entries'[j].label = .outer ∧
          p.1 ∈ entries'[j].blossom.verts ∧ p.2 ∈ entries'[i].blossom.verts ∧
          (st.toDualState.toOddSetDual hv.isPart).edgeDual p = 2 * (δ p.1 p.2 : ℤ)) ∧
      (∃ (k : ℕ) (hk : k < entries'.length), i < k ∧
        entries'[k].label = .outer ∧
        entries'[k].parentEdge = some (entries'[i].blossom.base, entries'[k].blossom.base) ∧
        PairMatched extMatch' entries'[i].blossom.base entries'[k].blossom.base) := by
  intro entries' extMatch' i hi hin
  have hon_pos : 0 < onPath.length := Nat.pos_of_ne_zero fun h => by
    have := hbs.onOdd
    omega
  have hpre_len : (st.entries.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hpost_len : (st.entries.drop (idx + 1)).length = st.entries.length - (idx + 1) := by simp
  have hon_get {k t : ℕ} (hk : k < entries'.length) (ht : t < onPath.length) (heq : idx + t = k) :
      entries'[k]'hk = onPath[t]'ht := by
    simpa only [entries', heq] using getElem_expandEntries_on (offPath := offPath) hidx ht
  have hne_of_out {m : ℕ} (hm : m < st.entries.length) (hout : st.entries[m].label = .outer) :
      m ≠ idx := by
    intro h
    subst h
    exact absurd (hout.symm.trans hinner) (by decide)
  by_cases hon : idx ≤ i ∧ i < idx + onPath.length
  · set t := i - idx
    have hi_eq := hon_get hi (t := t) (by omega) (by omega)
    rw [hi_eq] at hin ⊢
    have ht_ev : t % 2 = 0 := by
      by_contra hnot
      exact absurd (hin.symm.trans (hbs.onOddStep t (by omega) (by omega)).1) (by decide)
    obtain ⟨⟨p_idx, hp_idx, j_par, hj_par_lt, hj_par_out, hu_par, _, htight_uv⟩,
      k_child, hk_child_lt, hidx_lt_k, hk_child_out, hk_child_par, hpm_child⟩ :=
      hv.innerSpec idx hidx hinner
    obtain rfl := Option.some.inj (hpar_idx.symm.trans hp_idx)
    constructor
    · by_cases ht0 : t = 0
      · obtain ⟨hv_on0, _, hpar0⟩ := hbs.on0 hon_pos
        have hj_lt_e : j_par < entries'.length := by
          simp only [entries', List.length_append, hpre_len]
          omega
        have hj_eq : entries'[j_par]'hj_lt_e = st.entries[j_par]'(by omega) := by
          simpa only [entries', expandShift, hj_par_lt, ↓reduceIte] using
            getElem_expandEntries_shift (offPath := offPath) hidx hon_pos (m := j_par) (by omega)
              (by omega)
        exact ⟨(u, v), by simpa only [ht0] using hpar0, j_par, by omega, hj_eq.symm ▸ hj_par_out,
          hj_eq.symm ▸ hu_par, by simpa only [ht0] using hv_on0, htight_uv⟩
      · obtain ⟨p, hpar_t, hp1, hp2, htp⟩ := hbs.onStep t (by omega) (by omega) ht_ev
        have hprev := hon_get (k := i - 1) (by omega) (t := t - 1) (by omega) (by omega)
        exact ⟨p, hpar_t, i - 1, by omega,
          hprev.symm ▸ (hbs.onOddStep (t - 1) (by omega) (by omega)).1,
          hprev.symm ▸ hp1, hp2, htp⟩
    · by_cases htlast : t + 1 < onPath.length
      · have hi1_lt : i + 1 < entries'.length := by
          simp only [entries', List.length_append, hpre_len]
          omega
        have hnext := hon_get hi1_lt htlast (by omega)
        obtain ⟨hnext_out, hnext_par, hnext_pm⟩ := hbs.onOddStep (t + 1) htlast (by omega)
        have hpm_n : PairMatched extMatch'
            (onPath[t]'(by omega)).blossom.base (onPath[t + 1]'htlast).blossom.base := by
          simpa only [extMatch', PairMatched, Nat.add_sub_cancel] using
            hnext_pm.imp (List.mem_append_left _) (List.mem_append_left _)
        exact ⟨i + 1, hi1_lt, by omega, hnext.symm ▸ hnext_out,
          hnext.symm ▸ (by simpa only [Nat.add_sub_cancel] using hnext_par), hnext.symm ▸ hpm_n⟩
      · have ht_eq : t = onPath.length - 1 := by omega
        have hbase_t : (onPath[t]'(by omega)).blossom.base = st.entries[idx].blossom.base := by
          rw [show (onPath[t]'(by omega)).blossom = head.sub from
            by simpa only [ht_eq] using hbs.onLast hon_pos, hb_eq, Blossom.base_node]
        have hkc_eq := getElem_expandEntries_shift (offPath := offPath) hidx hon_pos hk_child_lt
          (by omega)
        have hi_lt_kc : i < expandShift idx onPath.length k_child := by
          simp only [expandShift, show ¬ k_child < idx by omega, ↓reduceIte]
          omega
        exact ⟨expandShift idx onPath.length k_child,
          expandShift_lt_entries hidx hon_pos hk_child_lt, hi_lt_kc,
          hkc_eq.symm ▸ hk_child_out, hkc_eq.symm ▸ hbase_t.symm ▸ hk_child_par,
          hkc_eq.symm ▸ hbase_t.symm ▸
            hpm_child.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  · by_cases hret : i < idx + onPath.length + (st.entries.drop (idx + 1)).length
    · let i₀ := if i < idx then i else i - onPath.length + 1
      have ⟨hi0, hne, hsh⟩ :
          i₀ < st.entries.length ∧ i₀ ≠ idx ∧ expandShift idx onPath.length i₀ = i := by
        simp only [expandShift, i₀]
        split_ifs <;> omega
      have hi_eq : entries'[i]'hi = st.entries[i₀]'hi0 := by
        simpa only [entries', hsh] using
          getElem_expandEntries_shift (offPath := offPath) hidx hon_pos hi0 hne
      rw [hi_eq] at hin ⊢
      obtain ⟨⟨p, hpar_i, jp, hjp_lt, hjp_out, hp1, hp2, htp⟩,
        kc, hkc_lt, hi_lt_kc, hkc_out, hkc_par, hpm_kc⟩ := hv.innerSpec i₀ hi0 hin
      have hjp_eq := getElem_expandEntries_shift (offPath := offPath) hidx hon_pos
        (by omega : jp < st.entries.length) (hne_of_out (by omega) hjp_out)
      have hkc_eq := getElem_expandEntries_shift (offPath := offPath) hidx hon_pos hkc_lt
        (hne_of_out hkc_lt hkc_out)
      exact ⟨⟨p, hpar_i, expandShift idx onPath.length jp,
          hsh ▸ expandShift_strictMono hon_pos hjp_lt,
          hjp_eq.symm ▸ hjp_out, hjp_eq.symm ▸ hp1, hp2, htp⟩,
        expandShift idx onPath.length kc, expandShift_lt_entries hidx hon_pos hkc_lt,
        hsh ▸ expandShift_strictMono hon_pos hi_lt_kc, hkc_eq.symm ▸ hkc_out, hkc_eq.symm ▸ hkc_par,
        hkc_eq.symm ▸ hpm_kc.imp (List.mem_append_right _) (List.mem_append_right _)⟩
    · have hge_off : (st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1)).length ≤ i := by
        simp only [List.length_append, hpre_len]
        omega
      have hoff_mem : entries'[i]'hi ∈ offPath := by
        simp only [entries', List.getElem_append_right hge_off]
        exact List.getElem_mem _
      exact absurd (hin.symm.trans (hbs.offSpec _ hoff_mem).1) (by decide)

/-! ### Main expansion theorems (`exposedCount`, `potential`, `Valid`) -/

private theorem expand_sub_base_mem_endpoints {st : PhaseState n}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hmatched : Blossom.OddSlotsMatched tail) (hhead : head.sub.base ∈ endpoints st.extMatch)
    {u v : Fin n} {j : ℕ} {fe : ForestEntry n}
    (hfe : fe ∈ expandOnPath head tail u v j ++ expandOffPath tail j) :
    fe.blossom.base ∈ endpoints (Blossom.oddSlotEdges tail ++ st.extMatch) := by
  rw [endpoints_append, Blossom.endpoints_oddSlotEdges hmatched, List.mem_append]
  obtain ⟨s, hs, heq⟩ := List.mem_map.mp
    ((expand_blossom_perm head tail u v j).subset (List.mem_map_of_mem hfe))
  rw [← heq]
  rcases List.mem_cons.mp hs with rfl | hst
  · exact Or.inr hhead
  · exact Or.inl (List.mem_map_of_mem hst)

private theorem expand_rest_base_not_mem_tail {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    {fe : ForestEntry n} (hmem : fe ∈ st.entries) (hne : fe ≠ st.entries[idx]) :
    fe.blossom.base ∉ tail.map fun s => s.sub.base := by
  intro hmem_t
  obtain ⟨s, hs, hbase⟩ := List.mem_map.mp hmem_t
  have hvb : fe.blossom.base ∈ st.entries[idx].blossom.verts := by
    rw [hb_eq, Blossom.mem_verts_node_iff]
    exact ⟨s, List.mem_cons_of_mem _ hs, hbase ▸ Blossom.base_mem_verts _⟩
  exact hne (hv.unique_entry_of_mem hmem (List.getElem_mem hidx) (Blossom.base_mem_verts _) hvb)

/-- Expanding a zero-weight `inner` blossom preserves `exposedCount`. -/
theorem exposedCount_expandStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    (hinner : st.entries[idx].label = .inner) :
    (st.expandStep idx).exposedCount = st.exposedCount := by
  obtain ⟨⟨⟨u, v⟩, hpar, _⟩, _, _, _, _, _, hpm_child⟩ := hv.innerSpec idx hidx hinner
  have hfe := entry_eq_node_inner hb_eq hinner hpar
  have hvalid_b : (Blossom.node 0 head tail).StructValid :=
    hb_eq ▸ hv.entry_structValid (List.getElem_mem hidx)
  obtain ⟨_, _, _, _, hmatched⟩ := (Blossom.structValid_node_iff 0 head tail).mp hvalid_b
  rw [hb_eq] at hpm_child
  simp only [expandStep, List.getElem?_eq_getElem hidx, hfe, exposedCount]
  set j := (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts)
  set rest := st.entries.take idx ++ st.entries.drop (idx + 1)
  obtain ⟨hperm_e, hperm_orig⟩ := expandEntries_perm hidx
    (expandOnPath head tail u v j) (expandOffPath tail j)
  rw [hperm_e.countP_eq, hperm_orig.countP_eq, List.countP_append, List.countP_cons]
  have hidx_not_exp : decide (st.entries[idx].blossom.base ∉ endpoints st.extMatch) = false := by
    rw [hb_eq]
    exact decide_eq_false (not_not.mpr hpm_child.mem_endpoints_left)
  have hsub_zero : (expandOnPath head tail u v j ++ expandOffPath tail j).countP
      (fun fe => decide (fe.blossom.base ∉ endpoints (Blossom.oddSlotEdges tail ++ st.extMatch))) =
      0 := by
    rw [List.countP_eq_zero]
    intro fe hfe
    simp only [decide_eq_true_eq, not_not]
    exact expand_sub_base_mem_endpoints hmatched
      (by simpa [Blossom.base_node] using hpm_child.mem_endpoints_left) hfe
  have hrest_eq : rest.countP
      (fun fe => decide (fe.blossom.base ∉ endpoints (Blossom.oddSlotEdges tail ++ st.extMatch))) =
      rest.countP (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)) := by
    refine List.countP_congr fun fe hfe => ?_
    have hmem_fe : fe ∈ st.entries := hperm_orig.symm.subset (List.mem_cons_of_mem _ hfe)
    have hne_fe : fe ≠ st.entries[idx] := fun heq =>
      (List.nodup_cons.mp (hperm_orig.nodup_iff.mp hv.nodup_entries)).1 (heq ▸ hfe)
    have hnot_tail := expand_rest_base_not_mem_tail hv hidx hb_eq hmem_fe hne_fe
    simp [endpoints_append, Blossom.endpoints_oddSlotEdges hmatched, List.mem_append, hnot_tail]
  simp only [hidx_not_exp, hsub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  exact hrest_eq

/-- Expanding a zero-weight `inner` blossom strictly decreases `potential` (its outer-vertex count
does not drop and its non-outer non-trivial blossom count drops by at least `1`). -/
theorem potential_expandStep_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    (hinner : st.entries[idx].label = .inner) :
    (st.expandStep idx).potential < st.potential := by
  obtain ⟨⟨⟨u, v⟩, hpar, _⟩, _⟩ := hv.innerSpec idx hidx hinner
  have hfe := entry_eq_node_inner hb_eq hinner hpar
  simp only [expandStep, List.getElem?_eq_getElem hidx, hfe, potential]
  set j := (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts)
  set onPath := expandOnPath head tail u v j
  set offPath := expandOffPath tail j
  have hperm_sub := expand_blossom_perm head tail u v j
  obtain ⟨hperm_e, hperm_orig⟩ := expandEntries_perm hidx onPath offPath
  have houter_le : st.outerVertsCount ≤
      (PhaseState.mk st.vertexPot
        (st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath)
        (Blossom.oddSlotEdges tail ++ st.extMatch)).outerVertsCount := by
    simp only [outerVertsCount]
    rw [((hperm_e.filter _).map _).sum_eq, ((hperm_orig.filter _).map _).sum_eq,
      List.filter_append, List.map_append, List.sum_append, List.filter_cons]
    simp only [hinner, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    omega
  have hnt_lt :
      (PhaseState.mk st.vertexPot
        (st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath)
        (Blossom.oddSlotEdges tail ++ st.extMatch)).nonOuterNonTrivialCount + 1 ≤
      st.nonOuterNonTrivialCount := by
    simp only [nonOuterNonTrivialCount]
    rw [((hperm_e.filter _).map _).sum_eq, ((hperm_orig.filter _).map _).sum_eq,
      List.filter_append, List.map_append, List.sum_append, List.filter_cons]
    simp only [hinner, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons, hb_eq, Blossom.nonTrivialCount_node]
    have hfilt_le :
        (((onPath ++ offPath).filter fun fe => fe.label != .outer).map
          fun fe => fe.blossom.nonTrivialCount).sum ≤
        ((onPath ++ offPath).map fun fe => fe.blossom.nonTrivialCount).sum :=
      (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
    have hsum_sub : ((onPath ++ offPath).map fun fe => fe.blossom.nonTrivialCount).sum =
        head.sub.nonTrivialCount + (tail.map fun s => s.sub.nonTrivialCount).sum := by
      simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using
        (hperm_sub.map Blossom.nonTrivialCount).sum_eq
    omega
  omega

private theorem expand_entry_invariants {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    (hinner : st.entries[idx].label = .inner) (hmatched : Blossom.OddSlotsMatched tail)
    (hhead_m : head.sub.base ∈ endpoints st.extMatch) {u v : Fin n} {j : ℕ}
    (hbs : ExpandBranchSpec (st.toDualState.toOddSetDual hv.isPart) δ head tail u v
      (expandOnPath head tail u v j) (expandOffPath tail j)) :
    let onPath := expandOnPath head tail u v j
    let offPath := expandOffPath tail j
    let entries' := st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath
    let extMatch' := Blossom.oddSlotEdges tail ++ st.extMatch
    (∀ fe ∈ entries', fe.label = .free → fe.parentEdge = none ∧
      ∃ partner ∈ entries', partner.label = .free ∧
        PairMatched extMatch' fe.blossom.base partner.blossom.base) ∧
    (∀ fe ∈ entries', fe.label = .outer → fe.parentEdge = none →
      fe.blossom.base ∉ endpoints extMatch') ∧
    (∃ p : Prop, ∀ fe ∈ entries', fe.label ≠ .free → ∀ x ∈ fe.blossom.verts,
      Even ((st.toDualState.toOddSetDual hv.isPart).effPot x) ↔ p) ∧
    (∀ fe ∈ entries', fe.blossom.base ∉ endpoints extMatch' →
      0 ≤ (st.toDualState.toOddSetDual hv.isPart).effPot fe.blossom.base) := by
  intro onPath offPath entries' extMatch'
  have hperm_sub := expand_blossom_perm head tail u v j
  obtain ⟨hperm_e, hperm_orig_e⟩ := expandEntries_perm hidx onPath offPath
  have hrest_sub : ∀ fe ∈ st.entries.take idx ++ st.entries.drop (idx + 1), fe ∈ st.entries :=
    fun fe hfe => hperm_orig_e.symm.subset (List.mem_cons_of_mem _ hfe)
  have hrest_ne : ∀ fe ∈ st.entries.take idx ++ st.entries.drop (idx + 1),
      fe ≠ st.entries[idx] := fun fe hfe heq =>
    (List.nodup_cons.mp (hperm_orig_e.nodup_iff.mp hv.nodup_entries)).1 (heq ▸ hfe)
  refine ⟨fun fe hfe hfree => ?_, fun fe hfe houter hpar0 => ?_, ?_, fun fe hfe hexp => ?_⟩
  · rcases List.mem_append.mp (hperm_e.subset hfe) with hsub | hrest
    · rcases List.mem_append.mp hsub with hon | hoff
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hon
        by_cases htev : t % 2 = 0
        · exact absurd (hfree.symm.trans (hbs.onEven t ht htev)) (by decide)
        · exact absurd (hfree.symm.trans (hbs.onOddStep t ht (by omega)).1) (by decide)
      · obtain ⟨_, hfp, partner, hpm_mem, hpl, hpm⟩ := hbs.offSpec fe hoff
        exact ⟨hfp, partner, List.mem_append_right _ hpm_mem, hpl,
          hpm.imp (List.mem_append_left _) (List.mem_append_left _)⟩
    · obtain ⟨hfp, partner, hpm_mem, hpl, hpm⟩ := hv.freeSpec fe (hrest_sub fe hrest) hfree
      have hp_ne : partner ≠ st.entries[idx] := fun h =>
        absurd (hpl.symm.trans (h ▸ hinner)) (by decide)
      exact ⟨hfp, partner, hperm_e.symm.subset (List.mem_append_right _
        ((List.mem_cons.mp (hperm_orig_e.subset hpm_mem)).resolve_left hp_ne)), hpl,
        hpm.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  · rcases List.mem_append.mp (hperm_e.subset hfe) with hsub | hrest
    · rcases List.mem_append.mp hsub with hon | hoff
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hon
        by_cases htev : t % 2 = 0
        · exact absurd (houter.symm.trans (hbs.onEven t ht htev)) (by decide)
        · cases hpar0.symm.trans (hbs.onOddStep t ht (by omega)).2.1
      · exact absurd (houter.symm.trans (hbs.offSpec fe hoff).1) (by decide)
    · rw [endpoints_append, Blossom.endpoints_oddSlotEdges hmatched, List.mem_append]
      rintro (htail_m | hext_m)
      · exact expand_rest_base_not_mem_tail hv hidx hb_eq (hrest_sub fe hrest)
          (hrest_ne fe hrest) htail_m
      · exact hv.outerRootSpec fe (hrest_sub fe hrest) houter hpar0 hext_m
  · obtain ⟨p, hpar_p⟩ := hv.parity
    refine ⟨p, fun fe hfe hnf x hx => ?_⟩
    rcases List.mem_append.mp (hperm_e.subset hfe) with hsub | hrest
    · rcases List.mem_append.mp hsub with hon | hoff
      · obtain ⟨s, hs, hsb⟩ := List.mem_map.mp
          (hperm_sub.subset (List.mem_map_of_mem (List.mem_append_left _ hon)))
        exact hpar_p st.entries[idx] (List.getElem_mem hidx) (by simp [hinner]) x
          (by rw [hb_eq, Blossom.mem_verts_node_iff]; exact ⟨s, hs, hsb ▸ hx⟩)
      · exact absurd (hbs.offSpec fe hoff).1 hnf
    · exact hpar_p fe (hrest_sub fe hrest) hnf x hx
  · rcases List.mem_append.mp (hperm_e.subset hfe) with hsub | hrest
    · exact absurd (expand_sub_base_mem_endpoints hmatched hhead_m hsub) hexp
    · exact hv.exposedNonneg fe (hrest_sub fe hrest) fun hm =>
        hexp (by rw [endpoints_append]; exact List.mem_append_right _ hm)

/-- Expanding a zero-weight `inner` blossom preserves `PhaseState.Valid δ`. -/
theorem valid_expandStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hsym : ∀ a b, δ a b = δ b a)
    {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    (hb_eq : st.entries[idx].blossom = .node 0 head tail)
    (hinner : st.entries[idx].label = .inner) :
    (st.expandStep idx).Valid δ := by
  obtain ⟨⟨⟨u, v⟩, hpar, _, _, _, _, hv_mem, _⟩, _, _, _, _, _, hpm_child⟩ :=
    hv.innerSpec idx hidx hinner
  have hfe := entry_eq_node_inner hb_eq hinner hpar
  have hvalid_b : (Blossom.node 0 head tail).StructValid :=
    hb_eq ▸ hv.entry_structValid (List.getElem_mem hidx)
  obtain ⟨_, _, _, _, hmatched⟩ := (Blossom.structValid_node_iff 0 head tail).mp hvalid_b
  rw [hb_eq] at hv_mem
  have htight_b : ∀ e ∈ (Blossom.node 0 head tail).allEdges,
      (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ) :=
    fun e he => hv.blossomTight st.entries[idx] (List.getElem_mem hidx) e (hb_eq ▸ he)
  have hexp_eq : (st.expandStep idx).exposedCount = st.exposedCount :=
    exposedCount_expandStep hv hidx hb_eq hinner
  simp only [expandStep, List.getElem?_eq_getElem hidx, hfe] at hexp_eq ⊢
  set j := (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts)
  have hj_lt : j < (head :: tail).length := List.findIdx_lt_length_of_exists <| by
    obtain ⟨s, hs, hvs⟩ := Blossom.mem_verts_node_iff.mp hv_mem
    exact ⟨s, hs, decide_eq_true hvs⟩
  have hv_j : v ∈ (head :: tail)[j].sub.verts :=
    of_decide_eq_true (List.findIdx_getElem (w := hj_lt))
  set onPath := expandOnPath head tail u v j
  set offPath := expandOffPath tail j
  have hbs : ExpandBranchSpec (st.toDualState.toOddSetDual hv.isPart) δ head tail u v
      onPath offPath := by
    dsimp only [onPath, offPath, expandOnPath, expandOffPath]
    split_ifs with hj
    · exact expand_branch_even hsym hvalid_b htight_b hj_lt hj hv_j
    · exact expand_branch_odd hvalid_b htight_b hj_lt (by omega) hv_j
  set rest := st.entries.take idx ++ st.entries.drop (idx + 1)
  set entries' := st.entries.take idx ++ onPath ++ st.entries.drop (idx + 1) ++ offPath
  set extMatch' := Blossom.oddSlotEdges tail ++ st.extMatch
  set st' : PhaseState n := ⟨st.vertexPot, entries', extMatch'⟩
  have hperm_sub := expand_blossom_perm head tail u v j
  obtain ⟨hperm_e, hperm_orig_e⟩ := expandEntries_perm hidx onPath offPath
  have hperm_b : (entries'.map ForestEntry.blossom).Perm
      ((head :: tail).map BlossomSlot.sub ++ rest.map ForestEntry.blossom) :=
    (hperm_e.map ForestEntry.blossom).trans <| by
      rw [List.map_append]
      exact hperm_sub.append_right _
  have hperm_orig : (st.entries.map ForestEntry.blossom).Perm
      (Blossom.node 0 head tail :: rest.map ForestEntry.blossom) := by
    simpa only [hb_eq, List.map_cons] using hperm_orig_e.map ForestEntry.blossom
  have hp' : st'.toDualState.IsPartition := isPartition_expandStep hv hidx hb_eq hperm_b
  have hodd_perm := oddSets_filter_pos_perm_of_unwrap hv.isPart hp' hperm_orig hperm_b
  let d₁ := st.toDualState.toOddSetDual hv.isPart
  let d₂ := st'.toDualState.toOddSetDual hp'
  have hedge_eq : ∀ e, d₂.edgeDual e = d₁.edgeDual e := fun e =>
    (OddSetDual.edgeDual_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm e).symm
  have heff_eq : ∀ x, d₂.effPot x = d₁.effPot x := fun x =>
    (OddSetDual.effPot_eq_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm x).symm
  have hrest_sub : ∀ fe ∈ rest, fe ∈ st.entries := fun fe hfe =>
    hperm_orig_e.symm.subset (List.mem_cons_of_mem _ hfe)
  have hon_pos : 0 < onPath.length := by have := hbs.onOdd; omega
  obtain ⟨hfree_spec, hroot_spec, ⟨p_par, hpar_inv⟩, hexp_nonneg⟩ :=
    expand_entry_invariants hv hidx hb_eq hinner hmatched
      (by simpa [hb_eq, Blossom.base_node] using hpm_child.mem_endpoints_left) hbs
  refine ⟨hp',
    (OddSetDual.isFeasible_iff_of_filter_pos_perm (d₁ := d₁) (d₂ := d₂) rfl hodd_perm _).mp
      hv.feasible,
    expand_extMatch_nodup hv hidx hb_eq, ?_, ?_, ?_, hfree_spec, hroot_spec,
    expand_outerChildSpec hv hidx hb_eq hbs, ?_,
    ⟨p_par, fun fe hfe hnf x hx => heff_eq x ▸ hpar_inv fe hfe hnf x hx⟩,
    hexp_eq ▸ hv.evenExposed,
    fun fe hfe hexp => heff_eq _ ▸ hexp_nonneg fe hfe hexp⟩
  · intro x hx
    rw [endpoints_append, Blossom.endpoints_oddSlotEdges hmatched, List.mem_append] at hx
    rcases hx with htail_x | hext_x
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htail_x
      obtain ⟨fe, hfe_m, hfe_b⟩ := List.mem_map.mp (hperm_b.symm.subset
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hs))))
      exact ⟨fe, hfe_m, congrArg Blossom.base hfe_b⟩
    · obtain ⟨fe, hfe_m, hfe_b⟩ := hv.extBases x hext_x
      by_cases hfe_idx : fe = st.entries[idx]
      · refine ⟨onPath[onPath.length - 1]'(by omega),
          hperm_e.symm.subset (List.mem_append_left _ (List.mem_append_left _
            (List.getElem_mem (by omega)))), ?_⟩
        rw [hbs.onLast hon_pos, ← Blossom.base_node 0 head tail, ← hb_eq, ← hfe_idx, hfe_b]
      · exact ⟨fe, hperm_e.symm.subset (List.mem_append_right _
          ((List.mem_cons.mp (hperm_orig_e.subset hfe_m)).resolve_left hfe_idx)), hfe_b⟩
  · intro e he
    rw [hedge_eq]
    rcases List.mem_append.mp he with he_odd | he_ext
    · exact htight_b e (Blossom.mem_allEdges_of_mem_internalMatching
        (by rw [Blossom.internalMatching_node]; exact List.mem_append_right _ he_odd))
    · exact hv.extTight e he_ext
  · intro fe hfe e he
    rw [hedge_eq]
    rcases List.mem_append.mp (hperm_b.subset (List.mem_map_of_mem hfe)) with hsub | hrest
    · obtain ⟨s, hs, hsb⟩ := List.mem_map.mp hsub
      exact htight_b e (by
        rw [Blossom.allEdges_node, List.mem_append]
        exact Or.inl (List.mem_flatMap.mpr ⟨s, hs, hsb ▸ he⟩))
    · obtain ⟨fe₀, hfe₀, hfe₀_b⟩ := List.mem_map.mp hrest
      exact hv.blossomTight fe₀ (hrest_sub fe₀ hfe₀) e (hfe₀_b ▸ he)
  · intro i hi hin
    obtain ⟨⟨p, hpar_i, j, hj, hj_out, hp1, hp2, htp⟩, hchild⟩ :=
      expand_innerSpec hv hidx hb_eq hinner hpar hbs i hi hin
    exact ⟨⟨p, hpar_i, j, hj, hj_out, hp1, hp2, hedge_eq p ▸ htp⟩, hchild⟩

/-! ### Non-vacuity witnesses -/

/-- Witness on `Fin 6`: expanding a zero-weight triangle blossom `{1, 2, 3}` entered at slot `2`
(even branch) and at slot `1` (odd branch) produces alternating-forest states of length `6`
with preserved `exposedCount` and strictly decreased `potential`. -/
private example :
    let tri : Blossom 6 :=
      Blossom.node 0 ⟨Blossom.leaf 1, ⟨1, 2⟩⟩
        [⟨Blossom.leaf 2, ⟨2, 3⟩⟩, ⟨Blossom.leaf 3, ⟨3, 1⟩⟩]
    let mkState (v : Fin 6) : PhaseState 6 :=
      { vertexPot := fun _ => 0
        entries :=
          [⟨Blossom.leaf 0, .outer, none⟩,
           ⟨tri, .inner, some (0, v)⟩,
           ⟨Blossom.leaf 4, .outer, some (1, 4)⟩,
           ⟨Blossom.leaf 5, .outer, none⟩]
        extMatch := [(1, 4)] }
    ((mkState 3).expandStep 1).entries.length = 6 ∧
    ((mkState 3).expandStep 1).exposedCount = 2 ∧
    ((mkState 3).expandStep 1).potential < (mkState 3).potential ∧
    ((mkState 2).expandStep 1).entries.length = 6 ∧
    ((mkState 2).expandStep 1).exposedCount = 2 ∧
    ((mkState 2).expandStep 1).potential < (mkState 2).potential := by
  simp [expandStep, expandOnPath, expandOffPath, List.findIdx_cons, Blossom.verts_leaf, expandWalk,
    exposedCount, potential, outerVertsCount, nonOuterNonTrivialCount, endpoints,
    Blossom.oddSlotEdges, CycleEdge.toPair, Blossom.base_leaf, Blossom.nonTrivialCount_leaf,
    Blossom.nonTrivialCount_node]

end PhaseState

end Cslib.Algorithms.Lean.Matching
