/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.SafeSeparators

/-! # Checked boundary examples for `IsSafeForTreewidth`

1. On the 4-vertex path `0 - 1 - 2 - 3` (`z - a - x - b`), the 2-separator `S = {1, 3}` (`{a, b}`)
   splits `G \ S` into the singleton component `{0}` (whose completed piece is a path of treewidth
   `1`) and the singleton component `{2}` (whose completed piece is a triangle `K₃` of treewidth
   `2`). Because the maximum completed-piece treewidth is `2 > 1 = tw(P₄)`, `S` is a 2-separator
   that is **not** safe for treewidth.
2. On the 4-cycle with a pendant edge (`0 - 1 - 2 - 3 - 0` plus `0 - 4`), vertex `0` is a
   1-separator, while `S = {1, 3}` is an inclusion-minimal 2-separator (`¬ IsGraphSeparator G {1}`
   and `¬ IsGraphSeparator G {3}`), exercising `isSafeForTreewidth_of_card_eq_two` under its
   local inclusion-minimality hypothesis.
-/

namespace CslibFrontierTests.SafeSeparators

open SimpleGraph Cslib.SimpleGraph.TreeDecomposition

/-- The 4-vertex path `0 - 1 - 2 - 3`. -/
public def path4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private instance : DecidableRel path4.Adj := fun u v => by
  unfold path4; dsimp only; infer_instance

private theorem path4_isTree : path4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have h0 : ∀ w : Fin 4, path4.Reachable 0 w := fun w => by
      fin_cases w
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : path4.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact ((SimpleGraph.Adj.reachable (by decide : path4.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : path4.Adj 1 2))).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have he : Fintype.card path4.edgeSet = path4.edgeFinset.card := by
      rw [← Fintype.card_coe path4.edgeFinset]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [he]
    decide

private theorem path4_treewidth_le_one : path4.treewidth ≤ 1 :=
  path4_isTree.treewidth_le_one

/-- On `path4` (`0 - 1 - 2 - 3`), `S = {1, 3}` is a 2-separator that is **not** safe for treewidth,
because completing `S` turns the piece `{1, 2, 3}` into a triangle of treewidth `2 > 1`. -/
public theorem not_isSafeForTreewidth_path4 :
    ¬ IsSafeForTreewidth path4 ({(1 : Fin 4), 3} : Set (Fin 4)) := by
  classical
  intro hsafe
  unfold IsSafeForTreewidth at hsafe
  let S : Set (Fin 4) := {(1 : Fin 4), 3}
  let _ := Fintype.ofFinite (path4.induce Sᶜ).ConnectedComponent
  have h2not : (2 : Fin 4) ∈ Sᶜ := by simp [S]
  let C2 : (path4.induce Sᶜ).ConnectedComponent :=
    (path4.induce Sᶜ).connectedComponentMk ⟨2, h2not⟩
  have hpiece_le : (inducedPlusClique path4 S (Subtype.val '' C2.supp)).treewidth ≤ 1 := by
    have hle_sup := Finset.le_sup
      (f := fun C : (path4.induce Sᶜ).ConnectedComponent =>
        (inducedPlusClique path4 S (Subtype.val '' C.supp)).treewidth)
      (Finset.mem_univ C2)
    exact (hle_sup.trans hsafe.le).trans path4_treewidth_le_one
  set H := inducedPlusClique path4 S (Subtype.val '' C2.supp)
  have h1mem : (1 : Fin 4) ∈ S ∪ Subtype.val '' C2.supp := Or.inl (by simp [S])
  have h2mem : (2 : Fin 4) ∈ S ∪ Subtype.val '' C2.supp :=
    Or.inr ⟨⟨2, h2not⟩, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
  have h3mem : (3 : Fin 4) ∈ S ∪ Subtype.val '' C2.supp := Or.inl (by simp [S])
  let v1 : ↑(S ∪ Subtype.val '' C2.supp) := ⟨1, h1mem⟩
  let v2 : ↑(S ∪ Subtype.val '' C2.supp) := ⟨2, h2mem⟩
  let v3 : ↑(S ∪ Subtype.val '' C2.supp) := ⟨3, h3mem⟩
  have hK3 : H.IsClique ({v1, v2, v3} : Finset _) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl (show path4.Adj 1 2 by decide)
    · exact Or.inr ⟨Or.inl rfl, Or.inr rfl, show (1 : Fin 4) ≠ 3 by decide⟩
    · exact Or.inl (show path4.Adj 2 1 by decide)
    · exact (hxy rfl).elim
    · exact Or.inl (show path4.Adj 2 3 by decide)
    · exact Or.inr ⟨Or.inr rfl, Or.inl rfl, show (3 : Fin 4) ≠ 1 by decide⟩
    · exact Or.inl (show path4.Adj 3 2 by decide)
    · exact (hxy rfl).elim
  have hcard3 : ({v1, v2, v3} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Subtype.ext_iff, v2, v3]
    · simp [Subtype.ext_iff, v1, v2, v3]
  have h3_le : 3 ≤ H.cliqueNum :=
    hcard3 ▸ hK3.card_le_cliqueNum
  have hcl : H.cliqueNum ≤ H.treewidth + 1 := H.cliqueNum_le_treewidth_add_one
  omega

/-- `{1, 3}` is indeed a graph separator of `path4`, separating `0` from `2`. -/
public theorem isGraphSeparator_path4_one_three :
    IsGraphSeparator path4 ({(1 : Fin 4), 3} : Set (Fin 4)) := by
  refine ⟨⟨0, by simp⟩, fun hconn => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
  cases w with
  | @cons _ m _ h0m _ =>
    rcases m with ⟨m, hm⟩
    have hadj : path4.Adj 0 m := h0m
    fin_cases m <;> first | exact absurd hadj (by decide) | exact hm (by simp)

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with a pendant edge `0 - 4`. -/
public def cycle4Pendant : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
  symm := ⟨by intro u v h; tauto⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

private instance : DecidableRel cycle4Pendant.Adj := fun u v => by
  unfold cycle4Pendant; dsimp only; infer_instance

/-- `{0}` is a 1-separator of `cycle4Pendant`, separating the pendant vertex `4` from `2`. -/
public theorem isGraphSeparator_cycle4Pendant_zero :
    IsGraphSeparator cycle4Pendant ({(0 : Fin 5)} : Set (Fin 5)) := by
  refine ⟨⟨4, by simp⟩, fun hconn => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨4, by simp⟩ ⟨2, by simp⟩
  cases w with
  | @cons _ m _ h4m _ =>
    rcases m with ⟨m, hm⟩
    have hadj : cycle4Pendant.Adj 4 m := h4m
    fin_cases m <;> first | exact absurd hadj (by decide) | exact hm (by simp)

/-- `{1, 3}` is a 2-separator of `cycle4Pendant`, separating `2` from `0`. -/
private theorem isGraphSeparator_cycle4Pendant_one_three :
    IsGraphSeparator cycle4Pendant ({(1 : Fin 5), 3} : Set (Fin 5)) := by
  refine ⟨⟨2, by simp⟩, fun hconn => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨2, by simp⟩ ⟨0, by simp⟩
  cases w with
  | @cons _ m _ h2m _ =>
    rcases m with ⟨m, hm⟩
    have hadj : cycle4Pendant.Adj 2 m := h2m
    fin_cases m <;> first | exact absurd hadj (by decide) | exact hm (by simp)

/-- Although `cycle4Pendant` has a 1-separator `{0}`, the inclusion-minimal 2-separator `{1, 3}`
is safe for treewidth by `isSafeForTreewidth_of_card_eq_two`. -/
public theorem isSafeForTreewidth_cycle4Pendant_one_three :
    IsSafeForTreewidth cycle4Pendant ({(1 : Fin 5), 3} : Set (Fin 5)) := by
  have hsafe := isSafeForTreewidth_of_card_eq_two cycle4Pendant ({1, 3} : Finset (Fin 5))
    (by decide) (by simpa using isGraphSeparator_cycle4Pendant_one_three) ?_
  · simpa using hsafe
  · intro x hx hsep
    have hnot : ∀ s : Fin 5, s = 1 ∨ s = 3 →
        (cycle4Pendant.induce ({s} : Set (Fin 5))ᶜ).Connected := by
      rintro s (rfl | rfl)
      · refine { preconnected := fun u v => ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
        have h0 : ∀ w : ↑({(1 : Fin 5)} : Set (Fin 5))ᶜ,
            (cycle4Pendant.induce ({(1 : Fin 5)} : Set (Fin 5))ᶜ).Reachable ⟨0, by simp⟩ w := by
          rintro ⟨w, hw⟩
          fin_cases w
          · exact .refl _
          · exact (hw rfl).elim
          · exact (SimpleGraph.Adj.reachable (show (cycle4Pendant.induce _).Adj ⟨0, by simp⟩
              ⟨3, by simp⟩ from show cycle4Pendant.Adj 0 3 by decide)).trans
              (SimpleGraph.Adj.reachable (show (cycle4Pendant.induce _).Adj ⟨3, by simp⟩
              ⟨2, hw⟩ from show cycle4Pendant.Adj 3 2 by decide))
          · exact SimpleGraph.Adj.reachable (show cycle4Pendant.Adj 0 3 by decide)
          · exact SimpleGraph.Adj.reachable (show cycle4Pendant.Adj 0 4 by decide)
        exact (h0 u).symm.trans (h0 v)
      · refine { preconnected := fun u v => ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
        have h0 : ∀ w : ↑({(3 : Fin 5)} : Set (Fin 5))ᶜ,
            (cycle4Pendant.induce ({(3 : Fin 5)} : Set (Fin 5))ᶜ).Reachable ⟨0, by simp⟩ w := by
          rintro ⟨w, hw⟩
          fin_cases w
          · exact .refl _
          · exact SimpleGraph.Adj.reachable (show cycle4Pendant.Adj 0 1 by decide)
          · exact (SimpleGraph.Adj.reachable (show (cycle4Pendant.induce _).Adj ⟨0, by simp⟩
              ⟨1, by simp⟩ from show cycle4Pendant.Adj 0 1 by decide)).trans
              (SimpleGraph.Adj.reachable (show (cycle4Pendant.induce _).Adj ⟨1, by simp⟩
              ⟨2, hw⟩ from show cycle4Pendant.Adj 1 2 by decide))
          · exact (hw rfl).elim
          · exact SimpleGraph.Adj.reachable (show cycle4Pendant.Adj 0 4 by decide)
        exact (h0 u).symm.trans (h0 v)
    exact hsep.2 (hnot x (by simpa using hx))

end CslibFrontierTests.SafeSeparators
