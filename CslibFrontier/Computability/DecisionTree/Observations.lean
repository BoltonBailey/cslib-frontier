/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves

/-!
# Decision trees from finite observations

An output determined by finitely many Boolean observations has a small decision tree whenever
each nonconstant finite input domain admits a query for one varying observation. Queries may
depend on the current domain. The construction only branches when both answers occur, so its
leaf bound counts attained observation vectors rather than all possible Boolean vectors.

## Main results

* `Cslib.DecisionTree.exists_of_observations`: a tree has depth at most the observation count
  and at most one leaf per attained observation vector.
-/

public section

namespace Cslib.DecisionTree

open Finset

variable {X I Q β : Type*} [Fintype I]

/-- A domain-dependent query for a varying observation yields a tree with no empty branches.
The output need only be constant on observation fibers inside the supplied finite domain. -/
theorem exists_of_observations (S : Finset X) (hS : S.Nonempty)
    (observe : X → I → Bool) (answer : Q → X → Bool) (output : X → β)
    (hout : ∀ x ∈ S, ∀ y ∈ S, observe x = observe y → output x = output y)
    (hquery : ∀ T : Finset X, T ⊆ S → T.Nonempty →
      (∃ x ∈ T, ∃ y ∈ T, observe x ≠ observe y) →
      ∃ (q : Q) (i : I), (∀ x ∈ T, answer q x = observe x i) ∧
        ∀ b : Bool, (T.filter fun x => observe x i = b).Nonempty) :
    ∃ t : DecisionTree Q β, (∀ x ∈ S, t.eval (fun q => answer q x) = output x) ∧
      t.depth ≤ Fintype.card I ∧ t.leafCount ≤ (S.image observe).card := by
  classical
  have build (remaining : Finset I) : ∀ T ⊆ S, T.Nonempty →
      (∀ x ∈ T, ∀ y ∈ T, ∀ i ∉ remaining, observe x i = observe y i) →
      ∃ t : DecisionTree Q β, (∀ x ∈ T, t.eval (fun q => answer q x) = output x) ∧
        t.depth ≤ remaining.card ∧ t.leafCount ≤ (T.image observe).card := by
    induction remaining using Finset.eraseInduction with
    | _ remaining ih =>
      intro T hTS ⟨x₀, hx₀⟩ hfixed
      by_cases hne : ∃ x ∈ T, observe x ≠ observe x₀
      · obtain ⟨x, hx, hne⟩ := hne
        obtain ⟨q, i, hq, hbr⟩ := hquery T hTS ⟨x₀, hx₀⟩ ⟨x, hx, x₀, hx₀, hne⟩
        have hi : i ∈ remaining := by_contra fun hi =>
          (hbr false).elim fun a ha => (hbr true).elim fun b hb => by
            grind [mem_filter.mp ha, mem_filter.mp hb]
        choose tr htr hd hc using fun b => ih i hi _
          ((filter_subset _ _).trans hTS) (hbr b) fun a ha b hb j hj => by
            grind [mem_filter.mp ha, mem_filter.mp hb]
        refine ⟨.node q (tr false) (tr true), fun x hx => by
            cases hb : observe x i <;>
              simpa [hq x hx, hb] using htr (observe x i) x (mem_filter.mpr ⟨hx, rfl⟩),
          (Nat.add_le_add_right (max_le (hd false) (hd true)) 1).trans_eq (card_erase_add_one hi),
          (Nat.add_le_add (hc false) (hc true)).trans_eq ?_⟩
        rw [← filter_image (f := observe) (p := (· i = false)),
          ← filter_image (f := observe) (p := (· i = true))]
        simpa only [Bool.not_eq_false] using
          card_filter_add_card_filter_not (s := T.image observe) (· i = false)
      · exact ⟨.leaf (output x₀), fun x hx =>
          hout x₀ (hTS hx₀) x (hTS hx) (by_contra fun h => hne ⟨x, hx, Ne.symm h⟩),
          Nat.zero_le _, card_pos.mpr ⟨_, mem_image_of_mem _ hx₀⟩⟩
  simpa only [card_univ] using build univ S Subset.rfl hS fun _ _ _ _ i hi => (hi (mem_univ i)).elim

end Cslib.DecisionTree
