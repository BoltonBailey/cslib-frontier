/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Hall
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Liar
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# The liar's strategy

The liar claims that all nodes but the closed hole `h₀` are paired off. As in the paper, the liar
maintains Hall's condition for
the small sets of nodes that are not yet matched. We phrase this as follows: for every small set,
the answers can be extended to a
matching that covers it.

The point is that, by expansion, Hall's condition can fail only for a set that is even smaller than
the number of answers.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

variable {A P : Type} {π : A → Perm P} {h₀ : P} {S S' T T' : Finset (P ⊕ P)} {z z' : P ⊕ P
    → A} {M : P ⊕ P → A → Prop}

/-- The matching `M` avoids the closed hole, contains the edges that `z` selects at the other nodes
of `T`, and covers the other
nodes of `S`. -/
structure Explains (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P
    → A) (S : Finset (P ⊕ P))
    (M : P ⊕ P → A → Prop) : Prop extends IsMatching π M where
  avoids : ∀ {u i}, M u i → u ≠ .inr h₀
  contains : ∀ u ∈ T, u ≠ .inr h₀ → M u (z u)
  covers : ∀ u ∈ S, u ≠ .inr h₀ → ∃ i, M u i

private theorem Explains.mono (h : Explains π h₀ T z S M) (hT : T' ⊆ T) (hz : z' ∈ cube T' z)
    (hS : S' ⊆ S) :
    Explains π h₀ T' z' S' M :=
  { h with
    contains := fun u hu ne => hz u hu ▸ h.contains u (hT hu) ne
    covers := fun u hu => h.covers u (hS hu) }

/-- If a matching explains the answers and covers both ends of an edge, then the answers do not show
that the edge is violated. -/
private theorem Explains.not_violates {p : P} {i : A} (h : Explains π h₀ T z S M) (hp : .inl p ∈ S)
    (hh : .inr (π i p) ∈ S) :
    ∃ z' ∈ cube T z, ¬Violates π h₀ z' (p, i) := by
  classical
  let z' (u : P ⊕ P) : A := if hu : ∃ j, M u j then hu.choose else z u
  have selects {u j} (hu : ∃ j, M u j) : z' u = j ↔ M u j := by
    rw [show z' u = hu.choose from dite_eq_left hu]
    exact ⟨fun eq => eq ▸ hu.choose_spec, h.unique hu.choose_spec⟩
  refine ⟨z', fun u hu => ?_, not_not.2 ?_⟩
  · by_cases matched : ∃ j, M u j
    · exact (selects matched).2 (h.contains u hu (h.avoids matched.choose_spec))
    · exact dite_eq_right matched
  · rw [selects (h.covers _ hp Sum.inl_ne_inr)]
    constructor
    · exact fun edge =>
        ⟨fun eq =>
        h.avoids (h.symm edge) (congrArg Sum.inr eq), (selects ⟨i, h.symm edge⟩).2 (h.symm edge)⟩
    · rintro ⟨ne, selected⟩
      simpa [nb] using h.symm ((selects (h.covers _ hh (Sum.inr_injective.ne ne))).1 selected)

variable [DecidableEq P]

/-- The closed hole, the nodes in `T`, and their partners. -/
def taken (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P → A) : Finset (P ⊕ P) :=
  insert (.inr h₀) ((T.erase (.inr h₀)).biUnion fun u => {u, nb π u (z u)})

private theorem mem_taken {w : P ⊕ P} :
    w ∈ taken π h₀ T z ↔ w = .inr h₀ ∨ ∃ u, (u ≠ .inr h₀ ∧ u ∈ T) ∧ (w = u ∨ w = nb π u (z u)) := by
  simp only [taken, mem_insert, mem_biUnion, mem_erase, mem_singleton]

/-- Each answer takes one node of each side. -/
private theorem OnSide.card_inter_taken_le {side : Bool} (hS : OnSide side S) :
    #(S ∩ taken π h₀ T z) ≤ #T + 1 := by
  have : S ∩ taken π h₀ T z ⊆ insert (.inr h₀) (T.image fun u =>
      if u.isLeft = side then u else nb π u (z u)) := by
    intro w hw
    obtain rfl := hS w (mem_inter.1 hw).1
    refine mem_insert.2 ((mem_taken.1 (mem_inter.1 hw).2).imp_right ?_)
    rintro ⟨u, ⟨-, hu⟩, ends⟩
    exact mem_image.2 ⟨u, hu, by
        obtain rfl | rfl := ends <;> simp only [isLeft_nb, Bool.eq_not_self, ite_true, ite_false]⟩
  exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))

/-- A matching that explains the answers pairs the taken nodes with each other. -/
private theorem Explains.nb_mem_taken (h : Explains π h₀ T z S M) {w : P ⊕ P} {i : A} (edge : M w i)
    (hw : w ∈ taken π h₀ T z) :
    nb π w i ∈ taken π h₀ T z := by
  obtain ⟨u, hu, ends⟩ := (mem_taken.1 hw).resolve_left (h.avoids edge)
  have answer := h.contains u hu.2 hu.1
  refine mem_taken.2 (.inr ⟨u, hu, ends.symm.imp ?_ ?_⟩) <;> rintro rfl
  · rw [h.unique edge (h.symm answer)]
    exact nb_involutive _ u
  · rw [h.unique edge answer]

variable [Fintype A] [Nonempty A] [Fintype P]

/-- The answers that the liar gives: for every small set of nodes, they extend to a matching that
covers it. -/
def Plausible (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P → A) : Prop :=
  ∀ S : Finset (P ⊕ P), 9 * #S ≤ Fintype.card P → ∃ M, Explains π h₀ T z S M

/-- **Only very small sets can be an obstacle.** A larger set has, by expansion, enough neighbors
that are not taken. -/
theorem Expands.plausible (h : Expands π) (tiny : ∀ S : Finset (P ⊕ P), 2 * #S ≤ #T → ∃ M,
    Explains π h₀ T z S M) :
    Plausible π h₀ T z := by
  intro S small
  have : Nonempty P := ⟨h₀⟩
  have hall (side S') (hS' : S' ⊆ S ∩ (taken π h₀ T z)ᶜ) (oneSide : OnSide side S') :
      #S' ≤ #(neighborhood π S' ∩ (taken π h₀ T z)ᶜ) := by
    by_cases size : 2 * #S' ≤ #T
    · obtain ⟨M, hM⟩ := tiny S' size
      refine hM.card_le fun u hu => ?_
      have free := mem_compl.1 (mem_inter.1 (hS' hu)).2
      obtain ⟨i, edge⟩ := hM.covers u hu fun closed => free (mem_taken.2 (.inl closed))
      refine ⟨i, edge, mem_compl.2 fun partner => free ?_⟩
      simpa only [nb_involutive i u] using hM.nb_mem_taken (hM.symm edge) partner
    · have := card_le_card (hS'.trans inter_subset_left)
      have expands := h.le_card_neighborhood oneSide (by omega)
      have few : #(neighborhood π S' ∩ taken π h₀ T z) ≤ #T + 1 :=
          oneSide.neighborhood.card_inter_taken_le
      finset_card
  -- Match the taken nodes as the answers say, and the other nodes of `S` by Hall's theorem.
  obtain ⟨M₀, hM₀⟩ := tiny ∅ (Nat.zero_le _)
  obtain ⟨M₁, hM₁, free, covers⟩ := exists_matching_of_hall inter_subset_right hall
  have answers : IsMatching π fun u i => M₀ u i ∧ u ∈ taken π h₀ T z :=
    ⟨fun hu => ⟨hM₀.symm hu.1, hM₀.nb_mem_taken hu.1 hu.2⟩, fun hi hj => hM₀.unique hi.1 hj.1⟩
  refine ⟨_, answers.union hM₁ fun hi hj => mem_compl.1 (free hj) hi.2, ?avoids, ?contains, ?covers⟩
  case avoids =>
    rintro u i (edge | edge)
    exacts [hM₀.avoids edge.1, fun closed => mem_compl.1 (free edge) (mem_taken.2 (.inl closed))]
  case contains =>
      exact fun u hu ne => .inl ⟨hM₀.contains u hu ne, mem_taken.2 (.inr ⟨u, ⟨ne, hu⟩, .inl rfl⟩)⟩
  case covers =>
    intro w hw ne
    by_cases isTaken : w ∈ taken π h₀ T z
    · obtain ⟨u, hu, rfl | rfl⟩ := (mem_taken.1 isTaken).resolve_left ne
      exacts [⟨_, .inl ⟨hM₀.contains _ hu.2 hu.1, isTaken⟩⟩, ⟨_,
          .inl ⟨hM₀.symm (hM₀.contains _ hu.2 hu.1), isTaken⟩⟩]
    · exact (covers w (mem_inter.2 ⟨hw, mem_compl.2 isTaken⟩)).imp fun _ => .inr

/-- **The liar can answer one more question.** If every answer at `u` had an obstacle, then all
these obstacles and `u` would
together form a small set. A matching that covers this set would contain an answer at `u` and cover
its obstacle. -/
theorem Expands.answer_one (h : Expands π) {k : ℕ} (hk : 9 * (Fintype.card A * (2 * k + 1) + 1)
    ≤ Fintype.card P)
    (plausible : Plausible π h₀ T z) {u : P ⊕ P} (new : u ∉ T) (few : #(insert u T) ≤ 4 * k) :
    ∃ i, Plausible π h₀ (insert u T) (Function.update z u i) := by
  by_contra! stuck
  have (i : A) := mt h.plausible (stuck i)
  push Not at this
  choose obstacle tiny blocks using this
  have size : #(insert u (univ.biUnion obstacle)) ≤ Fintype.card A * (2 * k + 1) + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ _ fun i _ =>
        by have := tiny i; omega))
  obtain ⟨M, hM⟩ := plausible (insert u (univ.biUnion obstacle)) (by omega)
  obtain ⟨i, answer⟩ : ∃ i, u ≠ .inr h₀ → M u i := by
    by_cases closed : u = .inr h₀
    · exact ⟨Classical.arbitrary A, fun ne => (ne closed).elim⟩
    · exact (hM.covers u (mem_insert_self _ _) closed).imp fun _ edge _ => edge
  refine blocks i M ⟨hM.toIsMatching, hM.avoids, fun w hw => ?_, fun w hw => ?_⟩
  · obtain rfl | old := mem_insert.1 hw
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem old new)]
      exact hM.contains w old
  · exact hM.covers w (mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_univ _, hw⟩))

/-- **Lemma 4.3.** On an expander, the liar cannot be caught with a small constant fraction of the
answers. -/
theorem Expands.exists_liar (h : Expands π) (h₀ : P) {k : ℕ} (hk : 9 * (Fintype.card A * (2 * k + 1)
    + 1) ≤ Fintype.card P) :
    Nonempty (Liar (Violates π h₀) (4 * k)) := by
  refine ⟨Plausible π h₀, ?start, ?forget, ?answer, ?not_caught⟩
  case start =>
    refine fun z =>
        h.plausible fun S hS => ⟨fun _ _ => False, ⟨id, False.elim⟩, False.elim, by simp, ?_⟩
    obtain rfl : S = ∅ := by simpa using hS
    simp
  case forget =>
      exact fun plausible hT hz S small =>
      (plausible S small).imp fun _ hM => hM.mono hT hz subset_rfl
  case answer =>
    intro T z T' plausible hT
    obtain ⟨E, disjoint, rfl⟩ : ∃ E, Disjoint E T ∧ T' = E ∪ T := ⟨T' \ T, sdiff_disjoint,
        (sdiff_union_of_subset hT).symm⟩
    clear hT
    induction E using Finset.induction with
    | empty => exact fun _ => ⟨z, self_mem_cube T z, by rwa [empty_union]⟩
    | insert u E new ih =>
      rw [disjoint_insert_left] at disjoint
      rw [insert_union]
      intro few
      obtain ⟨z', hz', plausible'⟩ := ih disjoint.2 ((card_le_card (subset_insert _ _)).trans few)
      obtain ⟨i, hi⟩ := h.answer_one hk plausible' (by simp [new, disjoint.1]) few
      exact ⟨_, fun w hw =>
          (Function.update_of_ne (ne_of_mem_of_not_mem hw disjoint.1) _ _).trans (hz' w hw), hi⟩
  case not_caught =>
    rintro T z ⟨p, i⟩ plausible -
    have : 0 < Fintype.card A * (2 * k + 1) := Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)
    obtain ⟨M, hM⟩ := plausible {.inl p, .inr (π i p)} (by rw [card_pair Sum.inl_ne_inr]; omega)
    exact hM.not_violates (by simp) (by simp)

end MonotoneMatching

end Cslib.CryptoNotes
