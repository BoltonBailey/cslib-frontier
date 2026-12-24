/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Pigeons
import CslibFrontier.Foundations.Combinatorics.MendelsohnDulmage
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Matchings of pigeons and holes

Expansion and Hall's theorem, in a form that treats the two sides alike.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

variable {A P : Type} {π : A → Perm P}

theorem nb_involutive (i : A) : Function.Involutive (nb π · i) := by
  rintro (p | h) <;> simp [nb]

theorem isLeft_nb (u : P ⊕ P) (i : A) : (nb π u i).isLeft = !u.isLeft := by
  cases u <;> rfl

/-- A matching. `M u i` says that it contains the edge of color `i` at the node `u`. -/
structure IsMatching (π : A → Perm P) (M : P ⊕ P → A → Prop) : Prop where
  symm : ∀ {u i}, M u i → M (nb π u i) i
  unique : ∀ {u i j}, M u i → M u j → i = j

theorem IsMatching.union {M M' : P ⊕ P → A → Prop} (h : IsMatching π M) (h' : IsMatching π M')
    (disjoint : ∀ {u i j}, M u i → ¬M' u j) : IsMatching π fun u i => M u i ∨ M' u i where
  symm := Or.imp h.symm h'.symm
  unique := by
    rintro u i j (hi | hi) (hj | hj)
    exacts [h.unique hi hj, (disjoint hi hj).elim, (disjoint hj hi).elim, h'.unique hi hj]

/-- The nodes in `S` are all pigeons (if `side` is true) or all holes. -/
def OnSide (side : Bool) (S : Finset (P ⊕ P)) : Prop := ∀ u ∈ S, u.isLeft = side

variable [Fintype A] [DecidableEq P] {S F : Finset (P ⊕ P)} {side : Bool}

/-- The nodes that have a neighbor in `S`. -/
def neighborhood (π : A → Perm P) (S : Finset (P ⊕ P)) : Finset (P ⊕ P) := S.biUnion fun u =>
    univ.image (nb π u)

private theorem mem_neighborhood {w : P ⊕ P} :
    w ∈ neighborhood π S ↔ ∃ u ∈ S, ∃ i, nb π u i = w := by
  simp only [neighborhood, mem_biUnion, mem_image, mem_univ, true_and]

theorem OnSide.neighborhood (h : OnSide side S) : OnSide (!side) (neighborhood π S) := fun w hw =>
    by
  obtain ⟨u, hu, i, rfl⟩ := mem_neighborhood.1 hw
  rw [isLeft_nb, h u hu]

theorem Expands.le_card_neighborhood [Fintype P] (h : Expands π) (hS : OnSide side S) (small : 9
    * #S ≤ Fintype.card P) :
    3 * #S ≤ #(neighborhood π S) := by
  cases side
  · obtain ⟨T, rfl⟩ : ∃ T : Finset P, S = T.map .inr :=
      ⟨S.toRight, by ext (p | p); exacts [by simpa using hS (.inl p), by simp]⟩
    rw [card_map] at small ⊢
    have expands : 3 * #T ≤ #(_root_.Cslib.Bipartite.neighbors (fun h p => ∃ i, π i p = h) T) := by
      exact_mod_cast h.2 T ((Nat.le_div_iff_mul_le (by norm_num)).2 (by omega))
    refine expands.trans (card_le_card_of_injOn .inl (fun p hp => ?_) Sum.inl_injective.injOn)
    simp only [mem_coe, _root_.Cslib.Bipartite.mem_neighbors] at hp
    obtain ⟨_, hh, i, rfl⟩ := hp
    exact mem_neighborhood.2 ⟨.inr (π i p), mem_map_of_mem _ hh, i, by simp [nb]⟩
  · obtain ⟨T, rfl⟩ : ∃ T : Finset P, S = T.map .inl :=
      ⟨S.toLeft, by ext (p | p); exacts [by simp, by simpa using hS (.inr p)]⟩
    rw [card_map] at small ⊢
    have expands : 3 * #T ≤ #(_root_.Cslib.Bipartite.neighbors (fun p h => ∃ i, π i p = h) T) := by
      exact_mod_cast h.1 T ((Nat.le_div_iff_mul_le (by norm_num)).2 (by omega))
    refine expands.trans (card_le_card_of_injOn .inr (fun p hp => ?_) Sum.inr_injective.injOn)
    simp only [mem_coe, _root_.Cslib.Bipartite.mem_neighbors] at hp
    obtain ⟨p', hp', i, rfl⟩ := hp
    exact mem_neighborhood.2 ⟨.inl p', mem_map_of_mem _ hp', i, rfl⟩

/-- A set that is matched into `F` has at least as many neighbors in `F` as elements. -/
theorem IsMatching.card_le [Nonempty A] {M : P ⊕ P → A → Prop} (hM : IsMatching π M)
    (matched : ∀ u ∈ S, ∃ i, M u i ∧ nb π u i ∈ F) : #S ≤ #(neighborhood π S ∩ F) := by
  choose! color inM inF using matched
  refine card_le_card_of_injOn (fun u =>
      nb π u (color u)) (fun u hu => ?_) fun u hu u' hu' same => ?_
  · exact mem_inter.2 ⟨mem_neighborhood.2 ⟨u, hu, _, rfl⟩, inF u hu⟩
  · replace same : nb π u (color u) = nb π u' (color u') := same
    have : color u = color u' := hM.unique (same ▸ hM.symm (inM u hu)) (hM.symm (inM u' hu'))
    rw [this] at same
    exact (nb_involutive _).injective same

/-- If Hall's condition holds for the pigeons in `S` and for the holes in `S`, with neighbors in
`F`, then a matching inside `F` covers `S`. Hall's theorem gives a matching for each side, and the
merge step of Mendelsohn and Dulmage combines the two. -/
theorem exists_matching_of_hall [Nonempty A] [Nonempty P] (hSF : S ⊆ F)
    (hall : ∀ side, ∀ S' ⊆ S, OnSide side S' → #S' ≤ #(neighborhood π S' ∩ F)) :
    ∃ M, IsMatching π M ∧ (∀ {u i}, M u i → u ∈ F) ∧ ∀ u ∈ S, ∃ i, M u i := by
  have oneSide (side : Bool) :=
    _root_.Cslib.Bipartite.exists_injOn (fun u =>
        univ.image (nb π u) ∩ F) {u ∈ S | u.isLeft = side} fun S' hS' => by
      rw [← biUnion_inter]
      exact hall side S' (hS'.trans (filter_subset _ _)) fun u hu => (mem_filter.1 (hS' hu)).2
  choose partner injective adjacent using oneSide
  obtain ⟨R, origin, oneToOne, coversPigeons, coversHoles⟩ :=
      _root_.Cslib.Bipartite.mendelsohn_dulmage (injective true) (injective false)
  simp only [mem_coe, mem_filter, mem_inter, mem_image, mem_univ,
      true_and] at adjacent origin coversPigeons coversHoles
  -- Each pair in `R` consists of a pigeon and an adjacent hole, both in `F`.
  have edge (a b) (hab : R a b) : ∃ i, nb π a i = b ∧ a.isLeft = true ∧ a ∈ F ∧ b ∈ F := by
    obtain ⟨ha, rfl⟩ | ⟨hb, rfl⟩ := origin a b hab
    · obtain ⟨⟨i, hi⟩, hF⟩ := adjacent true a ha
      exact ⟨i, hi, ha.2, hSF ha.1, hF⟩
    · obtain ⟨⟨i, hi⟩, hF⟩ := adjacent false b hb
      exact ⟨i, by
          rw [← hi]; exact nb_involutive i b, by rw [← hi, isLeft_nb, hb.2]; rfl, hF, hSF hb.1⟩
  choose! color joins pigeon inF inF' using edge
  have hole (a b) (hab : R a b) : b.isLeft ≠ true := by
      rw [← joins a b hab, isLeft_nb, pigeon a b hab]; decide
  refine ⟨fun u i => ∃ a b, R a b ∧ i = color a b ∧ (u = a ∨ u = b), ⟨?_, ?_⟩, ?_, fun u hu => ?_⟩
  · rintro u _ ⟨a, b, hab, rfl, ends⟩
    refine ⟨a, b, hab, rfl, ends.symm.imp ?_ ?_⟩ <;> rintro rfl
    exacts [(nb_involutive _).eq_iff.2 (joins a u hab).symm, joins u b hab]
  · rintro u _ _ ⟨a, b, hab, rfl, rfl | rfl⟩ ⟨a', b', hab', rfl, rfl | rfl⟩
    · rw [(oneToOne _ _ _ _ hab hab').1 rfl]
    · exact (hole _ _ hab' (pigeon _ _ hab)).elim
    · exact (hole _ _ hab (pigeon _ _ hab')).elim
    · rw [(oneToOne _ _ _ _ hab hab').2 rfl]
  · rintro u _ ⟨a, b, hab, rfl, rfl | rfl⟩
    exacts [inF _ _ hab, inF' _ _ hab]
  · cases side : u.isLeft
    · obtain ⟨a, hab⟩ := coversHoles u ⟨hu, side⟩
      exact ⟨_, a, u, hab, rfl, .inr rfl⟩
    · obtain ⟨b, hab⟩ := coversPigeons u ⟨hu, side⟩
      exact ⟨_, u, b, hab, rfl, .inl rfl⟩

end MonotoneMatching

end Cslib.CryptoNotes
