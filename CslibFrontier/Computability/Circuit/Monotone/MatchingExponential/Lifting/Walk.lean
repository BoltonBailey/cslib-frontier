/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Liar
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Definitions
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# The walk

Suppose that each gate of a circuit is labeled by two narrow DNFs: the vectors `a` that its accepted
inputs may encode, and
the vectors `b` that its rejected inputs may encode. Then we catch the liar. We walk from the output
to an input gate, keeping
a subcube of each label, such that `a + b` agrees with the liar's answers. The circuit may dictate
either summand, and the
other one absorbs the answer.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset

variable {V A Constraint ι : Type} {k : ℕ}

/-- A `k`-DNF is a union of subcubes that fix at most `k` nodes each. -/
def IsDNF (k : ℕ) (D : Set (V → A)) : Prop := ∀ a ∈ D, ∃ T : Finset V, #T ≤ k ∧ cube T a ⊆ D

variable [AddCommGroup A] {Violates : (V → A) → Constraint → Prop}

/-- Labels of the gates as in Lemma 4.4. -/
structure Labeling (Violates : (V → A) → Constraint → Prop) (k : ℕ) (C : MonotoneCircuit ι) where
  /-- The positive label of each gate. -/
  pos : Fin C.size → Set (V → A)
  /-- The negative label of each gate. -/
  neg : Fin C.size → Set (V → A)
  pos_dnf : ∀ g, IsDNF k (pos g)
  neg_dnf : ∀ g, IsDNF k (neg g)
  output : ∀ a, a ∈ pos C.output ∧ a ∈ neg C.output
  or : ∀ g s, C.gate g = .or s → (∀ a ∈ pos g, ∃ g' ∈ s, a ∈ pos g') ∧ ∀ g' ∈ s, neg g ⊆ neg g'
  and : ∀ g s, C.gate g = .and s → (∀ b ∈ neg g, ∃ g' ∈ s, b ∈ neg g') ∧ ∀ g' ∈ s, pos g ⊆ pos g'
  input : ∀ g i, C.gate g = .input i → ∀ a ∈ pos g, ∃ c, ∀ b ∈ neg g, Violates (a + b) c

namespace Liar

/-- The two labels contain subcubes that fix the same `2 k` nodes, and whose sum consists of answers
of the liar. -/
private def Good (H : Liar Violates (4 * k)) (P N : Set (V → A)) : Prop :=
  ∃ T a b, #T ≤ 2 * k ∧ cube T a ⊆ P ∧ cube T b ⊆ N ∧ H.Allows T (a + b)

variable {H : Liar Violates (4 * k)} {P N : Set (V → A)}

private theorem Good.symm : H.Good P N → H.Good N P
  | ⟨T, a, b, small, ha, hb, allowed⟩ => ⟨T, b, a, small, hb, ha, add_comm a b ▸ allowed⟩

/-- One step of the walk: a good OR gate has a good child. -/
private theorem Good.step {G : Type} {s : Set G} {P' N' : G → Set (V → A)} (good : H.Good P N)
    (hP : ∀ g, IsDNF k (P' g))
    (hN : ∀ g, IsDNF k (N' g)) (gate : (∀ a ∈ P, ∃ g ∈ s, a ∈ P' g) ∧ ∀ g ∈ s, N ⊆ N' g) : ∃ g ∈ s,
        H.Good (P' g) (N' g) := by
  classical
  obtain ⟨T, a, b, small, ha, hb, allowed⟩ := good
  obtain ⟨g, child, mem⟩ := gate.1 a (ha (self_mem_cube T a))
  -- The vector `a` lies in a narrow subcube of the child. We ask about its nodes, and `b` absorbs
  -- the answers.
  obtain ⟨S, narrow, hS⟩ := hP g a mem
  have card₁ := card_union_le T S
  obtain ⟨z₁, agrees₁, allowed₁⟩ := H.answer (T ∪ S) allowed subset_union_left (by omega)
  have absorbs : z₁ - a ∈ cube T b := fun u hu => by simp [agrees₁ u hu]
  -- The new `b` lies in a narrow subcube of the child as well. We ask about its nodes, and this
  -- time `a` absorbs the answers.
  obtain ⟨S', narrow', hS'⟩ := hN g _ (gate.2 g child (hb absorbs))
  obtain ⟨z₂, agrees₂, allowed₂⟩ := H.answer (T ∪ S ∪ S') allowed₁ subset_union_left (by
    finset_card)
  -- We forget the nodes that neither subcube fixes.
  refine ⟨g, child, S ∪ S', z₂ - (z₁ - a), z₁ - a, by finset_card, ?_, ?_, ?_⟩
  · exact fun x hx =>
      hS fun u hu => by simp [hx u (mem_union_left _ hu), agrees₂ u (mem_union_right _ hu)]
  · exact fun x hx => hS' fun u hu => hx u (mem_union_right _ hu)
  · exact H.forget allowed₂ (union_subset_union subset_union_right subset_rfl) fun u _ => by simp

/-- **Lemma 4.4.** If the liar can survive while we hold `4 k` answers, then no circuit can be
labeled by `k`-DNFs. -/
theorem no_labeling (H : Liar Violates (4
    * k)) {C : MonotoneCircuit ι} (L : Labeling Violates k C) : False := by
  have start : H.Good (L.pos C.output) (L.neg C.output) :=
    ⟨∅, 0, 0, by simp, fun a _ => (L.output a).1, fun b _ => (L.output b).2, H.start _⟩
  suffices ∀ g, ¬H.Good (L.pos g) (L.neg g) from this _ start
  intro g
  induction g using C.gate_induction with
  | input g i h =>
    rintro ⟨T, a, b, small, ha, hb, allowed⟩
    obtain ⟨c, violated⟩ := L.input g i h a (ha (self_mem_cube T a))
    obtain ⟨z, agrees, satisfied⟩ := H.not_caught c allowed (by omega)
    exact satisfied (by simpa using violated (z - a) (hb fun u hu => by simp [agrees u hu]))
  | or g s h ih =>
    intro good
    obtain ⟨g', child, good'⟩ := good.step L.pos_dnf L.neg_dnf (L.or g s h)
    exact ih g' child good'
  | and g s h ih =>
    intro good
    obtain ⟨g', child, good'⟩ := good.symm.step L.neg_dnf L.pos_dnf (L.and g s h)
    exact ih g' child good'.symm

end Liar

end MonotoneMatching

end Cslib.CryptoNotes
