/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Hall's theorem on a subset and merging two matchings

A matching from the left side that covers a set `A` exists when every subset of `A` has enough
neighbors (`Cslib.Bipartite.exists_injOn`, from Mathlib's Hall theorem). Two matchings, one that
covers a set `A` on the left and one that covers a set `B` on the right, can be merged into one
matching that covers both and uses only edges of the two (`Cslib.Bipartite.mendelsohn_dulmage`).
The merged matching is found as the greatest fixed point of a monotone map on sets of left
vertices (Mathlib's `OrderHom.gfp`).

The merge is the step in the proof of Theorem 1 of [MendelsohnDulmage1958] (pp. 230–231). That
theorem is stated as an equivalence with two Hall conditions, one for each side; this file states
only the form in which the two matchings are given.

## Main results

* `Cslib.Bipartite.exists_injOn`: Hall's theorem for a matching that covers a given set.
* `Cslib.Bipartite.mendelsohn_dulmage`: two matchings that cover `A` and `B` merge into one
  matching that covers both.

## References

* [N. S. Mendelsohn and A. L. Dulmage, *Some generalizations of the problem of distinct
  representatives*][MendelsohnDulmage1958]
* [P. Hall, *On representatives of subsets*][Hall1935]
* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching], where it
  merges the matchings of the two sides of a pigeonhole graph.
-/

public section

namespace Cslib.Bipartite

open _root_.Finset

variable {L R E : Type*}

/-- Hall's theorem, for a matching that covers a given set `A`. -/
theorem exists_injOn [DecidableEq R] [Nonempty R] (N : L → Finset R) (A : Finset L) (h : ∀ S ⊆ A,
    #S ≤ #(S.biUnion N)) :
    ∃ f : L → R, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ N i := by
  classical
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i : A =>
      N i).1 fun S => by
    have := h (S.image Subtype.val) (image_subset_iff.2 fun i _ => i.property)
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at this
  refine ⟨fun i =>
      if hi : i ∈ A then f ⟨i, hi⟩ else Classical.arbitrary R,
      fun i (hi : i ∈ A) j (hj : j ∈ A) e => ?_,
    fun i hi => by simpa [hi] using hf ⟨i, hi⟩⟩
  simpa [hi, hj, inj.eq_iff] using e

/-- **Merging two matchings**, the step in the proof of Theorem 1 of Mendelsohn and Dulmage (1958):
from a matching `f` that covers `A` and a matching `g` that covers `B`, one can select edges of the
two that form a matching covering both. -/
theorem mendelsohn_dulmage {A : Set L} {B : Set R} {f : L → R} {g : R
    → L} (hf : A.InjOn f) (hg : B.InjOn g) :
    ∃ M : L → R → Prop, (∀ a b, M a b → a ∈ A ∧ f a = b ∨ b ∈ B ∧ g b = a) ∧
      (∀ a b a' b', M a b → M a' b' → (a = a' ↔ b = b')) ∧ (∀ a ∈ A, ∃ b, M a b) ∧ ∀ b ∈ B, ∃ a,
          M a b := by
  -- A set `X` uses `f`, what it misses of `B` uses `g`, and what that misses of `A` must be `X`
  -- again.
  let Φ : (L → Prop) →o (L → Prop) :=
    ⟨fun X a => a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b, fun _ _ h a ha =>
      ⟨ha.1, fun b hb e => (ha.2 b hb e).imp fun _ => And.imp_left (h _)⟩⟩
  set X := OrderHom.gfp Φ
  have hX (a : L) : X a ↔ a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b :=
    (congrFun Φ.isFixedPt_gfp.eq a).symm.to_iff
  refine ⟨fun a b => X a ∧ f a = b ∨ (b ∈ B ∧ ¬∃ a', X a' ∧ f a' = b) ∧ g b = a,
    fun a b =>
        Or.imp (And.imp_left fun h =>
        ((hX a).1 h).1) (And.imp_left And.left), ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rintro a b a' b' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩)
    · exact ⟨congrArg f, hf ((hX _).1 h).1 ((hX _).1 h').1⟩
    · exact iff_of_false (fun e => h'.2 (((hX _).1 h).2 _ h'.1 e.symm)) fun e => h'.2 ⟨_, h, e⟩
    · exact iff_of_false (fun e => h.2 (((hX _).1 h').2 _ h.1 e)) fun e => h.2 ⟨_, h', e.symm⟩
    · exact ⟨hg h.1 h'.1, congrArg g⟩
  · by_contra no
    exact no ⟨f a, .inl ⟨(hX a).2 ⟨ha, fun b hb e =>
        by_contra fun h => no ⟨b, .inr ⟨⟨hb, h⟩, e⟩⟩⟩, rfl⟩⟩
  · by_cases h : ∃ a', X a' ∧ f a' = b
    exacts [h.imp fun _ => .inl, ⟨g b, .inr ⟨⟨hb, h⟩, rfl⟩⟩]

end Cslib.Bipartite
