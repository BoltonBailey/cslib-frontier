/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive

/-!
# Comma-free codes and solid codes

A language `K` of nonempty words is *comma-free* (an intercode of index 1) if no word of `K`
occurs strictly inside a product of two words of `K`: there are no `u₁, u₂, v ∈ K` and nonempty
`w₁, w₂` with `u₁ u₂ = w₁ v w₂`.

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 11.7, p. 592] state that the
class of solid codes is a proper subclass of the class of comma-free codes, hence a proper
subclass of the infix codes and of the languages of primitive words. This module proves:

* solid codes are comma-free (`IsSolid.isCommaFree`), and the inclusion is proper
  over every alphabet with two distinct letters (`isCommaFree_not_isSolid_of_ne`);
* comma-free languages are infix codes (`IsCommaFree.isInfixFree`) whose words are primitive
  (`IsCommaFree.isPrimitive`).

For a finite language, comma-freeness reduces to finitely many offsets through the
characterization `isCommaFree_iff_offset`, which the properness example uses.

## Main definitions

* `Cslib.Language.IsCommaFree`: comma-free languages.

## Main results

* `Cslib.Language.IsSolid.isCommaFree`, `Cslib.Language.isCommaFree_not_isSolid_of_ne`: solid
  codes form a proper subclass of comma-free codes over any alphabet with two distinct letters.
* `Cslib.Language.IsCommaFree.isInfixFree`, `Cslib.Language.IsCommaFree.isPrimitive`: comma-free
  languages are infix codes of primitive words.
* `Cslib.Language.isCommaFree_iff_offset`: a decidable offset characterization.
* `Cslib.Language.isCommaFree_iff_straddle`: comma-free languages are the infix codes of nonempty
  words without straddling occurrences.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.Combinatorics.Words (IsPrimitive)

variable {α : Type*} {K : Set (List α)}

/-- A language of nonempty words is *comma-free* if no word of it occurs strictly inside a
product of two of its words. -/
@[expose] def IsCommaFree (K : Set (List α)) : Prop :=
  [] ∉ K ∧ ∀ u₁ ∈ K, ∀ u₂ ∈ K, ∀ v ∈ K, ∀ w₁ w₂ : List α, w₁ ≠ [] → w₂ ≠ [] →
    u₁ ++ u₂ ≠ w₁ ++ v ++ w₂

/-- A word occurs strictly inside `u` iff it occurs at an offset `i` with `0 < i` and
`i < u.length - v.length`. -/
private theorem exists_strict_infix_iff_offset {u v : List α} :
    (∃ w₁ w₂ : List α, w₁ ≠ [] ∧ w₂ ≠ [] ∧ u = w₁ ++ v ++ w₂) ↔
      ∃ i < u.length - v.length, 0 < i ∧ (u.drop i).take v.length = v := by
  constructor
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    have h₁' := List.length_pos_of_ne_nil h₁
    have h₂' := List.length_pos_of_ne_nil h₂
    refine ⟨w₁.length, by simp; omega, h₁', ?_⟩
    simp [List.drop_left', List.take_left']
  · rintro ⟨i, hlen, hi, hv⟩
    refine ⟨u.take i, u.drop (i + v.length), ?_, ?_, ?_⟩
    · exact List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    · rw [Ne, List.drop_eq_nil_iff]
      omega
    · conv_lhs => rw [← List.take_append_drop i u, ← List.take_append_drop v.length (u.drop i)]
      rw [hv, List.drop_drop, List.append_assoc, Nat.add_comm]

/-- Comma-freeness as a condition on offsets; for a finite language this is decidable. -/
theorem isCommaFree_iff_offset :
    IsCommaFree K ↔ [] ∉ K ∧ ∀ u₁ ∈ K, ∀ u₂ ∈ K, ∀ v ∈ K, ∀ i < (u₁ ++ u₂).length - v.length,
      0 < i → ((u₁ ++ u₂).drop i).take v.length ≠ v := by
  refine and_congr_right fun _ => ?_
  refine forall₂_congr fun u₁ _ => forall₂_congr fun u₂ _ => forall₂_congr fun v _ => ?_
  have := exists_strict_infix_iff_offset (u := u₁ ++ u₂) (v := v)
  constructor
  · intro h i hi h0 heq
    obtain ⟨w₁, w₂, h₁, h₂, he⟩ := this.mpr ⟨i, hi, h0, heq⟩
    exact h w₁ w₂ h₁ h₂ he
  · intro h w₁ w₂ h₁ h₂ he
    obtain ⟨i, hi, h0, heq⟩ := this.mp ⟨w₁, w₂, h₁, h₂, he⟩
    exact h i hi h0 heq

/-- Jürgensen–Konstantinidis, Theorem 11.7: every comma-free language is an infix code. -/
theorem IsCommaFree.isInfixFree (hK : IsCommaFree K) : IsInfixFree K := by
  rintro x hx y hy ⟨s, t, rfl⟩
  have hy' : s ++ x ++ t ≠ [] := fun h => hK.1 (h ▸ hy)
  by_cases hs : s = []
  · subst hs
    by_cases ht : t = []
    · simp [ht]
    · exact (hK.2 _ hy _ hy _ hx _ _ hy' ht (by simp)).elim
  · have hne : t ++ (s ++ x ++ t) ≠ [] := fun h => hy' (List.append_eq_nil_iff.mp h).2
    exact (hK.2 _ hy _ hy _ hx s _ hs hne (by simp)).elim

/-- A language is comma-free iff it is an infix code of nonempty words with no *straddling*
occurrence: no word `v₁ v₂` of it with nonempty halves such that `w₁ v₁` and `v₂ w₂` are words of
it for nonempty `w₁, w₂`. -/
theorem isCommaFree_iff_straddle : IsCommaFree K ↔ [] ∉ K ∧ IsInfixFree K ∧
    ∀ w₁ v₁ v₂ w₂ : List α, w₁ ≠ [] → v₁ ≠ [] → v₂ ≠ [] → w₂ ≠ [] →
      w₁ ++ v₁ ∈ K → v₁ ++ v₂ ∈ K → v₂ ++ w₂ ∉ K := by
  refine ⟨fun hK => ⟨hK.1, hK.isInfixFree, fun w₁ v₁ v₂ w₂ h₁ _ _ h₂ hu₁ hv hu₂ =>
    hK.2 _ hu₁ _ hu₂ _ hv w₁ w₂ h₁ h₂ (by simp)⟩, ?_⟩
  rintro ⟨hε, hinf, hst⟩
  refine ⟨hε, fun u₁ hu₁ u₂ hu₂ v hv w₁ w₂ h₁ h₂ he => ?_⟩
  have h₁' := List.length_pos_of_ne_nil h₁
  have h₂' := List.length_pos_of_ne_nil h₂
  rw [List.append_assoc, List.append_eq_append_iff] at he
  rcases he with ⟨a, rfl, rfl⟩ | ⟨c, rfl, he⟩
  · have := congrArg List.length (hinf v hv _ hu₂ ⟨a, w₂, by simp⟩)
    simp only [List.length_append] at this
    omega
  · rcases List.append_eq_append_iff.mp he with ⟨a, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · have := congrArg List.length (hinf v hv _ hu₁ ⟨w₁, a, by simp⟩)
      simp only [List.length_append] at this
      omega
    · by_cases hc : c = []
      · subst hc
        have := congrArg List.length (hinf _ hv _ hu₂ ⟨[], w₂, by simp⟩)
        simp only [List.length_append, List.length_nil] at this
        omega
      by_cases hd : d = []
      · subst hd
        have := congrArg List.length (hinf _ hv _ hu₁ ⟨w₁, [], by simp⟩)
        simp only [List.length_append, List.length_nil] at this
        omega
      exact hst w₁ c d w₂ h₁ hc hd h₂ hu₁ hv hu₂

/-- Jürgensen–Konstantinidis, Theorem 11.7: every solid code is comma-free. -/
theorem IsSolid.isCommaFree (hK : IsSolid K) : IsCommaFree K :=
  isCommaFree_iff_straddle.mpr ⟨hK.1, hK.2.1, fun w₁ v₁ v₂ _ h₁ h₂ h₃ _ hu hv _ =>
    hK.2.2 w₁ v₁ v₂ h₁ h₂ h₃ hu hv⟩

/-- Jürgensen–Konstantinidis, Theorem 11.7: every word of a comma-free language is primitive. -/
theorem IsCommaFree.isPrimitive (hK : IsCommaFree K) {w : List α} (hw : w ∈ K) :
    IsPrimitive w := by
  refine ⟨List.length_pos_of_ne_nil fun h => hK.1 (h ▸ hw), fun k hk hkl hrot => ?_⟩
  rw [List.rotate_eq_drop_append_take hkl.le] at hrot
  have hx : w.take k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have hy : w.drop k ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
  refine hK.2 w hw w hw w hw (w.take k) (w.drop k) hx hy ?_
  conv_lhs => rw [← List.take_append_drop k w]
  conv_lhs => rw [List.append_assoc, ← List.append_assoc (w.drop k), hrot]
  simp only [List.append_assoc]

/-- Jürgensen–Konstantinidis, Theorem 11.7: the inclusion of solid codes in comma-free codes is
proper over every alphabet with two distinct letters `a ≠ b`: `{aab, abb}` is comma-free but not
solid, as the suffix `ab` of `aab` is a prefix of `abb`. -/
theorem isCommaFree_not_isSolid_of_ne {a b : α} (hab : a ≠ b) :
    IsCommaFree ({[a, a, b], [a, b, b]} : Set (List α)) ∧
      ¬ IsSolid ({[a, a, b], [a, b, b]} : Set (List α)) := by
  refine ⟨isCommaFree_iff_offset.mpr ⟨by simp, ?_⟩, fun h => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    and_intros <;> intro i hi h0 <;>
      obtain rfl | rfl : i = 1 ∨ i = 2 := (by simp at hi; omega) <;> simp [hab, hab.symm]
  · exact h.2.2 [a] [a, b] [b] (by simp) (by simp) (by simp) (by simp) (by simp)

end Cslib.Language
