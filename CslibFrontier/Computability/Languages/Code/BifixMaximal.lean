/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.Code.KraftMaximal
public import Mathlib.Data.List.TFAE

/-!
# Maximal bifix codes

The code classes here are closed under taking subsets. A member is maximal under inclusion
exactly when no new nonempty word can be added while staying in the class. Any proper extension
would supply such a word. Theorem 10.3 assumes an alphabet of size greater than one. The proof
of part (j) below works for any alphabet.

This file adds maximal suffix codes and maximal bifix (biprefix) codes
next to the maximal prefix codes and maximal codes of `KraftMaximal`, and proves the following
results of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §10]:

* Lemma 10.1 for the inclusions `𝓛_b ⊆ 𝓛_p`, `𝓛_b ⊆ 𝓛_s` and `𝓛_b ⊆ 𝓛_code`: a bifix code
  that is maximal as a prefix code, as a suffix code or as a code is a maximal bifix code; in
  particular `(d3) ⇒ (d1)` of Theorem 10.1 holds without the thinness hypothesis.
* Theorem 10.3(j): a maximal bifix code is a maximal prefix code or a maximal suffix code. If a
  nonempty word `u` can be added keeping prefix-freeness and a nonempty word `v` keeping
  suffix-freeness, then `u ++ v` can be added keeping both.

## Main definitions

* `Cslib.Language.IsMaximalSuffixCode`: a suffix-free code (without `[]`) admitting no strict
  suffix-free superset of nonempty words.
* `Cslib.Language.IsMaximalBifixCode`: a biprefix code (without `[]`) admitting no strict
  biprefix superset of nonempty words.

## Main results

* `Cslib.Language.IsMaximalPrefixCode.isMaximalBifixCode`,
  `Cslib.Language.IsMaximalSuffixCode.isMaximalBifixCode`,
  `Cslib.Language.IsMaximalCode.isMaximalBifixCode`: Lemma 10.1 of
  [JurgensenKonstantinidis1997, §10] for bifix codes (in particular yielding Theorem 10.1
  `(d3) ⇒ (d1)` without thinness).
* `Cslib.Language.IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode`:
  Theorem 10.3(j) of [JurgensenKonstantinidis1997, §10].

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- A suffix-free code `C` (not containing `[]`) is *maximal as a suffix code* if no nonempty
word outside `C` can be added while preserving suffix-freeness. -/
@[expose] def IsMaximalSuffixCode (C : Set (List α)) : Prop :=
  IsSuffixFree C ∧ [] ∉ C ∧ ∀ w ∉ C, w ≠ [] → ¬IsSuffixFree (insert w C)

/-- A bifix (biprefix) code `C` (not containing `[]`) is *maximal as a bifix code* if no
nonempty word outside `C` can be added while preserving both prefix- and suffix-freeness. -/
@[expose] def IsMaximalBifixCode (C : Set (List α)) : Prop :=
  IsBiprefix C ∧ [] ∉ C ∧ ∀ w ∉ C, w ≠ [] → ¬IsBiprefix (insert w C)

private theorem reverse_insert' (w : List α) (K : _root_.Language α) :
    _root_.Language.reverse (insert w K) = insert w.reverse K.reverse :=
  Set.ext fun _ => Set.mem_insert_iff.trans (or_congr_left List.reverse_eq_iff)

/-- Maximal suffix codes are dual to maximal prefix codes under language reversal. -/
theorem isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse (C : _root_.Language α) :
    IsMaximalSuffixCode C ↔ IsMaximalPrefixCode C.reverse := by
  have hmem (w : List α) : w.reverse ∈ C.reverse ↔ w ∈ C := by
    rw [_root_.Language.mem_reverse, List.reverse_reverse]
  have hsf (w : List α) : IsSuffixFree (insert w C) ↔ IsPrefixFree (insert w.reverse C.reverse) :=
    (isSuffixFree_iff_isPrefixFree_reverse _).trans (Iff.of_eq (congrArg _ (reverse_insert' w C)))
  refine ⟨fun ⟨hs, h0, hmax⟩ => ⟨(isSuffixFree_iff_isPrefixFree_reverse C).mp hs,
    fun h => h0 (_root_.Language.mem_reverse.mp h), fun w hw hw0 hpf => ?_⟩,
    fun ⟨hp, h0, hmax⟩ => ⟨(isSuffixFree_iff_isPrefixFree_reverse C).mpr hp,
    fun h => h0 ((hmem []).mpr h), fun w hw hw0 hs => hmax w.reverse (mt (hmem w).mp hw)
      (by simpa using hw0) ((hsf w).mp hs)⟩⟩
  refine hmax w.reverse (fun h => hw ?_) (by simpa using hw0) ((hsf _).mpr ?_)
  · exact _root_.Language.mem_reverse.mpr h
  · simpa using hpf

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal prefix code
is a maximal bifix code. -/
theorem IsMaximalPrefixCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalPrefixCode C)
    (hs : IsSuffixFree C) : IsMaximalBifixCode C :=
  ⟨⟨h.1, hs⟩, h.2.1, fun w hw hne hb => h.2.2 w hw hne hb.1⟩

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal suffix code
is a maximal bifix code. -/
theorem IsMaximalSuffixCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalSuffixCode C)
    (hp : IsPrefixFree C) : IsMaximalBifixCode C :=
  ⟨⟨hp, h.1⟩, h.2.1, fun w hw hne hb => h.2.2 w hw hne hb.2⟩

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A bifix code which is a maximal code is a
maximal bifix code. -/
theorem IsMaximalCode.isMaximalBifixCode {C : Set (List α)} (h : IsMaximalCode C)
    (hb : IsBiprefix C) : IsMaximalBifixCode C :=
  ⟨hb, h.1.epsilon_notMem, fun w hw hne hb' =>
    h.2 w hw (hb'.1.isUniquelyDecodable (by
      rintro (h0 | h0)
      exacts [hne h0.symm, h.1.epsilon_notMem h0]))⟩

private theorem isPrefixFree_insert_append {C : Set (List α)} {u : List α} (v : List α)
    (hu : IsPrefixFree (insert u C)) (huC : u ∉ C) : IsPrefixFree (insert (u ++ v) C) := by
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact absurd (hu u (Or.inl rfl) y (Or.inr hy)
      ((List.prefix_append u v).trans hxy) ▸ hy) huC
  · rcases List.prefix_or_prefix_of_prefix hxy (List.prefix_append u v) with h | h
    · exact absurd (hu x (Or.inr hx) u (Or.inl rfl) h ▸ hx) huC
    · exact absurd ((hu u (Or.inl rfl) x (Or.inr hx) h).symm ▸ hx) huC
  · exact hu x (Or.inr hx) y (Or.inr hy) hxy

private theorem isSuffixFree_insert_append {C : Set (List α)} {v : List α} (u : List α)
    (hv : IsSuffixFree (insert v C)) (hvC : v ∉ C) : IsSuffixFree (insert (u ++ v) C) := by
  refine (isSuffixFree_iff_isPrefixFree_reverse (insert (u ++ v) C)).mpr ?_
  rw [show _root_.Language.reverse (insert (u ++ v) C) = _ from reverse_insert' (u ++ v) C,
    List.reverse_append]
  exact isPrefixFree_insert_append u.reverse
    (reverse_insert' v C ▸ (isSuffixFree_iff_isPrefixFree_reverse (insert v C)).mp hv)
    (fun h => hvC (List.reverse_reverse v ▸ h))

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(j)]** A maximal bifix code is a maximal prefix
code or a maximal suffix code. -/
theorem IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode {C : Set (List α)}
    (h : IsMaximalBifixCode C) : IsMaximalPrefixCode C ∨ IsMaximalSuffixCode C := by
  obtain ⟨⟨hp, hs⟩, hnil, hmax⟩ := h
  by_contra hcon
  simp only [not_or, IsMaximalPrefixCode, IsMaximalSuffixCode, hp, hs, hnil, not_false_eq_true,
    true_and, not_forall, not_not] at hcon
  obtain ⟨⟨u, huC, hu0, hu⟩, ⟨v, hvC, -, hv⟩⟩ := hcon
  refine hmax (u ++ v) (fun huv => huC ?_) (by simp [hu0])
    ⟨isPrefixFree_insert_append v hu huC, isSuffixFree_insert_append u hv hvC⟩
  rwa [hu u (Or.inl rfl) (u ++ v) (Or.inr huv) (List.prefix_append u v)]

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** A suffix code which is a maximal code is a
maximal suffix code. -/
theorem IsMaximalCode.isMaximalSuffixCode_of_isSuffixFree {C : Set (List α)}
    (h : IsMaximalCode C) (hs : IsSuffixFree C) : IsMaximalSuffixCode C :=
  ⟨hs, h.1.epsilon_notMem, fun w hw hw0 hsf =>
    h.2 w hw (hsf.isUniquelyDecodable (by
      rintro (h0 | h0)
      exacts [hw0 h0.symm, h.1.epsilon_notMem h0]))⟩

/-- A finite maximal suffix code is a maximal code: its reversal is a finite maximal prefix
code. -/
private theorem IsMaximalSuffixCode.isMaximalCode_of_finset {S : Finset (List α)}
    (h : IsMaximalSuffixCode (S : Set (List α))) : IsMaximalCode (S : Set (List α)) := by
  classical
  have hrev : ((S.image List.reverse : Finset (List α)) : Set (List α)) =
      _root_.Language.reverse (S : Set (List α)) := by
    ext w
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxw⟩ =>
      _root_.Language.mem_reverse.mpr (by rwa [← hxw, List.reverse_reverse]),
      fun hw => ⟨w.reverse, _root_.Language.mem_reverse.mp hw, List.reverse_reverse w⟩⟩
  have hp := (isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode.mp
    (hrev ▸ (isMaximalSuffixCode_iff_isMaximalPrefixCode_reverse _).mp h)).2
  rw [hrev] at hp
  refine ⟨(isUniquelyDecodable_reverse_iff _).mp hp.1, fun w hw hins => hp.2 w.reverse
    (fun h' => hw (List.reverse_reverse w ▸ _root_.Language.mem_reverse.mp h')) ?_⟩
  exact reverse_insert' w (S : Set (List α)) ▸ hins.reverse

/-- **[JurgensenKonstantinidis1997, Theorem 10.1(d)]** for finite languages, over any alphabet:
for a finite language `S`, the following are equivalent: (d1) `S` is a maximal bifix code;
(d2) `S` is a bifix code and a maximal code; (d3) `S` is a maximal prefix code and a maximal
suffix code. (The source states this for thin languages over an alphabet with at least two
letters.) -/
theorem tfae_isMaximalBifixCode (S : Finset (List α)) :
    List.TFAE [IsMaximalBifixCode (S : Set (List α)),
      IsBiprefix (S : Set (List α)) ∧ IsMaximalCode (S : Set (List α)),
      IsMaximalPrefixCode (S : Set (List α)) ∧ IsMaximalSuffixCode (S : Set (List α))] := by
  tfae_have 1 → 2 := fun h => ⟨h.1, h.isMaximalPrefixCode_or_isMaximalSuffixCode.elim
    (fun hp => (isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode.mp hp).2)
    IsMaximalSuffixCode.isMaximalCode_of_finset⟩
  tfae_have 2 → 3 := fun ⟨hb, h⟩ => ⟨h.isMaximalPrefixCode_of_isPrefixFree hb.1,
    h.isMaximalSuffixCode_of_isSuffixFree hb.2⟩
  tfae_have 3 → 1 := fun ⟨hp, hs⟩ => hp.isMaximalBifixCode hs.1
  tfae_finish

end Cslib.Language
