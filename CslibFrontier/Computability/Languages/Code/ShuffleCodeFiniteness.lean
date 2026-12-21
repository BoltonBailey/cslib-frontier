/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ShuffleCodes
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Languages.Code.Finiteness
import CslibFrontier.Computability.Languages.ContextFreePumping
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.List.Flatten
import Mathlib.Data.Set.Finite.List

/-!
# Finiteness of shuffle codes, and hypercodes as shuffle codes

This module continues `CslibFrontier.Computability.Languages.Code.ShuffleCodes`, which defines the
`iₙ`-, `oₙ`-, `pₙ`- and `sₙ`-codes of Jürgensen and Konstantinidis
[JurgensenKonstantinidis1997, §6] and proves the inclusions of their Fig. 6.1. Here we show that
regular and context-free shuffle codes of large enough index are finite (Theorem 6.2(b)–(d)),
and that the hypercodes are the languages that are `iₙ`-codes for every `n` (definition `(C_h)`).

## Main results

* `Cslib.Language.finite_of_isAntichain_pShuffle_of_isRegular`,
  `Cslib.Language.finite_of_isAntichain_sShuffle_of_isRegular`,
  `Cslib.Language.finite_of_isAntichain_iShuffle_of_isRegular`,
  `Cslib.Language.finite_of_isAntichain_oShuffle_of_isRegular`: over a finite alphabet, every
  regular shuffle code of index `n ≥ 2` (`n ≥ 1` for `oₙ`) is finite (Theorem 6.2(b)).
* `Cslib.Language.finite_of_isAntichain_oShuffle_two_of_isContextFree`,
  `Cslib.Language.finite_of_isAntichain_pShuffle_of_isContextFree`,
  `Cslib.Language.finite_of_isAntichain_sShuffle_of_isContextFree`,
  `Cslib.Language.finite_of_isAntichain_iShuffle_of_isContextFree`,
  `Cslib.Language.finite_of_isAntichain_oShuffle_of_isContextFree`: every context-free
  `o₂`-code, and every context-free shuffle code of index `n ≥ 3` (`n ≥ 2` for `oₙ`), is finite
  (Theorem 6.2(c), (d)). Unlike the regular case, no finiteness assumption on the alphabet is
  needed: a context-free grammar uses only finitely many terminals.
* `Cslib.Language.isHypercode_iff_forall_isAntichain_iShuffle`: hypercodes are exactly the
  languages that are `iₙ`-codes for every `n`, i.e., `D_h = ⋃ₙ D_{iₙ}` (definition `(C_h)`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {α : Type*}

/-! ### Regular shuffle codes (Theorem 6.2(b)) -/

section Regular

variable [Finite α] {L : _root_.Language α} {n : ℕ}

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(b)]** A regular `pₙ`-code with `n ≥ 2` over a
finite alphabet is finite. -/
theorem finite_of_isAntichain_pShuffle_of_isRegular (hn : 2 ≤ n)
    (h : IsAntichain (PShuffle n) (L : Set (List α))) (hL : L.IsRegular) :
    (L : Set (List α)).Finite :=
  (isOutfixFree_of_isAntichain_pShuffle hn h).finite_of_isRegular hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(b)]** A regular `sₙ`-code with `n ≥ 2` over a
finite alphabet is finite. -/
theorem finite_of_isAntichain_sShuffle_of_isRegular (hn : 2 ≤ n)
    (h : IsAntichain (SShuffle n) (L : Set (List α))) (hL : L.IsRegular) :
    (L : Set (List α)).Finite :=
  (isOutfixFree_of_isAntichain_sShuffle hn h).finite_of_isRegular hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(b)]** A regular `iₙ`-code with `n ≥ 2` over a
finite alphabet is finite. -/
theorem finite_of_isAntichain_iShuffle_of_isRegular (hn : 2 ≤ n)
    (h : IsAntichain (IShuffle n) (L : Set (List α))) (hL : L.IsRegular) :
    (L : Set (List α)).Finite :=
  (isOutfixFree_of_isAntichain_iShuffle hn h).finite_of_isRegular hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(a), (b)]** A regular `oₙ`-code with `n ≥ 1` over
a finite alphabet is finite. -/
theorem finite_of_isAntichain_oShuffle_of_isRegular (hn : 1 ≤ n)
    (h : IsAntichain (OShuffle n) (L : Set (List α))) (hL : L.IsRegular) :
    (L : Set (List α)).Finite :=
  (isOutfixFree_of_isAntichain_oShuffle hn h).finite_of_isRegular hL

end Regular

/-! ### Context-free shuffle codes (Theorem 6.2(c), (d)) -/

section ContextFree

variable {L : _root_.Language α} {n : ℕ}

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(c)]** A context-free `o₂`-code is finite: pumping
a long word `u v x y z` down to `u x z` is an `o₂`-insertion. The source assumes a finite
alphabet; this is not needed, since a context-free grammar uses only finitely many terminals. -/
theorem finite_of_isAntichain_oShuffle_two_of_isContextFree
    (h : IsAntichain (OShuffle 2) (L : Set (List α))) (hL : L.IsContextFree) :
    (L : Set (List α)).Finite := by
  obtain ⟨S, hS⟩ : ∃ S : Finset α, ∀ w ∈ L, ∀ a ∈ w, a ∈ S := by
    obtain ⟨g, rfl⟩ := hL
    exact g.exists_finset_terminal
  obtain ⟨p, -, hp⟩ := Cslib.ForMathlib.Language.IsContextFree.pumping_lemma hL
  refine ((List.finite_length_lt S p).image (List.map Subtype.val)).subset fun w hw => ?_
  refine ⟨w.pmap Subtype.mk (hS w hw), List.length_pmap.trans_lt ?_, by simp [List.map_pmap]⟩
  by_contra hlen
  obtain ⟨u, v, x, y, z, rfl, -, hvy, hk⟩ := hp _ hw (by simpa using hlen)
  have h0 := hk 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at h0
  have heq := h.eq h0 hw ⟨u, [(v, x), (y, z)], rfl, by simp, by simp⟩
  have := congrArg List.length heq
  simp only [List.length_append] at this
  exact hvy (List.length_eq_zero_iff.mp (by simp only [List.length_append]; omega))

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(d)]** A context-free `pₙ`-code with `n ≥ 3`
is finite (over any alphabet). -/
theorem finite_of_isAntichain_pShuffle_of_isContextFree (hn : 3 ≤ n)
    (h : IsAntichain (PShuffle n) (L : Set (List α))) (hL : L.IsContextFree) :
    (L : Set (List α)).Finite :=
  finite_of_isAntichain_oShuffle_two_of_isContextFree
    (isAntichain_oShuffle_two_of_pShuffle hn h) hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(d)]** A context-free `sₙ`-code with `n ≥ 3`
is finite (over any alphabet). -/
theorem finite_of_isAntichain_sShuffle_of_isContextFree (hn : 3 ≤ n)
    (h : IsAntichain (SShuffle n) (L : Set (List α))) (hL : L.IsContextFree) :
    (L : Set (List α)).Finite :=
  finite_of_isAntichain_oShuffle_two_of_isContextFree
    (isAntichain_oShuffle_two_of_sShuffle hn h) hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(d)]** A context-free `iₙ`-code with `n ≥ 3`
is finite (over any alphabet). -/
theorem finite_of_isAntichain_iShuffle_of_isContextFree (hn : 3 ≤ n)
    (h : IsAntichain (IShuffle n) (L : Set (List α))) (hL : L.IsContextFree) :
    (L : Set (List α)).Finite :=
  finite_of_isAntichain_oShuffle_two_of_isContextFree
    (isAntichain_oShuffle_two_of_iShuffle hn h) hL

/-- **[JurgensenKonstantinidis1997, Theorem 6.2(c), (d)]** A context-free `oₙ`-code with
`n ≥ 2` is finite (over any alphabet). -/
theorem finite_of_isAntichain_oShuffle_of_isContextFree (hn : 2 ≤ n)
    (h : IsAntichain (OShuffle n) (L : Set (List α))) (hL : L.IsContextFree) :
    (L : Set (List α)).Finite :=
  finite_of_isAntichain_oShuffle_two_of_isContextFree (h.mono fun _ _ huv => huv.mono hn) hL

end ContextFree

/-! ### Hypercodes -/

theorem IShuffle.sublist {n : ℕ} {u v : List α} (h : IShuffle n u v) : u.Sublist v := by
  obtain ⟨v₀, ps, -, rfl, rfl⟩ := h
  exact (List.Sublist.flatMap_right ps fun p _ => List.sublist_append_left p.1 p.2).trans
    (List.sublist_append_right v₀ _)

theorem exists_iShuffle_of_sublist {u v : List α} (h : u.Sublist v) : ∃ n, IShuffle n u v := by
  induction h with
  | slnil => exact ⟨0, [], [], rfl, rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨n, v₀, ps, hl, rfl, rfl⟩ := ih
    exact ⟨n, a :: v₀, ps, hl, rfl, rfl⟩
  | cons_cons a _ ih =>
    obtain ⟨n, v₀, ps, rfl, rfl, rfl⟩ := ih
    exact ⟨ps.length + 1, [], ([a], v₀) :: ps, rfl, by simp, by simp⟩

theorem sublist_iff_exists_iShuffle {u v : List α} : u.Sublist v ↔ ∃ n, IShuffle n u v :=
  ⟨exists_iShuffle_of_sublist, fun ⟨_, h⟩ => h.sublist⟩

/-- **[JurgensenKonstantinidis1997, §6, `(C_h)`]** Hypercodes are exactly the languages that are
`iₙ`-codes for every `n`. -/
theorem isHypercode_iff_forall_isAntichain_iShuffle {L : Set (List α)} :
    IsHypercode L ↔ ∀ n, IsAntichain (IShuffle n) L := by
  constructor
  · exact fun h n u hu v hv hne huv => hne (h u hu v hv huv.sublist)
  · intro h u hu v hv huv
    obtain ⟨n, hn⟩ := exists_iShuffle_of_sublist huv
    exact (h n).eq hu hv hn

end Cslib.Language
