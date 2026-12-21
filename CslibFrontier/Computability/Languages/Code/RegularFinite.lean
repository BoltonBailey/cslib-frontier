/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.NCodes
public import CslibFrontier.Computability.Languages.Code.RegularOutfix
public import CslibFrontier.Computability.Languages.Code.ShuffleCodes
public import CslibFrontier.Computability.Languages.SardinasPatterson
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Vector
import CslibFrontier.Computability.Languages.Code.Finiteness

/-!
# Table 9.1 rows decided by finite checks

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists

* the `n`-codes (`L_{n-code}`) as decidable for finite languages;
* the hypercodes (`L_h`) as "always" decidable, with the remark "always finite";
* the shuffle codes of index `n > 1` (`L_{pₙ}`, `L_{iₙ}`, `L_{oₙ}`, `L_{sₙ}`) as decidable for
  regular languages, with the remark "regular implies finite".

This module turns these remarks into computable decision procedures. A finite set of words is an
`n`-code iff each of its subsets with at most `n` elements passes the Sardinas–Patterson test.
For a DFA `M`, all classes of the last two rows consist of outfix-free languages, and an
outfix-free `M.accepts` consists of words shorter than the number of states of `M` (a
pumping argument; cf. Theorem 6.2(a), p. 553, which states finiteness and refers to [50] for the
proof). Such a language equals the finite set `shortAccepts M` of its words of
that length, so the procedure first decides outfix-freeness (`instDecidableIsOutfixFreeAccepts`)
and then checks the class on `shortAccepts M`. The shuffle relations `PShuffle n` and friends are
made decidable by recursion on `n`, splitting off the first inserted block.

The predicates admit `{[]}`; for the table's convention of codes in `X⁺`, also require
`M.start ∉ M.accept`. The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997,
p. 522]; the results here hold for every finite alphabet. The table states decidability only;
the procedures are not taken from the source.

## Main definitions

* `Cslib.Language.shortAccepts`: the words of `M.accepts` shorter than the number of states.

## Main results

* `Cslib.Language.isNCode_coe_iff_forall_powerset` and
  `Cslib.Language.instDecidableIsNCodeFinset`: the `n`-code property of a finite language.
* `Cslib.Language.coe_shortAccepts_of_isOutfixFree`: an outfix-free DFA language is
  `shortAccepts M`; `Cslib.Language.iff_isOutfixFree_and_shortAccepts` transfers a property that
  implies outfix-freeness to `shortAccepts M`.
* `Cslib.Language.pShuffle_succ_iff`, `Cslib.Language.sShuffle_succ_iff`,
  `Cslib.Language.iShuffle_iff_exists_drop`, `Cslib.Language.oShuffle_iff_exists_take_drop` and
  the instances `instDecidablePShuffle`, `instDecidableSShuffle`, `instDecidableIShuffle`,
  `instDecidableOShuffle`: decidability of the shuffle relations.
* `Cslib.Language.instDecidableIsHypercodeAccepts`,
  `Cslib.Language.instDecidableIsAntichainPShuffleAccepts`,
  `Cslib.Language.instDecidableIsAntichainSShuffleAccepts`,
  `Cslib.Language.instDecidableIsAntichainIShuffleAccepts`,
  `Cslib.Language.instDecidableIsAntichainOShuffleAccepts`: the regular decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-! ### `n`-codes of a finite language -/

/-- A finite language is an `n`-code iff each of its subsets with at most `n` elements is a
code. -/
theorem isNCode_coe_iff_forall_powerset {n : ℕ} {S : Finset (List α)} :
    IsNCode n (S : Set (List α)) ↔
      ∀ F ∈ S.powerset, F.card ≤ n → IsUniquelyDecodable (F : Set (List α)) := by
  simp only [Finset.mem_powerset, IsNCode, Finset.coe_subset]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a finite language is an
`n`-code: check every subset with at most `n` elements with the Sardinas–Patterson procedure. -/
instance instDecidableIsNCodeFinset [DecidableEq α] (n : ℕ) (S : Finset (List α)) :
    Decidable (IsNCode n (S : Set (List α))) :=
  decidable_of_iff _ isNCode_coe_iff_forall_powerset.symm

/-! ### Decidability of the shuffle relations -/

theorem pShuffle_zero_iff {u v : List α} : PShuffle 0 u v ↔ u = [] ∧ v = [] := by
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    rw [List.length_eq_zero_iff.mp hps]
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, rfl⟩

theorem sShuffle_zero_iff {u v : List α} : SShuffle 0 u v ↔ u = [] ∧ v = [] := by
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    rw [List.length_eq_zero_iff.mp hps]
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, rfl⟩

/-- `v = u₁ v₁ ⋯ uₙ₊₁ vₙ₊₁` for `u = u₁ ⋯ uₙ₊₁` iff `u` and `v` start with a common `u₁` of length
`i`, and after skipping `u₁` in `u` and `u₁ v₁` (of length `i + j`) in `v` the rest is a
`PShuffle n` pair. -/
theorem pShuffle_succ_iff {n : ℕ} {u v : List α} :
    PShuffle (n + 1) u v ↔ ∃ i < u.length + 1, ∃ j < v.length + 1,
      u.take i = v.take i ∧ PShuffle n (u.drop i) (v.drop (i + j)) := by
  constructor
  · rintro ⟨_ | ⟨⟨a, b⟩, qs⟩, hps, rfl, rfl⟩
    · simp at hps
    refine ⟨a.length, by simp; omega, b.length, by simp; omega, by simp, qs, by simpa using hps,
      ?_, ?_⟩
    · simp
    · simp
  · rintro ⟨i, -, j, -, ht, qs, hqs, hu, hv⟩
    refine ⟨(u.take i, (v.drop i).take j) :: qs, by simpa using hqs, ?_, ?_⟩
    · simp [← hu]
    · rw [weave_cons, ← hv, ht, List.append_assoc, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]

/-- `v = v₁ u₁ ⋯ vₙ₊₁ uₙ₊₁` for `u = u₁ ⋯ uₙ₊₁` iff, after skipping some `v₁` of length `i` in `v`,
`u` and the rest of `v` start with a common `u₁` of length `j`, and after skipping `u₁` in `u` and
`v₁ u₁` in `v` the rest is an `SShuffle n` pair. -/
theorem sShuffle_succ_iff {n : ℕ} {u v : List α} :
    SShuffle (n + 1) u v ↔ ∃ i < v.length + 1, ∃ j < u.length + 1,
      u.take j = (v.drop i).take j ∧ SShuffle n (u.drop j) (v.drop (i + j)) := by
  constructor
  · rintro ⟨_ | ⟨⟨b, a⟩, qs⟩, hps, rfl, rfl⟩
    · simp at hps
    refine ⟨b.length, by simp; omega, a.length, by simp; omega, by simp, qs,
      by simpa using hps, ?_, ?_⟩
    · simp
    · simp
  · rintro ⟨i, -, j, -, ht, qs, hqs, hu, hv⟩
    refine ⟨(v.take i, u.take j) :: qs, by simpa using hqs, ?_, ?_⟩
    · simp [← hu]
    · rw [weave_cons, ← hv, ht, List.append_assoc, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]

/-- `v = v₀ u₁ v₁ ⋯ uₙ vₙ` for `u = u₁ ⋯ uₙ` iff dropping some prefix `v₀` of `v` leaves a
`PShuffle n` pair. -/
theorem iShuffle_iff_exists_drop {n : ℕ} {u v : List α} :
    IShuffle n u v ↔ ∃ i < v.length + 1, PShuffle n u (v.drop i) := by
  constructor
  · rintro ⟨v₀, ps, hps, rfl, rfl⟩
    exact ⟨v₀.length, by simp; omega, ps, hps, rfl, by simp⟩
  · rintro ⟨i, -, ps, hps, rfl, hv⟩
    exact ⟨v.take i, ps, hps, rfl, by rw [← hv, List.take_append_drop]⟩

/-- `v = u₀ v₁ u₁ ⋯ vₙ uₙ` for `u = u₀ u₁ ⋯ uₙ` iff `u` and `v` start with a common `u₀` and the
rests form an `SShuffle n` pair. -/
theorem oShuffle_iff_exists_take_drop {n : ℕ} {u v : List α} :
    OShuffle n u v ↔ ∃ i < u.length + 1, u.take i = v.take i ∧
      SShuffle n (u.drop i) (v.drop i) := by
  constructor
  · rintro ⟨u₀, ps, hps, rfl, rfl⟩
    exact ⟨u₀.length, by simp; omega, by simp, ps, hps, by simp, by simp⟩
  · rintro ⟨i, -, ht, ps, hps, hu, hv⟩
    refine ⟨u.take i, ps, hps, by rw [← hu, List.take_append_drop], ?_⟩
    rw [← hv, ht, List.take_append_drop]

variable [DecidableEq α]

instance instDecidablePShuffle : (n : ℕ) → (u v : List α) → Decidable (PShuffle n u v)
  | 0, _, _ => decidable_of_iff _ pShuffle_zero_iff.symm
  | n + 1, _, _ =>
    haveI : ∀ u v : List α, Decidable (PShuffle n u v) := instDecidablePShuffle n
    decidable_of_iff _ pShuffle_succ_iff.symm

instance instDecidableSShuffle : (n : ℕ) → (u v : List α) → Decidable (SShuffle n u v)
  | 0, _, _ => decidable_of_iff _ sShuffle_zero_iff.symm
  | n + 1, _, _ =>
    haveI : ∀ u v : List α, Decidable (SShuffle n u v) := instDecidableSShuffle n
    decidable_of_iff _ sShuffle_succ_iff.symm

instance instDecidableIShuffle (n : ℕ) (u v : List α) : Decidable (IShuffle n u v) :=
  decidable_of_iff _ iShuffle_iff_exists_drop.symm

instance instDecidableOShuffle (n : ℕ) (u v : List α) : Decidable (OShuffle n u v) :=
  decidable_of_iff _ oShuffle_iff_exists_take_drop.symm

/-! ### Outfix-free DFA languages are finite sets of short words -/

variable {σ : Type*} [Fintype α] [Fintype σ] (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- The words accepted by `M` that are shorter than the number of states of `M`. -/
@[expose] def shortAccepts : Finset (List α) :=
  (Finset.range (Fintype.card σ)).biUnion fun k =>
    ({x : List.Vector α k | M.eval x.toList ∈ M.accept} : Finset _).image List.Vector.toList

theorem mem_shortAccepts {x : List α} :
    x ∈ shortAccepts M ↔ x ∈ M.accepts ∧ x.length < Fintype.card σ := by
  simp only [shortAccepts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, y, hy, rfl⟩
    exact ⟨hy, by simpa using hk⟩
  · rintro ⟨hx, hlen⟩
    exact ⟨x.length, hlen, ⟨x, rfl⟩, hx, rfl⟩

/-- An outfix-free language accepted by `M` is the finite set `shortAccepts M`, by a pumping
argument; cf. [JurgensenKonstantinidis1997, Theorem 6.2(a), p. 553], which states finiteness. -/
theorem coe_shortAccepts_of_isOutfixFree (h : IsOutfixFree (M.accepts : Set (List α))) :
    (shortAccepts M : Set (List α)) = M.accepts :=
  Set.ext fun _ => by
    rw [Finset.mem_coe, mem_shortAccepts]
    exact ⟨And.left, fun hx => ⟨hx, h.length_lt_of_mem_accepts hx⟩⟩

/-- A property of languages that implies outfix-freeness holds for `M.accepts` iff `M.accepts` is
outfix-free and the property holds for `shortAccepts M`. -/
theorem iff_isOutfixFree_and_shortAccepts {P : Set (List α) → Prop}
    (hP : ∀ L, P L → IsOutfixFree L) :
    P M.accepts ↔ IsOutfixFree (M.accepts : Set (List α)) ∧ P (shortAccepts M) := by
  refine ⟨fun h => ⟨hP _ h, ?_⟩, fun ⟨ho, h⟩ => ?_⟩
  · rwa [coe_shortAccepts_of_isOutfixFree M (hP _ h)]
  · rwa [← coe_shortAccepts_of_isOutfixFree M ho]

variable [DecidableEq σ]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
hypercode (the table lists `L_h` as "always" decidable since hypercodes are finite; this is the
instance for regular languages). The predicate admits `{[]}`. -/
instance instDecidableIsHypercodeAccepts : Decidable (IsHypercode (M.accepts : Set (List α))) :=
  decidable_of_iff _
    (iff_isOutfixFree_and_shortAccepts M (P := IsHypercode) fun _ h => h.isOutfixFree).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
`pₙ`-code for `n > 1`. The predicate admits `{[]}`. -/
instance instDecidableIsAntichainPShuffleAccepts (n : ℕ) :
    Decidable (IsAntichain (PShuffle (n + 2)) (M.accepts : Set (List α))) :=
  haveI : Decidable (IsAntichain (PShuffle (n + 2)) (shortAccepts M : Set (List α))) :=
    decidable_of_iff (∀ x ∈ shortAccepts M, ∀ y ∈ shortAccepts M, x ≠ y → ¬PShuffle (n + 2) x y)
      Iff.rfl
  decidable_of_iff _ (iff_isOutfixFree_and_shortAccepts M (P := IsAntichain (PShuffle (n + 2)))
    fun _ h => isOutfixFree_of_isAntichain_pShuffle (by omega) h).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is an
`sₙ`-code for `n > 1`. The predicate admits `{[]}`. -/
instance instDecidableIsAntichainSShuffleAccepts (n : ℕ) :
    Decidable (IsAntichain (SShuffle (n + 2)) (M.accepts : Set (List α))) :=
  haveI : Decidable (IsAntichain (SShuffle (n + 2)) (shortAccepts M : Set (List α))) :=
    decidable_of_iff (∀ x ∈ shortAccepts M, ∀ y ∈ shortAccepts M, x ≠ y → ¬SShuffle (n + 2) x y)
      Iff.rfl
  decidable_of_iff _ (iff_isOutfixFree_and_shortAccepts M (P := IsAntichain (SShuffle (n + 2)))
    fun _ h => isOutfixFree_of_isAntichain_sShuffle (by omega) h).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is an
`iₙ`-code for `n > 1`. The predicate admits `{[]}`. -/
instance instDecidableIsAntichainIShuffleAccepts (n : ℕ) :
    Decidable (IsAntichain (IShuffle (n + 2)) (M.accepts : Set (List α))) :=
  haveI : Decidable (IsAntichain (IShuffle (n + 2)) (shortAccepts M : Set (List α))) :=
    decidable_of_iff (∀ x ∈ shortAccepts M, ∀ y ∈ shortAccepts M, x ≠ y → ¬IShuffle (n + 2) x y)
      Iff.rfl
  decidable_of_iff _ (iff_isOutfixFree_and_shortAccepts M (P := IsAntichain (IShuffle (n + 2)))
    fun _ h => isOutfixFree_of_isAntichain_iShuffle (by omega) h).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is an
`oₙ`-code for `n ≥ 1` (the table lists `n > 1`; `o₁`-codes are the outfix codes, decidable for
regular languages by the table's row `L_o`). The predicate
admits `{[]}`. -/
instance instDecidableIsAntichainOShuffleAccepts (n : ℕ) :
    Decidable (IsAntichain (OShuffle (n + 1)) (M.accepts : Set (List α))) :=
  haveI : Decidable (IsAntichain (OShuffle (n + 1)) (shortAccepts M : Set (List α))) :=
    decidable_of_iff (∀ x ∈ shortAccepts M, ∀ y ∈ shortAccepts M, x ≠ y → ¬OShuffle (n + 1) x y)
      Iff.rfl
  decidable_of_iff _ (iff_isOutfixFree_and_shortAccepts M (P := IsAntichain (OShuffle (n + 1)))
    fun _ h => isOutfixFree_of_isAntichain_oShuffle (by omega) h).symm

end Cslib.Language
