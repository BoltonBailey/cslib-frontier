/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Mathlib.Order.Antichain

/-!
# Shuffle codes of index `n`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 552–553] define four classes
of *shuffle codes of index `n`*. A language is an `iₙ`-, `oₙ`-, `pₙ`- or `sₙ`-code if no word
`u` of it turns into a different word `v` of it by one of the following insertions:

* `iₙ`: `u = u₁ ⋯ uₙ`, `v = v₀ u₁ v₁ ⋯ uₙ vₙ`;
* `oₙ`: `u = u₀ u₁ ⋯ uₙ`, `v = u₀ v₁ u₁ ⋯ vₙ uₙ`;
* `pₙ`: `u = u₁ ⋯ uₙ`, `v = u₁ v₁ ⋯ uₙ vₙ`;
* `sₙ`: `u = u₁ ⋯ uₙ`, `v = v₁ u₁ ⋯ vₙ uₙ`.

Here each insertion is encoded by the list of pairs it interleaves (`weave`), and a language is
an `iₙ`-code iff it is an antichain (Mathlib's `IsAntichain`) for the relation `IShuffle n`, and
similarly for the other classes. The languages here may contain the empty word, following the
repository's convention for `IsPrefixFree` and the other freeness predicates.

## Main definitions

* `Cslib.Language.weave`: interleaving of a list of word pairs.
* `Cslib.Language.PShuffle`, `Cslib.Language.SShuffle`, `Cslib.Language.IShuffle`,
  `Cslib.Language.OShuffle`: the `pₙ`-, `sₙ`-, `iₙ`- and `oₙ`-insertion relations of index `n`;
  the `pₙ`-codes are the languages `L` with `IsAntichain (PShuffle n) L`, and so on.

## Main results

* `Cslib.Language.isAntichain_pShuffle_one_iff`,
  `Cslib.Language.isAntichain_sShuffle_one_iff`,
  `Cslib.Language.isAntichain_iShuffle_one_iff`,
  `Cslib.Language.isAntichain_oShuffle_one_iff`: the index-`1` classes are the prefix, suffix,
  infix and outfix codes.
* `Cslib.Language.isAntichain_pShuffle_of_iShuffle`,
  `Cslib.Language.isAntichain_sShuffle_of_iShuffle`,
  `Cslib.Language.isAntichain_pShuffle_of_oShuffle`,
  `Cslib.Language.isAntichain_sShuffle_of_oShuffle`,
  `Cslib.Language.isAntichain_iShuffle_of_oShuffle_succ`,
  `Cslib.Language.isAntichain_oShuffle_of_iShuffle_succ`,
  `Cslib.Language.isAntichain_iShuffle_of_pShuffle_succ`,
  `Cslib.Language.isAntichain_iShuffle_of_sShuffle_succ`,
  `Cslib.Language.isAntichain_oShuffle_of_pShuffle_succ`,
  `Cslib.Language.isAntichain_oShuffle_of_sShuffle_succ`: the non-strict inclusions of
  Fig. 6.1, i.e. the full diagram up to properness (together with monotonicity in `n` via
  `*_of_succ`): `iₙ ∪ oₙ ⊆ pₙ ∩ sₙ`, `iₙ₊₁ ∪ oₙ₊₁ ⊆ iₙ ∩ oₙ` and `pₙ₊₁ ∪ sₙ₊₁ ⊆ iₙ ∩ oₙ`.
* `Cslib.Language.isOutfixFree_of_isAntichain_pShuffle`,
  `Cslib.Language.isOutfixFree_of_isAntichain_sShuffle`,
  `Cslib.Language.isOutfixFree_of_isAntichain_iShuffle`,
  `Cslib.Language.isOutfixFree_of_isAntichain_oShuffle`,
  `Cslib.Language.isAntichain_oShuffle_two_of_pShuffle`,
  `Cslib.Language.isAntichain_oShuffle_two_of_sShuffle`,
  `Cslib.Language.isAntichain_oShuffle_two_of_iShuffle`: shuffle codes of index `n ≥ 2`
  (`n ≥ 1` for `oₙ`) are outfix codes, and those of index `n ≥ 3` are `o₂`-codes.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- The word `u₁ v₁ ⋯ uₙ vₙ` for the list of pairs `[(u₁, v₁), …, (uₙ, vₙ)]`. -/
def weave (ps : List (List α × List α)) : List α := (ps.map fun p => p.1 ++ p.2).flatten

@[simp] theorem weave_nil : weave ([] : List (List α × List α)) = [] := rfl

@[simp] theorem weave_cons (p : List α × List α) (ps : List (List α × List α)) :
    weave (p :: ps) = p.1 ++ p.2 ++ weave ps := by
  simp [weave]

@[simp] theorem weave_append (ps qs : List (List α × List α)) :
    weave (ps ++ qs) = weave ps ++ weave qs := by
  simp [weave]

/-- `v = u₁ v₁ ⋯ uₙ vₙ` for `u = u₁ ⋯ uₙ`. -/
def PShuffle (n : ℕ) (u v : List α) : Prop :=
  ∃ ps : List (List α × List α), ps.length = n ∧ u = (ps.map Prod.fst).flatten ∧ v = weave ps

/-- `v = v₁ u₁ ⋯ vₙ uₙ` for `u = u₁ ⋯ uₙ`. -/
def SShuffle (n : ℕ) (u v : List α) : Prop :=
  ∃ ps : List (List α × List α), ps.length = n ∧ u = (ps.map Prod.snd).flatten ∧ v = weave ps

/-- `v = v₀ u₁ v₁ ⋯ uₙ vₙ` for `u = u₁ ⋯ uₙ`. -/
def IShuffle (n : ℕ) (u v : List α) : Prop :=
  ∃ v₀ : List α, ∃ ps : List (List α × List α), ps.length = n ∧
    u = (ps.map Prod.fst).flatten ∧ v = v₀ ++ weave ps

/-- `v = u₀ v₁ u₁ ⋯ vₙ uₙ` for `u = u₀ u₁ ⋯ uₙ`. -/
def OShuffle (n : ℕ) (u v : List α) : Prop :=
  ∃ u₀ : List α, ∃ ps : List (List α × List α), ps.length = n ∧
    u = u₀ ++ (ps.map Prod.snd).flatten ∧ v = u₀ ++ weave ps

/-! ### Index `1` -/

theorem pShuffle_one_iff {u v : List α} : PShuffle 1 u v ↔ u <+: v := by
  constructor
  · rintro ⟨ps, hl, rfl, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    simp
  · rintro ⟨t, rfl⟩
    exact ⟨[(u, t)], rfl, by simp, by simp⟩

theorem sShuffle_one_iff {u v : List α} : SShuffle 1 u v ↔ u <:+ v := by
  constructor
  · rintro ⟨ps, hl, rfl, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    simp
  · rintro ⟨t, rfl⟩
    exact ⟨[(t, u)], rfl, by simp, by simp⟩

theorem iShuffle_one_iff {u v : List α} : IShuffle 1 u v ↔ u <:+: v := by
  constructor
  · rintro ⟨v₀, ps, hl, rfl, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨v₀, b, by simp⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, [(u, t)], rfl, by simp, by simp⟩

theorem oShuffle_one_iff {u v : List α} : OShuffle 1 u v ↔ IsOutfix u v := by
  constructor
  · rintro ⟨u₀, ps, hl, rfl, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨u₀, a, b, by simp, by simp⟩
  · rintro ⟨a, b, c, rfl, rfl⟩
    exact ⟨a, [(b, c)], rfl, by simp, by simp⟩

private theorem isAntichain_iff {R : List α → List α → Prop} {L : Set (List α)} :
    IsAntichain R L ↔ ∀ u ∈ L, ∀ v ∈ L, R u v → u = v := by
  simp only [IsAntichain, Set.Pairwise, Pi.compl_apply, compl_iff_not, Ne, not_imp_not]

theorem isAntichain_pShuffle_one_iff {L : Set (List α)} :
    IsAntichain (PShuffle 1) L ↔ InformationTheory.IsPrefixFree L := by
  simp only [isAntichain_iff, pShuffle_one_iff, InformationTheory.IsPrefixFree]

theorem isAntichain_sShuffle_one_iff {L : Set (List α)} :
    IsAntichain (SShuffle 1) L ↔ IsSuffixFree L := by
  simp only [isAntichain_iff, sShuffle_one_iff, IsSuffixFree]

theorem isAntichain_iShuffle_one_iff {L : Set (List α)} :
    IsAntichain (IShuffle 1) L ↔ IsInfixFree L := by
  simp only [isAntichain_iff, iShuffle_one_iff, IsInfixFree]

theorem isAntichain_oShuffle_one_iff {L : Set (List α)} :
    IsAntichain (OShuffle 1) L ↔ IsOutfixFree L := by
  simp only [isAntichain_iff, oShuffle_one_iff, IsOutfixFree]

/-! ### Growing the index -/

private theorem pad {ps : List (List α × List α)} :
    (ps ++ [([], [])]).length = ps.length + 1 ∧
      ((ps ++ [([], [])]).map Prod.fst).flatten = (ps.map Prod.fst).flatten ∧
      ((ps ++ [([], [])]).map Prod.snd).flatten = (ps.map Prod.snd).flatten ∧
      weave (ps ++ [([], [])]) = weave ps := by
  simp

theorem PShuffle.succ {n : ℕ} {u v : List α} (h : PShuffle n u v) : PShuffle (n + 1) u v := by
  obtain ⟨ps, rfl, rfl, rfl⟩ := h
  exact ⟨ps ++ [([], [])], pad.1, pad.2.1.symm, pad.2.2.2.symm⟩

theorem SShuffle.succ {n : ℕ} {u v : List α} (h : SShuffle n u v) : SShuffle (n + 1) u v := by
  obtain ⟨ps, rfl, rfl, rfl⟩ := h
  exact ⟨ps ++ [([], [])], pad.1, pad.2.2.1.symm, pad.2.2.2.symm⟩

theorem IShuffle.succ {n : ℕ} {u v : List α} (h : IShuffle n u v) : IShuffle (n + 1) u v := by
  obtain ⟨v₀, ps, rfl, rfl, rfl⟩ := h
  exact ⟨v₀, ps ++ [([], [])], pad.1, pad.2.1.symm, by rw [pad.2.2.2]⟩

theorem OShuffle.succ {n : ℕ} {u v : List α} (h : OShuffle n u v) : OShuffle (n + 1) u v := by
  obtain ⟨u₀, ps, rfl, rfl, rfl⟩ := h
  exact ⟨u₀, ps ++ [([], [])], pad.1, by rw [pad.2.2.1], by rw [pad.2.2.2]⟩

theorem PShuffle.mono {m n : ℕ} (hmn : m ≤ n) {u v : List α} (h : PShuffle m u v) :
    PShuffle n u v := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

theorem SShuffle.mono {m n : ℕ} (hmn : m ≤ n) {u v : List α} (h : SShuffle m u v) :
    SShuffle n u v := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

theorem IShuffle.mono {m n : ℕ} (hmn : m ≤ n) {u v : List α} (h : IShuffle m u v) :
    IShuffle n u v := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

theorem OShuffle.mono {m n : ℕ} (hmn : m ≤ n) {u v : List α} (h : OShuffle m u v) :
    OShuffle n u v := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

/-- Two-sided context preserves the `oₙ`-insertion relation: if `v = u₀ v₁ u₁ ⋯ vₙ uₙ` for
`u = u₀ u₁ ⋯ uₙ`, then `a v b` arises in the same way from `a u b`. -/
theorem OShuffle.append_append {n : ℕ} {u v : List α} (h : OShuffle n u v) (a b : List α) :
    OShuffle n (a ++ u ++ b) (a ++ v ++ b) := by
  obtain ⟨u₀, ps, rfl, rfl, rfl⟩ := h
  rcases List.eq_nil_or_concat ps with rfl | ⟨qs, p, rfl⟩
  · exact ⟨a ++ u₀ ++ b, [], rfl, by simp, by simp⟩
  · exact ⟨a ++ u₀, qs ++ [(p.1, p.2 ++ b)], by simp, by simp, by simp⟩

/-! ### Comparing the four relations -/

/-- Regrouping `u₁ v₁ u₂ v₂ ⋯ uₙ vₙ` as `u₁ (v₁ u₂) (v₂ u₃) ⋯ (vₙ ε)`. -/
private theorem exists_shift :
    ∀ ps : List (List α × List α), ∃ x : List α, ∃ qs : List (List α × List α),
      qs.length = ps.length ∧ (qs.map Prod.fst).flatten = (ps.map Prod.snd).flatten ∧
      x ++ (qs.map Prod.snd).flatten = (ps.map Prod.fst).flatten ∧ weave ps = x ++ weave qs
  | [] => ⟨[], [], rfl, rfl, rfl, rfl⟩
  | (a, b) :: rest => by
    obtain ⟨x, qs, hl, hf, hs, hw⟩ := exists_shift rest
    exact ⟨a, (b, x) :: qs, by simp [hl], by simp [hf], by simp [← hs], by simp [hw]⟩

theorem PShuffle.iShuffle {n : ℕ} {u v : List α} (h : PShuffle n u v) : IShuffle n u v := by
  obtain ⟨ps, hl, rfl, rfl⟩ := h
  exact ⟨[], ps, hl, rfl, rfl⟩

theorem SShuffle.oShuffle {n : ℕ} {u v : List α} (h : SShuffle n u v) : OShuffle n u v := by
  obtain ⟨ps, hl, rfl, rfl⟩ := h
  exact ⟨[], ps, hl, rfl, rfl⟩

theorem SShuffle.iShuffle {n : ℕ} {u v : List α} (h : SShuffle n u v) : IShuffle n u v := by
  obtain ⟨ps, rfl, rfl, rfl⟩ := h
  obtain ⟨x, qs, hl, hf, -, hw⟩ := exists_shift ps
  exact ⟨x, qs, hl, hf.symm, hw⟩

theorem PShuffle.oShuffle {n : ℕ} {u v : List α} (h : PShuffle n u v) : OShuffle n u v := by
  obtain ⟨ps, rfl, rfl, rfl⟩ := h
  obtain ⟨x, qs, hl, -, hs, hw⟩ := exists_shift ps
  exact ⟨x, qs, hl, hs.symm, hw⟩

theorem OShuffle.pShuffle_succ {n : ℕ} {u v : List α} (h : OShuffle n u v) :
    PShuffle (n + 1) u v := by
  obtain ⟨u₀, ps, rfl, rfl, rfl⟩ := h
  obtain ⟨x, qs, hl, hf, -, hw⟩ := exists_shift ps
  exact ⟨(u₀, x) :: qs, by simp [hl], by simp [hf], by simp [hw]⟩

theorem OShuffle.iShuffle_succ {n : ℕ} {u v : List α} (h : OShuffle n u v) :
    IShuffle (n + 1) u v :=
  h.pShuffle_succ.iShuffle

theorem OShuffle.sShuffle_succ {n : ℕ} {u v : List α} (h : OShuffle n u v) :
    SShuffle (n + 1) u v := by
  obtain ⟨u₀, ps, rfl, rfl, rfl⟩ := h
  exact ⟨([], u₀) :: ps, rfl, by simp, by simp⟩

theorem IShuffle.pShuffle_succ {n : ℕ} {u v : List α} (h : IShuffle n u v) :
    PShuffle (n + 1) u v := by
  obtain ⟨v₀, ps, rfl, rfl, rfl⟩ := h
  exact ⟨([], v₀) :: ps, rfl, by simp, by simp⟩

theorem IShuffle.sShuffle_succ {n : ℕ} {u v : List α} (h : IShuffle n u v) :
    SShuffle (n + 1) u v := by
  obtain ⟨v₀, ps, rfl, rfl, rfl⟩ := h
  obtain ⟨x, qs, hl, -, hs, hw⟩ := exists_shift ps
  exact ⟨(v₀, x) :: qs, by simp [hl], by simp [← hs], by simp [hw]⟩

theorem IShuffle.oShuffle_succ {n : ℕ} {u v : List α} (h : IShuffle n u v) :
    OShuffle (n + 1) u v :=
  h.sShuffle_succ.oShuffle

/-! ### Inclusions among the code classes (Fig. 6.1) -/

section Classes

variable {L : Set (List α)} {n : ℕ}

theorem isAntichain_pShuffle_of_succ (h : IsAntichain (PShuffle (n + 1)) L) :
    IsAntichain (PShuffle n) L := h.mono fun _ _ => PShuffle.succ

theorem isAntichain_sShuffle_of_succ (h : IsAntichain (SShuffle (n + 1)) L) :
    IsAntichain (SShuffle n) L := h.mono fun _ _ => SShuffle.succ

theorem isAntichain_iShuffle_of_succ (h : IsAntichain (IShuffle (n + 1)) L) :
    IsAntichain (IShuffle n) L := h.mono fun _ _ => IShuffle.succ

theorem isAntichain_oShuffle_of_succ (h : IsAntichain (OShuffle (n + 1)) L) :
    IsAntichain (OShuffle n) L := h.mono fun _ _ => OShuffle.succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `iₙ`-codes are `pₙ`-codes. -/
theorem isAntichain_pShuffle_of_iShuffle (h : IsAntichain (IShuffle n) L) :
    IsAntichain (PShuffle n) L := h.mono fun _ _ => PShuffle.iShuffle

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `iₙ`-codes are `sₙ`-codes. -/
theorem isAntichain_sShuffle_of_iShuffle (h : IsAntichain (IShuffle n) L) :
    IsAntichain (SShuffle n) L := h.mono fun _ _ => SShuffle.iShuffle

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `oₙ`-codes are `pₙ`-codes. -/
theorem isAntichain_pShuffle_of_oShuffle (h : IsAntichain (OShuffle n) L) :
    IsAntichain (PShuffle n) L := h.mono fun _ _ => PShuffle.oShuffle

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `oₙ`-codes are `sₙ`-codes. -/
theorem isAntichain_sShuffle_of_oShuffle (h : IsAntichain (OShuffle n) L) :
    IsAntichain (SShuffle n) L := h.mono fun _ _ => SShuffle.oShuffle

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `oₙ₊₁`-codes are `iₙ`-codes. -/
theorem isAntichain_iShuffle_of_oShuffle_succ (h : IsAntichain (OShuffle (n + 1)) L) :
    IsAntichain (IShuffle n) L := h.mono fun _ _ => IShuffle.oShuffle_succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `iₙ₊₁`-codes are `oₙ`-codes. -/
theorem isAntichain_oShuffle_of_iShuffle_succ (h : IsAntichain (IShuffle (n + 1)) L) :
    IsAntichain (OShuffle n) L := h.mono fun _ _ => OShuffle.iShuffle_succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `pₙ₊₁`-codes are `iₙ`-codes. -/
theorem isAntichain_iShuffle_of_pShuffle_succ (h : IsAntichain (PShuffle (n + 1)) L) :
    IsAntichain (IShuffle n) L := h.mono fun _ _ => IShuffle.pShuffle_succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `sₙ₊₁`-codes are `iₙ`-codes. -/
theorem isAntichain_iShuffle_of_sShuffle_succ (h : IsAntichain (SShuffle (n + 1)) L) :
    IsAntichain (IShuffle n) L := h.mono fun _ _ => IShuffle.sShuffle_succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `pₙ₊₁`-codes are `oₙ`-codes. -/
theorem isAntichain_oShuffle_of_pShuffle_succ (h : IsAntichain (PShuffle (n + 1)) L) :
    IsAntichain (OShuffle n) L := h.mono fun _ _ => OShuffle.pShuffle_succ

/-- **[JurgensenKonstantinidis1997, Fig. 6.1]** `sₙ₊₁`-codes are `oₙ`-codes. -/
theorem isAntichain_oShuffle_of_sShuffle_succ (h : IsAntichain (SShuffle (n + 1)) L) :
    IsAntichain (OShuffle n) L := h.mono fun _ _ => OShuffle.sShuffle_succ

/-- For `n ≥ 2`, a `pₙ`-code is an outfix code. -/
theorem isOutfixFree_of_isAntichain_pShuffle (hn : 2 ≤ n)
    (h : IsAntichain (PShuffle n) L) : IsOutfixFree L :=
  isAntichain_oShuffle_one_iff.mp <| h.mono fun _ _ huv => huv.pShuffle_succ.mono hn

/-- For `n ≥ 2`, an `sₙ`-code is an outfix code. -/
theorem isOutfixFree_of_isAntichain_sShuffle (hn : 2 ≤ n)
    (h : IsAntichain (SShuffle n) L) : IsOutfixFree L :=
  isAntichain_oShuffle_one_iff.mp <| h.mono fun _ _ huv => huv.sShuffle_succ.mono hn

/-- For `n ≥ 2`, an `iₙ`-code is an outfix code. -/
theorem isOutfixFree_of_isAntichain_iShuffle (hn : 2 ≤ n)
    (h : IsAntichain (IShuffle n) L) : IsOutfixFree L :=
  isOutfixFree_of_isAntichain_pShuffle hn (isAntichain_pShuffle_of_iShuffle h)

/-- For `n ≥ 1`, an `oₙ`-code is an outfix code. -/
theorem isOutfixFree_of_isAntichain_oShuffle (hn : 1 ≤ n)
    (h : IsAntichain (OShuffle n) L) : IsOutfixFree L :=
  isAntichain_oShuffle_one_iff.mp <| h.mono fun _ _ huv => huv.mono hn

/-- For `n ≥ 3`, a `pₙ`-code is an `o₂`-code. -/
theorem isAntichain_oShuffle_two_of_pShuffle (hn : 3 ≤ n)
    (h : IsAntichain (PShuffle n) L) : IsAntichain (OShuffle 2) L :=
  h.mono fun _ _ huv => huv.pShuffle_succ.mono hn

/-- For `n ≥ 3`, an `sₙ`-code is an `o₂`-code. -/
theorem isAntichain_oShuffle_two_of_sShuffle (hn : 3 ≤ n)
    (h : IsAntichain (SShuffle n) L) : IsAntichain (OShuffle 2) L :=
  h.mono fun _ _ huv => huv.sShuffle_succ.mono hn

/-- For `n ≥ 3`, an `iₙ`-code is an `o₂`-code. -/
theorem isAntichain_oShuffle_two_of_iShuffle (hn : 3 ≤ n)
    (h : IsAntichain (IShuffle n) L) : IsAntichain (OShuffle 2) L :=
  h.mono fun _ _ huv => huv.iShuffle_succ.mono hn

end Classes

end Cslib.Language
