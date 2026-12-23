/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.KraftMaximal
public import CslibFrontier.Computability.Languages.Code.NCodes
public import Mathlib.Data.Set.Card
public import Mathlib.Order.TeichmullerTukey

import CslibFrontier.Computability.Languages.Code.Hierarchy

/-!
# Dependence systems and maximal codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 545–549] define classes of
codes as the independent sets of *dependence systems*. A family `D` of subsets of `S` is a
dependence system if a set belongs to `D` exactly when some finite nonempty subset of it does
(Definition 6.1); it is an `n`-dependence system if such a subset can be chosen with fewer than
`n` elements (Definition 6.2). Sets in `D` are *dependent*, all other sets *independent*. The
bound `n` ranges over `ℕ∞`; the chapter's `n = ℵ₀` is `n = ⊤`, and the `⊤`-dependence systems
are the dependence systems (`isNDependenceSystem_top_iff`, p. 546).

This module develops the part of this theory used for codes:

* Remark 6.1: the union of an `n`-dependence system and an `n'`-dependence system is a
  `max n n'`-dependence system (`IsNDependenceSystem.union`).
* A condition on two (not necessarily distinct) elements defines a `3`-dependence system
  (`isNDependenceSystem_setOf_exists_rel`).
* Definition 6.3 and Lemma 6.1(a)–(b): the span of a set, its finite character
  (`DependsOn.exists_finite`) and monotonicity (`subset_depSpan`, `depSpan_mono`), and the
  example after Lemma 6.1 showing that the span need not be idempotent
  (`depSpan_not_idempotent_example`).
  Closed sets are closed under intersections (`isSpanClosed_sInter`), the closure-system part of
  Lemma 6.1(c).
* Example 6.1: the languages that are not codes form a dependence system
  (`isDependenceSystem_notCode`).
* Theorem 10.4: every independent set is contained in a maximal independent set
  (`exists_maximal_independent`), proved from the Teichmüller–Tukey lemma. Hence every code is
  contained in a maximal code (`exists_isMaximalCode_superset`) and every prefix code of
  nonempty words in a maximal prefix code (`exists_isMaximalPrefixCode_superset`); prefix
  dependence is a `3`-dependence system (`isNDependenceSystem_prefix`).
* §6, p. 549: the `n`-codes (`IsNCode`) are the independent sets of the `(n + 1)`-dependence
  system `nCodeDependent n` (`isNDependenceSystem_nCodeDependent`), and for `n ≠ 0` over an
  alphabet with two distinct letters no `n'`-dependence system with `n' < n + 1` has the
  `n`-codes as its independent sets (`setOf_notMem_ne_setOf_isNCode`). The chapter states this
  for positive `n` (`ℕ` is the positive integers there, p. 516), without an alphabet assumption,
  and refers to §7 for the proof. Here the ambient set is `List α`, so the empty
  word counts: the `1`-codes are the languages without it, which no `1`-dependence system
  defines. On `X⁺`, as in the chapter, every language is a `1`-code, so `n = 1` would be an
  exception there. Every language is a `0`-code, and `0`-codes are defined by a
  `0`-dependence system (`isNDependenceSystem_zero_nCodeDependent_zero`). Over one letter the
  `n`-codes for `n ≥ 2` coincide with the `2`-codes, so the alphabet assumption is needed for
  `n ≥ 3`.
* §6, p. 546: no `n`-dependence system with finite `n` has the codes as its independent sets,
  over an alphabet with two distinct letters (`setOf_notMem_ne_setOf_isUniquelyDecodable`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

section Dependence

variable {S : Type*} {D D' : Set (Set S)}

/-- Definition 6.1: `D` is a *dependence system* if a set is in `D` iff some finite nonempty
subset of it is. -/
def IsDependenceSystem (D : Set (Set S)) : Prop :=
  ∀ L, L ∈ D ↔ ∃ L' ⊆ L, L'.Finite ∧ L'.Nonempty ∧ L' ∈ D

/-- Definition 6.2: `D` is an `n`-*dependence system* if a set is in `D` iff some nonempty subset
of it with fewer than `n` elements is. The bound `n` ranges over `ℕ∞`, as the chapter's `n` ranges
over `ℕ ∪ {ℵ₀}`; the `⊤`-dependence systems are the dependence systems
(`isNDependenceSystem_top_iff`). -/
def IsNDependenceSystem (n : ℕ∞) (D : Set (Set S)) : Prop :=
  ∀ L, L ∈ D ↔ ∃ L' ⊆ L, L'.encard < n ∧ L'.Nonempty ∧ L' ∈ D

/-- [JurgensenKonstantinidis1997, §6, p. 546] The `ℵ₀`-dependence systems, with `ℵ₀` read as
`⊤ : ℕ∞`, are the dependence systems of Definition 6.1. -/
theorem isNDependenceSystem_top_iff : IsNDependenceSystem ⊤ D ↔ IsDependenceSystem D := by
  simp only [IsNDependenceSystem, IsDependenceSystem, Set.encard_lt_top_iff]

theorem IsNDependenceSystem.isDependenceSystem {n : ℕ∞} (hD : IsNDependenceSystem n D) :
    IsDependenceSystem D := by
  intro L
  rw [hD L]
  constructor
  · rintro ⟨L', hL', hn, hne, hD'⟩
    exact ⟨L', hL', Set.encard_lt_top_iff.mp (hn.trans_le le_top), hne, hD'⟩
  · rintro ⟨L', hL', -, -, hD'⟩
    obtain ⟨L'', hL'', hn, hne, hD''⟩ := (hD L').mp hD'
    exact ⟨L'', hL''.trans hL', hn, hne, hD''⟩

/-- Every superset of a dependent set is dependent. -/
theorem IsDependenceSystem.mem_of_subset (hD : IsDependenceSystem D) {L M : Set S} (hL : L ∈ D)
    (hLM : L ⊆ M) : M ∈ D := by
  obtain ⟨L', hL', hfin, hne, hD'⟩ := (hD L).mp hL
  exact (hD M).mpr ⟨L', hL'.trans hLM, hfin, hne, hD'⟩

/-- The empty set is independent. -/
theorem IsDependenceSystem.empty_notMem (hD : IsDependenceSystem D) : ∅ ∉ D := by
  intro h
  obtain ⟨L', hL', -, hne, -⟩ := (hD ∅).mp h
  exact hne.ne_empty (Set.subset_empty_iff.mp hL')

/-- Remark 6.1: the union of an `n`-dependence system and an `n'`-dependence system is a
`max n n'`-dependence system. -/
theorem IsNDependenceSystem.union {n n' : ℕ∞} (hD : IsNDependenceSystem n D)
    (hD' : IsNDependenceSystem n' D') : IsNDependenceSystem (max n n') (D ∪ D') := by
  intro L
  simp only [Set.mem_union]
  rw [hD L, hD' L]
  constructor
  · rintro (⟨L', hL', hn, hne, h⟩ | ⟨L', hL', hn, hne, h⟩)
    · exact ⟨L', hL', hn.trans_le (le_max_left n n'), hne, Or.inl h⟩
    · exact ⟨L', hL', hn.trans_le (le_max_right n n'), hne, Or.inr h⟩
  · rintro ⟨L', hL', -, -, h | h⟩
    · obtain ⟨M, hM, hrest⟩ := (hD L').mp h
      exact Or.inl ⟨M, hM.trans hL', hrest⟩
    · obtain ⟨M, hM, hrest⟩ := (hD' L').mp h
      exact Or.inr ⟨M, hM.trans hL', hrest⟩

/-- The sets containing elements `x`, `y` (not necessarily distinct) with `r x y` form a
`3`-dependence system. -/
theorem isNDependenceSystem_setOf_exists_rel (r : S → S → Prop) :
    IsNDependenceSystem 3 {L : Set S | ∃ x ∈ L, ∃ y ∈ L, r x y} := by
  intro L
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.mpr hy), ?_,
      Set.insert_nonempty _ _, ⟨x, Set.mem_insert _ _, y, by simp, h⟩⟩
    rcases eq_or_ne x y with rfl | hne
    · simp
    · rw [Set.encard_pair hne]
      decide
  · rintro ⟨L', hL', -, -, x, hx, y, hy, h⟩
    exact ⟨x, hL' hx, y, hL' hy, h⟩

/-- The independent sets of a dependence system form a family of finite character. -/
theorem IsDependenceSystem.isOfFiniteCharacter_compl (hD : IsDependenceSystem D) :
    Order.IsOfFiniteCharacter Dᶜ := by
  intro L
  simp only [Set.mem_compl_iff]
  constructor
  · exact fun hL L' hL' _ h => hL (hD.mem_of_subset h hL')
  · intro h hL
    obtain ⟨L', hL', hfin, -, hD'⟩ := (hD L).mp hL
    exact h L' hL' hfin hD'

/-- **Jürgensen–Konstantinidis, Theorem 10.4.** Every independent set of a dependence system is
contained in a maximal independent set. -/
theorem exists_maximal_independent (hD : IsDependenceSystem D) {L : Set S} (hL : L ∉ D) :
    ∃ M, L ⊆ M ∧ Maximal (· ∉ D) M :=
  hD.isOfFiniteCharacter_compl.exists_maximal hL

/-- Definition 6.3: `a` *depends on* `X` if `a ∈ X` or adding `a` to some independent subset of
`X` gives a dependent set. -/
def DependsOn (D : Set (Set S)) (a : S) (X : Set S) : Prop :=
  a ∈ X ∨ ∃ X' ⊆ X, X' ∉ D ∧ insert a X' ∈ D

/-- Definition 6.3: the *span* of `X`, the set of elements that depend on `X`. -/
def depSpan (D : Set (Set S)) (X : Set S) : Set S :=
  {a | DependsOn D a X}

/-- Definition 6.3: a set is *closed* if it equals its span. -/
def IsSpanClosed (D : Set (Set S)) (X : Set S) : Prop :=
  depSpan D X = X

/-- Lemma 6.1(a): if `a` depends on `X`, it depends on a finite independent subset of `X`. -/
theorem DependsOn.exists_finite (hD : IsDependenceSystem D) {a : S} {X : Set S}
    (h : DependsOn D a X) : ∃ X' ⊆ X, X'.Finite ∧ X' ∉ D ∧ DependsOn D a X' := by
  rcases h with ha | ⟨X', hX', hind, hdep⟩
  · by_cases hs : ({a} : Set S) ∈ D
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty, hD.empty_notMem,
        Or.inr ⟨∅, le_rfl, hD.empty_notMem, by simpa using hs⟩⟩
    · exact ⟨{a}, Set.singleton_subset_iff.mpr ha, Set.finite_singleton a, hs,
        Or.inl rfl⟩
  · obtain ⟨L, hL, hfin, -, hLD⟩ := (hD _).mp hdep
    refine ⟨L \ {a}, fun x hx => ?_, hfin.sdiff, fun h => hind (hD.mem_of_subset h ?_),
      Or.inr ⟨L \ {a}, le_rfl, fun h => hind (hD.mem_of_subset h ?_),
        hD.mem_of_subset hLD ?_⟩⟩
    · have := hL hx.1
      rcases this with rfl | hx'
      · exact (hx.2 rfl).elim
      · exact hX' hx'
    · intro x hx
      rcases hL hx.1 with rfl | hx'
      · exact (hx.2 rfl).elim
      · exact hx'
    · intro x hx
      rcases hL hx.1 with rfl | hx'
      · exact (hx.2 rfl).elim
      · exact hx'
    · intro x hx
      by_cases hxa : x = a
      · exact hxa ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hx, hxa⟩

/-- Lemma 6.1(b): every set is contained in its span. -/
theorem subset_depSpan (X : Set S) : X ⊆ depSpan D X :=
  fun _ ha => Or.inl ha

/-- Lemma 6.1(b): the span is monotone. -/
theorem depSpan_mono {X Y : Set S} (hXY : X ⊆ Y) : depSpan D X ⊆ depSpan D Y := by
  rintro a (ha | ⟨X', hX', hind, hdep⟩)
  · exact Or.inl (hXY ha)
  · exact Or.inr ⟨X', hX'.trans hXY, hind, hdep⟩

/-- Lemma 6.1(c), closure-system part: an intersection of closed sets is closed. -/
theorem isSpanClosed_sInter {C : Set (Set S)} (hC : ∀ X ∈ C, IsSpanClosed D X) :
    IsSpanClosed D (⋂₀ C) := by
  refine Set.Subset.antisymm (fun a ha => Set.mem_sInter.mpr fun X hX => ?_) (subset_depSpan _)
  rw [← hC X hX]
  exact depSpan_mono (Set.sInter_subset_of_mem hX) ha

/-- The example after Lemma 6.1: for the dependence system on `{0, 1, 2}` whose dependent sets
contain `{0, 1}` or `{1, 2}`, the span of `{0}` is not closed. -/
theorem depSpan_not_idempotent_example :
    let D : Set (Set (Fin 3)) := {L | {0, 1} ⊆ L ∨ {1, 2} ⊆ L}
    IsNDependenceSystem 3 D ∧ (2 : Fin 3) ∉ depSpan D {0} ∧
      (2 : Fin 3) ∈ depSpan D (depSpan D {0}) := by
  intro D
  refine ⟨fun L => ⟨fun h => ?_, fun ⟨L', hL', _, _, h⟩ => ?_⟩, ?_, ?_⟩
  · rcases h with h | h
    · exact ⟨_, h, by rw [Set.encard_pair (by decide)]; decide, ⟨0, by simp⟩, Or.inl le_rfl⟩
    · exact ⟨_, h, by rw [Set.encard_pair (by decide)]; decide, ⟨1, by simp⟩, Or.inr le_rfl⟩
  · rcases h with h | h
    · exact Or.inl (h.trans hL')
    · exact Or.inr (h.trans hL')
  · rintro (h | ⟨X', hX', -, hdep⟩)
    · simp at h
    · rcases Set.subset_singleton_iff_eq.mp hX' with rfl | rfl <;>
        simp [D, Set.insert_subset_iff] at hdep
  · refine Or.inr ⟨{1}, ?_, ?_, Or.inr ?_⟩
    · rintro _ rfl
      refine Or.inr ⟨{0}, le_rfl, ?_, ?_⟩ <;> simp [D, Set.insert_subset_iff]
    · simp [D, Set.insert_subset_iff]
    · simp [Set.insert_subset_iff]

end Dependence

section Codes

variable {α : Type*}

/-- Example 6.1: the languages that are not codes form a dependence system on words; its
independent sets are exactly the codes. -/
theorem isDependenceSystem_notCode :
    IsDependenceSystem {L : Set (List α) | ¬ IsUniquelyDecodable L} := by
  intro L
  simp only [Set.mem_ofPred_eq]
  rw [isUniquelyDecodable_iff_forall_finset]
  constructor
  · intro h
    simp only [not_forall] at h
    obtain ⟨F, hF, hnot⟩ := h
    refine ⟨F, hF, F.finite_toSet, ?_, hnot⟩
    rw [Finset.coe_nonempty, ← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hnot (by simpa using IsUniquelyDecodable.empty)
  · rintro ⟨L', hL', hfin, -, hnot⟩ h
    refine hnot ?_
    have := h hfin.toFinset (by simpa using hL')
    simpa using this

/-- Theorem 10.4 for codes: every code is contained in a maximal code. -/
theorem exists_isMaximalCode_superset {C : Set (List α)} (hC : IsUniquelyDecodable C) :
    ∃ M, C ⊆ M ∧ IsMaximalCode M := by
  obtain ⟨M, hCM, hM⟩ := exists_maximal_independent isDependenceSystem_notCode (L := C)
    (by simpa using hC)
  refine ⟨M, hCM, by simpa using hM.1, fun w hw hud => hw ?_⟩
  exact hM.2 (y := insert w M) (by simpa using hud) (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- Prefix dependence: a set containing the empty word or two distinct words one of which is a
prefix of the other. -/
def prefixDependent : Set (Set (List α)) :=
  {L | [] ∈ L ∨ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x <+: y}

theorem notMem_prefixDependent_iff {L : Set (List α)} :
    L ∉ prefixDependent ↔ IsPrefixFree L ∧ [] ∉ L := by
  simp only [prefixDependent, Set.mem_ofPred_eq, not_or, not_exists, not_and, IsPrefixFree]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨fun x hx y hy hxy => by_contra fun hne => h x hx y hy hne hxy, h0⟩
  · rintro ⟨h, h0⟩
    exact ⟨h0, fun x hx y hy hne hxy => hne (h x hx y hy hxy)⟩

/-- Prefix dependence is a `3`-dependence system. -/
theorem isNDependenceSystem_prefix : IsNDependenceSystem 3 (prefixDependent (α := α)) := by
  have h : prefixDependent (α := α) =
      {L | ∃ x ∈ L, ∃ y ∈ L, x = [] ∧ y = [] ∨ x ≠ y ∧ x <+: y} := by
    ext L
    constructor
    · rintro (h | ⟨x, hx, y, hy, h⟩)
      · exact ⟨[], h, [], h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨x, hx, y, hy, Or.inr h⟩
    · rintro ⟨x, hx, y, hy, ⟨rfl, -⟩ | h⟩
      · exact Or.inl hx
      · exact Or.inr ⟨x, hx, y, hy, h⟩
  rw [h]
  exact isNDependenceSystem_setOf_exists_rel _

/-- Theorem 10.4 for prefix codes: every prefix code of nonempty words is contained in a maximal
prefix code. -/
theorem exists_isMaximalPrefixCode_superset {C : Set (List α)} (hC : IsPrefixFree C)
    (hε : [] ∉ C) : ∃ M, C ⊆ M ∧ IsMaximalPrefixCode M := by
  obtain ⟨M, hCM, hM⟩ := exists_maximal_independent
    isNDependenceSystem_prefix.isDependenceSystem (notMem_prefixDependent_iff.mpr ⟨hC, hε⟩)
  obtain ⟨hpf, hε'⟩ := notMem_prefixDependent_iff.mp hM.1
  refine ⟨M, hCM, hpf, hε', fun w hw hw0 hins => hw ?_⟩
  refine hM.2 (y := insert w M) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
  refine notMem_prefixDependent_iff.mpr ⟨hins, ?_⟩
  rintro (h | h)
  · exact hw0 h.symm
  · exact hε' h

/-- Condition `C_{n-code}` [JurgensenKonstantinidis1997, §6, p. 549]: a language is dependent iff
some nonempty subset of it with at most `n` elements is not a code, that is, iff it is not an
`n`-code. -/
def nCodeDependent (n : ℕ) : Set (Set (List α)) :=
  {L | ¬ IsNCode n L}

/-- The `n`-codes are defined by an `(n + 1)`-dependence system [JurgensenKonstantinidis1997, §6,
p. 549]. -/
theorem isNDependenceSystem_nCodeDependent (n : ℕ) :
    IsNDependenceSystem (n + 1) (nCodeDependent (α := α) n) := by
  intro L
  constructor
  · intro hL
    simp only [nCodeDependent, IsNCode, Set.mem_ofPred_eq, not_forall] at hL
    obtain ⟨F, hF, hcard, hnot⟩ := hL
    refine ⟨F, hF, ?_, ?_, fun h => hnot (h F subset_rfl hcard)⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.lt_succ_of_le hcard
    · rw [Finset.coe_nonempty, ← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hnot (by simpa using IsUniquelyDecodable.empty)
  · rintro ⟨L', hL', -, -, hD⟩ h
    exact hD (h.anti hL')

/-- The hypothesis `n ≠ 0` of `setOf_notMem_ne_setOf_isNCode` is needed: every language is a
`0`-code, so the `0`-codes are defined by a `0`-dependence system. -/
theorem isNDependenceSystem_zero_nCodeDependent_zero :
    IsNDependenceSystem 0 (nCodeDependent (α := α) 0) := by
  have h0 (L : Set (List α)) : IsNCode 0 L := fun F _ hcard => by
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
    simpa using IsUniquelyDecodable.empty
  intro L
  simp [nCodeDependent, h0]

/-- For `n ≠ 0`, over an alphabet with two distinct letters, some set of at most `n` words is not
a code although all of its subsets with fewer than `n` elements are. -/
private theorem exists_not_isUniquelyDecodable_isNCode_pred {n : ℕ} (hn : n ≠ 0) {a b : α}
    (hab : a ≠ b) : ∃ G : Finset (List α), G.card ≤ n ∧
      ¬ IsUniquelyDecodable (G : Set (List α)) ∧ IsNCode (n - 1) (G : Set (List α)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one]
  by_cases hm : m = 1
  · subst hm
    have hne : [a] ≠ [a, a] := by simp
    refine ⟨{[a], [a, a]}, Finset.card_le_two, ?_, isNCode_one_iff.mpr (by simp)⟩
    rw [Finset.coe_pair, isUniquelyDecodable_pair_iff hne]
    simp
  let f : ℕ → List α := fun i => List.replicate i a ++ List.replicate (m + 1 - i) b
  have hf : f.Injective := fun i j hij => by
    simpa [f, List.count_replicate, hab, Ne.symm hab] using congrArg (List.count a) hij
  let ws := (List.range m).map f
  have hws : ws.Nodup := List.nodup_range.map hf
  have hlen : ws.length = m := by simp [ws]
  have hcode : IsUniquelyDecodable {w | w ∈ ws} :=
    isUniquelyDecodable_of_length_eq (n := m + 1) (by omega) fun w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      simp only [f, List.length_append, List.length_replicate]
      have := List.mem_range.mp hi
      omega
  have hG : ((insert ws.flatten ws.toFinset : Finset (List α)) : Set (List α)) =
      insert ws.flatten {w | w ∈ ws} := by
    simp
  refine ⟨insert ws.flatten ws.toFinset, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by have := List.toFinset_card_le ws; omega)
  · rw [hG]
    exact fun h => not_isNCode_insert_flatten (K := {w | w ∈ ws}) (fun _ hw => hw)
      (by omega) (IsUniquelyDecodable.isNCode h _)
  · rw [hG, ← hlen]
    exact isNCode_insert_flatten hcode hws fun _ hw => hw

/-- For `n ≠ 0` and `n' < n + 1`, no `n'`-dependence system defines the `n`-codes over an
alphabet with two distinct letters [JurgensenKonstantinidis1997, §6, p. 549].

The ambient set is `List α`, which contains the empty word. On the chapter's `X⁺` the case
`n = 1` fails, since there every language is a `1`-code; for `n ≥ 2` the witness sets in the
proof consist of nonempty words. -/
theorem setOf_notMem_ne_setOf_isNCode {n n' : ℕ} (hn : n ≠ 0) (hn' : n' < n + 1) {a b : α}
    (hab : a ≠ b) {D : Set (Set (List α))} (hD : IsNDependenceSystem n' D) :
    {L | L ∉ D} ≠ {L | IsNCode n L} := by
  intro hDL
  have hmem (L : Set (List α)) : L ∈ D ↔ ¬ IsNCode n L := by
    rw [← not_iff_not, not_not, ← Set.mem_ofPred_eq (p := (· ∉ D)), hDL, Set.mem_ofPred_eq]
  obtain ⟨G, hcard, hnot, hpred⟩ := exists_not_isUniquelyDecodable_isNCode_pred hn hab
  obtain ⟨G', hG', hlt, -, hG'D⟩ :=
    (hD _).mp ((hmem _).mpr fun h => hnot (h G subset_rfl hcard))
  have hfin : G'.Finite := G.finite_toSet.subset hG'
  rw [hfin.encard_eq_coe_toFinset_card] at hlt
  have hcard' : hfin.toFinset.card < n' := by exact_mod_cast hlt
  refine (hmem G').mp hG'D (IsUniquelyDecodable.isNCode ?_ n)
  simpa using hpred hfin.toFinset (by simpa using hG') (by omega)

/-- For every natural `n`, over an alphabet with two distinct letters, no `n`-dependence system
has the codes as its independent sets [JurgensenKonstantinidis1997, §6, p. 546, and the case
`m = ℵ₀` of Theorem 7.4, p. 563]. The non-codes form a dependence system
(`isDependenceSystem_notCode`), so this is the claim that this dependence system is not an
`n`-dependence system for any finite `n`. -/
theorem setOf_notMem_ne_setOf_isUniquelyDecodable {n : ℕ} {a b : α} (hab : a ≠ b)
    {D : Set (Set (List α))} (hD : IsNDependenceSystem n D) :
    {L | L ∉ D} ≠ {L | IsUniquelyDecodable L} := by
  intro hDL
  have hmem (L : Set (List α)) : L ∈ D ↔ ¬ IsUniquelyDecodable L := by
    rw [← not_iff_not, not_not, ← Set.mem_ofPred_eq (p := (· ∉ D)), hDL, Set.mem_ofPred_eq]
  obtain ⟨G, -, hnot, hpred⟩ := exists_not_isUniquelyDecodable_isNCode_pred n.succ_ne_zero hab
  obtain ⟨G', hG', hlt, -, hG'D⟩ := (hD _).mp ((hmem _).mpr hnot)
  have hfin : G'.Finite := G.finite_toSet.subset hG'
  rw [hfin.encard_eq_coe_toFinset_card] at hlt
  have hcard : hfin.toFinset.card < n := by exact_mod_cast hlt
  refine (hmem G').mp hG'D ?_
  simpa using hpred hfin.toFinset (by simpa using hG') (by omega)

end Codes

end Cslib.Language
