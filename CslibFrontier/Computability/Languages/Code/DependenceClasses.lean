/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.DependenceHierarchy
public import CslibFrontier.Computability.Languages.Code.PSCodes
public import CslibFrontier.Computability.Languages.Code.Semaphore
public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Dependence systems of the classes of codes of §6

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 550–558] define most classes
of codes of §6 by conditions on two words of a language. Such a condition defines a
`3`-dependence system (`isNDependenceSystem_setOf_exists_rel`, shared with `prefixDependent`);
for an irreflexive condition the independent sets are its antichains
(`isNDependenceSystem_setOf_not_isAntichain`). This covers:

* suffix codes `(C_s)` and prefix codes, p. 550, stated to be `3`-dependence systems in
  Example 7.2, p. 566 (`isNDependenceSystem_setOf_not_isSuffixFree`,
  `isNDependenceSystem_setOf_not_isPrefixFree`); bifix codes `D_b = D_p ∪ D_s`, p. 551
  (`isNDependenceSystem_setOf_not_isBiprefix`);
* the shuffle codes `(C_{iₙ})`, `(C_{oₙ})`, `(C_{pₙ})`, `(C_{sₙ})` of p. 552, which are the
  antichains of `IShuffle n`, `OShuffle n`, `PShuffle n`, `SShuffle n`; the chapter uses them as
  `3`-dependence systems on p. 564;
* infix and outfix codes `D_i = D_{i₁}`, `D_o = D_{o₁}`, p. 552
  (`isNDependenceSystem_setOf_not_isInfixFree`, `isNDependenceSystem_setOf_not_isOutfixFree`),
  stated to be `3`-dependence systems in Example 7.2;
* hypercodes: `D_h = ⋃ₙ D_{iₙ}` is a `3`-dependence system, p. 553
  (`isNDependenceSystem_setOf_not_isHypercode`);
* p-infix and s-infix codes `(C_pi)`, p. 556 (`isNDependenceSystem_setOf_not_isPInfix`,
  `isNDependenceSystem_setOf_not_isSInfix`);
* overlap-free languages `(C_ol-free)` and solid codes `D_solid = D_i ∪ D_ol-free`, p. 555
  (`isNDependenceSystem_setOf_not_isOverlapFree`, `isNDependenceSystem_setOf_not_isSolid`).

The chapter does not state the arity `3` for the bifix, p-infix, s-infix, overlap-free and solid
dependence systems; it is immediate from the definitions.

With these, this module proves:

* Example 7.1, p. 565: the `n`-ps-codes are the class `𝓛_{n+1,{𝓛_p,𝓛_s}}`
  (`isNPSCode_iff_isMIndependent`).
* Example 7.2, p. 566: `𝓛_{5+j,{𝓛_i,𝓛_o}} = 𝓛_i ∪ 𝓛_o` and `𝓛_{5+j,{𝓛_p,𝓛_s}} = 𝓛_p ∪ 𝓛_s`,
  both by Theorem 7.5(b) (`isMIndependent_infix_outfix_iff`,
  `isMIndependent_prefix_suffix_iff`).
* p. 558: the p-infix codes form the smallest class of languages defined by a dependence system
  that contains all right semaphore codes (`isLeast_setOf_isPInfix`), and dually for s-infix
  codes and left semaphore codes (`isLeast_setOf_isSInfix`).

The ambient set is `List α` rather than `X⁺`. The predicates `IsSuffixFree`, `IsInfixFree`,
`IsPInfix`, … of this library allow the empty word, so for instance `{[]}` is suffix-free; the
dependence systems above are their complements and hence, except for `IsSolid`, which excludes
the empty word, have `{[]}` as an independent set. In
the minimality statements of p. 558 the empty word must be excluded explicitly: `{L | [] ∈ L}`
is a dependence system for which every right semaphore code is independent but `{[]}` is not
(`setOf_isPInfix_notMem_lowerBounds`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

section General

variable {S : Type*}

/-- Antichains of a relation, as a statement about pairs. -/
private theorem setOf_not_forall_eq (r : S → S → Prop) :
    {L : Set S | ¬ ∀ x ∈ L, ∀ y ∈ L, r x y → x = y} =
      {L | ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ r x y} := by
  ext L
  simp [and_comm]

/-- For every relation `r`, the sets that are not `r`-antichains form a `3`-dependence system.
In particular this holds for the shuffle codes of index `n` [JurgensenKonstantinidis1997, §6,
p. 552], which are the antichains of `IShuffle n`, `OShuffle n`, `PShuffle n` and
`SShuffle n`. -/
theorem isNDependenceSystem_setOf_not_isAntichain (r : S → S → Prop) :
    IsNDependenceSystem 3 {L : Set S | ¬ IsAntichain r L} := by
  have h (L : Set S) : IsAntichain r L ↔ ∀ x ∈ L, ∀ y ∈ L, r x y → x = y :=
    ⟨fun h _ hx _ hy hr => by_contra fun hne => h hx hy hne hr,
      fun h _ hx _ hy hne hr => hne (h _ hx _ hy hr)⟩
  simp only [h, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

end General

section Codes

variable {α : Type*}

/-- Prefix codes: the languages that are not prefix-free form a `3`-dependence system
[JurgensenKonstantinidis1997, §6, p. 550, and Example 7.2, p. 566]. Unlike `prefixDependent`,
this system does not make the empty word dependent. -/
theorem isNDependenceSystem_setOf_not_isPrefixFree :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsPrefixFree L} := by
  simp only [IsPrefixFree, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_s)`, p. 550, and Example 7.2, p. 566]**
The languages that are not suffix-free form a `3`-dependence system `D_s`. -/
theorem isNDependenceSystem_setOf_not_isSuffixFree :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsSuffixFree L} := by
  simp only [IsSuffixFree, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_b)`, p. 551]** `D_b = D_p ∪ D_s`, so the
languages that are not bifix codes form a `3`-dependence system. -/
theorem isNDependenceSystem_setOf_not_isBiprefix :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsBiprefix L} := by
  have h : {L : Set (List α) | ¬ IsBiprefix L} =
      {L | ¬ IsPrefixFree L} ∪ {L | ¬ IsSuffixFree L} := by
    ext L
    simp only [IsBiprefix, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  rw [h]
  exact isNDependenceSystem_setOf_not_isPrefixFree.union isNDependenceSystem_setOf_not_isSuffixFree

/-- **[JurgensenKonstantinidis1997, §6, p. 552, and Example 7.2, p. 566]** The languages that are
not infix codes form a `3`-dependence system `D_i = D_{i₁}`. -/
theorem isNDependenceSystem_setOf_not_isInfixFree :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsInfixFree L} := by
  simp only [IsInfixFree, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, p. 552, and Example 7.2, p. 566]** The languages that are
not outfix codes form a `3`-dependence system `D_o = D_{o₁}`. -/
theorem isNDependenceSystem_setOf_not_isOutfixFree :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsOutfixFree L} := by
  simp only [IsOutfixFree, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_h)`, p. 553]** `D_h = ⋃ₙ D_{iₙ}` is a
`3`-dependence system: the languages that are not hypercodes form a `3`-dependence system. The
identity `D_h = ⋃ₙ D_{iₙ}` is `isHypercode_iff_forall_isAntichain_iShuffle`. -/
theorem isNDependenceSystem_setOf_not_isHypercode :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsHypercode L} := by
  simp only [IsHypercode, setOf_not_forall_eq]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_pi)`, p. 556]** The languages that are not
p-infix form a `3`-dependence system `D_pi`. -/
theorem isNDependenceSystem_setOf_not_isPInfix :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsPInfix L} := by
  have h : {L : Set (List α) | ¬ IsPInfix L} =
      {L | ∃ v ∈ L, ∃ w ∈ L, ∃ u₁ u₂, u₂ ≠ [] ∧ u₁ ++ v ++ u₂ = w} := by
    ext L
    simp only [IsPInfix, Set.mem_ofPred_eq, not_forall]
    exact ⟨fun ⟨v, hv, u₁, u₂, hw, hne⟩ => ⟨v, hv, _, hw, u₁, u₂, hne, rfl⟩,
      fun ⟨v, hv, _, hw, u₁, u₂, hne, h⟩ => ⟨v, hv, u₁, u₂, h ▸ hw, hne⟩⟩
  rw [h]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, p. 556]** Dually, the languages that are not s-infix form
a `3`-dependence system `D_si`. -/
theorem isNDependenceSystem_setOf_not_isSInfix :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsSInfix L} := by
  have h : {L : Set (List α) | ¬ IsSInfix L} =
      {L | ∃ v ∈ L, ∃ w ∈ L, ∃ u₁ u₂, u₁ ≠ [] ∧ u₁ ++ v ++ u₂ = w} := by
    ext L
    simp only [IsSInfix, Set.mem_ofPred_eq, not_forall]
    exact ⟨fun ⟨v, hv, u₁, u₂, hw, hne⟩ => ⟨v, hv, _, hw, u₁, u₂, hne, rfl⟩,
      fun ⟨v, hv, _, hw, u₁, u₂, hne, h⟩ => ⟨v, hv, u₁, u₂, h ▸ hw, hne⟩⟩
  rw [h]
  exact isNDependenceSystem_setOf_exists_rel _

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_ol-free)`, p. 555]** The languages that are
not overlap-free form a `3`-dependence system `D_ol-free`. -/
theorem isNDependenceSystem_setOf_not_isOverlapFree :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsOverlapFree L} := by
  have h : {L : Set (List α) | ¬ IsOverlapFree L} =
      {L | ∃ x ∈ L, ∃ y ∈ L, ∃ u₁ u₂ u₃ : List α, u₁ ≠ [] ∧ u₂ ≠ [] ∧ u₃ ≠ [] ∧
        x = u₁ ++ u₂ ∧ y = u₂ ++ u₃} := by
    ext L
    simp only [IsOverlapFree, Set.mem_ofPred_eq, not_forall, not_not]
    exact ⟨fun ⟨u₁, u₂, u₃, h₁, h₂, h₃, hx, hy⟩ => ⟨_, hx, _, hy, u₁, u₂, u₃, h₁, h₂, h₃, rfl, rfl⟩,
      fun ⟨_, hx, _, hy, u₁, u₂, u₃, h₁, h₂, h₃, ex, ey⟩ =>
        ⟨u₁, u₂, u₃, h₁, h₂, h₃, ex ▸ hx, ey ▸ hy⟩⟩
  rw [h]
  exact isNDependenceSystem_setOf_exists_rel _

/-- The languages containing the empty word form a `3`-dependence system. -/
private theorem isNDependenceSystem_setOf_nil_mem :
    IsNDependenceSystem 3 {L : Set (List α) | [] ∈ L} := by
  simpa using isNDependenceSystem_setOf_exists_rel (S := List α) fun x y => x = [] ∧ y = []

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_solid)`, p. 555]**
`D_solid = D_i ∪ D_ol-free`, and the languages that are not solid codes form a `3`-dependence
system. Here `IsSolid` also excludes the empty word, a dependence of one word. -/
theorem isNDependenceSystem_setOf_not_isSolid :
    IsNDependenceSystem 3 {L : Set (List α) | ¬ IsSolid L} := by
  have h : {L : Set (List α) | ¬ IsSolid L} =
      ({L | [] ∈ L} ∪ {L | ¬ IsInfixFree L}) ∪ {L | ¬ IsOverlapFree L} := by
    ext L
    simp only [IsSolid, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  rw [h]
  exact (isNDependenceSystem_setOf_nil_mem.union isNDependenceSystem_setOf_not_isInfixFree).union
    isNDependenceSystem_setOf_not_isOverlapFree

/-! ### The hierarchies `𝓛_{m,{𝓛_p,𝓛_s}}` and `𝓛_{m,{𝓛_i,𝓛_o}}` -/

/-- **[JurgensenKonstantinidis1997, Example 7.1, p. 565]** The `n`-ps-codes are the class
`𝓛_{n+1,{𝓛_p,𝓛_s}}`. -/
theorem isNPSCode_iff_isMIndependent {n : ℕ} {L : Set (List α)} :
    IsNPSCode n L ↔
      IsMIndependent (n + 1) ![{L | ¬ IsPrefixFree L}, {L | ¬ IsSuffixFree L}] L := by
  classical
  constructor
  · intro h L' hL' hc
    have hfin : L'.Finite := Set.finite_of_encard_le_coe hc.le
    have hcard : hfin.toFinset.card ≤ n := by
      rw [hfin.encard_eq_coe_toFinset_card] at hc
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hc)
    rcases h hfin.toFinset (by simpa using hL') hcard with hp | hs
    · exact ⟨0, by simpa using hp⟩
    · exact ⟨1, by simpa using hs⟩
  · intro h F hF hcard
    obtain ⟨i, hi⟩ := h F hF (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.lt_succ_of_le hcard)
    fin_cases i
    · exact Or.inl (by simpa using hi)
    · exact Or.inr (by simpa using hi)

/-- **[JurgensenKonstantinidis1997, Example 7.2, p. 566]** For `m ≥ 5`,
`𝓛_{m,{𝓛_p,𝓛_s}} = 𝓛_p ∪ 𝓛_s`, by Theorem 7.5(b) with two `3`-dependence systems. -/
theorem isMIndependent_prefix_suffix_iff {m : ℕ} (hm : 5 ≤ m) {L : Set (List α)} :
    IsMIndependent m ![{L | ¬ IsPrefixFree L}, {L | ¬ IsSuffixFree L}] L ↔
      IsPrefixFree L ∨ IsSuffixFree L := by
  rw [isMIndependent_iff_exists_notMem (n := ![3, 3]) (fun i => by
    fin_cases i
    · exact isNDependenceSystem_setOf_not_isPrefixFree
    · exact isNDependenceSystem_setOf_not_isSuffixFree)
    (by simp only [Fin.sum_univ_two]; simp; omega)]
  simp [Fin.exists_fin_two]

/-- **[JurgensenKonstantinidis1997, Example 7.2, p. 566]** For `m ≥ 5`,
`𝓛_{m,{𝓛_i,𝓛_o}} = 𝓛_i ∪ 𝓛_o`, by Theorem 7.5(b) with two `3`-dependence systems. -/
theorem isMIndependent_infix_outfix_iff {m : ℕ} (hm : 5 ≤ m) {L : Set (List α)} :
    IsMIndependent m ![{L | ¬ IsInfixFree L}, {L | ¬ IsOutfixFree L}] L ↔
      IsInfixFree L ∨ IsOutfixFree L := by
  rw [isMIndependent_iff_exists_notMem (n := ![3, 3]) (fun i => by
    fin_cases i
    · exact isNDependenceSystem_setOf_not_isInfixFree
    · exact isNDependenceSystem_setOf_not_isOutfixFree)
    (by simp only [Fin.sum_univ_two]; simp; omega)]
  simp [Fin.exists_fin_two]

/-! ### Semaphore codes and the smallest dependence-definable classes containing them -/

/-- **[JurgensenKonstantinidis1997, §6, p. 558]** The p-infix codes (of nonempty words) form the
smallest class of languages that is the class of independent sets of a dependence system and
contains all right semaphore codes. -/
theorem isLeast_setOf_isPInfix :
    IsLeast {𝓛 : Set (Set (List α)) | (∃ D, IsDependenceSystem D ∧ 𝓛 = {L | L ∉ D}) ∧
        {K | IsRightSemaphore K} ⊆ 𝓛} {L | [] ∉ L ∧ IsPInfix L} := by
  have hD : IsNDependenceSystem 3 ({L | [] ∈ L} ∪ {L : Set (List α) | ¬ IsPInfix L}) :=
    isNDependenceSystem_setOf_nil_mem.union isNDependenceSystem_setOf_not_isPInfix
  refine ⟨⟨⟨_, hD.isDependenceSystem, by ext; simp⟩, fun K hK => ⟨hK.1, hK.isPInfix⟩⟩, ?_⟩
  rintro _ ⟨⟨D, hDs, rfl⟩, hsub⟩ L ⟨h0, hL⟩
  obtain ⟨K, hK, hLK⟩ := (isPInfix_iff_exists_isRightSemaphore h0).mp hL
  exact fun h => hsub hK (hDs.mem_of_subset h hLK)

/-- The exclusion of the empty word in `isLeast_setOf_isPInfix` is needed: the class
`{L | [] ∉ L}` of a dependence system contains all right semaphore codes but not the p-infix
language `{[]}`. -/
theorem setOf_isPInfix_notMem_lowerBounds :
    {L : Set (List α) | IsPInfix L} ∉ lowerBounds
      {𝓛 : Set (Set (List α)) | (∃ D, IsDependenceSystem D ∧ 𝓛 = {L | L ∉ D}) ∧
        {K | IsRightSemaphore K} ⊆ 𝓛} := by
  intro h
  have hD : IsDependenceSystem {L : Set (List α) | [] ∈ L} :=
    isNDependenceSystem_setOf_nil_mem.isDependenceSystem
  have hmem := h ⟨⟨_, hD, rfl⟩, fun K hK => hK.1⟩
    (show IsPInfix ({[]} : Set (List α)) from fun v hv u₁ u₂ hw => by simp_all)
  exact hmem rfl

/-- **[JurgensenKonstantinidis1997, §6, p. 558]** Dually, the s-infix codes (of nonempty words)
form the smallest class of languages that is the class of independent sets of a dependence system
and contains all left semaphore codes. -/
theorem isLeast_setOf_isSInfix :
    IsLeast {𝓛 : Set (Set (List α)) | (∃ D, IsDependenceSystem D ∧ 𝓛 = {L | L ∉ D}) ∧
        {K | IsLeftSemaphore K} ⊆ 𝓛} {L | [] ∉ L ∧ IsSInfix L} := by
  have hD : IsNDependenceSystem 3 ({L | [] ∈ L} ∪ {L : Set (List α) | ¬ IsSInfix L}) :=
    isNDependenceSystem_setOf_nil_mem.union isNDependenceSystem_setOf_not_isSInfix
  refine ⟨⟨⟨_, hD.isDependenceSystem, by ext; simp⟩, fun K hK => ⟨hK.1, hK.isSInfix⟩⟩, ?_⟩
  rintro _ ⟨⟨D, hDs, rfl⟩, hsub⟩ L ⟨h0, hL⟩
  obtain ⟨K, hK, hLK⟩ := (isSInfix_iff_exists_isLeftSemaphore h0).mp hL
  exact fun h => hsub hK (hDs.mem_of_subset h hLK)

end Codes

end Cslib.Language
