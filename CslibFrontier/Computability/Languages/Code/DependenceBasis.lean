/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.DependenceHierarchy

import Mathlib.Tactic.FinCases

/-!
# Bases of dependence systems, and the `n`-codes as a class `𝓛_{m,𝕃}`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, Definition 6.3, p. 547] call an
independent set `X` of a dependence system `D` on `S` a *basis* of `S` if its span `⟨X⟩` is all
of `S`. This module defines bases (`IsDepBasis`) and proves their first properties:

* for a family closed under supersets (in particular a dependence system), the bases are exactly
  the maximal independent sets (`isDepBasis_iff_maximal`, our own);
* by Theorem 10.4, every independent set of a dependence system is contained in a basis
  (`exists_isDepBasis_superset`);
* the maximal codes are the bases of the dependence system of Example 6.1, whose dependent sets
  are the languages that are not codes (`isMaximalCode_iff_isDepBasis`, our own);
* without transitivity (Definition 6.4) bases need not have equal cardinality: for the
  dependence system on `{0, 1, 2}` of the example after Lemma 6.1, p. 548, both `{0, 2}` and `{1}`
  are bases (`isDepBasis_example`). Definition 6.3 defines bases for every dependence system;
  the chapter says only that bases and dimension can be defined "in a meaningful way" for transitive
  ones (p. 548).

Example 7.1, p. 565, also states that the `n`-codes are obtained as the class `𝓛_{n+1,𝕃}` for
`𝕃 = {𝓛_code}` (`isNCode_iff_isMIndependent`); the `n`-ps-code half of Example 7.1 is
`isNPSCode_iff_isMIndependent`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

section Basis

variable {S : Type*} {D : Set (Set S)} {X : Set S}

/-- Definition 6.3 [JurgensenKonstantinidis1997, p. 547]: `X` is a *basis* (of the ambient set
`S`) for `D` if `X` is independent and every element of `S` depends on `X`. -/
@[expose] def IsDepBasis (D : Set (Set S)) (X : Set S) : Prop :=
  X ∉ D ∧ depSpan D X = Set.univ

/-- A maximal independent set is a basis: every element outside it makes it dependent. The
chapter does not state this characterization of bases; it is our own. -/
theorem Maximal.isDepBasis (h : Maximal (· ∉ D) X) : IsDepBasis D X := by
  refine ⟨h.1, Set.eq_univ_of_forall fun a => ?_⟩
  by_cases ha : a ∈ X
  · exact Or.inl ha
  · refine Or.inr ⟨X, subset_rfl, h.1, by_contra fun hins => ?_⟩
    exact ha (h.2 (y := insert a X) hins (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- For a family closed under supersets (in particular a dependence system), the bases are
exactly the maximal independent sets. The chapter does not state this; it is our own result. -/
theorem isDepBasis_iff_maximal (hD : IsUpperSet D) : IsDepBasis D X ↔ Maximal (· ∉ D) X := by
  refine ⟨fun ⟨hX, hspan⟩ => ⟨hX, fun Y hY hXY a haY => ?_⟩, Maximal.isDepBasis⟩
  rcases (hspan.symm ▸ Set.mem_univ a : a ∈ depSpan D X) with ha | ⟨X', hX', -, hdep⟩
  · exact ha
  · refine (hY (hD (Set.insert_subset haY (hX'.trans hXY)) hdep)).elim

/-- Definition 6.3 with Theorem 10.4 [JurgensenKonstantinidis1997, pp. 547 and 584]: every
independent set of a dependence system is contained in a basis. Theorem 10.4 gives a maximal
independent superset; that it is a basis is our own step (`Maximal.isDepBasis`). -/
theorem exists_isDepBasis_superset (hD : IsDependenceSystem D) (hX : X ∉ D) :
    ∃ B, X ⊆ B ∧ IsDepBasis D B := by
  obtain ⟨B, hXB, hB⟩ := exists_maximal_independent hD hX
  exact ⟨B, hXB, Maximal.isDepBasis hB⟩

/-- For the dependence system on `{0, 1, 2}` of the example after Lemma 6.1
[JurgensenKonstantinidis1997, p. 548], whose dependent sets contain `{0, 1}` or `{1, 2}`, both
`{0, 2}` and `{1}` are bases, so bases of a (non-transitive) dependence system can have different
cardinalities. -/
theorem isDepBasis_example :
    let D : Set (Set (Fin 3)) := {L | {0, 1} ⊆ L ∨ {1, 2} ⊆ L}
    IsDepBasis D {0, 2} ∧ IsDepBasis D {1} := by
  intro D
  have hD : IsUpperSet D := fun _ _ hLM h => h.imp (·.trans hLM) (·.trans hLM)
  refine ⟨(isDepBasis_iff_maximal hD).mpr ⟨?_, fun Y hY hXY a _ => ?_⟩,
    (isDepBasis_iff_maximal hD).mpr ⟨?_, fun Y hY hXY a _ => ?_⟩⟩
  · simp [D, Set.insert_subset_iff]
  · fin_cases a
    · simp
    · exact (hY (Or.inl (Set.insert_subset (hXY (by simp)) (by simpa)))).elim
    · simp
  · simp [D, Set.insert_subset_iff]
  · fin_cases a
    · exact (hY (Or.inl (Set.insert_subset (by simpa) (by simpa using hXY)))).elim
    · simp
    · exact (hY (Or.inr (Set.insert_subset (by simpa using hXY) (by simpa)))).elim

end Basis

section Codes

variable {α : Type*}

/-- The maximal codes are the bases of the dependence system of Example 6.1
[JurgensenKonstantinidis1997, pp. 546–547], whose dependent sets are the languages that are not
codes. The chapter does not state this; it is our own corollary. -/
theorem isMaximalCode_iff_isDepBasis {C : Set (List α)} :
    IsMaximalCode C ↔ IsDepBasis {L | ¬ IsUniquelyDecodable L} C := by
  have hD : IsUpperSet {L : Set (List α) | ¬ IsUniquelyDecodable L} :=
    fun _ _ hLM h hM => h (hM.anti hLM)
  rw [isDepBasis_iff_maximal hD]
  simp only [Set.mem_ofPred_eq, not_not]
  refine ⟨fun ⟨hC, hmax⟩ => ⟨hC, fun Y hY hCY w hwY => by_contra fun hw =>
      hmax w hw (hY.anti (Set.insert_subset hwY hCY))⟩,
    fun ⟨hC, hmax⟩ => ⟨hC, fun w hw hins => hw ?_⟩⟩
  exact hmax (y := insert w C) hins (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- **[JurgensenKonstantinidis1997, Example 7.1, p. 565]** The `n`-codes are the class
`𝓛_{n+1,𝕃}` for `𝕃 = {𝓛_code}`. -/
theorem isNCode_iff_isMIndependent {n : ℕ} {L : Set (List α)} :
    IsNCode n L ↔ IsMIndependent (n + 1) ![{L | ¬ IsUniquelyDecodable L}] L := by
  classical
  constructor
  · intro h L' hL' hc
    have hfin : L'.Finite := Set.finite_of_encard_le_coe hc.le
    have hcard : hfin.toFinset.card ≤ n := by
      rw [hfin.encard_eq_coe_toFinset_card] at hc
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hc)
    exact ⟨0, by simpa using h hfin.toFinset (by simpa using hL') hcard⟩
  · intro h F hF hcard
    obtain ⟨i, hi⟩ := h F hF (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.lt_succ_of_le hcard)
    fin_cases i
    simpa using hi

end Codes

end Cslib.Language
