/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.MultiStructural.ParallelPlay
public import Mathlib.ModelTheory.Order
import Mathlib.Tactic.FinCases

/-!
# Multi-structural games and parallel play: checked instances and boundaries

This module-system client imports `CslibFrontier.Logics.FirstOrder.MultiStructural.ParallelPlay`
ordinarily (without `import all`) and exercises the public multi-structural game API on concrete
structures:

* **Linear-order separation boundary (Fagin–Lenchner–Regan–Vyas, Figure 1).** Over
  `FirstOrder.Language.order` (`Fin 3` vs `Fin 2`), Duplicator wins the 2-round multi-structural
  game (`not_msGameWins_two_lo3_lo2`), so no first-order sentence with at most 2 quantifiers
  separates them (`no_two_quantifier_separates_lo3_lo2`), whereas Spoiler wins in 3 rounds with an
  explicit `[.ex, .ex, .ex]` strategy (`msGameWins_three_lo3_lo2`), yielding a separating formula
  with at most 3 quantifiers.
* **Vocabularies with constants (`HasNoHigherFunctions`, not `IsRelational`).** Concrete checks of
  `MatchingPair`, `AtomFact.Holds`, `atomicType`, `atomicDiagramFormula`, and
  `msGameWins_discard_left` on a language with two constants and a unary relation.
* **Parallel play on non-pre-separated and pre-separated boards.** A concrete non-pre-separated
  application of `parallelPlay` and `PatternStrategy.combine` discharging final-board
  cross-separation via `finalLeft`/`finalRight` equation lemmas (with overlapping right-hand board
  sets), together with a mixed-pattern application of `generalizedParallelPlay`.
-/

public section

open FirstOrder Language Structure
open Cslib.Logic.FO.MultiStructural

namespace Cslib.Tests.MultiStructural

/-! ### Linear orders (`Fin 3` vs `Fin 2`, Fagin–Lenchner–Regan–Vyas Figure 1) -/

instance instFiniteOrderRelations : Finite (Σ l, Language.order.Relations l) := by
  refine Finite.of_equiv Unit ⟨fun _ => ⟨2, leSymb⟩, fun _ => (), fun _ => rfl, ?_⟩
  rintro ⟨_, R⟩
  cases R
  rfl

instance instFiniteOrderConstants : Finite Language.order.Constants :=
  inferInstanceAs (Finite Empty)

/-- The `n`-element finite linear order as a `0`-pebbled structure over `Language.order`. -/
@[expose] def lo (n : ℕ) [NeZero n] : PebbledStructure.{0, 0, 0} Language.order 0 where
  carrier := Fin n
  struct := Language.orderStructure (Fin n)
  nonempty := ⟨0⟩
  pebbles := Fin.elim0

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem matchingPair_lo_two {m n : ℕ} [NeZero m] [NeZero n]
    (a₀ a₁ : Fin m) (b₀ b₁ : Fin n)
    (h01 : a₀ ≤ a₁ ↔ b₀ ≤ b₁) (h10 : a₁ ≤ a₀ ↔ b₁ ≤ b₀) :
    MatchingPair (((lo m).addPebble a₀).addPebble a₁) (((lo n).addPebble b₀).addPebble b₁) := by
  let pa : Fin 2 → Fin m := (((lo m).addPebble a₀).addPebble a₁).pebbles
  let pb : Fin 2 → Fin n := (((lo n).addPebble b₀).addPebble b₁).pebbles
  have hpa0 : pa 0 = a₀ := rfl
  have hpa1 : pa 1 = a₁ := rfl
  have hpb0 : pb 0 = b₀ := rfl
  have hpb1 : pb 1 = b₁ := rfl
  have hle : ∀ i j : Fin 2, pa i ≤ pa j ↔ pb i ≤ pb j := by
    intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp only [le_refl]
    · rw [hpa0, hpa1, hpb0, hpb1]; exact h01
    · rw [hpa0, hpa1, hpb0, hpb1]; exact h10
    · simp only [le_refl]
  refine ⟨?_, ?_⟩
  · rintro (i | c) (j | c)
    · simp only [PebbledStructure.evalAtom_inl]
      change pa i = pa j ↔ pb i = pb j
      rw [le_antisymm_iff, le_antisymm_iff, hle i j, hle j i]
    · exact c.elim
    · exact c.elim
    · exact c.elim
  · intro l R f
    cases R
    have h0 : ∃ i : Fin 2, f 0 = .inl i := by
      cases h : f 0 with
      | inl i => exact ⟨i, rfl⟩
      | inr c => exact c.elim
    have h1 : ∃ j : Fin 2, f 1 = .inl j := by
      cases h : f 1 with
      | inl j => exact ⟨j, rfl⟩
      | inr c => exact c.elim
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := h1
    change @LE.le (Fin m) _ ((((lo m).addPebble a₀).addPebble a₁).evalAtom (f 0))
        ((((lo m).addPebble a₀).addPebble a₁).evalAtom (f 1)) ↔
      @LE.le (Fin n) _ ((((lo n).addPebble b₀).addPebble b₁).evalAtom (f 0))
        ((((lo n).addPebble b₀).addPebble b₁).evalAtom (f 1))
    rw [hi, hj, PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl,
      PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl]
    exact hle i j

/-- In the 0-round MS game on `({lo 3}, {lo 2})`, Spoiler loses because the two unpebbled linear
orders form a matching pair. -/
theorem not_msGameWins_zero_lo3_lo2 : ¬ MSGameWins Language.order 0 {lo 3} {lo 2} := by
  rw [msGameWins_zero_iff]
  intro h
  refine h (lo 3) rfl (lo 2) rfl ⟨?_, ?_⟩
  · rintro (i | c) _
    · exact i.elim0
    · exact c.elim
  · intro _ R f
    cases R
    rcases f 0 with i | c
    · exact i.elim0
    · exact c.elim

/-- Duplicator wins the 2-round multi-structural game on `({lo 3}, {lo 2})`
(Fagin–Lenchner–Regan–Vyas, Figure 1). -/
theorem not_msGameWins_two_lo3_lo2 : ¬ MSGameWins Language.order 2 {lo 3} {lo 2} := by
  rw [msGameWins_iff_exists_pattern]
  rintro ⟨P, hlen, hwin⟩
  rcases P with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons,
    Nat.reduceEqDiff, Nat.succ.injEq] at hlen
  cases q₁ <;> cases q₂
  · -- Pattern `[.ex, .ex]`
    rw [spoilerWinsWithPattern_ex_iff] at hwin
    obtain ⟨m₁, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_ex_iff] at hwin
    obtain ⟨m₂, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_nil_iff] at hwin
    let A₀ : ↥({lo 3} : Set (PebbledStructure Language.order 0)) := ⟨lo 3, rfl⟩
    let a₀ : Fin 3 := m₁ A₀
    let A₁ : ↥{ A' | ∃ A : ↥({lo 3} : Set _), A' = A.val.addPebble (m₁ A) } :=
      ⟨(lo 3).addPebble a₀, ⟨A₀, rfl⟩⟩
    let a₁ : Fin 3 := m₂ A₁
    have hA₂ : ((lo 3).addPebble a₀).addPebble a₁ ∈
        { A' | ∃ A : ↥{ A' | ∃ A : ↥({lo 3} : Set _), A' = A.val.addPebble (m₁ A) },
          A' = A.val.addPebble (m₂ A) } := ⟨A₁, rfl⟩
    have hmemB : ∀ b₀ b₁ : Fin 2,
        ((lo 2).addPebble b₀).addPebble b₁ ∈ obliviousExtend (obliviousExtend {lo 2}) :=
      fun b₀ b₁ =>
        mem_obliviousExtend_iff.2
          ⟨(lo 2).addPebble b₀, mem_obliviousExtend_iff.2 ⟨lo 2, rfl, b₀, rfl⟩, b₁, rfl⟩
    rcases lt_trichotomy a₀ a₁ with hlt | heq | hgt
    · exact hwin _ hA₂ _ (hmemB 0 1)
        (matchingPair_lo_two a₀ a₁ 0 1 (by simp [hlt.le]) (by simp [not_le.2 hlt]))
    · exact hwin _ hA₂ _ (hmemB 0 0)
        (matchingPair_lo_two a₀ a₁ 0 0 (by simp [heq]) (by simp [heq]))
    · exact hwin _ hA₂ _ (hmemB 1 0)
        (matchingPair_lo_two a₀ a₁ 1 0 (by simp [not_le.2 hgt]) (by simp [hgt.le]))
  · -- Pattern `[.ex, .all]`
    rw [spoilerWinsWithPattern_ex_iff] at hwin
    obtain ⟨m₁, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_all_iff] at hwin
    obtain ⟨m₂, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_nil_iff] at hwin
    let A₀ : ↥({lo 3} : Set (PebbledStructure Language.order 0)) := ⟨lo 3, rfl⟩
    have hmemA : ∀ a₁ : Fin 3,
        ((lo 3).addPebble (m₁ A₀)).addPebble a₁ ∈
          obliviousExtend { A' | ∃ A : ↥({lo 3} : Set _), A' = A.val.addPebble (m₁ A) } :=
      fun a₁ => mem_obliviousExtend_iff.2 ⟨(lo 3).addPebble (m₁ A₀), ⟨A₀, rfl⟩, a₁, rfl⟩
    let B₁ : Fin 2 → ↥(obliviousExtend ({lo 2} : Set (PebbledStructure Language.order 0))) :=
      fun b₀ => ⟨(lo 2).addPebble b₀, mem_obliviousExtend_iff.2 ⟨lo 2, rfl, b₀, rfl⟩⟩
    have hmemB : ∀ b₀ : Fin 2,
        ((lo 2).addPebble b₀).addPebble (m₂ (B₁ b₀)) ∈
          { B' | ∃ B : ↥(obliviousExtend ({lo 2} : Set _)), B' = B.val.addPebble (m₂ B) } :=
      fun b₀ => ⟨B₁ b₀, rfl⟩
    rcases fin3_cases (m₁ A₀) with ha₀ | ha₀ | ha₀
    · rw [ha₀] at hmemA
      have hB := hmemB 0
      rcases fin2_cases (m₂ (B₁ 0)) with hb₁ | hb₁
      · rw [hb₁] at hB
        exact hwin _ (hmemA 0) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 0 0 0 0 (by decide) (by decide))
      · rw [hb₁] at hB
        exact hwin _ (hmemA 1) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 0 1 0 1 (by decide) (by decide))
    · rw [ha₀] at hmemA
      have hB := hmemB 0
      rcases fin2_cases (m₂ (B₁ 0)) with hb₁ | hb₁
      · rw [hb₁] at hB
        exact hwin _ (hmemA 1) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 1 1 0 0 (by decide) (by decide))
      · rw [hb₁] at hB
        exact hwin _ (hmemA 2) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 1 2 0 1 (by decide) (by decide))
    · rw [ha₀] at hmemA
      have hB := hmemB 1
      rcases fin2_cases (m₂ (B₁ 1)) with hb₁ | hb₁
      · rw [hb₁] at hB
        exact hwin _ (hmemA 0) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 2 0 1 0 (by decide) (by decide))
      · rw [hb₁] at hB
        exact hwin _ (hmemA 2) _ hB
          (matchingPair_lo_two (m := 3) (n := 2) 2 2 1 1 (by decide) (by decide))
  · -- Pattern `[.all, .ex]`
    rw [spoilerWinsWithPattern_all_iff] at hwin
    obtain ⟨m₁, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_ex_iff] at hwin
    obtain ⟨m₂, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_nil_iff] at hwin
    let B₀ : ↥({lo 2} : Set (PebbledStructure Language.order 0)) := ⟨lo 2, rfl⟩
    let A₁ : Fin 3 → ↥(obliviousExtend ({lo 3} : Set (PebbledStructure Language.order 0))) :=
      fun a₀ => ⟨(lo 3).addPebble a₀, mem_obliviousExtend_iff.2 ⟨lo 3, rfl, a₀, rfl⟩⟩
    have hmemA : ∀ a₀ : Fin 3,
        ((lo 3).addPebble a₀).addPebble (m₂ (A₁ a₀)) ∈
          { A' | ∃ A : ↥(obliviousExtend ({lo 3} : Set _)), A' = A.val.addPebble (m₂ A) } :=
      fun a₀ => ⟨A₁ a₀, rfl⟩
    have hmemB : ∀ b₁ : Fin 2,
        ((lo 2).addPebble (m₁ B₀)).addPebble b₁ ∈
          obliviousExtend { B' | ∃ B : ↥({lo 2} : Set _), B' = B.val.addPebble (m₁ B) } :=
      fun b₁ => mem_obliviousExtend_iff.2 ⟨(lo 2).addPebble (m₁ B₀), ⟨B₀, rfl⟩, b₁, rfl⟩
    rcases fin2_cases (m₁ B₀) with hb₀ | hb₀
    · rw [hb₀] at hmemB
      have hA := hmemA 0
      rcases fin3_cases (m₂ (A₁ 0)) with ha₁ | ha₁ | ha₁
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 0)
          (matchingPair_lo_two (m := 3) (n := 2) 0 0 0 0 (by decide) (by decide))
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 1)
          (matchingPair_lo_two (m := 3) (n := 2) 0 1 0 1 (by decide) (by decide))
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 1)
          (matchingPair_lo_two (m := 3) (n := 2) 0 2 0 1 (by decide) (by decide))
    · rw [hb₀] at hmemB
      have hA := hmemA 2
      rcases fin3_cases (m₂ (A₁ 2)) with ha₁ | ha₁ | ha₁
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 0)
          (matchingPair_lo_two (m := 3) (n := 2) 2 0 1 0 (by decide) (by decide))
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 0)
          (matchingPair_lo_two (m := 3) (n := 2) 2 1 1 0 (by decide) (by decide))
      · rw [ha₁] at hA
        exact hwin _ hA _ (hmemB 1)
          (matchingPair_lo_two (m := 3) (n := 2) 2 2 1 1 (by decide) (by decide))
  · -- Pattern `[.all, .all]`
    rw [spoilerWinsWithPattern_all_iff] at hwin
    obtain ⟨m₁, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_all_iff] at hwin
    obtain ⟨m₂, hwin⟩ := hwin
    rw [spoilerWinsWithPattern_nil_iff] at hwin
    let B₀ : ↥({lo 2} : Set (PebbledStructure Language.order 0)) := ⟨lo 2, rfl⟩
    let b₀ : Fin 2 := m₁ B₀
    let B₁ : ↥{ B' | ∃ B : ↥({lo 2} : Set _), B' = B.val.addPebble (m₁ B) } :=
      ⟨(lo 2).addPebble b₀, ⟨B₀, rfl⟩⟩
    let b₁ : Fin 2 := m₂ B₁
    have hA₂ : ((lo 3).addPebble b₀.castSucc).addPebble b₁.castSucc ∈
        obliviousExtend (obliviousExtend {lo 3}) :=
      mem_obliviousExtend_iff.2
        ⟨(lo 3).addPebble b₀.castSucc,
          mem_obliviousExtend_iff.2 ⟨lo 3, rfl, b₀.castSucc, rfl⟩, b₁.castSucc, rfl⟩
    have hB₂ : ((lo 2).addPebble b₀).addPebble b₁ ∈
        { B' | ∃ B : ↥{ B' | ∃ B : ↥({lo 2} : Set _), B' = B.val.addPebble (m₁ B) },
          B' = B.val.addPebble (m₂ B) } := ⟨B₁, rfl⟩
    exact hwin _ hA₂ _ hB₂
      (matchingPair_lo_two b₀.castSucc b₁.castSucc b₀ b₁ (by simp) (by simp))

/-- By the Fundamental Theorem (`msGameWins_iff_exists_quantifierCount_le`), no first-order
sentence with at most 2 quantifiers separates `Fin 3` from `Fin 2`. -/
theorem no_two_quantifier_separates_lo3_lo2 :
    ¬ ∃ φ : Language.order.BoundedFormula Empty 0,
      quantifierCount φ ≤ 2 ∧ Separates φ {lo 3} {lo 2} := by
  rw [← msGameWins_iff_exists_quantifierCount_le]
  exact not_msGameWins_two_lo3_lo2

/-- Explicit winning `[.ex, .ex, .ex]` strategy for Spoiler on `({lo 3}, {lo 2})`, placing pebbles
on the three distinct elements `0, 1, 2 : Fin 3`. -/
def lo3VsLo2Strategy :
    PatternStrategy Language.order [.ex, .ex, .ex] {lo 3} {lo 2} :=
  let m₀ : ∀ A : ↥({lo 3} : Set (PebbledStructure Language.order 0)), A.val.carrier :=
    fun A => cast (congrArg PebbledStructure.carrier A.property).symm (0 : Fin 3)
  let m₁ : ∀ A : ↥{ A' | ∃ A : ↥({lo 3} : Set _), A' = A.val.addPebble (m₀ A) }, A.val.carrier :=
    fun A => cast (show Fin 3 = A.val.carrier by
      rcases A.property with ⟨⟨A₀, hA₀⟩, hEq⟩
      subst hA₀
      exact (congrArg PebbledStructure.carrier hEq).symm) (1 : Fin 3)
  let m₂ : ∀ A : ↥{ A' | ∃ A : ↥{ A' | ∃ A : ↥({lo 3} : Set _), A' = A.val.addPebble (m₀ A) },
      A' = A.val.addPebble (m₁ A) }, A.val.carrier :=
    fun A => cast (show Fin 3 = A.val.carrier by
      rcases A.property with ⟨⟨A₁, ⟨A₀, hA₀⟩, hEq₁⟩, hEq₂⟩
      subst hA₀; subst hEq₁
      exact (congrArg PebbledStructure.carrier hEq₂).symm) (2 : Fin 3)
  .ex m₀ (.ex m₁ (.ex m₂ .nil))

/-- Spoiler's 3-round `[.ex, .ex, .ex]` strategy wins on `({lo 3}, {lo 2})`, giving a separating
sentence with at most 3 quantifiers. -/
theorem msGameWins_three_lo3_lo2 :
    MSGameWins Language.order 3 {lo 3} {lo 2} ∧
      ∃ φ : Language.order.BoundedFormula Empty 0,
        quantifierCount φ ≤ 3 ∧ Separates φ {lo 3} {lo 2} := by
  have hwinStrat : lo3VsLo2Strategy.IsWinning := by
    rw [lo3VsLo2Strategy, PatternStrategy.isWinning_ex_iff, PatternStrategy.isWinning_ex_iff,
      PatternStrategy.isWinning_ex_iff, PatternStrategy.isWinning_nil_iff]
    rintro A ⟨⟨A₂, ⟨A₁, ⟨A₀, hA₀⟩, hA₁⟩, hA₂⟩, hA₃⟩ B hB hm
    simp only [mem_obliviousExtend_iff, Set.mem_singleton_iff] at hB
    rcases hB with ⟨_, ⟨_, ⟨_, rfl, b₀, rfl⟩, b₁, rfl⟩, b₂, rfl⟩
    subst hA₀; subst hA₁; subst hA₂; subst hA₃
    have h01 : (b₀ : Fin 2) ≠ (b₁ : Fin 2) := fun h => by
      have h' := (hm.eq_iff (.inl (Fin.last 0).castSucc.castSucc) (.inl (Fin.last 1).castSucc)).2
      simp only [PebbledStructure.evalAtom_inl, PebbledStructure.addPebble, Fin.snoc_castSucc,
        Fin.snoc_last] at h'
      exact absurd (show (0 : Fin 3) = 1 from h' h) (by decide)
    have h02 : (b₀ : Fin 2) ≠ (b₂ : Fin 2) := fun h => by
      have h' := (hm.eq_iff (.inl (Fin.last 0).castSucc.castSucc) (.inl (Fin.last 2))).2
      simp only [PebbledStructure.evalAtom_inl, PebbledStructure.addPebble, Fin.snoc_castSucc,
        Fin.snoc_last] at h'
      exact absurd (show (0 : Fin 3) = 2 from h' h) (by decide)
    have h12 : (b₁ : Fin 2) ≠ (b₂ : Fin 2) := fun h => by
      have h' := (hm.eq_iff (.inl (Fin.last 1).castSucc) (.inl (Fin.last 2))).2
      simp only [PebbledStructure.evalAtom_inl, PebbledStructure.addPebble, Fin.snoc_castSucc,
        Fin.snoc_last] at h'
      exact absurd (show (1 : Fin 3) = 2 from h' h) (by decide)
    rcases fin2_cases b₀ with hb₀ | hb₀ <;> rcases fin2_cases b₁ with hb₁ | hb₁ <;>
      rcases fin2_cases b₂ with hb₂ | hb₂ <;>
      first
      | exact h01 (hb₀.trans hb₁.symm)
      | exact h02 (hb₀.trans hb₂.symm)
      | exact h12 (hb₁.trans hb₂.symm)
  have hpat : SpoilerWinsWithPattern Language.order [.ex, .ex, .ex] {lo 3} {lo 2} :=
    spoilerWinsWithPattern_iff.2 ⟨lo3VsLo2Strategy, hwinStrat⟩
  have hms : MSGameWins Language.order 3 {lo 3} {lo 2} :=
    msGameWins_iff_exists_pattern.2 ⟨[.ex, .ex, .ex], rfl, hpat⟩
  exact ⟨hms, msGameWins_iff_exists_quantifierCount_le.1 hms⟩

/-! ### Vocabulary with constants (`HasNoHigherFunctions`, not `IsRelational`) -/

/-- A finite language with two constant symbols (`false`, `true`) and one unary relation. -/
@[expose] def constLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | _ + 1 => PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

/-- First constant symbol of `constLang`. -/
@[expose] def constC0 : constLang.Constants := (false : Bool)

/-- Second constant symbol of `constLang`. -/
@[expose] def constC1 : constLang.Constants := (true : Bool)

/-- Unary relation symbol of `constLang`. -/
@[expose] def constP : constLang.Relations 1 := ()

instance instHasNoHigherFunctionsConstLang : HasNoHigherFunctions constLang :=
  ⟨fun _ => inferInstanceAs (IsEmpty PEmpty)⟩

instance instFiniteConstLangRelations : Finite (Σ l, constLang.Relations l) := by
  refine Finite.of_equiv Unit ⟨fun _ => ⟨1, constP⟩, fun _ => (), fun _ => rfl, ?_⟩
  rintro ⟨l, R⟩
  match l, R with
  | 1, () => rfl

instance instFiniteConstLangConstants : Finite constLang.Constants :=
  inferInstanceAs (Finite Bool)

/-- A `0`-pebbled `constLang`-structure on `Bool` with constants `(c₀, c₁)` and unary relation `P`.
-/
@[expose] def cStruct (c₀ c₁ : Bool) (P : Bool → Prop) : PebbledStructure.{0, 0, 0} constLang 0
    where
  carrier := Bool
  struct :=
    { funMap := fun {l} f _ => match l, f with | 0, false => c₀ | 0, true => c₁
      RelMap := fun {l} R x => match l, R with | 1, () => P (x 0) }
  nonempty := ⟨false⟩
  pebbles := Fin.elim0

/-- `MatchingPair` checks equality between constants and relations evaluated on constants. -/
theorem constLang_matchingPair_boundaries :
    ¬ MatchingPair (cStruct false false (fun _ => False))
        (cStruct false true (fun _ => False)) ∧
      ¬ MatchingPair (cStruct false true (· = false))
          (cStruct false true (· = true)) ∧
      MatchingPair (cStruct false true (· = false))
        (cStruct true false (· = true)) := by
  refine ⟨fun h => ?_, fun h => ?_, ⟨?_, ?_⟩⟩
  · have heq := h.eq_iff (.inr constC0) (.inr constC1)
    rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr,
      PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr] at heq
    exact Bool.false_ne_true (heq.1 rfl)
  · have hrel := h.rel_iff (l := 1) constP (fun _ => .inr constC0)
    simp only [Function.comp_def, PebbledStructure.evalAtom_inr] at hrel
    exact Bool.false_ne_true (hrel.1 rfl)
  · rintro (i | c₁) (j | c₂)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr,
        PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr]
      cases c₁ <;> cases c₂ <;> (dsimp only [cStruct]; decide)
  · intro l R f
    match l, R with
    | 1, () =>
      change ((cStruct false true (· = false)).evalAtom (f 0) = false) ↔
        ((cStruct true false (· = true)).evalAtom (f 0) = true)
      rcases h : f 0 with i | c
      · exact i.elim0
      · rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr]
        cases c <;> (dsimp only [cStruct]; decide)

/-- `AtomFact.holds_inl`, `AtomFact.holds_inr`, `mem_atomicType_iff`, and
`satisfies_atomicDiagramFormula` agree on concrete `constLang`-structures. -/
theorem constLang_atomicType_and_diagram :
    let A := cStruct false true (· = false)
    let B := cStruct true false (· = true)
    (Sum.inl ⟨(.inr constC0, .inr constC1)⟩ : AtomFact constLang 0) ∉ atomicType A ∧
      (Sum.inr ⟨⟨1, constP⟩, fun _ => .inr constC0⟩ : AtomFact constLang 0) ∈ atomicType A ∧
      B.Satisfies (atomicDiagramFormula (atomicType A)) := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_atomicType_iff, AtomFact.holds_inl, PebbledStructure.evalAtom_inr]
    exact Bool.false_ne_true
  · simp only [mem_atomicType_iff, AtomFact.holds_inr, Function.comp_def,
      PebbledStructure.evalAtom_inr]
    rfl
  · rw [satisfies_atomicDiagramFormula]
    obtain ⟨-, -, hmatch⟩ := constLang_matchingPair_boundaries
    exact (matchingPair_iff_atomicType_eq.1 hmatch).symm

/-- Discarding a non-matching constant board via `msGameWins_discard_left` preserves the game
outcome, and `generalizedParallelPlay` combines sub-games with distinct sub-patterns `[.ex]` and
`[.all]` into `[.ex, .all]`. -/
theorem constLang_discard_and_generalizedParallelPlay :
    let A₀ := cStruct false false (· = true)
    let B₀ := cStruct false false (fun _ => False)
    let A₁ := cStruct false true (fun _ => True)
    let B₁ := cStruct false true (· = false)
    (MSGameWins constLang 1 {A₀, A₁} {B₀} ↔ MSGameWins constLang 1 ({A₀, A₁} \ {A₁}) {B₀}) ∧
      SpoilerWinsWithPattern constLang [.ex, .all] ({A₀} ∪ {A₁}) ({B₀} ∪ {B₁}) := by
  intro A₀ B₀ A₁ B₁
  have hdead10 : ∀ B ∈ ({B₀} : Set _), ¬ MatchingPair A₁ B := by
    rintro B rfl hm
    have heq := hm.eq_iff (.inr constC0) (.inr constC1)
    rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr,
      PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr] at heq
    exact Bool.false_ne_true (heq.2 rfl)
  have hdead01 : ¬ MatchingPair A₀ B₁ := fun hm => by
    have heq := hm.eq_iff (.inr constC0) (.inr constC1)
    rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr,
      PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr] at heq
    exact Bool.false_ne_true (heq.1 rfl)
  have hwin0 : SpoilerWinsWithPattern constLang [.ex] {A₀} {B₀} := by
    rw [spoilerWinsWithPattern_ex_iff]
    refine ⟨fun A => cast (congrArg PebbledStructure.carrier A.property).symm true, ?_⟩
    rw [spoilerWinsWithPattern_nil_iff]
    rintro _ ⟨⟨_, rfl⟩, rfl⟩ B hB hm
    rw [mem_obliviousExtend_iff] at hB
    rcases hB with ⟨_, rfl, b, rfl⟩
    have hrel := hm.rel_iff (l := 1) constP (fun _ => .inl 0)
    simp only [Function.comp_def, PebbledStructure.evalAtom_inl, PebbledStructure.addPebble,
      A₀, B₀, cStruct, constP] at hrel
    exact hrel.1 rfl
  have hwin1 : SpoilerWinsWithPattern constLang [.all] {A₁} {B₁} := by
    rw [spoilerWinsWithPattern_all_iff]
    refine ⟨fun B => cast (congrArg PebbledStructure.carrier B.property).symm true, ?_⟩
    rw [spoilerWinsWithPattern_nil_iff]
    rintro A hA _ ⟨⟨_, rfl⟩, rfl⟩ hm
    rw [mem_obliviousExtend_iff] at hA
    rcases hA with ⟨_, rfl, a, rfl⟩
    have hrel := hm.rel_iff (l := 1) constP (fun _ => .inl 0)
    simp only [Function.comp_def, PebbledStructure.evalAtom_inl, PebbledStructure.addPebble,
      A₁, B₁, cStruct, constP] at hrel
    exact Bool.false_ne_true (hrel.1 trivial).symm
  refine ⟨msGameWins_discard_left hdead10, ?_⟩
  let 𝒜 : Bool → Set (PebbledStructure.{0, 0, 0} constLang 0) := fun b => if b then {A₀} else {A₁}
  let ℬ : Bool → Set (PebbledStructure.{0, 0, 0} constLang 0) := fun b => if b then {B₀} else {B₁}
  have hAeq : ({A₀} : Set _) ∪ {A₁} = ⋃ b, 𝒜 b := by ext x; simp [𝒜]
  have hBeq : ({B₀} : Set _) ∪ {B₁} = ⋃ b, ℬ b := by ext x; simp [ℬ]
  rw [hAeq, hBeq]
  refine generalizedParallelPlay (P := [.ex, .all]) (fun b => ?_) (fun i j hij A hA B hB => ?_)
  · cases b
    · exact ⟨[.all], List.Sublist.cons _ (List.Sublist.refl _), hwin1⟩
    · exact ⟨[.ex], List.Sublist.cons_cons _ (List.nil_sublist _), hwin0⟩
  · cases i <;> cases j
    · exact absurd rfl hij
    · simp only [𝒜, ℬ, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hA hB
      subst hA; subst hB
      exact hdead10 B₀ rfl
    · simp only [𝒜, ℬ, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hA hB
      subst hA; subst hB
      exact hdead01
    · exact absurd rfl hij

/-! ### Non-pre-separated `parallelPlay` with overlapping right-hand boards -/

/-- A relational language with two unary predicates `P` (`false`) and `Q` (`true`). -/
@[expose] def pqLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Bool
    | _ => PEmpty

/-- First unary relation symbol `P` of `pqLang`. -/
@[expose] def relP : pqLang.Relations 1 := (false : Bool)

/-- Second unary relation symbol `Q` of `pqLang`. -/
@[expose] def relQ : pqLang.Relations 1 := (true : Bool)

instance instIsRelationalPQLang : pqLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

instance instFinitePQLangRelations : Finite (Σ l, pqLang.Relations l) := by
  refine Finite.of_equiv Bool ⟨fun b => ⟨1, b⟩, fun ⟨l, R⟩ => match l, R with | 1, b => b,
    fun _ => rfl, ?_⟩
  rintro ⟨l, R⟩
  match l, R with
  | 1, _ => rfl

instance instFinitePQLangConstants : Finite pqLang.Constants :=
  inferInstanceAs (Finite PEmpty)

/-- A `0`-pebbled `pqLang`-structure on `Bool` interpreting `P` and `Q`. -/
@[expose] def pqStruct (P Q : Bool → Prop) : PebbledStructure.{0, 0, 0} pqLang 0 where
  carrier := Bool
  struct :=
    { funMap := fun f => f.elim
      RelMap := fun {l} R x => match l, R with | 1, false => P (x 0) | 1, true => Q (x 0) }
  nonempty := ⟨false⟩
  pebbles := Fin.elim0

/-- Concrete non-pre-separated application of `parallelPlay` and `PatternStrategy.combine`:
`A₁` satisfies `∃x P(x)`, `A₂` satisfies `∃x Q(x)`, and `B₀` satisfies neither. At round `0`,
`(A₁, B₀)` and `(A₂, B₀)` are matching pairs (so pre-separated `generalizedParallelPlay` does not
apply), and the right-hand sets overlap (`{B₀} ∪ {B₀}`). Using `PatternStrategy.finalLeft_ex`,
`finalRight_ex`, `reind_castAdd_mem_of_mem_finalRight`, and `PatternStrategy.combine`,
`parallelPlay` combines the two 1-round strategies into a single 1-round `[.ex]` strategy, yielding
a 1-quantifier existential separating formula (`∃x (P x ∨ Q x)`). -/
theorem pqLang_parallelPlay_saves_quantifiers :
    let A₁ := pqStruct (· = true) (fun _ => False)
    let A₂ := pqStruct (fun _ => False) (· = true)
    let B₀ := pqStruct (fun _ => False) (fun _ => False)
    MatchingPair A₁ B₀ ∧ MatchingPair A₂ B₀ ∧
      SpoilerWinsWithPattern pqLang [.ex] ({A₁} ∪ {A₂}) ({B₀} ∪ {B₀}) ∧
      ∃ φ : pqLang.BoundedFormula Empty 0, HasPrefix [.ex] φ ∧ Separates φ ({A₁} ∪ {A₂}) {B₀} := by
  intro A₁ A₂ B₀
  have hmatch0 : ∀ (P₁ Q₁ P₂ Q₂ : Bool → Prop), MatchingPair (pqStruct P₁ Q₁) (pqStruct P₂ Q₂) :=
    fun _ _ _ _ => ⟨fun x _ => by
        rcases x with i | c
        · exact i.elim0
        · exact c.elim,
      fun {l} R f => by
        match l, R with
        | 1, _ =>
          rcases f 0 with i | c
          · exact i.elim0
          · exact c.elim⟩
  let 𝒮₁ : PatternStrategy pqLang [.ex] {A₁} {B₀} :=
    .ex (fun A => cast (congrArg PebbledStructure.carrier A.property).symm true) .nil
  let 𝒮₂ : PatternStrategy pqLang [.ex] {A₂} {B₀} :=
    .ex (fun A => cast (congrArg PebbledStructure.carrier A.property).symm true) .nil
  have hA₁_final : ∀ A ∈ 𝒮₁.finalLeft,
      A.struct.RelMap relP (fun _ => A.pebbles 0) := by
    intro A hA
    simp only [𝒮₁, PatternStrategy.finalLeft_ex, PatternStrategy.finalLeft_nil, Set.mem_image] at hA
    rcases hA with ⟨_, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
    rfl
  have hA₂_final : ∀ A ∈ 𝒮₂.finalLeft,
      A.struct.RelMap relQ (fun _ => A.pebbles 0) := by
    intro A hA
    simp only [𝒮₂, PatternStrategy.finalLeft_ex, PatternStrategy.finalLeft_nil, Set.mem_image] at hA
    rcases hA with ⟨_, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
    rfl
  have hB_final : ∀ {𝒜} (𝒮 : PatternStrategy pqLang [.ex] 𝒜 {B₀}) (R : pqLang.Relations 1) (B : _),
      B ∈ 𝒮.finalRight → ¬ B.struct.RelMap R (fun _ => B.pebbles 0) := by
    intro 𝒜 𝒮 R B hB
    have hinit : B.reind (Fin.castAdd 1) ∈ ({B₀} : Set _) :=
      𝒮.reind_castAdd_mem_of_mem_finalRight hB
    rw [Set.mem_singleton_iff] at hinit
    cases B with
    | mk carrier struct nonempty pebbles =>
      rcases PebbledStructure.mk.inj hinit with ⟨hcarrier, hstruct, -⟩
      subst hcarrier
      have hstruct' : struct = B₀.struct := eq_of_heq hstruct
      subst hstruct'
      cases R <;> exact id
  have hwin₁ : 𝒮₁.IsWinning := by
    rw [PatternStrategy.isWinning_iff]
    intro A hA B hB hm
    have hrel := (hm.rel_iff (l := 1) relP (fun _ => .inl 0)).1
    simp only [Function.comp_def, PebbledStructure.evalAtom_inl] at hrel
    exact hB_final 𝒮₁ relP B hB (hrel (hA₁_final A hA))
  have hwin₂ : 𝒮₂.IsWinning := by
    rw [PatternStrategy.isWinning_iff]
    intro A hA B hB hm
    have hrel := (hm.rel_iff (l := 1) relQ (fun _ => .inl 0)).1
    simp only [Function.comp_def, PebbledStructure.evalAtom_inl] at hrel
    exact hB_final 𝒮₂ relQ B hB (hrel (hA₂_final A hA))
  have hcross₁₂ : ∀ A ∈ 𝒮₁.finalLeft, ∀ B ∈ 𝒮₂.finalRight, ¬ MatchingPair A B :=
    fun A hA B hB hm => by
      have hrel := (hm.rel_iff (l := 1) relP (fun _ => .inl 0)).1
      simp only [Function.comp_def, PebbledStructure.evalAtom_inl] at hrel
      exact hB_final 𝒮₂ relP B hB (hrel (hA₁_final A hA))
  have hcross₂₁ : ∀ A ∈ 𝒮₂.finalLeft, ∀ B ∈ 𝒮₁.finalRight, ¬ MatchingPair A B :=
    fun A hA B hB hm => by
      have hrel := (hm.rel_iff (l := 1) relQ (fun _ => .inl 0)).1
      simp only [Function.comp_def, PebbledStructure.evalAtom_inl] at hrel
      exact hB_final 𝒮₁ relQ B hB (hrel (hA₂_final A hA))
  -- Exercise `PatternStrategy.combine` and its `finalLeft`/`finalRight` subset bounds directly.
  let 𝒮fam : ∀ b : Bool, PatternStrategy pqLang [.ex] (if b then {A₁} else {A₂}) {B₀} :=
    fun b => match b with | true => 𝒮₁ | false => 𝒮₂
  have hcombWin : (PatternStrategy.combine 𝒮fam).IsWinning := by
    rw [PatternStrategy.isWinning_iff]
    intro A hA B hB hm
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (PatternStrategy.finalLeft_combine_subset 𝒮fam hA)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (PatternStrategy.finalRight_combine_subset 𝒮fam hB)
    cases i <;> cases j
    · exact (PatternStrategy.isWinning_iff 𝒮₂).1 hwin₂ A hi B hj hm
    · exact hcross₂₁ A hi B hj hm
    · exact hcross₁₂ A hi B hj hm
    · exact (PatternStrategy.isWinning_iff 𝒮₁).1 hwin₁ A hi B hj hm
  have hpar : SpoilerWinsWithPattern pqLang [.ex] ({A₁} ∪ {A₂}) ({B₀} ∪ {B₀}) :=
    parallelPlay 𝒮₁ 𝒮₂ hwin₁ hwin₂ hcross₁₂ hcross₂₁
  have hsep : ∃ φ : pqLang.BoundedFormula Empty 0,
      HasPrefix [.ex] φ ∧ Separates φ ({A₁} ∪ {A₂}) {B₀} := by
    rw [← spoilerWinsWithPattern_iff_exists_hasPrefix]
    have hcombPat : SpoilerWinsWithPattern pqLang [.ex]
        (⋃ b : Bool, if b then {A₁} else {A₂}) (⋃ _ : Bool, {B₀}) :=
      spoilerWinsWithPattern_iff.2 ⟨PatternStrategy.combine 𝒮fam, hcombWin⟩
    refine hcombPat.mono ?_ ?_
    · rintro A (h | h)
      · exact Set.mem_iUnion.2 ⟨true, h⟩
      · exact Set.mem_iUnion.2 ⟨false, h⟩
    · intro B hB
      exact Set.mem_iUnion.2 ⟨true, hB⟩
  exact ⟨hmatch0 _ _ _ _, hmatch0 _ _ _ _, hpar, hsep⟩

end Cslib.Tests.MultiStructural
