/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CNF
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.Internal.CNFOrder

/-!
# Cantor Normal Form Linear Order, Ordinal Arithmetic, Hessenberg Natural Sum, and Gentzen WF

Computable `LinearOrder NormalCNF`, normal-form preservation and algebraic laws for syntactic
ordinal addition (`cnfAdd`), multiplication (`cnfMul`), base-`ω` exponentiation (`omegaPow`),
Hessenberg's commutative bi-monotone natural sum (`cnfNatAdd`), and G. Gentzen's (1936)
exponential accessibility jump establishing well-foundedness below `ε_0` (`wellFounded_cnfOrdLt`,
`wellFounded_normalCNF_lt`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

open Internal

private theorem cnfLt_zero_right (a : CNFOrd) : cnfLt a .zero = false := by
  cases a <;> rfl

private theorem cnfLt_trichotomy : ∀ a b : CNFOrd,
    cnfLt a b = true ∨ a = b ∨ cnfLt b a = true
  | .zero, .zero => Or.inr (Or.inl rfl)
  | .zero, .oadd _ _ => Or.inl rfl
  | .oadd _ _, .zero => Or.inr (Or.inr rfl)
  | .oadd e₁ r₁, .oadd e₂ r₂ => by
    rcases cnfLt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exact Or.inl (cnfLt_oadd_iff.mpr (Or.inl hlt))
    · rcases cnfLt_trichotomy r₁ r₂ with hrlt | rfl | hrgt
      · exact Or.inl (cnfLt_oadd_iff.mpr (Or.inr ⟨rfl, hrlt⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (cnfLt_oadd_iff.mpr (Or.inr ⟨rfl, hrgt⟩)))
    · exact Or.inr (Or.inr (cnfLt_oadd_iff.mpr (Or.inl hgt)))

private theorem cnfLt_trans : ∀ {a b c : CNFOrd},
    cnfLt a b = true → cnfLt b c = true → cnfLt a c = true
  | .zero, .zero, _, hab, _ => by cases hab
  | .zero, .oadd _ _, .zero, _, hbc => by cases hbc
  | .zero, .oadd _ _, .oadd _ _, _, _ => rfl
  | .oadd _ _, .zero, _, hab, _ => by cases hab
  | .oadd _ _, .oadd _ _, .zero, _, hbc => by cases hbc
  | .oadd _ _, .oadd _ _, .oadd _ _, hab, hbc => by
    rw [cnfLt_oadd_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨rfl, h1⟩ <;> rcases hbc with h2 | ⟨rfl, h2⟩
    · exact Or.inl (cnfLt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, cnfLt_trans h1 h2⟩

private theorem cnfLe_iff_lt_or_eq (a b : CNFOrd) :
    cnfLt b a = false ↔ cnfLt a b = true ∨ a = b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases cnfLt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · rw [h] at hgt
      cases hgt
  · rcases h with hlt | rfl
    · exact cnfLt_asymm hlt
    · exact cnfLt_irrefl a

private theorem cnfLt_of_lt_of_le {a b c : CNFOrd} (hab : cnfLt a b = true)
    (hbc : cnfLt c b = false) : cnfLt a c = true := by
  rcases (cnfLe_iff_lt_or_eq b c).mp hbc with hlt | rfl
  · exact cnfLt_trans hab hlt
  · exact hab

private theorem cnfLt_of_le_of_lt {a b c : CNFOrd} (hab : cnfLt b a = false)
    (hbc : cnfLt b c = true) : cnfLt a c = true := by
  rcases (cnfLe_iff_lt_or_eq a b).mp hab with hlt | rfl
  · exact cnfLt_trans hlt hbc
  · exact hbc

private theorem cnfLe_trans {a b c : CNFOrd} (hab : cnfLt b a = false)
    (hbc : cnfLt c b = false) : cnfLt c a = false := by
  rcases (cnfLe_iff_lt_or_eq a b).mp hab with h1 | rfl
  · exact cnfLt_asymm (cnfLt_of_lt_of_le h1 hbc)
  · exact hbc

/-- Computable `LinearOrder` on `NormalCNF` ordered by `cnfLt`. -/
instance instLinearOrderNormalCNF : LinearOrder NormalCNF where
  le a b := cnfLt b.val a.val = false
  lt a b := cnfLt a.val b.val = true
  le_refl a := by exact cnfLt_irrefl a.val
  le_trans _ _ _ := by exact cnfLe_trans
  lt_iff_le_not_ge _ _ := by
    exact ⟨fun h => ⟨cnfLt_asymm h, by rw [h]; decide⟩,
      fun ⟨_, h⟩ => Bool.eq_true_of_not_eq_false h⟩
  le_antisymm a b hab hba := by
    rcases (cnfLe_iff_lt_or_eq a.val b.val).mp hab with hlt | heq
    · rw [hlt] at hba
      cases hba
    · exact NormalCNF.ext heq
  le_total a b := by
    rcases cnfLt_trichotomy a.val b.val with hlt | heq | hgt
    · exact Or.inl (cnfLt_asymm hlt)
    · exact Or.inl (heq ▸ cnfLt_irrefl a.val)
    · exact Or.inr (cnfLt_asymm hgt)
  toDecidableLE a b := inferInstanceAs (Decidable (cnfLt b.val a.val = false))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (cnfLt a.val b.val = true))

private def cnfSize : CNFOrd → ℕ
  | .zero => 0
  | .oadd e r => 1 + cnfSize e + cnfSize r

private theorem isCantorNormal_oadd_iff (e r : CNFOrd) :
    IsCantorNormal (.oadd e r) ↔ cnfHeadGe e r ∧ IsCantorNormal e ∧ IsCantorNormal r := by
  cases r with
  | zero =>
    simp only [IsCantorNormal, isCantorNormalBool, cnfHeadGe, true_and, and_true]
  | oadd e₂ r₂ =>
    simp only [IsCantorNormal, isCantorNormalBool, cnfHeadGe, Bool.and_eq_true,
      Bool.not_eq_true', and_assoc]

private theorem cnfHeadGe_mono {e₁ e₂ r : CNFOrd} (hle : cnfLt e₂ e₁ = false)
    (hr : cnfHeadGe e₁ r) : cnfHeadGe e₂ r := by
  cases r with
  | zero => trivial
  | oadd _ _ => exact cnfLe_trans hr hle

private theorem cnfHeadGe_cnfAdd {e a b : CNFOrd} (ha : cnfHeadGe e a) (hb : cnfHeadGe e b) :
    cnfHeadGe e (cnfAdd a b) := by
  cases a <;> cases b <;> try exact ha
  · exact hb
  · simp only [cnfAdd]
    split_ifs <;> assumption

/-- Ordinal addition preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfAdd : ∀ {a b : CNFOrd},
    IsCantorNormal a → IsCantorNormal b → IsCantorNormal (cnfAdd a b)
  | .zero, _, _, hb => hb
  | .oadd _ _, .zero, ha, _ => ha
  | .oadd e₁ r₁, .oadd e₂ r₂, ha, hb => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp ha with ⟨hhead₁, he₁, hr₁⟩
    simp only [cnfAdd]
    by_cases hlt : cnfLt e₁ e₂ = true
    · simp only [hlt, ↓reduceIte]
      exact hb
    · have hfls := Bool.eq_false_iff.mpr hlt
      simp only [hfls, Bool.false_eq_true, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₁ _).mpr
        ⟨cnfHeadGe_cnfAdd hhead₁ hfls, he₁, isCantorNormal_cnfAdd hr₁ hb⟩

/-- Associativity of syntactic ordinal addition `cnfAdd`. -/
theorem cnfAdd_assoc : ∀ a b c : CNFOrd,
    cnfAdd (cnfAdd a b) c = cnfAdd a (cnfAdd b c)
  | .zero, _, _ => rfl
  | _, .zero, _ => by
    rw [cnfAdd_zero_right]
    rfl
  | _, _, .zero => by rw [cnfAdd_zero_right, cnfAdd_zero_right]
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃ => by
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [cnfAdd, h12, ↓reduceIte]
      by_cases h23 : cnfLt e₂ e₃ = true
      · simp only [h23, ↓reduceIte, cnfAdd, cnfLt_trans h12 h23]
      · simp only [Bool.eq_false_iff.mpr h23, Bool.false_eq_true, ↓reduceIte, cnfAdd, h12]
    · have h12f := Bool.eq_false_iff.mpr h12
      by_cases h13 : cnfLt e₁ e₃ = true
      · simp only [cnfAdd, h12f, Bool.false_eq_true, ↓reduceIte, h13, cnfLt_of_le_of_lt h12f h13]
      · have h13f := Bool.eq_false_iff.mpr h13
        rw [cnfAdd_oadd_of_headGe (b := .oadd e₂ r₂) h12f,
          cnfAdd_oadd_of_headGe (b := .oadd e₃ r₃) h13f,
          cnfAdd_oadd_of_headGe (cnfHeadGe_cnfAdd (a := .oadd e₂ r₂) (b := .oadd e₃ r₃) h12f h13f),
          cnfAdd_assoc r₁ (.oadd e₂ r₂) (.oadd e₃ r₃)]

private theorem cnfLt_oadd_ite_right {e₁ e₃ A B C : CNFOrd}
    (hC : cnfLt e₁ e₃ = false → cnfLt A C = true) :
    cnfLt (.oadd e₁ A) (if cnfLt e₁ e₃ then .oadd e₃ B else .oadd e₁ C) = true := by
  split_ifs with h13
  · exact cnfLt_oadd_iff.mpr (Or.inl h13)
  · exact cnfLt_oadd_iff.mpr (Or.inr ⟨rfl, hC (Bool.eq_false_iff.mpr h13)⟩)

private theorem cnfLe_head_of_oadd_lt {e₂ r₂ e₃ r₃ : CNFOrd}
    (hyz : cnfLt (.oadd e₂ r₂) (.oadd e₃ r₃) = true) : cnfLt e₃ e₂ = false := by
  rcases cnfLt_oadd_iff.mp hyz with h | ⟨rfl, _⟩
  · exact cnfLt_asymm h
  · exact cnfLt_irrefl e₂

private theorem cnfLt_self_cnfAdd : ∀ (x z : CNFOrd), z ≠ .zero → cnfLt x (cnfAdd x z) = true
  | .zero, .zero, hz => absurd rfl hz
  | .zero, .oadd _ _, _ => rfl
  | .oadd _ _, .zero, hz => absurd rfl hz
  | .oadd e₁ r₁, .oadd e₃ r₃, _ => by
    simp only [cnfAdd]
    exact cnfLt_oadd_ite_right fun _ => cnfLt_self_cnfAdd r₁ (.oadd e₃ r₃) CNFOrd.noConfusion

/-- Strict right-monotonicity of syntactic ordinal addition `cnfAdd`. -/
theorem cnfLt_cnfAdd_right : ∀ (x y z : CNFOrd),
    cnfLt y z = true → cnfLt (cnfAdd x y) (cnfAdd x z) = true
  | .zero, _, _, hyz => hyz
  | _, _, .zero, hyz => by
    rw [cnfLt_zero_right] at hyz
    cases hyz
  | x, .zero, .oadd e₃ r₃, _ => by
    rw [cnfAdd_zero_right]
    exact cnfLt_self_cnfAdd x (.oadd e₃ r₃) CNFOrd.noConfusion
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hyz => by
    simp only [cnfAdd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [h12, cnfLt_of_lt_of_le h12 (cnfLe_head_of_oadd_lt hyz), ↓reduceIte]
      exact hyz
    · simp only [Bool.eq_false_iff.mpr h12, Bool.false_eq_true, ↓reduceIte]
      exact cnfLt_oadd_ite_right fun _ => cnfLt_cnfAdd_right r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hyz

private theorem cnfMul_zero_left (b : CNFOrd) : cnfMul .zero b = .zero := by
  cases b <;> rfl

private theorem cnfMul_zero_right (a : CNFOrd) : cnfMul a .zero = .zero := by
  cases a <;> rfl

/-- Uniform leading-term normal form for `cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂)`, avoiding repeated
`e₂ = .zero` case splits across multiplication proofs. -/
private theorem cnfMul_oadd_eq (e₁ r₁ e₂ r₂ : CNFOrd) :
    cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂) =
      cnfAdd (.oadd (cnfAdd e₁ e₂) (if e₂ = .zero then r₁ else .zero))
        (cnfMul (.oadd e₁ r₁) r₂) := by
  by_cases he₂ : e₂ = .zero
  · subst he₂
    simp only [cnfMul, ↓reduceIte, cnfAdd_zero_right]
  · simp only [cnfMul, he₂, ↓reduceIte, omegaPow]

private theorem cnfHeadGe_cnfMul (e₁ r₁ e : CNFOrd) :
    ∀ {b : CNFOrd}, IsCantorNormal b → cnfHeadGe e b →
      cnfHeadGe (cnfAdd e₁ e) (cnfMul (.oadd e₁ r₁) b)
  | .zero, _, _ => trivial
  | .oadd e₂ r₂, hb, hhead => by
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨hhead₂, _, hr₂⟩
    have hle_add : cnfLt (cnfAdd e₁ e) (cnfAdd e₁ e₂) = false := by
      rcases (cnfLe_iff_lt_or_eq e₂ e).mp hhead with hlt | rfl
      · exact cnfLt_asymm (cnfLt_cnfAdd_right e₁ e₂ e hlt)
      · exact cnfLt_irrefl _
    rw [cnfMul_oadd_eq]
    exact cnfHeadGe_cnfAdd hle_add (cnfHeadGe_cnfMul e₁ r₁ e hr₂ (cnfHeadGe_mono hhead hhead₂))

/-- Ordinal multiplication preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfMul {a : CNFOrd} (ha : IsCantorNormal a) :
    ∀ {b : CNFOrd}, IsCantorNormal b → IsCantorNormal (cnfMul a b)
  | .zero, _ => by
    rw [cnfMul_zero_right]
    rfl
  | .oadd e₂ r₂, hb => by
    cases a with
    | zero => exact rfl
    | oadd e₁ r₁ =>
      rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨_, he₂, hr₂⟩
      have he₁ := ((isCantorNormal_oadd_iff e₁ r₁).mp ha).right.left
      simp only [cnfMul]
      refine isCantorNormal_cnfAdd ?_ (isCantorNormal_cnfMul ha hr₂)
      split_ifs
      · exact ha
      · exact isCantorNormal_cnfAdd he₁ he₂

private theorem cnfMul_head_shape (e₁ r₁ : CNFOrd) {e₂ r₂ : CNFOrd}
    (hb : IsCantorNormal (.oadd e₂ r₂)) :
    ∃ R : CNFOrd, cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂) = .oadd (cnfAdd e₁ e₂) R := by
  rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨hhead₂, _, hr₂⟩
  rw [cnfMul_oadd_eq]
  exact ⟨_, cnfAdd_oadd_of_headGe (cnfHeadGe_cnfMul e₁ r₁ e₂ hr₂ hhead₂)⟩

private theorem cnfMul_cnfAdd_absorb (e₁ r₁ : CNFOrd) :
    ∀ {y : CNFOrd} {e₃ r₃ : CNFOrd},
      IsCantorNormal y → IsCantorNormal (.oadd e₃ r₃) →
      (∀ d s, y = .oadd d s → cnfLt d e₃ = true) →
      cnfAdd (cnfMul (.oadd e₁ r₁) y) (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃)) =
        cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃)
  | .zero, _, _, _, _, _ => rfl
  | .oadd e₂ r₂, e₃, r₃, hy, hz, hlt_fn => by
    have hlt23 := hlt_fn e₂ r₂ rfl
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, _, hr₂⟩
    have ih := cnfMul_cnfAdd_absorb e₁ r₁ hr₂ hz fun d s hds => by
      subst hds
      exact cnfLt_of_le_of_lt hhead₂ hlt23
    rcases cnfMul_head_shape e₁ r₁ hz with ⟨Rz, hRz⟩
    rw [cnfMul_oadd_eq, cnfAdd_assoc, ih, hRz]
    simp only [cnfAdd, cnfLt_cnfAdd_right e₁ e₂ e₃ hlt23, ↓reduceIte]

/-- Left-distributivity of `cnfMul` over `cnfAdd` on Cantor normal forms. -/
theorem cnfMul_cnfAdd (x : CNFOrd) :
    ∀ {y z : CNFOrd}, IsCantorNormal y → IsCantorNormal z →
      cnfMul x (cnfAdd y z) = cnfAdd (cnfMul x y) (cnfMul x z)
  | .zero, _, _, _ => by
    rw [cnfMul_zero_right]
    rfl
  | _, .zero, _, _ => by rw [cnfAdd_zero_right, cnfMul_zero_right, cnfAdd_zero_right]
  | .oadd e₂ r₂, .oadd e₃ r₃, hy, hz => by
    cases x with
    | zero =>
      rw [cnfMul_zero_left, cnfMul_zero_left, cnfMul_zero_left]
      rfl
    | oadd e₁ r₁ =>
      by_cases h23 : cnfLt e₂ e₃ = true
      · simp only [cnfAdd, h23, ↓reduceIte]
        exact (cnfMul_cnfAdd_absorb e₁ r₁ hy hz fun _ _ h => by cases h; exact h23).symm
      · have hr₂ := ((isCantorNormal_oadd_iff e₂ r₂).mp hy).right.right
        simp only [cnfAdd, Bool.eq_false_iff.mpr h23, Bool.false_eq_true, ↓reduceIte, cnfMul,
          cnfMul_cnfAdd (.oadd e₁ r₁) hr₂ hz, cnfAdd_assoc]

private theorem cnfMul_omegaPow_zero (a : CNFOrd) : cnfMul a (omegaPow .zero) = a := by
  cases a with
  | zero => rfl
  | oadd _ _ => simp only [omegaPow, cnfMul, ↓reduceIte, cnfAdd_zero_right]

private theorem cnfMul_assoc_omegaPow {x y : CNFOrd} (hy : IsCantorNormal y) (e : CNFOrd) :
    cnfMul (cnfMul x y) (omegaPow e) = cnfMul x (cnfMul y (omegaPow e)) := by
  by_cases he : e = .zero
  · subst he
    rw [cnfMul_omegaPow_zero, cnfMul_omegaPow_zero]
  · cases x with
    | zero => rw [cnfMul_zero_left, cnfMul_zero_left, cnfMul_zero_left]
    | oadd e₁ r₁ =>
      cases y with
      | zero => rw [cnfMul_zero_right, cnfMul_zero_left, cnfMul_zero_right]
      | oadd e₂ r₂ =>
        rcases cnfMul_head_shape e₁ r₁ hy with ⟨R, hR⟩
        have he2e_ne : cnfAdd e₂ e ≠ .zero := fun h => by
          have hlt := cnfLt_self_cnfAdd e₂ e he
          rw [h, cnfLt_zero_right] at hlt
          cases hlt
        rw [hR]
        simp only [omegaPow, cnfMul, he, he2e_ne, ↓reduceIte, cnfAdd_zero_right, cnfAdd_assoc]

/-- Associativity of `cnfMul` on Cantor normal forms. -/
theorem cnfMul_assoc {x y : CNFOrd} (hy : IsCantorNormal y) :
    ∀ {z : CNFOrd}, IsCantorNormal z → cnfMul (cnfMul x y) z = cnfMul x (cnfMul y z)
  | .zero, _ => by rw [cnfMul_zero_right, cnfMul_zero_right, cnfMul_zero_right]
  | .oadd e₃ r₃, hz => by
    rcases (isCantorNormal_oadd_iff e₃ r₃).mp hz with ⟨hhead₃, he₃, hr₃⟩
    have hz_split : CNFOrd.oadd e₃ r₃ = cnfAdd (omegaPow e₃) r₃ := by
      simpa only [omegaPow, cnfAdd] using (cnfAdd_oadd_of_headGe (r := .zero) hhead₃).symm
    have hnorm_pow : IsCantorNormal (omegaPow e₃) := he₃
    rw [hz_split,
      cnfMul_cnfAdd (cnfMul x y) hnorm_pow hr₃,
      cnfMul_assoc_omegaPow hy e₃,
      cnfMul_assoc hy hr₃,
      ← cnfMul_cnfAdd x (isCantorNormal_cnfMul hy hnorm_pow) (isCantorNormal_cnfMul hy hr₃),
      ← cnfMul_cnfAdd y hnorm_pow hr₃]

private theorem cnfLt_cnfMul_right {e₁ r₁ : CNFOrd} :
    ∀ {y z : CNFOrd}, IsCantorNormal y → IsCantorNormal z → cnfLt y z = true →
      cnfLt (cnfMul (.oadd e₁ r₁) y) (cnfMul (.oadd e₁ r₁) z) = true
  | _, .zero, _, _, hyz => by
    rw [cnfLt_zero_right] at hyz
    cases hyz
  | .zero, .oadd _ _, _, hz, _ => by
    rcases cnfMul_head_shape e₁ r₁ hz with ⟨_, hRz⟩
    rw [hRz]
    rfl
  | .oadd e₂ r₂, .oadd e₃ r₃, hy, hz, hyz => by
    rcases cnfLt_oadd_iff.mp hyz with hlt | ⟨rfl, hr⟩
    · rcases cnfMul_head_shape e₁ r₁ hy with ⟨_, hRy⟩
      rcases cnfMul_head_shape e₁ r₁ hz with ⟨_, hRz⟩
      rw [hRy, hRz]
      exact cnfLt_oadd_iff.mpr (Or.inl (cnfLt_cnfAdd_right e₁ e₂ e₃ hlt))
    · have hr₂ := ((isCantorNormal_oadd_iff e₂ r₂).mp hy).right.right
      have hr₃ := ((isCantorNormal_oadd_iff e₂ r₃).mp hz).right.right
      exact cnfLt_cnfAdd_right _ _ _ (cnfLt_cnfMul_right hr₂ hr₃ hr)

/-- Every finite ordinal embedding `cnfOfNat n` is in Cantor normal form. -/
theorem isCantorNormal_cnfOfNat : ∀ n : ℕ, IsCantorNormal (cnfOfNat n)
  | 0 => rfl
  | k + 1 =>
    (isCantorNormal_oadd_iff .zero (cnfOfNat k)).mpr
      ⟨by cases k <;> trivial, rfl, isCantorNormal_cnfOfNat k⟩

/-- Base-`ω` exponentiation homomorphism `ω ^ (x + y) = ω ^ x · ω ^ y`. -/
theorem omegaPow_cnfAdd (x y : CNFOrd) :
    omegaPow (cnfAdd x y) = cnfMul (omegaPow x) (omegaPow y) := by
  by_cases hy0 : y = .zero
  · subst hy0
    rw [cnfAdd_zero_right, cnfMul_omegaPow_zero]
  · simp only [omegaPow, cnfMul, hy0, ↓reduceIte, cnfAdd_zero_right]

/-- Base-`ω` exponentiation strictly preserves `cnfLt`. -/
theorem cnfLt_omegaPow (x y : CNFOrd) : cnfLt (omegaPow x) (omegaPow y) = cnfLt x y := by
  simp only [omegaPow, cnfLt]
  split_ifs with heq
  · subst heq
    exact (cnfLt_irrefl x).symm
  · rfl

/-- Strict right-monotonicity of `cnfMul` for nonzero left factors `x ≠ .zero`. -/
theorem cnfLt_cnfMul_right_of_ne_zero {x y z : CNFOrd} (hx : x ≠ .zero)
    (hy : IsCantorNormal y) (hz : IsCantorNormal z) (hyz : cnfLt y z = true) :
    cnfLt (cnfMul x y) (cnfMul x z) = true := by
  cases x with
  | zero => exact absurd rfl hx
  | oadd _ _ => exact cnfLt_cnfMul_right hy hz hyz

private theorem cnfNatAdd_zero_right : ∀ a : CNFOrd, cnfNatAdd a .zero = a
  | .zero => rfl
  | .oadd _ _ => rfl

private theorem cnfNatAdd_oadd_oadd (e₁ r₁ e₂ r₂ : CNFOrd) :
    cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) =
      if cnfLt e₁ e₂ then .oadd e₂ (cnfNatAdd (.oadd e₁ r₁) r₂)
      else .oadd e₁ (cnfNatAdd r₁ (.oadd e₂ r₂)) := rfl

private theorem cnfNatAdd_oadd_of_lt {e₁ r₁ e₂ r₂ : CNFOrd} (h : cnfLt e₁ e₂ = true) :
    cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) = .oadd e₂ (cnfNatAdd (.oadd e₁ r₁) r₂) := by
  rw [cnfNatAdd_oadd_oadd]
  simp only [h, ↓reduceIte]

private theorem cnfHeadGe_cnfNatAdd {e x y : CNFOrd} (hx : cnfHeadGe e x) (hy : cnfHeadGe e y) :
    cnfHeadGe e (cnfNatAdd x y) := by
  cases x <;> cases y <;> try exact hx
  · exact hy
  · rw [cnfNatAdd_oadd_oadd]
    split_ifs <;> assumption

/-- Hessenberg natural sum preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfNatAdd : ∀ (x y : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → IsCantorNormal (cnfNatAdd x y)
  | .zero, _, _, hy => hy
  | x, .zero, hx, _ => by
    rw [cnfNatAdd_zero_right]
    exact hx
  | .oadd e₁ r₁, .oadd e₂ r₂, hx, hy => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨hhead₁, he₁, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, he₂, hr₂⟩
    rw [cnfNatAdd_oadd_oadd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [h12, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₂ _).mpr
        ⟨cnfHeadGe_cnfNatAdd (x := .oadd e₁ r₁) (cnfLt_asymm h12) hhead₂, he₂,
          isCantorNormal_cnfNatAdd (.oadd e₁ r₁) r₂ hx hr₂⟩
    · have h12f := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₁ _).mpr
        ⟨cnfHeadGe_cnfNatAdd (y := .oadd e₂ r₂) hhead₁ h12f, he₁,
          isCantorNormal_cnfNatAdd r₁ (.oadd e₂ r₂) hr₁ hy⟩
termination_by x y => cnfSize x + cnfSize y
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

private theorem cnfNatAdd_oadd_left {e r₁ y : CNFOrd} (hy : cnfHeadGe e y) :
    cnfNatAdd (.oadd e r₁) y = .oadd e (cnfNatAdd r₁ y) := by
  cases y with
  | zero => rw [cnfNatAdd_zero_right, cnfNatAdd_zero_right]
  | oadd e₂ r₂ =>
    rw [cnfNatAdd_oadd_oadd]
    simp only [show cnfLt e e₂ = false from hy, Bool.false_eq_true, ↓reduceIte]

private theorem cnfNatAdd_oadd_right : ∀ {x e r₂ : CNFOrd},
    IsCantorNormal x → cnfHeadGe e x → cnfHeadGe e r₂ →
      cnfNatAdd x (.oadd e r₂) = .oadd e (cnfNatAdd x r₂)
  | .zero, _, _, _, _, _ => rfl
  | .oadd d₁ s₁, e, r₂, hx, hx_head, hr₂_head => by
    rcases (cnfLe_iff_lt_or_eq d₁ e).mp hx_head with hlt | rfl
    · exact cnfNatAdd_oadd_of_lt hlt
    · rcases (isCantorNormal_oadd_iff d₁ s₁).mp hx with ⟨hhead_s₁, _, hs₁⟩
      rw [cnfNatAdd_oadd_left (y := .oadd d₁ r₂) (cnfLt_irrefl d₁),
        cnfNatAdd_oadd_right hs₁ hhead_s₁ hr₂_head, cnfNatAdd_oadd_left hr₂_head]

/-- Commutativity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfNatAdd_comm : ∀ (x y : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → cnfNatAdd x y = cnfNatAdd y x
  | .zero, _, _, _ => (cnfNatAdd_zero_right _).symm
  | _, .zero, _, _ => cnfNatAdd_zero_right _
  | .oadd e₁ r₁, .oadd e₂ r₂, hx, hy => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨hhead₁, _, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, _, hr₂⟩
    rcases cnfLt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · rw [cnfNatAdd_oadd_of_lt hlt, cnfNatAdd_oadd_left (y := .oadd e₁ r₁) (cnfLt_asymm hlt)]
      exact congrArg (CNFOrd.oadd e₂) (cnfNatAdd_comm (.oadd e₁ r₁) r₂ hx hr₂)
    · rw [cnfNatAdd_oadd_left (y := .oadd e₁ r₂) (cnfLt_irrefl e₁),
        cnfNatAdd_oadd_left (y := .oadd e₁ r₁) (cnfLt_irrefl e₁),
        cnfNatAdd_oadd_right hr₁ hhead₁ hhead₂,
        cnfNatAdd_oadd_right hr₂ hhead₂ hhead₁,
        cnfNatAdd_comm r₁ r₂ hr₁ hr₂]
    · rw [cnfNatAdd_oadd_left (y := .oadd e₂ r₂) (cnfLt_asymm hgt), cnfNatAdd_oadd_of_lt hgt]
      exact congrArg (CNFOrd.oadd e₁) (cnfNatAdd_comm r₁ (.oadd e₂ r₂) hr₁ hy)
termination_by x y => cnfSize x + cnfSize y
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

/-- Associativity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfNatAdd_assoc : ∀ (x y z : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → IsCantorNormal z →
      cnfNatAdd (cnfNatAdd x y) z = cnfNatAdd x (cnfNatAdd y z)
  | .zero, _, _, _, _, _ => rfl
  | _, .zero, _, _, _, _ => by
    rw [cnfNatAdd_zero_right]
    rfl
  | _, _, .zero, _, _, _ => by rw [cnfNatAdd_zero_right, cnfNatAdd_zero_right]
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hx, hy, hz => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨_, _, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, _, hr₂⟩
    rcases (isCantorNormal_oadd_iff e₃ r₃).mp hz with ⟨hhead₃, _, hr₃⟩
    by_cases hmax3 : cnfLt e₁ e₃ = true ∧ cnfLt e₂ e₃ = true
    · rcases hmax3 with ⟨h13, h23⟩
      rw [cnfNatAdd_oadd_right (isCantorNormal_cnfNatAdd _ _ hx hy)
          (cnfHeadGe_cnfNatAdd (x := .oadd e₁ r₁) (y := .oadd e₂ r₂)
            (cnfLt_asymm h13) (cnfLt_asymm h23)) hhead₃,
        cnfNatAdd_oadd_of_lt h23, cnfNatAdd_oadd_of_lt h13,
        cnfNatAdd_assoc (.oadd e₁ r₁) (.oadd e₂ r₂) r₃ hx hy hr₃]
    · by_cases h12 : cnfLt e₁ e₂ = true
      · have h23f : cnfLt e₂ e₃ = false :=
          Bool.eq_false_iff.mpr fun h23 => hmax3 ⟨cnfLt_trans h12 h23, h23⟩
        rw [cnfNatAdd_oadd_of_lt h12,
          cnfNatAdd_oadd_left (y := .oadd e₃ r₃) h23f,
          cnfNatAdd_oadd_left (y := .oadd e₃ r₃) h23f,
          cnfNatAdd_oadd_right hx (cnfLt_asymm h12)
            (cnfHeadGe_cnfNatAdd (y := .oadd e₃ r₃) hhead₂ h23f),
          cnfNatAdd_assoc (.oadd e₁ r₁) r₂ (.oadd e₃ r₃) hx hr₂ hz]
      · have h12f := Bool.eq_false_iff.mpr h12
        have h13f : cnfLt e₁ e₃ = false :=
          Bool.eq_false_iff.mpr fun h13 => hmax3 ⟨h13, cnfLt_of_le_of_lt h12f h13⟩
        rw [cnfNatAdd_oadd_left (y := .oadd e₂ r₂) h12f,
          cnfNatAdd_oadd_left (y := .oadd e₃ r₃) h13f,
          cnfNatAdd_oadd_left
            (cnfHeadGe_cnfNatAdd (x := .oadd e₂ r₂) (y := .oadd e₃ r₃) h12f h13f),
          cnfNatAdd_assoc r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hr₁ hy hz]
termination_by x y z => cnfSize x + cnfSize y + cnfSize z
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

private theorem cnfLt_self_cnfNatAdd : ∀ (x e₃ r₃ : CNFOrd),
    cnfLt x (cnfNatAdd x (.oadd e₃ r₃)) = true
  | .zero, _, _ => rfl
  | .oadd e₁ r₁, e₃, r₃ => by
    rw [cnfNatAdd_oadd_oadd]
    exact cnfLt_oadd_ite_right fun _ => cnfLt_self_cnfNatAdd r₁ e₃ r₃

/-- Strict right-monotonicity of Hessenberg's natural sum `cnfNatAdd`. -/
theorem cnfLt_cnfNatAdd_right : ∀ (x y z : CNFOrd),
    cnfLt y z = true → cnfLt (cnfNatAdd x y) (cnfNatAdd x z) = true
  | .zero, _, _, hyz => hyz
  | _, _, .zero, hyz => by
    rw [cnfLt_zero_right] at hyz
    cases hyz
  | x, .zero, .oadd e₃ r₃, _ => by
    rw [cnfNatAdd_zero_right]
    exact cnfLt_self_cnfNatAdd x e₃ r₃
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hyz => by
    rw [cnfNatAdd_oadd_oadd, cnfNatAdd_oadd_oadd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [h12, cnfLt_of_lt_of_le h12 (cnfLe_head_of_oadd_lt hyz), ↓reduceIte]
      rcases cnfLt_oadd_iff.mp hyz with hlt | ⟨rfl, hr⟩
      · exact cnfLt_oadd_iff.mpr (Or.inl hlt)
      · exact cnfLt_oadd_iff.mpr (Or.inr ⟨rfl, cnfLt_cnfNatAdd_right (.oadd e₁ r₁) r₂ r₃ hr⟩)
    · simp only [Bool.eq_false_iff.mpr h12, Bool.false_eq_true, ↓reduceIte]
      exact cnfLt_oadd_ite_right fun _ => cnfLt_cnfNatAdd_right r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hyz
termination_by x y z => cnfSize x + cnfSize y + cnfSize z
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

/-- Strict left-monotonicity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfLt_cnfNatAdd_left {x y z : CNFOrd} (hx : IsCantorNormal x) (hy : IsCantorNormal y)
    (hz : IsCantorNormal z) (hyz : cnfLt y z = true) :
    cnfLt (cnfNatAdd y x) (cnfNatAdd z x) = true := by
  rw [cnfNatAdd_comm y x hy hx, cnfNatAdd_comm z x hz hx]
  exact cnfLt_cnfNatAdd_right x y z hyz

private theorem acc_cnfOrdLt_zero : Acc CNFOrdLt .zero :=
  Acc.intro CNFOrd.zero fun _ hy => by
    have h := hy.right.right
    rw [cnfLt_zero_right] at h
    cases h

private theorem acc_of_not_normal {z : CNFOrd} (hz : ¬ IsCantorNormal z) : Acc CNFOrdLt z :=
  Acc.intro z fun _ hrel => absurd hrel.right.left hz

private def GentzenJump (x : CNFOrd) : Prop :=
  ∀ r : CNFOrd, IsCantorNormal (.oadd x r) → Acc CNFOrdLt r → Acc CNFOrdLt (.oadd x r)

private theorem acc_below_exp {x : CNFOrd} (hx_norm : IsCantorNormal x)
    (ih_x : ∀ x' : CNFOrd, CNFOrdLt x' x → GentzenJump x') :
    ∀ y : CNFOrd, IsCantorNormal y →
      (∀ e' r' : CNFOrd, y = .oadd e' r' → cnfLt e' x = true) → Acc CNFOrdLt y
  | .zero, _, _ => acc_cnfOrdLt_zero
  | .oadd e' r', hy, hlt_exp => by
    rcases (isCantorNormal_oadd_iff e' r').mp hy with ⟨hhead', he', hr'⟩
    have he'_lt := hlt_exp e' r' rfl
    exact ih_x e' ⟨he', hx_norm, he'_lt⟩ r' hy
      (acc_below_exp hx_norm ih_x r' hr' fun _ _ hr'_eq => by
        subst hr'_eq
        exact cnfLt_of_le_of_lt hhead' he'_lt)

private theorem gentzen_jump_of_acc {x : CNFOrd} (hacc : Acc CNFOrdLt x) : GentzenJump x := by
  induction hacc with
  | intro x _ ih_x =>
    intro r hxr hr_acc
    induction hr_acc with
    | intro r _ ih_r =>
      have hx_norm := ((isCantorNormal_oadd_iff x r).mp hxr).right.left
      refine Acc.intro (CNFOrd.oadd x r) fun y ⟨hy_norm, _, hylt⟩ => ?_
      cases y with
      | zero => exact acc_cnfOrdLt_zero
      | oadd e' r' =>
        rcases cnfLt_oadd_iff.mp hylt with hlt | ⟨rfl, hr⟩
        · exact acc_below_exp hx_norm ih_x (.oadd e' r') hy_norm fun _ _ hd => by
            cases hd
            exact hlt
        · exact ih_r r' ⟨((isCantorNormal_oadd_iff e' r').mp hy_norm).right.right,
            ((isCantorNormal_oadd_iff e' r).mp hxr).right.right, hr⟩ hy_norm

/-- G. Gentzen's exponential accessibility jump (1936). -/
theorem gentzen_acc_omegaPow {x : CNFOrd} (hacc : Acc CNFOrdLt x) :
    Acc CNFOrdLt (omegaPow x) :=
  if hx : IsCantorNormal x then gentzen_jump_of_acc hacc .zero hx acc_cnfOrdLt_zero
  else acc_of_not_normal hx

private theorem acc_cnfOrdLt_all : ∀ z : CNFOrd, Acc CNFOrdLt z
  | .zero => acc_cnfOrdLt_zero
  | .oadd x r =>
    if hxr : IsCantorNormal (.oadd x r) then
      gentzen_jump_of_acc (acc_cnfOrdLt_all x) r hxr (acc_cnfOrdLt_all r)
    else acc_of_not_normal hxr

/-- Unconditional transfinite well-foundedness of Cantor normal forms below `ε_0` (`CNFOrdLt`). -/
theorem wellFounded_cnfOrdLt : WellFounded CNFOrdLt :=
  ⟨acc_cnfOrdLt_all⟩

/-- Well-foundedness of the strict order `(<)` on `NormalCNF`. -/
theorem wellFounded_normalCNF_lt : WellFounded (fun a b : NormalCNF => a < b) :=
  Subrelation.wf (r := InvImage CNFOrdLt NormalCNF.val)
    (fun {a b} h => ⟨a.normal, b.normal, h⟩)
    (InvImage.wf NormalCNF.val wellFounded_cnfOrdLt)

end Cslib.Order.KnasterTarskiAndGoodstein
