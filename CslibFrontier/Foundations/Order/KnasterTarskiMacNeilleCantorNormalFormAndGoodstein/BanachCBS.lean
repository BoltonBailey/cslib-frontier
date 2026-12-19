/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

import CslibFrontier.Foundations.Order.FiniteFixedPoint

/-!
# Banach–Cantor–Bernstein–Schröder via `OrderHom.lfp` & Computable Finite CBS

S. Banach's (1924) monotone complement-image order homomorphism `banachSetOrderHom : Set α →o Set α`
and canonical partition `banachPartSet f g := (banachSetOrderHom f g).lfp`, yielding the
Cantor–Bernstein–Schröder bijection theorem (`cantor_bernstein_schroeder_of_knasterTarski`) and a
computable finite equivalence `cantorBernsteinFinEquiv` backed by `OrderHom.iterate_card_bot_eq_lfp`
from `CslibFrontier/Foundations/Order/FiniteFixedPoint.lean` and Mathlib's computable
`Finset.choose`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

universe u v

/-- Banach's monotone set endomap `X ↦ {x | x ∉ g '' {y | y ∉ f '' X}}` as a Mathlib `OrderHom`. -/
@[expose] def banachSetOrderHom {α : Type u} {β : Type v} (f : α → β) (g : β → α) :
    Set α →o Set α where
  toFun X := {x : α | x ∉ g '' {y : β | y ∉ f '' X}}
  monotone' _ _ hXY _ hx := fun ⟨y, hy, hgy⟩ =>
    hx ⟨y, fun ⟨a, ha, hfa⟩ => hy ⟨a, hXY ha, hfa⟩, hgy⟩

/-- Banach's canonical partition set `(banachSetOrderHom f g).lfp`. -/
@[expose] def banachPartSet {α : Type u} {β : Type v} (f : α → β) (g : β → α) : Set α :=
  (banachSetOrderHom f g).lfp

/-- S. Banach's set tripartition theorem (1924) via Mathlib's Knaster–Tarski `OrderHom.lfp`. -/
theorem banach_set_decomposition {α : Type u} {β : Type v} (f : α → β) (g : β → α) :
    let A := banachPartSet f g
    g '' {y : β | y ∉ f '' A} = {x : α | x ∉ A} ∧
      (∀ x : α, x ∈ A ↔ ¬ ∃ y : β, y ∉ f '' A ∧ g y = x) := by
  intro A
  have hfix : banachSetOrderHom f g A = A := OrderHom.map_lfp (banachSetOrderHom f g)
  have hmem : ∀ x : α, x ∈ A ↔ ¬ ∃ y : β, y ∉ f '' A ∧ g y = x := fun x => by
    conv_lhs => rw [← hfix]
    rfl
  refine ⟨Set.ext fun x => ?_, hmem⟩
  change x ∈ g '' {y : β | y ∉ f '' A} ↔ x ∉ A
  rw [hmem, not_not]
  rfl

section FiniteCBS

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Computable finite Banach operator on `Finset α`. -/
private def banachFinOp (f : α → β) (g : β → α) (S : Finset α) : Finset α :=
  Finset.univ.filter fun x => x ∉ (Finset.univ.filter fun y => y ∉ S.image f).image g

/-- Computable finite Banach partition `Finset α` obtained after `Fintype.card α` steps. -/
private def banachFinPart (f : α → β) (g : β → α) : Finset α :=
  (banachFinOp f g)^[Fintype.card α] ∅

private theorem coe_banachFinPart (f : α → β) (g : β → α) :
    (banachFinPart f g : Set α) = banachPartSet f g := by
  have hstep : ∀ S : Finset α,
      (banachFinOp f g S : Set α) = banachSetOrderHom f g (S : Set α) := fun S => by
    ext x
    simp only [banachFinOp, banachSetOrderHom, OrderHom.coe_mk, Finset.coe_filter,
      Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_image,
      Set.mem_image, Finset.mem_filter]
  have hiter : ∀ n : ℕ, (((banachFinOp f g)^[n] ∅ : Finset α) : Set α) =
      (banachSetOrderHom f g)^[n] ⊥ := fun n => by
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, Finset.coe_empty, Set.bot_eq_empty]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  exact (hiter (Fintype.card α)).trans (OrderHom.iterate_card_bot_eq_lfp (banachSetOrderHom f g))

private theorem mem_banachFinPart_iff (f : α → β) (g : β → α) (x : α) :
    x ∈ banachFinPart f g ↔ ¬ ∃ y : β, y ∉ (banachFinPart f g).image f ∧ g y = x := by
  have hmem := (banach_set_decomposition f g).right x
  rw [← coe_banachFinPart f g] at hmem
  simpa only [Finset.mem_coe, Finset.mem_image, Set.mem_image] using hmem

private theorem banachFin_existsUnique_preG {f : α → β} {g : β → α}
    (hg : Function.Injective g) {x : α} (hx : x ∉ banachFinPart f g) :
    ∃! y : β, y ∈ (Finset.univ : Finset β) ∧ y ∉ (banachFinPart f g).image f ∧ g y = x := by
  rcases not_not.mp ((mem_banachFinPart_iff f g x).not.mp hx) with ⟨y, hy, hgy⟩
  exact ⟨y, ⟨Finset.mem_univ y, hy, hgy⟩, fun _ ⟨_, _, hgy'⟩ => hg (hgy'.trans hgy.symm)⟩

private theorem banachFin_existsUnique_preF {f : α → β} {g : β → α}
    (hf : Function.Injective f) {y : β} (hy : y ∈ (banachFinPart f g).image f) :
    ∃! a : α, a ∈ banachFinPart f g ∧ f a = y := by
  rcases Finset.mem_image.mp hy with ⟨a, ha, hfa⟩
  exact ⟨a, ⟨ha, hfa⟩, fun _ ⟨_, hfa'⟩ => hf (hfa'.trans hfa.symm)⟩

/-- Computable finite Cantor–Bernstein–Schröder equivalence. -/
def cantorBernsteinFinEquiv {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) : α ≃ β where
  toFun x :=
    if hx : x ∈ banachFinPart f g then f x
    else Finset.choose (fun y => y ∉ (banachFinPart f g).image f ∧ g y = x) Finset.univ
      (banachFin_existsUnique_preG hg hx)
  invFun y :=
    if hy : y ∈ (banachFinPart f g).image f then
      Finset.choose (fun a => f a = y) (banachFinPart f g) (banachFin_existsUnique_preF hf hy)
    else g y
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ banachFinPart f g
    · have hfx : f x ∈ (banachFinPart f g).image f := Finset.mem_image_of_mem f hx
      rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hfx)]
      exact hf (Finset.choose_property _ _ (banachFin_existsUnique_preF hf hfx))
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      rcases Finset.choose_property _ _ (banachFin_existsUnique_preG hg hx) with ⟨hnotB, hg_eq⟩
      rw [dite_eq_right_of_eq_false (eq_false hnotB)]
      exact hg_eq
  right_inv y := by
    dsimp only
    by_cases hy : y ∈ (banachFinPart f g).image f
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      have hspec := Finset.choose_spec _ _ (banachFin_existsUnique_preF hf hy)
      rw [dite_eq_left_of_eq_true (eq_true hspec.left)]
      exact hspec.right
    · have hgy_notA : g y ∉ banachFinPart f g :=
        fun hmem => ((mem_banachFinPart_iff f g (g y)).mp hmem) ⟨y, hy, rfl⟩
      rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hgy_notA)]
      exact hg (Finset.choose_property _ _ (banachFin_existsUnique_preG hg hgy_notA)).right

/-- Piecewise specification of the computable finite Cantor–Bernstein–Schröder equivalence. -/
theorem cantorBernsteinFinEquiv_spec {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : α) :
    cantorBernsteinFinEquiv hf hg x = f x ∨ g (cantorBernsteinFinEquiv hf hg x) = x := by
  dsimp only [cantorBernsteinFinEquiv, Equiv.coe_fn_mk]
  split_ifs with hx
  · exact Or.inl rfl
  · exact Or.inr (Finset.choose_property _ _ (banachFin_existsUnique_preG hg hx)).right

end FiniteCBS

/-- Cantor–Bernstein–Schröder bijection theorem (1898) derived via Mathlib's `OrderHom.lfp`. -/
theorem cantor_bernstein_schroeder_of_knasterTarski {α : Type u} {β : Type v}
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h ∧
      (∀ x : α, x ∈ banachPartSet f g → h x = f x) ∧
      (∀ x : α, x ∉ banachPartSet f g → g (h x) = x) := by
  classical
  have hdec := (banach_set_decomposition f g).right
  set A := banachPartSet f g
  have hex : ∀ x : α, x ∉ A → ∃ y : β, y ∉ f '' A ∧ g y = x := fun x hx =>
    not_not.mp ((hdec x).not.mp hx)
  let h : α → β := fun x => if hx : x ∈ A then f x else Classical.choose (hex x hx)
  have hhA : ∀ x : α, x ∈ A → h x = f x := fun x hx => by
    simp only [h, hx, ↓reduceDIte]
  have hhAc : ∀ x : α, (hx : x ∉ A) → h x ∉ f '' A ∧ g (h x) = x := fun x hx => by
    have hval : h x = Classical.choose (hex x hx) := by simp only [h, hx, ↓reduceDIte]
    rw [hval]
    exact Classical.choose_spec (hex x hx)
  refine ⟨h, ⟨fun x₁ x₂ heq => ?_, fun y => ?_⟩, hhA, fun x hx => (hhAc x hx).right⟩
  · by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ A
    · exact hf ((hhA x₁ hx₁).symm.trans (heq.trans (hhA x₂ hx₂)))
    · exact ((hhAc x₂ hx₂).left ⟨x₁, hx₁, (hhA x₁ hx₁).symm.trans heq⟩).elim
    · exact ((hhAc x₁ hx₁).left ⟨x₂, hx₂, (hhA x₂ hx₂).symm.trans heq.symm⟩).elim
    · rw [← (hhAc x₁ hx₁).right, ← (hhAc x₂ hx₂).right, heq]
  · by_cases hy : y ∈ f '' A
    · rcases hy with ⟨x, hxA, rfl⟩
      exact ⟨x, hhA x hxA⟩
    · exact ⟨g y, hg (hhAc (g y) fun hgyA => (hdec (g y)).mp hgyA ⟨y, hy, rfl⟩).right⟩

end Cslib.Order.KnasterTarskiAndGoodstein
