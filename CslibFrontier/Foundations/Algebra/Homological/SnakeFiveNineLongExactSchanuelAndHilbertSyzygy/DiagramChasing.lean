/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Exact.Basic

/-!
# Diagram-Chasing Lemmas Over Arbitrary Rings

Module-level Four, Five, Nine (`3 × 3`), and full 6-term Snake Lemmas over arbitrary (possibly
noncommutative) rings `[Ring R]`, directly reusing Mathlib's `Function.Exact` without
`CategoryTheory`.

## Main definitions

* `Cslib.Algebra.Homological.IsShortExact`: short exactness of `0 → A → B → C → 0`.
* `Cslib.Algebra.Homological.snakeKerMap`, `Cslib.Algebra.Homological.snakeCokerMap`,
  `Cslib.Algebra.Homological.snakeDelta`: induced kernel, cokernel, and connecting maps of the
  Snake Lemma.

## Main results

* `Cslib.Algebra.Homological.four_lemma_injective`,
  `Cslib.Algebra.Homological.four_lemma_surjective`,
  `Cslib.Algebra.Homological.five_lemma_bijective`: sharp Four and Five Lemmas.
* `Cslib.Algebra.Homological.nine_lemma_three_by_three`: all three directions of the `3 × 3`
  Nine Lemma.
* `Cslib.Algebra.Homological.snakeDelta_eq_mkQ`,
  `Cslib.Algebra.Homological.snake_lemma_exact`: explicit diagram-chase formula and full 6-term
  exactness for the Snake Lemma.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

universe u

private theorem eq_zero_of_inj_map {R : Type u} {A B : Type*} [Ring R] [AddCommGroup A]
    [AddCommGroup B] [Module R A] [Module R B] {f : A →ₗ[R] B} (hf : Function.Injective f)
    {x : A} (hx : f x = 0) : x = 0 :=
  hf (hx.trans (map_zero f).symm)

public section

/-- Short exactness of `0 → A →[f] B →[g] C → 0`. -/
@[expose] def IsShortExact {R : Type u} {A B C : Type*} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

section FourLemma

variable {R : Type u} {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*} [Ring R]
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
  [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄]
  [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄]
  {a₁ : A₁ →ₗ[R] A₂} {a₂ : A₂ →ₗ[R] A₃} {a₃ : A₃ →ₗ[R] A₄}
  {b₁ : B₁ →ₗ[R] B₂} {b₂ : B₂ →ₗ[R] B₃} {b₃ : B₃ →ₗ[R] B₄}
  {h₁ : A₁ →ₗ[R] B₁} {h₂ : A₂ →ₗ[R] B₂} {h₃ : A₃ →ₗ[R] B₃} {h₄ : A₄ →ₗ[R] B₄}

/-- **Sharp Four Lemma (injectivity half, arbitrary `[Ring R]`):** if `h₁` is surjective, `h₂` and
`h₄` are injective, `(a₁, a₂)`, `(a₂, a₃)`, `(b₁, b₂)` are exact, and the three squares commute,
then `h₃` is injective. -/
theorem four_lemma_injective
    (ha₁₂ : Function.Exact a₁ a₂) (ha₂₃ : Function.Exact a₂ a₃) (hb₁₂ : Function.Exact b₁ b₂)
    (hc₁ : h₂.comp a₁ = b₁.comp h₁) (hc₂ : h₃.comp a₂ = b₂.comp h₂)
    (hc₃ : h₄.comp a₃ = b₃.comp h₃)
    (hh₁ : Function.Surjective h₁) (hh₂ : Function.Injective h₂)
    (hh₄ : Function.Injective h₄) :
    Function.Injective h₃ := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hx0 : h₃ x = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨y, rfl⟩ := (ha₂₃ x).mp (eq_zero_of_inj_map hh₄
    ((LinearMap.congr_fun hc₃ x).trans (by rw [LinearMap.comp_apply, hx0, map_zero])))
  obtain ⟨u, hu⟩ := (hb₁₂ (h₂ y)).mp ((LinearMap.congr_fun hc₂ y).symm.trans hx0)
  obtain ⟨v, rfl⟩ := hh₁ u
  rw [hh₂ ((LinearMap.congr_fun hc₁ v).trans hu).symm, ha₁₂.apply_apply_eq_zero]
  exact Submodule.zero_mem _

/-- **Sharp Four Lemma (surjectivity half, arbitrary `[Ring R]`):** if `h₁` and `h₃` are
surjective, `h₄` is injective, `(a₂, a₃)`, `(b₁, b₂)`, `(b₂, b₃)` are exact, and the three squares
commute, then `h₂` is surjective. -/
theorem four_lemma_surjective
    (ha₂₃ : Function.Exact a₂ a₃) (hb₁₂ : Function.Exact b₁ b₂) (hb₂₃ : Function.Exact b₂ b₃)
    (hc₁ : h₂.comp a₁ = b₁.comp h₁) (hc₂ : h₃.comp a₂ = b₂.comp h₂)
    (hc₃ : h₄.comp a₃ = b₃.comp h₃)
    (hh₁ : Function.Surjective h₁) (hh₃ : Function.Surjective h₃)
    (hh₄ : Function.Injective h₄) :
    Function.Surjective h₂ := fun y => by
  obtain ⟨x₃, hx₃⟩ := hh₃ (b₂ y)
  obtain ⟨x₂, rfl⟩ := (ha₂₃ x₃).mp (eq_zero_of_inj_map hh₄
    ((LinearMap.congr_fun hc₃ x₃).trans (by rw [LinearMap.comp_apply, hx₃,
      hb₂₃.apply_apply_eq_zero])))
  obtain ⟨u, hu⟩ := (hb₁₂ (y - h₂ x₂)).mp (by
    rw [map_sub, ← show h₃ (a₂ x₂) = b₂ (h₂ x₂) from LinearMap.congr_fun hc₂ x₂, hx₃, sub_self])
  obtain ⟨x₁, rfl⟩ := hh₁ u
  exact ⟨x₂ + a₁ x₁, by
    rw [map_add, show h₂ (a₁ x₁) = b₁ (h₁ x₁) from LinearMap.congr_fun hc₁ x₁, hu, add_sub_cancel]⟩

end FourLemma

/-- **Five Lemma (arbitrary `[Ring R]`):** combines `four_lemma_injective` and
`four_lemma_surjective`. -/
theorem five_lemma_bijective {R : Type u} {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄] [Module R A₅]
    [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄] [Module R B₅]
    {a₁ : A₁ →ₗ[R] A₂} {a₂ : A₂ →ₗ[R] A₃} {a₃ : A₃ →ₗ[R] A₄} {a₄ : A₄ →ₗ[R] A₅}
    {b₁ : B₁ →ₗ[R] B₂} {b₂ : B₂ →ₗ[R] B₃} {b₃ : B₃ →ₗ[R] B₄} {b₄ : B₄ →ₗ[R] B₅}
    {h₁ : A₁ →ₗ[R] B₁} {h₂ : A₂ →ₗ[R] B₂} {h₃ : A₃ →ₗ[R] B₃}
    {h₄ : A₄ →ₗ[R] B₄} {h₅ : A₅ →ₗ[R] B₅}
    (ha₁₂ : Function.Exact a₁ a₂) (ha₂₃ : Function.Exact a₂ a₃) (ha₃₄ : Function.Exact a₃ a₄)
    (hb₁₂ : Function.Exact b₁ b₂) (hb₂₃ : Function.Exact b₂ b₃) (hb₃₄ : Function.Exact b₃ b₄)
    (hc₁ : h₂.comp a₁ = b₁.comp h₁) (hc₂ : h₃.comp a₂ = b₂.comp h₂)
    (hc₃ : h₄.comp a₃ = b₃.comp h₃) (hc₄ : h₅.comp a₄ = b₄.comp h₄)
    (hh₁ : Function.Surjective h₁) (hh₂ : Function.Bijective h₂)
    (hh₄ : Function.Bijective h₄) (hh₅ : Function.Injective h₅) :
    Function.Bijective h₃ :=
  ⟨four_lemma_injective ha₁₂ ha₂₃ hb₁₂ hc₁ hc₂ hc₃ hh₁ hh₂.left hh₄.left,
   four_lemma_surjective ha₃₄ hb₂₃ hb₃₄ hc₂ hc₃ hc₄ hh₂.right hh₄.right hh₅⟩

section NineLemma

variable {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*} [Ring R]
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module R A₁] [Module R A₂] [Module R A₃]
  [Module R B₁] [Module R B₂] [Module R B₃]
  [Module R C₁] [Module R C₂] [Module R C₃]
  {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃}
  {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃}
  {h₁ : C₁ →ₗ[R] C₂} {h₂ : C₂ →ₗ[R] C₃}
  {u₁ : A₁ →ₗ[R] B₁} {u₂ : A₂ →ₗ[R] B₂} {u₃ : A₃ →ₗ[R] B₃}
  {v₁ : B₁ →ₗ[R] C₁} {v₂ : B₂ →ₗ[R] C₂} {v₃ : B₃ →ₗ[R] C₃}

section NinePrivate

variable (hcol₁ : IsShortExact u₁ v₁) (hcol₂ : IsShortExact u₂ v₂) (hcol₃ : IsShortExact u₃ v₃)
  (h1 : ∀ a, g₁ (u₁ a) = u₂ (f₁ a)) (h2 : ∀ a, g₂ (u₂ a) = u₃ (f₂ a))
  (h3 : ∀ b, h₁ (v₁ b) = v₂ (g₁ b)) (h4 : ∀ b, h₂ (v₂ b) = v₃ (g₂ b))

include hcol₁ hcol₂ hcol₃ h1 h2 h3 h4

private theorem nine_middle_of_top_bottom
    (htop : IsShortExact f₁ f₂) (hbot : IsShortExact h₁ h₂) (hg21 : g₂.comp g₁ = 0) :
    IsShortExact g₁ g₂ := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun b₁ hg₁b => ?_,
    fun b₂ => ⟨fun hg₂b => ?_, fun ⟨b₁, hb₁⟩ => hb₁ ▸ LinearMap.congr_fun hg21 b₁⟩, fun b₃ => ?_⟩
  · obtain ⟨a₁, rfl⟩ := (hcol₁.right.left b₁).mp
      (eq_zero_of_inj_map hbot.left (by rw [h3, hg₁b, map_zero]))
    have ha₁ : a₁ = 0 :=
      eq_zero_of_inj_map htop.left (eq_zero_of_inj_map hcol₂.left (by rw [← h1, hg₁b]))
    rw [ha₁, map_zero]
  · obtain ⟨c₁, hc₁⟩ := (hbot.right.left (v₂ b₂)).mp (by rw [h4, hg₂b, map_zero])
    obtain ⟨b₁, rfl⟩ := hcol₁.right.right c₁
    obtain ⟨a₂, ha₂⟩ := (hcol₂.right.left (b₂ - g₁ b₁)).mp (by rw [map_sub, ← h3, hc₁, sub_self])
    have hg0 : g₂ (g₁ b₁) = 0 := LinearMap.congr_fun hg21 b₁
    obtain ⟨a₁, rfl⟩ := (htop.right.left a₂).mp (eq_zero_of_inj_map hcol₃.left
      (by rw [← h2, ha₂, map_sub, hg₂b, hg0, sub_self]))
    exact ⟨b₁ + u₁ a₁, by rw [map_add, h1, ha₂, add_sub_cancel]⟩
  · obtain ⟨c₂, hc₂⟩ := hbot.right.right (v₃ b₃)
    obtain ⟨b₂, rfl⟩ := hcol₂.right.right c₂
    obtain ⟨a₃, ha₃⟩ := (hcol₃.right.left (b₃ - g₂ b₂)).mp (by rw [map_sub, ← h4, hc₂, sub_self])
    obtain ⟨a₂, rfl⟩ := htop.right.right a₃
    exact ⟨b₂ + u₂ a₂, by rw [map_add, h2, ha₃, add_sub_cancel]⟩

private theorem nine_top_of_middle_bottom
    (hmid : IsShortExact g₁ g₂) (hbot : IsShortExact h₁ h₂) : IsShortExact f₁ f₂ := by
  refine ⟨fun _ _ heq => hcol₁.left (hmid.left (by rw [h1, h1, heq])),
    fun a₂ => ⟨fun hf₂a => ?_, fun ⟨a₁, ha₁⟩ => eq_zero_of_inj_map hcol₃.left (by
      rw [← ha₁, ← h2, ← h1, hmid.right.left.apply_apply_eq_zero])⟩, fun a₃ => ?_⟩
  · obtain ⟨b₁, hb₁⟩ := (hmid.right.left (u₂ a₂)).mp (by rw [h2, hf₂a, map_zero])
    obtain ⟨a₁, rfl⟩ := (hcol₁.right.left b₁).mp (eq_zero_of_inj_map hbot.left
      (by rw [h3, hb₁, hcol₂.right.left.apply_apply_eq_zero]))
    exact ⟨a₁, hcol₂.left (by rw [← h1, hb₁])⟩
  · obtain ⟨b₂, hb₂⟩ := hmid.right.right (u₃ a₃)
    obtain ⟨c₁, hc₁⟩ := (hbot.right.left (v₂ b₂)).mp
      (by rw [h4, hb₂, hcol₃.right.left.apply_apply_eq_zero])
    obtain ⟨b₁, rfl⟩ := hcol₁.right.right c₁
    obtain ⟨a₂, ha₂⟩ := (hcol₂.right.left (b₂ - g₁ b₁)).mp (by rw [map_sub, ← h3, hc₁, sub_self])
    exact ⟨a₂, hcol₃.left (by
      rw [← h2, ha₂, map_sub, hb₂, hmid.right.left.apply_apply_eq_zero, sub_zero])⟩

private theorem nine_bottom_of_top_middle
    (htop : IsShortExact f₁ f₂) (hmid : IsShortExact g₁ g₂) : IsShortExact h₁ h₂ := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c₁ hc₁ => ?_,
    fun c₂ => ⟨fun hh₂c => ?_, fun ⟨c₁, hc₁⟩ => ?_⟩, fun c₃ => ?_⟩
  · obtain ⟨b₁, rfl⟩ := hcol₁.right.right c₁
    obtain ⟨a₂, ha₂⟩ := (hcol₂.right.left (g₁ b₁)).mp (by rw [← h3, hc₁])
    obtain ⟨a₁, rfl⟩ := (htop.right.left a₂).mp (eq_zero_of_inj_map hcol₃.left
      (by rw [← h2, ha₂, hmid.right.left.apply_apply_eq_zero]))
    have hb₁ : b₁ = u₁ a₁ := hmid.left (by rw [h1, ha₂])
    rw [hb₁, hcol₁.right.left.apply_apply_eq_zero]
  · obtain ⟨b₂, rfl⟩ := hcol₂.right.right c₂
    obtain ⟨a₃, ha₃⟩ := (hcol₃.right.left (g₂ b₂)).mp (by rw [← h4, hh₂c])
    obtain ⟨a₂, rfl⟩ := htop.right.right a₃
    obtain ⟨b₁, hb₁⟩ := (hmid.right.left (b₂ - u₂ a₂)).mp (by rw [map_sub, h2, ha₃, sub_self])
    exact ⟨v₁ b₁, by rw [h3, hb₁, map_sub, hcol₂.right.left.apply_apply_eq_zero, sub_zero]⟩
  · obtain ⟨b₁, rfl⟩ := hcol₁.right.right c₁
    rw [← hc₁, h3, h4, hmid.right.left.apply_apply_eq_zero, map_zero]
  · obtain ⟨b₃, rfl⟩ := hcol₃.right.right c₃
    obtain ⟨b₂, rfl⟩ := hmid.right.right b₃
    exact ⟨v₂ b₂, h4 b₂⟩

end NinePrivate

/-- **Nine (`3 × 3`) Lemma (all three directions, arbitrary `[Ring R]`):** given a commutative
`3 × 3` diagram with short exact columns, any two short exact rows force the third to be short
exact (requiring the sharp `g₂.comp g₁ = 0` condition for the middle row). -/
theorem nine_lemma_three_by_three
    (hcol₁ : IsShortExact u₁ v₁) (hcol₂ : IsShortExact u₂ v₂) (hcol₃ : IsShortExact u₃ v₃)
    (hsq₁ : g₁.comp u₁ = u₂.comp f₁) (hsq₂ : g₂.comp u₂ = u₃.comp f₂)
    (hsq₃ : h₁.comp v₁ = v₂.comp g₁) (hsq₄ : h₂.comp v₂ = v₃.comp g₂) :
    (IsShortExact f₁ f₂ → IsShortExact h₁ h₂ → g₂.comp g₁ = 0 → IsShortExact g₁ g₂) ∧
    (IsShortExact g₁ g₂ → IsShortExact h₁ h₂ → IsShortExact f₁ f₂) ∧
    (IsShortExact f₁ f₂ → IsShortExact g₁ g₂ → IsShortExact h₁ h₂) :=
  ⟨nine_middle_of_top_bottom hcol₁ hcol₂ hcol₃ (LinearMap.congr_fun hsq₁)
      (LinearMap.congr_fun hsq₂) (LinearMap.congr_fun hsq₃) (LinearMap.congr_fun hsq₄),
   nine_top_of_middle_bottom hcol₁ hcol₂ hcol₃ (LinearMap.congr_fun hsq₁)
      (LinearMap.congr_fun hsq₂) (LinearMap.congr_fun hsq₃) (LinearMap.congr_fun hsq₄),
   nine_bottom_of_top_middle hcol₁ hcol₂ hcol₃ (LinearMap.congr_fun hsq₁)
      (LinearMap.congr_fun hsq₂) (LinearMap.congr_fun hsq₃) (LinearMap.congr_fun hsq₄)⟩

end NineLemma

section SnakeKerCoker

variable {R : Type u} {A₁ A₂ B₁ B₂ : Type*} [Ring R]
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
  [Module R A₁] [Module R A₂] [Module R B₁] [Module R B₂]

/-- Induced map on kernels in the Snake Lemma diagram. -/
@[expose] def snakeKerMap (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂) (α : A₁ →ₗ[R] A₂)
    (β : B₁ →ₗ[R] B₂) (hcomm : f₂.comp α = β.comp f₁) :
    LinearMap.ker f₁ →ₗ[R] LinearMap.ker f₂ :=
  (α.comp (LinearMap.ker f₁).subtype).codRestrict (LinearMap.ker f₂) fun x => by
    change (f₂.comp α) x.val = 0
    rw [hcomm, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]

/-- Induced map on cokernels in the Snake Lemma diagram. -/
@[expose] def snakeCokerMap (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂) (α : A₁ →ₗ[R] A₂)
    (β : B₁ →ₗ[R] B₂) (hcomm : f₂.comp α = β.comp f₁) :
    (B₁ ⧸ LinearMap.range f₁) →ₗ[R] (B₂ ⧸ LinearMap.range f₂) :=
  Submodule.mapQ (LinearMap.range f₁) (LinearMap.range f₂) β fun _ ⟨a₁, ha₁⟩ =>
    ⟨α a₁, (LinearMap.congr_fun hcomm a₁).trans (congrArg β ha₁)⟩

end SnakeKerCoker

section SnakeLemma

variable {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  [Module R A₁] [Module R A₂] [Module R A₃]
  [Module R B₁] [Module R B₂] [Module R B₃]
  {i₁ : A₁ →ₗ[R] A₂} {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] B₃}
  {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}

private theorem snake_lift_exists (hsurj₁ : Function.Surjective p₁) (hex₂ : Function.Exact i₂ p₂)
    (hc₂ : f₃.comp p₁ = p₂.comp f₂) (c₁ : LinearMap.ker f₃) :
    ∃ z : A₂ × B₁, p₁ z.fst = c₁.val ∧ i₂ z.snd = f₂ z.fst := by
  obtain ⟨a₂, ha₂⟩ := hsurj₁ c₁.val
  obtain ⟨b₁, hb₁⟩ := (hex₂ (f₂ a₂)).mp ((LinearMap.congr_fun hc₂ a₂).symm.trans
    (by rw [LinearMap.comp_apply, ha₂, LinearMap.mem_ker.mp c₁.property]))
  exact ⟨(a₂, b₁), ha₂, hb₁⟩

private noncomputable def snakeLift (hsurj₁ : Function.Surjective p₁) (hex₂ : Function.Exact i₂ p₂)
    (hc₂ : f₃.comp p₁ = p₂.comp f₂) (c₁ : LinearMap.ker f₃) : A₂ × B₁ :=
  Classical.choose (snake_lift_exists hsurj₁ hex₂ hc₂ c₁)

private theorem snakeLift_spec (hsurj₁ : Function.Surjective p₁) (hex₂ : Function.Exact i₂ p₂)
    (hc₂ : f₃.comp p₁ = p₂.comp f₂) (c₁ : LinearMap.ker f₃) :
    p₁ (snakeLift hsurj₁ hex₂ hc₂ c₁).fst = c₁.val ∧
    i₂ (snakeLift hsurj₁ hex₂ hc₂ c₁).snd = f₂ (snakeLift hsurj₁ hex₂ hc₂ c₁).fst :=
  Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ c₁)

private theorem snake_mkQ_well_defined (hex₁ : Function.Exact i₁ p₁)
    (hinj₂ : Function.Injective i₂) (hc₁ : f₂.comp i₁ = i₂.comp f₁)
    {c₁ : LinearMap.ker f₃} {a₂ a₂' : A₂} {b₁ b₁' : B₁}
    (ha₂ : p₁ a₂ = c₁.val) (hb₁ : i₂ b₁ = f₂ a₂)
    (ha₂' : p₁ a₂' = c₁.val) (hb₁' : i₂ b₁' = f₂ a₂') :
    Submodule.mkQ (LinearMap.range f₁) b₁ = Submodule.mkQ (LinearMap.range f₁) b₁' := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  obtain ⟨a₁, ha₁⟩ := (hex₁ (a₂ - a₂')).mp (by rw [map_sub, ha₂, ha₂', sub_self])
  exact ⟨a₁, hinj₂ ((LinearMap.congr_fun hc₁ a₁).symm.trans
    (by rw [LinearMap.comp_apply, ha₁, map_sub, ← hb₁, ← hb₁', ← map_sub]))⟩

private theorem snake_exact_ker₂ (hex₁ : Function.Exact i₁ p₁) (hinj₂ : Function.Injective i₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂) :
    Function.Exact (snakeKerMap f₁ f₂ i₁ i₂ hc₁) (snakeKerMap f₂ f₃ p₁ p₂ hc₂) := fun x₂ => by
  refine ⟨fun hx₂ => ?_, fun ⟨x₁, hx₁⟩ => hx₁ ▸ Subtype.ext (hex₁.apply_apply_eq_zero x₁.val)⟩
  obtain ⟨a₁, ha₁⟩ := (hex₁ x₂.val).mp (congrArg Subtype.val hx₂)
  exact ⟨⟨a₁, LinearMap.mem_ker.mpr (eq_zero_of_inj_map hinj₂
    ((LinearMap.congr_fun hc₁ a₁).symm.trans
      (by rw [LinearMap.comp_apply, ha₁, LinearMap.mem_ker.mp x₂.property])))⟩, Subtype.ext ha₁⟩

private theorem snake_exact_coker₂ (hsurj₁ : Function.Surjective p₁) (hex₂ : Function.Exact i₂ p₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂) :
    Function.Exact (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) (snakeCokerMap f₂ f₃ p₁ p₂ hc₂) := fun q₂ => by
  refine ⟨fun hq₂ => ?_, fun ⟨q₁, hq₁⟩ => ?_⟩
  · obtain ⟨b₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    obtain ⟨a₃, ha₃⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hq₂)
    obtain ⟨a₂, rfl⟩ := hsurj₁ a₃
    obtain ⟨b₁, hb₁⟩ := (hex₂ (b₂ - f₂ a₂)).mp (by
      rw [map_sub, ← show f₃ (p₁ a₂) = p₂ (f₂ a₂) from LinearMap.congr_fun hc₂ a₂, ha₃, sub_self])
    refine ⟨Submodule.mkQ (LinearMap.range f₁) b₁, ?_⟩
    change Submodule.Quotient.mk (p := LinearMap.range f₂) (i₂ b₁) =
      Submodule.Quotient.mk (p := LinearMap.range f₂) b₂
    rw [Submodule.Quotient.eq, hb₁, sub_sub_cancel_left]
    exact ⟨-a₂, map_neg f₂ a₂⟩
  · obtain ⟨b₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    rw [← hq₁]
    change Submodule.mkQ (LinearMap.range f₃) (p₂ (i₂ b₁)) = 0
    rw [hex₂.apply_apply_eq_zero, map_zero]

section WithSnakeHyps

variable (hex₁ : Function.Exact i₁ p₁) (hsurj₁ : Function.Surjective p₁)
  (hinj₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ p₂)
  (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂)

include hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂

/-- Connecting homomorphism `δ : ker f₃ →ₗ[R] coker f₁` of the Snake Lemma. -/
noncomputable def snakeDelta : LinearMap.ker f₃ →ₗ[R] (B₁ ⧸ LinearMap.range f₁) where
  toFun c₁ := Submodule.mkQ (LinearMap.range f₁) (snakeLift hsurj₁ hex₂ hc₂ c₁).snd
  map_add' x y :=
    have hx := snakeLift_spec hsurj₁ hex₂ hc₂ x
    have hy := snakeLift_spec hsurj₁ hex₂ hc₂ y
    have hxy := snakeLift_spec hsurj₁ hex₂ hc₂ (x + y)
    (snake_mkQ_well_defined (f₃ := f₃) (c₁ := x + y) hex₁ hinj₂ hc₁ hxy.left hxy.right
      ((map_add p₁ _ _).trans (congrArg₂ (· + ·) hx.left hy.left))
      ((map_add i₂ _ _).trans
        ((congrArg₂ (· + ·) hx.right hy.right).trans (map_add f₂ _ _).symm))).trans
      (map_add (Submodule.mkQ _) _ _)
  map_smul' r x :=
    have hx := snakeLift_spec hsurj₁ hex₂ hc₂ x
    have hrx := snakeLift_spec hsurj₁ hex₂ hc₂ (r • x)
    (snake_mkQ_well_defined (f₃ := f₃) (c₁ := r • x) hex₁ hinj₂ hc₁ hrx.left hrx.right
      ((map_smul p₁ r _).trans (congrArg (r • ·) hx.left))
      ((map_smul i₂ r _).trans
        ((congrArg (r • ·) hx.right).trans (map_smul f₂ r _).symm))).trans
      (map_smul (Submodule.mkQ _) r _)

/-- Explicit diagram-chase formula characterizing `snakeDelta` on any lift `(a₂, b₁)`. -/
theorem snakeDelta_eq_mkQ (c₁ : LinearMap.ker f₃) (a₂ : A₂) (b₁ : B₁)
    (ha₂ : p₁ a₂ = c₁.val) (hb₁ : i₂ b₁ = f₂ a₂) :
    snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ = Submodule.mkQ (LinearMap.range f₁) b₁ :=
  have h := snakeLift_spec hsurj₁ hex₂ hc₂ c₁
  snake_mkQ_well_defined (f₃ := f₃) (c₁ := c₁) hex₁ hinj₂ hc₁ h.left h.right ha₂ hb₁

private theorem snake_exact_ker₃ :
    Function.Exact (snakeKerMap f₂ f₃ p₁ p₂ hc₂) (snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂) :=
  fun c₁ => by
  refine ⟨fun hker => ?_, fun ⟨x₂, hx₂⟩ => ?_⟩
  · obtain ⟨⟨a₂, b₁⟩, ha₂, hb₁⟩ := snake_lift_exists hsurj₁ hex₂ hc₂ c₁
    obtain ⟨a₁, ha₁⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp
      ((snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ a₂ b₁ ha₂ hb₁).symm.trans hker))
    have hf₂_sub : f₂ (a₂ - i₁ a₁) = 0 := by
      rw [map_sub, show f₂ (i₁ a₁) = i₂ (f₁ a₁) from LinearMap.congr_fun hc₁ a₁, ha₁, hb₁, sub_self]
    refine ⟨⟨a₂ - i₁ a₁, LinearMap.mem_ker.mpr hf₂_sub⟩, Subtype.ext ?_⟩
    change p₁ (a₂ - i₁ a₁) = c₁.val
    rw [map_sub, ha₂, hex₁.apply_apply_eq_zero, sub_zero]
  · rw [← hx₂, snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ _ x₂.val 0 rfl
      (by rw [map_zero, LinearMap.mem_ker.mp x₂.property]), map_zero]

private theorem snake_exact_coker₁ :
    Function.Exact (snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂)
      (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) := fun q => by
  refine ⟨fun hq => ?_, fun ⟨c₁, hc₁'⟩ => ?_⟩
  · obtain ⟨b₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a₂, ha₂⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hq)
    have hf₃p : f₃ (p₁ a₂) = 0 := (LinearMap.congr_fun hc₂ a₂).trans
      (by rw [LinearMap.comp_apply, ha₂, hex₂.apply_apply_eq_zero])
    exact ⟨⟨p₁ a₂, LinearMap.mem_ker.mpr hf₃p⟩,
      snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ _ a₂ b₁ rfl ha₂.symm⟩
  · obtain ⟨⟨a₂, b₁⟩, ha₂, hb₁⟩ := snake_lift_exists hsurj₁ hex₂ hc₂ c₁
    rw [← hc₁', snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ a₂ b₁ ha₂ hb₁]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a₂, hb₁.symm⟩

/-- **Snake Lemma (full 6-term exactness, arbitrary `[Ring R]`):** exactness at `ker f₂`,
`ker f₃`, `coker f₁`, and `coker f₂`, plus preservation of left injectivity and right
surjectivity. -/
theorem snake_lemma_exact :
    let δ := snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂
    Function.Exact (snakeKerMap f₁ f₂ i₁ i₂ hc₁) (snakeKerMap f₂ f₃ p₁ p₂ hc₂) ∧
    Function.Exact (snakeKerMap f₂ f₃ p₁ p₂ hc₂) δ ∧
    Function.Exact δ (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) ∧
    Function.Exact (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) (snakeCokerMap f₂ f₃ p₁ p₂ hc₂) ∧
    (Function.Injective i₁ → Function.Injective (snakeKerMap f₁ f₂ i₁ i₂ hc₁)) ∧
    (Function.Surjective p₂ → Function.Surjective (snakeCokerMap f₂ f₃ p₁ p₂ hc₂)) :=
  ⟨snake_exact_ker₂ hex₁ hinj₂ hc₁ hc₂,
   snake_exact_ker₃ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂,
   snake_exact_coker₁ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂,
   snake_exact_coker₂ hsurj₁ hex₂ hc₁ hc₂,
   fun hi₁ _ _ hxy => Subtype.ext (hi₁ (congrArg Subtype.val hxy)),
   fun hp₂ q₃ => by
     obtain ⟨b₃, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
     obtain ⟨b₂, rfl⟩ := hp₂ b₃
     exact ⟨Submodule.mkQ (LinearMap.range f₂) b₂, rfl⟩⟩

end WithSnakeHyps

end SnakeLemma

end

end Cslib.Algebra.Homological
