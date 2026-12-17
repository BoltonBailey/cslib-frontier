/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TypeStar

/-!
# Diagram-Chasing Lemmas, Long Exact Homology, Schanuel, Koszul, and Hilbert's Syzygy Theorem

Strictly zero-`Real`, zero-`Complex`, and zero-`CategoryTheory` module-level homological algebra
over arbitrary rings `R` (including noncommutative rings) and polynomial rings over arbitrary
fields `K`:

1. **Diagram-chasing lemmas over arbitrary `[Ring R]`:**
   short exact sequences (`IsShortExact`), sharp Four Lemmas (`four_lemma_injective`,
   `four_lemma_surjective`), Five Lemma (`five_lemma_bijective`), all three directions of the Nine
   (`3 × 3`) Lemma (`nine_lemma_three_by_three`), and the full 6-term Snake Lemma over arbitrary
   (possibly noncommutative) rings (`snakeKerMap`, `snakeCokerMap`, `snakeDelta`,
   `snakeDelta_eq_mkQ`, `snake_lemma_exact`).
2. **Chain complexes, long exact homology, Euler–Poincaré, and Schanuel's lemmas:**
   nonnegatively graded `R`-module chain complexes (`ModChainComplex`, `homologyMod`,
   `ChainComplexHom`, `homologyMap`), chain homotopy invariance
   (`homologyMap_functorial_and_homotopic`), connecting homomorphism and the Long Exact Sequence
   in Homology (`connectingHom`, `connectingHom_mk_eq`, `long_exact_homology_sequence`),
   Euler–Poincaré characteristic conservation (`euler_poincare_characteristic`), and short and
   iterated long Schanuel projective-syzygy invariance (`schanuel_lemma`,
   `FiniteProjSyzygyChain`, `long_schanuel_and_proj_invariance`).
3. **Koszul regular-sequence acyclicity and Hilbert's Syzygy Theorem via Schreyer:**
   exterior Koszul complex (`KoszulSimplex`, `koszulInsertSign`, `koszulDiff`, `koszulComplex`),
   degree-`0` homology and ideal-annihilator contracting homotopy
   (`koszulComplex_rank_and_homology_zero`), acyclicity for arbitrary weakly regular sequences
   (`koszul_acyclic_of_isWeaklyRegular`), Hilbert's Syzygy Theorem for all finitely generated
   `MvPolynomial (Fin n) K`-modules over every field `K` via Schreyer's variable-eliminating module
   Gröbner syzygy theorem and degree-`n` complement pruning (`FiniteFreeResolution`,
   `FiniteProjResolution`, `hilbert_syzygy_theorem`), and exact `r = n` Koszul–Schanuel sharpness
   (`hilbert_syzygy_sharpness`).

Scope note: This module directly reuses Mathlib's zero-`CategoryTheory` exact-pair predicate
`Function.Exact` (along with Mathlib's Splitting Lemma `Function.Exact.split_tfae` and
`Function.Exact.splitSurjectiveEquiv`), `Module.annihilator`, and
`RingTheory.Sequence.IsWeaklyRegular`, while avoiding category-theoretic `Algebra.Homology.*` and
`CategoryTheory.Abelian.DiagramLemmas.*`. Unlike `Mathlib.Algebra.Module.SnakeLemma` (which assumes
`[CommRing R]` and states only exactness at `ker f₃` and `coker f₁`), `snakeDelta` and
`snake_lemma_exact` here hold over arbitrary `[Ring R]` and establish the full 6-term exact
sequence.

## References

* D. Hilbert, *Ueber die Theorie der algebraischen Formen*, *Math. Ann.* 36 (1890), 473–534
* J.-L. Koszul, *Homologie et cohomologie des algèbres de Lie*, *Bull. Soc. Math. France* 78
  (1950), 65–127
* H. Cartan, S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956
* S. Mac Lane, *Homology*, Springer, 1963
* I. Kaplansky, *Fields and Rings*, University of Chicago Press, 1969 (Schanuel's Lemma, 1958)
* F.-O. Schreyer, *Die Berechnung von Syzygien mit dem verallgemeinerten Weierstrass'schen
  Divisionssatz*, Diplomarbeit, Universität Hamburg, 1980
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

open scoped BigOperators

universe u v

/-! ### 1. Four & Five lemmas, Nine (`3 × 3`) lemma, and the Snake lemma -/

/-- Short exactness of `0 → A →[f] B →[g] C → 0`. -/
@[expose] def IsShortExact {R : Type u} {A B C : Type*} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

/-- **Sharp Four Lemma (injectivity half, arbitrary `[Ring R]`):** if `h₁` is surjective, `h₂` and
`h₄` are injective, `(a₁, a₂)`, `(a₂, a₃)`, `(b₁, b₂)` are exact, and the three squares commute,
then `h₃` is injective. -/
theorem four_lemma_injective {R : Type u} {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄]
    [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄]
    {a₁ : A₁ →ₗ[R] A₂} {a₂ : A₂ →ₗ[R] A₃} {a₃ : A₃ →ₗ[R] A₄}
    {b₁ : B₁ →ₗ[R] B₂} {b₂ : B₂ →ₗ[R] B₃} {b₃ : B₃ →ₗ[R] B₄}
    {h₁ : A₁ →ₗ[R] B₁} {h₂ : A₂ →ₗ[R] B₂} {h₃ : A₃ →ₗ[R] B₃} {h₄ : A₄ →ₗ[R] B₄}
    (ha₁₂ : Function.Exact a₁ a₂) (ha₂₃ : Function.Exact a₂ a₃) (hb₁₂ : Function.Exact b₁ b₂)
    (hc₁ : h₂.comp a₁ = b₁.comp h₁) (hc₂ : h₃.comp a₂ = b₂.comp h₂)
    (hc₃ : h₄.comp a₃ = b₃.comp h₃)
    (hh₁ : Function.Surjective h₁) (hh₂ : Function.Injective h₂)
    (hh₄ : Function.Injective h₄) :
    Function.Injective h₃ := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hx0 : h₃ x = 0 := LinearMap.mem_ker.mp hx
  have ha3x : a₃ x = 0 := hh₄ (by
    have h := LinearMap.congr_fun hc₃ x
    simp only [LinearMap.comp_apply, hx0, map_zero] at h
    exact h.trans (map_zero h₄).symm)
  obtain ⟨y, rfl⟩ := (ha₂₃ x).mp ha3x
  have hb2 : b₂ (h₂ y) = 0 := by
    have h := LinearMap.congr_fun hc₂ y
    simp only [LinearMap.comp_apply, hx0] at h
    exact h.symm
  obtain ⟨u, hu⟩ := (hb₁₂ (h₂ y)).mp hb2
  obtain ⟨v, rfl⟩ := hh₁ u
  have hy : y = a₁ v := hh₂ (by
    have h := LinearMap.congr_fun hc₁ v
    simp only [LinearMap.comp_apply] at h
    rw [h, hu])
  rw [hy, ha₁₂.apply_apply_eq_zero]
  exact Submodule.zero_mem _

/-- **Sharp Four Lemma (surjectivity half, arbitrary `[Ring R]`):** if `h₁` and `h₃` are
surjective, `h₄` is injective, `(a₂, a₃)`, `(b₁, b₂)`, `(b₂, b₃)` are exact, and the three squares
commute, then `h₂` is surjective. -/
theorem four_lemma_surjective {R : Type u} {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [Module R A₁] [Module R A₂] [Module R A₃] [Module R A₄]
    [Module R B₁] [Module R B₂] [Module R B₃] [Module R B₄]
    {a₁ : A₁ →ₗ[R] A₂} {a₂ : A₂ →ₗ[R] A₃} {a₃ : A₃ →ₗ[R] A₄}
    {b₁ : B₁ →ₗ[R] B₂} {b₂ : B₂ →ₗ[R] B₃} {b₃ : B₃ →ₗ[R] B₄}
    {h₁ : A₁ →ₗ[R] B₁} {h₂ : A₂ →ₗ[R] B₂} {h₃ : A₃ →ₗ[R] B₃} {h₄ : A₄ →ₗ[R] B₄}
    (ha₂₃ : Function.Exact a₂ a₃) (hb₁₂ : Function.Exact b₁ b₂) (hb₂₃ : Function.Exact b₂ b₃)
    (hc₁ : h₂.comp a₁ = b₁.comp h₁) (hc₂ : h₃.comp a₂ = b₂.comp h₂)
    (hc₃ : h₄.comp a₃ = b₃.comp h₃)
    (hh₁ : Function.Surjective h₁) (hh₃ : Function.Surjective h₃)
    (hh₄ : Function.Injective h₄) :
    Function.Surjective h₂ := by
  intro y
  obtain ⟨x₃, hx₃⟩ := hh₃ (b₂ y)
  have ha3 : a₃ x₃ = 0 := hh₄ (by
    have h := LinearMap.congr_fun hc₃ x₃
    simp only [LinearMap.comp_apply, hx₃, hb₂₃.apply_apply_eq_zero y] at h
    exact h.trans (map_zero h₄).symm)
  obtain ⟨x₂, rfl⟩ := (ha₂₃ x₃).mp ha3
  have hb2_diff : b₂ (y - h₂ x₂) = 0 := by
    have h := LinearMap.congr_fun hc₂ x₂
    simp only [LinearMap.comp_apply, hx₃] at h
    rw [map_sub, ← h, sub_self]
  obtain ⟨u, hu⟩ := (hb₁₂ (y - h₂ x₂)).mp hb2_diff
  obtain ⟨x₁, rfl⟩ := hh₁ u
  refine ⟨x₂ + a₁ x₁, ?_⟩
  have h := LinearMap.congr_fun hc₁ x₁
  simp only [LinearMap.comp_apply] at h
  rw [map_add, h, hu, add_sub_cancel]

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

/-- **Nine (`3 × 3`) Lemma (all three directions, arbitrary `[Ring R]`):** given a commutative
`3 × 3` diagram with short exact columns, any two short exact rows force the third to be short
exact (requiring the sharp `g₂.comp g₁ = 0` condition for the middle row). -/
theorem nine_lemma_three_by_three {R : Type u}
    {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*} [Ring R]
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
    (hcol₁ : IsShortExact u₁ v₁) (hcol₂ : IsShortExact u₂ v₂) (hcol₃ : IsShortExact u₃ v₃)
    (hsq₁ : g₁.comp u₁ = u₂.comp f₁) (hsq₂ : g₂.comp u₂ = u₃.comp f₂)
    (hsq₃ : h₁.comp v₁ = v₂.comp g₁) (hsq₄ : h₂.comp v₂ = v₃.comp g₂) :
    (IsShortExact f₁ f₂ → IsShortExact h₁ h₂ → g₂.comp g₁ = 0 → IsShortExact g₁ g₂) ∧
    (IsShortExact g₁ g₂ → IsShortExact h₁ h₂ → IsShortExact f₁ f₂) ∧
    (IsShortExact f₁ f₂ → IsShortExact g₁ g₂ → IsShortExact h₁ h₂) := by
  rcases hcol₁ with ⟨hu₁_inj, hcol₁_ex, hv₁_surj⟩
  rcases hcol₂ with ⟨hu₂_inj, hcol₂_ex, hv₂_surj⟩
  rcases hcol₃ with ⟨hu₃_inj, hcol₃_ex, hv₃_surj⟩
  have h1 : ∀ a, g₁ (u₁ a) = u₂ (f₁ a) := fun a => LinearMap.congr_fun hsq₁ a
  have h2 : ∀ a, g₂ (u₂ a) = u₃ (f₂ a) := fun a => LinearMap.congr_fun hsq₂ a
  have h3 : ∀ b, h₁ (v₁ b) = v₂ (g₁ b) := fun b => LinearMap.congr_fun hsq₃ b
  have h4 : ∀ b, h₂ (v₂ b) = v₃ (g₂ b) := fun b => LinearMap.congr_fun hsq₄ b
  refine ⟨fun ⟨hf₁_inj, hf_ex, hf₂_surj⟩ ⟨hh₁_inj, hh_ex, hh₂_surj⟩ hg21 => ?_,
    fun ⟨hg₁_inj, hg_ex, hg₂_surj⟩ ⟨hh₁_inj, hh_ex, _⟩ => ?_,
    fun ⟨_, hf_ex, hf₂_surj⟩ ⟨hg₁_inj, hg_ex, hg₂_surj⟩ => ?_⟩
  · -- Direction 1: top + bottom + `g₂ ∘ g₁ = 0` ⇒ middle.
    refine ⟨?_, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro b₁ hb₁
      have hg₁b : g₁ b₁ = 0 := LinearMap.mem_ker.mp hb₁
      have hv₁b : v₁ b₁ = 0 := hh₁_inj (by rw [h3, hg₁b, map_zero, map_zero])
      obtain ⟨a₁, rfl⟩ := (hcol₁_ex b₁).mp hv₁b
      have hf₁a : f₁ a₁ = 0 := hu₂_inj (by rw [← h1, hg₁b, map_zero])
      have ha₁ : a₁ = 0 := hf₁_inj (by rw [hf₁a, map_zero])
      rw [ha₁, map_zero]
      exact Submodule.zero_mem _
    · rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro b₂ hb₂
        have hg₂b : g₂ b₂ = 0 := LinearMap.mem_ker.mp hb₂
        have hh₂v : h₂ (v₂ b₂) = 0 := by rw [h4, hg₂b, map_zero]
        obtain ⟨c₁, hc₁⟩ := (hh_ex (v₂ b₂)).mp hh₂v
        obtain ⟨b₁, rfl⟩ := hv₁_surj c₁
        have hv₂_diff : v₂ (b₂ - g₁ b₁) = 0 := by rw [map_sub, ← h3, hc₁, sub_self]
        obtain ⟨a₂, ha₂⟩ := (hcol₂_ex (b₂ - g₁ b₁)).mp hv₂_diff
        have hf₂a : f₂ a₂ = 0 := hu₃_inj (by
          have h0 : g₂ (g₁ b₁) = 0 := LinearMap.congr_fun hg21 b₁
          rw [← h2, ha₂, map_sub, hg₂b, h0, sub_self, map_zero])
        obtain ⟨a₁, rfl⟩ := (hf_ex a₂).mp hf₂a
        refine ⟨b₁ + u₁ a₁, ?_⟩
        rw [map_add, h1, ha₂, add_sub_cancel]
      · rintro _ ⟨b₁, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hg21 b₁)
    · intro b₃
      obtain ⟨c₂, hc₂⟩ := hh₂_surj (v₃ b₃)
      obtain ⟨b₂, rfl⟩ := hv₂_surj c₂
      have hv₃_diff : v₃ (b₃ - g₂ b₂) = 0 := by rw [map_sub, ← h4, hc₂, sub_self]
      obtain ⟨a₃, ha₃⟩ := (hcol₃_ex (b₃ - g₂ b₂)).mp hv₃_diff
      obtain ⟨a₂, rfl⟩ := hf₂_surj a₃
      refine ⟨b₂ + u₂ a₂, ?_⟩
      rw [map_add, h2, ha₃, add_sub_cancel]
  · -- Direction 2: middle + bottom ⇒ top.
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₁' heq
      exact hu₁_inj (hg₁_inj (by rw [h1, h1, heq]))
    · rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro a₂ ha₂
        have hf₂a : f₂ a₂ = 0 := LinearMap.mem_ker.mp ha₂
        have hg₂u : g₂ (u₂ a₂) = 0 := by rw [h2, hf₂a, map_zero]
        obtain ⟨b₁, hb₁⟩ := (hg_ex (u₂ a₂)).mp hg₂u
        have hv₁b : v₁ b₁ = 0 := hh₁_inj (by
          rw [h3, hb₁, hcol₂_ex.apply_apply_eq_zero, map_zero])
        obtain ⟨a₁, rfl⟩ := (hcol₁_ex b₁).mp hv₁b
        exact ⟨a₁, hu₂_inj (by rw [← h1, hb₁])⟩
      · rintro _ ⟨a₁, rfl⟩
        exact LinearMap.mem_ker.mpr (hu₃_inj (by
          rw [← h2, ← h1, hg_ex.apply_apply_eq_zero, map_zero]))
    · intro a₃
      obtain ⟨b₂, hb₂⟩ := hg₂_surj (u₃ a₃)
      have hh₂v : h₂ (v₂ b₂) = 0 := by
        rw [h4, hb₂, hcol₃_ex.apply_apply_eq_zero]
      obtain ⟨c₁, hc₁⟩ := (hh_ex (v₂ b₂)).mp hh₂v
      obtain ⟨b₁, rfl⟩ := hv₁_surj c₁
      have hv₂_diff : v₂ (b₂ - g₁ b₁) = 0 := by rw [map_sub, ← h3, hc₁, sub_self]
      obtain ⟨a₂, ha₂⟩ := (hcol₂_ex (b₂ - g₁ b₁)).mp hv₂_diff
      refine ⟨a₂, hu₃_inj ?_⟩
      rw [← h2, ha₂, map_sub, hb₂, hg_ex.apply_apply_eq_zero, sub_zero]
  · -- Direction 3: top + middle ⇒ bottom.
    refine ⟨?_, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro c₁ hc₁
      have hh₁c : h₁ c₁ = 0 := LinearMap.mem_ker.mp hc₁
      obtain ⟨b₁, rfl⟩ := hv₁_surj c₁
      have hv₂g : v₂ (g₁ b₁) = 0 := by rw [← h3, hh₁c]
      obtain ⟨a₂, ha₂⟩ := (hcol₂_ex (g₁ b₁)).mp hv₂g
      have hf₂a : f₂ a₂ = 0 := hu₃_inj (by
        rw [← h2, ha₂, hg_ex.apply_apply_eq_zero, map_zero])
      obtain ⟨a₁, rfl⟩ := (hf_ex a₂).mp hf₂a
      have hb₁ : b₁ = u₁ a₁ := hg₁_inj (by rw [h1, ha₂])
      rw [hb₁, hcol₁_ex.apply_apply_eq_zero]
      exact Submodule.zero_mem _
    · rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro c₂ hc₂
        have hh₂c : h₂ c₂ = 0 := LinearMap.mem_ker.mp hc₂
        obtain ⟨b₂, rfl⟩ := hv₂_surj c₂
        have hv₃g : v₃ (g₂ b₂) = 0 := by rw [← h4, hh₂c]
        obtain ⟨a₃, ha₃⟩ := (hcol₃_ex (g₂ b₂)).mp hv₃g
        obtain ⟨a₂, rfl⟩ := hf₂_surj a₃
        have hg₂_diff : g₂ (b₂ - u₂ a₂) = 0 := by rw [map_sub, h2, ha₃, sub_self]
        obtain ⟨b₁, hb₁⟩ := (hg_ex (b₂ - u₂ a₂)).mp hg₂_diff
        refine ⟨v₁ b₁, ?_⟩
        rw [h3, hb₁, map_sub, hcol₂_ex.apply_apply_eq_zero, sub_zero]
      · rintro _ ⟨c₁, rfl⟩
        obtain ⟨b₁, rfl⟩ := hv₁_surj c₁
        exact LinearMap.mem_ker.mpr (by rw [h3, h4, hg_ex.apply_apply_eq_zero, map_zero])
    · intro c₃
      obtain ⟨b₃, rfl⟩ := hv₃_surj c₃
      obtain ⟨b₂, rfl⟩ := hg₂_surj b₃
      exact ⟨v₂ b₂, h4 b₂⟩

/-- Induced map on kernels in the Snake Lemma diagram. -/
@[expose] def snakeKerMap {R : Type u} {A₁ A₂ B₁ B₂ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R A₁] [Module R A₂] [Module R B₁] [Module R B₂]
    (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂) (α : A₁ →ₗ[R] A₂) (β : B₁ →ₗ[R] B₂)
    (hcomm : f₂.comp α = β.comp f₁) : LinearMap.ker f₁ →ₗ[R] LinearMap.ker f₂ where
  toFun x := ⟨α x.val, by
    change (f₂.comp α) x.val = 0
    rw [hcomm, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add α x.val y.val)
  map_smul' r x := Subtype.ext (map_smul α r x.val)

/-- Induced map on cokernels in the Snake Lemma diagram. -/
@[expose] def snakeCokerMap {R : Type u} {A₁ A₂ B₁ B₂ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R A₁] [Module R A₂] [Module R B₁] [Module R B₂]
    (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂) (α : A₁ →ₗ[R] A₂) (β : B₁ →ₗ[R] B₂)
    (hcomm : f₂.comp α = β.comp f₁) :
    (B₁ ⧸ LinearMap.range f₁) →ₗ[R] (B₂ ⧸ LinearMap.range f₂) :=
  Submodule.mapQ (LinearMap.range f₁) (LinearMap.range f₂) β (by
    rintro _ ⟨a₁, rfl⟩
    exact ⟨α a₁, by change (f₂.comp α) a₁ = (β.comp f₁) a₁; rw [hcomm]⟩)

section SnakePrivate

private theorem snake_lift_exists {R : Type u} {A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
    [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] B₃}
    {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    (hsurj₁ : Function.Surjective p₁) (hex₂ : Function.Exact i₂ p₂)
    (hc₂ : f₃.comp p₁ = p₂.comp f₂) (c₁ : LinearMap.ker f₃) :
    ∃ (a₂ : A₂) (b₁ : B₁), p₁ a₂ = c₁.val ∧ i₂ b₁ = f₂ a₂ := by
  obtain ⟨a₂, ha₂⟩ := hsurj₁ c₁.val
  have hp₂ : p₂ (f₂ a₂) = 0 := by
    have h := LinearMap.congr_fun hc₂ a₂
    simp only [LinearMap.comp_apply, ha₂, LinearMap.mem_ker.mp c₁.property] at h
    exact h.symm
  obtain ⟨b₁, hb₁⟩ := (hex₂ (f₂ a₂)).mp hp₂
  exact ⟨a₂, b₁, ha₂, hb₁⟩

private theorem snake_mkQ_well_defined {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    {i₁ : A₁ →ₗ[R] A₂} {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂}
    {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    (hex₁ : Function.Exact i₁ p₁) (hinj₂ : Function.Injective i₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁)
    {c₁ : LinearMap.ker f₃} {a₂ a₂' : A₂} {b₁ b₁' : B₁}
    (ha₂ : p₁ a₂ = c₁.val) (hb₁ : i₂ b₁ = f₂ a₂)
    (ha₂' : p₁ a₂' = c₁.val) (hb₁' : i₂ b₁' = f₂ a₂') :
    Submodule.mkQ (LinearMap.range f₁) b₁ = Submodule.mkQ (LinearMap.range f₁) b₁' := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hp_diff : p₁ (a₂ - a₂') = 0 := by rw [map_sub, ha₂, ha₂', sub_self]
  obtain ⟨a₁, ha₁⟩ := (hex₁ (a₂ - a₂')).mp hp_diff
  refine ⟨a₁, hinj₂ ?_⟩
  have h := LinearMap.congr_fun hc₁ a₁
  simp only [LinearMap.comp_apply, ha₁, map_sub, ← hb₁, ← hb₁'] at h
  exact h.symm.trans (map_sub i₂ b₁ b₁').symm

end SnakePrivate

/-- Connecting homomorphism `δ : ker f₃ →ₗ[R] coker f₁` of the Snake Lemma. -/
noncomputable def snakeDelta {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    {i₁ : A₁ →ₗ[R] A₂} {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] B₃}
    {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    (hex₁ : Function.Exact i₁ p₁) (hsurj₁ : Function.Surjective p₁)
    (hinj₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ p₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂) :
    LinearMap.ker f₃ →ₗ[R] (B₁ ⧸ LinearMap.range f₁) where
  toFun c₁ := Submodule.mkQ (LinearMap.range f₁)
    (Classical.choose (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ c₁)))
  map_add' x y := by
    have hx := Classical.choose_spec (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ x))
    have hy := Classical.choose_spec (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ y))
    have hxy := Classical.choose_spec
      (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ (x + y)))
    rw [← map_add]
    exact snake_mkQ_well_defined (f₃ := f₃) (c₁ := x + y) hex₁ hinj₂ hc₁ hxy.left hxy.right
      (by rw [map_add]; exact congrArg₂ (· + ·) hx.left hy.left)
      (by rw [map_add, map_add]; exact congrArg₂ (· + ·) hx.right hy.right)
  map_smul' r x := by
    have hx := Classical.choose_spec (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ x))
    have hrx := Classical.choose_spec
      (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ (r • x)))
    rw [RingHom.id_apply, ← map_smul]
    exact snake_mkQ_well_defined (f₃ := f₃) (c₁ := r • x) hex₁ hinj₂ hc₁ hrx.left hrx.right
      (by rw [map_smul]; exact congrArg (r • ·) hx.left)
      (by rw [map_smul, map_smul]; exact congrArg (r • ·) hx.right)

/-- Explicit diagram-chase formula characterizing `snakeDelta` on any lift `(a₂, b₁)`. -/
theorem snakeDelta_eq_mkQ {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    {i₁ : A₁ →ₗ[R] A₂} {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] B₃}
    {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    (hex₁ : Function.Exact i₁ p₁) (hsurj₁ : Function.Surjective p₁)
    (hinj₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ p₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂)
    (c₁ : LinearMap.ker f₃) (a₂ : A₂) (b₁ : B₁)
    (ha₂ : p₁ a₂ = c₁.val) (hb₁ : i₂ b₁ = f₂ a₂) :
    snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ = Submodule.mkQ (LinearMap.range f₁) b₁ := by
  have h := Classical.choose_spec (Classical.choose_spec (snake_lift_exists hsurj₁ hex₂ hc₂ c₁))
  exact snake_mkQ_well_defined (f₃ := f₃) (c₁ := c₁) hex₁ hinj₂ hc₁ h.left h.right ha₂ hb₁

/-- **Snake Lemma (full 6-term exactness, arbitrary `[Ring R]`):** exactness at `ker f₂`,
`ker f₃`, `coker f₁`, and `coker f₂`, plus preservation of left injectivity and right
surjectivity. -/
theorem snake_lemma_exact {R : Type u} {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Ring R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    {i₁ : A₁ →ₗ[R] A₂} {p₁ : A₂ →ₗ[R] A₃} {i₂ : B₁ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] B₃}
    {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    (hex₁ : Function.Exact i₁ p₁) (hsurj₁ : Function.Surjective p₁)
    (hinj₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ p₂)
    (hc₁ : f₂.comp i₁ = i₂.comp f₁) (hc₂ : f₃.comp p₁ = p₂.comp f₂) :
    let δ := snakeDelta hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂
    Function.Exact (snakeKerMap f₁ f₂ i₁ i₂ hc₁) (snakeKerMap f₂ f₃ p₁ p₂ hc₂) ∧
    Function.Exact (snakeKerMap f₂ f₃ p₁ p₂ hc₂) δ ∧
    Function.Exact δ (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) ∧
    Function.Exact (snakeCokerMap f₁ f₂ i₁ i₂ hc₁) (snakeCokerMap f₂ f₃ p₁ p₂ hc₂) ∧
    (Function.Injective i₁ → Function.Injective (snakeKerMap f₁ f₂ i₁ i₂ hc₁)) ∧
    (Function.Surjective p₂ → Function.Surjective (snakeCokerMap f₂ f₃ p₁ p₂ hc₂)) := by
  intro δ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Exactness at `ker f₂`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro x₂ hx₂
      have hp : p₁ x₂.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx₂)
      obtain ⟨a₁, ha₁⟩ := (hex₁ x₂.val).mp hp
      have hf₁a : f₁ a₁ = 0 := hinj₂ (by
        have h := LinearMap.congr_fun hc₁ a₁
        simp only [LinearMap.comp_apply, ha₁, LinearMap.mem_ker.mp x₂.property] at h
        rw [← h, map_zero])
      exact ⟨⟨a₁, LinearMap.mem_ker.mpr hf₁a⟩, Subtype.ext ha₁⟩
    · rintro _ ⟨x₁, rfl⟩
      rw [LinearMap.mem_ker]
      exact Subtype.ext (hex₁.apply_apply_eq_zero x₁.val)
  · -- Exactness at `ker f₃`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro c₁ hc₁_ker
      obtain ⟨a₂, b₁, ha₂, hb₁⟩ := snake_lift_exists hsurj₁ hex₂ hc₂ c₁
      have hδ : δ c₁ = Submodule.mkQ (LinearMap.range f₁) b₁ :=
        snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ a₂ b₁ ha₂ hb₁
      have h0 : Submodule.Quotient.mk (p := LinearMap.range f₁) b₁ = 0 :=
        hδ.symm.trans (LinearMap.mem_ker.mp hc₁_ker)
      obtain ⟨a₁, ha₁⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
      have hf₂_sub : f₂ (a₂ - i₁ a₁) = 0 := by
        have h := LinearMap.congr_fun hc₁ a₁
        simp only [LinearMap.comp_apply, ha₁] at h
        rw [map_sub, h, hb₁, sub_self]
      refine ⟨⟨a₂ - i₁ a₁, LinearMap.mem_ker.mpr hf₂_sub⟩, Subtype.ext ?_⟩
      change p₁ (a₂ - i₁ a₁) = c₁.val
      rw [map_sub, ha₂, hex₁.apply_apply_eq_zero, sub_zero]
    · rintro _ ⟨x₂, rfl⟩
      rw [LinearMap.mem_ker]
      have h := snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂
        (snakeKerMap f₂ f₃ p₁ p₂ hc₂ x₂) x₂.val 0 rfl
        (by rw [map_zero, LinearMap.mem_ker.mp x₂.property])
      rw [h, map_zero]
  · -- Exactness at `coker f₁`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro q hq
      obtain ⟨b₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h0 : Submodule.Quotient.mk (p := LinearMap.range f₂) (i₂ b₁) = 0 :=
        LinearMap.mem_ker.mp hq
      obtain ⟨a₂, ha₂⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
      have hf₃p : f₃ (p₁ a₂) = 0 := by
        have h := LinearMap.congr_fun hc₂ a₂
        simp only [LinearMap.comp_apply, ha₂, hex₂.apply_apply_eq_zero] at h
        exact h
      refine ⟨⟨p₁ a₂, LinearMap.mem_ker.mpr hf₃p⟩, ?_⟩
      exact snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ ⟨p₁ a₂, LinearMap.mem_ker.mpr hf₃p⟩
        a₂ b₁ rfl ha₂.symm
    · rintro _ ⟨c₁, rfl⟩
      rw [LinearMap.mem_ker]
      obtain ⟨a₂, b₁, ha₂, hb₁⟩ := snake_lift_exists hsurj₁ hex₂ hc₂ c₁
      rw [snakeDelta_eq_mkQ hex₁ hsurj₁ hinj₂ hex₂ hc₁ hc₂ c₁ a₂ b₁ ha₂ hb₁]
      change Submodule.Quotient.mk (p := LinearMap.range f₂) (i₂ b₁) = 0
      rw [hb₁, Submodule.Quotient.mk_eq_zero]
      exact ⟨a₂, rfl⟩
  · -- Exactness at `coker f₂`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro q₂ hq₂
      obtain ⟨b₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      have h0 : Submodule.Quotient.mk (p := LinearMap.range f₃) (p₂ b₂) = 0 :=
        LinearMap.mem_ker.mp hq₂
      obtain ⟨a₃, ha₃⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
      obtain ⟨a₂, rfl⟩ := hsurj₁ a₃
      have hp₂_sub : p₂ (b₂ - f₂ a₂) = 0 := by
        have h := LinearMap.congr_fun hc₂ a₂
        simp only [LinearMap.comp_apply] at h
        rw [map_sub, ← h, ha₃, sub_self]
      obtain ⟨b₁, hb₁⟩ := (hex₂ (b₂ - f₂ a₂)).mp hp₂_sub
      refine ⟨Submodule.mkQ (LinearMap.range f₁) b₁, ?_⟩
      change Submodule.Quotient.mk (p := LinearMap.range f₂) (i₂ b₁) =
        Submodule.Quotient.mk (p := LinearMap.range f₂) b₂
      rw [Submodule.Quotient.eq, hb₁, sub_sub_cancel_left]
      exact ⟨-a₂, by rw [map_neg]⟩
    · rintro _ ⟨q₁, rfl⟩
      obtain ⟨b₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      rw [LinearMap.mem_ker]
      change Submodule.mkQ (LinearMap.range f₃) (p₂ (i₂ b₁)) = 0
      rw [hex₂.apply_apply_eq_zero, map_zero]
  · -- Injectivity of `i₁` ⇒ injectivity of `snakeKerMap`:
    intro hi₁ x y hxy
    exact Subtype.ext (hi₁ (congrArg Subtype.val hxy))
  · -- Surjectivity of `p₂` ⇒ surjectivity of `snakeCokerMap`:
    intro hp₂ q₃
    obtain ⟨b₃, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
    obtain ⟨b₂, rfl⟩ := hp₂ b₃
    exact ⟨Submodule.mkQ (LinearMap.range f₂) b₂, rfl⟩

/-! ### 2. Chain complexes, homotopy, long exact homology, Euler–Poincaré, & Schanuel -/

/-- A nonnegatively graded chain complex of `R`-modules with differentials `diff n : C_{n+1} → C_n`
satisfying `diff n ∘ diff (n + 1) = 0`. -/
structure ModChainComplex (R : Type u) [Ring R] where
  /-- Degree-`n` module `C_n`. -/
  obj : ℕ → Type v
  /-- Additive group structure on each `C_n`. -/
  [instAddCommGroup : ∀ n : ℕ, AddCommGroup (obj n)]
  /-- `R`-module structure on each `C_n`. -/
  [instModule : ∀ n : ℕ, Module R (obj n)]
  /-- Degree-`n` differential `d_n : C_{n+1} →ₗ[R] C_n`. -/
  diff : ∀ n : ℕ, obj (n + 1) →ₗ[R] obj n
  /-- Chain complex boundary condition `d_n ∘ d_{n+1} = 0`. -/
  diff_comp_diff : ∀ n : ℕ, (diff n).comp (diff (n + 1)) = 0

attribute [instance] ModChainComplex.instAddCommGroup ModChainComplex.instModule

/-- Cycle submodule `Z_n(C) ≤ C.obj n` (`Z_0 = ⊤`, `Z_{n+1} = ker (C.diff n)`). -/
@[expose] def cyclesSubmod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R) :
    ∀ n : ℕ, Submodule R (C.obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.diff n)

/-- Boundary submodule `B_n(C) = range (C.diff n) ≤ C.obj n`. -/
@[expose] def boundariesSubmod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R)
    (n : ℕ) : Submodule R (C.obj n) :=
  LinearMap.range (C.diff n)

/-- Degree-`n` homology `R`-module `H_n(C) = Z_n(C) ⧸ B_n(C)`. -/
@[expose] def homologyMod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R) (n : ℕ) :
    Type v :=
  cyclesSubmod C n ⧸ (boundariesSubmod C n).comap (cyclesSubmod C n).subtype

instance instAddCommGroupHomologyMod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R)
    (n : ℕ) : AddCommGroup (homologyMod C n) :=
  Submodule.Quotient.addCommGroup _

instance instModuleHomologyMod {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R) (n : ℕ) :
    Module R (homologyMod C n) :=
  Submodule.Quotient.module _

/-- A chain map `φ : A → B` commuting with all differentials. -/
@[ext]
structure ChainComplexHom {R : Type u} [Ring R]
    (A B : ModChainComplex.{u, v} R) where
  /-- Degree-`n` component map `f n : A.obj n →ₗ[R] B.obj n`. -/
  f : ∀ n : ℕ, A.obj n →ₗ[R] B.obj n
  /-- Naturality square `d_n^B ∘ f_{n+1} = f_n ∘ d_n^A`. -/
  comm : ∀ n : ℕ, (B.diff n).comp (f (n + 1)) = (f n).comp (A.diff n)

section ChainComplexPrivate

private theorem boundaries_le_cycles {R : Type u} [Ring R] (C : ModChainComplex.{u, v} R)
    (n : ℕ) : boundariesSubmod C n ≤ cyclesSubmod C n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (C.diff_comp_diff m) x)

private def cyclesMap {R : Type u} [Ring R] {A B : ModChainComplex.{u, v} R}
    (φ : ChainComplexHom A B) (n : ℕ) : cyclesSubmod A n →ₗ[R] cyclesSubmod B n where
  toFun z := ⟨φ.f n z.val, by
    cases n with
    | zero => trivial
    | succ m =>
      change ((B.diff m).comp (φ.f (m + 1))) z.val = 0
      rw [φ.comm m, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (φ.f n) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (φ.f n) r x.val)

end ChainComplexPrivate

/-- Induced `R`-linear map `H_n(φ) : H_n(A) →ₗ[R] H_n(B)` on homology. -/
def homologyMap {R : Type u} [Ring R] {A B : ModChainComplex.{u, v} R}
    (φ : ChainComplexHom A B) (n : ℕ) : homologyMod A n →ₗ[R] homologyMod B n :=
  Submodule.mapQ
    ((boundariesSubmod A n).comap (cyclesSubmod A n).subtype)
    ((boundariesSubmod B n).comap (cyclesSubmod B n).subtype)
    (cyclesMap φ n)
    (by
      intro z hz
      rw [Submodule.mem_comap] at hz ⊢
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hz
      refine ⟨φ.f (n + 1) x, ?_⟩
      change ((B.diff n).comp (φ.f (n + 1))) x = φ.f n z.val
      rw [φ.comm n, LinearMap.comp_apply, hx]
      rfl)

/-- Chain homotopy between two chain maps `φ, ψ : A → B`. -/
@[expose] def IsChainHomotopic {R : Type u} [Ring R] {A B : ModChainComplex.{u, v} R}
    (φ ψ : ChainComplexHom A B) : Prop :=
  ∃ s : ∀ n : ℕ, A.obj n →ₗ[R] B.obj (n + 1),
    φ.f 0 - ψ.f 0 = (B.diff 0).comp (s 0) ∧
    ∀ n : ℕ, φ.f (n + 1) - ψ.f (n + 1) =
      (B.diff (n + 1)).comp (s (n + 1)) + (s n).comp (A.diff n)

/-- Explicit action, functoriality (`id` and composition), and chain-homotopy invariance of
`homologyMap`. -/
theorem homologyMap_functorial_and_homotopic {R : Type u} [Ring R]
    {A B C : ModChainComplex.{u, v} R} (φ ψ : ChainComplexHom A B) (θ : ChainComplexHom B C) :
    (∀ (n : ℕ) (z : cyclesSubmod A n),
      homologyMap φ n (Submodule.mkQ _ z) =
        Submodule.mkQ _ (⟨φ.f n z.val, by
          cases n with
          | zero => trivial
          | succ m =>
            change ((B.diff m).comp (φ.f (m + 1))) z.val = 0
            rw [φ.comm m, LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero]⟩ :
          cyclesSubmod B n)) ∧
    (∀ n : ℕ, homologyMap (⟨fun _ => LinearMap.id, fun _ => rfl⟩ : ChainComplexHom A A) n =
      (LinearMap.id : homologyMod A n →ₗ[R] homologyMod A n)) ∧
    (∀ n : ℕ,
      homologyMap ⟨fun k => (θ.f k).comp (φ.f k), fun k => by
        rw [← LinearMap.comp_assoc, θ.comm k, LinearMap.comp_assoc, φ.comm k,
          ← LinearMap.comp_assoc]⟩ n =
        (homologyMap θ n).comp (homologyMap φ n)) ∧
    (IsChainHomotopic φ ψ → ∀ n : ℕ, homologyMap φ n = homologyMap ψ n) := by
  refine ⟨fun n z => rfl, fun n => ?_, fun n => ?_, fun ⟨s, hs0, hs⟩ n => ?_⟩
  · ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  · ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  · ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (cyclesMap φ n z) = Submodule.Quotient.mk (cyclesMap ψ n z)
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    cases n with
    | zero =>
      refine ⟨s 0 z.val, ?_⟩
      have h := LinearMap.congr_fun hs0 z.val
      exact h.symm
    | succ m =>
      refine ⟨s (m + 1) z.val, ?_⟩
      have h := LinearMap.congr_fun (hs m) z.val
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.mem_ker.mp z.property, map_zero, add_zero] at h
      exact h.symm

section ConnectingHomPrivate

private theorem exists_diff_of_homologyMap_eq_zero {R : Type u} [Ring R]
    {A B : ModChainComplex.{u, v} R} (φ : ChainComplexHom A B) (n : ℕ)
    (a : cyclesSubmod A n)
    (h0 : homologyMap φ n (Submodule.mkQ _ a) = 0) :
    ∃ b : B.obj (n + 1), B.diff n b = φ.f n a.val := by
  have hmk : cyclesMap φ n a ∈ (boundariesSubmod B n).comap (cyclesSubmod B n).subtype :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  exact LinearMap.mem_range.mp (Submodule.mem_comap.mp hmk)

private theorem connecting_lift_exists {R : Type u} [Ring R] {A B C : ModChainComplex.{u, v} R}
    {ι : ChainComplexHom A B} {π : ChainComplexHom B C}
    (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n)) (n : ℕ) (c : cyclesSubmod C (n + 1)) :
    ∃ (b : B.obj (n + 1)) (a : cyclesSubmod A n),
      π.f (n + 1) b = c.val ∧ ι.f n a.val = B.diff n b := by
  obtain ⟨b, hb⟩ := (hses (n + 1)).right.right c.val
  have hπd : π.f n (B.diff n b) = 0 := by
    have h := LinearMap.congr_fun (π.comm n) b
    simp only [LinearMap.comp_apply, hb, LinearMap.mem_ker.mp c.property] at h
    exact h.symm
  obtain ⟨a₀, ha₀⟩ := ((hses n).right.left (B.diff n b)).mp hπd
  have ha_cyc : a₀ ∈ cyclesSubmod A n := by
    cases n with
    | zero => trivial
    | succ m =>
      rw [cyclesSubmod, LinearMap.mem_ker]
      apply (hses m).left
      have h := LinearMap.congr_fun (ι.comm m) a₀
      simp only [LinearMap.comp_apply, ha₀] at h
      rw [← h, show B.diff m (B.diff (m + 1) b) = ((B.diff m).comp (B.diff (m + 1))) b from rfl,
        B.diff_comp_diff m, LinearMap.zero_apply, map_zero]
  exact ⟨b, ⟨a₀, ha_cyc⟩, hb, ha₀⟩

private theorem connecting_mk_well_defined {R : Type u} [Ring R]
    {A B C : ModChainComplex.{u, v} R} {ι : ChainComplexHom A B} {π : ChainComplexHom B C}
    (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n)) (n : ℕ)
    {c c' : cyclesSubmod C (n + 1)}
    (hc : Submodule.mkQ ((boundariesSubmod C (n + 1)).comap (cyclesSubmod C (n + 1)).subtype) c =
      Submodule.mkQ _ c')
    {b b' : B.obj (n + 1)} {a a' : cyclesSubmod A n}
    (hb : π.f (n + 1) b = c.val) (ha : ι.f n a.val = B.diff n b)
    (hb' : π.f (n + 1) b' = c'.val) (ha' : ι.f n a'.val = B.diff n b') :
    Submodule.mkQ ((boundariesSubmod A n).comap (cyclesSubmod A n).subtype) a =
      Submodule.mkQ _ a' := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at hc ⊢
  obtain ⟨c₂, hc₂⟩ := LinearMap.mem_range.mp hc
  obtain ⟨b₂, hb₂⟩ := (hses (n + 2)).right.right c₂
  have hπ_diff : π.f (n + 1) (b - b' - B.diff (n + 1) b₂) = 0 := by
    have h := LinearMap.congr_fun (π.comm (n + 1)) b₂
    simp only [LinearMap.comp_apply, hb₂] at h
    rw [map_sub, map_sub, hb, hb', ← h, hc₂]
    exact sub_self (c.val - c'.val)
  obtain ⟨a₁, ha₁⟩ := ((hses (n + 1)).right.left (b - b' - B.diff (n + 1) b₂)).mp hπ_diff
  refine ⟨a₁, (hses n).left ?_⟩
  have h := LinearMap.congr_fun (ι.comm n) a₁
  simp only [LinearMap.comp_apply, ha₁] at h
  rw [← h, map_sub, map_sub,
    show B.diff n (B.diff (n + 1) b₂) = ((B.diff n).comp (B.diff (n + 1))) b₂ from rfl,
    B.diff_comp_diff n, LinearMap.zero_apply, sub_zero, ← ha, ← ha', ← map_sub]
  rfl

end ConnectingHomPrivate

/-- Connecting homomorphism `δ_n : H_{n+1}(C) →ₗ[R] H_n(A)` of a short exact sequence of chain
complexes `0 → A → B → C → 0`. -/
noncomputable def connectingHom {R : Type u} [Ring R] {A B C : ModChainComplex.{u, v} R}
    {ι : ChainComplexHom A B} {π : ChainComplexHom B C}
    (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n)) (n : ℕ) :
    homologyMod C (n + 1) →ₗ[R] homologyMod A n :=
  Submodule.liftQ ((boundariesSubmod C (n + 1)).comap (cyclesSubmod C (n + 1)).subtype)
    { toFun := fun c => Submodule.mkQ _
        (Classical.choose (Classical.choose_spec (connecting_lift_exists hses n c)))
      map_add' := fun x y => by
        let bx := Classical.choose (connecting_lift_exists hses n x)
        let ax := Classical.choose (Classical.choose_spec (connecting_lift_exists hses n x))
        have hx := Classical.choose_spec (Classical.choose_spec (connecting_lift_exists hses n x))
        let by_ := Classical.choose (connecting_lift_exists hses n y)
        let ay := Classical.choose (Classical.choose_spec (connecting_lift_exists hses n y))
        have hy := Classical.choose_spec (Classical.choose_spec (connecting_lift_exists hses n y))
        have hxy := Classical.choose_spec
          (Classical.choose_spec (connecting_lift_exists hses n (x + y)))
        refine (connecting_mk_well_defined hses n rfl hxy.left hxy.right
          (b' := bx + by_) (a' := ax + ay)
          (by rw [map_add]; exact congrArg₂ (· + ·) hx.left hy.left)
          (by
            change ι.f n (ax.val + ay.val) = B.diff n (bx + by_)
            rw [map_add, map_add]
            exact congrArg₂ (· + ·) hx.right hy.right)).trans ?_
        exact map_add (Submodule.mkQ _) ax ay
      map_smul' := fun r x => by
        let bx := Classical.choose (connecting_lift_exists hses n x)
        let ax := Classical.choose (Classical.choose_spec (connecting_lift_exists hses n x))
        have hx := Classical.choose_spec (Classical.choose_spec (connecting_lift_exists hses n x))
        have hrx := Classical.choose_spec
          (Classical.choose_spec (connecting_lift_exists hses n (r • x)))
        refine (connecting_mk_well_defined hses n rfl hrx.left hrx.right
          (b' := r • bx) (a' := r • ax)
          (by rw [map_smul]; exact congrArg (r • ·) hx.left)
          (by
            change ι.f n (r • ax.val) = B.diff n (r • bx)
            rw [map_smul, map_smul]
            exact congrArg (r • ·) hx.right)).trans ?_
        exact map_smul (Submodule.mkQ _) r ax }
    (by
      intro c hc
      have h0 := Classical.choose_spec (Classical.choose_spec (connecting_lift_exists hses n c))
      have hmk0 : Submodule.mkQ
          ((boundariesSubmod C (n + 1)).comap (cyclesSubmod C (n + 1)).subtype) c =
          Submodule.mkQ _ (0 : cyclesSubmod C (n + 1)) := by
        rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hc
      have hres := connecting_mk_well_defined hses n hmk0 h0.left h0.right
        (b' := 0) (a' := 0) (by rw [map_zero]; rfl) (by
          change ι.f n 0 = B.diff n 0; rw [map_zero, map_zero])
      rw [map_zero] at hres
      exact LinearMap.mem_ker.mpr hres)

/-- Explicit lift formula for `connectingHom`. -/
theorem connectingHom_mk_eq {R : Type u} [Ring R] {A B C : ModChainComplex.{u, v} R}
    {ι : ChainComplexHom A B} {π : ChainComplexHom B C}
    (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n)) (n : ℕ)
    (c : cyclesSubmod C (n + 1)) (b : B.obj (n + 1)) (a : cyclesSubmod A n)
    (hb : π.f (n + 1) b = c.val) (ha : ι.f n a.val = B.diff n b) :
    connectingHom hses n (Submodule.mkQ _ c) = Submodule.mkQ _ a := by
  have h := Classical.choose_spec (Classical.choose_spec (connecting_lift_exists hses n c))
  exact connecting_mk_well_defined hses n rfl h.left h.right hb ha

/-- **Long Exact Sequence in Homology (arbitrary `[Ring R]`):** exactness at `H_n(B)`,
`H_{n+1}(C)`, and `H_n(A)`, together with surjectivity of `H_0(π)`. -/
theorem long_exact_homology_sequence {R : Type u} [Ring R] {A B C : ModChainComplex.{u, v} R}
    {ι : ChainComplexHom A B} {π : ChainComplexHom B C}
    (hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n)) :
    (∀ n : ℕ, Function.Exact (homologyMap ι n) (homologyMap π n)) ∧
    (∀ n : ℕ, Function.Exact (homologyMap π (n + 1)) (connectingHom hses n)) ∧
    (∀ n : ℕ, Function.Exact (connectingHom hses n) (homologyMap ι n)) ∧
    Function.Surjective (homologyMap π 0) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · -- Exactness at `H_n(B)`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro q hq
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨c₁, hc₁⟩ := exists_diff_of_homologyMap_eq_zero π n b (LinearMap.mem_ker.mp hq)
      obtain ⟨b₁, hb₁⟩ := (hses (n + 1)).right.right c₁
      have hπ_sub : π.f n (b.val - B.diff n b₁) = 0 := by
        have h := LinearMap.congr_fun (π.comm n) b₁
        simp only [LinearMap.comp_apply, hb₁] at h
        rw [map_sub, ← h, hc₁]
        exact sub_self (π.f n b.val)
      obtain ⟨a₀, ha₀⟩ := ((hses n).right.left (b.val - B.diff n b₁)).mp hπ_sub
      have ha_cyc : a₀ ∈ cyclesSubmod A n := by
        cases n with
        | zero => trivial
        | succ m =>
          rw [cyclesSubmod, LinearMap.mem_ker]
          apply (hses m).left
          have h := LinearMap.congr_fun (ι.comm m) a₀
          simp only [LinearMap.comp_apply, ha₀, map_sub, LinearMap.mem_ker.mp b.property] at h
          have hdd : B.diff m (B.diff (m + 1) b₁) = 0 :=
            LinearMap.congr_fun (B.diff_comp_diff m) b₁
          rw [← h, hdd, sub_self, map_zero]
      refine ⟨Submodule.mkQ _ ⟨a₀, ha_cyc⟩, ?_⟩
      change Submodule.Quotient.mk (cyclesMap ι n ⟨a₀, ha_cyc⟩) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      refine ⟨-b₁, ?_⟩
      change B.diff n (-b₁) = ι.f n a₀ - b.val
      rw [map_neg, ha₀, sub_sub_cancel_left]
    · rintro _ ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (cyclesMap π n (cyclesMap ι n a)) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨0, (map_zero _).trans ((hses n).right.left.apply_apply_eq_zero a.val).symm⟩
  · -- Exactness at `H_{n+1}(C)`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro q hq
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, a, hb, ha⟩ := connecting_lift_exists hses n c
      have h0 : Submodule.Quotient.mk (p := (boundariesSubmod A n).comap (cyclesSubmod A n).subtype)
          a = 0 :=
        (connectingHom_mk_eq hses n c b a hb ha).symm.trans (LinearMap.mem_ker.mp hq)
      obtain ⟨a₁, ha₁⟩ := LinearMap.mem_range.mp
        (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
      have ha₁' : A.diff n a₁ = a.val := ha₁
      have hb_cyc : b - ι.f (n + 1) a₁ ∈ cyclesSubmod B (n + 1) := by
        rw [cyclesSubmod, LinearMap.mem_ker, map_sub]
        have h := LinearMap.congr_fun (ι.comm n) a₁
        simp only [LinearMap.comp_apply, ha₁'] at h
        rw [h, ha, sub_self]
      refine ⟨Submodule.mkQ _ ⟨b - ι.f (n + 1) a₁, hb_cyc⟩, ?_⟩
      change Submodule.mkQ _ (cyclesMap π (n + 1) ⟨b - ι.f (n + 1) a₁, hb_cyc⟩) = Submodule.mkQ _ c
      congr 1
      apply Subtype.ext
      change π.f (n + 1) (b - ι.f (n + 1) a₁) = c.val
      rw [map_sub, hb, (hses (n + 1)).right.left.apply_apply_eq_zero, sub_zero]
    · rintro _ ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker]
      have h := connectingHom_mk_eq hses n (cyclesMap π (n + 1) b) b.val 0 rfl
        (by
          change ι.f n 0 = B.diff n b.val
          rw [map_zero, LinearMap.mem_ker.mp b.property])
      change connectingHom hses n (Submodule.mkQ _ (cyclesMap π (n + 1) b)) = 0
      rw [h, map_zero]
      rfl
  · -- Exactness at `H_n(A)`:
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro q hq
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, hb'⟩ := exists_diff_of_homologyMap_eq_zero ι n a (LinearMap.mem_ker.mp hq)
      have hc_cyc : π.f (n + 1) b ∈ cyclesSubmod C (n + 1) := by
        rw [cyclesSubmod, LinearMap.mem_ker]
        have h := LinearMap.congr_fun (π.comm n) b
        simp only [LinearMap.comp_apply, hb'] at h
        rw [h, (hses n).right.left.apply_apply_eq_zero]
      refine ⟨Submodule.mkQ _ ⟨π.f (n + 1) b, hc_cyc⟩, ?_⟩
      exact connectingHom_mk_eq hses n ⟨π.f (n + 1) b, hc_cyc⟩ b a rfl hb'.symm
    · rintro _ ⟨q, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, a, hb, ha⟩ := connecting_lift_exists hses n c
      rw [LinearMap.mem_ker]
      change homologyMap ι n (connectingHom hses n (Submodule.mkQ _ c)) = 0
      rw [connectingHom_mk_eq hses n c b a hb ha]
      change Submodule.Quotient.mk (cyclesMap ι n a) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨b, ha.symm⟩
  · -- Surjectivity of `H_0(π)`:
    intro q
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, hb⟩ := (hses 0).right.right c.val
    refine ⟨Submodule.mkQ _ ⟨b, trivial⟩, ?_⟩
    change Submodule.mkQ _ (cyclesMap π 0 ⟨b, trivial⟩) = Submodule.mkQ _ c
    congr 1
    exact Subtype.ext hb

/-- **Euler–Poincaré Characteristic Conservation:** rank-nullity telescoping along any finite
prefix `0 .. N` of a chain complex of finite-dimensional `K`-vector spaces, with exact truncation
term `(-1) ^ N * finrank (range (C.diff N))`. -/
theorem euler_poincare_characteristic {K : Type u} [Field K] (C : ModChainComplex.{u, v} K)
    [∀ k : ℕ, FiniteDimensional K (C.obj k)] (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) +
        (-1 : ℤ) ^ N * (Module.finrank K (LinearMap.range (C.diff N)) : ℤ) ∧
    (C.diff N = 0 →
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) := by
  have hstep : ∀ k : ℕ,
      (Module.finrank K (cyclesSubmod C k) : ℤ) =
        (Module.finrank K (homologyMod C k) : ℤ) +
          (Module.finrank K (LinearMap.range (C.diff k)) : ℤ) := fun k => by
    have hq := Submodule.finrank_quotient_add_finrank
      ((boundariesSubmod C k).comap (cyclesSubmod C k).subtype)
    have hle := boundaries_le_cycles C k
    have hiso : ((boundariesSubmod C k).comap (cyclesSubmod C k).subtype) ≃ₗ[K]
        boundariesSubmod C k :=
      Submodule.comapSubtypeEquivOfLe hle
    have hdim := LinearEquiv.finrank_eq hiso
    change Module.finrank K (homologyMod C k) +
        Module.finrank K ((boundariesSubmod C k).comap (cyclesSubmod C k).subtype) =
      Module.finrank K (cyclesSubmod C k) at hq
    rw [hdim] at hq
    exact_mod_cast hq.symm
  have hmain : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank K (C.obj k) : ℤ)) =
        (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank K (homologyMod C k) : ℤ)) +
          (-1 : ℤ) ^ M * (Module.finrank K (LinearMap.range (C.diff M)) : ℤ) := by
    intro M
    induction M with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
      have h0 := hstep 0
      have htop : Module.finrank K (cyclesSubmod C 0) = Module.finrank K (C.obj 0) :=
        finrank_top K (C.obj 0)
      rw [htop] at h0
      exact h0
    | succ m ih =>
      rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), ih]
      have hrn := LinearMap.finrank_range_add_finrank_ker (C.diff m)
      have hobj : (Module.finrank K (C.obj (m + 1)) : ℤ) =
          (Module.finrank K (LinearMap.range (C.diff m)) : ℤ) +
            (Module.finrank K (cyclesSubmod C (m + 1)) : ℤ) := by
        exact_mod_cast hrn.symm
      rw [hobj, hstep (m + 1), pow_succ]
      ring
  refine ⟨hmain N, fun h0 => ?_⟩
  rw [hmain N, h0, LinearMap.range_zero, finrank_bot]
  simp

/-- **Schanuel's Lemma (S. H. Schanuel 1958, arbitrary `[Ring R]`):** if `p₁ : P₁ → M` and
`p₂ : P₂ → M` are surjective maps from projective `R`-modules, then
`P₁ × ker p₂ ≃ₗ[R] P₂ × ker p₁`. -/
theorem schanuel_lemma {R : Type u} {P₁ P₂ M : Type v} [Ring R]
    [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
    [Module R P₁] [Module R P₂] [Module R M]
    [Module.Projective R P₁] [Module.Projective R P₂]
    {p₁ : P₁ →ₗ[R] M} {p₂ : P₂ →ₗ[R] M}
    (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂) :
    Nonempty ((P₁ × LinearMap.ker p₂) ≃ₗ[R] (P₂ × LinearMap.ker p₁)) := by
  have hsplit : ∀ {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      [Module.Projective R A] (q₁ : A →ₗ[R] M) (q₂ : B →ₗ[R] M),
      Function.Surjective q₂ →
      Nonempty (LinearMap.ker (q₁.comp (LinearMap.fst R A B) - q₂.comp (LinearMap.snd R A B)) ≃ₗ[R]
        (LinearMap.ker q₂ × A)) := by
    intro A B _ _ _ _ _ q₁ q₂ hq₂
    let Q := LinearMap.ker (q₁.comp (LinearMap.fst R A B) - q₂.comp (LinearMap.snd R A B))
    let π : Q →ₗ[R] A := (LinearMap.fst R A B).comp Q.subtype
    let ι : LinearMap.ker q₂ →ₗ[R] Q :=
      { toFun := fun x => ⟨(0, x.val), LinearMap.mem_ker.mpr (by
          simp [LinearMap.mem_ker.mp x.property])⟩
        map_add' := fun _ _ => Subtype.ext (Prod.ext (by simp) rfl)
        map_smul' := fun _ _ => Subtype.ext (Prod.ext (by simp) rfl) }
    have hι_inj : Function.Injective ι :=
      fun _ _ h => Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)
    have hex : Function.Exact ι π := by
      rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro ⟨⟨a, b⟩, hq⟩ hker
        have ha : a = 0 := LinearMap.mem_ker.mp hker
        have hmem : q₁ a - q₂ b = 0 := LinearMap.mem_ker.mp hq
        have hb : q₂ b = 0 := by simpa [ha] using hmem
        exact ⟨⟨b, LinearMap.mem_ker.mpr hb⟩, Subtype.ext (Prod.ext ha.symm rfl)⟩
      · rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.mpr rfl
    have hπ_surj : Function.Surjective π := fun a => by
      obtain ⟨b, hb⟩ := hq₂ (q₁ a)
      exact ⟨⟨(a, b), LinearMap.mem_ker.mpr (by simp [hb])⟩, rfl⟩
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π
      (LinearMap.range_eq_top.mpr hπ_surj)
    exact ⟨(hex.splitSurjectiveEquiv hι_inj ⟨s, hs⟩).val⟩
  obtain ⟨e₁⟩ := hsplit p₁ p₂ hp₂
  obtain ⟨e₂⟩ := hsplit p₂ p₁ hp₁
  let swapKer {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (q₁ : A →ₗ[R] M) (q₂ : B →ₗ[R] M)
      (x : LinearMap.ker (q₁.comp (LinearMap.fst R A B) - q₂.comp (LinearMap.snd R A B))) :
      LinearMap.ker (q₂.comp (LinearMap.fst R B A) - q₁.comp (LinearMap.snd R B A)) :=
    ⟨(x.val.snd, x.val.fst), LinearMap.mem_ker.mpr
      (sub_eq_zero.mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)).symm)⟩
  let eSwap :
      LinearMap.ker (p₁.comp (LinearMap.fst R P₁ P₂) - p₂.comp (LinearMap.snd R P₁ P₂)) ≃ₗ[R]
      LinearMap.ker (p₂.comp (LinearMap.fst R P₂ P₁) - p₁.comp (LinearMap.snd R P₂ P₁)) :=
    { toFun := swapKer p₁ p₂
      invFun := swapKer p₂ p₁
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  exact ⟨(LinearEquiv.prodComm R P₁ (LinearMap.ker p₂)).trans
    (e₁.symm.trans (eSwap.trans (e₂.trans (LinearEquiv.prodComm R (LinearMap.ker p₁) P₂))))⟩

/-- A `k`-step projective syzygy chain `0 → syzygy → P_{k-1} → ⋯ → P_0 → M → 0` over `[Ring R]`. -/
structure FiniteProjSyzygyChain (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] (k : ℕ) where
  /-- Projective modules `P_i` for `0 ≤ i < k`. -/
  proj : Fin k → Type v
  /-- Additive group structure on each `P_i`. -/
  [instAddCommGroupProj : ∀ i : Fin k, AddCommGroup (proj i)]
  /-- `R`-module structure on each `P_i`. -/
  [instModuleProj : ∀ i : Fin k, Module R (proj i)]
  /-- Projectivity of each `P_i`. -/
  [instProjective : ∀ i : Fin k, Module.Projective R (proj i)]
  /-- The `k`-th syzygy module `Ω^k(M)`. -/
  syzygy : Type v
  /-- Additive group structure on `syzygy`. -/
  [instAddCommGroupSyz : AddCommGroup syzygy]
  /-- `R`-module structure on `syzygy`. -/
  [instModuleSyz : Module R syzygy]
  /-- Augmentation surjection `P_0 →ₗ[R] M` when `k > 0`. -/
  aug : (hk : 0 < k) → proj ⟨0, hk⟩ →ₗ[R] M
  /-- Internal differentials `P_{j+1} →ₗ[R] P_j` for `j + 1 < k`. -/
  diff : ∀ (j : ℕ) (hj : j + 1 < k), proj ⟨j + 1, hj⟩ →ₗ[R] proj ⟨j, Nat.lt_of_succ_lt hj⟩
  /-- Syzygy inclusion `syzygy →ₗ[R] P_{k-1}` when `i.val + 1 = k`. -/
  inc : ∀ i : Fin k, i.val + 1 = k → syzygy →ₗ[R] proj i
  /-- Identification `syzygy ≃ₗ[R] M` when `k = 0`. -/
  zeroEquiv : k = 0 → syzygy ≃ₗ[R] M
  /-- Surjectivity of `aug` when `k > 0`. -/
  aug_surjective : ∀ hk : 0 < k, Function.Surjective (aug hk)
  /-- Exactness at `P_0` when `k > 1`. -/
  exact_zero : ∀ hk : 1 < k, Function.Exact (diff 0 hk) (aug (Nat.lt_trans Nat.zero_lt_one hk))
  /-- Exactness at `P_{j+1}` when `j + 2 < k`. -/
  exact_mid : ∀ (j : ℕ) (hj : j + 2 < k),
    Function.Exact (diff (j + 1) hj) (diff j (Nat.lt_of_succ_lt hj))
  /-- Exactness of `syzygy → P_0 → M` when `k = 1`. -/
  exact_inc_one : ∀ (hk₀ : 0 < k) (hk : 1 = k),
    Function.Exact (inc ⟨0, hk₀⟩ hk) (aug hk₀)
  /-- Exactness of `syzygy → P_{k-1} → P_{k-2}` when `k ≥ 2`. -/
  exact_inc_succ : ∀ (j : ℕ) (hj : j + 1 < k) (hk : j + 2 = k),
    Function.Exact (inc ⟨j + 1, hj⟩ hk) (diff j hj)
  /-- Injectivity of `inc`. -/
  inc_injective : ∀ (i : Fin k) (hi : i.val + 1 = k), Function.Injective (inc i hi)

attribute [instance] FiniteProjSyzygyChain.instAddCommGroupProj
  FiniteProjSyzygyChain.instModuleProj FiniteProjSyzygyChain.instProjective
  FiniteProjSyzygyChain.instAddCommGroupSyz FiniteProjSyzygyChain.instModuleSyz

section LongSchanuelPrivate

/-- Peel index `0` out of a dependent product `∀ i : {i : Fin (m + 1) // P i}, F i` when `0`
satisfies `P 0`. -/
private noncomputable def piSplitZeroPos {R : Type u} [Ring R] {m : ℕ}
    (P : Fin (m + 1) → Prop) (h0 : P 0)
    (F : Fin (m + 1) → Type v) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    (∀ i : {i : Fin (m + 1) // P i}, F i.val) ≃ₗ[R]
      (F 0 × ∀ j : {j : Fin m // P j.succ}, F j.val.succ) where
  toFun f := (f ⟨0, h0⟩, fun j => f ⟨j.val.succ, j.property⟩)
  invFun p i :=
    Fin.cases (motive := fun k => P k → F k) (fun _ => p.fst)
      (fun j hj => p.snd ⟨j, hj⟩) i.val i.property
  left_inv f := funext fun ⟨i, hi⟩ => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv p := Prod.ext rfl (funext fun ⟨j, hj⟩ => rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindex a dependent product `∀ i : {i : Fin (m + 1) // P i}, F i` when `0` does NOT satisfy
`P 0`. -/
private noncomputable def piSplitZeroNeg {R : Type u} [Ring R] {m : ℕ}
    (P : Fin (m + 1) → Prop) (h0 : ¬ P 0)
    (F : Fin (m + 1) → Type v) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    (∀ i : {i : Fin (m + 1) // P i}, F i.val) ≃ₗ[R]
      (∀ j : {j : Fin m // P j.succ}, F j.val.succ) where
  toFun f j := f ⟨j.val.succ, j.property⟩
  invFun g i :=
    Fin.cases (motive := fun k => P k → F k) (fun h => absurd h h0)
      (fun j hj => g ⟨j, hj⟩) i.val i.property
  left_inv f := funext fun ⟨i, hi⟩ => by
    cases i using Fin.cases with
    | zero => exact absurd hi h0
    | succ j => rfl
  right_inv g := funext fun ⟨j, hj⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev peelProj {R : Type u} [Ring R] {M Q : Type v}
    [AddCommGroup M] [Module R M] {m : ℕ}
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) (i : Fin (m + 1)) : Type v :=
  match i with
  | ⟨0, _⟩ => Q × C.proj ⟨1, by omega⟩
  | ⟨j + 1, hj⟩ => C.proj ⟨j + 2, by omega⟩

private instance peelAddCommGroup {R : Type u} [Ring R] {M Q : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup Q] {m : ℕ}
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) (i : Fin (m + 1)) :
    AddCommGroup (peelProj (Q := Q) C i) :=
  match i with
  | ⟨0, _⟩ => Prod.instAddCommGroup
  | ⟨j + 1, hj⟩ => C.instAddCommGroupProj ⟨j + 2, by omega⟩

private instance peelModule {R : Type u} [Ring R] {M Q : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] {m : ℕ}
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) (i : Fin (m + 1)) :
    @Module R (peelProj (Q := Q) C i) _ (peelAddCommGroup C i).toAddCommMonoid :=
  match i with
  | ⟨0, _⟩ => Prod.instModule
  | ⟨j + 1, hj⟩ => C.instModuleProj ⟨j + 2, by omega⟩

private instance peelProjective {R : Type u} [Ring R] {M Q : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] [Module.Projective R Q] {m : ℕ}
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) (i : Fin (m + 1)) :
    Module.Projective R (peelProj (Q := Q) C i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨j + 1, hj⟩ => C.instProjective ⟨j + 2, by omega⟩

/-- Construct the length-`(m + 1)` peeled chain from a length-`(m + 2)` chain `C` by replacing
`proj 0 → M` with `Q × proj 1 → Q × ker aug`, transported along `e : Q × ker aug ≃ₗ[R] N`. -/
private noncomputable def peelChain {R : Type u} [Ring R] {M N Q : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q] {m : ℕ}
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2))
    (e : (Q × LinearMap.ker (C.aug (Nat.succ_pos _))) ≃ₗ[R] N) :
    FiniteProjSyzygyChain.{u, v} R N (m + 1) :=
  let h12 : 1 < m + 2 := Nat.succ_lt_succ (Nat.succ_pos m)
  let mkZeroMap {A : Type v} [AddCommGroup A] [Module R A]
      (g : A →ₗ[R] C.proj ⟨1, h12⟩) : A →ₗ[R] (Q × C.proj ⟨1, h12⟩) :=
    (LinearMap.inr R Q (C.proj ⟨1, h12⟩)).comp g
  let f₀ : (Q × C.proj ⟨1, h12⟩) →ₗ[R] (Q × LinearMap.ker (C.aug (Nat.succ_pos _))) :=
    { toFun := fun p => (p.fst, ⟨C.diff 0 h12 p.snd,
        LinearMap.mem_ker.mpr ((C.exact_zero h12).apply_apply_eq_zero p.snd)⟩)
      map_add' := fun _ _ => Prod.ext rfl (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Prod.ext rfl (Subtype.ext (map_smul _ _ _)) }
  let augMap : (Q × C.proj ⟨1, h12⟩) →ₗ[R] N := e.toLinearMap.comp f₀
  let exactHead {A : Type v} [AddCommGroup A] [Module R A]
      (g : A →ₗ[R] C.proj ⟨1, h12⟩) (hg : Function.Exact g (C.diff 0 h12)) :
      Function.Exact (mkZeroMap g) augMap := fun ⟨_, x₁⟩ =>
    ⟨fun hker =>
      let he0 := e.injective (hker.trans (map_zero e).symm)
      let ⟨x₂, hx₂⟩ := (hg x₁).mp (congrArg (fun p => p.snd.val) he0)
      ⟨x₂, Prod.ext (congrArg Prod.fst he0).symm hx₂⟩,
     fun ⟨x, hx⟩ =>
      (congrArg augMap hx.symm).trans
        ((congrArg e (Prod.ext (rfl : (0 : Q) = 0)
          (Subtype.ext (hg.apply_apply_eq_zero x) :
            (⟨C.diff 0 h12 (g x), _⟩ : LinearMap.ker (C.aug (Nat.succ_pos _))) = 0))).trans
          (map_zero e))⟩
  let exactStep {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      {g : A →ₗ[R] B} {h : B →ₗ[R] C.proj ⟨1, h12⟩} (hgh : Function.Exact g h) :
      Function.Exact g (mkZeroMap h) := fun x =>
    ⟨fun hx => (hgh x).mp (congrArg Prod.snd hx), fun hx => Prod.ext rfl ((hgh x).mpr hx)⟩
  { proj := peelProj (Q := Q) C
    instAddCommGroupProj := peelAddCommGroup C
    instModuleProj := peelModule C
    instProjective := peelProjective C
    syzygy := C.syzygy
    aug := fun _ => augMap
    diff := fun
      | 0, hj => mkZeroMap (C.diff 1 (Nat.succ_lt_succ hj))
      | j' + 1, hj => C.diff (j' + 2) (Nat.succ_lt_succ hj)
    inc := fun
      | ⟨0, _⟩, hi => mkZeroMap (C.inc ⟨1, h12⟩ (congrArg Nat.succ hi))
      | ⟨i' + 1, hi'⟩, hi => C.inc ⟨i' + 2, Nat.succ_lt_succ hi'⟩ (congrArg Nat.succ hi)
    zeroEquiv := fun h => absurd h (Nat.succ_ne_zero m)
    aug_surjective := fun _ y =>
      let ⟨⟨q, k⟩, hqk⟩ := e.surjective y
      let ⟨x₁, hx₁⟩ := (C.exact_zero h12 k.val).mp (LinearMap.mem_ker.mp k.property)
      ⟨(q, x₁), (show e (q, ⟨C.diff 0 h12 x₁, _⟩) = e (q, k) from
        congrArg e (Prod.ext rfl (Subtype.ext hx₁))).trans hqk⟩
    exact_zero := fun hk =>
      exactHead (C.diff 1 (Nat.succ_lt_succ hk)) (C.exact_mid 0 (Nat.succ_lt_succ hk))
    exact_mid := fun
      | 0, hj => exactStep (C.exact_mid 1 (Nat.succ_lt_succ hj))
      | j' + 1, hj => C.exact_mid (j' + 2) (Nat.succ_lt_succ hj)
    exact_inc_one := fun _ hk =>
      exactHead (C.inc ⟨1, h12⟩ (congrArg Nat.succ hk))
        (C.exact_inc_succ 0 h12 (congrArg Nat.succ hk))
    exact_inc_succ := fun
      | 0, hj, hk =>
        exactStep (C.exact_inc_succ 1 (Nat.succ_lt_succ hj) (congrArg Nat.succ hk))
      | j' + 1, hj, hk =>
        C.exact_inc_succ (j' + 2) (Nat.succ_lt_succ hj) (congrArg Nat.succ hk)
    inc_injective := fun
      | ⟨0, _⟩, hi => fun _ _ hxy =>
        C.inc_injective ⟨1, h12⟩ (congrArg Nat.succ hi) (congrArg Prod.snd hxy)
      | ⟨i' + 1, hi'⟩, hi =>
        C.inc_injective ⟨i' + 2, Nat.succ_lt_succ hi'⟩ (congrArg Nat.succ hi) }

private noncomputable def syzygyEquivKerAug {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (C : FiniteProjSyzygyChain.{u, v} R M 1) :
    C.syzygy ≃ₗ[R] LinearMap.ker (C.aug Nat.zero_lt_one) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x => ⟨C.inc ⟨0, Nat.zero_lt_one⟩ rfl x,
        LinearMap.mem_ker.mpr ((C.exact_inc_one Nat.zero_lt_one rfl).apply_apply_eq_zero x)⟩
       map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
       map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) } :
      C.syzygy →ₗ[R] LinearMap.ker (C.aug Nat.zero_lt_one))
    ⟨fun _ _ h => C.inc_injective ⟨0, Nat.zero_lt_one⟩ rfl (congrArg Subtype.val h),
     fun ⟨y, hy⟩ =>
       let ⟨x, hx⟩ := (C.exact_inc_one Nat.zero_lt_one rfl y).mp (LinearMap.mem_ker.mp hy)
       ⟨x, Subtype.ext hx⟩⟩

private theorem long_schanuel_equiv_aux {R : Type u} [Ring R] :
    ∀ (k : ℕ) {M : Type v} [AddCommGroup M] [Module R M]
      (C₁ C₂ : FiniteProjSyzygyChain.{u, v} R M k),
      Nonempty ((C₁.syzygy ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)) ≃ₗ[R]
        (C₂.syzygy ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val)))
  | 0, M, _, _, C₁, C₂ => by
    have : IsEmpty {i : Fin 0 // (0 - 1 - i.val) % 2 = 0} := ⟨fun i => Fin.elim0 i.val⟩
    have : IsEmpty {i : Fin 0 // (0 - 1 - i.val) % 2 = 1} := ⟨fun i => Fin.elim0 i.val⟩
    let mkEmpty (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M 0) :=
      (LinearEquiv.prodAssoc R D₁.syzygy
          (∀ i : {i : Fin 0 // (0 - 1 - i.val) % 2 = 0}, D₂.proj i.val)
          (∀ i : {i : Fin 0 // (0 - 1 - i.val) % 2 = 1}, D₁.proj i.val)).symm.trans
        (((LinearEquiv.prodUnique (R := R) (M := D₁.syzygy)).prodCongr
            (LinearEquiv.refl R _)).trans (LinearEquiv.prodUnique (R := R) (M := D₁.syzygy)))
    exact ⟨(mkEmpty C₁ C₂).trans ((C₁.zeroEquiv rfl).trans
      ((C₂.zeroEquiv rfl).symm.trans (mkEmpty C₂ C₁).symm))⟩
  | 1, M, _, _, C₁, C₂ => by
    let i0 : {i : Fin 1 // (1 - 1 - i.val) % 2 = 0} := ⟨⟨0, by decide⟩, by decide⟩
    let _ : Unique {i : Fin 1 // (1 - 1 - i.val) % 2 = 0} :=
      ⟨⟨i0⟩, fun ⟨i, _⟩ =>
        Subtype.ext (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)))⟩
    have : IsEmpty {i : Fin 1 // (1 - 1 - i.val) % 2 = 1} :=
      ⟨fun ⟨i, hi⟩ => by
        have := i.isLt
        omega⟩
    obtain ⟨eSch⟩ :=
      schanuel_lemma (C₁.aug_surjective Nat.zero_lt_one) (C₂.aug_surjective Nat.zero_lt_one)
    let mkOne (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M 1) :=
      (LinearEquiv.refl R D₁.syzygy).prodCongr
        ((LinearEquiv.prodUnique (R := R)
            (M := ∀ i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 0}, D₂.proj i.val)
            (M₂ := ∀ i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 1}, D₁.proj i.val)).trans
          (LinearEquiv.piUnique R
            (fun i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 0} => D₂.proj i.val)))
    exact ⟨(mkOne C₁ C₂).trans (((syzygyEquivKerAug C₁).prodCongr (LinearEquiv.refl R _)).trans
      ((LinearEquiv.prodComm R _ _).trans (eSch.symm.trans ((LinearEquiv.prodComm R _ _).trans
        (((syzygyEquivKerAug C₂).symm.prodCongr (LinearEquiv.refl R _)).trans
          (mkOne C₂ C₁).symm)))))⟩
  | m + 2, M, _, _, C₁, C₂ => by
    obtain ⟨e₀⟩ := schanuel_lemma (C₁.aug_surjective (Nat.succ_pos _))
      (C₂.aug_surjective (Nat.succ_pos _))
    let N := C₂.proj ⟨0, Nat.succ_pos _⟩ × LinearMap.ker (C₁.aug (Nat.succ_pos _))
    let C₁' : FiniteProjSyzygyChain.{u, v} R N (m + 1) := peelChain C₁ (LinearEquiv.refl R N)
    let C₂' : FiniteProjSyzygyChain.{u, v} R N (m + 1) := peelChain C₂ e₀
    obtain ⟨eIH⟩ := long_schanuel_equiv_aux (m + 1) C₁' C₂'
    have hpar_shift : ∀ (j : Fin (m + 1)) (b : ℕ),
        (m + 2 - 1 - j.succ.val) % 2 = b ↔ (m + 1 - 1 - j.val) % 2 = b := fun j _ =>
      (congrArg (· % 2 = _) (Nat.succ_sub_succ_eq_sub m j.val)).to_iff
    let hpeel (b b' : ℕ) (hb : m % 2 = b) (hb' : (m + 1) % 2 = b')
        (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
        ((∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = b}, D₂.proj i.val) ×
          (∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = b'}, D₁.proj i.val)) ≃ₗ[R]
        ((∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = b},
            peelProj (Q := D₁.proj ⟨0, Nat.succ_pos _⟩) D₂ i.val) ×
          (∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = b'},
            peelProj (Q := D₂.proj ⟨0, Nat.succ_pos _⟩) D₁ i.val)) :=
      let eA0 := piSplitZeroNeg (R := R) (fun i : Fin (m + 2) => (m + 2 - 1 - i.val) % 2 = b)
        (show (m + 2 - 1 - 0) % 2 ≠ b by omega) D₂.proj
      let eA1 := piSplitZeroPos (R := R) (fun i : Fin (m + 2) => (m + 2 - 1 - i.val) % 2 = b')
        (show (m + 2 - 1 - 0) % 2 = b' by omega) D₁.proj
      let eB0 := piSplitZeroPos (R := R)
        (fun j : Fin (m + 1) => (m + 2 - 1 - j.succ.val) % 2 = b)
        (show (m + 2 - 1 - 1) % 2 = b by omega) (fun j => D₂.proj j.succ)
      let eB1 := piSplitZeroNeg (R := R)
        (fun j : Fin (m + 1) => (m + 2 - 1 - j.succ.val) % 2 = b')
        (show (m + 2 - 1 - 1) % 2 ≠ b' by omega) (fun j => D₁.proj j.succ)
      let eC0 := piSplitZeroPos (R := R) (fun j : Fin (m + 1) => (m + 1 - 1 - j.val) % 2 = b)
        (show (m + 1 - 1 - 0) % 2 = b by omega) (peelProj (Q := D₁.proj ⟨0, Nat.succ_pos _⟩) D₂)
      let eC1 := piSplitZeroNeg (R := R) (fun j : Fin (m + 1) => (m + 1 - 1 - j.val) % 2 = b')
        (show (m + 1 - 1 - 0) % 2 ≠ b' by omega) (peelProj (Q := D₂.proj ⟨0, Nat.succ_pos _⟩) D₁)
      let eTail0 := LinearEquiv.piCongrLeft R
        (fun j : {j : Fin m // (m + 1 - 1 - j.succ.val) % 2 = b} =>
          peelProj (Q := D₁.proj ⟨0, Nat.succ_pos _⟩) D₂ j.val.succ)
        (Equiv.subtypeEquivRight fun j => hpar_shift j.succ b)
      let eTail1 := LinearEquiv.piCongrLeft R
        (fun j : {j : Fin m // (m + 1 - 1 - j.succ.val) % 2 = b'} =>
          peelProj (Q := D₂.proj ⟨0, Nat.succ_pos _⟩) D₁ j.val.succ)
        (Equiv.subtypeEquivRight fun j => hpar_shift j.succ b')
      let ePack : ((D₂.proj (Fin.succ 0) × _) × (D₁.proj 0 × _)) ≃ₗ[R]
          (((D₁.proj 0 × D₂.proj (Fin.succ 0)) × _) × _) :=
        { toFun := fun ⟨⟨d21, t0⟩, ⟨d10, t1⟩⟩ => (((d10, d21), eTail0 t0), eTail1 t1)
          invFun := fun ⟨⟨⟨d10, d21⟩, t0⟩, t1⟩ => ((d21, eTail0.symm t0), (d10, eTail1.symm t1))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp only [LinearEquiv.symm_apply_apply]
          right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp only [LinearEquiv.apply_symm_apply]
          map_add' := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
            simp only [Prod.mk_add_mk, ← map_add]
          map_smul' := fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
            simp only [Prod.smul_mk, RingHom.id_apply, ← map_smul] }
      ((eA0.trans eB0).prodCongr (eA1.trans ((LinearEquiv.refl R _).prodCongr eB1))).trans
        (ePack.trans (eC0.symm.prodCongr eC1.symm))
    let hstep (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
        ((∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = 0}, D₂.proj i.val) ×
          (∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = 1}, D₁.proj i.val)) ≃ₗ[R]
        ((∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = 0},
            peelProj (Q := D₁.proj ⟨0, Nat.succ_pos _⟩) D₂ i.val) ×
          (∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = 1},
            peelProj (Q := D₂.proj ⟨0, Nat.succ_pos _⟩) D₁ i.val)) :=
      if hm0 : m % 2 = 0 then hpeel 0 1 hm0 (by omega) D₁ D₂
      else (LinearEquiv.prodComm R _ _).trans
        ((hpeel 1 0 (by omega) (by omega) D₂ D₁).trans (LinearEquiv.prodComm R _ _))
    dsimp only [C₁', C₂', peelChain] at eIH
    exact ⟨((LinearEquiv.refl R C₁.syzygy).prodCongr (hstep C₁ C₂)).trans
      (eIH.trans ((LinearEquiv.refl R C₂.syzygy).prodCongr (hstep C₂ C₁)).symm)⟩

end LongSchanuelPrivate

/-- **Long Schanuel Lemma and Projective-Syzygy Invariance (arbitrary `[Ring R]`):** any two
`k`-step projective syzygy chains for `M` have stably isomorphic `k`-th syzygies (up to finite
alternating products of projective terms), so `C₁.syzygy` is projective iff `C₂.syzygy` is. -/
theorem long_schanuel_and_proj_invariance {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] {k : ℕ}
    (C₁ C₂ : FiniteProjSyzygyChain R M k) :
    Nonempty ((C₁.syzygy ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)) ≃ₗ[R]
      (C₂.syzygy ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val))) ∧
    (Module.Projective R C₁.syzygy ↔ Module.Projective R C₂.syzygy) := by
  obtain ⟨e⟩ := long_schanuel_equiv_aux k C₁ C₂
  let R₁ := (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
    (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)
  let R₂ := (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
    (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val)
  refine ⟨⟨e⟩, ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · have : Module.Projective R C₁.syzygy := h1
    have : Module.Projective R (C₂.syzygy × R₂) := Module.Projective.of_equiv e
    exact Module.Projective.of_split (LinearMap.inl R C₂.syzygy R₂)
      (LinearMap.fst R C₂.syzygy R₂) rfl
  · have : Module.Projective R C₂.syzygy := h2
    have : Module.Projective R (C₁.syzygy × R₁) := Module.Projective.of_equiv e.symm
    exact Module.Projective.of_split (LinearMap.inl R C₁.syzygy R₁)
      (LinearMap.fst R C₁.syzygy R₁) rfl

/-! ### 3. Koszul regular-sequence acyclicity and Hilbert's Syzygy Theorem (via Schreyer 1980) -/

/-- The `k`-element subsets of `Fin n`, indexing the degree-`k` basis of the Koszul complex. -/
abbrev KoszulSimplex (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = k}

/-- Exterior insertion sign `(-1) ^ #{j ∈ T | j < i}`. -/
@[expose] def koszulInsertSign {n : ℕ} (T : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1 : ℤ) ^ (T.filter fun j : Fin n => j < i).card

/-- Degree-`k` differential `d_k : K_{k+1}(x) →ₗ[R] K_k(x)` of the Koszul complex. -/
@[expose] def koszulDiff (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (KoszulSimplex n (k + 1) → R) →ₗ[R] (KoszulSimplex n k → R) where
  toFun f T := ∑ i : Fin n,
    if hi : i ∉ T.val then
      (koszulInsertSign T.val i : R) * x i *
        f ⟨insert i T.val, by rw [Finset.card_insert_of_notMem hi, T.property]⟩
    else 0
  map_add' f g := funext fun T => by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c f := funext fun T => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

section KoszulPrivate

private theorem koszulInsertSign_sq (R : Type u) [Ring R] {n : ℕ}
    (T : Finset (Fin n)) (i : Fin n) :
    (koszulInsertSign T i : R) * (koszulInsertSign T i : R) = 1 := by
  rw [koszulInsertSign, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow]

private theorem koszulInsertSign_swap_lt {n : ℕ} (T : Finset (Fin n)) {i j : Fin n}
    (hij : i < j) (hi : i ∉ T) :
    koszulInsertSign T i * koszulInsertSign (insert i T) j =
      -(koszulInsertSign T j * koszulInsertSign (insert j T) i) := by
  have h1 : (insert i T).filter (fun t : Fin n => t < j) =
      insert i (T.filter (fun t : Fin n => t < j)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨ht, hlt⟩ => ht.imp id (fun h => ⟨h, hlt⟩),
      fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hij⟩) (fun ⟨ht, hlt⟩ => ⟨Or.inr ht, hlt⟩)⟩
  have h1_not : i ∉ T.filter (fun t : Fin n => t < j) := fun h => hi (Finset.mem_filter.mp h).left
  have h2 : (insert j T).filter (fun t : Fin n => t < i) =
      T.filter (fun t : Fin n => t < i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨ht, hlt⟩ =>
      ⟨ht.resolve_left (fun he => lt_irrefl i (lt_trans hij (he ▸ hlt))), hlt⟩,
      fun ⟨ht, hlt⟩ => ⟨Or.inr ht, hlt⟩⟩
  simp only [koszulInsertSign, h1, Finset.card_insert_of_notMem h1_not, h2, pow_succ]
  ring

private theorem koszulInsertSign_swap (R : Type u) [Ring R] {n : ℕ} (T : Finset (Fin n))
    {i j : Fin n} (hne : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    (koszulInsertSign T i : R) * (koszulInsertSign (insert i T) j : R) +
      (koszulInsertSign T j : R) * (koszulInsertSign (insert j T) i : R) = 0 := by
  have hZ : koszulInsertSign T i * koszulInsertSign (insert i T) j +
      koszulInsertSign T j * koszulInsertSign (insert j T) i = 0 := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · rw [koszulInsertSign_swap_lt T hij hi, neg_add_cancel]
    · rw [koszulInsertSign_swap_lt T hji hj, add_neg_cancel]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast (R := R)) hZ

private theorem sum_antisym_fin {R : Type u} [AddCommGroup R] {n : ℕ}
    (F : Fin n → Fin n → R) (hdiag : ∀ i, F i i = 0)
    (hanti : ∀ i j, i ≠ j → F i j + F j i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, F i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.snd < p.fst
  let Seq : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst = p.snd
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = Slt ∪ (Sgt ∪ Seq) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Slt, Sgt,
      Seq]
    rcases lt_trichotomy p.fst p.snd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint Slt (Sgt ∪ Seq) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Slt, Sgt, Seq] at hp1 hp2
    rcases hp2 with hgt | heq
    · exact lt_asymm hp1 hgt
    · exact (ne_of_lt hp1) heq
  have hd2 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt, Seq] at hp1 hp2
    exact (ne_of_gt hp1) hp2
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
  have hseq : ∑ p ∈ Seq, F p.fst p.snd = 0 := Finset.sum_eq_zero fun p hp => by
    have heq : p.fst = p.snd := (Finset.mem_filter.mp hp).right
    rw [heq, hdiag]
  have hsgt : ∑ p ∈ Sgt, F p.fst p.snd = ∑ p ∈ Slt, F p.snd p.fst := by
    refine Finset.sum_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.snd, q.fst), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hq ⊢
      exact hq
  rw [hseq, add_zero, hsgt, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hlt : p.fst < p.snd := (Finset.mem_filter.mp hp).right
  exact hanti p.fst p.snd (ne_of_lt hlt)

end KoszulPrivate

/-- `d_k ∘ d_{k+1} = 0` for the Koszul differential over every commutative ring `R`. -/
theorem koszulDiff_comp_koszulDiff (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (koszulDiff R x k).comp (koszulDiff R x (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  funext T
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.zero_apply]
  have hexp : ∀ i : Fin n,
      (if hi : i ∉ T.val then
          (koszulInsertSign T.val i : R) * x i *
            ∑ j : Fin n,
              if hj : j ∉ insert i T.val then
                (koszulInsertSign (insert i T.val) j : R) * x j *
                  f ⟨insert j (insert i T.val), by
                    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi,
                      T.property]⟩
              else 0
        else 0) =
      ∑ j : Fin n,
        if h : i ∉ T.val ∧ j ∉ insert i T.val then
          (koszulInsertSign T.val i : R) * (koszulInsertSign (insert i T.val) j : R) *
            (x i * x j) *
            f ⟨insert j (insert i T.val), by
              rw [Finset.card_insert_of_notMem h.right, Finset.card_insert_of_notMem h.left,
                T.property]⟩
        else 0 := fun i => by
    by_cases hi : i ∉ T.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ insert i T.val
      · simp only [hj, not_false_eq_true, ↓reduceDIte]; ring
      · simp only [hj, ↓reduceDIte, mul_zero]
    · simp only [hi, ↓reduceDIte, false_and, Finset.sum_const_zero]
  simp_rw [hexp]
  refine sum_antisym_fin _ (fun i => ?_) (fun i j hne => ?_)
  · simp only [Finset.mem_insert_self, not_true_eq_false, and_false, ↓reduceDIte]
  · by_cases hi : i ∉ T.val
    · by_cases hj : j ∉ T.val
      · have hj' : j ∉ insert i T.val := by simp [Finset.mem_insert, Ne.symm hne, hj]
        have hi' : i ∉ insert j T.val := by simp [Finset.mem_insert, hne, hi]
        simp only [hi, hj, hj', hi', not_false_eq_true, and_self, ↓reduceDIte]
        have hset : (⟨insert j (insert i T.val), by
              rw [Finset.card_insert_of_notMem hj', Finset.card_insert_of_notMem hi, T.property]⟩ :
            KoszulSimplex n (k + 2)) =
            ⟨insert i (insert j T.val), by
              rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj, T.property]⟩ :=
          Subtype.ext (Finset.insert_comm j i T.val)
        rw [hset]
        have hsign := koszulInsertSign_swap R T.val hne hi hj
        calc (koszulInsertSign T.val i : R) * (koszulInsertSign (insert i T.val) j : R) *
              (x i * x j) * f _ +
            (koszulInsertSign T.val j : R) * (koszulInsertSign (insert j T.val) i : R) *
              (x j * x i) * f _
            = ((koszulInsertSign T.val i : R) * (koszulInsertSign (insert i T.val) j : R) +
                (koszulInsertSign T.val j : R) * (koszulInsertSign (insert j T.val) i : R)) *
                (x i * x j * f _) := by ring
          _ = 0 := by rw [hsign, zero_mul]
      · have hj' : ¬ (j ∉ insert i T.val) := fun h => hj (fun ht => h (Finset.mem_insert_of_mem ht))
        simp only [hj, hj', and_false, false_and, ↓reduceDIte, add_zero]
    · have hi' : ¬ (i ∉ insert j T.val) := fun h => hi (fun ht => h (Finset.mem_insert_of_mem ht))
      simp only [hi, hi', false_and, and_false, ↓reduceDIte, add_zero]

/-- The Koszul chain complex `K_•(x)` of a tuple `x : Fin n → R` over `[CommRing R]`. -/
@[expose] def koszulComplex (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) :
    ModChainComplex.{u, u} R where
  obj k := KoszulSimplex n k → R
  diff k := koszulDiff R x k
  diff_comp_diff k := koszulDiff_comp_koszulDiff R x k

section KoszulHomologyPrivate

private theorem ideal_ofList_take_ofFn {R : Type u} [CommRing R] {n : ℕ} (x : Fin n → R)
    (i : Fin n) :
    Ideal.ofList ((List.ofFn x).take i.val) • (⊤ : Submodule R R) =
      Ideal.span (x '' {j : Fin n | j < i}) := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.getElem_ofFn]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkn : k < n := by
      have hlen : (List.ofFn x).length = n := List.length_ofFn
      omega
    have hki : k < i.val := by omega
    exact ⟨⟨k, hkn⟩, hki, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    exact ⟨j.val, by omega, rfl⟩

private theorem isWeaklyRegular_ofFn_iff {R : Type u} [CommRing R] {n : ℕ} (x : Fin n → R) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x) ↔
      ∀ (i : Fin n) (r : R),
        r * x i ∈ Ideal.span (x '' {j : Fin n | j < i}) →
          r ∈ Ideal.span (x '' {j : Fin n | j < i}) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_fin]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  constructor
  · intro h i r hr
    have hi := h ⟨i.val, hlen.symm ▸ i.isLt⟩
    have hsmul := ideal_ofList_take_ofFn x i
    have hget : (List.ofFn x)[(⟨i.val, hlen.symm ▸ i.isLt⟩ : Fin (List.ofFn x).length)] = x i := by
      simp [List.getElem_ofFn]
    rw [hsmul, hget] at hi
    have hq : (x i) • (Submodule.Quotient.mk r : R ⧸ Ideal.span (x '' {j : Fin n | j < i})) =
        (x i) • (0 : R ⧸ Ideal.span (x '' {j : Fin n | j < i})) := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm,
        Submodule.Quotient.mk_eq_zero]
      exact hr
    exact (Submodule.Quotient.mk_eq_zero _).mp (hi hq)
  · intro h ⟨i, hi⟩
    have hin : i < n := hlen ▸ hi
    have hsmul := ideal_ofList_take_ofFn x ⟨i, hin⟩
    have hget : (List.ofFn x)[(⟨i, hi⟩ : Fin (List.ofFn x).length)] = x ⟨i, hin⟩ := by
      simp [List.getElem_ofFn]
    rw [hsmul, hget]
    intro a b hab
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    dsimp only at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      smul_eq_mul, smul_eq_mul, ← mul_sub, mul_comm] at hab
    exact h ⟨i, hin⟩ (a - b) hab

private def koszulEmptySimplex (n : ℕ) : KoszulSimplex n 0 := ⟨∅, Finset.card_empty⟩

private theorem koszulSimplex_zero_eq {n : ℕ} (S : KoszulSimplex n 0) :
    S = koszulEmptySimplex n :=
  Subtype.ext (Finset.card_eq_zero.mp S.property)

private noncomputable def koszulH0Equiv (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) :
    homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x)) := by
  let ev : cyclesSubmod (koszulComplex R x) 0 →ₗ[R] R :=
    { toFun := fun z => z.val (koszulEmptySimplex n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_bij : Function.Bijective ev := by
    refine ⟨fun x y h => Subtype.ext (funext fun S => ?_), fun r => ⟨⟨fun _ => r, trivial⟩, rfl⟩⟩
    rw [koszulSimplex_zero_eq S]
    exact h
  let eCyc : cyclesSubmod (koszulComplex R x) 0 ≃ₗ[R] R := LinearEquiv.ofBijective ev hev_bij
  have hbd : ((boundariesSubmod (koszulComplex R x) 0).comap
      (cyclesSubmod (koszulComplex R x) 0).subtype).map eCyc.toLinearMap =
      Ideal.span (Set.range x) := by
    apply le_antisymm
    · rintro r ⟨z, hz, rfl⟩
      obtain ⟨g, hg⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
      have h0 : ev z = (koszulDiff R x 0 g) (koszulEmptySimplex n) := by
        have := congrFun hg (koszulEmptySimplex n)
        exact this.symm
      change ev z ∈ Ideal.span (Set.range x)
      rw [h0]
      dsimp only [koszulDiff, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun i _ => ?_
      simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
      have hxi : x i ∈ Ideal.span (Set.range x) := Ideal.subset_span ⟨i, rfl⟩
      rw [mul_assoc]
      exact (Ideal.span (Set.range x)).mul_mem_left _
        ((Ideal.span (Set.range x)).mul_mem_right _ hxi)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      let g : KoszulSimplex n 1 → R := fun S => if S.val = {i} then 1 else 0
      refine ⟨⟨koszulDiff R x 0 g, trivial⟩, Submodule.mem_comap.mpr ⟨g, rfl⟩, ?_⟩
      change (koszulDiff R x 0 g) (koszulEmptySimplex n) = x i
      dsimp only [koszulDiff, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · have hins : insert i (∅ : Finset (Fin n)) = {i} := rfl
        simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, g, hins, ↓reduceIte,
          koszulInsertSign, Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one,
          one_mul, mul_one]
      · intro j _ hji
        have hne : insert j (∅ : Finset (Fin n)) ≠ {i} := fun h =>
          hji (Finset.singleton_injective h)
        simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, g, hne, ↓reduceIte,
          mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  exact Submodule.Quotient.equiv _ _ eCyc hbd

/-- Contraction homotopy witnessing `x u • id ~ 0` on `koszulComplex R x`. -/
private def koszulContract (R : Type u) [CommRing R] {n : ℕ} (u : Fin n) (k : ℕ) :
    (KoszulSimplex n k → R) →ₗ[R] (KoszulSimplex n (k + 1) → R) where
  toFun f S :=
    if hu : u ∈ S.val then
      (koszulInsertSign (S.val.erase u) u : R) *
        f ⟨S.val.erase u, by
          have := Finset.card_erase_add_one hu
          have := S.property
          omega⟩
    else 0
  map_add' f g := funext fun S => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem koszulContract_zero (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (u : Fin n)
    (f : KoszulSimplex n 0 → R) (T : KoszulSimplex n 0) :
    x u * f T = ((koszulDiff R x 0).comp (koszulContract R u 0)) f T := by
  have hT : T = koszulEmptySimplex n := koszulSimplex_zero_eq T
  subst hT
  dsimp only [LinearMap.comp_apply, koszulDiff, koszulContract, LinearMap.coe_mk, AddHom.coe_mk,
    koszulEmptySimplex]
  rw [Finset.sum_eq_single u]
  · have hu_in : u ∈ insert u (∅ : Finset (Fin n)) := Finset.mem_insert_self u ∅
    have her : (insert u (∅ : Finset (Fin n))).erase u = ∅ :=
      Finset.erase_insert (Finset.notMem_empty u)
    simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, hu_in, her, koszulInsertSign,
      Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
  · intro i _ hiu
    have hnot : u ∉ insert i (∅ : Finset (Fin n)) := by simp [Ne.symm hiu]
    simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, hnot, mul_zero]
  · exact fun hu => absurd (Finset.mem_univ u) hu

private theorem koszulContract_succ (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (u : Fin n)
    (k : ℕ) (f : KoszulSimplex n (k + 1) → R) (T : KoszulSimplex n (k + 1)) :
    x u * f T =
      (koszulDiff R x (k + 1)) ((koszulContract R u (k + 1)) f) T +
        (koszulContract R u k) ((koszulDiff R x k) f) T := by
  dsimp only [koszulDiff, koszulContract, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : u ∈ T.val
  · -- Case `u ∈ T.val`: `s_k (d_k f)` supplies `x u * f T` and cancels `d_{k+1} (s_{k+1} f)`.
    have hu_er : u ∉ T.val.erase u := Finset.notMem_erase u T.val
    let swapS (i : Fin n) (hi : i ∉ T.val.erase u) : KoszulSimplex n (k + 1) :=
      ⟨insert i (T.val.erase u),
        (Finset.card_insert_of_notMem hi).trans ((Finset.card_erase_add_one hu).trans T.property)⟩
    simp only [hu, ↓reduceDIte, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (f := fun i => (koszulInsertSign (T.val.erase u) u : R) * _) _
        (Finset.mem_univ u)]
    simp only [hu, not_true_eq_false, ↓reduceDIte, zero_add, hu_er, not_false_eq_true]
    have hterm_u : (koszulInsertSign (T.val.erase u) u : R) *
        ((koszulInsertSign (T.val.erase u) u : R) * x u *
          f (swapS u hu_er)) = x u * f T := by
      have hT_eq : swapS u hu_er = T := Subtype.ext (Finset.insert_erase hu)
      rw [hT_eq, ← mul_assoc, ← mul_assoc, koszulInsertSign_sq R (T.val.erase u) u, one_mul]
    rw [hterm_u, add_comm (x u * f T), ← add_assoc, ← Finset.sum_add_distrib]
    have hcancel : (∑ i ∈ Finset.univ.erase u,
        ((if hi : i ∉ T.val then
            (koszulInsertSign T.val i : R) * x i *
              if hu' : u ∈ insert i T.val then
                (koszulInsertSign ((insert i T.val).erase u) u : R) *
                  f ⟨(insert i T.val).erase u,
                    (congrArg Finset.card
                      (Finset.erase_insert_of_ne fun (h : i = u) => hi (h ▸ hu))).trans
                      (swapS i fun h => hi (Finset.mem_of_mem_erase h)).property⟩
              else 0
          else 0) +
          (koszulInsertSign (T.val.erase u) u : R) *
            if hi : i ∉ T.val.erase u then
              (koszulInsertSign (T.val.erase u) i : R) * x i * f (swapS i hi)
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi_er => ?_
      have hiu : i ≠ u := (Finset.mem_erase.mp hi_er).left
      by_cases hi : i ∉ T.val
      · have hi' : i ∉ T.val.erase u := fun h => hi (Finset.mem_of_mem_erase h)
        have hu' : u ∈ insert i T.val := Finset.mem_insert_of_mem hu
        simp only [hi, hi', not_false_eq_true, hu', ↓reduceDIte]
        have her_eq : (insert i T.val).erase u = insert i (T.val.erase u) :=
          Finset.erase_insert_of_ne hiu
        have hsimp : (⟨(insert i T.val).erase u,
              (congrArg Finset.card her_eq).trans (swapS i hi').property⟩ :
            KoszulSimplex n (k + 1)) = swapS i hi' :=
          Subtype.ext her_eq
        rw [hsimp]
        have hsign : (koszulInsertSign T.val i : R) *
              (koszulInsertSign ((insert i T.val).erase u) u : R) +
            (koszulInsertSign (T.val.erase u) u : R) *
              (koszulInsertSign (T.val.erase u) i : R) = 0 := by
          have hsw := koszulInsertSign_swap R (T.val.erase u) (Ne.symm hiu) hu_er hi'
          rw [Finset.insert_erase hu, ← her_eq] at hsw
          set a := (koszulInsertSign (T.val.erase u) u : R)
          set d := (koszulInsertSign ((insert i T.val).erase u) u : R)
          have ha : a * a = 1 := koszulInsertSign_sq R (T.val.erase u) u
          have hd : d * d = 1 := koszulInsertSign_sq R ((insert i T.val).erase u) u
          calc _ = (a * a) * ((koszulInsertSign T.val i : R) * d) +
                (a * (koszulInsertSign (T.val.erase u) i : R)) * (d * d) := by
                  rw [ha, one_mul, hd, mul_one]
            _ = a * (a * (koszulInsertSign T.val i : R) +
                  (koszulInsertSign (T.val.erase u) i : R) * d) * d := by ring
            _ = 0 := by rw [hsw, mul_zero, zero_mul]
        calc _ = ((koszulInsertSign T.val i : R) *
                (koszulInsertSign ((insert i T.val).erase u) u : R) +
              (koszulInsertSign (T.val.erase u) u : R) *
                (koszulInsertSign (T.val.erase u) i : R)) * (x i * f (swapS i hi')) := by ring
          _ = 0 := by rw [hsign, zero_mul]
      · have hi' : ¬ (i ∉ T.val.erase u) := fun h =>
          hi (fun hmem => h (Finset.mem_erase.mpr ⟨hiu, hmem⟩))
        simp only [hi, hi', ↓reduceDIte, mul_zero, add_zero]
    rw [hcancel, zero_add]
  · -- Case `u ∉ T.val`: `s_k` is `0`, and `d_{k+1} (s_{k+1} f)` has only the `i = u` term.
    simp only [hu, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single u]
    · have hu' : u ∈ insert u T.val := Finset.mem_insert_self u T.val
      have her : (insert u T.val).erase u = T.val := Finset.erase_insert hu
      simp only [hu, not_false_eq_true, hu', ↓reduceDIte]
      have hT_eq : (⟨(insert u T.val).erase u, (congrArg Finset.card her).trans T.property⟩ :
          KoszulSimplex n (k + 1)) = T := Subtype.ext her
      rw [hT_eq, her]
      calc x u * f T = ((koszulInsertSign T.val u : R) * (koszulInsertSign T.val u : R)) *
            (x u * f T) := by rw [koszulInsertSign_sq R T.val u, one_mul]
        _ = (koszulInsertSign T.val u : R) * x u * ((koszulInsertSign T.val u : R) * f T) := by
            ring
    · intro i _ hiu
      by_cases hi : i ∉ T.val
      · have hnot : u ∉ insert i T.val := by simp [Finset.mem_insert, Ne.symm hiu, hu]
        simp only [hi, not_false_eq_true, hnot, ↓reduceDIte, mul_zero]
      · simp only [hi, ↓reduceDIte]
    · exact fun h => absurd (Finset.mem_univ u) h

private theorem koszulContract_homotopy (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R)
    (u : Fin n) :
    IsChainHomotopic
      (⟨fun _ => x u • LinearMap.id, fun _ => LinearMap.ext fun _ => by simp⟩ :
        ChainComplexHom (koszulComplex R x) (koszulComplex R x))
      ⟨fun _ => 0, fun _ => by simp⟩ := by
  refine ⟨fun k => koszulContract R u k, ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    funext T
    rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
    exact koszulContract_zero R x u f T
  · intro k
    apply LinearMap.ext
    intro f
    funext T
    rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
    exact koszulContract_succ R x u k f T

/-- Shifted complex `K_{•-1}(x')` with degree `0` equal to `PUnit` and differential `d'_{k-1}`
in degrees `k ≥ 1`. -/
private def koszulShift (R : Type u) [CommRing R] {n : ℕ} (x' : Fin n → R) :
    ModChainComplex.{u, u} R where
  obj k := match k with
    | 0 => PUnit.{u + 1}
    | k' + 1 => KoszulSimplex n k' → R
  instAddCommGroup k := match k with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  instModule k := match k with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  diff k := match k with
    | 0 => 0
    | k' + 1 => koszulDiff R x' k'
  diff_comp_diff k := match k with
    | 0 => LinearMap.zero_comp _
    | k' + 1 => koszulDiff_comp_koszulDiff R x' k'

private def liftSimplex {n k : ℕ} (S : KoszulSimplex n k) : KoszulSimplex (n + 1) k :=
  ⟨S.val.map Fin.castSuccEmb, by rw [Finset.card_map, S.property]⟩

private def liftLastSimplex {n k : ℕ} (S : KoszulSimplex n k) : KoszulSimplex (n + 1) (k + 1) :=
  ⟨insert (Fin.last n) (S.val.map Fin.castSuccEmb), by
    have hnot : Fin.last n ∉ S.val.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, S.property]⟩

private def dropLastFinset {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.castSucc ∈ S

private theorem mem_dropLastFinset {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin n) :
    j ∈ dropLastFinset S ↔ j.castSucc ∈ S := by
  simp [dropLastFinset]

private theorem map_dropLastFinset_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (hnot : Fin.last n ∉ S) : (dropLastFinset S).map Fin.castSuccEmb = S := by
  ext i
  simp only [Finset.mem_map, mem_dropLastFinset, Fin.castSuccEmb_apply]
  constructor
  · exact fun ⟨_, hj, h⟩ => h ▸ hj
  · intro hi
    refine Fin.lastCases (fun h => absurd h hnot) (fun j hj => ⟨j, hj, rfl⟩) i hi

private theorem insert_map_dropLastFinset_of_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (hmem : Fin.last n ∈ S) :
    insert (Fin.last n) ((dropLastFinset S).map Fin.castSuccEmb) = S := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_map, mem_dropLastFinset, Fin.castSuccEmb_apply]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hmem
    · exact hj
  · intro hi
    refine Fin.lastCases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) i hi

private def unliftSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) k)
    (hnot : Fin.last n ∉ S.val) : KoszulSimplex n k :=
  ⟨dropLastFinset S.val, by
    have h := congrArg Finset.card (map_dropLastFinset_of_notMem hnot)
    rw [Finset.card_map, S.property] at h
    exact h⟩

private def unliftLastSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) (k + 1))
    (hmem : Fin.last n ∈ S.val) : KoszulSimplex n k :=
  ⟨dropLastFinset S.val, by
    have hnot : Fin.last n ∉ (dropLastFinset S.val).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    have h := congrArg Finset.card (insert_map_dropLastFinset_of_mem hmem)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, S.property] at h
    exact Nat.succ.inj h⟩

private theorem koszulInsertSign_map_castSucc {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    koszulInsertSign (T.map Fin.castSuccEmb) i.castSucc = koszulInsertSign T i := by
  have heq : (T.map Fin.castSuccEmb).filter (fun j : Fin (n + 1) => j < i.castSucc) =
      (T.filter (fun j : Fin n => j < i)).map Fin.castSuccEmb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hlt⟩
      exact ⟨t, ⟨ht, Fin.castSucc_lt_castSucc_iff.mp hlt⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
  simp only [koszulInsertSign]
  rw [heq, Finset.card_map]

private theorem koszulInsertSign_insert_last {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    koszulInsertSign (insert (Fin.last n) (T.map Fin.castSuccEmb)) i.castSucc =
      koszulInsertSign T i := by
  have hfilt : (insert (Fin.last n) (T.map Fin.castSuccEmb)).filter
      (fun j : Fin (n + 1) => j < i.castSucc) =
      (T.map Fin.castSuccEmb).filter (fun j : Fin (n + 1) => j < i.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj, hlt⟩
      · exact absurd (lt_trans (Fin.castSucc_lt_last i) hlt) (lt_irrefl _)
      · exact ⟨hj, hlt⟩
    · rintro ⟨hj, hlt⟩
      exact ⟨Or.inr hj, hlt⟩
  simp only [koszulInsertSign, hfilt]
  exact koszulInsertSign_map_castSucc T i

private def koszulInclMap (R : Type u) [CommRing R] {n : ℕ} (k : ℕ) :
    (KoszulSimplex n k → R) →ₗ[R] (KoszulSimplex (n + 1) k → R) where
  toFun g S := if hnot : Fin.last n ∉ S.val then g (unliftSimplex S hnot) else 0
  map_add' g₁ g₂ := funext fun S => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c g := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def koszulIncl (R : Type u) [CommRing R] {n : ℕ} (x : Fin (n + 1) → R) :
    ChainComplexHom (koszulComplex R (fun i : Fin n => x i.castSucc)) (koszulComplex R x) where
  f k := koszulInclMap R k
  comm k := by
    apply LinearMap.ext
    intro g
    funext S
    symm
    change koszulInclMap R k (koszulDiff R (fun i : Fin n => x i.castSucc) k g) S =
      koszulDiff R x k (koszulInclMap R (k + 1) g) S
    dsimp only [koszulInclMap, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hnot : Fin.last n ∉ S.val
    · simp only [hnot, not_false_eq_true, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc]
      simp only [Finset.mem_insert_self, not_true_eq_false, ↓reduceDIte, mul_zero, dite_eq_ite,
        ite_self, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hS_eq : (unliftSimplex S hnot).val.map Fin.castSuccEmb = S.val :=
        map_dropLastFinset_of_notMem hnot
      have hmem_iff : i.castSucc ∉ S.val ↔ i ∉ (unliftSimplex S hnot).val := by
        simp [unliftSimplex, mem_dropLastFinset]
      by_cases hi : i.castSucc ∉ S.val
      · have hi' : i ∉ (unliftSimplex S hnot).val := hmem_iff.mp hi
        have hnot' : Fin.last n ∉ insert i.castSucc S.val := by
          simp [Finset.mem_insert, Ne.symm (Fin.castSucc_ne_last i), hnot]
        simp only [hi, hi', hnot', not_false_eq_true, ↓reduceDIte]
        have hsign : koszulInsertSign S.val i.castSucc =
            koszulInsertSign (unliftSimplex S hnot).val i := by
          rw [← hS_eq, koszulInsertSign_map_castSucc]
        have hunlift : unliftSimplex ⟨insert i.castSucc S.val, by
              rw [Finset.card_insert_of_notMem hi, S.property]⟩ hnot' =
            ⟨insert i (unliftSimplex S hnot).val, by
              rw [Finset.card_insert_of_notMem hi', (unliftSimplex S hnot).property]⟩ := by
          apply Subtype.ext
          ext t
          simp [unliftSimplex, mem_dropLastFinset, Fin.castSucc_inj]
        rw [hsign, hunlift]
      · have hi' : ¬ (i ∉ (unliftSimplex S hnot).val) := fun h => hi (hmem_iff.mpr h)
        simp only [hi, hi', ↓reduceDIte]
    · simp only [hnot, ↓reduceDIte]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases hi : i ∉ S.val
      · have hlast_in : Fin.last n ∈ insert i S.val :=
          Finset.mem_insert_of_mem (not_not.mp hnot)
        simp only [hi, not_false_eq_true, hlast_in, not_true_eq_false, ↓reduceDIte, mul_zero]
      · simp only [hi, ↓reduceDIte]

private def koszulProjMap (R : Type u) [CommRing R] {n : ℕ} (k : ℕ) :
    (KoszulSimplex (n + 1) (k + 1) → R) →ₗ[R] (KoszulSimplex n k → R) where
  toFun f S := f (liftLastSimplex S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def koszulProj (R : Type u) [CommRing R] {n : ℕ} (x : Fin (n + 1) → R) :
    ChainComplexHom (koszulComplex R x) (koszulShift R (fun i : Fin n => x i.castSucc)) where
  f k := match k with
    | 0 => 0
    | k' + 1 => koszulProjMap R k'
  comm k := by
    cases k with
    | zero => exact LinearMap.zero_comp _
    | succ k' =>
      apply LinearMap.ext
      intro f
      funext S
      change koszulDiff R (fun i : Fin n => x i.castSucc) k' (koszulProjMap R (k' + 1) f) S =
        koszulProjMap R k' (koszulDiff R x (k' + 1) f) S
      dsimp only [koszulProjMap, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_castSucc]
      have hlast_in : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
      simp only [hlast_in, not_true_eq_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_iff : i.castSucc ∉ (liftLastSimplex S).val ↔ i ∉ S.val := by
        simp [liftLastSimplex, Fin.castSucc_ne_last]
      by_cases hi : i.castSucc ∉ (liftLastSimplex S).val
      · have hi' : i ∉ S.val := hmem_iff.mp hi
        simp only [hi, hi', not_false_eq_true, ↓reduceDIte]
        have hsign : koszulInsertSign (liftLastSimplex S).val i.castSucc =
            koszulInsertSign S.val i := koszulInsertSign_insert_last S.val i
        have hset : (⟨insert i.castSucc (liftLastSimplex S).val, by
              rw [Finset.card_insert_of_notMem hi, (liftLastSimplex S).property]⟩ :
            KoszulSimplex (n + 1) (k' + 2)) =
            liftLastSimplex ⟨insert i S.val, by
              rw [Finset.card_insert_of_notMem hi', S.property]⟩ := by
          apply Subtype.ext
          dsimp only [liftLastSimplex]
          rw [Finset.map_insert, Finset.insert_comm]
          rfl
        rw [hsign, hset]
      · have hi' : ¬ (i ∉ S.val) := fun h => hi (hmem_iff.mpr h)
        simp only [hi, hi', ↓reduceDIte]

private theorem koszul_ses (R : Type u) [CommRing R] {n : ℕ} (x : Fin (n + 1) → R) (k : ℕ) :
    IsShortExact ((koszulIncl R x).f k) ((koszulProj R x).f k) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `koszulIncl`:
    intro g₁ g₂ h
    funext S
    have hS : koszulInclMap R k g₁ (liftSimplex S) = koszulInclMap R k g₂ (liftSimplex S) :=
      congrFun h (liftSimplex S)
    have hnot : Fin.last n ∉ (liftSimplex S).val := by simp [liftSimplex, Fin.castSucc_ne_last]
    simp only [koszulInclMap, LinearMap.coe_mk, AddHom.coe_mk, hnot, not_false_eq_true,
      ↓reduceDIte] at hS
    have hunl : unliftSimplex (liftSimplex S) hnot = S :=
      Subtype.ext (Finset.ext fun i => by simp [unliftSimplex, liftSimplex, mem_dropLastFinset])
    simpa [hunl] using hS
  · -- Exactness at `K_k(x)`:
    cases k with
    | zero =>
      rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro f _
        refine ⟨fun S => f (liftSimplex S), funext fun S => ?_⟩
        have hS : S = koszulEmptySimplex (n + 1) := koszulSimplex_zero_eq S
        subst hS
        have hnot : Fin.last n ∉ (koszulEmptySimplex (n + 1)).val := Finset.notMem_empty _
        change (if hnot' : Fin.last n ∉ (koszulEmptySimplex (n + 1)).val then
          f (liftSimplex (unliftSimplex (koszulEmptySimplex (n + 1)) hnot')) else 0) =
          f (koszulEmptySimplex (n + 1))
        simp only [hnot, not_false_eq_true, ↓reduceDIte]
        congr 1
        exact koszulSimplex_zero_eq _
      · exact fun _ ⟨_, _⟩ => LinearMap.mem_ker.mpr rfl
    | succ k' =>
      rw [LinearMap.exact_iff]
      apply le_antisymm
      · intro f hf
        have hker : (fun S : KoszulSimplex n k' => f (liftLastSimplex S)) = 0 :=
          LinearMap.mem_ker.mp hf
        have hf0 : ∀ S : KoszulSimplex n k', f (liftLastSimplex S) = 0 :=
          fun S => congrFun hker S
        refine ⟨fun S => f (liftSimplex S), funext fun S => ?_⟩
        change (if hnot : Fin.last n ∉ S.val then
            f (liftSimplex (unliftSimplex S hnot)) else 0) = f S
        by_cases hnot : Fin.last n ∉ S.val
        · simp only [hnot, not_false_eq_true, ↓reduceDIte]
          congr 1
          exact Subtype.ext (map_dropLastFinset_of_notMem hnot)
        · simp only [hnot, ↓reduceDIte]
          have hlast : Fin.last n ∈ S.val := not_not.mp hnot
          have hSeq : liftLastSimplex (unliftLastSimplex S hlast) = S :=
            Subtype.ext (insert_map_dropLastFinset_of_mem hlast)
          rw [← hSeq, hf0 (unliftLastSimplex S hlast)]
      · rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        funext S
        have hlast : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
        change (if hnot : Fin.last n ∉ (liftLastSimplex S).val then _ else 0) = 0
        simp only [hlast, not_true_eq_false, ↓reduceDIte]
  · -- Surjectivity of `koszulProj`:
    cases k with
    | zero => exact fun _ => ⟨0, rfl⟩
    | succ k' =>
      intro g
      refine ⟨fun S =>
        if hlast : Fin.last n ∈ S.val then g (unliftLastSimplex S hlast) else 0,
        funext fun S => ?_⟩
      have hlast : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
      change (if hlast' : Fin.last n ∈ (liftLastSimplex S).val then
        g (unliftLastSimplex (liftLastSimplex S) hlast') else 0) = g S
      simp only [hlast, ↓reduceDIte]
      congr 1
      exact Subtype.ext (Finset.ext fun i => by
        simp [unliftLastSimplex, liftLastSimplex, mem_dropLastFinset, Fin.castSucc_ne_last])

private noncomputable def koszulShiftHomologyEquiv (R : Type u) [CommRing R] {n : ℕ}
    (x' : Fin n → R) (k : ℕ) :
    homologyMod (koszulShift R x') (k + 1) ≃ₗ[R] homologyMod (koszulComplex R x') k :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (by
      cases k with
      | zero => exact LinearMap.ker_zero
      | succ m => rfl))
    (by
      ext z
      simp only [Submodule.mem_map, Submodule.mem_comap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        refine ⟨⟨z.val, ?_⟩, hz, rfl⟩
        cases k with
        | zero =>
          change (0 : (KoszulSimplex n 0 → R) →ₗ[R] PUnit.{u + 1}) z.val = 0
          rfl
        | succ m => exact z.property)

private theorem koszul_acyclic_aux (R : Type u) [CommRing R] :
    ∀ (n : ℕ) (x : Fin n → R),
      (∀ (i : Fin n) (r : R),
        r * x i ∈ Ideal.span (x '' {j : Fin n | j < i}) →
          r ∈ Ideal.span (x '' {j : Fin n | j < i})) →
      ∀ k : ℕ, 1 ≤ k → Subsingleton (homologyMod (koszulComplex R x) k)
  | 0, x, _, k, hk => by
    have hempty : IsEmpty (KoszulSimplex 0 k) :=
      ⟨fun ⟨S, hS⟩ => by
        have : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S, Finset.card_empty]
        omega⟩
    refine ⟨fun q₁ q₂ => ?_⟩
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    exact congrArg (Submodule.Quotient.mk) (Subtype.ext (funext fun S => hempty.elim S))
  | n + 1, x, hreg, k, hk => by
    let x' : Fin n → R := fun i => x i.castSucc
    have hreg' : ∀ (i : Fin n) (r : R),
        r * x' i ∈ Ideal.span (x' '' {j : Fin n | j < i}) →
          r ∈ Ideal.span (x' '' {j : Fin n | j < i}) := fun i r hr => by
      have hset : x' '' {j : Fin n | j < i} = x '' {j : Fin (n + 1) | j < i.castSucc} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, x']
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          refine Fin.lastCases
            (fun h => absurd (lt_trans (Fin.castSucc_lt_last i) h) (lt_irrefl _))
            (fun t ht => ⟨t, Fin.castSucc_lt_castSucc_iff.mp ht, rfl⟩) j hj
      rw [hset] at hr ⊢
      exact hreg i.castSucc r hr
    have hih := koszul_acyclic_aux R n x' hreg'
    have hles := long_exact_homology_sequence (koszul_ses R x)
    rcases k with _ | _ | m
    · omega
    · -- `k = 1`: `H_1(K(x')) = 0`, and `δ_0 : H_1(shift) ≃ H_0(K(x')) → H_0(K(x'))` is
      -- multiplication by `x (Fin.last n)`, which is injective by `hreg (Fin.last n)`.
      have hH1' : Subsingleton (homologyMod (koszulComplex R x') 1) := hih 1 le_rfl
      have hproj_inj : Function.Injective (homologyMap (koszulProj R x) 1) := by
        rw [← LinearMap.ker_eq_bot, (hles.left 1).linearMap_ker_eq, eq_bot_iff]
        rintro _ ⟨q, rfl⟩
        rw [Subsingleton.elim q 0, map_zero]
        exact Submodule.zero_mem _
      have hconn_inj : Function.Injective (connectingHom (koszul_ses R x) 0) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro q hq
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        let b : KoszulSimplex (n + 1) 1 → R := fun S =>
          if Fin.last n ∈ S.val then c.val (koszulEmptySimplex n) else 0
        have hb : (koszulProj R x).f 1 b = c.val := funext fun S => by
          rw [koszulSimplex_zero_eq S]
          change b (liftLastSimplex (koszulEmptySimplex n)) = c.val (koszulEmptySimplex n)
          simp only [b, liftLastSimplex, Finset.mem_insert_self, ↓reduceIte]
        let a : cyclesSubmod (koszulComplex R x') 0 :=
          ⟨fun _ => x (Fin.last n) * c.val (koszulEmptySimplex n), trivial⟩
        have ha : (koszulIncl R x).f 0 a.val = (koszulComplex R x).diff 0 b := funext fun S => by
          rw [koszulSimplex_zero_eq S]
          change (if Fin.last n ∉ (koszulEmptySimplex (n + 1)).val then
              x (Fin.last n) * c.val (koszulEmptySimplex n) else 0) =
            koszulDiff R x 0 b (koszulEmptySimplex (n + 1))
          simp only [koszulEmptySimplex, Finset.notMem_empty, not_false_eq_true, ↓reduceIte,
            koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single (Fin.last n)]
          · simp only [↓reduceDIte, b, Finset.mem_insert_self, ↓reduceIte, koszulInsertSign,
              Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
            rfl
          · intro i _ hne
            have hnot' : Fin.last n ∉ insert i (∅ : Finset (Fin (n + 1))) := by simp [Ne.symm hne]
            simp only [↓reduceDIte, b, hnot', ↓reduceIte, mul_zero]
          · exact fun h => absurd (Finset.mem_univ _) h
        have ha0 : Submodule.mkQ _ a = (0 : homologyMod (koszulComplex R x') 0) :=
          (connectingHom_mk_eq (koszul_ses R x) 0 c b a hb ha).symm.trans (LinearMap.mem_ker.mp hq)
        have hrange_eq : Set.range x' = x '' {j : Fin (n + 1) | j < Fin.last n} := by
          ext y
          simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, x']
          constructor
          · exact fun ⟨i, hi⟩ => ⟨i.castSucc, Fin.castSucc_lt_last i, hi⟩
          · rintro ⟨j, hj, rfl⟩
            exact Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun t _ => ⟨t, rfl⟩) j hj
        have hr_mem : c.val (koszulEmptySimplex n) * x (Fin.last n) ∈
            Ideal.span (x '' {j : Fin (n + 1) | j < Fin.last n}) := by
          rw [← hrange_eq, mul_comm]
          exact (Submodule.Quotient.mk_eq_zero _).mp
            ((congrArg (koszulH0Equiv R x') ha0).trans (map_zero _) :
              Submodule.mkQ (Ideal.span (Set.range x'))
                (x (Fin.last n) * c.val (koszulEmptySimplex n)) = 0)
        have hc_in : c.val (koszulEmptySimplex n) ∈ Ideal.span (Set.range x') := by
          rw [hrange_eq]
          exact hreg (Fin.last n) (c.val (koszulEmptySimplex n)) hr_mem
        have htr : koszulShiftHomologyEquiv R x' 0 (Submodule.mkQ _ c) = 0 :=
          (koszulH0Equiv R x').injective
            (((Submodule.Quotient.mk_eq_zero _).mpr hc_in).trans (map_zero _).symm)
        exact (koszulShiftHomologyEquiv R x' 0).injective (htr.trans (map_zero _).symm)
      refine ⟨fun q₁ q₂ => hproj_inj ?_⟩
      have h0 : ∀ q : homologyMod (koszulComplex R x) 1,
          homologyMap (koszulProj R x) 1 q = 0 := fun q =>
        hconn_inj (by rw [(hles.right.left 0).apply_apply_eq_zero q, map_zero])
      rw [h0 q₁, h0 q₂]
    · -- `k = m + 2`: both `H_{m+2}(K(x'))` and `H_{m+1}(K(x'))` vanish by IH.
      have h1 : Subsingleton (homologyMod (koszulComplex R x') (m + 2)) := hih (m + 2) (by omega)
      have h2 : Subsingleton (homologyMod (koszulComplex R x') (m + 1)) := hih (m + 1) (by omega)
      have h2s : Subsingleton (homologyMod (koszulShift R x') (m + 2)) :=
        (koszulShiftHomologyEquiv R x' (m + 1)).toEquiv.subsingleton
      refine ⟨fun q₁ q₂ => ?_⟩
      have hsub0 : ∀ q : homologyMod (koszulComplex R x) (m + 2), q = 0 := fun q => by
        obtain ⟨q', rfl⟩ := (hles.left (m + 2) q).mp (Subsingleton.elim _ _)
        rw [Subsingleton.elim q' 0, map_zero]
      rw [hsub0 q₁, hsub0 q₂]

end KoszulHomologyPrivate

/-- Rank of `KoszulSimplex n k`, degree-`0` homology `H_0(K(x)) ≃ₗ[R] R ⧸ (x)`, and ideal
annihilation `span (range x) ≤ Module.annihilator R (H_k(K(x)))` for every tuple `x : Fin n → R`. -/
theorem koszulComplex_rank_and_homology_zero (R : Type u) [CommRing R] {n : ℕ}
    (x : Fin n → R) (k : ℕ) :
    Fintype.card (KoszulSimplex n k) = n.choose k ∧
    Nonempty (homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x))) ∧
    Ideal.span (Set.range x) ≤ Module.annihilator R (homologyMod (koszulComplex R x) k) := by
  refine ⟨?_, ⟨koszulH0Equiv R x⟩, ?_⟩
  · have hbij : Fintype.card (KoszulSimplex n k) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext S
      simp [Finset.mem_powersetCard]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    rw [SetLike.mem_coe, Module.mem_annihilator]
    intro q
    let mulHom : ChainComplexHom (koszulComplex R x) (koszulComplex R x) :=
      ⟨fun _ => x u • LinearMap.id, fun _ => LinearMap.ext fun _ => by simp⟩
    have hht := (homologyMap_functorial_and_homotopic mulHom
      ⟨fun _ => 0, fun _ => by simp⟩
      ⟨fun _ => LinearMap.id, fun _ => rfl⟩).right.right.right (koszulContract_homotopy R x u) k
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq := LinearMap.congr_fun hht (Submodule.mkQ _ z)
    have hL : homologyMap mulHom k (Submodule.mkQ _ z) = x u • Submodule.mkQ _ z := by
      change Submodule.mkQ _ (x u • z) = x u • Submodule.mkQ _ z
      exact map_smul (Submodule.mkQ _) (x u) z
    have hR : homologyMap (⟨fun _ => 0, fun _ => by simp⟩ :
        ChainComplexHom (koszulComplex R x) (koszulComplex R x)) k (Submodule.mkQ _ z) = 0 := by
      change Submodule.mkQ _ (0 : cyclesSubmod (koszulComplex R x) k) = 0
      exact map_zero _
    exact (hL.symm.trans hq).trans hR

/-- **Koszul Acyclicity Theorem (J.-L. Koszul 1950):** for every weakly regular sequence
`x : Fin n → R` over `[CommRing R]` (`RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)`),
`H_0(K(x)) ≃ₗ[R] R ⧸ span (range x)` and `H_k(K(x)) = 0` for all `k ≥ 1`. -/
theorem koszul_acyclic_of_isWeaklyRegular {R : Type u} [CommRing R] {n : ℕ}
    {x : Fin n → R} (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    Nonempty (homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x))) ∧
    ∀ k : ℕ, 1 ≤ k →
      Subsingleton (homologyMod (koszulComplex R x) k) ∧
      (⊤ : Submodule R (homologyMod (koszulComplex R x) k)) = ⊥ := by
  refine ⟨⟨koszulH0Equiv R x⟩, fun k hk => ?_⟩
  have hsub := koszul_acyclic_aux R n x ((isWeaklyRegular_ofFn_iff x).mp hreg) k hk
  refine ⟨hsub, ?_⟩
  rw [eq_bot_iff]
  intro q _
  exact (Submodule.mem_bot R).mpr (Subsingleton.elim q 0)

/-- A finite free resolution `0 → R^{rk r} → ⋯ → R^{rk 0} → M → 0` of length `r`. -/
structure FiniteFreeResolution (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (r : ℕ) where
  /-- Free rank at each homological degree `0 ≤ k ≤ r`. -/
  rk : Fin (r + 1) → ℕ
  /-- Augmentation surjection `R^{rk 0} →ₗ[R] M`. -/
  aug : (Fin (rk 0) → R) →ₗ[R] M
  /-- Differentials `d_k : R^{rk (k+1)} →ₗ[R] R^{rk k}`. -/
  diff : (k : Fin r) → (Fin (rk k.succ) → R) →ₗ[R] (Fin (rk k.castSucc) → R)
  /-- Surjectivity of `aug`. -/
  aug_surjective : Function.Surjective aug
  /-- Exactness at degree `0` when `r > 0`. -/
  exact_zero : ∀ hr : 0 < r, Function.Exact (diff ⟨0, hr⟩) aug
  /-- Exactness at degrees `1 ≤ k + 1 < r`. -/
  exact_succ : ∀ (k : ℕ) (hk : k + 1 < r),
    Function.Exact (diff ⟨k + 1, hk⟩) (diff ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- Injectivity of the top differential when `r > 0`. -/
  top_injective : ∀ hr : 0 < r, Function.Injective (diff ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  /-- Injectivity of `aug` when `r = 0`. -/
  aug_injective_of_zero : r = 0 → Function.Injective aug

/-- A finite projective resolution `0 → P_r → ⋯ → P_0 → M → 0` of length `r`. -/
structure FiniteProjResolution (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] (r : ℕ) where
  /-- Projective modules `P_k` for `0 ≤ k ≤ r`. -/
  obj : Fin (r + 1) → Type v
  /-- Additive group structure on each `P_k`. -/
  [instAddCommGroup : ∀ k : Fin (r + 1), AddCommGroup (obj k)]
  /-- `R`-module structure on each `P_k`. -/
  [instModule : ∀ k : Fin (r + 1), Module R (obj k)]
  /-- Projectivity of each `P_k`. -/
  [instProj : ∀ k : Fin (r + 1), Module.Projective R (obj k)]
  /-- Augmentation surjection `P_0 →ₗ[R] M`. -/
  aug : obj 0 →ₗ[R] M
  /-- Differentials `d_k : P_{k+1} →ₗ[R] P_k`. -/
  diff : (k : Fin r) → obj k.succ →ₗ[R] obj k.castSucc
  /-- Surjectivity of `aug`. -/
  aug_surjective : Function.Surjective aug
  /-- Exactness at degree `0` when `r > 0`. -/
  exact_zero : ∀ hr : 0 < r, Function.Exact (diff ⟨0, hr⟩) aug
  /-- Exactness at degrees `1 ≤ k + 1 < r`. -/
  exact_succ : ∀ (k : ℕ) (hk : k + 1 < r),
    Function.Exact (diff ⟨k + 1, hk⟩) (diff ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- Injectivity of the top differential when `r > 0`. -/
  top_injective : ∀ hr : 0 < r, Function.Injective (diff ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  /-- Injectivity of `aug` when `r = 0`. -/
  aug_injective_of_zero : r = 0 → Function.Injective aug

attribute [instance] FiniteProjResolution.instAddCommGroup
  FiniteProjResolution.instModule FiniteProjResolution.instProj

section SchreyerSyzygyPrivate

/-- A module monomial `X^exp · e_idx` in `Fin m → MvPolynomial (Fin n) K`. -/
@[ext]
private structure ModMono (n m : ℕ) where
  exp : Fin n →₀ ℕ
  idx : Fin m
  deriving DecidableEq

/-- An admissible well-founded monomial order on the free module `Fin m → K[X_0, ..., X_{n-1}]`. -/
private structure AdmissibleModOrder (n m : ℕ) where
  lin : LinearOrder (ModMono n m)
  wf : WellFounded lin.lt
  add_lt : ∀ (γ : Fin n →₀ ℕ) {p q : ModMono n m},
    lin.lt p q → lin.lt ⟨γ + p.exp, p.idx⟩ ⟨γ + q.exp, q.idx⟩
  le_add : ∀ (γ : Fin n →₀ ℕ) (p : ModMono n m),
    lin.le p ⟨γ + p.exp, p.idx⟩

private theorem AdmissibleModOrder.add_le {n m : ℕ} (ord : AdmissibleModOrder n m)
    (γ : Fin n →₀ ℕ) {p q : ModMono n m} (h : ord.lin.le p q) :
    ord.lin.le ⟨γ + p.exp, p.idx⟩ ⟨γ + q.exp, q.idx⟩ := by
  let _ := ord.lin
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (ord.add_lt γ hlt)

/-- Lexicographic order on `ModMono n m`, comparing `exp` first in `Lex (Fin n →₀ ℕ)` and `idx`
second in `Fin m`. -/
private noncomputable def initialModOrder (n m : ℕ) : AdmissibleModOrder n m := by
  let emb : ModMono n m → (Lex (Fin n →₀ ℕ) ×ₗ Fin m) := fun p => toLex (toLex p.exp, p.idx)
  have hemb : Function.Injective emb := fun p q h => by
    have h1 := toLex.injective h
    exact ModMono.ext (toLex.injective (congrArg Prod.fst h1)) (congrArg Prod.snd h1)
  let _ : WellFoundedLT (Lex (Fin n →₀ ℕ)) := Finsupp.Lex.wellFoundedLT_of_finite
  refine
    { lin := LinearOrder.lift' emb hemb
      wf := InvImage.wf emb (wellFounded_lt (α := Lex (Fin n →₀ ℕ) ×ₗ Fin m))
      add_lt := fun γ p q h => ?_
      le_add := fun γ p => ?_ }
  · change emb ⟨γ + p.exp, p.idx⟩ < emb ⟨γ + q.exp, q.idx⟩
    change emb p < emb q at h
    rw [Prod.Lex.toLex_lt_toLex] at h ⊢
    rcases h with hlt | ⟨heq, hidx⟩
    · left
      rw [Finsupp.Lex.lt_iff] at hlt ⊢
      obtain ⟨j, hpre, hj⟩ := hlt
      refine ⟨j, fun d hd => ?_, ?_⟩
      · have hpd : p.exp d = q.exp d := hpre d hd
        change γ d + p.exp d = γ d + q.exp d
        rw [hpd]
      · change γ j + p.exp j < γ j + q.exp j
        exact Nat.add_lt_add_left hj (γ j)
    · right
      have hexp : p.exp = q.exp := toLex.injective heq
      exact ⟨congrArg toLex (congrArg (γ + ·) hexp), hidx⟩
  · change emb p ≤ emb ⟨γ + p.exp, p.idx⟩
    rw [Prod.Lex.toLex_le_toLex]
    have hle : toLex p.exp ≤ toLex (γ + p.exp) :=
      Finsupp.toLex_monotone (fun j => Nat.le_add_left (p.exp j) (γ j))
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨heq, le_rfl⟩
    · exact Or.inl hlt

/-- Schreyer's induced monomial order on `ModMono n s` from leading monomials `lt_g`. -/
private noncomputable def schreyerOrder {n m s : ℕ} (ord : AdmissibleModOrder n m)
    (lt_g : Fin s → ModMono n m) : AdmissibleModOrder n s := by
  let _ : LinearOrder (ModMono n m) := ord.lin
  let _ : WellFoundedLT (ModMono n m) := ord.wf
  let emb : ModMono n s → (ModMono n m ×ₗ (Fin s)ᵒᵈ) := fun q =>
    toLex (⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩, OrderDual.toDual q.idx)
  have hemb : Function.Injective emb := fun p q h => by
    have h1 := toLex.injective h
    have hidx : p.idx = q.idx := OrderDual.toDual.injective (congrArg Prod.snd h1)
    have hexp1 : p.exp + (lt_g p.idx).exp = q.exp + (lt_g q.idx).exp :=
      congrArg ModMono.exp (congrArg Prod.fst h1)
    rw [hidx] at hexp1
    exact ModMono.ext (add_right_cancel hexp1) hidx
  refine
    { lin := LinearOrder.lift' emb hemb
      wf := InvImage.wf emb (wellFounded_lt (α := ModMono n m ×ₗ (Fin s)ᵒᵈ))
      add_lt := fun δ p q h => ?_
      le_add := fun δ p => ?_ }
  · change emb ⟨δ + p.exp, p.idx⟩ < emb ⟨δ + q.exp, q.idx⟩
    change emb p < emb q at h
    rw [Prod.Lex.toLex_lt_toLex] at h ⊢
    rcases h with hlt | ⟨heq, hidx⟩
    · left
      have h' := ord.add_lt δ hlt
      simpa only [add_assoc] using h'
    · right
      dsimp only at heq
      have hexp : p.exp + (lt_g p.idx).exp = q.exp + (lt_g q.idx).exp :=
        congrArg ModMono.exp heq
      have hi := congrArg ModMono.idx heq
      refine ⟨ModMono.ext ?_ hi, hidx⟩
      simp only [add_assoc, hexp]
  · change emb p ≤ emb ⟨δ + p.exp, p.idx⟩
    rw [Prod.Lex.toLex_le_toLex]
    have hle : ord.lin.le ⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩
        ⟨δ + p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩ := by
      have h0 := ord.le_add δ ⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩
      simpa only [add_assoc] using h0
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨heq, le_rfl⟩
    · exact Or.inl hlt

private theorem schreyerOrder_le_iff {n m s : ℕ} (ord : AdmissibleModOrder n m)
    (lt_g : Fin s → ModMono n m) (p q : ModMono n s) :
    (schreyerOrder ord lt_g).lin.le p q ↔
      ord.lin.lt ⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩
          ⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩ ∨
        (⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩ : ModMono n m) =
            ⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩ ∧ q.idx ≤ p.idx := by
  let _ : LinearOrder (ModMono n m) := ord.lin
  change (toLex (⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩, OrderDual.toDual p.idx) :
      ModMono n m ×ₗ (Fin s)ᵒᵈ) ≤
    toLex (⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩, OrderDual.toDual q.idx) ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  rfl

/-- Support of a module element `f : Fin m → MvPolynomial (Fin n) K` as a finset of
`ModMono n m`. -/
private def modSupport {K : Type u} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) : Finset (ModMono n m) :=
  Finset.univ.biUnion fun i : Fin m =>
    (f i).support.map ⟨fun α => ⟨α, i⟩, fun _ _ h => congrArg ModMono.exp h⟩

private theorem mem_modSupport {K : Type u} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) (p : ModMono n m) :
    p ∈ modSupport f ↔ (f p.idx).coeff p.exp ≠ 0 := by
  simp only [modSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨i, α, hα, heq⟩
    cases heq
    exact hα
  · intro h
    exact ⟨p.idx, p.exp, h, ModMono.ext rfl rfl⟩

private theorem modSupport_nonempty_iff {K : Type u} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) :
    (modSupport f).Nonempty ↔ f ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩ h0
    rw [mem_modSupport, h0, Pi.zero_apply, AddMonoidAlgebra.coeff_zero] at hp
    exact hp rfl
  · intro hne
    by_contra hemp
    apply hne
    funext i
    apply MvPolynomial.ext
    intro α
    rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero]
    by_contra hc
    exact hemp ⟨⟨α, i⟩, (mem_modSupport f ⟨α, i⟩).mpr hc⟩

private theorem modSupport_add_subset {K : Type u} [Field K] {n m : ℕ}
    (f g : Fin m → MvPolynomial (Fin n) K) :
    modSupport (f + g) ⊆ modSupport f ∪ modSupport g := by
  intro p hp
  rw [mem_modSupport, Pi.add_apply, AddMonoidAlgebra.coeff_add, add_apply] at hp
  rw [Finset.mem_union, mem_modSupport, mem_modSupport]
  by_contra h
  push Not at h
  exact hp (by rw [h.left, h.right, add_zero])

private theorem modSupport_sub_subset {K : Type u} [Field K] {n m : ℕ}
    (f g : Fin m → MvPolynomial (Fin n) K) :
    modSupport (f - g) ⊆ modSupport f ∪ modSupport g := by
  intro p hp
  rw [mem_modSupport, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply] at hp
  rw [Finset.mem_union, mem_modSupport, mem_modSupport]
  by_contra h
  push Not at h
  exact hp (by rw [h.left, h.right, sub_zero])

private theorem modSupport_single_monomial_subset {K : Type u} [Field K] {n m : ℕ}
    (a : Fin m) (γ : Fin n →₀ ℕ) (c : K) :
    modSupport (Pi.single a (MvPolynomial.monomial γ c) : Fin m → MvPolynomial (Fin n) K) ⊆
      {⟨γ, a⟩} := by
  intro p hp
  rw [mem_modSupport] at hp
  rw [Finset.mem_singleton]
  by_cases ha : p.idx = a
  · subst ha
    have hs : (Pi.single p.idx (MvPolynomial.monomial γ c) : Fin m → MvPolynomial (Fin n) K)
        p.idx = MvPolynomial.monomial γ c := Pi.single_eq_same p.idx _
    rw [hs, MvPolynomial.coeff_monomial] at hp
    by_cases hγ : γ = p.exp
    · exact ModMono.ext hγ.symm rfl
    · simp only [Ne.symm hγ, ↓reduceIte] at hp
      exact absurd rfl hp
  · have hs : (Pi.single a (MvPolynomial.monomial γ c) : Fin m → MvPolynomial (Fin n) K)
        p.idx = 0 := Pi.single_eq_of_ne ha _
    rw [hs, AddMonoidAlgebra.coeff_zero] at hp
    exact absurd rfl hp

/-- Leading monomial of a nonzero vector `f : Fin m → MvPolynomial (Fin n) K`. -/
private noncomputable def modLM {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ModMono n m :=
  let _ := ord.lin
  (modSupport f).max' ((modSupport_nonempty_iff f).mpr hf)

/-- Leading coefficient of a nonzero vector `f : Fin m → MvPolynomial (Fin n) K`. -/
private noncomputable def modLC {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0) : K :=
  (f (modLM ord hf).idx).coeff (modLM ord hf).exp

private theorem modLM_mem_modSupport {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    modLM ord hf ∈ modSupport f := by
  let _ := ord.lin
  exact Finset.max'_mem (modSupport f) ((modSupport_nonempty_iff f).mpr hf)

private theorem modLC_ne_zero {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    modLC ord hf ≠ 0 :=
  (mem_modSupport f (modLM ord hf)).mp (modLM_mem_modSupport ord hf)

private theorem le_modLM {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0)
    {p : ModMono n m} (hp : p ∈ modSupport f) :
    ord.lin.le p (modLM ord hf) := by
  let _ := ord.lin
  exact Finset.le_max' (modSupport f) p hp

private theorem modLM_eq_of_mem_of_le {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0)
    {p : ModMono n m} (hmem : p ∈ modSupport f)
    (hle : ∀ q ∈ modSupport f, ord.lin.le q p) :
    modLM ord hf = p := by
  let _ := ord.lin
  exact le_antisymm (hle (modLM ord hf) (modLM_mem_modSupport ord hf)) (le_modLM ord hf hmem)

private theorem modLM_monomial_smul {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) (γ : Fin n →₀ ℕ) {c : K} (hc : c ≠ 0)
    {f : Fin m → MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    let g := MvPolynomial.monomial γ c • f
    ∃ hg : g ≠ 0,
      modLM ord hg = ⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ ∧
      modLC ord hg = c * modLC ord hf := by
  intro g
  have hmem : (⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ : ModMono n m) ∈ modSupport g := by
    rw [mem_modSupport]
    change (MvPolynomial.monomial γ c * f (modLM ord hf).idx).coeff (γ + (modLM ord hf).exp) ≠ 0
    rw [MvPolynomial.coeff_monomial_mul]
    exact mul_ne_zero hc (modLC_ne_zero ord hf)
  have hg : g ≠ 0 := (modSupport_nonempty_iff g).mp ⟨_, hmem⟩
  have hlm : modLM ord hg = ⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ := by
    refine modLM_eq_of_mem_of_le ord hg hmem fun q hq => ?_
    rw [mem_modSupport] at hq
    change (MvPolynomial.monomial γ c * f q.idx).coeff q.exp ≠ 0 at hq
    rw [MvPolynomial.coeff_monomial_mul'] at hq
    split_ifs at hq with hle
    · have hsub_mem : (⟨q.exp - γ, q.idx⟩ : ModMono n m) ∈ modSupport f := by
        rw [mem_modSupport]
        exact fun h0 => hq (by rw [h0, mul_zero])
      have h1 := ord.add_le γ (le_modLM ord hf hsub_mem)
      have hadd : γ + (q.exp - γ) = q.exp :=
        Finsupp.ext fun j => Nat.add_sub_of_le (hle j)
      simpa only [hadd] using h1
    · exact absurd rfl hq
  refine ⟨hg, hlm, ?_⟩
  unfold modLC
  rw [hlm]
  change (MvPolynomial.monomial γ c * f (modLM ord hf).idx).coeff (γ + (modLM ord hf).exp) =
    c * modLC ord hf
  exact MvPolynomial.coeff_monomial_mul _ _ _ _

private theorem modLM_sub_lt_of_eq {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) {f g : Fin m → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlm : modLM ord hf = modLM ord hg)
    (hlc : modLC ord hf = modLC ord hg) (hsub : f - g ≠ 0) :
    ord.lin.lt (modLM ord hsub) (modLM ord hf) := by
  let _ := ord.lin
  have hmem := modLM_mem_modSupport ord hsub
  have hle : modLM ord hsub ≤ modLM ord hf := by
    rcases Finset.mem_union.mp (modSupport_sub_subset f g hmem) with h1 | h2
    · exact le_modLM ord hf h1
    · rw [hlm]
      exact le_modLM ord hg h2
  have hne : modLM ord hsub ≠ modLM ord hf := by
    intro heq
    have hnz := (mem_modSupport (f - g) (modLM ord hsub)).mp hmem
    rw [heq, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply] at hnz
    have hcf : (f (modLM ord hf).idx).coeff (modLM ord hf).exp = modLC ord hf := rfl
    have hcg : (g (modLM ord hf).idx).coeff (modLM ord hf).exp = modLC ord hg :=
      hlm ▸ rfl
    rw [hcf, hcg, hlc, sub_self] at hnz
    exact hnz rfl
  exact lt_of_le_of_ne hle hne

/-- Monic Gröbner basis package for a submodule `N ≤ (Fin m → MvPolynomial (Fin n) K)`. -/
private structure GroebnerBasis {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m) (N : Submodule (MvPolynomial (Fin n) K)
      (Fin m → MvPolynomial (Fin n) K)) where
  s : ℕ
  g : Fin s → (Fin m → MvPolynomial (Fin n) K)
  mem : ∀ a : Fin s, g a ∈ N
  ne_zero : ∀ a : Fin s, g a ≠ 0
  monic : ∀ a : Fin s, modLC ord (ne_zero a) = 1
  divides : ∀ f ∈ N, ∀ hf : f ≠ 0, ∃ a : Fin s,
    (modLM ord (ne_zero a)).idx = (modLM ord hf).idx ∧
    (modLM ord (ne_zero a)).exp ≤ (modLM ord hf).exp

/-- **Dickson's Lemma extraction:** every submodule `N ≤ (Fin m → K[X_0, ..., X_{n-1}])` admits a
finite monic Gröbner basis with respect to any admissible monomial order. -/
private noncomputable def exists_groebnerBasis {K : Type u} [Field K] {n m : ℕ}
    (ord : AdmissibleModOrder n m)
    (N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)) :
    GroebnerBasis ord N := by
  let _ := Classical.decEq K
  let A : Fin m → Set (Fin n →₀ ℕ) := fun i =>
    {α | ∃ f ∈ N, ∃ hf : f ≠ 0, modLM ord hf = ⟨α, i⟩}
  let Mmin : Fin m → Set (Fin n →₀ ℕ) := fun i => {α | Minimal (· ∈ A i) α}
  have hMfin : ∀ i : Fin m, (Mmin i).Finite := fun i => by
    have hpwo : (Mmin i).IsPWO := Set.isPWO_of_wellQuasiOrderedLE (Mmin i)
    have hanti : IsAntichain (· ≤ ·) (Mmin i) := fun α hα β hβ hne hle =>
      hne (le_antisymm hle (hβ.2 hα.1 hle))
    exact hanti.finite_of_partiallyWellOrderedOn hpwo
  let B : Finset (ModMono n m) := Finset.univ.biUnion fun i : Fin m =>
    (hMfin i).toFinset.map ⟨fun α => ⟨α, i⟩, fun _ _ h => congrArg ModMono.exp h⟩
  have hB_mem : ∀ p ∈ B, ∃ f ∈ N, ∃ hf : f ≠ 0, modLM ord hf = p := fun p hp => by
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Set.Finite.mem_toFinset] at hp
    obtain ⟨i, α, hα, rfl⟩ := hp
    exact hα.1
  let e : Fin B.card ≃ B := B.equivFin.symm
  let raw : Fin B.card → (Fin m → MvPolynomial (Fin n) K) := fun a =>
    Classical.choose (hB_mem (e a).val (e a).property)
  have hraw_mem : ∀ a, raw a ∈ N := fun a =>
    (Classical.choose_spec (hB_mem (e a).val (e a).property)).left
  have hraw_spec : ∀ a, ∃ hf : raw a ≠ 0, modLM ord hf = (e a).val := fun a =>
    (Classical.choose_spec (hB_mem (e a).val (e a).property)).right
  have hraw_ne : ∀ a, raw a ≠ 0 := fun a => (hraw_spec a).choose
  have hraw_lm : ∀ a, modLM ord (hraw_ne a) = (e a).val := fun a => (hraw_spec a).choose_spec
  let g : Fin B.card → (Fin m → MvPolynomial (Fin n) K) := fun a =>
    (MvPolynomial.monomial (0 : Fin n →₀ ℕ) (modLC ord (hraw_ne a))⁻¹ : MvPolynomial (Fin n) K) •
      raw a
  have hg_spec : ∀ a, ∃ hne : g a ≠ 0,
      modLM ord hne = (e a).val ∧ modLC ord hne = 1 := fun a => by
    have hinv : (modLC ord (hraw_ne a))⁻¹ ≠ 0 := inv_ne_zero (modLC_ne_zero ord (hraw_ne a))
    obtain ⟨hne, hlm, hlc⟩ := modLM_monomial_smul ord 0 hinv (hraw_ne a)
    refine ⟨hne, ?_, ?_⟩
    · rw [hlm, zero_add, hraw_lm a]
    · rw [hlc, inv_mul_cancel₀ (modLC_ne_zero ord (hraw_ne a))]
  refine
    { s := B.card
      g := g
      mem := fun a => N.smul_mem _ (hraw_mem a)
      ne_zero := fun a => (hg_spec a).choose
      monic := fun a => (hg_spec a).choose_spec.right
      divides := fun f hfN hf => ?_ }
  have hmemA : (modLM ord hf).exp ∈ A (modLM ord hf).idx := ⟨f, hfN, hf, rfl⟩
  have hpwo : (A (modLM ord hf).idx).IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  obtain ⟨β, hβ_le, hβ_min⟩ := hpwo.exists_le_minimal hmemA
  have hβ_in_B : (⟨β, (modLM ord hf).idx⟩ : ModMono n m) ∈ B := by
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Set.Finite.mem_toFinset]
    exact ⟨(modLM ord hf).idx, β, hβ_min, rfl⟩
  let a : Fin B.card := e.symm ⟨⟨β, (modLM ord hf).idx⟩, hβ_in_B⟩
  have ha_lm : modLM ord (hg_spec a).choose = ⟨β, (modLM ord hf).idx⟩ := by
    rw [(hg_spec a).choose_spec.left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨⟨β, (modLM ord hf).idx⟩, hβ_in_B⟩)
  exact ⟨a, by rw [ha_lm], by rw [ha_lm]; exact hβ_le⟩

/-- Reindex a Gröbner basis along a permutation `σ : Equiv.Perm (Fin G.s)`. -/
private noncomputable def GroebnerBasis.reindex {K : Type u} [Field K] {n m : ℕ}
    {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) (σ : Equiv.Perm (Fin G.s)) : GroebnerBasis ord N where
  s := G.s
  g a := G.g (σ a)
  mem a := G.mem (σ a)
  ne_zero a := G.ne_zero (σ a)
  monic a := G.monic (σ a)
  divides f hfN hf := by
    obtain ⟨a, hidx, hexp⟩ := G.divides f hfN hf
    refine ⟨σ.symm a, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hidx
    · simpa only [Equiv.apply_symm_apply] using hexp

/-- Division representation for every element `f ∈ N` with respect to a monic Gröbner basis `G`,
keeping all quotient terms bounded by `modLM ord hf`. -/
private theorem groebner_repr {K : Type u} [Field K] {n m : ℕ}
    {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) :
    ∀ f ∈ N, ∃ q : Fin G.s → MvPolynomial (Fin n) K,
      (∑ a : Fin G.s, q a • G.g a = f) ∧
      (∀ (hf : f ≠ 0) (a : Fin G.s) (γ : Fin n →₀ ℕ),
        γ ∈ (q a).support →
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩
            (modLM ord hf)) ∧
      (f = 0 → q = 0) := by
  have hmain : ∀ (p : ModMono n m) (f : Fin m → MvPolynomial (Fin n) K),
      f ∈ N → (hf : f ≠ 0) → modLM ord hf = p →
      ∃ q : Fin G.s → MvPolynomial (Fin n) K,
        (∑ a : Fin G.s, q a • G.g a = f) ∧
        (∀ (a : Fin G.s) (γ : Fin n →₀ ℕ), γ ∈ (q a).support →
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩ p) := by
    intro p
    induction p using ord.wf.induction with
    | h p ih =>
    intro f hfN hf hlm_p
    let _ := ord.lin
    obtain ⟨a₀, hidx, hexp⟩ := G.divides f hfN hf
    let δ : Fin n →₀ ℕ := p.exp - (modLM ord (G.ne_zero a₀)).exp
    have hδ_add : δ + (modLM ord (G.ne_zero a₀)).exp = p.exp :=
      Finsupp.ext fun j => Nat.sub_add_cancel (hlm_p ▸ hexp j)
    let c : K := modLC ord hf
    have hc : c ≠ 0 := modLC_ne_zero ord hf
    let t : MvPolynomial (Fin n) K := MvPolynomial.monomial δ c
    let f' : Fin m → MvPolynomial (Fin n) K := f - t • G.g a₀
    have hf'N : f' ∈ N := N.sub_mem hfN (N.smul_mem t (G.mem a₀))
    obtain ⟨htg_ne, htg_lm, htg_lc⟩ := modLM_monomial_smul ord δ hc (G.ne_zero a₀)
    have htg_lm' : modLM ord htg_ne = p := by
      rw [htg_lm]
      exact ModMono.ext hδ_add (by rw [hidx, hlm_p])
    have htg_lc' : modLC ord htg_ne = c := by
      rw [htg_lc, G.monic a₀, mul_one]
    have hsum_single :
        ∑ b : Fin G.s, (Pi.single a₀ t : Fin G.s → MvPolynomial (Fin n) K) b • G.g b =
          t • G.g a₀ := by
      rw [Finset.sum_eq_single a₀]
      · rw [Pi.single_eq_same]
      · exact fun b _ hba => by rw [Pi.single_eq_of_ne hba, zero_smul]
      · exact fun h => absurd (Finset.mem_univ a₀) h
    have hsingle_le : ∀ {a : Fin G.s} {γ : Fin n →₀ ℕ},
        (⟨γ, a⟩ : ModMono n G.s) ∈ modSupport (Pi.single a₀ t) →
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩ p := by
      intro a γ hmem
      have heq := Finset.mem_singleton.mp (modSupport_single_monomial_subset a₀ δ c hmem)
      cases heq
      have hpeq : (⟨δ + (modLM ord (G.ne_zero a₀)).exp, (modLM ord (G.ne_zero a₀)).idx⟩ :
          ModMono n m) = p := ModMono.ext hδ_add (by rw [hidx, hlm_p])
      rw [hpeq]
    by_cases hf'0 : f' = 0
    · refine ⟨Pi.single a₀ t, hsum_single.trans (sub_eq_zero.mp hf'0).symm, ?_⟩
      intro a γ hγ
      exact hsingle_le ((mem_modSupport _ _).mpr (MvPolynomial.mem_support_iff.mp hγ))
    · have hlt : ord.lin.lt (modLM ord hf'0) p := by
        rw [← hlm_p]
        exact modLM_sub_lt_of_eq ord hf htg_ne (hlm_p.trans htg_lm'.symm) htg_lc'.symm hf'0
      obtain ⟨q', hq'_sum, hq'_bd⟩ := ih (modLM ord hf'0) hlt f' hf'N hf'0 rfl
      refine ⟨q' + Pi.single a₀ t, ?_, ?_⟩
      · simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hq'_sum, hsum_single]
        exact sub_add_cancel f (t • G.g a₀)
      · intro a γ hγ
        have hmem : (⟨γ, a⟩ : ModMono n G.s) ∈ modSupport (q' + Pi.single a₀ t) :=
          (mem_modSupport _ _).mpr (MvPolynomial.mem_support_iff.mp hγ)
        rcases Finset.mem_union.mp (modSupport_add_subset q' (Pi.single a₀ t) hmem) with h1 | h2
        · have hγ1 : γ ∈ (q' a).support :=
            MvPolynomial.mem_support_iff.mpr ((mem_modSupport q' ⟨γ, a⟩).mp h1)
          exact le_of_lt (lt_of_le_of_lt (hq'_bd a γ hγ1) hlt)
        · exact hsingle_le h2
  intro f hfN
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, by simp, fun hf => absurd rfl hf, fun _ => rfl⟩
  · obtain ⟨q, hsum, hbd⟩ := hmain (modLM ord hf0) f hfN hf0 rfl
    exact ⟨q, hsum, fun _ a γ hγ => hbd a γ hγ, fun h => absurd h hf0⟩

/-- Linear map `u ↦ ∑ a, u a • G.g a` induced by a Gröbner basis `G`. -/
private noncomputable def gbEvalMap {K : Type u} [Field K] {n m : ℕ} {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) :
    (Fin G.s → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K]
      (Fin m → MvPolynomial (Fin n) K) where
  toFun u := ∑ a : Fin G.s, u a • G.g a
  map_add' u v := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp_rw [Pi.smul_apply, smul_assoc, Finset.smul_sum]; rfl

private theorem range_gbEvalMap {K : Type u} [Field K] {n m : ℕ} {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) :
    LinearMap.range (gbEvalMap G) = N := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change (∑ a : Fin G.s, u a • G.g a) ∈ N
    exact Submodule.sum_mem N fun a _ => N.smul_mem (u a) (G.mem a)
  · intro f hfN
    obtain ⟨q, hsum, _, _⟩ := groebner_repr G f hfN
    exact ⟨q, hsum⟩

/-- Helper: unique top-monomial contribution in `(u a • G.g a) i` when `(γ, a) = modLM ord' hu`. -/
private theorem coeff_smul_gb_at_lead {K : Type u} [Field K] {n m : ℕ}
    {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) {u : Fin G.s → MvPolynomial (Fin n) K} (hu : u ≠ 0) :
    let lt_g : Fin G.s → ModMono n m := fun a => modLM ord (G.ne_zero a)
    let ord' := schreyerOrder ord lt_g
    let a := (modLM ord' hu).idx
    let γ := (modLM ord' hu).exp
    ((u a • G.g a) (lt_g a).idx).coeff (γ + (lt_g a).exp) = modLC ord' hu := by
  intro lt_g ord' a γ
  let _ := ord.lin
  change (u a * G.g a (lt_g a).idx).coeff (γ + (lt_g a).exp) = (u a).coeff γ
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (γ, (lt_g a).exp)]
  · have hmon : (G.g a (lt_g a).idx).coeff (lt_g a).exp = 1 := G.monic a
    rw [hmon, mul_one]
  · rintro ⟨β, β'⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    by_cases h1 : (u a).coeff β = 0
    · rw [h1, zero_mul]
    · by_cases h2 : (G.g a (lt_g a).idx).coeff β' = 0
      · rw [h2, mul_zero]
      · exfalso
        have hβ_le : ord'.lin.le ⟨β, a⟩ ⟨γ, a⟩ :=
          le_modLM ord' hu ((mem_modSupport u ⟨β, a⟩).mpr h1)
        have hβ_ord : ord.lin.le ⟨β + (lt_g a).exp, (lt_g a).idx⟩
            ⟨γ + (lt_g a).exp, (lt_g a).idx⟩ := by
          rcases (schreyerOrder_le_iff ord lt_g ⟨β, a⟩ ⟨γ, a⟩).mp hβ_le with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq
        have hβ'_le : ord.lin.le ⟨β', (lt_g a).idx⟩ ⟨(lt_g a).exp, (lt_g a).idx⟩ :=
          le_modLM ord (G.ne_zero a) ((mem_modSupport (G.g a) ⟨β', (lt_g a).idx⟩).mpr h2)
        have hβ_eq : β = γ := by
          by_contra hβne
          have hβ_lt : ord.lin.lt ⟨β + (lt_g a).exp, (lt_g a).idx⟩
              ⟨γ + (lt_g a).exp, (lt_g a).idx⟩ := by
            refine lt_of_le_of_ne hβ_ord fun heq => hβne ?_
            exact add_right_cancel (congrArg ModMono.exp heq)
          have hlt2 : ord.lin.lt ⟨β + β', (lt_g a).idx⟩ ⟨γ + (lt_g a).exp, (lt_g a).idx⟩ :=
            lt_of_le_of_lt (ord.add_le β hβ'_le) hβ_lt
          rw [hmem] at hlt2
          exact lt_irrefl _ hlt2
        subst hβ_eq
        have hβ'_eq : β' = (lt_g a).exp := add_left_cancel hmem
        exact hne (Prod.ext rfl hβ'_eq)
  · intro h
    exfalso
    apply h
    rw [Finset.mem_antidiagonal]

/-- **F.-O. Schreyer's Syzygy Theorem (1980):** given a monic Gröbner basis `G` of `N` whose
leading exponents vanish on coordinates `< k` and (if `k < n`) are antitone on coordinate `k`,
the divided S-syzygies form a monic Gröbner basis of `ker (gbEvalMap G)` with respect to
`schreyerOrder ord lt_g`, whose leading exponents vanish on all coordinates `< k + 1`. -/
private noncomputable def schreyerGroebnerBasis {K : Type u} [Field K] {n m : ℕ}
    {ord : AdmissibleModOrder n m}
    {N : Submodule (MvPolynomial (Fin n) K) (Fin m → MvPolynomial (Fin n) K)}
    (G : GroebnerBasis ord N) (k : ℕ) (hk : k < n)
    (hvan : ∀ (a : Fin G.s) (j : Fin n), j.val < k → (modLM ord (G.ne_zero a)).exp j = 0)
    (hanti : ∀ a b : Fin G.s, a ≤ b →
      (modLM ord (G.ne_zero b)).exp ⟨k, hk⟩ ≤ (modLM ord (G.ne_zero a)).exp ⟨k, hk⟩) :
    let lt_g : Fin G.s → ModMono n m := fun a => modLM ord (G.ne_zero a)
    let ord' := schreyerOrder ord lt_g
    { G' : GroebnerBasis ord' (LinearMap.ker (gbEvalMap G)) //
      ∀ (c : Fin G'.s) (j : Fin n), j.val < k + 1 →
        (modLM ord' (G'.ne_zero c)).exp j = 0 } := by
  intro lt_g ord'
  let _ := ord.lin
  let pairs : Finset (Fin G.s × Fin G.s) :=
    Finset.univ.filter fun p => p.fst < p.snd ∧ (lt_g p.fst).idx = (lt_g p.snd).idx
  let e : Fin pairs.card ≃ pairs := pairs.equivFin.symm
  -- Build one Schreyer syzygy `σ_{a, b}` for each valid pair `(a, b) ∈ pairs`:
  have hsyz : ∀ p ∈ pairs,
      ∃ σ : Fin G.s → MvPolynomial (Fin n) K,
        σ ∈ LinearMap.ker (gbEvalMap G) ∧
        ∃ hne : σ ≠ 0,
          modLM ord' hne = ⟨((lt_g p.fst).exp ⊔ (lt_g p.snd).exp) - (lt_g p.fst).exp, p.fst⟩ ∧
          modLC ord' hne = 1 := by
    rintro ⟨a, b⟩ hp
    have hp' := (Finset.mem_filter.mp hp).right
    have hab : a < b := hp'.left
    have hi : (lt_g a).idx = (lt_g b).idx := hp'.right
    let μ : Fin n →₀ ℕ := (lt_g a).exp ⊔ (lt_g b).exp
    let δa : Fin n →₀ ℕ := μ - (lt_g a).exp
    let δb : Fin n →₀ ℕ := μ - (lt_g b).exp
    have hδa_add : δa + (lt_g a).exp = μ :=
      Finsupp.ext fun j => Nat.sub_add_cancel (le_sup_left (a := (lt_g a).exp j))
    have hδb_add : δb + (lt_g b).exp = μ :=
      Finsupp.ext fun j => Nat.sub_add_cancel (le_sup_right (b := (lt_g b).exp j))
    let ma : MvPolynomial (Fin n) K := MvPolynomial.monomial δa (1 : K)
    let mb : MvPolynomial (Fin n) K := MvPolynomial.monomial δb (1 : K)
    let h_ab : Fin m → MvPolynomial (Fin n) K := ma • G.g a - mb • G.g b
    have hh_mem : h_ab ∈ N :=
      N.sub_mem (N.smul_mem ma (G.mem a)) (N.smul_mem mb (G.mem b))
    obtain ⟨q, hq_sum, hq_bd, hq_zero⟩ := groebner_repr G h_ab hh_mem
    have hq_strict : ∀ (c : Fin G.s) (γ : Fin n →₀ ℕ), γ ∈ (q c).support →
        ord.lin.lt ⟨γ + (lt_g c).exp, (lt_g c).idx⟩ ⟨μ, (lt_g a).idx⟩ := by
      intro c γ hγ
      by_cases hh0 : h_ab = 0
      · rw [hq_zero hh0, Pi.zero_apply, MvPolynomial.support_zero] at hγ
        exact absurd hγ (Finset.notMem_empty γ)
      · obtain ⟨ha_ne, ha_lm, ha_lc⟩ :=
          modLM_monomial_smul ord δa (one_ne_zero (α := K)) (G.ne_zero a)
        obtain ⟨hb_ne, hb_lm, hb_lc⟩ :=
          modLM_monomial_smul ord δb (one_ne_zero (α := K)) (G.ne_zero b)
        have ha_lm' : modLM ord ha_ne = ⟨μ, (lt_g a).idx⟩ := by
          rw [ha_lm]; exact ModMono.ext hδa_add rfl
        have hb_lm' : modLM ord hb_ne = ⟨μ, (lt_g a).idx⟩ := by
          rw [hb_lm]; exact ModMono.ext hδb_add hi.symm
        have ha_lc' : modLC ord ha_ne = 1 := by rw [ha_lc, G.monic a, mul_one]
        have hb_lc' : modLC ord hb_ne = 1 := by rw [hb_lc, G.monic b, mul_one]
        have hlt_h : ord.lin.lt (modLM ord hh0) ⟨μ, (lt_g a).idx⟩ := by
          rw [← ha_lm']
          exact modLM_sub_lt_of_eq ord ha_ne hb_ne (ha_lm'.trans hb_lm'.symm)
            (ha_lc'.trans hb_lc'.symm) hh0
        exact lt_of_le_of_lt (hq_bd hh0 c γ hγ) hlt_h
    let σ : Fin G.s → MvPolynomial (Fin n) K := Pi.single a ma - Pi.single b mb - q
    have hσ_ker : σ ∈ LinearMap.ker (gbEvalMap G) := by
      rw [LinearMap.mem_ker]
      change ∑ c : Fin G.s, σ c • G.g c = 0
      simp only [σ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hq_sum]
      have hs1 : ∑ c : Fin G.s, (Pi.single a ma : Fin G.s → MvPolynomial (Fin n) K) c • G.g c =
          ma • G.g a := by
        rw [Finset.sum_eq_single a]
        · rw [Pi.single_eq_same]
        · intro c _ hca; rw [Pi.single_eq_of_ne hca, zero_smul]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hs2 : ∑ c : Fin G.s, (Pi.single b mb : Fin G.s → MvPolynomial (Fin n) K) c • G.g c =
          mb • G.g b := by
        rw [Finset.sum_eq_single b]
        · rw [Pi.single_eq_same]
        · intro c _ hcb; rw [Pi.single_eq_of_ne hcb, zero_smul]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hs1, hs2, sub_self]
    have hqa0 : (q a).coeff δa = 0 := by
      by_contra hnz
      have hlt := hq_strict a δa (MvPolynomial.mem_support_iff.mpr hnz)
      rw [hδa_add] at hlt
      exact lt_irrefl _ hlt
    have hσ_coeff : (σ a).coeff δa = 1 := by
      simp only [σ, ma, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hab), MvPolynomial.coeff_monomial,
        ↓reduceIte, sub_zero, hqa0]
    have hmem_lead : (⟨δa, a⟩ : ModMono n G.s) ∈ modSupport σ := by
      rw [mem_modSupport, hσ_coeff]; exact one_ne_zero
    have hne : σ ≠ 0 := (modSupport_nonempty_iff σ).mp ⟨_, hmem_lead⟩
    have hlm : modLM ord' hne = ⟨δa, a⟩ := by
      refine modLM_eq_of_mem_of_le ord' hne hmem_lead fun r hr => ?_
      rcases Finset.mem_union.mp (modSupport_sub_subset _ q hr) with h12 | hq_mem
      · rcases Finset.mem_union.mp (modSupport_sub_subset _ _ h12) with h1 | h2
        · have heq := Finset.mem_singleton.mp (modSupport_single_monomial_subset a δa (1 : K) h1)
          rw [heq]; exact ord'.lin.le_refl _
        · have heq := Finset.mem_singleton.mp (modSupport_single_monomial_subset b δb (1 : K) h2)
          rw [heq, schreyerOrder_le_iff]
          exact Or.inr ⟨ModMono.ext (hδb_add.trans hδa_add.symm) hi.symm, le_of_lt hab⟩
      · rw [schreyerOrder_le_iff]
        left
        have hlt := hq_strict r.idx r.exp
          (MvPolynomial.mem_support_iff.mpr ((mem_modSupport q r).mp hq_mem))
        simpa only [hδa_add] using hlt
    refine ⟨σ, hσ_ker, hne, hlm, ?_⟩
    unfold modLC
    rw [hlm]
    exact hσ_coeff
  let g' : Fin pairs.card → (Fin G.s → MvPolynomial (Fin n) K) := fun c =>
    Classical.choose (hsyz (e c).val (e c).property)
  have hg'_spec : ∀ c : Fin pairs.card,
      g' c ∈ LinearMap.ker (gbEvalMap G) ∧
      ∃ hne : g' c ≠ 0,
        modLM ord' hne =
          ⟨((lt_g (e c).val.fst).exp ⊔ (lt_g (e c).val.snd).exp) - (lt_g (e c).val.fst).exp,
            (e c).val.fst⟩ ∧
        modLC ord' hne = 1 := fun c =>
    Classical.choose_spec (hsyz (e c).val (e c).property)
  have hdiv : ∀ u ∈ LinearMap.ker (gbEvalMap G), ∀ hu : u ≠ 0,
      ∃ c : Fin pairs.card,
        (modLM ord' (hg'_spec c).right.choose).idx = (modLM ord' hu).idx ∧
        (modLM ord' (hg'_spec c).right.choose).exp ≤ (modLM ord' hu).exp := by
    intro u hu_ker hu
    let a := (modLM ord' hu).idx
    let γ := (modLM ord' hu).exp
    have hsum0 : ∑ c : Fin G.s, u c • G.g c = 0 := LinearMap.mem_ker.mp hu_ker
    have hcoeff0 : ∑ c : Fin G.s,
        ((u c • G.g c) (lt_g a).idx).coeff (γ + (lt_g a).exp) = 0 := by
      have h1 := congrArg (fun f : Fin m → MvPolynomial (Fin n) K =>
        MvPolynomial.coeffAddMonoidHom (γ + (lt_g a).exp) (f (lt_g a).idx)) hsum0
      simp only [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at h1
      exact h1
    have ha_nz : ((u a • G.g a) (lt_g a).idx).coeff (γ + (lt_g a).exp) ≠ 0 := by
      rw [coeff_smul_gb_at_lead G hu]
      exact modLC_ne_zero ord' hu
    have hex_b : ∃ b : Fin G.s, b ≠ a ∧
        ((u b • G.g b) (lt_g a).idx).coeff (γ + (lt_g a).exp) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      rw [Finset.sum_eq_single a (fun b _ hba => hnone b hba)
        (fun h => absurd (Finset.mem_univ a) h)] at hcoeff0
      exact ha_nz hcoeff0
    obtain ⟨b, hba, hb_nz⟩ := hex_b
    change (u b * G.g b (lt_g a).idx).coeff (γ + (lt_g a).exp) ≠ 0 at hb_nz
    rw [MvPolynomial.coeff_mul] at hb_nz
    have hex_pair : ∃ x ∈ Finset.antidiagonal (γ + (lt_g a).exp),
        (u b).coeff x.fst * (G.g b (lt_g a).idx).coeff x.snd ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hb_nz (Finset.sum_eq_zero hall)
    obtain ⟨⟨β, β'⟩, hanti_mem, hprod_nz⟩ := hex_pair
    rw [Finset.mem_antidiagonal] at hanti_mem
    have hβ_nz : (u b).coeff β ≠ 0 := left_ne_zero_of_mul hprod_nz
    have hβ'_nz : (G.g b (lt_g a).idx).coeff β' ≠ 0 := right_ne_zero_of_mul hprod_nz
    have hle1 : ord'.lin.le ⟨β, b⟩ ⟨γ, a⟩ :=
      le_modLM ord' hu ((mem_modSupport u ⟨β, b⟩).mpr hβ_nz)
    have hle2 : ord.lin.le ⟨β', (lt_g a).idx⟩ (lt_g b) :=
      le_modLM ord (G.ne_zero b) ((mem_modSupport (G.g b) ⟨β', (lt_g a).idx⟩).mpr hβ'_nz)
    have hle2_add : ord.lin.le ⟨γ + (lt_g a).exp, (lt_g a).idx⟩
        ⟨β + (lt_g b).exp, (lt_g b).idx⟩ := by
      have h := ord.add_le β hle2
      simpa only [hanti_mem] using h
    rcases (schreyerOrder_le_iff ord lt_g ⟨β, b⟩ ⟨γ, a⟩).mp hle1 with hlt_bad | ⟨heq_key, hba_le⟩
    · exact absurd (lt_of_lt_of_le hlt_bad hle2_add) (lt_irrefl _)
    · have hab : a < b := lt_of_le_of_ne hba_le (Ne.symm hba)
      have hi : (lt_g a).idx = (lt_g b).idx := (congrArg ModMono.idx heq_key).symm
      have hp_in : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hi⟩
      let c : Fin pairs.card := e.symm ⟨(a, b), hp_in⟩
      have hec : (e c).val = (a, b) :=
        congrArg Subtype.val (e.apply_symm_apply ⟨(a, b), hp_in⟩)
      have hlm_c : modLM ord' (hg'_spec c).right.choose =
          ⟨((lt_g a).exp ⊔ (lt_g b).exp) - (lt_g a).exp, a⟩ :=
        (hg'_spec c).right.choose_spec.left.trans (by rw [hec])
      refine ⟨c, by rw [hlm_c], ?_⟩
      rw [hlm_c]
      intro j
      have hexp_eq : β + (lt_g b).exp = γ + (lt_g a).exp := congrArg ModMono.exp heq_key
      have h1 : (lt_g a).exp j ≤ γ j + (lt_g a).exp j := Nat.le_add_left _ _
      have h2 : (lt_g b).exp j ≤ γ j + (lt_g a).exp j := by
        rw [← add_apply, ← hexp_eq, add_apply]
        exact Nat.le_add_left _ _
      have hsup : ((lt_g a).exp ⊔ (lt_g b).exp) j ≤ γ j + (lt_g a).exp j := max_le h1 h2
      exact Nat.sub_le_of_le_add hsup
  refine ⟨
    { s := pairs.card
      g := g'
      mem := fun c => (hg'_spec c).left
      ne_zero := fun c => (hg'_spec c).right.choose
      monic := fun c => (hg'_spec c).right.choose_spec.right
      divides := hdiv }, ?_⟩
  intro c j hj
  rw [(hg'_spec c).right.choose_spec.left]
  have hp := (Finset.mem_filter.mp (e c).property).right
  have hab : (e c).val.fst < (e c).val.snd := hp.left
  change max ((lt_g (e c).val.fst).exp j) ((lt_g (e c).val.snd).exp j) -
      (lt_g (e c).val.fst).exp j = 0
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
  · rw [hvan _ j hlt, hvan _ j hlt, max_self, Nat.sub_self]
  · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
    subst hj_eq
    have hle := hanti _ _ (le_of_lt hab)
    rw [max_eq_left hle, Nat.sub_self]

/-- Degree-`n` complement pruning: if every generator in a monic Gröbner basis of `ker f` has
exponent `0`, restricting `f` to the complementary free coordinates yields an injective map with
the exact same range. -/
private theorem prune_zero_exp_kernel {K : Type u} [Field K] {n m : ℕ}
    {T : Type v} [AddCommGroup T] [Module (MvPolynomial (Fin n) K) T]
    (f : (Fin m → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K] T)
    (ord : AdmissibleModOrder n m)
    (G : GroebnerBasis ord (LinearMap.ker f))
    (hzero : ∀ a : Fin G.s, (modLM ord (G.ne_zero a)).exp = 0) :
    ∃ (m' : ℕ) (f' : (Fin m' → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K] T),
      Function.Injective f' ∧ LinearMap.range f' = LinearMap.range f := by
  let S := MvPolynomial (Fin n) K
  let I : Finset (Fin m) := Finset.univ.image fun a : Fin G.s => (modLM ord (G.ne_zero a)).idx
  let J : Finset (Fin m) := Finset.univ \ I
  let eJ : Fin J.card ≃ J := J.equivFin.symm
  let ι : (Fin J.card → S) →ₗ[S] (Fin m → S) :=
    { toFun := fun u i => if hi : i ∈ J then u (eJ.symm ⟨i, hi⟩) else 0
      map_add' := fun u v => funext fun i => by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hι_inj : Function.Injective ι := fun u v huv => funext fun k => by
    simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, (eJ k).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply] using congrFun huv (eJ k).val
  refine ⟨J.card, f.comp ι, ?_, ?_⟩
  · -- Injectivity of `f ∘ ι`:
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    by_contra hu_ne
    have hιu_ne : ι u ≠ 0 := fun h0 => hu_ne (hι_inj (h0.trans (map_zero ι).symm))
    obtain ⟨a, hidx, _⟩ := G.divides (ι u) (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu)) hιu_ne
    have hi_not_J : (modLM ord hιu_ne).idx ∉ J := fun hJ =>
      (Finset.mem_sdiff.mp hJ).right (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hidx⟩)
    have h0 : (ι u) (modLM ord hιu_ne).idx = 0 :=
      dite_eq_right fun h => absurd h hi_not_J
    have hnz : ((ι u) (modLM ord hιu_ne).idx).coeff (modLM ord hιu_ne).exp ≠ 0 :=
      modLC_ne_zero ord hιu_ne
    rw [h0, AddMonoidAlgebra.coeff_zero] at hnz
    exact hnz rfl
  · -- Equality of ranges `range (f ∘ ι) = range f`:
    apply le_antisymm
    · exact fun _ ⟨u, hu⟩ => ⟨ι u, hu⟩
    · let SI (v : Fin m → S) : Finset (ModMono n m) := (modSupport v).filter fun q => q.idx ∈ I
      have hzero_of_empty : ∀ (v : Fin m → S), ¬ (SI v).Nonempty → ∀ i ∈ I, v i = 0 :=
        fun v hne i hi => MvPolynomial.ext _ _ fun α => by
          rw [AddMonoidAlgebra.coeff_zero]
          by_contra hnz
          exact hne ⟨⟨α, i⟩, Finset.mem_filter.mpr ⟨(mem_modSupport v ⟨α, i⟩).mpr hnz, hi⟩⟩
      let _ := ord.lin
      have hred : ∀ (p : ModMono n m) (v : Fin m → S) (hSI : (SI v).Nonempty),
          (SI v).max' hSI = p →
          ∃ w : Fin m → S, (∀ i ∈ I, w i = 0) ∧ v - w ∈ LinearMap.ker f := by
        intro p
        induction p using ord.wf.induction with
        | h p ih =>
        intro v hSI hmax
        obtain ⟨hp_sup, hp_I⟩ := Finset.mem_filter.mp (hmax ▸ Finset.max'_mem (SI v) hSI)
        obtain ⟨a, _, ha_idx⟩ := Finset.mem_image.mp hp_I
        let c : K := (v p.idx).coeff p.exp
        have hc : c ≠ 0 := (mem_modSupport v p).mp hp_sup
        let t : S := MvPolynomial.monomial p.exp c
        let v' : Fin m → S := v - t • G.g a
        obtain ⟨htg_ne, htg_lm, htg_lc⟩ := modLM_monomial_smul ord p.exp hc (G.ne_zero a)
        have htg_lm' : modLM ord htg_ne = p := by
          rw [htg_lm, hzero a, add_zero]
          exact ModMono.ext rfl ha_idx
        have hp_not : p ∉ modSupport v' := by
          rw [mem_modSupport, not_not]
          change (v p.idx - (t • G.g a) p.idx).coeff p.exp = 0
          have h1 : ((t • G.g a) p.idx).coeff p.exp = c := by
            have hlc : modLC ord htg_ne = ((t • G.g a) p.idx).coeff p.exp := by
              unfold modLC
              rw [htg_lm']
            rw [← hlc, htg_lc, G.monic a, mul_one]
          rw [AddMonoidAlgebra.coeff_sub, sub_apply, h1, sub_self]
        have hv'_lt : ∀ q ∈ modSupport v', q.idx ∈ I → ord.lin.lt q p := fun q hq hqI => by
          refine lt_of_le_of_ne ?_ (fun h => hp_not (h ▸ hq))
          rcases Finset.mem_union.mp (modSupport_sub_subset v (t • G.g a) hq) with h1 | h2
          · exact hmax ▸ Finset.le_max' (SI v) q (Finset.mem_filter.mpr ⟨h1, hqI⟩)
          · rw [← htg_lm']
            exact le_modLM ord htg_ne h2
        by_cases hSI' : (SI v').Nonempty
        · let p' : ModMono n m := (SI v').max' hSI'
          have hp'_mem := Finset.mem_filter.mp (Finset.max'_mem (SI v') hSI')
          obtain ⟨w, hwI, hvw⟩ := ih p' (hv'_lt p' hp'_mem.left hp'_mem.right) v' hSI' rfl
          refine ⟨w, hwI, ?_⟩
          rw [show v - w = (v - t • G.g a - w) + t • G.g a by abel]
          exact Submodule.add_mem _ hvw (Submodule.smul_mem _ t (G.mem a))
        · refine ⟨v', hzero_of_empty v' hSI', ?_⟩
          rw [sub_sub_cancel]
          exact Submodule.smul_mem _ t (G.mem a)
      rintro _ ⟨v, rfl⟩
      obtain ⟨w, hwI, hvw⟩ : ∃ w : Fin m → S, (∀ i ∈ I, w i = 0) ∧ v - w ∈ LinearMap.ker f :=
        if hSI : (SI v).Nonempty then hred ((SI v).max' hSI) v hSI rfl
        else ⟨v, hzero_of_empty v hSI, sub_self v ▸ Submodule.zero_mem _⟩
      refine ⟨fun k => w (eJ k).val, ?_⟩
      have hιw : ι (fun k => w (eJ k).val) = w := funext fun i => by
        dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hiJ : i ∈ J
        · simp only [hiJ, ↓reduceDIte, Equiv.apply_symm_apply]
        · simp only [hiJ, ↓reduceDIte]
          exact (hwI i (not_not.mp fun h => hiJ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩))).symm
      change f (ι (fun k => w (eJ k).val)) = f v
      rw [hιw]
      exact (sub_eq_zero.mp ((map_sub f v w).symm.trans (LinearMap.mem_ker.mp hvw))).symm

/-- Transport an `AdmissibleModOrder` across a rank equality `m₁ = m₂`. -/
private noncomputable def transportAdmissibleModOrder {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (ord : AdmissibleModOrder n m₁) : AdmissibleModOrder n m₂ :=
  match m₂, h with
  | _, rfl => ord

/-- Transport a `GroebnerBasis` across a rank equality `m₁ = m₂` and submodule equality. -/
private noncomputable def transportGroebnerBasis {K : Type u} [Field K] {n m₁ m₂ : ℕ}
    (h : m₁ = m₂) (ord : AdmissibleModOrder n m₁)
    {N₁ : Submodule (MvPolynomial (Fin n) K) (Fin m₁ → MvPolynomial (Fin n) K)}
    {N₂ : Submodule (MvPolynomial (Fin n) K) (Fin m₂ → MvPolynomial (Fin n) K)}
    (hN : N₁.map (LinearEquiv.funCongrLeft (MvPolynomial (Fin n) K)
      (MvPolynomial (Fin n) K) (finCongr h.symm)).toLinearMap = N₂)
    (G : GroebnerBasis ord N₁) :
    { G' : GroebnerBasis (transportAdmissibleModOrder h ord) N₂ //
      ∀ (a : Fin G'.s) (j : Fin n), ∃ b : Fin G.s,
        (modLM (transportAdmissibleModOrder h ord) (G'.ne_zero a)).exp j =
          (modLM ord (G.ne_zero b)).exp j } := by
  subst h
  have hN' : N₁ = N₂ := by
    rw [← hN]
    ext x
    simp only [Submodule.mem_map]
    exact ⟨fun hx => ⟨x, hx, funext fun _ => rfl⟩,
      fun ⟨y, hy, hxy⟩ => by convert hy using 1; funext i; exact (congrFun hxy i).symm⟩
  subst hN'
  exact ⟨G, fun a _ => ⟨a, rfl⟩⟩

/-- Partial free resolution state at Schreyer step `k ≤ n`. -/
private structure SchreyerState (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M] (k : ℕ) where
  rk : Fin (k + 1) → ℕ
  aug : (Fin (rk 0) → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K] M
  diff : (j : Fin k) →
    (Fin (rk j.succ) → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K]
    (Fin (rk j.castSucc) → MvPolynomial (Fin n) K)
  aug_surjective : Function.Surjective aug
  exact_zero : ∀ hk : 0 < k, Function.Exact (diff ⟨0, hk⟩) aug
  exact_succ : ∀ (j : ℕ) (hj : j + 1 < k),
    Function.Exact (diff ⟨j + 1, hj⟩) (diff ⟨j, Nat.lt_of_succ_lt hj⟩)
  ord : AdmissibleModOrder n (rk (Fin.last k))
  lastKer : Submodule (MvPolynomial (Fin n) K) (Fin (rk (Fin.last k)) → MvPolynomial (Fin n) K)
  lastKer_zero : ∀ hk : k = 0,
    lastKer = LinearMap.ker (aug.comp (LinearEquiv.funCongrLeft (MvPolynomial (Fin n) K)
      (MvPolynomial (Fin n) K) (finCongr (by subst hk; rfl))).toLinearMap)
  lastKer_pos : ∀ hk : 0 < k,
    lastKer = LinearMap.ker ((diff ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).comp
      (LinearEquiv.funCongrLeft (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
        (finCongr (by
          have h1 : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
            ext; simp [Nat.sub_add_cancel hk]
          rw [h1]))).toLinearMap)
  gb : GroebnerBasis ord lastKer
  vanish : ∀ (a : Fin gb.s) (j : Fin n), j.val < k → (modLM ord (gb.ne_zero a)).exp j = 0

private noncomputable def schreyerBase (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    SchreyerState K n M 0 := by
  let S := MvPolynomial (Fin n) K
  have hfg : (⊤ : Submodule S M).FG := Module.Finite.fg_top
  let t : Finset M := Classical.choose hfg
  have ht : Submodule.span S (t : Set M) = ⊤ := Classical.choose_spec hfg
  let e : Fin t.card ≃ t := t.equivFin.symm
  let aug : (Fin t.card → S) →ₗ[S] M :=
    { toFun := fun u => ∑ i : Fin t.card, u i • (e i).val
      map_add' := fun u v => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp_rw [Pi.smul_apply, smul_assoc, Finset.smul_sum]; rfl }
  have hsurj : Function.Surjective aug := fun m => by
    have hm : m ∈ Submodule.span S (t : Set M) := ht.symm ▸ Submodule.mem_top
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hm
    refine ⟨fun i => c (e i).val, ?_⟩
    change ∑ i : Fin t.card, c (e i).val • (e i).val = m
    rw [← hc]
    refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
      (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
    intro x hx
    refine ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  let ord0 := initialModOrder n t.card
  let G0 := exists_groebnerBasis ord0 (LinearMap.ker aug)
  refine
    { rk := fun _ => t.card
      aug := aug
      diff := Fin.elim0
      aug_surjective := hsurj
      exact_zero := fun h => absurd h (Nat.lt_irrefl 0)
      exact_succ := fun _ h => absurd h (Nat.not_lt_zero _)
      ord := ord0
      lastKer := LinearMap.ker aug
      lastKer_zero := fun _ => by
        ext u
        change aug u = 0 ↔ aug (u ∘ (finCongr rfl)) = 0
        rfl
      lastKer_pos := fun h => absurd h (Nat.lt_irrefl 0)
      gb := G0
      vanish := fun _ _ h => absurd h (Nat.not_lt_zero _) }

private def reindexFun {R : Type u} [Semiring R] {a b : ℕ} (h : a = b) :
    (Fin a → R) ≃ₗ[R] (Fin b → R) :=
  LinearEquiv.funCongrLeft R R (finCongr h.symm)

private theorem exact_conj {R : Type u} [Ring R] {A A' B B' C C' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (eA : A' ≃ₗ[R] A) (eB : B' ≃ₗ[R] B) (eC : C' ≃ₗ[R] C)
    (hex : Function.Exact f g) :
    Function.Exact (eB.symm.toLinearMap.comp (f.comp eA.toLinearMap))
      (eC.symm.toLinearMap.comp (g.comp eB.toLinearMap)) :=
  Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eA.symm) (e₂ := eB.symm) (e₃ := eC.symm)
    (LinearMap.ext fun _ => by simp) (LinearMap.ext fun _ => by simp) hex

private noncomputable def schreyerStep {K : Type u} [Field K] {n : ℕ} {M : Type v}
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M] {k : ℕ}
    (st : SchreyerState K n M k) (hk : k < n) :
    SchreyerState K n M (k + 1) := by
  let S := MvPolynomial (Fin n) K
  let σ : Equiv.Perm (Fin st.gb.s) :=
    Tuple.sortDesc fun a : Fin st.gb.s => (modLM st.ord (st.gb.ne_zero a)).exp ⟨k, hk⟩
  let Gs : GroebnerBasis st.ord st.lastKer := st.gb.reindex σ
  have hvan_s : ∀ (a : Fin Gs.s) (j : Fin n), j.val < k →
      (modLM st.ord (Gs.ne_zero a)).exp j = 0 := fun a j hj => st.vanish (σ a) j hj
  have hanti_s : ∀ a b : Fin Gs.s, a ≤ b →
      (modLM st.ord (Gs.ne_zero b)).exp ⟨k, hk⟩ ≤
        (modLM st.ord (Gs.ne_zero a)).exp ⟨k, hk⟩ := fun a b hab =>
    Tuple.antitone_sortDesc
      (fun c : Fin st.gb.s => (modLM st.ord (st.gb.ne_zero c)).exp ⟨k, hk⟩) hab
  let dLast : (Fin Gs.s → S) →ₗ[S] (Fin (st.rk (Fin.last k)) → S) := gbEvalMap Gs
  have hdLast_range : LinearMap.range dLast = st.lastKer := range_gbEvalMap Gs
  let lt_g : Fin Gs.s → ModMono n (st.rk (Fin.last k)) := fun a => modLM st.ord (Gs.ne_zero a)
  let ord' := schreyerOrder st.ord lt_g
  let next := schreyerGroebnerBasis Gs k hk hvan_s hanti_s
  let rk' : Fin (k + 2) → ℕ := Fin.snoc st.rk Gs.s
  have hrk'_cast : ∀ j : Fin (k + 1), rk' j.castSucc = st.rk j := fun j => Fin.snoc_castSucc _ _ j
  have hrk'_last : rk' (Fin.last (k + 1)) = Gs.s := Fin.snoc_last _ _
  let eCast : ∀ j : Fin (k + 1), (Fin (rk' j.castSucc) → S) ≃ₗ[S] (Fin (st.rk j) → S) := fun j =>
    reindexFun (hrk'_cast j)
  let eLast : (Fin (rk' (Fin.last (k + 1))) → S) ≃ₗ[S] (Fin Gs.s → S) :=
    reindexFun hrk'_last
  let aug' : (Fin (rk' 0) → S) →ₗ[S] M := st.aug.comp (eCast 0).toLinearMap
  let diff' : (j : Fin (k + 1)) → (Fin (rk' j.succ) → S) →ₗ[S] (Fin (rk' j.castSucc) → S) :=
    fun j =>
      if hj : j.val < k then
        let jf : Fin k := ⟨j.val, hj⟩
        have h1 : rk' j.castSucc = st.rk jf.castSucc := by
          have : j.castSucc = jf.castSucc.castSucc := by ext; rfl
          rw [this, hrk'_cast]
        have h2 : rk' j.succ = st.rk jf.succ := by
          have : j.succ = jf.succ.castSucc := by ext; rfl
          rw [this, hrk'_cast]
        (reindexFun h1).symm.toLinearMap.comp ((st.diff jf).comp (reindexFun h2).toLinearMap)
      else
        have hj_lt := j.isLt
        have hj_eq : j = Fin.last k := Fin.ext (by change j.val = k; omega)
        have h1 : rk' j.castSucc = st.rk (Fin.last k) := by
          rw [hj_eq, hrk'_cast]
        have h2 : rk' j.succ = Gs.s := by
          have : j.succ = Fin.last (k + 1) := by rw [hj_eq]; exact Fin.succ_last k
          rw [this, hrk'_last]
        (reindexFun h1).symm.toLinearMap.comp (dLast.comp (reindexFun h2).toLinearMap)
  have hdiff'_last_eq : ∀ u : Fin Gs.s → S,
      diff' ⟨k, Nat.lt_succ_self k⟩ (eLast.symm u) = (eCast (Fin.last k)).symm (dLast u) := by
    intro u
    have hnot : ¬ (k < k) := Nat.lt_irrefl k
    dsimp only [diff']
    simp only [hnot, ↓reduceDIte]
    funext i
    rfl
  have hdiff'_lt : ∀ (j : ℕ) (hj : j < k),
      diff' ⟨j, Nat.lt_succ_of_lt hj⟩ =
        (eCast ⟨j, Nat.lt_succ_of_lt hj⟩).symm.toLinearMap.comp
          ((st.diff ⟨j, hj⟩).comp (eCast ⟨j + 1, Nat.succ_lt_succ hj⟩).toLinearMap) := by
    intro j hj
    apply LinearMap.ext; intro u; funext i
    dsimp only [diff']
    simp only [hj, ↓reduceDIte]
    rfl
  have hlast_succ : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := by ext; rfl
  let lastKer' : Submodule S (Fin (rk' (Fin.last (k + 1))) → S) :=
    LinearMap.ker ((diff' ⟨k, Nat.lt_succ_self k⟩).comp
      (LinearEquiv.funCongrLeft S S (finCongr rfl)).toLinearMap)
  have hker_last : (LinearMap.ker dLast).map
      (LinearEquiv.funCongrLeft S S (finCongr hrk'_last)).toLinearMap = lastKer' := by
    ext w
    simp only [lastKer', Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    have hw : (LinearEquiv.funCongrLeft S S (finCongr rfl) w :
        Fin (rk' (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ) → S) =
        eLast.symm (eLast w) := funext fun _ => rfl
    rw [hw, hdiff'_last_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have heq : eLast (LinearEquiv.funCongrLeft S S (finCongr hrk'_last) u) = u :=
        funext fun _ => rfl
      rw [heq, hu, map_zero]
    · intro h0
      have hd0 : dLast (eLast w) = 0 :=
        (eCast (Fin.last k)).symm.injective (h0.trans (map_zero _).symm)
      exact ⟨eLast w, hd0, funext fun _ => rfl⟩
  let tr := transportGroebnerBasis hrk'_last.symm ord' (by
    simpa only [eq_rec_constant] using hker_last) next.val
  refine
    { rk := rk'
      aug := aug'
      diff := diff'
      aug_surjective := st.aug_surjective.comp (eCast 0).surjective
      exact_zero := fun _ => ?_
      exact_succ := fun j hj => ?_
      ord := transportAdmissibleModOrder hrk'_last.symm ord'
      lastKer := lastKer'
      lastKer_zero := fun h => absurd h (Nat.succ_ne_zero k)
      lastKer_pos := fun _ => rfl
      gb := tr.val
      vanish := fun a j hj => by
        obtain ⟨b, hb⟩ := tr.property a j
        rw [hb]
        exact next.property b j hj }
  · -- `exact_zero`:
    by_cases hk0 : k = 0
    · subst hk0
      have hex0 : Function.Exact dLast
          (st.aug.comp (LinearEquiv.funCongrLeft S S (finCongr rfl)).toLinearMap) := by
        rw [LinearMap.exact_iff, hdLast_range, st.lastKer_zero rfl]
      have hconj := exact_conj eLast (eCast (Fin.last 0)) (LinearEquiv.refl S M) hex0
      have hd_eq : diff' ⟨0, Nat.succ_pos 0⟩ =
          (eCast (Fin.last 0)).symm.toLinearMap.comp (dLast.comp eLast.toLinearMap) := by
        apply LinearMap.ext; intro u; funext i
        have h1 := congrFun (hdiff'_last_eq (eLast u)) i
        rw [LinearEquiv.symm_apply_apply] at h1
        exact h1
      have ha_eq : aug' =
          (LinearEquiv.refl S M).symm.toLinearMap.comp
            ((st.aug.comp (LinearEquiv.funCongrLeft S S (finCongr rfl)).toLinearMap).comp
              (eCast (Fin.last 0)).toLinearMap) := by
        apply LinearMap.ext; intro u; rfl
      rw [hd_eq, ha_eq]
      exact hconj
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hconj := exact_conj (eCast ⟨1, Nat.succ_lt_succ hk_pos⟩)
        (eCast ⟨0, Nat.lt_succ_of_lt hk_pos⟩) (LinearEquiv.refl S M) (st.exact_zero hk_pos)
      rw [hdiff'_lt 0 hk_pos]
      exact hconj
  · -- `exact_succ`:
    by_cases hj_top : j + 1 = k
    · have hk_pos : 0 < k := by omega
      have hsub_eq : (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k) = ⟨j, by omega⟩ :=
        Fin.ext (by change k - 1 = j; omega)
      have hex_top : Function.Exact dLast ((st.diff ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).comp
          (LinearEquiv.funCongrLeft S S (finCongr (by
            have h1 : (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
              ext; simp [Nat.sub_add_cancel hk_pos]
            rw [h1]))).toLinearMap) := by
        rw [LinearMap.exact_iff, hdLast_range, st.lastKer_pos hk_pos]
      let eMid : (Fin (rk' (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)).succ) → S) ≃ₗ[S]
          (Fin (st.rk (Fin.last k)) → S) :=
        reindexFun (by
          have h1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)).succ = (Fin.last k).castSucc := by
            ext; simp [hj_top]
          rw [h1, hrk'_cast])
      let eOut : (Fin (rk' (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)).castSucc) → S) ≃ₗ[S]
          (Fin (st.rk (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc) → S) :=
        reindexFun (by
          have h1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)).castSucc =
              (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).castSucc.castSucc := by
            ext; simp; omega
          rw [h1, hrk'_cast])
      let eIn : (Fin (rk' (⟨j + 1, hj⟩ : Fin (k + 1)).succ) → S) ≃ₗ[S] (Fin Gs.s → S) :=
        reindexFun (by
          have h1 : (⟨j + 1, hj⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := by ext; simp [hj_top]
          rw [h1, hrk'_last])
      have hconj := exact_conj eIn eMid eOut hex_top
      have hd1_eq : diff' ⟨j + 1, hj⟩ =
          eMid.symm.toLinearMap.comp (dLast.comp eIn.toLinearMap) := by
        apply LinearMap.ext; intro u; funext i
        have hnot : ¬ (j + 1 < k) := by omega
        dsimp only [diff']
        simp only [hnot, ↓reduceDIte]
        rfl
      have hd2_eq : diff' ⟨j, Nat.lt_of_succ_lt hj⟩ =
          eOut.symm.toLinearMap.comp (((st.diff ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).comp
            (LinearEquiv.funCongrLeft S S (finCongr (by
              have h1 : (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k).succ = Fin.last k := by
                ext; simp [Nat.sub_add_cancel hk_pos]
              rw [h1]))).toLinearMap).comp eMid.toLinearMap) := by
        apply LinearMap.ext; intro u; funext i
        rw [hdiff'_lt j (by omega)]
        change (st.diff ⟨j, by omega⟩ _) _ =
          (st.diff ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ _) _
        cases hsub_eq
        rfl
      rw [hd1_eq, hd2_eq]
      exact hconj
    · have hj_lt : j + 1 < k := by omega
      have hconj := exact_conj (eCast ⟨j + 2, Nat.succ_lt_succ hj_lt⟩)
        (eCast ⟨j + 1, Nat.lt_succ_of_lt hj_lt⟩)
        (eCast ⟨j, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hj_lt)⟩) (st.exact_succ j hj_lt)
      rw [hdiff'_lt (j + 1) hj_lt, hdiff'_lt j (Nat.lt_of_succ_lt hj_lt)]
      exact hconj

private noncomputable def buildSchreyerState (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    ∀ k : ℕ, k ≤ n → SchreyerState K n M k
  | 0, _ => schreyerBase K n M
  | k + 1, hk => schreyerStep (buildSchreyerState K n M k (Nat.le_of_succ_le hk)) hk

private noncomputable def hilbertSyzygyResolution (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    FiniteFreeResolution (MvPolynomial (Fin n) K) M n := by
  let S := MvPolynomial (Fin n) K
  let st := buildSchreyerState K n M n le_rfl
  have hzero : ∀ a : Fin st.gb.s, (modLM st.ord (st.gb.ne_zero a)).exp = 0 := fun a =>
    Finsupp.ext fun j => st.vanish a j j.isLt
  cases n with
  | zero =>
    let aug0 : (Fin (st.rk (Fin.last 0)) → S) →ₗ[S] M :=
      st.aug.comp (LinearEquiv.funCongrLeft S S (finCongr rfl)).toLinearMap
    have hker : st.lastKer = LinearMap.ker aug0 := st.lastKer_zero rfl
    have hex := prune_zero_exp_kernel aug0 st.ord (hker ▸ st.gb) (by
      intro a; cases hker; exact hzero a)
    let m' := hex.choose
    let aug' := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    have hsurj' : Function.Surjective aug' := by
      rw [← LinearMap.range_eq_top, hspec.right, LinearMap.range_eq_top]
      exact st.aug_surjective.comp (LinearEquiv.funCongrLeft S S (finCongr rfl)).surjective
    exact
      { rk := fun _ => m'
        aug := aug'
        diff := Fin.elim0
        aug_surjective := hsurj'
        exact_zero := fun h => absurd h (Nat.lt_irrefl 0)
        exact_succ := fun _ h => absurd h (Nat.not_lt_zero _)
        top_injective := fun h => absurd h (Nat.lt_irrefl 0)
        aug_injective_of_zero := fun _ => hspec.left }
  | succ d =>
    have hlast_s : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).succ = Fin.last (d + 1) := by ext; rfl
    let eTop : (Fin (st.rk (Fin.last (d + 1))) → S) ≃ₗ[S]
        (Fin (st.rk (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).succ) → S) :=
      LinearEquiv.funCongrLeft S S (finCongr (by rw [hlast_s]))
    let dTop : (Fin (st.rk (Fin.last (d + 1))) → S) →ₗ[S]
        (Fin (st.rk (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc) → S) :=
      (st.diff ⟨d, Nat.lt_succ_self d⟩).comp eTop.toLinearMap
    have hker : st.lastKer = LinearMap.ker dTop := st.lastKer_pos (Nat.succ_pos d)
    have hex := prune_zero_exp_kernel dTop st.ord (hker ▸ st.gb) (by
      intro a; cases hker; exact hzero a)
    let m' := hex.choose
    let dTop' := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    let rk' : Fin (d + 2) → ℕ := fun k =>
      if hk : k.val < d + 1 then st.rk k else m'
    have hrk'_lt : ∀ (k : Fin (d + 2)), k.val < d + 1 → rk' k = st.rk k := fun k hk => by
      simp only [rk', hk, ↓reduceDIte]
    have hrk'_top : rk' (Fin.last (d + 1)) = m' := by
      simp only [rk', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    let eKeep : ∀ (k : Fin (d + 2)), k.val < d + 1 → (Fin (rk' k) → S) ≃ₗ[S] (Fin (st.rk k) → S) :=
      fun k hk => reindexFun (hrk'_lt k hk)
    let aug' : (Fin (rk' 0) → S) →ₗ[S] M := st.aug.comp (eKeep 0 (Nat.succ_pos d)).toLinearMap
    let diff' : (j : Fin (d + 1)) → (Fin (rk' j.succ) → S) →ₗ[S] (Fin (rk' j.castSucc) → S) :=
      fun j =>
        if hj : j.val < d then
          (eKeep j.castSucc (Nat.lt_trans hj (Nat.lt_succ_self d))).symm.toLinearMap.comp
            ((st.diff j).comp (eKeep j.succ (Nat.succ_lt_succ hj)).toLinearMap)
        else
          have hj_lt := j.isLt
          have hj_eq : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by change j.val = d; omega)
          have h1 : rk' j.castSucc = st.rk (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc := by
            rw [hj_eq, hrk'_lt _ (Nat.lt_succ_self d)]
          have h2 : rk' j.succ = m' := by
            have : j.succ = Fin.last (d + 1) := by rw [hj_eq]; ext; rfl
            rw [this, hrk'_top]
          (reindexFun h1).symm.toLinearMap.comp (dTop'.comp (reindexFun h2).toLinearMap)
    have hrange_dTop' : LinearMap.range dTop' =
        LinearMap.range (st.diff ⟨d, Nat.lt_succ_self d⟩) := by
      rw [hspec.right]
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, dTop]
      exact ⟨fun ⟨u, hu⟩ => ⟨eTop u, hu⟩, fun ⟨u, hu⟩ => ⟨eTop.symm u, by simpa using hu⟩⟩
    refine
      { rk := rk'
        aug := aug'
        diff := diff'
        aug_surjective := st.aug_surjective.comp (eKeep 0 (Nat.succ_pos d)).surjective
        exact_zero := fun _ => ?_
        exact_succ := fun j hj => ?_
        top_injective := fun _ => ?_
        aug_injective_of_zero := fun h => absurd h (Nat.succ_ne_zero d) }
    · -- `exact_zero`:
      by_cases hd0 : d = 0
      · subst hd0
        have hex0 : Function.Exact dTop' st.aug := by
          rw [LinearMap.exact_iff, hrange_dTop']
          exact (st.exact_zero (Nat.succ_pos 0)).linearMap_ker_eq
        let eIn : (Fin (rk' (⟨0, Nat.succ_pos 0⟩ : Fin 1).succ) → S) ≃ₗ[S] (Fin m' → S) :=
          reindexFun (by
            have : (⟨0, Nat.succ_pos 0⟩ : Fin 1).succ = Fin.last 1 := by ext; rfl
            rw [this, hrk'_top])
        have hconj := exact_conj eIn (eKeep 0 (Nat.succ_pos 0)) (LinearEquiv.refl S M) hex0
        have hd_eq : diff' ⟨0, Nat.succ_pos 0⟩ =
            (eKeep 0 (Nat.succ_pos 0)).symm.toLinearMap.comp (dTop'.comp eIn.toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          dsimp only [diff']
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          rfl
        rw [hd_eq]
        exact hconj
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        have hconj := exact_conj (eKeep (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).succ
            (Nat.succ_lt_succ hd_pos)) (eKeep 0 (Nat.succ_pos d)) (LinearEquiv.refl S M)
          (st.exact_zero (Nat.succ_pos d))
        have hd_eq : diff' ⟨0, Nat.succ_pos d⟩ =
            (eKeep 0 (Nat.succ_pos d)).symm.toLinearMap.comp ((st.diff ⟨0, Nat.succ_pos d⟩).comp
              (eKeep (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).succ
                (Nat.succ_lt_succ hd_pos)).toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          dsimp only [diff']
          simp only [hd_pos, ↓reduceDIte]
          rfl
        rw [hd_eq]
        exact hconj
    · -- `exact_succ`:
      have hj_lt : j < d := Nat.lt_of_succ_lt_succ hj
      by_cases hj_top : j + 1 = d
      · have hidx_eq : (⟨j + 1, hj⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hj_top
        have hmid_rk : st.rk (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc =
            st.rk (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).succ :=
          congrArg st.rk (Fin.ext (by change d = j + 1; omega))
        have hex_top : Function.Exact ((reindexFun hmid_rk).toLinearMap.comp dTop')
            (st.diff ⟨j, Nat.lt_of_succ_lt hj⟩) := by
          rw [LinearMap.exact_iff]
          have hex := (st.exact_succ j hj).linearMap_ker_eq
          ext y
          simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap]
          rw [← LinearMap.mem_ker, hex]
          have hmem_iff : (∃ u, reindexFun hmid_rk (dTop' u) = y) ↔
              (reindexFun hmid_rk).symm y ∈ LinearMap.range dTop' := by
            constructor
            · rintro ⟨u, rfl⟩; exact ⟨u, (LinearEquiv.symm_apply_apply _ _).symm⟩
            · rintro ⟨u, hu⟩; exact ⟨u, by rw [hu, LinearEquiv.apply_symm_apply]⟩
          rw [hmem_iff, hrange_dTop']
          cases hidx_eq
          rfl
        let eIn : (Fin (rk' (⟨j + 1, hj⟩ : Fin (d + 1)).succ) → S) ≃ₗ[S] (Fin m' → S) :=
          reindexFun (by
            have : (⟨j + 1, hj⟩ : Fin (d + 1)).succ = Fin.last (d + 1) := by ext; simp [hj_top]
            rw [this, hrk'_top])
        let eMid := eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).succ (Nat.succ_lt_succ hj_lt)
        let eOut := eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).castSucc
          (Nat.lt_trans hj_lt (Nat.lt_succ_self d))
        have hconj := exact_conj eIn eMid eOut hex_top
        have hd1_eq : diff' ⟨j + 1, hj⟩ =
            eMid.symm.toLinearMap.comp
              (((reindexFun hmid_rk).toLinearMap.comp dTop').comp eIn.toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          have hnot : ¬ (j + 1 < d) := by omega
          dsimp only [diff']
          simp only [hnot, ↓reduceDIte]
          rfl
        have hd2_eq : diff' ⟨j, Nat.lt_of_succ_lt hj⟩ =
            eOut.symm.toLinearMap.comp ((st.diff ⟨j, Nat.lt_of_succ_lt hj⟩).comp
              eMid.toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          dsimp only [diff']
          simp only [hj_lt, ↓reduceDIte]
          rfl
        rw [hd1_eq, hd2_eq]
        exact hconj
      · have hj1_lt : j + 1 < d := by omega
        have hconj := exact_conj
          (eKeep (⟨j + 1, hj⟩ : Fin (d + 1)).succ (Nat.succ_lt_succ hj1_lt))
          (eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).succ (Nat.succ_lt_succ hj_lt))
          (eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).castSucc
            (Nat.lt_trans hj_lt (Nat.lt_succ_self d)))
          (st.exact_succ j hj)
        have hd1_eq : diff' ⟨j + 1, hj⟩ =
            (eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).succ
              (Nat.succ_lt_succ hj_lt)).symm.toLinearMap.comp ((st.diff ⟨j + 1, hj⟩).comp
              (eKeep (⟨j + 1, hj⟩ : Fin (d + 1)).succ (Nat.succ_lt_succ hj1_lt)).toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          dsimp only [diff']
          simp only [hj1_lt, ↓reduceDIte]
          rfl
        have hd2_eq : diff' ⟨j, Nat.lt_of_succ_lt hj⟩ =
            (eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).castSucc
              (Nat.lt_trans hj_lt (Nat.lt_succ_self d))).symm.toLinearMap.comp
              ((st.diff ⟨j, Nat.lt_of_succ_lt hj⟩).comp
                (eKeep (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (d + 1)).succ
                  (Nat.succ_lt_succ hj_lt)).toLinearMap) := by
          apply LinearMap.ext; intro u; funext i
          dsimp only [diff']
          simp only [hj_lt, ↓reduceDIte]
        rw [hd1_eq, hd2_eq]
        exact hconj
    · -- `top_injective`:
      have hnot : ¬ (d + 1 - 1 < d) := by omega
      intro u v huv
      dsimp only [diff'] at huv
      simp only [hnot, ↓reduceDIte, LinearMap.comp_apply] at huv
      exact (reindexFun _).injective (hspec.left ((reindexFun _).symm.injective huv))

end SchreyerSyzygyPrivate

/-- **Hilbert's Syzygy Theorem (D. Hilbert 1890; Gröbner-syzygy proof via F.-O. Schreyer 1980):**
every finitely generated module `M` over `K[X_0, ..., X_{n-1}]` (`[Field K]`) admits a finite free
resolution of length `≤ n` and in particular of length `n`. -/
theorem hilbert_syzygy_theorem (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    (∃ r : ℕ, r ≤ n ∧ Nonempty (FiniteFreeResolution (MvPolynomial (Fin n) K) M r)) ∧
    Nonempty (FiniteFreeResolution (MvPolynomial (Fin n) K) M n) :=
  let R := hilbertSyzygyResolution K n M
  ⟨⟨n, le_rfl, ⟨R⟩⟩, ⟨R⟩⟩

section HilbertSharpnessPrivate

private theorem mvPoly_X_isWeaklyRegular (K : Type u) [Field K] (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) K)
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
  rw [isWeaklyRegular_ofFn_iff]
  let S := MvPolynomial (Fin n) K
  intro i r hr
  let I : Ideal S := Ideal.span (MvPolynomial.X '' {j : Fin n | j < i})
  let φ : S →+* S :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j : Fin n => if j < i then 0 else MvPolynomial.X j)
  have hI_le : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hlt : j < i := hj
    change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.X j) = 0
    rw [MvPolynomial.eval₂Hom_X']
    simp only [hlt, ↓reduceIte]
  have hsub_mem : ∀ p : S, p - φ p ∈ I := fun p => by
    rw [MvPolynomial.as_sum p, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem I fun d _ => ?_
    by_cases hex : ∃ j : Fin n, j < i ∧ 0 < d j
    · obtain ⟨j, hj, hdj⟩ := hex
      have hφ0 : φ (MvPolynomial.monomial d (p.coeff d)) = 0 := by
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_monomial]
        have hprod0 : (d.prod fun t e =>
            (if t < i then (0 : S) else MvPolynomial.X t) ^ e) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hdj)) ?_
          simp only [hj, ↓reduceIte, zero_pow (Nat.ne_of_gt hdj)]
        rw [hprod0, mul_zero]
      rw [hφ0, sub_zero]
      have hsplit : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.X j *
            MvPolynomial.monomial (d - Finsupp.single j 1) (p.coeff d) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (p.coeff d)) (Finsupp.ext fun t => ?_)
        by_cases htj : j = t
        · subst htj
          simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm htj, ↓reduceIte,
            Nat.sub_zero, zero_add]
      rw [hsplit]
      exact I.mul_mem_right _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · push Not at hex
      have hφeq : φ (MvPolynomial.monomial d (p.coeff d)) =
          MvPolynomial.monomial d (p.coeff d) := by
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_monomial]
        have hprod : (d.prod fun t e =>
            (if t < i then (0 : S) else MvPolynomial.X t) ^ e) =
            MvPolynomial.monomial d (1 : K) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun t ht => ?_
          have hnot : ¬ (t < i) := fun hlt =>
            Finsupp.mem_support_iff.mp ht (Nat.eq_zero_of_le_zero (hex t hlt))
          simp only [hnot, ↓reduceIte]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
      rw [hφeq, sub_self]
      exact I.zero_mem
  have hφ_rX : φ (r * MvPolynomial.X i) = 0 := RingHom.mem_ker.mp (hI_le hr)
  rw [map_mul] at hφ_rX
  have hφX : φ (MvPolynomial.X i) = MvPolynomial.X i := by
    dsimp only [φ]
    rw [MvPolynomial.eval₂Hom_X']
    simp only [lt_irrefl, ↓reduceIte]
  rw [hφX] at hφ_rX
  have hφr0 : φ r = 0 := (mul_eq_zero.mp hφ_rX).resolve_right (MvPolynomial.X_ne_zero i)
  have hrm : r - φ r ∈ I := hsub_mem r
  rwa [hφr0, sub_zero] at hrm

private noncomputable def koszulFreeResolution (K : Type u) [Field K] (n : ℕ) :
    let S := MvPolynomial (Fin n) K
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
    { R : FiniteFreeResolution S (S ⧸ maxId) n // ∀ k : Fin (n + 1), R.rk k = n.choose k.val } := by
  let S := MvPolynomial (Fin n) K
  let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
  have hreg := mvPoly_X_isWeaklyRegular K n
  have hacyc := (koszul_acyclic_of_isWeaklyRegular hreg).right
  let eCard : ∀ k : ℕ, KoszulSimplex n k ≃ Fin (n.choose k) := fun k =>
    (Fintype.equivFin (KoszulSimplex n k)).trans
      (finCongr (koszulComplex_rank_and_homology_zero S MvPolynomial.X k).left)
  let eMod : ∀ k : ℕ, (Fin (n.choose k) → S) ≃ₗ[S] (KoszulSimplex n k → S) := fun k =>
    LinearEquiv.funCongrLeft S S (eCard k)
  let aug0 : (KoszulSimplex n 0 → S) →ₗ[S] (S ⧸ maxId) :=
    { toFun := fun f => Submodule.mkQ maxId (f (koszulEmptySimplex n))
      map_add' := fun _ _ => map_add (Submodule.mkQ maxId) _ _
      map_smul' := fun c f => by
        change Submodule.mkQ maxId (c * f (koszulEmptySimplex n)) =
          c • Submodule.mkQ maxId (f (koszulEmptySimplex n))
        rw [← smul_eq_mul, map_smul] }
  let aug : (Fin (n.choose 0) → S) →ₗ[S] (S ⧸ maxId) := aug0.comp (eMod 0).toLinearMap
  let diff : (k : Fin n) →
      (Fin (n.choose k.succ.val) → S) →ₗ[S] (Fin (n.choose k.castSucc.val) → S) :=
    fun k => (eMod k.val).symm.toLinearMap.comp
      ((koszulDiff S MvPolynomial.X k.val).comp (eMod (k.val + 1)).toLinearMap)
  have haug0_surj : Function.Surjective aug0 := fun q => by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨fun _ => r, rfl⟩
  have hker_aug0 : Function.Exact (koszulDiff S MvPolynomial.X 0) aug0 := by
    rw [LinearMap.exact_iff]
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      have hf_in : f (koszulEmptySimplex n) ∈ maxId :=
        (Submodule.Quotient.mk_eq_zero _).mp hf
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hf_in
      refine ⟨fun S' =>
        ∑ i : Fin n, if S'.val = {i} then c i else 0, funext fun T => ?_⟩
      have hT := koszulSimplex_zero_eq T
      subst hT
      rw [← hc]
      dsimp only [koszulDiff, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, koszulInsertSign,
        Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single i]
      · have hins : insert i (∅ : Finset (Fin n)) = {i} := rfl
        simp only [hins, ↓reduceIte, smul_eq_mul, mul_comm]
      · intro j _ hji
        have hne : insert i (∅ : Finset (Fin n)) ≠ {j} := fun h =>
          hji (Finset.singleton_injective h).symm
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro ⟨g, rfl⟩
      change Submodule.mkQ maxId (koszulDiff S MvPolynomial.X 0 g (koszulEmptySimplex n)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      dsimp only [koszulDiff, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem maxId fun i _ => ?_
      simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
      rw [mul_assoc]
      exact maxId.mul_mem_left _ (maxId.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩))
  have hex_koszul : ∀ k : ℕ, Function.Exact (koszulDiff S MvPolynomial.X (k + 1))
      (koszulDiff S MvPolynomial.X k) := fun k => by
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro f hf
      have hsub := (hacyc (k + 1) (Nat.succ_pos k)).left
      let z : cyclesSubmod (koszulComplex S MvPolynomial.X) (k + 1) := ⟨f, hf⟩
      have hz0 : (Submodule.mkQ _ z : homologyMod (koszulComplex S MvPolynomial.X) (k + 1)) = 0 :=
        @Subsingleton.elim _ hsub _ _
      exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hz0)
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (koszulDiff_comp_koszulDiff S MvPolynomial.X k) g
  refine ⟨
    { rk := fun k => n.choose k.val
      aug := aug
      diff := diff
      aug_surjective := haug0_surj.comp (eMod 0).surjective
      exact_zero := fun hr =>
        exact_conj (eMod 1) (eMod 0) (LinearEquiv.refl S (S ⧸ maxId)) hker_aug0
      exact_succ := fun k hk =>
        exact_conj (eMod (k + 2)) (eMod (k + 1)) (eMod k) (hex_koszul k)
      top_injective := fun hr => by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro u hu
        rw [Submodule.mem_bot]
        dsimp only [diff] at hu
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply] at hu
        have h0 : koszulDiff S MvPolynomial.X (n - 1) (eMod (n - 1 + 1) u) = 0 :=
          (eMod (n - 1)).symm.injective (hu.trans (map_zero _).symm)
        have h_ex := hex_koszul (n - 1)
        obtain ⟨g, hg⟩ := (h_ex (eMod (n - 1 + 1) u)).mp h0
        have hg0 : g = 0 := funext fun S' => by
          have hcard : S'.val.card ≤ n := by
            calc S'.val.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Finset.card_fin n
          have hprop := S'.property
          omega
        rw [hg0, map_zero] at hg
        exact (eMod (n - 1 + 1)).injective (hg.symm.trans (map_zero _).symm)
      aug_injective_of_zero := fun hn0 => by
        subst hn0
        intro u v huv
        have hmax0 : maxId = ⊥ := by
          rw [eq_bot_iff, Ideal.span_le]
          rintro _ ⟨i, _⟩
          exact i.elim0
        have hsub : (eMod 0 u) (koszulEmptySimplex 0) - (eMod 0 v) (koszulEmptySimplex 0) ∈
            maxId := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
          exact huv
        rw [hmax0, Submodule.mem_bot, sub_eq_zero] at hsub
        exact (eMod 0).injective (funext fun T => by rw [koszulSimplex_zero_eq T]; exact hsub) },
    fun _ => rfl⟩

private theorem one_notMem_maxId (K : Type u) [Field K] (n : ℕ) :
    (1 : MvPolynomial (Fin n) K) ∉
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
  intro h1
  let ev : MvPolynomial (Fin n) K →+* K := MvPolynomial.eval (0 : Fin n → K)
  have hle : Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ≤
      RingHom.ker ev := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact MvPolynomial.eval_X i
  have h0 : ev 1 = 0 := RingHom.mem_ker.mp (hle h1)
  rw [map_one] at h0
  exact one_ne_zero h0

private def castProjObj {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}
    (P : FiniteProjResolution R M r) {a b : Fin (r + 1)} (h : a = b) : P.obj a ≃ₗ[R] P.obj b :=
  match b, h with
  | _, rfl => LinearEquiv.refl R _

private theorem koszul_no_shorter_proj_res (K : Type u) [Field K] {n r : ℕ} (hr : r < n) :
    let S := MvPolynomial (Fin n) K
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
    ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) r) := by
  intro S maxId ⟨P⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · -- Case `r = 0 < n`: `S ⧸ maxId` is projective, so `mkQ maxId` splits.
    have hbij : Function.Bijective P.aug := ⟨P.aug_injective_of_zero rfl, P.aug_surjective⟩
    let _ : Module.Projective S (S ⧸ maxId) :=
      Module.Projective.of_equiv (LinearEquiv.ofBijective P.aug hbij)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ maxId) LinearMap.id
      (Submodule.mkQ_surjective maxId)
    let e : S := s (Submodule.mkQ maxId (1 : S))
    let i0 : Fin n := ⟨0, hr⟩
    have hXe : (MvPolynomial.X i0 : S) * e = 0 := by
      have h1 : (MvPolynomial.X i0 : S) • Submodule.mkQ maxId (1 : S) = (0 : S ⧸ maxId) := by
        rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.subset_span ⟨i0, rfl⟩
      simpa only [map_smul, map_zero, smul_eq_mul] using congrArg s h1
    have he0 : e = 0 := (mul_eq_zero.mp hXe).resolve_left (MvPolynomial.X_ne_zero i0)
    have hmk0 : Submodule.mkQ maxId (1 : S) = 0 := by
      have h1 := LinearMap.congr_fun hs (Submodule.mkQ maxId (1 : S))
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, e, he0, map_zero] using h1.symm
    exact one_notMem_maxId K n ((Submodule.Quotient.mk_eq_zero _).mp hmk0)
  · -- Case `1 ≤ r < n` (hence `n ≥ 2`): use `long_schanuel_and_proj_invariance` + upward splitting
    -- to obtain a retraction `ρ` of the top Koszul differential `d_{n-1}`.
    let R := (koszulFreeResolution K n).val
    let C₁ : FiniteProjSyzygyChain S (S ⧸ maxId) r :=
      { proj := fun i => P.obj i.castSucc
        syzygy := P.obj (Fin.last r)
        aug := fun _ => P.aug
        diff := fun j hj => P.diff ⟨j, Nat.lt_of_succ_lt hj⟩
        inc := fun i hi =>
          (P.diff i).comp (castProjObj P (Fin.ext (by simp [hi]))).toLinearMap
        zeroEquiv := fun h => absurd h (Nat.ne_of_gt hr_pos)
        aug_surjective := fun _ => P.aug_surjective
        exact_zero := fun h1 => P.exact_zero (Nat.lt_trans Nat.zero_lt_one h1)
        exact_mid := fun j hj => P.exact_succ j (Nat.lt_of_succ_lt hj)
        exact_inc_one := fun hk₀ hk =>
          exact_conj (castProjObj P (a := Fin.last r) (Fin.ext (by simp [hk])))
            (LinearEquiv.refl S _) (LinearEquiv.refl S _) (P.exact_zero hk₀)
        exact_inc_succ := fun j hj hk =>
          exact_conj (castProjObj P (a := Fin.last r) (Fin.ext (by simp [hk])))
            (LinearEquiv.refl S _) (LinearEquiv.refl S _) (P.exact_succ j hj)
        inc_injective := fun i hi => by
          have hi_eq : i = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ :=
            Fin.ext (show i.val = r - 1 by omega)
          have hinj : Function.Injective (P.diff i) := hi_eq ▸ P.top_injective hr_pos
          exact hinj.comp (castProjObj P _).injective }
    let Z : (j : Fin n) → Submodule S (Fin (R.rk j.castSucc) → S) :=
      fun j => LinearMap.range (R.diff j)
    let jR : Fin n := ⟨r - 1, by omega⟩
    have hex_inc : ∀ {B : Type u} [AddCommGroup B] [Module S B] (j : Fin n) (h1 : jR = j)
        (g : (Fin (R.rk j.castSucc) → S) →ₗ[S] B),
        Function.Exact (R.diff j) g →
        Function.Exact
          ((reindexFun (congrArg (fun t : Fin n => R.rk t.castSucc) h1)).toLinearMap.comp
            (Z jR).subtype) g := by
      intro B _ _ j h1 g hex
      subst h1
      intro w
      refine (hex w).trans ?_
      simp only [reindexFun, Set.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, finCongr_refl]
      exact ⟨fun hw => ⟨⟨w, LinearMap.mem_range.mpr hw⟩, rfl⟩,
        fun ⟨⟨_, hy⟩, h⟩ => LinearMap.mem_range.mp (h ▸ hy)⟩
    let C₂ : FiniteProjSyzygyChain S (S ⧸ maxId) r :=
      { proj := fun i => Fin (R.rk ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt hr)⟩) → S
        syzygy := Z jR
        aug := fun _ => R.aug
        diff := fun j hj => R.diff ⟨j, Nat.lt_trans (Nat.lt_of_succ_lt hj) hr⟩
        inc := fun i hi =>
          (reindexFun (congrArg R.rk (Fin.ext (show jR.castSucc.val = i.val by
            have hjR : jR.castSucc.val = r - 1 := rfl
            omega)))).toLinearMap.comp (Z jR).subtype
        zeroEquiv := fun h => absurd h (Nat.ne_of_gt hr_pos)
        aug_surjective := fun _ => R.aug_surjective
        exact_zero := fun h1 => R.exact_zero (by omega)
        exact_mid := fun j hj => R.exact_succ j (by omega)
        exact_inc_one := fun _ hk =>
          hex_inc ⟨0, by omega⟩ (Fin.ext (show r - 1 = 0 by omega)) R.aug (R.exact_zero (by omega))
        exact_inc_succ := fun j hj hk =>
          hex_inc ⟨j + 1, by omega⟩ (Fin.ext (show r - 1 = j + 1 by omega))
            (R.diff ⟨j, by omega⟩) (R.exact_succ j (by omega))
        inc_injective := fun i hi x y h =>
          Submodule.subtype_injective (Z jR)
            ((reindexFun (congrArg R.rk (Fin.ext (show jR.castSucc.val = i.val by
              have hjR : jR.castSucc.val = r - 1 := rfl
              omega)))).injective h) }
    have hZr_proj : Module.Projective S (Z jR) :=
      (long_schanuel_and_proj_invariance C₁ C₂).right.mp (P.instProj (Fin.last r))
    have hkerRetr : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B]
        [Module S A] [Module S B] [Module.Projective S B]
        (q : A →ₗ[S] B), Function.Surjective q →
        ∃ p : A →ₗ[S] LinearMap.ker q, p.comp (LinearMap.ker q).subtype = LinearMap.id := by
      intro A B _ _ _ _ _ q hq
      obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
      refine ⟨(LinearMap.id - s.comp q).codRestrict (LinearMap.ker q) fun x => by
        have hsq : q (s (q x)) = q x := LinearMap.congr_fun hs (q x)
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_sub, hsq, sub_self], ?_⟩
      ext ⟨x, hx⟩
      simp [LinearMap.mem_ker.mp hx]
    -- Induct upward: `Z ⟨r - 1 + d, hd⟩` is projective for every `d` with `r - 1 + d < n`.
    have hZ_up : ∀ (d : ℕ) (hd : r - 1 + d < n), Module.Projective S (Z ⟨r - 1 + d, hd⟩) := by
      intro d
      induction d with
      | zero => exact fun _ => hZr_proj
      | succ d ih =>
        intro hd
        have hd_prev : r - 1 + d < n := Nat.lt_of_succ_lt hd
        let _ : Module.Projective S (Z ⟨r - 1 + d, hd_prev⟩) := ih hd_prev
        let q := (R.diff ⟨r - 1 + d, hd_prev⟩).rangeRestrict
        obtain ⟨p, hp_left⟩ := hkerRetr q (LinearMap.surjective_rangeRestrict _)
        have hker_eq : LinearMap.ker q = Z ⟨r - 1 + (d + 1), hd⟩ :=
          (LinearMap.ker_rangeRestrict _).trans (R.exact_succ (r - 1 + d) hd).linearMap_ker_eq
        exact hker_eq ▸ Module.Projective.of_split (LinearMap.ker q).subtype p hp_left
    -- At `jPrev = ⟨n - 2, _⟩`, `Z jPrev` is projective, giving a retraction of `R.diff jTop`.
    have hn_ge2 : 2 ≤ n := by omega
    let jPrev : Fin n := ⟨n - 2, by omega⟩
    let jTop : Fin n := ⟨n - 2 + 1, by omega⟩
    have hj_eq : (⟨r - 1 + (n - 2 - (r - 1)), by omega⟩ : Fin n) = jPrev :=
      Fin.ext (show r - 1 + (n - 2 - (r - 1)) = n - 2 by omega)
    let _ : Module.Projective S (Z jPrev) := hj_eq ▸ hZ_up (n - 2 - (r - 1)) (by omega)
    let qTop := (R.diff jPrev).rangeRestrict
    obtain ⟨pTop, hpTop_left⟩ := hkerRetr qTop (LinearMap.surjective_rangeRestrict _)
    have hker_top : LinearMap.ker qTop = LinearMap.range (R.diff jTop) :=
      (LinearMap.ker_rangeRestrict _).trans (R.exact_succ (n - 2) (by omega)).linearMap_ker_eq
    have hjTop_eq : jTop = ⟨n - 1, by omega⟩ := Fin.ext (show n - 2 + 1 = n - 1 by omega)
    have htop_inj : Function.Injective (R.diff jTop) := by
      rw [hjTop_eq]
      exact R.top_injective (by omega)
    let ρ : (Fin (R.rk jTop.castSucc) → S) →ₗ[S] (Fin (R.rk jTop.succ) → S) :=
      (LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm.toLinearMap.comp
        ((LinearEquiv.ofEq _ _ hker_top).toLinearMap.comp pTop)
    have hρ_left : ∀ x, ρ (R.diff jTop x) = x := fun x => by
      have hx_ker : R.diff jTop x ∈ LinearMap.ker qTop := hker_top.symm ▸ ⟨x, rfl⟩
      have hp_eq : pTop (R.diff jTop x) = ⟨R.diff jTop x, hx_ker⟩ :=
        LinearMap.congr_fun hpTop_left ⟨R.diff jTop x, hx_ker⟩
      change (LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm
        (LinearEquiv.ofEq _ _ hker_top (pTop (R.diff jTop x))) = x
      rw [hp_eq]
      exact (LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm_apply_apply x
    -- Every coordinate of `R.diff jTop x1` belongs to `maxId`, yet `ρ (R.diff jTop x1) = x1`.
    have hR_rk_n : R.rk jTop.succ = 1 := by
      have hval : jTop.succ.val = n := by
        change n - 2 + 1 + 1 = n
        omega
      rw [(koszulFreeResolution K n).property jTop.succ, hval, Nat.choose_self]
    let x1 : Fin (R.rk jTop.succ) → S := fun _ => 1
    have hdiff_mem : ∀ j : Fin (R.rk jTop.castSucc), R.diff jTop x1 j ∈ maxId := by
      intro j
      change koszulDiff S MvPolynomial.X (n - 2 + 1) _ _ ∈ maxId
      dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem maxId fun i _ => ?_
      split_ifs
      · exact maxId.zero_mem
      · rw [mul_assoc]
        exact maxId.mul_mem_left _ (maxId.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩))
    have h1_in : (1 : S) ∈ maxId := by
      let idx0 : Fin (R.rk jTop.succ) := ⟨0, by omega⟩
      have hval : x1 idx0 = 1 := rfl
      rw [← hval, ← hρ_left x1, pi_eq_sum_univ' (R.diff jTop x1), map_sum, Finset.sum_apply]
      refine Submodule.sum_mem maxId fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact maxId.mul_mem_right _ (hdiff_mem j)
    exact one_notMem_maxId K n h1_in

end HilbertSharpnessPrivate

/-- **Sharpness of Hilbert's Syzygy Theorem:** for the residue field `S ⧸ (X_0, ..., X_{n-1})`,
the Koszul complex yields a length-`n` free resolution with Betti numbers `C(n, k)`,
`finrank K (H_n(K(0))) = 1`, and no projective or free resolution of length `r < n` exists. -/
theorem hilbert_syzygy_sharpness (K : Type u) [Field K] (n : ℕ) :
    let S := MvPolynomial (Fin n) K
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
    (∃ R : FiniteFreeResolution S (S ⧸ maxId) n, ∀ k : Fin (n + 1), R.rk k = n.choose k.val) ∧
    Module.finrank K (homologyMod (koszulComplex K (0 : Fin n → K)) n) = 1 ∧
    ∀ r : ℕ, r < n →
      ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) r) ∧
      ¬ Nonempty (FiniteFreeResolution S (S ⧸ maxId) r) := by
  intro S maxId
  refine ⟨⟨(koszulFreeResolution K n).val, (koszulFreeResolution K n).property⟩, ?_, ?_⟩
  · -- `Module.finrank K (homologyMod (koszulComplex K 0) n) = 1`:
    have hdiff0 : ∀ k : ℕ, koszulDiff K (0 : Fin n → K) k = 0 := fun k => by
      apply LinearMap.ext
      intro f
      funext T
      simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
        mul_zero, zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero]
    have hcyc_top : cyclesSubmod (koszulComplex K (0 : Fin n → K)) n = ⊤ := by
      cases n with
      | zero => rfl
      | succ m =>
        change LinearMap.ker (koszulDiff K (0 : Fin (m + 1) → K) m) = ⊤
        rw [hdiff0 m, LinearMap.ker_zero]
    have hbd_bot : (boundariesSubmod (koszulComplex K (0 : Fin n → K)) n).comap
        (cyclesSubmod (koszulComplex K (0 : Fin n → K)) n).subtype = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨g, hg⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hg0 : (koszulComplex K (0 : Fin n → K)).diff n g = 0 :=
        LinearMap.congr_fun (hdiff0 n) g
      exact hg.symm.trans hg0
    let e1 : homologyMod (koszulComplex K (0 : Fin n → K)) n ≃ₗ[K]
        cyclesSubmod (koszulComplex K (0 : Fin n → K)) n :=
      Submodule.quotEquivOfEqBot _ hbd_bot
    let e2 : cyclesSubmod (koszulComplex K (0 : Fin n → K)) n ≃ₗ[K] (KoszulSimplex n n → K) :=
      (LinearEquiv.ofEq _ _ hcyc_top).trans Submodule.topEquiv
    have hcard : Fintype.card (KoszulSimplex n n) = 1 := by
      rw [(koszulComplex_rank_and_homology_zero K (0 : Fin n → K) n).left, Nat.choose_self]
    let e3 : (KoszulSimplex n n → K) ≃ₗ[K] (Fin 1 → K) :=
      LinearEquiv.funCongrLeft K K
        ((Fintype.equivFin (KoszulSimplex n n)).trans (finCongr hcard)).symm
    let e4 : (Fin 1 → K) ≃ₗ[K] K := LinearEquiv.funUnique (Fin 1) K K
    rw [(e1.trans (e2.trans (e3.trans e4))).finrank_eq, Module.finrank_self]
  · intro r hr
    have hnoP := koszul_no_shorter_proj_res K hr
    refine ⟨hnoP, fun ⟨R⟩ => hnoP ⟨{
      obj := fun k => Fin (R.rk k) → S
      aug := R.aug
      diff := R.diff
      aug_surjective := R.aug_surjective
      exact_zero := R.exact_zero
      exact_succ := R.exact_succ
      top_injective := R.top_injective
      aug_injective_of_zero := R.aug_injective_of_zero }⟩⟩

end Cslib.Algebra.Homological
