/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Checked Witnesses and Axiom Guards for `SnakeFiveNineLongExactSchanuelAndHilbertSyzygy`

Exercises:
1. Non-identity Four/Five lemmas (`four_lemma_injective`, `four_lemma_surjective`,
   `five_lemma_bijective`), all three directions of the Nine (`3 × 3`) lemma
   (`nine_lemma_three_by_three`), and the full 6-term Snake Lemma with a nontrivial connecting
   homomorphism (`×2` on `0 → ℤ → ℤ → ZMod 2 → 0` sends `1 ∈ ker(×2 on ZMod 2)` to `[1] ≠ 0` in
   `ℤ ⧸ 2ℤ`).
2. Chain complexes, `homologyMap` functoriality and nontrivial chain homotopy (`3 • id ~ id` on
   `twoStepIntComplex`), nontrivial Bockstein `connectingHom` (`δ_0(1) ≠ 0`), full
   `long_exact_homology_sequence`, Euler–Poincaré characteristic over `ZMod 2`, and short and
   length-`2` Schanuel lemmas over `ℤ`.
3. Koszul differential square-zero, rank/degree-`0` homology/nontrivial annihilator on `(2, 4)`
   over `ℤ`, regular-sequence acyclicity on `(2, 3)` via `RingTheory.Sequence.IsWeaklyRegular`,
   Hilbert's Syzygy Theorem, and Hilbert syzygy sharpness over `ZMod 2` and `ℚ` (`n = 2, 3`).
4. Standard-axiom `#guard_msgs` verification for all 38 public declarations in
   `Cslib.Algebra.Homological`, plus top-level `assert_not_exists Real` and
   `assert_not_exists Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.Homological

open Cslib.Algebra.Homological

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Four, Five, Nine, and Snake Lemmas -/

/-- Multiplication by `2` on `ℤ` as a `ℤ`-linear map. -/
private def mulTwoInt : ℤ →ₗ[ℤ] ℤ :=
  (2 : ℤ) • LinearMap.id

/-- Multiplication by `3` on `ℤ` as a `ℤ`-linear map. -/
private def mulThreeInt : ℤ →ₗ[ℤ] ℤ :=
  (3 : ℤ) • LinearMap.id

/-- Negation `-id` on `ℤ` as a `ℤ`-linear map. -/
private def negInt : ℤ →ₗ[ℤ] ℤ :=
  (-1 : ℤ) • LinearMap.id

/-- Reduction modulo `2` from `ℤ` to `ZMod 2` as a `ℤ`-linear map. -/
private def modTwoInt : ℤ →ₗ[ℤ] ZMod 2 where
  toFun n := (n : ZMod 2)
  map_add' _ _ := Int.cast_add _ _
  map_smul' c x := by simp [zsmul_eq_mul]

/-- The short exact sequence `0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0`. -/
private theorem ses_int_mod_two : IsShortExact mulTwoInt modTwoInt := by
  refine ⟨fun a b h => by change (2 : ℤ) * a = 2 * b at h; omega, ?_, ?_⟩
  · rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, mulTwoInt, modTwoInt, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  · intro z
    exact ⟨z.val, by simp [modTwoInt]⟩

/-- Multiplication by `2` on `ZMod 2` is the zero map. -/
private def mulTwoZMod : ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (2 : ℤ) • LinearMap.id

/-- Sharp Four Lemma (injectivity half): non-identity, non-surjective vertical maps `×3` on
`0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2` yield injectivity of `×3` in degree 3. -/
example : Function.Injective mulThreeInt := by
  have h12 : Function.Exact (0 : Unit →ₗ[ℤ] ℤ) mulTwoInt := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_eq_bot.mpr ses_int_mod_two.left]
  have hsq2 : mulThreeInt.comp mulTwoInt = mulTwoInt.comp mulThreeInt := by
    apply LinearMap.ext; intro x; change (3 : ℤ) * (2 * x) = 2 * (3 * x); omega
  have hsq3 : (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2).comp modTwoInt =
      modTwoInt.comp mulThreeInt := by
    apply LinearMap.ext; intro x
    change (x : ZMod 2) = (((3 : ℤ) * x : ℤ) : ZMod 2)
    have h3 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [Int.cast_mul, h3, one_mul]
  exact four_lemma_injective
    (a₁ := (0 : Unit →ₗ[ℤ] ℤ)) (a₂ := mulTwoInt) (a₃ := modTwoInt)
    (b₁ := (0 : Unit →ₗ[ℤ] ℤ)) (b₂ := mulTwoInt) (b₃ := modTwoInt)
    (h₁ := (LinearMap.id : Unit →ₗ[ℤ] Unit)) (h₂ := mulThreeInt)
    (h₃ := mulThreeInt) (h₄ := (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
    h12 ses_int_mod_two.right.left h12
    (by apply LinearMap.ext; intro _; simp) hsq2 hsq3
    Function.surjective_id (fun a b h => by change (3 : ℤ) * a = 3 * b at h; omega)
    Function.injective_id

/-- Reduction modulo `4` from `ℤ` to `ZMod 4` as a `ℤ`-linear map. -/
private def modFourInt : ℤ →ₗ[ℤ] ZMod 4 where
  toFun n := (n : ZMod 4)
  map_add' _ _ := Int.cast_add _ _
  map_smul' c x := by simp [zsmul_eq_mul]

/-- Inclusion `ZMod 2 → ZMod 4` sending `x ↦ 2 x` as a `ℤ`-linear map. -/
private def mulTwoZModTwoToFour : ZMod 2 →ₗ[ℤ] ZMod 4 where
  toFun x := (2 * x.val : ZMod 4)
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide
  map_smul' c x := by
    have hdiv := Int.emod_add_mul_ediv c 2
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · have hcq : c = 2 * (c / 2) := by omega
      have h2 : (c : ZMod 2) = 0 := by
        rw [hcq, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
      simp only [zsmul_eq_mul, h2, zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero,
        RingHom.id_apply]
      rw [hcq, Int.cast_mul, mul_assoc, mul_comm ((c / 2 : ℤ) : ZMod 4), ← mul_assoc]
      have h4 : ((2 : ℤ) : ZMod 4) * (2 * (x.val : ZMod 4)) = 0 := by fin_cases x <;> decide
      rw [h4, zero_mul]
    · have hcq : c = 1 + 2 * (c / 2) := by omega
      have h2 : (c : ZMod 2) = 1 := by
        rw [hcq, Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul,
          add_zero, Int.cast_one]
      simp only [zsmul_eq_mul, h2, one_mul, RingHom.id_apply]
      rw [hcq, Int.cast_add, Int.cast_one, Int.cast_mul, add_mul, one_mul,
        mul_assoc, mul_comm ((c / 2 : ℤ) : ZMod 4), ← mul_assoc]
      have h4 : ((2 : ℤ) : ZMod 4) * (2 * (x.val : ZMod 4)) = 0 := by fin_cases x <;> decide
      rw [h4, zero_mul, add_zero]

/-- Reduction `ZMod 4 → ZMod 2` as a `ℤ`-linear map. -/
private def modTwoZModFour : ZMod 4 →ₗ[ℤ] ZMod 2 where
  toFun x := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x
  map_add' _ _ := map_add _ _ _
  map_smul' c x := by simp [zsmul_eq_mul]

/-- Sharp Four Lemma (surjectivity half): top row `ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 --0--> Unit`
and bottom row `ZMod 2 --(×2)--> ZMod 4 --(mod 2)--> ZMod 2 --0--> Unit`, with vertical maps
`h₁ = modTwoInt`, `h₂ = modFourInt`, `h₃ = id`, `h₄ = id`, yielding surjectivity of `modFourInt`
without assuming it. -/
example : Function.Surjective modFourInt := by
  have ha₂₃ : Function.Exact modTwoInt (0 : ZMod 2 →ₗ[ℤ] Unit) := by
    rw [LinearMap.exact_iff, LinearMap.ker_zero,
      LinearMap.range_eq_top.mpr ses_int_mod_two.right.right]
  have hb₁₂ : Function.Exact mulTwoZModTwoToFour modTwoZModFour := fun y =>
    (by decide : ∀ z : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0 ↔
        ∃ x : ZMod 2, (2 * x.val : ZMod 4) = z) y
  have hb₂₃ : Function.Exact modTwoZModFour (0 : ZMod 2 →ₗ[ℤ] Unit) := fun z =>
    ⟨fun _ => (by decide : ∀ w : ZMod 2,
      ∃ y : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y = w) z, fun _ => rfl⟩
  have hc₁ : modFourInt.comp mulTwoInt = mulTwoZModTwoToFour.comp modTwoInt :=
    LinearMap.ext_ring (by decide : ((2 * 1 : ℤ) : ZMod 4) = (2 * (1 : ZMod 2).val : ZMod 4))
  have hc₂ : (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2).comp modTwoInt =
      modTwoZModFour.comp modFourInt :=
    LinearMap.ext_ring
      (by decide : ((1 : ℤ) : ZMod 2) = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (1 : ZMod 4))
  exact four_lemma_surjective
    (a₁ := mulTwoInt) (a₂ := modTwoInt) (a₃ := (0 : ZMod 2 →ₗ[ℤ] Unit))
    (b₁ := mulTwoZModTwoToFour) (b₂ := modTwoZModFour) (b₃ := (0 : ZMod 2 →ₗ[ℤ] Unit))
    (h₁ := modTwoInt) (h₂ := modFourInt)
    (h₃ := (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)) (h₄ := (LinearMap.id : Unit →ₗ[ℤ] Unit))
    ha₂₃ hb₁₂ hb₂₃ hc₁ hc₂ rfl
    ses_int_mod_two.right.right Function.surjective_id Function.injective_id

/-- Non-identity Five Lemma witness over `ℤ`: negation `-id` in the middle of
`0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0`. -/
example : Function.Bijective negInt := by
  have h12 : Function.Exact (0 : Unit →ₗ[ℤ] ℤ) mulTwoInt := by
    rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_eq_bot.mpr ses_int_mod_two.left]
  have h34 : Function.Exact modTwoInt (0 : ZMod 2 →ₗ[ℤ] Unit) := by
    rw [LinearMap.exact_iff, LinearMap.ker_zero,
      LinearMap.range_eq_top.mpr ses_int_mod_two.right.right]
  have hneg_bij : Function.Bijective negInt :=
    ⟨fun a b h => by change (-1 : ℤ) * a = (-1 : ℤ) * b at h; omega,
     fun y => ⟨-y, by change (-1 : ℤ) * (-y) = y; omega⟩⟩
  have hsq2 : negInt.comp mulTwoInt = mulTwoInt.comp negInt := by
    apply LinearMap.ext; intro x; change (-1 : ℤ) * (2 * x) = 2 * ((-1 : ℤ) * x); omega
  have hsq3 : (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2).comp modTwoInt =
      modTwoInt.comp negInt := by
    apply LinearMap.ext; intro x
    change (x : ZMod 2) = (((-1 : ℤ) * x : ℤ) : ZMod 2)
    have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [Int.cast_mul, hm1, one_mul]
  exact five_lemma_bijective
    (a₁ := (0 : Unit →ₗ[ℤ] ℤ)) (a₂ := mulTwoInt) (a₃ := modTwoInt) (a₄ := (0 : ZMod 2 →ₗ[ℤ] Unit))
    (b₁ := (0 : Unit →ₗ[ℤ] ℤ)) (b₂ := mulTwoInt) (b₃ := modTwoInt) (b₄ := (0 : ZMod 2 →ₗ[ℤ] Unit))
    (h₁ := (LinearMap.id : Unit →ₗ[ℤ] Unit)) (h₂ := negInt) (h₃ := negInt)
    (h₄ := (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)) (h₅ := (LinearMap.id : Unit →ₗ[ℤ] Unit))
    h12 ses_int_mod_two.right.left h34
    h12 ses_int_mod_two.right.left h34
    (by apply LinearMap.ext; intro _; simp) hsq2 hsq3 (by apply LinearMap.ext; intro _; rfl)
    Function.surjective_id hneg_bij Function.bijective_id Function.injective_id

/-- All three directions of the Nine (`3 × 3`) Lemma on the nontrivial grid formed by doubling
`0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0` into the middle row. -/
example :
    let g₁ : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := mulTwoInt.prodMap mulTwoInt
    let g₂ : (ℤ × ℤ) →ₗ[ℤ] (ZMod 2 × ZMod 2) := modTwoInt.prodMap modTwoInt
    IsShortExact g₁ g₂ ∧ IsShortExact mulTwoInt modTwoInt ∧ IsShortExact mulTwoInt modTwoInt := by
  intro g₁ g₂
  have hcolZ : IsShortExact (LinearMap.inl ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) := by
    refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, fun y => ⟨(0, y), rfl⟩⟩
    exact Function.Exact.inl_snd
  have hcol2 : IsShortExact (LinearMap.inl ℤ (ZMod 2) (ZMod 2))
      (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) := by
    refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, fun y => ⟨(0, y), rfl⟩⟩
    exact Function.Exact.inl_snd
  have hnine := nine_lemma_three_by_three
    (f₁ := mulTwoInt) (f₂ := modTwoInt) (g₁ := g₁) (g₂ := g₂) (h₁ := mulTwoInt) (h₂ := modTwoInt)
    (u₁ := LinearMap.inl ℤ ℤ ℤ) (v₁ := LinearMap.snd ℤ ℤ ℤ)
    (u₂ := LinearMap.inl ℤ ℤ ℤ) (v₂ := LinearMap.snd ℤ ℤ ℤ)
    (u₃ := LinearMap.inl ℤ (ZMod 2) (ZMod 2)) (v₃ := LinearMap.snd ℤ (ZMod 2) (ZMod 2))
    hcolZ hcolZ hcol2
    (by apply LinearMap.ext; intro x; simp [g₁])
    (by apply LinearMap.ext; intro x; simp [g₂])
    (by apply LinearMap.ext; intro p; simp [g₁])
    (by apply LinearMap.ext; intro p; simp [g₂])
  have hg21 : g₂.comp g₁ = 0 := by
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    apply LinearMap.ext; intro ⟨a, b⟩
    apply Prod.ext <;>
      · change (((2 : ℤ) * _ : ℤ) : ZMod 2) = 0
        rw [Int.cast_mul, h2, zero_mul]
  have hmid : IsShortExact g₁ g₂ := hnine.left ses_int_mod_two ses_int_mod_two hg21
  exact ⟨hmid, hnine.right.left hmid ses_int_mod_two, hnine.right.right ses_int_mod_two hmid⟩

/-- Full 6-term Snake Lemma witness on `×2` acting on `0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0`:
checks `snakeDelta`, `snakeDelta_eq_mkQ` (`δ(1) = [1] ≠ 0`), `snakeKerMap`, `snakeCokerMap`, and
all 6 exactness/injectivity/surjectivity conclusions of `snake_lemma_exact`. -/
example :
    let hsq1 : mulTwoInt.comp mulTwoInt = mulTwoInt.comp mulTwoInt := rfl
    let hsq2 : mulTwoZMod.comp modTwoInt = modTwoInt.comp mulTwoInt := by
      apply LinearMap.ext; intro x
      change (2 : ℤ) • (x : ZMod 2) = (((2 : ℤ) * x : ℤ) : ZMod 2)
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    let c1 : LinearMap.ker mulTwoZMod := ⟨1, by
      rw [LinearMap.mem_ker]; change (2 : ℤ) • (1 : ZMod 2) = 0; decide⟩
    let δ := snakeDelta ses_int_mod_two.right.left ses_int_mod_two.right.right ses_int_mod_two.left
      ses_int_mod_two.right.left hsq1 hsq2
    δ c1 ≠ 0 ∧
    snakeCokerMap hsq1 (δ c1) = 0 ∧
    Function.Injective (snakeKerMap hsq1) ∧
    Function.Surjective (snakeCokerMap hsq2) ∧
    Function.Exact (snakeKerMap hsq1) (snakeKerMap hsq2) ∧
    Function.Exact (snakeKerMap hsq2) δ ∧
    Function.Exact (snakeCokerMap hsq1) (snakeCokerMap hsq2) := by
  intro hsq1 hsq2 c1 δ
  have hsn := snake_lemma_exact ses_int_mod_two.right.left ses_int_mod_two.right.right
    ses_int_mod_two.left ses_int_mod_two.right.left hsq1 hsq2
  have hδ := snakeDelta_eq_mkQ ses_int_mod_two.right.left ses_int_mod_two.right.right
    ses_int_mod_two.left ses_int_mod_two.right.left hsq1 hsq2 c1 (1 : ℤ) (1 : ℤ)
    (by change ((1 : ℤ) : ZMod 2) = 1; decide) (by change (2 : ℤ) * 1 = 2 * 1; rfl)
  refine ⟨?_, hsn.right.right.left.apply_apply_eq_zero c1,
    hsn.right.right.right.right.left ses_int_mod_two.left,
    hsn.right.right.right.right.right ses_int_mod_two.right.right,
    hsn.left, hsn.right.left, hsn.right.right.right.left⟩
  rw [hδ]
  intro h0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨k, hk⟩ := h0
  change (2 : ℤ) * k = 1 at hk
  omega

/-! ### 2. Chain Homotopy, Long Exact Homology, Euler–Poincaré, and Schanuel's Lemmas -/

/-- A 2-term `ZMod 2`-chain complex concentrated in degree `0`: `0 → ZMod 2`. -/
private def degZeroComplex : ModChainComplex (ZMod 2) where
  obj k := match k with | 0 => ZMod 2 | _ + 1 => PUnit
  instAddCommGroup k := match k with | 0 => inferInstance | _ + 1 => inferInstance
  instModule k := match k with | 0 => inferInstance | _ + 1 => inferInstance
  diff k := match k with | 0 => 0 | _ + 1 => 0
  diff_comp_diff k := match k with | 0 => LinearMap.zero_comp _ | _ + 1 => LinearMap.zero_comp _

/-- A contractible 2-term `ZMod 2`-chain complex `ZMod 2 --id--> ZMod 2` in degrees `1 → 0`. -/
private def contractibleComplex : ModChainComplex (ZMod 2) where
  obj k := match k with | 0 => ZMod 2 | 1 => ZMod 2 | _ + 2 => PUnit
  instAddCommGroup k := match k with
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instModule k := match k with | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  diff k := match k with | 0 => LinearMap.id | 1 => 0 | _ + 2 => 0
  diff_comp_diff k := match k with
    | 0 => LinearMap.comp_zero _
    | 1 => LinearMap.zero_comp _
    | _ + 2 => LinearMap.zero_comp _

/-- A 2-term `ZMod 2`-chain complex concentrated in degree `1`: `ZMod 2 → 0`. -/
private def degOneComplex : ModChainComplex (ZMod 2) where
  obj k := match k with | 0 => PUnit | 1 => ZMod 2 | _ + 2 => PUnit
  instAddCommGroup k := match k with
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instModule k := match k with | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  diff k := match k with | 0 => 0 | 1 => 0 | _ + 2 => 0
  diff_comp_diff k := match k with
    | 0 => LinearMap.zero_comp _
    | 1 => LinearMap.zero_comp _
    | _ + 2 => LinearMap.zero_comp _

/-- Two-step `ℤ`-chain complex `ℤ --(×2)--> ℤ` in degrees `1 → 0`, with nonzero homology
`H_0 ≃ ZMod 2`. -/
private def twoStepIntComplex : ModChainComplex ℤ where
  obj k := match k with | 0 => ℤ | 1 => ℤ | _ + 2 => PUnit
  instAddCommGroup k := match k with
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instModule _ := inferInstance
  diff k := match k with | 0 => mulTwoInt | 1 => 0 | _ + 2 => 0
  diff_comp_diff k := match k with
    | 0 => LinearMap.comp_zero _
    | 1 => LinearMap.zero_comp _
    | _ + 2 => LinearMap.zero_comp _

/-- Nontrivial chain homotopy and functoriality witness on `twoStepIntComplex` (`ℤ --(×2)--> ℤ`,
whose `H_0 ≃ ZMod 2` is nonzero): `φ = 3 • id` is homotopic to `ψ = id` via `s_0 = id`, with
`θ = -id`, exercising all 4 conjuncts of `homologyMap_functorial_and_homotopic` on nonzero
homology. -/
example :
    let φ : ChainComplexHom twoStepIntComplex twoStepIntComplex :=
      ⟨fun k => match k with | 0 => mulThreeInt | 1 => mulThreeInt | _ + 2 => 0,
       fun k => by
         rcases k with _ | _ | m
         · apply LinearMap.ext
           intro (x : ℤ)
           change (2 : ℤ) * (3 * x) = 3 * (2 * x)
           omega
         · exact LinearMap.ext fun _ => rfl
         · exact LinearMap.ext fun _ => rfl⟩
    let ψ : ChainComplexHom twoStepIntComplex twoStepIntComplex :=
      ⟨fun _ => LinearMap.id, fun _ => rfl⟩
    let θ : ChainComplexHom twoStepIntComplex twoStepIntComplex :=
      ⟨fun k => match k with | 0 => negInt | 1 => negInt | _ + 2 => 0,
       fun k => by
         rcases k with _ | _ | m
         · apply LinearMap.ext
           intro (x : ℤ)
           change (2 : ℤ) * ((-1 : ℤ) * x) = (-1 : ℤ) * (2 * x)
           omega
         · exact LinearMap.ext fun _ => rfl
         · exact LinearMap.ext fun _ => rfl⟩
    (∃ q : homologyMod twoStepIntComplex 0, q ≠ 0) ∧
    IsChainHomotopic φ ψ ∧
    homologyMap φ 0 (Submodule.mkQ _ ⟨(1 : ℤ), trivial⟩) =
      Submodule.mkQ _ ⟨(3 : ℤ), trivial⟩ ∧
    homologyMap φ 0 = homologyMap ψ 0 ∧
    homologyMap ψ 0 = LinearMap.id ∧
    homologyMap φ 0 ≠ 0 ∧
    homologyMap ⟨fun k => (θ.f k).comp (φ.f k), fun k => by
      rw [← LinearMap.comp_assoc, θ.comm k, LinearMap.comp_assoc, φ.comm k,
        ← LinearMap.comp_assoc]⟩ 0 =
      (homologyMap θ 0).comp (homologyMap φ 0) := by
  intro φ ψ θ
  let q₁ : homologyMod twoStepIntComplex 0 := Submodule.mkQ _ ⟨(1 : ℤ), trivial⟩
  have hq₁ : q₁ ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ :=
      LinearMap.mem_range.mp (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
    dsimp only [twoStepIntComplex] at k hk
    change (2 : ℤ) * k = 1 at hk
    omega
  have hht : IsChainHomotopic φ ψ := by
    refine ⟨fun k => match k with
      | 0 => (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      | _ + 1 => 0, ?_, fun n => ?_⟩
    · apply LinearMap.ext
      intro x
      dsimp only [twoStepIntComplex] at x
      change (3 : ℤ) * x - x = 2 * x
      omega
    · cases n with
      | zero =>
        apply LinearMap.ext
        intro x
        dsimp only [twoStepIntComplex] at x
        change (3 : ℤ) * x - x = 0 + 2 * x
        omega
      | succ m =>
        apply LinearMap.ext
        intro _
        rfl
  have hfunc := homologyMap_functorial_and_homotopic φ ψ θ
  have hφψ : homologyMap φ 0 = homologyMap ψ 0 := hfunc.right.right.right hht 0
  have hψid : homologyMap ψ 0 = LinearMap.id := hfunc.right.left 0
  have hφne : homologyMap φ 0 ≠ 0 := by
    intro h0
    apply hq₁
    have h1 := LinearMap.congr_fun (h0.symm.trans (hφψ.trans hψid)) q₁
    simpa using h1.symm
  exact ⟨⟨q₁, hq₁⟩, hht, hfunc.left 0 ⟨(1 : ℤ), trivial⟩, hφψ, hψid, hφne,
    hfunc.right.right.left 0⟩

/-- Concrete Long Exact Homology witness on `0 → degZeroComplex → contractibleComplex →
degOneComplex → 0`: the connecting map `δ_0 : H_1(C) → H_0(A)` sends `[1] ↦ [1] ≠ 0`, exercising
`connectingHom`, `connectingHom_mk_eq`, and all 4 conjuncts of `long_exact_homology_sequence`. -/
example :
    let ι : ChainComplexHom degZeroComplex contractibleComplex :=
      ⟨fun k => match k with | 0 => LinearMap.id | _ + 1 => 0,
       fun k => by
         cases k with
         | zero => apply LinearMap.ext; intro _; rfl
         | succ m => cases m <;> (apply LinearMap.ext; intro _; rfl)⟩
    let π : ChainComplexHom contractibleComplex degOneComplex :=
      ⟨fun k => match k with | 0 => 0 | 1 => LinearMap.id | _ + 2 => 0,
       fun k => by
         cases k with
         | zero => apply LinearMap.ext; intro _; rfl
         | succ m => cases m <;> (apply LinearMap.ext; intro _; rfl)⟩
    ∃ hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n),
      let c1 : cyclesSubmod degOneComplex 1 := ⟨(1 : ZMod 2), rfl⟩
      connectingHom hses 0 (Submodule.mkQ _ c1) ≠ 0 ∧
      Function.Exact (homologyMap ι 0) (homologyMap π 0) ∧
      Function.Exact (homologyMap π 1) (connectingHom hses 0) ∧
      Function.Exact (connectingHom hses 0) (homologyMap ι 0) ∧
      Function.Surjective (homologyMap π 0) := by
  intro ι π
  have hses : ∀ n : ℕ, IsShortExact (ι.f n) (π.f n) := fun n => by
    rcases n with _ | _ | m
    · exact ⟨Function.injective_id, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩, fun _ => ⟨0, rfl⟩⟩
    · exact ⟨fun _ _ _ => rfl, fun x => ⟨fun hx => ⟨PUnit.unit, hx.symm⟩, fun ⟨_, hx⟩ => hx.symm⟩,
        Function.surjective_id⟩
    · exact ⟨fun _ _ _ => rfl, by
        intro x
        change (0 : PUnit →ₗ[ZMod 2] PUnit) x = 0 ↔ x ∈ Set.range (0 : PUnit →ₗ[ZMod 2] PUnit)
        exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩,
        fun _ => ⟨PUnit.unit, rfl⟩⟩
  have hles := long_exact_homology_sequence hses
  refine ⟨hses, ?_, hles.left 0, hles.right.left 0, hles.right.right.left 0,
    hles.right.right.right⟩
  let c1 : cyclesSubmod degOneComplex 1 := ⟨(1 : ZMod 2), rfl⟩
  let a1 : cyclesSubmod degZeroComplex 0 := ⟨(1 : ZMod 2), trivial⟩
  have hδ := connectingHom_mk_eq hses c1 (1 : ZMod 2) a1 rfl rfl
  rw [hδ]
  intro h0
  have hmem := Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨k, hk⟩ := hmem
  change (0 : ZMod 2) = 1 at hk
  exact (by decide : (0 : ZMod 2) ≠ 1) hk

/-- A concrete 3-term `ZMod 2`-chain complex `(ZMod 2)^1 → (ZMod 2)^3 → (ZMod 2)^2` with
`d_0(x, y, z) = (x, 0)` and `d_1(t) = (0, t, 0)`. -/
private def sampleComplex : ModChainComplex (ZMod 2) where
  obj k := match k with
    | 0 => Fin 2 → ZMod 2
    | 1 => Fin 3 → ZMod 2
    | 2 => Fin 1 → ZMod 2
    | _ + 3 => PUnit
  instAddCommGroup k := match k with
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  instModule k := match k with
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  diff k := match k with
    | 0 =>
      { toFun := fun v => ![v 0, 0]
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
    | 1 =>
      { toFun := fun w => ![0, w 0, 0]
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
    | 2 => 0
    | _ + 3 => 0
  diff_comp_diff k := match k with
    | 0 => by ext w i; fin_cases i <;> simp
    | 1 => LinearMap.comp_zero _
    | 2 => LinearMap.zero_comp _
    | _ + 3 => LinearMap.zero_comp _

private instance sampleComplex_fd (k : ℕ) : FiniteDimensional (ZMod 2) (sampleComplex.obj k) :=
  match k with
  | 0 => show FiniteDimensional (ZMod 2) (Fin 2 → ZMod 2) from inferInstance
  | 1 => show FiniteDimensional (ZMod 2) (Fin 3 → ZMod 2) from inferInstance
  | 2 => show FiniteDimensional (ZMod 2) (Fin 1 → ZMod 2) from inferInstance
  | _ + 3 => show FiniteDimensional (ZMod 2) PUnit from inferInstance

/-- Concrete Euler–Poincaré identity on `sampleComplex` at `N = 2`: both conjuncts hold and the
alternating sum equals `2 - 3 + 1 = 0`. -/
example :
    (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (Module.finrank (ZMod 2) (sampleComplex.obj k) : ℤ)) =
      (∑ k ∈ Finset.range 3,
        (-1 : ℤ) ^ k * (Module.finrank (ZMod 2) (homologyMod sampleComplex k) : ℤ)) ∧
    (∑ k ∈ Finset.range 3,
      (-1 : ℤ) ^ k * (Module.finrank (ZMod 2) (homologyMod sampleComplex k) : ℤ)) = 0 := by
  have hep := euler_poincare_characteristic sampleComplex 2
  have heq := hep.right rfl
  refine ⟨heq, heq.symm.trans ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have h0 : Module.finrank (ZMod 2) (sampleComplex.obj 0) = 2 := by
    change Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2; simp
  have h1 : Module.finrank (ZMod 2) (sampleComplex.obj 1) = 3 := by
    change Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3; simp
  have h2 : Module.finrank (ZMod 2) (sampleComplex.obj 2) = 1 := by
    change Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1; simp
  rw [h0, h1, h2]
  decide

/-- Concrete Schanuel's Lemma witness on two projective presentations of `ZMod 2` over `ℤ`. -/
example :
    Nonempty ((ℤ × LinearMap.ker (modTwoInt.comp (LinearMap.fst ℤ ℤ ℤ))) ≃ₗ[ℤ]
      ((ℤ × ℤ) × LinearMap.ker modTwoInt)) :=
  schanuel_lemma (p₁ := modTwoInt) (p₂ := modTwoInt.comp (LinearMap.fst ℤ ℤ ℤ))
    ses_int_mod_two.right.right fun y =>
      let ⟨x, hx⟩ := ses_int_mod_two.right.right y
      ⟨(x, (0 : ℤ)), hx⟩

/-- Length-2 projective syzygy chain for `ZMod 2` over `ZMod 2`:
`0 → ZMod 2 --id--> ZMod 2 --0--> ZMod 2 --id--> ZMod 2 → 0`. -/
private def syzChainMin : FiniteProjSyzygyChain (ZMod 2) (ZMod 2) 2 where
  proj _ := ZMod 2
  syzygy := ZMod 2
  aug _ := LinearMap.id
  diff _ _ := 0
  inc _ _ := LinearMap.id
  zeroEquiv h := absurd h (by decide)
  aug_surjective _ := Function.surjective_id
  exact_zero _ := by rw [LinearMap.exact_iff, LinearMap.range_zero, LinearMap.ker_id]
  exact_mid _ hj := by omega
  exact_inc_one _ hk := by omega
  exact_inc_succ _ _ _ := by rw [LinearMap.exact_iff, LinearMap.range_id, LinearMap.ker_zero]
  inc_injective _ _ := Function.injective_id

/-- Stabilized length-2 projective syzygy chain for `ZMod 2` over `ZMod 2` with
`P_0 = P_1 = ZMod 2 × ZMod 2`, `aug = fst`, `d_0 = (a, b) ↦ (0, a)`, and `inc = inr`. -/
private def syzChainStab : FiniteProjSyzygyChain (ZMod 2) (ZMod 2) 2 where
  proj _ := ZMod 2 × ZMod 2
  syzygy := ZMod 2
  aug _ := LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)
  diff _ _ := (LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2)).comp
    (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
  inc _ _ := LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2)
  zeroEquiv h := absurd h (by decide)
  aug_surjective _ y := ⟨(y, 0), rfl⟩
  exact_zero _ := by
    intro ⟨a, b⟩
    simp only [LinearMap.fst_apply, Set.mem_range, LinearMap.comp_apply, LinearMap.inr_apply]
    exact ⟨fun ha => ⟨(b, 0), Prod.ext ha.symm rfl⟩, fun ⟨p, hp⟩ => (congrArg Prod.fst hp).symm⟩
  exact_mid _ hj := by omega
  exact_inc_one _ hk := by omega
  exact_inc_succ _ _ _ := by
    intro ⟨a, b⟩
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inr_apply, Prod.mk_eq_zero,
      true_and, Set.mem_range]
    exact ⟨fun ha => ⟨b, Prod.ext ha.symm rfl⟩, fun ⟨c, hc⟩ => (congrArg Prod.fst hc).symm⟩
  inc_injective _ _ _ _ h := congrArg Prod.snd h

/-- Concrete Long Schanuel witness at `k = 2` on `syzChainMin` and `syzChainStab`, exercising both
the stable isomorphism and projectivity equivalence of `long_schanuel_and_proj_invariance`. -/
example :
    Nonempty ((syzChainMin.syzygy ×
        (∀ i : {i : Fin 2 // (2 - 1 - i.val) % 2 = 0}, syzChainStab.proj i.val) ×
        (∀ i : {i : Fin 2 // (2 - 1 - i.val) % 2 = 1}, syzChainMin.proj i.val)) ≃ₗ[ZMod 2]
      (syzChainStab.syzygy ×
        (∀ i : {i : Fin 2 // (2 - 1 - i.val) % 2 = 0}, syzChainMin.proj i.val) ×
        (∀ i : {i : Fin 2 // (2 - 1 - i.val) % 2 = 1}, syzChainStab.proj i.val))) ∧
    Module.Projective (ZMod 2) syzChainStab.syzygy := by
  have hls := long_schanuel_and_proj_invariance syzChainMin syzChainStab
  exact ⟨hls.left, hls.right.mp inferInstance⟩

/-! ### 3. Koszul Complex, Acyclicity, Hilbert's Syzygy Theorem, and Sharpness -/

/-- Exterior insertion sign concrete checks. -/
example : koszulInsertSign ({0, 2} : Finset (Fin 3)) 1 = -1 := by decide
example : koszulInsertSign ({0, 1} : Finset (Fin 3)) 2 = 1 := by decide

/-- Direct Koszul `d_0 ∘ d_1 = 0` check on `![2, 3]` over `ℤ`. -/
example : (koszulDiff ![(2 : ℤ), 3] 0).comp (koszulDiff ![(2 : ℤ), 3] 1) = 0 :=
  koszulDiff_comp_koszulDiff ![(2 : ℤ), 3] 0

/-- Koszul complex rank, degree-`0` homology, and nontrivial `Module.annihilator` on `![2, 4]`
over `ℤ`, where `H_1(K(2, 4)) ≃ ZMod 2` is nonzero so `2 ∈ annihilator` and `1 ∉ annihilator`. -/
example :
    Fintype.card (KoszulSimplex 2 1) = 2 ∧
    Nonempty (homologyMod (koszulComplex ![(2 : ℤ), 4]) 0 ≃ₗ[ℤ]
      (ℤ ⧸ Ideal.span (Set.range ![(2 : ℤ), 4]))) ∧
    (∃ q : homologyMod (koszulComplex ![(2 : ℤ), 4]) 1, q ≠ 0) ∧
    (2 : ℤ) ∈ Module.annihilator ℤ (homologyMod (koszulComplex ![(2 : ℤ), 4]) 1) ∧
    (1 : ℤ) ∉ Module.annihilator ℤ (homologyMod (koszulComplex ![(2 : ℤ), 4]) 1) := by
  let x : Fin 2 → ℤ := ![(2 : ℤ), 4]
  let z : KoszulSimplex 2 1 → ℤ := fun S => if (0 : Fin 2) ∈ S.val then 2 else -1
  have hz : z ∈ cyclesSubmod (koszulComplex x) 1 := by
    change koszulDiff x 0 z = 0
    funext T
    have hT : T.val = ∅ := Finset.card_eq_zero.mp T.property
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, hT,
      Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, koszulInsertSign, Finset.filter_empty,
      Finset.card_empty, pow_zero, x, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.mem_insert_self, Pi.zero_apply]
    have h01 : (0 : Fin 2) ∉ insert (1 : Fin 2) (∅ : Finset (Fin 2)) := by decide
    simp only [h01, ↓reduceIte]
    norm_num
  let q : homologyMod (koszulComplex x) 1 := Submodule.mkQ _ ⟨z, hz⟩
  have hq : q ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ :=
      LinearMap.mem_range.mp (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
    have hval := congrFun hg ⟨{1}, by decide⟩
    change koszulDiff x 1 g ⟨{1}, by decide⟩ = z ⟨{1}, by decide⟩ at hval
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      Finset.mem_singleton, zero_ne_one, not_false_eq_true, ↓reduceDIte, not_true_eq_false,
      add_zero, x, z, Matrix.cons_val_zero, ↓reduceIte] at hval
    have hsign : koszulInsertSign ({1} : Finset (Fin 2)) 0 = 1 := by decide
    rw [hsign, Int.cast_one, one_mul] at hval
    omega
  have hnot1 : (1 : ℤ) ∉ Module.annihilator ℤ (homologyMod (koszulComplex x) 1) := by
    intro h1
    exact hq (by simpa using Module.mem_annihilator.mp h1 q)
  have hk := koszulComplex_rank_and_homology_zero x 1
  exact ⟨hk.left, hk.right.left, ⟨q, hq⟩, hk.right.right (Ideal.subset_span ⟨0, rfl⟩), hnot1⟩

/-- Direct `koszul_acyclic_of_isWeaklyRegular` witness on the weakly regular sequence `[2, 3]`
over `ℤ`: `H_0 ≃ ℤ ⧸ (2, 3)` and `H_1 = 0`. -/
example :
    Nonempty (homologyMod (koszulComplex ![(2 : ℤ), 3]) 0 ≃ₗ[ℤ]
      (ℤ ⧸ Ideal.span (Set.range ![(2 : ℤ), 3]))) ∧
    Subsingleton (homologyMod (koszulComplex ![(2 : ℤ), 3]) 1) ∧
    (⊤ : Submodule ℤ (homologyMod (koszulComplex ![(2 : ℤ), 3]) 1)) = ⊥ := by
  have hreg : RingTheory.Sequence.IsWeaklyRegular ℤ (List.ofFn ![(2 : ℤ), 3]) := by
    have hlist : List.ofFn ![(2 : ℤ), 3] = [2, 3] := by decide
    rw [hlist, RingTheory.Sequence.isWeaklyRegular_iff_fin]
    intro ⟨i, hi⟩
    have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      dsimp only at hab
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
      rw [Submodule.Quotient.eq]
      change (2 : ℤ) * a - 2 * b ∈ (Ideal.ofList [] • (⊤ : Submodule ℤ ℤ)) at hab
      change a - b ∈ (Ideal.ofList [] • (⊤ : Submodule ℤ ℤ))
      rw [Ideal.ofList_nil, Ideal.smul_eq_mul, Ideal.bot_mul, Submodule.mem_bot] at hab ⊢
      omega
    · intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      dsimp only at hab
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
      rw [Submodule.Quotient.eq]
      change (3 : ℤ) * a - 3 * b ∈ (Ideal.ofList [2] • (⊤ : Submodule ℤ ℤ)) at hab
      change a - b ∈ (Ideal.ofList [2] • (⊤ : Submodule ℤ ℤ))
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList] at hab ⊢
      have hset : {r : ℤ | r ∈ ([2] : List ℤ)} = {(2 : ℤ)} := by ext; simp
      rw [hset, Ideal.mem_span_singleton] at hab ⊢
      obtain ⟨k, hk⟩ := hab
      exact ⟨k - (a - b), by omega⟩
  have hacyc := koszul_acyclic_of_isWeaklyRegular hreg
  exact ⟨hacyc.left, (hacyc.right 1 le_rfl).left, (hacyc.right 1 le_rfl).right⟩

/-- Hilbert's Syzygy Theorem witness for `S ⧸ (X_0, X_1)` over `ZMod 2` (`n = 2`): extracts a
concrete length-`2` free resolution with surjective augmentation. -/
example :
    let S := MvPolynomial (Fin 2) (ZMod 2)
    let M := S ⧸ Ideal.span (Set.range (MvPolynomial.X : Fin 2 → S))
    (∃ r : ℕ, r ≤ 2 ∧ Nonempty (FiniteFreeResolution S M r)) ∧
    ∃ R : FiniteFreeResolution S M 2, Function.Surjective R.aug := by
  intro S M
  have hh := hilbert_syzygy_theorem (ZMod 2) 2 M
  obtain ⟨R⟩ := hh.right
  exact ⟨hh.left, ⟨R, R.aug_surjective⟩⟩

/-- Hilbert Syzygy Sharpness witness at `n = 2` over `ZMod 2`: Betti numbers `(1, 2, 1)`,
`finrank (ZMod 2) (H_2(K(0))) = 1`, and no projective/free resolution of length `0` or `1`. -/
example :
    let S := MvPolynomial (Fin 2) (ZMod 2)
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin 2 → S))
    (∃ R : FiniteFreeResolution S (S ⧸ maxId) 2,
      R.rk 0 = 1 ∧ R.rk 1 = 2 ∧ R.rk 2 = 1) ∧
    Module.finrank (ZMod 2) (homologyMod (koszulComplex (0 : Fin 2 → ZMod 2)) 2) = 1 ∧
    ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) 0) ∧
    ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) 1) ∧
    ¬ Nonempty (FiniteFreeResolution S (S ⧸ maxId) 1) := by
  obtain ⟨⟨R, hR⟩, hfin, hno⟩ := hilbert_syzygy_sharpness (ZMod 2) 2
  refine ⟨⟨R, hR 0, hR 1, hR 2⟩, hfin, (hno 0 (by omega)).left, (hno 1 (by omega)).left,
    (hno 1 (by omega)).right⟩

/-- Hilbert Syzygy Sharpness witness at `n = 3` over `ℚ`: Betti numbers `(1, 3, 3, 1)`,
`finrank ℚ (H_3(K(0))) = 1`, and no length-`2` projective or free resolution. -/
example :
    let S := MvPolynomial (Fin 3) ℚ
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin 3 → S))
    (∃ R : FiniteFreeResolution S (S ⧸ maxId) 3, R.rk 1 = 3 ∧ R.rk 3 = 1) ∧
    Module.finrank ℚ (homologyMod (koszulComplex (0 : Fin 3 → ℚ)) 3) = 1 ∧
    ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) 2) ∧
    ¬ Nonempty (FiniteFreeResolution S (S ⧸ maxId) 2) := by
  obtain ⟨⟨R, hR⟩, hfin, hno⟩ := hilbert_syzygy_sharpness ℚ 3
  exact ⟨⟨R, hR 1, hR 3⟩, hfin, (hno 2 (by omega)).left, (hno 2 (by omega)).right⟩

/-! ### 4. Standard-Axiom `#guard_msgs` Verification for All 38 Public Declarations -/

/-- info: 'Cslib.Algebra.Homological.IsShortExact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IsShortExact

/--
info: 'Cslib.Algebra.Homological.four_lemma_injective' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_lemma_injective

/--
info: 'Cslib.Algebra.Homological.four_lemma_surjective' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_lemma_surjective

/--
info: 'Cslib.Algebra.Homological.five_lemma_bijective' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms five_lemma_bijective

/--
info: 'Cslib.Algebra.Homological.nine_lemma_three_by_three' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nine_lemma_three_by_three

/-- info: 'Cslib.Algebra.Homological.snakeKerMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms snakeKerMap

/--
info: 'Cslib.Algebra.Homological.snakeCokerMap' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms snakeCokerMap

/--
info: 'Cslib.Algebra.Homological.snakeDelta' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms snakeDelta

/--
info: 'Cslib.Algebra.Homological.snakeDelta_eq_mkQ' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms snakeDelta_eq_mkQ

/--
info: 'Cslib.Algebra.Homological.snake_lemma_exact' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms snake_lemma_exact

/-- info: 'Cslib.Algebra.Homological.ModChainComplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModChainComplex

/-- info: 'Cslib.Algebra.Homological.cyclesSubmod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cyclesSubmod

/--
info: 'Cslib.Algebra.Homological.boundariesSubmod' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boundariesSubmod

/--
info: 'Cslib.Algebra.Homological.homologyMod' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homologyMod

/--
info: 'Cslib.Algebra.Homological.instAddCommGroupHomologyMod' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instAddCommGroupHomologyMod

/--
info: 'Cslib.Algebra.Homological.instModuleHomologyMod' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instModuleHomologyMod

/-- info: 'Cslib.Algebra.Homological.ChainComplexHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChainComplexHom

/--
info: 'Cslib.Algebra.Homological.homologyMap' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homologyMap

/-- info: 'Cslib.Algebra.Homological.IsChainHomotopic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsChainHomotopic

/--
info: 'Cslib.Algebra.Homological.homologyMap_functorial_and_homotopic' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homologyMap_functorial_and_homotopic

/--
info: 'Cslib.Algebra.Homological.connectingHom' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms connectingHom

/--
info: 'Cslib.Algebra.Homological.connectingHom_mk_eq' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms connectingHom_mk_eq

/--
info: 'Cslib.Algebra.Homological.long_exact_homology_sequence' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms long_exact_homology_sequence

/--
info: 'Cslib.Algebra.Homological.euler_poincare_characteristic' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euler_poincare_characteristic

/--
info: 'Cslib.Algebra.Homological.schanuel_lemma' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schanuel_lemma

/--
info: 'Cslib.Algebra.Homological.FiniteProjSyzygyChain' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FiniteProjSyzygyChain

/--
info: 'Cslib.Algebra.Homological.long_schanuel_and_proj_invariance' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms long_schanuel_and_proj_invariance

/-- info: 'Cslib.Algebra.Homological.KoszulSimplex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KoszulSimplex

/-- info: 'Cslib.Algebra.Homological.koszulInsertSign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms koszulInsertSign

/--
info: 'Cslib.Algebra.Homological.koszulDiff' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszulDiff

/--
info: 'Cslib.Algebra.Homological.koszulDiff_comp_koszulDiff' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszulDiff_comp_koszulDiff

/--
info: 'Cslib.Algebra.Homological.koszulComplex' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszulComplex

/--
info: 'Cslib.Algebra.Homological.koszulComplex_rank_and_homology_zero' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszulComplex_rank_and_homology_zero

/--
info: 'Cslib.Algebra.Homological.koszul_acyclic_of_isWeaklyRegular' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszul_acyclic_of_isWeaklyRegular

/--
info: 'Cslib.Algebra.Homological.FiniteFreeResolution' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FiniteFreeResolution

/--
info: 'Cslib.Algebra.Homological.FiniteProjResolution' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FiniteProjResolution

/--
info: 'Cslib.Algebra.Homological.hilbert_syzygy_theorem' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_syzygy_theorem

/--
info: 'Cslib.Algebra.Homological.hilbert_syzygy_sharpness' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_syzygy_sharpness

end CslibFrontierTests.Foundations.Algebra.Homological
