/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.ComplexExpect
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular and finite-field small-bias distributions, powering, and complex Viola iteration

Shared additive-character small-bias infrastructure over `ι → ZMod p` and `ι → F` for arbitrary
finite fields `F`, together with additive `PMF` convolution, complex phase fooling, extension-field
Alon–Goldreich–Håstad–Peralta powering [AlonGoldreichHastadPeralta1992], the `Bool ↔ ZMod 2`
small-bias and fooling bridge, and the derivative-graded complex Viola induction shared by
`CslibFrontier.Probability.SmallBias.ViolaLowDegree`,
`CslibFrontier.Probability.SmallBias.ViolaFiniteField`, and
`CslibFrontier.Probability.Fooling.ModCompositePolyPRG.Generator`.

## Main definitions

* `Cslib.Probability.IsModSmallBias`: `lam`-biased distributions on `ι → ZMod p`.
* `Cslib.Probability.IsFieldSmallBias`: `ε`-biased distributions on `ι → F` across all nontrivial
  additive characters `ψ : AddChar F ℂ`.
* `Cslib.Probability.poweringField`: extension-field AGHP powering map over `Fin n → F`.
* `Cslib.Probability.FoolsPhase`: complex phase fooling on `ι → ZMod r`.
* `Cslib.Probability.modBindAdd`, `Cslib.Probability.modSumDist`: independent additive convolution
  of distributions on an additive monoid.

## Main results

* `Cslib.Probability.sum_addChar_dotProduct_eq_zero`: nontrivial linear character sum vanishes.
* `Cslib.Probability.isFieldSmallBias_of_single_addChar`: single-character sufficiency for
  `IsFieldSmallBias`.
* `Cslib.Probability.isFieldSmallBias_iff_isModSmallBias`: prime-field equivalence between
  `IsFieldSmallBias (ZMod p)` and `IsModSmallBias p`.
* `Cslib.Probability.isModSmallBias_map_basis`: transporting `IsFieldSmallBias F` along an
  additive coordinate equivalence `F ≃+ (κ → ZMod p)` to `IsModSmallBias p`.
* `Cslib.Probability.isFieldSmallBias_poweringField`: `((n - 1) / |E|)`-bias bound for
  `poweringField`.
* `Cslib.Probability.map_modBindAdd`, `Cslib.Probability.map_modSumDist`,
  `Cslib.Probability.modSumDist_eq_modBindAdd_last`: functoriality and last-summand peeling for
  additive `PMF` convolution.
* `Cslib.Probability.viola_iter_foolsPhase`, `Cslib.Probability.viola_modSumDist_foolsPhase`:
  generalized complex Viola induction for derivative-graded classes over `ι → ZMod p`.
* `Cslib.Probability.zmodPiChar_toZModSpace`,
  `Cslib.Probability.isModSmallBias_two_map_toZModSpace_iff`,
  `Cslib.Probability.foolsPhase_map_toZModSpace_iff`: exact `Bool ↔ ZMod 2` bridge
  between `IsSmallBias`/`Fools` and `IsModSmallBias 2`/`FoolsPhase` via
  `Cslib.BitString.toZModSpace`.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.Probability

open Finset Cslib.Fourier Cslib.Probability.PMF
open scoped BigOperators ComplexConjugate Cslib.Probability.PMF

/-! ### 1. Finite-field additive characters and small-bias distributions -/

/-- A distribution `D` on `ι → ZMod p` is *`lam`-biased* if every nontrivial Fourier character
`zmodPiChar α` (`α ≠ 0`) has expectation of norm at most `lam` under `D`. -/
@[expose] def IsModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [NeZero p]
    (lam : ℝ) (D : PMF (ι → ZMod p)) : Prop :=
  ∀ α : ι → ZMod p, α ≠ 0 →
    ‖∑ x : ι → ZMod p, ((D x).toReal : ℂ) * zmodPiChar α x‖ ≤ lam

/-- Monotonicity of `IsModSmallBias` in the bias bound. -/
theorem IsModSmallBias.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]
    {lam₁ lam₂ : ℝ} {D : PMF (ι → ZMod p)}
    (h : IsModSmallBias p lam₁ D) (hle : lam₁ ≤ lam₂) : IsModSmallBias p lam₂ D :=
  fun α hα => (h α hα).trans hle

/-- All-finite-field `ε`-biased law over `ι → F` across all nontrivial `ψ : AddChar F ℂ`. -/
@[expose] def IsFieldSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [Field F] [Fintype F] (ε : ℝ) (D : PMF (ι → F)) : Prop :=
  ∀ ψ : AddChar F ℂ, ψ ≠ 1 → ∀ α : ι → F, α ≠ 0 →
    ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ (∑ i : ι, α i * x i)‖ ≤ ε

/-- Every additive character on a finite field is a multiplicative shift of any fixed nontrivial
character `ψ₀`. -/
private theorem exists_addChar_eq_mulShift {F : Type*} [Field F] [Finite F]
    {ψ₀ : AddChar F ℂ} (hψ₀ : ψ₀ ≠ 1) (ψ : AddChar F ℂ) :
    ∃ c : F, ψ = ψ₀.mulShift c := by
  cases nonempty_fintype F
  have hbij : Function.Bijective (fun c : F => ψ₀.mulShift c) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ₀),
        (AddChar.card_eq (α := F)).symm⟩
  obtain ⟨c, hc⟩ := hbij.surjective ψ
  exact ⟨c, hc.symm⟩

/-- A nontrivial linear character `x ↦ ψ (∑ i, α i * x i)` (`α ≠ 0`) sums to `0` over `ι → F`. -/
theorem sum_addChar_dotProduct_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {α : ι → F} (hα : α ≠ 0) :
    ∑ x : ι → F, ψ (∑ i : ι, α i * x i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hprod : ∑ x : ι → F, ψ (∑ i : ι, α i * x i) = ∏ i : ι, ∑ t : F, ψ (α i * t) := by
    simp_rw [Cslib.ForMathlib.AddChar.map_sum_eq_prod]
    exact (Fintype.prod_sum fun i t => ψ (α i * t)).symm
  rw [hprod]
  exact Finset.prod_eq_zero (mem_univ i₀)
    (AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hi₀))

private theorem zmod_stdAddChar_ne_one (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := fun h =>
  one_ne_zero (ZMod.injective_stdAddChar (N := p)
    (by simpa [one_apply] using congrArg (fun χ : AddChar (ZMod p) ℂ => χ 1) h))

/-- Single-character sufficiency for `IsFieldSmallBias F ε D`: if every nontrivial linear
character `x ↦ ψ₀ (∑ i, α i * x i)` has expectation of norm at most `ε` under `D` for a fixed
additive character `ψ₀`, then `D` is `ε`-biased across all nontrivial characters. -/
theorem isFieldSmallBias_of_single_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] (ψ₀ : AddChar F ℂ) {ε : ℝ} {D : PMF (ι → F)}
    (h : ∀ α : ι → F, α ≠ 0 → ‖∑ x : ι → F, ((D x).toReal : ℂ) * ψ₀ (∑ i, α i * x i)‖ ≤ ε) :
    IsFieldSmallBias F ε D := by
  intro ψ hψ α hα
  by_cases hψ₀ : ψ₀ = 1
  · subst hψ₀
    have h1 : (1 : ℝ) ≤ ε := by
      simpa [one_apply, sum_toReal_complex] using h α hα
    exact (norm_sum_toReal_mul_le D _ fun x => (AddChar.norm_apply ψ _).le).trans h1
  · obtain ⟨c, rfl⟩ := exists_addChar_eq_mulShift hψ₀ ψ
    have hc : c ≠ 0 := by
      rintro rfl
      exact hψ (AddChar.mulShift_zero ψ₀)
    have hcα : (fun i => c * α i) ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
      exact fun h0 => mul_ne_zero hc hi₀ (congrFun h0 i₀)
    have heq (x : ι → F) :
        ψ₀.mulShift c (∑ i : ι, α i * x i) = ψ₀ (∑ i : ι, (c * α i) * x i) := by
      rw [AddChar.mulShift_apply, Finset.mul_sum]
      exact congrArg ψ₀ (sum_congr rfl fun i _ => by ring)
    simp_rw [heq]
    exact h (fun i => c * α i) hcα

/-- Prime-field equivalence `IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D`. -/
theorem isFieldSmallBias_iff_isModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (ε : ℝ) (D : PMF (ι → ZMod p)) :
    IsFieldSmallBias (ZMod p) ε D ↔ IsModSmallBias p ε D := by
  constructor
  · intro h α hα
    simpa only [zmodPiChar_apply] using h ZMod.stdAddChar (zmod_stdAddChar_ne_one p) α hα
  · intro h
    refine isFieldSmallBias_of_single_addChar ZMod.stdAddChar fun α hα => ?_
    simpa only [zmodPiChar_apply] using h α hα

/-- Transporting an `ε`-biased distribution over `ι → F` along an additive coordinate equivalence
`eF : F ≃+ (κ → ZMod p)` (`p ≠ 0`) yields an `ε`-biased distribution on `ι × κ → ZMod p`. -/
theorem isModSmallBias_map_basis {ι κ F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Field F] [Fintype F] {p : ℕ} [NeZero p]
    (eF : F ≃+ (κ → ZMod p))
    {ε : ℝ} {D : PMF (ι → F)} (hD : IsFieldSmallBias F ε D) :
    IsModSmallBias p ε (D.map fun x (ij : ι × κ) => eF (x ij.1) ij.2) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  intro β hβ
  have hchar_i (i : ι) : ∃ a : F,
      ∀ u : F, ZMod.stdAddChar (∑ j : κ, β (i, j) * eF u j) = ψ₀ (a * u) := by
    let χi : AddChar F ℂ :=
      { toFun := fun u => ZMod.stdAddChar (∑ j : κ, β (i, j) * eF u j)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun _ _ => by
          rw [← AddChar.map_add_eq_mul]
          exact congrArg _ (by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by simp [mul_add]) }
    obtain ⟨a, ha⟩ := exists_addChar_eq_mulShift hψ₀ χi
    exact ⟨a, fun u => congrArg (fun f : AddChar F ℂ => f u) ha⟩
  choose α hα_eq using hchar_i
  have hα_ne : α ≠ 0 := by
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hβ
    intro h0
    have hval := hα_eq i₀ (eF.symm (Pi.single j₀ 1))
    rw [congrFun h0 i₀, Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one] at hval
    simp only [eF.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte] at hval
    exact hij (ZMod.injective_stdAddChar (by simpa using hval))
  rw [sum_map_mul_complex]
  have hchi (x : ι → F) :
      zmodPiChar β (fun ij : ι × κ => eF (x ij.1) ij.2) = ψ₀ (∑ i : ι, α i * x i) := by
    simp only [zmodPiChar_apply, Fintype.sum_prod_type]
    rw [Cslib.ForMathlib.AddChar.map_sum_eq_prod, Cslib.ForMathlib.AddChar.map_sum_eq_prod]
    exact prod_congr rfl fun i _ => hα_eq i (x i)
  simp_rw [hchi]
  exact hD ψ₀ hψ₀ α hα_ne

/-! ### 2. Extension-field AGHP powering -/

/-- Extension-field AGHP powering map `(x, y) ↦ (⟨x ^ i, y⟩_F)_{i < n}`
[AlonGoldreichHastadPeralta1992], generalizing `Cslib.BitString.powering` (`ZMod 2`) to arbitrary
base semirings `F` (used for finite extension fields in `isFieldSmallBias_poweringField`). -/
@[expose] def poweringField {F E : Type*} [Semiring F] [AddCommMonoid E] [Pow E ℕ] [Module F E]
    {s : ℕ} (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) (seed : E × E) : Fin n → F :=
  fun i => ∑ j : Fin s, coords (seed.fst ^ i.val) j * coords seed.snd j

/-- Small-bias bound `(n - 1) / |E|` for `poweringField`. -/
theorem isFieldSmallBias_poweringField {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {s : ℕ} (coords : E ≃ₗ[F] (Fin s → F)) (n : ℕ) :
    IsFieldSmallBias F (((n - 1 : ℕ) : ℝ) / (Fintype.card E : ℝ))
      ((PMF.uniformOfFintype (E × E)).map (poweringField coords n)) := by
  classical
  intro ψ hψ α hα
  have hE_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hE_ne : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  let β : Fin n → E := fun i => algebraMap F E (α i)
  have hdot (x y : E) :
      ∑ i : Fin n, α i * poweringField coords n (x, y) i =
        ∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * coords y j := by
    have hpoly : (∑ i : Fin n, β i * x ^ i.val) = ∑ i : Fin n, α i • x ^ i.val :=
      sum_congr rfl fun i _ => (Algebra.smul_def (α i) (x ^ i.val)).symm
    rw [hpoly, map_sum]
    simp_rw [poweringField, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hinner (x : E) :
      ∑ y : E, ψ (∑ i : Fin n, α i * poweringField coords n (x, y) i) =
        if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0 := by
    simp_rw [hdot x]
    rw [Fintype.sum_equiv coords.toEquiv
      (fun y => ψ (∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * coords y j))
      (fun w => ψ (∑ j : Fin s, coords (∑ i : Fin n, β i * x ^ i.val) j * w j)) (fun _ => rfl)]
    by_cases hx : ∑ i : Fin n, β i * x ^ i.val = 0
    · simp only [hx, ↓reduceIte, map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast (Fintype.card_congr coords.toEquiv).symm
    · simp only [hx, ↓reduceIte]
      exact sum_addChar_dotProduct_eq_zero hψ
        (by rwa [ne_eq, map_eq_zero_iff coords coords.injective])
  simp_rw [hinner]
  have hsum_roots :
      (Fintype.card E : ℂ)⁻¹ * (Fintype.card E : ℂ)⁻¹ *
        ∑ x : E, (if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0) =
      (#(univ.filter fun x : E => ∑ i : Fin n, β i * x ^ i.val = 0) : ℂ) /
        (Fintype.card E : ℂ) := by
    have hite (x : E) :
        (if ∑ i : Fin n, β i * x ^ i.val = 0 then (Fintype.card E : ℂ) else 0) =
          (Fintype.card E : ℂ) * if ∑ i : Fin n, β i * x ^ i.val = 0 then 1 else 0 := by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.mul_sum, Finset.sum_boole]
    field_simp
  rw [hsum_roots, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hE_pos.le
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hβ_ne : β ≠ 0 := fun h0 =>
    hi₀ ((algebraMap F E).injective ((congrFun h0 i₀).trans (map_zero _).symm))
  exact_mod_cast Cslib.BitString.card_filter_sum_mul_pow_eq_zero_le (F := E) hβ_ne

/-! ### 3. Phase fooling, additive convolution, and generalized complex Viola iteration -/

/-- A distribution `D` on `ι → ZMod r` *`ε`-fools* a complex function `F` if its expectation under
`D` is within `ε` of its uniform average. -/
@[expose] def FoolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (D : PMF (ι → ZMod r)) (ε : ℝ) (F : (ι → ZMod r) → ℂ) : Prop :=
  ‖(∑ x : ι → ZMod r, ((D x).toReal : ℂ) * F x) -
    (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x‖ ≤ ε

/-- Monotonicity of `FoolsPhase` in the error bound. -/
theorem FoolsPhase.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    {D : PMF (ι → ZMod r)} {ε₁ ε₂ : ℝ} {F : (ι → ZMod r) → ℂ}
    (h : FoolsPhase D ε₁ F) (hle : ε₁ ≤ ε₂) : FoolsPhase D ε₂ F :=
  h.trans hle

/-- Every distribution `ε`-fools any constant function for `0 ≤ ε`. -/
theorem FoolsPhase.const {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (D : PMF (ι → ZMod r)) {ε : ℝ} (hε : 0 ≤ ε) (c : ℂ) :
    FoolsPhase D ε (fun _ => c) := by
  rw [FoolsPhase, ← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    sub_self, norm_zero]
  exact hε

/-- Sum (convolution) of two independent distributions on an additive magma. -/
@[expose] noncomputable def modBindAdd {G : Type*} [Add G] (D₁ D₂ : PMF G) : PMF G :=
  D₁.bind fun x => D₂.map (x + ·)

/-- Complex expectation under an independent additive convolution `modBindAdd D₁ D₂`. -/
theorem sum_modBindAdd_mul_complex {G : Type*} [Fintype G] [Add G]
    (D₁ D₂ : PMF G) (f : G → ℂ) :
    ∑ w : G, ((modBindAdd D₁ D₂ w).toReal : ℂ) * f w =
      ∑ x : G, ((D₁ x).toReal : ℂ) * ∑ y : G, ((D₂ y).toReal : ℂ) * f (x + y) := by
  rw [modBindAdd, sum_bind_mul_complex]
  exact sum_congr rfl fun _ _ => by rw [sum_map_mul_complex]

/-- Associativity of independent additive convolution `modBindAdd`. -/
theorem modBindAdd_assoc {G : Type*} [AddSemigroup G] (D₁ D₂ D₃ : PMF G) :
    modBindAdd D₁ (modBindAdd D₂ D₃) = modBindAdd (modBindAdd D₁ D₂) D₃ := by
  simp only [modBindAdd, pmf_norm]
  refine congrArg (D₁.bind ·) (funext fun x => congrArg (D₂.bind ·) (funext fun y => ?_))
  congr 1
  funext z
  exact (add_assoc x y z).symm

/-- Adding a point mass at `0` on the right leaves a distribution unchanged. -/
@[simp] theorem modBindAdd_pure_zero {G : Type*} [AddZeroClass G] (D : PMF G) :
    modBindAdd D (PMF.pure 0) = D := by
  simp [modBindAdd, pmf_norm]

/-- Adding a point mass at `0` on the left leaves a distribution unchanged. -/
@[simp] theorem pure_zero_modBindAdd {G : Type*} [AddZeroClass G] (D : PMF G) :
    modBindAdd (PMF.pure 0) D = D := by
  simp only [modBindAdd, PMF.pure_bind, zero_add]
  exact PMF.map_id D

/-- Pushing an independent additive convolution forward along an additive homomorphism
commutes with `modBindAdd`. -/
theorem map_modBindAdd {G H F : Type*} [Add G] [Add H]
    [FunLike F G H] [AddHomClass F G H] (f : F) (D₁ D₂ : PMF G) :
    (modBindAdd D₁ D₂).map f = modBindAdd (D₁.map f) (D₂.map f) := by
  simp only [modBindAdd, pmf_norm]
  refine congrArg (D₁.bind ·) (funext fun x => congrArg (D₂.map ·) (funext fun y => ?_))
  exact map_add f x y

/-- Sum (convolution) of `d` independent distributions on an arbitrary additive monoid `G`.
Unlike `Cslib.BitString.xorDist` (specialized to coordinatewise XOR on `ι → Bool` / `ZMod 2`),
this supports convolution over arbitrary finite fields and modular alphabets. -/
noncomputable def modSumDist {G : Type*} [AddZeroClass G] : ∀ {d : ℕ}, (Fin d → PMF G) → PMF G
  | 0, _ => PMF.pure 0
  | _ + 1, X => modBindAdd (X 0) (modSumDist fun i => X i.succ)

/-- The `0`-fold convolution `modSumDist` is the point mass at `0`. -/
@[simp] theorem modSumDist_zero {G : Type*} [AddZeroClass G] (X : Fin 0 → PMF G) :
    modSumDist X = PMF.pure 0 := by rfl

/-- Unfolding `modSumDist` at `d + 1` peels the first summand `X 0`. -/
theorem modSumDist_succ {G : Type*} [AddZeroClass G] {d : ℕ} (X : Fin (d + 1) → PMF G) :
    modSumDist X = modBindAdd (X 0) (modSumDist fun i => X i.succ) := by rfl

/-- Pushing a `d`-fold additive convolution `modSumDist` forward along an additive homomorphism
pushes each summand forward. -/
theorem map_modSumDist {G H F : Type*} [AddZeroClass G] [AddZeroClass H]
    [FunLike F G H] [AddMonoidHomClass F G H] (f : F) :
    ∀ {d : ℕ} (X : Fin d → PMF G),
      (modSumDist X).map f = modSumDist fun j => (X j).map f
  | 0, _ => by simp only [modSumDist_zero, PMF.map, PMF.pure_bind, Function.comp_apply, map_zero]
  | _ + 1, X => by
    rw [modSumDist_succ, map_modBindAdd, map_modSumDist f, modSumDist_succ]

/-- Peeling the last summand of a `(k + 1)`-fold additive convolution `modSumDist`. -/
theorem modSumDist_eq_modBindAdd_last {G : Type*} [AddMonoid G] :
    ∀ {k : ℕ} (X : Fin (k + 1) → PMF G),
      modSumDist X = modBindAdd (modSumDist fun j : Fin k => X j.castSucc) (X (Fin.last k))
  | 0, X => by
    simp only [modSumDist_succ, modSumDist_zero, modBindAdd_pure_zero, pure_zero_modBindAdd,
      Fin.last_zero]
  | k + 1, X => by
    rw [modSumDist_succ, modSumDist_eq_modBindAdd_last (fun j => X j.succ), modBindAdd_assoc]
    rfl

private theorem modBindAdd_foolsPhase_of_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] {Z Y : PMF (ι → ZMod r)} {η : ℝ} {F : (ι → ZMod r) → ℂ}
    (hY : ∀ z : ι → ZMod r, FoolsPhase Y η (fun y => F (z + y))) :
    FoolsPhase (modBindAdd Z Y) η F := by
  rw [FoolsPhase, sum_modBindAdd_mul_complex]
  set μ : ℂ := (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ u : ι → ZMod r, F u
  have hμ : μ = ∑ z : ι → ZMod r, ((Z z).toReal : ℂ) * μ := by
    rw [← Finset.sum_mul, sum_toReal_complex, one_mul]
  rw [hμ]
  refine norm_sum_toReal_mul_sub_le Z _ (fun _ => μ) fun z => ?_
  have hshift : (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ u : ι → ZMod r, F (z + u) = μ :=
    congrArg _ (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ => rfl)
  rw [← hshift]
  exact hY z

/-- Autocorrelation step of Viola's lemma over `ℂ` for any shift- and derivative-closed class. -/
private theorem viola_sq_autocorrelation_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {Z Y : PMF (ι → ZMod p)} {lam η : ℝ} (hZ : IsModSmallBias p lam Z)
    {F : (ι → ZMod p) → ℂ} (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hY : ∀ z₁ z₂ : ι → ZMod p, FoolsPhase Y η (fun y => F (z₁ + y) * star (F (z₂ + y)))) :
    ‖∑ w : ι → ZMod p, ((modBindAdd Z Y w).toReal : ℂ) * F w‖ ^ 2 ≤
      ‖(Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ ^ 2 + lam ^ 2 + η := by
  classical
  let μ : ℂ := (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u
  let S_Y (z₁ z₂ : ι → ZMod p) : ℂ :=
    ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y)))
  let S_U (z₁ z₂ : ι → ZMod p) : ℂ :=
    (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u))
  have hcs : ‖∑ w : ι → ZMod p, ((modBindAdd Z Y w).toReal : ℂ) * F w‖ ^ 2 ≤
      ∑ y : ι → ZMod p, (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 := by
    have hswap : ∑ w : ι → ZMod p, ((modBindAdd Z Y w).toReal : ℂ) * F w =
        ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) *
          ∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y) := by
      rw [sum_modBindAdd_mul_complex]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hswap]
    exact norm_sum_toReal_mul_sq_le Y _
  have hsqC (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreal_eq :
      ∑ y : ι → ZMod p, (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 =
        (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_Y z₁ z₂).re := by
    rw [← Complex.ofReal_re (∑ y, (Y y).toReal * ‖∑ z, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2)]
    congr 1
    push_cast
    simp_rw [hsqC, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z₂ _ => ?_
    simp_rw [S_Y, Finset.mul_sum]
    exact sum_congr rfl fun y _ => by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
  have hspec_eq :
      (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_U z₁ z₂).re =
        ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 := by
    have hplanch (z₁ z₂ : ι → ZMod p) :
        S_U z₁ z₂ = ∑ α : ι → ZMod p, ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
          (zmodPiChar α z₁ * star (zmodPiChar α z₂)) := by
      have h1 : S_U z₁ z₂ = 𝔼 u : ι → ZMod p, F (u + z₁) * conj (F (u + z₂)) := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        exact congrArg _ (sum_congr rfl fun u _ => by
          rw [add_comm u z₁, add_comm u z₂, Complex.star_def])
      simpa only [Complex.star_def] using h1.trans (expect_translate_mul_conj_zmodPiChar F z₁ z₂)
    rw [← Complex.ofReal_re (∑ α, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2)]
    congr 1
    simp_rw [hplanch, Finset.mul_sum]
    conv_lhs => arg 2; ext z₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    push_cast
    refine sum_congr rfl fun α _ => ?_
    rw [hsqC (∑ z, ((Z z).toReal : ℂ) * zmodPiChar α z), star_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z₂ _ => by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
  have hdiff_le :
      (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_Y z₁ z₂).re -
      (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_U z₁ z₂).re ≤ η := by
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (norm_sum_toReal_mul_sub_le Z _ _ fun z₁ =>
      norm_sum_toReal_mul_sub_le Z _ _ fun z₂ => by
        simpa only [FoolsPhase, S_Y, S_U] using hY z₁ z₂)
  have hparseval_ub :
      ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ ‖μ‖ ^ 2 + lam ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ 0)]
    have h0 : ‖fourierCoeff F (zmodPiChar 0)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar 0 z‖ ^ 2 = ‖μ‖ ^ 2 := by
      simp [map_zero, fourierCoeff_eq_inv_mul_sum, sum_toReal_complex, μ]
    have htail : ∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ lam ^ 2 :=
      calc _ ≤ (∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2) *
            lam ^ 2 := by
            rw [Finset.sum_mul]
            exact sum_le_sum fun α hα => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hZ α (mem_erase.1 hα).1) 2) (sq_nonneg _)
        _ ≤ lam ^ 2 := mul_le_of_le_one_left (sq_nonneg _)
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
              ((sum_norm_sq_fourierCoeff_zmodPiChar F).trans_le
                ((Finset.expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hF1 x)).trans_eq
                  (Finset.expect_const univ_nonempty (1 : ℝ)))))
    linarith
  linarith [hcs, hreal_eq, hspec_eq, hdiff_le, hparseval_ub]

/-- Random-shift step of Viola's lemma over `ℂ`. -/
private theorem viola_random_shift_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {D : PMF (ι → ZMod p)} {η : ℝ} {F : (ι → ZMod p) → ℂ}
    (hD : ∀ u : ι → ZMod p, FoolsPhase D η (fun y => F (y + u) * star (F y))) :
    ‖(∑ y : ι → ZMod p, ((D y).toReal : ℂ) * F y) -
        (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ *
      ‖(Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ ≤ η := by
  let γ : ℂ := ∑ y : ι → ZMod p, ((D y).toReal : ℂ) * F y
  let μ : ℂ := (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ZMod p) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
      ∑ u : ι → ZMod p, ∑ y : ι → ZMod p, ((D y).toReal : ℂ) * (F (y + u) * star (F y)) =
      star γ * μ := by
    rw [Finset.sum_comm, Finset.mul_sum,
      show star γ = ∑ y, ((D y).toReal : ℂ) * star (F y) by
        simp only [γ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal],
      Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    have hshift : ∑ u : ι → ZMod p, F (y + u) = ∑ u : ι → ZMod p, F u :=
      Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl
    rw [show ∑ u, ((D y).toReal : ℂ) * (F (y + u) * star (F y)) =
        ((D y).toReal : ℂ) * star (F y) * ∑ u, F (y + u) by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring, hshift]
    dsimp only [μ]
    ring
  have h2 : (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
      ∑ u : ι → ZMod p, (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
        ∑ v : ι → ZMod p, F (v + u) * star (F v) = star μ * μ := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift (v : ι → ZMod p) :
        ∑ u : ι → ZMod p, F (v + u) * star (F v) = (∑ u : ι → ZMod p, F u) * star (F v) := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ => rfl
    simp_rw [hshift, ← Finset.mul_sum]
    rw [show star μ = (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ v, star (F v) by
      simp only [μ, star_mul', star_inv₀, star_natCast, star_sum, mul_comm]]
    dsimp only [μ]
    ring
  rw [show ‖γ - μ‖ * ‖μ‖ = ‖star γ * μ - star μ * μ‖ by
    rw [← norm_star (γ - μ), ← norm_mul, star_sub, sub_mul],
    ← h1, ← h2, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card (ι → ZMod p) : ℝ)⁻¹ *
        ‖∑ u, ((∑ y, ((D y).toReal : ℂ) * (F (y + u) * star (F y))) -
          (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ v, F (v + u) * star (F v))‖
      ≤ (Fintype.card (ι → ZMod p) : ℝ)⁻¹ * ∑ _u : ι → ZMod p, η :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun u _ => hD u))
          (by positivity)
    _ = η := by rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Threshold combination of autocorrelation and random-shift bounds over `ℂ`. -/
private theorem viola_combine_complex {γ μ : ℂ} {lam ρ : ℝ} (hlam0 : 0 ≤ lam) (hρ0 : 0 ≤ ρ)
    (hlam : lam ≤ ρ) (hsq : ‖γ‖ ^ 2 ≤ ‖μ‖ ^ 2 + lam ^ 2 + 16 * ρ ^ 2)
    (hprod : ‖γ - μ‖ * ‖μ‖ ≤ 16 * ρ ^ 2) :
    ‖γ - μ‖ ≤ 16 * ρ := by
  by_cases hμ : 4 * ρ ≤ ‖μ‖
  · rcases hρ0.eq_or_lt with rfl | hρ_pos
    · have hlam_eq : lam = 0 := le_antisymm hlam hlam0
      subst hlam_eq
      simp only [mul_zero, zero_pow two_ne_zero, add_zero] at hsq hprod
      rcases mul_eq_zero.1
        (le_antisymm hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))) with hsub | hμ0
      · simp [hsub]
      · have hγ0 : ‖γ‖ = 0 := by nlinarith [norm_nonneg γ]
        simp [norm_eq_zero.1 hγ0, norm_eq_zero.1 hμ0]
    · nlinarith [show 0 < ‖μ‖ from lt_of_lt_of_le (by positivity) hμ]
  · push Not at hμ
    have hlam2 : lam ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hlam0 hlam 2
    have hμ2 : ‖μ‖ ^ 2 ≤ (4 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ.le 2
    linarith [show ‖γ‖ ≤ 6 * ρ by nlinarith [norm_nonneg γ], norm_sub_le γ μ]

private theorem exists_mem_zero_of_deriv {G : Type*} [AddZeroClass G] :
    ∀ {d : ℕ} (ℱ : Fin (d + 1) → Set (G → ℂ)),
      (∀ (t : Fin d) F, F ∈ ℱ t.succ → ∀ y, (fun x => F (x + y) * star (F x)) ∈ ℱ t.castSucc) →
      ∀ F ∈ ℱ (Fin.last d), ∃ F₀, F₀ ∈ ℱ 0
  | 0, _, _, F, hF => ⟨F, hF⟩
  | d + 1, ℱ, hderiv, F, hF =>
      exists_mem_zero_of_deriv (fun t => ℱ t.castSucc) (fun t => hderiv t.castSucc)
        _ (hderiv (Fin.last d) F (by simpa only [Fin.succ_last] using hF) 0)

/-- **Generalized Viola lemma for derivative-graded classes over `ι → ZMod p`**:
if every function in `ℱ t` satisfies `‖F x‖ ≤ 1`, `Y` `(16 * lam)`-fools `ℱ 0`, and
`S : Fin d → PMF (ι → ZMod p)` are `lam`-biased, then `modBindAdd (modSumDist S) Y`
`(16 * lam ^ ((1 / 2) ^ d))`-fools `ℱ d`. -/
theorem viola_iter_foolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p] :
    ∀ (d : ℕ) (ℱ : Fin (d + 1) → Set ((ι → ZMod p) → ℂ)),
      (∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ x, ‖F x‖ ≤ 1) →
      (∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ z, (fun x => F (z + x)) ∈ ℱ t) →
      (∀ (t : Fin d) (F : (ι → ZMod p) → ℂ), F ∈ ℱ t.succ → ∀ y,
        (fun x => F (x + y) * star (F x)) ∈ ℱ t.castSucc) →
      ∀ (Y : PMF (ι → ZMod p)) (S : Fin d → PMF (ι → ZMod p)) {lam : ℝ},
        (∀ F ∈ ℱ 0, FoolsPhase Y (16 * lam) F) →
        (∀ j : Fin d, IsModSmallBias p lam (S j)) →
        ∀ F ∈ ℱ (Fin.last d), FoolsPhase (modBindAdd (modSumDist S) Y)
          (16 * lam ^ ((1 / 2 : ℝ) ^ d)) F
  | 0, ℱ, _, _, _, Y, S, _, hY, _, F, hF => by
    simpa only [modSumDist_zero, pure_zero_modBindAdd, pow_zero, Real.rpow_one] using hY F hF
  | d + 1, ℱ, hnorm, hshift, hderiv, Y, S, lam, hY, hS, F, hF => by
    obtain ⟨F₀, hF₀⟩ := exists_mem_zero_of_deriv ℱ hderiv F hF
    have hlam0 : 0 ≤ lam := by
      have h0 : 0 ≤ 16 * lam := (norm_nonneg _).trans (hY F₀ hF₀)
      linarith
    by_cases hlam1 : lam ≤ 1
    · let Y' : PMF (ι → ZMod p) := modBindAdd (modSumDist fun j => S j.succ) Y
      have hY' : ∀ G ∈ ℱ (Fin.last d).castSucc, FoolsPhase Y' (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
        viola_iter_foolsPhase d (fun t => ℱ t.castSucc)
          (fun t => hnorm t.castSucc) (fun t => hshift t.castSucc)
          (fun t => hderiv t.castSucc) Y (fun j => S j.succ) hY (fun j => hS j.succ)
      rw [modSumDist_succ, ← modBindAdd_assoc]
      have hD' : ∀ G ∈ ℱ (Fin.last d).castSucc,
          FoolsPhase (modBindAdd (S 0) Y') (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
        fun G hG => modBindAdd_foolsPhase_of_shift fun z =>
          hY' _ (hshift (Fin.last d).castSucc G hG z)
      have hderiv_pair (z₁ z₂ : ι → ZMod p) :
          (fun y => F (z₁ + y) * star (F (z₂ + y))) ∈ ℱ (Fin.last d).castSucc := by
        have h2 := hshift (Fin.last d).castSucc _ (hderiv (Fin.last d) F hF (z₁ - z₂)) z₂
        convert h2 using 1
        funext y
        rw [show z₂ + y + (z₁ - z₂) = z₁ + y by abel]
      have hsq := viola_sq_autocorrelation_complex (hS 0) (hnorm (Fin.last (d + 1)) F hF)
        (fun z₁ z₂ => hY' _ (hderiv_pair z₁ z₂))
      have hprod := viola_random_shift_complex (D := modBindAdd (S 0) Y') (F := F)
        (fun u => hD' _ (hderiv (Fin.last d) F hF u))
      let ρ : ℝ := lam ^ ((1 / 2 : ℝ) ^ (d + 1))
      have hρ2 : ρ ^ 2 = lam ^ ((1 / 2 : ℝ) ^ d) := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0, pow_succ]
        congr 1
        ring
      have hlamρ : lam ≤ ρ :=
        Real.self_le_rpow_of_le_one hlam0 hlam1 (pow_le_one₀ (by norm_num) (by norm_num))
      rw [← hρ2] at hsq hprod
      exact viola_combine_complex hlam0 (by positivity) hlamρ hsq hprod
    · push Not at hlam1
      have h1 := norm_sum_toReal_mul_le (modBindAdd (modSumDist S) Y) F
        (hnorm (Fin.last (d + 1)) F hF)
      have h2 : ‖(Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x : ι → ZMod p, F x‖ ≤ 1 := by
        rw [← sum_uniformOfFintype_mul_complex]
        exact norm_sum_toReal_mul_le _ F (hnorm (Fin.last (d + 1)) F hF)
      have hrpow : (1 : ℝ) ≤ lam ^ ((1 / 2 : ℝ) ^ (d + 1)) :=
        Real.one_le_rpow hlam1.le (by positivity)
      rw [FoolsPhase]
      linarith [norm_sub_le
        (∑ x : ι → ZMod p, ((modBindAdd (modSumDist S) Y x).toReal : ℂ) * F x)
        ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x : ι → ZMod p, F x)]

/-- **Generalized Viola lemma for `modSumDist`**: if `S : Fin (k + 1) → PMF (ι → ZMod p)` has its
first `k` summands `lam`-biased and its last summand `(16 * lam)`-fooling `ℱ 0`, then
`modSumDist S` `(16 * lam ^ ((1 / 2) ^ k))`-fools `ℱ (Fin.last k)`. -/
theorem viola_modSumDist_foolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]
    (k : ℕ) (ℱ : Fin (k + 1) → Set ((ι → ZMod p) → ℂ))
    (hnorm : ∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ x, ‖F x‖ ≤ 1)
    (hshift : ∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ z, (fun x => F (z + x)) ∈ ℱ t)
    (hderiv : ∀ (t : Fin k) (F : (ι → ZMod p) → ℂ), F ∈ ℱ t.succ → ∀ y,
      (fun x => F (x + y) * star (F x)) ∈ ℱ t.castSucc)
    (S : Fin (k + 1) → PMF (ι → ZMod p)) {lam : ℝ}
    (hlast : ∀ F ∈ ℱ 0, FoolsPhase (S (Fin.last k)) (16 * lam) F)
    (hS : ∀ j : Fin k, IsModSmallBias p lam (S j.castSucc))
    {F : (ι → ZMod p) → ℂ} (hF : F ∈ ℱ (Fin.last k)) :
    FoolsPhase (modSumDist S) (16 * lam ^ ((1 / 2 : ℝ) ^ k)) F := by
  rw [modSumDist_eq_modBindAdd_last]
  exact viola_iter_foolsPhase k ℱ hnorm hshift hderiv (S (Fin.last k))
    (fun j => S j.castSucc) hlast hS F hF

/-! ### 4. Boolean-cube (`ι → Bool`) to `ι → ZMod 2` small-bias and fooling bridge -/

/-- Under `Cslib.BitString.toZModSpace`, each `ZMod 2` Fourier character `zmodPiChar α` coincides
with the Boolean parity character `Cslib.BitString.chi ℝ (freqSupp α)`. -/
theorem zmodPiChar_toZModSpace {ι : Type*} [Fintype ι]
    (α : ι → ZMod 2) (x : ι → Bool) :
    zmodPiChar α (Cslib.BitString.toZModSpace ι x) =
      (Cslib.BitString.chi ℝ (freqSupp α) x : ℂ) := by
  have h1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    have hsq : ZMod.stdAddChar (1 : ZMod 2) * ZMod.stdAddChar (1 : ZMod 2) = 1 := by
      rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide, AddChar.map_zero_eq_one]
    have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := fun h =>
      one_ne_zero (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
    exact (mul_self_eq_one_iff.1 hsq).resolve_left hne
  rw [zmodPiChar_eq_prod, Cslib.BitString.chi_eq_prod_signVal, Complex.ofReal_prod,
    ← Finset.prod_subset (subset_univ (freqSupp α)) fun i _ hi => by
      simp [not_not.1 (mt mem_freqSupp.2 hi)]]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hα : α i = 1 := by
    cases h : Cslib.BitString.bitEquiv (α i) with
    | false => exact absurd (Cslib.BitString.bitEquiv.injective h) (mem_freqSupp.1 hi)
    | true => exact Cslib.BitString.bitEquiv.injective h
  rw [hα, one_mul]
  change ZMod.stdAddChar (Cslib.BitString.bitEquiv.symm (x i)) = _
  cases x i <;> simp [h1]

/-- Pushing a distribution on `ι → Bool` forward along `Cslib.BitString.toZModSpace` identifies
Boolean `ε`-bias (`Cslib.BitString.IsSmallBias`) with modular `ZMod 2` `ε`-bias
(`IsModSmallBias 2`). -/
theorem isModSmallBias_two_map_toZModSpace_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} {X : PMF (ι → Bool)} :
    IsModSmallBias 2 ε (X.map (Cslib.BitString.toZModSpace ι)) ↔
      Cslib.BitString.IsSmallBias ε X := by
  have hsum (α : ι → ZMod 2) :
      ‖∑ y : ι → ZMod 2,
          (((X.map (Cslib.BitString.toZModSpace ι)) y).toReal : ℂ) * zmodPiChar α y‖ =
        |Cslib.BitString.bias X (freqSupp α)| := by
    rw [sum_map_mul_complex]
    simp_rw [zmodPiChar_toZModSpace]
    rw [show (∑ x : ι → Bool, ((X x).toReal : ℂ) * (Cslib.BitString.chi ℝ (freqSupp α) x : ℂ)) =
        (Cslib.BitString.bias X (freqSupp α) : ℂ) by
          rw [Cslib.BitString.bias]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro h S hS
    let α : ι → ZMod 2 := fun i => if i ∈ S then 1 else 0
    have hsupp : freqSupp α = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [α, hi]
    have hα : α ≠ 0 := by
      intro h0
      exact hS.ne_empty (by simpa [h0] using hsupp.symm)
    simpa only [hsum α, hsupp] using h α hα
  · intro h α hα
    rw [hsum α]
    exact h (freqSupp α) (ne_empty_iff_nonempty.1 (mt freqSupp_eq_empty.1 hα))

/-- Pushing a distribution on `ι → Bool` forward along `Cslib.BitString.toZModSpace` identifies
real-valued fooling (`Cslib.BitString.Fools`) with complex phase fooling (`FoolsPhase`). -/
theorem foolsPhase_map_toZModSpace_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : PMF (ι → Bool)) (ε : ℝ) (f : (ι → Bool) → ℝ) :
    FoolsPhase (X.map (Cslib.BitString.toZModSpace ι)) ε
        (fun y => (f ((Cslib.BitString.toZModSpace ι).symm y) : ℂ)) ↔
      Cslib.BitString.Fools X ε f := by
  set e := Cslib.BitString.toZModSpace ι
  rw [FoolsPhase, Cslib.BitString.Fools, sum_map_mul_complex,
    (Fintype.card_congr e.toEquiv).symm,
    Fintype.sum_equiv e.symm.toEquiv (fun y => (f (e.symm y) : ℂ)) (fun x => (f x : ℂ))
      (fun _ => rfl),
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp_rw [e.symm_apply_apply]
  have h : (∑ x : ι → Bool, ((X x).toReal : ℂ) * (f x : ℂ)) -
      (Fintype.card (ι → Bool) : ℂ)⁻¹ * ∑ x : ι → Bool, (f x : ℂ) =
      (((∑ x : ι → Bool, (X x).toReal * f x) -
        (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ x : ι → Bool, f x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]

end Cslib.Probability
