/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.CharacterSums

/-!
# Canonical Trace Character, Additive Character Classification, and Gauss–Jacobi Sums

This module provides the finite-field character foundation shared across the Kloosterman, Salié,
diagonal-hypersurface, and Carlitz–Uchiyama developments:

* The canonical trace additive character `traceAddChar p F` on any finite `ZMod p`-field `F`,
  together with `simp` / `scoped grind` normal forms, orthogonality, transport, and Artin–Schreier
  trace identities.
* Classification of all nontrivial additive characters on `F` as multiplicative shifts
  `(traceAddChar p F).mulShift u` (`u ≠ 0`).
* Exact Gauss and Jacobi sum norm and quadratic-square identities built directly atop Mathlib's
  `gaussSum` and `jacobiSum`.

## Main results

* `Cslib.NumberTheory.traceAddChar`: canonical additive trace character
  `x ↦ e_p(Tr_{F / ZMod p}(x))`.
* `Cslib.NumberTheory.exists_mulShift_traceAddChar`: every nontrivial `ψ : AddChar F ℂ` equals
  `(traceAddChar p F).mulShift u` for some `u ≠ 0`.
* `Cslib.NumberTheory.gaussSum_norm_sq`: exact `χ = 1` value (`-1`) and norm `‖G(χ, ψ)‖ = √|F|`
  for `χ ≠ 1`.
* `Cslib.NumberTheory.gaussSum_quadraticChar_sq`: quadratic Gauss sum square
  `G(χ₂, ψ) ^ 2 = χ₂(-1) * |F|` in odd characteristic.
* `Cslib.NumberTheory.jacobiSum_mul_gaussSum_and_norm`: Jacobi–Gauss factorization and norm
  `‖J(χ₁, χ₂)‖ = √|F|`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 8.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 5.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

/-- Canonical additive trace character `x ↦ e_p(Tr_{F / ZMod p}(x))` on any finite `ZMod p`-field
`F`. -/
@[expose] noncomputable def traceAddChar (p : ℕ) [NeZero p] (F : Type u) [Field F]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

section CharacterHelpers

variable {F : Type*} [Field F]

/-- Every value of an additive character `ψ : AddChar F ℂ` on a finite field lies on the unit
circle. -/
@[scoped grind =]
theorem addChar_norm_one [Finite F] (ψ : AddChar F ℂ) (x : F) :
    ‖ψ x‖ = 1 :=
  AddChar.norm_apply ψ x

/-- Every value of a multiplicative character `χ : MulChar F ℂ` on a unit of a finite field has
norm `1`. -/
@[simp, scoped grind =]
theorem mulChar_unit_norm_one [Finite F] (χ : MulChar F ℂ) (u : Fˣ) :
    ‖χ u‖ = 1 := by
  cases nonempty_fintype F
  have hne := Nat.sub_ne_zero_of_lt (Fintype.one_lt_card (α := F))
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hne).mp ?_
  rw [← norm_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one u.val u.ne_zero, map_one, norm_one]

/-- Sum over the unit group `Fˣ` equals the full field sum minus the `0` term. -/
theorem sum_units_eq_sum_sub_zero [Fintype F] [DecidableEq F] (g : F → ℂ) :
    (∑ u : Fˣ, g (u : F)) = (∑ x : F, g x) - g 0 := by
  rw [← sum_image (f := g) (fun _ _ _ _ => Units.ext),
    show (univ.image fun u : Fˣ => (u : F)) = univ.erase (0 : F) by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
      exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ u.ne_zero, trivial⟩, fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩,
    sum_erase_eq_sub (mem_univ (0 : F))]

/-- Orthogonality of a nontrivial additive character under nonzero left multiplication. -/
theorem sum_addChar_mul_left_eq_zero [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {c : F}
    (hc : c ≠ 0) :
    (∑ x : F, ψ (c * x)) = 0 :=
  AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hc)

end CharacterHelpers

section TraceHelpers

variable (p : ℕ) [Fact p.Prime]

/-- The finite-field trace map `Algebra.trace (ZMod p) F` is not identically zero. -/
theorem exists_trace_ne_zero (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] :
    ∃ x₀ : F, Algebra.trace (ZMod p) F x₀ ≠ 0 := by
  by_contra! hall
  exact Algebra.trace_ne_zero (ZMod p) F (LinearMap.ext hall)

/-- Cardinality of a finite `ZMod p`-field equals `p ^ finrank` with `finrank ≥ 1`. -/
theorem card_eq_pow_finrank_and_pos (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] :
    Fintype.card F = p ^ Module.finrank (ZMod p) F ∧ 1 ≤ Module.finrank (ZMod p) F := by
  have hcard : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  refine ⟨hcard, Nat.pos_of_ne_zero fun hr0 => ?_⟩
  have := Fintype.one_lt_card (α := F)
  rw [hcard, hr0, pow_zero] at this
  omega

/-- The canonical trace character `traceAddChar p F` is nontrivial on every finite
`ZMod p`-field. -/
theorem traceAddChar_ne_one (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F] :
    traceAddChar p F ≠ 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p F
  exact fun h1 => hx₀ <| ZMod.injective_stdAddChar <|
    (DFunLike.congr_fun h1 x₀).trans ZMod.stdAddChar.map_zero_eq_one.symm

/-- `Algebra.trace` is invariant under `(ZMod p)`-algebra equivalences of finite fields. -/
@[scoped grind =_]
theorem trace_algEquiv {F₁ F₂ : Type*} [Field F₁] [Finite F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Finite F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (y : F₁) :
    Algebra.trace (ZMod p) F₁ y = Algebra.trace (ZMod p) F₂ (e y) := by
  apply (algebraMap (ZMod p) F₂).injective
  have h1 := congrArg e (FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F₁ y)
  rw [e.commutes, map_sum, LinearEquiv.finrank_eq e.toLinearEquiv] at h1
  rw [h1, FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F₂ (e y)]
  exact sum_congr rfl fun _ _ => map_pow e y _

/-- Artin–Schreier telescoping identity: `Tr_{F / ZMod p}(y ^ p - y) = 0` for all `y : F`. -/
@[simp, scoped grind =]
theorem trace_pow_sub_self (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] (y : F) :
    Algebra.trace (ZMod p) F (y ^ p - y) = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  have : ExpChar F p := ExpChar.prime Fact.out
  apply (algebraMap (ZMod p) F).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (y ^ p - y), Nat.card_zmod]
  have hstep : ∀ i : ℕ, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := fun i => by
    rw [sub_pow_expChar_pow_of_commute _ _ (Commute.all _ _), ← pow_mul, pow_succ']
  simp_rw [hstep]
  rw [sum_range_sub (fun i => y ^ (p ^ i)), pow_zero, pow_one,
    ← (card_eq_pow_finrank_and_pos p F).1, FiniteField.pow_card, sub_self]

/-- Every nontrivial additive character `ψ : AddChar F ℂ` on a finite `ZMod p`-field `F` has the
form `(traceAddChar p F).mulShift u` for some nonzero `u : F`. -/
theorem exists_mulShift_traceAddChar (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ u : F, u ≠ 0 ∧ ψ = (traceAddChar p F).mulShift u := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card (AddChar F ℂ) = Fintype.card F := GaussJacobiAndWeil.card_finAddChar F ℂ
  have : Finite (AddChar F ℂ) := Nat.finite_of_card_ne_zero (hcard.symm ▸ Fintype.card_ne_zero)
  let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive
    (AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one p F))
  obtain ⟨u, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card (α := AddChar F ℂ), hcard]⟩).2 ψ
  exact ⟨u, fun hu0 => hψ (hu0 ▸ AddChar.mulShift_zero _), rfl⟩

end TraceHelpers

section GaussAndJacobi

variable {F : Type u} [Field F] [Fintype F]

/-- Exact Gauss sum evaluation for `χ = 1` (`-1`) and norm identity `G * star G = |F|`,
`‖G‖ = √|F|` for `χ ≠ 1` (built on Mathlib's `gaussSum`). -/
theorem gaussSum_norm_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ) :
    (χ = 1 → gaussSum χ ψ = -1) ∧
      (χ ≠ 1 → gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card F : ℂ) ∧
        ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F)) := by
  refine ⟨fun hχ1 => hχ1 ▸ gaussSum_one_left hψ, fun hχ => ?_⟩
  have hnorm_sq : gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  refine ⟨hnorm_sq, ?_⟩
  have hconj : gaussSum χ ψ * star (gaussSum χ ψ) = ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    change gaussSum χ ψ * (starRingEnd ℂ) (gaussSum χ ψ) = _
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [← Complex.ofReal_injective (hconj.symm.trans hnorm_sq), Real.sqrt_sq (norm_nonneg _)]

/-- Exact quadratic Gauss sum square `G(χ₂, ψ) ^ 2 = χ₂(-1) * |F|` over odd-characteristic `F`. -/
theorem gaussSum_quadraticChar_sq (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 =
      (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  have hne := (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one hchar)
  exact gaussSum_sq hne ((quadraticChar_isQuadratic F).comp _) (AddChar.IsPrimitive.of_ne_one hψ)

/-- Exact Jacobi–Gauss identity and norm `‖J(χ₁, χ₂)‖ = √|F|` over every finite field `F`
(built on Mathlib's `jacobiSum` and `gaussSum`). -/
theorem jacobiSum_mul_gaussSum_and_norm {χ₁ χ₂ : MulChar F ℂ}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : χ₁ * χ₂ ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ = gaussSum χ₁ ψ * gaussSum χ₂ ψ ∧
      ‖jacobiSum χ₁ χ₂‖ = Real.sqrt (Fintype.card F) := by
  have hid : jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ = gaussSum χ₁ ψ * gaussSum χ₂ ψ := by
    rw [mul_comm]
    exact jacobiSum_mul_nontrivial h₁₂ ψ
  have hpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
  refine ⟨hid, mul_right_cancel₀ hpos.ne' ?_⟩
  simpa only [norm_mul, ((gaussSum_norm_sq hψ χ₁).2 h₁).2, ((gaussSum_norm_sq hψ χ₂).2 h₂).2,
    ((gaussSum_norm_sq hψ (χ₁ * χ₂)).2 h₁₂).2] using congrArg norm hid

end GaussAndJacobi

end Cslib.NumberTheory
