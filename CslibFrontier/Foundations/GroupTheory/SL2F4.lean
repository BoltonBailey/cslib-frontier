/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases

/-!
# The explicit field `GF4` and the isomorphism `SL₂(𝔽₄) ≃* A₅`

This module constructs the 4-element field `GF4 = 𝔽₂[ω] / (ω² + ω + 1)` with decidable equality
and finite enumeration, constructs the exact group isomorphism
`SL₂(𝔽₄) ≃* A₅` (`sl2GF4EquivAlternatingGroup`) via the projective linear action on the 5 lines
of `ℙ¹(𝔽₄)`, and transports it to any 4-element finite field via Mathlib's
`FiniteField.ringEquivOfCardEq` (`exists_sl2EquivAlternatingGroup`).

It also establishes algebraic gadgets in `SL₂(𝔽₄)` for width-2 Barrington-style constructions:

1. **Explicit order-5 extraction element (`sigmaSL2`):** `![![0, 1], ![1, ω]] ∈ SL₂(𝔽₄)` maps to
   a `5`-cycle in `A₅`, with `trace = ω` (versus `0` for `I₂`) and `(0, 1)`-entry `1` (versus `0`
   for `I₂`).
2. **Symplectic transvection normal form (`sympTransvectionSL`,
   `exists_eq_mul_two_sympTransvections`):** Every element of `SL₂(𝔽₄)` is a product of two
   symplectic transvections `I + c • u uᵀ J` (each a rank-`≤ 1` nilpotent perturbation of `I₂`).
3. **Sylow-2 `V₄`–`V₄` length-6 involution AND gadget (`exists_involutionT0_and_gadget`):** Six
   involutions `u₁, u₂, u₃, v₁, v₂, v₃ ∈ SL₂(𝔽₄)` satisfying `u₁ u₂ u₃ = 1`, `v₁ v₂ v₃ = 1`, and
   `u₁ v₁ u₂ v₂ u₃ v₃ = T₀` (an involution of order 2), enabling zero-overhead XOR with factor-6
   AND for iterated matrix multiplication over `𝔽₂`.

## Main definitions

* `Cslib.GF4`: the explicit 4-element finite field `{0, 1, ω, ω²}`.
* `Cslib.GF4.SL2`: abbreviation for `Matrix.SpecialLinearGroup (Fin 2) GF4`.
* `Cslib.GF4.p1Rep`: representatives of the 5 projective lines of `ℙ¹(𝔽₄)`.
* `Cslib.GF4.sl2GF4EquivAlternatingGroup`: the explicit group isomorphism
  `SL₂(𝔽₄) ≃* alternatingGroup (Fin 5)`.
* `Cslib.GF4.sigmaSL2`: explicit order-5 element `![![0, 1], ![1, ω]]` of `SL₂(𝔽₄)`.
* `Cslib.GF4.sympTransvection`, `Cslib.GF4.sympTransvectionSL`: symplectic transvections
  `I + c • u uᵀ J`.
* `Cslib.GF4.involutionT0`: canonical order-2 transvection `![![1, 1], ![0, 1]]` of `SL₂(𝔽₄)`.

## Main results

* `Cslib.GF4.exists_sl2EquivAlternatingGroup`: for any 4-element field `F`,
  `SL₂(F) ≃* alternatingGroup (Fin 5)`.
* `Cslib.GF4.isFiveCycle_sigmaSL2`: `sigmaSL2` corresponds to a `5`-cycle in `A₅`.
* `Cslib.GF4.exists_eq_mul_two_sympTransvections`: every element of `SL₂(𝔽₄)` is a product of two
  symplectic transvections.
* `Cslib.GF4.exists_involutionT0_and_gadget`: length-6 `V₄`–`V₄` conjugate-involution AND gadget
  for `involutionT0`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset

/-- The explicit 4-element finite field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
inductive GF4 : Type
  | zero
  | one
  | omega
  | omegaSq
  deriving DecidableEq, Repr

namespace GF4

/-- Canonical equivalence `GF4 ≃ Fin 4`. -/
@[expose] def equivFin4 : GF4 ≃ Fin 4 where
  toFun
    | zero => 0
    | one => 1
    | omega => 2
    | omegaSq => 3
  invFun
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => one
    | ⟨2, _⟩ => omega
    | ⟨3, _⟩ => omegaSq
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype GF4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

theorem card_eq_four : Fintype.card GF4 = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Addition in `GF4` (componentwise XOR). -/
@[expose] def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, omega => omegaSq
  | one, omegaSq => omega
  | omega, one => omegaSq
  | omega, omega => zero
  | omega, omegaSq => one
  | omegaSq, one => omega
  | omegaSq, omega => one
  | omegaSq, omegaSq => zero

/-- Multiplication in `GF4` (`ω² = ω + 1`, `ω³ = 1`). -/
@[expose] def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omegaSq
  | omega, omegaSq => one
  | omegaSq, omega => one
  | omegaSq, omegaSq => omega

/-- Multiplicative inverse in `GF4` (`0⁻¹ = 0`, `1⁻¹ = 1`, `ω⁻¹ = ω²`, `(ω²)⁻¹ = ω`). -/
@[expose] def inv : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omegaSq
  | omegaSq => omega

instance : Zero GF4 := ⟨zero⟩
instance : One GF4 := ⟨one⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

/-- `GF4` has characteristic 2 (`x + x = 0`). -/
theorem add_self (x : GF4) : x + x = 0 := by
  cases x <;> rfl

/-- Embedding `ZMod 2 →+* GF4`. -/
@[expose] def ofZMod2 : ZMod 2 →+* GF4 where
  toFun b := if b = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide
  map_zero' := by decide
  map_add' := by decide

/-- Abbreviation for `SL₂(GF4)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) GF4

theorem card_SL2 : Fintype.card SL2 = 60 := by
  let e : SL2 ≃ { t : GF4 × GF4 × GF4 × GF4 // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 } :=
    { toFun := fun M => ⟨(M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1), by
        simpa only [Matrix.det_fin_two] using M.property⟩
      invFun := fun ⟨(a, b, c, d), h⟩ => ⟨!![a, b; c, d], by
        simpa [Matrix.det_fin_two] using h⟩
      left_inv := fun M =>
        Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      right_inv := fun ⟨(_, _, _, _), _⟩ => rfl }
  rw [Fintype.card_congr e]
  decide

/-- Canonical representatives of the 5 lines of `ℙ¹(𝔽₄)`:
`[1:0], [0:1], [1:1], [ω:1], [ω²:1]`. -/
@[expose] def p1Rep : Fin 5 → Fin 2 → GF4
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![omega, 1]
  | ⟨4, _⟩ => ![omegaSq, 1]

/-- Project a nonzero vector in `GF4²` to its projective line in `Fin 5`. -/
private def projLine (v : Fin 2 → GF4) : Fin 5 :=
  if v 1 = 0 then 0
  else
    match v 0 * (v 1)⁻¹ with
    | zero => 1
    | one => 2
    | omega => 3
    | omegaSq => 4

private theorem projLine_p1Rep (i : Fin 5) : projLine (p1Rep i) = i := by
  fin_cases i <;> simp only [p1Rep, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> decide

private theorem projLine_smul {c : GF4} (hc : c ≠ 0) (v : Fin 2 → GF4) :
    projLine (c • v) = projLine v := by
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [hv]
  exact (by decide : ∀ c a b : GF4, c ≠ 0 → projLine (c • ![a, b]) = projLine ![a, b])
    c (v 0) (v 1) hc

private theorem exists_smul_p1Rep (v : Fin 2 → GF4) (hv : v ≠ 0) :
    ∃ c : GF4, c ≠ 0 ∧ v = c • p1Rep (projLine v) := by
  have h : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [h] at hv ⊢
  exact (by decide : ∀ a b : GF4, ![a, b] ≠ (0 : Fin 2 → GF4) →
    ∃ c : GF4, c ≠ 0 ∧ ![a, b] = c • p1Rep (projLine ![a, b])) (v 0) (v 1) hv

private theorem mulVec_p1Rep_ne_zero (A : SL2) (i : Fin 5) : A.val *ᵥ p1Rep i ≠ 0 := by
  intro h
  have h1 : p1Rep i = 0 := by
    simpa only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg ((A⁻¹).val *ᵥ ·) h
  exact (by decide : ∀ k : Fin 5, p1Rep k ≠ 0) i h1

/-- Action of `A ∈ SL₂(𝔽₄)` on the 5 projective lines `ℙ¹(𝔽₄)`. -/
private def actP1Fun (A : SL2) (i : Fin 5) : Fin 5 :=
  projLine (A.val *ᵥ p1Rep i)

private theorem actP1Fun_one (i : Fin 5) : actP1Fun 1 i = i := by
  simp only [actP1Fun, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, projLine_p1Rep]

private theorem actP1Fun_mul (A B : SL2) (i : Fin 5) :
    actP1Fun (A * B) i = actP1Fun A (actP1Fun B i) := by
  obtain ⟨c, hc, hBv⟩ := exists_smul_p1Rep (B.val *ᵥ p1Rep i) (mulVec_p1Rep_ne_zero B i)
  simp only [actP1Fun, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [hBv]
  rw [Matrix.mulVec_smul, projLine_smul hc]

/-- Group homomorphism `SL₂(𝔽₄) →* Perm (Fin 5)` induced by left action on `ℙ¹(𝔽₄)`. -/
private def actP1Perm : SL2 →* Perm (Fin 5) where
  toFun A :=
    { toFun := actP1Fun A
      invFun := actP1Fun A⁻¹
      left_inv := fun i => by rw [← actP1Fun_mul, inv_mul_cancel, actP1Fun_one]
      right_inv := fun i => by rw [← actP1Fun_mul, mul_inv_cancel, actP1Fun_one] }
  map_one' := Perm.ext actP1Fun_one
  map_mul' A B := Perm.ext (actP1Fun_mul A B)

private theorem actP1Perm_injective : Function.Injective actP1Perm := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hM : A.val = !![A.val 0 0, A.val 0 1; A.val 1 0, A.val 1 1] :=
    Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> rfl
  refine Subtype.ext (hM.trans ((by decide : ∀ a b c d : GF4, a * d - b * c = 1 →
      (∀ i : Fin 5, projLine (!![a, b; c, d] *ᵥ p1Rep i) = i) → !![a, b; c, d] = 1)
    _ _ _ _ (by simpa only [Matrix.det_fin_two] using A.property) fun i => ?_))
  have hi : projLine (A.val *ᵥ p1Rep i) = i := congrFun (congrArg DFunLike.coe hA) i
  rwa [← hM]

/-- Symplectic transvection matrix `I + c • u * (u 1, u 0)` over `GF4`. -/
@[expose] def sympTransvection (u : Fin 2 → GF4) (c : GF4) : Matrix (Fin 2) (Fin 2) GF4 :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) + c * u i * (if j = 0 then u 1 else u 0)

theorem det_sympTransvection (u : Fin 2 → GF4) (c : GF4) :
    (sympTransvection u c).det = 1 := by
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  rw [hu]
  exact (by decide : ∀ a b c : GF4, (sympTransvection ![a, b] c).det = 1) (u 0) (u 1) c

/-- Symplectic transvection as an element of `SL₂(𝔽₄)`. -/
@[expose] def sympTransvectionSL (u : Fin 2 → GF4) (c : GF4) : SL2 :=
  ⟨sympTransvection u c, det_sympTransvection u c⟩

/-- The perturbation `sympTransvection u c - 1` is nilpotent (`D * D = 0`). -/
theorem sympTransvection_sub_one_sq (u : Fin 2 → GF4) (c : GF4) :
    (sympTransvection u c - 1) * (sympTransvection u c - 1) = 0 := by
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  rw [hu]
  exact (by decide : ∀ a b c : GF4,
    (sympTransvection ![a, b] c - 1) * (sympTransvection ![a, b] c - 1) = 0) (u 0) (u 1) c

/-- Every symplectic transvection squares to `1` in `SL₂(𝔽₄)`. -/
theorem sympTransvectionSL_mul_self (u : Fin 2 → GF4) (c : GF4) :
    sympTransvectionSL u c * sympTransvectionSL u c = 1 := by
  apply Subtype.ext
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  rw [hu]
  exact (by decide : ∀ a b c : GF4,
    sympTransvection ![a, b] c * sympTransvection ![a, b] c = 1) (u 0) (u 1) c

/-- **Symplectic transvection generation (length ≤ 2):** every element of `SL₂(𝔽₄)` is a product
of two symplectic transvections along lines of `ℙ¹(𝔽₄)`. -/
theorem exists_eq_mul_two_sympTransvections (A : SL2) :
    ∃ (i₁ i₂ : Fin 5) (c₁ c₂ : GF4),
      A = sympTransvectionSL (p1Rep i₁) c₁ * sympTransvectionSL (p1Rep i₂) c₂ := by
  have hM : A.val = !![A.val 0 0, A.val 0 1; A.val 1 0, A.val 1 1] :=
    Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> rfl
  obtain ⟨i₁, c₁, htr⟩ := (by decide : ∀ a b c d : GF4, a * d - b * c = 1 →
      ∃ (i₁ : Fin 5) (c₁ : GF4),
        (sympTransvection (p1Rep i₁) c₁ * !![a, b; c, d]) 0 0 +
          (sympTransvection (p1Rep i₁) c₁ * !![a, b; c, d]) 1 1 = 0)
    _ _ _ _ (by simpa only [Matrix.det_fin_two] using A.property)
  set B : SL2 := sympTransvectionSL (p1Rep i₁) c₁ * A
  have hB : B.val = !![B.val 0 0, B.val 0 1; B.val 1 0, B.val 1 1] :=
    Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> rfl
  rw [← hM] at htr
  obtain ⟨i₂, c₂, hB_eq⟩ := (by decide : ∀ a b c d : GF4, a * d - b * c = 1 → a + d = 0 →
      ∃ (i₂ : Fin 5) (c₂ : GF4), !![a, b; c, d] = sympTransvection (p1Rep i₂) c₂)
    (B.val 0 0) (B.val 0 1) (B.val 1 0) (B.val 1 1)
    (by simpa only [Matrix.det_fin_two] using B.property) htr
  refine ⟨i₁, i₂, c₁, c₂, ?_⟩
  have hBeq : B = sympTransvectionSL (p1Rep i₂) c₂ := Subtype.ext (hB.trans hB_eq)
  rw [← hBeq, ← mul_assoc, sympTransvectionSL_mul_self, one_mul]

private theorem actP1Perm_sympTransvection_mem_alternatingGroup (i : Fin 5) (c : GF4) :
    actP1Perm (sympTransvectionSL (p1Rep i) c) ∈ alternatingGroup (Fin 5) := by
  by_cases hc : c = 0
  · subst hc
    have h1 : sympTransvectionSL (p1Rep i) 0 = 1 :=
      Subtype.ext (Matrix.ext fun r s => by
        simp [sympTransvectionSL, sympTransvection, Matrix.one_apply])
    rw [h1, map_one]
    exact one_mem _
  · have hT0 : actP1Perm (sympTransvectionSL (p1Rep 0) 1) ∈ alternatingGroup (Fin 5) := by
      rw [show actP1Perm (sympTransvectionSL (p1Rep 0) 1) =
          Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 from
        Perm.ext fun k => by fin_cases k <;> decide]
      exact Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩ ⟨3, 4, by decide, rfl⟩
    let gMat (j : Fin 5) (k : GF4) : Matrix (Fin 2) (Fin 2) GF4 :=
      let s : GF4 := k * k
      let v : Fin 2 → GF4 := if j = 0 then ![0, 1] else ![1, 0]
      !![s * p1Rep j 0, s⁻¹ * v 0; s * p1Rep j 1, s⁻¹ * v 1]
    let g : SL2 := ⟨gMat i c, (by decide : ∀ j k, k ≠ 0 → (gMat j k).det = 1) i c hc⟩
    have hconj : sympTransvectionSL (p1Rep i) c = g * sympTransvectionSL (p1Rep 0) 1 * g⁻¹ :=
      eq_mul_inv_of_mul_eq (Subtype.ext ((by decide : ∀ j k, k ≠ 0 →
        sympTransvection (p1Rep j) k * gMat j k = gMat j k * sympTransvection (p1Rep 0) 1) i c hc))
    rw [hconj, map_mul, map_mul, map_inv, Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
      Perm.mem_alternatingGroup.mp hT0, mul_one, mul_inv_cancel]

private theorem actP1Perm_mem_alternatingGroup (A : SL2) :
    actP1Perm A ∈ alternatingGroup (Fin 5) := by
  obtain ⟨i₁, i₂, c₁, c₂, rfl⟩ := exists_eq_mul_two_sympTransvections A
  rw [map_mul]
  exact mul_mem (actP1Perm_sympTransvection_mem_alternatingGroup i₁ c₁)
    (actP1Perm_sympTransvection_mem_alternatingGroup i₂ c₂)

/-- **The exact group isomorphism `SL₂(𝔽₄) ≃* A₅`** via the projective linear action on
`ℙ¹(𝔽₄)`. -/
noncomputable def sl2GF4EquivAlternatingGroup : SL2 ≃* alternatingGroup (Fin 5) :=
  MulEquiv.ofBijective
    (actP1Perm.codRestrict (alternatingGroup (Fin 5)) actP1Perm_mem_alternatingGroup)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun A B h => actP1Perm_injective (congrArg Subtype.val h),
        by
          have hA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
            rw [card_alternatingGroup, Fintype.card_fin]
            rfl
          rw [card_SL2, hA5]⟩)

/-- For any finite field `F` of cardinality 4, `SL₂(F) ≃* A₅`. -/
theorem exists_sl2EquivAlternatingGroup (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 4) :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃* alternatingGroup (Fin 5)) :=
  let e := FiniteField.ringEquivOfCardEq (hF.trans card_eq_four.symm)
  ⟨(Matrix.SpecialLinearGroup.mapEquiv (Fin 2) e).trans sl2GF4EquivAlternatingGroup⟩

/-- Explicit order-5 matrix `![![0, 1], ![1, ω]] ∈ SL₂(𝔽₄)` with `trace = ω` and `(0, 1)`-entry
`1`. -/
@[expose] def sigmaSL2 : SL2 :=
  ⟨!![0, 1; 1, omega], by decide⟩

theorem trace_sigmaSL2 : sigmaSL2.val.trace = omega := by decide

@[simp] theorem sigmaSL2_apply_01 : sigmaSL2.val 0 1 = 1 := rfl

theorem isFiveCycle_sigmaSL2 :
    IsFiveCycle
      ((sl2GF4EquivAlternatingGroup sigmaSL2 : alternatingGroup (Fin 5)) : Perm (Fin 5)) := by
  rw [show ((sl2GF4EquivAlternatingGroup sigmaSL2 : alternatingGroup (Fin 5)) : Perm (Fin 5)) =
      ([0, 1, 4, 2, 3] : List (Fin 5)).formPerm from
    Perm.ext fun i => by fin_cases i <;> decide]
  exact isFiveCycle_formPerm (by decide) rfl

/-- Canonical order-2 transvection `![![1, 1], ![0, 1]] ∈ SL₂(𝔽₄)` (`(0, 1)`-entry is `1`). -/
@[expose] def involutionT0 : SL2 :=
  ⟨!![1, 1; 0, 1], by decide⟩

theorem involutionT0_mul_self : involutionT0 * involutionT0 = 1 := by decide

theorem involutionT0_ne_one : involutionT0 ≠ 1 := by decide

@[simp] theorem involutionT0_apply_01 : involutionT0.val 0 1 = 1 := rfl

/-- **Length-6 Sylow-2 `V₄`–`V₄` involution AND gadget:** there exist six conjugates of
`involutionT0` in `SL₂(𝔽₄)` such that `u₁ u₂ u₃ = 1`, `v₁ v₂ v₃ = 1`, and
`u₁ v₁ u₂ v₂ u₃ v₃ = involutionT0`. -/
theorem exists_involutionT0_and_gadget :
    ∃ (gu₁ gu₂ gu₃ gv₁ gv₂ gv₃ : SL2),
      let u₁ := gu₁ * involutionT0 * gu₁⁻¹
      let u₂ := gu₂ * involutionT0 * gu₂⁻¹
      let u₃ := gu₃ * involutionT0 * gu₃⁻¹
      let v₁ := gv₁ * involutionT0 * gv₁⁻¹
      let v₂ := gv₂ * involutionT0 * gv₂⁻¹
      let v₃ := gv₃ * involutionT0 * gv₃⁻¹
      u₁ * u₂ * u₃ = 1 ∧ v₁ * v₂ * v₃ = 1 ∧
        u₁ * v₁ * u₂ * v₂ * u₃ * v₃ = involutionT0 := by
  refine ⟨⟨!![omegaSq, 0; 1, omega], by decide⟩,
    ⟨!![omega, 0; omegaSq, omegaSq], by decide⟩,
    ⟨!![1, 0; omega, 1], by decide⟩,
    ⟨!![omega, 0; omega, omegaSq], by decide⟩,
    ⟨!![omegaSq, 0; omegaSq, omega], by decide⟩,
    ⟨!![1, 0; 1, 1], by decide⟩, ?_⟩
  refine ⟨by decide, by decide, by decide⟩

end GF4

end Cslib
