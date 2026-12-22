/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Centered Lifts and the Kernel of Reduction Modulo `q`

Coefficientwise facts about reduction `castPoly : Negacyclic ℤ d →+* Negacyclic (ZMod q) d` shared
by the RLWE schemes (BFV, CKKS, and their evaluators):

1. **Centered lift** (`centerLiftPoly`, `castPoly_centerLiftPoly`, `abs_centerLiftPoly_le`,
   `centerLiftPoly_castPoly_eq`): the coefficientwise `ZMod.valMinAbs` lift (mapping into
   `(-q/2, q/2]` when `q ≠ 0`, and equal to the identity when `q = 0`), which reduces back to its
   argument, has coefficients of magnitude at most `q / 2` (for `[NeZero q]`), and inverts
   `castPoly` on integer polynomials with `2 * |v_i| < q`.
2. **Kernel of `castPoly`** (`exists_quot_of_castPoly_eq`): two integer polynomials with the same
   reduction modulo `m` differ by `m` times an integer polynomial.

## Scope

Deterministic coefficient arithmetic only; no sampling or security statements. No primary-source
theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.centerLiftPoly`: centered integer lift of a polynomial over `ZMod q`.

## Main results

* `Cslib.Crypto.RLWE.castPoly_centerLiftPoly`, `Cslib.Crypto.RLWE.abs_centerLiftPoly_le`,
  `Cslib.Crypto.RLWE.centerLiftPoly_castPoly_eq`: round trip, coefficient bound, and no-wrap
  inverse of the centered lift.
* `Cslib.Crypto.RLWE.exists_quot_of_castPoly_eq`: equal reductions differ by a multiple of the
  modulus.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-- Coefficientwise centered integer lift of a polynomial in `Negacyclic (ZMod q) d` (mapping into
`(-q/2, q/2]` when `q ≠ 0`, and equal to the identity when `q = 0`). -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `centerLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by
  ext i
  simp [centerLiftPoly]

/-- Every coefficient of `centerLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(centerLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- No-wrap recovery of an integer polynomial from its reduction modulo `q`: if every coefficient
satisfies `2 * |v.coeffs i| < q`, then `centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq {d q : ℕ} {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < (q : ℤ)) :
    centerLiftPoly (castPoly (q := q) v) = v := by
  ext i
  simp only [coeffs_centerLiftPoly, coeffs_mapPoly, eq_intCast]
  exact Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (hv i)

/-- Two integer polynomials with equal reductions modulo `m` differ by a multiple of `m`. -/
theorem exists_quot_of_castPoly_eq {d : ℕ} (m : ℕ) (p₁ p₂ : Negacyclic ℤ d)
    (h : castPoly (q := m) p₁ = castPoly (q := m) p₂) :
    ∃ K : Negacyclic ℤ d, p₁ = p₂ + (m : ℤ) • K := by
  have hdvd : ∀ i : Fin d, (m : ℤ) ∣ (p₁ - p₂).coeffs i := fun i => by
    have hi := congrArg (fun p : Negacyclic (ZMod m) d => p.coeffs i) (sub_eq_zero.mpr h)
    rw [← map_sub] at hi
    simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => (p₁ - p₂).coeffs i / (m : ℤ), ?_⟩
  ext i
  have hmul := Int.mul_ediv_cancel' (hdvd i)
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  linarith

end Cslib.Crypto.RLWE
