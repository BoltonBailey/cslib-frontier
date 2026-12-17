/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.Order
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control concrete DDH bounds and key-attachment lift

Provides `WithinDDHControl` for `PrimeOrderGroupFamily.DDHDistinguisher` over fixed finite
work-tape, control-state, and encoded-input-length step schedules (`ControlProfile`), together with
its asymptotic recovery (`ddh_of_controlWithin`) and finite-control lift across `withKey`
(`ddhWithKey_controlWithin`) via `PrimeOrderGroupFamily.ddhSampleKey`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHControl`: finite-control concrete predicate on
  DDH distinguishers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_ddhSampleKey`: explicit
  finite-control and step-count bound for `PrimeOrderGroupFamily.ddhSampleKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhWithKey_controlWithin`: concrete finite-control DDH
  transfer from `F` to `F.withKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.DDH` when the concrete error surface is negligible on polynomial
  step profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDDHControl_ddhZeroDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin`:
  polynomial finite-control admissibility for `ddhZeroDistinguisher` and elimination of
  `(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` against any `WithinDDHControl` bound.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- A DDH distinguisher over `F` runs within finite-control profile `B` on `F.encDDHInput`. -/
abbrev WithinDDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.DDHDistinguisher) : Prop :=
  WithinControlProfile F.encDDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- Explicit finite-control bound for `F.ddhSampleKey keyLen`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of the distinguisher and `n` lift any
`WithinDDHControl F.withKey` distinguisher to `WithinDDHControl F` at profile
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_ddhSampleKey {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.withKey.DDHDistinguisher),
        WithinDDHControl F.withKey n B distinguisher →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (F.ddhSampleKey keyLen distinguisher) := by
  have hsampPPT :
      IsPPTOn F.encDDHInput encBits
        fun x : F.DDHInput => BitString.sampleList (keyLen x.secParam) :=
    (hkeyLen.comp (by fun_prop)).sampleList
  have hprep : ComputableInPolyTime
      (fun z : F.DDHInput × List Bool =>
        ({ secParam := z.1.secParam,
           groupParameters := (z.1.groupParameters, z.2),
           leftPublic := z.1.leftPublic,
           rightPublic := z.1.rightPublic,
           candidateShared := z.1.candidateShared } : F.withKey.DDHInput))
      (encProd F.encDDHInput encBits) F.withKey.encDDHInput :=
    F.withKey.encDDHInput_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hD => h n B _ hD⟩

/-- Concrete finite-control DDH transfer across `withKey` when `keyLen` is polynomial-time
computable. -/
theorem ddhWithKey_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {keyLen : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧ Game.IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup setup keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup setup keyLen))
      (WithinDDHControl F.withKey)
      fun n B => ε n (samplePrepareControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    exists_withinControlProfile_ddhSampleKey (F := F) hkeyLen
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B D hD => ?_⟩
  rw [← F.ddhRealGame_ddhSampleKey, ← F.ddhRandomGame_ddhSampleKey]
  exact hDDH n _ (F.ddhSampleKey keyLen D) (hmap n B D hD)

/-- Recover asymptotic `PrimeOrderGroupFamily.DDH` from finite-control concrete `WithinDDHControl`
bounds that are negligible for every polynomially bounded step profile (`#11120`). -/
theorem ddh_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.DDH setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDDH n b D (hw n)

/-- Fixed-profile polynomial finite-control admissibility witness for `ddhZeroDistinguisher F`,
depending only on `F`. -/
theorem exists_withinDDHControl_ddhZeroDistinguisher (F : PrimeOrderGroupFamily) :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ n : ℕ, WithinDDHControl F n B₀ (ddhZeroDistinguisher F) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_ddhZeroDistinguisher F)

/-- Eliminate `(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` directly from any concrete
`WithinDDHControl` bound `ε` evaluated at a fixed profile `B₀` realizing
`ddhZeroDistinguisher F`. -/
theorem expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    {n : ℕ} {B₀ : ControlProfile} (hB₀ : WithinDDHControl F n B₀ (ddhZeroDistinguisher F)) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 2 * ε n B₀ :=
  (expected_inv_order_le_two_mul_advantage_ddh F setup n).trans
    (mul_le_mul_of_nonneg_left (hDDH n B₀ (ddhZeroDistinguisher F) hB₀) zero_le)

end Cslib.Crypto.PrimeOrderGroupFamily
