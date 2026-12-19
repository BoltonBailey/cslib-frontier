/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.SIS.Ajtai
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF

/-!
# Tests for Ajtai's Hash Family, Reduction Certificates, and Setup Samplers

Ordinary-module tests covering:
1. Concrete evaluation of `ajtaiWordHash`, canonical digest encoding (`SIS.encodeResidueVec`),
   and boundary acceptance/rejection of `ajtaiWordValid` and `ajtaiDigestValid` (including wrong
   message lengths, out-of-range residues, wrong digest lengths, malformed encodings, and `n = 0`
   / `m = 0` edge cases).
2. Typed `collisionToSIS` strict-PPT certification (`isPPT_collisionToSIS`) and asymptotic
   `ajtaiAdvantage_negligible_of_sis`, together with a zero-row nonvacuity refutation.
3. End-to-end instantiation of all Boneh–Shoup Definition 8.2 / 2.9 efficiency certificates and
   collision-resistance theorems on both a power-of-two modulus family (`ajtaiSetupPowTwo`) and a
   general non-power-of-two binary modulus family (`ajtaiSetupApprox`), plus a nonvacuity
   refutation of `CollisionResistantForOn` under `ajtaiSetupApprox` on a zero-row family.
-/

-- Test-only file: all fixtures are intentionally private and exercised by `example`s below.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Ajtai

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### 1. Concrete domain/digest validity and hash evaluation -/

private abbrev toyMat : Matrix (Fin 1) (Fin 3) (ZMod 6) := !![2, 4, 0]

private def toyAjtaiSIS : SISParams where
  n _ := 1
  m _ := 3
  q _ := 6
  β _ := 1
  hq _ := inferInstance

example : ajtaiWordValid toyAjtaiSIS ⟨0, toyMat⟩ [true, true, false] = true := by decide

example : ajtaiWordValid toyAjtaiSIS ⟨0, toyMat⟩ [true, true] = false := by decide

example : ajtaiWordValid toyAjtaiSIS ⟨0, toyMat⟩ [true, true, false, false] = false := by decide

example : ajtaiWordValid toyAjtaiSIS ⟨0, toyMat⟩ [] = false := by decide

example :
    SIS.encodeResidueVec (ajtaiWordHash toyAjtaiSIS ⟨0, toyMat⟩ [true, true, false]) =
      SIS.encodeResidueVec (ajtaiWordHash toyAjtaiSIS ⟨0, toyMat⟩ [false, false, true]) := by
  decide

example :
    ajtaiDigestValid toyAjtaiSIS ⟨0, toyMat⟩
      (SIS.encodeResidueVec (ajtaiWordHash toyAjtaiSIS ⟨0, toyMat⟩ [true, true, false])) =
      true :=
  (ajtaiDigestValid_eq_true_iff _ _).mpr ⟨_, rfl⟩

-- Out-of-range residue (`6 ≥ q`), wrong digest length (`2 ≠ 1` and `0 ≠ 1`), and malformed framing.
example : ajtaiDigestValid toyAjtaiSIS ⟨0, toyMat⟩ (encList encNat [6]) = false := by
  simp only [ajtaiDigestValid, Decoder.decode_enc]
  decide

example : ajtaiDigestValid toyAjtaiSIS ⟨0, toyMat⟩ (encList encNat [0, 0]) = false := by
  simp only [ajtaiDigestValid, Decoder.decode_enc]
  decide

example : ajtaiDigestValid toyAjtaiSIS ⟨0, toyMat⟩ (encList encNat []) = false := by
  simp only [ajtaiDigestValid, Decoder.decode_enc]
  decide

example : ajtaiDigestValid toyAjtaiSIS ⟨0, toyMat⟩ [true] = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have hne : ¬∃ y : Fin 1 → ZMod 6, SIS.encodeResidueVec y = [true] := by decide
  exact hne ((ajtaiDigestValid_eq_true_iff (P := toyAjtaiSIS) ⟨0, toyMat⟩ [true]).mp h)

example (d : toyAjtaiSIS.Input)
    (y : Fin (toyAjtaiSIS.n d.secParam) → ZMod (toyAjtaiSIS.q d.secParam)) :
    ajtaiDigestValid toyAjtaiSIS d (SIS.encodeResidueVec y) = true :=
  (ajtaiDigestValid_eq_true_iff d _).mpr ⟨y, rfl⟩

/-! ### 2. Typed `collisionToSIS` PPT certificate and zero-row nonvacuity -/

private def zeroRowSIS : SISParams where
  n _ := 0
  m _ := 1
  q _ := 3
  β _ := 1
  hq _ := inferInstance

private def zeroRowTypedFinder : zeroRowSIS.AjtaiFinder :=
  fun _ _ => pure (![0], ![1])

private theorem zeroRowTypedFinder_isPPT : zeroRowTypedFinder.IsPPT :=
  (ComputableInPolyTime.const
    (SIS.encodeVec (![0] : Fin 1 → ℤ), SIS.encodeVec (![1] : Fin 1 → ℤ))).isPPTOn.congr
    fun _ => rfl

example : SISParams.Solver.IsPPT (fun κ => collisionToSIS (zeroRowTypedFinder κ)) :=
  isPPT_collisionToSIS zeroRowTypedFinder_isPPT

/-- On `zeroRowSIS`, `zeroRowTypedFinder` wins `ajtaiCollisionExperiment` with probability `1`,
showing that `ajtaiAdvantage_negligible_of_sis` is nonvacuous and refutes `SIS zeroRowSIS`. -/
private theorem not_sis_zeroRowSIS_via_typed_ajtai : ¬SIS zeroRowSIS := fun hSIS => by
  have hneg := ajtaiAdvantage_negligible_of_sis hSIS zeroRowTypedFinder zeroRowTypedFinder_isPPT
  have hwin (κ : ℕ) :
      Game.succProbability
        (ProbComp.eval
          (ajtaiCollisionExperiment (zeroRowSIS.q κ) (zeroRowSIS.β κ) (zeroRowTypedFinder κ))) =
        1 := by
    have hcol (A : Matrix (Fin 0) (Fin 1) (ZMod 3)) : IsAjtaiCollision A 1 ![0] ![1] :=
      ⟨by decide, by decide, by decide, funext fun i => i.elim0⟩
    unfold ajtaiCollisionExperiment zeroRowTypedFinder zeroRowSIS
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hcol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (hneg.congr hwin)

example :
    ajtaiDigestValid zeroRowSIS ⟨0, fun i => i.elim0⟩ (encList encNat []) = true := by
  simp only [ajtaiDigestValid, Decoder.decode_enc]
  decide

example :
    ajtaiDigestValid zeroRowSIS ⟨0, fun i => i.elim0⟩ (encList encNat [0]) = false := by
  simp only [ajtaiDigestValid, Decoder.decode_enc]
  decide

example : ¬SIS zeroRowSIS := not_sis_zeroRowSIS_via_typed_ajtai

/-! ### 3. Power-of-two modulus family: exact PPT setup and full Definition 8.2 package -/

private def polyPowTwoSIS : SISParams where
  n κ := κ + 1
  m κ := (κ + 1) * (κ + 3)
  q κ := 2 ^ (κ + 2)
  β _ := 1
  hq _ := ⟨by positivity⟩

private theorem polyPowTwoSIS_n_poly :
    ComputableInPolyTime polyPowTwoSIS.n encUnary encUnary := by
  change ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary
  fun_prop

private theorem polyPowTwoSIS_m_poly :
    ComputableInPolyTime polyPowTwoSIS.m encUnary encUnary := by
  change ComputableInPolyTime (fun κ => (κ + 1) * (κ + 3)) encUnary encUnary
  fun_prop

private theorem polyPowTwoSIS_w_poly :
    ComputableInPolyTime (fun κ => κ + 2) encUnary encUnary := by
  fun_prop

private theorem polyPowTwoSIS_q_poly :
    ComputableInPolyTime polyPowTwoSIS.q encUnary encNat := by
  change ComputableInPolyTime (fun κ => 2 ^ (κ + 2)) encUnary encNat
  exact ComputableInPolyTime.binary_two_pow.comp polyPowTwoSIS_w_poly

example :
    ComputableInPolyTime
      (fun p : polyPowTwoSIS.Input × List Bool => ajtaiWordValid polyPowTwoSIS p.1 p.2)
      (encProd polyPowTwoSIS.encInput encBits) encBool :=
  computableInPolyTime_ajtaiWordValid polyPowTwoSIS_m_poly

example :
    ComputableInPolyTime
      (fun p : polyPowTwoSIS.Input × List Bool => ajtaiDigestValid polyPowTwoSIS p.1 p.2)
      (encProd polyPowTwoSIS.encInput encBits) encBool :=
  computableInPolyTime_ajtaiDigestValid polyPowTwoSIS_n_poly polyPowTwoSIS_q_poly

example :
    ComputableInPolyTime
      (fun p : polyPowTwoSIS.Input × List Bool =>
        SIS.encodeResidueVec (ajtaiWordHash polyPowTwoSIS p.1 p.2))
      (encProd polyPowTwoSIS.encInput encBits) encBits :=
  computableInPolyTime_ajtaiWordHash polyPowTwoSIS_q_poly

example (κ : ℕ) :
    ProbComp.eval (ajtaiSetupPowTwo polyPowTwoSIS (fun k => k + 2) (fun _ => rfl) κ) =
      ajtaiSetup polyPowTwoSIS κ :=
  eval_ajtaiSetupPowTwo (fun _ => rfl) κ

example :
    IsPPTOn encUnary polyPowTwoSIS.encInput
      (ajtaiSetupPowTwo polyPowTwoSIS (fun k => k + 2) (fun _ => rfl)) :=
  isPPTOn_ajtaiSetupPowTwo (fun _ => rfl) polyPowTwoSIS_n_poly polyPowTwoSIS_m_poly
    polyPowTwoSIS_w_poly

private def trivialWordFinder (P : SISParams) : CollisionFinderFor P.Input :=
  fun _ _ => pure ([], [])

private theorem trivialWordFinder_isPPT (P : SISParams) :
    IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits)
      fun p => trivialWordFinder P p.1 p.2 :=
  (ComputableInPolyTime.const ([], [])).isPPTOn.congr fun _ => rfl

example :
    IsPPTOn encUnary encBool (fun κ => do
      let d ← ajtaiSetupPowTwo polyPowTwoSIS (fun k => k + 2) (fun _ => rfl) κ
      collisionExperiment (ajtaiWordHash polyPowTwoSIS)
        (fun _ d s => s.length == polyPowTwoSIS.m d.secParam)
        (trivialWordFinder polyPowTwoSIS) κ d) :=
  isPPTOn_collisionGame_ajtaiWordHash_powTwo (fun _ => rfl) polyPowTwoSIS_n_poly
    polyPowTwoSIS_m_poly polyPowTwoSIS_w_poly (trivialWordFinder_isPPT polyPowTwoSIS)

example (hSIS : SIS polyPowTwoSIS) :
    CollisionResistantForOn polyPowTwoSIS.encInput (ajtaiSetup polyPowTwoSIS)
      (ajtaiWordHash polyPowTwoSIS) (fun _ d s => s.length == polyPowTwoSIS.m d.secParam) :=
  hSIS.collisionResistantForOn_ajtaiWordHash polyPowTwoSIS_m_poly fun _ => le_rfl

/-! ### 4. General non-power-of-two binary modulus family: approximate PPT setup & security -/

private def polyGeneralSIS : SISParams where
  n κ := κ + 1
  m κ := (κ + 1) * (κ + 3)
  q κ := (κ + 2) ^ 2 + 1
  β _ := 1
  hq _ := ⟨by positivity⟩

private theorem polyGeneralSIS_n_poly :
    ComputableInPolyTime polyGeneralSIS.n encUnary encUnary := by
  change ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary
  fun_prop

private theorem polyGeneralSIS_m_poly :
    ComputableInPolyTime polyGeneralSIS.m encUnary encUnary := by
  change ComputableInPolyTime (fun κ => (κ + 1) * (κ + 3)) encUnary encUnary
  fun_prop

private theorem polyGeneralSIS_q_poly :
    ComputableInPolyTime polyGeneralSIS.q encUnary encNat := by
  change ComputableInPolyTime (fun κ => (κ + 2) ^ 2 + 1) encUnary encNat
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

example :
    IsPPTOn encUnary polyGeneralSIS.encInput (ajtaiSetupApprox polyGeneralSIS id) :=
  isPPTOn_ajtaiSetupApprox polyGeneralSIS_n_poly polyGeneralSIS_m_poly polyGeneralSIS_q_poly
    ComputableInPolyTime.id'

example (κ : ℕ) :
    CloseTo (ajtaiSetup polyGeneralSIS κ) (ProbComp.eval (ajtaiSetupApprox polyGeneralSIS id κ))
      ((polyGeneralSIS.n κ : ℝ≥0∞) * polyGeneralSIS.m κ / 2 ^ κ) :=
  closeTo_ajtaiSetup_ajtaiSetupApprox id κ

example :
    IsPPTOn encUnary encBool (fun κ => do
      let d ← ajtaiSetupApprox polyGeneralSIS id κ
      collisionExperiment (ajtaiWordHash polyGeneralSIS)
        (fun _ d s => s.length == polyGeneralSIS.m d.secParam)
        (trivialWordFinder polyGeneralSIS) κ d) :=
  isPPTOn_collisionGame_ajtaiWordHash_approx polyGeneralSIS_n_poly polyGeneralSIS_m_poly
    polyGeneralSIS_q_poly ComputableInPolyTime.id' (trivialWordFinder_isPPT polyGeneralSIS)

example (hSIS : SIS polyGeneralSIS) (F : polyGeneralSIS.AjtaiFinder) (hF : F.IsPPT) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval
        (ajtaiCollisionExperiment (polyGeneralSIS.q κ) (polyGeneralSIS.β κ) (F κ))) :=
  ajtaiAdvantage_negligible_of_sis hSIS F hF

example (hSIS : SIS polyGeneralSIS) :
    CollisionResistantForOn polyGeneralSIS.encInput
      (fun κ => ProbComp.eval (ajtaiSetupApprox polyGeneralSIS id κ))
      (ajtaiWordHash polyGeneralSIS) (fun _ d s => s.length == polyGeneralSIS.m d.secParam) :=
  hSIS.collisionResistantForOn_ajtaiWordHash_approxSetup
    (Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun κ => by simp [polyGeneralSIS]⟩)
    polyGeneralSIS_m_poly fun _ => le_rfl

/-- Nonvacuity of `SIS.collisionResistantForOn_ajtaiWordHash_approxSetup`: on `zeroRowSIS`, the
constant PPT word finder `([false], [true])` breaks collision resistance even under
`ajtaiSetupApprox`. -/
private theorem not_collisionResistantForOn_approxSetup_zeroRow :
    ¬CollisionResistantForOn zeroRowSIS.encInput
      (fun κ => ProbComp.eval (ajtaiSetupApprox zeroRowSIS id κ))
      (ajtaiWordHash zeroRowSIS) (fun _ d s => s.length == zeroRowSIS.m d.secParam) := by
  let F : CollisionFinderFor zeroRowSIS.Input := fun _ _ => pure ([false], [true])
  have hcol (κ : ℕ) (d : zeroRowSIS.Input) :
      isCollisionFor (ajtaiWordHash zeroRowSIS)
        (fun _ d s => s.length == zeroRowSIS.m d.secParam) κ d [false] [true] = true :=
    isCollisionFor_eq_true_iff.mpr ⟨rfl, rfl, by decide, funext fun i => i.elim0⟩
  refine not_collisionResistantForOn_of_le_succProbability one_ne_zero F
    ((ComputableInPolyTime.const ([false], [true])).isPPTOn.congr fun _ => rfl) fun κ => ?_
  simp only [collisionGameFor, Game.withSetup, collisionExperiment, F, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, hcol, PMF.bind_const, Game.succProbability,
    PMF.pure_apply_self, ENNReal.toNNReal_one, le_refl]

example :
    ¬CollisionResistantForOn zeroRowSIS.encInput
      (fun κ => ProbComp.eval (ajtaiSetupApprox zeroRowSIS id κ))
      (ajtaiWordHash zeroRowSIS) (fun _ d s => s.length == zeroRowSIS.m d.secParam) :=
  not_collisionResistantForOn_approxSetup_zeroRow

end CslibFrontierTests.Crypto.Ajtai
