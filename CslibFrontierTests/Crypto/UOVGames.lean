/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UOV.Attacks
import CslibFrontier.Crypto.Protocols.UOV.BlockKey
import CslibFrontier.Crypto.Protocols.UOV.Field
import CslibFrontier.Crypto.Protocols.UOV.Games
import CslibFrontier.Computability.Machines.Turing.MultiTape.Native.GF256
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-!
# UOV game, attack, and block-key tests
-/

/-!
## Ideal UOV generator and game examples

The two-coordinate example distinguishes retained vinegar-square and mixed coefficients from
the removed oil-square coefficient. The zero-vinegar edge is identically zero. Generic callers
instantiate the shared experiments with independent uniform targets, retaining an arbitrary
preimage derivation program instead of supplying a fictitious signer.
-/

section

noncomputable section

namespace CslibFrontierTests.Crypto.UOVGames

open Cslib Cslib.Crypto Cslib.Crypto.UOV Matrix

/-- The concrete OV polynomial examples use the field with five elements. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- With all raw coefficients equal to one, only the vinegar-square and mixed terms remain. -/
theorem centralMap_two_variables (x : Fin 2 → ZMod 5) :
    centralMap 1 1 (fun _ _ _ => (1 : ZMod 5)) x 0 = x 0 * x 0 + x 0 * x 1 := by
  calc
    centralMap 1 1 (fun _ _ _ => (1 : ZMod 5)) x 0 =
        x ⬝ᵥ ((fun i j : Fin 2 => if i ≤ j ∧ i.val < 1 then (1 : ZMod 5) else 0) *ᵥ x) :=
      MultivariateQuadraticMap.ofMatrices_apply _ _ _
    _ = x 0 * x 0 + x 0 * x 1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, mul_add]

-- The same map is zero on oil vectors and nonzero on this vinegar vector.
example : centralMap 1 1 (fun _ _ _ => (1 : ZMod 5)) ![0, 1] = 0 := by
  apply centralMap_vanishesOn
  intro i hi
  have hval : i.val = 0 := Nat.lt_one_iff.mp hi
  have hi0 : i = 0 := Fin.ext hval
  simp [hi0]

example : centralMap 1 1 (fun _ _ _ => (1 : ZMod 5)) ![1, 0] 0 = 1 := by
  simpa using centralMap_two_variables ![1, 0]

example {F : Type} [Field F] (o : ℕ)
    (A : Fin o → Matrix (Fin (0 + o)) (Fin (0 + o)) F) (x : Fin (0 + o) → F) :
    centralMap 0 o A x = 0 := by
  apply centralMap_vanishesOn
  intro i hi
  omega

-- Public oil vectors are obtained by the inverse hiding map, not the forward hiding map.
example {F : Type} [Field F] {v o : ℕ} (key : IdealKeyMaterial F v o)
    (x : Fin (v + o) → F) (hx : x ∈ oilSubspace F v o) :
    key.publicMap (key.inputEquiv.symm x) = 0 := by
  apply key.publicMap_vanishesOn
  change key.inputEquiv (key.inputEquiv.symm x) ∈ oilSubspace F v o
  simpa only [LinearEquiv.apply_symm_apply] using hx

section Games

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {v o N : ℕ}
variable
  (derivePreimage : IdealKeyMaterial F v o → (Fin o → F) →
    ProbComp (Option (Fin (v + o) → F)))

-- Failed derivations remain rejecting outcomes even on the always-solvable zero target.
example (P : MultivariateQuadraticMap F (Fin (v + o)) (Fin o)) :
    (idealRawScheme derivePreimage).verify P 0 none = false := rfl

-- Ordinary inversion does not depend on how the signing oracle would sample preimages.
example
    (otherDerivation : IdealKeyMaterial F v o → (Fin o → F) →
      ProbComp (Option (Fin (v + o) → F)))
    (A : MultivariateQuadraticMap F (Fin (v + o)) (Fin o) → (Fin o → F) →
      ProbComp (Fin (v + o) → F)) :
    Signature.targetExperiment (idealRawScheme derivePreimage)
        (fun _ => ProbComp.uniform (Fin o → F)) (fun pk y => some <$> A pk y) =
      Signature.targetExperiment (idealRawScheme otherDerivation)
        (fun _ => ProbComp.uniform (Fin o → F)) (fun pk y => some <$> A pk y) := rfl

end Games

end CslibFrontierTests.Crypto.UOVGames

end
end

/-!
## Clients of the UOV rescaling attack interface

The field with five elements supplies nonidentity squared scalars without invoking UOV parameter
generation. These clients use the public probability-one attack theorems and check a nonzero-tail
local instance together with the excluded squared-scalar-one case.
-/

section

namespace CslibFrontierTests.Crypto.UOVAttacks

open Cslib Cslib.Crypto Cslib.Crypto.UOV Probability

/-- The concrete attack clients use the field with five elements. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def square : QuadraticMap (ZMod 5) (ZMod 5) (ZMod 5) := QuadraticMap.sq

private def squareFront : QuadraticMap (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5) :=
  (LinearMap.inl (ZMod 5) (ZMod 5) (ZMod 5)).compQuadraticMap square

private def squareBoth : QuadraticMap (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5) :=
  ((LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5).prod LinearMap.id).compQuadraticMap square

/-- The concrete strategy stays within a one-query external budget. -/
theorem rescaleAttack_queryBound_zmod5 :
    (rescaleAttack (X := ZMod 5) (2 : ZMod 5) (4 : ZMod 5)).IsQueryBounded 1 :=
  rescaleAttack_queryBound _ _

example :
    (ProbComp.eval ((rescaleAttack (X := ZMod 5) (2 : ZMod 5)
      (((2 : ZMod 5) * 2)⁻¹ • (1 : ZMod 5))).runLog (fun _ => pure 2))).map
      (fun result => decide (square result.1 = 1 ∧
        (1 : ZMod 5) ∉ result.2.map Prod.fst ∧ result.2.length = 1)) = PMF.pure true := by
  apply rescaleAttack_freshTarget square 2 1 (by decide) (by decide) (by decide)
  intro answer hmem
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  subst answer
  norm_num [square, QuadraticMap.sq_apply, smul_eq_mul]
  exact (inv_eq_of_mul_eq_one_left (by decide : (4 : ZMod 5) * 4 = 1)).symm

example :
    (ProbComp.eval ((rescaleAttack (X := ZMod 5) (2 : ZMod 5)
      ((1 : ZMod 5), (0 : ZMod 5))).runLog (fun _ => pure 1))).map
      (fun result => decide
        (squareFront result.1 =
          structuredTarget (fun _ : ZMod 5 => (0 : ZMod 5)) (fun _ => (0 : ZMod 5))
            (((2 : ZMod 5) * 2) • (1 : ZMod 5)) 0 ∧
          ((2 : ZMod 5) * 2) • (1 : ZMod 5) ∉
            result.2.map (fun ((message, _), _) => message) ∧
          result.2.length = 1)) = PMF.pure true := by
  apply rescaleAttack_zeroOpening squareFront (fun _ => 0) (fun _ => 0)
    rfl rfl 2 (by decide) 1 (by decide)
  intro answer hmem
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  subst answer
  decide

example (message : ZMod 5) :
    squareBoth ((2 : ZMod 5) • (1 : ZMod 5)) ≠
      structuredTarget (fun _ : ZMod 5 => (0 : ZMod 5)) (fun _ => (1 : ZMod 5)) message 0 :=
  rescale_ne_zeroOpening_of_tail_ne_zero (K := ZMod 5) (X := ZMod 5)
    (Message := ZMod 5) (Tail := ZMod 5) (Opening := ZMod 5)
    squareBoth (fun _ => 0) (fun _ => 1) (by decide) 2 (by decide)
    (answer := 1) (message := 1) (by decide) message

/-- The excluded square-one case really does preserve the nonzero tail. -/
example :
    squareBoth ((-1 : ZMod 5) • (1 : ZMod 5)) =
      structuredTarget (fun _ : ZMod 5 => (0 : ZMod 5)) (fun _ => (1 : ZMod 5)) 1 0 := by
  decide

end CslibFrontierTests.Crypto.UOVAttacks

end

/-!
## Characteristic-two and Round-3 field clients of UOV block keys and signing linearization

These ordinary-import clients exercise `Cslib.Crypto.UOV.BlockKeyMaterial` directly over `ZMod 2`
and the Round-3 concrete fields `UOV.F16` and `UOV.F256`:

1. A concrete characteristic-two `(v = 2, m = 2)` instance over `ZMod 2` with nonzero `O`,
   non-symmetric upper-triangular `P₀⁽¹⁾`, nonzero mixed block `P₁⁽²⁾`, and solved nontrivial
   target `t = ![1, 1]`. Regression guards verify that dropping the `Pᵢ⁽¹⁾ᵀ O` transpose term,
   dropping the mixed block `Pᵢ⁽²⁾`, or omitting the `O x` oil-embedding term from `s` each breaks
   the linear system or produces a vector rejected by `key.publicMap`.
2. Direct instantiations over `UOV.F16` (`q = 16`) and `UOV.F256` (`q = 256`), alongside proofs
   that `ZMod 16` and `ZMod 256` are not domains, verifying characteristic two, field cardinalities
   `16` and `256`, upper-triangularity of `key.publicMatrix`, oil-subspace vanishing, and signing
   correctness via `BlockKeyMaterial.publicMap_signatureVector_eq_iff` without unfolding matrix
   bodies.
-/

section

namespace CslibFrontierTests.Crypto.UOVBlockKey

open Cslib Cslib.Crypto Cslib.Crypto.UOV Matrix

/-- Concrete `(v = 2, m = 2)` characteristic-two expanded key material with non-symmetric
upper-triangular `P₀⁽¹⁾`, nonzero `O`, and nonzero mixed block `P₁⁽²⁾`. -/
def charTwoKey : BlockKeyMaterial (ZMod 2) 2 2 where
  oilMatrix := !![1, 0; 0, 1]
  vinegarBlock
    | 0 => !![1, 1; 0, 0]
    | 1 => 0
  mixedBlock
    | 0 => 0
    | 1 => !![1, 0; 0, 1]
  isUpperTriangular_vinegarBlock i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢

private def sampleVinegar : Fin 2 → ZMod 2 := ![0, 1]
private def sampleTarget : Fin 2 → ZMod 2 := ![1, 1]
private def sampleOilSolution : Fin 2 → ZMod 2 := ![1, 1]

/-- Both public matrices of `charTwoKey` are upper triangular directly from `BlockKeyMaterial`. -/
theorem charTwoKey_upper (i : Fin 2) :
    (charTwoKey.publicMatrix i).IsUpperTriangular :=
  charTwoKey.isUpperTriangular_publicMatrix i

-- Solved linear system `L x = t - y` over `ZMod 2`.
private theorem charTwoKey_solves_linear_system :
    charTwoKey.signingSystemMatrix sampleVinegar *ᵥ sampleOilSolution =
      sampleTarget - vinegarEval charTwoKey.vinegarBlock sampleVinegar := by
  decide

-- Signing correctness follows directly from `publicMap_signatureVector_eq_iff` without unfolding
-- matrix helpers.
example :
    charTwoKey.publicMap
      (signatureVector charTwoKey.oilMatrix sampleVinegar sampleOilSolution) =
        sampleTarget :=
  (charTwoKey.publicMap_signatureVector_eq_iff
    sampleVinegar sampleOilSolution sampleTarget).mpr charTwoKey_solves_linear_system

-- Regression 1: dropping the `Pᵢ⁽¹⁾ᵀ O` transpose contribution breaks the signing linear system.
example :
    let wrongS : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i =>
      charTwoKey.vinegarBlock i * charTwoKey.oilMatrix + charTwoKey.mixedBlock i
    signingMatrix wrongS sampleVinegar *ᵥ sampleOilSolution ≠
      sampleTarget - vinegarEval charTwoKey.vinegarBlock sampleVinegar := by
  decide

-- Regression 2: dropping the mixed block `Pᵢ⁽²⁾` breaks the signing linear system.
example :
    let wrongS : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i =>
      (charTwoKey.vinegarBlock i + (charTwoKey.vinegarBlock i).transpose) *
        charTwoKey.oilMatrix
    signingMatrix wrongS sampleVinegar *ᵥ sampleOilSolution ≠
      sampleTarget - vinegarEval charTwoKey.vinegarBlock sampleVinegar := by
  decide

-- Regression 3: omitting the `O x` oil-embedding contribution from `s` (`[u; x]` instead of
-- `[u + O x; x]`) fails public-key verification at `sampleTarget`.
example :
    charTwoKey.publicMap (Fin.append sampleVinegar sampleOilSolution) ≠ sampleTarget := by
  decide

/-! ## Round-3 `UOV.F16` (`GF(16)`) and `UOV.F256` (`GF(256)`) clients -/

-- `UOV.F16` and `UOV.F256` have orders `16` and `256` and are characteristic-two fields, whereas
-- `ZMod 16` and `ZMod 256` have nontrivial zero divisors (`4 * 4 = 0`, `16 * 16 = 0`).
example :
    Fintype.card F16 = 16 ∧
      Fintype.card F256 = 256 ∧
      ¬ IsDomain (ZMod 16) ∧ ¬ IsDomain (ZMod 256) := by
  refine ⟨BinaryField.card (w := 4) (by decide), BinaryField.card (w := 8) (by decide), ?_, ?_⟩
  · intro h
    have hz : (4 : ZMod 16) * 4 = 0 := by decide
    rcases mul_eq_zero.mp hz with h4 | h4 <;> revert h4 <;> decide
  · intro h
    have hz : (16 : ZMod 256) * 16 = 0 := by decide
    rcases mul_eq_zero.mp hz with h16 | h16 <;> revert h16 <;> decide

/-- Over `UOV.F256` (`q = 256`) and any dimensions `(v, m)`, every `BlockKeyMaterial` yields
upper-triangular public matrices, embeds its `m` oil coordinates injectively and linearly, vanishes
on its embedded oil space, and certifies any solution of its `m × m` signing linear system without
unfolding matrix definitions. -/
theorem f256_signing_correct {v m : ℕ}
    (key : BlockKeyMaterial F256 v m)
    (u : Fin v → F256) (x t : Fin m → F256)
    (hx : key.signingSystemMatrix u *ᵥ x = t - vinegarEval key.vinegarBlock u) :
    (∀ i, (key.publicMatrix i).IsUpperTriangular) ∧
      Function.Injective (oilEmbed key.oilMatrix) ∧
      key.publicMap (oilEmbed key.oilMatrix x) = 0 ∧
      key.publicMap (signatureVector key.oilMatrix u x) = t :=
  ⟨key.isUpperTriangular_publicMatrix,
    oilEmbed_injective key.oilMatrix,
    key.publicMap_vanishesOn _ (oilEmbed_mem_blockOilSubspace key.oilMatrix x),
    (key.publicMap_signatureVector_eq_iff u x t).mpr hx⟩

/-- Uniqueness check on `charTwoKey`: any upper-triangular `2 × 2` lower-right block making the
assembled `4 × 4` block matrix vanish on `blockOilSubspace charTwoKey.oilMatrix` must equal
`oilBlock`. -/
example (i : Fin 2) (P3 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hP3 : P3.IsUpperTriangular)
    (hvan : MultivariateQuadraticMap.VanishesOn
      (blockMatrix (charTwoKey.vinegarBlock i) (charTwoKey.mixedBlock i) P3).toQuadraticForm'
      (blockOilSubspace charTwoKey.oilMatrix)) :
    P3 = oilBlock charTwoKey.oilMatrix (charTwoKey.vinegarBlock i) (charTwoKey.mixedBlock i) :=
  (eq_oilBlock_iff _ _ _).mp ⟨hP3, hvan⟩

/-- Concrete non-symmetric characteristic-two check over `UOV.F16` (`GF(16)`): `1 + 1 = 0`, while
solving `L x = t - y` over `F16` yields a valid preimage of `t`. -/
noncomputable example :
    let α : F16 := AdjoinRoot.root (leastIrreducible 4)
    let key : BlockKeyMaterial F16 2 1 :=
      { oilMatrix := !![1; α]
        vinegarBlock := fun _ => !![1, α; 0, 1]
        mixedBlock := fun _ => !![α; 1]
        isUpperTriangular_vinegarBlock := fun _ a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ }
    let u : Fin 2 → F16 := ![0, 1]
    let x : Fin 1 → F16 := ![1]
    let t : Fin 1 → F16 := vinegarEval key.vinegarBlock u + key.signingSystemMatrix u *ᵥ x
    (1 : F16) + 1 = 0 ∧ key.publicMap (signatureVector key.oilMatrix u x) = t :=
  ⟨CharTwo.add_self_eq_zero 1,
    (BlockKeyMaterial.publicMap_signatureVector_eq_iff _ _ _ _).mpr (by simp)⟩

end CslibFrontierTests.Crypto.UOVBlockKey

end

/-!
## UOV concrete-field encoding and executable `GF(256)` clients

Checks both UOV quotient relations, the source's low-nibble-first packing, and the wiring between
`UOV.F256` (`UOV.f256EquivByte`) and the shared executable `Cslib.GF256` byte layer and retained
native compilers. The root and pair checks are convention-sensitive: reversing the coefficient
order maps `X` to a different bit, while reversing the element order maps `0x12` to `0x21`.
-/

namespace CslibFrontierTests.Crypto.UOVField

open Cslib Cslib.Crypto.UOV

example :
    (f16EquivNibble (AdjoinRoot.root (leastIrreducible 4))).val = 2 :=
  val_f16EquivNibble_root

example :
    (f16EquivNibble (AdjoinRoot.root (leastIrreducible 4) ^ 4)).val = 0x03 :=
  val_f16EquivNibble_root_pow_four

example :
    (f256EquivByte (AdjoinRoot.root (leastIrreducible 8) ^ 8)).val = 0x1b :=
  val_f256EquivByte_root_pow_eight

-- The first element is `X` in the low nibble; the second is `1` in the high nibble.
example :
    (f16PairEquivByte (AdjoinRoot.root (leastIrreducible 4), 1)).val = 0x12 := by
  rw [val_f16PairEquivByte, val_f16EquivNibble_root, val_f16EquivNibble_one]

/-! ### Shared executable `Cslib.GF256` client for `UOV.F256` -/

private def rawRoot : GF256.Byte := ⟨0x02, by decide⟩

private def rawZero : GF256.Byte := ⟨0x00, by decide⟩

private def rawSampleA : GF256.Byte := ⟨0xa5, by decide⟩

private def rawSampleB : GF256.Byte := ⟨0x53, by decide⟩

-- UOV's `f256EquivByte` is definitionally identical to `GF256.equivBinaryField`, and its inverse
-- is definitionally `GF256.field`.
example : f256EquivByte = GF256.equivBinaryField := rfl

example (b : GF256.Byte) : f256EquivByte.symm b = GF256.field b := rfl

-- Canonical eight-bit codec round-trips for a nontrivial UOV byte.
example : GF256.ofBits (GF256.bits rawSampleA) = rawSampleA ∧
    (GF256.bits rawSampleA).length = 8 :=
  ⟨GF256.ofBits_bits rawSampleA, GF256.length_bits rawSampleA⟩

-- Total zero boundaries for executable inversion and division, plus exact field refinement.
private theorem field_rawZero : GF256.field rawZero = 0 := by
  have h : (f256EquivByte (0 : F256)).val = 0 := by
    simpa only [polyOfCode_zero, map_zero] using
      val_f256EquivByte_mk_polyOfCode (c := 0) (by decide)
  exact f256EquivByte.symm_apply_eq.mpr (Fin.ext h).symm

private theorem field_oneByte : GF256.field ⟨0x01, by decide⟩ = 1 := by
  have h : (f256EquivByte (1 : F256)).val = 1 := by
    simpa only [polyOfCode_one, map_one] using
      val_f256EquivByte_mk_polyOfCode (c := 1) (by decide)
  exact f256EquivByte.symm_apply_eq.mpr (Fin.ext h).symm

example : GF256.inv rawZero = rawZero ∧ GF256.div (rawSampleA, rawZero) = rawZero := by
  refine ⟨GF256.equivBinaryField.symm.injective ?_, GF256.equivBinaryField.symm.injective ?_⟩
  · change GF256.field (GF256.inv rawZero) = GF256.field rawZero
    rw [GF256.field_inv, field_rawZero, inv_zero]
  · change GF256.field (GF256.div (rawSampleA, rawZero)) = GF256.field rawZero
    rw [GF256.field_div, field_rawZero, div_zero]

example : f256EquivByte.symm (GF256.inv rawZero) = (f256EquivByte.symm rawZero)⁻¹ ∧
    f256EquivByte.symm (GF256.div (rawSampleA, rawZero)) =
      f256EquivByte.symm rawSampleA / f256EquivByte.symm rawZero :=
  ⟨GF256.field_inv rawZero, GF256.field_div (rawSampleA, rawZero)⟩

-- Concrete `UOV.F256` arithmetic via `GF256.add`, `GF256.mul`, `GF256.inv`, `GF256.div`, and
-- `GF256.pow`, including `0x02⁻¹ = 0x8d`, multiplicative division round-trip, and `X ^ 8 = 0x1b`.
example : GF256.add (rawSampleA, rawSampleB) = ⟨0xf6, by decide⟩ ∧
    GF256.mul (rawRoot, ⟨0x8d, by decide⟩) = ⟨0x01, by decide⟩ ∧
    GF256.pow (rawRoot, 8) = ⟨0x1b, by decide⟩ := by
  decide

example : GF256.inv rawRoot = ⟨0x8d, by decide⟩ ∧
    GF256.div (GF256.mul (rawSampleA, rawSampleB), rawSampleB) = rawSampleA := by
  refine ⟨GF256.equivBinaryField.symm.injective ?_, GF256.equivBinaryField.symm.injective ?_⟩
  · change GF256.field (GF256.inv rawRoot) = GF256.field ⟨0x8d, by decide⟩
    have hmul : GF256.field rawRoot * GF256.field ⟨0x8d, by decide⟩ = 1 := by
      rw [← GF256.field_mul (rawRoot, ⟨0x8d, by decide⟩),
        show GF256.mul (rawRoot, ⟨0x8d, by decide⟩) = ⟨0x01, by decide⟩ by decide, field_oneByte]
    rw [GF256.field_inv]
    exact inv_eq_of_mul_eq_one_right hmul
  · change GF256.field (GF256.div (GF256.mul (rawSampleA, rawSampleB), rawSampleB)) =
      GF256.field rawSampleA
    have hne : GF256.field rawSampleB ≠ 0 := by
      intro hz
      have hEq : rawSampleB = rawZero :=
        GF256.equivBinaryField.symm.injective (hz.trans field_rawZero.symm)
      exact absurd hEq (by decide)
    rw [GF256.field_div, GF256.field_mul, mul_div_cancel_right₀ _ hne]

-- Retained native binary compilers (`add`, `mul`, `div`) compute `UOV.F256` operations in 41
-- steps and zero workspace with semantic refinement to `UOV.F256`.
example :
    GF256.Native.addCompiler.table.toTM.ComputesInTimeAndSpace
        (GF256.pairEncoding (rawSampleA, rawSampleB))
        (GF256.encoding (GF256.add (rawSampleA, rawSampleB))) 41 0 ∧
      f256EquivByte.symm (GF256.add (rawSampleA, rawSampleB)) =
        f256EquivByte.symm rawSampleA + f256EquivByte.symm rawSampleB :=
  ⟨GF256.Native.addCompiler.computesInTimeAndSpace _, GF256.field_add (rawSampleA, rawSampleB)⟩

example :
    GF256.Native.mulCompiler.table.toTM.ComputesInTimeAndSpace
        (GF256.pairEncoding (rawSampleA, rawSampleB))
        (GF256.encoding (GF256.mul (rawSampleA, rawSampleB))) 41 0 ∧
      f256EquivByte.symm (GF256.mul (rawSampleA, rawSampleB)) =
        f256EquivByte.symm rawSampleA * f256EquivByte.symm rawSampleB :=
  ⟨GF256.Native.mulCompiler.computesInTimeAndSpace _, GF256.field_mul (rawSampleA, rawSampleB)⟩

example :
    GF256.Native.divCompiler.table.toTM.ComputesInTimeAndSpace
        (GF256.pairEncoding (rawSampleA, rawSampleB))
        (GF256.encoding (GF256.div (rawSampleA, rawSampleB))) 41 0 ∧
      f256EquivByte.symm (GF256.div (rawSampleA, rawSampleB)) =
        f256EquivByte.symm rawSampleA / f256EquivByte.symm rawSampleB :=
  ⟨GF256.Native.divCompiler.computesInTimeAndSpace _, GF256.field_div (rawSampleA, rawSampleB)⟩

-- Retained unary inversion compiler on UOV's generator `X` (`0x02`), with exact 25/0 clock/space
-- bounds and semantic refinement to `UOV.F256`.
example :
    GF256.Native.invCompiler.table.toTM.ComputesInTimeAndSpace
        (GF256.encoding rawRoot) (GF256.encoding (GF256.inv rawRoot)) 25 0 ∧
      f256EquivByte.symm (GF256.inv rawRoot) = (f256EquivByte.symm rawRoot)⁻¹ := by
  have hres := GF256.Native.invCompiler_resourceBounds.1 rawRoot
  refine ⟨?_, GF256.field_inv rawRoot⟩
  simpa only [hres.1, hres.2] using GF256.Native.invCompiler.computesInTimeAndSpace rawRoot

-- Retained streaming exponentiation compiler on UOV's generator `X` (`0x02`), with exact
-- `2 * len + 10 / 0` bounds and semantic refinement to `UOV.F256`.
example (exponent : ℕ) :
    GF256.Native.powCompiler.table.toTM.ComputesInTimeAndSpace
        (GF256.powEncoding (rawRoot, exponent))
        (GF256.encoding (GF256.pow (rawRoot, exponent)))
        (2 * (GF256.powEncoding (rawRoot, exponent)).length + 10) 0 ∧
      f256EquivByte.symm (GF256.pow (rawRoot, exponent)) =
        (f256EquivByte.symm rawRoot) ^ exponent := by
  have hres := GF256.Native.powCompiler_resourceBounds.1 (rawRoot, exponent)
  refine ⟨?_, GF256.field_pow (rawRoot, exponent)⟩
  simpa only [hres.1, hres.2] using
    GF256.Native.powCompiler.computesInTimeAndSpace (rawRoot, exponent)

-- Derived asymptotic polynomial-time certificates for `GF256` operations over `UOV.F256` bytes.
example :
    Turing.MultiTapeTM.ComputableInPolyTime GF256.mul GF256.pairEncoding GF256.encoding ∧
      Turing.MultiTapeTM.ComputableInPolyTime GF256.inv GF256.encoding GF256.encoding ∧
      Turing.MultiTapeTM.ComputableInPolyTime GF256.pow GF256.powEncoding GF256.encoding :=
  ⟨GF256.Native.computableInPolyTime_binary GF256.mul,
    GF256.Native.computableInPolyTime_unary GF256.inv,
    GF256.Native.computableInPolyTime_pow⟩

end CslibFrontierTests.Crypto.UOVField
