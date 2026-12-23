/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Basic
import CslibFrontier.Foundations.Algebra.UnitDiffVanishing

/-!
# BDLOP Algebraic Sigma Relation Checks (Non-ZK)

Formalizes completeness, 2- or 3-challenge relaxed soundness extraction, and deterministic
algebraic transcript reconstruction for BDLOP sigma relation checks over `ℤ_q[X] / (X^d + 1)`:

* exact-message opening checks (`BDLOPOpeningVerify`, `bdlop_openingProof_complete`,
  `bdlop_openingProof_specialSound`),
* hidden-message opening checks and unique message extraction (`BDLOPHiddenOpeningVerify`,
  `extractRelaxedMsg`, `bdlop_hiddenOpeningProof_specialSound`),
* augmented-matrix `ModuleSIS` extraction (`bdlopAugmentedMatrix`,
  `bdlop_relaxedOpening_of_augmentedSolution`),
* linear relation checks `m₃ = α * m₁ + β * m₂ + γ` (`BDLOPLinVerify`, `bdlopLinSim`,
  `bdlop_linProof_complete`, `bdlop_linProof_relaxedSound`),
* auxiliary-commitment masked multiplicative relation checks `m₃ = m₁ * m₂` (`BDLOPMulVerify`,
  `bdlopMulSim`, `bdlop_mulProof_complete`, `bdlop_mulProof_relaxedSound`).

## Scope

* **No zero-knowledge proof**: this module proves completeness, relaxed soundness extraction, and
  algebraic transcript reconstruction for the verifier equations only. Full statistical or
  computational honest-verifier zero-knowledge (rejection sampling over bounded-norm aborts, and
  hiding of the auxiliary commitment `com₀` in `BDLOPMulCommit`) is outside the scope of this
  module.

## Main definitions

* `Cslib.Crypto.bdlopOpeningRespond`, `Cslib.Crypto.BDLOPOpeningVerify`,
  `Cslib.Crypto.BDLOPHiddenOpeningVerify`: opening response and exact/hidden opening verifiers.
* `Cslib.Crypto.extractRelaxedMsg`, `Cslib.Crypto.bdlopExtractedOpening`,
  `Cslib.Crypto.bdlopAugmentedMatrix`: relaxed-opening message extraction and augmented matrix
  embedding.
* `Cslib.Crypto.bdlopMsgPoly`, `Cslib.Crypto.bdlopA₂Dot`, `Cslib.Crypto.bdlopMaskedEval`: rank-1
  masked evaluation algebra.
* `Cslib.Crypto.BDLOPTripleResponse`, `Cslib.Crypto.BDLOPLinCommit`,
  `Cslib.Crypto.BDLOPLinVerify`, `Cslib.Crypto.bdlopLinSim`,
  `Cslib.Crypto.BDLOPTripleRelaxedExtraction`: linear-relation prover, verifier, simulator, and
  extracted-relation witness.
* `Cslib.Crypto.BDLOPMulCommit`, `Cslib.Crypto.BDLOPMulResponse`, `Cslib.Crypto.BDLOPMulVerify`,
  `Cslib.Crypto.bdlopMulSim`, `Cslib.Crypto.bdlopMulExtractSIS`: auxiliary-commitment
  multiplicative-relation prover, verifier, simulator, and computable `ModuleSIS` extractor.

## Main results

* `Cslib.Crypto.bdlop_openingProof_complete`, `Cslib.Crypto.bdlop_openingProof_specialSound`,
  `Cslib.Crypto.bdlop_hiddenOpeningProof_specialSound`,
  `Cslib.Crypto.bdlop_relaxedOpening_of_augmentedSolution`.
* `Cslib.Crypto.bdlop_linProof_complete`, `Cslib.Crypto.bdlop_linProof_relaxedSound`,
  `Cslib.Crypto.bdlopLinVerify_bdlopLinSim`.
* `Cslib.Crypto.bdlop_mulProof_complete`, `Cslib.Crypto.bdlop_mulProof_relaxedSound`,
  `Cslib.Crypto.bdlopMulExtractSIS_bdlopMulRespond`, `Cslib.Crypto.bdlopMulVerify_bdlopMulSim`.

## Implementation notes

* All multi-conjunct sigma verifiers (`BDLOPOpeningVerify`, `BDLOPHiddenOpeningVerify`,
  `BDLOPLinVerify`, `BDLOPMulVerify`) and the extracted 3-commitment relation witness
  (`BDLOPTripleRelaxedExtraction`) are modeled as `Prop`-valued `structure`s with named fields,
  avoiding `let`-bound theorem statements and nested conjunction projections.
* Multiplicative 3-challenge soundness (`bdlop_mulProof_relaxedSound`) checks the explicit
  computable candidate vector `bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃` formed from the
  four cross-differences `(c₁ - c₃) · (z₁ - z₂) - (c₁ - c₂) · (z₁ - z₃)`: if any candidate is
  nonzero, it is directly a short `ModuleSIS.IsSolution` for `key.A₁`; if all four vanish,
  `bdlop_binding_of_moduleSIS` forces all four extracted messages to agree between `(c₁, c₂)`
  and `(c₁, c₃)`, and `Cslib.quad_zero_of_three_unit_diff` forces `m₁ * m₂ - m₃ = 0`.

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/

public section

namespace Cslib.Crypto

open Cslib
open scoped _root_.Matrix

/-! ### Exact and Hidden-Message Opening Proofs -/

section OpeningProofs

variable {d q n_b l k : ℕ}

private theorem castPoly_sub (a b : Fin d → ℤ) :
    BDLOP.castPoly (q := q) (a - b) = BDLOP.castPoly a - BDLOP.castPoly b := by
  ext i
  simp [BDLOP.castPoly]

private theorem castPolyVec_add (a b : Fin k → Fin d → ℤ) :
    BDLOP.castPolyVec (q := q) (a + b) = BDLOP.castPolyVec a + BDLOP.castPolyVec b := by
  funext j i
  simp [BDLOP.castPolyVec]

private theorem polyScale_sub_left {R : Type*} [Ring R] (a b : Fin d → R)
    (r : Fin k → Fin d → R) :
    BDLOP.polyScale (a - b) r = BDLOP.polyScale a r - BDLOP.polyScale b r := by
  funext j
  exact sub_negacyclicMul a b (r j)

/-- Compute a masked opening response `z = y + c · r` over `ℤ[X] / (X^d + 1)`. -/
@[expose] def bdlopOpeningRespond (y r : Fin k → Fin d → ℤ) (c : Fin d → ℤ) :
    Fin k → Fin d → ℤ :=
  fun j => y j + negacyclicMul c (r j)

/-- Verifier for an exact-message BDLOP opening proof: checks short response `‖z‖_∞ ≤ B_z`
and both `A₁ · z = w.t₁ + c · com.t₁` and `A₂ · z + c · m = w.t₂ + c · com.t₂`. -/
structure BDLOPOpeningVerify (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (B_z : ℕ) (w : BDLOPCommitment d q n_b l)
    (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop where
  /-- Response infinity-norm bound `‖z‖_∞ ≤ B_z`. -/
  z_bound : ∀ j i, |z j i| ≤ B_z
  /-- Binding verification equation `A₁ · z = w.t₁ + c · com.t₁`. -/
  binding_eq : moduleSISMap key.A₁ (fun j i => (z j i : ZMod q)) =
    w.t₁ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₁ i))
  /-- Message verification equation `A₂ · z + c · m = w.t₂ + c · com.t₂`. -/
  message_eq : moduleSISMap key.A₂ (fun j i => (z j i : ZMod q)) +
      (fun i => negacyclicMul (fun t => (c t : ZMod q)) (m i)) =
    w.t₂ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₂ i))

private theorem moduleSISMap_bdlopOpeningRespond
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (y r : Fin k → Fin d → ℤ) (c : Fin d → ℤ) :
    moduleSISMap A (fun j i => (bdlopOpeningRespond y r c j i : ZMod q)) =
      moduleSISMap A (fun j i => (y j i : ZMod q)) +
        fun i => negacyclicMul (fun t => (c t : ZMod q))
          (moduleSISMap A (fun j i => (r j i : ZMod q)) i) := by
  change moduleSISMap A (BDLOP.castPolyVec (y + BDLOP.polyScale c r)) = _
  rw [castPolyVec_add, BDLOP.castPolyVec_polyScale, moduleSISMap_add,
    BDLOP.moduleSISMap_polyScale]
  rfl

/-- **Completeness of the BDLOP Opening Proof**: for any honest commitment
`com = bdlopCommit key r m`, mask `w = bdlopCommit key y 0`, and response `z = y + c · r`
within `‖z‖_∞ ≤ B_z`, the opening verifier accepts. -/
theorem bdlop_openingProof_complete {B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (r y : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (c : Fin d → ℤ) (hz : ∀ j i, |bdlopOpeningRespond y r c j i| ≤ B_z) :
    BDLOPOpeningVerify key (bdlopCommit key (fun j i => (r j i : ZMod q)) m) m B_z
      (bdlopCommit key (fun j i => (y j i : ZMod q)) 0) c (bdlopOpeningRespond y r c) := by
  refine
    { z_bound := hz
      binding_eq := moduleSISMap_bdlopOpeningRespond key.A₁ y r c
      message_eq := ?_ }
  change moduleSISMap key.A₂ (fun j i => (bdlopOpeningRespond y r c j i : ZMod q)) +
      BDLOP.polyScale (fun t => (c t : ZMod q)) m =
    (moduleSISMap key.A₂ (BDLOP.castPolyVec y) + 0) +
      BDLOP.polyScale (fun t => (c t : ZMod q))
        (moduleSISMap key.A₂ (BDLOP.castPolyVec r) + m)
  rw [moduleSISMap_bdlopOpeningRespond key.A₂ y r c, BDLOP.polyScale_add_right, add_zero]
  unfold BDLOP.polyScale
  abel

private theorem bdlop_diff_relaxed_core {B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (BDLOP.castPoly (q := q) (c₁ - c₂)))
    (hb₁ : ∀ j i, |z₁ j i| ≤ B_z) (hb₂ : ∀ j i, |z₂ j i| ≤ B_z)
    (hA₁ : moduleSISMap key.A₁ (BDLOP.castPolyVec z₁) =
      w₁ + BDLOP.polyScale (BDLOP.castPoly (q := q) c₁).coeffs com.t₁)
    (hA₂ : moduleSISMap key.A₁ (BDLOP.castPolyVec z₂) =
      w₁ + BDLOP.polyScale (BDLOP.castPoly (q := q) c₂).coeffs com.t₁)
    (hmsg : moduleSISMap key.A₂ (BDLOP.castPolyVec (z₁ - z₂)) +
        BDLOP.polyScale (BDLOP.castPoly (q := q) (c₁ - c₂)).coeffs m =
      BDLOP.polyScale (BDLOP.castPoly (q := q) (c₁ - c₂)).coeffs com.t₂) :
    IsBDLOPRelaxedOpening key com ⟨c₁ - c₂, z₁ - z₂, m⟩ (2 * B_c) (2 * B_z) := by
  refine
    { isUnit_fBar := hunit
      fBar_bound := fun i => by
        calc |c₁ i - c₂ i| ≤ |c₁ i| + |c₂ i| := abs_sub _ _
          _ ≤ (B_c : ℤ) + B_c := add_le_add (hc₁ i) (hc₂ i)
          _ = ((2 * B_c : ℕ) : ℤ) := by
              push_cast
              ring
      r_bound := fun j i => by
        calc |z₁ j i - z₂ j i| ≤ |z₁ j i| + |z₂ j i| := abs_sub _ _
          _ ≤ (B_z : ℤ) + B_z := add_le_add (hb₁ j i) (hb₂ j i)
          _ = ((2 * B_z : ℕ) : ℤ) := by
              push_cast
              ring
      binding_eq := ?_
      message_eq := hmsg }
  change moduleSISMap key.A₁ (BDLOP.castPolyVec (z₁ - z₂)) =
    BDLOP.polyScale (BDLOP.castPoly (q := q) (c₁ - c₂)).coeffs com.t₁
  rw [BDLOP.castPolyVec_sub, moduleSISMap_sub, hA₁, hA₂, castPoly_sub,
    Negacyclic.coeffs_sub, polyScale_sub_left]
  abel

/-- **2-Special Soundness of the BDLOP Opening Proof**: from any two accepting transcripts
`(w, c₁, z₁)` and `(w, c₂, z₂)` with common first message `w` and invertible challenge difference
`IsUnit (Negacyclic.castPoly (Negacyclic.ofCoeffs (c₁ - c₂)))`, `⟨c₁ - c₂, z₁ - z₂, m⟩` is a
valid relaxed opening of `com` with bounds `(2 * B_c, 2 * B_z)`. -/
theorem bdlop_openingProof_specialSound {B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (w : BDLOPCommitment d q n_b l)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPOpeningVerify key com m B_z w c₁ z₁)
    (h₂ : BDLOPOpeningVerify key com m B_z w c₂ z₂) :
    IsBDLOPRelaxedOpening key com ⟨c₁ - c₂, z₁ - z₂, m⟩ (2 * B_c) (2 * B_z) := by
  refine bdlop_diff_relaxed_core key com w.t₁ m hc₁ hc₂ hunit
    h₁.z_bound h₂.z_bound h₁.binding_eq h₂.binding_eq ?_
  -- Subtract the two message verification equations to cancel the mask `w.t₂`.
  have hsub := congrArg₂ (· - ·) h₁.message_eq h₂.message_eq
  rw [BDLOP.castPolyVec_sub, moduleSISMap_sub, castPoly_sub, Negacyclic.coeffs_sub,
    polyScale_sub_left, polyScale_sub_left]
  exact (add_sub_add_comm _ _ _ _).symm.trans (hsub.trans (add_sub_add_left_eq_sub _ _ _))

/-- Hidden-message opening verifier: checks only the binding equation `A₁ · z = w₁ + c · com.t₁`
and short response `‖z‖_∞ ≤ B_z`, keeping the committed message `m` hidden. -/
structure BDLOPHiddenOpeningVerify (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (B_z : ℕ) (w₁ : Fin n_b → Fin d → ZMod q) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop where
  /-- Response infinity-norm bound `‖z‖_∞ ≤ B_z`. -/
  z_bound : ∀ j i, |z j i| ≤ B_z
  /-- Binding verification equation `A₁ · z = w₁ + c · com.t₁`. -/
  binding_eq : moduleSISMap key.A₁ (fun j i => (z j i : ZMod q)) =
    w₁ + (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com.t₁ i))

/-- Extract the unique message `m = com.t₂ - f⁻¹ · (A₂ · r)` determined by a unit relaxation
factor `f` and opening vector `r`. -/
@[expose] noncomputable def extractRelaxedMsg (key : BDLOPKey d q n_b l k)
    (com : BDLOPCommitment d q n_b l) {f : Fin d → ℤ}
    (hf : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs f)))
    (r : Fin k → Fin d → ℤ) : Fin l → Fin d → ZMod q :=
  fun i =>
    (Negacyclic.ofCoeffs (com.t₂ i) -
      (hf.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        Negacyclic.ofCoeffs (moduleSISMap key.A₂ (fun j t => (r j t : ZMod q)) i)).coeffs

/-- Relaxed opening `⟨c₁ - c₂, z₁ - z₂, extractRelaxedMsg ...⟩` extracted from two hidden-opening
responses `z₁, z₂` with invertible challenge difference `c₁ - c₂`. -/
@[expose] noncomputable def bdlopExtractedOpening (key : BDLOPKey d q n_b l k)
    (com : BDLOPCommitment d q n_b l) {c₁ c₂ : Fin d → ℤ}
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (z₁ z₂ : Fin k → Fin d → ℤ) : BDLOPRelaxedOpening d q n_b l k :=
  ⟨c₁ - c₂, z₁ - z₂, extractRelaxedMsg key com hunit (z₁ - z₂)⟩

/-- The message extracted by `extractRelaxedMsg` satisfies `A₂ · r + f · m = f · com.t₂`. -/
theorem extractRelaxedMsg_spec (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f : Fin d → ℤ} (hf : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs f)))
    (r : Fin k → Fin d → ℤ) :
    moduleSISMap key.A₂ (fun j i => (r j i : ZMod q)) +
        (fun i => negacyclicMul (fun t => (f t : ZMod q)) (extractRelaxedMsg key com hf r i)) =
      (fun i => negacyclicMul (fun t => (f t : ZMod q)) (com.t₂ i)) := by
  funext i
  have hc : (BDLOP.castPoly (q := q) f).coeffs = fun t => (f t : ZMod q) := rfl
  have hr : BDLOP.castPolyVec r = (fun j i => (r j i : ZMod q)) := rfl
  suffices h :
      Negacyclic.ofCoeffs
          (moduleSISMap key.A₂ (BDLOP.castPolyVec r) i +
            negacyclicMul (BDLOP.castPoly (q := q) f).coeffs (extractRelaxedMsg key com hf r i)) =
        Negacyclic.ofCoeffs (negacyclicMul (BDLOP.castPoly (q := q) f).coeffs (com.t₂ i)) by
    have h' := congrArg Negacyclic.coeffs h
    simpa only [Negacyclic.coeffs_ofCoeffs, hc, hr, Pi.add_apply] using h'
  have hinv : BDLOP.castPoly (q := q) f * (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) = 1 := by
    have hmul : (↑hf.unit : Negacyclic (ZMod q) d) * ↑hf.unit⁻¹ = 1 := Units.mul_inv hf.unit
    rwa [hf.unit_spec] at hmul
  change Negacyclic.ofCoeffs (moduleSISMap key.A₂ (BDLOP.castPolyVec r) i) +
      BDLOP.castPoly (q := q) f *
        (Negacyclic.ofCoeffs (com.t₂ i) -
          (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) *
            Negacyclic.ofCoeffs (moduleSISMap key.A₂ (BDLOP.castPolyVec r) i)) =
    BDLOP.castPoly (q := q) f * Negacyclic.ofCoeffs (com.t₂ i)
  rw [mul_sub, ← mul_assoc, hinv, one_mul]
  abel

/-- **2-Special Soundness for Hidden-Message Opening Proofs**: from two accepting transcripts
`(w₁, c₁, z₁)` and `(w₁, c₂, z₂)` with invertible challenge difference, `extractRelaxedMsg`
recovers a hidden message `m` giving a valid relaxed opening of `com`. -/
theorem bdlop_hiddenOpeningProof_specialSound {B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPHiddenOpeningVerify key com B_z w₁ c₁ z₁)
    (h₂ : BDLOPHiddenOpeningVerify key com B_z w₁ c₂ z₂) :
    IsBDLOPRelaxedOpening key com (bdlopExtractedOpening key com hunit z₁ z₂)
      (2 * B_c) (2 * B_z) :=
  bdlop_diff_relaxed_core key com w₁ _ hc₁ hc₂ hunit
    h₁.z_bound h₂.z_bound h₁.binding_eq h₂.binding_eq
    (extractRelaxedMsg_spec key com hunit (z₁ - z₂))

/-- Augmented Module-SIS matrix `[A₁ | -t₁]` embedding the opening equation `w₁ = A₁ · z - c · t₁`
into `[A₁ | -t₁] · (z, c)`. -/
@[expose] def bdlopAugmentedMatrix
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q) :
    Matrix (Fin n_b) (Fin (k + 1)) (Fin d → ZMod q) :=
  Matrix.of fun i => Fin.snoc (A₁ i) (-t₁ i)

/-- Applying `moduleSISMap` to `bdlopAugmentedMatrix A₁ t₁` and `Fin.snoc z c` computes
`A₁ · z - c · t₁`. -/
theorem moduleSISMap_bdlopAugmentedMatrix
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q)
    (z : Fin k → Fin d → ZMod q) (c : Fin d → ZMod q) :
    moduleSISMap (bdlopAugmentedMatrix A₁ t₁) (Fin.snoc z c) =
      moduleSISMap A₁ z - fun i => negacyclicMul c (t₁ i) := by
  funext i
  simp [moduleSISMap, bdlopAugmentedMatrix, Fin.sum_univ_castSucc, negacyclicMul_comm (t₁ i) c,
    sub_eq_add_neg]

/-- Any `ModuleSIS.IsSolution` `w` of `bdlopAugmentedMatrix key.A₁ com.t₁` whose last coordinate
`f = w (Fin.last k)` reduces to a unit in `Negacyclic (ZMod q) d` yields a valid BDLOP relaxed
opening of `com`. -/
theorem bdlop_relaxedOpening_of_augmentedSolution {β : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {w : Fin (k + 1) → Fin d → ℤ}
    (hsol : ModuleSIS.IsSolution (bdlopAugmentedMatrix key.A₁ com.t₁) β w)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (w (Fin.last k))))) :
    IsBDLOPRelaxedOpening key com
      ⟨w (Fin.last k), Fin.init w, extractRelaxedMsg key com hunit (Fin.init w)⟩ β β := by
  obtain ⟨_, hbound, hzero⟩ := hsol
  refine
    { isUnit_fBar := hunit
      fBar_bound := fun i => hbound (Fin.last k) i
      r_bound := fun j i => hbound j.castSucc i
      binding_eq := ?_
      message_eq := extractRelaxedMsg_spec key com hunit (Fin.init w) }
  have hsnoc : BDLOP.castPolyVec (q := q) w =
      Fin.snoc (BDLOP.castPolyVec (q := q) (Fin.init w))
        (BDLOP.castPoly (q := q) (w (Fin.last k))).coeffs := by
    funext j i
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      rfl
  have hzero' :
      moduleSISMap (bdlopAugmentedMatrix key.A₁ com.t₁) (BDLOP.castPolyVec (q := q) w) = 0 :=
    hzero
  rw [hsnoc, moduleSISMap_bdlopAugmentedMatrix] at hzero'
  exact sub_eq_zero.mp hzero'

end OpeningProofs

/-! ### Masked Evaluation Algebra for Rank-1 Commitments -/

section RankOneRelations

variable {d q n_b k : ℕ}

/-- Extract the single message polynomial of a rank-`1` BDLOP commitment in
`Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMsgPoly (v : Fin 1 → Fin d → ZMod q) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (v 0)

/-- Evaluate the single-row message inner product `a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopA₂Dot (key : BDLOPKey d q n_b 1 k) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (moduleSISMap key.A₂ (fun j i => (z j i : ZMod q)) 0)

/-- Masked message evaluation `f(c, z) = c · t₂ - a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMaskedEval (key : BDLOPKey d q n_b 1 k)
    (com : BDLOPCommitment d q n_b 1) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMsgPoly com.t₂ - bdlopA₂Dot key z

private theorem bdlopA₂Dot_add (key : BDLOPKey d q n_b 1 k) (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y + z) = bdlopA₂Dot key y + bdlopA₂Dot key z := by
  ext i
  change moduleSISMap key.A₂ (BDLOP.castPolyVec (y + z)) 0 i =
    (moduleSISMap key.A₂ (BDLOP.castPolyVec y) + moduleSISMap key.A₂ (BDLOP.castPolyVec z)) 0 i
  rw [castPolyVec_add, moduleSISMap_add]

private theorem bdlopA₂Dot_sub (key : BDLOPKey d q n_b 1 k) (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y - z) = bdlopA₂Dot key y - bdlopA₂Dot key z := by
  ext i
  change moduleSISMap key.A₂ (BDLOP.castPolyVec (y - z)) 0 i =
    (moduleSISMap key.A₂ (BDLOP.castPolyVec y) - moduleSISMap key.A₂ (BDLOP.castPolyVec z)) 0 i
  rw [BDLOP.castPolyVec_sub, moduleSISMap_sub]

private theorem bdlopA₂Dot_polyScale (key : BDLOPKey d q n_b 1 k)
    (c : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (BDLOP.polyScale c r) = BDLOP.castPoly (q := q) c * bdlopA₂Dot key r := by
  ext i
  change moduleSISMap key.A₂ (BDLOP.castPolyVec (BDLOP.polyScale c r)) 0 i =
    (BDLOP.castPoly (q := q) c * bdlopA₂Dot key r).coeffs i
  rw [BDLOP.castPolyVec_polyScale, BDLOP.moduleSISMap_polyScale]
  simp [bdlopA₂Dot, BDLOP.castPoly, BDLOP.polyScale]

private theorem bdlopMaskedEval_honest (key : BDLOPKey d q n_b 1 k)
    (r y : Fin k → Fin d → ℤ) (m : Negacyclic (ZMod q) d) (c : Fin d → ℤ) :
    bdlopMaskedEval key (bdlopCommit key (fun j i => (r j i : ZMod q)) (fun _ => m.coeffs)) c
        (bdlopOpeningRespond y r c) =
      BDLOP.castPoly (q := q) c * m - bdlopA₂Dot key y := by
  have hmsg : bdlopMsgPoly (bdlopCommit key (fun j i => (r j i : ZMod q))
      (fun _ => m.coeffs)).t₂ = bdlopA₂Dot key r + m := by
    ext i
    simp [bdlopMsgPoly, bdlopCommit, bdlopA₂Dot]
  rw [bdlopMaskedEval, hmsg]
  change BDLOP.castPoly (q := q) c * (bdlopA₂Dot key r + m) -
      bdlopA₂Dot key (y + BDLOP.polyScale c r) = _
  rw [bdlopA₂Dot_add, bdlopA₂Dot_polyScale]
  ring

private theorem bdlopMaskedEval_sub_eq_mul_extracted (key : BDLOPKey d q n_b 1 k)
    (com : BDLOPCommitment d q n_b 1) {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hunit : IsUnit (BDLOP.castPoly (q := q) (c₁ - c₂))) :
    bdlopMaskedEval key com c₁ z₁ - bdlopMaskedEval key com c₂ z₂ =
      (BDLOP.castPoly (q := q) c₁ - BDLOP.castPoly (q := q) c₂) *
        bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) := by
  have hu : (hunit.unit : Negacyclic (ZMod q) d) =
      BDLOP.castPoly (q := q) c₁ - BDLOP.castPoly (q := q) c₂ := by
    rw [hunit.unit_spec, castPoly_sub]
  have hmsg : bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) =
      bdlopMsgPoly com.t₂ - (hunit.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        bdlopA₂Dot key (z₁ - z₂) := by
    ext i
    simp [bdlopMsgPoly, extractRelaxedMsg, bdlopA₂Dot]
  rw [bdlopMaskedEval, bdlopMaskedEval, hmsg, mul_sub, ← hu, ← mul_assoc, Units.mul_inv,
    one_mul, hu, sub_mul, bdlopA₂Dot_sub]
  ring

/-- Extracted relaxed openings for three rank-`1` BDLOP commitments `(com₁, com₂, com₃)`
whose messages satisfy a ternary relation `rel`. -/
structure BDLOPTripleRelaxedExtraction (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (op₁ op₂ op₃ : BDLOPRelaxedOpening d q n_b 1 k) (B_f B_open : ℕ)
    (rel : Negacyclic (ZMod q) d → Negacyclic (ZMod q) d → Negacyclic (ZMod q) d → Prop) :
    Prop where
  /-- Valid relaxed opening for `com₁`. -/
  opening₁ : IsBDLOPRelaxedOpening key com₁ op₁ B_f B_open
  /-- Valid relaxed opening for `com₂`. -/
  opening₂ : IsBDLOPRelaxedOpening key com₂ op₂ B_f B_open
  /-- Valid relaxed opening for `com₃`. -/
  opening₃ : IsBDLOPRelaxedOpening key com₃ op₃ B_f B_open
  /-- The extracted messages satisfy `rel`. -/
  relation : rel (bdlopMsgPoly op₁.m) (bdlopMsgPoly op₂.m) (bdlopMsgPoly op₃.m)

/-- Shared response triple `(z₁, z₂, z₃)` for three-commitment BDLOP linear relation checks. -/
structure BDLOPTripleResponse (d k : ℕ) where
  /-- Opening response for `com₁`. -/
  z₁ : Fin k → Fin d → ℤ
  /-- Opening response for `com₂`. -/
  z₂ : Fin k → Fin d → ℤ
  /-- Opening response for `com₃`. -/
  z₃ : Fin k → Fin d → ℤ

/-- Compute the honest response triple `zᵢ = yᵢ + c · rᵢ`. -/
@[expose] def bdlopTripleRespond (y₁ y₂ y₃ r₁ r₂ r₃ : Fin k → Fin d → ℤ)
    (c : Fin d → ℤ) : BDLOPTripleResponse d k where
  z₁ := bdlopOpeningRespond y₁ r₁ c
  z₂ := bdlopOpeningRespond y₂ r₂ c
  z₃ := bdlopOpeningRespond y₃ r₃ c

/-! ### Linear Relation Proof (`m₃ = α * m₁ + β * m₂ + γ`) -/

/-- First prover message for the BDLOP linear-relation check `m₃ = α * m₁ + β * m₂ + γ` across
three commitments `(com₁, com₂, com₃)`. -/
structure BDLOPLinCommit (d q n_b : ℕ) where
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Linear combination of `a₂ · yᵢ` canceling the mask terms in the `t₂` check. -/
  v : Negacyclic (ZMod q) d

/-- Honest first prover message for the linear relation `m₃ = α * m₁ + β * m₂ + γ`. -/
@[expose] def bdlopLinCommit (key : BDLOPKey d q n_b 1 k)
    (α β : Negacyclic (ZMod q) d) (y₁ y₂ y₃ : Fin k → Fin d → ℤ) : BDLOPLinCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (fun j i => (y₁ j i : ZMod q))
  w₂ := moduleSISMap key.A₁ (fun j i => (y₂ j i : ZMod q))
  w₃ := moduleSISMap key.A₁ (fun j i => (y₃ j i : ZMod q))
  v := bdlopA₂Dot key y₃ - α * bdlopA₂Dot key y₁ - β * bdlopA₂Dot key y₂

/-- Verifier predicate for the BDLOP linear-relation check `m₃ = α * m₁ + β * m₂ + γ`. -/
structure BDLOPLinVerify (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (B_z : ℕ)
    (msg : BDLOPLinCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : Prop where
  /-- Hidden-message opening verification for `com₁`. -/
  opening₁ : BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁
  /-- Hidden-message opening verification for `com₂`. -/
  opening₂ : BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂
  /-- Hidden-message opening verification for `com₃`. -/
  opening₃ : BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃
  /-- Linear masked-evaluation check `α · f₁ + β · f₂ - f₃ + c · γ = msg.v`. -/
  relation_eq :
    α * bdlopMaskedEval key com₁ c resp.z₁ + β * bdlopMaskedEval key com₂ c resp.z₂ -
      bdlopMaskedEval key com₃ c resp.z₃ + Negacyclic.castPoly (Negacyclic.ofCoeffs c) * γ =
      msg.v

/-- Algebraic transcript simulator for `BDLOPLinVerify`: given `com₁, com₂, com₃, c, resp`, computes
the unique first message `(w₁, w₂, w₃, v)` making all four verifier equations hold. -/
@[expose] def bdlopLinSim (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (α β γ : Negacyclic (ZMod q) d)
    (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : BDLOPLinCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (fun j i => (resp.z₁ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₁.t₁ i))
  w₂ := moduleSISMap key.A₁ (fun j i => (resp.z₂ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₂.t₁ i))
  w₃ := moduleSISMap key.A₁ (fun j i => (resp.z₃ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₃.t₁ i))
  v := α * bdlopMaskedEval key com₁ c resp.z₁ + β * bdlopMaskedEval key com₂ c resp.z₂ -
    bdlopMaskedEval key com₃ c resp.z₃ + Negacyclic.castPoly (Negacyclic.ofCoeffs c) * γ

/-- Any response triple within `B_z` makes `bdlopLinSim` satisfy `BDLOPLinVerify`. -/
theorem bdlopLinVerify_bdlopLinSim {B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (α β γ : Negacyclic (ZMod q) d)
    (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k)
    (hz₁ : ∀ j i, |resp.z₁ j i| ≤ B_z) (hz₂ : ∀ j i, |resp.z₂ j i| ≤ B_z)
    (hz₃ : ∀ j i, |resp.z₃ j i| ≤ B_z) :
    BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z
      (bdlopLinSim key com₁ com₂ com₃ α β γ c resp) c resp where
  opening₁ := ⟨hz₁, (sub_add_cancel _ _).symm⟩
  opening₂ := ⟨hz₂, (sub_add_cancel _ _).symm⟩
  opening₃ := ⟨hz₃, (sub_add_cancel _ _).symm⟩
  relation_eq := rfl

/-- **Completeness of the BDLOP Linear-Relation Check** (`m₃ = α * m₁ + β * m₂ + γ`). -/
theorem bdlop_linProof_complete {B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ y₁ y₂ y₃ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ α β γ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hrel : m₃ = α * m₁ + β * m₂ + γ)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z) :
    BDLOPLinVerify key
      (bdlopCommit key (fun j i => (r₁ j i : ZMod q)) (fun _ => m₁.coeffs))
      (bdlopCommit key (fun j i => (r₂ j i : ZMod q)) (fun _ => m₂.coeffs))
      (bdlopCommit key (fun j i => (r₃ j i : ZMod q)) (fun _ => m₃.coeffs))
      α β γ B_z (bdlopLinCommit key α β y₁ y₂ y₃) c
      (bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c) where
  opening₁ := ⟨hz₁, moduleSISMap_bdlopOpeningRespond key.A₁ y₁ r₁ c⟩
  opening₂ := ⟨hz₂, moduleSISMap_bdlopOpeningRespond key.A₁ y₂ r₂ c⟩
  opening₃ := ⟨hz₃, moduleSISMap_bdlopOpeningRespond key.A₁ y₃ r₃ c⟩
  relation_eq := by
    simp only [bdlopTripleRespond, bdlopMaskedEval_honest, bdlopLinCommit, hrel]
    ring

/-- **2-Challenge Relaxed Soundness of the BDLOP Linear-Relation Check**: from two accepting
transcripts with invertible challenge difference, we extract valid relaxed openings of
`(com₁, com₂, com₃)` whose messages satisfy `m₃ = α * m₁ + β * m₂ + γ`. -/
theorem bdlop_linProof_relaxedSound {B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (msg : BDLOPLinCommit d q n_b)
    {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPTripleResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (h₁ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₁ resp₁)
    (h₂ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₂ resp₂) :
    BDLOPTripleRelaxedExtraction key com₁ com₂ com₃
      (bdlopExtractedOpening key com₁ hunit resp₁.z₁ resp₂.z₁)
      (bdlopExtractedOpening key com₂ hunit resp₁.z₂ resp₂.z₂)
      (bdlopExtractedOpening key com₃ hunit resp₁.z₃ resp₂.z₃)
      (2 * B_c) (2 * B_z)
      (fun m₁ m₂ m₃ => m₃ = α * m₁ + β * m₂ + γ) := by
  refine
    { opening₁ := bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit
        h₁.opening₁ h₂.opening₁
      opening₂ := bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit
        h₁.opening₂ h₂.opening₂
      opening₃ := bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit
        h₁.opening₃ h₂.opening₃
      relation := ?_ }
  have hsub :
      (BDLOP.castPoly (q := q) c₁ - BDLOP.castPoly (q := q) c₂) *
        (α * bdlopMsgPoly (extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)) +
         β * bdlopMsgPoly (extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)) + γ -
         bdlopMsgPoly (extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃))) = 0 := by
    have he1 := bdlopMaskedEval_sub_eq_mul_extracted key com₁ (z₁ := resp₁.z₁) (z₂ := resp₂.z₁)
      hunit
    have he2 := bdlopMaskedEval_sub_eq_mul_extracted key com₂ (z₁ := resp₁.z₂) (z₂ := resp₂.z₂)
      hunit
    have he3 := bdlopMaskedEval_sub_eq_mul_extracted key com₃ (z₁ := resp₁.z₃) (z₂ := resp₂.z₃)
      hunit
    linear_combination h₁.relation_eq - h₂.relation_eq - α * he1 - β * he2 + he3
  have hu : IsUnit (BDLOP.castPoly (q := q) c₁ - BDLOP.castPoly (q := q) c₂) := by
    rwa [← castPoly_sub]
  exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hsub)).symm

/-! ### Auxiliary-Commitment Masked Multiplicative Relation Check (`m₃ = m₁ * m₂`) -/

/-- First prover message for the auxiliary-commitment BDLOP multiplicative relation check
`m₃ = m₁ * m₂` across `(com₁, com₂, com₃)`. Rather than revealing `(a₂ · y₁)(a₂ · y₂)` and
`a₂ · y₃ - m₁(a₂ · y₂) - m₂(a₂ · y₁)` in the clear, `v₁` is committed inside `com₀` and the
degree-0 mask is blinded as `v = (a₂ · y₁)(a₂ · y₂) + a₂ · y₀`. -/
@[ext]
structure BDLOPMulCommit (d q n_b : ℕ) where
  /-- Auxiliary commitment `com₀` to `v₁ = a₂ · y₃ - m₁(a₂ · y₂) - m₂(a₂ · y₁)`. -/
  com₀ : BDLOPCommitment d q n_b 1
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₀ = A₁ · y₀` for the auxiliary commitment `com₀`. -/
  w₀ : Fin n_b → Fin d → ZMod q
  /-- Masked degree-0 product term `v = (a₂ · y₁) * (a₂ · y₂) + a₂ · y₀`. -/
  v : Negacyclic (ZMod q) d

/-- Response tuple `(z₁, z₂, z₃, z₀)` for the auxiliary-commitment BDLOP multiplicative check. -/
@[ext]
structure BDLOPMulResponse (d k : ℕ) where
  /-- Opening response for `com₁`. -/
  z₁ : Fin k → Fin d → ℤ
  /-- Opening response for `com₂`. -/
  z₂ : Fin k → Fin d → ℤ
  /-- Opening response for `com₃`. -/
  z₃ : Fin k → Fin d → ℤ
  /-- Opening response for `com₀`. -/
  z₀ : Fin k → Fin d → ℤ

/-- Honest response tuple `zᵢ = yᵢ + c · rᵢ` for `i ∈ {1, 2, 3, 0}`. -/
@[expose] def bdlopMulRespond (y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ : Fin k → Fin d → ℤ) (c : Fin d → ℤ) :
    BDLOPMulResponse d k where
  z₁ := bdlopOpeningRespond y₁ r₁ c
  z₂ := bdlopOpeningRespond y₂ r₂ c
  z₃ := bdlopOpeningRespond y₃ r₃ c
  z₀ := bdlopOpeningRespond y₀ r₀ c

/-- Honest first prover message for the auxiliary-commitment multiplicative relation check
`m₃ = m₁ * m₂`, masking the cross term inside `com₀` and the degree-0 product with `a₂ · y₀`. -/
@[expose] def bdlopMulCommit (key : BDLOPKey d q n_b 1 k)
    (m₁ m₂ : Negacyclic (ZMod q) d) (y₁ y₂ y₃ y₀ r₀ : Fin k → Fin d → ℤ) :
    BDLOPMulCommit d q n_b where
  com₀ := bdlopCommit key (fun j i => (r₀ j i : ZMod q))
    (fun _ => (bdlopA₂Dot key y₃ - m₁ * bdlopA₂Dot key y₂ - m₂ * bdlopA₂Dot key y₁).coeffs)
  w₁ := moduleSISMap key.A₁ (fun j i => (y₁ j i : ZMod q))
  w₂ := moduleSISMap key.A₁ (fun j i => (y₂ j i : ZMod q))
  w₃ := moduleSISMap key.A₁ (fun j i => (y₃ j i : ZMod q))
  w₀ := moduleSISMap key.A₁ (fun j i => (y₀ j i : ZMod q))
  v := bdlopA₂Dot key y₁ * bdlopA₂Dot key y₂ + bdlopA₂Dot key y₀

/-- Verifier predicate for the auxiliary-commitment BDLOP multiplicative relation check
`m₃ = m₁ * m₂`: checks all four hidden-message opening equations (`com₁, com₂, com₃, msg.com₀`)
and `f₁(c) * f₂(c) - c * f₃(c) - f₀(c) = msg.v`. -/
structure BDLOPMulVerify (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (B_z : ℕ)
    (msg : BDLOPMulCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPMulResponse d k) : Prop where
  /-- Hidden-message opening verification for `com₁`. -/
  opening₁ : BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁
  /-- Hidden-message opening verification for `com₂`. -/
  opening₂ : BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂
  /-- Hidden-message opening verification for `com₃`. -/
  opening₃ : BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃
  /-- Hidden-message opening verification for the auxiliary commitment `msg.com₀`. -/
  opening₀ : BDLOPHiddenOpeningVerify key msg.com₀ B_z msg.w₀ c resp.z₀
  /-- Quadratic masked-evaluation check `f₁ · f₂ - c · f₃ - f₀ = msg.v`. -/
  relation_eq :
    bdlopMaskedEval key com₁ c resp.z₁ * bdlopMaskedEval key com₂ c resp.z₂ -
      Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMaskedEval key com₃ c resp.z₃ -
      bdlopMaskedEval key msg.com₀ c resp.z₀ = msg.v

/-- Algebraic transcript simulator for `BDLOPMulVerify`: given `(com₁, com₂, com₃, com₀, c, resp)`
with `‖resp.zᵢ‖_∞ ≤ B_z`, reconstructs the unique masks `(w₁, w₂, w₃, w₀)` and `v` accepted by
`BDLOPMulVerify`. -/
@[expose] def bdlopMulSim (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ com₀ : BDLOPCommitment d q n_b 1)
    (c : Fin d → ℤ) (resp : BDLOPMulResponse d k) : BDLOPMulCommit d q n_b where
  com₀ := com₀
  w₁ := moduleSISMap key.A₁ (fun j i => (resp.z₁ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₁.t₁ i))
  w₂ := moduleSISMap key.A₁ (fun j i => (resp.z₂ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₂.t₁ i))
  w₃ := moduleSISMap key.A₁ (fun j i => (resp.z₃ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₃.t₁ i))
  w₀ := moduleSISMap key.A₁ (fun j i => (resp.z₀ j i : ZMod q)) -
    (fun i => negacyclicMul (fun t => (c t : ZMod q)) (com₀.t₁ i))
  v := bdlopMaskedEval key com₁ c resp.z₁ * bdlopMaskedEval key com₂ c resp.z₂ -
    Negacyclic.castPoly (Negacyclic.ofCoeffs c) * bdlopMaskedEval key com₃ c resp.z₃ -
    bdlopMaskedEval key com₀ c resp.z₀

/-- Any response tuple within `B_z` makes `bdlopMulSim` satisfy `BDLOPMulVerify`. -/
theorem bdlopMulVerify_bdlopMulSim {B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ com₀ : BDLOPCommitment d q n_b 1)
    (c : Fin d → ℤ) (resp : BDLOPMulResponse d k)
    (hz₁ : ∀ j i, |resp.z₁ j i| ≤ B_z) (hz₂ : ∀ j i, |resp.z₂ j i| ≤ B_z)
    (hz₃ : ∀ j i, |resp.z₃ j i| ≤ B_z) (hz₀ : ∀ j i, |resp.z₀ j i| ≤ B_z) :
    BDLOPMulVerify key com₁ com₂ com₃ B_z
      (bdlopMulSim key com₁ com₂ com₃ com₀ c resp) c resp where
  opening₁ := ⟨hz₁, (sub_add_cancel _ _).symm⟩
  opening₂ := ⟨hz₂, (sub_add_cancel _ _).symm⟩
  opening₃ := ⟨hz₃, (sub_add_cancel _ _).symm⟩
  opening₀ := ⟨hz₀, (sub_add_cancel _ _).symm⟩
  relation_eq := rfl

/-- **Completeness of the BDLOP Multiplicative-Relation Check**: for honest commitments to
`m₁, m₂, m₃` with `m₃ = m₁ * m₂`, `bdlopMulCommit` and `bdlopMulRespond` satisfy `BDLOPMulVerify`
whenever the responses satisfy `‖zᵢ‖_∞ ≤ B_z`. -/
theorem bdlop_mulProof_complete {B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ r₀ y₁ y₂ y₃ y₀ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hmul : m₃ = m₁ * m₂)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z)
    (hz₀ : ∀ j i, |bdlopOpeningRespond y₀ r₀ c j i| ≤ B_z) :
    BDLOPMulVerify key
      (bdlopCommit key (fun j i => (r₁ j i : ZMod q)) (fun _ => m₁.coeffs))
      (bdlopCommit key (fun j i => (r₂ j i : ZMod q)) (fun _ => m₂.coeffs))
      (bdlopCommit key (fun j i => (r₃ j i : ZMod q)) (fun _ => m₃.coeffs))
      B_z (bdlopMulCommit key m₁ m₂ y₁ y₂ y₃ y₀ r₀) c
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c) where
  opening₁ := ⟨hz₁, moduleSISMap_bdlopOpeningRespond key.A₁ y₁ r₁ c⟩
  opening₂ := ⟨hz₂, moduleSISMap_bdlopOpeningRespond key.A₁ y₂ r₂ c⟩
  opening₃ := ⟨hz₃, moduleSISMap_bdlopOpeningRespond key.A₁ y₃ r₃ c⟩
  opening₀ := ⟨hz₀, moduleSISMap_bdlopOpeningRespond key.A₁ y₀ r₀ c⟩
  relation_eq := by
    simp only [bdlopMulRespond, bdlopMulCommit, bdlopMaskedEval_honest, hmul]
    ring

private theorem bdlop_mulProof_extractOpenings {B_c B_z : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (msg : BDLOPMulCommit d q n_b) {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPMulResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (BDLOP.castPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂) :
    IsBDLOPRelaxedOpening key com₁
      (bdlopExtractedOpening key com₁ hunit resp₁.z₁ resp₂.z₁) (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₂
      (bdlopExtractedOpening key com₂ hunit resp₁.z₂ resp₂.z₂) (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₃
      (bdlopExtractedOpening key com₃ hunit resp₁.z₃ resp₂.z₃) (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key msg.com₀
      (bdlopExtractedOpening key msg.com₀ hunit resp₁.z₀ resp₂.z₀) (2 * B_c) (2 * B_z) :=
  ⟨bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit h₁.opening₁ h₂.opening₁,
   bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit h₁.opening₂ h₂.opening₂,
   bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit h₁.opening₃ h₂.opening₃,
   bdlop_hiddenOpeningProof_specialSound key msg.com₀ msg.w₀ hc₁ hc₂ hunit h₁.opening₀ h₂.opening₀⟩

private theorem bdlopMaskedEval_affine (key : BDLOPKey d q n_b 1 k)
    (com : BDLOPCommitment d q n_b 1)
    {c₁ c : Fin d → ℤ} {z₁ z : Fin k → Fin d → ℤ} {m : Fin 1 → Fin d → ZMod q}
    (hunit : IsUnit (BDLOP.castPoly (q := q) (c₁ - c)))
    (hm : m = extractRelaxedMsg key com hunit (z₁ - z)) :
    bdlopMaskedEval key com c z =
      BDLOP.castPoly (q := q) c * bdlopMsgPoly m -
        (BDLOP.castPoly (q := q) c₁ * bdlopMsgPoly m - bdlopMaskedEval key com c₁ z₁) := by
  have hd := bdlopMaskedEval_sub_eq_mul_extracted key com (z₁ := z₁) (z₂ := z) hunit
  rw [← hm] at hd
  linear_combination -hd

private theorem bdlop_mulProof_rel_eq {B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPMulResponse d k}
    (hu₁₂ : IsUnit (BDLOP.castPoly (q := q) (c₁ - c₂)))
    (hu₁₃ : IsUnit (BDLOP.castPoly (q := q) (c₁ - c₃)))
    (hu₂₃ : IsUnit (BDLOP.castPoly (q := q) (c₂ - c₃)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃)
    (hm₁ : extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁) =
      extractRelaxedMsg key com₁ hu₁₃ (resp₁.z₁ - resp₃.z₁))
    (hm₂ : extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂) =
      extractRelaxedMsg key com₂ hu₁₃ (resp₁.z₂ - resp₃.z₂))
    (hm₃ : extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃) =
      extractRelaxedMsg key com₃ hu₁₃ (resp₁.z₃ - resp₃.z₃))
    (hm₀ : extractRelaxedMsg key msg.com₀ hu₁₂ (resp₁.z₀ - resp₂.z₀) =
      extractRelaxedMsg key msg.com₀ hu₁₃ (resp₁.z₀ - resp₃.z₀)) :
    bdlopMsgPoly (extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)) =
      bdlopMsgPoly (extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)) *
        bdlopMsgPoly (extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)) := by
  let m₁ := extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)
  let m₂ := extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)
  let m₃ := extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)
  let m₀ := extractRelaxedMsg key msg.com₀ hu₁₂ (resp₁.z₀ - resp₂.z₀)
  let u₁ := BDLOP.castPoly (q := q) c₁ * bdlopMsgPoly m₁ - bdlopMaskedEval key com₁ c₁ resp₁.z₁
  let u₂ := BDLOP.castPoly (q := q) c₁ * bdlopMsgPoly m₂ - bdlopMaskedEval key com₂ c₁ resp₁.z₂
  let u₃ := BDLOP.castPoly (q := q) c₁ * bdlopMsgPoly m₃ - bdlopMaskedEval key com₃ c₁ resp₁.z₃
  let u₀ := BDLOP.castPoly (q := q) c₁ * bdlopMsgPoly m₀ - bdlopMaskedEval key msg.com₀ c₁ resp₁.z₀
  -- Express each masked evaluation at `c₂` and `c₃` as an affine function of the challenge.
  have he12 := bdlopMaskedEval_affine key com₁ hu₁₂ (rfl : m₁ = _)
  have he22 := bdlopMaskedEval_affine key com₂ hu₁₂ (rfl : m₂ = _)
  have he32 := bdlopMaskedEval_affine key com₃ hu₁₂ (rfl : m₃ = _)
  have he02 := bdlopMaskedEval_affine key msg.com₀ hu₁₂ (rfl : m₀ = _)
  have he13 := bdlopMaskedEval_affine key com₁ hu₁₃ hm₁
  have he23 := bdlopMaskedEval_affine key com₂ hu₁₃ hm₂
  have he33 := bdlopMaskedEval_affine key com₃ hu₁₃ hm₃
  have he03 := bdlopMaskedEval_affine key msg.com₀ hu₁₃ hm₀
  -- Apply the 3-point quadratic vanishing lemma to the verifier equations at `c₁`, `c₂`, and `c₃`.
  have hq : bdlopMsgPoly m₁ * bdlopMsgPoly m₂ - bdlopMsgPoly m₃ = 0 := by
    refine (Cslib.quad_zero_of_three_unit_diff
      (a₀ := u₁ * u₂ + u₀ - msg.v)
      (a₁ := u₃ - bdlopMsgPoly m₁ * u₂ - bdlopMsgPoly m₂ * u₁ - bdlopMsgPoly m₀)
      (a₂ := bdlopMsgPoly m₁ * bdlopMsgPoly m₂ - bdlopMsgPoly m₃)
      (x₀ := BDLOP.castPoly (q := q) c₃) (x₁ := BDLOP.castPoly (q := q) c₂)
      (x₂ := BDLOP.castPoly (q := q) c₁)
      (by rwa [← castPoly_sub]) (by rwa [← castPoly_sub]) (by rwa [← castPoly_sub]) ?_ ?_ ?_).2.2
    · have hv := h₃.relation_eq
      rw [he13, he23, he33, he03] at hv
      linear_combination hv
    · have hv := h₂.relation_eq
      rw [he12, he22, he32, he02] at hv
      linear_combination hv
    · dsimp only [u₁, u₂, u₃, u₀]
      linear_combination h₁.relation_eq
  exact (sub_eq_zero.mp hq).symm

/-- Computable `ModuleSIS` kernel-vector extractor for three-transcript BDLOP multiplicative
relation checks: returns the first nonzero cross-difference
`(c₁ - c₃) · (resp₁.zₜ - resp₂.zₜ) - (c₁ - c₂) · (resp₁.zₜ - resp₃.zₜ)` across
`t ∈ {1, 2, 3, 0}`, or `0` if all four vanish. -/
@[expose] def bdlopMulExtractSIS (c₁ c₂ c₃ : Fin d → ℤ)
    (resp₁ resp₂ resp₃ : BDLOPMulResponse d k) : Fin k → Fin d → ℤ :=
  let cand (u₁ u₂ u₃ : Fin k → Fin d → ℤ) : Fin k → Fin d → ℤ :=
    fun j => negacyclicMul (c₁ - c₃) (u₁ j - u₂ j) - negacyclicMul (c₁ - c₂) (u₁ j - u₃ j)
  let v₁ := cand resp₁.z₁ resp₂.z₁ resp₃.z₁
  let v₂ := cand resp₁.z₂ resp₂.z₂ resp₃.z₂
  let v₃ := cand resp₁.z₃ resp₂.z₃ resp₃.z₃
  let v₀ := cand resp₁.z₀ resp₂.z₀ resp₃.z₀
  if v₁ ≠ 0 then v₁ else if v₂ ≠ 0 then v₂ else if v₃ ≠ 0 then v₃ else v₀

private theorem bdlopOpeningRespond_cross_eq_zero
    (y r : Fin k → Fin d → ℤ) (c₁ c₂ c₃ : Fin d → ℤ) :
    (fun j =>
      negacyclicMul (c₁ - c₃) (bdlopOpeningRespond y r c₁ j - bdlopOpeningRespond y r c₂ j) -
        negacyclicMul (c₁ - c₂) (bdlopOpeningRespond y r c₁ j - bdlopOpeningRespond y r c₃ j)) =
      0 := by
  funext j
  have hsub (a b : Fin d → ℤ) :
      bdlopOpeningRespond y r a j - bdlopOpeningRespond y r b j =
        negacyclicMul (a - b) (r j) := by
    simp only [bdlopOpeningRespond, add_sub_add_left_eq_sub, sub_negacyclicMul]
  rw [hsub c₁ c₂, hsub c₁ c₃, ← negacyclicMul_assoc, ← negacyclicMul_assoc,
    negacyclicMul_comm (c₁ - c₃), sub_self]
  rfl

/-- On honest transcripts produced by `bdlopMulRespond`, every cross-difference vanishes, so
`bdlopMulExtractSIS` returns `0`. -/
theorem bdlopMulExtractSIS_bdlopMulRespond
    (y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ : Fin k → Fin d → ℤ) (c₁ c₂ c₃ : Fin d → ℤ) :
    bdlopMulExtractSIS c₁ c₂ c₃
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₁)
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₂)
      (bdlopMulRespond y₁ y₂ y₃ y₀ r₁ r₂ r₃ r₀ c₃) = 0 := by
  simp only [bdlopMulExtractSIS, bdlopMulRespond, bdlopOpeningRespond_cross_eq_zero,
    ne_eq, not_true_eq_false, ↓reduceIte]

private theorem bdlop_extractedOpening_cross_dichotomy {B_c B_z : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com : BDLOPCommitment d q n_b 1)
    {c₁ c₂ c₃ : Fin d → ℤ} {u₁ u₂ u₃ : Fin k → Fin d → ℤ}
    {hu₁₂ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂)))}
    {hu₁₃ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₃)))}
    (ho₂ : IsBDLOPRelaxedOpening key com
      (bdlopExtractedOpening key com hu₁₂ u₁ u₂) (2 * B_c) (2 * B_z))
    (ho₃ : IsBDLOPRelaxedOpening key com
      (bdlopExtractedOpening key com hu₁₃ u₁ u₃) (2 * B_c) (2 * B_z)) :
    let v : Fin k → Fin d → ℤ :=
      fun j => negacyclicMul (c₁ - c₃) (u₁ j - u₂ j) - negacyclicMul (c₁ - c₂) (u₁ j - u₃ j)
    (v ≠ 0 ∧ ModuleSIS.IsSolution key.A₁ (8 * d * B_c * B_z) v) ∨
      (v = 0 ∧
        extractRelaxedMsg key com hu₁₂ (u₁ - u₂) = extractRelaxedMsg key com hu₁₃ (u₁ - u₃)) := by
  intro v
  by_cases hv : v = 0
  · refine Or.inr ⟨hv, Classical.byContradiction fun hm => ?_⟩
    exact (bdlop_binding_of_moduleSIS key com ho₂ ho₃ hm).1
      (by simpa only [bdlopExtractedOpening, Pi.sub_apply] using hv)
  · refine Or.inl ⟨hv, hv, fun j i => ?_, ?_⟩
    · have h1 := abs_negacyclicMul_le ho₃.fBar_bound (ho₂.r_bound j) i
      have h2 := abs_negacyclicMul_le ho₂.fBar_bound (ho₃.r_bound j) i
      have h3 := abs_sub (negacyclicMul (c₁ - c₃) (u₁ j - u₂ j) i)
        (negacyclicMul (c₁ - c₂) (u₁ j - u₃ j) i)
      dsimp only [v, bdlopExtractedOpening, Pi.sub_apply] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      have h8 : (d : ℤ) * (2 * B_c) * (2 * B_z) + d * (2 * B_c) * (2 * B_z) =
          8 * d * B_c * B_z := by ring
      linarith
    · have hb₂ : moduleSISMap key.A₁ (BDLOP.castPolyVec (u₁ - u₂)) =
          fun i => negacyclicMul (fun t => ((c₁ - c₂) t : ZMod q)) (com.t₁ i) := ho₂.binding_eq
      have hb₃ : moduleSISMap key.A₁ (BDLOP.castPolyVec (u₁ - u₃)) =
          fun i => negacyclicMul (fun t => ((c₁ - c₃) t : ZMod q)) (com.t₁ i) := ho₃.binding_eq
      change moduleSISMap key.A₁
        (BDLOP.castPolyVec (BDLOP.polyScale (c₁ - c₃) (u₁ - u₂) -
          BDLOP.polyScale (c₁ - c₂) (u₁ - u₃))) = 0
      rw [BDLOP.castPolyVec_sub, BDLOP.castPolyVec_polyScale, BDLOP.castPolyVec_polyScale,
        moduleSISMap_sub, BDLOP.moduleSISMap_polyScale, BDLOP.moduleSISMap_polyScale, hb₂, hb₃]
      funext i
      change negacyclicMul (fun t => ((c₁ - c₃) t : ZMod q))
          (negacyclicMul (fun t => ((c₁ - c₂) t : ZMod q)) (com.t₁ i)) -
        negacyclicMul (fun t => ((c₁ - c₂) t : ZMod q))
          (negacyclicMul (fun t => ((c₁ - c₃) t : ZMod q)) (com.t₁ i)) = 0
      rw [← negacyclicMul_assoc, ← negacyclicMul_assoc,
        negacyclicMul_comm (fun t => ((c₁ - c₃) t : ZMod q)), sub_self]

/-- **3-Challenge Relaxed Soundness of the Auxiliary-Commitment Multiplicative Check**: from three
accepting transcripts at `c₁, c₂, c₃` with pairwise invertible differences, EITHER the extracted
openings for `(com₁, com₂, com₃)` satisfy `m₃ = m₁ * m₂`, OR the explicit computable vector
`bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃` is a short `ModuleSIS` solution for `key.A₁` of
norm at most `8 * d * B_c * B_z`. -/
theorem bdlop_mulProof_relaxedSound {B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPMulResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c) (hc₃ : ∀ i, |c₃ i| ≤ B_c)
    (hu₁₂ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₂))))
    (hu₁₃ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₁ - c₃))))
    (hu₂₃ : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs (c₂ - c₃))))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃) :
    BDLOPTripleRelaxedExtraction key com₁ com₂ com₃
      (bdlopExtractedOpening key com₁ hu₁₂ resp₁.z₁ resp₂.z₁)
      (bdlopExtractedOpening key com₂ hu₁₂ resp₁.z₂ resp₂.z₂)
      (bdlopExtractedOpening key com₃ hu₁₂ resp₁.z₃ resp₂.z₃)
      (2 * B_c) (2 * B_z)
      (fun m₁ m₂ m₃ => m₃ = m₁ * m₂) ∨
    ModuleSIS.IsSolution key.A₁ (8 * d * B_c * B_z)
      (bdlopMulExtractSIS c₁ c₂ c₃ resp₁ resp₂ resp₃) := by
  obtain ⟨h1₂, h2₂, h3₂, h0₂⟩ :=
    bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₂ hu₁₂ h₁ h₂
  obtain ⟨h1₃, h2₃, h3₃, h0₃⟩ :=
    bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₃ hu₁₃ h₁ h₃
  unfold bdlopMulExtractSIS
  dsimp only
  rcases bdlop_extractedOpening_cross_dichotomy key com₁ h1₂ h1₃ with ⟨hv₁, hs₁⟩ | ⟨hv₁, hm₁⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv₁)]
    exact Or.inr hs₁
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hv₁))]
  rcases bdlop_extractedOpening_cross_dichotomy key com₂ h2₂ h2₃ with ⟨hv₂, hs₂⟩ | ⟨hv₂, hm₂⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv₂)]
    exact Or.inr hs₂
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hv₂))]
  rcases bdlop_extractedOpening_cross_dichotomy key com₃ h3₂ h3₃ with ⟨hv₃, hs₃⟩ | ⟨hv₃, hm₃⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv₃)]
    exact Or.inr hs₃
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hv₃))]
  rcases bdlop_extractedOpening_cross_dichotomy key msg.com₀ h0₂ h0₃ with ⟨_, hs₀⟩ | ⟨_, hm₀⟩
  · exact Or.inr hs₀
  exact Or.inl
    { opening₁ := h1₂
      opening₂ := h2₂
      opening₃ := h3₂
      relation := bdlop_mulProof_rel_eq key com₁ com₂ com₃ msg hu₁₂ hu₁₃ hu₂₃
        h₁ h₂ h₃ hm₁ hm₂ hm₃ hm₀ }

end RankOneRelations

end Cslib.Crypto
