/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.VOLE.PRGLeafEquivocation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Finite eight-leaf games separating exact identification from relation soundness -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEPRGLeafEquivocation

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open scoped ENNReal NNReal

private abbrev I := Fin (2 ^ 3)
private abbrev W := BitString 2
private abbrev Msg := Fin 3 → Bool
private abbrev R := FSQuery 3 2 2 Bool Bool Msg
private abbrev Proof := VOLEITHProof 3 2 2 Bool Bool Msg
private abbrev Trace := VOLEITHTraceState 3 2 2 2 Bool Bool Bool Msg Unit

private def tag (b : Bool) : W := fun j => decide (j = 1) && b

/-- The many-to-one branch merges exactly the two keys at index 0 and IV `true`.
All other locations and the disabled mode preserve the key in the second digest bit. -/
private def leaf (enabled : Bool) (k iv : Bool) (i : I) : LeafOutput 2 2 :=
  ⟨tag k, tag (if enabled && iv && decide (i = 0) then false else k)⟩

private def keys (b : Bool) (i : I) := decide (i = 0) && b
private def rel (stmt : Bool) (w : W) := decide (w 0 = stmt)
private def pre (cols : Fin 3 → W) (_ _ : W) : Msg := fun j => cols j 0

/-- The verifier checks a linear VOLE MAC for the first witness bit on all three columns. -/
private def check (stmt : Bool) (cols : Fin 3 → W) (corr : W) (m : Msg) (z : I) :=
  decide (∀ j, xor (cols j 0) ((BitString.equivFin 3).symm z j && corr 0) =
    xor (m j) ((BitString.equivFin 3).symm z j && stmt))

private def proofAt (b : Bool) (hidden : I) : Proof :=
  prgLeafProofOfDelta id (leaf true) id id pre false true (keys b) (tag b) hidden

-- Same statement has two different valid witnesses; the third displayed witness is not valid.
example : tag false ≠ tag true ∧ rel false (tag false) ∧ rel false (tag true) ∧
    rel false (fun _ => true) = false := by decide

-- Whole proof, including dCorr, pre-message and all disclosed keys: equal at 0, unequal at 1.
private theorem same_proof : proofAt false 0 = proofAt true 0 := by
  apply prgLeafProofOfDelta_eq_of <;> decide

example : proofAt false 1 ≠ proofAt true 1 := fun he =>
  Bool.noConfusion (congrArg (fun (p : Proof) => p.openKeys 0) he)

-- For either chosen witness the fixed-index experiment opens seven actual leaves and accepts.
example (b : Bool) :
    prgVerifyAt id (leaf true) id check ((proofAt b 0).fsQuery false) 0 (proofAt b 0).openKeys := by
  cases b <;> decide

private noncomputable def fixedView (b : Bool) : PMF (Trace × Proof) :=
  prgProverView (leaf true) id id (fun _ : Unit => (0 : I)) pre false true false (keys b) (tag b)

-- An extractor receives the full FS cache; the hidden index is fixed, not uniform.
example (ext : Trace → Bool → Proof → Option W) :
    exactOpeningGame false tag fixedView ext true ≤ (2 : ℝ≥0∞)⁻¹ ∧
      (2 : ℝ≥0∞)⁻¹ ≤ exactOpeningGame false tag fixedView ext false :=
  prgExactOpening_half_bounds (leaf true) id id (fun _ : Unit => 0) pre false true false
    keys tag (by decide) (fun _ => same_proof) ext

-- One constant extractor always returns a relation witness at this fixed statement.
example : rel false (tag false) = true := by decide

private noncomputable def randomView (b : Bool) :=
  prgProverView (leaf true) id id (id : I → I) pre false true false (keys b) (tag b)

-- In the *other* experiment, the hidden index is uniform on eight positions. Reading the
-- disclosed key at position 0 fails exactly when the true branch was chosen and 0 was hidden.
example : exactOpeningGame false tag randomView (fun _ _ p => some (tag (p.openKeys 0))) false =
    (2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ := by
  have hbit (b : Bool) (z : I) :
      decide (some (tag ((proofAt b z).openKeys 0)) = some (tag b)) = !(b && decide (z = 0)) := by
    cases b <;> fin_cases z <;> decide
  simp only [exactOpeningGame, randomView, prgProverView_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map]
  change ((PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype I).bind fun z =>
    PMF.pure (decide (some (tag ((proofAt b z).openKeys 0)) = some (tag b)))) false = _
  simp_rw [hbit]
  rw [PMF.bind_apply, tsum_bool]
  simp [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, I]

private def request (iv : Bool) : R := ⟨true, iv, fun _ => tag false, 0, fun _ => false⟩
private def noKey : W := fun j => decide (j = 0)
private def missing : R :=
  { request false with
    stmt := false
    coms := fun i => if i = 0 then noKey else tag false }

-- No preimage exists; hiding the fabricated digest can still pass the verifier. Opening it rejects.
example : prgPreimage (fun k iv i => (leaf false k iv i).com) false (0 : I) noKey = none ∧
    prgVerifyAt id (leaf false) id check missing 0 (fun _ => false) = true ∧
    prgVerifyAt id (leaf false) id check missing 1 (fun _ => false) = false := by
  refine ⟨(prgPreimage_none_iff ..).mpr ?_, by decide⟩
  intro k
  cases k <;> decide

-- Under a recorded FS challenge, `prgLeafVerify` matches `prgVerifyAt` (accepting when the
-- fabricated index 0 is hidden, rejecting when opened) and leaves both oracle logs unchanged.
example (tr : LeafTrace 3 2 2 Bool Bool) :
    ProbOracleComp.runWith voleithMemoize
        (prgLeafVerify id (leaf false) id check missing.stmt
          (prgResponseProof missing (fun _ => false))) (tr, [(missing, (0 : I))]) =
      PMF.pure (true, tr, [(missing, (0 : I))]) ∧
    ProbOracleComp.runWith voleithMemoize
        (prgLeafVerify id (leaf false) id check missing.stmt
          (prgResponseProof missing (fun _ => false))) (tr, [(missing, (1 : I))]) =
      PMF.pure (false, tr, [(missing, (1 : I))]) := by
  constructor
  · rw [prgLeafVerify_at_recorded_challenge]
    have h0 : prgVerifyAt id (leaf false) id check missing 0 (fun _ => false) = true := by decide
    rw [h0]
  · rw [prgLeafVerify_at_recorded_challenge]
    have h1 : prgVerifyAt id (leaf false) id check missing 1 (fun _ => false) = false := by decide
    rw [h1]

-- Checking ambiguity only at the hidden index 1 would miss the two accepted openings at index 0.
example : ¬prgAmbiguous (fun k iv i => (leaf true k iv i).com) true (1 : I) (tag false) ∧
    (prgLeafOpenRows id (leaf true) true (keys false) (request true).coms 1).isSome ∧
    (prgLeafOpenRows id (leaf true) true (keys true) (request true).coms 1).isSome ∧
    prgLeafOpenRows id (leaf true) true (keys false) (request true).coms 1 ≠
      prgLeafOpenRows id (leaf true) true (keys true) (request true).coms 1 := by
  unfold prgAmbiguous
  decide

/-- As in the sibling RO regression, an invalid first bit pins down each challenge bit. -/
private theorem check_sound : VOLEITHSoundnessError id id rel check ((1 : ℝ≥0) / 8) := by
  intro stmt rows corr m hbad
  let v := FAEST.convertExpandedRows 3 rows
  let z₀ := BitString.equivFin 3 fun j => xor (m j) (v.columns j 0)
  have hs : {z : I | check stmt (FAEST.convertExpandedRows 3
      (FAEST.verifierRows rows z)).columns corr m z = true} ⊆ {z₀} := by
    intro z hz
    apply (BitString.equivFin 3).symm.injective
    funext j
    simp only [z₀, Equiv.symm_apply_apply]
    have h := (of_decide_eq_true (show decide _ = true from hz)) j
    have e := congrFun (FAEST.convertExpandedRows_correlation rows z j) 0
    change (FAEST.convertExpandedRows 3 (FAEST.verifierRows rows z)).columns j 0 =
      xor (v.columns j 0) ((BitString.equivFin 3).symm z j && v.u 0) at e
    rw [e] at h
    have hneq : xor (corr 0) (v.u 0) ≠ stmt := of_decide_eq_false hbad
    generalize m j = a at *
    generalize v.columns j 0 = p at *
    generalize (BitString.equivFin 3).symm z j = b at *
    generalize corr 0 = c at *
    generalize v.u 0 = u at *
    cases a <;> cases p <;> cases b <;> cases c <;> cases u <;> cases stmt <;> simp_all
  exact (MeasureTheory.OuterMeasure.mono _ hs).trans_eq (by simp [I, PMF.uniformOfFintype_apply])

private def dg (mode : Bool) (k iv : Bool) (j : I) := (leaf mode k iv j).com
private noncomputable def law := (PMF.uniformOfFintype Bool).map (prgTargetsOfFS ∘ request)

private theorem ambiguous_iff (mode iv : Bool) :
    prgBatchAmbiguous (dg mode) (prgTargetsOfFS (request iv)) ↔ (mode && iv) = true := by
  unfold prgBatchAmbiguous prgAmbiguous
  cases mode <;> cases iv <;> decide

private theorem mixed_adv : almostInjectiveBadProb (dg true) law = (2 : ℝ≥0∞)⁻¹ := by
  rw [almostInjectiveBadProb, law, PMF.toOuterMeasure_map_apply]
  have h : (prgTargetsOfFS ∘ request) ⁻¹' {o | prgBatchAmbiguous (dg true) o} = {true} := by
    ext iv
    simpa using ambiguous_iff true iv
  rw [h]
  simp [PMF.uniformOfFintype_apply]

private theorem injective_adv : almostInjectiveBadProb (dg false) law = 0 := by
  rw [almostInjectiveBadProb, law, PMF.toOuterMeasure_map_apply]
  have h : (prgTargetsOfFS ∘ request) ⁻¹' {o | prgBatchAmbiguous (dg false) o} = ∅ := by
    ext iv
    simpa using ambiguous_iff false iv
  rw [h]
  simp

-- Even challenge-dependent randomized openings obey the proved 1/8 and 1/2 + 1/8 bounds.
example (respond : Bool → I → PMF (I → Bool)) :
    (prgUnboundedFailureGame (leaf false) id id check id rel (PMF.uniformOfFintype Bool)
      request respond).toOuterMeasure {true} ≤ (8 : ℝ≥0∞)⁻¹ := by
  have h := prgUnboundedFailure_le (leaf false) id id check id rel check_sound
    (PMF.uniformOfFintype Bool) request respond
  change _ ≤ almostInjectiveBadProb (dg false) law + _ at h
  simpa [injective_adv] using h

example (respond : Bool → I → PMF (I → Bool)) :
    (prgUnboundedFailureGame (leaf true) id id check id rel (PMF.uniformOfFintype Bool)
      request respond).toOuterMeasure {true} ≤ (2 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ := by
  have h := prgUnboundedFailure_le (leaf true) id id check id rel check_sound
    (PMF.uniformOfFintype Bool) request respond
  change _ ≤ almostInjectiveBadProb (dg true) law + _ at h
  simpa [mixed_adv] using h

private theorem injective_dg (iv : Bool) (i : I) : Function.Injective (fun k => dg false k iv i) :=
  fun _ _ h => by simpa [dg, leaf, tag] using congrFun h (1 : Fin 2)

private theorem clean_rows (iv : Bool) : prgCanonicalRows (leaf false) id (request iv) =
    fun _ => tag false := by
  funext i
  have h : prgPreimage (dg false) iv i (tag false) = some false :=
    prgPreimage_eq_of_open _ (k := false) rfl fun ⟨k, k', hne, hk, hk'⟩ =>
      hne (injective_dg iv i (hk.trans hk'.symm))
  change (prgPreimage (dg false) iv i (tag false)).elim 0 _ = _
  rw [h]
  rfl

-- The injective bound is attained: wrong corrected bit, zero pre-message, only challenge 0 accepts.
example : (prgUnboundedFailureGame (leaf false) id id check id rel (PMF.uniformOfFintype Bool)
    request (fun _ _ => PMF.pure (fun _ => false))).toOuterMeasure {true} = (8 : ℝ≥0∞)⁻¹ := by
  have hb (iv : Bool) : rel (request iv).stmt
      (prgUnboundedWitness (leaf false) id id (request iv)) = false := by
    rw [prgUnboundedWitness, clean_rows]
    cases iv <;> decide
  have hv (iv : Bool) (z : I) : prgVerifyAt id (leaf false) id check (request iv) z
      (fun _ => false) = decide (z = 0) := by cases iv <;> fin_cases z <;> decide
  simp only [prgUnboundedFailureGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, hb, Bool.not_false, Bool.and_true, hv, PMF.bind_const]
  change ((PMF.uniformOfFintype I).map (fun z => decide (z = 0))).toOuterMeasure {true} = _
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun z : I => decide (z = 0)) ⁻¹' {true} = {0} := by ext; simp
  rw [hset]
  simp [I, PMF.uniformOfFintype_apply]

end CslibFrontierTests.Crypto.VOLEPRGLeafEquivocation
