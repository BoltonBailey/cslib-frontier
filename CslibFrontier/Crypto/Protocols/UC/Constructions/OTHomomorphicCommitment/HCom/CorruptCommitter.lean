/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UpdateSimp

/-!
# Statistical Simulation of `hComProtocol0` for Corrupted Committer (`C = {0}`)

This module proves that when committer `0` is corrupted and verifier `1` is honest
(`0 ∈ C ∧ 1 ∉ C`), the real execution `hComProtocol0 cap` with `dummyAdversary` is within
statistical distance `((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ` of the ideal execution
`fHCom 0 cap` with `hComSim0 cap`, via a single budgeted kernel coupling over the lazily revealed
verifier choice vector `Δ ∈ affSet sS.deltaKnown sS.deltaVals`.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.closeTo_exec_corruptCommitter`:
  `CloseTo (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval`
  `(exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval (((κ + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ κ)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### Invariant, soundness budget, and lazy `Δ`-coupling kernel -/

/-- Witness that `κ` challenge vectors `es` separate `κ` pairwise-disjoint OT session pairs
`(a r, b r)` on their full `(c + κ)`-bit difference strings (Case B of the setup check). -/
private def SeparatedEs (c κ : ℕ) (sub : ℕ → FixedLenOTState) (es : List (List Bool)) : Prop :=
  ∃ a b : Fin κ → Fin (4 * κ),
    Function.Injective (fun p : Fin κ × Bool => if p.2 then b p.1 else a p.1) ∧
    ∀ r : Fin κ, ∃ t : Fin κ,
      checkVal c t.val (es.getD t.val []) (simFullDiff c sub (a r)) ≠
        checkVal c t.val (es.getD t.val []) (simFullDiff c sub (b r))

/-- Invariant relating the simulator state `sS` and ideal state `sF` when `0 ∈ C ∧ 1 ∉ C`. -/
private structure InvCC (c κ : ℕ) (sS : HComSimState c κ) (sF : HComState) : Prop where
  cap_eq : sF.cap = c
  msgLen_eq : ∀ sid, (sS.sub sid).msgLen = c + κ
  sub_not_both : ∀ j : Fin (4 * κ),
    ¬((sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = true)
  sub_rc : ∀ j : Fin (4 * κ),
    (sS.sub j.val).ot.receiverChoice = if sS.verifierSetup then some false else none
  sub_del_imp : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true →
    sS.verifierSetup = true ∧ (sS.sub j.val).ot.senderMsgs.isSome = true
  aborted_eq : sF.aborted = sS.aborted
  chal_imp : ∀ es, sS.chalEs = some es →
    sS.verifierSetup = true ∧
    (∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false ∧
      (sS.sub j.val).ot.senderMsgs.isSome = true) ∧
    es.length = κ ∧
    sS.extractedU = strictMajorityVec (simMainDiffs (c := c) (κ := κ) sS.sub)
  chal_sep : ∀ es, sS.chalEs = some es → sS.aborted = false → sS.extractedU = none →
    SeparatedEs c κ sS.sub es
  no_chal : sS.chalEs = none →
    sS.setupPassed = false ∧ sS.deltaKnown = ∅ ∧ sS.extractedU = none
  pre_verify_dk : sS.aborted = false → sS.setupPassed = false → sS.deltaKnown = ∅
  not_setupPassed : sS.setupPassed = false →
    (∀ id, sS.recvD id = none ∧ sF.bits id = none ∧ sF.comDelivered id = false) ∧
    (∀ ids, sS.recvOpen ids = none ∧ sF.opened ids = none ∧ sF.openDelivered ids = false)
  setupPassed_imp : sS.setupPassed = true →
    sS.chalEs.isSome = true ∧
    ∃ uStar, sS.extractedU = some uStar ∧
      ∀ j : Fin (4 * κ), j ∉ sS.deltaKnown → simMainDiffs (c := c) (κ := κ) sS.sub j = uStar
  recvD_iff : ∀ id, (sS.recvD id).isSome ↔ sF.comDelivered id = true
  recvD_bits : ∀ id d, sS.recvD id = some d →
    ∃ hid : id < c, sF.bits id = some (d ^^ (sS.extractedU.getD 0) ⟨id, hid⟩)
  not_recvD_bits : ∀ id, sS.recvD id = none → sF.bits id = none
  recvOpen_iff : ∀ ids y, sS.recvOpen ids = some y ↔
    sF.openDelivered ids = true ∧ sF.opened ids = some y
  not_recvOpen_del : ∀ ids, sS.recvOpen ids = none → sF.openDelivered ids = false

/-- Remaining soundness budget for state `(sS, sF)` in the corrupt-committer coupling. -/
private noncomputable def budgetCC {c κ : ℕ} (st : HComSimState c κ × HComState) : ℝ≥0∞ :=
  let sS := st.1
  if sS.aborted then 0
  else if sS.chalEs.isNone then ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ
  else if !sS.setupPassed then
    match sS.extractedU with
    | some uStar =>
      (2 : ℝ≥0∞)⁻¹ ^ (Finset.univ.filter fun j : Fin (4 * κ) =>
        simMainDiffs (c := c) (κ := κ) sS.sub j = uStar).card
    | none => (2 : ℝ≥0∞)⁻¹ ^ κ
  else (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - sS.deltaKnown.card)

/-- Real hybrid and subroutine state reconstructed from `(sS, Δ)` when `0 ∈ C ∧ 1 ∉ C`. -/
private def realStateCC {c κ : ℕ} (sS : HComSimState c κ) (Δ : BitString (4 * κ)) :
    HComHybridState × (ℕ → FixedLenOTState) :=
  let qs : List (List Bool) := List.ofFn fun j : Fin (4 * κ) => simSelectOT sS.sub j (Δ j)
  ({ sender := {}
     receiver :=
       { delta := if sS.verifierSetup then some (List.ofFn Δ) else none
         chal := sS.chalEs.map fun es => (qs, es)
         setupPassed := sS.setupPassed
         recvD := sS.recvD
         recvOpen := sS.recvOpen
         aborted := sS.aborted } },
   fun sid =>
     if h : sid < 4 * κ then
       { sS.sub sid with
         ot := { (sS.sub sid).ot with
           receiverChoice := if sS.verifierSetup then some (Δ ⟨sid, h⟩) else none } }
     else sS.sub sid)

/-- Coupling kernel for `0 ∈ C ∧ 1 ∉ C`: samples the unrevealed coordinates of `Δ` uniformly from
`affSet sS.deltaKnown sS.deltaVals`. -/
private noncomputable def kernelCC {c κ : ℕ} (st : HComSimState c κ × HComState) :
    PMF (HComHybridState × (ℕ → FixedLenOTState)) :=
  if st.1.verifierSetup then
    (PMF.uniformOfFinset (affSet st.1.deltaKnown st.1.deltaVals)
      (affSet_nonempty _ _)).map (realStateCC st.1)
  else PMF.pure (realStateCC st.1 0)

/-! ### Reusable algebraic, probability, and step-lifting helpers -/

private theorem toOuterMeasure_uniform_subset_match_le {m : ℕ} {E : Set (BitString m)}
    {S : Finset (Fin m)} {target : BitString m}
    (hsub : ∀ w ∈ E, ∀ j ∈ S, w j = target j) :
    (PMF.uniformOfFintype (BitString m)).toOuterMeasure E ≤ (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  have haff : PMF.uniformOfFintype (BitString m) =
      PMF.uniformOfFinset (affSet (∅ : Finset (Fin m)) 0) (affSet_nonempty _ _) := by
    ext w
    simp [affSet_empty, PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply]
  rw [haff, ← toOuterMeasure_affSet_match_eq (K := ∅) (Finset.disjoint_empty_left S) 0 target]
  exact (PMF.uniformOfFinset _ _).toOuterMeasure.mono fun w hw => hsub w hw

private theorem ofList_simFullDiff_eq {c κ : ℕ} {sub : ℕ → FixedLenOTState} {j : Fin (4 * κ)}
    {msgs : OTMessages (List Bool)} (h : (sub j.val).ot.senderMsgs = some msgs) :
    ofList c (simFullDiff c sub j) = simMainDiffs (c := c) (κ := κ) sub j := by
  simp only [simFullDiff, simMainDiffs, h]
  exact ofList_listXor_pair_le (Nat.le_add_right c κ) msgs.m₀ msgs.m₁

private theorem checkVal_simSelectOT {c κ : ℕ} {sub : ℕ → FixedLenOTState} {j : Fin (4 * κ)}
    {msgs : OTMessages (List Bool)} (h : (sub j.val).ot.senderMsgs = some msgs)
    (t : Fin κ) (e : List Bool) (δ : Bool) :
    checkVal c t.val e (simSelectOT sub j δ) =
      (checkVal c t.val e msgs.m₀ ^^ (δ && checkVal c t.val e (simFullDiff c sub j))) := by
  simp only [simSelectOT, simFullDiff, h, OTMessages.select]
  exact checkVal_select t.isLt e msgs.m₀ msgs.m₁ δ

private theorem xorList_simSelectOT {c κ : ℕ} {sub : ℕ → FixedLenOTState} {j : Fin (4 * κ)}
    {msgs : OTMessages (List Bool)} (h : (sub j.val).ot.senderMsgs = some msgs)
    {ids : List ℕ} (hids : ∀ id ∈ ids, id < c) (δ : Bool) :
    xorList (simSelectOT sub j δ) ids =
      (xorList msgs.m₀ ids ^^ (δ && (linVec c ids ⬝ᵥ simMainDiffs (c := c) (κ := κ) sub j))) := by
  have hidsL : ∀ id ∈ ids, id < c + κ := fun id hid =>
    Nat.lt_of_lt_of_le (hids id hid) (Nat.le_add_right c κ)
  simp only [simSelectOT, h, OTMessages.select]
  rw [xorList_select msgs.m₀ msgs.m₁ δ hidsL]
  have hdiff : simFullDiff c sub j = listXor (c + κ) [msgs.m₀, msgs.m₁] := by
    simp [simFullDiff, h]
  rw [← hdiff, ← linVec_dotProduct_ofList (simFullDiff c sub j) hids, ofList_simFullDiff_eq h]

private theorem checkSetupResp_of_sub_eq {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    (Δ₁ Δ₂ : BitString (4 * κ)) (es : List (List Bool)) (resp : SetupResp)
    (hagree : ∀ j : Fin (4 * κ),
      Δ₁ j = Δ₂ j ∨
        ∀ t : Fin κ, resp.ys.getD t.val false =
          checkVal c t.val (es.getD t.val []) (simFullDiff c sub j)) :
    checkSetupResp c κ (List.ofFn Δ₁) (List.ofFn fun j => simSelectOT sub j (Δ₁ j)) es resp =
      checkSetupResp c κ (List.ofFn Δ₂) (List.ofFn fun j => simSelectOT sub j (Δ₂ j)) es resp := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [checkSetupResp_eq_true_iff, checkSetupResp_eq_true_iff]
  refine forall₂_congr fun t j => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, List.getD_ofFn,
    checkVal_simSelectOT hm, checkVal_simSelectOT hm]
  rcases hagree j with hEq | hDiff
  · rw [hEq]
  · rw [← hDiff t]
    cases checkVal c t.val (es.getD t.val []) msgs.m₀ <;>
      cases Δ₁ j <;> cases Δ₂ j <;> cases resp.ys.getD t.val false <;> rfl

private theorem checkSetupResp_fixes_bit {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    {Δ : BitString (4 * κ)} {es : List (List Bool)} {resp : SetupResp}
    (hpass : checkSetupResp c κ (List.ofFn Δ)
      (List.ofFn fun j => simSelectOT sub j (Δ j)) es resp = true)
    {j : Fin (4 * κ)} {msgs : OTMessages (List Bool)} (hm : (sub j.val).ot.senderMsgs = some msgs)
    {t : Fin κ}
    (hne : resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j)) :
    Δ j = ((resp.tags.getD t.val []).getD j.val false ^^
      checkVal c t.val (es.getD t.val []) msgs.m₀) := by
  have h := (checkSetupResp_eq_true_iff ..).mp hpass t j
  rw [List.getD_ofFn, List.getD_ofFn, checkVal_simSelectOT hm] at h
  cases hΔ : Δ j <;> cases h1 : checkVal c t.val (es.getD t.val []) msgs.m₀ <;>
    cases h2 : checkVal c t.val (es.getD t.val []) (simFullDiff c sub j) <;>
    cases h3 : resp.ys.getD t.val false <;> simp_all

private theorem xorBits_recvD_bits_eq {c : ℕ} {recvD bits : ℕ → Option Bool} {u : BitString c}
    {ids : List ℕ} (hids : ∀ id ∈ ids, id < c)
    (hmatch : ∀ id (hid : id ∈ ids),
      ∃ d, recvD id = some d ∧ bits id = some (d ^^ u ⟨id, hids id hid⟩)) :
    xorBits bits ids = (xorBits recvD ids ^^ (linVec c ids ⬝ᵥ u)) := by
  rw [← linVec_dotProduct_eq_xorBits bits hids, ← linVec_dotProduct_eq_xorBits recvD hids,
    ← Bool.add_eq_xor, ← dotProduct_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ ids
  · obtain ⟨d, hd, hb⟩ := hmatch i.val hi
    simp [hd, hb, Bool.add_eq_xor]
  · simp [linVec_apply_of_notMem hi, Bool.mul_eq_and]

private theorem measure_verifySetup_subset_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    (es : List (List Bool)) (resp : SetupResp) (S sampleSet : Finset (Fin (4 * κ)))
    (hSsub : S ⊆ sampleSet)
    (hbad : ∀ j ∈ S, ∃ t : Fin κ,
      resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j)) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | checkSetupResp c κ
          (List.ofFn fun j => if j ∈ sampleSet then w j else false)
          (List.ofFn fun j => simSelectOT sub j (if j ∈ sampleSet then w j else false))
          es resp = true } ≤ (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  classical
  let pickT (j : Fin (4 * κ)) : Fin κ :=
    if h : ∃ t : Fin κ,
        resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j) then
      Classical.choose h
    else ⟨0, by
      by_contra h0
      have hκ : κ = 0 := by omega
      subst hκ
      exact Fin.elim0 j⟩
  let target : BitString (4 * κ) := fun j =>
    match (sub j.val).ot.senderMsgs with
    | some msgs =>
      (resp.tags.getD (pickT j).val []).getD j.val false ^^
        checkVal c (pickT j).val (es.getD (pickT j).val []) msgs.m₀
    | none => false
  refine toOuterMeasure_uniform_subset_match_le (S := S) (target := target) fun w hw j hj => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  have hex := hbad j hj
  have hne : resp.ys.getD (pickT j).val false ≠
      checkVal c (pickT j).val (es.getD (pickT j).val []) (simFullDiff c sub j) := by
    simp only [pickT, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hfix := checkSetupResp_fixes_bit hw hm hne
  simpa only [hSsub hj, ↓reduceIte, target, hm] using hfix

private theorem measure_verifySetup_caseB_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    {es : List (List Bool)} (hsep : SeparatedEs c κ sub es) (resp : SetupResp) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | checkSetupResp c κ (List.ofFn w)
          (List.ofFn fun j => simSelectOT sub j (w j)) es resp = true } ≤
      (2 : ℝ≥0∞)⁻¹ ^ κ := by
  classical
  obtain ⟨a, b, hinjAB, hpair⟩ := hsep
  let pickB (r : Fin κ) : Bool :=
    let t := Classical.choose (hpair r)
    decide (resp.ys.getD t.val false =
      checkVal c t.val (es.getD t.val []) (simFullDiff c sub (a r)))
  let pick (r : Fin κ) : Fin (4 * κ) := if pickB r then b r else a r
  have hinj : Function.Injective pick := fun r₁ r₂ h =>
    congrArg Prod.fst (hinjAB (a₁ := (r₁, pickB r₁)) (a₂ := (r₂, pickB r₂)) h)
  let S : Finset (Fin (4 * κ)) := Finset.univ.image pick
  have hcard : S.card = κ := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hbad : ∀ j ∈ S, ∃ t : Fin κ,
      resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j) := by
    intro j hj
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
    have ht : checkVal c (Classical.choose (hpair r)).val
          (es.getD (Classical.choose (hpair r)).val []) (simFullDiff c sub (a r)) ≠
        checkVal c (Classical.choose (hpair r)).val
          (es.getD (Classical.choose (hpair r)).val []) (simFullDiff c sub (b r)) :=
      Classical.choose_spec (hpair r)
    refine ⟨Classical.choose (hpair r), ?_⟩
    dsimp only [pick, pickB]
    by_cases h1 : resp.ys.getD (Classical.choose (hpair r)).val false =
        checkVal c (Classical.choose (hpair r)).val
          (es.getD (Classical.choose (hpair r)).val []) (simFullDiff c sub (a r))
    · simp only [h1, decide_true, ↓reduceIte]
      exact ht
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact h1
  have hle := measure_verifySetup_subset_le hmsg es resp S Finset.univ (Finset.subset_univ _) hbad
  simpa only [Finset.mem_univ, ↓reduceIte, hcard] using hle

private theorem pollFixedLenSubState_realStateCC {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) (Δ : BitString (4 * κ)) :
    (pollFixedLenSubState sS.sub (4 * κ) = .aborted →
      pollFixedLenSubState (realStateCC sS Δ).2 (4 * κ) = .aborted) ∧
    (pollFixedLenSubState sS.sub (4 * κ) = .pending →
      pollFixedLenSubState (realStateCC sS Δ).2 (4 * κ) = .pending) ∧
    (∀ qs, pollFixedLenSubState sS.sub (4 * κ) = .ready qs →
      pollFixedLenSubState (realStateCC sS Δ).2 (4 * κ) =
        .ready (List.ofFn fun j : Fin (4 * κ) => simSelectOT sS.sub j (Δ j)) ∧
      ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧
        (sS.sub j.val).ot.aborted = false ∧ (sS.sub j.val).ot.senderMsgs.isSome = true) := by
  have hrel := pollFixedLenSubState_rel (sub₁ := sS.sub) (sub₂ := (realStateCC sS Δ).2)
    (k := 4 * κ) (qsR := List.ofFn fun j : Fin (4 * κ) => simSelectOT sS.sub j (Δ j))
    (fun i hi => by simp [realStateCC, hi]) (fun i hi => by simp [realStateCC, hi])
    (fun hall => ⟨_, pollFixedLenSubState_eq_ready (qs := fun i =>
        if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ false else []) fun i hi => by
      obtain ⟨hno, hdel⟩ := hall i hi
      obtain ⟨hvs, hsm⟩ := hI.sub_del_imp ⟨i, hi⟩ hdel
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp hsm
      simp [OTState.receiverOutput, hno, hdel, hm, hI.sub_rc ⟨i, hi⟩, hvs, simSelectOT, hi]⟩)
    (fun hall => by
      refine (pollFixedLenSubState_eq_ready (qs := fun i =>
          if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ (Δ ⟨i, h⟩) else []) fun i hi => ?_).trans
        (congrArg StringOTPollResult.ready (congrArg List.ofFn (funext fun j => by simp [j.isLt])))
      obtain ⟨hno, hdel⟩ := hall i hi
      obtain ⟨hvs, hsm⟩ := hI.sub_del_imp ⟨i, hi⟩ hdel
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp hsm
      simp [OTState.receiverOutput, realStateCC, hi, hno, hdel, hm, hvs, simSelectOT])
  exact ⟨hrel.1, hrel.2.1, fun qs hq =>
    let ⟨hr, hall⟩ := hrel.2.2 qs hq
    ⟨hr, fun j => ⟨(hall j.val j.isLt).1, (hall j.val j.isLt).2,
      (hI.sub_del_imp j (hall j.val j.isLt).1).2⟩⟩⟩

private theorem stepCC_pure_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState}
    {k₁ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec q × (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r' s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r', t)) (k₂ (r', s'')) (budgetCC s''))
    (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ Δ, (sS.verifierSetup = true → Δ ∈ affSet sS.deltaKnown sS.deltaVals) →
      realStep cap κ C q (realStateCC sS Δ) = PMF.pure (r, realStateCC sS' Δ))
    (hI' : InvCC (cap κ) κ sS' sF') (hbud : budgetCC (sS', sF') ≤ budgetCC (sS, sF))
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hdk : sS'.deltaKnown = sS.deltaKnown := by rfl)
    (hdv : sS'.deltaVals = sS.deltaVals := by rfl) :
    CloseTo ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁)
      ((idealStep cap κ C q (sS, sF)).bind k₂) (budgetCC (sS, sF)) := by
  have heq : ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁) =
      (kernelCC (sS', sF')).bind fun t => k₁ (r, t) := by
    have haff : PMF.uniformOfFinset (affSet sS'.deltaKnown sS'.deltaVals) (affSet_nonempty _ _) =
        PMF.uniformOfFinset (affSet sS.deltaKnown sS.deltaVals) (affSet_nonempty _ _) := by
      congr 1
      rw [hdk, hdv]
    dsimp only [kernelCC]
    rw [hvs, haff]
    by_cases hv : sS.verifierSetup = true
    · simp only [hv, ↓reduceIte, PMF.bind_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => ?_
      rw [hreal Δ (fun _ => (PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ), PMF.pure_bind]
    · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      rw [hreal 0 (fun h => absurd h hv), PMF.pure_bind]
  rw [heq, hideal, PMF.pure_bind]
  exact (hk r (sS', sF') hI').mono hbud

private theorem stepCC_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF : HComState}
    {k₁ : HComExecSpec (.inr (.inr (.outer nq))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer nq))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r' s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r', t)) (k₂ (r', s'')) (budgetCC s''))
    (r : HComNetR) (hI : InvCC (cap κ) κ sS sF)
    (hideal : ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF =
      PMF.pure ((r, sS), sF))
    (hreal : ∀ Δ, ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateCC sS Δ).1 =
      pure (r, (realStateCC sS Δ).1)) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C (.inr (.inr (.outer nq))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer nq))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) :=
  stepCC_pure_exact hk (.inr (.inl r)) (by rw [idealStep_outer, hideal, PMF.pure_map])
    (fun Δ _ => realStep_outer_pure (hreal Δ)) hI le_rfl

/-! ### Budgeted steps: `sendSetupChallenge`, `verifySetup`, `recvOpen` -/

private theorem realStep_sendSetupChallenge_poll {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} (hchal : sS.chalEs = none)
    (habF : sS.aborted = false) (hvsT : sS.verifierSetup = true) (Δ : BitString (4 * κ)) :
    let st := realStateCC sS Δ
    realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) st =
      (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (match pollFixedLenSubState st.2 (4 * κ) with
          | .ready qs => do
              let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits (cap κ)))
              pure (.challenge (some es),
                { st.1 with receiver := { st.1.receiver with chal := some (qs, es) } })
          | .aborted => pure (.challenge none,
              { st.1 with receiver := { st.1.receiver with aborted := true } })
          | .pending => pure (.challenge none, st.1)))
        st.2)).map fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  intro st
  rw [realStep_outer]
  dsimp only [st, hComHybrid0, realStateCC, hComOTCount, hComOTLen, StateT.run]
  simp only [h1, hchal, habF, hvsT, ↓reduceIte, Option.map_none, Option.isNone_some,
    Bool.or_self, Bool.false_eq_true]
  rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_pollLoop h1 ..)]
  rfl

private theorem realStep_sendSetupChallenge_ready {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF) (hchal : sS.chalEs = none) (habF : sS.aborted = false)
    (hvsT : sS.verifierSetup = true) {qs : List (List Bool)}
    (hpoll : pollFixedLenSubState sS.sub (4 * κ) = .ready qs)
    (extU : Option (BitString (cap κ))) (Δ : BitString (4 * κ)) :
    realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (realStateCC sS Δ) =
      (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).map fun esVec =>
        (.inr (.inl (.challenge (some (List.ofFn fun t => List.ofFn (esVec t))))),
          realStateCC
            { sS with
              chalEs := some (List.ofFn fun t => List.ofFn (esVec t))
              extractedU := extU } Δ) := by
  rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
    ((pollFixedLenSubState_realStateCC hI Δ).2.2 qs hpoll).1,
    closeEval_runFrom_liftDynParty_sample_bind,
    ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _)]
  simp only [pmf_norm, runFrom_eagerFixed_liftDynParty_pure]
  rw [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
  uc_norm

private theorem invCC_of_sendSetupChallenge {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) (hchal : sS.chalEs = none) (hvsT : sS.verifierSetup = true)
    (hready : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧
      (sS.sub j.val).ot.aborted = false ∧ (sS.sub j.val).ot.senderMsgs.isSome = true)
    (esVec : Fin κ → BitString c)
    (hsep : strictMajorityVec (simMainDiffs (c := c) (κ := κ) sS.sub) = none →
      SeparatedEs c κ sS.sub (List.ofFn fun t => List.ofFn (esVec t))) :
    InvCC c κ
      { sS with
        chalEs := some (List.ofFn fun t => List.ofFn (esVec t))
        extractedU := strictMajorityVec (simMainDiffs (c := c) (κ := κ) sS.sub) } sF := by
  have hnoC := hI.no_chal hchal
  refine
    { hI with
      chal_imp := fun es' h' => by
        have heq : es' = List.ofFn fun t => List.ofFn (esVec t) := Option.some.inj h'.symm
        subst heq
        exact ⟨hvsT, hready, List.length_ofFn, rfl⟩
      chal_sep := fun es' h' _ hnone => by
        have heq : es' = List.ofFn fun t => List.ofFn (esVec t) := Option.some.inj h'.symm
        subst heq
        exact hsep hnone
      no_chal := fun h => by simp at h
      setupPassed_imp := fun h => by simp [hnoC.1] at h
      recvD_bits := fun id d hd => by
        have := (hI.not_setupPassed hnoC.1).1 id
        simp [this.1] at hd }

private theorem stepCC_sendSetupChallenge_ready {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (hchal : sS.chalEs = none) (habF : sS.aborted = false) (hvsT : sS.verifierSetup = true)
    {qs : List (List Bool)} (hpoll : pollFixedLenSubState sS.sub (4 * κ) = .ready qs)
    {k₁ : HComExecSpec (.inr (.inr (.outer .sendSetupChallenge))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer .sendSetupChallenge))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  let P := simMainDiffs (c := cap κ) (κ := κ) sS.sub
  let extU := strictMajorityVec P
  let mkS (esVec : Fin κ → BitString (cap κ)) : HComSimState (cap κ) κ :=
    { sS with chalEs := some (List.ofFn fun t => List.ofFn (esVec t)), extractedU := extU }
  have hLHS : ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) t).bind k₁) =
      (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).bind fun esVec =>
        (kernelCC (mkS esVec, sF)).bind fun t =>
          k₁ (.inr (.inl (.challenge (some (List.ofFn fun t => List.ofFn (esVec t))))), t) := by
    dsimp only [kernelCC]
    simp only [hvsT, ↓reduceIte, PMF.bind_map, Function.comp_def]
    simp_rw [realStep_sendSetupChallenge_ready h1 hI hchal habF hvsT hpoll extU, PMF.bind_map]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
    simp only [mkS, hvsT, ↓reduceIte, PMF.bind_map]
    rfl
  have hRHS : ((idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF)).bind k₂) =
      (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).bind fun esVec =>
        k₂ (.inr (.inl (.challenge (some (List.ofFn fun t => List.ofFn (esVec t))))),
          (mkS esVec, sF)) := by
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, hchal, habF, hvsT, hpoll, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _),
      ProbOracleComp.runWith_pure, pmf_norm]
    simp only [mkS, hvsT, habF, extU, P]
  have hready := ((pollFixedLenSubState_realStateCC hI 0).2.2 qs hpoll).2
  have hnoC := hI.no_chal hchal
  have hbud0 : budgetCC (sS, sF) = ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
    simp [budgetCC, habF, hchal]
  rw [hLHS, hRHS, hbud0]
  cases hext : extU with
  | some uStar =>
    have hmaj := (strictMajorityVec_eq_some_iff P uStar).mp hext
    have hcard : κ ≤ (Finset.univ.filter fun j : Fin (4 * κ) => P j = uStar).card := by omega
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ (Finset.univ.filter fun j : Fin (4 * κ) => P j = uStar).card ≤
        ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      have h1 : (1 : ℝ≥0∞) ≤ ((κ + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos κ
      have hmul : (1 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ ≤ ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
        gcongr
      exact (pow_le_pow_of_le_one zero_le (by norm_num) hcard).trans (by simpa using hmul)
    refine CloseTo.bind_right _ fun esVec _ => ?_
    have hI' := invCC_of_sendSetupChallenge hI hchal hvsT hready esVec
      (fun h => by simp [P, extU, hext] at h)
    refine (hk _ _ hI').mono ?_
    simpa only [budgetCC, mkS, habF, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
      hnoC.1, Bool.not_false, extU, hext] using hpow
  | none =>
    have hcount : ∀ u : BitString (cap κ),
        (Finset.univ.filter fun i : Fin (4 * κ) => P i = u).card ≤ 2 * κ := fun u => by
      have := (strictMajorityVec_eq_none_iff P).mp hext u
      omega
    obtain ⟨a, b, hdiff, hinjAB⟩ := exists_disjoint_pairs_of_count_le P hcount
    let maskDiff : Fin (4 * κ) → Fin κ → Bool := fun j t =>
      (simFullDiff (cap κ) sS.sub j).getD (cap κ + t.val) false
    let bad : Set (Fin κ → BitString (cap κ)) :=
      { esVec | ∃ r : Fin κ, ∀ t : Fin κ,
        (maskDiff (a r) t ^^ (esVec t ⬝ᵥ P (a r))) = (maskDiff (b r) t ^^ (esVec t ⬝ᵥ P (b r))) }
    have hsum : (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).toOuterMeasure bad +
        (2 : ℝ≥0∞)⁻¹ ^ κ ≤ ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      calc _ ≤ (κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ + (2 : ℝ≥0∞)⁻¹ ^ κ := by
            have := badChallenges_measure_le P maskDiff a b hdiff
            gcongr
        _ = ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
            push_cast
            rw [add_mul, one_mul]
    refine (CloseTo.bind_of_bad _ bad fun esVec _ hnb => ?_).mono hsum
    have hsep : SeparatedEs (cap κ) κ sS.sub (List.ofFn fun t => List.ofFn (esVec t)) := by
      refine ⟨a, b, hinjAB, fun r => ?_⟩
      have hex : ∃ t : Fin κ, (maskDiff (a r) t ^^ (esVec t ⬝ᵥ P (a r))) ≠
          (maskDiff (b r) t ^^ (esVec t ⬝ᵥ P (b r))) := by
        by_contra hall
        push Not at hall
        exact hnb ⟨r, hall⟩
      obtain ⟨t, ht⟩ := hex
      obtain ⟨ma, hma⟩ := Option.isSome_iff_exists.mp (hready (a r)).2.2
      obtain ⟨mb, hmb⟩ := Option.isSome_iff_exists.mp (hready (b r)).2.2
      have heget : (List.ofFn fun t' : Fin κ => List.ofFn (esVec t')).getD t.val [] =
          List.ofFn (esVec t) := List.getD_ofFn _ t []
      exact ⟨t, by simpa only [checkVal, dotMain, heget, ofList_ofFn, ofList_simFullDiff_eq hma,
        ofList_simFullDiff_eq hmb, maskDiff, P] using ht⟩
    have hI' := invCC_of_sendSetupChallenge hI hchal hvsT hready esVec (fun _ => hsep)
    have hbud' : budgetCC (mkS esVec, sF) = (2 : ℝ≥0∞)⁻¹ ^ κ := by
      simp [budgetCC, mkS, habF, hnoC.1, extU, hext]
    exact hbud' ▸ hk _ _ hI'

private theorem stepCC_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.outer .sendSetupChallenge))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer .sendSetupChallenge))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  cases hchal : sS.chalEs with
  | some es =>
    exact stepCC_outer_noop hk (.challenge (some es)) hI
      (by simp [simOuter, h1, hchal, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hchal, StateT.run]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · exact stepCC_outer_noop hk (.challenge none) hI
        (by simp [simOuter, h1, hchal, hg, ProbOracleComp.runWith_pure])
        fun Δ => by
          have hrg : (sS.aborted ||
              (if sS.verifierSetup then some (List.ofFn Δ) else none).isNone) = true := by
            revert hg
            cases sS.aborted <;> cases sS.verifierSetup <;> simp
          simp [hComHybrid0, realStateCC, h1, hchal, hrg, StateT.run]
    · have hgf : (sS.aborted || !sS.verifierSetup) = false := Bool.eq_false_iff.mpr hg
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      obtain ⟨habF, hvsT⟩ := hgf
      cases hpoll : pollFixedLenSubState sS.sub (4 * κ) with
      | aborted =>
        refine stepCC_pure_exact (sS' := { sS with aborted := true })
          (sF' := { sF with aborted := true }) hk (.inr (.inl (.challenge none))) ?_ (fun Δ _ => ?_)
          { hI with
            aborted_eq := rfl
            chal_sep := fun _ _ ha => by cases ha
            pre_verify_dk := fun ha => by cases ha }
          (by simp [budgetCC])
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, runWith_qIdeal_backdoor,
            HComState.stepBackdoor]
        · rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
            (pollFixedLenSubState_realStateCC hI Δ).1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
          uc_norm
      | pending =>
        refine stepCC_pure_exact hk (.inr (.inl (.challenge none))) ?_ (fun Δ _ => ?_) hI le_rfl
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, ProbOracleComp.runWith_pure]
        · rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
            (pollFixedLenSubState_realStateCC hI Δ).2.1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
          uc_norm
      | ready qs =>
        exact stepCC_sendSetupChallenge_ready h0 h1 hI hchal habF hvsT hpoll hk

private theorem realStep_verifySetup_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} (habF : sS.aborted = false) (hspF : sS.setupPassed = false)
    (hvsT : sS.verifierSetup = true) {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (Δ : BitString (4 * κ)) (sampleSet : Finset (Fin (4 * κ))) (deltaNew : BitString (4 * κ)) :
    realStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) (realStateCC sS Δ) =
      if checkSetupResp (cap κ) κ (List.ofFn Δ)
          (List.ofFn fun j => simSelectOT sS.sub j (Δ j)) es resp then
        PMF.pure (.inr (.inl .ack), realStateCC
          { sS with setupPassed := true, deltaKnown := sampleSet, deltaVals := deltaNew } Δ)
      else
        PMF.pure (.inr (.inl .ack), realStateCC
          { sS with aborted := true, deltaKnown := sampleSet, deltaVals := deltaNew } Δ) := by
  split_ifs with hpass
  all_goals
    exact realStep_outer_pure (by
      simp [hComHybrid0, h0, h1, habF, hspF, hvsT, hchal, hpass, StateT.run])

private theorem verifySetup_split_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (habF : sS.aborted = false) (hspF : sS.setupPassed = false) (hvsT : sS.verifierSetup = true)
    {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (k₁ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool)
    (k₂ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool) :
    let sampleSet := simSetupSampleSet sS es resp
    let deltaNew (w : BitString (4 * κ)) : BitString (4 * κ) :=
      fun j => if j ∈ sampleSet then w j else false
    let pass (w : BitString (4 * κ)) : Bool :=
      checkSetupResp (cap κ) κ (List.ofFn (deltaNew w))
        (List.ofFn fun j => simSelectOT sS.sub j (deltaNew w j)) es resp
    let sPass (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
      { sS with setupPassed := true, deltaKnown := sampleSet, deltaVals := deltaNew w }
    let sFail (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
      { sS with aborted := true, deltaKnown := sampleSet, deltaVals := deltaNew w }
    ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) t).bind k₁) =
      ((PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then (kernelCC (sPass w, sF)).bind fun t => k₁ (.inr (.inl .ack), t)
        else (kernelCC (sFail w, { sF with aborted := true })).bind fun t =>
          k₁ (.inr (.inl .ack), t)) ∧
    ((idealStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) (sS, sF)).bind k₂) =
      ((PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then k₂ (.inr (.inl .ack), (sPass w, sF))
        else k₂ (.inr (.inl .ack), (sFail w, { sF with aborted := true }))) := by
  intro sampleSet deltaNew pass sPass sFail
  obtain ⟨_, hready, _, _⟩ := hI.chal_imp es hchal
  have hmsg : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = true :=
    fun j => (hready j).2.2
  have hdk : sS.deltaKnown = ∅ := hI.pre_verify_dk habF hspF
  have hchkEq (w Δ : BitString (4 * κ)) (hΔ : Δ ∈ affSet sampleSet (deltaNew w)) :
      checkSetupResp (cap κ) κ (List.ofFn Δ) (List.ofFn fun j => simSelectOT sS.sub j (Δ j))
          es resp =
        pass w := by
    refine checkSetupResp_of_sub_eq hmsg Δ (deltaNew w) es resp fun j => ?_
    by_cases hj : j ∈ sampleSet
    · exact Or.inl ((mem_affSet_iff.mp hΔ) j hj)
    · right
      dsimp only [sampleSet, simSetupSampleSet] at hj
      cases hext : sS.extractedU with
      | none => simp [hext] at hj
      | some uStar =>
        simp only [hext, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
          Finset.mem_filter] at hj
        intro t
        by_contra hne
        exact hj.2 ⟨hj.1, t, hne⟩
  have haffEq (w : BitString (4 * κ)) :
      affSet (∅ ∪ sampleSet) (fun j => if j ∈ (∅ : Finset _) then sS.deltaVals j else w j) =
        affSet sampleSet (deltaNew w) := by
    ext Δ
    simp only [mem_affSet_iff, Finset.empty_union, Finset.notMem_empty, ↓reduceIte, deltaNew]
    exact forall_congr' fun j => forall_congr' fun hj => by simp [hj]
  refine ⟨?_, ?_⟩
  · dsimp only [kernelCC]
    simp only [hvsT, ↓reduceIte, hdk, PMF.bind_map, Function.comp_def]
    rw [uniform_affSet_split (S := sampleSet) sS.deltaVals, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    have hsplit : PMF.uniformOfFinset
        (affSet (∅ ∪ sampleSet) (fun j => if j ∈ (∅ : Finset _) then sS.deltaVals j else w j))
        (affSet_nonempty _ _) =
        PMF.uniformOfFinset (affSet sampleSet (deltaNew w)) (affSet_nonempty _ _) := by
      congr 1
      exact haffEq w
    rw [hsplit]
    cases hp : pass w <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, sFail, sPass, hvsT, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => ?_
      rw [realStep_verifySetup_active h0 h1 resp habF hspF hvsT hchal Δ sampleSet (deltaNew w),
        hchkEq w Δ ((PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ), hp]
      simp [hvsT]
  · rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspF, hvsT, hchal, decide_false, Bool.or_self,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, eval_uniformBits, uniformList, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    have hdw (j : Fin (4 * κ)) :
        (if j ∈ sampleSet then (List.ofFn w).getD j.val false else false) = deltaNew w j := by
      simp [deltaNew]
    dsimp only [sampleSet, sPass, sFail] at hdw ⊢
    simp_rw [funext hdw, hdw]
    have hchk : checkSetupResp (cap κ) κ (List.ofFn (deltaNew w))
        (List.ofFn fun j => simSelectOT sS.sub j (deltaNew w j)) es resp = pass w := rfl
    rw [hchk]
    cases hp : pass w
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, PMF.pure_bind,
        ProbOracleComp.runWith_pure, hvsT, hchal, hspF]
    · simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind, hvsT,
        hchal, habF]

private theorem invCC_abort {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) {dk : Finset (Fin (4 * κ))} (hdk : sS.deltaKnown ⊆ dk)
    (hno : sS.chalEs = none → dk = ∅) (dv : BitString (4 * κ)) :
    InvCC c κ { sS with aborted := true, deltaKnown := dk, deltaVals := dv }
      { sF with aborted := true } :=
  { hI with
    aborted_eq := rfl
    chal_sep := fun _ _ ha => by cases ha
    no_chal := fun h => ⟨(hI.no_chal h).1, hno h, (hI.no_chal h).2.2⟩
    pre_verify_dk := fun ha => by cases ha
    setupPassed_imp := fun hsp => by
      obtain ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
      exact ⟨hcs, uStar, hext, fun j hj => hU j fun hm => hj (hdk hm)⟩ }

private theorem stepCC_verifySetup_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (habF : sS.aborted = false) (hspF : sS.setupPassed = false) (hvsT : sS.verifierSetup = true)
    {es : List (List Bool)} (hchal : sS.chalEs = some es)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  obtain ⟨_, hready, _, _⟩ := hI.chal_imp es hchal
  have hmsg : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = true :=
    fun j => (hready j).2.2
  have hsplit := verifySetup_split_eq h0 h1 resp hI habF hspF hvsT hchal k₁ k₂
  let sampleSet := simSetupSampleSet sS es resp
  let deltaNew (w : BitString (4 * κ)) : BitString (4 * κ) :=
    fun j => if j ∈ sampleSet then w j else false
  let pass (w : BitString (4 * κ)) : Bool :=
    checkSetupResp (cap κ) κ (List.ofFn (deltaNew w))
      (List.ofFn fun j => simSelectOT sS.sub j (deltaNew w j)) es resp
  let sPass (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
    { sS with setupPassed := true, deltaKnown := sampleSet, deltaVals := deltaNew w }
  let sFail (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
    { sS with aborted := true, deltaKnown := sampleSet, deltaVals := deltaNew w }
  have hFailClose (w : BitString (4 * κ)) :
      CloseTo ((kernelCC (sFail w, { sF with aborted := true })).bind fun t =>
          k₁ (.inr (.inl .ack), t))
        (k₂ (.inr (.inl .ack), (sFail w, { sF with aborted := true }))) 0 := by
    have hbf : budgetCC (sFail w, { sF with aborted := true }) = 0 := by simp [budgetCC, sFail]
    exact hbf ▸ hk (.inr (.inl .ack)) (sFail w, { sF with aborted := true })
      (invCC_abort hI (by rw [hI.pre_verify_dk habF hspF]; exact Finset.empty_subset _)
        (fun h => by simp [hchal] at h) _)
  rw [hsplit.1, hsplit.2]
  cases hext : sS.extractedU with
  | none =>
    rw [show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ κ by simp [budgetCC, habF, hchal, hspF, hext]]
    have hpassEq (w : BitString (4 * κ)) : pass w =
        checkSetupResp (cap κ) κ (List.ofFn w)
          (List.ofFn fun j => simSelectOT sS.sub j (w j)) es resp := by
      have hss : sampleSet = Finset.univ := by simp [sampleSet, simSetupSampleSet, hext]
      simp [pass, show deltaNew w = w from funext fun j => by simp [deltaNew, hss]]
    refine (CloseTo.bind_of_bad (PMF.uniformOfFintype (BitString (4 * κ)))
      { w | pass w = true } (δ := 0) fun w _ hw => ?_).mono ?_
    · have hwF : pass w = false := Bool.eq_false_iff.mpr hw
      dsimp only [pass, deltaNew, sampleSet] at hwF
      simp only [hwF, Bool.false_eq_true, ↓reduceIte]
      simpa only [sFail, deltaNew, sampleSet, hext] using hFailClose w
    · rw [add_zero]
      simpa only [hpassEq] using
        measure_verifySetup_caseB_le hmsg (hI.chal_sep es hchal habF hext) resp
  | some uStar =>
    let G := Finset.univ.filter fun j : Fin (4 * κ) =>
      simMainDiffs (c := cap κ) (κ := κ) sS.sub j = uStar
    let S := G.filter fun j =>
      ∃ t : Fin κ, resp.ys.getD t.val false ≠
        checkVal (cap κ) t.val (es.getD t.val []) (simFullDiff (cap κ) sS.sub j)
    have hss : sampleSet = Finset.univ \ (G \ S) := by
      simp [sampleSet, simSetupSampleSet, hext, G, S]
    have hSsubG : S ⊆ G := Finset.filter_subset _ _
    have hSsubSample : S ⊆ sampleSet := fun j hj => by
      rw [hss, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ j, fun h => (Finset.mem_sdiff.mp h).2 hj⟩
    have hcardRem : 4 * κ - sampleSet.card = (G \ S).card := by
      rw [hss, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : (G \ S).card ≤ 4 * κ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    rw [show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ G.card by
      simp [budgetCC, habF, hchal, hspF, hext, G]]
    let δ (w : BitString (4 * κ)) : ℝ≥0∞ := if pass w then (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card else 0
    refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (BitString (4 * κ))) (err := δ)
      fun w _ => ?_).mono ?_
    · cases hp : pass w
      · dsimp only [pass, deltaNew, sampleSet] at hp
        simp only [δ, pass, deltaNew, sampleSet, hp, Bool.false_eq_true, ↓reduceIte]
        simpa only [sFail, deltaNew, sampleSet, hext] using hFailClose w
      · dsimp only [pass, deltaNew, sampleSet] at hp
        simp only [δ, pass, deltaNew, sampleSet, hp, ↓reduceIte]
        have hPassInv : InvCC (cap κ) κ (sPass w) sF :=
          { hI with
            no_chal := fun h => by simp [sPass, hchal] at h
            pre_verify_dk := fun _ hs => by simp [sPass] at hs
            not_setupPassed := fun hs => by simp [sPass] at hs
            setupPassed_imp := fun _ => ⟨by simp [sPass, hchal], uStar, hext, fun j hj => by
              dsimp only [sPass] at hj
              rw [hss, Finset.mem_sdiff] at hj
              push Not at hj
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hj (Finset.mem_univ j))).1).2⟩ }
        have hbp : budgetCC (sPass w, sF) = (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card := by
          simp [budgetCC, sPass, habF, hchal, hcardRem]
        have h := hbp ▸ hk (.inr (.inl .ack)) (sPass w, sF) hPassInv
        simpa only [sPass, deltaNew, sampleSet, hext] using h
    · have htsum : (∑' w : BitString (4 * κ), (PMF.uniformOfFintype (BitString (4 * κ))) w * δ w) =
          (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure { w | pass w = true } *
            (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun w => by cases hp : pass w <;> simp [δ, hp]
      rw [htsum]
      have hmeas : (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
          { w | pass w = true } ≤ (2 : ℝ≥0∞)⁻¹ ^ S.card :=
        measure_verifySetup_subset_le hmsg es resp S sampleSet hSsubSample fun j hj =>
          (Finset.mem_filter.mp hj).2
      have hcardAdd : S.card + (G \ S).card = G.card :=
        (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hSsubG)
      calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ S.card * (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card := by gcongr
        _ = (2 : ℝ≥0∞)⁻¹ ^ G.card := by rw [← pow_add, hcardAdd]

private theorem stepCC_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.verifySetup resp)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup) = true
  · refine stepCC_outer_noop hk .ack hI ?_ fun _ => ?_
    · have h1' : (decide ((1 : Fin 2) ∈ C) || sS.aborted || sS.setupPassed || !sS.verifierSetup) =
          true := by simp [h1, hg]
      simp [simOuter, h1', ProbOracleComp.runWith_pure]
    · by_cases hab : (sS.aborted || sS.setupPassed) = true
      · simp [hComHybrid0, realStateCC, h1, hab, StateT.run]
      · have habf : (sS.aborted || sS.setupPassed) = false := Bool.eq_false_iff.mpr hab
        have hvsF : sS.verifierSetup = false := by simpa [habf] using hg
        simp [hComHybrid0, realStateCC, h1, habf, hvsF, StateT.run]
  · have hgf : (sS.aborted || sS.setupPassed || !sS.verifierSetup) = false :=
      Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
    rcases hgf with ⟨⟨habF, hspF⟩, hvsT⟩
    cases hchal : sS.chalEs with
    | none =>
      exact stepCC_outer_noop hk .ack hI
        (by simp [simOuter, h1, habF, hspF, hvsT, hchal, ProbOracleComp.runWith_pure])
        fun _ => by simp [hComHybrid0, realStateCC, h1, habF, hspF, hvsT, hchal, StateT.run]
    | some es =>
      exact stepCC_verifySetup_active h0 h1 resp hI habF hspF hvsT hchal hk

private theorem checkOpenMsg_realStateCC_eq {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    {recvD : ℕ → Option Bool} {ids : List ℕ} {y : Bool} {tag : List Bool}
    {K : Finset (Fin (4 * κ))} {uStar : BitString c}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    (hids : ∀ id ∈ ids, id < c)
    (hU : ∀ j : Fin (4 * κ), j ∉ K → simMainDiffs (c := c) (κ := κ) sub j = uStar)
    (hy : y = (xorBits recvD ids ^^ (linVec c ids ⬝ᵥ uStar)))
    {Δ₁ Δ₂ : BitString (4 * κ)} (hagree : ∀ j ∈ K, Δ₁ j = Δ₂ j) :
    checkOpenMsg κ (List.ofFn Δ₁) (List.ofFn fun j => simSelectOT sub j (Δ₁ j)) recvD ids y tag =
      checkOpenMsg κ (List.ofFn Δ₂) (List.ofFn fun j => simSelectOT sub j (Δ₂ j))
        recvD ids y tag := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [checkOpenMsg_eq_true_iff, checkOpenMsg_eq_true_iff]
  refine forall_congr' fun j => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, xorList_simSelectOT hm hids,
    xorList_simSelectOT hm hids]
  by_cases hj : j ∈ K
  · rw [hagree j hj]
  · rw [hU j hj, hy]
    cases xorList msgs.m₀ ids <;> cases Δ₁ j <;> cases Δ₂ j <;>
      cases linVec c ids ⬝ᵥ uStar <;> cases xorBits recvD ids <;> rfl

private theorem measure_recvOpen_bad_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    {recvD : ℕ → Option Bool} {ids : List ℕ} {y : Bool} {tag : List Bool}
    {K : Finset (Fin (4 * κ))} {known : BitString (4 * κ)} {uStar : BitString c}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    (hids : ∀ id ∈ ids, id < c)
    (hU : ∀ j : Fin (4 * κ), j ∉ K → simMainDiffs (c := c) (κ := κ) sub j = uStar)
    (hy : y ≠ (xorBits recvD ids ^^ (linVec c ids ⬝ᵥ uStar))) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | checkOpenMsg κ
          (List.ofFn fun j => if j ∈ K then known j else w j)
          (List.ofFn fun j => simSelectOT sub j (if j ∈ K then known j else w j))
          recvD ids y tag = true } ≤
      (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - K.card) := by
  let Free := Finset.univ \ K
  have hcard : Free.card = 4 * κ - K.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  let target : BitString (4 * κ) := fun j =>
    match (sub j.val).ot.senderMsgs with
    | some msgs => tag.getD j.val false ^^ xorList msgs.m₀ ids
    | none => false
  refine toOuterMeasure_uniform_subset_match_le (S := Free) (target := target) fun w hw j hj => ?_
  have hjnotK : j ∉ K := (Finset.mem_sdiff.mp hj).2
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  have hcheck := (checkOpenMsg_eq_true_iff ..).mp hw j
  rw [List.getD_ofFn, List.getD_ofFn] at hcheck
  simp only [hjnotK, ↓reduceIte, xorList_simSelectOT hm hids, hU j hjnotK] at hcheck
  dsimp only [target]
  rw [hm]
  cases hwj : w j <;> cases h1 : xorList msgs.m₀ ids <;> cases h2 : linVec c ids ⬝ᵥ uStar <;>
    cases h3 : xorBits recvD ids <;> cases hy' : y <;> simp_all

private theorem realStep_recvOpen_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} (habF : sS.aborted = false) (hspT : sS.setupPassed = true)
    (hroNone : sS.recvOpen ids = none) (hallD : ids.all (fun id => (sS.recvD id).isSome) = true)
    (hvsT : sS.verifierSetup = true) {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (Δ : BitString (4 * κ)) (sS_pass sS_fail : HComSimState (cap κ) κ)
    (hp_eq : realStateCC sS_pass Δ =
      ({ sender := {}
         receiver :=
           { (realStateCC sS Δ).1.receiver with
             recvOpen := Function.update sS.recvOpen ids (some y) } }, (realStateCC sS Δ).2))
    (hf_eq : realStateCC sS_fail Δ =
      ({ sender := {}
         receiver := { (realStateCC sS Δ).1.receiver with aborted := true } },
        (realStateCC sS Δ).2)) :
    realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (realStateCC sS Δ) =
      if checkOpenMsg κ (List.ofFn Δ) (List.ofFn fun j => simSelectOT sS.sub j (Δ j))
          sS.recvD ids y tag then
        PMF.pure (.inr (.inl .ack), realStateCC sS_pass Δ)
      else PMF.pure (.inr (.inl .ack), realStateCC sS_fail Δ) := by
  rw [hp_eq, hf_eq]
  split_ifs with hpass
  all_goals
    exact realStep_outer_pure (by
      simp [hComHybrid0, realStateCC, h0, h1, habF, hspT, hroNone, hallD, hvsT, hchal, hpass,
        StateT.run])

private theorem stepCC_recvOpen_match {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (habF : sS.aborted = false) (hspT : sS.setupPassed = true) (hroNone : sS.recvOpen ids = none)
    (hallD : ids.all (fun id => (sS.recvD id).isSome) = true)
    {es : List (List Bool)} (hchal : sS.chalEs = some es) {uStar : BitString (cap κ)}
    (hext : sS.extractedU = some uStar)
    (hU : ∀ j : Fin (4 * κ), j ∉ sS.deltaKnown →
      simMainDiffs (c := cap κ) (κ := κ) sS.sub j = uStar)
    (hy : y = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)))
    (hallF : sF.allCommitted ids = true)
    (hxorF : xorBits sF.bits ids = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)))
    (hids : ∀ id ∈ ids, id < cap κ)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  let c := cap κ
  obtain ⟨hvsT, hready, _, _⟩ := hI.chal_imp es hchal
  have hmsg : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = true :=
    fun j => (hready j).2.2
  have habF' : sF.aborted = false := hI.aborted_eq.trans habF
  let qsCur : List (List Bool) :=
    List.ofFn fun j : Fin (4 * κ) => simSelectOT sS.sub j (sS.deltaVals j)
  have hckΔ (Δ : BitString (4 * κ)) (hΔ : Δ ∈ affSet sS.deltaKnown sS.deltaVals) :
      checkOpenMsg κ (List.ofFn Δ) (List.ofFn fun j => simSelectOT sS.sub j (Δ j)) sS.recvD ids y
          tag =
        checkOpenMsg κ (List.ofFn sS.deltaVals) qsCur sS.recvD ids y tag :=
    checkOpenMsg_realStateCC_eq hmsg hids hU hy (mem_affSet_iff.mp hΔ)
  cases hck : checkOpenMsg κ (List.ofFn sS.deltaVals) qsCur sS.recvD ids y tag
  · let sS' : HComSimState c κ := { sS with aborted := true }
    let sF' : HComState := { sF with aborted := true }
    refine stepCC_pure_exact (sS' := sS') (sF' := sF') hk (.inr (.inl .ack)) ?_ (fun Δ hΔ => ?_)
      (invCC_abort hI (Finset.Subset.refl _) (fun h => by simp [hchal] at h) sS.deltaVals)
      (by simp [budgetCC, sS'])
    · rw [idealStep_outer]
      simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
        decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
        ↓reduceIte, ← hy, beq_self_eq_true]
      dsimp only [qsCur] at hck
      rw [hck]
      simp [runWith_qIdeal_backdoor, HComState.stepBackdoor, sS', sF', hspT, hext]
    · rw [realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal Δ
        { sS with recvOpen := Function.update sS.recvOpen ids (some y) } sS' rfl rfl,
        hckΔ Δ (hΔ hvsT), hck]
      simp
  · let sS' : HComSimState c κ := { sS with recvOpen := Function.update sS.recvOpen ids (some y) }
    let sF' : HComState :=
      { sF with
        opened := Function.update sF.opened ids (some y)
        openDelivered := Function.update sF.openDelivered ids true }
    have hI' : InvCC c κ sS' sF' :=
      { hI with
        not_setupPassed := fun hs => by simp [sS', hspT] at hs
        recvOpen_iff := fun ids' y' => by
          rcases eq_or_ne ids' ids with rfl | h
          · simp [sS', sF']
          · simp [sS', sF', Function.update_of_ne h, hI.recvOpen_iff ids' y']
        not_recvOpen_del := fun ids' hnone => by
          rcases eq_or_ne ids' ids with rfl | h
          · simp [sS'] at hnone
          · update_simp [sS', sF'] at hnone ⊢
            exact hI.not_recvOpen_del ids' hnone }
    refine stepCC_pure_exact hk (.inr (.inl .ack)) ?_ (fun Δ hΔ => ?_) hI'
      (by simp [budgetCC, sS'])
    · rw [idealStep_outer]
      simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
        decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
        ↓reduceIte, ← hy, beq_self_eq_true]
      dsimp only [qsCur] at hck
      rw [hck]
      simp only [↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_corruptInput cap h0,
        HComState.stepInput, HComState.stepSender, hallF, hxorF, ← hy, PMF.pure_bind,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, habF', Bool.not_false,
        Function.update_self, Option.isSome_some, Bool.and_self, ProbOracleComp.runWith_pure,
        PMF.pure_map, sS', sF', hspT, hext, habF]
    · rw [realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal Δ
        sS' { sS with aborted := true } rfl rfl, hckΔ Δ (hΔ hvsT), hck]
      simp

private theorem stepCC_recvOpen_mismatch {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (habF : sS.aborted = false) (hspT : sS.setupPassed = true) (hroNone : sS.recvOpen ids = none)
    (hallD : ids.all (fun id => (sS.recvD id).isSome) = true)
    {es : List (List Bool)} (hchal : sS.chalEs = some es) {uStar : BitString (cap κ)}
    (hext : sS.extractedU = some uStar)
    (hU : ∀ j : Fin (4 * κ), j ∉ sS.deltaKnown →
      simMainDiffs (c := cap κ) (κ := κ) sS.sub j = uStar)
    (hy : y ≠ (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)))
    (hallF : sF.allCommitted ids = true) (hids : ∀ id ∈ ids, id < cap κ)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  obtain ⟨hvsT, hready, _, _⟩ := hI.chal_imp es hchal
  have hmsg : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = true :=
    fun j => (hready j).2.2
  have habF' : sF.aborted = false := hI.aborted_eq.trans habF
  let deltaAll (w : BitString (4 * κ)) : BitString (4 * κ) :=
    fun j => if j ∈ sS.deltaKnown then sS.deltaVals j else w j
  let pass (w : BitString (4 * κ)) : Bool :=
    checkOpenMsg κ (List.ofFn (deltaAll w))
      (List.ofFn fun j => simSelectOT sS.sub j (deltaAll w j)) sS.recvD ids y tag
  let sFail (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
    { sS with aborted := true, deltaKnown := Finset.univ, deltaVals := deltaAll w }
  let sPass (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
    { sS with
      recvOpen := Function.update sS.recvOpen ids (some y)
      deltaKnown := Finset.univ
      deltaVals := deltaAll w }
  have haffUniv (w : BitString (4 * κ)) :
      PMF.uniformOfFinset (affSet Finset.univ (deltaAll w)) (affSet_nonempty _ _) =
        PMF.pure (deltaAll w) := by
    have hset : affSet Finset.univ (deltaAll w) = {deltaAll w} := by
      ext Δ
      simp [mem_affSet_iff, funext_iff]
    ext Δ
    simp [hset, PMF.uniformOfFinset_apply, PMF.pure_apply]
  have hLHS : ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) t).bind k₁) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then k₁ (.inr (.inl .ack), realStateCC (sPass w) (deltaAll w))
        else (kernelCC (sFail w, { sF with aborted := true })).bind fun t =>
          k₁ (.inr (.inl .ack), t) := by
    dsimp only [kernelCC]
    simp only [hvsT, ↓reduceIte, PMF.bind_map, Function.comp_def]
    rw [uniform_affSet_split (S := Finset.univ) sS.deltaVals, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    have hsplit : PMF.uniformOfFinset (affSet (sS.deltaKnown ∪ Finset.univ) (deltaAll w))
        (affSet_nonempty _ _) = PMF.pure (deltaAll w) := by
      simpa only [Finset.union_eq_right.mpr (Finset.subset_univ _)] using haffUniv w
    rw [show (fun j => if j ∈ sS.deltaKnown then sS.deltaVals j else w j) = deltaAll w from rfl,
      hsplit, PMF.pure_bind,
      realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal (deltaAll w)
        (sPass w) (sFail w) rfl rfl]
    cases hp : pass w
    · simp only [pass] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, sFail, hvsT, haffUniv w,
        PMF.pure_map]
    · simp only [pass] at hp
      simp only [hp, ↓reduceIte, PMF.pure_bind]
  have hRHS : ((idealStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (sS, sF)).bind k₂) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then
          k₂ (.inr (.inl .ack),
            (sPass w,
              { sF with
                opened := Function.update sF.opened ids (some (xorBits sF.bits ids))
                openDelivered := Function.update sF.openDelivered ids true }))
        else k₂ (.inr (.inl .ack), (sFail w, { sF with aborted := true })) := by
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
      decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
      ↓reduceIte, beq_false_of_ne hy, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      eval_uniformBits, uniformList, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    have hdw (j : Fin (4 * κ)) :
        (if j ∈ sS.deltaKnown then sS.deltaVals j else (List.ofFn w).getD j.val false) =
        deltaAll w j := by simp [deltaAll]
    dsimp only [sPass, sFail] at hdw ⊢
    simp_rw [funext hdw, hdw]
    cases hp : pass w
    · simp only [pass] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, PMF.pure_bind,
        ProbOracleComp.runWith_pure, hspT, hext]
    · simp only [pass] at hp
      simp only [hp, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_corruptInput cap h0,
        HComState.stepInput, HComState.stepSender, hallF, PMF.pure_bind,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, habF', Bool.not_false,
        Function.update_self, Option.isSome_some, Bool.and_self, ProbOracleComp.runWith_pure,
        hspT, hext, habF]
  rw [hLHS, hRHS, show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - sS.deltaKnown.card) by
    simp [budgetCC, habF, hchal, hspT]]
  refine (CloseTo.bind_of_bad (PMF.uniformOfFintype (BitString (4 * κ)))
    { w | pass w = true } (δ := 0) fun w _ hw => ?_).mono ?_
  · have hwF : pass w = false := Bool.eq_false_iff.mpr hw
    simp only [hwF, Bool.false_eq_true, ↓reduceIte]
    have hbf : budgetCC (sFail w, { sF with aborted := true }) = 0 := by simp [budgetCC, sFail]
    exact hbf ▸ hk _ _ (invCC_abort hI (Finset.subset_univ _) (fun h => by simp [hchal] at h) _)
  · rw [add_zero]
    exact measure_recvOpen_bad_le hmsg hids hU hy

private theorem stepCC_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.recvOpen ids y tag)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · exact stepCC_outer_noop hk .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hg, StateT.run]
  · have hgf : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
        !ids.all fun id => (sS.recvD id).isSome) = false := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hroNone'⟩, hallD⟩
    have hroNone : sS.recvOpen ids = none := Option.isNone_iff_eq_none.mp hroNone'
    obtain ⟨hchalSome, uStar, hext, hU⟩ := hI.setupPassed_imp hspT
    obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hchalSome
    have hids : ∀ id ∈ ids, id < cap κ := fun id hid => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
      exact (hI.recvD_bits id d hd).1
    have hmatch : ∀ id (hid : id ∈ ids),
        ∃ d, sS.recvD id = some d ∧ sF.bits id = some (d ^^ uStar ⟨id, hids id hid⟩) :=
      fun id hid => by
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
        obtain ⟨hid', hb⟩ := hI.recvD_bits id d hd
        exact ⟨d, hd, by simpa [hext] using hb⟩
    have hallF : sF.allCommitted ids = true :=
      List.all_eq_true.mpr fun id hid => by
        obtain ⟨_, _, hb⟩ := hmatch id hid
        simp [hb]
    have hxorF : xorBits sF.bits ids = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)) :=
      xorBits_recvD_bits_eq hids hmatch
    by_cases hy : y = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar))
    · exact stepCC_recvOpen_match h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
        hallF hxorF hids hk
    · exact stepCC_recvOpen_mismatch h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
        hallF hids hk

/-! ### Exact steps (`sub`, `startVerifierSetup`, `recvCommit`, `abort`, party inputs) -/

private theorem stepCC_sub {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.sub sid rq))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.sub sid rq))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.sub sid rq))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.sub sid rq))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  let sS' : HComSimState (cap κ) κ := { sS with sub := Function.update sS.sub sid p.2 }
  obtain ⟨hmlP, hnbP, hdelP, _, hrcAll, hsmEq, _, _, hfrzAll, hcommAll⟩ :=
    routedPure_fixedLen_fields rq (sS.sub sid)
  have hfrozen : ∀ es, sS.chalEs = some es → ∀ j : Fin (4 * κ), sS'.sub j.val = sS.sub j.val := by
    intro es hchal j
    rcases eq_or_ne j.val sid with hjs | hjs
    · obtain ⟨_, hready, _, _⟩ := hI.chal_imp es hchal
      obtain ⟨hd, ha, hsm⟩ := hready j
      simpa [sS', hjs] using hfrzAll h1 (hjs ▸ hd) (hjs ▸ ha) (hjs ▸ hsm)
    · simp only [sS', Function.update_of_ne hjs]
  have hI' : InvCC (cap κ) κ sS' sF :=
    { hI with
      msgLen_eq := fun sid' => by
        rcases eq_or_ne sid' sid with rfl | h
        · simpa [sS'] using hmlP.trans (hI.msgLen_eq sid')
        · update_simp [sS'] using hI.msgLen_eq sid'
      sub_not_both := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [sS', h] using hnbP (h ▸ hI.sub_not_both j)
        · update_simp [sS'] using hI.sub_not_both j
      sub_rc := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [sS', h] using (hrcAll h1).trans (h ▸ hI.sub_rc j)
        · update_simp [sS'] using hI.sub_rc j
      sub_del_imp := fun j hd => by
        rcases eq_or_ne j.val sid with h | h
        · simp only [sS', h, Function.update_self] at hd ⊢
          rcases hdelP hd with hd0 | ⟨hsm0, hrc0⟩
          · obtain ⟨hvs, hsm0⟩ := hI.sub_del_imp j (h ▸ hd0)
            exact ⟨hvs, by rw [hsmEq (h ▸ hsm0)]; exact h ▸ hsm0⟩
          · have hvs : sS.verifierSetup = true := by
              have hrcJ := h ▸ hI.sub_rc j
              cases hv : sS.verifierSetup
              · rw [hv] at hrcJ; simp [hrcJ] at hrc0
              · rfl
            exact ⟨hvs, by rw [hsmEq hsm0]; exact hsm0⟩
        · update_simp [sS'] at hd ⊢
          exact hI.sub_del_imp j hd
      chal_imp := fun es hchal => by
        have hEq : simMainDiffs (c := cap κ) (κ := κ) sS'.sub = simMainDiffs sS.sub :=
          funext fun j => by simp only [simMainDiffs, hfrozen es hchal j]
        obtain ⟨h1', h2', h3', h4'⟩ := hI.chal_imp es hchal
        exact ⟨h1', fun j => by simpa only [hfrozen es hchal j] using h2' j, h3', hEq ▸ h4'⟩
      chal_sep := fun es hchal hab hext => by
        obtain ⟨a, b, hinj, hsep⟩ := hI.chal_sep es hchal hab hext
        exact ⟨a, b, hinj, fun r => by simpa only [simFullDiff, hfrozen es hchal] using hsep r⟩
      setupPassed_imp := fun hsp => by
        obtain ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
        obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hcs
        exact ⟨hcs, uStar, hext, fun j hj => by
          simpa only [simMainDiffs, hfrozen es hchal j] using hU j hj⟩ }
  have hbud : budgetCC (sS', sF) ≤ budgetCC (sS, sF) := by
    dsimp only [budgetCC]
    cases hchal : sS.chalEs with
    | none => exact le_rfl
    | some es =>
      have hEq : simMainDiffs (c := cap κ) (κ := κ) sS'.sub = simMainDiffs sS.sub :=
        funext fun j => by simp only [simMainDiffs, hfrozen es hchal j]
      simp [sS', hEq]
  refine stepCC_pure_exact hk (.inr (.inr p.1)) ?_ (fun Δ _ => ?_) hI' hbud
  · rw [idealStep_inr]
    simp only [hComSim0, h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  · rw [realStep_sub]
    have hchal_eq : (realStateCC sS Δ).1 = (realStateCC sS' Δ).1 := by
      cases hchal : sS.chalEs with
      | none => simp only [realStateCC, sS', hchal, Option.map_none]
      | some es =>
        simp only [realStateCC, sS', hchal, Option.map_some]
        congr 3
        refine Prod.ext (congrArg List.ofFn (funext fun j => ?_)) rfl
        have hfr : Function.update sS.sub sid p.2 j.val = sS.sub j.val := hfrozen es hchal j
        simp only [simSelectOT, hfr]
    have hpair :
        let pR := routedPure C fotFixedLenInput fotFixedLenBackdoor rq ((realStateCC sS Δ).2 sid)
        pR.1 = p.1 ∧ pR.2 = (realStateCC sS' Δ).2 sid := by
      by_cases hlt : sid < 4 * κ
      · have hrcEq : (if sS.verifierSetup then some (Δ ⟨sid, hlt⟩) else none).isSome =
            (sS.sub sid).ot.receiverChoice.isSome := by
          rw [hI.sub_rc ⟨sid, hlt⟩]
          cases sS.verifierSetup <;> rfl
        simpa only [realStateCC, hlt, ↓reduceDIte, sS', Function.update_self] using
          hcommAll h1 (if sS.verifierSetup then some (Δ ⟨sid, hlt⟩) else none) hrcEq.symm
      · simp [realStateCC, hlt, sS', p]
    exact congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hpair.1)
      (Prod.ext hchal_eq (funext fun sid' => by
        rcases eq_or_ne sid' sid with rfl | heq
        · simpa only [Function.update_self] using hpair.2
        · simp only [Function.update_of_ne heq, realStateCC, sS'])))

private theorem stepCC_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.outer .startVerifierSetup))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer .startVerifierSetup))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  by_cases hvs : sS.verifierSetup = true
  · exact stepCC_outer_noop hk .ack hI (by simp [simOuter, h1, hvs, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hvs, StateT.run]
  · have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchalNone : sS.chalEs = none := by
      cases h : sS.chalEs with
      | none => rfl
      | some es => exact absurd (hI.chal_imp es h).1 hvs
    have hdk : sS.deltaKnown = ∅ := (hI.no_chal hchalNone).2.1
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hI' : InvCC (cap κ) κ sS' sF :=
      { hI with
        msgLen_eq := fun sid => by dsimp only [sS', sub']; split_ifs <;> exact hI.msgLen_eq sid
        sub_not_both := fun j => by
          have hrc := hI.sub_rc j
          simp only [sS', sub', j.isLt, hrc, hvsF, decide_true]
          exact hI.sub_not_both j
        sub_rc := fun j => by
          have hrc := hI.sub_rc j
          simp [sS', sub', j.isLt, hrc, hvsF]
        sub_del_imp := fun j hdel => by
          have hrc := hI.sub_rc j
          simp only [sS', sub', j.isLt, hrc, hvsF, decide_true] at hdel
          exact ⟨rfl, by
            simp only [sS', sub', j.isLt, hrc, hvsF, decide_true]
            exact (hI.sub_del_imp j hdel).2⟩
        chal_imp := fun es h => absurd h (by simp [sS', hchalNone])
        chal_sep := fun es h => absurd h (by simp [sS', hchalNone])
        setupPassed_imp := fun h => absurd h (by simp [sS', (hI.no_chal hchalNone).1]) }
    have heq : ((kernelCC (sS, sF)).bind fun t =>
          (realStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) t).bind k₁) =
        (kernelCC (sS', sF)).bind fun t => k₁ (.inr (.inl .ack), t) := by
      dsimp only [kernelCC]
      simp only [hvsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, sS', hdk]
      rw [realStep_outer]
      dsimp only [hComHybrid0, realStateCC, hComOTCount, hComOTLen, StateT.run]
      simp only [h1, hvsF, decide_false, Option.isSome_none, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, uniformList,
        pmf_norm]
      have haff : PMF.uniformOfFinset (affSet (∅ : Finset (Fin (4 * κ))) sS.deltaVals)
          (affSet_nonempty _ _) = PMF.uniformOfFintype (BitString (4 * κ)) := by
        ext Δ
        simp [affSet_empty, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]
      rw [haff]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
      rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_chooseLoop h1 ..),
        runFrom_eagerFixed_liftDynParty_pure]
      uc_norm
      congr 1
      refine Prod.ext rfl (Prod.ext (by simp [realStateCC, hchalNone]) (funext fun sid => ?_))
      by_cases hlt : sid < 4 * κ
      · have hrc := hI.sub_rc ⟨sid, hlt⟩
        simp [chooseFixedLenSubState, realStateCC, sub', hlt, hvsF, hrc]
      · simp [chooseFixedLenSubState, realStateCC, sub', hlt]
    have hideal : idealStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) (sS, sF) =
        PMF.pure (.inr (.inl .ack), (sS', sF)) := by
      rw [idealStep_outer]
      simp [simOuter, h1, hvsF, ProbOracleComp.runWith_pure, sS', sub']
    rw [heq, hideal, PMF.pure_bind]
    exact (hk _ _ hI').mono (by simp [budgetCC, sS', hchalNone])

private theorem stepCC_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inr (.inr (.outer (.recvCommit id d)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inr (.inr (.outer (.recvCommit id d)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer (.recvCommit id d)))) t).bind k₁)
      ((idealStep cap κ C (.inr (.inr (.outer (.recvCommit id d)))) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · exact stepCC_outer_noop hk .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hg, StateT.run]
  · have hgf : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
        false := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hid⟩, hrdNone'⟩
    have hrdNone : sS.recvD id = none := Option.isNone_iff_eq_none.mp hrdNone'
    let b := d ^^ (sS.extractedU.getD 0) ⟨id, hid⟩
    let sS' : HComSimState (cap κ) κ := { sS with recvD := Function.update sS.recvD id (some d) }
    let sF' : HComState :=
      { sF with
        bits := Function.update sF.bits id (some b)
        comDelivered := Function.update sF.comDelivered id true }
    have hI' : InvCC (cap κ) κ sS' sF' :=
      { hI with
        not_setupPassed := fun hs => by simp [sS', hspT] at hs
        recvD_iff := fun id' => by
          rcases eq_or_ne id' id with rfl | h
          · simp [sS', sF']
          · update_simp [sS', sF'] using hI.recvD_iff id'
        recvD_bits := fun id' d' hd' => by
          rcases eq_or_ne id' id with rfl | h
          · simp only [sS', Function.update_self, Option.some.injEq] at hd'
            exact ⟨hid, by simp [sS', sF', b, hd']⟩
          · update_simp [sS', sF'] at hd' ⊢
            exact hI.recvD_bits id' d' hd'
        not_recvD_bits := fun id' hnone => by
          rcases eq_or_ne id' id with rfl | h
          · simp [sS'] at hnone
          · update_simp [sS', sF'] at hnone ⊢
            exact hI.not_recvD_bits id' hnone }
    refine stepCC_pure_exact hk (.inr (.inl .ack)) ?_ (fun Δ _ => ?_) hI'
      (by simp [budgetCC, sS'])
    · rw [idealStep_outer]
      have hbf : sF.bits id = none := hI.not_recvD_bits id hrdNone
      have habF' : sF.aborted = false := hI.aborted_eq.trans habF
      simp only [simOuter, h1, h0, habF, hspT, hid, hrdNone, decide_false, decide_true,
        Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none, ↓reduceIte,
        ↓reduceDIte, ProbOracleComp.runWith_bind, runWith_qIdeal_corruptInput cap h0,
        HComState.stepInput, HComState.stepSender, hI.cap_eq, hbf, Option.isNone_none,
        Bool.and_self, PMF.pure_bind, runWith_qIdeal_backdoor, HComState.stepBackdoor, habF',
        Bool.not_false, Function.update_self, Option.isSome_some, ProbOracleComp.runWith_pure,
        PMF.pure_map, sS', sF', b]
    · exact realStep_outer_pure (by
        simp [hComHybrid0, h0, h1, habF, hspT, hid, hrdNone, StateT.run, sS'])

private theorem stepCC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF)
    {k₁ : HComExecSpec (.inl (1, x)) × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : HComExecSpec (.inl (1, x)) × (HComSimState (cap κ) κ × HComState) → PMF Bool}
    (hk : ∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) :
    CloseTo
      ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C (.inl (1, x)) t).bind k₁)
      ((idealStep cap κ C (.inl (1, x)) (sS, sF)).bind k₂)
      (budgetCC (sS, sF)) := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepCC_pure_exact hk (sF.stepReceiver x).1 ?_ (fun Δ _ => ?_) hI le_rfl
  · rw [idealStep_inl_of_notMem cap κ h1]
    simp [HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide, hsF]
  · refine realStep_inl_pure h1 ?_
    simp only [hComHybrid0, h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, StateT.run]
    cases x with
    | commit _ _ | openLin _ => rfl
    | queryCommit id =>
      dsimp only [HComState.stepReceiver]
      rw [hI.aborted_eq]
      by_cases hd : (sS.recvD id).isSome
      · simp [hd, (hI.recvD_iff id).mp hd]
      · simp [hd, Bool.eq_false_iff.mpr fun h => hd ((hI.recvD_iff id).mpr h)]
    | queryOpen ids =>
      dsimp only [HComState.stepReceiver]
      rw [hI.aborted_eq]
      cases hro : sS.recvOpen ids with
      | some y =>
        obtain ⟨hdel, hop⟩ := (hI.recvOpen_iff ids y).mp hro
        simp [hdel, hop]
      | none => simp [hI.not_recvOpen_del ids hro]

/-! ### Main statistical closeness theorem for `C = {0}` -/

/-- Unconditional statistical closeness `≤ ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ` when
committer `0` is corrupted and verifier `1` is honest (`0 ∈ C ∧ 1 ∉ C`). -/
theorem closeTo_exec_corruptCommitter (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    CloseTo (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval
      (((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  let c := cap κ
  have hinitInv : InvCC c κ ({} : HComSimState c κ) { cap := c } :=
    { cap_eq := rfl
      msgLen_eq := fun _ => rfl
      sub_not_both := fun _ h => by simp at h
      sub_rc := fun _ => rfl
      sub_del_imp := fun _ h => by simp at h
      aborted_eq := rfl
      chal_imp := fun _ h => by cases h
      chal_sep := fun _ h => by cases h
      no_chal := fun _ => ⟨rfl, rfl, rfl⟩
      pre_verify_dk := fun _ _ => rfl
      not_setupPassed := fun _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
      setupPassed_imp := fun h => by cases h
      recvD_iff := fun _ => by simp
      recvD_bits := fun _ _ h => by cases h
      not_recvD_bits := fun _ _ => rfl
      recvOpen_iff := fun _ _ => by simp
      not_recvOpen_del := fun _ _ => rfl }
  have hinitK : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      kernelCC (({} : HComSimState c κ), { cap := c }) := by
    simp only [kernelCC, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine Prod.ext rfl (funext fun sid => ?_)
    by_cases h : sid < 4 * κ <;> simp [realStateCC, hComOTLen, c]
  refine closeTo_exec_hCom_of_kernel cap κ C (fun st => InvCC c κ st.1 st.2) kernelCC budgetCC
    (((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) hinitK ⟨hinitInv, by simp [budgetCC]⟩ ?_ Z z
  intro q sS sF k₁ k₂ hI hk
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
  · fin_cases i
    · dsimp only
      refine stepCC_pure_exact hk none (idealStep_inl_of_mem cap κ h0 x sS sF) (fun Δ _ => ?_)
        hI le_rfl
      rw [realStep_inl]
      simp [h0]
    · dsimp only
      exact stepCC_party1 h1 x hI hk
  · exact stepCC_pure_exact hk (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
      (fun Δ _ => realStep_inr_inl cap κ C i x (realStateCC sS Δ)) hI le_rfl
  · cases nq with
    | startCommitterSetup | sendSetupResponse _ | sendCommit _ | sendOpen _ =>
      exact stepCC_outer_noop hk _ hI
        (by
          simp only [simOuter, h0, decide_true, Bool.true_or, ↓reduceIte,
            ProbOracleComp.runWith_pure]
          rfl)
        fun _ => by simp [hComHybrid0, realStateCC, h0, StateT.run]
    | startVerifierSetup => exact stepCC_startVerifierSetup h1 hI hk
    | sendSetupChallenge => exact stepCC_sendSetupChallenge h0 h1 hI hk
    | verifySetup resp => exact stepCC_verifySetup h0 h1 resp hI hk
    | recvCommit id d => exact stepCC_recvCommit h0 h1 id d hI hk
    | recvOpen ids y tag => exact stepCC_recvOpen h0 h1 ids y tag hI hk
    | abort =>
      have hI' : InvCC c κ { sS with aborted := true } { sF with aborted := true } :=
        { hI with
          aborted_eq := rfl
          chal_sep := fun _ _ ha => by cases ha
          pre_verify_dk := fun ha => by cases ha }
      refine stepCC_pure_exact hk (.inr (.inl .ack)) ?_ (fun Δ _ => ?_) hI' (by simp [budgetCC])
      · rw [idealStep_outer]
        simp [simOuter, h1, runWith_qIdeal_backdoor, HComState.stepBackdoor]
      · exact realStep_outer_pure (by simp [hComHybrid0, h1, StateT.run])
  · exact stepCC_sub h0 h1 sid rq hI hk

end Cslib.Crypto.Protocols.UC.HCom
