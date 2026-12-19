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
  sub_rc : ∀ j : Fin (4 * κ),
    (sS.sub j.val).ot.receiverChoice = if sS.verifierSetup then some false else none
  sub_del_imp : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true →
    sS.verifierSetup = true ∧ (sS.sub j.val).ot.senderMsgs.isSome = true
  aborted_eq : sF.aborted = sS.aborted
  chal_imp : ∀ es, sS.chalEs = some es →
    sS.verifierSetup = true ∧
    ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false ∧
      (sS.sub j.val).ot.senderMsgs.isSome = true
  chal_sep : ∀ es, sS.chalEs = some es → sS.aborted = false → sS.extractedU = none →
    SeparatedEs c κ sS.sub es
  no_chal : sS.chalEs = none → sS.deltaKnown = ∅
  pre_verify_dk : sS.aborted = false → sS.setupPassed = false → sS.deltaKnown = ∅
  not_setupPassed : sS.setupPassed = false → ∀ id, sS.recvD id = none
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

/-- Budgeted single-step coupling obligation for query `q` from `(sS, sF)`. -/
private def StepCC (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) : Prop :=
  ∀ (k₁ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool)
    (k₂ : HComExecSpec q × (HComSimState (cap κ) κ × HComState) → PMF Bool),
    (∀ r s'', InvCC (cap κ) κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCC s'')) →
    CloseTo ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁)
      ((idealStep cap κ C q (sS, sF)).bind k₂) (budgetCC (sS, sF))

/-- Evaluates `checkSetupResp` on `Δ` and its induced OT outputs `simSelectOT sub j (Δ j)`. -/
private def setupCheckAt {c κ : ℕ} (sub : ℕ → FixedLenOTState) (es : List (List Bool))
    (resp : SetupResp) (Δ : BitString (4 * κ)) : Bool :=
  checkSetupResp c κ (List.ofFn Δ) (List.ofFn fun j => simSelectOT sub j (Δ j)) es resp

/-- Evaluates `checkOpenMsg` on `Δ` and its induced OT outputs `simSelectOT sub j (Δ j)`. -/
private def openCheckAt {κ : ℕ} (sub : ℕ → FixedLenOTState) (recvD : ℕ → Option Bool)
    (ids : List ℕ) (y : Bool) (tag : List Bool) (Δ : BitString (4 * κ)) : Bool :=
  checkOpenMsg κ (List.ofFn Δ) (List.ofFn fun j => simSelectOT sub j (Δ j)) recvD ids y tag

/-- Restricts bitstring `w` to coordinates in `S`, zeroing coordinates outside `S`. -/
private def maskVec {m : ℕ} (S : Finset (Fin m)) (w : BitString m) : BitString m :=
  fun j => if j ∈ S then w j else false

/-! ### Reusable algebraic, probability, and step-lifting helpers -/

private theorem maskVec_univ {m : ℕ} (w : BitString m) : maskVec Finset.univ w = w :=
  funext fun _ => by simp [maskVec]

private theorem InvCC.setupPassed_of_no_chal {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) (hchal : sS.chalEs = none) : sS.setupPassed = false :=
  Bool.eq_false_iff.mpr fun h => by simpa [hchal] using (hI.setupPassed_imp h).1

private theorem invCC_abort {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) {dk : Finset (Fin (4 * κ))} (hdk : sS.deltaKnown ⊆ dk)
    (hno : sS.chalEs = none → dk = ∅) (dv : BitString (4 * κ)) :
    InvCC c κ { sS with aborted := true, deltaKnown := dk, deltaVals := dv }
      { sF with aborted := true } :=
  { hI with
    aborted_eq := rfl
    chal_sep := fun _ _ ha => by cases ha
    no_chal := hno
    pre_verify_dk := fun ha => by cases ha
    setupPassed_imp := fun hsp => by
      obtain ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
      exact ⟨hcs, uStar, hext, fun j hj => hU j fun hm => hj (hdk hm)⟩ }

private theorem invCC_abort_same {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) :
    InvCC c κ { sS with aborted := true } { sF with aborted := true } :=
  invCC_abort hI (Finset.Subset.refl _) hI.no_chal sS.deltaVals

private theorem invCC_budget_of_sub_update {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (hI : InvCC c κ sS sF) (vs' : Bool) (sub' : ℕ → FixedLenOTState)
    (hrc' : ∀ j : Fin (4 * κ),
      (sub' j.val).ot.receiverChoice = if vs' then some false else none)
    (hdel' : ∀ j : Fin (4 * κ), (sub' j.val).ot.delivered = true →
      vs' = true ∧ (sub' j.val).ot.senderMsgs.isSome = true)
    (hfrozen : ∀ es, sS.chalEs = some es →
      vs' = true ∧ ∀ j : Fin (4 * κ), sub' j.val = sS.sub j.val) :
    InvCC c κ { sS with verifierSetup := vs', sub := sub' } sF ∧
      budgetCC ({ sS with verifierSetup := vs', sub := sub' }, sF) ≤ budgetCC (sS, sF) := by
  have hMainEq (es) (hchal : sS.chalEs = some es) :
      simMainDiffs (c := c) (κ := κ) sub' = simMainDiffs sS.sub :=
    funext fun j => by simp only [simMainDiffs, (hfrozen es hchal).2 j]
  refine ⟨{ hI with
      sub_rc := hrc'
      sub_del_imp := hdel'
      chal_imp := fun es hchal =>
        ⟨(hfrozen es hchal).1, fun j => by
          simpa only [(hfrozen es hchal).2 j] using (hI.chal_imp es hchal).2 j⟩
      chal_sep := fun es hchal hab hext =>
        match hI.chal_sep es hchal hab hext with
        | ⟨a, b, hinj, hsep⟩ =>
          ⟨a, b, hinj, fun r => by simpa only [simFullDiff, (hfrozen es hchal).2] using hsep r⟩
      setupPassed_imp := fun hsp => by
        obtain ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
        obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hcs
        exact ⟨hcs, uStar, hext, fun j hj => by simpa only [hMainEq es hchal] using hU j hj⟩ }, ?_⟩
  dsimp only [budgetCC]
  cases hchal : sS.chalEs with
  | none => exact le_rfl
  | some es => simp [hMainEq es hchal]

private theorem toOuterMeasure_uniform_subset_match_le {m : ℕ} {E : Set (BitString m)}
    {S : Finset (Fin m)} {target : BitString m}
    (hsub : ∀ w ∈ E, ∀ j ∈ S, w j = target j) :
    (PMF.uniformOfFintype (BitString m)).toOuterMeasure E ≤ (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  have hm := toOuterMeasure_affSet_match_eq (K := ∅) (Finset.disjoint_empty_left S) 0 target
  simp only [affSet_empty] at hm
  exact hm ▸ (PMF.uniformOfFintype (BitString m)).toOuterMeasure.mono fun w hw => hsub w hw

private theorem eq_xor_of_xor_and_ne {tag a δ d z : Bool}
    (h : tag = ((a ^^ (δ && d)) ^^ (δ && z))) (hne : z ≠ d) : δ = (tag ^^ a) := by
  revert tag a δ d z
  decide

private theorem ofList_simFullDiff_eq {c κ : ℕ} (sub : ℕ → FixedLenOTState) (j : Fin (4 * κ)) :
    ofList c (simFullDiff c sub j) = simMainDiffs (c := c) (κ := κ) sub j := by
  cases h : (sub j.val).ot.senderMsgs with
  | none =>
    ext i
    simp only [simFullDiff, simMainDiffs, h, ofList, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, Nat.lt_add_right κ i.isLt, ↓reduceIte, Option.getD_some]
    rfl
  | some msgs =>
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
  simp only [simSelectOT, h, OTMessages.select, xorList_select msgs.m₀ msgs.m₁ δ hidsL]
  rw [← ofList_simFullDiff_eq sub j, linVec_dotProduct_ofList _ hids]
  simp [simFullDiff, h]

private theorem measure_verifySetup_subset_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    (es : List (List Bool)) (resp : SetupResp) (S sampleSet : Finset (Fin (4 * κ)))
    (hSsub : S ⊆ sampleSet)
    (hbad : ∀ j ∈ S, ∃ t : Fin κ,
      resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j)) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | setupCheckAt (c := c) sub es resp (maskVec sampleSet w) = true } ≤
      (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  classical
  let target : BitString (4 * κ) := fun j =>
    if h : ∃ t : Fin κ,
        resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c sub j) then
      match (sub j.val).ot.senderMsgs with
      | some msgs =>
        (resp.tags.getD (Classical.choose h).val []).getD j.val false ^^
          checkVal c (Classical.choose h).val (es.getD (Classical.choose h).val []) msgs.m₀
      | none => false
    else false
  refine toOuterMeasure_uniform_subset_match_le (S := S) (target := target) fun w hw j hj => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  have hex := hbad j hj
  have hcheck := (checkSetupResp_eq_true_iff ..).mp hw (Classical.choose hex) j
  rw [List.getD_ofFn, List.getD_ofFn, checkVal_simSelectOT hm] at hcheck
  have hfix := eq_xor_of_xor_and_ne hcheck (Classical.choose_spec hex)
  simpa only [maskVec, hSsub hj, ↓reduceIte, target, hex, ↓reduceDIte, hm] using hfix

private theorem measure_verifySetup_caseB_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    {es : List (List Bool)} (hsep : SeparatedEs c κ sub es) (resp : SetupResp) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | setupCheckAt (c := c) sub es resp w = true } ≤ (2 : ℝ≥0∞)⁻¹ ^ κ := by
  classical
  obtain ⟨a, b, hinjAB, hpair⟩ := hsep
  let t (r : Fin κ) := Classical.choose (hpair r)
  let pickB (r : Fin κ) : Bool :=
    decide (resp.ys.getD (t r).val false =
      checkVal c (t r).val (es.getD (t r).val []) (simFullDiff c sub (a r)))
  let pick (r : Fin κ) : Fin (4 * κ) := if pickB r then b r else a r
  have hinj : Function.Injective pick := fun r₁ r₂ h =>
    congrArg Prod.fst (hinjAB (a₁ := (r₁, pickB r₁)) (a₂ := (r₂, pickB r₂)) h)
  have hle := measure_verifySetup_subset_le hmsg es resp (Finset.univ.image pick) Finset.univ
    (Finset.subset_univ _) fun j hj => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
      refine ⟨t r, ?_⟩
      dsimp only [pick, pickB]
      split_ifs with h1
      · rw [of_decide_eq_true h1]
        exact Classical.choose_spec (hpair r)
      · exact of_decide_eq_false (Bool.eq_false_iff.mpr h1)
  simpa only [maskVec_univ, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] using hle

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
      obtain ⟨hvs, hsm⟩ := hI.sub_del_imp ⟨i, hi⟩ (hall i hi).2
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp hsm
      simp [OTState.receiverOutput, (hall i hi).1, (hall i hi).2, hm, hI.sub_rc ⟨i, hi⟩, hvs,
        simSelectOT, hi]⟩)
    (fun hall =>
      (pollFixedLenSubState_eq_ready (qs := fun i =>
          if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ (Δ ⟨i, h⟩) else []) fun i hi => by
        obtain ⟨hvs, hsm⟩ := hI.sub_del_imp ⟨i, hi⟩ (hall i hi).2
        obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp hsm
        simp [OTState.receiverOutput, realStateCC, hi, (hall i hi).1, (hall i hi).2, hm, hvs,
          simSelectOT]).trans
        (congrArg StringOTPollResult.ready (congrArg List.ofFn (funext fun j => by simp [j.isLt]))))
  exact ⟨hrel.1, hrel.2.1, fun qs hq =>
    let ⟨hr, hall⟩ := hrel.2.2 qs hq
    ⟨hr, fun j => ⟨(hall j.val j.isLt).1, (hall j.val j.isLt).2,
      (hI.sub_del_imp j (hall j.val j.isLt).1).2⟩⟩⟩

private theorem stepCC_pure_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ Δ, (sS.verifierSetup = true → Δ ∈ affSet sS.deltaKnown sS.deltaVals) →
      realStep cap κ C q (realStateCC sS Δ) = PMF.pure (r, realStateCC sS' Δ))
    (hI' : InvCC (cap κ) κ sS' sF') (hbud : budgetCC (sS', sF') ≤ budgetCC (sS, sF))
    (hvs : sS'.verifierSetup = sS.verifierSetup)
    (hdk : sS'.deltaKnown = sS.deltaKnown)
    (hdv : sS'.deltaVals = sS.deltaVals) : StepCC cap κ C q sS sF := by
  intro k₁ k₂ hk
  have heq : ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁) =
      (kernelCC (sS', sF')).bind fun t => k₁ (r, t) := by
    dsimp only [kernelCC]
    simp only [hvs, hdk, hdv]
    by_cases hv : sS.verifierSetup = true
    · simp only [hv, ↓reduceIte, PMF.bind_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => ?_
      rw [hreal Δ (fun _ => (PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ), PMF.pure_bind]
    · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      rw [hreal 0 (fun h => absurd h hv), PMF.pure_bind]
  rw [heq, hideal, PMF.pure_bind]
  exact (hk r (sS', sF') hI').mono hbud

private theorem stepCC_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF : HComState} (r : HComNetR) (hI : InvCC (cap κ) κ sS sF)
    (hideal : ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF =
      PMF.pure ((r, sS), sF))
    (hreal : ∀ Δ, ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateCC sS Δ).1 =
      pure (r, (realStateCC sS Δ).1)) :
    StepCC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepCC_pure_exact (.inr (.inl r)) (by rw [idealStep_outer, hideal, PMF.pure_map])
    (fun Δ _ => realStep_outer_pure (hreal Δ)) hI le_rfl rfl rfl rfl

private theorem kernelCC_bind_branch_split {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : HComExecQ} {sS : HComSimState (cap κ) κ} {sF sFPass sFFail : HComState}
    {S K' : Finset (Fin (4 * κ))} {dv : BitString (4 * κ) → BitString (4 * κ)}
    {pass : BitString (4 * κ) → Bool}
    {sPass sFail : BitString (4 * κ) → HComSimState (cap κ) κ}
    {r : HComExecSpec q}
    {k₁ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    (hvs : sS.verifierSetup = true)
    (haff : ∀ w,
      affSet (sS.deltaKnown ∪ S) (fun j => if j ∈ sS.deltaKnown then sS.deltaVals j else w j) =
        affSet K' (dv w))
    (hPassF : ∀ w, (sPass w).verifierSetup = true ∧ (sPass w).deltaKnown = K' ∧
      (sPass w).deltaVals = dv w)
    (hFailF : ∀ w, (sFail w).verifierSetup = true ∧ (sFail w).deltaKnown = K' ∧
      (sFail w).deltaVals = dv w)
    (hreal : ∀ w Δ, Δ ∈ affSet K' (dv w) →
      realStep cap κ C q (realStateCC sS Δ) =
        if pass w then PMF.pure (r, realStateCC (sPass w) Δ)
        else PMF.pure (r, realStateCC (sFail w) Δ)) :
    ((kernelCC (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then (kernelCC (sPass w, sFPass)).bind fun t => k₁ (r, t)
        else (kernelCC (sFail w, sFFail)).bind fun t => k₁ (r, t) := by
  dsimp only [kernelCC]
  simp only [hvs, ↓reduceIte, PMF.bind_map, Function.comp_def]
  rw [uniform_affSet_split (S := S) sS.deltaVals, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
  have hsplit : PMF.uniformOfFinset
      (affSet (sS.deltaKnown ∪ S) (fun j => if j ∈ sS.deltaKnown then sS.deltaVals j else w j))
      (affSet_nonempty _ _) =
      PMF.uniformOfFinset (affSet K' (dv w)) (affSet_nonempty _ _) := by
    congr 1
    exact haff w
  rw [hsplit]
  obtain ⟨hp1, hp2, hp3⟩ := hPassF w
  obtain ⟨hf1, hf2, hf3⟩ := hFailF w
  cases hp : pass w <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, hp1, hp2, hp3, hf1, hf2, hf3, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => ?_
    rw [hreal w Δ ((PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ), hp]
    simp

private theorem closeTo_bind_branch_abort {c κ : ℕ} {α : Type}
    {sS : HComSimState c κ} {sF : HComState} (hI : InvCC c κ sS sF)
    {dk : Finset (Fin (4 * κ))} (hdk : sS.deltaKnown ⊆ dk)
    (hno : sS.chalEs = none → dk = ∅) (dv : BitString (4 * κ) → BitString (4 * κ))
    (pass : BitString (4 * κ) → Bool)
    {f₁ f₂ : BitString (4 * κ) → PMF Bool} {r : α} {δp ε : ℝ≥0∞}
    {k₁ : α × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool}
    {k₂ : α × (HComSimState c κ × HComState) → PMF Bool}
    (hk : ∀ r' s'', InvCC c κ s''.1 s''.2 →
      CloseTo ((kernelCC s'').bind fun t => k₁ (r', t)) (k₂ (r', s'')) (budgetCC s''))
    (hpass : ∀ w, pass w = true → CloseTo (f₁ w) (f₂ w) δp)
    (hbound : (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure { w | pass w = true } *
      δp ≤ ε) :
    let sFail (w : BitString (4 * κ)) : HComSimState c κ :=
      { sS with aborted := true, deltaKnown := dk, deltaVals := dv w }
    CloseTo
      ((PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then f₁ w
        else (kernelCC (sFail w, { sF with aborted := true })).bind fun t => k₁ (r, t))
      ((PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then f₂ w
        else k₂ (r, (sFail w, { sF with aborted := true }))) ε := by
  refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (BitString (4 * κ)))
    (err := fun w => if pass w then δp else 0) fun w _ => ?_).mono ?_
  · cases hp : pass w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbf : budgetCC ({ sS with aborted := true, deltaKnown := dk, deltaVals := dv w },
          { sF with aborted := true }) = 0 := by simp [budgetCC]
      exact hbf ▸ hk r _ (invCC_abort hI hdk hno (dv w))
    · simpa only [↓reduceIte] using hpass w hp
  · have htsum : (∑' w : BitString (4 * κ),
        (PMF.uniformOfFintype (BitString (4 * κ))) w * if pass w then δp else 0) =
        (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure { w | pass w = true } * δp := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun w => by cases hp : pass w <;> simp [hp]
    exact htsum ▸ hbound

private theorem runWith_qIdeal_abort {cap : ℕ → ℕ} {C : Finset (Fin 2)} {α : Type}
    (a : α) (sF : HComState) :
    ProbOracleComp.runWith (hComIdealOracle cap C)
      (qIdeal (.inr .abort) >>= fun _ => pure a) sF =
      PMF.pure (a, { sF with aborted := true }) := by
  simp [runWith_qIdeal_backdoor, HComState.stepBackdoor]

private theorem runWith_qIdeal_open {cap : ℕ → ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    {α : Type} (ids : List ℕ) (a : α) {sF : HComState}
    (hallF : sF.allCommitted ids = true) (habF : sF.aborted = false) :
    ProbOracleComp.runWith (hComIdealOracle cap C)
      (qIdeal (.inl (0, .openLin ids)) >>= fun _ =>
        qIdeal (.inr (.deliverOpen ids)) >>= fun _ => pure a) sF =
      PMF.pure (a, { sF with
        opened := Function.update sF.opened ids (some (xorBits sF.bits ids))
        openDelivered := Function.update sF.openDelivered ids true }) := by
  simp [runWith_qIdeal_corruptInput cap h0, HComState.stepInput, HComState.stepSender, hallF,
    runWith_qIdeal_backdoor, HComState.stepBackdoor, habF]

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
        extractedU := strictMajorityVec (simMainDiffs (c := c) (κ := κ) sS.sub) } sF :=
  let hspF := hI.setupPassed_of_no_chal hchal
  { hI with
    chal_imp := fun _ h' => Option.some.inj h' ▸ ⟨hvsT, hready⟩
    chal_sep := fun _ h' _ hnone => Option.some.inj h' ▸ hsep hnone
    no_chal := fun h => by simp at h
    setupPassed_imp := fun h => by simp [hspF] at h
    recvD_bits := fun id _ hd => absurd hd (by simp [hI.not_setupPassed hspF id]) }

private theorem stepCC_sendSetupChallenge_ready {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (hchal : sS.chalEs = none) (habF : sS.aborted = false) (hvsT : sS.verifierSetup = true)
    {qs : List (List Bool)} (hpoll : pollFixedLenSubState sS.sub (4 * κ) = .ready qs) :
    StepCC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  intro k₁ k₂ hk
  let P := simMainDiffs (c := cap κ) (κ := κ) sS.sub
  let extU := strictMajorityVec P
  let μ := PMF.uniformOfFintype (Fin κ → BitString (cap κ))
  let esOf (esVec : Fin κ → BitString (cap κ)) := List.ofFn fun t => List.ofFn (esVec t)
  let rCh (esVec) : HComExecSpec (.inr (.inr (.outer .sendSetupChallenge))) :=
    .inr (.inl (.challenge (some (esOf esVec))))
  let mkS (esVec) := { sS with chalEs := some (esOf esVec), extractedU := extU }
  have hready := ((pollFixedLenSubState_realStateCC hI 0).2.2 qs hpoll).2
  have hspF := hI.setupPassed_of_no_chal hchal
  have hRHS : ((idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF)).bind k₂) =
      μ.bind fun esVec => k₂ (rCh esVec, (mkS esVec, sF)) := by
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, hchal, habF, hvsT, hpoll, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _),
      ProbOracleComp.runWith_pure, pmf_norm, μ, esOf, rCh, mkS, extU, P]
  have hLHS : ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) t).bind k₁) =
      μ.bind fun esVec => (kernelCC (mkS esVec, sF)).bind fun t => k₁ (rCh esVec, t) := by
    simp only [kernelCC, hvsT, show ∀ e, (mkS e).verifierSetup = true from fun _ => hvsT,
      ↓reduceIte, PMF.bind_map, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_).trans
      (PMF.bind_comm _ μ fun Δ esVec => k₁ (rCh esVec, realStateCC (mkS esVec) Δ))
    rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
      ((pollFixedLenSubState_realStateCC hI Δ).2.2 qs hpoll).1,
      closeEval_runFrom_liftDynParty_sample_bind,
      ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _)]
    simp only [pmf_norm, runFrom_eagerFixed_liftDynParty_pure]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => by uc_norm
  rw [hLHS, hRHS, show budgetCC (sS, sF) = ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ by
    simp [budgetCC, habF, hchal]]
  cases hext : extU with
  | some uStar =>
    have hmaj := (strictMajorityVec_eq_some_iff P uStar).mp hext
    refine CloseTo.bind_right _ fun esVec _ =>
      (hk _ _ (invCC_of_sendSetupChallenge hI hchal hvsT hready esVec
        (by simp [P, extU, hext]))).mono ?_
    simpa only [budgetCC, mkS, habF, Bool.false_eq_true, ↓reduceIte, Option.isNone_some, hspF,
      Bool.not_false, extU, hext] using
      (pow_le_pow_of_le_one zero_le (by norm_num)
        (by omega : κ ≤ (Finset.univ.filter fun j : Fin (4 * κ) => P j = uStar).card)).trans
        (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.succ_pos κ))
  | none =>
    obtain ⟨a, b, hdiff, hinjAB⟩ := exists_disjoint_pairs_of_count_le P fun u => by
      have hle := (strictMajorityVec_eq_none_iff P).mp hext u
      omega
    let maskDiff (j : Fin (4 * κ)) (t : Fin κ) :=
      (simFullDiff (cap κ) sS.sub j).getD (cap κ + t.val) false
    refine (CloseTo.bind_of_bad (δ := (2 : ℝ≥0∞)⁻¹ ^ κ) μ _ fun esVec _ hnb => ?_).mono
      ((add_le_add (badChallenges_measure_le P maskDiff a b hdiff) le_rfl).trans_eq
        (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]))
    exact (by simp [budgetCC, mkS, habF, hspF, extU, hext] :
        budgetCC (mkS esVec, sF) = (2 : ℝ≥0∞)⁻¹ ^ κ) ▸
      hk _ _ (invCC_of_sendSetupChallenge hI hchal hvsT hready esVec fun _ =>
        ⟨a, b, hinjAB, fun r => by
          obtain ⟨t, ht⟩ := Classical.not_forall.mp fun hall => hnb ⟨r, hall⟩
          exact ⟨t, by simpa only [checkVal, dotMain, List.getD_ofFn, ofList_ofFn,
            ofList_simFullDiff_eq, maskDiff, P] using ht⟩⟩)

private theorem stepCC_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  cases hchal : sS.chalEs with
  | some es =>
    exact stepCC_outer_noop (.challenge (some es)) hI
      (by simp [simOuter, h1, hchal, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hchal, StateT.run]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · exact stepCC_outer_noop (.challenge none) hI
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
          (sF' := { sF with aborted := true }) (.inr (.inl (.challenge none))) ?_ (fun Δ _ => ?_)
          (invCC_abort_same hI) (by simp [budgetCC]) rfl rfl rfl
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, runWith_qIdeal_backdoor,
            HComState.stepBackdoor]
        · rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
            (pollFixedLenSubState_realStateCC hI Δ).1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
          uc_norm
      | pending =>
        refine stepCC_pure_exact (.inr (.inl (.challenge none))) ?_ (fun Δ _ => ?_)
          hI le_rfl rfl rfl rfl
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, ProbOracleComp.runWith_pure]
        · rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
            (pollFixedLenSubState_realStateCC hI Δ).2.1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
          uc_norm
      | ready qs =>
        exact stepCC_sendSetupChallenge_ready h0 h1 hI hchal habF hvsT hpoll

private theorem verifySetup_split_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF)
    (habF : sS.aborted = false) (hspF : sS.setupPassed = false)
    {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (k₁ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool)
    (k₂ : HComExecSpec (.inr (.inr (.outer (.verifySetup resp)))) ×
      (HComSimState (cap κ) κ × HComState) → PMF Bool) :
    let K := simSetupSampleSet sS es resp
    let pass (w : BitString (4 * κ)) := setupCheckAt (c := cap κ) sS.sub es resp (maskVec K w)
    let sPass (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
      { sS with setupPassed := true, deltaKnown := K, deltaVals := maskVec K w }
    let sFail (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
      { sS with aborted := true, deltaKnown := K, deltaVals := maskVec K w }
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
  intro K pass sPass sFail
  obtain ⟨hvsT, hready⟩ := hI.chal_imp es hchal
  have hdk : sS.deltaKnown = ∅ := hI.pre_verify_dk habF hspF
  have hchkEq (w Δ : BitString (4 * κ)) (hΔ : Δ ∈ affSet K (maskVec K w)) :
      setupCheckAt (c := cap κ) sS.sub es resp Δ = pass w := by
    refine Bool.eq_iff_iff.mpr ?_
    dsimp only [pass, setupCheckAt]
    rw [checkSetupResp_eq_true_iff, checkSetupResp_eq_true_iff]
    refine forall₂_congr fun t j => ?_
    obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hready j).2.2
    rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, List.getD_ofFn,
      checkVal_simSelectOT hm, checkVal_simSelectOT hm]
    by_cases hj : j ∈ K
    · rw [(mem_affSet_iff.mp hΔ) j hj]
    · dsimp only [K, simSetupSampleSet] at hj
      cases hext : sS.extractedU with
      | none => simp [hext] at hj
      | some uStar =>
        simp only [hext, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
          Finset.mem_filter] at hj
        have hDiff : resp.ys.getD t.val false =
            checkVal (cap κ) t.val (es.getD t.val []) (simFullDiff (cap κ) sS.sub j) :=
          Classical.byContradiction fun hne => hj.2 ⟨hj.1, t, hne⟩
        simp only [hDiff, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  refine ⟨kernelCC_bind_branch_split (S := K) (K' := K) (dv := maskVec K)
      (pass := pass) (sPass := sPass) (sFail := sFail) hvsT (fun w => by
        ext Δ
        simp only [hdk, mem_affSet_iff, Finset.empty_union, Finset.notMem_empty, ↓reduceIte,
          maskVec]
        exact forall_congr' fun j => forall_congr' fun hj => by simp [hj])
      (fun _ => ⟨hvsT, rfl, rfl⟩) (fun _ => ⟨hvsT, rfl, rfl⟩) (fun w Δ hΔ => by
        split_ifs with hp
        all_goals exact realStep_outer_pure (by
          simp [hComHybrid0, h0, h1, habF, hspF, hvsT, hchal,
            show checkSetupResp (cap κ) κ (List.ofFn Δ)
                (List.ofFn fun j => simSelectOT sS.sub j (Δ j)) es resp = pass w from hchkEq w Δ hΔ,
            hp, StateT.run, sPass, sFail])),
      ?_⟩
  rw [idealStep_outer]
  simp only [simOuter, h1, h0, habF, hspF, hvsT, hchal, decide_false, Bool.or_self,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, eval_uniformBits, uniformList, pmf_norm, List.getD_ofFn]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
  have hchk : checkSetupResp (cap κ) κ (List.ofFn fun j => if j ∈ K then w j else false)
      (List.ofFn fun j => simSelectOT sS.sub j (if j ∈ K then w j else false)) es resp =
      pass w := rfl
  dsimp only [K, sPass, sFail] at hchk ⊢
  rw [hchk]
  cases hp : pass w
  · simp only [Bool.false_eq_true, ↓reduceIte, runWith_qIdeal_abort, PMF.pure_bind,
      hvsT, hchal, hspF]
    rfl
  · simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind, hvsT, hchal, habF]
    rfl

private theorem stepCC_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.verifySetup resp)))) sS sF := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup || sS.chalEs.isNone) = true
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hg
    exact stepCC_outer_noop .ack hI
      (by rcases hg with ((h | h) | h) | h <;> simp [simOuter, h1, h, ProbOracleComp.runWith_pure])
      fun _ => by
        rcases hg with ((h | h) | h) | h <;> simp [hComHybrid0, realStateCC, h1, h, StateT.run]
  · have hgf : (sS.aborted || sS.setupPassed || !sS.verifierSetup || sS.chalEs.isNone) = false :=
      Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isNone_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspF⟩, _⟩, hcs⟩
    obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hcs
    intro k₁ k₂ hk
    let hmsg (j : Fin (4 * κ)) := ((hI.chal_imp es hchal).2 j).2.2
    have hsplit := verifySetup_split_eq h0 h1 resp hI habF hspF hchal k₁ k₂
    let K := simSetupSampleSet sS es resp
    have hdkSub : sS.deltaKnown ⊆ K := hI.pre_verify_dk habF hspF ▸ Finset.empty_subset K
    cases hext : sS.extractedU with
    | none =>
      have hss : K = Finset.univ := by simp [K, simSetupSampleSet, hext]
      rw [hsplit.1, hsplit.2, show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ κ by
        simp [budgetCC, habF, hchal, hspF, hext]]
      refine closeTo_bind_branch_abort hI hdkSub (fun h => by simp [hchal] at h) (maskVec K)
        (fun w => setupCheckAt (c := cap κ) sS.sub es resp (maskVec K w))
        (δp := 1) hk (fun _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp) ?_
      simpa only [mul_one, hss, maskVec_univ] using
        measure_verifySetup_caseB_le hmsg (hI.chal_sep es hchal habF hext) resp
    | some uStar =>
      let G := Finset.univ.filter fun j : Fin (4 * κ) =>
        simMainDiffs (c := cap κ) (κ := κ) sS.sub j = uStar
      let S := G.filter fun j => ∃ t : Fin κ, resp.ys.getD t.val false ≠
        checkVal (cap κ) t.val (es.getD t.val []) (simFullDiff (cap κ) sS.sub j)
      have hss : K = Finset.univ \ (G \ S) := by simp [K, simSetupSampleSet, hext, G, S]
      have hcardRem : 4 * κ - K.card = (G \ S).card := by
        rw [hss, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
          Nat.sub_sub_self ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))]
      rw [hsplit.1, hsplit.2, show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ G.card by
        simp [budgetCC, habF, hchal, hspF, hext, G]]
      refine closeTo_bind_branch_abort hI hdkSub (fun h => by simp [hchal] at h) (maskVec K)
        (fun w => setupCheckAt (c := cap κ) sS.sub es resp (maskVec K w))
        (δp := (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card) hk (fun w _ => ?_) ?_
      · let sPass : HComSimState (cap κ) κ :=
          { sS with setupPassed := true, deltaKnown := K, deltaVals := maskVec K w }
        exact (by simp [budgetCC, sPass, habF, hchal, hcardRem] :
            budgetCC (sPass, sF) = (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card) ▸
          hk (.inr (.inl .ack)) (sPass, sF) { hI with
            no_chal := fun h => by simp [sPass, hchal] at h
            pre_verify_dk := fun _ hs => by simp [sPass] at hs
            not_setupPassed := fun hs => by simp [sPass] at hs
            setupPassed_imp := fun _ => ⟨by simp [sPass, hchal], uStar, hext, fun j hj => by
              simp only [sPass, hss, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hj
              exact (Finset.mem_filter.mp hj.1).2⟩ }
      · exact (mul_le_mul_of_nonneg_right (measure_verifySetup_subset_le hmsg es resp S K
            (fun j hj => by simp [hss, hj]) fun j hj => (Finset.mem_filter.mp hj).2)
          zero_le).trans_eq
          (by rw [← pow_add, add_comm,
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)])

private theorem realStep_recvOpen_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} (habF : sS.aborted = false) (hspT : sS.setupPassed = true)
    (hroNone : sS.recvOpen ids = none) (hallD : ids.all (fun id => (sS.recvD id).isSome) = true)
    (hvsT : sS.verifierSetup = true) {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (Δ : BitString (4 * κ)) (dk : Finset (Fin (4 * κ)) := sS.deltaKnown)
    (dv : BitString (4 * κ) := sS.deltaVals) :
    realStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (realStateCC sS Δ) =
      if openCheckAt sS.sub sS.recvD ids y tag Δ then
        PMF.pure (.inr (.inl .ack), realStateCC
          { sS with
            recvOpen := Function.update sS.recvOpen ids (some y)
            deltaKnown := dk
            deltaVals := dv } Δ)
      else PMF.pure (.inr (.inl .ack), realStateCC
        { sS with aborted := true, deltaKnown := dk, deltaVals := dv } Δ) := by
  cases hpass : openCheckAt sS.sub sS.recvD ids y tag Δ
  all_goals
    dsimp only [openCheckAt] at hpass
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact realStep_outer_pure (by
      simp [hComHybrid0, h0, h1, habF, hspT, hroNone, hallD, hvsT, hchal, hpass, StateT.run])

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
    (hids : ∀ id ∈ ids, id < cap κ) :
    StepCC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  obtain ⟨hvsT, hready⟩ := hI.chal_imp es hchal
  have hckΔ (Δ : BitString (4 * κ)) (hΔ : Δ ∈ affSet sS.deltaKnown sS.deltaVals) :
      openCheckAt sS.sub sS.recvD ids y tag Δ =
        openCheckAt sS.sub sS.recvD ids y tag sS.deltaVals := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [openCheckAt, openCheckAt, checkOpenMsg_eq_true_iff, checkOpenMsg_eq_true_iff]
    refine forall_congr' fun j => ?_
    obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hready j).2.2
    rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, List.getD_ofFn,
      xorList_simSelectOT hm hids, xorList_simSelectOT hm hids]
    by_cases hj : j ∈ sS.deltaKnown
    · rw [(mem_affSet_iff.mp hΔ) j hj]
    · simp only [hU j hj, hy, Bool.xor_comm (xorBits sS.recvD ids), Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
  cases hck : openCheckAt sS.sub sS.recvD ids y tag sS.deltaVals
  · refine stepCC_pure_exact (sS' := { sS with aborted := true })
      (sF' := { sF with aborted := true }) (.inr (.inl .ack)) ?_
      (fun Δ hΔ => by
        rw [realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal Δ,
          hckΔ Δ (hΔ hvsT), hck]
        rfl)
      (invCC_abort_same hI) (by simp [budgetCC]) rfl rfl rfl
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
      decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
      ↓reduceIte, ← hy, beq_self_eq_true]
    rw [openCheckAt] at hck
    simp only [hck, Bool.false_eq_true, ↓reduceIte, runWith_qIdeal_abort, PMF.pure_map]
  · let sS' : HComSimState (cap κ) κ :=
      { sS with recvOpen := Function.update sS.recvOpen ids (some y) }
    let sF' : HComState :=
      { sF with
        opened := Function.update sF.opened ids (some y)
        openDelivered := Function.update sF.openDelivered ids true }
    have hI' : InvCC (cap κ) κ sS' sF' :=
      { hI with
        recvOpen_iff := fun ids' y' => by
          rcases eq_or_ne ids' ids with rfl | h
          · simp [sS', sF']
          · update_simp [sS', sF'] using hI.recvOpen_iff ids' y'
        not_recvOpen_del := fun ids' hnone => by
          rcases eq_or_ne ids' ids with rfl | h
          · simp [sS'] at hnone
          · update_simp [sS', sF'] at hnone ⊢
            exact hI.not_recvOpen_del ids' hnone }
    refine stepCC_pure_exact (sS' := sS') (sF' := sF') (.inr (.inl .ack)) ?_
      (fun Δ hΔ => by
        rw [realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal Δ,
          hckΔ Δ (hΔ hvsT), hck]
        rfl)
      hI' (by simp [budgetCC, sS']) rfl rfl rfl
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
      decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
      ↓reduceIte, ← hy, beq_self_eq_true]
    rw [openCheckAt] at hck
    simp only [hck, ↓reduceIte, runWith_qIdeal_open h0 ids _ hallF (hI.aborted_eq.trans habF),
      hxorF, ← hy, PMF.pure_map, sS', sF', hspT, hext, habF]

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
    (hallF : sF.allCommitted ids = true) (hids : ∀ id ∈ ids, id < cap κ) :
    StepCC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  intro k₁ k₂ hk
  obtain ⟨hvsT, hready⟩ := hI.chal_imp es hchal
  let deltaAll (w : BitString (4 * κ)) (j) := if j ∈ sS.deltaKnown then sS.deltaVals j else w j
  let pass (w : BitString (4 * κ)) := openCheckAt sS.sub sS.recvD ids y tag (deltaAll w)
  let sPass (w : BitString (4 * κ)) : HComSimState (cap κ) κ :=
    { sS with
      recvOpen := Function.update sS.recvOpen ids (some y)
      deltaKnown := Finset.univ
      deltaVals := deltaAll w }
  let sFail (w) := { sS with aborted := true, deltaKnown := Finset.univ, deltaVals := deltaAll w }
  let sFPass : HComState :=
    { sF with
      opened := Function.update sF.opened ids (some (xorBits sF.bits ids))
      openDelivered := Function.update sF.openDelivered ids true }
  have hLHS := kernelCC_bind_branch_split (q := .inr (.inr (.outer (.recvOpen ids y tag))))
    (sF := sF) (sFPass := sFPass) (sFFail := { sF with aborted := true }) (S := Finset.univ)
    (K' := Finset.univ) (dv := deltaAll) (pass := pass) (sPass := sPass) (sFail := sFail)
    (r := .inr (.inl .ack)) (k₁ := k₁) hvsT
    (fun _ => by simp only [Finset.union_eq_right.mpr (Finset.subset_univ _), deltaAll])
    (fun _ => ⟨hvsT, rfl, rfl⟩) (fun _ => ⟨hvsT, rfl, rfl⟩) fun w Δ hΔ => by
      rw [show Δ = deltaAll w from funext fun j => mem_affSet_iff.mp hΔ j (Finset.mem_univ j)]
      exact realStep_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal
        (deltaAll w) Finset.univ (deltaAll w)
  have hRHS : ((idealStep cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) (sS, sF)).bind k₂) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then k₂ (.inr (.inl .ack), (sPass w, sFPass))
        else k₂ (.inr (.inl .ack), (sFail w, { sF with aborted := true })) := by
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
      decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
      ↓reduceIte, beq_false_of_ne hy, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      eval_uniformBits, uniformList, pmf_norm, List.getD_ofFn]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    have hchk : checkOpenMsg κ (List.ofFn (deltaAll w))
        (List.ofFn fun j => simSelectOT sS.sub j (deltaAll w j)) sS.recvD ids y tag = pass w := rfl
    dsimp only [deltaAll, sPass, sFail, sFPass] at hchk ⊢
    rw [hchk]
    cases hp : pass w
    · simp only [Bool.false_eq_true, ↓reduceIte, runWith_qIdeal_abort, PMF.pure_bind, hspT, hext]
    · simp only [↓reduceIte, runWith_qIdeal_open h0 ids _ hallF (hI.aborted_eq.trans habF),
        PMF.pure_bind, hspT, hext, habF]
  rw [hLHS, hRHS, show budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - sS.deltaKnown.card) by
    simp [budgetCC, habF, hchal, hspT]]
  refine closeTo_bind_branch_abort hI (Finset.subset_univ _) (fun h => by simp [hchal] at h)
    deltaAll pass (δp := 1) hk (fun _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp) ?_
  rw [mul_one, show 4 * κ - sS.deltaKnown.card = sS.deltaKnownᶜ.card by simp [Finset.card_compl]]
  let target : BitString (4 * κ) := fun j =>
    match (sS.sub j.val).ot.senderMsgs with
    | some msgs => tag.getD j.val false ^^ xorList msgs.m₀ ids
    | none => false
  refine toOuterMeasure_uniform_subset_match_le (S := sS.deltaKnownᶜ) (target := target)
    fun w hw j hj => ?_
  have hjnotK : j ∉ sS.deltaKnown := Finset.mem_compl.mp hj
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hready j).2.2
  have hcheck := (checkOpenMsg_eq_true_iff ..).mp hw j
  simp only [List.getD_ofFn, deltaAll, hjnotK, ↓reduceIte, xorList_simSelectOT hm hids,
    hU j hjnotK] at hcheck
  simpa only [target, hm] using eq_xor_of_xor_and_ne hcheck fun h =>
    hy (by rw [← h, Bool.xor_comm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false])

private theorem stepCC_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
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
        obtain ⟨_, hb⟩ := hI.recvD_bits id d hd
        exact ⟨d, hd, by simpa [hext] using hb⟩
    have hallF : sF.allCommitted ids = true := List.all_eq_true.mpr fun id hid => by
      obtain ⟨_, _, hb⟩ := hmatch id hid
      simp [hb]
    have hxorF : xorBits sF.bits ids = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)) := by
      rw [← linVec_dotProduct_eq_xorBits sF.bits hids, ← linVec_dotProduct_eq_xorBits sS.recvD hids,
        ← Bool.add_eq_xor, ← dotProduct_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ ids
      · obtain ⟨d, hd, hb⟩ := hmatch i.val hi
        simp [hd, hb, Bool.add_eq_xor]
      · simp [linVec_apply_of_notMem hi, Bool.mul_eq_and]
    by_cases hy : y = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar))
    · exact stepCC_recvOpen_match h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
        hallF hxorF hids
    · exact stepCC_recvOpen_mismatch h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
        hallF hids

/-! ### Exact steps (`sub`, `startVerifierSetup`, `recvCommit`, `abort`, party inputs) -/

private theorem stepCC_sub {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.sub sid rq))) sS sF := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  let sS' : HComSimState (cap κ) κ := { sS with sub := Function.update sS.sub sid p.2 }
  obtain ⟨_, _, hdelP, _, hrcAll, hsmEq, _, _, hfrzAll, hcommAll⟩ :=
    routedPure_fixedLen_fields rq (sS.sub sid)
  have hfrozen (es) (hchal : sS.chalEs = some es) (j : Fin (4 * κ)) :
      Function.update sS.sub sid p.2 j.val = sS.sub j.val := by
    rcases eq_or_ne j.val sid with hjs | hjs
    · obtain ⟨hd, ha, hsm⟩ := (hI.chal_imp es hchal).2 j
      simpa [hjs] using hfrzAll h1 (hjs ▸ hd) (hjs ▸ ha) (hjs ▸ hsm)
    · exact Function.update_of_ne hjs p.2 sS.sub
  obtain ⟨hI', hbud⟩ := invCC_budget_of_sub_update hI sS.verifierSetup
    (Function.update sS.sub sid p.2)
    (fun j => by
      rcases eq_or_ne j.val sid with h | h
      · simpa [h] using (hrcAll h1).trans (h ▸ hI.sub_rc j)
      · update_simp using hI.sub_rc j)
    (fun j hd => by
      rcases eq_or_ne j.val sid with h | h
      · simp only [h, Function.update_self] at hd ⊢
        rcases hdelP hd with hd0 | ⟨hsm0, hrc0⟩
        · obtain ⟨hvs, hsm0⟩ := hI.sub_del_imp j (h ▸ hd0)
          exact ⟨hvs, (congrArg Option.isSome (hsmEq (h ▸ hsm0))).trans (h ▸ hsm0)⟩
        · exact ⟨Bool.eq_true_of_not_eq_false fun hv => by simp [h ▸ hI.sub_rc j, hv] at hrc0,
            (congrArg Option.isSome (hsmEq hsm0)).trans hsm0⟩
      · update_simp at hd ⊢
        exact hI.sub_del_imp j hd)
    (fun es hchal => ⟨(hI.chal_imp es hchal).1, hfrozen es hchal⟩)
  refine stepCC_pure_exact (sS' := sS') (.inr (.inr p.1)) ?_ (fun Δ _ => ?_) hI' hbud rfl rfl rfl
  · rw [idealStep_inr]
    simp [hComSim0, h0, ProbOracleComp.runWith_pure, p, sS']
  · rw [realStep_sub]
    have hchal_eq : (realStateCC sS Δ).1 = (realStateCC sS' Δ).1 := by
      cases hchal : sS.chalEs with
      | none => simp only [realStateCC, sS', hchal, Option.map_none]
      | some es =>
        have hqs : (fun j : Fin (4 * κ) => simSelectOT sS.sub j (Δ j)) =
            fun j => simSelectOT (Function.update sS.sub sid p.2) j (Δ j) :=
          funext fun j => by simp only [simSelectOT, ← hfrozen es hchal j]
        simp [realStateCC, sS', hchal, hqs]
    let pR := routedPure C fotFixedLenInput fotFixedLenBackdoor rq ((realStateCC sS Δ).2 sid)
    have hpair : pR.1 = p.1 ∧ pR.2 = (realStateCC sS' Δ).2 sid := by
      by_cases hlt : sid < 4 * κ
      · simpa only [pR, realStateCC, hlt, ↓reduceDIte, sS', Function.update_self] using
          hcommAll h1 (if sS.verifierSetup then some (Δ ⟨sid, hlt⟩) else none)
            (by cases hv : sS.verifierSetup <;> simp [hI.sub_rc ⟨sid, hlt⟩, hv])
      · simp [pR, realStateCC, hlt, sS', p]
    refine congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hpair.1)
      (Prod.ext hchal_eq (funext fun sid' => ?_)))
    rcases eq_or_ne sid' sid with rfl | heq
    · simpa only [Function.update_self] using hpair.2
    · simp only [Function.update_of_ne heq, realStateCC, sS']

private theorem stepCC_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer .startVerifierSetup))) sS sF := by
  by_cases hvs : sS.verifierSetup = true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hvs, ProbOracleComp.runWith_pure])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hvs, StateT.run]
  · intro k₁ k₂ hk
    have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchalNone : sS.chalEs = none := by
      cases h : sS.chalEs with
      | none => rfl
      | some es => exact absurd (hI.chal_imp es h).1 hvs
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hsubJ (j : Fin (4 * κ)) : sub' j.val =
        { sS.sub j.val with ot := { (sS.sub j.val).ot with receiverChoice := some false } } := by
      simp [sub', j.isLt, hI.sub_rc j, hvsF]
    obtain ⟨hI', hbud⟩ := invCC_budget_of_sub_update hI true sub'
      (fun j => by simp [hsubJ j])
      (fun j hd =>
        ⟨rfl, by simpa [hsubJ j] using (hI.sub_del_imp j (by simpa [hsubJ j] using hd)).2⟩)
      (fun _ h => absurd h (by simp [hchalNone]))
    have heq : ((kernelCC (sS, sF)).bind fun t =>
          (realStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) t).bind k₁) =
        (kernelCC (sS', sF)).bind fun t => k₁ (.inr (.inl .ack), t) := by
      dsimp only [kernelCC]
      simp only [hvsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, sS', hI.no_chal hchalNone,
        affSet_empty]
      rw [realStep_outer]
      dsimp only [hComHybrid0, realStateCC, hComOTCount, hComOTLen, StateT.run]
      simp only [h1, hvsF, decide_false, Option.isSome_none, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, uniformList,
        pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
      rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_chooseLoop h1 ..),
        runFrom_eagerFixed_liftDynParty_pure]
      uc_norm
      congr 1
      refine Prod.ext rfl (Prod.ext (by simp [realStateCC, hchalNone]) (funext fun sid => ?_))
      by_cases hlt : sid < 4 * κ
      · simp [chooseFixedLenSubState, realStateCC, sub', hlt, hvsF, hI.sub_rc ⟨sid, hlt⟩]
      · simp [chooseFixedLenSubState, realStateCC, sub', hlt]
    have hideal : idealStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) (sS, sF) =
        PMF.pure (.inr (.inl .ack), (sS', sF)) := by
      rw [idealStep_outer]
      simp [simOuter, h1, hvsF, ProbOracleComp.runWith_pure, sS', sub']
    rw [heq, hideal, PMF.pure_bind]
    exact (hk _ _ hI').mono hbud

private theorem stepCC_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.recvCommit id d)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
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
    refine stepCC_pure_exact (sS' := sS') (sF' := sF') (.inr (.inl .ack)) ?_
      (fun _ _ => realStep_outer_pure (by
        simp [hComHybrid0, h0, h1, habF, hspT, hid, hrdNone, StateT.run, sS']))
      hI' (by simp [budgetCC, sS']) rfl rfl rfl
    rw [idealStep_outer]
    simp only [simOuter, h1, h0, habF, hspT, hid, hrdNone, decide_false, decide_true,
      Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none, ↓reduceIte,
      ↓reduceDIte, ProbOracleComp.runWith_bind, runWith_qIdeal_corruptInput cap h0,
      HComState.stepInput, HComState.stepSender, hI.cap_eq, hI.not_recvD_bits id hrdNone,
      Option.isNone_none, Bool.and_self, PMF.pure_bind, runWith_qIdeal_backdoor,
      HComState.stepBackdoor, hI.aborted_eq.trans habF, Bool.not_false, Function.update_self,
      Option.isSome_some, ProbOracleComp.runWith_pure, PMF.pure_map, sS', sF', b]

private theorem stepCC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF) : StepCC cap κ C (.inl (1, x)) sS sF := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepCC_pure_exact (sF.stepReceiver x).1 ?_ (fun _ _ => ?_) hI le_rfl rfl rfl rfl
  · rw [idealStep_inl_of_notMem cap κ h1]
    simp [HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide, hsF]
  · refine realStep_inl_pure h1 ?_
    simp only [hComHybrid0, h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, StateT.run]
    cases x with
    | commit _ _ | openLin _ => rfl
    | queryCommit id =>
      simp [HComState.stepReceiver, hI.aborted_eq, Bool.eq_iff_iff.mpr (hI.recvD_iff id).symm]
    | queryOpen ids =>
      cases hro : sS.recvOpen ids with
      | some y => simp [HComState.stepReceiver, hro, (hI.recvOpen_iff ids y).mp hro]
      | none => simp [HComState.stepReceiver, hro, hI.aborted_eq, hI.not_recvOpen_del ids hro]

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
      sub_rc := fun _ => rfl
      sub_del_imp := fun _ h => by simp at h
      aborted_eq := rfl
      chal_imp := fun _ h => by cases h
      chal_sep := fun _ h => by cases h
      no_chal := fun _ => rfl
      pre_verify_dk := fun _ _ => rfl
      not_setupPassed := fun _ _ => rfl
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
    (((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) hinitK ⟨hinitInv, by simp [budgetCC]⟩
    (fun q sS sF k₁ k₂ hI hk => ?_) Z z
  suffices StepCC cap κ C q sS sF from this k₁ k₂ hk
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
  · fin_cases i
    · exact stepCC_pure_exact none (idealStep_inl_of_mem cap κ h0 x sS sF)
        (fun _ _ => by simp [realStep_inl, h0]) hI le_rfl rfl rfl rfl
    · exact stepCC_party1 h1 x hI
  · exact stepCC_pure_exact (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
      (fun Δ _ => realStep_inr_inl cap κ C i x (realStateCC sS Δ)) hI le_rfl rfl rfl rfl
  · cases nq with
    | startCommitterSetup | sendSetupResponse _ | sendCommit _ | sendOpen _ =>
      exact stepCC_outer_noop _ hI
        (by
          simp only [simOuter, h0, decide_true, Bool.true_or, ↓reduceIte,
            ProbOracleComp.runWith_pure]
          rfl)
        fun _ => by simp [hComHybrid0, realStateCC, h0, StateT.run]
    | startVerifierSetup => exact stepCC_startVerifierSetup h1 hI
    | sendSetupChallenge => exact stepCC_sendSetupChallenge h0 h1 hI
    | verifySetup resp => exact stepCC_verifySetup h0 h1 resp hI
    | recvCommit id d => exact stepCC_recvCommit h0 h1 id d hI
    | recvOpen ids y tag => exact stepCC_recvOpen h0 h1 ids y tag hI
    | abort =>
      refine stepCC_pure_exact (sS' := { sS with aborted := true })
        (sF' := { sF with aborted := true }) (.inr (.inl .ack)) ?_
        (fun _ _ => realStep_outer_pure (by simp [hComHybrid0, h1, StateT.run]))
        (invCC_abort_same hI) (by simp [budgetCC]) rfl rfl rfl
      rw [idealStep_outer]
      simp [simOuter, h1, runWith_qIdeal_backdoor, HComState.stepBackdoor]
  · exact stepCC_sub h0 h1 sid rq hI

end Cslib.Crypto.Protocols.UC.HCom
