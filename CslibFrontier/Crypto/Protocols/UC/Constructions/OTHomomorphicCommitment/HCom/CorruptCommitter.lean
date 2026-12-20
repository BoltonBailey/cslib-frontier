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

@[local simp]
private theorem budgetCC_aborted {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (h : sS.aborted = true) : budgetCC (sS, sF) = 0 := by
  simp [budgetCC, h]

@[local simp]
private theorem budgetCC_no_chal {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    (ha : sS.aborted = false) (hc : sS.chalEs = none) :
    budgetCC (sS, sF) = ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
  simp [budgetCC, ha, hc]

@[local simp]
private theorem budgetCC_setupPassed {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    {es : List (List Bool)} (ha : sS.aborted = false) (hc : sS.chalEs = some es)
    (hs : sS.setupPassed = true) :
    budgetCC (sS, sF) = (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - sS.deltaKnown.card) := by
  simp [budgetCC, ha, hc, hs]

@[local simp]
private theorem budgetCC_pre_verify {c κ : ℕ} {sS : HComSimState c κ} {sF : HComState}
    {es : List (List Bool)} (ha : sS.aborted = false) (hc : sS.chalEs = some es)
    (hs : sS.setupPassed = false) :
    budgetCC (sS, sF) =
      match sS.extractedU with
      | some uStar =>
        (2 : ℝ≥0∞)⁻¹ ^ (Finset.univ.filter fun j : Fin (4 * κ) =>
          simMainDiffs (c := c) (κ := κ) sS.sub j = uStar).card
      | none => (2 : ℝ≥0∞)⁻¹ ^ κ := by
  simp [budgetCC, ha, hc, hs]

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
    setupPassed_imp := fun hsp =>
      let ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
      ⟨hcs, uStar, hext, fun j hj => hU j fun hm => hj (hdk hm)⟩ }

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
      sub_rc := hrc', sub_del_imp := hdel'
      chal_imp := fun es hc => ⟨(hfrozen es hc).1, fun j => by
        simpa only [(hfrozen es hc).2 j] using (hI.chal_imp es hc).2 j⟩
      chal_sep := fun es hc hab hext =>
        let ⟨a, b, hinj, hsep⟩ := hI.chal_sep es hc hab hext
        ⟨a, b, hinj, fun r => by simpa only [simFullDiff, (hfrozen es hc).2] using hsep r⟩
      setupPassed_imp := fun hsp =>
        let ⟨hcs, uStar, hext, hU⟩ := hI.setupPassed_imp hsp
        let ⟨es, hc⟩ := Option.isSome_iff_exists.mp hcs
        ⟨hcs, uStar, hext, fun j hj => (hMainEq es hc).symm ▸ hU j hj⟩ }, ?_⟩
  cases hchal : sS.chalEs <;> simp [budgetCC, hchal, hMainEq]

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
    simp [simFullDiff, simMainDiffs, h, ofList, List.getD_eq_getElem?_getD,
      Nat.lt_add_right κ i.isLt, Bool.zero_eq_false]
  | some msgs =>
    simpa only [simFullDiff, simMainDiffs, h] using
      ofList_listXor_pair_le (Nat.le_add_right c κ) msgs.m₀ msgs.m₁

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
  refine toOuterMeasure_uniform_subset_match_le (S := S)
    (target := fun j => if h : j ∈ S then match (sub j.val).ot.senderMsgs with
      | some msgs => (resp.tags.getD (Classical.choose (hbad j h)).val []).getD j.val false ^^
          checkVal c (Classical.choose (hbad j h)).val
            (es.getD (Classical.choose (hbad j h)).val []) msgs.m₀
      | none => false else false) fun w hw j hj => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  have hcheck := (checkSetupResp_eq_true_iff ..).mp hw (Classical.choose (hbad j hj)) j
  rw [List.getD_ofFn, List.getD_ofFn, checkVal_simSelectOT hm] at hcheck
  simpa only [maskVec, hSsub hj, ↓reduceIte, hj, ↓reduceDIte, hm] using
    eq_xor_of_xor_and_ne hcheck (Classical.choose_spec (hbad j hj))

private theorem measure_verifySetup_caseB_le {c κ : ℕ} {sub : ℕ → FixedLenOTState}
    (hmsg : ∀ j : Fin (4 * κ), (sub j.val).ot.senderMsgs.isSome = true)
    {es : List (List Bool)} (hsep : SeparatedEs c κ sub es) (resp : SetupResp) :
    (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure
      { w | setupCheckAt (c := c) sub es resp w = true } ≤ (2 : ℝ≥0∞)⁻¹ ^ κ := by
  classical
  obtain ⟨a, b, hinjAB, hpair⟩ := hsep
  let pickB (r : Fin κ) : Bool := decide (resp.ys.getD (Classical.choose (hpair r)).val false =
    checkVal c (Classical.choose (hpair r)).val
      (es.getD (Classical.choose (hpair r)).val []) (simFullDiff c sub (a r)))
  let pick (r : Fin κ) : Fin (4 * κ) := if pickB r then b r else a r
  have hinj : Function.Injective pick := fun r₁ r₂ h =>
    congrArg Prod.fst (hinjAB (a₁ := (r₁, pickB r₁)) (a₂ := (r₂, pickB r₂)) h)
  simpa only [maskVec_univ, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] using
    measure_verifySetup_subset_le hmsg es resp (Finset.univ.image pick) Finset.univ
      (Finset.subset_univ _) fun j hj => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
        refine ⟨Classical.choose (hpair r), ?_⟩
        dsimp only [pick, pickB]
        split_ifs with h1
        · exact of_decide_eq_true h1 ▸ Classical.choose_spec (hpair r)
        · exact of_decide_eq_false (Bool.eq_false_iff.mpr h1)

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
      simp [OTState.receiverOutput, hall i hi, hm, hI.sub_rc ⟨i, hi⟩, hvs, simSelectOT, hi]⟩)
    (fun hall => by
      simpa only [Fin.is_lt, ↓reduceDIte] using pollFixedLenSubState_eq_ready
        (sub := (realStateCC sS Δ).2) (k := 4 * κ)
        (qs := fun i => if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ (Δ ⟨i, h⟩) else [])
        fun i hi => by
          obtain ⟨hvs, hsm⟩ := hI.sub_del_imp ⟨i, hi⟩ (hall i hi).2
          obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp hsm
          simp [OTState.receiverOutput, realStateCC, hi, hall i hi, hm, hvs, simSelectOT])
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
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hdk : sS'.deltaKnown = sS.deltaKnown := by rfl)
    (hdv : sS'.deltaVals = sS.deltaVals := by rfl) : StepCC cap κ C q sS sF := by
  intro k₁ k₂ hk
  rw [hideal, PMF.pure_bind, show ((kernelCC (sS, sF)).bind fun t =>
      (realStep cap κ C q t).bind k₁) = (kernelCC (sS', sF')).bind fun t => k₁ (r, t) by
    simp only [kernelCC, hvs, hdk, hdv]
    cases hv : sS.verifierSetup
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
        hreal 0 (fun h => absurd h (by simp [hv]))]
    · simp only [↓reduceIte, PMF.bind_map, Function.comp_def]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => by
        rw [hreal Δ (fun _ => (PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ), PMF.pure_bind]]
  exact (hk r (sS', sF') hI').mono hbud

private theorem stepCC_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComNetR)
    (hideal : ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF =
      PMF.pure ((r, sS'), sF'))
    (hreal : ∀ Δ, (sS.verifierSetup = true → Δ ∈ affSet sS.deltaKnown sS.deltaVals) →
      ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateCC sS Δ).1 =
        pure (r, (realStateCC sS' Δ).1))
    (hI' : InvCC (cap κ) κ sS' sF') (hbud : budgetCC (sS', sF') ≤ budgetCC (sS, sF))
    (hsub : sS'.sub = sS.sub := by rfl)
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hdk : sS'.deltaKnown = sS.deltaKnown := by rfl)
    (hdv : sS'.deltaVals = sS.deltaVals := by rfl) :
    StepCC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepCC_pure_exact (sS' := sS') (sF' := sF') (.inr (.inl r))
    (by rw [idealStep_outer, hideal, PMF.pure_map])
    (fun Δ hΔ => (realStep_outer_pure (sub := (realStateCC sS Δ).2) (hreal Δ hΔ)).trans
      (congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (by simp only [realStateCC, hsub, hvs])))))
    hI' hbud hvs hdk hdv

private theorem stepCC_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF : HComState} (r : HComNetR) (hI : InvCC (cap κ) κ sS sF)
    (hsim : simOuter C nq sS = pure (r, sS))
    (hreal : ∀ Δ, ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateCC sS Δ).1 =
      pure (r, (realStateCC sS Δ).1)) :
    StepCC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepCC_outer_pure r (by rw [hsim, ProbOracleComp.runWith_pure]) (fun Δ _ => hreal Δ) hI le_rfl

private theorem stepCC_branch_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF sFPass : HComState} (hI : InvCC (cap κ) κ sS sF)
    {es : List (List Bool)} (hchal : sS.chalEs = some es) {S K' : Finset (Fin (4 * κ))}
    (hK' : sS.deltaKnown ∪ S = K') (dv : BitString (4 * κ) → BitString (4 * κ))
    (pass : BitString (4 * κ) → Bool) (sPass : BitString (4 * κ) → HComSimState (cap κ) κ)
    (δp : ℝ≥0∞) (hdv : ∀ w, ∀ j ∈ K', dv w j = if j ∈ sS.deltaKnown then sS.deltaVals j else w j)
    (hreal : ∀ w Δ, Δ ∈ affSet K' (dv w) →
      ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateCC sS Δ).1 =
        if pass w then pure (.ack, (realStateCC (sPass w) Δ).1)
        else pure (.ack, (realStateCC
          { sS with aborted := true, deltaKnown := K', deltaVals := dv w } Δ).1))
    {k : List Bool → ProbOracleComp HComIdealNetSpec (HComNetR × HComSimState (cap κ) κ)}
    (hsim : simOuter C nq sS = (ProbOracleComp.sample (uniformBits (4 * κ)) >>= k))
    (hk' : ∀ w : BitString (4 * κ),
      ProbOracleComp.runWith (hComIdealOracle cap C) (k (List.ofFn w)) sF =
        if pass w then PMF.pure ((.ack, sPass w), sFPass)
        else PMF.pure ((.ack, { sS with aborted := true, deltaKnown := K', deltaVals := dv w }),
          { sF with aborted := true }))
    (hpass : ∀ w, pass w = true →
      (InvCC (cap κ) κ (sPass w) sFPass ∧ budgetCC (sPass w, sFPass) ≤ δp) ∨ δp = 1)
    (hbound : (PMF.uniformOfFintype (BitString (4 * κ))).toOuterMeasure { w | pass w = true } *
      δp ≤ budgetCC (sS, sF))
    (hPsub : ∀ w, (sPass w).sub = sS.sub := by intro _; rfl)
    (hPvs : ∀ w, (sPass w).verifierSetup = sS.verifierSetup := by intro _; rfl)
    (hPdk : ∀ w, (sPass w).deltaKnown = K' := by intro _; rfl)
    (hPdv : ∀ w, (sPass w).deltaVals = dv w := by intro _; rfl) :
    StepCC cap κ C (.inr (.inr (.outer nq))) sS sF := by
  intro k₁ k₂ hk
  have hvs : sS.verifierSetup = true := (hI.chal_imp es hchal).1
  let sFail (w) := { sS with aborted := true, deltaKnown := K', deltaVals := dv w }
  rw [show ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer nq))) t).bind k₁) =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then (kernelCC (sPass w, sFPass)).bind fun t => k₁ (.inr (.inl .ack), t)
        else (kernelCC (sFail w, { sF with aborted := true })).bind fun t =>
          k₁ (.inr (.inl .ack), t) by
      simp only [kernelCC, hvs, ↓reduceIte, PMF.bind_map, Function.comp_def]
      rw [uniform_affSet_split (S := S) sS.deltaVals, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
      rw [show PMF.uniformOfFinset _ (affSet_nonempty _ _) =
          PMF.uniformOfFinset (affSet K' (dv w)) (affSet_nonempty _ _) by
        congr 1
        exact Finset.ext fun Δ => by grind [mem_affSet_iff]]
      cases hp : pass w <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, hPvs w, hvs, hPdk w, hPdv w,
          show (sFail w).verifierSetup = true from hvs, PMF.bind_map]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun Δ hΔ => by
          have hr := hreal w Δ ((PMF.mem_support_uniformOfFinset_iff _ _).mp hΔ)
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at hr
          rw [realStep_outer_pure (sub := (realStateCC sS Δ).2) hr, PMF.pure_bind]
          simp only [realStateCC, hPsub w, hPvs w, sFail, Function.comp_def],
    show (idealStep cap κ C (.inr (.inr (.outer nq))) (sS, sF)).bind k₂ =
      (PMF.uniformOfFintype (BitString (4 * κ))).bind fun w =>
        if pass w then k₂ (.inr (.inl .ack), (sPass w, sFPass))
        else k₂ (.inr (.inl .ack), (sFail w, { sF with aborted := true })) by
      simp only [idealStep_outer, hsim, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        eval_uniformBits, uniformList, pmf_norm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun w _ => by
        rw [hk' w]
        split_ifs <;> simp [sFail]]
  refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (BitString (4 * κ)))
    (err := fun w => if pass w then δp else 0) fun w _ => ?_).mono ((le_of_eq (by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun w => by cases hp : pass w <;> simp [hp])).trans hbound)
  cases hp : pass w
  · exact (budgetCC_aborted (sS := sFail w) (sF := { sF with aborted := true }) rfl) ▸
      hk _ _ (invCC_abort hI (hK' ▸ Finset.subset_union_left) (by simp [hchal]) (dv w))
  · exact (hpass w hp).elim (fun ⟨hIp, hBp⟩ => (hk _ _ hIp).mono hBp)
      fun h1 => h1 ▸ CloseTo.of_one_sub_mul_le fun _ => by simp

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
  let μ := PMF.uniformOfFintype (Fin κ → BitString (cap κ))
  let esOf (esVec : Fin κ → BitString (cap κ)) := List.ofFn fun t => List.ofFn (esVec t)
  let mkS (esVec) := { sS with chalEs := some (esOf esVec), extractedU := strictMajorityVec P }
  have hready := ((pollFixedLenSubState_realStateCC hI 0).2.2 qs hpoll).2
  have hspF := hI.setupPassed_of_no_chal hchal
  rw [budgetCC_no_chal habF hchal, show ((kernelCC (sS, sF)).bind fun t =>
        (realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) t).bind k₁) =
      μ.bind fun esVec => (kernelCC (mkS esVec, sF)).bind fun t =>
        k₁ (.inr (.inl (.challenge (some (esOf esVec)))), t) by
      simp only [kernelCC, hvsT, show ∀ e, (mkS e).verifierSetup = true from fun _ => hvsT,
        ↓reduceIte, PMF.bind_map, Function.comp_def]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_).trans
        (PMF.bind_comm _ μ fun Δ esVec =>
          k₁ (.inr (.inl (.challenge (some (esOf esVec)))), realStateCC (mkS esVec) Δ))
      rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
        ((pollFixedLenSubState_realStateCC hI Δ).2.2 qs hpoll).1,
        closeEval_runFrom_liftDynParty_sample_bind,
        ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _)]
      simp only [pmf_norm, runFrom_eagerFixed_liftDynParty_pure]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by uc_norm,
    show (idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF)).bind k₂ =
      μ.bind fun esVec => k₂ (.inr (.inl (.challenge (some (esOf esVec)))), (mkS esVec, sF)) by
      rw [idealStep_outer]
      simp [simOuter, h1, h0, hchal, habF, hvsT, hpoll, ProbOracleComp.runWith_sample,
        ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _),
        pmf_norm, μ, esOf, mkS, P]]
  cases hext : strictMajorityVec P with
  | some uStar =>
    have hmaj := (strictMajorityVec_eq_some_iff P uStar).mp hext
    have hle : κ ≤ (Finset.univ.filter fun j : Fin (4 * κ) => P j = uStar).card := by omega
    exact CloseTo.bind_right _ fun esVec _ =>
      (hk _ _ (invCC_of_sendSetupChallenge hI hchal hvsT hready esVec (by simp [P, hext]))).mono
        (by simpa [mkS, habF, hspF, hext] using (pow_le_pow_of_le_one zero_le (by norm_num)
          hle).trans (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.succ_pos κ)))
  | none =>
    obtain ⟨a, b, hdiff, hinjAB⟩ := exists_disjoint_pairs_of_count_le P fun u => by
      have := (strictMajorityVec_eq_none_iff P).mp hext u
      omega
    refine (CloseTo.bind_of_bad (δ := (2 : ℝ≥0∞)⁻¹ ^ κ) μ _ fun esVec _ hnb => ?_).mono
      ((add_le_add (badChallenges_measure_le P
        (fun j t => (simFullDiff (cap κ) sS.sub j).getD (cap κ + t.val) false) a b hdiff)
        le_rfl).trans_eq (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]))
    exact (by simp [mkS, habF, hspF, hext] : budgetCC (mkS esVec, sF) = (2 : ℝ≥0∞)⁻¹ ^ κ) ▸
      hk _ _ (invCC_of_sendSetupChallenge hI hchal hvsT hready esVec fun _ =>
        ⟨a, b, hinjAB, fun r =>
        let ⟨t, ht⟩ := Classical.not_forall.mp fun hall => hnb ⟨r, hall⟩
        ⟨t, by simpa only [checkVal, dotMain, List.getD_ofFn, ofList_ofFn,
          ofList_simFullDiff_eq, P] using ht⟩⟩)

private theorem stepCC_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  cases hchal : sS.chalEs with
  | some es =>
    exact stepCC_outer_noop (.challenge (some es)) hI (by simp [simOuter, h1, hchal])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hchal, StateT.run]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · exact stepCC_outer_noop (.challenge none) hI (by simp [simOuter, h1, hchal, hg]) fun _ => by
        cases sS.aborted <;> cases sS.verifierSetup <;>
          simp_all [hComHybrid0, realStateCC, StateT.run]
    · obtain ⟨habF, hvsT⟩ : sS.aborted = false ∧ sS.verifierSetup = true := by grind
      cases hpoll : pollFixedLenSubState sS.sub (4 * κ) with
      | aborted =>
        exact stepCC_pure_exact (sS' := { sS with aborted := true })
          (sF' := { sF with aborted := true }) (.inr (.inl (.challenge none)))
          (by simp [idealStep_outer, simOuter, h1, hchal, habF, hvsT, hpoll,
            runWith_qIdeal_backdoor, HComState.stepBackdoor])
          (fun Δ _ => by
            rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
              (pollFixedLenSubState_realStateCC hI Δ).1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
            uc_norm) (invCC_abort_same hI) (by simp)
      | pending =>
        exact stepCC_pure_exact (.inr (.inl (.challenge none)))
          (by simp [idealStep_outer, simOuter, h1, hchal, habF, hvsT, hpoll])
          (fun Δ _ => by
            rw [realStep_sendSetupChallenge_poll h1 hchal habF hvsT Δ,
              (pollFixedLenSubState_realStateCC hI Δ).2.1 hpoll,
              runFrom_eagerFixed_liftDynParty_pure]
            uc_norm) hI le_rfl
      | ready qs => exact stepCC_sendSetupChallenge_ready h0 h1 hI hchal habF hvsT hpoll

private theorem setupCheckAt_eq_of_mem_affSet {c κ : ℕ} {sS : HComSimState c κ}
    {es : List (List Bool)} {resp : SetupResp}
    (hmsg : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = true)
    (w Δ : BitString (4 * κ))
    (hΔ : Δ ∈ affSet (simSetupSampleSet sS es resp) (maskVec (simSetupSampleSet sS es resp) w)) :
    setupCheckAt (c := c) sS.sub es resp Δ =
      setupCheckAt (c := c) sS.sub es resp (maskVec (simSetupSampleSet sS es resp) w) := by
  rw [Bool.eq_iff_iff]
  simp only [setupCheckAt, checkSetupResp_eq_true_iff]
  refine forall₂_congr fun t j => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hmsg j)
  simp only [List.getD_ofFn, checkVal_simSelectOT hm]
  by_cases hj : j ∈ simSetupSampleSet sS es resp
  · rw [(mem_affSet_iff.mp hΔ) j hj]
  · cases hext : sS.extractedU <;> simp only [simSetupSampleSet, hext, Finset.mem_univ,
      not_true_eq_false, Finset.mem_sdiff, true_and, not_not, Finset.mem_filter] at hj
    have := Classical.byContradiction fun hne => hj.2 ⟨hj.1, t, hne⟩
    grind

private theorem stepCC_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.verifySetup resp)))) sS sF := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup || sS.chalEs.isNone) = true
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hg
    rcases hg with ((h | h) | h) | h <;> exact stepCC_outer_noop .ack hI
      (by simp [simOuter, h1, h]) fun _ => by simp [hComHybrid0, realStateCC, h1, h, StateT.run]
  · obtain ⟨habF, hspF, es, hchal⟩ : sS.aborted = false ∧ sS.setupPassed = false ∧
        ∃ es, sS.chalEs = some es := by cases h : sS.chalEs <;> grind
    obtain ⟨hvsT, hready⟩ := hI.chal_imp es hchal
    let K := simSetupSampleSet sS es resp
    let pass (w) := setupCheckAt (c := cap κ) sS.sub es resp (maskVec K w)
    let sPass (w) := { sS with setupPassed := true, deltaKnown := K, deltaVals := maskVec K w }
    let δp : ℝ≥0∞ := if sS.extractedU.isSome then (2 : ℝ≥0∞)⁻¹ ^ (4 * κ - K.card) else 1
    refine stepCC_branch_abort (sFPass := sF) hI hchal (S := K) (K' := K)
      (by simp [hI.pre_verify_dk habF hspF]) (maskVec K) pass sPass δp
      (fun w j hj => by simp [hI.pre_verify_dk habF hspF, maskVec, hj])
      (fun w Δ hΔ => by
        cases hp : pass w <;> simp [hComHybrid0, realStateCC, h0, h1, habF, hspF, hvsT, hchal,
          show checkSetupResp (cap κ) κ (List.ofFn Δ) _ es resp = _ from
            (setupCheckAt_eq_of_mem_affSet (fun j => (hready j).2.2) w Δ hΔ).trans hp,
          StateT.run, sPass])
      (by simp only [simOuter, h1, h0, habF, hspF, hvsT, hchal, decide_false, Bool.or_self,
            Bool.false_eq_true, Bool.not_true, ↓reduceIte]
          rfl)
      (fun w => by
        simp only [List.getD_ofFn]
        change ProbOracleComp.runWith _ (if pass w then _ else _) _ = _
        cases hp : pass w <;> simp only [Bool.false_eq_true, ↓reduceIte, runWith_qIdeal_abort,
          ProbOracleComp.runWith_pure, sPass, K, hvsT, hchal, habF, hspF] <;> rfl)
      (fun w _ => match hext : sS.extractedU with
        | none => Or.inr (by simp [δp, hext])
        | some uStar => Or.inl ⟨{ hI with
          no_chal := fun h => by grind, pre_verify_dk := fun _ hs => by cases hs
          not_setupPassed := fun hs => by cases hs
          setupPassed_imp := fun _ => ⟨by simp [sPass, hchal], uStar, hext, fun j hj => by
            simp_all [sPass, K, simSetupSampleSet]⟩ }, by simp [sPass, habF, hchal, δp, hext]⟩) ?_
    cases hext : sS.extractedU with
    | none =>
      simpa [habF, hchal, hspF, hext, δp, pass, K, simSetupSampleSet, maskVec_univ] using
        measure_verifySetup_caseB_le (fun j => (hready j).2.2) (hI.chal_sep es hchal habF hext) resp
    | some uStar =>
      let G := Finset.univ.filter fun j : Fin (4 * κ) =>
        simMainDiffs (c := cap κ) (κ := κ) sS.sub j = uStar
      let S := G.filter fun j => ∃ t : Fin κ, resp.ys.getD t.val false ≠
        checkVal (cap κ) t.val (es.getD t.val []) (simFullDiff (cap κ) sS.sub j)
      have hss : K = (G \ S)ᶜ := by
        simp [K, simSetupSampleSet, hext, G, S, Finset.compl_eq_univ_sdiff]
      simpa only [budgetCC_pre_verify habF hchal hspF, hext, δp, Option.isSome_some, ↓reduceIte,
        show 4 * κ - K.card = (G \ S).card by rw [hss, Finset.card_compl, Fintype.card_fin,
          Nat.sub_sub_self ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))],
        ← pow_add, (add_comm S.card _).trans
          (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ G)), G] using
        mul_le_mul_of_nonneg_right (measure_verifySetup_subset_le (fun j => (hready j).2.2) es
          resp S K (fun j hj => by simp [hss, hj]) fun j hj => (Finset.mem_filter.mp hj).2)
          (zero_le (a := (2 : ℝ≥0∞)⁻¹ ^ (G \ S).card))

private theorem handle_recvOpen_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} (habF : sS.aborted = false) (hspT : sS.setupPassed = true)
    (hroNone : sS.recvOpen ids = none) (hallD : ids.all (fun id => (sS.recvD id).isSome) = true)
    (hvsT : sS.verifierSetup = true) {es : List (List Bool)} (hchal : sS.chalEs = some es)
    (Δ : BitString (4 * κ)) (dk : Finset (Fin (4 * κ)) := sS.deltaKnown)
    (dv : BitString (4 * κ) := sS.deltaVals) :
    ((hComHybrid0 cap κ C).handle (.inr (.recvOpen ids y tag))).run (realStateCC sS Δ).1 =
      if openCheckAt sS.sub sS.recvD ids y tag Δ then
        pure (.ack, (realStateCC { sS with
          recvOpen := Function.update sS.recvOpen ids (some y)
          deltaKnown := dk
          deltaVals := dv } Δ).1)
      else pure (.ack, (realStateCC
        { sS with aborted := true, deltaKnown := dk, deltaVals := dv } Δ).1) := by
  cases hpass : openCheckAt sS.sub sS.recvD ids y tag Δ <;>
    simp [hComHybrid0, realStateCC, h0, h1, habF, hspT, hroNone, hallD, hvsT, hchal,
      show checkOpenMsg κ _ _ _ _ _ _ = _ from hpass, StateT.run]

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
    rw [Bool.eq_iff_iff]
    simp only [openCheckAt, checkOpenMsg_eq_true_iff]
    refine forall_congr' fun j => ?_
    obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hready j).2.2
    by_cases hj : j ∈ sS.deltaKnown
    · simp [xorList_simSelectOT hm hids, (mem_affSet_iff.mp hΔ) j hj]
    · simp [xorList_simSelectOT hm hids, hU j hj, hy, Bool.xor_comm (xorBits sS.recvD ids)]
  have hreal (Δ : BitString (4 * κ)) (hΔ : Δ ∈ affSet sS.deltaKnown sS.deltaVals) :=
    hckΔ Δ hΔ ▸ handle_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal Δ
  cases hck : openCheckAt sS.sub sS.recvD ids y tag sS.deltaVals
  · exact stepCC_outer_pure .ack
      (by simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
            decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
            ↓reduceIte, ← hy, beq_self_eq_true,
            show checkOpenMsg κ _ _ _ _ _ _ = false from hck, runWith_qIdeal_abort])
      (fun Δ hΔ => by simpa [hck] using hreal Δ (hΔ hvsT))
      (invCC_abort_same hI) (by simp)
  · exact stepCC_outer_pure
      (sS' := { sS with recvOpen := Function.update sS.recvOpen ids (some y) })
      (sF' := { sF with
        opened := Function.update sF.opened ids (some y)
        openDelivered := Function.update sF.openDelivered ids true }) .ack
      (by simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
            decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
            ↓reduceIte, beq_self_eq_true, show checkOpenMsg κ _ _ _ _ _ _ = true from hck,
            runWith_qIdeal_open h0 ids _ hallF (hI.aborted_eq.trans habF), hxorF, ← hy])
      (fun Δ hΔ => by simpa [hck] using hreal Δ (hΔ hvsT))
      { hI with
        recvOpen_iff := fun ids' y' => by grind [Function.update_apply, hI.recvOpen_iff ids' y']
        not_recvOpen_del := fun ids' hnone => by
          grind [Function.update_apply, hI.not_recvOpen_del ids'] } (by simp [budgetCC])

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
  obtain ⟨hvsT, hready⟩ := hI.chal_imp es hchal
  let deltaAll (w : BitString (4 * κ)) (j) := if j ∈ sS.deltaKnown then sS.deltaVals j else w j
  let pass (w) := openCheckAt sS.sub sS.recvD ids y tag (deltaAll w)
  let sPass (w) := { sS with
    recvOpen := Function.update sS.recvOpen ids (some y)
    deltaKnown := Finset.univ, deltaVals := deltaAll w }
  refine stepCC_branch_abort
    (sFPass := { sF with
      opened := Function.update sF.opened ids (some (xorBits sF.bits ids))
      openDelivered := Function.update sF.openDelivered ids true })
    hI hchal (S := Finset.univ) (K' := Finset.univ)
    (Finset.union_eq_right.mpr (Finset.subset_univ _)) deltaAll pass sPass 1 (fun _ _ _ => rfl)
    (fun w Δ hΔ => by
      rw [show Δ = deltaAll w from funext fun j => mem_affSet_iff.mp hΔ j (Finset.mem_univ j)]
      exact handle_recvOpen_active h0 h1 ids y tag habF hspT hroNone hallD hvsT hchal
        (deltaAll w) Finset.univ (deltaAll w))
    (by simp only [simOuter, h1, h0, habF, hspT, hroNone, hallD, hext, Option.getD_some,
          decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true, Option.isSome_none,
          ↓reduceIte, beq_false_of_ne hy]
        rfl)
    (fun w => by
      simp only [List.getD_ofFn]
      change ProbOracleComp.runWith _ (if pass w then _ else _) _ = _
      cases hp : pass w <;> simp only [Bool.false_eq_true, ↓reduceIte, runWith_qIdeal_abort,
        runWith_qIdeal_open h0 ids _ hallF (hI.aborted_eq.trans habF)] <;>
        simp [sPass, deltaAll, hspT, hext, habF])
    (fun _ _ => Or.inr rfl) ?_
  rw [budgetCC_setupPassed habF hchal hspT,
    show 4 * κ - sS.deltaKnown.card = sS.deltaKnownᶜ.card by simp [Finset.card_compl], mul_one]
  refine toOuterMeasure_uniform_subset_match_le (S := sS.deltaKnownᶜ)
    (target := fun j => match (sS.sub j.val).ot.senderMsgs with
      | some msgs => tag.getD j.val false ^^ xorList msgs.m₀ ids
      | none => false) fun w hw j hj => ?_
  obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hready j).2.2
  have hcheck := (checkOpenMsg_eq_true_iff ..).mp hw j
  simp only [List.getD_ofFn, deltaAll, Finset.mem_compl.mp hj, ↓reduceIte,
    xorList_simSelectOT hm hids, hU j (Finset.mem_compl.mp hj)] at hcheck
  simpa only [hm] using eq_xor_of_xor_and_ne hcheck fun h =>
    hy (by rw [← h, Bool.xor_comm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false])

private theorem stepCC_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hg])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hg, StateT.run]
  · obtain ⟨habF, hspT, hroNone, hallD⟩ : sS.aborted = false ∧ sS.setupPassed = true ∧
        sS.recvOpen ids = none ∧ ids.all (fun id => (sS.recvD id).isSome) = true := by
      grind [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    obtain ⟨hchalSome, uStar, hext, hU⟩ := hI.setupPassed_imp hspT
    obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hchalSome
    have hmatch (id) (hid : id ∈ ids) : ∃ (hlt : id < cap κ) (d : Bool),
        sS.recvD id = some d ∧ sF.bits id = some (d ^^ uStar ⟨id, hlt⟩) :=
      let ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
      let ⟨hlt, hb⟩ := hI.recvD_bits id d hd
      ⟨hlt, d, hd, by simpa [hext] using hb⟩
    have hids : ∀ id ∈ ids, id < cap κ := fun id hid => (hmatch id hid).1
    have hallF : sF.allCommitted ids = true := List.all_eq_true.mpr fun id hid =>
      (hmatch id hid).elim fun _ h => h.elim fun _ h' => by simp [h'.2]
    have hxorF : xorBits sF.bits ids = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)) := by
      rw [← linVec_dotProduct_eq_xorBits sF.bits hids, ← linVec_dotProduct_eq_xorBits sS.recvD hids,
        ← Bool.add_eq_xor, ← dotProduct_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ ids
      · obtain ⟨_, _, hd, hb⟩ := hmatch i.val hi
        simp [hd, hb, Bool.add_eq_xor]
      · simp [linVec_apply_of_notMem hi, Bool.mul_eq_and]
    exact if hy : y = (xorBits sS.recvD ids ^^ (linVec (cap κ) ids ⬝ᵥ uStar)) then
      stepCC_recvOpen_match h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
        hallF hxorF hids
    else stepCC_recvOpen_mismatch h0 h1 ids y tag hI habF hspT hroNone hallD hchal hext hU hy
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
    routedPure_fixedLen_fields (C := C) rq (sS.sub sid)
  have hfrozen (es) (hchal : sS.chalEs = some es) (j : Fin (4 * κ)) :
      Function.update sS.sub sid p.2 j.val = sS.sub j.val := by
    grind [Function.update_apply, (hI.chal_imp es hchal).2 j, hfrzAll h1]
  obtain ⟨hI', hbud⟩ := invCC_budget_of_sub_update hI sS.verifierSetup
    (Function.update sS.sub sid p.2)
    (fun j => by grind [Function.update_apply, hrcAll h1, hI.sub_rc j])
    (fun j hd => by grind [Function.update_apply, Option.isSome_none, hI.sub_del_imp, hI.sub_rc])
    (fun es hchal => ⟨(hI.chal_imp es hchal).1, hfrozen es hchal⟩)
  refine stepCC_pure_exact (sS' := sS') (.inr (.inr p.1))
    (by simp [idealStep_inr, hComSim0, h0, p, sS']) (fun Δ _ => ?_) hI' hbud
  rw [realStep_sub]
  have hpair : (routedPure C fotFixedLenInput fotFixedLenBackdoor rq ((realStateCC sS Δ).2 sid)).1 =
      p.1 ∧ (routedPure C fotFixedLenInput fotFixedLenBackdoor rq ((realStateCC sS Δ).2 sid)).2 =
      (realStateCC sS' Δ).2 sid := by
    by_cases hlt : sid < 4 * κ
    · simpa only [realStateCC, hlt, ↓reduceDIte, sS', Function.update_self] using
        hcommAll h1 (if sS.verifierSetup then some (Δ ⟨sid, hlt⟩) else none)
          (by cases hv : sS.verifierSetup <;> simp [hI.sub_rc ⟨sid, hlt⟩, hv])
    · simp [realStateCC, hlt, sS', p]
  refine congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hpair.1) (Prod.ext
    (by cases hchal : sS.chalEs with
      | none => simp only [realStateCC, sS', hchal, Option.map_none]
      | some es =>
        simp only [realStateCC, sS', hchal, Option.map_some,
          show (fun j => simSelectOT sS'.sub j (Δ j)) = fun j => simSelectOT sS.sub j (Δ j) from
            funext fun j => by simp only [simSelectOT, sS', hfrozen es hchal j]])
    (funext fun sid' => by
      by_cases heq : sid' = sid
      · simpa only [heq, Function.update_self] using hpair.2
      · simp [Function.update_of_ne heq, realStateCC, sS'])))

private theorem stepCC_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer .startVerifierSetup))) sS sF := by
  by_cases hvs : sS.verifierSetup = true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hvs])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hvs, StateT.run]
  · intro k₁ k₂ hk
    have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchalNone : sS.chalEs = none := Option.eq_none_iff_forall_ne_some.mpr fun es h =>
      hvs (hI.chal_imp es h).1
    let sub' := fun sid => if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
      { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hsubJ (j : Fin (4 * κ)) : sub' j.val =
        { sS.sub j.val with ot := { (sS.sub j.val).ot with receiverChoice := some false } } := by
      simp [sub', j.isLt, hI.sub_rc j, hvsF]
    obtain ⟨hI', hbud⟩ := invCC_budget_of_sub_update hI true sub' (fun j => by simp [hsubJ j])
      (fun j hd => by grind [hsubJ j, hI.sub_del_imp]) (fun _ h => absurd h (by simp [hchalNone]))
    rw [idealStep_outer, show ((kernelCC (sS, sF)).bind fun t =>
          (realStep cap κ C (.inr (.inr (.outer .startVerifierSetup))) t).bind k₁) =
        (kernelCC (sS', sF)).bind fun t => k₁ (.inr (.inl .ack), t) by
      simp only [kernelCC, hvsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, sS',
        hI.no_chal hchalNone, affSet_empty, realStep_outer, hComHybrid0, realStateCC, hComOTCount,
        hComOTLen, StateT.run, h1, decide_false, Option.isSome_none, Bool.or_self,
        closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, uniformList, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
      rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_chooseLoop h1 ..),
        runFrom_eagerFixed_liftDynParty_pure]
      uc_norm
      refine congrArg k₁ (Prod.ext rfl (Prod.ext (by simp [hchalNone])
        (funext fun sid => ?_)))
      by_cases hlt : sid < 4 * κ
      · simp [chooseFixedLenSubState, sub', hlt, hvsF, hI.sub_rc ⟨sid, hlt⟩]
      · simp [chooseFixedLenSubState, sub', hlt]]
    simp only [simOuter, h1, hvsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
    exact (hk _ _ hI').mono hbud

private theorem stepCC_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvCC (cap κ) κ sS sF) :
    StepCC cap κ C (.inr (.inr (.outer (.recvCommit id d)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · exact stepCC_outer_noop .ack hI (by simp [simOuter, h1, hg])
      fun _ => by simp [hComHybrid0, realStateCC, h1, hg, StateT.run]
  · obtain ⟨habF, hspT, hid, hrdNone⟩ : sS.aborted = false ∧ sS.setupPassed = true ∧
        id < cap κ ∧ sS.recvD id = none := by
      grind [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    exact stepCC_outer_pure
      (sS' := { sS with recvD := Function.update sS.recvD id (some d) })
      (sF' := { sF with
        bits := Function.update sF.bits id (some (d ^^ (sS.extractedU.getD 0) ⟨id, hid⟩))
        comDelivered := Function.update sF.comDelivered id true }) .ack
      (by simp [simOuter, h1, h0, habF, hspT, hid, hrdNone, ProbOracleComp.runWith_bind,
        runWith_qIdeal_corruptInput cap h0, HComState.stepInput, HComState.stepSender, hI.cap_eq,
        hI.not_recvD_bits id hrdNone, runWith_qIdeal_backdoor, HComState.stepBackdoor,
        hI.aborted_eq.trans habF])
      (fun _ _ => by simp [hComHybrid0, realStateCC, h0, h1, habF, hspT, hid, hrdNone, StateT.run])
      { hI with
        not_setupPassed := fun hs => by grind
        recvD_iff := fun id' => by grind [Function.update_apply, hI.recvD_iff id']
        recvD_bits := fun id' d' hd' => by
          have := hI.recvD_bits id' d'
          grind [Function.update_apply]
        not_recvD_bits := fun id' hnone => by
          grind [Function.update_apply, hI.not_recvD_bits id'] } (by simp [budgetCC])

private theorem stepCC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvCC (cap κ) κ sS sF) : StepCC cap κ C (.inl (1, x)) sS sF := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepCC_pure_exact (sF.stepReceiver x).1
    (by simp [idealStep_inl_of_notMem cap κ h1, HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide,
      hsF]) (fun _ _ => realStep_inl_pure h1 ?_) hI le_rfl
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
  refine closeTo_exec_hCom_of_kernel cap κ C (fun st => InvCC c κ st.1 st.2) kernelCC budgetCC
    (((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ)
    (by simp only [kernelCC, Bool.false_eq_true, ↓reduceIte]
        refine congrArg PMF.pure (Prod.ext rfl (funext fun sid => ?_))
        by_cases h : sid < 4 * κ <;> simp [realStateCC, hComOTLen])
    ⟨by constructor <;> simp [c], by simp [budgetCC]⟩
    (fun q sS sF k₁ k₂ hI hk => ?_) Z z
  suffices StepCC cap κ C q sS sF from this k₁ k₂ hk
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
  · fin_cases i
    · exact stepCC_pure_exact none (idealStep_inl_of_mem cap κ h0 x sS sF)
        (fun _ _ => by simp [realStep_inl, h0]) hI le_rfl
    · exact stepCC_party1 h1 x hI
  · exact stepCC_pure_exact (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
      (fun Δ _ => realStep_inr_inl cap κ C i x (realStateCC sS Δ)) hI le_rfl
  · cases nq with
    | startCommitterSetup | sendSetupResponse _ | sendCommit _ | sendOpen _ =>
      exact stepCC_outer_noop _ hI
        (by simp only [simOuter, h0, decide_true, Bool.true_or, ↓reduceIte]
            rfl)
        fun _ => by simp [hComHybrid0, realStateCC, h0, StateT.run]
    | startVerifierSetup => exact stepCC_startVerifierSetup h1 hI
    | sendSetupChallenge => exact stepCC_sendSetupChallenge h0 h1 hI
    | verifySetup resp => exact stepCC_verifySetup h0 h1 resp hI
    | recvCommit id d => exact stepCC_recvCommit h0 h1 id d hI
    | recvOpen ids y tag => exact stepCC_recvOpen h0 h1 ids y tag hI
    | abort =>
      exact stepCC_outer_pure (sS' := { sS with aborted := true })
        (sF' := { sF with aborted := true }) .ack
        (by simp [simOuter, h1, runWith_qIdeal_backdoor, HComState.stepBackdoor])
        (fun _ _ => by simp [hComHybrid0, realStateCC, h1, StateT.run]) (invCC_abort_same hI)
        (by simp)
  · exact stepCC_sub h0 h1 sid rq hI

end Cslib.Crypto.Protocols.UC.HCom
