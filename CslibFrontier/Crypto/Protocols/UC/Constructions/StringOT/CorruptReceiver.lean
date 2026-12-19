/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.UpdateSimp

/-!
# Statistical Simulation of `stringOTProtocol` for Corrupted Receiver (`C = {1}`)

This module proves that when sender `0` is honest and receiver `1` is corrupted (`0 ∉ C ∧ 1 ∈ C`),
the real execution `stringOTProtocol len` with `dummyAdversary` is within statistical distance
`(2 : ℝ≥0∞)⁻¹ ^ (κ + 1)` of the ideal execution `fotFixedLen len` with `stringOTSim len`, against
any adaptive environment scheduling of `deliverCipher` and dynamic bit-OT deliveries in arbitrary
order.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.closeTo_exec_corruptReceiver`:
  `CloseTo (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval`
  `(exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1))`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Probability
open scoped ENNReal Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

private structure InvCorruptRecv (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  msgLen_eq : sF.msgLen = l
  idealAb_false : sF.ot.aborted = false
  sub_ge_sm_none : ∀ sid : ℕ, 2 * l + M ≤ sid →
    (sS.sub sid).senderMsgs = none ∧ (sS.sub sid).delivered = false
  sub_not_both : ∀ i : Fin (2 * l + M),
    ¬ ((sS.sub i.val).delivered = true ∧ (sS.sub i.val).aborted = true)
  sub_del_imp : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    sF.ot.senderMsgs.isSome = true ∧ (sS.sub i.val).receiverChoice.isSome = true
  rev_mem : ∀ (b : Bool) (i : Fin (2 * l + M)),
    i ∈ sS.rev b ↔ (sS.sub i.val).delivered = true ∧ (sS.sub i.val).receiverChoice = some b
  rev_val : ∀ (b : Bool) (i : Fin (2 * l + M)),
    i ∈ sS.rev b → (sS.sub i.val).senderMsgs = some ⟨sS.val b i, sS.val b i⟩
  sub_not_del_sm_none : ∀ i : Fin (2 * l + M),
    (sS.sub i.val).delivered = false → (sS.sub i.val).senderMsgs = none
  cipher_imp : sS.sentCipher.isSome = true → sF.ot.senderMsgs.isSome = true
  no_cipher_ext : sS.sentCipher = none → sS.extracted = none ∧ sF.ot.receiverChoice = none
  ext_none_rc : sS.extracted = none → sF.ot.receiverChoice = none
  cipher_good : ∀ c, sS.sentCipher = some c →
    GoodMatrices (block (ofList (l * M) c.seed0)) (block (ofList (l * M) c.seed1))
  cipher_surj : ∀ c msgs, sS.sentCipher = some c → sF.ot.senderMsgs = some msgs →
    match sS.extracted with
    | none =>
      IsSurjOn (branchMat false l M (block (ofList (l * M) c.seed0))) sS.rev0 ∧
      IsSurjOn (branchMat true l M (block (ofList (l * M) c.seed1))) sS.rev1
    | some (b0, r_ext) =>
      ¬ IsSurjOn (branchMat b0 l M (block (ofList (l * M) (c.seed b0)))) (sS.rev b0) ∧
      IsSurjOn (branchMat (!b0) l M (block (ofList (l * M) (c.seed (!b0))))) (sS.rev (!b0)) ∧
      r_ext ∈ fibSet (branchMat b0 l M (block (ofList (l * M) (c.seed b0))))
        (sS.rev b0) (sS.val b0) (ofList l (c.ct b0) + ofList l (msgs.select b0))

private theorem invCorruptRecv_disjoint {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) : Disjoint sS.rev0 sS.rev1 := by
  refine Finset.disjoint_left.mpr fun i h0 h1 => ?_
  have hc0 := ((hI.rev_mem false i).mp h0).2
  have hc1 := ((hI.rev_mem true i).mp h1).2
  rw [hc0] at hc1
  exact absurd (Option.some.inj hc1) (by decide)

private def realStateCR {N : ℕ} (sS : StringOTSimState N) (sF : FixedLenOTState)
    (masks : Option (BitString N × BitString N)) : StringOTState × (ℕ → OTState Bool) :=
  ({ sender :=
       { msgs := sF.ot.senderMsgs
         masks := masks.map fun p => (List.ofFn p.1, List.ofFn p.2)
         sentCipher := sS.sentCipher }
     receiver := {} },
   fun sid =>
     if h : sid < N then
       { sS.sub sid with senderMsgs := masks.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩ }
     else sS.sub sid)

private noncomputable def fibLawCR (l M : ℕ) (b : Bool) (msgs : OTMessages (List Bool))
    (c : StringOTCipher) (sS : StringOTSimState (2 * l + M)) : PMF (BitString (2 * l + M)) :=
  let F := fibSet (branchMat b l M (block (ofList (l * M) (c.seed b))))
    (sS.rev b) (sS.val b) (ofList l (c.ct b) + ofList l (msgs.select b))
  if hF : F.Nonempty then PMF.uniformOfFinset F hF else PMF.pure 0

private noncomputable def branchLawCR (l M : ℕ) (b : Bool) (msgs : OTMessages (List Bool))
    (sS : StringOTSimState (2 * l + M)) : PMF (BitString (2 * l + M)) :=
  match sS.sentCipher with
  | none => PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _)
  | some c =>
    match sS.extracted with
    | some (b0, r_ext) => if b = b0 then PMF.pure r_ext else fibLawCR l M b msgs c sS
    | none => fibLawCR l M b msgs c sS

private noncomputable def maskLawCR (l M : ℕ) (msgs : OTMessages (List Bool))
    (sS : StringOTSimState (2 * l + M)) : PMF (BitString (2 * l + M) × BitString (2 * l + M)) :=
  (branchLawCR l M false msgs sS).bind fun r0 =>
    (branchLawCR l M true msgs sS).map fun r1 => (r0, r1)

private noncomputable def kernelCR (l M : ℕ)
    (s : StringOTSimState (2 * l + M) × FixedLenOTState) :
    PMF (StringOTState × (ℕ → OTState Bool)) :=
  match s.2.ot.senderMsgs with
  | none => PMF.pure (realStateCR s.1 s.2 none)
  | some msgs => (maskLawCR l M msgs s.1).map fun p => realStateCR s.1 s.2 (some p)

private noncomputable def budgetCR (κ : ℕ) {N : ℕ}
    (s : StringOTSimState N × FixedLenOTState) : ℝ≥0∞ :=
  if s.1.sentCipher.isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)

private def setBitCR {N : ℕ} (sS : StringOTSimState N) (b : Bool) (sid : ℕ) (hlt : sid < N)
    (bit : Bool) : StringOTSimState N :=
  let st1 := sS.recordRev b ⟨sid, hlt⟩ bit
  let prev' : OTState Bool :=
    { st1.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
  { st1 with sub := Function.update st1.sub sid prev' }

@[local simp, local grind =] private theorem setBitCR_sentCipher {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).sentCipher = sS.sentCipher := by
  simp [setBitCR]

@[local simp, local grind =] private theorem setBitCR_extracted {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).extracted = sS.extracted := by
  simp [setBitCR]

@[local simp, local grind =] private theorem setBitCR_rev_self {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).rev b = insert ⟨sid, hlt⟩ (sS.rev b) := by
  cases b <;> rfl

@[local simp, local grind =] private theorem setBitCR_val_self {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).val b = Function.update (sS.val b) ⟨sid, hlt⟩ bit := by
  cases b <;> rfl

@[local simp] private theorem setBitCR_with_extracted {N : ℕ} (sS : StringOTSimState N) (b : Bool)
    (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    { setBitCR sS b sid hlt bit with extracted := sS.extracted } = setBitCR sS b sid hlt bit := by
  cases b <;> cases sS <;> rfl

private theorem branchLawCR_other_setBitCR {l M : ℕ} {msgs : OTMessages (List Bool)}
    (sS : StringOTSimState (2 * l + M)) (b : Bool) (sid : ℕ) (hlt : sid < 2 * l + M) (bit : Bool) :
    branchLawCR l M (!b) msgs (setBitCR sS b sid hlt bit) = branchLawCR l M (!b) msgs sS := by
  cases b <;> rfl

private def StepCR (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  (kernelCR (len κ) (stringOTHashInput len κ) (sS, sF)).bind
      (fun t => realStep len κ C q t) =
    (idealStep len κ C q (sS, sF)).bind
      (fun (r, s') => (kernelCR (len κ) (stringOTHashInput len κ) s').map (r, ·)) ∧
  ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C q (sS, sF)).support →
    InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF' ∧
      budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF)

private theorem stepCR_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hnone : sF.ot.senderMsgs = none →
      realStep len κ C q (realStateCR sS sF none) = PMF.pure (r, realStateCR sS' sF' none))
    (hsome : ∀ msgs p, sF.ot.senderMsgs = some msgs →
      p ∈ (maskLawCR (len κ) (stringOTHashInput len κ) msgs sS).support →
      realStep len κ C q (realStateCR sS sF (some p)) = PMF.pure (r, realStateCR sS' sF' (some p)))
    (hI' : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF')
    (hbud : budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF) := by exact le_rfl)
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hlaw : ∀ msgs, sF.ot.senderMsgs = some msgs →
      maskLawCR (len κ) (stringOTHashInput len κ) msgs sS' =
        maskLawCR (len κ) (stringOTHashInput len κ) msgs sS := by exact fun _ _ => rfl) :
    StepCR len κ C q sS sF := by
  refine ⟨?_, fun r' sS'' sF'' hy => ?_⟩
  · rw [hideal, PMF.pure_bind]
    dsimp only [kernelCR]
    rw [hsm]
    cases h : sF.ot.senderMsgs with
    | none =>
      rw [PMF.pure_bind, PMF.pure_map]
      exact hnone h
    | some msgs =>
      dsimp only
      rw [hlaw msgs h, PMF.bind_map, PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => hsome msgs p h hp
  · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    obtain ⟨_, rfl, rfl⟩ := hy
    exact ⟨hI', hbud⟩

private theorem stepCR_pure_all {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ om, realStep len κ C q (realStateCR sS sF om) =
      PMF.pure (r, realStateCR sS' sF' om))
    (hI' : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF')
    (hbud : budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF) := by exact le_rfl)
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hlaw : ∀ msgs, sF.ot.senderMsgs = some msgs →
      maskLawCR (len κ) (stringOTHashInput len κ) msgs sS' =
        maskLawCR (len κ) (stringOTHashInput len κ) msgs sS := by exact fun _ _ => rfl) :
    StepCR len κ C q sS sF :=
  stepCR_pure r sS' sF' hideal (fun _ => hreal none) (fun _ p _ _ => hreal (some p)) hI' hbud hsm
    hlaw

private theorem branchLawCR_none {l M : ℕ} {b : Bool} {msgs : OTMessages (List Bool)}
    {sS : StringOTSimState (2 * l + M)} (hsc : sS.sentCipher = none) :
    branchLawCR l M b msgs sS =
      PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _) := by
  dsimp only [branchLawCR]
  rw [hsc]

private theorem branchLawCR_eq_fibSet_of_surj {l M : ℕ} {b : Bool} {msgs : OTMessages (List Bool)}
    {sS : StringOTSimState (2 * l + M)} {c : StringOTCipher}
    (hsc : sS.sentCipher = some c)
    (hnoExt : ∀ r_ext, sS.extracted ≠ some (b, r_ext))
    (hsurj : IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b)))) (sS.rev b)) :
    branchLawCR l M b msgs sS =
      PMF.uniformOfFinset
        (fibSet (branchMat b l M (block (ofList (l * M) (c.seed b))))
          (sS.rev b) (sS.val b) (ofList l (c.ct b) + ofList l (msgs.select b)))
        (fibSet_nonempty hsurj _ _) := by
  dsimp only [branchLawCR]
  rw [hsc]
  cases hext : sS.extracted with
  | none => exact dite_eq_left (fibSet_nonempty hsurj _ _)
  | some p =>
    rcases p with ⟨b0, r_ext⟩
    have hne : b ≠ b0 := fun h => hnoExt r_ext (h ▸ hext)
    simp only [hne, ↓reduceIte, fibLawCR, dite_eq_left (fibSet_nonempty hsurj _ _)]

private theorem maskLawCR_bind_symm {l M : ℕ} {msgs : OTMessages (List Bool)}
    {sS : StringOTSimState (2 * l + M)} (b : Bool) {β : Type}
    (g : BitString (2 * l + M) × BitString (2 * l + M) → PMF β) :
    (maskLawCR l M msgs sS).bind g =
      (branchLawCR l M b msgs sS).bind fun rb =>
        (branchLawCR l M (!b) msgs sS).bind fun ro =>
          g (if b then (ro, rb) else (rb, ro)) := by
  cases b
  · simp [maskLawCR, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  · rw [maskLawCR, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    rw [_root_.PMF.bind_comm (branchLawCR l M false msgs sS)]
    rfl

private theorem mem_support_branchLawCR_agree {l M : ℕ} {b : Bool}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {r : BitString (2 * l + M)}
    (hr : r ∈ (branchLawCR l M b msgs sS).support) {i : Fin (2 * l + M)} (hi : i ∈ sS.rev b) :
    r i = sS.val b i := by
  cases hsc : sS.sentCipher with
  | none =>
    rw [branchLawCR_none hsc, PMF.mem_support_uniformOfFinset_iff] at hr
    exact (Finset.mem_filter.mp hr).2 i hi
  | some c =>
    have hsurj := hI.cipher_surj c msgs hsc hsm
    cases hext : sS.extracted with
    | none =>
      rw [hext] at hsurj
      have hsb : IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b)))) (sS.rev b) := by
        cases b <;> [exact hsurj.1; exact hsurj.2]
      rw [branchLawCR_eq_fibSet_of_surj hsc (fun _ h => by simp [hext] at h) hsb,
        PMF.mem_support_uniformOfFinset_iff] at hr
      exact (mem_fibSet.mp hr).1 i hi
    | some p =>
      rcases p with ⟨b0, r_ext⟩
      rw [hext] at hsurj
      obtain ⟨_, hso, hmem⟩ := hsurj
      by_cases hbb : b = b0
      · subst hbb
        have hpure : branchLawCR l M b msgs sS = PMF.pure r_ext := by
          simp [branchLawCR, hsc, hext]
        rw [hpure, PMF.mem_support_pure_iff] at hr
        subst hr
        exact (mem_fibSet.mp hmem).1 i hi
      · have hnot : b = !b0 := by cases b <;> cases b0 <;> simp_all
        rw [hnot] at hr hi ⊢
        rw [branchLawCR_eq_fibSet_of_surj (b := !b0) hsc
          (fun _ h => (by cases b0 <;> decide : b0 ≠ !b0)
            (congrArg Prod.fst (Option.some.inj (hext.symm.trans h)))) hso,
          PMF.mem_support_uniformOfFinset_iff] at hr
        exact (mem_fibSet.mp hr).1 i hi

private theorem step_corruptRecv_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inl (0, x)) sS sF :=
  step_party0_of_kernel len κ h0 x hI.msgLen_eq realStateCR
    (maskLawCR (len κ) (stringOTHashInput len κ))
    (kernelCR (len κ) (stringOTHashInput len κ))
    (fun sS' sF' => InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF' ∧
      budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ hsm => by
      have hsc : sS.sentCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun c hc =>
        absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm])
      have hrevEmpty (b : Bool) : sS.rev b = ∅ := by
        ext i
        have hnd : (sS.sub i.val).delivered = false :=
          Bool.eq_false_iff.mpr fun hd => absurd (hI.sub_del_imp i hd).1 (by simp [hsm])
        simp [hI.rev_mem, hnd]
      simp [maskLawCR, branchLawCR, hsc, hrevEmpty, uniformOfFinset_affSet_empty])
    (fun _ r0 r1 hsm => Prod.ext (by simp [realStateCR, hsm]) (funext fun sid => by
      by_cases hlt : sid < stringOTCount len κ <;>
        simp [realStateCR, sendSubState, hlt, List.getD_eq_getElem?_getD]))
    ⟨hI, le_rfl⟩ fun _ hsm =>
      ⟨{ hI with
        msgLen_eq := hI.msgLen_eq
        sub_del_imp := fun i hi => ⟨by simp, (hI.sub_del_imp i hi).2⟩
        cipher_imp := fun _ => by simp
        cipher_surj := fun c _ hc _ => absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm]) },
        le_rfl⟩

private theorem step_corruptRecv_sub_in (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (i : Fin 2) (x : OTInput Bool)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inl (i, x))))) sS sF := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · exact stepCR_pure_all (.inr (.inr (.inl none))) sS sF
      (idealStep_sub_in_of_notMem len κ sid h0 x sS sF)
      (fun _ => realStep_sub_in_of_notMem len κ sid h0 x _) hI
  · let sub' := Function.update sS.sub sid (fotBoolInput 1 x (sS.sub sid)).2
    have hsmEq := update_sub_field_eq OTState.senderMsgs sS.sub sid _
      (fotBoolInput_senderMsgs_of_one x _)
    have hdelEq := update_sub_field_eq OTState.delivered sS.sub sid _ (fotBoolInput_delivered 1 x _)
    have habEq := update_sub_field_eq OTState.aborted sS.sub sid _ (fotBoolInput_aborted 1 x _)
    have hrcMono (j : ℕ) (hj : (sS.sub j).receiverChoice.isSome = true) :
        (sub' j).receiverChoice = (sS.sub j).receiverChoice := by
      by_cases heq : j = sid
      · subst heq
        update_simp using fotBoolInput_receiverChoice_mono x hj
      · update_simp
    have hreal (om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
        (hom : match sF.ot.senderMsgs with
          | none => om = none
          | some msgs => ∃ p, om = some p ∧
              p ∈ (maskLawCR (len κ) (stringOTHashInput len κ) msgs sS).support) :
        realStep len κ C (.inr (.inr (.sub sid (.inl (1, x))))) (realStateCR sS sF om) =
          PMF.pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)),
            realStateCR { sS with sub := sub' } sF om) := by
      rw [realStep_sub]
      simp only [routedPure_inl, h1, ↓reduceIte]
      by_cases hlt : sid < stringOTCount len κ
      · cases x with
        | send _ =>
          simp only [fotBoolInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub',
            Function.update_eq_self]
        | choose b =>
          simp only [fotBoolInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, realStateCR, hlt,
            ↓reduceDIte]
          congr 1
          refine Prod.ext (by split_ifs <;> rfl) (Prod.ext rfl (funext fun j => ?_))
          by_cases hj : j = sid
          · subst hj
            by_cases hrc : (sS.sub j).receiverChoice.isNone = true <;>
              simp [hlt, hrc, sub', fotBoolInput]
          · by_cases hltj : j < stringOTCount len κ <;> split_ifs <;>
              simp [hltj, sub', Function.update_of_ne hj]
        | query =>
          have hout : ((realStateCR sS sF om).2 sid).receiverOutput =
              (sS.sub sid).receiverOutput := by
            simp only [realStateCR, hlt, ↓reduceDIte, OTState.receiverOutput]
            by_cases hab : (sS.sub sid).aborted = true
            · simp [hab]
            · by_cases hdel : (sS.sub sid).delivered = true
              · simp only [hab, Bool.false_eq_true, ↓reduceIte, hdel]
                obtain ⟨hsmS, hrcS⟩ := hI.sub_del_imp ⟨sid, hlt⟩ hdel
                obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp hsmS
                obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcS
                rw [hsm] at hom
                obtain ⟨p, rfl, hp⟩ := hom
                have hmem : ⟨sid, hlt⟩ ∈ sS.rev b := (hI.rev_mem b ⟨sid, hlt⟩).mpr ⟨hdel, hb⟩
                have hval := hI.rev_val b ⟨sid, hlt⟩ hmem
                simp only [maskLawCR, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
                obtain ⟨r0, hr0, r1, hr1, rfl, rfl⟩ := hp
                cases b <;>
                  simp [hb, hval, OTMessages.select,
                    mem_support_branchLawCR_agree hI hsm (by assumption) hmem]
              · simp [hab, hdel]
          simp only [fotBoolInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hout, sub',
            Function.update_eq_self]
      · simp only [realStateCR, hlt, ↓reduceDIte]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        by_cases hj : j = sid <;> by_cases hltj : j < stringOTCount len κ <;>
          simp [hj, hlt, hltj, sub', Function.update_of_ne]
    exact stepCR_pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)))
      { sS with sub := sub' } sF (idealStep_sub_in_of_mem len κ sid h1 x sS sF)
      (fun h => hreal none (by simp only [h]))
      (fun msgs p h hp => hreal (some p) (by simpa only [h] using ⟨p, rfl, hp⟩))
      { hI with
        sub_ge_sm_none := fun j hj => by
          simpa only [sub', hsmEq, hdelEq] using hI.sub_ge_sm_none j hj
        sub_not_both := fun j => by simpa only [sub', hdelEq, habEq] using hI.sub_not_both j
        sub_del_imp := fun j hj => by
          obtain ⟨h1', h2'⟩ := hI.sub_del_imp j ((hdelEq j.val).symm.trans hj)
          exact ⟨h1', by rwa [hrcMono j.val h2']⟩
        rev_mem := fun b j => by
          have hrev : ({ sS with sub := sub' }).rev b = sS.rev b := by cases b <;> rfl
          rw [hrev, hI.rev_mem, show (sub' j.val).delivered = _ from hdelEq j.val]
          exact ⟨fun ⟨hd, hc⟩ => ⟨hd, (hrcMono j.val (by simp [hc])).trans hc⟩,
            fun ⟨hd, hc⟩ => ⟨hd, (hrcMono j.val (hI.sub_del_imp j hd).2).symm.trans hc⟩⟩
        rev_val := fun b j hj => (hsmEq j.val).trans (hI.rev_val b j hj)
        sub_not_del_sm_none := fun j hj =>
          (hsmEq j.val).trans (hI.sub_not_del_sm_none j ((hdelEq j.val).symm.trans hj)) }

private theorem realStep_cr_deliver_active (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF sF' : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (ext' : Option (Bool × BitString (stringOTCount len κ)))
    (p : BitString (stringOTCount len κ) × BitString (stringOTCount len κ)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (realStateCR sS sF (some p)) =
      PMF.pure (.inr (.inr (.inr .ack)),
        realStateCR { setBitCR sS b sid hlt (if b then p.2 ⟨sid, hlt⟩ else p.1 ⟨sid, hlt⟩) with
          extracted := ext' } sF' (some p)) :=
  realStep_sub_backdoor_of_proj len κ C sid .deliver
    (v := { (realStateCR sS sF (some p)).2 sid with delivered := true })
    (by simp [realStateCR, setBitCR_sentCipher, hsm'])
    (by simp [fotBoolBackdoor, realStateCR, hlt, hrc, hna]) fun j => by
      by_cases hj : j = sid
      · subst hj
        cases b <;> simp [realStateCR, setBitCR, StringOTSimState.recordRev, hlt, hrc, hna]
      · update_simp
        by_cases hltj : j < stringOTCount len κ <;> cases b <;>
          simp [realStateCR, setBitCR, StringOTSimState.recordRev, hltj, Function.update_of_ne hj]

private theorem realStep_cr_deliver_symm (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF sF' : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (ext' : Option (Bool × BitString (stringOTCount len κ)))
    (rb ro : BitString (stringOTCount len κ)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .deliver))))
        (realStateCR sS sF (some (if b then (ro, rb) else (rb, ro)))) =
      PMF.pure (.inr (.inr (.inr .ack)),
        realStateCR { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := ext' } sF'
          (some (if b then (ro, rb) else (rb, ro)))) := by
  have h := realStep_cr_deliver_active len κ C sid hlt hna hrc hsm' ext'
    (if b then (ro, rb) else (rb, ro))
  cases b <;> exact h

private theorem invCorruptRecv_recordRev {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) (sid : ℕ) (hlt : sid < 2 * l + M)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)}
    (bit : Bool) (ext' : Option (Bool × BitString (2 * l + M))) (sF' : FixedLenOTState)
    (hml : sF'.msgLen = l) (habF : sF'.ot.aborted = false)
    (hsm' : sF'.ot.senderMsgs = some msgs)
    (hnoC : sS.sentCipher = none → ext' = none ∧ sF'.ot.receiverChoice = none)
    (hextRc : ext' = none → sF'.ot.receiverChoice = none)
    (hsurj' : ∀ c, sS.sentCipher = some c →
      let st1 := sS.recordRev b ⟨sid, hlt⟩ bit
      match (motive := Option (Bool × BitString (2 * l + M)) → Prop) ext' with
      | none =>
        IsSurjOn (branchMat false l M (block (ofList (l * M) c.seed0))) st1.rev0 ∧
        IsSurjOn (branchMat true l M (block (ofList (l * M) c.seed1))) st1.rev1
      | some (b0, r_ext) =>
        ¬ IsSurjOn (branchMat b0 l M (block (ofList (l * M) (c.seed b0)))) (st1.rev b0) ∧
        IsSurjOn (branchMat (!b0) l M (block (ofList (l * M) (c.seed (!b0))))) (st1.rev (!b0)) ∧
        r_ext ∈ fibSet (branchMat b0 l M (block (ofList (l * M) (c.seed b0))))
          (st1.rev b0) (st1.val b0) (ofList l (c.ct b0) + ofList l (msgs.select b0))) :
    InvCorruptRecv l M { setBitCR sS b sid hlt bit with extracted := ext' } sF' := by
  have hidx (b' : Bool) : ⟨sid, hlt⟩ ∉ sS.rev b' := by simp [hI.rev_mem, hnd]
  refine
    { msgLen_eq := hml, idealAb_false := habF
      sub_ge_sm_none := fun j hj => by
        have hne : j ≠ sid := by omega
        simp only [setBitCR, StringOTSimState.recordRev_sub]
        update_simp using hI.sub_ge_sm_none j hj
      sub_not_both := fun j => by
        simp only [setBitCR, StringOTSimState.recordRev_sub]
        by_cases hj : j.val = sid
        · update_simp
          simp [hna]
        · update_simp using hI.sub_not_both j
      sub_del_imp := fun j hj => by
        simp only [setBitCR, StringOTSimState.recordRev_sub] at hj ⊢
        by_cases heq : j.val = sid
        · update_simp
          simp [hsm', hrc]
        · update_simp at hj ⊢
          exact ⟨by simp [hsm'], (hI.sub_del_imp j hj).2⟩
      rev_mem := fun b' j => by
        by_cases heq : j.val = sid
        · obtain rfl : j = ⟨sid, hlt⟩ := Fin.ext heq
          have h0 : ⟨sid, hlt⟩ ∉ sS.rev0 := by simpa using hidx false
          have h1 : ⟨sid, hlt⟩ ∉ sS.rev1 := by simpa using hidx true
          cases b <;> cases b' <;> simp [setBitCR, StringOTSimState.recordRev, hrc, h0, h1]
        · have hne : j ≠ ⟨sid, hlt⟩ := fun h => heq (congrArg Fin.val h)
          have hm := hI.rev_mem b' j
          cases b <;> cases b' <;>
            simpa [setBitCR, StringOTSimState.recordRev, hne, Function.update_of_ne heq] using hm
      rev_val := fun b' j hj => by
        by_cases heq : j.val = sid
        · obtain rfl : j = ⟨sid, hlt⟩ := Fin.ext heq
          have h0 : ⟨sid, hlt⟩ ∉ sS.rev0 := by simpa using hidx false
          have h1 : ⟨sid, hlt⟩ ∉ sS.rev1 := by simpa using hidx true
          cases b <;> cases b' <;> simp_all [setBitCR, StringOTSimState.recordRev]
        · have hne : j ≠ ⟨sid, hlt⟩ := fun h => heq (congrArg Fin.val h)
          have hv := hI.rev_val b' j
          cases b <;> cases b' <;>
            (simp only [setBitCR, StringOTSimState.recordRev, StringOTSimState.rev_false,
              StringOTSimState.rev_true, StringOTSimState.val_false, StringOTSimState.val_true,
              Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, hne, false_or] at hj hv ⊢
             update_simp using hv hj)
      sub_not_del_sm_none := fun j hj => by
        simp only [setBitCR, StringOTSimState.recordRev_sub] at hj ⊢
        by_cases heq : j.val = sid
        · update_simp at hj
          simp at hj
        · update_simp at hj ⊢
          exact hI.sub_not_del_sm_none j hj
      cipher_imp := fun _ => by simp [hsm']
      no_cipher_ext := fun hc => hnoC (by simpa [setBitCR] using hc)
      ext_none_rc := hextRc
      cipher_good := fun c hc => hI.cipher_good c (by simpa [setBitCR] using hc)
      cipher_surj := fun c m hc hm => by
        cases Option.some.inj (hsm'.symm.trans hm)
        have hs := hsurj' c (by simpa [setBitCR] using hc)
        cases ext' <;> exact hs }

private theorem step_corruptRecv_deliver_active_none (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    (hsc : sS.sentCipher = none) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  let l := len κ
  let M := stringOTHashInput len κ
  let idx : Fin (2 * l + M) := ⟨sid, hlt⟩
  have hidx : idx ∉ sS.rev b := by simp [hI.rev_mem, idx, hnd]
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  have hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (PMF.uniformOfFintype Bool).map fun bit =>
        (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt bit, sF)) := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte,
      hlt, ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status, hsm,
      Option.isSome_some, Bool.not_true, hsc, PMF.map, setBitCR]
  refine ⟨?_, fun r sS' sF' hy => ?_⟩
  · rw [hideal]
    dsimp only [kernelCR]
    rw [hsm, PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, hsm]
    rw [maskLawCR_bind_symm b, branchLawCR_none (l := l) (M := M) hsc,
      uniform_affSet_eq_bind_insert hidx (sS.val b), PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
    rw [PMF.map_comp, PMF.map, maskLawCR_bind_symm b, branchLawCR_other_setBitCR,
      branchLawCR_none (l := l) (M := M) (sS := setBitCR sS b sid hlt bit) (by simp [hsc]),
      branchLawCR_none (l := l) (M := M) (sS := sS) hsc]
    simp only [setBitCR_rev_self, setBitCR_val_self, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rb hrb => ?_
    have hbit : rb ⟨sid, hlt⟩ = bit := by
      simp only [PMF.mem_support_uniformOfFinset_iff, affSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hrb
      simpa [idx] using hrb idx (Finset.mem_insert_self idx _)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => ?_
    simpa only [hbit, setBitCR_with_extracted] using
      realStep_cr_deliver_symm len κ C sid hlt (sF := sF) (sF' := sF) hna hrc rfl sS.extracted
        rb ro
  · simp only [hideal, PMF.mem_support_map_iff, Prod.mk.injEq] at hy
    obtain ⟨bit, _, _, rfl, rfl⟩ := hy
    have hnoC := hI.no_cipher_ext hsc
    have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit none sF
      hI.msgLen_eq hI.idealAb_false hsm (fun _ => ⟨rfl, hnoC.2⟩) (fun _ => hnoC.2)
      (fun c hc => by simp [hsc] at hc)
    rw [← hnoC.1, setBitCR_with_extracted] at hpres
    exact ⟨hpres, by simp [budgetCR, hsc]⟩

private theorem maskLawCR_fib_disintegrate {l M : ℕ} {b : Bool} {msgs : OTMessages (List Bool)}
    {sS : StringOTSimState (2 * l + M)} {c : StringOTCipher} {sid : ℕ} (hlt : sid < 2 * l + M)
    (hsc : sS.sentCipher = some c) (hnoExt : ∀ r_ext, sS.extracted ≠ some (b, r_ext))
    (hidx : ⟨sid, hlt⟩ ∉ sS.rev b)
    (hsurjIns : IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b))))
      (insert ⟨sid, hlt⟩ (sS.rev b)))
    {β : Type} (f : Bool → BitString (2 * l + M) × BitString (2 * l + M) → PMF β) :
    (maskLawCR l M msgs sS).bind (fun p => f (if b then p.2 ⟨sid, hlt⟩ else p.1 ⟨sid, hlt⟩) p) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (maskLawCR l M msgs (setBitCR sS b sid hlt bit)).bind (fun p => f bit p) := by
  let idx : Fin (2 * l + M) := ⟨sid, hlt⟩
  let A := branchMat b l M (block (ofList (l * M) (c.seed b)))
  let y := ofList l (c.ct b) + ofList l (msgs.select b)
  have hsurj : IsSurjOn A (sS.rev b) := isSurjOn_antitone (Finset.subset_insert idx _) hsurjIns
  have hlawB' (bit : Bool) : branchLawCR l M b msgs (setBitCR sS b sid hlt bit) =
      PMF.uniformOfFinset (fibSet A (insert idx (sS.rev b)) (Function.update (sS.val b) idx bit) y)
        (fibSet_nonempty hsurjIns _ _) := by
    rw [branchLawCR_eq_fibSet_of_surj (c := c) (by simp [hsc]) (fun r => by simpa using hnoExt r)
      (by simpa [A] using hsurjIns)]
    simp only [setBitCR_rev_self, setBitCR_val_self, A, y]
    rfl
  rw [maskLawCR_bind_symm b, branchLawCR_eq_fibSet_of_surj hsc hnoExt hsurj,
    uniform_fibSet_eq_bind_insert hidx hsurjIns (sS.val b) y, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
  rw [maskLawCR_bind_symm b, hlawB' bit, branchLawCR_other_setBitCR]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rb hrb => ?_
  rw [PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hrb
  have hbit : rb idx = bit := by simpa [idx] using hrb.1 idx (Finset.mem_insert_self ..)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => ?_
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [hbit]

private theorem fibSet_mem_insert_self {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} {k : BitString N} {y : BitString l} {r : BitString N} {idx : Fin N}
    (hidx : idx ∉ S) (hr : r ∈ fibSet A S k y) :
    r ∈ fibSet A (insert idx S) (Function.update k idx (r idx)) y := by
  rw [mem_fibSet] at hr ⊢
  refine ⟨fun j hj => ?_, hr.2⟩
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · simp
  · rw [Function.update_of_ne (fun h : j = idx => hidx (h ▸ hj'))]
    exact hr.1 j hj'

private theorem step_corruptRecv_deliver_surj_bit (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (hnoExt : ∀ r_ext, sS.extracted ≠ some (b, r_ext))
    (hidx : ⟨sid, hlt⟩ ∉ sS.rev b)
    (hsurjIns : IsSurjOn (branchMat b (len κ) (stringOTHashInput len κ)
      (block (ofList (len κ * stringOTHashInput len κ) (c.seed b)))) (insert ⟨sid, hlt⟩ (sS.rev b)))
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (PMF.uniformOfFintype Bool).map fun bit =>
        (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt bit, sF)))
    (hpres : ∀ bit, InvCorruptRecv (len κ) (stringOTHashInput len κ)
      (setBitCR sS b sid hlt bit) sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  refine ⟨?_, fun r sS' sF' hy => ?_⟩
  · rw [hideal]
    dsimp only [kernelCR]
    rw [hsm, PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, hsm, PMF.map, PMF.bind_bind, PMF.pure_bind]
    have hreal (p : BitString (stringOTCount len κ) × BitString (stringOTCount len κ)) :=
      setBitCR_with_extracted sS b sid hlt _ ▸
        realStep_cr_deliver_active len κ C sid hlt (sF := sF) (sF' := sF) hna hrc rfl
          sS.extracted p
    simp only [hreal]
    exact maskLawCR_fib_disintegrate (b := b) hlt hsc hnoExt hidx hsurjIns fun bit p =>
      PMF.pure ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR),
        realStateCR (setBitCR sS b sid hlt bit) sF (some p))
  · simp only [hideal, PMF.mem_support_map_iff, Prod.mk.injEq] at hy
    obtain ⟨bit, _, _, rfl, rfl⟩ := hy
    exact ⟨hpres bit, by simp [budgetCR, hsc]⟩

private theorem step_corruptRecv_deliver_extracted (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    {b0 : Bool} {r_ext : BitString (stringOTCount len κ)}
    (hext : sS.extracted = some (b0, r_ext)) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  let l := len κ
  let M := stringOTHashInput len κ
  let idx : Fin (2 * l + M) := ⟨sid, hlt⟩
  have hidx : idx ∉ sS.rev b := by simp [hI.rev_mem, idx, hnd]
  have hsurj := hI.cipher_surj c msgs hsc hsm
  rw [hext] at hsurj
  obtain ⟨hns0, hs1, hmem0⟩ := hsurj
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  by_cases hbb : b = b0
  · subst hbb
    have hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
        PMF.pure (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt (r_ext idx), sF)) := by
      rw [idealStep_inr]
      simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte,
        hlt, ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status,
        hsm, Option.isSome_some, Bool.not_true, hsc, hext, setBitCR, idx]
    refine ⟨?_, fun r sS' sF' hy => ?_⟩
    · rw [hideal, PMF.pure_bind]
      dsimp only [kernelCR]
      rw [hsm, PMF.bind_map, PMF.map_comp, PMF.map, maskLawCR_bind_symm b, maskLawCR_bind_symm b]
      have hlaw0 : branchLawCR l M b msgs sS = PMF.pure r_ext := by simp [branchLawCR, hsc, hext]
      have hlaw0' :
          branchLawCR l M b msgs (setBitCR sS b sid hlt (r_ext idx)) = PMF.pure r_ext := by
        simp [branchLawCR, hsc, hext]
      rw [hlaw0, hlaw0', branchLawCR_other_setBitCR, PMF.pure_bind, PMF.pure_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => ?_
      simpa only [Function.comp_def, setBitCR_with_extracted] using
        realStep_cr_deliver_symm len κ C sid hlt (sF' := sF) hna hrc rfl sS.extracted r_ext ro
    · simp only [hideal, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      obtain ⟨_, hss, hsf⟩ := hy
      rw [hss, hsf]
      have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc (r_ext idx)
        (some (b, r_ext)) sF hI.msgLen_eq hI.idealAb_false hsm (fun hc => by simp [hsc] at hc)
        (fun h => by simp at h) fun c' hc' => by
          cases Option.some.inj (hsc.symm.trans hc')
          simp only [StringOTSimState.recordRev_rev_self, StringOTSimState.recordRev_val_self,
            StringOTSimState.recordRev_rev_not]
          exact ⟨fun h => hns0 (isSurjOn_antitone (Finset.subset_insert idx _) h), hs1,
            fibSet_mem_insert_self hidx hmem0⟩
      rw [← hext, setBitCR_with_extracted] at hpres
      exact ⟨hpres, by simp [budgetCR, hsc]⟩
  · have hnot : b = !b0 := by cases b <;> cases b0 <;> simp_all
    subst hnot
    have hne : (!b0) ≠ b0 := by cases b0 <;> decide
    have hidx0 : idx ∉ sS.rev b0 := by simp [hI.rev_mem, idx, hnd]
    have hdisjIns : Disjoint (sS.rev b0) (insert idx (sS.rev (!b0))) := by
      refine Finset.disjoint_insert_right.mpr ⟨hidx0, ?_⟩
      cases b0
      · exact invCorruptRecv_disjoint hI
      · exact (invCorruptRecv_disjoint hI).symm
    have hsurjIns : IsSurjOn (branchMat (!b0) l M (block (ofList (l * M) (c.seed (!b0)))))
        (insert idx (sS.rev (!b0))) := by
      cases b0
      · exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hdisjIns).resolve_left hns0
      · exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hdisjIns.symm).resolve_right hns0
    refine step_corruptRecv_deliver_surj_bit len κ sid hlt hna hrc hsm hsc
      (fun r h => hne (congrArg Prod.fst (Option.some.inj (hext.symm.trans h))).symm)
      hidx hsurjIns ?_ fun bit => ?_
    · rw [idealStep_inr]
      simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte,
        hlt, ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status,
        hsm, Option.isSome_some, Bool.not_true, hsc, hext, hne, PMF.map, setBitCR]
    · have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit (some (b0, r_ext)) sF
        hI.msgLen_eq hI.idealAb_false hsm (fun hc => by simp [hsc] at hc)
        (fun h => by simp at h) fun c' hc' => by
          cases Option.some.inj (hsc.symm.trans hc')
          have hrevB0 : (sS.recordRev (!b0) ⟨sid, hlt⟩ bit).rev b0 = sS.rev b0 := by
            simpa only [Bool.not_not] using sS.recordRev_rev_not (!b0) ⟨sid, hlt⟩ bit
          have hvalB0 : (sS.recordRev (!b0) ⟨sid, hlt⟩ bit).val b0 = sS.val b0 := by
            simpa only [Bool.not_not] using sS.recordRev_val_not (!b0) ⟨sid, hlt⟩ bit
          simp only [StringOTSimState.recordRev_rev_self, hrevB0, hvalB0]
          exact ⟨hns0, hsurjIns, hmem0⟩
      rw [← hext, setBitCR_with_extracted] at hpres
      exact hpres

private theorem step_corruptRecv_deliver_unextracted (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    {c : StringOTCipher} (hsc : sS.sentCipher = some c) (hext : sS.extracted = none) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  let l := len κ
  let M := stringOTHashInput len κ
  let idx : Fin (2 * l + M) := ⟨sid, hlt⟩
  have hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false := by simp [hnd, hna]
  have hidx : idx ∉ sS.rev b := by simp [hI.rev_mem, idx, hnd]
  obtain ⟨hs0, hs1⟩ : IsSurjOn (branchMat false l M (block (ofList (l * M) c.seed0))) sS.rev0 ∧
      IsSurjOn (branchMat true l M (block (ofList (l * M) c.seed1))) sS.rev1 := by
    simpa [hext] using hI.cipher_surj c msgs hsc hsm
  have hsurjB : IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b)))) (sS.rev b) := by
    cases b <;> assumption
  have hsurjO : IsSurjOn (branchMat (!b) l M (block (ofList (l * M) (c.seed (!b)))))
      (sS.rev (!b)) := by cases b <;> assumption
  let A := branchMat b l M (block (ofList (l * M) (c.seed b)))
  by_cases hsurjIns : IsSurjOn A (insert idx (sS.rev b))
  · refine step_corruptRecv_deliver_surj_bit len κ sid hlt hna hrc hsm hsc
      (fun _ h => by simp [hext] at h) hidx hsurjIns ?_ fun bit => ?_
    · rw [idealStep_inr]
      dsimp only [A, l, M, idx] at hsurjIns
      simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte,
        hlt, ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status,
        hsm, Option.isSome_some, Bool.not_true, hsc, hext, hsurjIns, PMF.map, setBitCR]
    · have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit none sF
        hI.msgLen_eq hI.idealAb_false hsm (fun hc => by simp [hsc] at hc)
        (fun _ => hI.ext_none_rc hext) fun c' hc' => by
          cases Option.some.inj (hsc.symm.trans hc')
          cases b
          · exact ⟨hsurjIns, hs1⟩
          · exact ⟨hs0, hsurjIns⟩
      rw [← hext, setBitCR_with_extracted] at hpres
      exact hpres
  · have hFne : (fibSet A (sS.rev b) (sS.val b)
        (ofList l (c.ct b) + ofList l (msgs.select b))).Nonempty := fibSet_nonempty hsurjB _ _
    let sF' : FixedLenOTState :=
      { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }
    have hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
        (PMF.uniformOfFinset (fibSet A (sS.rev b) (sS.val b)
            (ofList l (c.ct b) + ofList l (msgs.select b))) hFne).map fun rb =>
          (.inr (.inr (.inr .ack)),
            ({ setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) }, sF')) := by
      rw [idealStep_inr]
      dsimp only [A, l, M, idx] at hsurjIns
      simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte,
        hlt, ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status,
        hsm, Option.isSome_some, Bool.not_true, hsc, hext, hsurjIns,
        runWith_extractIdealMsg len h1 b hsm (hI.ext_none_rc hext) hI.idealAb_false, hFne,
        PMF.map, setBitCR, sF', A, l, M, idx]
    refine ⟨?_, fun r sS' sF'' hy => ?_⟩
    · rw [hideal]
      dsimp only [kernelCR]
      rw [hsm, PMF.bind_map, PMF.bind_map]
      simp only [Function.comp_def, sF', hsm]
      rw [maskLawCR_bind_symm b,
        branchLawCR_eq_fibSet_of_surj hsc (fun _ h => by simp [hext] at h) hsurjB]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rb _ => ?_
      simp only [PMF.map, Function.comp_def]
      rw [maskLawCR_bind_symm b]
      have hlawB' : branchLawCR l M b msgs
          { setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) } = PMF.pure rb := by
        simp [branchLawCR, hsc]
      have hlawO' : branchLawCR l M (!b) msgs
          { setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) } =
          branchLawCR l M (!b) msgs sS := by
        have hrev' : ({ setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) }).rev (!b) =
            sS.rev (!b) := by cases b <;> rfl
        have hval' : ({ setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) }).val (!b) =
            sS.val (!b) := by cases b <;> rfl
        rw [branchLawCR_eq_fibSet_of_surj
          (sS := { setBitCR sS b sid hlt (rb idx) with extracted := some (b, rb) })
          (by simp [hsc]) (fun _ h => by cases b <;> cases h) (hrev'.symm ▸ hsurjO),
          branchLawCR_eq_fibSet_of_surj hsc (fun _ h => by simp [hext] at h) hsurjO]
        simp only [hrev', hval']
      rw [hlawB', hlawO', PMF.pure_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => ?_
      rw [PMF.pure_bind]
      simpa only [sF', hsm] using
        realStep_cr_deliver_symm len κ C sid hlt (sF := sF) (sF' := sF') hna hrc rfl
          (some (b, rb)) rb ro
    · simp only [hideal, PMF.mem_support_map_iff, Prod.mk.injEq] at hy
      obtain ⟨rb, hrb, _, rfl, rfl⟩ := hy
      rw [PMF.mem_support_uniformOfFinset_iff] at hrb
      refine ⟨invCorruptRecv_recordRev hI sid hlt hnd hna hrc (rb idx) (some (b, rb)) sF'
        hI.msgLen_eq hI.idealAb_false hsm (fun hc => by simp [hsc] at hc)
        (fun h => by simp at h) fun c' hc' => ?_, by simp [budgetCR, hsc]⟩
      cases Option.some.inj (hsc.symm.trans hc')
      simp only [StringOTSimState.recordRev_rev_self, StringOTSimState.recordRev_val_self,
        StringOTSimState.recordRev_rev_not]
      exact ⟨hsurjIns, hsurjO, fibSet_mem_insert_self hidx hrb⟩

private theorem step_corruptRecv_deliverCipher_extract (len : ℕ → ℕ) (κ : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (seed0 seed1 : List Bool)
    (hgood : GoodMatrices
      (block (ofList (len κ * stringOTHashInput len κ) seed0))
      (block (ofList (len κ * stringOTHashInput len κ) seed1)))
    (b : Bool)
    (hnsb : ¬ IsSurjOn (branchMat b (len κ) (stringOTHashInput len κ)
      (block (ofList (len κ * stringOTHashInput len κ) (if b then seed1 else seed0)))) (sS.rev b))
    (hso : IsSurjOn (branchMat (!b) (len κ) (stringOTHashInput len κ)
      (block (ofList (len κ * stringOTHashInput len κ) (if b then seed0 else seed1))))
      (sS.rev (!b)))
    {β : Type}
    (k₁ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTState × (ℕ → OTState Bool)) → PMF β)
    (k₂ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF β)
    (hk : ∀ r s'', InvCorruptRecv (len κ) (stringOTHashInput len κ) s''.1 s''.2 →
      CloseTo ((kernelCR (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
        (k₂ (r, s'')) (budgetCR κ s'')) :
    let l := len κ
    let M := stringOTHashInput len κ
    let sF' : FixedLenOTState :=
      { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }
    let mkC (rb : BitString (2 * l + M)) (ctO : List Bool) : StringOTCipher :=
      if b then
        { seed0, seed1, ct0 := ctO, ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn rb) }
      else
        { seed0, seed1, ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn rb), ct1 := ctO }
    CloseTo
      ((maskLawCR l M msgs sS).bind fun p =>
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn p.1)
            ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn p.2) }
        k₁ (.inr (.inl (.cipher (some c))),
          realStateCR { sS with sentCipher := some c } sF (some p)))
      ((PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _)).bind fun rb =>
        (uniformList l).bind fun ctO =>
          let c := mkC rb ctO
          k₂ (.inr (.inl (.cipher (some c))),
            ({ sS with sentCipher := some c, extracted := some (b, rb) }, sF'))) 0 := by
  intro l M sF' mkC
  have hlhs : ((maskLawCR l M msgs sS).bind fun p =>
      let c : StringOTCipher :=
        { seed0, seed1
          ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn p.1)
          ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn p.2) }
      k₁ (.inr (.inl (.cipher (some c))),
        realStateCR { sS with sentCipher := some c } sF (some p))) =
      (PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _)).bind fun rb =>
        (uniformList l).bind fun ctO =>
          let c := mkC rb ctO
          (kernelCR l M ({ sS with sentCipher := some c, extracted := some (b, rb) }, sF')).bind
            fun t => k₁ (.inr (.inl (.cipher (some c))), t) := by
    rw [maskLawCR_bind_symm b, branchLawCR_none (l := l) (M := M) hsc,
      branchLawCR_none (l := l) (M := M) hsc]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rb _ => ?_
    have hdis := uniform_mask_disintegrate (l := l) (M := M) (!b) (msgs.select (!b))
      (if b then seed0 else seed1) (k := sS.val (!b)) hso
      (f := fun ctO ro =>
        let c := mkC rb ctO
        k₁ (.inr (.inl (.cipher (some c))),
          realStateCR { sS with sentCipher := some c } sF
            (some (if b then (ro, rb) else (rb, ro)))))
    refine Eq.trans ?_
      (hdis.trans (Probability.PMF.bind_congr_on_support _ _ _ fun ctO _ => ?_))
    · cases b <;> rfl
    let c := mkC rb ctO
    have hseedO : c.seed (!b) = if b then seed0 else seed1 := by cases b <;> rfl
    have hctO : c.ct (!b) = ctO := by cases b <;> rfl
    simp only [kernelCR, sF', hsm, PMF.bind_map, Function.comp_def]
    rw [maskLawCR_bind_symm b,
      show branchLawCR l M b msgs { sS with sentCipher := some c, extracted := some (b, rb) } =
        PMF.pure rb by simp [branchLawCR],
      branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := !b) (msgs := msgs)
        (sS := { sS with sentCipher := some c, extracted := some (b, rb) }) (c := c) rfl
        (fun _ h => by cases b <;> cases h) (hseedO.symm ▸ hso),
      PMF.pure_bind]
    simp only [hseedO, hctO, realStateCR, hsm, StringOTSimState.rev, StringOTSimState.val]
    rfl
  rw [hlhs]
  refine CloseTo.bind_right _ fun rb hrb => CloseTo.bind_right _ fun ctO _ => ?_
  rw [PMF.mem_support_uniformOfFinset_iff] at hrb
  let c := mkC rb ctO
  have hInv' : InvCorruptRecv l M { sS with sentCipher := some c, extracted := some (b, rb) } sF' :=
    { hI with
      sub_del_imp := fun i hi => ⟨by simp [sF', hsm], (hI.sub_del_imp i hi).2⟩
      cipher_imp := fun _ => by simp [sF', hsm]
      no_cipher_ext := fun h => by simp at h
      ext_none_rc := fun h => by simp at h
      cipher_good := fun c' hc' => by cases Option.some.inj hc'; cases b <;> exact hgood
      cipher_surj := fun c' m hc' hm => by
        cases Option.some.inj hc'; cases Option.some.inj (hsm.symm.trans hm)
        dsimp only
        rw [show c.seed b = if b then seed1 else seed0 by cases b <;> rfl,
          show c.seed (!b) = if b then seed0 else seed1 by cases b <;> rfl]
        refine ⟨hnsb, hso, mem_fibSet.mpr ⟨(Finset.mem_filter.mp hrb).2, ?_⟩⟩
        cases b <;> simp only [c, mkC, StringOTCipher.ct, OTMessages.select, Bool.false_eq_true,
          ↓reduceIte, maskMsg_ofFn, ofList_ofFn, add_comm (ofList l _), add_assoc,
          BitString.add_self, add_zero] }
  simpa only [budgetCR, Option.isSome_some, ↓reduceIte] using
    hk (.inr (.inl (.cipher (some c))))
      ({ sS with sentCipher := some c, extracted := some (b, rb) }, sF') hInv'

private theorem step_corruptRecv_deliverCipher_good (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (seed0 seed1 : List Bool)
    (hgood : GoodMatrices
      (block (ofList (len κ * stringOTHashInput len κ) seed0))
      (block (ofList (len κ * stringOTHashInput len κ) seed1)))
    {β : Type}
    (k₁ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTState × (ℕ → OTState Bool)) → PMF β)
    (k₂ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF β)
    (hk : ∀ r s'', InvCorruptRecv (len κ) (stringOTHashInput len κ) s''.1 s''.2 →
      CloseTo ((kernelCR (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
        (k₂ (r, s'')) (budgetCR κ s'')) :
    let l := len κ
    let M := stringOTHashInput len κ
    let lhs := (maskLawCR l M msgs sS).bind fun p =>
      let c : StringOTCipher :=
        { seed0, seed1
          ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn p.1)
          ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn p.2) }
      k₁ (.inr (.inl (.cipher (some c))),
        realStateCR { sS with sentCipher := some c } sF (some p))
    let rhs := ((ProbOracleComp.runWith (stringOTIdealOracle len C)
      (simDeliverCipherCorruptRecv len κ seed0 seed1 sS) sF).map
      fun ((r, sS'), sF') => (r, (sS', sF'))).bind k₂
    CloseTo lhs rhs 0 := by
  intro l M lhs rhs
  let A0 := branchMat false l M (block (ofList (l * M) seed0))
  let A1 := branchMat true l M (block (ofList (l * M) seed1))
  have hrcNone : sF.ot.receiverChoice = none := (hI.no_cipher_ext hsc).2
  have hor := goodMatrices_implies_surj hgood (invCorruptRecv_disjoint hI)
  by_cases hs0 : IsSurjOn A0 sS.rev0
  · by_cases hs1 : IsSurjOn A1 sS.rev1
    · have hid : rhs = (uniformList l).bind fun ct0 => (uniformList l).bind fun ct1 =>
          let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
          k₂ (.inr (.inl (.cipher (some c))),
            ({ sS with sentCipher := some c, extracted := none }, sF)) := by
        dsimp only [rhs, simDeliverCipherCorruptRecv]
        dsimp only [A0, A1, l, M] at hs0 hs1
        simp only [hs0, hs1, and_self, ↓reduceIte, stringot_simps]
        rfl
      have hlhs : lhs = (uniformList l).bind fun ct0 => (uniformList l).bind fun ct1 =>
          let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
          (kernelCR l M ({ sS with sentCipher := some c, extracted := none }, sF)).bind fun t =>
            k₁ (.inr (.inl (.cipher (some c))), t) := by
        dsimp only [lhs]
        rw [maskLawCR_bind_symm false, branchLawCR_none (l := l) (M := M) hsc,
          branchLawCR_none (l := l) (M := M) hsc]
        simp only [StringOTSimState.rev_false, StringOTSimState.rev_true,
          StringOTSimState.val_false, StringOTSimState.val_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ seed0 seed1 hs0 hs1
          (f := fun ct0 ct1 r0 r1 =>
            let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
            k₁ (.inr (.inl (.cipher (some c))),
              realStateCR { sS with sentCipher := some c } sF (some (r0, r1))))]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ => ?_
        let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        simp only [kernelCR, hsm, PMF.bind_map, maskLawCR, PMF.bind_bind, Function.comp_def]
        rw [branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := false) (msgs := msgs)
            (sS := { sS with sentCipher := some c, extracted := none }) (c := c) rfl
            (fun _ h => by simp at h) hs0,
          branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := true) (msgs := msgs)
            (sS := { sS with sentCipher := some c, extracted := none }) (c := c) rfl
            (fun _ h => by simp at h) hs1]
        rfl
      rw [hlhs, hid]
      refine CloseTo.bind_right _ fun ct0 _ => CloseTo.bind_right _ fun ct1 _ => ?_
      let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
      simpa only [budgetCR, Option.isSome_some, ↓reduceIte] using
        hk (.inr (.inl (.cipher (some c))))
          ({ sS with sentCipher := some c, extracted := none }, sF)
          { hI with
            cipher_imp := fun _ => by simp [hsm]
            no_cipher_ext := fun h => by simp at h
            ext_none_rc := fun _ => hrcNone
            cipher_good := fun _ hc' => by cases Option.some.inj hc'; exact hgood
            cipher_surj := fun _ _ hc' hm => by
              cases Option.some.inj hc'; cases Option.some.inj (hsm.symm.trans hm)
              exact ⟨hs0, hs1⟩ }
    · dsimp only [rhs, simDeliverCipherCorruptRecv]
      dsimp only [A0, A1, l, M] at hs0 hs1
      simp only [hs0, hs1, and_false, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte,
        runWith_extractIdealMsg len h1 true hsm hrcNone hI.idealAb_false, stringot_simps,
        OTMessages.select]
      exact step_corruptRecv_deliverCipher_extract len κ hI hsc hsm seed0 seed1 hgood true
        hs1 hs0 k₁ k₂ hk
  · have hs1 : IsSurjOn A1 sS.rev1 := hor.resolve_left hs0
    dsimp only [rhs, simDeliverCipherCorruptRecv]
    dsimp only [A0, A1, l, M] at hs0 hs1
    simp only [hs0, hs1, false_and, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte,
      runWith_extractIdealMsg len h1 false hsm hrcNone hI.idealAb_false, stringot_simps,
      OTMessages.select]
    exact step_corruptRecv_deliverCipher_extract len κ hI hsc hsm seed0 seed1 hgood false
      hs0 hs1 k₁ k₂ hk

private theorem step_corruptRecv_deliverCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF)
    (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {β : Type}
    (k₁ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTState × (ℕ → OTState Bool)) → PMF β)
    (k₂ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF β)
    (hk : ∀ r s'', InvCorruptRecv (len κ) (stringOTHashInput len κ) s''.1 s''.2 →
      CloseTo ((kernelCR (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
        (k₂ (r, s'')) (budgetCR κ s'')) :
    CloseTo
      ((kernelCR (len κ) (stringOTHashInput len κ) (sS, sF)).bind fun t =>
        (realStep len κ C (.inr (.inr (.outer .deliverCipher))) t).bind k₁)
      ((idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF)).bind k₂)
      (budgetCR κ (sS, sF)) := by
  classical
  let l := len κ
  let M := stringOTHashInput len κ
  let seedLaw : PMF (List Bool × List Bool) :=
    (uniformList (l * M)).bind fun s0 => (uniformList (l * M)).map fun s1 => (s0, s1)
  let Good : Set (List Bool × List Bool) :=
    {p | GoodMatrices (block (ofList (l * M) p.1)) (block (ofList (l * M) p.2))}
  have hlhs : ((kernelCR l M (sS, sF)).bind fun t =>
      (realStep len κ C (.inr (.inr (.outer .deliverCipher))) t).bind k₁) =
      seedLaw.bind fun sp => (maskLawCR l M msgs sS).bind fun p =>
        let c : StringOTCipher :=
          { seed0 := sp.1, seed1 := sp.2
            ct0 := maskMsg false l M msgs.m₀ sp.1 (List.ofFn p.1)
            ct1 := maskMsg true l M msgs.m₁ sp.2 (List.ofFn p.2) }
        k₁ (.inr (.inl (.cipher (some c))),
          realStateCR { sS with sentCipher := some c } sF (some p)) := by
    dsimp only [kernelCR]
    rw [hsm, PMF.bind_map]
    have hreal (p : BitString (2 * l + M) × BitString (2 * l + M)) :
        realStep len κ C (.inr (.inr (.outer .deliverCipher))) (realStateCR sS sF (some p)) =
        seedLaw.map fun sp =>
          let c : StringOTCipher :=
            { seed0 := sp.1, seed1 := sp.2
              ct0 := maskMsg false l M msgs.m₀ sp.1 (List.ofFn p.1)
              ct1 := maskMsg true l M msgs.m₁ sp.2 (List.ofFn p.2) }
          (.inr (.inl (.cipher (some c))),
            realStateCR { sS with sentCipher := some c } sF (some p)) := by
      rw [realStep_outer_deliverCipher_active len κ h0 (msgs := msgs)
        (r0 := List.ofFn p.1) (r1 := List.ofFn p.2) (by simp [realStateCR, hsc])
        (by simp [realStateCR, hsm]) (by simp [realStateCR])]
      simp [realStateCR, h1, seedLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, l, M]
    simp only [Function.comp_def, hreal, PMF.bind_map]
    rw [_root_.PMF.bind_comm (maskLawCR l M msgs sS) seedLaw]
  have hrhs : ((idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF)).bind k₂) =
      seedLaw.bind fun sp =>
        ((ProbOracleComp.runWith (stringOTIdealOracle len C)
          (simDeliverCipherCorruptRecv len κ sp.1 sp.2 sS) sF).map
          fun ((r, sS'), sF') => (r, (sS', sF'))).bind k₂ := by
    rw [idealStep_inr]
    simp only [stringOTSim, simDeliverCipher, h0, decide_false, hsc, Option.isSome_none,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, stringot_simps, OTState.status, hsm,
      Option.isSome_some, Bool.not_true, h1, not_true_eq_false, seedLaw]
    rfl
  rw [hlhs, hrhs]
  refine (CloseTo.bind_right_tsum (err := Goodᶜ.indicator 1) seedLaw fun sp _ => ?_).mono ?_
  · by_cases hsp : sp ∈ Good
    · rw [Set.indicator_of_notMem (by simpa using hsp)]
      exact step_corruptRecv_deliverCipher_good len κ h1 hI hsc hsm sp.1 sp.2 hsp k₁ k₂ hk
    · intro event
      simp only [Set.indicator_of_mem (show sp ∈ Goodᶜ from hsp), Pi.one_apply]
      exact (PMF.toOuterMeasure_le_one _ event).trans le_add_self
  · refine (PMF.toOuterMeasure_eq_tsum_mul_indicator seedLaw Goodᶜ).ge.trans ?_
    dsimp only [seedLaw, Good, l, M, stringOTHashInput]
    rw [Set.compl_ofPred]
    simpa only [budgetCR, hsc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
      prob_not_goodMatrices_le (len κ) κ

private theorem step_corruptRecv_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact stepCR_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_deliver_noop_da len κ C sid sF hda)
      (fun om => realStep_sub_deliver_noop len κ C sid (Or.inl <| by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateCR, hlt, hda])) hI
  · have hnd : (sS.sub sid).delivered = false := by cases hd : (sS.sub sid).delivered <;> simp_all
    have hna : (sS.sub sid).aborted = false := by cases ha : (sS.sub sid).aborted <;> simp_all
    by_cases hlt : sid < stringOTCount len κ
    · cases hrc : (sS.sub sid).receiverChoice with
      | none =>
        exact stepCR_pure_all (.inr (.inr (.inr .ack))) sS sF
          (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1,
            simDeliverSubCorruptRecv, hrc, stringot_simps])
          (fun om => realStep_sub_deliver_noop len κ C sid
            (Or.inr (Or.inr (by simp [realStateCR, hlt, hrc])))) hI
      | some b =>
        cases hsm : sF.ot.senderMsgs with
        | none =>
          refine stepCR_pure (.inr (.inr (.inr .ack))) sS sF ?_
            (fun _ => realStep_sub_deliver_noop len κ C sid
              (Or.inr (Or.inl (by simp [realStateCR, hlt]))))
            (fun _ _ h _ => by simp [hsm] at h) hI
          rw [idealStep_inr]
          simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt,
            ↓reduceDIte, h0, h1, simDeliverSubCorruptRecv, hrc, stringot_simps, OTState.status,
            hsm, Option.isSome_none, Bool.not_false]
        | some msgs =>
          cases hsc : sS.sentCipher with
          | none =>
            exact step_corruptRecv_deliver_active_none len κ h0 h1 sid hlt hI hnd hna hrc hsm hsc
          | some c =>
            cases hext : sS.extracted with
            | none =>
              exact step_corruptRecv_deliver_unextracted len κ h0 h1 sid hlt hI hnd hna hrc hsm
                hsc hext
            | some p =>
              exact step_corruptRecv_deliver_extracted len κ h0 h1 sid hlt hI hnd hna hrc hsm
                hsc hext
    · exact stepCR_pure_all (.inr (.inr (.inr .ack))) sS sF
        (by simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, stringot_simps])
        (fun om => realStep_sub_deliver_noop len κ C sid (Or.inr (Or.inl <| by
          have hge : 2 * len κ + stringOTHashInput len κ ≤ sid := by
            dsimp only [stringOTCount] at hlt
            omega
          simp [realStateCR, hlt, (hI.sub_ge_sm_none sid hge).1]))) hI

private theorem step_corruptRecv_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hs : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  by_cases hdel : (sS.sub sid).delivered = true
  · exact stepCR_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun om => realStep_sub_abort_noop len κ C sid (by
        by_cases hlt : sid < stringOTCount len κ <;> simp [realStateCR, hlt, hdel])) hs
  · have hnd : (sS.sub sid).delivered = false := Bool.eq_false_iff.mpr hdel
    let s1 : StringOTSimState (stringOTCount len κ) :=
      { sS with sub := Function.update sS.sub sid { sS.sub sid with aborted := true } }
    have hdelEq := update_sub_field_eq OTState.delivered sS.sub sid
      { sS.sub sid with aborted := true } rfl
    have hsmEq := update_sub_field_eq OTState.senderMsgs sS.sub sid
      { sS.sub sid with aborted := true } rfl
    have hrcEq := update_sub_field_eq OTState.receiverChoice sS.sub sid
      { sS.sub sid with aborted := true } rfl
    refine stepCR_pure_all (.inr (.inr (.inr .ack))) s1 sF
      (by simp [idealStep_inr, stringOTSim, h1, hnd, stringot_simps, s1])
      (fun om => realStep_sub_backdoor_of_proj len κ C sid .abort
        (v := { (realStateCR sS sF om).2 sid with aborted := true }) rfl
        (by
          by_cases hlt : sid < stringOTCount len κ <;>
            simp [fotBoolBackdoor, realStateCR, hlt, hnd]) fun j => by
          by_cases hj : j = sid
          · subst hj
            by_cases hlt : j < stringOTCount len κ <;> simp [realStateCR, s1, hlt]
          · update_simp
            by_cases hlt : j < stringOTCount len κ <;>
              simp [realStateCR, s1, hlt, Function.update_of_ne hj])
      { hs with
        sub_ge_sm_none := fun j hj => by simpa only [s1, hsmEq, hdelEq] using hs.sub_ge_sm_none j hj
        sub_not_both := fun j => by
          by_cases hj : j.val = sid
          · update_simp; simp [hnd]
          · update_simp using hs.sub_not_both j
        sub_del_imp := fun j hj => by
          simpa only [s1, hrcEq] using hs.sub_del_imp j ((hdelEq j.val).symm.trans hj)
        rev_mem := fun b j => by
          have hrev : s1.rev b = sS.rev b := by cases b <;> rfl
          simpa only [hrev, s1, hdelEq, hrcEq] using hs.rev_mem b j
        rev_val := fun b j hj => (hsmEq j.val).trans (hs.rev_val b j hj)
        sub_not_del_sm_none := fun j hj =>
          (hsmEq j.val).trans (hs.sub_not_del_sm_none j ((hdelEq j.val).symm.trans hj)) }

private theorem closeTo_step_cr_exact {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : StringOTExecQ} {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    {k₁ : StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool)) → PMF Bool}
    {k₂ : StringOTExecSpec q ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF Bool}
    (hstep : StepCR len κ C q sS sF)
    (hk : ∀ r' sS' sF', InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF' →
      CloseTo ((kernelCR (len κ) (stringOTHashInput len κ) (sS', sF')).bind fun t => k₁ (r', t))
        (k₂ (r', (sS', sF'))) (budgetCR κ (sS', sF'))) :
    CloseTo
      ((kernelCR (len κ) (stringOTHashInput len κ) (sS, sF)).bind fun t =>
        (realStep len κ C q t).bind k₁)
      ((idealStep len κ C q (sS, sF)).bind k₂)
      (budgetCR κ (sS, sF)) :=
  Machine.closeTo_step_of_exact (M₁ := stringOTRealEager len κ C)
    (M₂ := execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C)
    (Inv := fun s => InvCorruptRecv (len κ) (stringOTHashInput len κ) s.1 s.2)
    (μ := kernelCR (len κ) (stringOTHashInput len κ)) (budget := budgetCR κ)
    hstep.1 (fun (r, (sS', sF')) hy => hstep.2 r sS' sF' hy)
    (fun r' s'' h => hk r' s''.1 s''.2 h)

/-- Statistical simulation within `(2 : ℝ≥0∞)⁻¹ ^ (κ + 1)` when sender `0` is honest and
receiver `1` is corrupted (`0 ∉ C ∧ 1 ∈ C`). -/
theorem closeTo_exec_corruptReceiver (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    CloseTo
      (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval
      ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) := by
  refine closeTo_exec_stringOT_of_kernel len κ C
    (fun s => InvCorruptRecv (len κ) (stringOTHashInput len κ) s.1 s.2)
    (kernelCR (len κ) (stringOTHashInput len κ))
    (budgetCR κ) ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) ?_ ?_ (fun q sS sF k₁ k₂ hs hk => ?_) Z z
  · simp only [kernelCR, realStateCR]
    congr 1
    refine Prod.ext rfl (funext fun sid => ?_)
    by_cases hlt : sid < stringOTCount len κ <;> simp [hlt]
  · refine ⟨{
      msgLen_eq := rfl, idealAb_false := rfl
      sub_ge_sm_none := fun _ _ => ⟨rfl, rfl⟩
      sub_not_both := fun _ => by simp
      sub_del_imp := fun _ h => by simp at h
      rev_mem := fun b _ => by cases b <;> simp [StringOTSimState.rev]
      rev_val := fun b _ h => by cases b <;> simp [StringOTSimState.rev] at h
      sub_not_del_sm_none := fun _ _ => rfl
      cipher_imp := fun h => by simp at h
      no_cipher_ext := fun _ => ⟨rfl, rfl⟩
      ext_none_rc := fun _ => rfl
      cipher_good := fun _ h => by simp at h
      cipher_surj := fun _ _ h _ => by simp at h }, by simp [budgetCR]⟩
  · rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · exact closeTo_step_cr_exact (step_corruptRecv_party0 len κ h0 x hs) hk
      · exact closeTo_step_cr_exact (stepCR_pure_all none sS sF
          (idealStep_inl_of_mem len κ h1 x sS sF)
          (fun _ => by simp [realStep_inl, h1]) hs) hk
    · exact closeTo_step_cr_exact (stepCR_pure_all (.inl none) sS sF
        (idealStep_inr_inl len κ C i x sS sF)
        (fun _ => realStep_inr_inl len κ C i x _) hs) hk
    · cases nq with
      | deliverCipher =>
        cases hsc : sS.sentCipher with
        | some c =>
          exact closeTo_step_cr_exact (stepCR_pure_all (.inr (.inl (.cipher none))) sS sF
            (idealStep_outer_deliverCipher_noop len κ C (Or.inl (by simp [hsc])))
            (fun _ => realStep_outer_deliverCipher_noop len κ C
              (Or.inl (by simp [realStateCR, hsc]))) hs) hk
        | none =>
          cases hsm : sF.ot.senderMsgs with
          | none =>
            exact closeTo_step_cr_exact (stepCR_pure (.inr (.inl (.cipher none))) sS sF
              (idealStep_outer_deliverCipher_noop len κ C (Or.inr hsm))
              (fun _ => realStep_outer_deliverCipher_noop len κ C
                (Or.inr (by simp [realStateCR, hsm])))
              (fun _ _ h _ => by simp [hsm] at h) hs) hk
          | some msgs =>
            exact step_corruptRecv_deliverCipher_active len κ h0 h1 hs hsc hsm k₁ k₂
              (fun r s'' h => hk r s''.1 s''.2 h)
      | corruptCipher c =>
        exact closeTo_step_cr_exact (stepCR_pure_all (.inr (.inl .ack)) sS sF
          (idealStep_outer_corruptCipher_noop len κ h0 c sS sF)
          (fun _ => realStep_outer_corruptCipher_noop len κ h0 c _) hs) hk
      | abort =>
        exact closeTo_step_cr_exact (stepCR_pure_all (.inr (.inl .ack)) sS sF
          (idealStep_outer_abort_noop len κ C sF (by simp [h1]))
          (fun _ => realStep_outer_abort_noop len κ C (by simp [h1])) hs) hk
    · rcases sq with ⟨i, x⟩ | bq
      · exact closeTo_step_cr_exact (step_corruptRecv_sub_in len κ h0 h1 sid i x hs) hk
      · cases bq with
        | query =>
          by_cases hlt : sid < stringOTCount len κ
          · exact closeTo_step_cr_exact (stepCR_pure
              (.inr (.inr (.inr (.status
                { (sS.sub sid).status with senderReady := sF.ot.senderMsgs.isSome }))))
              sS sF
              (by simpa [h0, h1] using idealStep_sub_query_of_lt len κ sid hlt (Or.inl h0) sS sF)
              (fun h => by simpa [realStateCR, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateCR sS sF none))
              (fun _ p h _ => by simpa [realStateCR, hlt, h, OTState.status] using
                realStep_sub_query_eq len κ C sid (realStateCR sS sF (some p))) hs) hk
          · exact closeTo_step_cr_exact (stepCR_pure_all
              (.inr (.inr (.inr (.status (sS.sub sid).status)))) sS sF
              (idealStep_sub_query_of_ge len κ C sid hlt sS sF)
              (fun om => by simpa [realStateCR, hlt] using
                realStep_sub_query_eq len κ C sid (realStateCR sS sF om)) hs) hk
        | abort => exact closeTo_step_cr_exact (step_corruptRecv_sub_abort len κ h1 sid hs) hk
        | deliver =>
          exact closeTo_step_cr_exact (step_corruptRecv_sub_deliver len κ h0 h1 sid hs) hk

end Cslib.Crypto.Protocols.UC.StringOT
