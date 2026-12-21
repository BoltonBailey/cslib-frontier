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
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SuppCases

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
    (hI : InvCorruptRecv l M sS sF) : Disjoint sS.rev0 sS.rev1 :=
  Finset.disjoint_left.mpr fun i h0 h1 => by
    have := ((hI.rev_mem false i).mp h0).2
    have := ((hI.rev_mem true i).mp h1).2
    grind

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

private noncomputable abbrev kernelCR (C : Finset (Fin 2)) (l M : ℕ) :=
  senderMaskKernel C (maskLawCR l M)

private noncomputable def budgetCR (κ : ℕ) {N : ℕ}
    (s : StringOTSimState N × FixedLenOTState) : ℝ≥0∞ :=
  if s.1.sentCipher.isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (κ + 1)

private abbrev StepCR (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  KernelStepProp len κ C (kernelCR C (len κ) (stringOTHashInput len κ))
    (fun sS' sF' => InvCorruptRecv (len κ) (stringOTHashInput len κ) sS' sF' ∧
      budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF)) q sS sF

private theorem cr_supp {l M : ℕ} {C : Finset (Fin 2)}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    {t : StringOTState × (ℕ → OTState Bool)}
    (ht : t ∈ (kernelCR C l M (sS, sF)).support) :
    ∃ om, t = coupledRealState C sS sF om ∧ om.isSome = sF.ot.senderMsgs.isSome := by
  dsimp only [kernelCR, senderMaskKernel] at ht
  cases hsm : sF.ot.senderMsgs with
  | none => supp_cases ht [hsm]; exact ⟨none, rfl, rfl⟩
  | some _ => supp_cases ht [hsm] with ⟨p, _, hEq⟩; exact ⟨some p, hEq.symm, rfl⟩

private def setBitCR {N : ℕ} (sS : StringOTSimState N) (b : Bool) (sid : ℕ) (hlt : sid < N)
    (bit : Bool) : StringOTSimState N :=
  let st1 := sS.recordRev b ⟨sid, hlt⟩ bit
  let prev' : OTState Bool :=
    { st1.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
  { st1 with sub := Function.update st1.sub sid prev' }

@[local simp] private theorem setBitCR_sentCipher {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).sentCipher = sS.sentCipher := by
  simp [setBitCR]

@[local simp] private theorem setBitCR_extracted {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).extracted = sS.extracted := by
  simp [setBitCR]

@[local simp] private theorem setBitCR_rev_self {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).rev b = insert ⟨sid, hlt⟩ (sS.rev b) := by
  cases b <;> rfl

@[local simp] private theorem setBitCR_val_self {N : ℕ} (sS : StringOTSimState N)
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
  | some p => simp [show b ≠ p.1 by grind, fibLawCR, dite_eq_left (fibSet_nonempty hsurj _ _)]

private theorem maskLawCR_bind_symm {l M : ℕ} {msgs : OTMessages (List Bool)}
    {sS : StringOTSimState (2 * l + M)} (b : Bool) {β : Type}
    (g : BitString (2 * l + M) × BitString (2 * l + M) → PMF β) :
    (maskLawCR l M msgs sS).bind g =
      (branchLawCR l M b msgs sS).bind fun rb =>
        (branchLawCR l M (!b) msgs sS).bind fun ro =>
          g (if b then (ro, rb) else (rb, ro)) := by
  cases b
  · simp [maskLawCR, stringot_simps]
  · simp only [maskLawCR, stringot_simps]
    exact _root_.PMF.bind_comm (branchLawCR l M false msgs sS) _ _

private theorem mem_support_branchLawCR_agree {l M : ℕ} {b : Bool}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {r : BitString (2 * l + M)}
    (hr : r ∈ (branchLawCR l M b msgs sS).support) {i : Fin (2 * l + M)} (hi : i ∈ sS.rev b) :
    r i = sS.val b i := by
  cases hsc : sS.sentCipher with
  | none =>
    simp only [branchLawCR_none hsc, PMF.mem_support_uniformOfFinset_iff, affSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    exact hr i hi
  | some c =>
    have hsurj := hI.cipher_surj c msgs hsc hsm
    rcases hext : sS.extracted with _ | ⟨b0, r_ext⟩
    · rw [branchLawCR_eq_fibSet_of_surj hsc (fun _ => by simp [hext])
          (by rw [hext] at hsurj; cases b <;> tauto),
        PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hr
      exact hr.1 i hi
    · rw [hext] at hsurj
      by_cases hbb : b = b0
      · subst hbb
        rw [show branchLawCR l M b msgs sS = PMF.pure r_ext by simp [branchLawCR, hsc, hext],
          PMF.mem_support_pure_iff] at hr
        exact hr ▸ (mem_fibSet.mp hsurj.2.2).1 i hi
      · obtain rfl : b = !b0 := by cases b <;> cases b0 <;> simp_all
        rw [branchLawCR_eq_fibSet_of_surj (b := !b0) hsc
            (fun _ h => by cases b0 <;> simp [hext] at h) hsurj.2.1,
          PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hr
        exact hr.1 i hi

private theorem invCorruptRecv_sub_preserve {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) (sid : ℕ) (v : OTState Bool)
    (hdelV : v.delivered = (sS.sub sid).delivered) (hsmV : v.senderMsgs = (sS.sub sid).senderMsgs)
    (habNb : sid < 2 * l + M → ¬ (v.delivered = true ∧ v.aborted = true))
    (hrcMono : (sS.sub sid).receiverChoice.isSome = true →
      v.receiverChoice = (sS.sub sid).receiverChoice) :
    InvCorruptRecv l M { sS with sub := Function.update sS.sub sid v } sF := by
  have hdelEq := update_sub_field_eq OTState.delivered sS.sub sid v hdelV
  have hsmEq := update_sub_field_eq OTState.senderMsgs sS.sub sid v hsmV
  have hrcM (j : ℕ) (hj : (sS.sub j).receiverChoice.isSome = true) :
      (Function.update sS.sub sid v j).receiverChoice = (sS.sub j).receiverChoice := by
    grind [Function.update_self, Function.update_of_ne]
  exact { hI with
    sub_ge_sm_none := fun j hj => by simpa only [hsmEq, hdelEq] using hI.sub_ge_sm_none j hj
    sub_not_both := fun j => by
      grind [hI.sub_not_both j, Function.update_self, Function.update_of_ne]
    sub_del_imp := fun j hj => let ⟨h1', h2'⟩ := hI.sub_del_imp j ((hdelEq j.val).symm.trans hj)
      ⟨h1', by rwa [hrcM j.val h2']⟩
    rev_mem := fun b j => by
      rw [show ({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).rev b = sS.rev b by cases b <;> rfl, hI.rev_mem, hdelEq]
      exact ⟨fun ⟨hd, hc⟩ => ⟨hd, (hrcM j.val (by simp [hc])).trans hc⟩,
        fun ⟨hd, hc⟩ => ⟨hd, (hrcM j.val (hI.sub_del_imp j hd).2).symm.trans hc⟩⟩
    rev_val := fun b j hj => (hsmEq j.val).trans (hI.rev_val b j hj)
    sub_not_del_sm_none := fun j hj =>
      (hsmEq j.val).trans (hI.sub_not_del_sm_none j ((hdelEq j.val).symm.trans hj)) }

private theorem step_corruptRecv_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inl (0, x)) sS sF :=
  step_honestSender_party0 len κ h0 x hI.msgLen_eq
    (fun _ hsm => by
      have hsc : sS.sentCipher = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hc =>
        absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm])
      have hrev (b : Bool) : sS.rev b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        absurd (hI.sub_del_imp i ((hI.rev_mem b i).mp hi).1).1 (by simp [hsm])
      simp [maskLawCR, branchLawCR, hsc, hrev, uniformOfFinset_affSet_empty])
    ⟨hI, le_rfl⟩ fun _ hsm =>
      ⟨{ hI with
        sub_del_imp := fun i hi => ⟨rfl, (hI.sub_del_imp i hi).2⟩, cipher_imp := fun _ => rfl
        cipher_surj := fun _ _ hc _ => absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm]) },
        le_rfl⟩

private theorem step_corruptRecv_sub_in (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (i : Fin 2) (x : OTInput Bool)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inl (i, x))))) sS sF := by
  fin_cases i
  · exact step_sub_in_of_notMem sid h0 x ⟨hI, le_rfl⟩
  · let sub' := Function.update sS.sub sid (fotBoolInput 1 x (sS.sub sid)).2
    have hreal (om) (hom : ∀ msgs, sF.ot.senderMsgs = some msgs →
        ∃ p, om = some p ∧ p ∈ (maskLawCR (len κ) (stringOTHashInput len κ) msgs sS).support) :
        realStep len κ C (.inr (.inr (.sub sid (.inl (1, x))))) (coupledRealState C sS sF om) =
          PMF.pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)),
            coupledRealState C { sS with sub := sub' } sF om) := by
      rw [realStep_sub, routedPure_inl, ite_eq_left h1]
      cases x with
      | send _ => simp [fotBoolInput, sub', Function.update_eq_self]
      | choose b =>
        have hrcEq : ((coupledRealState C sS sF om).2 sid).receiverChoice =
            (sS.sub sid).receiverChoice := by
          by_cases hlt : sid < stringOTCount len κ <;> simp [coupledRealState, h1, hlt]
        simp only [fotBoolInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hrcEq]
        exact congrArg PMF.pure <| Prod.ext (by split_ifs <;> rfl) <| Prod.ext rfl <|
          funext fun j => by
            by_cases hltj : j < stringOTCount len κ <;>
              by_cases hrc : (sS.sub sid).receiverChoice.isNone = true <;>
              rcases eq_or_ne j sid with rfl | hj <;>
              simp [coupledRealState, sub', fotBoolInput, Function.update_of_ne, *]
      | query =>
        have hout : ((coupledRealState C sS sF om).2 sid).receiverOutput =
            (sS.sub sid).receiverOutput := by
          by_cases hlt : sid < stringOTCount len κ
          · simp only [coupledRealState, h0, h1, hlt, ↓reduceDIte, OTState.receiverOutput]
            by_cases hab : (sS.sub sid).aborted = true
            · simp [hab]
            · by_cases hdel : (sS.sub sid).delivered = true
              · obtain ⟨hsmS, hrcS⟩ := hI.sub_del_imp ⟨sid, hlt⟩ hdel
                obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp hsmS
                obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcS
                obtain ⟨⟨r0, r1⟩, rfl, hp⟩ := hom msgs hsm
                have hmem : ⟨sid, hlt⟩ ∈ sS.rev b := (hI.rev_mem b ⟨sid, hlt⟩).mpr ⟨hdel, hb⟩
                supp_cases hp [maskLawCR] with ⟨_, hr0, _, hr1, rfl, rfl⟩
                cases b <;> simp [hab, hdel, hb, hI.rev_val _ _ hmem, OTMessages.select,
                  mem_support_branchLawCR_agree hI hsm (by assumption) hmem]
              · simp [hab, hdel]
          · simp [coupledRealState, hlt]
        simp [fotBoolInput, hout, sub', Function.update_eq_self]
    exact kernelStep_senderMask_pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)))
      { sS with sub := sub' } sF (idealStep_sub_in_of_mem len κ sid h1 x sS sF)
      (fun h => hreal none fun _ hm => by simp [h] at hm)
      (fun msgs p h hp => hreal (some p) fun _ hm =>
        ⟨p, rfl, Option.some.inj (h.symm.trans hm) ▸ hp⟩)
      ⟨invCorruptRecv_sub_preserve hI sid (fotBoolInput 1 x (sS.sub sid)).2
        (fotBoolInput_delivered 1 x _) (fotBoolInput_senderMsgs_of_one x _)
        (fun hlt => by simpa only [fotBoolInput_delivered, fotBoolInput_aborted] using
          hI.sub_not_both ⟨sid, hlt⟩)
        (fotBoolInput_receiverChoice_mono x), le_rfl⟩

private theorem realStep_cr_deliver_symm (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF sF' : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (ext' : Option (Bool × BitString (stringOTCount len κ)))
    (rb ro : BitString (stringOTCount len κ)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .deliver))))
        (coupledRealState C sS sF (some (if b then (ro, rb) else (rb, ro)))) =
      PMF.pure (.inr (.inr (.inr .ack)),
        coupledRealState C { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := ext' } sF'
          (some (if b then (ro, rb) else (rb, ro)))) :=
  realStep_coupled_sub_backdoor len κ C sid .deliver
    (v := { sS.sub sid with senderMsgs := some ⟨rb ⟨sid, hlt⟩, rb ⟨sid, hlt⟩⟩, delivered := true })
    (by simp [setBitCR]) (fun _ => ⟨by simp, hsm'⟩) (fun hn => absurd h1 hn)
    (by cases b <;> simp [fotBoolBackdoor, coupledRealState, setBitCR, h0, h1, hlt, hrc, hna])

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
  have hrev' (b' : Bool) : ({ setBitCR sS b sid hlt bit with extracted := ext' }).rev b' =
      (sS.recordRev b ⟨sid, hlt⟩ bit).rev b' := by cases b' <;> rfl
  have hval' (b' : Bool) : ({ setBitCR sS b sid hlt bit with extracted := ext' }).val b' =
      (sS.recordRev b ⟨sid, hlt⟩ bit).val b' := by cases b' <;> rfl
  refine ⟨hml, habF,
    fun j hj => by
      simp only [setBitCR, StringOTSimState.recordRev_sub]
      grind [hI.sub_ge_sm_none j hj, Function.update_of_ne],
    fun j => by
      simp only [setBitCR, StringOTSimState.recordRev_sub]
      grind [hI.sub_not_both j, Function.update_self, Function.update_of_ne],
    fun j hj => by
      simp only [setBitCR, StringOTSimState.recordRev_sub] at hj ⊢
      by_cases heq : j.val = sid
      · simp [heq, hsm', hrc]
      · rw [Function.update_of_ne heq] at hj ⊢
        exact ⟨by simp [hsm'], (hI.sub_del_imp j hj).2⟩,
    fun b' j => by
      have hrm := hI.rev_mem b' j
      rw [hrev']
      cases b <;> cases b' <;> simp only [setBitCR, StringOTSimState.recordRev,
        StringOTSimState.rev, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hrm ⊢ <;>
        grind [Function.update_self, Function.update_of_ne, Fin.ext_iff],
    fun b' j hj => by
      have hrv := hI.rev_val b' j
      have hi' := hidx b'
      rw [hrev'] at hj
      rw [hval']
      cases b <;> cases b' <;> simp only [setBitCR, StringOTSimState.recordRev,
        StringOTSimState.rev, StringOTSimState.val, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_insert] at hrv hi' hj ⊢ <;>
        grind [Function.update_self, Function.update_of_ne, Fin.ext_iff],
    fun j hj => by
      simp only [setBitCR, StringOTSimState.recordRev_sub] at hj ⊢
      grind [hI.sub_not_del_sm_none j, Function.update_self, Function.update_of_ne],
    fun _ => by simp [hsm'], fun hc => hnoC (by simpa [setBitCR] using hc), hextRc,
    fun c hc => hI.cipher_good c (by simpa [setBitCR] using hc),
    fun c _ hc hm => by
      cases Option.some.inj (hsm'.symm.trans hm)
      have hs := hsurj' c (by simpa [setBitCR] using hc)
      cases ext' <;> exact hs⟩

private theorem idealStep_cr_deliver_eq (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        (simDeliverSubCorruptRecv len κ sid hlt sS) sF).map
          fun ((r, sS'), sF') => (r, (sS', sF')) := by
  rw [idealStep_inr]
  simp [stringOTSim, simDeliverSub, hnd, hna, hlt, h0, h1]

private theorem step_corruptRecv_deliver_unif_bit (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    (hdis : branchLawCR (len κ) (stringOTHashInput len κ) b msgs sS =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        branchLawCR (len κ) (stringOTHashInput len κ) b msgs (setBitCR sS b sid hlt bit))
    (hagree : ∀ bit rb,
      rb ∈ (branchLawCR (len κ) (stringOTHashInput len κ) b msgs
        (setBitCR sS b sid hlt bit)).support → rb ⟨sid, hlt⟩ = bit)
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (PMF.uniformOfFintype Bool).map fun bit =>
        (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt bit, sF)))
    (hpres : ∀ bit, InvCorruptRecv (len κ) (stringOTHashInput len κ)
      (setBitCR sS b sid hlt bit) sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  refine ⟨?_, fun _ _ _ hy => by
    supp_cases hy [hideal] with ⟨bit, _, hS, hF⟩
    exact ⟨hS ▸ hF ▸ hpres bit, by simp [budgetCR, ← hS]⟩⟩
  dsimp only [kernelCR, senderMaskKernel]
  rw [hideal, hsm, PMF.bind_map, PMF.bind_map, maskLawCR_bind_symm b, hdis, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
  simp only [Function.comp_def, hsm, PMF.map, PMF.bind_bind, PMF.pure_bind]
  rw [maskLawCR_bind_symm b, branchLawCR_other_setBitCR]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun rb hrb =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => by
      simpa only [hagree bit rb hrb, setBitCR_with_extracted] using
        realStep_cr_deliver_symm len κ h0 h1 sid hlt (sF := sF) (sF' := sF) hna hrc rfl
          sS.extracted rb ro

private theorem step_corruptRecv_deliver_surj_bit (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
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
  have hlawB' (bit : Bool) := branchLawCR_eq_fibSet_of_surj (l := len κ)
    (M := stringOTHashInput len κ) (b := b) (msgs := msgs) (sS := setBitCR sS b sid hlt bit)
    (c := c) (by simp [hsc]) (fun r => by simpa using hnoExt r) (by simpa using hsurjIns)
  refine step_corruptRecv_deliver_unif_bit len κ h0 h1 sid hlt hna hrc hsm ?_ ?_ hideal hpres
  · rw [branchLawCR_eq_fibSet_of_surj hsc hnoExt
        (isSurjOn_antitone (Finset.subset_insert _ _) hsurjIns),
      uniform_fibSet_eq_bind_insert hidx hsurjIns (sS.val b) _]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => by
      simpa only [setBitCR_rev_self, setBitCR_val_self] using (hlawB' bit).symm
  · intro bit rb hrb
    rw [hlawB' bit, PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hrb
    simpa [setBitCR_rev_self, setBitCR_val_self] using hrb.1 ⟨sid, hlt⟩ (by simp)

private theorem step_corruptRecv_deliver_collapse (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF sF' : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    (hsm' : sF'.ot.senderMsgs = some msgs) {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (rbLaw : PMF (BitString (stringOTCount len κ)))
    (hlawB : branchLawCR (len κ) (stringOTHashInput len κ) b msgs sS = rbLaw)
    (hlawO : ∀ rb ∈ rbLaw.support,
      branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs
        { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) } =
        branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs sS)
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      rbLaw.map fun rb => (.inr (.inr (.inr .ack)),
        ({ setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) }, sF')))
    (hpres : ∀ rb ∈ rbLaw.support, InvCorruptRecv (len κ) (stringOTHashInput len κ)
      { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) } sF') :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  refine ⟨?_, fun _ _ _ hy => by
    supp_cases hy [hideal] with ⟨rb, hrb, _, hS, hF⟩
    exact ⟨hS ▸ hF ▸ hpres rb hrb, by simp [budgetCR, ← hS, hsc]⟩⟩
  dsimp only [kernelCR, senderMaskKernel]
  rw [hideal, hsm, PMF.bind_map, PMF.bind_map, maskLawCR_bind_symm b, hlawB]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rb hrb => ?_
  simp only [Function.comp_def, hsm', PMF.map, PMF.bind_bind, PMF.pure_bind]
  rw [maskLawCR_bind_symm b, hlawO rb hrb,
    show branchLawCR (len κ) (stringOTHashInput len κ) b msgs
        { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) } =
      PMF.pure rb by simp [branchLawCR, hsc],
    PMF.pure_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ro _ => by
    simpa only [hsm', hsm] using realStep_cr_deliver_symm len κ h0 h1 sid hlt
      (sF := sF) (sF' := sF') hna hrc (hsm'.trans hsm.symm) (some (b, rb)) rb ro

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
  let idx : Fin (stringOTCount len κ) := ⟨sid, hlt⟩
  have hidx : idx ∉ sS.rev b := by simp [hI.rev_mem, idx, hnd]
  obtain ⟨hns0, hs1, hmem0⟩ := by simpa only [hext] using hI.cipher_surj c msgs hsc hsm
  by_cases hbb : b = b0
  · subst hbb
    exact step_corruptRecv_deliver_collapse len κ h0 h1 sid hlt hna hrc hsm hsm hsc
      (PMF.pure r_ext) (by simp [branchLawCR, hsc, hext])
      (fun rb hrb => by
        rw [(PMF.mem_support_pure_iff ..).mp hrb, ← hext, setBitCR_with_extracted]
        exact branchLawCR_other_setBitCR ..)
      (by simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
            hrc, stringot_simps, OTState.status, hsm, hsc, hext, setBitCR])
      fun rb hrb => by
        rw [(PMF.mem_support_pure_iff ..).mp hrb]
        exact invCorruptRecv_recordRev hI sid hlt hnd hna hrc (r_ext idx) (some (b, r_ext)) sF
          hI.msgLen_eq hI.idealAb_false hsm (by simp [hsc]) (by simp) fun _ hc' => by
            cases Option.some.inj (hsc.symm.trans hc')
            exact ⟨fun h => hns0 (isSurjOn_antitone (Finset.subset_insert idx _)
                (by simpa using h)),
              by simpa using hs1,
              by simpa only [StringOTSimState.recordRev_rev_self,
                StringOTSimState.recordRev_val_self] using fibSet_mem_insert_self hidx hmem0⟩
  · obtain rfl : b = !b0 := by cases b <;> cases b0 <;> simp_all
    have hdisjIns : Disjoint (sS.rev b0) (insert idx (sS.rev (!b0))) :=
      Finset.disjoint_insert_right.mpr ⟨by simp [hI.rev_mem, idx, hnd], by
        cases b0 <;> [exact invCorruptRecv_disjoint hI; exact (invCorruptRecv_disjoint hI).symm]⟩
    have hsurjIns : IsSurjOn (branchMat (!b0) (len κ) (stringOTHashInput len κ)
        (block (ofList (len κ * stringOTHashInput len κ) (c.seed (!b0)))))
        (insert idx (sS.rev (!b0))) := by
      cases b0
      · exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hdisjIns).resolve_left hns0
      · exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hdisjIns.symm).resolve_right hns0
    refine step_corruptRecv_deliver_surj_bit len κ h0 h1 sid hlt hna hrc hsm hsc
      (fun _ h => by cases b0 <;> simp [hext] at h) hidx hsurjIns
      (by simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
            hrc, stringot_simps, OTState.status, hsm, hsc, hext,
            show (!b0) ≠ b0 by cases b0 <;> decide, PMF.map, setBitCR])
      fun bit => by
        have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit (some (b0, r_ext)) sF
          hI.msgLen_eq hI.idealAb_false hsm (by simp [hsc]) (by simp) fun _ hc' => by
            cases Option.some.inj (hsc.symm.trans hc')
            have hr := sS.recordRev_rev_not (!b0) ⟨sid, hlt⟩ bit
            have hv := sS.recordRev_val_not (!b0) ⟨sid, hlt⟩ bit
            simp only [Bool.not_not] at hr hv
            simpa only [StringOTSimState.recordRev_rev_self, hr, hv] using ⟨hns0, hsurjIns, hmem0⟩
        rwa [← hext, setBitCR_with_extracted] at hpres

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
  have hidx : idx ∉ sS.rev b := by simp [hI.rev_mem, idx, hnd]
  obtain ⟨hs0, hs1⟩ : IsSurjOn (branchMat false l M (block (ofList (l * M) c.seed0))) sS.rev0 ∧
      IsSurjOn (branchMat true l M (block (ofList (l * M) c.seed1))) sS.rev1 := by
    simpa [hext] using hI.cipher_surj c msgs hsc hsm
  have hsurjB : IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b)))) (sS.rev b) := by
    cases b <;> assumption
  have hsurjO : IsSurjOn (branchMat (!b) l M (block (ofList (l * M) (c.seed (!b)))))
      (sS.rev (!b)) := by cases b <;> assumption
  by_cases hsurjIns :
      IsSurjOn (branchMat b l M (block (ofList (l * M) (c.seed b)))) (insert idx (sS.rev b))
  · refine step_corruptRecv_deliver_surj_bit len κ h0 h1 sid hlt hna hrc hsm hsc
      (fun _ => by simp [hext]) hidx hsurjIns
      (by dsimp only [l, M, idx] at hsurjIns
          simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
            hrc, stringot_simps, OTState.status, hsm, hsc, hext, hsurjIns, PMF.map, setBitCR])
      fun bit => by
        have hpres := invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit none sF
          hI.msgLen_eq hI.idealAb_false hsm (by simp [hsc]) (fun _ => hI.ext_none_rc hext)
          fun _ hc' => by
            cases Option.some.inj (hsc.symm.trans hc')
            cases b <;> [exact ⟨hsurjIns, hs1⟩; exact ⟨hs0, hsurjIns⟩]
        rwa [← hext, setBitCR_with_extracted] at hpres
  · have hFne := fibSet_nonempty hsurjB (sS.val b) (ofList l (c.ct b) + ofList l (msgs.select b))
    let sF' : FixedLenOTState :=
      { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }
    exact step_corruptRecv_deliver_collapse len κ h0 h1 sid hlt hna hrc hsm hsm (sF' := sF') hsc
      (PMF.uniformOfFinset _ hFne)
      (branchLawCR_eq_fibSet_of_surj hsc (fun _ => by simp [hext]) hsurjB)
      (fun rb _ => by
        cases b <;> simp [branchLawCR, fibLawCR, setBitCR, hsc, hext, StringOTSimState.recordRev,
          StringOTSimState.rev, StringOTSimState.val])
      (by dsimp only [l, M, idx] at hsurjIns
          simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
            hrc, stringot_simps, OTState.status, hsm, hsc, hext, hsurjIns,
            runWith_extractIdealMsg len h1 b hsm (hI.ext_none_rc hext) hI.idealAb_false, hFne,
            PMF.map, setBitCR, sF', l, M])
      fun rb hrb => invCorruptRecv_recordRev hI sid hlt hnd hna hrc (rb idx) (some (b, rb)) sF'
        hI.msgLen_eq hI.idealAb_false hsm (by simp [hsc]) (by simp) fun _ hc' => by
          cases Option.some.inj (hsc.symm.trans hc')
          simpa only [StringOTSimState.recordRev_rev_self, StringOTSimState.recordRev_val_self,
            StringOTSimState.recordRev_rev_not] using ⟨hsurjIns, hsurjO,
              fibSet_mem_insert_self hidx ((PMF.mem_support_uniformOfFinset_iff ..).mp hrb)⟩

private theorem invCorruptRecv_sentCipher {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : InvCorruptRecv l M sS sF) {msgs : OTMessages (List Bool)}
    (c : StringOTCipher) (ext : Option (Bool × BitString (2 * l + M)))
    (hml : sF'.msgLen = l) (hab : sF'.ot.aborted = false) (hsm' : sF'.ot.senderMsgs = some msgs)
    (hextRc : ext = none → sF'.ot.receiverChoice = none)
    (hgood : GoodMatrices (block (ofList (l * M) c.seed0)) (block (ofList (l * M) c.seed1)))
    (hsurj : match ext with
      | none =>
        IsSurjOn (branchMat false l M (block (ofList (l * M) c.seed0))) sS.rev0 ∧
        IsSurjOn (branchMat true l M (block (ofList (l * M) c.seed1))) sS.rev1
      | some (b0, r_ext) =>
        ¬ IsSurjOn (branchMat b0 l M (block (ofList (l * M) (c.seed b0)))) (sS.rev b0) ∧
        IsSurjOn (branchMat (!b0) l M (block (ofList (l * M) (c.seed (!b0))))) (sS.rev (!b0)) ∧
        r_ext ∈ fibSet (branchMat b0 l M (block (ofList (l * M) (c.seed b0))))
          (sS.rev b0) (sS.val b0) (ofList l (c.ct b0) + ofList l (msgs.select b0))) :
    InvCorruptRecv l M { sS with sentCipher := some c, extracted := ext } sF' :=
  { hI with
    msgLen_eq := hml, idealAb_false := hab
    sub_del_imp := fun i hi => ⟨by simp [hsm'], (hI.sub_del_imp i hi).2⟩
    cipher_imp := fun _ => by simp [hsm'], no_cipher_ext := by simp, ext_none_rc := hextRc
    cipher_good := fun _ hc' => Option.some.inj hc' ▸ hgood
    cipher_surj := fun _ _ hc' hm => by
      cases Option.some.inj hc'
      cases Option.some.inj (hsm'.symm.trans hm)
      cases ext <;> exact hsurj }

private theorem step_corruptRecv_deliverCipher_extract (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C)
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
      CloseTo ((kernelCR C (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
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
          coupledRealState C { sS with sentCipher := some c } sF (some p)))
      ((PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _)).bind fun rb =>
        (uniformList l).bind fun ctO =>
          let c := mkC rb ctO
          k₂ (.inr (.inl (.cipher (some c))),
            ({ sS with sentCipher := some c, extracted := some (b, rb) }, sF'))) 0 := by
  intro l M sF' mkC
  rw [maskLawCR_bind_symm b, branchLawCR_none (l := l) (M := M) hsc,
    branchLawCR_none (l := l) (M := M) hsc]
  refine CloseTo.bind_right _ fun rb hrb => ?_
  rw [show (PMF.uniformOfFinset (affSet (sS.rev (!b)) (sS.val (!b))) (affSet_nonempty _ _)).bind
      (fun ro => _) = (uniformList l).bind fun ctO =>
        (PMF.uniformOfFinset (fibSet (branchMat (!b) l M
          (block (ofList (l * M) (if b then seed0 else seed1)))) (sS.rev (!b)) (sS.val (!b))
          (ofList l ctO + ofList l (msgs.select (!b)))) (fibSet_nonempty hso _ _)).bind fun ro =>
          let c := mkC rb ctO
          k₁ (.inr (.inl (.cipher (some c))), coupledRealState C { sS with sentCipher := some c } sF
            (some (if b then (ro, rb) else (rb, ro)))) from
      (by cases b <;> rfl : _ = _).trans (uniform_mask_disintegrate (l := l) (M := M) (!b)
        (msgs.select (!b)) (if b then seed0 else seed1) (k := sS.val (!b)) hso _)]
  refine CloseTo.bind_right _ fun ctO _ => ?_
  let c := mkC rb ctO
  have hseedO : c.seed (!b) = if b then seed0 else seed1 := by cases b <;> rfl
  have hctO : c.ct (!b) = ctO := by cases b <;> rfl
  have hker := hk (.inr (.inl (.cipher (some c))))
    ({ sS with sentCipher := some c, extracted := some (b, rb) }, sF')
    (invCorruptRecv_sentCipher hI c (some (b, rb)) hI.msgLen_eq hI.idealAb_false hsm (by simp)
      (by cases b <;> exact hgood) (by
        dsimp only [l, M]
        rw [show c.seed b = if b then seed1 else seed0 by cases b <;> rfl, hseedO]
        refine ⟨hnsb, hso, mem_fibSet.mpr
          ⟨(Finset.mem_filter.mp ((PMF.mem_support_uniformOfFinset_iff ..).mp hrb)).2, ?_⟩⟩
        cases b <;> simp only [c, mkC, l, M, StringOTCipher.ct, OTMessages.select,
          Bool.false_eq_true, ↓reduceIte, maskMsg_ofFn, ofList_ofFn, add_comm (ofList (len κ) _),
          add_assoc, BitString.add_self, add_zero]))
  simp only [budgetCR, Option.isSome_some, ↓reduceIte, kernelCR, senderMaskKernel, sF', hsm,
    PMF.bind_map, Function.comp_def] at hker
  rw [maskLawCR_bind_symm b,
    show branchLawCR l M b msgs { sS with sentCipher := some c, extracted := some (b, rb) } =
      PMF.pure rb by simp [branchLawCR],
    branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := !b) (msgs := msgs)
      (sS := { sS with sentCipher := some c, extracted := some (b, rb) }) (c := c) rfl
      (fun _ h => by cases b <;> cases h) (hseedO.symm ▸ hso), PMF.pure_bind] at hker
  simpa only [hseedO, hctO, coupledRealState, h1, not_true_eq_false, ↓reduceIte, hsm,
    StringOTSimState.rev, StringOTSimState.val, stringOTCount, sF'] using hker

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
      CloseTo ((kernelCR C (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
        (k₂ (r, s'')) (budgetCR κ s'')) :
    let l := len κ
    let M := stringOTHashInput len κ
    let lhs := (maskLawCR l M msgs sS).bind fun p =>
      let c : StringOTCipher :=
        { seed0, seed1
          ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn p.1)
          ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn p.2) }
      k₁ (.inr (.inl (.cipher (some c))),
        coupledRealState C { sS with sentCipher := some c } sF (some p))
    let rhs := ((ProbOracleComp.runWith (stringOTIdealOracle len C)
      (simDeliverCipherCorruptRecv len κ seed0 seed1 sS) sF).map
      fun ((r, sS'), sF') => (r, (sS', sF'))).bind k₂
    CloseTo lhs rhs 0 := by
  intro l M lhs rhs
  let A0 := branchMat false l M (block (ofList (l * M) seed0))
  let A1 := branchMat true l M (block (ofList (l * M) seed1))
  have hrcNone : sF.ot.receiverChoice = none := (hI.no_cipher_ext hsc).2
  by_cases hs0 : IsSurjOn A0 sS.rev0
  · by_cases hs1 : IsSurjOn A1 sS.rev1
    · dsimp only [lhs, rhs, simDeliverCipherCorruptRecv]
      dsimp only [A0, A1, l, M] at hs0 hs1
      simp only [hs0, hs1, and_self, ↓reduceIte, stringot_simps, l]
      rw [maskLawCR_bind_symm false, branchLawCR_none (l := l) (M := M) hsc,
        branchLawCR_none (l := l) (M := M) hsc]
      simp only [StringOTSimState.rev_false, StringOTSimState.rev_true,
        StringOTSimState.val_false, StringOTSimState.val_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ seed0 seed1 hs0 hs1
        (f := fun ct0 ct1 r0 r1 => let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
          k₁ (.inr (.inl (.cipher (some c))),
            coupledRealState C { sS with sentCipher := some c } sF (some (r0, r1))))]
      refine CloseTo.bind_right _ fun ct0 _ => CloseTo.bind_right _ fun ct1 _ => ?_
      let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
      have hker := hk (.inr (.inl (.cipher (some c))))
        ({ sS with sentCipher := some c, extracted := none }, sF)
        (invCorruptRecv_sentCipher hI c none hI.msgLen_eq hI.idealAb_false hsm
          (fun _ => hrcNone) hgood ⟨hs0, hs1⟩)
      simp only [budgetCR, Option.isSome_some, ↓reduceIte, kernelCR, senderMaskKernel, hsm,
        PMF.bind_map, maskLawCR, PMF.bind_bind, Function.comp_def] at hker
      rw [branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := false) (msgs := msgs)
          (sS := { sS with sentCipher := some c, extracted := none }) (c := c) rfl
          (fun _ h => by simp at h) hs0,
        branchLawCR_eq_fibSet_of_surj (l := l) (M := M) (b := true) (msgs := msgs)
          (sS := { sS with sentCipher := some c, extracted := none }) (c := c) rfl
          (fun _ h => by simp at h) hs1] at hker
      exact hker
    · dsimp only [rhs, simDeliverCipherCorruptRecv]
      dsimp only [A0, A1, l, M] at hs0 hs1
      simp only [hs0, hs1, and_false, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte,
        runWith_extractIdealMsg len h1 true hsm hrcNone hI.idealAb_false, stringot_simps,
        OTMessages.select]
      exact step_corruptRecv_deliverCipher_extract len κ h1 hI hsc hsm seed0 seed1 hgood true
        hs1 hs0 k₁ k₂ hk
  · have hs1 : IsSurjOn A1 sS.rev1 :=
      (goodMatrices_implies_surj hgood (invCorruptRecv_disjoint hI)).resolve_left hs0
    dsimp only [rhs, simDeliverCipherCorruptRecv]
    dsimp only [A0, A1, l, M] at hs0 hs1
    simp only [hs0, hs1, false_and, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte,
      runWith_extractIdealMsg len h1 false hsm hrcNone hI.idealAb_false, stringot_simps,
      OTMessages.select]
    exact step_corruptRecv_deliverCipher_extract len κ h1 hI hsc hsm seed0 seed1 hgood false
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
      CloseTo ((kernelCR C (len κ) (stringOTHashInput len κ) s'').bind fun t => k₁ (r, t))
        (k₂ (r, s'')) (budgetCR κ s'')) :
    CloseTo
      ((kernelCR C (len κ) (stringOTHashInput len κ) (sS, sF)).bind fun t =>
        (realStep len κ C (.inr (.inr (.outer .deliverCipher))) t).bind k₁)
      ((idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF)).bind k₂)
      (budgetCR κ (sS, sF)) := by
  classical
  let l := len κ
  let M := stringOTHashInput len κ
  let seedLaw := (uniformList (l * M)).bind fun s0 => (uniformList (l * M)).map fun s1 => (s0, s1)
  let Good : Set (List Bool × List Bool) :=
    {p | GoodMatrices (block (ofList (l * M) p.1)) (block (ofList (l * M) p.2))}
  rw [← PMF.bind_bind, show ((kernelCR C l M (sS, sF)).bind
        (realStep len κ C (.inr (.inr (.outer .deliverCipher))))).bind k₁ =
      seedLaw.bind fun sp => (maskLawCR l M msgs sS).bind fun p =>
        let c : StringOTCipher :=
          { seed0 := sp.1, seed1 := sp.2
            ct0 := maskMsg false l M msgs.m₀ sp.1 (List.ofFn p.1)
            ct1 := maskMsg true l M msgs.m₁ sp.2 (List.ofFn p.2) }
        k₁ (.inr (.inl (.cipher (some c))),
          coupledRealState C { sS with sentCipher := some c } sF (some p)) from by
      dsimp only [kernelCR, senderMaskKernel]
      rw [hsm, bind_realStep_outer_deliverCipher_active len κ h0 hsc hsm]
      simp only [seedLaw, h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, stringot_simps]
      rfl,
    show ((idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF)).bind k₂) =
      seedLaw.bind fun sp => ((ProbOracleComp.runWith (stringOTIdealOracle len C)
        (simDeliverCipherCorruptRecv len κ sp.1 sp.2 sS) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF'))).bind k₂ from by
      rw [idealStep_inr]
      simp only [stringOTSim, simDeliverCipher, h0, decide_false, hsc, Option.isSome_none,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, stringot_simps, OTState.status, hsm,
        Option.isSome_some, Bool.not_true, h1, not_true_eq_false, seedLaw]
      rfl]
  refine (CloseTo.bind_right_tsum (err := Goodᶜ.indicator 1) seedLaw fun sp _ => ?_).mono ?_
  · by_cases hsp : sp ∈ Good
    · rw [Set.indicator_of_notMem (by simpa using hsp)]
      exact step_corruptRecv_deliverCipher_good len κ h1 hI hsc hsm sp.1 sp.2 hsp k₁ k₂ hk
    · exact fun e => by
        simp only [Set.indicator_of_mem (show sp ∈ Goodᶜ from hsp), Pi.one_apply]
        exact (PMF.toOuterMeasure_le_one _ e).trans le_add_self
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
  · exact step_sub_deliver_noop_of_da_or_ge (Or.inl h0) sid
      (fun _ ht => (cr_supp ht).imp fun _ h => h.1) (Or.inl hda) ⟨hI, le_rfl⟩
  by_cases hlt : sid < stringOTCount len κ
  · obtain ⟨hnd, hna⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hda)
    cases hrc : (sS.sub sid).receiverChoice with
    | none =>
      exact kernelStep_senderMask_pure_all (.inr (.inr (.inr .ack))) sS sF
        (by simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
          hrc, stringot_simps])
        (fun _ => realStep_sub_deliver_noop len κ C sid
          (Or.inr (Or.inr (by simp [coupledRealState, h1, hlt, hrc])))) ⟨hI, le_rfl⟩
    | some b =>
      cases hsm : sF.ot.senderMsgs with
      | none =>
        exact kernelStep_senderMask_pure (.inr (.inr (.inr .ack))) sS sF
          (by simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
                hrc, stringot_simps, OTState.status, hsm])
          (fun _ => realStep_sub_deliver_noop len κ C sid
            (Or.inr (Or.inl (by simp [coupledRealState, h0, hlt]))))
          (fun _ _ h _ => by simp [hsm] at h) ⟨hI, le_rfl⟩
      | some msgs =>
        cases hsc : sS.sentCipher with
        | none =>
          have hidx : ⟨sid, hlt⟩ ∉ sS.rev b := by simp [hI.rev_mem, hnd]
          refine step_corruptRecv_deliver_unif_bit len κ h0 h1 sid hlt hna hrc hsm
            (by rw [branchLawCR_none hsc, uniform_affSet_eq_bind_insert hidx (sS.val b)]
                exact Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => by
                  rw [branchLawCR_none (by simp [hsc])]
                  simp only [setBitCR_rev_self, setBitCR_val_self])
            (fun bit rb hrb => by
              rw [branchLawCR_none (by simp [hsc])] at hrb
              simp only [PMF.mem_support_uniformOfFinset_iff, affSet, Finset.mem_filter,
                Finset.mem_univ, true_and, setBitCR_rev_self, setBitCR_val_self] at hrb
              simpa using hrb ⟨sid, hlt⟩ (by simp))
            (by simp [idealStep_cr_deliver_eq len κ h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
                  hrc, stringot_simps, OTState.status, hsm, hsc, PMF.map, setBitCR])
            fun bit => by
              have hnoC := hI.no_cipher_ext hsc
              simpa only [← hnoC.1, setBitCR_with_extracted] using
                invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit none sF hI.msgLen_eq
                  hI.idealAb_false hsm (fun _ => ⟨rfl, hnoC.2⟩) (fun _ => hnoC.2) (by simp [hsc])
        | some _ =>
          cases hext : sS.extracted with
          | none =>
            exact step_corruptRecv_deliver_unextracted len κ h0 h1 sid hlt hI hnd hna hrc hsm hsc
              hext
          | some _ =>
            exact step_corruptRecv_deliver_extracted len κ h0 h1 sid hlt hI hnd hna hrc hsm hsc
              hext
  · exact step_sub_deliver_noop_of_da_or_ge (Or.inl h0) sid
      (fun _ ht => (cr_supp ht).imp fun _ h => h.1)
      (Or.inr ⟨hlt, Or.inl (hI.sub_ge_sm_none sid (Nat.le_of_not_lt hlt)).1⟩) ⟨hI, le_rfl⟩

private theorem step_corruptRecv_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hs : InvCorruptRecv (len κ) (stringOTHashInput len κ) sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  by_cases hdel : (sS.sub sid).delivered = true
  · exact kernelStep_senderMask_pure_all (.inr (.inr (.inr .ack))) sS sF
      (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun _ => realStep_sub_abort_noop len κ C sid (by simp [hdel])) ⟨hs, le_rfl⟩
  · have hnd : (sS.sub sid).delivered = false := Bool.eq_false_iff.mpr hdel
    let v : OTState Bool := { sS.sub sid with aborted := true }
    exact kernelStep_senderMask_pure_all (.inr (.inr (.inr .ack)))
      { sS with sub := Function.update sS.sub sid v } sF
      (by simp [idealStep_inr, stringOTSim, h1, hnd, stringot_simps, v])
      (fun _ => realStep_coupled_sub_backdoor len κ C sid .abort rfl
        (fun _ => ⟨rfl, rfl⟩) (fun hn => absurd h1 hn)
        (by by_cases hlt : sid < stringOTCount len κ <;>
              simp [fotBoolBackdoor, coupledRealState, hlt, hnd, v]))
      ⟨invCorruptRecv_sub_preserve hs sid v rfl rfl (fun _ => by simp [v, hnd]) (fun _ => rfl),
        le_rfl⟩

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
    (kernelCR C (len κ) (stringOTHashInput len κ)) (budgetCR κ) ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1))
    (by simp [kernelCR, senderMaskKernel, coupledRealState_init])
    ⟨⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp, fun _ h => by simp at h,
      fun b _ => by cases b <;> simp [StringOTSimState.rev],
      fun b _ h => by cases b <;> simp [StringOTSimState.rev] at h,
      fun _ _ => rfl, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ h => by simp at h, fun _ _ h _ => by simp at h⟩, by simp [budgetCR]⟩
    (fun q sS sF k₁ k₂ hs hk => ?_) Z z
  by_cases hact : q = .inr (.inr (.outer .deliverCipher)) ∧ sS.sentCipher = none ∧
      sF.ot.senderMsgs.isSome = true
  · obtain ⟨rfl, hsc, hsmS⟩ := hact
    obtain ⟨_, hsm⟩ := Option.isSome_iff_exists.mp hsmS
    exact step_corruptRecv_deliverCipher_active len κ h0 h1 hs hsc hsm k₁ k₂
      (fun r s'' h => hk r s''.1 s''.2 h)
  · refine closeTo_step_of_kernelStep (q := q)
      (Inv := InvCorruptRecv (len κ) (stringOTHashInput len κ)) ?_ hk
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, sq⟩))
    · fin_cases i
      · exact step_corruptRecv_party0 len κ h0 x hs
      · exact step_inl_of_mem h1 x ⟨hs, le_rfl⟩
    · exact step_inr_inl i x ⟨hs, le_rfl⟩
    · cases nq with
      | deliverCipher =>
        rcases hsc : sS.sentCipher with _ | _
        · rcases hsm : sF.ot.senderMsgs with _ | _
          · exact step_outer_deliverCipher_noop_senderMask h0 (Or.inr hsm) ⟨hs, le_rfl⟩
          · exact absurd ⟨rfl, hsc, by simp [hsm]⟩ hact
        · exact step_outer_deliverCipher_noop_senderMask h0 (Or.inl (by simp [hsc])) ⟨hs, le_rfl⟩
      | corruptCipher c => exact step_outer_corruptCipher_noop h0 c ⟨hs, le_rfl⟩
      | abort => exact step_outer_abort_noop h1 ⟨hs, le_rfl⟩
    · rcases sq with ⟨i, x⟩ | bq
      · exact step_corruptRecv_sub_in len κ h0 h1 sid i x hs
      · cases bq with
        | query =>
          exact step_sub_query_of_coupled (Or.inl h0) sid
            (fun _ ht => (cr_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2⟩) ⟨hs, le_rfl⟩
        | abort => exact step_corruptRecv_sub_abort len κ h1 sid hs
        | deliver => exact step_corruptRecv_sub_deliver len κ h0 h1 sid hs

end Cslib.Crypto.Protocols.UC.StringOT
