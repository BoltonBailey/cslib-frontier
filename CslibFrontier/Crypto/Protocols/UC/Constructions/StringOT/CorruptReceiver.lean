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
any adaptive environment scheduling of `readCipher` and dynamic bit-OT deliveries in arbitrary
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

private abbrev bMat (b : Bool) (l M : ℕ) (seed : List Bool) :=
  branchMat b l M (block (ofList (l * M) seed))

private abbrev CipherSurjProp {l M : ℕ} (sS : StringOTSimState (2 * l + M)) (c : StringOTCipher)
    (msgs : OTMessages (List Bool)) (ext : Option (Bool × BitString (2 * l + M))) : Prop :=
  match ext with
  | none =>
    IsSurjOn (bMat false l M c.seed0) sS.rev0 ∧ IsSurjOn (bMat true l M c.seed1) sS.rev1
  | some (b0, r_ext) =>
    ¬ IsSurjOn (bMat b0 l M (c.seed b0)) (sS.rev b0) ∧
    IsSurjOn (bMat (!b0) l M (c.seed (!b0))) (sS.rev (!b0)) ∧
    r_ext ∈ fibSet (bMat b0 l M (c.seed b0)) (sS.rev b0) (sS.val b0)
      (ofList l (c.ct b0) + ofList l (msgs.select b0))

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
    CipherSurjProp sS c msgs sS.extracted

private noncomputable def fibLawCR (l M : ℕ) (b : Bool) (msgs : OTMessages (List Bool))
    (c : StringOTCipher) (sS : StringOTSimState (2 * l + M)) : PMF (BitString (2 * l + M)) :=
  let F := fibSet (bMat b l M (c.seed b)) (sS.rev b) (sS.val b)
    (ofList l (c.ct b) + ofList l (msgs.select b))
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

private abbrev InvCR (len : ℕ → ℕ) (κ : ℕ) :=
  InvCorruptRecv (len κ) (stringOTHashInput len κ)

private noncomputable abbrev kerCR (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  kernelCR C (len κ) (stringOTHashInput len κ)

private abbrev StepCR (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  KernelStepProp len κ C (kerCR len κ C)
    (fun sS' sF' => InvCR len κ sS' sF' ∧ budgetCR κ (sS', sF') ≤ budgetCR κ (sS, sF)) q sS sF

private def setBitCR {N : ℕ} (sS : StringOTSimState N) (b : Bool) (sid : ℕ) (hlt : sid < N)
    (bit : Bool) : StringOTSimState N :=
  let st1 := sS.recordRev b ⟨sid, hlt⟩ bit
  let prev' : OTState Bool :=
    { st1.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
  { st1 with sub := Function.update st1.sub sid prev' }

private theorem setBitCR_sub {N : ℕ} (sS : StringOTSimState N) (b : Bool)
    (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).sub = Function.update sS.sub sid
      { sS.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true } := by
  simp [setBitCR]

@[local simp] private theorem setBitCR_sentCipher {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).sentCipher = sS.sentCipher := by simp [setBitCR]

@[local simp] private theorem setBitCR_extracted {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).extracted = sS.extracted := by simp [setBitCR]

@[local simp] private theorem setBitCR_rev_self {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).rev b = insert ⟨sid, hlt⟩ (sS.rev b) := by cases b <;> rfl

@[local simp] private theorem setBitCR_val_self {N : ℕ} (sS : StringOTSimState N)
    (b : Bool) (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    (setBitCR sS b sid hlt bit).val b = Function.update (sS.val b) ⟨sid, hlt⟩ bit := by
  cases b <;> rfl

@[local simp] private theorem setBitCR_with_extracted {N : ℕ} (sS : StringOTSimState N) (b : Bool)
    (sid : ℕ) (hlt : sid < N) (bit : Bool) :
    { setBitCR sS b sid hlt bit with extracted := sS.extracted } = setBitCR sS b sid hlt bit := by
  cases b <;> cases sS <;> rfl

section Laws

variable {l M : ℕ} {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}

private theorem invCorruptRecv_disjoint (hI : InvCorruptRecv l M sS sF) :
    Disjoint sS.rev0 sS.rev1 :=
  Finset.disjoint_left.mpr fun i h0 h1 => by
    grind [((hI.rev_mem false i).mp h0).2, ((hI.rev_mem true i).mp h1).2]

private theorem cr_supp {C : Finset (Fin 2)} {t : StringOTState × (ℕ → OTState Bool)}
    (ht : t ∈ (kernelCR C l M (sS, sF)).support) :
    ∃ om, t = coupledRealState C sS sF om ∧ om.isSome = sF.ot.senderMsgs.isSome := by
  rcases hsm : sF.ot.senderMsgs with _ | _
  · exact ⟨none, (PMF.mem_support_pure_iff ..).mp
      (by simpa [kernelCR, senderMaskKernel, hsm] using ht), rfl⟩
  · supp_cases ht [kernelCR, senderMaskKernel, hsm] with ⟨p, _, hEq⟩
    exact ⟨some p, hEq.symm, rfl⟩

private theorem branchLawCR_other_setBitCR {msgs : OTMessages (List Bool)}
    (sS : StringOTSimState (2 * l + M)) (b : Bool) (sid : ℕ) (hlt : sid < 2 * l + M) (bit : Bool) :
    branchLawCR l M (!b) msgs (setBitCR sS b sid hlt bit) = branchLawCR l M (!b) msgs sS := by
  cases b <;> rfl

private theorem branchLawCR_none {b : Bool} {msgs : OTMessages (List Bool)}
    (hsc : sS.sentCipher = none) :
    branchLawCR l M b msgs sS =
      PMF.uniformOfFinset (affSet (sS.rev b) (sS.val b)) (affSet_nonempty _ _) := by
  simp [branchLawCR, hsc]

private theorem branchLawCR_eq_fibSet_of_surj {b : Bool} {msgs : OTMessages (List Bool)}
    {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (hnoExt : ∀ r_ext, sS.extracted ≠ some (b, r_ext))
    (hsurj : IsSurjOn (bMat b l M (c.seed b)) (sS.rev b)) :
    branchLawCR l M b msgs sS =
      PMF.uniformOfFinset
        (fibSet (bMat b l M (c.seed b)) (sS.rev b) (sS.val b)
          (ofList l (c.ct b) + ofList l (msgs.select b)))
        (fibSet_nonempty hsurj _ _) := by
  cases hext : sS.extracted with
  | none => simpa [branchLawCR, hsc, hext, fibLawCR] using dite_eq_left (fibSet_nonempty hsurj _ _)
  | some p =>
    simp [branchLawCR, hsc, hext, show b ≠ p.1 by grind, fibLawCR,
      dite_eq_left (fibSet_nonempty hsurj _ _)]

private theorem maskLawCR_bind_symm {msgs : OTMessages (List Bool)} (b : Bool) {β : Type}
    (g : BitString (2 * l + M) × BitString (2 * l + M) → PMF β) :
    (maskLawCR l M msgs sS).bind g =
      (branchLawCR l M b msgs sS).bind fun rb =>
        (branchLawCR l M (!b) msgs sS).bind fun ro => g (if b then (ro, rb) else (rb, ro)) := by
  cases b
  · simp [maskLawCR, stringot_simps]
  · simpa [maskLawCR, stringot_simps] using
      _root_.PMF.bind_comm (branchLawCR l M false msgs sS) (branchLawCR l M true msgs sS)
        (fun r0 r1 => g (r0, r1))

private theorem mem_support_branchLawCR_agree {b : Bool} (hI : InvCorruptRecv l M sS sF)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    {r : BitString (2 * l + M)} (hr : r ∈ (branchLawCR l M b msgs sS).support)
    {i : Fin (2 * l + M)} (hi : i ∈ sS.rev b) : r i = sS.val b i := by
  rcases hsc : sS.sentCipher with _ | c
  · rw [branchLawCR_none hsc, PMF.mem_support_uniformOfFinset_iff] at hr
    exact (Finset.mem_filter.mp hr).2 i hi
  · have hsurj := hI.cipher_surj c msgs hsc hsm
    by_cases he : ∃ r_ext, sS.extracted = some (b, r_ext)
    · obtain ⟨_, hext⟩ := he
      exact ((PMF.mem_support_pure_iff ..).mp (by simpa [branchLawCR, hsc, hext] using hr)) ▸
        (mem_fibSet.mp (hext ▸ hsurj).2.2).1 i hi
    · rw [branchLawCR_eq_fibSet_of_surj hsc (by simpa using he) (by
          rcases hext : sS.extracted with _ | ⟨b0, _⟩
          · cases b <;> [exact (hext ▸ hsurj).1; exact (hext ▸ hsurj).2]
          · obtain rfl : b = !b0 := by cases b <;> cases b0 <;> simp_all
            exact (hext ▸ hsurj).2.1), PMF.mem_support_uniformOfFinset_iff, mem_fibSet] at hr
      exact hr.1 i hi

private theorem invCorruptRecv_sub_preserve (hI : InvCorruptRecv l M sS sF) (sid : ℕ)
    (v : OTState Bool) (hdelV : v.delivered = (sS.sub sid).delivered)
    (hsmV : v.senderMsgs = (sS.sub sid).senderMsgs)
    (habNb : sid < 2 * l + M → ¬ (v.delivered = true ∧ v.aborted = true))
    (hrcMono : (sS.sub sid).receiverChoice.isSome = true →
      v.receiverChoice = (sS.sub sid).receiverChoice) :
    InvCorruptRecv l M { sS with sub := Function.update sS.sub sid v } sF :=
  have hdelEq := update_sub_field_eq OTState.delivered sS.sub sid v hdelV
  have hsmEq := update_sub_field_eq OTState.senderMsgs sS.sub sid v hsmV
  have hrcM (j : ℕ) (hj : (sS.sub j).receiverChoice.isSome = true) :
      (Function.update sS.sub sid v j).receiverChoice = (sS.sub j).receiverChoice := by
    grind [Function.update_self, Function.update_of_ne]
  { hI with
    sub_ge_sm_none := fun j hj => by simpa only [hsmEq, hdelEq] using hI.sub_ge_sm_none j hj
    sub_not_both := fun j => by
      grind [hI.sub_not_both j, Function.update_self, Function.update_of_ne]
    sub_del_imp := fun j hj => let ⟨h1', h2'⟩ := hI.sub_del_imp j ((hdelEq j.val).symm.trans hj)
      ⟨h1', by rwa [hrcM j.val h2']⟩
    rev_mem := fun b j => by
      simpa only [show ({ sS with sub := Function.update sS.sub sid v } :
          StringOTSimState (2 * l + M)).rev b = sS.rev b by cases b <;> rfl, hdelEq, hI.rev_mem]
        using ⟨fun ⟨hd, hc⟩ => ⟨hd, (hrcM j.val (by simp [hc])).trans hc⟩,
          fun ⟨hd, hc⟩ => ⟨hd, (hrcM j.val (hI.sub_del_imp j hd).2).symm.trans hc⟩⟩
    rev_val := fun b j hj => (hsmEq j.val).trans (hI.rev_val b j hj)
    sub_not_del_sm_none := fun j hj =>
      (hsmEq j.val).trans (hI.sub_not_del_sm_none j ((hdelEq j.val).symm.trans hj)) }

private theorem invCorruptRecv_recordRev (hI : InvCorruptRecv l M sS sF) (sid : ℕ)
    (hlt : sid < 2 * l + M) (hnd : (sS.sub sid).delivered = false)
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (bit : Bool) (ext' : Option (Bool × BitString (2 * l + M)))
    {sF' : FixedLenOTState} (hsm' : sF'.ot.senderMsgs = some msgs)
    (hnoC : sS.sentCipher = none → ext' = none ∧ sF'.ot.receiverChoice = none)
    (hextRc : ext' = none → sF'.ot.receiverChoice = none)
    (hsurj' : ∀ c, sS.sentCipher = some c →
      CipherSurjProp (sS.recordRev b ⟨sid, hlt⟩ bit) c msgs ext')
    (hml : sF'.msgLen = l := by exact hI.msgLen_eq)
    (habF : sF'.ot.aborted = false := by exact hI.idealAb_false) :
    InvCorruptRecv l M { setBitCR sS b sid hlt bit with extracted := ext' } sF' :=
  have hsmS : sF'.ot.senderMsgs.isSome = true := by simp [hsm']
  ⟨hml, habF, fun j hj => by simpa only [setBitCR_sub, Function.update_of_ne (by omega : j ≠ sid)]
      using hI.sub_ge_sm_none j hj,
    fun j => by by_cases hj : j.val = sid <;> simp_all [setBitCR_sub, hI.sub_not_both j],
    fun j hj => ⟨hsmS, by by_cases hjs : j.val = sid <;> simp_all [setBitCR_sub, hI.sub_del_imp j]⟩,
    fun b' j => by
      have hr := hI.rev_mem b' j
      cases b <;> cases b' <;> by_cases hj : j.val = sid <;>
        simp_all [setBitCR, StringOTSimState.recordRev, StringOTSimState.rev, Fin.ext_iff],
    fun b' j hj => by
      have hrv := hI.rev_val b' j
      have hi' : ⟨sid, hlt⟩ ∉ sS.rev b' := by simp [hI.rev_mem, hnd]
      cases b <;> cases b' <;> simp only [setBitCR, StringOTSimState.recordRev,
        StringOTSimState.rev, StringOTSimState.val, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_insert] at hrv hi' hj ⊢ <;>
        grind [Function.update_self, Function.update_of_ne, Fin.ext_iff],
    fun j hj => by by_cases hjs : j.val = sid <;> simp_all [setBitCR_sub, hI.sub_not_del_sm_none j],
    fun _ => hsmS, fun hc => hnoC (by simpa using hc), hextRc,
    fun c hc => hI.cipher_good c (by simpa using hc),
    fun c _ hc hm => Option.some.inj (hsm'.symm.trans hm) ▸ by
      cases ext' <;> exact hsurj' c (by simpa using hc)⟩

private theorem invCorruptRecv_recordRev_cipher (hI : InvCorruptRecv l M sS sF) (sid : ℕ)
    (hlt : sid < 2 * l + M) (hnd : (sS.sub sid).delivered = false)
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (bit : Bool) (ext' : Option (Bool × BitString (2 * l + M))) {sF' : FixedLenOTState}
    (hsm' : sF'.ot.senderMsgs = some msgs) (hextRc : ext' = none → sF'.ot.receiverChoice = none)
    (hsurj' : CipherSurjProp (sS.recordRev b ⟨sid, hlt⟩ bit) c msgs ext')
    (hml : sF'.msgLen = l := by exact hI.msgLen_eq)
    (habF : sF'.ot.aborted = false := by exact hI.idealAb_false) :
    InvCorruptRecv l M { setBitCR sS b sid hlt bit with extracted := ext' } sF' :=
  invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit ext' hsm' (by simp [hsc]) hextRc
    (fun _ hc' => Option.some.inj (hsc.symm.trans hc') ▸ hsurj') hml habF

private theorem invCorruptRecv_sentCipher {sF' : FixedLenOTState} (hI : InvCorruptRecv l M sS sF)
    {msgs : OTMessages (List Bool)} (c : StringOTCipher)
    (ext : Option (Bool × BitString (2 * l + M))) (hsm' : sF'.ot.senderMsgs = some msgs)
    (hextRc : ext = none → sF'.ot.receiverChoice = none)
    (hgood : GoodMatrices (block (ofList (l * M) c.seed0)) (block (ofList (l * M) c.seed1)))
    (hsurj : CipherSurjProp sS c msgs ext)
    (hml : sF'.msgLen = l := by exact hI.msgLen_eq)
    (hab : sF'.ot.aborted = false := by exact hI.idealAb_false) :
    InvCorruptRecv l M { sS with sentCipher := some c, extracted := ext } sF' :=
  { hI with
    msgLen_eq := hml, idealAb_false := hab
    sub_del_imp := fun i hi => ⟨by simp [hsm'], (hI.sub_del_imp i hi).2⟩
    cipher_imp := fun _ => by simp [hsm'], no_cipher_ext := by simp, ext_none_rc := hextRc
    cipher_good := fun _ hc' => Option.some.inj hc' ▸ hgood
    cipher_surj := fun _ _ hc' hm => Option.some.inj hc' ▸
      Option.some.inj (hsm'.symm.trans hm) ▸ by cases ext <;> exact hsurj }

end Laws

section Steps

variable {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
variable {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}

private theorem step_corruptRecv_party0 (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    (hI : InvCR len κ sS sF) : StepCR len κ C (.inl (0, x)) sS sF :=
  step_honestSender_party0 len κ h0 x hI.msgLen_eq
    (fun _ hsm => by
      have hsc : sS.sentCipher = none := by
        cases hc : sS.sentCipher <;>
          [rfl; exact absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm])]
      have hrev (b : Bool) : sS.rev b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        absurd (hI.sub_del_imp i ((hI.rev_mem b i).mp hi).1).1 (by simp [hsm])
      simp [maskLawCR, branchLawCR, hsc, hrev, uniformOfFinset_affSet_empty])
    ⟨hI, le_rfl⟩ fun _ hsm =>
      ⟨{ hI with
        sub_del_imp := fun i hi => ⟨rfl, (hI.sub_del_imp i hi).2⟩, cipher_imp := fun _ => rfl
        cipher_surj := fun _ _ hc _ => absurd (hI.cipher_imp (by simp [hc])) (by simp [hsm]) },
        le_rfl⟩

private theorem step_corruptRecv_sub_in (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (i : Fin 2) (x : OTInput Bool) (hI : InvCR len κ sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inl (i, x))))) sS sF :=
  match i with
  | ⟨0, _⟩ => step_sub_in_of_notMem sid h0 x ⟨hI, le_rfl⟩
  | ⟨1, _⟩ =>
    let sub' := Function.update sS.sub sid (fotBoolInput 1 x (sS.sub sid)).2
    have hreal om (hom : ∀ msgs, sF.ot.senderMsgs = some msgs →
        ∃ p, om = some p ∧ p ∈ (maskLawCR (len κ) (stringOTHashInput len κ) msgs sS).support) :
        realStep len κ C (.inr (.inr (.sub sid (.inl (1, x))))) (coupledRealState C sS sF om) =
          PMF.pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)),
            coupledRealState C { sS with sub := sub' } sF om) := by
      rw [realStep_sub, routedPure_inl, ite_eq_left h1]
      cases x with
      | send _ => simp [fotBoolInput, sub', Function.update_eq_self]
      | choose b =>
        by_cases hlt : sid < stringOTCount len κ <;> cases h : (sS.sub sid).receiverChoice <;>
          exact congrArg PMF.pure <| Prod.ext (by simp [fotBoolInput, coupledRealState, h1, hlt, h])
            <| Prod.ext rfl <| funext fun j => by
              by_cases hltj : j < stringOTCount len κ <;> rcases eq_or_ne j sid with rfl | hj <;>
                simp [coupledRealState, sub', fotBoolInput, Function.update_of_ne, *]
      | query =>
        suffices ((coupledRealState C sS sF om).2 sid).receiverOutput = (sS.sub sid).receiverOutput
            by simp [fotBoolInput, this, sub', Function.update_eq_self]
        if hda : sid < stringOTCount len κ ∧ (sS.sub sid).aborted = false ∧
            (sS.sub sid).delivered = true then
          obtain ⟨hlt, ha, hd⟩ := hda
          obtain ⟨msgs, hsm⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨sid, hlt⟩ hd).1
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.sub_del_imp ⟨sid, hlt⟩ hd).2
          obtain ⟨⟨_, _⟩, rfl, hp⟩ := hom msgs hsm
          have hmem := (hI.rev_mem b ⟨sid, hlt⟩).mpr ⟨hd, hb⟩
          supp_cases hp [maskLawCR] with ⟨_, _, _, _, rfl, rfl⟩
          cases b <;> simp [coupledRealState, h0, h1, hlt, OTState.receiverOutput, hd, ha, hb,
            hI.rev_val _ _ hmem, OTMessages.select,
            mem_support_branchLawCR_agree hI hsm (by assumption) hmem]
        else if hlt : sid < stringOTCount len κ then
          cases ha : (sS.sub sid).aborted <;> cases hd : (sS.sub sid).delivered <;>
            simp_all [coupledRealState, OTState.receiverOutput]
        else simp [coupledRealState, hlt]
    kernelStep_senderMask_pure (.inr (.inr (.inl (fotBoolInput 1 x (sS.sub sid)).1)))
      { sS with sub := sub' } sF (idealStep_sub_in_of_mem len κ sid h1 x sS sF)
      (fun h => hreal none fun _ hm => by simp [h] at hm)
      (fun _ p h hp => hreal (some p) fun _ hm => ⟨p, rfl, Option.some.inj (h.symm.trans hm) ▸ hp⟩)
      ⟨invCorruptRecv_sub_preserve hI sid _ (fotBoolInput_delivered 1 x _)
        (fotBoolInput_senderMsgs_of_one x _) (fun hlt => by
          simpa [fotBoolInput_delivered, fotBoolInput_aborted] using hI.sub_not_both ⟨sid, hlt⟩)
        (fotBoolInput_receiverChoice_mono x), le_rfl⟩

private theorem idealStep_cr_deliver_eq (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        (simDeliverSubCorruptRecv len κ sid hlt sS) sF).map
          fun ((r, sS'), sF') => (r, (sS', sF')) := by
  simp [idealStep_inr, stringOTSim, simDeliverSub, hnd, hna, hlt, h0, h1]

private theorem step_corruptRecv_deliver_law {γ : Type} (h0 : (0 : Fin 2) ∉ C)
    (h1 : (1 : Fin 2) ∈ C) (sid : ℕ) (hlt : sid < stringOTCount len κ) {sF' : FixedLenOTState}
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    (hsm' : sF'.ot.senderMsgs = some msgs) (law : PMF γ) (bitOf : γ → Bool)
    (extOf : γ → Option (Bool × BitString (stringOTCount len κ)))
    (hdis : branchLawCR (len κ) (stringOTHashInput len κ) b msgs sS =
      law.bind fun g => branchLawCR (len κ) (stringOTHashInput len κ) b msgs
        { setBitCR sS b sid hlt (bitOf g) with extracted := extOf g })
    (hagree : ∀ g ∈ law.support, ∀ rb ∈ (branchLawCR (len κ) (stringOTHashInput len κ) b msgs
      { setBitCR sS b sid hlt (bitOf g) with extracted := extOf g }).support,
      rb ⟨sid, hlt⟩ = bitOf g)
    (hlawO : ∀ g ∈ law.support,
      branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs
        { setBitCR sS b sid hlt (bitOf g) with extracted := extOf g } =
        branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs sS)
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      law.map fun g => (.inr (.inr (.inr .ack)),
        ({ setBitCR sS b sid hlt (bitOf g) with extracted := extOf g }, sF')))
    (hpres : ∀ g ∈ law.support,
      InvCR len κ { setBitCR sS b sid hlt (bitOf g) with extracted := extOf g } sF') :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  refine ⟨?_, fun _ _ _ hy => by
    supp_cases hy [hideal] with ⟨g, hg, _, hS, hF⟩
    exact ⟨hS ▸ hF ▸ hpres g hg, by simp [budgetCR, ← hS]⟩⟩
  simp only [kerCR, kernelCR, senderMaskKernel, hideal, hsm, PMF.bind_map, maskLawCR_bind_symm b,
    hdis, PMF.bind_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun g hg => by
    simp only [Function.comp_def, hsm', PMF.map, PMF.bind_bind, PMF.pure_bind,
      maskLawCR_bind_symm b, hlawO g hg]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun rb hrb =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
        realStep_coupled_sub_backdoor len κ C sid .deliver
          (v := { sS.sub sid with senderMsgs := some ⟨bitOf g, bitOf g⟩, delivered := true })
          (by simp [setBitCR]) (fun _ => ⟨by simp, hsm'.trans hsm.symm⟩) (fun hn => absurd h1 hn)
          (by cases b <;> simp [fotBoolBackdoor, coupledRealState, setBitCR, h0, h1, hlt, hrc, hna,
            hagree g hg rb hrb])

private theorem step_corruptRecv_deliver_bit (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ)
    (hna : (sS.sub sid).aborted = false) {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b)
    {msgs : OTMessages (List Bool)} (hsm : sF.ot.senderMsgs = some msgs)
    (F : Bool → Finset (BitString (stringOTCount len κ))) (hF : ∀ bit, (F bit).Nonempty)
    (hdis : branchLawCR (len κ) (stringOTHashInput len κ) b msgs sS =
      (PMF.uniformOfFintype Bool).bind fun bit => PMF.uniformOfFinset (F bit) (hF bit))
    (hlawB' : ∀ bit, branchLawCR (len κ) (stringOTHashInput len κ) b msgs
      (setBitCR sS b sid hlt bit) = PMF.uniformOfFinset (F bit) (hF bit))
    (hbit : ∀ bit r, r ∈ F bit → r ⟨sid, hlt⟩ = bit)
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (PMF.uniformOfFintype Bool).map fun bit =>
        (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt bit, sF)))
    (hpres : ∀ bit, InvCR len κ { setBitCR sS b sid hlt bit with extracted := sS.extracted } sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_corruptRecv_deliver_law h0 h1 sid hlt hna hrc hsm hsm (PMF.uniformOfFintype Bool)
    (fun bit => bit) (fun _ => sS.extracted)
    (hdis.trans <| Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => by
      simpa only [setBitCR_with_extracted] using (hlawB' bit).symm)
    (fun bit _ rb hrb => hbit bit rb <| (PMF.mem_support_uniformOfFinset_iff ..).mp <| by
      rwa [setBitCR_with_extracted, hlawB' bit] at hrb)
    (fun _ _ => (setBitCR_with_extracted sS b sid hlt _).symm ▸ branchLawCR_other_setBitCR ..)
    (by simpa only [setBitCR_with_extracted] using hideal) fun bit _ => hpres bit

private theorem step_corruptRecv_deliver_surj_bit (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ) (hI : InvCR len κ sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false) {b : Bool}
    (hrc : (sS.sub sid).receiverChoice = some b) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (hnoExt : ∀ r_ext, sS.extracted ≠ some (b, r_ext))
    (hsurjIns : IsSurjOn (bMat b (len κ) (stringOTHashInput len κ) (c.seed b))
      (insert ⟨sid, hlt⟩ (sS.rev b)))
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      (PMF.uniformOfFintype Bool).map fun bit =>
        (.inr (.inr (.inr .ack)), (setBitCR sS b sid hlt bit, sF)))
    (hsurj' : ∀ bit, CipherSurjProp (sS.recordRev b ⟨sid, hlt⟩ bit) c msgs sS.extracted) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  step_corruptRecv_deliver_bit h0 h1 sid hlt hna hrc hsm _ (fun _ => fibSet_nonempty hsurjIns _ _)
    ((branchLawCR_eq_fibSet_of_surj hsc hnoExt
      (isSurjOn_antitone (Finset.subset_insert _ _) hsurjIns)).trans <|
      uniform_fibSet_eq_bind_insert (by simp [hI.rev_mem, hnd]) hsurjIns (sS.val b) _)
    (fun bit => by
      rw [branchLawCR_eq_fibSet_of_surj (c := c) (by simp [hsc]) (fun r => by simpa using hnoExt r)
        (by simpa using hsurjIns)]
      simp only [setBitCR_rev_self, setBitCR_val_self])
    (fun _ _ hr => by simpa using (mem_fibSet.mp hr).1 ⟨sid, hlt⟩ (by simp)) hideal
    fun bit => invCorruptRecv_recordRev_cipher hI sid hlt hnd hna hrc hsc bit sS.extracted hsm
      hI.ext_none_rc (hsurj' bit)

private theorem step_corruptRecv_deliver_collapse (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ) (hI : InvCR len κ sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    {sF' : FixedLenOTState} (hsm' : sF'.ot.senderMsgs = some msgs)
    (law : PMF (BitString (stringOTCount len κ)))
    (hlawB : branchLawCR (len κ) (stringOTHashInput len κ) b msgs sS = law)
    (hlawO : ∀ rb ∈ law.support,
      branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs
        { setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) } =
        branchLawCR (len κ) (stringOTHashInput len κ) (!b) msgs sS)
    (hideal : idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      law.map fun rb => (.inr (.inr (.inr .ack)),
        ({ setBitCR sS b sid hlt (rb ⟨sid, hlt⟩) with extracted := some (b, rb) }, sF')))
    (hns : ¬ IsSurjOn (bMat b (len κ) (stringOTHashInput len κ) (c.seed b))
      (insert ⟨sid, hlt⟩ (sS.rev b)))
    (hso : IsSurjOn (bMat (!b) (len κ) (stringOTHashInput len κ) (c.seed (!b))) (sS.rev (!b)))
    (hmem : ∀ rb ∈ law.support,
      rb ∈ fibSet (bMat b (len κ) (stringOTHashInput len κ) (c.seed b)) (sS.rev b) (sS.val b)
        (ofList (len κ) (c.ct b) + ofList (len κ) (msgs.select b)))
    (hml : sF'.msgLen = len κ := by exact hI.msgLen_eq)
    (habF : sF'.ot.aborted = false := by exact hI.idealAb_false) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF :=
  have hidx : ⟨sid, hlt⟩ ∉ sS.rev b := by simp [hI.rev_mem, hnd]
  step_corruptRecv_deliver_law h0 h1 sid hlt hna hrc hsm hsm' law (fun rb => rb ⟨sid, hlt⟩)
    (fun rb => some (b, rb)) (hlawB.trans (by simp [branchLawCR, hsc]))
    (fun _ _ _ hrb' =>
      ((PMF.mem_support_pure_iff ..).mp (by simpa [branchLawCR, hsc] using hrb')) ▸ rfl)
    hlawO hideal fun rb hrb => invCorruptRecv_recordRev_cipher hI sid hlt hnd hna hrc hsc
      (rb ⟨sid, hlt⟩) (some (b, rb)) hsm' (by simp)
      (by simpa only [CipherSurjProp, StringOTSimState.recordRev_rev_self,
            StringOTSimState.recordRev_val_self, StringOTSimState.recordRev_rev_not] using
          ⟨hns, hso, fibSet_mem_insert_self hidx (hmem rb hrb)⟩) hml habF

private theorem step_corruptRecv_deliver_extracted (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ) (hI : InvCR len κ sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    {b0 : Bool} {r_ext : BitString (stringOTCount len κ)}
    (hext : sS.extracted = some (b0, r_ext)) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  obtain ⟨hns0, hs1, hmem0⟩ := by simpa only [hext] using hI.cipher_surj c msgs hsc hsm
  if hbb : b = b0 then
    subst hbb
    exact step_corruptRecv_deliver_collapse h0 h1 sid hlt hI hnd hna hrc hsm hsc hsm
      (PMF.pure r_ext) (by simp [branchLawCR, hsc, hext])
      (fun _ hrb => ((PMF.mem_support_pure_iff ..).mp hrb) ▸ hext.symm ▸
        (setBitCR_with_extracted sS b sid hlt _).symm ▸ branchLawCR_other_setBitCR ..)
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv,
        hrc, stringot_simps, OTState.status, hsm, hsc, hext, setBitCR])
      (fun h => hns0 (isSurjOn_antitone (Finset.subset_insert _ _) h)) hs1
      (fun _ hrb => (PMF.mem_support_pure_iff ..).mp hrb ▸ hmem0)
  else
    obtain rfl : b = !b0 := by cases b <;> cases b0 <;> simp_all
    have hsurjIns : IsSurjOn (bMat (!b0) (len κ) (stringOTHashInput len κ) (c.seed (!b0)))
        (insert ⟨sid, hlt⟩ (sS.rev (!b0))) := by
      have hd : Disjoint (sS.rev b0) (insert ⟨sid, hlt⟩ (sS.rev (!b0))) :=
        Finset.disjoint_insert_right.mpr ⟨by simp [hI.rev_mem, hnd], by
          cases b0 <;> [exact invCorruptRecv_disjoint hI; exact (invCorruptRecv_disjoint hI).symm]⟩
      cases b0 <;> [exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hd).resolve_left hns0;
        exact (goodMatrices_implies_surj (hI.cipher_good c hsc) hd.symm).resolve_right hns0]
    exact step_corruptRecv_deliver_surj_bit h0 h1 sid hlt hI hnd hna hrc hsm hsc
      (fun _ h => by cases b0 <;> simp [hext] at h) hsurjIns
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
        stringot_simps, OTState.status, hsm, hsc, hext, show (!b0) ≠ b0 by cases b0 <;> decide,
        PMF.map, setBitCR])
      fun bit => by
        cases b0 <;> simpa only [hext, CipherSurjProp, StringOTSimState.recordRev_rev_self,
          StringOTSimState.recordRev_rev_not, StringOTSimState.recordRev_val_not] using
          ⟨hns0, hsurjIns, hmem0⟩

private theorem step_corruptRecv_deliver_unextracted (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hlt : sid < stringOTCount len κ) (hI : InvCR len κ sS sF)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    {b : Bool} (hrc : (sS.sub sid).receiverChoice = some b) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) {c : StringOTCipher} (hsc : sS.sentCipher = some c)
    (hext : sS.extracted = none) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  have ⟨hs0, hs1⟩ : CipherSurjProp sS c msgs none := by
    simpa only [hext] using hI.cipher_surj c msgs hsc hsm
  have hsurjB : IsSurjOn (bMat b (len κ) (stringOTHashInput len κ) (c.seed b)) (sS.rev b) := by
    cases b <;> assumption
  by_cases hsurjIns : IsSurjOn (bMat b (len κ) (stringOTHashInput len κ) (c.seed b))
      (insert ⟨sid, hlt⟩ (sS.rev b))
  · exact step_corruptRecv_deliver_surj_bit h0 h1 sid hlt hI hnd hna hrc hsm hsc
      (fun _ => by simp [hext]) hsurjIns
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
        stringot_simps, OTState.status, hsm, hsc, hext, hsurjIns, PMF.map, setBitCR])
      fun _ => by
        rw [hext]
        cases b <;> [exact ⟨hsurjIns, hs1⟩; exact ⟨hs0, hsurjIns⟩]
  · have hFne := fibSet_nonempty hsurjB (sS.val b)
      (ofList (len κ) (c.ct b) + ofList (len κ) (msgs.select b))
    exact step_corruptRecv_deliver_collapse h0 h1 sid hlt hI hnd hna hrc hsm hsc
      (sF' := { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }) hsm
      (PMF.uniformOfFinset _ hFne)
      (branchLawCR_eq_fibSet_of_surj hsc (fun _ => by simp [hext]) hsurjB)
      (fun _ _ => by cases b <;> simp [branchLawCR, fibLawCR, hsc, hext, setBitCR,
        StringOTSimState.recordRev, StringOTSimState.rev, StringOTSimState.val])
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
        stringot_simps, OTState.status, hsm, hsc, hext, hsurjIns,
        runWith_extractIdealMsg len h1 b hsm (hI.ext_none_rc hext) hI.idealAb_false, hFne, PMF.map,
        setBitCR])
      hsurjIns (by cases b <;> assumption)
      fun _ hrb => (PMF.mem_support_uniformOfFinset_iff ..).mp hrb

private abbrev ReadCipherHK (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {β : Type}
    (k₁ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTState × (ℕ → OTState Bool)) → PMF β)
    (k₂ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF β) : Prop :=
  ∀ r s'', InvCR len κ s''.1 s''.2 →
    CloseTo ((kerCR len κ C s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budgetCR κ s'')

section ReadCipher

variable {β : Type}
  (k₁ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
    (StringOTState × (ℕ → OTState Bool)) → PMF β)
  (k₂ : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
    (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF β)

private theorem readCipher_hk_step (hk : ReadCipherHK len κ C k₁ k₂) (h1 : (1 : Fin 2) ∈ C)
    {msgs : OTMessages (List Bool)} {sF' : FixedLenOTState}
    (hsm : sF.ot.senderMsgs = some msgs) (hsm' : sF'.ot.senderMsgs = some msgs)
    (c : StringOTCipher) (ext : Option (Bool × BitString (stringOTCount len κ)))
    (hI' : InvCR len κ { sS with sentCipher := some c, extracted := ext } sF') :
    CloseTo
      ((maskLawCR (len κ) (stringOTHashInput len κ) msgs
          { sS with sentCipher := some c, extracted := ext }).bind fun p =>
        k₁ (.inr (.inl (.cipher (some c))),
          coupledRealState C { sS with sentCipher := some c } sF (some p)))
      (k₂ (.inr (.inl (.cipher (some c))),
        ({ sS with sentCipher := some c, extracted := ext }, sF'))) 0 := by
  have h := hk (.inr (.inl (.cipher (some c))))
    ({ sS with sentCipher := some c, extracted := ext }, sF') hI'
  simpa only [budgetCR, Option.isSome_some, ↓reduceIte, kerCR, kernelCR, senderMaskKernel, hsm',
    PMF.bind_map, Function.comp_def,
    show ∀ p, coupledRealState C { sS with sentCipher := some c, extracted := ext } sF' (some p) =
      coupledRealState C { sS with sentCipher := some c } sF (some p) from fun _ => by
      simp [coupledRealState, h1, hsm, hsm']] using h

private theorem step_corruptRecv_readCipher_extract (hk : ReadCipherHK len κ C k₁ k₂)
    (h1 : (1 : Fin 2) ∈ C)
    (hI : InvCR len κ sS sF) (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (seed0 seed1 : List Bool)
    (hgood : GoodMatrices (block (ofList (len κ * stringOTHashInput len κ) seed0))
      (block (ofList (len κ * stringOTHashInput len κ) seed1))) (b : Bool)
    (hnsb : ¬ IsSurjOn (bMat b (len κ) (stringOTHashInput len κ) (if b then seed1 else seed0))
      (sS.rev b))
    (hso : IsSurjOn (bMat (!b) (len κ) (stringOTHashInput len κ) (if b then seed0 else seed1))
      (sS.rev (!b))) :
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
  have hdis := uniform_mask_disintegrate (l := l) (M := M) (!b) (msgs.select (!b))
    (if b then seed0 else seed1) (k := sS.val (!b)) hso
    (fun ctO ro => k₁ (.inr (.inl (.cipher (some (mkC rb ctO)))), coupledRealState C
      { sS with sentCipher := some (mkC rb ctO) } sF
      (some (if b then (ro, rb) else (rb, ro)))))
  refine Eq.mpr (congrArg (fun μ => CloseTo μ _ 0) (Eq.trans ?_ hdis))
    (CloseTo.bind_right _ fun ctO _ => ?_)
  · cases b <;> rfl
  · let c := mkC rb ctO
    have hseedO : c.seed (!b) = if b then seed0 else seed1 := by cases b <;> rfl
    have hker := readCipher_hk_step k₁ k₂ hk h1 hsm (sF' := sF') hsm c (some (b, rb))
      (invCorruptRecv_sentCipher hI c (some (b, rb)) hsm (by simp) (by cases b <;> exact hgood) (by
        rw [CipherSurjProp, show c.seed b = if b then seed1 else seed0 by cases b <;> rfl, hseedO]
        refine ⟨hnsb, hso, mem_fibSet.mpr
          ⟨(Finset.mem_filter.mp ((PMF.mem_support_uniformOfFinset_iff ..).mp hrb)).2, ?_⟩⟩
        cases b <;> simp only [c, mkC, l, M, StringOTCipher.ct, OTMessages.select,
          Bool.false_eq_true, ↓reduceIte, maskMsg_ofFn, ofList_ofFn, add_comm (ofList (len κ) _),
          add_assoc, BitString.add_self, add_zero]))
    rw [maskLawCR_bind_symm b, show branchLawCR l M b msgs
        { sS with sentCipher := some c, extracted := some (b, rb) } = PMF.pure rb by
        simp [branchLawCR],
      branchLawCR_eq_fibSet_of_surj (c := c) rfl (fun _ h => by cases b <;> cases h)
        (hseedO.symm ▸ hso), PMF.pure_bind] at hker
    simpa only [hseedO, show c.ct (!b) = ctO by cases b <;> rfl, StringOTSimState.rev,
      StringOTSimState.val] using hker

private theorem step_corruptRecv_readCipher_good (hk : ReadCipherHK len κ C k₁ k₂)
    (h1 : (1 : Fin 2) ∈ C)
    (hI : InvCR len κ sS sF) (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (seed0 seed1 : List Bool)
    (hgood : GoodMatrices (block (ofList (len κ * stringOTHashInput len κ) seed0))
      (block (ofList (len κ * stringOTHashInput len κ) seed1))) :
    let l := len κ
    let M := stringOTHashInput len κ
    CloseTo
      ((maskLawCR l M msgs sS).bind fun p =>
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false l M msgs.m₀ seed0 (List.ofFn p.1)
            ct1 := maskMsg true l M msgs.m₁ seed1 (List.ofFn p.2) }
        k₁ (.inr (.inl (.cipher (some c))),
          coupledRealState C { sS with sentCipher := some c } sF (some p)))
      (((ProbOracleComp.runWith (stringOTIdealOracle len C)
        (simReadCipherCorruptRecv len κ seed0 seed1 sS) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF'))).bind k₂) 0 := by
  intro l M
  classical
  have hrcNone : sF.ot.receiverChoice = none := (hI.no_cipher_ext hsc).2
  if hboth : IsSurjOn (bMat false l M seed0) sS.rev0 ∧ IsSurjOn (bMat true l M seed1) sS.rev1 then
    obtain ⟨hs0, hs1⟩ := hboth
    dsimp only [bMat, l, M] at hs0 hs1
    simp only [simReadCipherCorruptRecv, hs0, hs1, and_self, ↓reduceIte, stringot_simps, l,
      maskLawCR_bind_symm false, branchLawCR_none (l := l) (M := M) hsc, StringOTSimState.rev_false,
      StringOTSimState.rev_true, StringOTSimState.val_false, StringOTSimState.val_true,
      Bool.not_false, Bool.false_eq_true]
    rw [uniform_mask_disintegrate_pair msgs.m₀ msgs.m₁ seed0 seed1 hs0 hs1
      (f := fun ct0 ct1 r0 r1 => let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        k₁ (.inr (.inl (.cipher (some c))),
          coupledRealState C { sS with sentCipher := some c } sF (some (r0, r1))))]
    exact CloseTo.bind_right _ fun ct0 _ => CloseTo.bind_right _ fun ct1 _ => by
      let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
      have hker := readCipher_hk_step k₁ k₂ hk h1 hsm hsm c none
        (invCorruptRecv_sentCipher hI c none hsm (fun _ => hrcNone) hgood ⟨hs0, hs1⟩)
      simp only [maskLawCR, PMF.bind_bind, PMF.bind_map, Function.comp_def] at hker
      rw [branchLawCR_eq_fibSet_of_surj (sS := { sS with sentCipher := some c, extracted := none })
          (c := c) rfl (by simp) hs0,
        branchLawCR_eq_fibSet_of_surj (sS := { sS with sentCipher := some c, extracted := none })
          (c := c) rfl (by simp) hs1] at hker
      exact hker
  else
    obtain ⟨b, hnsb, hso⟩ : ∃ b : Bool,
        ¬ IsSurjOn (bMat b l M (if b then seed1 else seed0)) (sS.rev b) ∧
        IsSurjOn (bMat (!b) l M (if b then seed0 else seed1)) (sS.rev (!b)) :=
      if hs0 : IsSurjOn (bMat false l M seed0) sS.rev0 then ⟨true, fun h => hboth ⟨hs0, h⟩, hs0⟩
      else ⟨false, hs0,
        (goodMatrices_implies_surj hgood (invCorruptRecv_disjoint hI)).resolve_left hs0⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        StringOTSimState.rev, bMat, l, M] at hnsb hso <;>
      simpa [simReadCipherCorruptRecv, hnsb, hso,
        runWith_extractIdealMsg len h1 _ hsm hrcNone hI.idealAb_false, stringot_simps,
        OTMessages.select] using
        step_corruptRecv_readCipher_extract k₁ k₂ hk h1 hI hsc hsm seed0 seed1 hgood _ hnsb hso

private theorem step_corruptRecv_readCipher_active (hk : ReadCipherHK len κ C k₁ k₂)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (hI : InvCR len κ sS sF) (hsc : sS.sentCipher = none) {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) :
    CloseTo
      ((kerCR len κ C (sS, sF)).bind fun t =>
        (realStep len κ C (.inr (.inr (.outer .readCipher))) t).bind k₁)
      ((idealStep len κ C (.inr (.inr (.outer .readCipher))) (sS, sF)).bind k₂)
      (budgetCR κ (sS, sF)) := by
  classical
  let seedLaw := (uniformList (len κ * stringOTHashInput len κ)).bind fun s0 =>
    (uniformList (len κ * stringOTHashInput len κ)).map fun s1 => (s0, s1)
  let Good : Set (List Bool × List Bool) :=
    {p | GoodMatrices (block (ofList (len κ * stringOTHashInput len κ) p.1))
      (block (ofList (len κ * stringOTHashInput len κ) p.2))}
  have hpair (f : List Bool → List Bool → PMF β) :
      ((uniformList (len κ * stringOTHashInput len κ)).bind fun s0 =>
        (uniformList (len κ * stringOTHashInput len κ)).bind fun s1 => f s0 s1) =
        seedLaw.bind fun sp => f sp.1 sp.2 := by simp [seedLaw, stringot_simps]
  rw [← PMF.bind_bind]
  simp only [kerCR, kernelCR, senderMaskKernel, hsm,
    bind_realStep_outer_readCipher_active len κ h0 hsc hsm, idealStep_inr, stringOTSim,
    simReadCipher, h0, decide_false, hsc, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, stringot_simps, OTState.status, Option.isSome_some, Bool.not_true, h1,
    not_true_eq_false, hpair]
  exact (CloseTo.bind_right_tsum (err := Goodᶜ.indicator 1) seedLaw fun sp _ =>
    if hsp : sp ∈ Good then by
      simpa only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsp), PMF.bind_map,
        Function.comp_def] using
        step_corruptRecv_readCipher_good k₁ k₂ hk h1 hI hsc hsm sp.1 sp.2 hsp
    else fun e => (PMF.toOuterMeasure_le_one _ e).trans <| by
      simp [Set.indicator_of_mem (show sp ∈ Goodᶜ from hsp)]).mono <|
    (PMF.toOuterMeasure_eq_tsum_mul_indicator seedLaw Goodᶜ).ge.trans <| by
      simpa only [seedLaw, Good, stringOTHashInput, Set.compl_ofPred, budgetCR, hsc,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using prob_not_goodMatrices_le (len κ) κ

end ReadCipher

private theorem step_corruptRecv_sub_deliver (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sid : ℕ) (hI : InvCR len κ sS sF) :
    StepCR len κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hcond : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true ∨
      ¬ sid < stringOTCount len κ
  · exact step_sub_deliver_noop_of_da_or_ge (Or.inl h0) sid
      (fun _ ht => (cr_supp ht).imp fun _ h => h.1)
      (hcond.imp _root_.id fun hlt =>
        ⟨hlt, Or.inl (hI.sub_ge_sm_none sid (Nat.le_of_not_lt hlt)).1⟩) ⟨hI, le_rfl⟩
  have ⟨hlt, hnd, hna⟩ : sid < stringOTCount len κ ∧
      (sS.sub sid).delivered = false ∧ (sS.sub sid).aborted = false := by grind
  rcases hrc : (sS.sub sid).receiverChoice with _ | b
  · exact kernelStep_senderMask_pure_all _ sS sF
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
        stringot_simps])
      (fun _ => realStep_sub_deliver_noop len κ C sid
        (Or.inr (Or.inr (by simp [coupledRealState, h1, hlt, hrc])))) ⟨hI, le_rfl⟩
  rcases hsm : sF.ot.senderMsgs with _ | msgs
  · exact kernelStep_senderMask_pure _ sS sF
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
        stringot_simps, OTState.status, hsm])
      (fun _ => realStep_sub_deliver_noop len κ C sid
        (Or.inr (Or.inl (by simp [coupledRealState, h0, hlt]))))
      (fun _ _ h _ => by simp [hsm] at h) ⟨hI, le_rfl⟩
  rcases hsc : sS.sentCipher with _ | _
  · exact step_corruptRecv_deliver_bit h0 h1 sid hlt hna hrc hsm _ (fun _ => affSet_nonempty _ _)
      ((branchLawCR_none hsc).trans <|
        uniform_affSet_eq_bind_insert (idx := ⟨sid, hlt⟩) (by simp [hI.rev_mem, hnd]) _)
      (fun _ => by simp [branchLawCR, hsc])
      (fun _ _ hr => by simpa [affSet] using (Finset.mem_filter.mp hr).2 ⟨sid, hlt⟩ (by simp))
      (by simp [idealStep_cr_deliver_eq h0 h1 sid hlt hnd hna, simDeliverSubCorruptRecv, hrc,
            stringot_simps, OTState.status, hsm, hsc, PMF.map, setBitCR])
      fun bit => let hnoC := hI.no_cipher_ext hsc
        (hnoC.1).symm ▸ invCorruptRecv_recordRev hI sid hlt hnd hna hrc bit none hsm
          (fun _ => ⟨rfl, hnoC.2⟩) (fun _ => hnoC.2) (by simp [hsc])
  · rcases hext : sS.extracted with _ | _
    · exact step_corruptRecv_deliver_unextracted h0 h1 sid hlt hI hnd hna hrc hsm hsc hext
    · exact step_corruptRecv_deliver_extracted h0 h1 sid hlt hI hnd hna hrc hsm hsc hext

private theorem step_corruptRecv_sub_abort (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    (hs : InvCR len κ sS sF) : StepCR len κ C (.inr (.inr (.sub sid (.inr .abort)))) sS sF :=
  match hdel : (sS.sub sid).delivered with
  | true => kernelStep_senderMask_pure_all _ sS sF (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun _ => realStep_sub_abort_noop len κ C sid (by simp [hdel])) ⟨hs, le_rfl⟩
  | false =>
    let v : OTState Bool := { sS.sub sid with aborted := true }
    kernelStep_senderMask_pure_all _ { sS with sub := Function.update sS.sub sid v } sF
      (by simp [idealStep_inr, stringOTSim, h1, hdel, stringot_simps, v])
      (fun _ => realStep_coupled_sub_backdoor len κ C sid .abort rfl (fun _ => ⟨rfl, rfl⟩)
        (fun hn => absurd h1 hn) (by by_cases hlt : sid < stringOTCount len κ <;>
          simp [fotBoolBackdoor, coupledRealState, hlt, hdel, v]))
      ⟨invCorruptRecv_sub_preserve hs sid v rfl rfl (fun _ => by simp [v, hdel]) (fun _ => rfl),
        le_rfl⟩

end Steps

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
      ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1)) :=
  closeTo_exec_stringOT_of_kernel len κ C (fun s => InvCR len κ s.1 s.2) (kerCR len κ C)
    (budgetCR κ) ((2 : ℝ≥0∞)⁻¹ ^ (κ + 1))
    (by simp [kerCR, kernelCR, senderMaskKernel, coupledRealState_init])
    ⟨⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp, fun _ h => by simp at h,
      fun b _ => by cases b <;> simp [StringOTSimState.rev],
      fun b _ h => by cases b <;> simp [StringOTSimState.rev] at h,
      fun _ _ => rfl, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ h => by simp at h, fun _ _ h _ => by simp at h⟩, by simp [budgetCR]⟩
    (fun q sS sF k₁ k₂ hs hk => by
      if hact : q = .inr (.inr (.outer .readCipher)) ∧ sS.sentCipher = none ∧
          sF.ot.senderMsgs.isSome = true then
        obtain ⟨rfl, hsc, hsmS⟩ := hact
        obtain ⟨_, hsm⟩ := Option.isSome_iff_exists.mp hsmS
        exact step_corruptRecv_readCipher_active k₁ k₂ (fun r s'' => hk r s''.1 s''.2) h0 h1 hs hsc
          hsm
      else exact closeTo_step_of_kernelStep (q := q) (Inv := InvCR len κ) (match q with
        | .inl (⟨0, _⟩, x) => step_corruptRecv_party0 h0 x hs
        | .inl (⟨1, _⟩, x) => step_inl_of_mem h1 x ⟨hs, le_rfl⟩
        | .inr (.inl (i, x)) => step_inr_inl i x ⟨hs, le_rfl⟩
        | .inr (.inr (.outer .readCipher)) => step_outer_readCipher_noop_senderMask h0 (by
            cases hsc : sS.sentCipher <;> cases hsm : sF.ot.senderMsgs <;> simp_all) ⟨hs, le_rfl⟩
        | .inr (.inr (.outer .deliverCipher)) =>
            step_outer_deliverCipher_noop_of_mem (Or.inr h1) ⟨hs, le_rfl⟩
        | .inr (.inr (.outer (.corruptCipher c))) =>
            step_outer_corruptCipher_noop h0 c ⟨hs, le_rfl⟩
        | .inr (.inr (.outer .abort)) => step_outer_abort_noop h1 ⟨hs, le_rfl⟩
        | .inr (.inr (.sub sid (.inl (i, x)))) => step_corruptRecv_sub_in h0 h1 sid i x hs
        | .inr (.inr (.sub sid (.inr .query))) => step_sub_query_of_coupled (Or.inl h0) sid
            (fun _ ht => (cr_supp ht).imp fun _ h => ⟨h.1, fun _ => h.2⟩) ⟨hs, le_rfl⟩
        | .inr (.inr (.sub sid (.inr .deliver))) => step_corruptRecv_sub_deliver h0 h1 sid hs
        | .inr (.inr (.sub sid (.inr .abort))) => step_corruptRecv_sub_abort h1 sid hs) hk) Z z

end Cslib.Crypto.Protocols.UC.StringOT
