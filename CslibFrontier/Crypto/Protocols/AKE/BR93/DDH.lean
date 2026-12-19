/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
import CslibFrontier.Crypto.Protocols.AKE.BR93.LenBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 3: Multi-session DDH simulator handler and PPT certificate

Internal module defining the DDH simulator context `DDHSimCtx`, state `DDHSimState`, handler
`ddhSimHandler`, canonical tested partner-pair check `targetPair` / `isTargetPair`, and uniform
strict PPT certificate `isPPTOn_ddhSimRun` used by `CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Context carrying the DDH instance words, signing keys, and guessed session indices for
`ddhSimHandler`. -/
structure DDHSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  n : ℕ
  /-- Group description. -/
  d : F.Desc
  /-- Encoded first DDH share `u`. -/
  uWord : List Bool
  /-- Encoded second DDH share `v`. -/
  vWord : List Bool
  /-- Encoded candidate shared element `w`. -/
  wWord : List Bool
  /-- Alice's verification key. -/
  pkA : List Bool
  /-- Alice's signing key. -/
  skA : List Bool
  /-- Bob's verification key. -/
  pkB : List Bool
  /-- Bob's signing key. -/
  skB : List Bool
  /-- Guessed initiator session index. -/
  iStar : ℕ
  /-- Guessed responder session index. -/
  jStar : ℕ

/-- Prefix-free encoding of `DDHSimCtx F`. -/
enc_structure encDDHSimCtx (F : PrimeOrderGroupFamily) : DDHSimCtx F where
  n : encUnary, d : F.encDesc, uWord : encBits, vWord : encBits, wWord : encBits,
  pkA : encBits, skA : encBits, pkB : encBits, skB : encBits,
  iStar : encNat, jStar : encNat

/-- Mutable simulator state for `ddhSimHandler`. -/
structure DDHSimState where
  /-- Underlying BR93 challenger state. -/
  st : BR93State := {}
  /-- Whether initiator session `iStar` embedded `wWord` as its session key. -/
  aliceUsedW : Bool := false
  /-- Whether responder session `jStar` embedded `wWord` as its session key. -/
  bobUsedW : Bool := false
  /-- Whether the adversary attempted to reveal a session holding `wWord`. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Prefix-free encoding of `DDHSimState`. -/
enc_structure encDDHSimState : DDHSimState where
  st : encBR93State, aliceUsedW : encBool, bobUsedW : encBool, aborted : encBool

/-- Canonical partner index pair `(i, j)` of the tested session, if `s.tested = true`. -/
@[expose] def targetPair (s : BR93State) : Option (ℕ × ℕ) :=
  if !s.tested then none
  else if s.testRole == .left then
    match s.alice[s.testIdx]? with
    | none => none
    | some a =>
      match s.bob.zipIdx.find? fun p =>
          p.1.share1 == a.share1 && p.1.share2 == a.share2 with
      | none => none
      | some p => some (s.testIdx, p.2)
  else
    match s.bob[s.testIdx]? with
    | none => none
    | some b =>
      match s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
      | none => none
      | some p => some (p.2, s.testIdx)

/-- Boolean check that `targetPair s = some (iStar, jStar)`, written directly for PPT
certification without option-of-pair framing. -/
@[expose] def isTargetPair (iStar jStar : ℕ) (s : BR93State) : Bool :=
  if !s.tested then false
  else if s.testRole == .left then
    if s.testIdx != iStar then false
    else
      match s.alice[s.testIdx]? with
      | none => false
      | some a =>
        match s.bob.zipIdx.find? fun p =>
            p.1.share1 == a.share1 && p.1.share2 == a.share2 with
        | none => false
        | some p => p.2 == jStar
  else
    if s.testIdx != jStar then false
    else
      match s.bob[s.testIdx]? with
      | none => false
      | some b =>
        match s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
        | none => false
        | some p => p.2 == iStar

/-- `isTargetPair` decides `targetPair s = some (iStar, jStar)`. -/
theorem isTargetPair_eq_decide (iStar jStar : ℕ) (s : BR93State) :
    isTargetPair iStar jStar s = decide (targetPair s = some (iStar, jStar)) := by
  unfold isTargetPair targetPair
  by_cases ht : (!s.tested) = true
  · simp [ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    cases hr : s.testRole
    · simp only [beq_self_eq_true, ↓reduceIte]
      cases hget : s.alice[s.testIdx]? with
      | none => by_cases hi : (s.testIdx != iStar) = true <;> simp [hi]
      | some a =>
        cases hfind : s.bob.zipIdx.find? fun p =>
            p.1.share1 == a.share1 && p.1.share2 == a.share2 with
        | none => by_cases hi : (s.testIdx != iStar) = true <;> simp [hfind, hi]
        | some p =>
          by_cases hi : s.testIdx = iStar <;> by_cases hj : p.2 = jStar <;> simp [hfind, hi, hj]
    · simp only [show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases hget : s.bob[s.testIdx]? with
      | none => by_cases hj : (s.testIdx != jStar) = true <;> simp [hj]
      | some b =>
        cases hfind : s.alice.zipIdx.find? fun p => p.1.share1 == b.share1 with
        | none => by_cases hj : (s.testIdx != jStar) = true <;> simp [hfind, hj]
        | some p =>
          by_cases hi : p.2 = iStar <;> by_cases hj : s.testIdx = jStar <;> simp [hfind, hi, hj]

/-- `isTargetPair` is polynomial-time computable in unary `(iStar, jStar)` and `encBR93State`. -/
theorem computableInPolyTime_isTargetPair :
    ComputableInPolyTime (fun p : ℕ × ℕ × BR93State => isTargetPair p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBR93State)) encBool := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 != p.2) (encProd encNat encUnary) encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp
      ((ComputableInPolyTime.fst encNat encUnary).beq
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [isTargetPair]

/-- Stateful BR93 challenger handler embedding a DDH triple `(u, v, w)` at initiator session
`ctx.iStar` and responder session `ctx.jStar`. -/
@[expose] noncomputable def ddhSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (req : BR93Op × List Bool) (ds : DDHSimState) :
    ProbComp (List Bool × DDHSimState) :=
  if ds.aborted then
    pure ([], ds)
  else if req.1 == .getParams then
    pure (encAKEPublic F.Desc F.encDesc ⟨ctx.d, ctx.pkA, ctx.pkB⟩, ds)
  else if req.1 == .sendInit then
    if ds.st.alice.length == ctx.iStar then
      let shareX := ctx.uWord
      let payload := encSignedDHAuthPayload (.init ctx.pkA ctx.pkB shareX)
      S.sign ctx.skA payload >>= fun sigA =>
        let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
        let slot : BR93Slot := ⟨[], msg1, [], shareX, [], .running, [], false⟩
        pure (msg1, { ds with st := { ds.st with alice := ds.st.alice ++ [slot] } })
    else
      F.sampleExp ctx.n ctx.d >>= fun a =>
        let shareX := F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))
        let payload := encSignedDHAuthPayload (.init ctx.pkA ctx.pkB shareX)
        S.sign ctx.skA payload >>= fun sigA =>
          let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
          let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
          pure (msg1, { ds with st := { ds.st with alice := ds.st.alice ++ [slot] } })
  else if req.1 == .sendRespond then
    let w := decSignedShareMsg.decode req.2
    if encSignedShareMsg w == req.2 &&
        S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
        (ds.st.alice.any fun a => a.share1 == w.share) then
      if ds.st.bob.length == ctx.jStar then
        let shareY := ctx.vWord
        let payload := encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share shareY)
        S.sign ctx.skB payload >>= fun sigB =>
          let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
          let usedW := w.share == ctx.uWord
          let key :=
            if usedW then ctx.wWord
            else
              match ds.st.alice.zipIdx.find? fun p =>
                  p.1.share1 == w.share && p.2 != ctx.iStar with
              | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.vWord)
              | none => []
          let slot : BR93Slot := ⟨[], req.2, msg2, w.share, shareY, .finished, key, false⟩
          pure (encRespondReply ⟨msg2, true⟩,
            { ds with
              st := { ds.st with bob := ds.st.bob ++ [slot] }
              bobUsedW := ds.bobUsedW || usedW })
      else
        F.sampleExp ctx.n ctx.d >>= fun b =>
          let shareY := F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))
          let payload := encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w.share shareY)
          S.sign ctx.skB payload >>= fun sigB =>
            let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
            let key := F.smul (ctx.d, b, w.share)
            let slot : BR93Slot :=
              ⟨encNat b, req.2, msg2, w.share, shareY, .finished, key, false⟩
            pure (encRespondReply ⟨msg2, true⟩,
              { ds with st := { ds.st with bob := ds.st.bob ++ [slot] } })
    else
      pure (encRespondReply ⟨[], false⟩, ds)
  else if req.1 == .sendFinish then
    let f := decBR93FinishReq.decode req.2
    match ds.st.alice[f.sessionIdx]? with
    | none => pure (encBool false, ds)
    | some slot =>
      if slot.phase == .running then
        let w1 := decSignedShareMsg.decode slot.msg1
        let w2 := decSignedShareMsg.decode f.message
        if encSignedShareMsg w2 == f.message &&
            S.verify ctx.pkB
              (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB w1.share w2.share)) w2.sig &&
            (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
          if f.sessionIdx == ctx.iStar then
            let usedW := w2.share == ctx.vWord
            let key :=
              if usedW then ctx.wWord
              else
                match ds.st.bob.zipIdx.find? fun p =>
                    p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != ctx.jStar with
                | some p => F.smul (ctx.d, ofBits p.1.ephState, ctx.uWord)
                | none => []
            pure (encBool true,
              { ds with
                st := ds.st.finishSlot f.sessionIdx slot f.message w2.share key
                aliceUsedW := ds.aliceUsedW || usedW })
          else
            let key := F.smul (ctx.d, ofBits slot.ephState, w2.share)
            pure (encBool true,
              { ds with st := ds.st.finishSlot f.sessionIdx slot f.message w2.share key })
        else
          pure (encBool false, ds)
      else
        pure (encBool false, ds)
  else if req.1 == .reveal then
    let r := decBR93SessionRef.decode req.2
    match ds.st.getSlot r.role r.sessionIdx with
    | none => pure ([], ds)
    | some slot =>
      if slot.phase == .finished && !ds.st.isTestedOrPartner r.role r.sessionIdx slot then
        if (r.role == .left && r.sessionIdx == ctx.iStar && ds.aliceUsedW) ||
            (r.role == .right && r.sessionIdx == ctx.jStar && ds.bobUsedW) then
          pure ([], { ds with aborted := true })
        else
          let p := ds.st.revealStep req.2
          pure (p.1, { ds with st := p.2 })
      else
        pure ([], ds)
  else if req.1 == .corrupt then
    let p := ds.st.corruptStep false [] [] req.2
    pure (p.1, { ds with st := p.2 })
  else
    match ds.st.testCheck req.2 with
    | none => pure ([], ds)
    | some (slot, st') =>
      pure (encSilentOption encBits (some slot.sessionKey), { ds with st := st' })

private theorem isPPTOn_ddhSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    IsPPTOn (encHandlerCall (encDDHSimCtx F) (encFinEnum BR93Op) encDDHSimState)
      (encProd encBits encDDHSimState) fun ⟨ctx, req, ds⟩ => ddhSimHandler F S ctx req ds := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := br93_step_ppt_facts F S
  have _ : ComputableInPolyTime (fun x : List BR93Slot => x.length) (encList encBR93Slot) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list encBR93Slot)
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 != p.2) (encProd encUnary encNat) encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).beq
        (ComputableInPolyTime.snd _ _))
  have _ := Decoder.nat.computableInPolyTime
  realize_ppt [ddhSimHandler]

private theorem ddh_find_smul_le {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (C : BR93LenCaps F S) {n exLen wLen : ℕ} {d : F.Desc} {l : List BR93Slot}
    (hl : ∀ x ∈ l, x.ephState.length ≤ C.expCap n d) (pred : BR93Slot × ℕ → Bool) {sw : List Bool}
    (hsw : sw.length ≤ C.shareCap n d exLen) :
    (match l.zipIdx.find? pred with
      | some p => F.smul (d, ofBits p.1.ephState, sw) | none => []).length ≤
        C.keyCap n d exLen wLen := by
  cases hf : l.zipIdx.find? pred with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨hlt, hg, _⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some hf
    exact (C.smul_le d _ _ ((C.ofBits_le n d _ (hl _ (hg ▸ List.getElem_mem hlt))).trans
      (Nat.le_add_left _ _)) (hsw.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _)

/-- Interpreting an oracle-PPT `BR93Adversary` under `ddhSimHandler` is uniform strict PPT. -/
theorem isPPTOn_ddhSimRun (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (adversary : BR93Adversary) (hadv : IsOraclePPT encBool adversary) :
    IsPPTOn (encDDHSimCtx F) (encProd encBool encDDHSimState) fun ctx =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary ctx.n [])).run {} := by
  obtain ⟨C⟩ := BR93LenCaps.nonempty F S
  let pkL (c : DDHSimCtx F) : ℕ := c.pkA.length + c.skA.length + c.pkB.length + c.skB.length
  let exL (c : DDHSimCtx F) : ℕ := c.uWord.length + c.vWord.length + c.wWord.length
  let gr (c : DDHSimCtx F) (w : List Bool) : ℕ := C.stepGrowth c.n c.d (pkL c) (exL c) 0 w.length
  have hle (f : DDHSimCtx F × List Bool → ℕ)
      (h : ∀ p, f p ≤ (encProd (encDDHSimCtx F) encBits p).length) :
      PolyBounded (fun p => (encProd (encDDHSimCtx F) encBits p).length) f :=
    ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
  refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth hadv
    (prepare := fun c => (c.n, [])) (by realize_ppt) (isPPTOn_ddhSimHandler F S)
    (initial := fun _ => {}) (by realize_ppt) (growth := gr)
    (fun c ds => BR93LenInv (C.expCap c.n c.d) (C.shareCap c.n c.d (exL c)) ds.st)
    (fun _ => br93LenInv_empty _ _)
    (C.polyBounded_stepGrowth (hle _ fun p => by enc_len [encDDHSimCtx_apply])
      (hle _ fun p => by enc_len [encDDHSimCtx_apply])
      (hle _ fun p => by enc_len [pkL, encDDHSimCtx_apply])
      (hle _ fun p => by enc_len [exL, encDDHSimCtx_apply])
      (hle (fun _ => 0) fun _ => Nat.zero_le _) (hle _ fun p => by enc_len))
    fun c ⟨op, req⟩ ds hinv res hres => ?_
  have hWrap {st' aU bU ab}
      (h : BR93LenInv (C.expCap c.n c.d) (C.shareCap c.n c.d (exL c)) st' ∧
        (encBR93State st').length ≤ (encBR93State ds.st).length + gr c req / 2) :
      BR93LenInv (C.expCap c.n c.d) (C.shareCap c.n c.d (exL c)) st' ∧
        (encDDHSimState ⟨st', aU, bU, ab⟩).length ≤ (encDDHSimState ds).length + gr c req :=
    ⟨h.1, by
      have hl := h.2
      enc_len [encDDHSimState_apply]⟩
  have ⟨hpkA, hskA, hpkB, hskB, huL, hvL, hwL⟩ : c.pkA.length ≤ pkL c ∧ c.skA.length ≤ pkL c ∧
      c.pkB.length ≤ pkL c ∧ c.skB.length ≤ pkL c ∧ c.uWord.length ≤ C.shareCap c.n c.d (exL c) ∧
      c.vWord.length ≤ C.shareCap c.n c.d (exL c) ∧
      c.wWord.length ≤ C.keyCap c.n c.d (exL c) req.length := by
    dsimp only [pkL, exL, BR93LenCaps.shareCap, BR93LenCaps.keyCap]
    omega
  by_cases hab : ds.aborted = true
  · supp_cases hres [ddhSimHandler, hab]
    exact ⟨hinv, Nat.le_add_right _ _⟩
  · simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte] at hres
    cases op <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hres
    · supp_cases hres
      exact ⟨hinv, Nat.le_add_right _ _⟩
    · split_ifs at hres
      · supp_cases hres with ⟨sigA, hsigA, rfl⟩
        exact hWrap (C.append_alice_step hinv (Nat.zero_le _) huL
          (C.sign_init_le hskA hpkA hpkB huL hsigA))
      · supp_cases hres with ⟨a, ha, sigA, hsigA, rfl⟩
        exact hWrap (C.sample_alice_step hinv ha
          (C.sign_init_le hskA hpkA hpkB (C.smul_gen_le ha) hsigA))
    · have hws := C.decWire_share_le_req req
      split_ifs at hres
      · supp_cases hres with ⟨sigB, hsigB, rfl⟩
        exact hWrap (C.append_bob_step hinv (Nat.zero_le _) hws hvL
          (C.sign_respond_le hskB hpkA hpkB hws hvL hsigB) hwL)
      · supp_cases hres with ⟨sigB, hsigB, rfl⟩
        exact hWrap (C.append_bob_step hinv (Nat.zero_le _) hws hvL
          (C.sign_respond_le hskB hpkA hpkB hws hvL hsigB)
          (ddh_find_smul_le C (fun x hx => (hinv.1 x hx).1) _ hvL))
      · supp_cases hres with ⟨b, hb, sigB, hsigB, rfl⟩
        exact hWrap (C.sample_bob_step hinv hb (C.hExp (c.n, c.d) b hb)
          (C.sign_respond_le hskB hpkA hpkB hws (C.smul_gen_le hb) hsigB))
      · supp_cases hres
        exact ⟨hinv, Nat.le_add_right _ _⟩
    · cases hget : ds.st.alice[(decBR93FinishReq.decode req).sessionIdx]? <;>
        simp only [hget] at hres
      · supp_cases hres
        exact ⟨hinv, Nat.le_add_right _ _⟩
      · split_ifs at hres <;> supp_cases hres <;> first
          | exact hWrap (C.finishSlot_step hinv hget (C.decFin_le req)
              (C.decWire_share_le_fin req) hwL)
          | exact hWrap (C.finishSlot_step hinv hget (C.decFin_le req) (C.decWire_share_le_fin req)
              (ddh_find_smul_le C hinv.2 _ huL))
          | exact hWrap (C.finishSlot_smul_step hinv hget)
          | exact ⟨hinv, Nat.le_add_right _ _⟩
    · cases hget : ds.st.getSlot (decBR93SessionRef.decode req).role
          (decBR93SessionRef.decode req).sessionIdx <;> simp only [hget] at hres
      · supp_cases hres
        exact ⟨hinv, Nat.le_add_right _ _⟩
      · split_ifs at hres <;> supp_cases hres <;> first
          | exact hWrap ⟨hinv, Nat.le_add_right _ _⟩
          | exact hWrap (C.revealStep_step hinv req)
    · supp_cases hres
      exact hWrap (C.corruptStep_step hinv req)
    · cases htc : ds.st.testCheck req <;> simp only [htc] at hres <;> supp_cases hres <;> first
        | exact ⟨hinv, Nat.le_add_right _ _⟩
        | exact hWrap (C.testCheck_step hinv req htc)

end Cslib.Crypto.Protocols.AKE
