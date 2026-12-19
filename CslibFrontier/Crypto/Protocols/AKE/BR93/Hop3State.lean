/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.DDH
public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 3 state invariants and monotonicity

Internal state-monotonicity and reachability-invariant lemmas supporting the DDH hybrid step in
`CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3Couple` and `CslibFrontier.Crypto.Protocols.AKE.BR93`.
Both `simPreChallenger` and `ddhSimHandler` are factored through the shared seven-case transition
relation `BR93StateStep`, so structural monotonicity and reachability invariants are proved once.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Stability of `isTargetPair` under monotone transitions -/

/-- Shared stability lemma for `isTargetPair`: once `s.tested = true` and the tested slot exists,
is finished, and has a matching share in the peer table, any state transition preserving `tested`,
`testRole`, `testIdx`, `share1`, and finished `share2` preserves `isTargetPair iStar jStar`. -/
theorem isTargetPair_eq_of_mono (iStar jStar : ℕ) (s s' : BR93State) (ht : s.tested = true)
    (hmonoT : s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx)
    (hA : ∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
      s'.alice[k].share1 = s.alice[k].share1 ∧
      (s.alice[k].phase = .finished →
        s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished))
    (hB : ∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
      s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2)
    (hTestEx : ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished)
    (hBobAuth : ∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true)
    (hAliAuth : ∀ a ∈ s.alice, a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true) :
    isTargetPair iStar jStar s' = isTargetPair iStar jStar s := by
  obtain ⟨tsl, htget, htfin⟩ := hTestEx
  unfold isTargetPair
  rw [ht, hmonoT.1, hmonoT.2.1, hmonoT.2.2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hr : s.testRole with
  | left =>
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hi : (s.testIdx != iStar) = true
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at htget
      have hlt : s.testIdx < s.alice.length := (List.getElem?_eq_some_iff.mp htget).1
      have hslEq : s.alice[s.testIdx] = tsl :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans htget)
      obtain ⟨hlt', hs1, hs2⟩ := hA s.testIdx hlt
      obtain ⟨hs2', _⟩ := hs2 (by rwa [hslEq])
      rw [htget, List.getElem?_eq_getElem hlt']
      dsimp only
      rw [hs1, hs2', hslEq]
      obtain ⟨b, j, hf, _, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s.bob _
        (hAliAuth tsl (List.mem_of_getElem? htget) htfin)
      have hEq := Cslib.List.find?_zipIdx_map_snd_eq_of_prefix_agree
        (fun b : BR93Slot => b.share1 == tsl.share1 && b.share2 == tsl.share2)
        (fun k hk => by
          obtain ⟨hk', h1, h2⟩ := hB k hk
          exact ⟨hk', by rw [h1, h2]⟩) hf
      rw [hf]
      cases hf' : s'.bob.zipIdx.find? (fun p =>
          p.1.share1 == tsl.share1 && p.1.share2 == tsl.share2) with
      | none => simp [hf'] at hEq
      | some p' =>
        simp only [hf', Option.map_some, Option.some.injEq] at hEq
        simp [hEq]
  | right =>
    simp only [show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : (s.testIdx != jStar) = true
    · simp [hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [BR93State.getSlot, BR93State.slots, hr,
        show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htget
      have hlt : s.testIdx < s.bob.length := (List.getElem?_eq_some_iff.mp htget).1
      have hslEq : s.bob[s.testIdx] = tsl :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans htget)
      obtain ⟨hlt', hs1, _⟩ := hB s.testIdx hlt
      rw [htget, List.getElem?_eq_getElem hlt']
      dsimp only
      rw [hs1, hslEq]
      obtain ⟨a, i, hf, _, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s.alice _
        (hBobAuth tsl (List.mem_of_getElem? htget))
      have hEq := Cslib.List.find?_zipIdx_map_snd_eq_of_prefix_agree
        (fun a : BR93Slot => a.share1 == tsl.share1)
        (fun k hk => by
          obtain ⟨hk', h1, _⟩ := hA k hk
          exact ⟨hk', by rw [h1]⟩) hf
      rw [hf]
      cases hf' : s'.alice.zipIdx.find? (fun p => p.1.share1 == tsl.share1) with
      | none => simp [hf'] at hEq
      | some p' =>
        simp only [hf', Option.map_some, Option.some.injEq] at hEq
        simp [hEq]

/-! ### Presampled BR93 challenger and shared transition relation -/

/-- BR93 challenger variant that draws Alice's `iStar`-th exponent from `dA`, Bob's `jStar`-th
exponent from `dB`, and (when `ideal = true`) the `Test` challenge key from `dC`. -/
@[expose] noncomputable def simPreChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .sendInit =>
      let dExp : PMF ℕ :=
        if s.alice.length == iStar then dA.map ZMod.val else ProbComp.eval (F.sampleExp n d)
      dExp.bind fun a =>
        let shareX := F.smul (d, a, F.encode d (F.generator d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (ProbComp.eval (S.sign skA payload)).map fun sigA =>
          let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
          let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
          (msg1, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      let w := decSignedShareMsg.decode req
      if encSignedShareMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if !(s.alice.any fun a => a.share1 == w.share) then
          PMF.pure (encRespondReply ⟨[], false⟩, s)
        else
          let dExp : PMF ℕ :=
            if s.bob.length == jStar then dB.map ZMod.val else ProbComp.eval (F.sampleExp n d)
          dExp.bind fun b =>
            let shareY := F.smul (d, b, F.encode d (F.generator d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
              let key := F.smul (d, b, w.share)
              let slot : BR93Slot := ⟨[], req, msg2, w.share, shareY, .finished, key, false⟩
              (encRespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] })
      else
        PMF.pure (encRespondReply ⟨[], false⟩, s)
    | _ =>
      simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then some (dC.map fun γ => F.encode d (γ • F.generator d)) else none)
        (op, req) s

/-- Elementary state transitions of the no-forgery BR93 challengers (`simPreChallenger` and
`ddhSimHandler`). Optional target shares `uOpt`/`vOpt` record the embedded shares at `iStar` and
`jStar` when presampled. -/
inductive BR93StateStep (uOpt vOpt : Option (List Bool)) (iStar jStar : ℕ) :
    BR93Op → BR93State → BR93State → Prop
  /-- Query leaving the challenger state unchanged. -/
  | noop (op : BR93Op) (s : BR93State) : BR93StateStep uOpt vOpt iStar jStar op s s
  /-- Appending a fresh running initiator slot to `s.alice`. -/
  | appendAlice (s : BR93State) (slot : BR93Slot)
      (hMsg : (decSignedShareMsg.decode slot.msg1).share = slot.share1)
      (hRun : slot.phase = .running) (hRev : slot.revealed = false)
      (hTarget : s.alice.length = iStar → ∀ u, uOpt = some u → slot.share1 = u) :
      BR93StateStep uOpt vOpt iStar jStar .sendInit s { s with alice := s.alice ++ [slot] }
  /-- Appending an authenticated finished responder slot to `s.bob`. -/
  | appendBob (s : BR93State) (slot : BR93Slot)
      (hAuth : (s.alice.any fun a => a.share1 == slot.share1) = true)
      (hFin : slot.phase = .finished) (hRev : slot.revealed = false)
      (hTarget : s.bob.length = jStar → ∀ v, vOpt = some v → slot.share2 = v) :
      BR93StateStep uOpt vOpt iStar jStar .sendRespond s { s with bob := s.bob ++ [slot] }
  /-- Finishing an initiator slot with an authenticated responder share. -/
  | finishAlice (s : BR93State) (idx : ℕ) (slot : BR93Slot) (msg2 share2 key : List Bool)
      (hget : s.alice[idx]? = some slot) (hRun : slot.phase = .running)
      (hAuth : (s.bob.any fun b =>
        b.share1 == (decSignedShareMsg.decode slot.msg1).share && b.share2 == share2) = true) :
      BR93StateStep uOpt vOpt iStar jStar .sendFinish s (s.finishSlot idx slot msg2 share2 key)
  /-- Revealing a finished non-tested, non-partner slot. -/
  | reveal (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot)
      (hget : s.getSlot role idx = some slot) (hFin : slot.phase = .finished)
      (hNotTP : s.isTestedOrPartner role idx slot = false) :
      BR93StateStep uOpt vOpt iStar jStar .reveal s
        (s.setSlot role idx { slot with revealed := true })
  /-- Corrupting a party before `Test`. -/
  | corrupt (s : BR93State) (role : Role) (hNotTested : s.tested = false) :
      BR93StateStep uOpt vOpt iStar jStar .corrupt s
        (if role == .left then { s with corruptedAlice := true }
          else { s with corruptedBob := true })
  /-- Testing a finished, unrevealed session with no revealed partner before prior `Test`. -/
  | test (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot)
      (hNotTested : s.tested = false) (hget : s.getSlot role idx = some slot)
      (hFin : slot.phase = .finished) (hNotRev : slot.revealed = false)
      (hNotPart : s.hasPartnerRevealed role slot = false) :
      BR93StateStep uOpt vOpt iStar jStar .test s
        { s with tested := true, testRole := role, testIdx := idx }

private theorem corruptStep_step {uOpt vOpt : Option (List Bool)} {iStar jStar : ℕ}
    (s : BR93State) (req : List Bool) :
    BR93StateStep uOpt vOpt iStar jStar .corrupt s (s.corruptStep false [] [] req).2 := by
  simp only [BR93State.corruptStep]
  cases ht : s.tested with
  | true =>
    simp only [↓reduceIte]
    exact .noop _ _
  | false =>
    have hc := BR93StateStep.corrupt (uOpt := uOpt) (vOpt := vOpt) (iStar := iStar)
      (jStar := jStar) s (decRole.decode req) ht
    cases hr : decRole.decode req <;> simpa [ht, hr] using hc

/-- Every supported step of `simPreChallenger` satisfies `BR93StateStep`. -/
theorem simPreChallenger_step (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) (uOpt vOpt : Option (List Bool))
    (hA : ∀ u, uOpt = some u → ∀ a ∈ (dA.map ZMod.val).support,
      F.smul (d, a, F.encode d (F.generator d)) = u)
    (hB : ∀ v, vOpt = some v → ∀ b ∈ (dB.map ZMod.val).support,
      F.smul (d, b, F.encode d (F.generator d)) = v)
    (q : BR93Op × List Bool) (s : BR93State) (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support) :
    BR93StateStep uOpt vOpt iStar jStar q.1 s s' := by
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    supp_cases hm [simPreChallenger, simBR93Challenger]
    exact .noop _ _
  | sendInit =>
    supp_cases hm [simPreChallenger] with ⟨x, hx, sigA, _, rfl, rfl⟩
    refine .appendAlice s _ (congrArg SignedShareMsg.share (decSignedShareMsg.decode_enc _)) rfl rfl
      fun hi u hu => hA u hu x ?_
    simpa [hi] using hx
  | sendRespond =>
    simp only [simPreChallenger] at hm
    let w := decSignedShareMsg.decode req
    by_cases h1 : (encSignedShareMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
    · rw [ite_eq_left h1] at hm
      by_cases h2 : (!(s.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left h2] at hm
        supp_cases hm
        exact .noop _ _
      · rw [ite_eq_right h2] at hm
        supp_cases hm with ⟨b, hb, sigB, _, rfl, rfl⟩
        refine .appendBob s _ (by grind) rfl rfl fun hj v hv => hB v hv b ?_
        simpa [hj] using hb
    · rw [ite_eq_right h1] at hm
      supp_cases hm
      exact .noop _ _
  | sendFinish =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      simp only [hget] at hm
      supp_cases hm
      exact .noop _ _
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm with hrun hver hnof <;> supp_cases hm <;> first
        | exact .finishAlice s _ slot _ _ _ hget (beq_iff_eq.mp hrun) (by grind)
        | exact .noop _ _
  | reveal =>
    simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' : s' = (s.revealStep req).2 := congrArg Prod.snd hm
    rw [hs']
    rcases s.revealStep_eq_or_set req with heq | ⟨slot, hget, hfin, hntp, heq⟩ <;> rw [heq]
    · exact .noop _ _
    · exact .reveal s _ _ slot hget hfin hntp
  | corrupt =>
    simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff] at hm
    have hs' : s' = (s.corruptStep false [] [] req).2 := congrArg Prod.snd hm
    rw [hs']
    exact corruptStep_step s req
  | test =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    cases htc : s.testCheck req with
    | none =>
      simp only [htc] at hm
      supp_cases hm
      exact .noop _ _
    | some p =>
      rcases p with ⟨slot, s''⟩
      simp only [htc] at hm
      have hs' : s' = s'' := by
        cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;> supp_cases hm <;> rfl
      subst hs'
      obtain ⟨htf, _, _, hget, hfin, hnr, hnp, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
      exact .test s _ _ slot htf hget hfin hnr hnp

/-- Every supported step of `ddhSimHandler` satisfies `BR93StateStep` on `.st` and preserves
`aborted = true`. -/
private theorem ddhSimHandler_step (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (q : BR93Op × List Bool) (ds : DDHSimState) (a : List Bool)
    (ds' : DDHSimState) (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support) :
    (ds.aborted = true → ds'.aborted = true) ∧
      BR93StateStep (some ctx.uWord) (some ctx.vWord) ctx.iStar ctx.jStar q.1 ds.st ds'.st := by
  by_cases hab : ds.aborted = true
  · supp_cases hm [ddhSimHandler, hab]
    exact ⟨fun _ => hab, .noop _ _⟩
  · refine ⟨fun h => absurd h hab, ?_⟩
    rcases q with ⟨op, req⟩
    simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte] at hm
    cases op <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hm
    · supp_cases hm
      exact .noop _ _
    · split_ifs at hm with hi
      · supp_cases hm with ⟨sigA, _, rfl, rfl⟩
        exact .appendAlice ds.st _
          (congrArg SignedShareMsg.share (decSignedShareMsg.decode_enc _)) rfl rfl
          fun _ _ hu => Option.some.inj hu
      · supp_cases hm with ⟨x, _, sigA, _, rfl, rfl⟩
        exact .appendAlice ds.st _
          (congrArg SignedShareMsg.share (decSignedShareMsg.decode_enc _)) rfl rfl
          fun h => absurd h hi
    · let w := decSignedShareMsg.decode req
      by_cases hok : (encSignedShareMsg w == req &&
          S.verify ctx.pkA (encSignedDHAuthPayload (.init ctx.pkA ctx.pkB w.share)) w.sig &&
          (ds.st.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hok] at hm
        have hAuth : (ds.st.alice.any fun a => a.share1 == w.share) = true := by grind
        by_cases hj : ds.st.bob.length = ctx.jStar
        · rw [ite_eq_left hj] at hm
          supp_cases hm with ⟨sigB, _, rfl, rfl⟩
          exact .appendBob ds.st _ hAuth rfl rfl fun _ _ hv => Option.some.inj hv
        · rw [ite_eq_right hj] at hm
          supp_cases hm with ⟨b, _, sigB, _, rfl, rfl⟩
          exact .appendBob ds.st _ hAuth rfl rfl fun h => absurd h hj
      · rw [ite_eq_right hok] at hm
        supp_cases hm
        exact .noop _ _
    · set f := decBR93FinishReq.decode req
      set w2 := decSignedShareMsg.decode f.message
      cases hget : ds.st.alice[f.sessionIdx]? with
      | none =>
        simp only [hget] at hm
        supp_cases hm
        exact .noop _ _
      | some slot =>
        simp only [hget] at hm
        by_cases hrun : slot.phase = .running
        · rw [ite_eq_left hrun] at hm
          by_cases hok : (encSignedShareMsg w2 == f.message &&
              S.verify ctx.pkB (encSignedDHAuthPayload (.respond ctx.pkA ctx.pkB
                (decSignedShareMsg.decode slot.msg1).share w2.share)) w2.sig &&
              (ds.st.bob.any fun b =>
                b.share1 == (decSignedShareMsg.decode slot.msg1).share &&
                b.share2 == w2.share)) = true
          · rw [ite_eq_left hok] at hm
            have hAuth : (ds.st.bob.any fun b =>
                b.share1 == (decSignedShareMsg.decode slot.msg1).share &&
                b.share2 == w2.share) = true := by grind
            split_ifs at hm <;> supp_cases hm <;>
              exact .finishAlice ds.st _ slot _ _ _ hget hrun hAuth
          · rw [ite_eq_right hok] at hm
            supp_cases hm
            exact .noop _ _
        · rw [ite_eq_right hrun] at hm
          supp_cases hm
          exact .noop _ _
    · cases hget : ds.st.getSlot (decBR93SessionRef.decode req).role
          (decBR93SessionRef.decode req).sessionIdx <;> simp only [hget] at hm
      · supp_cases hm
        exact .noop _ _
      · split_ifs at hm <;> supp_cases hm
        · exact .noop _ _
        · rcases ds.st.revealStep_eq_or_set req with heq | ⟨sl, hg, hfin, hntp, heq⟩ <;> rw [heq]
          · exact .noop _ _
          · exact .reveal ds.st _ _ sl hg hfin hntp
        · exact .noop _ _
    · supp_cases hm
      exact corruptStep_step ds.st req
    · cases htc : ds.st.testCheck req with
      | none =>
        simp only [htc] at hm
        supp_cases hm
        exact .noop _ _
      | some p =>
        rcases p with ⟨slot, st'⟩
        simp only [htc] at hm
        supp_cases hm
        obtain ⟨htf, _, _, hget, hfin, hnr, hnp, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
        exact .test ds.st _ _ slot htf hget hfin hnr hnp

/-! ### Unified monotonicity and reachability invariants -/

/-- Structural monotonicity derived once for all `BR93StateStep` transitions. -/
theorem BR93StateStep.mono {uOpt vOpt : Option (List Bool)} {iStar jStar : ℕ} {op : BR93Op}
    {s s' : BR93State} (h : BR93StateStep uOpt vOpt iStar jStar op s s') :
    (s.alice.length ≤ s'.alice.length ∧ (op ≠ .sendInit → s'.alice.length = s.alice.length)) ∧
    (s.bob.length ≤ s'.bob.length ∧ (op ≠ .sendRespond → s'.bob.length = s.bob.length)) ∧
    (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx) ∧
    (∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
      s'.alice[k].share1 = s.alice[k].share1 ∧
      (s.alice[k].phase = .finished →
        s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished) ∧
      (s.alice[k].revealed = true → s'.alice[k].revealed = true)) ∧
    (∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
      s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2 ∧
      (s.bob[k].revealed = true → s'.bob[k].revealed = true)) := by
  cases h with
  | noop =>
    exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
      fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
  | appendAlice s slot _ _ _ _ =>
    refine ⟨⟨by simp, fun h => (h rfl).elim⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
      fun k hk => ⟨by simp [Nat.lt_succ_of_lt hk], by rw [List.getElem_append_left hk], fun hf =>
        ⟨by rw [List.getElem_append_left hk], by rwa [List.getElem_append_left hk]⟩,
        fun hr => by rwa [List.getElem_append_left hk]⟩,
      fun k hk => ⟨hk, rfl, rfl, id⟩⟩
  | appendBob s slot _ _ _ _ =>
    refine ⟨⟨le_rfl, fun _ => rfl⟩, ⟨by simp, fun h => (h rfl).elim⟩, fun h => ⟨h, rfl, rfl⟩,
      fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩, id⟩, fun k hk => ⟨by simp [Nat.lt_succ_of_lt hk],
        by rw [List.getElem_append_left hk], by rw [List.getElem_append_left hk],
        fun hr => by rwa [List.getElem_append_left hk]⟩⟩
  | finishAlice s idx slot msg2 share2 key hget hrun _ =>
    obtain ⟨hlen, hbob, hT, hTR, hTI, hAt⟩ := BR93State.finishSlot_preserves hget msg2 share2 key
    refine ⟨⟨hlen.ge, fun _ => hlen⟩, ⟨hbob ▸ le_rfl, fun _ => congrArg List.length hbob⟩,
      fun ht => ⟨hT ▸ ht, hTR, hTI⟩, fun k hk => ?_, fun k hk => ⟨hbob ▸ hk,
        by simp [hbob], by simp [hbob], fun hr => by simpa [hbob] using hr⟩⟩
    obtain ⟨_, hs1, hrev, hne, heq⟩ := hAt k hk
    refine ⟨hlen.symm ▸ hk, hs1, fun hfin => ?_, fun hr => hrev.trans hr⟩
    by_cases hki : k = idx
    · have hEq := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hki ▸ hget))
      rw [hEq, hrun] at hfin
      cases hfin
    · rw [hne hki]
      exact ⟨rfl, hfin⟩
  | reveal s role idx slot hget _ _ =>
    obtain ⟨hAl, hBl, hT, hTR, hTI, hA, hB⟩ := BR93State.setSlot_revealed_preserves hget
    refine ⟨⟨hAl.ge, fun _ => hAl⟩, ⟨hBl.ge, fun _ => hBl⟩, fun ht => ⟨hT ▸ ht, hTR, hTI⟩,
      fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨hk', _, hs1, hs2, hph, hrev⟩ := hA k hk
      exact ⟨hk', hs1, fun hf => ⟨hs2, hph.trans hf⟩, hrev⟩
    · obtain ⟨hk', hs1, hs2, _, hrev⟩ := hB k hk
      exact ⟨hk', hs1, hs2, hrev⟩
  | corrupt s role _ =>
    split_ifs <;>
      exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun h => ⟨h, rfl, rfl⟩,
        fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩
  | test s role idx slot hnt _ _ _ _ =>
    exact ⟨⟨le_rfl, fun _ => rfl⟩, ⟨le_rfl, fun _ => rfl⟩, fun ht => absurd ht (by simp [hnt]),
      fun k hk => ⟨hk, rfl, fun h => ⟨rfl, h⟩, id⟩, fun k hk => ⟨hk, rfl, rfl, id⟩⟩

/-- Each `BR93StateStep` increases each session-table length by at most `1`. -/
theorem BR93StateStep.length_le_add_one {uOpt vOpt : Option (List Bool)} {iStar jStar : ℕ}
    {op : BR93Op} {s s' : BR93State} (h : BR93StateStep uOpt vOpt iStar jStar op s s') :
    s'.alice.length ≤ s.alice.length + 1 ∧ s'.bob.length ≤ s.bob.length + 1 := by
  cases h with
  | appendAlice => exact ⟨by simp, Nat.le_succ _⟩
  | appendBob => exact ⟨Nat.le_succ _, by simp⟩
  | finishAlice => exact ⟨by simp [BR93State.finishSlot], Nat.le_succ _⟩
  | reveal _ role => cases role <;> simp [BR93State.setSlot]
  | corrupt => split_ifs <;> exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  | noop | test => exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- Every non-`.test` `BR93StateStep` leaves `tested` unchanged. -/
theorem BR93StateStep.tested_eq_of_ne_test {uOpt vOpt : Option (List Bool)} {iStar jStar : ℕ}
    {op : BR93Op} {s s' : BR93State} (h : BR93StateStep uOpt vOpt iStar jStar op s s')
    (hop : op ≠ .test) : s'.tested = s.tested := by
  cases h with
  | test => exact (hop rfl).elim
  | reveal _ role => cases role <;> rfl
  | corrupt => split_ifs <;> rfl
  | noop | appendAlice | appendBob | finishAlice => rfl

/-- Unified structural monotonicity of `simPreChallenger`. -/
theorem simPreChallenger_step_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (dA dB dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
    (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support) :
    (s.alice.length ≤ s'.alice.length ∧ (q.1 ≠ .sendInit → s'.alice.length = s.alice.length)) ∧
    (s.bob.length ≤ s'.bob.length ∧ (q.1 ≠ .sendRespond → s'.bob.length = s.bob.length)) ∧
    (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testIdx = s.testIdx) ∧
    (∀ k (hk : k < s.alice.length), ∃ hk' : k < s'.alice.length,
      s'.alice[k].share1 = s.alice[k].share1 ∧
      (s.alice[k].phase = .finished →
        s'.alice[k].share2 = s.alice[k].share2 ∧ s'.alice[k].phase = .finished) ∧
      (s.alice[k].revealed = true → s'.alice[k].revealed = true)) ∧
    (∀ k (hk : k < s.bob.length), ∃ hk' : k < s'.bob.length,
      s'.bob[k].share1 = s.bob[k].share1 ∧ s'.bob[k].share2 = s.bob[k].share2 ∧
      (s.bob[k].revealed = true → s'.bob[k].revealed = true)) :=
  (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal dA dB dC none none
    (fun _ h => by cases h) (fun _ h => by cases h) q s a s' hm).mono

/-- Unified structural monotonicity of `ddhSimHandler`. -/
theorem ddhSimHandler_step_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (q : BR93Op × List Bool) (ds : DDHSimState) (a : List Bool)
    (ds' : DDHSimState) (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support) :
    (ds.aborted = true → ds'.aborted = true) ∧
    ds.st.alice.length ≤ ds'.st.alice.length ∧ ds.st.bob.length ≤ ds'.st.bob.length ∧
    (ds.st.tested = true →
      ds'.st.tested = true ∧ ds'.st.testRole = ds.st.testRole ∧ ds'.st.testIdx = ds.st.testIdx) ∧
    (∀ k (hk : k < ds.st.alice.length), ∃ hk' : k < ds'.st.alice.length,
      ds'.st.alice[k].share1 = ds.st.alice[k].share1 ∧
      (ds.st.alice[k].phase = .finished →
        ds'.st.alice[k].share2 = ds.st.alice[k].share2 ∧ ds'.st.alice[k].phase = .finished)) ∧
    (∀ k (hk : k < ds.st.bob.length), ∃ hk' : k < ds'.st.bob.length,
      ds'.st.bob[k].share1 = ds.st.bob[k].share1 ∧ ds'.st.bob[k].share2 = ds.st.bob[k].share2) := by
  obtain ⟨hab, hstep⟩ := ddhSimHandler_step F S ctx q ds a ds' hm
  obtain ⟨⟨hAl, _⟩, ⟨hBl, _⟩, hT, hA, hB⟩ := hstep.mono
  exact ⟨hab, hAl, hBl, hT,
    fun k hk =>
      let ⟨hk', h1, h2, _⟩ := hA k hk
      ⟨hk', h1, h2⟩,
    fun k hk =>
      let ⟨hk', h1, h2, _⟩ := hB k hk
      ⟨hk', h1, h2⟩⟩

/-! ### Authentication reachability invariants -/

/-- Authentication reachability invariant shared by `simPreChallenger` and `ddhSimHandler`:
every Bob share was produced by Alice, every finished Alice session matches a Bob session, and
every tested slot exists and is finished. -/
@[expose] def ddhAuthInv (s : BR93State) : Prop :=
  (∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true) ∧
  (∀ a ∈ s.alice, (decSignedShareMsg.decode a.msg1).share = a.share1 ∧
    (a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true)) ∧
  (s.tested = true → ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished)

/-- Extended reachability invariant for BR93 states produced by `simPreChallenger (pure α)
(pure β) (pure γ)`: combines `ddhAuthInv` with reveal-requires-finished, the embedded shares
at `iStar`/`jStar`, and freshness of the tested slot and its partner. -/
@[expose] def br93AuthInv (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Prop :=
  (∀ b ∈ s.bob, s.alice.any (fun a => a.share1 == b.share1) = true) ∧
  (∀ a ∈ s.alice, (decSignedShareMsg.decode a.msg1).share = a.share1 ∧
    (a.revealed = true → a.phase = .finished) ∧
    (a.phase = .finished →
      s.bob.any (fun b => b.share1 == a.share1 && b.share2 == a.share2) = true)) ∧
  (∀ h : iStar < s.alice.length, s.alice[iStar].share1 = uWord) ∧
  (∀ h : jStar < s.bob.length, s.bob[jStar].share2 = vWord) ∧
  (s.tested = true →
    ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished ∧
      sl.revealed = false ∧ s.hasPartnerRevealed s.testRole sl = false) ∧
  (∀ b ∈ s.bob, b.phase = .finished)

private theorem BR93StateStep.getSlot_eq_of_tested {uOpt vOpt : Option (List Bool)}
    {iStar jStar : ℕ} {op : BR93Op} {s s' : BR93State}
    (h : BR93StateStep uOpt vOpt iStar jStar op s s')
    (hTest : s.tested = true →
      ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished)
    (ht : s'.tested = true) :
    ∃ tsl, s'.getSlot s'.testRole s'.testIdx = some tsl ∧ tsl.phase = .finished ∧
      (s.tested = true → s.getSlot s.testRole s.testIdx = some tsl) := by
  cases h with
  | noop =>
    obtain ⟨tsl, hg, hf⟩ := hTest ht
    exact ⟨tsl, hg, hf, fun _ => hg⟩
  | corrupt =>
    split_ifs at ht ⊢ <;>
      exact
        let ⟨tsl, hg, hf⟩ := hTest ht
        ⟨tsl, hg, hf, fun _ => hg⟩
  | test s role idx slot hnt hget hfin _ _ =>
    exact ⟨slot, by cases role <;> simpa [BR93State.getSlot, BR93State.slots] using hget, hfin,
      fun hc => absurd hc (by simp [hnt])⟩
  | appendAlice s _ _ _ _ _ =>
    obtain ⟨tsl, hg, hf⟩ := hTest ht
    refine ⟨tsl, ?_, hf, fun _ => hg⟩
    cases hr : s.testRole
    · simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at hg ⊢
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1).trans hg
    · simpa [BR93State.getSlot, BR93State.slots, hr] using hg
  | appendBob s _ _ _ _ _ =>
    obtain ⟨tsl, hg, hf⟩ := hTest ht
    refine ⟨tsl, ?_, hf, fun _ => hg⟩
    cases hr : s.testRole
    · simpa [BR93State.getSlot, BR93State.slots, hr] using hg
    · simp only [BR93State.getSlot, BR93State.slots, hr,
        show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hg ⊢
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1).trans hg
  | finishAlice s idx slot msg2 share2 key hget hRun _ =>
    obtain ⟨_, hbob, hT, hTR, hTI, _⟩ := BR93State.finishSlot_preserves hget msg2 share2 key
    obtain ⟨tsl, hg, hf⟩ := hTest (hT ▸ ht)
    refine ⟨tsl, ?_, hf, fun _ => hg⟩
    rw [hTR, hTI]
    cases hr : s.testRole
    · simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at hg ⊢
      by_cases hti : s.testIdx = idx
      · rw [hti, hget, Option.some.injEq] at hg
        exact absurd (hRun.symm.trans (hg ▸ hf)) (by decide)
      · simpa [BR93State.finishSlot, List.getElem?_set_ne (Ne.symm hti)] using hg
    · simpa [BR93State.getSlot, BR93State.slots, hr, hbob] using hg
  | reveal s role idx slot hget _ hNotTP =>
    obtain ⟨_, _, hT, hTR, hTI, _, _⟩ := BR93State.setSlot_revealed_preserves hget
    obtain ⟨tsl, hg, hf⟩ := hTest (hT ▸ ht)
    have hst : s.tested = true := hT ▸ ht
    simp only [BR93State.isTestedOrPartner, hst, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hNotTP
    have hne : role = s.testRole → idx ≠ s.testIdx := fun hr => by
      simp only [hr, beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne] at hNotTP
      exact hNotTP
    refine ⟨tsl, ?_, hf, fun _ => hg⟩
    rw [hTR, hTI]
    cases role <;> cases hr : s.testRole <;>
      simp only [BR93State.getSlot, BR93State.slots, BR93State.setSlot, hr, beq_self_eq_true,
        show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hg ⊢ <;>
      first
      | exact (List.getElem?_set_ne (hne hr.symm)).trans hg
      | exact hg

/-- Every `BR93StateStep` preserves `ddhAuthInv`. -/
theorem BR93StateStep.ddhAuthInv {uOpt vOpt : Option (List Bool)} {iStar jStar : ℕ} {op : BR93Op}
    {s s' : BR93State} (h : BR93StateStep uOpt vOpt iStar jStar op s s') (hinv : ddhAuthInv s) :
    ddhAuthInv s' := by
  obtain ⟨hBobA, hAliA, hTest⟩ := hinv
  have hTest' : s'.tested = true →
      ∃ sl, s'.getSlot s'.testRole s'.testIdx = some sl ∧ sl.phase = .finished := fun ht =>
    let ⟨tsl, hg, hf, _⟩ := h.getSlot_eq_of_tested hTest ht
    ⟨tsl, hg, hf⟩
  cases h with
  | noop | test => exact ⟨hBobA, hAliA, hTest'⟩
  | corrupt => split_ifs at hTest' ⊢ <;> exact ⟨hBobA, hAliA, hTest'⟩
  | appendAlice s slot hMsg hRun _ _ =>
    refine ⟨fun b hb => by simp only [List.any_append, hBobA b hb, Bool.true_or], fun sl hsl => ?_,
      hTest'⟩
    rcases List.mem_append.mp hsl with hsl | hsl
    · exact hAliA sl hsl
    · rw [List.mem_singleton.mp hsl]
      exact ⟨hMsg, fun hf => absurd (hRun.symm.trans hf) (by decide)⟩
  | appendBob s slot hAuth _ _ _ =>
    refine ⟨fun b hb => ?_, fun sl hsl => ⟨(hAliA sl hsl).1, fun hf => by
        simp only [List.any_append, (hAliA sl hsl).2 hf, Bool.true_or]⟩, hTest'⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact hBobA b hb
    · exact List.mem_singleton.mp hb ▸ hAuth
  | finishAlice s idx slot msg2 share2 key hget _ hAuth =>
    obtain ⟨hlen, hbob, _, _, _, hAt⟩ := BR93State.finishSlot_preserves hget msg2 share2 key
    have hw1 : (decSignedShareMsg.decode slot.msg1).share = slot.share1 :=
      (hAliA slot (List.mem_of_getElem? hget)).1
    refine ⟨fun b hb => ?_, fun sl hsl => ?_, hTest'⟩
    · rw [hbob] at hb
      obtain ⟨a, ha, hsh⟩ := List.any_eq_true.mp (hBobA b hb)
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      exact List.any_eq_true.mpr ⟨_, List.getElem_mem (hlen.symm ▸ hk), by rw [(hAt k hk).2.1, hsh]⟩
    · rcases List.mem_iff_getElem.mp hsl with ⟨k, hk, rfl⟩
      have hk0 : k < s.alice.length := hlen ▸ hk
      by_cases hki : k = idx
      · rw [(hAt k hk0).2.2.2.2 hki, hbob]
        exact ⟨hw1, fun _ => by simpa [hw1] using hAuth⟩
      · rw [(hAt k hk0).2.2.2.1 hki, hbob]
        exact hAliA _ (List.getElem_mem hk0)
  | reveal s role idx slot hget _ _ =>
    obtain ⟨hAl, hBl, _, _, _, hA, hB⟩ := BR93State.setSlot_revealed_preserves hget
    refine ⟨fun b hb => ?_, fun sl hsl => ?_, hTest'⟩
    · rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      obtain ⟨_, hs1, _, _, _⟩ := hB k (hBl ▸ hk)
      obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp (hBobA _ (List.getElem_mem (hBl ▸ hk)))
      rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
      obtain ⟨hj', _, hsj, _, _, _⟩ := hA j hj
      exact List.any_eq_true.mpr ⟨_, List.getElem_mem hj', by rw [hsj, hs1, heq]⟩
    · rcases List.mem_iff_getElem.mp hsl with ⟨k, hk, rfl⟩
      obtain ⟨_, hm1, hs1, hs2, hph, _⟩ := hA k (hAl ▸ hk)
      obtain ⟨hmsg, hfinB⟩ := hAliA _ (List.getElem_mem (hAl ▸ hk))
      refine ⟨by rw [hm1, hs1, hmsg], fun hfin => ?_⟩
      obtain ⟨b, hb, heq⟩ := List.any_eq_true.mp (hfinB (hph ▸ hfin))
      rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
      obtain ⟨hj', hb1, hb2, _, _⟩ := hB j hj
      exact List.any_eq_true.mpr ⟨_, List.getElem_mem hj', by rw [hb1, hb2, hs1, hs2, heq]⟩

private theorem getElem_append_target {α β : Type*} (f : α → β) {l : List α} {x : α} {idx : ℕ}
    {val : β} (hOld : ∀ h : idx < l.length, f l[idx] = val) (hNew : l.length = idx → f x = val)
    (hi : idx < (l ++ [x]).length) : f (l ++ [x])[idx] = val := by
  by_cases hlt : idx < l.length
  · exact (congrArg f (List.getElem_append_left hlt)).trans (hOld hlt)
  · have heq : l.length = idx := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    rw [List.getElem_append_right (by omega)]
    simpa [heq] using hNew heq

private theorem list_any_set_reveal_eq_false {l : List BR93Slot} {idx : ℕ} {slot : BR93Slot}
    (p : BR93Slot → Bool) (hOld : (l.any fun x => p x && x.revealed) = false)
    (hNoMatch : p { slot with revealed := true } = false) :
    ((l.set idx { slot with revealed := true }).any fun x => p x && x.revealed) = false := by
  simp only [List.any_eq_false] at hOld ⊢
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  by_cases hki : k = idx
  · subst hki
    simp [hNoMatch]
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact hOld _ (List.getElem_mem (by simpa using hk))

/-- Every `BR93StateStep (some uWord) (some vWord)` preserves `br93AuthInv uWord vWord`. -/
theorem BR93StateStep.br93AuthInv {uWord vWord : List Bool} {iStar jStar : ℕ} {op : BR93Op}
    {s s' : BR93State} (h : BR93StateStep (some uWord) (some vWord) iStar jStar op s s')
    (hinv : br93AuthInv uWord vWord iStar jStar s) :
    br93AuthInv uWord vWord iStar jStar s' := by
  obtain ⟨hBobA, hAliA, hAiU, hBjV, hTestOk, hBobFin⟩ := hinv
  have hTest : s.tested = true →
      ∃ sl, s.getSlot s.testRole s.testIdx = some sl ∧ sl.phase = .finished := fun ht =>
    let ⟨sl, g, f, _, _⟩ := hTestOk ht
    ⟨sl, g, f⟩
  have hBase := h.ddhAuthInv ⟨hBobA, fun a ha => ⟨(hAliA a ha).1, (hAliA a ha).2.2⟩, hTest⟩
  have hPres (ht : s'.tested = true) (hT : s'.tested = s.tested)
      (hP : ∀ tsl, s.getSlot s.testRole s.testIdx = some tsl →
        s.hasPartnerRevealed s.testRole tsl = false →
        s'.hasPartnerRevealed s'.testRole tsl = false) :
      ∃ tsl, s'.getSlot s'.testRole s'.testIdx = some tsl ∧ tsl.phase = .finished ∧
        tsl.revealed = false ∧ s'.hasPartnerRevealed s'.testRole tsl = false := by
    obtain ⟨tsl, hg', hf', hg⟩ := h.getSlot_eq_of_tested hTest ht
    obtain ⟨tsl0, hg0, _, htnr, htnp⟩ := hTestOk (hT ▸ ht)
    have hEq := Option.some.inj ((hg (hT ▸ ht)).symm.trans hg0)
    exact ⟨tsl, hg', hf', hEq ▸ htnr, hP tsl (hg (hT ▸ ht)) (hEq ▸ htnp)⟩
  cases h with
  | noop => exact ⟨hBobA, hAliA, hAiU, hBjV, hTestOk, hBobFin⟩
  | corrupt => split_ifs <;> exact ⟨hBobA, hAliA, hAiU, hBjV, hTestOk, hBobFin⟩
  | test s role idx slot _ hget hFin hNR hNP =>
    exact ⟨hBobA, hAliA, hAiU, hBjV, fun _ => ⟨slot,
      by cases role <;> simpa [BR93State.getSlot, BR93State.slots] using hget, hFin, hNR, hNP⟩,
      hBobFin⟩
  | appendAlice s slot _ _ hRev hTgt =>
    refine ⟨hBase.1, fun sl hsl => ⟨(hBase.2.1 sl hsl).1, ?_, (hBase.2.1 sl hsl).2⟩,
      getElem_append_target BR93Slot.share1 hAiU (fun heq => hTgt heq uWord rfl), hBjV,
      fun ht => hPres ht rfl fun _ _ htnp => by
        cases hr : s.testRole <;> simpa [BR93State.hasPartnerRevealed, hr, hRev] using htnp,
      hBobFin⟩
    rcases List.mem_append.mp hsl with hsl | hsl
    · exact (hAliA sl hsl).2.1
    · exact fun hc => absurd ((List.mem_singleton.mp hsl ▸ hc).symm.trans hRev) (by decide)
  | appendBob s slot _ hFin hRev hTgt =>
    refine ⟨hBase.1, fun sl hsl => ⟨(hBase.2.1 sl hsl).1, (hAliA sl hsl).2.1, (hBase.2.1 sl hsl).2⟩,
      hAiU, getElem_append_target BR93Slot.share2 hBjV (fun heq => hTgt heq vWord rfl),
      fun ht => hPres ht rfl fun _ _ htnp => by
        cases hr : s.testRole <;> simpa [BR93State.hasPartnerRevealed, hr, hRev] using htnp,
      fun b hb =>
        (List.mem_append.mp hb).elim (hBobFin b) (fun hm => List.mem_singleton.mp hm ▸ hFin)⟩
  | finishAlice s idx slot msg2 share2 key hget hRun _ =>
    obtain ⟨hlen, hbob, hT, hTR, _, hAt⟩ := BR93State.finishSlot_preserves hget msg2 share2 key
    refine ⟨hBase.1, fun sl hsl => ⟨(hBase.2.1 sl hsl).1, ?_, (hBase.2.1 sl hsl).2⟩,
      fun hi => (hAt iStar (hlen ▸ hi)).2.1.trans (hAiU (hlen ▸ hi)), hBjV,
      fun ht => hPres ht hT fun tsl _ htnp => ?_, hBobFin⟩
    · rcases List.mem_iff_getElem.mp hsl with ⟨k, hk, rfl⟩
      by_cases hki : k = idx
      · exact fun _ => by rw [(hAt k (hlen ▸ hk)).2.2.2.2 hki]
      · rw [(hAt k (hlen ▸ hk)).2.2.2.1 hki]
        exact (hAliA _ (List.getElem_mem (hlen ▸ hk))).2.1
    · rw [hTR]
      cases hr : s.testRole
      · simpa [BR93State.hasPartnerRevealed, hr, hbob] using htnp
      · simp only [BR93State.hasPartnerRevealed, hr,
          show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_false] at htnp ⊢
        intro a ha
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
        by_cases hki : k = idx
        · rw [(hAt k (hlen ▸ hk)).2.2.2.2 hki]
          have hsr : slot.revealed = false := Bool.eq_false_iff.mpr fun hc =>
            absurd (hRun.symm.trans ((hAliA slot (List.mem_of_getElem? hget)).2.1 hc)) (by decide)
          simp [hsr]
        · rw [(hAt k (hlen ▸ hk)).2.2.2.1 hki]
          exact htnp _ (List.getElem_mem (hlen ▸ hk))
  | reveal s role idx slot hget hFin hNotTP =>
    obtain ⟨hAl, hBl, hT, hTR, _, hA, hB⟩ := BR93State.setSlot_revealed_preserves hget
    refine ⟨hBase.1, fun sl hsl => ⟨(hBase.2.1 sl hsl).1, ?_, (hBase.2.1 sl hsl).2⟩,
      fun hi => (hA iStar (hAl ▸ hi)).2.2.1.trans (hAiU (hAl ▸ hi)),
      fun hj => (hB jStar (hBl ▸ hj)).2.2.1.trans (hBjV (hBl ▸ hj)),
      fun ht => hPres ht hT fun tsl hg0 htnp => ?_, fun b hb => by
        rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
        exact (hB k (hBl ▸ hk)).2.2.2.1.trans (hBobFin _ (List.getElem_mem (hBl ▸ hk)))⟩
    · rcases List.mem_iff_getElem.mp hsl with ⟨k, hk, rfl⟩
      cases role with
      | right => exact (hAliA _ (List.getElem_mem (hAl ▸ hk))).2.1
      | left =>
        by_cases hki : k = idx
        · have hEq : s.alice[k]'(hAl ▸ hk) = slot := Option.some.inj
            ((List.getElem?_eq_getElem (hAl ▸ hk)).symm.trans (by
              simpa [BR93State.getSlot, BR93State.slots, hki] using hget))
          exact fun _ => (hA k (hAl ▸ hk)).2.2.2.2.1.trans (by rw [hEq, hFin])
        · simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte,
            List.getElem_set_ne (Ne.symm hki)]
          exact (hAliA _ (List.getElem_mem (hAl ▸ hk))).2.1
    · rw [hTR]
      simp only [BR93State.isTestedOrPartner, hT ▸ ht, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hNotTP
      cases role <;> cases hr : s.testRole <;>
        simp only [BR93State.hasPartnerRevealed, BR93State.setSlot, hr, beq_self_eq_true,
          show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htnp ⊢
        <;> try exact htnp
      · refine list_any_set_reveal_eq_false (fun x => x.matchesPartner tsl) htnp ?_
        simp only [BR93State.getSlot, BR93State.slots, hr,
          show (Role.right == Role.left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hg0
        simpa [hr, hg0, BR93Slot.matchesPartner] using hNotTP
      · refine list_any_set_reveal_eq_false (fun x => tsl.matchesPartner x) htnp ?_
        simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at hg0
        simpa [hr, hg0, BR93Slot.matchesPartner] using hNotTP

/-- `br93AuthInv` is preserved by `simPreChallenger (pure α) (pure β) (pure γ)`. -/
theorem br93AuthInv_pres_pre (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (q : BR93Op × List Bool) (s : BR93State)
    (hinv : br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s) (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support) :
    br93AuthInv (F.encode d (α • F.generator d)) (F.encode d (β • F.generator d))
      iStar jStar s' :=
  (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure α) (PMF.pure β)
    (PMF.pure γ) (some (F.encode d (α • F.generator d))) (some (F.encode d (β • F.generator d)))
    (fun u hu x hx => by
      supp_cases hx
      rw [← Option.some.inj hu, F.smul_encode, ZMod.natCast_zmod_val])
    (fun v hv x hx => by
      supp_cases hx
      rw [← Option.some.inj hv, F.smul_encode, ZMod.natCast_zmod_val])
    q s a s' hm).br93AuthInv hinv

/-- `ddhAuthInv` is preserved by `ddhSimHandler`. -/
theorem ddhAuthInv_pres (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) (q : BR93Op × List Bool) (ds : DDHSimState) (hinv : ddhAuthInv ds.st)
    (a : List Bool) (ds' : DDHSimState)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support) :
    ddhAuthInv ds'.st :=
  (ddhSimHandler_step F S ctx q ds a ds' hm).2.ddhAuthInv hinv

end Cslib.Crypto.Protocols.AKE
