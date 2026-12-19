/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Crypto.Protocols.AKE.BR93.LenBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 2: EUF-CMA forgery reductions for signed ephemeral Diffie–Hellman

Internal module defining the unified EUF-CMA reduction `signedDHToEUFCMA`, proving its uniform
strict oracle-PPT certificate `isOraclePPT_signedDHToEUFCMA`, and proving the hybrid forgery
advantage bound `advantage_simBR93Game_forge_le` used by `CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### EUF-CMA simulator and oracle-PPT certificate -/

private structure ForgeSimCtx (F : PrimeOrderGroupFamily) where
  n : ℕ
  d : F.Desc
  pkSelf : List Bool
  pkOther : List Bool
  skOther : List Bool

private enc_structure encForgeSimCtx (F : PrimeOrderGroupFamily) : ForgeSimCtx F where
  n : encUnary, d : F.encDesc, pkSelf : encBits, pkOther : encBits, skOther : encBits

private structure ForgeSimState where
  st : BR93State := {}
  forged : Bool := false
  forgedMsg : List Bool := []
  forgedSig : List Bool := []
  deriving DecidableEq, Repr

private enc_structure encForgeSimState : ForgeSimState where
  st : encBR93State, forged : encBool, forgedMsg : encBits, forgedSig : encBits

private noncomputable def forgeSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (ctx : ForgeSimCtx F)
    (req : BR93Op × List Bool) (fs : ForgeSimState) :
    FunctionOracleComp Unit (List Bool × ForgeSimState) :=
  if fs.forged then
    pure ([], fs)
  else
    let pkA := if forBob then ctx.pkOther else ctx.pkSelf
    let pkB := if forBob then ctx.pkSelf else ctx.pkOther
    if req.1 == .getParams then
      pure (encAKEPublic F.Desc F.encDesc ⟨ctx.d, pkA, pkB⟩, fs)
    else if req.1 == .sendInit then
      ProbOracleComp.sample (F.sampleExp ctx.n ctx.d) >>= fun a =>
        let shareX := F.smul (ctx.d, a, F.encode ctx.d (F.generator ctx.d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (if forBob then ProbOracleComp.sample (S.sign ctx.skOther payload)
          else (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload))
          >>= fun sigA =>
            let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
            let slot : BR93Slot := ⟨encNat a, msg1, [], shareX, [], .running, [], false⟩
            pure (msg1, { fs with st := { fs.st with alice := fs.st.alice ++ [slot] } })
    else if req.1 == .sendRespond then
      let w := decSignedShareMsg.decode req.2
      if encSignedShareMsg w == req.2 &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if !(fs.st.alice.any fun a => a.share1 == w.share) then
          if forBob then pure (encRespondReply ⟨[], false⟩, fs)
          else pure (encRespondReply ⟨[], false⟩,
            { fs with
              forged := true,
              forgedMsg := encSignedDHAuthPayload (.init pkA pkB w.share),
              forgedSig := w.sig })
        else
          ProbOracleComp.sample (F.sampleExp ctx.n ctx.d) >>= fun b =>
            let shareY := F.smul (ctx.d, b, F.encode ctx.d (F.generator ctx.d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (if forBob then
                (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload)
              else ProbOracleComp.sample (S.sign ctx.skOther payload)) >>= fun sigB =>
                let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
                let key := F.smul (ctx.d, b, w.share)
                let slot : BR93Slot := ⟨[], req.2, msg2, w.share, shareY, .finished, key, false⟩
                pure (encRespondReply ⟨msg2, true⟩,
                  { fs with st := { fs.st with bob := fs.st.bob ++ [slot] } })
      else
        pure (encRespondReply ⟨[], false⟩, fs)
    else if req.1 == .sendFinish then
      let f := decBR93FinishReq.decode req.2
      match fs.st.alice[f.sessionIdx]? with
      | none => pure (encBool false, fs)
      | some slot =>
        if slot.phase == .running then
          let w1 := decSignedShareMsg.decode slot.msg1
          let w2 := decSignedShareMsg.decode f.message
          if encSignedShareMsg w2 == f.message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
            if forBob && !(fs.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
              pure (encBool false,
                { fs with
                  forged := true,
                  forgedMsg := encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share),
                  forgedSig := w2.sig })
            else
              let key := F.smul (ctx.d, ofBits slot.ephState, w2.share)
              pure (encBool true,
                { fs with st := fs.st.finishSlot f.sessionIdx slot f.message w2.share key })
          else
            pure (encBool false, fs)
        else
          pure (encBool false, fs)
    else if req.1 == .reveal then
      let p := fs.st.revealStep req.2
      pure (p.1, { fs with st := p.2 })
    else if req.1 == .corrupt then
      let p := fs.st.corruptStep false [] [] req.2
      pure (p.1, { fs with st := p.2 })
    else
      match fs.st.testCheck req.2 with
      | none => pure ([], fs)
      | some (slot, st') =>
        if !ideal then
          pure (encSilentOption encBits (some slot.sessionKey), { fs with st := st' })
        else if fs.st.isAuthenticated st'.testRole slot then do
          let c ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
          return (encSilentOption encBits
              (some (F.smul (ctx.d, c, F.encode ctx.d (F.generator ctx.d)))),
            { fs with st := st' })
        else
          pure (encSilentOption encBits none, { fs with st := st' })

/-- Unified EUF-CMA reduction against Alice (`forBob = false`) or Bob (`forBob = true`). -/
noncomputable def signedDHToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary) : Forger :=
  fun n pkSelf => do
    let d ← ProbOracleComp.sample (setupComp n)
    let keysOther ← ProbOracleComp.sample (S.keyGen n)
    let ctx : ForgeSimCtx F := ⟨n, d, pkSelf, keysOther.1, keysOther.2⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (forgeSimHandler F S sigBound forBob ideal ctx))
      (adversary n [])).run {}
    return (out.2.forgedMsg, out.2.forgedSig)

private theorem isOraclePPTOn_forgeSimHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (encHandlerCall (encForgeSimCtx F) (encFinEnum BR93Op) encForgeSimState)
      (encProd encBits encForgeSimState)
      (fun ⟨ctx, req, fs⟩ => forgeSimHandler F S sigBound forBob ideal ctx req fs) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := br93_step_ppt_facts F S
  have _ := computableInPolyTime_br93_matchesPartner
  have _ : ComputableInPolyTime (fun p : BR93State × Role × BR93Slot =>
      p.1.isAuthenticated p.2.1 p.2.2) (encProd encBR93State (encProd encRole encBR93Slot))
      encBool := by realize_ppt [BR93State.isAuthenticated]
  cases forBob <;> cases ideal <;> realize_ppt [forgeSimHandler, encHandlerCall]

private theorem forge_sig_branch_le {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (C : BR93LenCaps F S) {sigBound : ℕ → ℕ → ℕ} {cB dB n pkLen wLen : ℕ} {d : F.Desc}
    (hSB : ∀ p : ℕ × ℕ, ∀ y ∈ (ProbComp.eval (pure (sigBound p.1 p.2))).support,
      (encUnary y).length ≤ cB * ((encProd encUnary encUnary p).length + 1) ^ dB)
    {useOracle : Bool} {skO payload sig : List Bool}
    (hskO : skO.length ≤ pkLen) (hp : payload.length ≤ C.payCap n d pkLen 0 wLen)
    (hsig : sig ∈ OracleComp.supportWith (fun _ => Set.univ)
      (if useOracle then (List.take (sigBound n payload.length)) <$>
          (ProbOracleComp.query ((), payload) : FunctionOracleComp Unit (List Bool))
        else ProbOracleComp.sample (S.sign skO payload))) :
    sig.length ≤
      C.sigCap n d pkLen 0 (cB * (2 * n + C.payCap n d pkLen 0 wLen + 4) ^ dB) wLen := by
  cases useOracle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hsig
    exact (C.sign_le hskO hp ((ProbOracleComp.support_sample _).subset hsig)).trans
      (Nat.le_add_right _ _)
  | true =>
    simp only [↓reduceIte, OracleComp.mem_supportWith_map_iff] at hsig
    rcases hsig with ⟨w, _, rfl⟩
    have h1 := hSB (n, payload.length) (sigBound n payload.length) (by simp)
    simp only [encUnary_apply, List.length_replicate, length_encProd] at h1
    exact ((List.length_take_le _ _).trans (h1.trans (Nat.mul_le_mul_left cB
      (Nat.pow_le_pow_left (by omega) dB)))).trans (Nat.le_add_left _ _)

private theorem forge_init_sign_branch (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (skO payload : List Bool) (forBob : Bool) :
    (if forBob then ProbOracleComp.sample (S.sign skO payload)
      else (List.take (sigBound n payload.length)) <$>
        (ProbOracleComp.query ((), payload) : FunctionOracleComp Unit (List Bool))) =
    (if !forBob then (List.take (sigBound n payload.length)) <$>
        (ProbOracleComp.query ((), payload) : FunctionOracleComp Unit (List Bool))
      else ProbOracleComp.sample (S.sign skO payload)) := by
  cases forBob <;> rfl

private theorem mem_supportWith_ite {α : Type*} {p : Prop} [Decidable p]
    {t e : FunctionOracleComp Unit α} {x : α}
    (h : x ∈ (if p then t else e).supportWith (fun _ => Set.univ)) :
    (p ∧ x ∈ t.supportWith (fun _ => Set.univ)) ∨
      (¬ p ∧ x ∈ e.supportWith (fun _ => Set.univ)) := by
  split_ifs at h with hp
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, h⟩

private theorem forgeSim_wrap_step {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (C : BR93LenCaps F S) (n pkLen sigExtra wLen : ℕ) (d : F.Desc)
    {st st' : BR93State} {fg fg' : Bool} {fm0 fgs0 fm fgS ans a' : List Bool} {fs' : ForgeSimState}
    (hp : (ans, fs') ∈ (pure (a', ⟨st', fg', fm, fgS⟩) : FunctionOracleComp Unit _).supportWith
      (fun _ => Set.univ))
    (h : BR93LenInv (C.expCap n d) (C.shareCap n d 0) st' ∧
      (encBR93State st').length ≤
        (encBR93State st).length + C.stepGrowth n d pkLen 0 sigExtra wLen / 2)
    (hfm : fm.length ≤ fm0.length + C.payCap n d pkLen 0 wLen)
    (hfs : fgS.length ≤ fgs0.length + C.wireCap (C.finCap wLen + wLen)) :
    BR93LenInv (C.expCap n d) (C.shareCap n d 0) fs'.st ∧
      (encForgeSimState fs').length ≤ (encForgeSimState ⟨st, fg, fm0, fgs0⟩).length +
        2 * C.stepGrowth n d pkLen 0 sigExtra wLen := by
  rw [(Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hp)).2]
  refine ⟨h.1, ?_⟩
  have hlen := h.2
  have hgb : 2 * C.payCap n d pkLen 0 wLen + C.wireCap (C.finCap wLen + wLen) + 10 ≤
      C.stepGrowth n d pkLen 0 sigExtra wLen := by
    dsimp only [BR93LenCaps.stepGrowth]
    omega
  enc_len [encForgeSimState_apply, encForgeSimStateFields]

private theorem forgeSim_bind_sample_support {α β γ : Type} {p : ProbComp α}
    {f : α → FunctionOracleComp Unit β} {g : α → β → FunctionOracleComp Unit γ} {x : γ}
    (h : x ∈ ((ProbOracleComp.sample p : FunctionOracleComp Unit α) >>=
      fun a => f a >>= g a).supportWith (fun _ => Set.univ)) :
    ∃ a ∈ (ProbComp.eval p).support, ∃ b ∈ (f a).supportWith (fun _ => Set.univ),
      x ∈ (g a b).supportWith (fun _ => Set.univ) := by
  simp only [OracleComp.mem_supportWith_bind_iff] at h
  rcases h with ⟨a, ha, b, hb, h3⟩
  exact ⟨a, (ProbOracleComp.support_sample _).subset ha, b, hb, h3⟩

/-- `signedDHToEUFCMA` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and
`adversary` are PPT. -/
theorem isOraclePPT_signedDHToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary) (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) := by
  obtain ⟨C⟩ := BR93LenCaps.nonempty F S
  obtain ⟨cB, dB, hSB⟩ := hsigBound.isPPTOn.length_le
  let pkL (c : ForgeSimCtx F) := c.pkSelf.length + c.pkOther.length + c.skOther.length
  let sEx (c : ForgeSimCtx F) (w : ℕ) := cB * (2 * c.n + C.payCap c.n c.d (pkL c) 0 w + 4) ^ dB
  have hrun := IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth hadv
    (prepare := fun c : ForgeSimCtx F => (c.n, ([] : List Bool))) (by realize_ppt)
    (isOraclePPTOn_forgeSimHandler F S sigBound forBob ideal hsigBound)
    (initial := fun _ => {}) (by realize_ppt)
    (growth := fun c w => 2 * C.stepGrowth c.n c.d (pkL c) 0 (sEx c w.length) w.length)
    (fun c fs => BR93LenInv (C.expCap c.n c.d) (C.shareCap c.n c.d 0) fs.st)
    (fun _ => br93LenInv_empty _ _) (by
      let sz (p : ForgeSimCtx F × List Bool) := (encProd (encForgeSimCtx F) encBits p).length
      have hle (f : ForgeSimCtx F × List Bool → ℕ) (h : ∀ p, f p ≤ sz p) : PolyBounded sz f :=
        ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
      have hn := hle (fun p => p.1.n) fun p => by enc_len [sz, encForgeSimCtx_apply]
      have hd := hle (fun p => (F.encDesc p.1.d).length) fun p => by
        enc_len [sz, encForgeSimCtx_apply]
      have hpk := hle (fun p => pkL p.1) fun p => by enc_len [sz, pkL, encForgeSimCtx_apply]
      have hw := hle (fun p => p.2.length) fun p => by enc_len [sz]
      have hpay : PolyBounded sz fun p => C.payCap p.1.n p.1.d (pkL p.1) 0 p.2.length := by
        dsimp only [BR93LenCaps.payCap, BR93LenCaps.shareCap, BR93LenCaps.wireCap,
          BR93LenCaps.finCap, BR93LenCaps.smulCap, BR93LenCaps.genCap, BR93LenCaps.expCap]
        growth_poly [hn, hd, hpk, hw]
      have hse : PolyBounded sz fun p => sEx p.1 p.2.length := by
        dsimp only [sEx]
        growth_poly [hn, hpay]
      growth_poly [C.polyBounded_stepGrowth hn hd hpk
        (hle (fun _ => 0) fun _ => Nat.zero_le _) hse hw])
    fun c ⟨op, req⟩ ⟨st, fg, fm0, fgs0⟩ hinv ⟨ans, fs'⟩ hout => by
      have hW {a' st'} hp h := forgeSim_wrap_step C c.n (pkL c) (sEx c req.length) req.length c.d
        (st := st) (st' := st') (fg := fg) (fg' := fg) (fm0 := fm0) (fgs0 := fgs0) (ans := ans)
        (a' := a') (fs' := fs') hp h (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have hId {a'} hp := hW (a' := a') hp ⟨hinv, Nat.le_add_right _ _⟩
      have ⟨hpkA, hpkB, hskO⟩ : (if forBob then c.pkOther else c.pkSelf).length ≤ pkL c ∧
          (if forBob then c.pkSelf else c.pkOther).length ≤ pkL c ∧ c.skOther.length ≤ pkL c := by
        cases forBob <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [pkL] <;> omega
      cases fg with
      | true => exact hId (by simpa [forgeSimHandler] using hout)
      | false =>
        simp only [forgeSimHandler, Bool.false_eq_true, ↓reduceIte] at hout
        cases op <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hout
        · exact hId hout
        · rcases forgeSim_bind_sample_support hout with ⟨a, ha, sigA, hsigA, h3⟩
          rw [forge_init_sign_branch] at hsigA
          exact hW h3 (C.sample_alice_step hinv ha (forge_sig_branch_le C hSB hskO
            (C.init_payload_le hpkA hpkB ((C.smul_gen_le ha).trans (Nat.le_add_right _ _))) hsigA))
        · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
          · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
            · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
              · exact hId hout
              · exact forgeSim_wrap_step C c.n (pkL c) (sEx c req.length) req.length c.d
                  (fg := false) hout ⟨hinv, Nat.le_add_right _ _⟩ ((C.init_payload_le hpkA hpkB
                    ((C.decWire_share_le_req req).trans (Nat.le_add_left _ _))).trans
                    (Nat.le_add_left _ _)) (((C.decWire_le req).2.trans (C.wireCap_mono
                    (Nat.le_add_left _ _))).trans (Nat.le_add_left _ _))
            · rcases forgeSim_bind_sample_support hout with ⟨b, hb, sigB, hsigB, h3⟩
              exact hW h3 (C.sample_bob_step hinv hb (Nat.zero_le _) (forge_sig_branch_le C hSB hskO
                (C.respond_payload_le hpkA hpkB ((Nat.add_comm _ _).le.trans
                  (Nat.add_le_add (C.smul_gen_le hb) (C.decWire_share_le_req req)))) hsigB))
          · exact hId hout
        · cases hget : st.alice[(decBR93FinishReq.decode req).sessionIdx]? with
          | none => exact hId (by simpa [hget] using hout)
          | some sl =>
            simp only [hget] at hout
            rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
            · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
              · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
                · obtain ⟨_, hsh1, hw1⟩ := hinv.1 _ (List.mem_of_getElem? hget)
                  exact forgeSim_wrap_step C c.n (pkL c) (sEx c req.length) req.length c.d
                    (fg := false) hout ⟨hinv, Nat.le_add_right _ _⟩ ((C.respond_payload_le hpkA hpkB
                      (Nat.add_le_add (hw1 ▸ hsh1) (C.decWire_share_le_fin req))).trans
                      (Nat.le_add_left _ _)) (((C.decWire_le _).2.trans (C.wireCap_mono
                      ((C.decFin_le req).trans (Nat.le_add_right _ _)))).trans
                      (Nat.le_add_left _ _))
                · exact hW hout (C.finishSlot_smul_step hinv hget)
              · exact hId hout
            · exact hId hout
        · exact hW hout (C.revealStep_step hinv req)
        · exact hW hout (C.corruptStep_step hinv req)
        · cases htc : st.testCheck req with
          | none => exact hId (by simpa [htc] using hout)
          | some _ =>
            have hT := C.testCheck_step (pkLen := pkL c) (sigExtra := sEx c req.length) hinv req htc
            simp only [htc] at hout
            rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
            · exact hW hout hT
            · rcases mem_supportWith_ite hout with ⟨_, hout⟩ | ⟨_, hout⟩
              · exact hW (OracleComp.mem_supportWith_bind_iff.mp hout).choose_spec.2 hT
              · exact hW hout hT
  have _ := S.keyGen_ppt
  realize_ppt [signedDHToEUFCMA]

/-! ### Hop 2 advantage bound -/

private noncomputable def forgeFlagStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool) :
    BR93Op × List Bool → BR93State → PMF (List Bool × (BR93State × Bool)) :=
  fun (op, req) s =>
    let bad : Bool :=
      match op with
      | .sendRespond =>
        let w := decSignedShareMsg.decode req
        !forBob && encSignedShareMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
          !(s.alice.any fun a => a.share1 == w.share)
      | .sendFinish =>
        let f := decBR93FinishReq.decode req
        match s.alice[f.sessionIdx]? with
        | none => false
        | some slot =>
          let w1 := decSignedShareMsg.decode slot.msg1
          let w2 := decSignedShareMsg.decode f.message
          forBob && (slot.phase == .running) && encSignedShareMsg w2 == f.message &&
            S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
            !(s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)
      | _ => false
    (simBR93Challenger F S n d pkA skA pkB skB false (forBob || rejectTarget)
      (forBob && rejectTarget) (if ideal then some (sampleExpKeyLaw F n d) else none)
      (op, req) s).map fun p => (p.1, (p.2, bad))

private noncomputable def forgeStopStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool) :
    BR93Op × List Bool → StateT (BR93State × Bool) PMF (List Bool) :=
  fun q st =>
    if st.2 then PMF.pure ([], (st.1, true))
    else forgeFlagStep F S n d pkA skA pkB skB forBob ideal true q st.1

private noncomputable def forgeCombStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (forBob ideal : Bool) :
    BR93Op × List Bool → StateT (ForgeSimState × List (List Bool)) PMF (List Bool) :=
  let pkS := if forBob then pkB else pkA
  let skS := if forBob then skB else skA
  let pkO := if forBob then pkA else pkB
  let skO := if forBob then skA else skB
  fun q st =>
    (ProbOracleComp.runWith (fun q' log => ProbComp.eval (S.signingOracle skS q' log))
      (forgeSimHandler F S sigBound forBob ideal ⟨n, d, pkS, pkO, skO⟩ q st.1) st.2).map
      fun ⟨⟨a, fs'⟩, log'⟩ => (a, fs', log')

private def forgeSimInv (S : WordSignatureScheme) (pkA pkB : List Bool) (forBob : Bool)
    (st : ForgeSimState × List (List Bool)) : Prop :=
  let pkS := if forBob then pkB else pkA
  (∀ m ∈ st.2, if forBob then
      ∃ b ∈ st.1.st.bob, m = encSignedDHAuthPayload (.respond pkA pkB b.share1 b.share2)
    else ∃ a ∈ st.1.st.alice, m = encSignedDHAuthPayload (.init pkA pkB a.share1)) ∧
  (st.1.forged = true → st.2.contains st.1.forgedMsg = false ∧
    S.verify pkS st.1.forgedMsg st.1.forgedSig = true)

private theorem runWith_signingOracle_branch (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (skS skO sk payload : List Bool) (useOracle : Bool)
    (log : List (List Bool))
    (hBnd : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skS msg)).support →
      sig.length ≤ sigBound n msg.length)
    (hsk : useOracle = true → sk = skS) (hskO : useOracle = false → sk = skO) :
    ProbOracleComp.runWith (fun q l => ProbComp.eval (S.signingOracle skS q l))
      (if useOracle then (List.take (sigBound n payload.length)) <$>
          ProbOracleComp.query ((), payload)
        else ProbOracleComp.sample (S.sign skO payload)) log =
      (ProbComp.eval (S.sign sk payload)).map fun sig =>
        (sig, if useOracle then payload :: log else log) := by
  cases useOracle with
  | false =>
    rw [hskO rfl]
    simp [ProbOracleComp.runWith_sample, PMF.map]
  | true =>
    rw [hsk rfl]
    simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    simp only [List.take_of_length_le (hBnd _ sig hsig), id_eq]

private theorem forge_pk_ite {α : Type*} (forBob : Bool) (a b : α) :
    (if forBob then (if forBob then a else b) else (if forBob then b else a)) = a ∧
    (if forBob then (if forBob then b else a) else (if forBob then a else b)) = b := by
  cases forBob <;> exact ⟨rfl, rfl⟩

private theorem forgeCombStep_map (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (forBob ideal : Bool)
    (hBnd : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
      sig.length ≤ sigBound n msg.length)
    (q : BR93Op × List Bool) (st : ForgeSimState × List (List Bool)) :
    (forgeCombStep F S sigBound n d pkA skA pkB skB forBob ideal q st).map
        (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
      forgeStopStep F S n d pkA skA pkB skB forBob ideal q (st.1.st, st.1.forged) := by
  rcases st with ⟨fs, log⟩
  rcases q with ⟨op, req⟩
  obtain ⟨hpkA, hpkB⟩ := forge_pk_ite forBob pkA pkB
  simp only [forgeCombStep, PMF.map_comp, Function.comp_def]
  cases hfg : fs.forged with
  | true => simp [forgeSimHandler, hfg, ProbOracleComp.runWith_pure, forgeStopStep]
  | false =>
    cases op with
    | getParams | reveal | corrupt =>
      simp [forgeSimHandler, hfg, hpkA, hpkB, ProbOracleComp.runWith_pure, forgeStopStep,
        forgeFlagStep, simBR93Challenger, BR93State.corruptStep]
    | sendInit =>
      simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, hpkA, hpkB, beq_iff_eq,
        reduceCtorEq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, forgeStopStep,
        forgeFlagStep, simBR93Challenger, signedDH, ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      rw [forge_init_sign_branch, runWith_signingOracle_branch S sigBound n _ _ skA _ (!forBob) log
        hBnd (by cases forBob <;> simp) (by cases forBob <;> simp), PMF.bind_map]
      simp only [Function.comp_def, decSignedShareMsg.decode_enc]
    | sendRespond =>
      set w := decSignedShareMsg.decode req
      by_cases h1 : (encSignedShareMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
      · by_cases h2 : (!(fs.st.alice.any fun a => a.share1 == w.share)) = true
        · rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hc, hv⟩
          cases forBob <;> simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq, reduceCtorEq, w, hc, hv, h2, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.false_and, Bool.or_true, ProbOracleComp.runWith_pure, PMF.pure_map, forgeStopStep,
            forgeFlagStep, simBR93Challenger]
        · simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, hpkA, hpkB,
            beq_iff_eq, reduceCtorEq, w, h1, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
            PMF.pure_map, forgeStopStep, forgeFlagStep, simBR93Challenger,
            Bool.eq_false_iff.mpr h2, Bool.and_false, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun b => ?_)
          rw [runWith_signingOracle_branch S sigBound n _ _ skB _ forBob log hBnd
            (by cases forBob <;> simp) (by cases forBob <;> simp), PMF.bind_map]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      · simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, hpkA, hpkB, beq_iff_eq,
          reduceCtorEq, w, ite_eq_right h1, ProbOracleComp.runWith_pure, PMF.pure_map,
          forgeStopStep, forgeFlagStep, simBR93Challenger]
        congr 3
        grind
    | sendFinish =>
      set f := decBR93FinishReq.decode req
      cases hget : fs.st.alice[f.sessionIdx]? with
      | none =>
        simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
          f, hget, ProbOracleComp.runWith_pure, PMF.pure_map, forgeStopStep, forgeFlagStep,
          simBR93Challenger]
      | some slot =>
        set w1 := decSignedShareMsg.decode slot.msg1
        set w2 := decSignedShareMsg.decode f.message
        by_cases h1 : (slot.phase == .running) = true
        · by_cases h2 : (encSignedShareMsg w2 == f.message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig) =
              true
          · by_cases h3 : (forBob &&
                !(fs.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true
            · simp only [Bool.and_eq_true] at h2 h3
              simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
                reduceCtorEq, f, hget, h1, w1, w2, h2.1, h2.2, h3.1, h3.2, Bool.true_and,
                ProbOracleComp.runWith_pure, PMF.pure_map, forgeStopStep, forgeFlagStep,
                simBR93Challenger]
            · simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, hpkA, hpkB,
                beq_iff_eq, reduceCtorEq, f, hget, h1, w1, w2, h2, Bool.and_true,
                Bool.eq_false_iff.mpr h3, ProbOracleComp.runWith_pure, PMF.pure_map,
                forgeStopStep, forgeFlagStep, simBR93Challenger]
              congr 3
              grind
          · simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, hpkA, hpkB,
              beq_iff_eq, reduceCtorEq, f, hget, h1, w1, w2, ite_eq_right h2,
              ProbOracleComp.runWith_pure, PMF.pure_map, forgeStopStep, forgeFlagStep,
              simBR93Challenger]
            congr 3
            simp only [f, w1, w2] at h2
            rcases Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr h2) with h | h <;>
              simp only [h, Bool.and_false, Bool.false_and]
        · simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
            reduceCtorEq, f, hget, Bool.eq_false_iff.mpr h1, Bool.and_false,
            Bool.false_and, ProbOracleComp.runWith_pure, PMF.pure_map, forgeStopStep, forgeFlagStep,
            simBR93Challenger]
    | test =>
      simp only [forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
        forgeStopStep, forgeFlagStep, simBR93Challenger, sampleExpKeyLaw]
      cases fs.st.testCheck req with
      | none => simp [ProbOracleComp.runWith_pure, hfg]
      | some p =>
        cases ideal
        · simp [ProbOracleComp.runWith_pure]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hau : fs.st.isAuthenticated p.2.testRole p.1 = true
          · simp [hau, ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def]
          · simp [hau, ProbOracleComp.runWith_pure]

private theorem forge_log_extend {α : Type*} {xs : List α} {x : α} {log : List (List Bool)}
    {p : List Bool → α → Prop} {payload : List Bool} {b : Bool}
    (hOld : ∀ m ∈ log, ∃ y ∈ xs ++ [x], p m y) (hNew : p payload x) :
    ∀ m ∈ (if b then payload :: log else log), ∃ y ∈ xs ++ [x], p m y := by
  intro m hm
  cases b
  · exact hOld m hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hNew⟩
    · exact hOld m hm

private theorem forge_not_contains_of_no_any {α : Type*} {xs : List α} {log : List (List Bool)}
    {f : α → List Bool} {target : List Bool}
    (hlog : ∀ m ∈ log, ∃ x ∈ xs, m = f x) (hno : ∀ x ∈ xs, f x ≠ target) :
    log.contains target = false :=
  Bool.eq_false_iff.mpr fun hc => by
    obtain ⟨x, hx, heq⟩ := hlog target (List.contains_iff_mem.mp hc)
    exact hno x hx heq.symm

private theorem mem_support_map_runWith_ite {α β : Type*} {p : Prop} [Decidable p]
    {h : FunctionOracleComp Unit α → List (List Bool) → PMF β} {t e : FunctionOracleComp Unit α}
    {l : List (List Bool)} {x : β} (hx : x ∈ (h (if p then t else e) l).support) :
    (p ∧ x ∈ (h t l).support) ∨ (¬ p ∧ x ∈ (h e l).support) := by
  split_ifs at hx with hp
  · exact Or.inl ⟨hp, hx⟩
  · exact Or.inr ⟨hp, hx⟩

private theorem forge_sign_comb_support (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (skS skO sk : List Bool) (useOracle : Bool) (log : List (List Bool))
    (hBnd : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skS msg)).support →
      sig.length ≤ sigBound n msg.length)
    (hsk : useOracle = true → sk = skS) (hskO : useOracle = false → sk = skO)
    {α : Type} {p : ProbComp α} {payload : α → List Bool}
    {mk : α → List Bool → List Bool × ForgeSimState} {a : List Bool}
    {fs' : ForgeSimState} {log' : List (List Bool)}
    (hm : (a, fs', log') ∈ ((ProbOracleComp.runWith
      (fun (q' : Unit × List Bool) l' => ProbComp.eval (S.signingOracle skS q' l'))
      ((ProbOracleComp.sample p : FunctionOracleComp Unit α) >>= fun e =>
        (if useOracle then (List.take (sigBound n (payload e).length)) <$>
            (ProbOracleComp.query ((), payload e) : FunctionOracleComp Unit (List Bool))
          else ProbOracleComp.sample (S.sign skO (payload e))) >>= fun sig =>
        (pure (mk e sig) : FunctionOracleComp Unit (List Bool × ForgeSimState))) log).map
      fun x => (x.1.1, x.1.2, x.2)).support) :
    ∃ e sig, (a, fs') = mk e sig ∧
      log' = (if useOracle then payload e :: log else log) := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def] at hm
  simp_rw [runWith_signingOracle_branch S sigBound n skS skO sk _ useOracle log hBnd hsk hskO] at hm
  simp only [PMF.bind_map, Function.comp_def] at hm
  supp_cases hm with ⟨e, _, sig, _, hEq⟩
  rcases hEq with ⟨rfl, rfl, rfl⟩
  exact ⟨e, sig, rfl, rfl⟩

private theorem forgeCombStep_inv (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (forBob ideal : Bool)
    (hBnd : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
      sig.length ≤ sigBound n msg.length)
    (q : BR93Op × List Bool) (st : ForgeSimState × List (List Bool))
    (hst : forgeSimInv S pkA pkB forBob st) (a : List Bool)
    (st' : ForgeSimState × List (List Bool))
    (hm : (a, st') ∈ (forgeCombStep F S sigBound n d pkA skA pkB skB forBob ideal q st).support) :
    forgeSimInv S pkA pkB forBob st' := by
  rcases st with ⟨fs, log⟩
  rcases st' with ⟨fs', log'⟩
  rcases q with ⟨op, req⟩
  obtain ⟨hlog, hfgOk⟩ := hst
  obtain ⟨hpkA, hpkB⟩ := forge_pk_ite forBob pkA pkB
  cases hfg : fs.forged with
  | true =>
    supp_cases hm [forgeCombStep, forgeSimHandler, hfg, ProbOracleComp.runWith_pure]
    exact ⟨hlog, hfgOk⟩
  | false =>
    have hm' := forgeCombStep_map F S sigBound n d pkA skA pkB skB forBob ideal hBnd (op, req)
      (fs, log) ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, (fs', log')), hm, rfl⟩
    supp_cases hm' [forgeStopStep, hfg, Bool.false_eq_true, ↓reduceIte, forgeFlagStep, Bool.or_true,
      Bool.and_true] with ⟨⟨_, _⟩, hCh, _, rfl, _⟩
    obtain ⟨hAlM, hBoM, _⟩ :=
      simBR93Challenger_shares_mono F S n d pkA skA pkB skB false true forBob _ hCh
    have hOld (m : List Bool) (hml : m ∈ log) : if forBob then
        ∃ b ∈ fs'.st.bob, m = encSignedDHAuthPayload (.respond pkA pkB b.share1 b.share2)
      else ∃ a ∈ fs'.st.alice, m = encSignedDHAuthPayload (.init pkA pkB a.share1) := by
      cases forBob
      · obtain ⟨a'', ha'', rfl⟩ := hlog m hml
        obtain ⟨a''', ha''', h1⟩ := hAlM a'' ha''
        exact ⟨a''', ha''', h1 ▸ rfl⟩
      · obtain ⟨b, hb, rfl⟩ := hlog m hml
        obtain ⟨b', hb', h1, h2⟩ := hBoM b hb
        exact ⟨b', hb', h1 ▸ h2 ▸ rfl⟩
    let step (c : FunctionOracleComp Unit (List Bool × ForgeSimState)) (l : List (List Bool)) :=
      (ProbOracleComp.runWith (fun q' l' => ProbComp.eval (S.signingOracle
        (if forBob then skB else skA) q' l')) c l).map fun x => (x.1.1, x.1.2, x.2)
    have hNoFg {a' fs''} (hp : (a, fs', log') ∈ (step (pure (a', fs'')) log).support)
        (hfg' : fs''.forged = false) : forgeSimInv S pkA pkB forBob (fs', log') := by
      supp_cases hp [step, ProbOracleComp.runWith_pure, PMF.pure_map]
      exact ⟨hOld, by simp [hfg']⟩
    simp only [forgeCombStep, forgeSimHandler, hfg, Bool.false_eq_true, ↓reduceIte,
      hpkA, hpkB] at hm
    cases op <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hm
    · exact hNoFg hm hfg
    · simp_rw [forge_init_sign_branch] at hm
      obtain ⟨_, _, hEq, rfl⟩ := forge_sign_comb_support S sigBound n _ _ skA (!forBob) log hBnd
        (by cases forBob <;> simp) (by cases forBob <;> simp) hm
      rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      refine ⟨?_, by simp⟩
      cases forBob
      · exact forge_log_extend (b := true) hOld rfl
      · exact hOld
    · rcases mem_support_map_runWith_ite (h := step) hm with ⟨h1, hm⟩ | ⟨_, hm⟩
      · rcases mem_support_map_runWith_ite (h := step) hm with ⟨h2, hm⟩ | ⟨_, hm⟩
        · rcases mem_support_map_runWith_ite (h := step) hm with ⟨_, hm⟩ | ⟨hfb, hm⟩
          · exact hNoFg hm hfg
          · have hfbF := Bool.eq_false_iff.mpr hfb
            supp_cases hm [step, ProbOracleComp.runWith_pure, PMF.pure_map]
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
              beq_iff_eq] at h1 h2
            refine ⟨hOld, fun _ => ⟨forge_not_contains_of_no_any
              (by simpa only [hfbF, Bool.false_eq_true, ↓reduceIte] using hlog)
              fun a'' ha'' heq => ?_,
              by simpa only [hfbF, Bool.false_eq_true, ↓reduceIte] using h1.2⟩⟩
            injection encSignedDHAuthPayload.injective heq with _ _ hsh
            exact h2 a'' ha'' hsh
        · obtain ⟨_, _, hEq, rfl⟩ := forge_sign_comb_support S sigBound n _ _ skB forBob log hBnd
            (by cases forBob <;> simp) (by cases forBob <;> simp) hm
          rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          refine ⟨?_, by simp⟩
          cases forBob
          · exact hOld
          · exact forge_log_extend (b := true) hOld rfl
      · exact hNoFg hm hfg
    · cases hget : fs.st.alice[(decBR93FinishReq.decode req).sessionIdx]? with
      | none => exact hNoFg (by simpa only [hget] using hm) hfg
      | some sl =>
        simp only [hget] at hm
        rcases mem_support_map_runWith_ite (h := step) hm with ⟨_, hm⟩ | ⟨_, hm⟩
        · rcases mem_support_map_runWith_ite (h := step) hm with ⟨hver, hm⟩ | ⟨_, hm⟩
          · rcases mem_support_map_runWith_ite (h := step) hm with ⟨hfgB, hm⟩ | ⟨_, hm⟩
            · supp_cases hm [step, ProbOracleComp.runWith_pure, PMF.pure_map]
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                beq_iff_eq] at hfgB hver
              refine ⟨hOld, fun _ => ⟨forge_not_contains_of_no_any
                (by simpa only [hfgB.1, ↓reduceIte] using hlog) fun b hb heq => ?_,
                by simpa only [hfgB.1, ↓reduceIte] using hver.2⟩⟩
              injection encSignedDHAuthPayload.injective heq with _ _ hs1 hs2
              exact hfgB.2 b hb ⟨hs1, hs2⟩
            · exact hNoFg hm rfl
          · exact hNoFg hm hfg
        · exact hNoFg hm hfg
    · exact hNoFg hm rfl
    · exact hNoFg hm rfl
    · cases htc : fs.st.testCheck req with
      | none => exact hNoFg (by simpa only [htc] using hm) hfg
      | some _ =>
        simp only [htc] at hm
        rcases mem_support_map_runWith_ite (h := step) hm with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hNoFg hm rfl
        · rcases mem_support_map_runWith_ite (h := step) hm with ⟨_, hm⟩ | ⟨_, hm⟩
          · supp_cases hm [step, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
              Function.comp_def]
            exact ⟨hOld, by simp⟩
          · exact hNoFg hm rfl

private theorem pmf_map_flag_false_eq {α β : Type*} {μ₁ μ₂ : PMF (α × β)} {b : Bool} {a : α}
    {s : β} (hb : b = true ∨ μ₁ = μ₂) :
    (μ₁.map fun p => (p.1, p.2, b)) (a, s, false) =
      (μ₂.map fun p => (p.1, p.2, b)) (a, s, false) := by
  rcases hb with rfl | rfl
  · simp [PMF.map_apply]
  · rfl

/-- Unified Hop 2 advantage bound: toggling `rejectForgeA` (`forBob = false`) or `rejectForgeB`
(`forBob = true`, with `rejectForgeA = true`) changes `simBR93Game` by at most the EUF-CMA success
probability of `signedDHToEUFCMA`. -/
theorem advantage_simBR93Game_forge_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) forBob false
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n)
      (simBR93Game F S (fun m => ProbComp.eval (setupComp m)) true forBob
        (fun d => if ideal then some (sampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) n)) := by
  have hEuf : ProbComp.eval
      (S.eufCmaGame (signedDHToEUFCMA F S setupComp sigBound forBob ideal adversary) n) =
      (ProbComp.eval (setupComp n)).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun keysA =>
        (ProbComp.eval (S.keyGen n)).bind fun keysB =>
          (ProbOracleComp.runWith (fun q log => ProbComp.eval
              (S.signingOracle (if forBob then keysB.2 else keysA.2) q log))
            ((OracleComp.interpret (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (forgeSimHandler F S sigBound forBob ideal ⟨n, d, if forBob then keysB.1 else keysA.1,
                if forBob then keysA.1 else keysB.1, if forBob then keysA.2 else keysB.2⟩))
              (adversary n [])).run {}) []).map fun out => !out.2.contains out.1.2.forgedMsg &&
            S.verify (if forBob then keysB.1 else keysA.1) out.1.2.forgedMsg out.1.2.forgedSig := by
    simp only [WordSignatureScheme.eufCmaGame, signedDHToEUFCMA, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
    cases forBob <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> pmf_swap
  rw [hEuf]
  simp only [simBR93Game]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun d _ =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun keysA hA =>
      Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun keysB hB => ?_
  have hBnd : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign (if forBob then keysB.2 else keysA.2)
      msg)).support → sig.length ≤ sigBound n msg.length := by
    cases forBob <;> first | exact hsigBound keysA hA | exact hsigBound keysB hB
  let step (rej : Bool) := forgeFlagStep F S n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal rej
  let hStop := forgeStopStep F S n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal
  let hComb := forgeCombStep F S sigBound n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal
  let inv := forgeSimInv S keysA.1 keysB.1 forBob
  have hiub01 : ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (step false)) (OracleComp.withBadFlag (step true))
      OracleComp.FlagBad := by
    refine ProbOracleComp.identicalUntilBad_withBadFlag (step false) (step true)
      fun ⟨op, req⟩ s a s' => ?_
    cases op with
    | getParams | sendInit | reveal | corrupt | test => rfl
    | sendRespond =>
      cases forBob with
      | true => rfl
      | false =>
        simp only [step, forgeFlagStep, simBR93Challenger, Bool.false_or, Bool.false_and,
          Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        refine pmf_map_flag_false_eq ?_
        split_ifs <;> try exact Or.inr rfl
        exact Or.inl (by grind)
    | sendFinish =>
      cases forBob with
      | false => rfl
      | true =>
        simp only [step, forgeFlagStep, simBR93Challenger, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        cases s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
        | none => rfl
        | some _ =>
          dsimp only
          refine pmf_map_flag_false_eq ?_
          split_ifs <;> try exact Or.inr rfl
          exact Or.inl (by grind)
  have hiub1S : ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (step true)) hStop OracleComp.FlagBad :=
    ProbOracleComp.IdenticalUntilBad.of_flag (OracleComp.isFlagMonotone_withBadFlag (step true))
      (fun q s x hx => by
        simp only [hStop, forgeStopStep, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        exact hx ▸ rfl)
      fun q s a s' => by simp [hStop, forgeStopStep, step]
  let next : Bool × (BR93State × Bool) → Game :=
    fun p => PMF.pure (p.1 && !(p.2.1.corruptedAlice || p.2.1.corruptedBob))
  have hBind (rej : Bool) : (ProbOracleComp.runWith (OracleComp.withBadFlag (step rej))
      (adversary n []) ({}, false)).bind next = (ProbOracleComp.runWith (simBR93Challenger F S
      n d keysA.1 keysA.2 keysB.1 keysB.2 false (forBob || rej) (forBob && rej)
      (if ideal then some (sampleExpKeyLaw F n d) else none)) (adversary n []) {}).map
      fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) := by
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst (step rej) _ (fun q s => by
      simp only [step, forgeFlagStep, PMF.map_comp, Function.comp_def, Prod.map]
      exact PMF.map_id _) (adversary n []) {} false, PMF.map_comp, PMF.map]
    rfl
  have hInv0 : inv ({}, []) := ⟨fun _ h => by simp at h, by simp⟩
  have hSim := ProbOracleComp.runWith_map_state_of_invariant hComb hStop
    (fun st => (st.1.st, st.1.forged)) inv
    (forgeCombStep_inv F S sigBound n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal hBnd)
    (fun q st _ => forgeCombStep_map F S sigBound n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal
      hBnd q st) (adversary n []) ({}, []) hInv0
  have hAdv := hiub01.advantage_le (adversary n []) ({}, false) next
  rw [hiub01.bad_eq, hiub1S.bad_eq, ← Probability.PMF.map_apply_eq_toOuterMeasure, hBind false,
    hBind true] at hAdv
  simp only [Bool.or_false, Bool.and_false, Bool.or_true, Bool.and_true] at hAdv
  rw [← NNReal.coe_le_coe]
  refine hAdv.trans ?_
  rw [Game.coe_succProbability]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← hSim, ProbOracleComp.runWith_run_interpret, PMF.map_comp, PMF.map_comp]
  refine Probability.PMF.map_true_mono _ fun x hx hfg => ?_
  obtain ⟨hnot, hver⟩ := (ProbOracleComp.runWith_invariant hComb inv
    (forgeCombStep_inv F S sigBound n d keysA.1 keysA.2 keysB.1 keysB.2 forBob ideal hBnd)
    (adversary n []) ({}, []) hInv0 x.1 x.2 hx).2 hfg
  simp only [Function.comp_def, hnot, hver, Bool.not_false, Bool.and_self]

end Cslib.Crypto.Protocols.AKE
