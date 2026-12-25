/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.ECK.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Internal simulator, PPT certificate, and lazy DDH hybrid for `splitDH`

Provides the internal 4-slot DDH simulator (`ECKSimCtx`, `ECKSimState`, `eckSimStep`, `eckSimRun`),
its bounded-growth PPT execution lemma (`isPPTOn_eckSimRun`), the presampled `splitDH` eCK
challenger (`eckPreChallenger`), the lazy DDH simulator handler (`eckSimLazyHandler`), the
nonzero-exponent DDH fallback coupling (`advantage_bind_sampleNonzeroExp_ddhFallback_le`), and
their equivalence and coupling lemmas consumed privately by
`CslibFrontier.Crypto.Protocols.AKE.ECK`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Slot and role helpers -/

/-- Disjoint 4-slot partition of static-corruption outcomes `(corruptA, corruptB)`. -/
@[expose] def eckSlot (s : ECKState) : Fin 4 :=
  if !s.corruptA && !s.corruptB then 0
  else if s.corruptA && !s.corruptB then 1
  else if !s.corruptA && s.corruptB then 2
  else 3

/-- Whether `slot` allows static corruption of party `r` (`.left` in slots `1, 3`; `.right` in
slots `2, 3`). -/
private def eckAllowsCorrupt (slot : Fin 4) (r : Role) : Bool :=
  match r with
  | .left => slot == 1 || slot == 3
  | .right => slot == 2 || slot == 3

/-- Role-indexed readiness check (`aliceFinished` for `.left`, `bobResponded` for `.right`). -/
private def eckRoleReady (s : ECKState) (r : Role) : Bool :=
  match r with
  | .left => s.aliceFinished
  | .right => s.bobResponded

/-- Role-indexed received peer share (`alicePeerShare` for `.left`, `bobPeerShare` for
`.right`). -/
private def eckRolePeerShare (s : ECKState) (r : Role) : List Bool :=
  match r with
  | .left => s.alicePeerShare
  | .right => s.bobPeerShare

/-- Role-indexed derived session key (`aliceKey` for `.left`, `bobKey` for `.right`). -/
private def eckRoleKey (s : ECKState) (r : Role) : List Bool :=
  match r with
  | .left => s.aliceKey
  | .right => s.bobKey

/-! ### 4-slot DDH simulator state and step -/

/-- Pre-sampled context for the 4-slot DDH reduction against `splitDH F`: holds the DDH challenge
words `(uWord, vWord, wWord)` and the 6 honestly sampled non-embedded exponents. -/
structure ECKSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Which static-corruption slot `0..3` is embedded. -/
  slot : Fin 4
  /-- Encoded DDH challenge element `u`. -/
  uWord : List Bool
  /-- Encoded DDH challenge element `v`. -/
  vWord : List Bool
  /-- Encoded DDH challenge element `w`. -/
  wWord : List Bool
  /-- First honest exponent parameter (role depends on `slot`). -/
  e0 : ℕ
  /-- Second honest exponent parameter. -/
  e1 : ℕ
  /-- Third honest exponent parameter. -/
  e2 : ℕ
  /-- Fourth honest exponent parameter. -/
  e3 : ℕ
  /-- Fifth honest exponent parameter. -/
  e4 : ℕ
  /-- Sixth honest exponent parameter. -/
  e5 : ℕ

/-- Framing encoding of `ECKSimCtx F`. -/
enc_structure encECKSimCtx (F : PrimeOrderGroupFamily) : ECKSimCtx F where
  n : encUnary, d : F.encDesc, slot : (encFinEnum (Fin 4)), uWord : encBits, vWord : encBits,
  wWord : encBits, e0 : encNat, e1 : encNat, e2 : encNat, e3 : encNat, e4 : encNat, e5 : encNat

/-- State carried by `eckSimStep`: base `ECKState` plus an `aborted` flag. -/
@[ext]
structure ECKSimState where
  /-- Underlying eCK challenger state. -/
  st : ECKState := {}
  /-- Whether the simulator encountered an off-slot compromise or non-matching challenge. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Framing encoding of `ECKSimState`. -/
enc_structure encECKSimState : ECKSimState where
  st : encECKState, aborted : encBool

/-- Strip the derived session-key fields `(aliceKey, bobKey)` from `ECKSimState`. -/
private def eckStripKeys (ds : ECKSimState) : ECKSimState :=
  { ds with st := { ds.st with aliceKey := [], bobKey := [] } }

/-- Derived Alice static public key word for `ECKSimCtx F`. -/
private def eckCtxPkA (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨c.uWord, F.smul (c.d, c.e0, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e0, g), F.smul (c.d, c.e1, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e0, g), c.uWord⟩
  else encECKSharePair ⟨F.smul (c.d, c.e0, g), F.smul (c.d, c.e1, g)⟩

/-- Derived Bob static public key word for `ECKSimCtx F`. -/
private def eckCtxPkB (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨c.vWord, F.smul (c.d, c.e1, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e2, g), c.vWord⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e1, g), F.smul (c.d, c.e2, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e2, g), F.smul (c.d, c.e3, g)⟩

/-- Derived Alice ephemeral share word for `ECKSimCtx F`. -/
private def eckCtxShareA (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨F.smul (c.d, c.e2, g), F.smul (c.d, c.e3, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨c.uWord, F.smul (c.d, c.e3, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e3, g), F.smul (c.d, c.e4, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e4, g), c.uWord⟩

/-- Derived Bob ephemeral share word for `ECKSimCtx F`. -/
private def eckCtxShareB (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨F.smul (c.d, c.e4, g), F.smul (c.d, c.e5, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e4, g), F.smul (c.d, c.e5, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨c.vWord, F.smul (c.d, c.e5, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e5, g), c.vWord⟩

/-- Derived Alice ephemeral secret word stored by the simulator (`[]` when Alice's ephemeral
exponent is embedded). -/
private def eckCtxEphA {F : PrimeOrderGroupFamily} (c : ECKSimCtx F) : List Bool :=
  if c.slot == 0 then encECKExpPair ⟨c.e2, c.e3⟩
  else if c.slot == 2 then encECKExpPair ⟨c.e3, c.e4⟩
  else []

/-- Derived Bob ephemeral secret word stored by the simulator (`[]` when Bob's ephemeral exponent
is embedded). -/
private def eckCtxEphB {F : PrimeOrderGroupFamily} (c : ECKSimCtx F) : List Bool :=
  if !eckAllowsCorrupt c.slot .right then encECKExpPair ⟨c.e4, c.e5⟩ else []

/-- Derived Alice static secret word returned on `corrupt .left` in slots `1, 3`. -/
private def eckCtxSkA {F : PrimeOrderGroupFamily} (c : ECKSimCtx F) : List Bool :=
  encECKExpPair ⟨c.e0, c.e1⟩

/-- Derived Bob static secret word returned on `corrupt .right` in slots `2, 3`. -/
private def eckCtxSkB {F : PrimeOrderGroupFamily} (c : ECKSimCtx F) : List Bool :=
  if c.slot == 2 then encECKExpPair ⟨c.e1, c.e2⟩ else encECKExpPair ⟨c.e2, c.e3⟩

/-- Alice's simulated session key on valid incoming `shB` for `ECKSimCtx F`. -/
private def eckCtxAliceKey (F : PrimeOrderGroupFamily) (c : ECKSimCtx F)
    (shB : ECKSharePair) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then
    combineFour F c.d c.wWord (F.smul (c.d, c.e2, F.smul (c.d, c.e1, g)))
      (F.smul (c.d, c.e0, shB.fst)) (F.smul (c.d, c.e3, shB.snd))
  else if c.slot == 1 then
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e2, g))) c.wWord
      (F.smul (c.d, c.e1, shB.fst)) (F.smul (c.d, c.e3, shB.snd))
  else if c.slot == 2 then
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e1, g)))
      (F.smul (c.d, c.e3, F.smul (c.d, c.e2, g))) c.wWord (F.smul (c.d, c.e4, shB.snd))
  else
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e2, g)))
      (F.smul (c.d, c.e4, F.smul (c.d, c.e3, g))) (F.smul (c.d, c.e1, shB.fst)) c.wWord

/-- Bob's simulated session key on valid incoming `shA` for `ECKSimCtx F`. -/
private def eckCtxBobKey (F : PrimeOrderGroupFamily) (c : ECKSimCtx F)
    (shA : ECKSharePair) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then
    combineFour F c.d c.wWord (F.smul (c.d, c.e1, shA.fst))
      (F.smul (c.d, c.e4, F.smul (c.d, c.e0, g))) (F.smul (c.d, c.e5, shA.snd))
  else if c.slot == 1 then
    combineFour F c.d (F.smul (c.d, c.e2, F.smul (c.d, c.e0, g))) c.wWord
      (F.smul (c.d, c.e4, F.smul (c.d, c.e1, g))) (F.smul (c.d, c.e5, shA.snd))
  else if c.slot == 2 then
    combineFour F c.d (F.smul (c.d, c.e1, F.smul (c.d, c.e0, g)))
      (F.smul (c.d, c.e2, shA.fst)) c.wWord (F.smul (c.d, c.e5, shA.snd))
  else
    combineFour F c.d (F.smul (c.d, c.e2, F.smul (c.d, c.e0, g)))
      (F.smul (c.d, c.e3, shA.fst)) (F.smul (c.d, c.e5, F.smul (c.d, c.e1, g))) c.wWord

/-- Role-indexed expected honest peer outgoing share (`eckCtxShareB` for `.left`, `eckCtxShareA`
for `.right`). -/
private def eckCtxExpectedPeerShare (F : PrimeOrderGroupFamily) (c : ECKSimCtx F)
    (r : Role) : List Bool :=
  match r with
  | .left => eckCtxShareB F c
  | .right => eckCtxShareA F c

/-- Role-indexed simulated session key (`eckCtxAliceKey` for `.left`, `eckCtxBobKey` for
`.right`). -/
private def eckCtxRoleKey (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) (r : Role)
    (sh : ECKSharePair) : List Bool :=
  match r with
  | .left => eckCtxAliceKey F c sh
  | .right => eckCtxBobKey F c sh

/-- Deterministic polynomial-time oracle step for the 4-slot DDH distinguisher `splitDHToDDH`. -/
def eckSimStep (F : DecodablePrimeOrderGroupFamily)
    (c : ECKSimCtx F.toPrimeOrderGroupFamily)
    (q : ECKOp × List Bool) (ds : ECKSimState) : List Bool × ECKSimState :=
  if ds.aborted then ([], ds)
  else
    let op := q.1
    let req := q.2
    let Fp := F.toPrimeOrderGroupFamily
    if op == .getParams then
      (encAKEPublic Fp.Desc Fp.encDesc ⟨c.d, eckCtxPkA Fp c, eckCtxPkB Fp c⟩, ds)
    else if op == .sendInit then
      if ds.st.aliceInit then ([], ds)
      else
        let shA := eckCtxShareA Fp c
        (shA,
          { ds with st :=
            { ds.st with aliceInit := true, aliceEph := eckCtxEphA c, aliceShare := shA } })
    else if op == .sendRespond then
      if ds.st.bobResponded then (encRespondReply ⟨[], false⟩, ds)
      else if eckValidSharePair F c.d req then
        let shA := decECKSharePair.decode req
        let shB := eckCtxShareB Fp c
        (encRespondReply ⟨shB, true⟩,
          { ds with
            st :=
              { ds.st with
                bobResponded := true
                bobEph := eckCtxEphB c
                bobPeerShare := req
                bobShare := shB
                bobKey := eckCtxBobKey Fp c shA } })
      else (encRespondReply ⟨[], false⟩, ds)
    else if op == .sendFinish then
      if !ds.st.aliceInit || ds.st.aliceFinished then (encBool false, ds)
      else if eckValidSharePair F c.d req then
        let shB := decECKSharePair.decode req
        (encBool true,
          { ds with
            st :=
              { ds.st with
                aliceFinished := true
                alicePeerShare := req
                aliceKey := eckCtxAliceKey Fp c shB } })
      else (encBool false, ds)
    else if op == .corrupt then
      if decRole.decode req == .left then
        if eckAllowsCorrupt c.slot .left then
          (eckCtxSkA c, { ds with st := { ds.st with corruptA := true } })
        else ([], { ds with aborted := true })
      else if eckAllowsCorrupt c.slot .right then
        (eckCtxSkB c, { ds with st := { ds.st with corruptB := true } })
      else ([], { ds with aborted := true })
    else if op == .ephemeralReveal then
      if decRole.decode req == .left then
        if ds.st.aliceInit then
          if !eckAllowsCorrupt c.slot .left then
            (ds.st.aliceEph, { ds with st := { ds.st with ephRevealA := true } })
          else ([], { ds with aborted := true })
        else ([], ds)
      else if ds.st.bobResponded then
        if !eckAllowsCorrupt c.slot .right then
          (ds.st.bobEph, { ds with st := { ds.st with ephRevealB := true } })
        else ([], { ds with aborted := true })
      else ([], ds)
    else
      if ds.st.tested then ([], ds)
      else if decRole.decode req == .left then
        if ds.st.aliceFinished then
          if eckAllowsCorrupt c.slot .right && !(ds.st.alicePeerShare == eckCtxShareB Fp c) then
            ([], { ds with aborted := true })
          else
            (encSilentOption encBits (some ds.st.aliceKey),
              { ds with st := { ds.st with tested := true, testRole := .left } })
        else ([], ds)
      else if ds.st.bobResponded then
        if eckAllowsCorrupt c.slot .left && !(ds.st.bobPeerShare == eckCtxShareA Fp c) then
          ([], { ds with aborted := true })
        else
          (encSilentOption encBits (some ds.st.bobKey),
            { ds with st := { ds.st with tested := true, testRole := .right } })
      else ([], ds)

/-! ### Simulator execution wrapper and PPT certificate -/

/-- Execute an eCK adversary against the deterministic 4-slot DDH simulator step `eckSimStep`. -/
noncomputable def eckSimRun (F : DecodablePrimeOrderGroupFamily) (adversary : ECKAdversary)
    (ctx : ECKSimCtx F.toPrimeOrderGroupFamily) : ProbComp (Bool × ECKSimState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun q s => pure (eckSimStep F ctx q s)))
    (adversary ctx.n [])).run {}

/-- Evaluation of `eckSimRun` as `ProbOracleComp.runWith` of the pure `eckSimStep` handler. -/
theorem eval_eckSimRun (F : DecodablePrimeOrderGroupFamily) (adversary : ECKAdversary)
    (ctx : ECKSimCtx F.toPrimeOrderGroupFamily) :
    ProbComp.eval (eckSimRun F adversary ctx) =
      ProbOracleComp.runWith (fun q s => PMF.pure (eckSimStep F ctx q s))
        (adversary ctx.n []) {} := by
  simp only [eckSimRun, ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure]

/-- Running an oracle-PPT eCK adversary against `eckSimStep` is PPT in the simulator context. -/
theorem isPPTOn_eckSimRun (F : DecodablePrimeOrderGroupFamily)
    (adversary : ECKAdversary) (hadv : IsOraclePPT encBool adversary) :
    IsPPTOn (encECKSimCtx F.toPrimeOrderGroupFamily) (encProd encBool encECKSimState)
      (eckSimRun F adversary) := by
  let Fp := F.toPrimeOrderGroupFamily
  have _ : ComputableInPolyTime (eckCtxPkA Fp) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxPkA]
  have _ : ComputableInPolyTime (eckCtxPkB Fp) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxPkB]
  have _ : ComputableInPolyTime (eckCtxShareA Fp) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxShareA]
  have _ : ComputableInPolyTime (eckCtxShareB Fp) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxShareB]
  have _ : ComputableInPolyTime (fun p : ECKSimCtx Fp × ECKSharePair => eckCtxAliceKey Fp p.1 p.2)
      (encProd (encECKSimCtx Fp) encECKSharePair) encBits := by
    realize_ppt [eckCtxAliceKey, combineFour]
  have _ : ComputableInPolyTime (fun p : ECKSimCtx Fp × ECKSharePair => eckCtxBobKey Fp p.1 p.2)
      (encProd (encECKSimCtx Fp) encECKSharePair) encBits := by
    realize_ppt [eckCtxBobKey, combineFour]
  have _ : ComputableInPolyTime (eckCtxEphA (F := Fp)) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxEphA]
  have _ : ComputableInPolyTime (eckCtxEphB (F := Fp)) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxEphB, eckAllowsCorrupt]
  have _ : ComputableInPolyTime (eckCtxSkA (F := Fp)) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxSkA]
  have _ : ComputableInPolyTime (eckCtxSkB (F := Fp)) (encECKSimCtx Fp) encBits := by
    realize_ppt [eckCtxSkB]
  have _ : ComputableInPolyTime (fun r : ECKSharePair => encECKSharePair r)
      encECKSharePair encBits := ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : Fp.Desc × List Bool => eckValidSharePair F p.1 p.2)
      (encProd Fp.encDesc encBits) encBool := by
    realize_ppt [eckValidSharePair]
  have _ : ComputableInPolyTime (fun s : Fin 4 => eckAllowsCorrupt s .left)
      (encFinEnum (Fin 4)) encBool := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun s : Fin 4 => eckAllowsCorrupt s .right)
      (encFinEnum (Fin 4)) encBool := ComputableInPolyTime.of_finite _
  have hhandler : IsPPTOn
      (encHandlerCall (encECKSimCtx Fp) (encFinEnum ECKOp) encECKSimState)
      (encProd encBits encECKSimState) (fun p => pure (eckSimStep F p.1 p.2.1 p.2.2)) :=
    (by realize_ppt [eckSimStep] :
      ComputableInPolyTime (fun p : ECKSimCtx Fp × (ECKOp × List Bool) × ECKSimState =>
        eckSimStep F p.1 p.2.1 p.2.2)
        (encHandlerCall (encECKSimCtx Fp) (encFinEnum ECKOp) encECKSimState)
        (encProd encBits encECKSimState)).isPPTOn
  let freshConcat (p : ECKSimCtx Fp × List Bool) : List Bool :=
    eckCtxShareA Fp p.1 ++ eckCtxShareB Fp p.1 ++
      eckCtxAliceKey Fp p.1 (decECKSharePair.decode p.2) ++
      eckCtxBobKey Fp p.1 (decECKSharePair.decode p.2) ++
      eckCtxEphA p.1 ++ eckCtxEphB p.1 ++ p.2
  have hFresh : ComputableInPolyTime freshConcat (encProd (encECKSimCtx Fp) encBits) encBits := by
    realize_ppt [freshConcat]
  obtain ⟨c, d, hCap⟩ := hFresh.isPPTOn.length_le
  let growth (ctx : ECKSimCtx Fp) (req : List Bool) : ℕ :=
    4 * (c * ((encProd (encECKSimCtx Fp) encBits (ctx, req)).length + 1) ^ d)
  exact IsOraclePPT.run_interpret_preprocess_of_bounded_growth hadv
    (prepare := fun ctx : ECKSimCtx Fp => (ctx.n, [])) (by realize_ppt) hhandler
    (initial := fun _ : ECKSimCtx Fp => ({} : ECKSimState)) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial)
    (growth := growth) (by
      dsimp only [growth]
      growth_poly) (by
      intro ctx ⟨op, req⟩ ds _ res hres
      supp_cases hres
      refine ⟨trivial, ?_⟩
      have hLen : (freshConcat (ctx, req)).length ≤
          c * ((encProd (encECKSimCtx Fp) encBits (ctx, req)).length + 1) ^ d := by
        simpa only [encBits_apply] using hCap (ctx, req) (freshConcat (ctx, req)) (by simp)
      simp only [freshConcat, List.length_append, Fp] at hLen
      dsimp only [growth, Fp]
      have hStateLen : ∀ s : ECKSimState, (encECKSimState s).length =
          4 * (s.st.aliceEph.length + s.st.aliceShare.length + s.st.alicePeerShare.length +
            s.st.aliceKey.length + s.st.bobEph.length + s.st.bobPeerShare.length +
            s.st.bobShare.length + s.st.bobKey.length) + 68 := fun s => by
        have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
        simp only [encECKSimState_apply, encECKState_apply, length_encProd, encBits_apply, hb,
          length_encRole]
        omega
      cases op
      all_goals simp only [eckSimStep, beq_iff_eq, reduceCtorEq, ↓reduceIte]
      all_goals split_ifs
      all_goals
        simp only [hStateLen]
        omega)

/-! ### Presampled challenger and lazy DDH simulator -/

/-- Eight raw exponents `(a₁, a₂, b₁, b₂, x₁, x₂, y₁, y₂)` for a single `splitDH` run. -/
structure ECKExps where
  /-- Alice's first static secret exponent. -/
  a₁ : ℕ
  /-- Alice's second static secret exponent. -/
  a₂ : ℕ
  /-- Bob's first static secret exponent. -/
  b₁ : ℕ
  /-- Bob's second static secret exponent. -/
  b₂ : ℕ
  /-- Alice's first ephemeral secret exponent. -/
  x₁ : ℕ
  /-- Alice's second ephemeral secret exponent. -/
  x₂ : ℕ
  /-- Bob's first ephemeral secret exponent. -/
  y₁ : ℕ
  /-- Bob's second ephemeral secret exponent. -/
  y₂ : ℕ

/-- Map `(slot, u, v, e0..e5)` to the 8 `splitDH` exponents with `(u, v)` in `slot`'s DDH pair. -/
def eckSlotExps (slot : Fin 4) (u v e0 e1 e2 e3 e4 e5 : ℕ) : ECKExps :=
  match slot with
  | ⟨0, _⟩ => ⟨u, e0, v, e1, e2, e3, e4, e5⟩
  | ⟨1, _⟩ => ⟨e0, e1, e2, v, u, e3, e4, e5⟩
  | ⟨2, _⟩ => ⟨e0, u, e1, e2, e3, e4, v, e5⟩
  | ⟨3, _⟩ => ⟨e0, e1, e2, e3, e4, u, e5, v⟩

/-- Presampled eCK challenger parameterized by static exponents `(a₁, a₂, b₁, b₂)`, ephemeral
exponent-pair laws `(dx, dy)`, ideal key exponent law `dKey`, and `ideal` flag. -/
noncomputable def eckPreChallenger (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a₁ a₂ b₁ b₂ : ℕ) (dx dy : PMF (ℕ × ℕ)) (dKey : PMF (ZMod (F.order d))) (ideal : Bool) :
    ECKOp × List Bool → StateT ECKState PMF (List Bool) :=
  fun (op, req) s =>
    let Fp := F.toPrimeOrderGroupFamily
    let g := F.encode d (F.generator d)
    let pkA := encECKSharePair ⟨F.smul (d, a₁, g), F.smul (d, a₂, g)⟩
    let pkB := encECKSharePair ⟨F.smul (d, b₁, g), F.smul (d, b₂, g)⟩
    match op with
    | .getParams => PMF.pure (encAKEPublic Fp.Desc Fp.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      if s.aliceInit then PMF.pure ([], s)
      else
        dx.map fun (x₁, x₂) =>
          let shA := encECKSharePair ⟨F.smul (d, x₁, g), F.smul (d, x₂, g)⟩
          (shA, { s with aliceInit := true, aliceEph := encECKExpPair ⟨x₁, x₂⟩, aliceShare := shA })
    | .sendRespond =>
      if s.bobResponded then PMF.pure (encRespondReply ⟨[], false⟩, s)
      else if eckValidSharePair F d req then
        let shA := decECKSharePair.decode req
        dy.map fun (y₁, y₂) =>
          let shB := encECKSharePair ⟨F.smul (d, y₁, g), F.smul (d, y₂, g)⟩
          let keyB := combineFour Fp d
            (F.smul (d, b₁, F.smul (d, a₁, g))) (F.smul (d, b₂, shA.fst))
            (F.smul (d, y₁, F.smul (d, a₂, g))) (F.smul (d, y₂, shA.snd))
          (encRespondReply ⟨shB, true⟩,
            { s with
              bobResponded := true
              bobEph := encECKExpPair ⟨y₁, y₂⟩
              bobPeerShare := req
              bobShare := shB
              bobKey := keyB })
      else PMF.pure (encRespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      if !s.aliceInit || s.aliceFinished then PMF.pure (encBool false, s)
      else if eckValidSharePair F d req then
        let shB := decECKSharePair.decode req
        let ephAp := decECKExpPair.decode s.aliceEph
        let keyA := combineFour Fp d
          (F.smul (d, a₁, F.smul (d, b₁, g))) (F.smul (d, ephAp.exp1, F.smul (d, b₂, g)))
          (F.smul (d, a₂, shB.fst)) (F.smul (d, ephAp.exp2, shB.snd))
        PMF.pure (encBool true,
          { s with aliceFinished := true, alicePeerShare := req, aliceKey := keyA })
      else PMF.pure (encBool false, s)
    | .corrupt =>
      match decRole.decode req with
      | .left => PMF.pure (encECKExpPair ⟨a₁, a₂⟩, { s with corruptA := true })
      | .right => PMF.pure (encECKExpPair ⟨b₁, b₂⟩, { s with corruptB := true })
    | .ephemeralReveal =>
      match decRole.decode req with
      | .left =>
        if s.aliceInit then PMF.pure (s.aliceEph, { s with ephRevealA := true })
        else PMF.pure ([], s)
      | .right =>
        if s.bobResponded then PMF.pure (s.bobEph, { s with ephRevealB := true })
        else PMF.pure ([], s)
    | .test =>
      if s.tested then PMF.pure ([], s)
      else
        let r := decRole.decode req
        if eckRoleReady s r then
          let s' := { s with tested := true, testRole := r }
          if ideal then dKey.map fun γ =>
            (encSilentOption encBits (some (F.encode d (γ • F.generator d))), s')
          else PMF.pure (encSilentOption encBits (some (eckRoleKey s r)), s')
        else PMF.pure ([], s)

/-- Lazy variant of `eckSimStep` that defers reading the DDH challenge exponent `w ← dW` until
the single `test` query, delegating all non-`test` queries to `eckSimStep` with stripped keys. -/
noncomputable def eckSimLazyHandler (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ)
    (dW : PMF (ZMod (F.order d))) : ECKOp × List Bool → StateT ECKSimState PMF (List Bool) :=
  fun (op, req) ds =>
    if ds.aborted then PMF.pure ([], ds)
    else
      let Fp := F.toPrimeOrderGroupFamily
      let mkCtx (wWord : List Bool) : ECKSimCtx Fp :=
        ⟨n, d, slot, uWord, vWord, wWord, e0, e1, e2, e3, e4, e5⟩
      let c0 := mkCtx []
      if op == .test then
        if ds.st.tested then PMF.pure ([], ds)
        else
          let r := decRole.decode req
          if eckRoleReady ds.st r then
            if eckAllowsCorrupt slot (flipRole r) &&
                !(eckRolePeerShare ds.st r == eckCtxExpectedPeerShare Fp c0 r) then
              PMF.pure ([], { ds with aborted := true })
            else
              dW.map fun wExp =>
                let k := eckCtxRoleKey Fp (mkCtx (F.encode d (wExp • F.generator d))) r
                  (decECKSharePair.decode (eckRolePeerShare ds.st r))
                (encSilentOption encBits (some k),
                  { ds with st := { ds.st with tested := true, testRole := r } })
          else PMF.pure ([], ds)
      else
        let res := eckSimStep F c0 (op, req) ds
        PMF.pure (res.1, eckStripKeys res.2)

/-- `eckChallenger` for `splitDH F` equals `eckPreChallenger` with on-the-fly `sampleNonzeroExp`
pairs whenever the static exponents are nonzero modulo `F.order d`. -/
private theorem eckPreChallenger_eq_eckChallenger (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (a₁ a₂ b₁ b₂ : ℕ) (ideal : Bool)
    (ha₁ : (a₁ : ZMod (F.order d)) ≠ 0) (ha₂ : (a₂ : ZMod (F.order d)) ≠ 0)
    (hb₁ : (b₁ : ZMod (F.order d)) ≠ 0) (hb₂ : (b₂ : ZMod (F.order d)) ≠ 0) :
    let Fp := F.toPrimeOrderGroupFamily
    let g := F.encode d (F.generator d)
    let pkA := encECKSharePair ⟨F.smul (d, a₁, g), F.smul (d, a₂, g)⟩
    let skA := encECKExpPair ⟨a₁, a₂⟩
    let pkB := encECKSharePair ⟨F.smul (d, b₁, g), F.smul (d, b₂, g)⟩
    let skB := encECKExpPair ⟨b₁, b₂⟩
    let dPair : PMF (ℕ × ℕ) :=
      (ProbComp.eval (Fp.sampleNonzeroExp n d)).bind fun e1 =>
        (ProbComp.eval (Fp.sampleNonzeroExp n d)).map fun e2 => (e1, e2)
    eckChallenger Fp (splitDH F) n d pkA skA pkB skB ideal =
      eckPreChallenger F d a₁ a₂ b₁ b₂ dPair dPair
        (PMF.uniformOfFintype (ZMod (F.order d))) ideal := by
  intro Fp g pkA skA pkB skB dPair
  have hPkA : eckValidSharePair F d pkA = true := eckValidSharePair_enc_smul_generator F d ha₁ ha₂
  have hPkB : eckValidSharePair F d pkB = true := eckValidSharePair_enc_smul_generator F d hb₁ hb₂
  funext ⟨op, req⟩ s
  cases op with
  | getParams | corrupt | ephemeralReveal => rfl
  | sendInit =>
    simp only [eckChallenger, eckPreChallenger, splitDH, dPair, Fp, ProbComp.eval_bind,
      ProbComp.eval_pure]
    split_ifs
    · rfl
    · simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, decECKExpPair.decode_enc]
  | sendRespond =>
    simp only [eckChallenger, eckPreChallenger, splitDH, dPair, Fp, hPkA, Bool.true_and]
    cases s.bobResponded <;> try rfl
    by_cases hv : eckValidSharePair F d req = true
    · simp only [hv, pkA, skB, g, Bool.false_eq_true, ↓reduceIte, decECKSharePair.decode_enc,
        decECKExpPair.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def, PMF.bind_const]
  | sendFinish =>
    simp only [eckChallenger, eckPreChallenger, splitDH, hPkB, Bool.true_and]
    cases (!s.aliceInit || s.aliceFinished) <;> try rfl
    by_cases hv : eckValidSharePair F d req = true
    · simp only [hv, pkB, skA, g, Bool.false_eq_true, ↓reduceIte, decECKSharePair.decode_enc,
        decECKExpPair.decode_enc]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  | test =>
    simp only [eckChallenger, eckPreChallenger, splitDH, Fp]
    cases s.tested <;> try rfl
    cases decRole.decode req <;>
      (simp only [eckRoleReady, eckRoleKey, Bool.false_eq_true, ↓reduceIte]
       split_ifs <;> simp_all [PMF.map_comp, Function.comp_def])

/-- Structural invariant of reachable states of `eckPreChallenger` with fixed ephemeral keys. -/
private structure ECKPreInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ex : ECKExps)
    (s : ECKState) : Prop where
  /-- Once initialized, `aliceShare` matches `(ex.x₁, ex.x₂)`. -/
  aliceShare_eq : s.aliceInit = true → s.aliceShare =
    encECKSharePair ⟨F.smul (d, ex.x₁, F.encode d (F.generator d)),
      F.smul (d, ex.x₂, F.encode d (F.generator d))⟩
  /-- Once initialized, `aliceEph` encodes `(ex.x₁, ex.x₂)`. -/
  aliceEph_eq : s.aliceInit = true → s.aliceEph = encECKExpPair ⟨ex.x₁, ex.x₂⟩
  /-- Once Bob responds, `bobShare` matches `(ex.y₁, ex.y₂)`. -/
  bobShare_eq : s.bobResponded = true → s.bobShare =
    encECKSharePair ⟨F.smul (d, ex.y₁, F.encode d (F.generator d)),
      F.smul (d, ex.y₂, F.encode d (F.generator d))⟩
  /-- Once Bob responds, `bobEph` encodes `(ex.y₁, ex.y₂)`. -/
  bobEph_eq : s.bobResponded = true → s.bobEph = encECKExpPair ⟨ex.y₁, ex.y₂⟩
  /-- Once Bob responds, the first component of `bobPeerShare` is a valid group element. -/
  bobPeer_fst : s.bobResponded = true →
    F.isElem (d, (decECKSharePair.decode s.bobPeerShare).fst) = true
  /-- Once Bob responds, the second component of `bobPeerShare` is a valid group element. -/
  bobPeer_snd : s.bobResponded = true →
    F.isElem (d, (decECKSharePair.decode s.bobPeerShare).snd) = true
  /-- Once Bob responds, `bobKey` equals the 4-term `splitDH` combination under `ex`. -/
  bobKey_eq : s.bobResponded = true →
    s.bobKey = combineFour F.toPrimeOrderGroupFamily d
      (F.smul (d, ex.b₁, F.smul (d, ex.a₁, F.encode d (F.generator d))))
      (F.smul (d, ex.b₂, (decECKSharePair.decode s.bobPeerShare).fst))
      (F.smul (d, ex.y₁, F.smul (d, ex.a₂, F.encode d (F.generator d))))
      (F.smul (d, ex.y₂, (decECKSharePair.decode s.bobPeerShare).snd))
  /-- Once Alice finishes, the first component of `alicePeerShare` is a valid group element. -/
  alicePeer_fst : s.aliceFinished = true →
    F.isElem (d, (decECKSharePair.decode s.alicePeerShare).fst) = true
  /-- Once Alice finishes, the second component of `alicePeerShare` is a valid group element. -/
  alicePeer_snd : s.aliceFinished = true →
    F.isElem (d, (decECKSharePair.decode s.alicePeerShare).snd) = true
  /-- Once Alice finishes, `aliceKey` equals the 4-term `splitDH` combination under `ex`. -/
  aliceKey_eq : s.aliceFinished = true →
    s.aliceKey = combineFour F.toPrimeOrderGroupFamily d
      (F.smul (d, ex.a₁, F.smul (d, ex.b₁, F.encode d (F.generator d))))
      (F.smul (d, ex.x₁, F.smul (d, ex.b₂, F.encode d (F.generator d))))
      (F.smul (d, ex.a₂, (decECKSharePair.decode s.alicePeerShare).fst))
      (F.smul (d, ex.x₂, (decECKSharePair.decode s.alicePeerShare).snd))

/-- Setting `tested := true` and `testRole := r` preserves `ECKPreInv`. -/
private theorem ECKPreInv.with_tested {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {ex : ECKExps} {s : ECKState} (h : ECKPreInv F d ex s) (r : Role) :
    ECKPreInv F d ex { s with tested := true, testRole := r } :=
  ⟨h.aliceShare_eq, h.aliceEph_eq, h.bobShare_eq, h.bobEph_eq, h.bobPeer_fst, h.bobPeer_snd,
    h.bobKey_eq, h.alicePeer_fst, h.alicePeer_snd, h.aliceKey_eq⟩

/-- `ECKPreInv` is preserved by every transition of `eckPreChallenger` with pure ephemeral draws. -/
private theorem eckPreChallenger_inv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ex : ECKExps) (dKey : PMF (ZMod (F.order d))) (ideal : Bool) {op : ECKOp} {req : List Bool}
    {s s' : ECKState} {a : List Bool} (hinv : ECKPreInv F d ex s)
    (hm : (a, s') ∈ (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
      (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dKey ideal (op, req) s).support) :
    ECKPreInv F d ex s' := by
  cases op <;> simp only [eckPreChallenger] at hm
  all_goals try (cases hro : decRole.decode req <;> simp only [hro] at hm)
  all_goals try split_ifs at hm
  all_goals supp_cases hm
  all_goals
    exact ⟨by simp_all [hinv.aliceShare_eq], by simp_all [hinv.aliceEph_eq],
      by simp_all [hinv.bobShare_eq], by simp_all [hinv.bobEph_eq],
      by simp_all [eckValidSharePair, hinv.bobPeer_fst],
      by simp_all [eckValidSharePair, hinv.bobPeer_snd],
      by simp_all [hinv.bobKey_eq],
      by simp_all [eckValidSharePair, hinv.alicePeer_fst],
      by simp_all [eckValidSharePair, hinv.alicePeer_snd],
      by
        first
        | exact hinv.aliceKey_eq
        | intro _
          rw [hinv.aliceEph_eq (by simp_all), decECKExpPair.decode_enc]⟩

/-- Monotonicity and flag-stability summary of a single `eckPreChallenger` transition. -/
private structure ECKStepMono (op : ECKOp) (s s' : ECKState) : Prop where
  /-- Non-`sendInit` queries leave `aliceInit` and `aliceShare` unchanged. -/
  aliceInit_eq_of_ne : op ≠ .sendInit → s'.aliceInit = s.aliceInit ∧ s'.aliceShare = s.aliceShare
  /-- Non-`sendRespond` queries leave `bobResponded`, `bobShare`, and `bobPeerShare` unchanged. -/
  bobResponded_eq_of_ne : op ≠ .sendRespond →
    s'.bobResponded = s.bobResponded ∧ s'.bobShare = s.bobShare ∧ s'.bobPeerShare = s.bobPeerShare
  /-- `corruptA` is monotone. -/
  corruptA_mono : s.corruptA = true → s'.corruptA = true
  /-- `corruptB` is monotone. -/
  corruptB_mono : s.corruptB = true → s'.corruptB = true
  /-- `ephRevealA` is monotone. -/
  ephRevealA_mono : s.ephRevealA = true → s'.ephRevealA = true
  /-- `ephRevealB` is monotone. -/
  ephRevealB_mono : s.ephRevealB = true → s'.ephRevealB = true
  /-- Once tested, `tested` and `testRole` remain fixed. -/
  tested_mono : s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole
  /-- Once Alice finishes, `aliceFinished` and `alicePeerShare` remain fixed. -/
  aliceFinished_mono : s.aliceFinished = true →
    s'.aliceFinished = true ∧ s'.alicePeerShare = s.alicePeerShare
  /-- Once Alice initializes, `aliceInit` and `aliceShare` remain fixed. -/
  aliceInit_mono : s.aliceInit = true → s'.aliceInit = true ∧ s'.aliceShare = s.aliceShare
  /-- Once Bob responds, `bobResponded`, `bobShare`, and `bobPeerShare` remain fixed. -/
  bobResponded_mono : s.bobResponded = true →
    s'.bobResponded = true ∧ s'.bobShare = s.bobShare ∧ s'.bobPeerShare = s.bobPeerShare

/-- Every transition in the support of `eckPreChallenger` satisfies `ECKStepMono`. -/
private theorem eckPreChallenger_mono (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a₁ a₂ b₁ b₂ : ℕ) (dx dy : PMF (ℕ × ℕ)) (dKey : PMF (ZMod (F.order d))) (ideal : Bool)
    {op : ECKOp} {req : List Bool} {s s' : ECKState} {a : List Bool}
    (hm : (a, s') ∈ (eckPreChallenger F d a₁ a₂ b₁ b₂ dx dy dKey ideal (op, req) s).support) :
    ECKStepMono op s s' := by
  cases op <;> simp only [eckPreChallenger] at hm
  all_goals try (cases hro : decRole.decode req <;> simp only [hro] at hm)
  all_goals try split_ifs at hm
  all_goals supp_cases hm
  all_goals exact ⟨by simp_all, by simp_all, by simp_all, by simp_all, by simp_all, by simp_all,
    by simp_all, by simp_all, by simp_all, by simp_all⟩

/-- Presample both ephemeral exponent pairs `(dx, dy)` outside `eckPreChallenger`. -/
private theorem eckPreChallenger_presample_xy (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a₁ a₂ b₁ b₂ : ℕ) (dx dy : PMF (ℕ × ℕ)) (dKey : PMF (ZMod (F.order d))) (ideal : Bool)
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith (eckPreChallenger F d a₁ a₂ b₁ b₂ dx dy dKey ideal) prog {} =
      dx.bind fun xy₁ => dy.bind fun xy₂ =>
        ProbOracleComp.runWith
          (eckPreChallenger F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) (PMF.pure xy₂) dKey ideal) prog {} := by
  rw [ProbOracleComp.runWith_presample_once
    (fun dx' => eckPreChallenger F d a₁ a₂ b₁ b₂ dx' dy dKey ideal) dx (·.aliceInit = true)
    (fun _ _ ⟨op, _⟩ s h => by cases op <;> simp [eckPreChallenger, h])
    (fun dx' _ _ h _ _ hm =>
      ((eckPreChallenger_mono F d a₁ a₂ b₁ b₂ dx' dy dKey ideal hm).aliceInit_mono h).1)
    (fun ⟨op, _⟩ s hnd => by
      by_cases hop : op = .sendInit
      · subst hop
        exact Or.inr ⟨by simp [eckPreChallenger, ite_eq_right hnd, PMF.map, Function.comp_def],
          fun _ _ _ hm => by simp_all [eckPreChallenger]⟩
      · exact Or.inl ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | rfl, fun _ _ hm =>
          ((eckPreChallenger_mono F d a₁ a₂ b₁ b₂ dx dy dKey ideal hm).aliceInit_eq_of_ne
            hop).1.symm ▸ hnd⟩)
    prog {} (by simp)]
  refine congrArg (PMF.bind dx) (funext fun xy₁ => ProbOracleComp.runWith_presample_once
    (fun dy' => eckPreChallenger F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) dy' dKey ideal)
    dy (·.bobResponded = true) (fun _ _ ⟨op, _⟩ s h => by cases op <;> simp [eckPreChallenger, h])
    (fun dy' _ _ h _ _ hm => ((eckPreChallenger_mono F d a₁ a₂ b₁ b₂
      (PMF.pure xy₁) dy' dKey ideal hm).bobResponded_mono h).1)
    (fun ⟨op, req⟩ s hnd => by
      by_cases hop : op = .sendRespond
      · subst hop
        by_cases hv : eckValidSharePair F d req = true
        · exact Or.inr ⟨by simp [eckPreChallenger, ite_eq_right hnd, hv, PMF.map,
            Function.comp_def], fun _ _ _ hm => by simp_all [eckPreChallenger]⟩
        · exact Or.inl ⟨fun _ _ => by simp [eckPreChallenger, ite_eq_right hv],
            fun _ _ hm => by simp_all [eckPreChallenger]⟩
      · exact Or.inl ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | rfl, fun _ _ hm =>
          ((eckPreChallenger_mono F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) dy dKey ideal
            hm).bobResponded_eq_of_ne hop).1.symm ▸ hnd⟩)
    prog {} (by simp))

/-- Equivalence between eager `eckSimStep` and lazy `eckSimLazyHandler` when `wExp` is fixed. -/
theorem eckSimStep_eq_lazy (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ) (wExp : ZMod (F.order d))
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    let ctx : ECKSimCtx Fp :=
      ⟨n, d, slot, uWord, vWord, F.encode d (wExp • F.generator d), e0, e1, e2, e3, e4, e5⟩
    (ProbOracleComp.runWith (fun q ds => PMF.pure (eckSimStep F ctx q ds)) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) =
    (ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp)) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) := by
  intro Fp ctx
  let c0 : ECKSimCtx Fp := ⟨n, d, slot, uWord, vWord, [], e0, e1, e2, e3, e4, e5⟩
  let inv (ds : ECKSimState) : Prop :=
    (ds.st.aliceFinished = true →
      ds.st.aliceKey = eckCtxAliceKey Fp ctx (decECKSharePair.decode ds.st.alicePeerShare)) ∧
    (ds.st.bobResponded = true →
      ds.st.bobKey = eckCtxBobKey Fp ctx (decECKSharePair.decode ds.st.bobPeerShare))
  obtain ⟨hPkA, hPkB, hShA, hShB⟩ :
      eckCtxPkA Fp ctx = eckCtxPkA Fp c0 ∧ eckCtxPkB Fp ctx = eckCtxPkB Fp c0 ∧
      eckCtxShareA Fp ctx = eckCtxShareA Fp c0 ∧ eckCtxShareB Fp ctx = eckCtxShareB Fp c0 := by
    fin_cases slot <;> exact ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [Fp, ctx, c0] at hPkA hPkB hShA hShB
  have hSim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q ds => PMF.pure (eckSimStep F ctx q ds))
    (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp))
    eckStripKeys inv
    (fun ⟨op, req⟩ ds ⟨hKA, hKB⟩ a ds' hm => by
      have hds : ds' = (eckSimStep F ctx (op, req) ds).2 := by
        supp_cases hm
        exact congrArg Prod.snd hm
      rw [hds]
      cases op
      all_goals simp only [eckSimStep, beq_iff_eq, reduceCtorEq, ↓reduceIte]
      all_goals split_ifs
      all_goals exact ⟨fun h => by first | rfl | exact hKA h,
        fun h => by first | rfl | exact hKB h⟩)
    (fun ⟨op, req⟩ ds ⟨hKA, hKB⟩ => by
      rcases ds with ⟨st, hab⟩
      cases hab with
      | true => simp [eckSimStep, eckSimLazyHandler, eckStripKeys]
      | false =>
        cases op
        case test =>
          change (PMF.pure (eckSimStep F ctx (.test, req) { st := st })).map
              (fun (a, s') => (a, eckStripKeys s')) =
            eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp) (.test, req)
              { st := { st with aliceKey := [], bobKey := [] } }
          simp only [eckSimStep, eckSimLazyHandler, beq_iff_eq, reduceCtorEq,
            Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          cases ht : st.tested with
          | true => simp [ht, eckStripKeys]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hro : decRole.decode req <;>
              (simp only [eckRoleReady, eckRolePeerShare, eckCtxExpectedPeerShare, eckCtxRoleKey,
                 flipRole, reduceCtorEq, ↓reduceIte]
               dsimp only [Fp, ctx]
               try rw [hShA]
               try rw [hShB]
               split_ifs with h1 h2
               · simp [eckStripKeys, ht, h1, h2]
               · simp only [h1, h2, ↓reduceIte, eckStripKeys]
                 refine congrArg PMF.pure (Prod.ext ?_ rfl)
                 exact congrArg (fun k => encSilentOption encBits (some k))
                   (by first | exact hKA h1 | exact hKB h1)
               · simp [eckStripKeys, ht, h1])
        all_goals
          change (PMF.pure (eckSimStep F ctx (_, req) { st := st })).map
              (fun (a, s') => (a, eckStripKeys s')) =
            eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp) (_, req)
              { st := { st with aliceKey := [], bobKey := [] } }
          simp only [eckSimStep, eckSimLazyHandler, beq_iff_eq, reduceCtorEq, Bool.false_eq_true,
            ↓reduceIte, PMF.pure_map]
          dsimp only [Fp, ctx]
          try rw [hPkA, hPkB]
          try rw [hShA]
          try rw [hShB]
          try split_ifs
          all_goals rfl)
    prog {} ⟨by simp, by simp⟩
  have hPost := congrArg (PMF.map fun out : Bool × ECKSimState =>
    out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
      (eckSlot out.2.st == slot)) hSim
  simpa only [PMF.map_comp, Function.comp_def, eckStripKeys, eckFreshBool, eckSlot] using hPost

/-- Presample the lazy DDH challenge exponent `wExp ← dW` outside `eckSimLazyHandler`. -/
theorem eckSimLazy_presample_w (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ)
    (dW : PMF (ZMod (F.order d)))
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW) prog {} =
    dW.bind fun wExp =>
      ProbOracleComp.runWith
        (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp)) prog {} := by
  have hNonTest (dW' : PMF (ZMod (F.order d))) (op : ECKOp) (req : List Bool)
      (ds : ECKSimState) (a : List Bool) (ds' : ECKSimState) (hne : op ≠ .test)
      (hm : (a, ds') ∈
        (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW' (op, req) ds).support) :
      ds'.st.tested = ds.st.tested := by
    simp only [eckSimLazyHandler, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hm
    split_ifs at hm
    · supp_cases hm
      rfl
    · supp_cases hm
      cases op
      all_goals try exact (hne rfl).elim
      all_goals simp only [eckSimStep, eckStripKeys, beq_iff_eq, reduceCtorEq, ↓reduceIte]
      all_goals split_ifs <;> rfl
  refine ProbOracleComp.runWith_presample_once
    (fun dW' => eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW')
    dW (fun ds => ds.st.tested = true)
    (fun _ _ ⟨op, _⟩ ds ht => by
      simp only [eckSimLazyHandler]
      split_ifs <;> simp_all)
    (fun dW' ⟨op, req⟩ ds ht a ds' hm => by
      by_cases hop : op = .test
      · subst hop
        simp only [eckSimLazyHandler, beq_self_eq_true, ↓reduceIte, ht] at hm
        split_ifs at hm
        all_goals
          supp_cases hm
          exact ht
      · rw [hNonTest dW' op req ds a ds' hop hm]
        exact ht)
    (fun ⟨op, req⟩ ds hnt => by
      by_cases hab : ds.aborted = true
      · left
        refine ⟨fun _ _ => by simp [eckSimLazyHandler, hab], fun a ds' hm => ?_⟩
        simp only [eckSimLazyHandler, hab, ↓reduceIte] at hm
        supp_cases hm
        exact hnt
      · by_cases hop : op = .test
        · subst hop
          simp only [eckSimLazyHandler, ite_eq_right hab, beq_self_eq_true, ↓reduceIte,
            ite_eq_right hnt]
          split_ifs with h1 h2
          · left
            refine ⟨fun _ _ => rfl, fun a ds' hm => ?_⟩
            supp_cases hm
            exact hnt
          · right
            refine ⟨by simp [PMF.map, Function.comp_def], fun wExp a ds' hm => ?_⟩
            simp only [PMF.pure_map] at hm
            supp_cases hm
            rfl
          · left
            refine ⟨fun _ _ => rfl, fun a ds' hm => ?_⟩
            supp_cases hm
            exact hnt
        · left
          refine ⟨fun _ _ => by simp [eckSimLazyHandler, ite_eq_right hab, beq_false_of_ne hop],
            fun a ds' hm => ?_⟩
          rw [hNonTest dW op req ds a ds' hop hm]
          exact hnt)
    prog {} (by simp)

/-- Uniform group-shift invariance: replacing the DDH challenge word `wWord` by a uniform group
element makes `eckCtxRoleKey` uniformly distributed for every slot and role on valid peer shares.
-/
private theorem map_eckCtxKey_uniform {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {slot : Fin 4} {uWord vWord : List Bool} {e0 e1 e2 e3 e4 e5 : ℕ}
    {ex : ECKExps} {s : ECKState} (r : Role) (hinv : ECKPreInv F d ex s)
    (hrdy : eckRoleReady s r = true) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun γ =>
      eckCtxRoleKey F.toPrimeOrderGroupFamily
        ⟨n, d, slot, uWord, vWord, F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩ r
        (decECKSharePair.decode (eckRolePeerShare s r))) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun γ =>
        F.encode d (γ • F.generator d)) := by
  have hE : F.isElem (d, (decECKSharePair.decode (eckRolePeerShare s r)).fst) = true ∧
      F.isElem (d, (decECKSharePair.decode (eckRolePeerShare s r)).snd) = true := by
    cases r <;> simp_all [eckRoleReady, eckRolePeerShare, hinv.alicePeer_fst,
      hinv.alicePeer_snd, hinv.bobPeer_fst, hinv.bobPeer_snd]
  obtain ⟨p1, _, hp1⟩ := F.exists_decode_eq_some_of_isElem hE.1
  obtain ⟨p2, _, hp2⟩ := F.exists_decode_eq_some_of_isElem hE.2
  have hS (f : ZMod (F.order d) → F.Carrier d) (hf : ∀ γ, f γ = γ • F.generator d + f 0) :=
    (congrArg (PMF.map · _) (funext fun γ => congrArg (F.encode d) (hf γ))).trans
      (F.toPrimeOrderGroupFamily.uniform_smul_generator_add d (f 0) (PMF.pure ∘ F.encode d))
  cases r <;> fin_cases slot <;>
    simp only [eckCtxRoleKey, eckCtxAliceKey, eckCtxBobKey, combineFour, ← hp1, ← hp2,
      F.smul_encode, F.add_encode] <;>
    exact hS _ fun γ => by module

/-- Algebraic agreement of `eckSlotExps` public keys, shares, static keys, and ephemeral words
with `ECKSimCtx`. -/
private theorem eckSlotExps_ctx_eq (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (e0 e1 e2 e3 e4 e5 : ℕ) (α β : ZMod (F.order d)) :
    let Fp := F.toPrimeOrderGroupFamily
    let ex := eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5
    let c0 : ECKSimCtx Fp :=
      ⟨n, d, slot, F.encode d (α • F.generator d), F.encode d (β • F.generator d), [],
        e0, e1, e2, e3, e4, e5⟩
    let g := F.encode d (F.generator d)
    encECKSharePair ⟨F.smul (d, ex.a₁, g), F.smul (d, ex.a₂, g)⟩ = eckCtxPkA Fp c0 ∧
    encECKSharePair ⟨F.smul (d, ex.b₁, g), F.smul (d, ex.b₂, g)⟩ = eckCtxPkB Fp c0 ∧
    encECKSharePair ⟨F.smul (d, ex.x₁, g), F.smul (d, ex.x₂, g)⟩ = eckCtxShareA Fp c0 ∧
    encECKSharePair ⟨F.smul (d, ex.y₁, g), F.smul (d, ex.y₂, g)⟩ = eckCtxShareB Fp c0 ∧
    eckCtxEphA c0 = (if eckAllowsCorrupt slot .left then [] else encECKExpPair ⟨ex.x₁, ex.x₂⟩) ∧
    eckCtxEphB c0 = (if eckAllowsCorrupt slot .right then [] else encECKExpPair ⟨ex.y₁, ex.y₂⟩) ∧
    (eckAllowsCorrupt slot .left = true → eckCtxSkA c0 = encECKExpPair ⟨ex.a₁, ex.a₂⟩) ∧
    (eckAllowsCorrupt slot .right = true → eckCtxSkB c0 = encECKExpPair ⟨ex.b₁, ex.b₂⟩) := by
  fin_cases slot <;>
    simp [eckSlotExps, eckCtxPkA, eckCtxPkB, eckCtxShareA, eckCtxShareB, eckCtxEphA, eckCtxEphB,
      eckCtxSkA, eckCtxSkB, eckAllowsCorrupt, F.smul_encode]

/-- Under `ECKPreInv` for `eckSlotExps`, `eckRoleKey s r` matches `eckCtxRoleKey` with
`wWord = (α * β) • g` whenever the peer share matches when `eckAllowsCorrupt slot (flipRole r)`
holds. -/
private theorem ECKPreInv.roleKey_eq {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {slot : Fin 4} {e0 e1 e2 e3 e4 e5 : ℕ} {α β : ZMod (F.order d)} {s : ECKState}
    (h : ECKPreInv F d (eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5) s) (r : Role)
    (hrdy : eckRoleReady s r = true)
    (hm : eckAllowsCorrupt slot (flipRole r) = true →
      eckRolePeerShare s r = eckCtxExpectedPeerShare F.toPrimeOrderGroupFamily
        ⟨n, d, slot, F.encode d (α • F.generator d), F.encode d (β • F.generator d), [],
          e0, e1, e2, e3, e4, e5⟩ r) :
    eckRoleKey s r = eckCtxRoleKey F.toPrimeOrderGroupFamily
      ⟨n, d, slot, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
        F.encode d ((α * β) • F.generator d), e0, e1, e2, e3, e4, e5⟩ r
      (decECKSharePair.decode (eckRolePeerShare s r)) := by
  have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
  cases r <;> rcases hsl with rfl | rfl | rfl | rfl
  all_goals
    simp only [eckRoleKey, eckRoleReady] at hrdy ⊢
    first | rw [h.aliceKey_eq hrdy] | rw [h.bobKey_eq hrdy]
    simp only [eckCtxExpectedPeerShare, eckCtxRoleKey, eckCtxAliceKey, eckCtxBobKey,
      eckRolePeerShare, eckAllowsCorrupt, flipRole, eckSlotExps, Fin.reduceBEq, Bool.or_false,
      Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    try rw [hm trivial]
    simp only [eckCtxShareA, eckCtxShareB, Fin.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      decECKSharePair.decode_enc, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]

/-- Presample static and ephemeral exponents of `splitDH` and permute them into `slot`'s order
`(e0, e1, e2, e3, e4, e5, u, v)`. -/
theorem eckChallenger_eq_presample_slot (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (ideal : Bool)
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    let dS := ProbComp.eval (Fp.sampleNonzeroExp n d)
    ((ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkA, skA) =>
      (ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkB, skB) =>
        ProbOracleComp.runWith (eckChallenger Fp (splitDH F) n d pkA skA pkB skB ideal) prog {}) =
    dS.bind fun e0 => dS.bind fun e1 => dS.bind fun e2 => dS.bind fun e3 =>
      dS.bind fun e4 => dS.bind fun e5 => dS.bind fun u => dS.bind fun v =>
        let ex := eckSlotExps slot u v e0 e1 e2 e3 e4 e5
        ProbOracleComp.runWith
          (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
            (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂))
            (PMF.uniformOfFintype (ZMod (F.order d))) ideal) prog {} := by
  intro Fp dS
  have hKG : ProbComp.eval ((splitDH F).staticKeyGen n d) =
      dS.bind fun s₁ => dS.bind fun s₂ =>
        PMF.pure (encECKSharePair ⟨F.smul (d, s₁, F.encode d (F.generator d)),
          F.smul (d, s₂, F.encode d (F.generator d))⟩, encECKExpPair ⟨s₁, s₂⟩) := by
    simp only [splitDH, dS, Fp, ProbComp.eval_bind, ProbComp.eval_pure]
  have hP (a₁ a₂ b₁ b₂ : ℕ) :=
    eckPreChallenger_presample_xy F d a₁ a₂ b₁ b₂
      (dS.bind fun e₁ => dS.map fun e₂ => (e₁, e₂))
      (dS.bind fun e₁ => dS.map fun e₂ => (e₁, e₂))
      (PMF.uniformOfFintype (ZMod (F.order d))) ideal prog
  simp only [hKG, PMF.bind_bind, PMF.pure_bind]
  rw [show (dS.bind fun a₁ => dS.bind fun a₂ => dS.bind fun b₁ => dS.bind fun b₂ =>
        ProbOracleComp.runWith (eckChallenger Fp (splitDH F) n d
          (encECKSharePair ⟨F.smul (d, a₁, F.encode d (F.generator d)),
            F.smul (d, a₂, F.encode d (F.generator d))⟩) (encECKExpPair ⟨a₁, a₂⟩)
          (encECKSharePair ⟨F.smul (d, b₁, F.encode d (F.generator d)),
            F.smul (d, b₂, F.encode d (F.generator d))⟩) (encECKExpPair ⟨b₁, b₂⟩)
          ideal) prog {}) =
      (dS.bind fun a₁ => dS.bind fun a₂ => dS.bind fun b₁ => dS.bind fun b₂ =>
        dS.bind fun x₁ => dS.bind fun x₂ => dS.bind fun y₁ => dS.bind fun y₂ =>
          ProbOracleComp.runWith (eckPreChallenger F d a₁ a₂ b₁ b₂
            (PMF.pure (x₁, x₂)) (PMF.pure (y₁, y₂))
            (PMF.uniformOfFintype (ZMod (F.order d))) ideal) prog {}) from
    PMF.bind_congr_on_support _ _ _ fun a₁ ha₁ => PMF.bind_congr_on_support _ _ _ fun a₂ ha₂ =>
      PMF.bind_congr_on_support _ _ _ fun b₁ hb₁ => PMF.bind_congr_on_support _ _ _ fun b₂ hb₂ => by
        rw [eckPreChallenger_eq_eckChallenger F n d a₁ a₂ b₁ b₂ ideal
          (Fp.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₁)
          (Fp.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₂)
          (Fp.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb₁)
          (Fp.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb₂), hP]
        simp only [pmf_norm, Function.comp_def]]
  fin_cases slot <;> dsimp only [eckSlotExps, dS, Fp]
  · pmf_hoist (occ := 15) (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d))
    pmf_swap with u e0
    pmf_hoist (occ := 12) (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d))
  · pmf_swap with e0 e1 e2
    pmf_hoist (occ := 3) (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d))
    pmf_swap with e3
    pmf_hoist (occ := 3) (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d))
    pmf_swap with e4
    pmf_swap
  · pmf_swap with e0
    pmf_hoist (occ := 13) (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d))
    pmf_swap with u e1 e2 e3 e4
    pmf_swap
  · pmf_swap with e0 e1 e2 e3 e4
    pmf_swap

/-! ### Per-slot coupling between presampled challenger and lazy DDH simulator -/

/-- State projection masking ephemeral keys embedded by `slot` and stripping derived keys. -/
private def eckMaskState (slot : Fin 4) (s : ECKState) : ECKState :=
  { s with
    aliceEph := if eckAllowsCorrupt slot .left then [] else s.aliceEph
    bobEph := if eckAllowsCorrupt slot .right then [] else s.bobEph
    aliceKey := []
    bobKey := [] }

/-- `eckMaskState` preserves `aliceInit`. -/
@[local simp] private theorem eckMaskState_aliceInit (slot : Fin 4) (s : ECKState) :
    (eckMaskState slot s).aliceInit = s.aliceInit := rfl

/-- `eckMaskState` preserves `bobResponded`. -/
@[local simp] private theorem eckMaskState_bobResponded (slot : Fin 4) (s : ECKState) :
    (eckMaskState slot s).bobResponded = s.bobResponded := rfl

/-- `eckMaskState` preserves `aliceFinished`. -/
@[local simp] private theorem eckMaskState_aliceFinished (slot : Fin 4) (s : ECKState) :
    (eckMaskState slot s).aliceFinished = s.aliceFinished := rfl

/-- `eckMaskState` preserves `tested`. -/
@[local simp] private theorem eckMaskState_tested (slot : Fin 4) (s : ECKState) :
    (eckMaskState slot s).tested = s.tested := rfl

/-- `eckMaskState` preserves `eckRoleReady`. -/
@[local simp] private theorem eckRoleReady_mask (slot : Fin 4) (s : ECKState) (r : Role) :
    eckRoleReady (eckMaskState slot s) r = eckRoleReady s r := by
  cases r <;> rfl

/-- `eckMaskState` preserves `eckRolePeerShare`. -/
@[local simp] private theorem eckRolePeerShare_mask (slot : Fin 4) (s : ECKState) (r : Role) :
    eckRolePeerShare (eckMaskState slot s) r = eckRolePeerShare s r := by
  cases r <;> rfl

/-- Bad-event predicate tracking queries that force either `eckSlot s ≠ slot` or
`eckFreshBool s = false` on the presampled challenger. -/
private def eckDeadFlag (Fp : PrimeOrderGroupFamily) (c0 : ECKSimCtx Fp)
    (s : ECKState) : Prop :=
  (s.corruptA = true ∧ eckAllowsCorrupt c0.slot .left = false) ∨
  (s.corruptB = true ∧ eckAllowsCorrupt c0.slot .right = false) ∨
  (s.ephRevealA = true ∧ eckAllowsCorrupt c0.slot .left = true) ∨
  (s.ephRevealB = true ∧ eckAllowsCorrupt c0.slot .right = true) ∨
  (s.tested = true ∧ eckRoleReady s s.testRole = true ∧
    eckAllowsCorrupt c0.slot (flipRole s.testRole) = true ∧
    eckRolePeerShare s s.testRole ≠ eckCtxExpectedPeerShare Fp c0 s.testRole)

/-- Any state satisfying `ECKPreInv` and `eckDeadFlag` has slot-filtered winning bit `false`. -/
private theorem eckDeadFlag_eq_false {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {slot : Fin 4} {e0 e1 e2 e3 e4 e5 : ℕ} {α β : ZMod (F.order d)} {b : Bool} {s : ECKState}
    (hinv : ECKPreInv F d (eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5) s)
    (hd : eckDeadFlag F.toPrimeOrderGroupFamily
      ⟨n, d, slot, F.encode d (α • F.generator d), F.encode d (β • F.generator d), [],
        e0, e1, e2, e3, e4, e5⟩ s) :
    (b && s.tested && eckFreshBool s && (eckSlot s == slot)) = false := by
  have := eckSlotExps_ctx_eq F n d slot e0 e1 e2 e3 e4 e5 α β
  by_cases hs : eckSlot s = slot
  · have : s.corruptA = eckAllowsCorrupt slot .left ∧ s.corruptB = eckAllowsCorrupt slot .right :=
      by cases hA : s.corruptA <;> cases hB : s.corruptB <;> fin_cases slot <;>
        simp_all [eckSlot, eckAllowsCorrupt]
    cases htr : s.testRole <;> cases hbr : s.bobResponded <;> cases hai : s.aliceInit <;>
      rcases hd with h | h | h | h | h <;> simp_all [eckFreshBool, eckRolePeerShare,
        eckCtxExpectedPeerShare, flipRole, hinv.bobShare_eq, hinv.aliceShare_eq]
  · simp [beq_false_of_ne hs]

/-- `eckDeadFlag` is monotone under any transition satisfying `ECKStepMono`. -/
private theorem eckDeadFlag_mono {Fp : PrimeOrderGroupFamily} {c0 : ECKSimCtx Fp} {op : ECKOp}
    {s s' : ECKState} (hm : ECKStepMono op s s') (hd : eckDeadFlag Fp c0 s) :
    eckDeadFlag Fp c0 s' := by
  rcases hd with h | h | h | h | ⟨ht, hrdy, hc, hne⟩ <;> simp_all [eckDeadFlag,
    hm.corruptA_mono, hm.corruptB_mono, hm.ephRevealA_mono, hm.ephRevealB_mono]
  obtain ⟨ht', htr'⟩ := hm.tested_mono ht
  cases htr : s.testRole <;>
    simp_all [eckRoleReady, eckRolePeerShare, hm.aliceFinished_mono, hm.bobResponded_mono]

/-- Deterministic step coupling helper for `ProbOracleComp.runWith_map_eq_of_rel_dead`: either the
two pure steps agree on replies and maintain `rel`, or both land in their respective dead
predicates. -/
private theorem eckStep_couple_pure {α σ₁ σ₂ : Type} {rel : σ₁ → σ₂ → Prop} {d₁ : σ₁ → Prop}
    {d₂ : σ₂ → Prop} {a₁ a₂ : α} {s₁' : σ₁} {s₂' : σ₂}
    (h : (a₁ = a₂ ∧ rel s₁' s₂') ∨ (d₁ s₁' ∧ d₂ s₂')) :
    (∃ μ : PMF (α × σ₁ × σ₂),
      μ.map (fun (a, x, _) => (a, x)) = PMF.pure (a₁, s₁') ∧
      μ.map (fun (a, _, y) => (a, y)) = PMF.pure (a₂, s₂') ∧
      ∀ a x y, (a, x, y) ∈ μ.support → rel x y ∨ (d₁ x ∧ d₂ y)) ∨
    ((∀ a x, (a, x) ∈ (PMF.pure (a₁, s₁')).support → d₁ x) ∧
      (∀ a y, (a, y) ∈ (PMF.pure (a₂, s₂')).support → d₂ y)) := by
  rcases h with ⟨rfl, hr⟩ | ⟨hd1, hd2⟩
  · exact Or.inl ⟨PMF.pure (a₁, s₁', s₂'), by simp, by simp, fun _ _ _ hm => by simp_all⟩
  · exact Or.inr ⟨fun _ _ hm => by simp_all, fun _ _ hm => by simp_all⟩

/-- Per-slot coupling between the presampled `splitDH` challenger `eckPreChallenger` and the lazy
DDH simulator `eckSimLazyHandler`. -/
theorem eckPreChallenger_couple_lazy (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (slot : Fin 4) (e0 e1 e2 e3 e4 e5 : ℕ) (α β : ZMod (F.order d))
    (ideal : Bool) (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    let ex : ECKExps := eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5
    let dU := PMF.uniformOfFintype (ZMod (F.order d))
    let dW := if ideal then dU else PMF.pure (α * β)
    (ProbOracleComp.runWith
      (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
        (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dU ideal) prog {}).map
        (fun out => out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) =
    (ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot (F.encode d (α • F.generator d))
        (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 dW) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) := by
  intro ex dU dW
  let c0 : ECKSimCtx F.toPrimeOrderGroupFamily := ⟨n, d, slot, F.encode d (α • F.generator d),
    F.encode d (β • F.generator d), [], e0, e1, e2, e3, e4, e5⟩
  let h1 := eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
    (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dU ideal
  let h2 := eckSimLazyHandler F n d slot c0.uWord c0.vWord e0 e1 e2 e3 e4 e5 dW
  have := eckSlotExps_ctx_eq F n d slot e0 e1 e2 e3 e4 e5 α β
  refine ProbOracleComp.runWith_map_eq_of_rel_dead h1 h2
    (fun s ds => ds = { st := eckMaskState slot s } ∧ ECKPreInv F d ex s)
    (fun s => ECKPreInv F d ex s ∧ eckDeadFlag F.toPrimeOrderGroupFamily c0 s) (·.aborted = true)
    _ _ (fun _ _ _ ⟨hds, _⟩ => by simp [hds, eckMaskState, eckFreshBool, eckSlot])
    (fun _ _ ⟨hinv, hd⟩ => eckDeadFlag_eq_false hinv hd) (fun _ _ hab => by simp [hab])
    (fun _ _ ⟨hinv, hd⟩ _ _ hm => ⟨eckPreChallenger_inv F d ex dU ideal hinv hm, eckDeadFlag_mono
      (eckPreChallenger_mono F d ex.a₁ ex.a₂ ex.b₁ ex.b₂ _ _ dU ideal hm) hd⟩)
    (fun _ _ hab _ _ hm => by simp_all [h2, eckSimLazyHandler]) (by
      rintro ⟨op, req⟩ s _ ⟨rfl, hinv⟩
      have hinvS {a' s'} := @eckPreChallenger_inv F d ex dU ideal op req s s' a' hinv
      cases op
      case test =>
        simp only [h1, h2, eckPreChallenger, eckSimLazyHandler, eckMaskState_tested,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        cases s.tested <;> try exact eckStep_couple_pure (Or.inl ⟨rfl, rfl, hinv⟩)
        obtain ⟨r, hr⟩ : ∃ r, decRole.decode req = r := ⟨_, rfl⟩
        simp only [hr, eckRoleReady_mask, eckRolePeerShare_mask, Bool.false_eq_true, ↓reduceIte]
        cases hrdy : eckRoleReady s r <;> try exact eckStep_couple_pure (Or.inl ⟨rfl, rfl, hinv⟩)
        cases hmis : (eckAllowsCorrupt slot (flipRole r) &&
            !(eckRolePeerShare s r == eckCtxExpectedPeerShare F.toPrimeOrderGroupFamily c0 r))
        · cases ideal
          · simp only [dW, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
            exact eckStep_couple_pure (Or.inl ⟨congrArg (encSilentOption encBits ∘ some)
              (hinv.roleKey_eq r hrdy fun hc => by simpa [hc] using hmis), rfl, hinv.with_tested r⟩)
          · let s' := { s with tested := true, testRole := r }
            let ds' : ECKSimState := { st := eckMaskState slot s' }
            refine Or.inl ⟨dU.map fun γ =>
                (encSilentOption encBits (some (F.encode d (γ • F.generator d))), s', ds'),
              by simp [s', PMF.map_comp, Function.comp_def],
              by simpa [dW, ds', s', eckMaskState, PMF.map_comp, Function.comp_def] using
                (congrArg (PMF.map fun k => (encSilentOption encBits (some k), ds'))
                  (map_eckCtxKey_uniform r hinv hrdy).symm),
              fun _ _ _ hm => by
                supp_cases hm
                exact Or.inl ⟨rfl, hinv.with_tested r⟩⟩
        · refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => by simp_all⟩
          cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
          all_goals supp_cases hm
          all_goals exact ⟨hinv.with_tested r, by cases r <;>
            simp_all [eckDeadFlag, eckRoleReady, eckRolePeerShare, c0]⟩
      all_goals
        simp only [h1, h2, eckPreChallenger, eckSimLazyHandler, eckSimStep,
          eckMaskState_aliceInit, eckMaskState_bobResponded, eckMaskState_aliceFinished,
          beq_iff_eq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, PMF.pure_map] at hinvS ⊢
        try (cases hro : decRole.decode req <;>
          simp only [hro, reduceCtorEq, ↓reduceIte] at hinvS ⊢)
        all_goals repeat (split_ifs <;> simp only [*, Bool.false_eq_true, ↓reduceIte] at *)
        all_goals refine eckStep_couple_pure ?_
        all_goals first
          | exact Or.inr ⟨⟨hinvS ((PMF.support_pure _).symm ▸ Set.mem_singleton _),
              by simp_all [eckDeadFlag, c0]⟩, rfl⟩
          | refine Or.inl ⟨?_, ?_, hinvS ((PMF.support_pure _).symm ▸ Set.mem_singleton _)⟩
            all_goals simp_all [eckMaskState, eckStripKeys, c0, ex])
    prog {} {} ⟨by simp [eckMaskState], by constructor <;> simp⟩

/-- For prime `q`, `PMF.uniformOfFintype (ZMod q)` splits into `0` (when `decide (· = 0)` is
`true`) and uniform units `(ZMod q)ˣ` (when `false`). -/
private theorem uniformOfFintype_zmod_eq_zero_or_units (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x = 0)).bind (fun isZ =>
      if isZ then PMF.pure (0 : ZMod q)
      else (PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) =
      PMF.uniformOfFintype (ZMod q) := by
  have hbF : ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x = 0)) false =
      ((q - 1 : ℕ) : ENNReal) * (q : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q)),
      Finset.sum_congr rfl (g := fun _ => (q : ENNReal)⁻¹) fun x hx => by
        simp [PMF.uniformOfFintype_apply, ZMod.card, (Finset.mem_erase.mp hx).1]]
    simp [Finset.card_erase_of_mem, ZMod.card]
  ext y
  rw [PMF.bind_apply, tsum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, hbF,
    show ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (x = 0)) true = (q : ENNReal)⁻¹ by
      simp [PMF.map_apply, ZMod.card]]
  by_cases hy : y = 0
  · simp [hy, PMF.map_apply, ZMod.card, eq_comm (a := (0 : ZMod q)), Units.ne_zero]
  · rw [show ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) y = ((q - 1 : ℕ) : ENNReal)⁻¹ by
        rw [PMF.map_apply, tsum_eq_single (Units.mk0 y hy) fun u hu => by
          simp [show y ≠ u from fun h => hu (Units.ext (by simp [h]))]]
        simp [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out],
      PMF.pure_apply, ite_eq_right hy, mul_zero, add_zero, mul_comm _ (q : ENNReal)⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by have := (Fact.out : q.Prime).two_le; omega))
        (ENNReal.natCast_ne_top _), mul_one]
    simp [ZMod.card]

/-- Replacing two `sampleNonzeroExp` draws (with `w = u * v` when `ideal = false`, or uniform
`w : ZMod (F.order d)` when `ideal = true`) by a DDH challenge pair `(α, β)` that falls back to
fresh `sampleNonzeroExp` draws `(u', v', δ)` whenever `α = 0 ∨ β = 0` changes `Game.advantage`
by at most `2 / 2 ^ n`. -/
theorem advantage_bind_sampleNonzeroExp_ddhFallback_le (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (ideal : Bool)
    (G : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    let dS := ProbComp.eval (F.sampleNonzeroExp n d)
    let dZ := PMF.uniformOfFintype (ZMod (F.order d))
    let realDist := dS.bind fun u => dS.bind fun v =>
      (if ideal then dZ else PMF.pure ((u : ZMod (F.order d)) * v)).bind fun w =>
        G (u : ZMod (F.order d)) (v : ZMod (F.order d)) w
    let ddhDist := dZ.bind fun α => dZ.bind fun β =>
      (if ideal then dZ else PMF.pure (α * β)).bind fun w =>
        if α = 0 ∨ β = 0 then
          dS.bind fun u' => dS.bind fun v' => dS.bind fun δ =>
            G (u' : ZMod (F.order d)) (v' : ZMod (F.order d))
              (if w = 0 then (u' : ZMod (F.order d)) * v'
                else (u' : ZMod (F.order d)) * v' + (δ : ZMod (F.order d)))
        else G α β w
    Game.advantage realDist ddhDist ≤ 2 / (2 : ℝ≥0) ^ n := by
  intro dS dZ realDist ddhDist
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let dU := PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let base (a b : ZMod (F.order d)) : Game := (if ideal then dZ else PMF.pure (a * b)).bind (G a b)
  let fbBody (u' v' : ℕ) (w : ZMod (F.order d)) : Game := dS.bind fun δ =>
    G u' v' (if w = 0 then (u' : ZMod (F.order d)) * v' else (u' : ZMod (F.order d)) * v' + δ)
  let fallback : Game := (if ideal then dZ else PMF.pure (0 : ZMod (F.order d))).bind fun w =>
    dS.bind fun u' => dS.bind fun v' => fbBody u' v' w
  have hFall : Game.advantage realDist fallback ≤ 2 / (2 : ℝ≥0) ^ n := by
    rw [show fallback = dS.bind fun u' => dS.bind fun v' =>
          (if ideal then dZ else PMF.pure (0 : ZMod (F.order d))).bind (fbBody u' v') by
        dsimp only [fallback]
        pmf_swap]
    peel_binds u' v'
    cases ideal with
    | false => simp [fbBody, PMF.bind_const]
    | true =>
      let a : ZMod (F.order d) := (u' : ZMod (F.order d)) * v'
      simp only [↓reduceIte, fbBody]
      rw [show dZ.bind (G u' v') = dZ.bind fun w => dU.bind fun δ =>
            G u' v' (if w = 0 then a else a + (δ : ZMod (F.order d))) by
          rw [show dZ.bind (G u' v') = dZ.bind fun x => G u' v' (a + x) by
                dsimp only [dZ]
                relabel_uniform ← (Equiv.addLeft a),
            show dZ = _ from (uniformOfFintype_zmod_eq_zero_or_units (F.order d)).symm]
          simp only [pmf_norm, Function.comp_def]
          exact congrArg (PMF.bind dZ) (funext fun w => by
            by_cases hw : w = 0 <;> simp [hw, dU, pmf_norm, Function.comp_def, PMF.bind_const])]
      refine (Game.advantage_bind_le_nnreal dZ _ _ fun w => ?_).trans
        (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) (by positivity))
      by_cases hw : w = 0
      · simp [hw, a, PMF.bind_const]
      · simpa [hw, a] using (Game.advantage_comm _ _).trans_le
          (F.advantage_bind_sampleNonzeroExp_units_le n d (G u' v' <| a + ·))
  rw [show ddhDist = dZ.bind fun za => dZ.bind fun zb =>
        if za = 0 ∨ zb = 0 then fallback else dU.bind fun a => dU.bind fun b => base a b by
      let K (α β : ZMod (F.order d)) := (if ideal then dZ else PMF.pure (α * β)).bind fun w =>
        if α = 0 ∨ β = 0 then dS.bind fun u' => dS.bind fun v' => fbBody u' v' w else G α β w
      change dZ.bind (fun α => dZ.bind (K α)) = _
      conv_lhs => rw [show dZ = _ from (uniformOfFintype_zmod_eq_zero_or_units (F.order d)).symm]
      simp only [pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind dZ) (funext fun za => ?_)
      by_cases hza : za = 0
      · simp only [hza, decide_true, ↓reduceIte, true_or, pmf_norm]
        exact congrArg (PMF.bind dZ) (funext fun zb => by
          by_cases hzb : zb = 0 <;> simp [hzb, K, fallback, PMF.bind_const])
      · simp only [hza, decide_false, Bool.false_eq_true, ↓reduceIte, false_or, pmf_norm]
        pmf_swap
        rename_i zb
        by_cases hzb : zb = 0 <;>
          simp [hzb, dU, K, base, fallback, Units.ne_zero, PMF.bind_const, Function.comp_def],
    show realDist = dZ.bind fun _ => dZ.bind fun _ => realDist by simp [PMF.bind_const]]
  peel_binds za zb
  by_cases h0 : za = 0 ∨ zb = 0
  · simpa only [h0, ↓reduceIte] using hFall
  · simp only [h0, ↓reduceIte]
    game_trans dU.bind fun a => dS.bind fun v => base a v using
      [F.advantage_bind_sampleNonzeroExp_units_le n d (fun a => dS.bind fun v => base a v),
       Game.advantage_bind_le_nnreal dU _ _
         (F.advantage_bind_sampleNonzeroExp_units_le n d <| base ·)]

end Cslib.Crypto.Protocols.AKE
