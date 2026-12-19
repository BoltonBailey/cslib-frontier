/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Deterministic unsalted ROM hash-and-sign word reductions and certificates

Defines `detPSDistinguisherWord`, `detPSOneDistinguisherWord`, and `detInverterWord`
together with their uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

attribute [local fun_prop] computableInPolyTime_wordCheck_comp

/-- Cache entry `(yBits, xOpt)` stored by `wordDetPSHandler`. -/
abbrev DetPSCacheEntry := List Bool × Option (List Bool)

/-- Replay output plus `(cache, signed)` state returned by `detPSDistinguisherWord`. -/
abbrev DetPSReplayOut :=
  (List Bool × List Bool) × (List (List Bool × DetPSCacheEntry) × List (List Bool))

/-- Forged message word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.msg (r : DetPSReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.sig (r : DetPSReplayOut) : List Bool := r.1.2

/-- Memoized deterministic random-oracle table from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.cache (r : DetPSReplayOut) :
    List (List Bool × DetPSCacheEntry) := r.2.1

/-- Signed message list recorded by `DetPSReplayOut`. -/
abbrev DetPSReplayOut.signed (r : DetPSReplayOut) : List (List Bool) := r.2.2

/-- State handler for the word-level deterministic `PS` distinguisher
`detPSDistinguisherWord`. -/
@[expose] noncomputable def wordDetPSHandler (targetLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × DetPSCacheEntry) × List (List Bool)) :
    FunctionOracleComp Unit (List Bool × (List (List Bool × DetPSCacheEntry) × List (List Bool))) :=
  let yOpt := st.1.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], none)).1, st)
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (yx.1, ((req.2, yx) :: st.1, st.2))
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD ([], none)).2, (st.1, req.2 :: st.2))
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (encSilentOption encBits yx.2, ((req.2, yx) :: st.1, req.2 :: st.2))

/-- Word-level deterministic `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSReplayOut ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordDetPSHandler sys.targetLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])
    let yOpt := (DetPSReplayOut.cache res).lookup (DetPSReplayOut.msg res)
    let yStarBits ←
      if yOpt.isSome then pure (yOpt.getD ([], none)).1
      else ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
    return (sys.wordCheck n pk yStarBits (decodePreimageWord (DetPSReplayOut.sig res)) &&
      !(DetPSReplayOut.signed res).contains (DetPSReplayOut.msg res))

theorem isOraclePPT_detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have htLen := sys.targetLen_poly
  let entryEnc : DetPSCacheEntry ↪ List Bool := encProd encBits (encSilentOption encBits)
  let stateEnc : List (List Bool × DetPSCacheEntry) × List (List Bool) ↪ List Bool :=
    encProd (encList (encProd encBits entryEnc)) (encList encBits)
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hRun := (ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
      ).run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st => wordDetPSHandler sys.targetLen psBound a.1 req st)
    (prepare := fun a => (a.1.1, a.1.2, a.2)) (initial := fun _ => ([], []))
    (growth := fun a w => 16 * w.length + 12 * sys.targetLen a.1.1 + 8 * psBound a.1.1 + 64)
    (by fun_prop) (by realize_ppt [wordDetPSHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    fun ⟨⟨n, pk⟩, coins⟩ req ⟨cache, signed⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      have hdec (w : List Bool) :
          (encSilentOption encBits (decodePreimageWord w)).length ≤ w.length + 1 := by
        rcases w with _ | ⟨_ | _, tl⟩ <;> simp [decodePreimageWord]
      supp_cases hres [wordDetPSHandler, decodeWordPSReplyList, OracleComp.support,
        ProbOracleComp.supportWith_query]
      · exact Nat.le_add_right _ _
      · have := hdec (dropDelimited (List.take (psBound n) ‹_›))
        have hdrop := length_dropDelimited_le (List.take (psBound n) ‹_›)
        enc_len [stateEnc, entryEnc, List.length_take] at hdrop ⊢
      · enc_len [stateEnc, entryEnc]
      · have := hdec (dropDelimited (List.take (psBound n) ‹_›))
        have hdrop := length_dropDelimited_le (List.take (psBound n) ‹_›)
        enc_len [stateEnc, entryEnc, List.length_take] at hdrop ⊢
  realize_ppt [detPSDistinguisherWord]

/-- Caller context for target-embedding deterministic handlers. -/
structure DetTargetCaller where
  /-- Security parameter. -/
  n : ℕ
  /-- Public key word. -/
  pk : List Bool
  /-- Challenge target bit word. -/
  yStarWord : List Bool
  /-- Guessed query index. -/
  jVal : ℕ
  deriving DecidableEq

/-- Internal encoding of `DetTargetCaller` as `(n, (pk, (yStarWord, jVal)))`: framed unary `n`,
framed `pk` and `yStarWord` bitstrings, and unframed unary `jVal`. -/
private enc_structure encDetTargetCaller : DetTargetCaller where
  n : encUnary, pk : encBits, yStarWord : encBits, jVal : encUnary

/-- Cache entry stored by `wordDetPSOneSimHandler`. -/
structure DetPSOneEntry where
  /-- Target bit word. -/
  yBits : List Bool
  /-- Whether the entry holds a known simulated preimage (`true`) or the embedded challenge
  (`false`). -/
  isKnown : Bool
  /-- Simulated preimage slot. -/
  xOpt : Option (List Bool)
  /-- Recorded match bit `some (idx == jVal)` for fresh `.inr` queries. -/
  matchedJ : Option Bool
  deriving DecidableEq, Inhabited

/-- Internal encoding of `DetPSOneEntry` as `(yBits, (isKnown, (xOpt, matchedJ)))`: framed `yBits`
(`encBits`), framed `isKnown` (`encBool`), framed silent-optional `xOpt`
(`encSilentOption encBits`), and silent-optional `matchedJ` (`encSilentOption encBool`). -/
private enc_structure encDetPSOneEntry : DetPSOneEntry where
  yBits : encBits, isKnown : encBool, xOpt : (encSilentOption encBits),
  matchedJ : (encSilentOption encBool)

/-- State maintained by `wordDetPSOneSimHandler`. -/
structure DetPSOneState where
  /-- Memoized random-oracle table. -/
  cache : List (List Bool × DetPSOneEntry)
  /-- Signed message list. -/
  signed : List (List Bool)
  /-- Fresh direct hash query counter. -/
  hCount : ℕ
  deriving DecidableEq, Inhabited

/-- Internal encoding of `DetPSOneState` as `(cache, (signed, hCount))`: framed cache list
(`encList (encProd encBits encDetPSOneEntry)`), framed signed message list (`encList encBits`), and
unary query counter (`encUnary`). -/
private enc_structure encDetPSOneState : DetPSOneState where
  cache : (encList (encProd encBits encDetPSOneEntry)), signed : (encList encBits),
  hCount : encUnary

/-- Replay output plus `DetPSOneState` returned by `detPSOneDistinguisherWord`. -/
abbrev DetPSOneReplayOut := (List Bool × List Bool) × DetPSOneState

/-- Forged message word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.msg (r : DetPSOneReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.sig (r : DetPSOneReplayOut) : List Bool := r.1.2

/-- Final state from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.state (r : DetPSOneReplayOut) : DetPSOneState := r.2

/-- Stateful `ProbComp` handler for `detPSOneDistinguisherWord`: embeds `caller.yStarWord` at the
`caller.jVal`-th fresh `.inr` query and simulates all other fresh queries with
`sys.wordSampleSimPair`. -/
@[expose] noncomputable def wordDetPSOneSimHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetPSOneState) :
    ProbComp (List Bool × DetPSOneState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD default).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ⟨(req.2, ⟨caller.yStarWord, false, none, some true⟩) :: st.cache,
            st.signed, st.hCount + 1⟩)
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1,
          ⟨(req.2, ⟨yx.1, true, yx.2, some false⟩) :: st.cache,
            st.signed, st.hCount + 1⟩)
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD default).xOpt,
        ⟨st.cache, req.2 :: st.signed, st.hCount⟩)
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encSilentOption encBits yx.2,
        ⟨(req.2, ⟨yx.1, true, yx.2, none⟩) :: st.cache, req.2 :: st.signed, st.hCount⟩)

/-- 1-query word-level `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSOneDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let yxStarWord ← List.take (psBound n) <$> ProbOracleComp.query ((), [])
    let yStarBits := (decodeWordPSReplyList (sys.targetLen n) yxStarWord).1
    let jVal ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n))
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSOneReplayOut ← ProbOracleComp.sample
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetPSOneSimHandler sys ⟨n, pk, yStarBits, jVal⟩ req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ⟨[], [], 0⟩)
    let st := res.state
    let yOpt := st.cache.lookup res.msg
    if yOpt.isSome then
      let entry := yOpt.getD default
      return (sys.wordCheck n pk entry.yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && entry.matchedJ.getD (st.hCount == jVal)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
      return (sys.wordCheck n pk yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && (st.hCount == jVal)

private theorem isPPTOn_exists_mono_poly_length {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {prog : α → ProbComp β}
    (h : IsPPTOn encIn encOut prog) :
    ∃ B : ℕ → ℕ, Monotone B ∧ PolynomiallyBounded B ∧
      ∀ a x, x ∈ (ProbComp.eval (prog a)).support → (encOut x).length ≤ B (encIn a).length := by
  obtain ⟨c, d, hlen⟩ := h.length_le
  exact ⟨fun m => c * (m + 1) ^ d,
    fun _ _ hle => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) d),
    by fun_prop, hlen⟩

private theorem isPPTOn_run_savedWordReplay_detTarget (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    {State : Type} (stateEnc : State ↪ List Bool) (init : State)
    (handler : DetTargetCaller → Bool × List Bool → State → ProbComp (List Bool × State))
    (hHandler : IsPPTOn (encHandlerCall (encProd encDetTargetCaller encBits) encBool stateEnc)
      (encProd encBits stateEnc) (fun x => handler x.1.1 x.2.1 x.2.2))
    (hGrow : ∀ B : ℕ → ℕ,
      (∀ a x, x ∈ (ProbComp.eval (sys.wordSampleSimPair a.1 a.2)).support →
        (encWordOptPair x).length ≤ B (encProd encUnary encBits a).length) →
      ∀ (caller : DetTargetCaller) (req : Bool × List Bool) (st : State)
        (res : List Bool × State),
        res ∈ (ProbComp.eval (handler caller req st)).support →
        (stateEnc res.2).length ≤ (stateEnc st).length +
          (16 * req.2.length + 16 * caller.yStarWord.length +
            16 * B (encProd encUnary encBits (caller.n, caller.pk)).length + 64)) :
    IsPPTOn (encProd encDetTargetCaller encBits) (encProd (encProd encBits encBits) stateEnc)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => handler a.1 req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (a.1.n, a.1.pk, a.2))).run init) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  obtain ⟨B, _, hBp, hB⟩ := isPPTOn_exists_mono_poly_length sys.isPPTOn_wordSampleSimPair
  exact hreplay.run_interpret_preprocess_of_bounded_growth
    (input := encProd encDetTargetCaller encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc) (handler := fun a req st => handler a.1 req st)
    (prepare := fun a => (a.1.n, a.1.pk, a.2)) (initial := fun _ => init)
    (growth := fun a w =>
      16 * w.length + 16 * a.1.yStarWord.length +
        16 * B (encProd encUnary encBits (a.1.n, a.1.pk)).length + 64)
    (by fun_prop) hHandler (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    fun a req st _ res hres => ⟨trivial, hGrow B hB a.1 req st res hres⟩

theorem isOraclePPT_detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have htLen := sys.targetLen_poly
  have hRun := isPPTOn_run_savedWordReplay_detTarget sys keyC keyD c d k Control machine
    encDetPSOneState ⟨[], [], 0⟩ (wordDetPSOneSimHandler sys)
    (by realize_ppt [wordDetPSOneSimHandler])
    fun B hB ⟨n, pk, yStarWord, jVal⟩ req ⟨cache, signed, hCount⟩ res hres => by
      supp_cases hres [wordDetPSOneSimHandler, apply_ite ProbComp.eval]
      · exact Nat.le_add_right _ _
      · enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields]
      · have := hB (n, pk) _ ‹_›
        enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields, encWordOptPair] at this ⊢
      · enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields]
      · have := hB (n, pk) _ ‹_›
        enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields, encWordOptPair] at this ⊢
  realize_ppt [detPSOneDistinguisherWord]

/-- Cache entry stored by `wordDetInvHandler`. -/
structure DetInvEntry where
  /-- Target bit word. -/
  yBits : List Bool
  /-- Whether the entry holds a known simulated preimage (`true`) or the embedded challenge
  (`false`). -/
  isKnown : Bool
  /-- Simulated preimage slot. -/
  xOpt : Option (List Bool)
  deriving DecidableEq, Inhabited

/-- Internal encoding of `DetInvEntry` as `(yBits, (isKnown, xOpt))`: framed `yBits` (`encBits`),
framed `isKnown` (`encBool`), and silent-optional `xOpt` (`encSilentOption encBits`). -/
private enc_structure encDetInvEntry : DetInvEntry where
  yBits : encBits, isKnown : encBool, xOpt : (encSilentOption encBits)

/-- State maintained by `wordDetInvHandler`. -/
structure DetInvState where
  /-- Memoized random-oracle table. -/
  cache : List (List Bool × DetInvEntry)
  /-- Fresh direct hash query counter. -/
  hCount : ℕ
  deriving DecidableEq, Inhabited

/-- Internal encoding of `DetInvState` as `(cache, hCount)`: framed cache list
(`encList (encProd encBits encDetInvEntry)`) and unary query counter (`encUnary`). -/
private enc_structure encDetInvState : DetInvState where
  cache : (encList (encProd encBits encDetInvEntry)), hCount : encUnary

/-- State handler for the word-level deterministic `INV` inverter `detInverterWord`. -/
@[expose] noncomputable def wordDetInvHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetInvState) :
    ProbComp (List Bool × DetInvState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD default).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ⟨(req.2, ⟨caller.yStarWord, false, none⟩) :: st.cache, st.hCount + 1⟩)
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1, ⟨(req.2, ⟨yx.1, true, yx.2⟩) :: st.cache, st.hCount + 1⟩)
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD default).xOpt, st)
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encSilentOption encBits yx.2, ⟨(req.2, ⟨yx.1, true, yx.2⟩) :: st.cache, st.hCount⟩)

/-- Word-level deterministic `INV` reduction corresponding to `UOV.HashAndSign.detInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`).
-/
@[expose] noncomputable def detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) => do
    let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n)
    let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD n)
    let ((_, sigStarWord), _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetInvHandler sys ⟨n, pk, yStarWord, jVal⟩ req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ⟨[], 0⟩
    return decodePreimageWord sigStarWord

@[program_certificate]
theorem isPPT_detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => detInverterWord sys keyC keyD c d k Control machine p.1 p.2) := by
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have hRun := isPPTOn_run_savedWordReplay_detTarget sys keyC keyD c d k Control machine
    encDetInvState ⟨[], 0⟩ (wordDetInvHandler sys) (by realize_ppt [wordDetInvHandler])
    fun B hB ⟨n, pk, yStarWord, jVal⟩ req ⟨cache, hCount⟩ res hres => by
      supp_cases hres [wordDetInvHandler, apply_ite ProbComp.eval]
      · exact Nat.le_add_right _ _
      · enc_len [encDetInvState_apply, encDetInvStateFields, encDetInvEntry_apply,
          encDetInvEntryFields]
      · have := hB (n, pk) _ ‹_›
        enc_len [encDetInvState_apply, encDetInvStateFields, encDetInvEntry_apply,
          encDetInvEntryFields, encWordOptPair] at this ⊢
      · exact Nat.le_add_right _ _
      · have := hB (n, pk) _ ‹_›
        enc_len [encDetInvState_apply, encDetInvStateFields, encDetInvEntry_apply,
          encDetInvEntryFields, encWordOptPair] at this ⊢
  realize_ppt [detInverterWord]

end Cslib.Crypto.UOV.HashAndSign
