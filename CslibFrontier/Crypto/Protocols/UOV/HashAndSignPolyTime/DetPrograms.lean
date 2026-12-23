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
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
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

/-- Replay output plus `(cache, signed)` state returned by the internal realizing handler for
`detPSDistinguisherWord`. -/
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

/-- Typed `ForgerSpec` replay of a saved-coin word forger `machine` over unbounded word preimages
`List Bool` and `BitString (sys.targetLen n)` digests. -/
@[expose] noncomputable def wordDetTypedReplayForger (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (n : ℕ) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (List Bool))
        (BitString (sys.targetLen n)))
      (List Bool × Option (List Bool)) :=
  fun pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res ← ROMSignature.savedWordReplay machine
      (fun op w =>
        if op then
          encBitString (sys.targetLen n) <$> ProbOracleComp.query (Sum.inr w)
        else
          encSilentOption encBits <$> ProbOracleComp.query (Sum.inl w))
      c d keyC keyD (n, pk, coins)
    return (res.1, decodePreimageWord res.2)

/-- Route a raw word request `(isHash, w)` into a typed deterministic `ForgerSpec` stateful
oracle `mid`, encoding targets via `encBitString` and preimages via `encSilentOption`. -/
@[expose] noncomputable def detRoutedStep (tLen : ℕ) {State : Type}
    (mid : (q : List Bool ⊕ List Bool) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (List Bool))
        (BitString tLen) q)) :
    (q : Bool × List Bool) → StateT State PMF (List Bool)
  | (true, w), st => (mid (.inr w) st).map fun (y, st') => (encBitString tLen y, st')
  | (false, w), st => (mid (.inl w) st).map fun (x, st') => (encSilentOption encBits x, st')

/-- Running `wordDetTypedReplayForger` against a typed stateful oracle `mid` peels the saved-coin
tape and runs the raw-call word replay against `detRoutedStep`. -/
theorem runWith_wordDetTypedReplayForger (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (n : ℕ) (pk : List Bool)
    {State : Type}
    (mid : (q : List Bool ⊕ List Bool) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (List Bool))
        (BitString (sys.targetLen n)) q))
    (s : State) :
    ProbOracleComp.runWith mid
      (wordDetTypedReplayForger sys keyC keyD c d k Control machine n pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (detRoutedStep (sys.targetLen n) mid)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) s).map
          fun (res, st) => ((res.1, decodePreimageWord res.2), st) := by
  dsimp only [wordDetTypedReplayForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind, ROMSignature.savedWordReplay_eq_interpret,
    ProbOracleComp.runWith_interpret]
  simp only [ProbOracleComp.runWith_pure]
  congr 2
  funext ⟨b, w⟩ st
  cases b <;> simp only [detRoutedStep, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
    ← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq]

private theorem runWith_wordDetTypedReplayForger_map_state
    (sys : WordTrapdoorPreimageSystem) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (n : ℕ) (pk : List Bool)
    {S₁ S₂ : Type}
    (mid : (q : List Bool ⊕ List Bool) → StateT S₁ PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (List Bool))
        (BitString (sys.targetLen n)) q))
    (stepR : (q : Bool × List Bool) → StateT S₂ PMF (List Bool))
    (rep : S₁ → S₂)
    (hstep : ∀ q st,
      (detRoutedStep (sys.targetLen n) mid q st).map (fun (a, st') => (a, rep st')) =
        stepR q (rep st))
    (s₁ : S₁) :
    (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind (fun coins =>
      (OracleComp.runWith stepR
        (ROMSignature.savedWordReplay machine
          (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
          c d keyC keyD (n, pk, coins)) (rep s₁)).map
        fun (res, st) => ((res.1, decodePreimageWord res.2), st)) =
    (ProbOracleComp.runWith mid
      (wordDetTypedReplayForger sys keyC keyD c d k Control machine n pk) s₁).map
      fun (res, st) => (res, rep st) := by
  rw [runWith_wordDetTypedReplayForger, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hrun := OracleComp.run_interpret_map_state (detRoutedStep (sys.targetLen n) mid) stepR rep
    hstep (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) s₁
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [← hrun, PMF.map_comp, PMF.map_comp]
  rfl

private theorem lookup_dec_eq {β : Type} (k : List Bool) (l : List (List Bool × β)) :
    @List.lookup (List Bool) β (@instBEqOfDecidableEq (List Bool) inferInstance) k l = l.lookup k :=
  List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance k l

private theorem contains_dec_eq (l : List (List Bool)) (k : List Bool) :
    @List.contains (List Bool) (@instBEqOfDecidableEq (List Bool) inferInstance) l k =
      l.contains k :=
  List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance l k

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
      let yx : DetPSCacheEntry :=
        (BitString.listRow (targetLen caller.1) 0 (undelimit yxWord),
          decodePreimageWord (dropDelimited yxWord))
      return (yx.1, ((req.2, yx) :: st.1, st.2))
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD ([], none)).2, (st.1, req.2 :: st.2))
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx : DetPSCacheEntry :=
        (BitString.listRow (targetLen caller.1) 0 (undelimit yxWord),
          decodePreimageWord (dropDelimited yxWord))
      return (encSilentOption encBits yx.2, ((req.2, yx) :: st.1, req.2 :: st.2))

/-- Word-level deterministic `PS` distinguisher wrapping `UOV.HashAndSign.detPSDistinguisher` for a
saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk =>
    ProbOracleComp.simulate
      (fun _ =>
        (fun w => decodeWordPSReply (sys.targetLen n) (w.take (psBound n))) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), []))
      (detPSDistinguisher (sys.toTyped n)
        (wordDetTypedReplayForger sys keyC keyD c d k Control machine n) pk)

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
  have hRun := (ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
      ).run_interpret_preprocess_open_of_bounded_growth
    (input := encProd (encProd encUnary encBits) encBits) (operationEncoding := encBool)
    (stateEncoding := stateEnc)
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
      supp_cases hres [wordDetPSHandler, OracleComp.support,
        ProbOracleComp.supportWith_query]
      · exact Nat.le_add_right _ _
      all_goals
        try enc_len [stateEnc, entryEnc]
      all_goals
        have := hdec (dropDelimited (List.take (psBound n) ‹_›))
        have hdrop := length_dropDelimited_le (List.take (psBound n) ‹_›)
        enc_len [stateEnc, entryEnc, BitString.length_listRow, List.length_take] at hdrop ⊢
  have hImpl : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => do
        let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD p.1))
        let res : DetPSReplayOut ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (fun req st => wordDetPSHandler sys.targetLen psBound p req st))
            (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
              c d keyC keyD (p.1, p.2, coins))).run ([], [])
        let yOpt := (DetPSReplayOut.cache res).lookup (DetPSReplayOut.msg res)
        let yStarBits ←
          if yOpt.isSome then pure (yOpt.getD ([], none)).1
          else ProbOracleComp.sample (BitString.sampleList (sys.targetLen p.1))
        return (sys.wordCheck p.1 p.2 yStarBits (decodePreimageWord (DetPSReplayOut.sig res)) &&
          !(DetPSReplayOut.signed res).contains (DetPSReplayOut.msg res))) := by
    realize_ppt
  refine hImpl.congr fun ⟨n, pk⟩ State oracle s => ?_
  dsimp only [detPSDistinguisherWord, detPSDistinguisher]
  rw [ProbOracleComp.runWith_simulate]
  simp only [runWith_norm, ProbOracleComp.runWith_run_interpret,
    ROMSignature.runWith_savedWordReplay, pmf_norm]
  let repEntry (yx : BitString (sys.targetLen n) × Option (List Bool)) : DetPSCacheEntry :=
    (encBitString (sys.targetLen n) yx.1, yx.2)
  let repPS : (List (List Bool × (BitString (sys.targetLen n) × Option (List Bool))) ×
      List (List Bool)) × State →
      (List (List Bool × DetPSCacheEntry) × List (List Bool)) × State :=
    fun ((cacheT, signed), st) => ((cacheT.map fun e => (e.1, repEntry e.2), signed), st)
  let psOracle : Unit → StateT State PMF (BitString (sys.targetLen n) × Option (List Bool)) :=
    fun _ s₁ => ProbOracleComp.runWith oracle ((fun w =>
      decodeWordPSReply (sys.targetLen n) (List.take (psBound n) w)) <$>
      ProbOracleComp.query ((), [])) s₁
  let midL := fun q (st : (List (List Bool × (BitString (sys.targetLen n) × Option (List Bool))) ×
      List (List Bool)) × State) =>
    (ProbOracleComp.runWith psOracle
      ((detPSHandler (M := List Bool) (Target := BitString (sys.targetLen n))
        (Preimage := List Bool) q).run st.1) st.2).map fun p => (p.1.1, p.1.2, p.2)
  let stepR := fun q (st : (List (List Bool × DetPSCacheEntry) × List (List Bool)) × State) =>
    (ProbOracleComp.runWith oracle
      (wordDetPSHandler sys.targetLen psBound (n, pk) q st.1) st.2).map fun p => (p.1.1, p.1.2, p.2)
  have hstep : ∀ q st,
      (detRoutedStep (sys.targetLen n) midL q st).map (fun (a, st') => (a, repPS st')) =
        stepR q (repPS st) := by
    rintro ⟨b, w⟩ ⟨⟨cacheT, signed⟩, st⟩
    cases hlook : cacheT.lookup w <;> cases b <;>
    · simp only [detRoutedStep, midL, stepR, psOracle, repPS, Bool.false_eq_true, ↓reduceIte,
        detPSHandler, wordDetPSHandler, StateT.run, lookup_dec_eq, List.lookup_map_snd, hlook,
        Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
        Option.getD_some, runWith_norm, pmf_norm, Function.comp_def, decodeWordPSReply,
        encBitString_apply, BitString.listRow_zero]
      rfl
  rw [runWith_wordDetTypedReplayForger, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hrun := OracleComp.run_interpret_map_state (detRoutedStep (sys.targetLen n) midL) stepR
    repPS hstep (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) (([], []), s)
  simp only [← OracleComp.runWith_eq_run_interpret, repPS, List.map_nil] at hrun
  dsimp only [midL, stepR, psOracle, StateT.run] at hrun
  dsimp only [StateT.run]
  rw [← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨m, xOpt⟩, ⟨cacheT, signed⟩, st⟩ _ => ?_
  dsimp only [DetPSReplayOut.msg, DetPSReplayOut.sig, DetPSReplayOut.cache,
    DetPSReplayOut.signed, Function.comp_def]
  rw [List.lookup_map_snd]
  cases hlook : cacheT.lookup m <;>
    simp only [lookup_dec_eq, contains_dec_eq, hlook, Option.map_some, Option.map_none,
      Option.isSome_some, Option.isSome_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, pmf_norm, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, sys.toTyped_check_eq, encBitString_apply, repEntry]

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

/-- Replay output plus `DetPSOneState` returned by the internal realizing handler for
`detPSOneDistinguisherWord`. -/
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

/-- 1-query word-level `PS` distinguisher wrapping `UOV.HashAndSign.detPSOneDistinguisher` for a
saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk =>
    ProbOracleComp.simulate
      (fun _ =>
        (fun w => decodeWordPSReply (sys.targetLen n) (w.take (psBound n))) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), []))
      (detPSOneDistinguisher (sys.toTyped n)
        (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
        (wordDetTypedReplayForger sys keyC keyD c d k Control machine n) pk)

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

private theorem detPSOneSimHandler_hCount_le {PK SK Target Preimage M : Type} [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) (yStar : Target)
    (q : M ⊕ M) (st : List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M × ℕ)
    {a : ROMSignature.ForgerSpec M M (Option Preimage) Target q} {st'}
    (ha : (a, st') ∈ (ProbComp.eval (detPSOneSimHandler sys pk jStar yStar q st)).support) :
    st'.2.2 ≤ st.2.2 + q.elim (fun _ => 0) (fun _ => 1) := by
  rcases st with ⟨cache, signed, hCount⟩
  rcases q with m | m <;> dsimp only [detPSOneSimHandler, Sum.elim_inl, Sum.elim_inr] at ha ⊢
  · rcases h : (@List.lookup M _ (@instBEqOfDecidableEq M _) m cache) with _ | ⟨_, _ | _, _⟩ <;>
      simp only [h] at ha <;> supp_cases ha <;> dsimp only <;> omega
  · cases h : (@List.lookup M _ (@instBEqOfDecidableEq M _) m cache) <;> simp only [h] at ha
    all_goals try split_ifs at ha
    all_goals
      supp_cases ha
      dsimp only
      omega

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
      all_goals
        try enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields]
      all_goals
        have := hB (n, pk) _ ‹_›
        enc_len [encDetPSOneState_apply, encDetPSOneStateFields, encDetPSOneEntry_apply,
          encDetPSOneEntryFields, encWordOptPair] at this ⊢
  have hImpl : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => do
        let yxStarWord ← List.take (psBound p.1) <$> ProbOracleComp.query ((), [])
        let yStarBits := BitString.listRow (sys.targetLen p.1) 0 (undelimit yxStarWord)
        let jVal ←
          ProbOracleComp.sample (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD p.1))
        let coins ←
          ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD p.1))
        let res : DetPSOneReplayOut ← ProbOracleComp.sample
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (fun req st => wordDetPSOneSimHandler sys ⟨p.1, p.2, yStarBits, jVal⟩ req st))
            (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
              c d keyC keyD (p.1, p.2, coins))).run ⟨[], [], 0⟩)
        let st := res.state
        let yOpt := st.cache.lookup res.msg
        if yOpt.isSome then
          let entry := yOpt.getD default
          return (sys.wordCheck p.1 p.2 entry.yBits (decodePreimageWord res.sig) &&
            !st.signed.contains res.msg) && entry.matchedJ.getD (st.hCount == jVal)
        else do
          let yBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen p.1))
          return (sys.wordCheck p.1 p.2 yBits (decodePreimageWord res.sig) &&
            !st.signed.contains res.msg) && (st.hCount == jVal)) := by
    realize_ppt
  refine hImpl.congr fun ⟨n, pk⟩ State oracle s => ?_
  let budget := savedCoinBudget c d keyC keyD n
  let q_H := dyadicSize budget - 1
  have hqH_eq : dyadicSize budget = q_H + 1 := (Nat.sub_add_cancel (dyadicSize_pos budget)).symm
  have hbudget_lt : budget < q_H + 1 := hqH_eq ▸ lt_dyadicSize budget
  dsimp only [detPSOneDistinguisherWord, detPSOneDistinguisher]
  rw [ProbOracleComp.runWith_simulate]
  simp only [runWith_norm, pmf_norm, Function.comp_def, decodeWordPSReply]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨yxStarWord, s₁⟩ _ => ?_
  let yStar := BitString.ofList (sys.targetLen n) (undelimit (List.take (psBound n) yxStarWord))
  simp only [BitString.listRow_zero, ← encBitString_apply, ProbComp.eval_uniform,
    eval_sampleDyadicIndex_eq_map_val, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  simp only [Function.comp_def, ProbOracleComp.eval_runState, runWith_wordDetTypedReplayForger,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  let progW := ROMSignature.savedWordReplay machine
    (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
    c d keyC keyD (n, pk, coins)
  have hcost_progW :
      OracleComp.IsCostBounded (fun q : Bool × List Bool => if q.1 then 1 else 0) progW budget :=
    (ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n pk coins).of_le
      fun q => by cases q.1 <;> simp
  let TypedCacheEntry :=
    BitString (sys.targetLen n) × Option (Option (List Bool)) × Option ℕ
  let TypedState := List (List Bool × TypedCacheEntry) × List (List Bool) × ℕ
  let stepL := detRoutedStep (sys.targetLen n) fun q st =>
    ProbComp.eval (detPSOneSimHandler (sys.toTyped n) pk jStar.val yStar q st)
  let stepR : (q : Bool × List Bool) → StateT DetPSOneState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetPSOneSimHandler sys ⟨n, pk, encBitString (sys.targetLen n) yStar, jStar.val⟩ q st)
  let repEntry : TypedCacheEntry → DetPSOneEntry
    | (y, optX, idxOpt) =>
      ⟨encBitString (sys.targetLen n) y, optX.isSome, optX.join,
        idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)⟩
  let repR : TypedState → DetPSOneState :=
    fun (cacheT, signedT, hCount) =>
      ⟨cacheT.map fun e => (e.1, repEntry e.2), signedT, hCount⟩
  let InvR : ℕ → TypedState → Prop := fun rem (_, _, hCount) => hCount + rem ≤ budget
  have hsmp := eval_toTyped_sampleSimPair sys n pk
  have hstep :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        (stepL q st).map (fun (a, st') => (a, repR st')) = stepR q (repR st) ∧
        ∀ a st', (a, st') ∈ (stepL q st).support → InvR (rem - (if q.1 then 1 else 0)) st' := by
    intro rem ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ hinv hle
    refine ⟨?_, ?_⟩
    · dsimp only [stepL, detRoutedStep, stepR, InvR] at hinv ⊢
      cases hlook : cacheT.lookup w with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        cases b <;> cases optX <;>
        · simp only [detPSOneSimHandler, wordDetPSOneSimHandler, lookup_dec_eq,
            List.lookup_map_snd, hlook, Option.map_some, Option.isSome_some, Option.getD_some,
            repR, pmf_norm]
          rfl
      | none =>
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, detPSOneSimHandler, wordDetPSOneSimHandler,
            lookup_dec_eq, List.lookup_map_snd, hlook, Option.map_none, Option.isSome_none,
            repR, pmf_norm, ← hsmp]
          rfl
        · simp only [↓reduceIte] at hle ⊢
          by_cases hj : hCount = jStar.val <;>
            simp only [detPSOneSimHandler, wordDetPSOneSimHandler, lookup_dec_eq,
              List.lookup_map_snd, hlook, Option.map_none, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, hj, repR, pmf_norm, ← hsmp]
          · simp [repEntry, q_H, budget]
          · refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
            simp [repEntry, Fin.ext_iff,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ((Nat.le_add_right hCount rem).trans hinv)
                hbudget_lt), hj]
    · rintro a ⟨_, _, hc₁⟩ ha
      cases b <;>
      · supp_cases ha [stepL, detRoutedStep] with ⟨⟨_, st₁⟩, hst₁, _, hst⟩
        have hC := detPSOneSimHandler_hCount_le (sys.toTyped n) pk jStar.val yStar _ _ hst₁
        cases hst
        simp only [InvR, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
          at hinv hle hC ⊢
        omega
  obtain ⟨hrun, hinv0⟩ := OracleComp.runWith_map_state_and_invariant_of_costBounded
    (fun q : Bool × List Bool => if q.1 then 1 else 0) stepL stepR repR
    InvR (fun _ _ ⟨_, _, _⟩ hr hi => Nat.le_trans (Nat.add_le_add_left hr _) hi) hstep
    progW budget ([], [], 0) hcost_progW (by simp [InvR])
  simp only [repR, List.map_nil] at hrun
  rw [ROMSignature.runWith_savedWordReplay, ← hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signedT, hCount⟩ hsup => ?_
  have hCount_lt : hCount < q_H + 1 :=
    Nat.lt_of_le_of_lt (hinv0 res (cacheT, signedT, hCount) hsup) hbudget_lt
  have hbeq : (hCount == jStar.val) = decide (Fin.ofNat (q_H + 1) hCount = jStar) := by
    by_cases h : hCount = jStar.val <;> simp [h, Fin.ext_iff, Nat.mod_eq_of_lt hCount_lt]
  dsimp only [q_H, budget] at hbeq
  dsimp only [Function.comp_def, repR, DetPSOneReplayOut.msg, DetPSOneReplayOut.sig,
    DetPSOneReplayOut.state]
  rw [List.lookup_map_snd]
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    rcases entry with ⟨y, optX, idxOpt⟩
    simp only [lookup_dec_eq, contains_dec_eq, hlook, Option.map_some, Option.isSome_some,
      Option.getD_some, ↓reduceIte, runWith_norm, pmf_norm]
    cases optX <;> cases idxOpt <;>
      simp only [sys.toTyped_check_eq, repEntry, hbeq, q_H, budget, Option.map_none,
        Option.map_some, Option.getD_none, Option.getD_some]
  | none =>
    simp only [lookup_dec_eq, contains_dec_eq, hlook, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, ProbComp.eval_uniform,
      BitString.eval_sampleList, BitString.uniformList, sys.toTyped_check_eq, hbeq,
      encBitString_apply]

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

/-- Word-level deterministic `INV` reduction wrapping `UOV.HashAndSign.detInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`).
-/
@[expose] noncomputable def detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) =>
    detInverter (sys.toTyped n)
      (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
      (wordDetTypedReplayForger sys keyC keyD c d k Control machine n)
      pk (BitString.ofList (sys.targetLen n) yStarWord)

@[program_certificate]
theorem isPPT_detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => detInverterWord sys keyC keyD c d k Control machine p.1 p.2) := by
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have htLen := sys.targetLen_poly
  have hRun := isPPTOn_run_savedWordReplay_detTarget sys keyC keyD c d k Control machine
    encDetInvState ⟨[], 0⟩ (wordDetInvHandler sys) (by realize_ppt [wordDetInvHandler])
    fun B hB ⟨n, pk, yStarWord, jVal⟩ req ⟨cache, hCount⟩ res hres => by
      supp_cases hres [wordDetInvHandler, apply_ite ProbComp.eval] <;>
        try (with_reducible exact Nat.le_add_right _ _)
      · enc_len [encDetInvState_apply, encDetInvStateFields, encDetInvEntry_apply,
          encDetInvEntryFields]
      all_goals
        have := hB (n, pk) _ ‹_›
        enc_len [encDetInvState_apply, encDetInvStateFields, encDetInvEntry_apply,
          encDetInvEntryFields, encWordOptPair] at this ⊢
  have hImpl : IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => do
        let yStarBits := BitString.listRow (sys.targetLen p.1) 0 p.2.2
        let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD p.1)
        let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD p.1)
        let ((_, sigStarWord), _) ←
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (fun req st => wordDetInvHandler sys ⟨p.1, p.2.1, yStarBits, jVal⟩ req st))
            (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
              c d keyC keyD (p.1, p.2.1, coins))).run ⟨[], 0⟩
        return decodePreimageWord sigStarWord) := by
    realize_ppt
  refine hImpl.congr fun ⟨n, pk, yStarWord⟩ => ?_
  dsimp only [detInverterWord, detInverter]
  simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, eval_sampleDyadicIndex_eq_map_val,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run_interpret_eq_runWith,
    ROMSignature.runWith_savedWordReplay, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  let yStar := BitString.ofList (sys.targetLen n) yStarWord
  let TypedCacheEntry := BitString (sys.targetLen n) × Option (Option (List Bool))
  let midL := fun q st =>
    ProbComp.eval (detInvHandler (M := List Bool) (sys.toTyped n) pk jStar.val yStar q st)
  let stepR : (q : Bool × List Bool) → StateT DetInvState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetInvHandler sys ⟨n, pk, BitString.listRow (sys.targetLen n) 0 yStarWord, jStar.val⟩
          q st)
  let repEntry : TypedCacheEntry → DetInvEntry
    | (y, none) => ⟨encBitString (sys.targetLen n) y, false, none⟩
    | (y, some x) => ⟨encBitString (sys.targetLen n) y, true, x⟩
  let repInv : List (List Bool × TypedCacheEntry) × ℕ → DetInvState :=
    fun (cacheT, hCount) => ⟨cacheT.map fun e => (e.1, repEntry e.2), hCount⟩
  have hsmp := eval_toTyped_sampleSimPair sys n pk
  have hstep : ∀ q st,
      (detRoutedStep (sys.targetLen n) midL q st).map (fun (a, st') => (a, repInv st')) =
        stepR q (repInv st) := by
    intro ⟨b, w⟩ ⟨cacheT, hCount⟩
    dsimp only [midL, stepR]
    simp only [yStar, BitString.listRow_zero, ← encBitString_apply]
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX⟩
      cases b <;> cases optX <;>
      · simp only [detRoutedStep, detInvHandler, wordDetInvHandler, lookup_dec_eq,
          List.lookup_map_snd, hlook, Option.map_some, Option.isSome_some, Option.getD_some,
          repInv, pmf_norm]
        rfl
    | none =>
      cases b
      · simp only [detRoutedStep, Bool.false_eq_true, ↓reduceIte, detInvHandler, wordDetInvHandler,
          lookup_dec_eq, List.lookup_map_snd, hlook, Option.map_none, Option.isSome_none, repInv,
          pmf_norm, ← hsmp]
        rfl
      · by_cases hj : hCount = jStar.val <;>
          simp only [detRoutedStep, ↓reduceIte, detInvHandler, wordDetInvHandler, lookup_dec_eq,
            List.lookup_map_snd, hlook, Option.map_none, Option.isSome_none, Bool.false_eq_true,
            hj, repInv, pmf_norm, ← hsmp] <;>
          rfl
  have hrun := congrArg (·.bind fun ((_, xOpt), _) => PMF.pure xOpt)
    (runWith_wordDetTypedReplayForger_map_state sys keyC keyD c d k Control machine n pk
      midL stepR repInv hstep ([], 0))
  simp only [repInv, List.map_nil, pmf_norm] at hrun
  exact hrun

end Cslib.Crypto.UOV.HashAndSign
