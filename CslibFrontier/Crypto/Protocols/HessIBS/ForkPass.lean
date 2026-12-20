/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS.Games
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level forking pass, uniform strict oracle-PPT BLS forger, and two-oracle model

This module constructs the explicit two-pass BLS word forger `hessToBlsForger` from a compiled
saved-coin Hess IBS forger, certifies its uniform strict oracle-PPT complexity
(`isOraclePPT_hessToBlsForger`), and develops the two-oracle simulation and presampling model
(`TwoSpec`, `evalH2Tape`, `evalH1Pure`, `hessH1H2From`, `hessPassH1Prog`, `hessH2ForkProg`) used
by `CslibFrontier.Crypto.Protocols.HessIBS.Security` to invoke `Probability.Forking`.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessH2Entry`, `Cslib.Crypto.Protocols.HessIBS.HessForkState`,
  `Cslib.Crypto.Protocols.HessIBS.HessForkCaller`, `Cslib.Crypto.Protocols.HessIBS.HessPassResult`:
  word-level state, caller bundle, and outcome records for a native Hess IBS forking pass.
* `Cslib.Crypto.Protocols.HessIBS.hessForkPass`, `Cslib.Crypto.Protocols.HessIBS.hessTwoPassForger`,
  `Cslib.Crypto.Protocols.HessIBS.hessToBlsForger`: single native forking pass and explicit
  two-pass uniform strict oracle-PPT BLS word forger.
* `Cslib.Crypto.Protocols.HessIBS.TwoSpec`, `Cslib.Crypto.Protocols.HessIBS.twoOnline`,
  `Cslib.Crypto.Protocols.HessIBS.evalH2Tape`, `Cslib.Crypto.Protocols.HessIBS.evalH1Pure`,
  `Cslib.Crypto.Protocols.HessIBS.hessH1H2From`, `Cslib.Crypto.Protocols.HessIBS.hessPassH1Prog`,
  `Cslib.Crypto.Protocols.HessIBS.hessH2ForkProg`: two-oracle simulation and forking-pass
  abstractions separating `H₁` and fresh `H₂` misses.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isOraclePPT_hessToBlsForger`: uniform strict oracle-PPT
  certificate for `hessToBlsForger`.
* `Cslib.Crypto.Protocols.HessIBS.runWith_evalH2Tape_eq_presample`: equivalence between online
  `twoOnline` execution and presampled `H₂` tape evaluation.
* `Cslib.Crypto.Protocols.HessIBS.run_hessH1H2From_eq_simPresampled`: equivalence between online
  two-oracle execution and Game 2 presampled simulated signing.
* `Cslib.Crypto.Protocols.HessIBS.hessH2ForkProg_runWithAnswers_spec`,
  `Cslib.Crypto.Protocols.HessIBS.hessH2ForkProg_tag_bounds`: query-log verification, freshness,
  and valid-index bounds for one `runWithAnswers` pass.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Native word-level forking pass and uniform strict oracle-PPT BLS forger -/

/-- Cached entry of the `H₂` oracle table during a native forking pass. `tag = 0` marks an entry
programmed by a simulated signing call; `tag = i + 1` marks the pass's `i`-th fresh `H₂` query. -/
structure HessH2Entry where
  /-- Encoded `H₂` query point. -/
  point : List Bool
  /-- Encoded `ZMod q` challenge word. -/
  chal : List Bool
  /-- `0` for simulated signing entries; `i + 1` for the `i`-th fresh `H₂` miss. -/
  tag : ℕ

private enc_structure encHessH2Entry : HessH2Entry where
  point : encBits, chal : encBits, tag : encUnary

/-- Mutable state of one native Hess IBS forking pass. -/
structure HessForkState where
  /-- Programmed and cached `H₂` entries. -/
  h2Table : List HessH2Entry
  /-- Identities queried to the `Extract` oracle. -/
  extracted : List (List Bool)
  /-- `(id, msg)` pairs queried to the `Sign` oracle. -/
  signed : List (List Bool × List Bool)
  /-- Number of fresh `H₂` misses consumed so far. -/
  h2Count : ℕ
  /-- Number of oracle steps executed so far. -/
  used : ℕ

private enc_structure encHessForkState : HessForkState where
  h2Table : (encList encHessH2Entry), extracted : (encList encBits),
  signed : (encList encWordPair), h2Count : encUnary, used : encUnary

/-- Full caller bundle passed into one native Hess IBS forking pass. -/
structure HessForkCaller (P : PairingGroupFamily) where
  /-- Security parameter encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded master public key in `G₁`. -/
  mpkWord : List Bool
  /-- Saved random coin tape for the compiled forger. -/
  coins : List Bool
  /-- Presampled `a` exponents for zero-knowledge simulated signing. -/
  simA : List ℕ
  /-- Presampled `v` challenges for zero-knowledge simulated signing. -/
  simV : List ℕ
  /-- Presampled `H₂` answer bank for fresh hash misses. -/
  h2Bank : List ℕ

private enc_structure encHessForkCaller (P : PairingGroupFamily) : HessForkCaller P where
  secParam : encUnary, groupParameters : (P.G₀.encDesc), mpkWord : encBits, coins : encBits,
  simA : (encList encNat), simV : (encList encNat), h2Bank : (encList encNat)

/-- Output of one native Hess IBS forking pass: `tag = j + 1` on a winning pass naming `H₂` query
index `j`, or `tag = 0` otherwise, alongside the candidate identity and decoded signature words. -/
structure HessPassResult where
  /-- Winning fork tag `j + 1`, or `0` on failure. -/
  tag : ℕ
  /-- Candidate forgery identity word. -/
  idStar : List Bool
  /-- Decoded signature `u` word in `G₀`. -/
  uWord : List Bool
  /-- Decoded signature `v` challenge word. -/
  vWord : List Bool

private enc_structure encHessPassResult : HessPassResult where
  tag : encUnary, idStar : encBits, uWord : encBits, vWord : encBits

/-- Pure helper for the `.hashMsg` channel of one native forking pass. -/
@[expose] def hessForkHashMsgStep (P : PairingGroupFamily) (caller : HessForkCaller P)
    (pt : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  match st.h2Table.find? (fun e => e.point == pt) with
  | some e => (e.chal, { st with used := st.used + 1 })
  | none =>
      match caller.h2Bank[st.h2Count]? with
      | some vNat =>
          let vWord := (vNat % P.G₀.order caller.groupParameters).bits
          (vWord, ⟨⟨pt, vWord, st.h2Count + 1⟩ :: st.h2Table, st.extracted, st.signed,
            st.h2Count + 1, st.used + 1⟩)
      | none => ([], { st with used := st.used + 1 })

/-- Pure state-independent signing core for one native forking pass, producing the signature word,
programmed `H₂` table entry, and decoded `(id, msg)` pair. -/
@[expose] def hessForkSignCore (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord req qidWord : List Bool) (aNat vNat : ℕ) :
    List Bool × HessH2Entry × (List Bool × List Bool) :=
  let dm := hessPairDecoder.decode req
  let vWord := (vNat % P.G₀.order d).bits
  let uWord := P.G₀.smul (d, aNat, P.G₀.encode d (P.G₀.generator d))
  let rWord := hessRecoverCommitWord P d mpkWord qidWord uWord vWord
  (encWordPair (uWord, vWord), ⟨encodeHashPoint dm.1 dm.2 rWord, vWord, 0⟩, dm)

/-- Pure helper for the `.sign` channel once `qidWord` has been obtained from the outer BLS
hash oracle. -/
@[expose] def hessForkSignPost (P : PairingGroupFamily) (caller : HessForkCaller P)
    (req qidWord : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  let (sigWord, h2Entry, dm) := hessForkSignCore P caller.groupParameters caller.mpkWord req qidWord
    (caller.simA.getD st.used 0) (caller.simV.getD st.used 0)
  (sigWord, ⟨h2Entry :: st.h2Table, st.extracted, dm :: st.signed, st.h2Count, st.used + 1⟩)

/-- One oracle step of a native Hess IBS forking pass, calling the outer BLS oracle (`Bool`:
`true` for `H_BLS`, `false` for `Sign_BLS`) with replies truncated at `P.G₀.elemLenBound`. -/
@[expose] noncomputable def hessForkStep (P : PairingGroupFamily) (caller : HessForkCaller P)
    (request : HessOracleOp × List Bool) (st : HessForkState) :
    FunctionOracleComp Bool (List Bool × HessForkState) :=
  let lim := P.G₀.elemLenBound caller.groupParameters
  match request.1 with
  | .hashId =>
      (fun qidWord => (qidWord, { st with used := st.used + 1 })) <$>
        (List.take lim <$> ProbOracleComp.query (true, request.2))
  | .hashMsg => pure (hessForkHashMsgStep P caller request.2 st)
  | .extract =>
      (fun skWord => (skWord, ⟨st.h2Table, request.2 :: st.extracted, st.signed, st.h2Count,
        st.used + 1⟩)) <$> (List.take lim <$> ProbOracleComp.query (false, request.2))
  | .sign =>
      (fun qidWord => hessForkSignPost P caller request.2 qidWord st) <$>
        (List.take lim <$> ProbOracleComp.query (true, (hessPairDecoder.decode request.2).1))

/-- Shared pass outcome calculation given the decoded output word, state, expected `H₂` challenge
word, and raw fork tag. -/
def hessPassOutcome (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (outWord : List Bool) (st : HessForkState) (h2Word : List Bool) (rawTag : ℕ) :
    HessPassResult :=
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let won := hessVerifyCheckWord P d sigStar h2Word &&
    !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)
  ⟨if won then rawTag else 0, idStar, uWord, vWord⟩

/-- Pure post-processing for `hessForkFinish` once `qidWord` has been queried for `idStar`. -/
@[expose] def hessForkFinishPost (P : DecodablePairingGroupFamily)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord qidWord : List Bool)
    (st : HessForkState) : HessPassResult :=
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let d := caller.groupParameters
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d caller.mpkWord qidWord uWord vWord
  let pt := encodeHashPoint idStar msgStar rWord
  let (h2Word, rawTag) :=
    match st.h2Table.find? (fun e => e.point == pt) with
    | some e => (e.chal, e.tag)
    | none =>
        match caller.h2Bank[st.h2Count]? with
        | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
        | none => ([], 0)
  hessPassOutcome P d outWord st h2Word rawTag

/-- Final check of one native forking pass: queries `H_BLS(idStar)` once and runs
`hessForkFinishPost`. -/
@[expose] noncomputable def hessForkFinish (P : DecodablePairingGroupFamily)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord : List Bool)
    (st : HessForkState) : FunctionOracleComp Bool HessPassResult :=
  let idStar := (hessTripleDecoder.decode outWord).1
  let lim := P.G₀.elemLenBound caller.groupParameters
  (fun qidWord => hessForkFinishPost P caller outWord qidWord st) <$>
    (List.take lim <$> ProbOracleComp.query (true, idStar))

/-- Input word prepared for the compiled saved-coin replay machine inside `hessForkPass`. -/
@[expose] def hessForkPrepare (P : PairingGroupFamily) (c e : ℕ) (caller : HessForkCaller P) :
    List Bool × List Bool :=
  let inp := encProd encUnary encBits (caller.secParam, caller.mpkWord)
  (caller.coins.take (c * (inp.length + 1) ^ e), inp)

/-- One complete native Hess IBS forking pass calling the outer BLS oracle (`Bool`). -/
@[expose] noncomputable def hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (caller : HessForkCaller P.toPairingGroupFamily) :
    FunctionOracleComp Bool HessPassResult := do
  let prep := hessForkPrepare P.toPairingGroupFamily c e caller
  let (outWord, st) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (hessForkStep P.toPairingGroupFamily caller))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) prep.1 prep.2)).run
    ⟨[], [], [], 0, 0⟩
  hessForkFinish P caller outWord st

/-- Two-pass spliced BLS forger body shared by `hessToBlsForger` and `hessBlsForgerBody`. -/
@[expose] noncomputable def hessTwoPassForger (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e n : ℕ) (d : P.G₀.Desc) (mpkWord coins : List Bool)
    (simA simV h2Bank1 h2Bank2 : List ℕ) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let res1 ← hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2Bank1⟩
  if res1.tag = 0 then
    return ([], [])
  else
    let j := res1.tag - 1
    let h2Splice := h2Bank1.take j ++ h2Bank2.drop j
    (fun res2 => (res1.idStar, hessExtractKeyWord P.toPairingGroupFamily d
      res1.uWord res1.vWord res2.uWord res2.vWord)) <$>
      hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2Splice⟩

/-- **Explicit uniform strict oracle-PPT BLS word forger** built from a compiled saved-coin Hess
IBS forger: samples the forger's coins, signing simulation banks, and two `H₂` answer banks, runs
one native forking pass, splices `H₂` at the named fork index, runs a second pass on the spliced
bank, and extracts a BLS signature via `hessExtractKeyWord`. -/
@[expose] noncomputable def hessToBlsForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD : ℕ) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n mpkWord => do
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let coins ← ProbOracleComp.sample (BitString.sampleList B)
    let simA ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let simV ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let h2Bank1 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    let h2Bank2 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    hessTwoPassForger P machine c e n d mpkWord coins simA simV h2Bank1 h2Bank2

/-! ### Polynomial-time and uniform strict oracle-PPT certificates for `hessToBlsForger` -/

private abbrev HessStepInput (P : PairingGroupFamily) : Type :=
  HessForkCaller P × (HessOracleOp × List Bool) × HessForkState

private abbrev encHessStepInput (P : PairingGroupFamily) : HessStepInput P ↪ List Bool :=
  encHandlerCall (encHessForkCaller P) encHessOracleOp encHessForkState

private abbrev HessSignCoreInput (P : PairingGroupFamily) : Type :=
  P.G₀.Desc × List Bool × List Bool × List Bool × ℕ × ℕ

private abbrev encHessSignCoreInput (P : PairingGroupFamily) : HessSignCoreInput P ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits (encProd encNat encNat))))

private theorem computableInPolyTime_listGetElemNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1[p.2]?)
      (encProd (encList encNat) encUnary) (encOption encNat) :=
  ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_hessForkSignCore (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : HessSignCoreInput P =>
        hessForkSignCore P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (encHessSignCoreInput P) (encProd encBits (encProd encHessH2Entry encWordPair)) := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_generator
  have _ := hessPairDecoder.computableInPolyTime
  have _ := computableInPolyTime_hessRecoverCommitWord P
  realize_ppt [hessForkSignCore, encodeHashPoint, encHessSignCoreInput, encWordPair]

private theorem isOraclePPTOn_hessForkStep (P : PairingGroupFamily) :
    IsOraclePPTOn (encHessStepInput P) (encProd encBits encHessForkState)
      (fun x : HessStepInput P => hessForkStep P x.1 x.2.1 x.2.2) := by
  have _ : ComputableInPolyTime
      (fun x : HessStepInput P => hessForkHashMsgStep P x.1 x.2.1.2 x.2.2)
      (encHessStepInput P) (encProd encBits encHessForkState) := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := computableInPolyTime_listGetElemNat
    realize_ppt [hessForkHashMsgStep, encHessStepInput, encHandlerCall]
  have _ : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => hessForkSignPost P p.1.1 p.1.2.1.2 p.2 p.1.2.2)
      (encProd (encHessStepInput P) encBits) (encProd encBits encHessForkState) := by
    have _ := computableInPolyTime_hessForkSignCore P
    realize_ppt [hessForkSignPost, encHessStepInput, encHandlerCall]
  have _ := hessPairDecoder.computableInPolyTime
  realize_oracle_ppt [hessForkStep, encHessStepInput]

private theorem isOraclePPTOn_hessForkFinish (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encHessForkState))
      encHessPassResult
      (fun p => hessForkFinish P p.1 p.2.1 p.2.2) := by
  have _ : ComputableInPolyTime
      (fun p : (HessForkCaller P.toPairingGroupFamily × List Bool × HessForkState) × List Bool =>
        hessForkFinishPost P p.1.1 p.1.2.1 p.2 p.1.2.2)
      (encProd (encProd (encHessForkCaller P.toPairingGroupFamily)
        (encProd encBits encHessForkState)) encBits)
      encHessPassResult := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := hessTripleDecoder.computableInPolyTime
    have _ := hessPairDecoder.computableInPolyTime
    have _ := computableInPolyTime_hessRecoverCommitWord P.toPairingGroupFamily
    have _ := computableInPolyTime_hessVerifyCheckWord P
    have _ := computableInPolyTime_listGetElemNat
    realize_ppt [hessForkFinishPost, hessPassOutcome, encodeHashPoint, encWordTriple, encWordPair]
  have _ := hessTripleDecoder.computableInPolyTime
  realize_ppt [hessForkFinish, encWordTriple, encWordPair]

private theorem length_mod_bits_le (a : ℕ) {q : ℕ} (hq : 0 < q) :
    (a % q).bits.length ≤ q.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt (Nat.mod_lt a hq))

private theorem isOraclePPTOn_hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp) (c e : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPTOn (encHessForkCaller P.toPairingGroupFamily) encHessPassResult
      (hessForkPass P machine c e) := by
  obtain ⟨cOrd, dOrd, hOrd⟩ := P.G₀.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cLim, dLim, hLim⟩ := (P.G₀.computableInPolyTime_elemLenBound
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))).polyBounded_length.exists_le
  obtain ⟨cSign, dSign, hSign⟩ :=
    (computableInPolyTime_hessForkSignCore P.toPairingGroupFamily).polyBounded_length.exists_le
  let base (N : ℕ) := 64 * (N + 1) + 64 * (cLim * (N + 1) ^ dLim) + 64
  let poly (N : ℕ) := base N + 64 * (cOrd * (N + 1) ^ dOrd) + 64 * (cSign * (base N) ^ dSign) + 64
  refine (hreplay.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encHessOracleOp) (stateEncoding := encHessForkState)
    (handler := hessForkStep P.toPairingGroupFamily) (by realize_ppt [hessForkPrepare])
    (isOraclePPTOn_hessForkStep P.toPairingGroupFamily)
    (ComputableInPolyTime.const (⟨[], [], [], 0, 0⟩ : HessForkState))
    (fun ca st => ∀ e ∈ st.h2Table, e.chal.length ≤ (P.G₀.order ca.groupParameters).bits.length)
    (fun _ _ h => False.elim (List.not_mem_nil h))
    (resources := fun ca w => poly (encProd (encHessForkCaller P.toPairingGroupFamily) encBits
      (ca, w)).length) ⟨poly, by fun_prop, fun _ => le_rfl⟩ ?_).bind_with
    (isOraclePPTOn_hessForkFinish P)
  intro ca ⟨op, w⟩ st hchal res hres
  set N := (encProd (encHessForkCaller P.toPairingGroupFamily) encBits (ca, w)).length with hN
  simp only [length_encProd, encHessForkCaller_apply, encBits_apply, encUnary_apply] at hN
  dsimp only [poly, base]
  have hNle : (P.G₀.encDesc ca.groupParameters).length + 1 ≤ N + 1 := by omega
  have hordLe : (P.G₀.order ca.groupParameters).bits.length ≤ cOrd * (N + 1) ^ dOrd :=
    (hOrd _).trans (by gcongr)
  have hlimLe : _ ≤ cLim * (N + 1) ^ dLim := (List.length_replicate ▸ hLim _).trans (by gcongr)
  have hcons {pt t v} : ∀ e ∈ (⟨pt, (v % P.G₀.order ca.groupParameters).bits, t⟩ : HessH2Entry) ::
      st.h2Table, e.chal.length ≤ (P.G₀.order ca.groupParameters).bits.length := fun e he =>
    (List.mem_cons.mp he).elim (· ▸ length_mod_bits_le v (P.G₀.prime_order _).pos) (hchal e)
  simp only [hessForkStep] at hres
  cases op with
  | hashId | extract =>
      supp_cases hres
      exact ⟨hchal, (List.length_take_le _ _).trans (by omega), by enc_len [encHessForkState_apply]⟩
  | hashMsg =>
      supp_cases hres
      dsimp only [hessForkHashMsgStep]
      cases hfind : st.h2Table.find? (fun e => e.point == w) with
      | some e => exact ⟨hchal, (hchal e (List.mem_of_find?_eq_some hfind)).trans (by omega),
          by enc_len [encHessForkState_apply]⟩
      | none => cases hget : ca.h2Bank[st.h2Count]? with
          | none => exact ⟨hchal, by simp, by enc_len [encHessForkState_apply]⟩
          | some vNat =>
              have _ := length_le_length_encList encNat ca.h2Bank
              have _ := (List.getElem?_eq_some_iff.mp hget).1
              have hv := length_mod_bits_le vNat (P.G₀.prime_order ca.groupParameters).pos
              exact ⟨hcons, hv.trans (by omega),
                by enc_len [encHessForkState_apply, encHessH2Entry_apply]⟩
  | sign =>
      supp_cases hres with ⟨_, ⟨reply, _, rfl⟩, rfl⟩
      dsimp only [hessForkSignPost]
      have _ := (List.length_take_le (P.G₀.elemLenBound ca.groupParameters) reply).trans hlimLe
      have hsim := SizedListEncoding.length_getD_le (encA := encNat) (encL := encList encNat)
      have _ := hsim ca.simA st.used 0 (by simp [encNat_apply])
      have _ := hsim ca.simV st.used 0 (by simp [encNat_apply])
      have hcoreLe := (hSign (ca.groupParameters, ca.mpkWord, w,
          reply.take (P.G₀.elemLenBound ca.groupParameters), ca.simA.getD st.used 0,
          ca.simV.getD st.used 0)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (show _ ≤ base N by enc_len [encHessSignCoreInput, base]) _))
      exact ⟨hcons, by enc_len [base] at hcoreLe ⊢, by
        rcases hcore : hessForkSignCore P.toPairingGroupFamily ca.groupParameters ca.mpkWord w
          (reply.take (P.G₀.elemLenBound ca.groupParameters)) (ca.simA.getD st.used 0)
          (ca.simV.getD st.used 0) with ⟨sigW, h2E, dm⟩
        rw [hcore] at hcoreLe
        enc_len [encHessForkState_apply, encWordPair, base] at hcoreLe ⊢⟩

/-- **`hessToBlsForger` is uniform strict oracle-PPT** (`IsOraclePPT (encProd encBits encBits)`):
all bank sampling, both native forking passes, splicing, and key extraction run in strict
oracle-PPT whenever `description` is computable in polynomial time. -/
theorem isOraclePPT_hessToBlsForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPT (encProd encBits encBits)
      (hessToBlsForger P description machine c e keyC keyD) := by
  have _ := computableInPolyTime_savedCoinBudget c e keyC keyD
  have _ := isOraclePPTOn_hessForkPass P machine c e hreplay
  have _ := computableInPolyTime_hessExtractKeyWord P.toPairingGroupFamily
  realize_ppt [hessToBlsForger, hessTwoPassForger]

/-! ### Two-oracle simulation, presampling, and `OracleComp.Forking` specification -/

section TwoOracle

variable {G H : Type}

/-- Two-oracle specification separating `H₁ : List Bool → G` (left) from fresh `H₂` misses
`List Bool → H` (right). -/
abbrev TwoSpec (G H : Type) : OracleSpec (List Bool ⊕ List Bool) :=
  (fun _ : List Bool => G) ⊕ₒ (fun _ : List Bool => H)

/-- Online two-oracle handler answering `H₁` lazily via `ROMSignature.oracle G` and fresh `H₂`
misses uniformly in `H`. -/
@[expose] noncomputable def twoOnline [Fintype G] [Nonempty G] [Fintype H] [Nonempty H] :
    (q : List Bool ⊕ List Bool) → StateT (List (List Bool × G)) PMF (TwoSpec G H q)
  | .inl id => ROMSignature.oracle G id
  | .inr _ => fun h1c => (PMF.uniformOfFintype H).map (·, h1c)

/-- Evaluate the `.inr` (`H₂` fresh-miss) queries of a `TwoSpec` program from a saved list `tape`
while preserving `.inl` (`H₁`) queries. -/
@[expose] def evalH2Tape [Zero H] {α : Type} (comp : OracleComp (TwoSpec G H) α) (tape : List H) :
    OracleComp (fun _ : List Bool => G) α :=
  Prod.fst <$> (OracleComp.interpret
    (m := StateT (List H) (OracleComp (fun _ : List Bool => G)))
    (OracleComp.sumHandler (fun q t => (·, t) <$> OracleComp.query q)
      (fun _ t => pure (t.headD 0, t.tail)))
    comp).run tape

/-- Evaluating a pure `TwoSpec` computation on a tape returns the value directly. -/
theorem evalH2Tape_pure [Zero H] {α : Type} (a : α) (tape : List H) :
    evalH2Tape (G := G) (H := H) (pure a) tape = pure a := by
  simp only [evalH2Tape, interp_norm, map_pure]

/-- Stepping `evalH2Tape` across a left (`H₁`) query preserves `tape`. -/
theorem evalH2Tape_query_inl_bind [Zero H] {α : Type} (id : List Bool)
    (cont : G → OracleComp (TwoSpec G H) α) (tape : List H) :
    evalH2Tape (OracleComp.query (spec := TwoSpec G H) (.inl id) >>= cont) tape =
      (OracleComp.query id >>= fun qid => evalH2Tape (cont qid) tape) := by
  simp only [evalH2Tape, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.sumHandler, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]

/-- Stepping `evalH2Tape` across a right (`H₂`) query consumes the head of `tape`. -/
theorem evalH2Tape_query_inr_bind [Zero H] {α : Type} (pt : List Bool)
    (cont : H → OracleComp (TwoSpec G H) α) (tape : List H) :
    evalH2Tape (OracleComp.query (spec := TwoSpec G H) (.inr pt) >>= cont) tape =
      evalH2Tape (cont (tape.headD 0)) tape.tail := by
  simp only [evalH2Tape, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.sumHandler, pure_bind]

/-- Evaluate the `.inl` (`H₁`) queries of a `TwoSpec` program purely using `f` while preserving
`.inr` (`H₂` fresh-miss) queries. -/
@[expose] def evalH1Pure {α : Type} (f : List Bool → G) (comp : OracleComp (TwoSpec G H) α) :
    OracleComp (fun _ : List Bool => H) α :=
  OracleComp.interpret (OracleComp.sumHandler (fun q => pure (f q)) OracleComp.query) comp

private theorem evalH1Pure_bind {α β : Type} (f : List Bool → G)
    (comp : OracleComp (TwoSpec G H) α) (cont : α → OracleComp (TwoSpec G H) β) :
    evalH1Pure f (comp >>= cont) = evalH1Pure f comp >>= fun a => evalH1Pure f (cont a) :=
  OracleComp.interpret_bind _ comp cont

/-- Pure `H₁` evaluation of `evalH2Tape comp tape` equals the first component of
`runWithAnswers 0 (evalH1Pure f comp) tape`. -/
theorem evalPure_evalH2Tape [Zero H] {α : Type} (f : List Bool → G)
    (comp : OracleComp (TwoSpec G H) α) (tape : List H) :
    OracleComp.evalPure f (evalH2Tape comp tape) =
      (OracleComp.runWithAnswers 0 (evalH1Pure f comp) tape).1 := by
  induction comp using OracleComp.induction generalizing tape with
  | pure a => rfl
  | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases q with id | pt
      · simp only [evalH1Pure, interp_norm, pure_bind]
        exact ih (f id) tape
      · simp only [evalH1Pure, interp_norm, OracleComp.runWithAnswers_query_bind]
        exact ih (tape.headD 0) tape.tail

/-- Online execution under `twoOnline` equals presampling a fresh `H₂` answer vector of length `m`
and running `evalH2Tape` against `ROMSignature.oracle G`. -/
theorem runWith_evalH2Tape_eq_presample [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    [Zero H] {α : Type} {m : ℕ} (comp : OracleComp (TwoSpec G H) α)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) comp m)
    (h1 : List (List Bool × G)) :
    ((OracleComp.interpret (twoOnline (G := G) (H := H)) comp).run h1).map Prod.fst =
      (PMF.uniformOfFintype (Fin m → H)).bind fun h2 =>
        (OracleComp.runWith (ROMSignature.oracle G) (evalH2Tape comp (List.ofFn h2)) h1).map
          Prod.fst := by
  induction hcost generalizing h1 with
  | pure a n => simp only [interp_norm, evalH2Tape_pure, runWith_norm, pmf_norm, PMF.bind_const]
  | liftBind q cont n _ ih =>
      rcases q with id | pt
      · simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline,
          pmf_norm, Sum.elim_inl, Nat.add_zero]
        rw [PMF.bind_congr_on_support _ _ _ fun qh _ => ih qh.1 qh.2]
        conv_rhs =>
          arg 2
          ext h2
          rw [evalH2Tape_query_inl_bind]
          simp only [runWith_norm, pmf_norm]
        pmf_swap
      · simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline,
          pmf_norm]
        change _ = (PMF.uniformOfFintype (Fin (n + 1) → H)).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle G) (evalH2Tape _ (List.ofFn h2)) h1).map Prod.fst
        rw [PMF.bind_congr_on_support _ _ _ fun v _ => ih v h1]
        conv_rhs =>
          rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_fin_succ,
            Probability.PMF.pi_uniformOfFintype]
        simp only [pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        peel_binds v h2
        rw [evalH2Tape_query_inr_bind]
        simp only [List.headD_cons, List.tail_cons]

private theorem evalH1Pure_isQueryBounded {α : Type} (f : List Bool → G)
    {comp : OracleComp (TwoSpec G H) α} {m : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) comp m) :
    (evalH1Pure f comp).IsQueryBounded m :=
  h.interpret fun
    | .inl id => .pure (f id) 0
    | .inr pt => OracleComp.IsCostBounded.query pt

end TwoOracle

section ForkModel

/-- One step of the two-oracle simulated pass: queries `H₁` on `.inl` and fresh `H₂` misses on
`.inr`, using fixed `(simA, simV)` banks for simulated signing. -/
@[expose] def hessH1H2Step (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ZMod (P.G₀.order d))
    {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d)) (req : HessOracleOp × List Bool) :
    StateT HessForkState (OracleComp (TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))))
      (List Bool) := fun st =>
  match req.1 with
  | .hashId =>
      (fun qid => (P.G₀.encode d qid, { st with used := st.used + 1 })) <$>
        OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (.inl req.2)
  | .extract =>
      (fun qid => (P.G₀.encode d (s • qid),
        { st with extracted := req.2 :: st.extracted, used := st.used + 1 })) <$>
        OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (.inl req.2)
  | .sign =>
      (fun qid =>
        let a := (List.ofFn fun i => (simA i).val).getD st.used 0
        let v := (List.ofFn fun i => (simV i).val).getD st.used 0
        let (sigWord, h2Entry, dm) := hessForkSignCore P d (P.G₁.encode d (s • P.G₁.generator d))
          req.2 (P.G₀.encode d qid) a v
        (sigWord, ⟨h2Entry :: st.h2Table, st.extracted, dm :: st.signed,
          st.h2Count, st.used + 1⟩)) <$>
        OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d)))
          (.inl (hessPairDecoder.decode req.2).1)
  | .hashMsg =>
      match st.h2Table.find? (fun e => e.point == req.2) with
      | some e => pure (e.chal, { st with used := st.used + 1 })
      | none =>
          (fun v =>
            let vW := P.G₀.encScalar d v
            (vW, ⟨⟨req.2, vW, st.h2Count + 1⟩ :: st.h2Table, st.extracted, st.signed,
              st.h2Count + 1, st.used + 1⟩)) <$>
            OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (.inr req.2)

/-- Two-oracle loop running a fixed-coin forger against `hessH1H2Step`. -/
private def hessH1H2Loop (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ZMod (P.G₀.order d))
    {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    OracleComp (TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (List Bool × HessForkState) :=
  (OracleComp.interpret (hessH1H2Step P d s simA simV) prog).run st

/-- Two-oracle finish checking validity and freshness of `outWord`, querying `H₁(idStar)` and, on
an `H₂` miss, querying `.inr pt`. -/
@[expose] def hessH1H2Finish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (outWord : List Bool) (st : HessForkState) :
    OracleComp (TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d)))
      (HessPassResult × List (List Bool)) := do
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let qid ← OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (.inl idStar)
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uWord vWord
  let pt := encodeHashPoint idStar msgStar rWord
  let (h2Word, rawTag) ←
    match st.h2Table.find? (fun e => e.point == pt) with
    | some e => pure (e.chal, e.tag)
    | none =>
        (fun v => (P.G₀.encScalar d v, st.h2Count + 1)) <$>
          OracleComp.query (spec := TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d))) (.inr pt)
  return (hessPassOutcome P d outWord st h2Word rawTag, st.extracted)

/-- Complete two-oracle pass from state `st`. -/
def hessH1H2From (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    OracleComp (TwoSpec (P.G₀.Carrier d) (ZMod (P.G₀.order d)))
      (HessPassResult × List (List Bool)) := do
  let (out, st') ← hessH1H2Loop P.toPairingGroupFamily d s simA simV prog st
  hessH1H2Finish P d s out st'

/-- Single-pass `H₁`-only program induced by fixing the `H₂` answer vector `h2`. -/
@[expose] def hessPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (HessPassResult × List (List Bool)) :=
  evalH2Tape (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩) (List.ofFn h2)

/-- Single-pass `H₂`-only program in `OracleComp.Forking` format induced by fixing `H₁ := f`. -/
@[expose] def hessH2ForkProg (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => ZMod (P.G₀.order d))
      (Option ℕ × (HessPassResult × List (List Bool))) :=
  (fun p => (if p.1.tag = 0 then none else some (p.1.tag - 1), p)) <$>
    evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)

/-- Running `hessH1H2From` on a pure output word reduces directly to `hessH1H2Finish`. -/
theorem hessH1H2From_pure (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (out : List Bool) (st : HessForkState) :
    hessH1H2From P d s simA simV (pure out) st = hessH1H2Finish P d s out st := by
  simp only [hessH1H2From, hessH1H2Loop, interp_norm, pure_bind]

/-- Stepping `hessH1H2From` across a single oracle query delegates to `hessH1H2Step`. -/
theorem hessH1H2From_query_bind (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool)
    (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    hessH1H2From P d s simA simV
        (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) req >>= k) st =
      (hessH1H2Step P.toPairingGroupFamily d s simA simV req st >>= fun p =>
        hessH1H2From P d s simA simV (k p.1) p.2) := by
  simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, bind_assoc]

/-- A `rem`-query-bounded forger induces at most `rem + 1` fresh `H₂` queries in `hessH1H2From`. -/
theorem hessH1H2From_h2Cost (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B rem : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)}
    (hb : prog.IsQueryBounded rem) (st : HessForkState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (hessH1H2From P d s simA simV prog st) (rem + 1) := by
  refine (hb.run_interpret ?_ st).bind ?_
  · rintro ⟨op, w⟩ s
    cases op with
    | hashId | extract | sign =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (Sum.inl _)).mono (by simp))
    | hashMsg =>
        dsimp only [StateT.run, hessH1H2Step]
        cases s.h2Table.find? (fun e => e.point == w) with
        | some _ => exact .pure _ 1
        | none =>
            exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (OracleComp.IsCostBounded.query (Sum.inr w))
  · rintro ⟨out, st'⟩
    dsimp only [hessH1H2Finish]
    refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      (Sum.inl _)).bind (m := 1) fun _ => ?_).mono (by simp)
    cases st'.h2Table.find? _ with
    | some _ => exact .pure _ 1
    | none =>
        exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
            (Sum.inr _))).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero 1).le

/-- Correspondence between the word-level `h2Table` in `HessForkState` and `h2Cache` in
`HessGameState`, ensuring every zero-tag entry comes from a signed `(id, msg)` pair. -/
structure HessForkH2Rel (P : PairingGroupFamily) (d : P.G₀.Desc)
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d))) : Prop where
  /-- Table points and challenges agree pointwise with `h2Cache`. -/
  map_eq : st.h2Table.map (fun e => (e.point, e.chal)) =
    h2Cache.map (fun p => (p.1, P.G₀.encScalar d p.2))
  /-- Every zero-tag entry was programmed by a prior signing query on its `(id, msg)` pair. -/
  zero_signed : ∀ e ∈ st.h2Table,
    e.tag = 0 → ∃ id msg r, e.point = encodeHashPoint id msg r ∧ (id, msg) ∈ st.signed

private theorem find?_eq_lookup_of_rel {P : PairingGroupFamily} {d : P.G₀.Desc}
    {st : HessForkState} {h2Cache : List (List Bool × ZMod (P.G₀.order d))}
    (hrel : HessForkH2Rel P d st h2Cache) (pt : List Bool) :
    (st.h2Table.find? (fun e => e.point == pt)).map HessH2Entry.chal =
      (@List.lookup (List Bool) _ instBEqOfDecidableEq pt h2Cache).map (P.G₀.encScalar d) := by
  rw [@List.lookup_beq_congr (List Bool) _ instBEqOfDecidableEq
    (by
      let _ : BEq (List Bool) := instBEqOfDecidableEq
      infer_instance) List.instBEq]
  have h := hrel.map_eq
  clear hrel
  generalize st.h2Table = tbl at h ⊢
  induction tbl generalizing h2Cache with
  | nil => cases h2Cache <;> simp_all
  | cons e es ih =>
      cases h2Cache with
      | nil => simp at h
      | cons p ps =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hpe, hc⟩, htail⟩ := h
          by_cases hpt : e.point = pt
          · simp only [List.find?_cons, List.lookup, hpt, ← hpe, beq_self_eq_true, Option.map_some,
              hc]
          · simp only [List.find?_cons, List.lookup, beq_false_of_ne hpt, ← hpe,
              beq_false_of_ne (Ne.symm hpt)]
            exact ih htail

private theorem hessH2_oracle_cases {P : PairingGroupFamily} {d : P.G₀.Desc}
    {st : HessForkState} {h2Cache : List (List Bool × ZMod (P.G₀.order d))}
    (hrel : HessForkH2Rel P d st h2Cache) (pt : List Bool) :
    (∀ e, st.h2Table.find? (fun x => x.point == pt) = some e →
      ∃ v, e.chal = P.G₀.encScalar d v ∧
        ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2Cache = PMF.pure (v, h2Cache)) ∧
    (st.h2Table.find? (fun x => x.point == pt) = none →
      ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2Cache =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
          PMF.pure (v, (pt, v) :: h2Cache)) := by
  have hfl := find?_eq_lookup_of_rel hrel pt
  cases hlook : @List.lookup (List Bool) _ instBEqOfDecidableEq pt h2Cache with
  | none =>
      rw [hlook] at hfl
      refine ⟨fun e hfind => by simp [hfind] at hfl, fun _ =>
        ROMSignature.run_oracle_of_lookup_eq_none (Digest := ZMod (P.G₀.order d)) hlook⟩
  | some v =>
      rw [hlook] at hfl
      refine ⟨fun e hfind => ⟨v, Option.some.inj (by simpa [hfind] using hfl),
        ROMSignature.run_oracle_of_lookup_eq_some (Digest := ZMod (P.G₀.order d)) hlook⟩,
        fun hfind => by simp [hfind] at hfl⟩

/-- Online two-oracle execution of `hessH1H2From` (with lazy `ROMSignature.oracle G₀` on `.inl`
and online uniform `ZMod q` on `.inr`) equals running `prog` with `hessSimPairOracle` on the
presampled `(simA, simV)` tape followed by `hessGameFinish`. -/
theorem run_hessH1H2From_eq_simPresampled (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded rem)
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState)
    (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hused : st.used + rem ≤ B) (hrel : HessForkH2Rel P.toPairingGroupFamily d st h2Cache) :
    let tape := (List.ofFn fun i : Fin B => (simA i, simV i)).drop st.used
    ((OracleComp.interpret (twoOnline (G := P.G₀.Carrier d) (H := ZMod (P.G₀.order d)))
        (hessH1H2From P d s simA simV prog st)).run h1).map
        (fun ((res, _), _) => decide (res.tag ≠ 0)) =
      (((OracleComp.interpret
        (OracleComp.withSampleList (0, 0) (hessSimPairOracle P.toPairingGroupFamily d s))
        prog).run (⟨h1, h2Cache, st.extracted, st.signed⟩, tape)).bind fun (outWord, gState, _) =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode outWord, gState)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  induction hb generalizing h1 st h2Cache with
  | pure out _ =>
      set tri := hessTripleDecoder.decode out
      simp only [hessH1H2From_pure, hessH1H2Finish, hessGameFinish, OracleComp.run_interpret_pure,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline, pmf_norm]
      peel_binds qh
      set pt := encodeHashPoint tri.1 tri.2.1 (hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qh.1)
        (hessPairDecoder.decode tri.2.2).1 (hessPairDecoder.decode tri.2.2).2)
      cases hfind : st.h2Table.find? (fun e => e.point == pt) with
      | some e =>
          obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel pt).1 e hfind
          simp only [hor, OracleComp.run_interpret_pure, pmf_norm, pure_bind, hessPassOutcome, hce]
          refine congrArg PMF.pure ?_
          split_ifs with hwon
          · rw [hwon]
            refine decide_eq_true fun h0 => ?_
            obtain ⟨_, _, _, hpt', hmem'⟩ :=
              hrel.zero_signed e (List.mem_of_find?_eq_some hfind) h0
            obtain ⟨rfl, rfl, _⟩ := encodeHashPoint_eq_iff.mp (hpt'.symm.trans (beq_iff_eq.mp
              (List.find?_some (p := fun x : HessH2Entry => x.point == pt) hfind)))
            simp [tri, hmem'] at hwon
          · simp_all
      | none =>
          simp only [(hessH2_oracle_cases hrel pt).2 hfind, map_eq_bind_pure_comp, bind_assoc,
            OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline,
            Function.comp_def, pure_bind, OracleComp.run_interpret_pure, pmf_norm, hessPassOutcome]
          peel_binds v
          exact congrArg PMF.pure (by split_ifs <;> simp_all)
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      have hlt : st.used < B := by omega
      have hused' : st.used + 1 + rem ≤ B := by omega
      simp only [hessH1H2From_query_bind, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.withSampleList]
      rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
      simp only [List.headD_cons, List.tail_cons, pmf_norm]
      cases op with
      | hashId | extract | sign =>
          simp only [hessH1H2Step, hessSimPairOracle, hessOracleWithSign, map_eq_bind_pure_comp,
            OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline,
            Function.comp_def, OracleComp.run_interpret_pure, pmf_norm]
          peel_binds qh
          first
          | exact ih _ qh.2 _ h2Cache hused' ⟨hrel.map_eq, hrel.zero_signed⟩
          | (have hval : ((simV ⟨st.used, hlt⟩).val % P.G₀.order d).bits =
                P.G₀.encScalar d (simV ⟨st.used, hlt⟩) := by
              rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
              rfl
             simp only [hessForkSignCore, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
               ↓reduceDIte, Option.getD_some, hval, P.G₀.smul_encode, ZMod.natCast_zmod_val]
             exact ih _ qh.2 _ _ hused' ⟨by simp [hrel.map_eq], fun e he h0 =>
               (List.mem_cons.mp he).elim
                 (fun h => ⟨_, _, _, congrArg HessH2Entry.point h, List.mem_cons_self⟩)
                 (fun he' => let ⟨i, m, r, hp, hm⟩ := hrel.zero_signed e he' h0
                   ⟨i, m, r, hp, List.mem_cons_of_mem _ hm⟩)⟩)
      | hashMsg =>
          simp only [hessH1H2Step, hessSimPairOracle, hessOracleWithSign]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel w).1 e hfind
              simp only [hor, OracleComp.run_interpret_pure, hce, pmf_norm]
              exact ih _ h1 { st with used := st.used + 1 } h2Cache hused'
                ⟨hrel.map_eq, hrel.zero_signed⟩
          | none =>
              simp only [(hessH2_oracle_cases hrel w).2 hfind, map_eq_bind_pure_comp,
                OracleComp.run_interpret_bind, OracleComp.run_interpret_query, twoOnline,
                Function.comp_def, OracleComp.run_interpret_pure, pmf_norm]
              peel_binds v
              exact ih _ h1 _ _ hused' ⟨by simp [hrel.map_eq], fun e he h0 =>
                (List.mem_cons.mp he).elim (fun h => absurd (h ▸ h0) (Nat.succ_ne_zero _))
                  (fun he' => hrel.zero_signed e he' h0)⟩

/-- Query-log invariant for `runWithAnswers` on `evalH1Pure f (hessH1H2Loop ...)`: every nonzero
entry tag `j + 1` points to `queries[j]? = some e.point` with
`e.chal = encScalar (answers.getD j 0)`. -/
private structure HessRunInv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (answers : List (ZMod (P.G₀.order d))) (st : HessForkState)
    (queries : List (List Bool)) : Prop where
  len_eq : queries.length = st.h2Count
  entries : ∀ e ∈ st.h2Table,
    e.tag = 0 ∨ ∃ j < queries.length, e.tag = j + 1 ∧
      queries[j]? = some e.point ∧ e.chal = P.G₀.encScalar d (answers.getD j 0)

private theorem hessH1H2Loop_runWithAnswers_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (answers : List (ZMod (P.G₀.order d))) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (queries : List (List Bool)) (hinv : HessRunInv P d answers st queries) :
    let run := OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2Loop P d s simA simV prog st)) (answers.drop queries.length)
    HessRunInv P d answers run.1.2 (queries ++ run.2) := by
  let hStep : HessOracleOp × List Bool →
      StateT HessForkState (OracleComp (fun _ : List Bool => ZMod (P.G₀.order d))) (List Bool) :=
    fun req s' => evalH1Pure f (hessH1H2Step P d s simA simV req s')
  have hloop : ∀ prog st, evalH1Pure f (hessH1H2Loop P d s simA simV prog st) =
      (OracleComp.interpret hStep prog).run st := by
    intro prog st
    induction prog using OracleComp.induction generalizing st with
    | pure a => rfl
    | query_bind q k ih =>
        rw [PFunctor.FreeM.bind_eq_bind]
        simp only [hessH1H2Loop, evalH1Pure_bind, interp_norm, hStep]
        exact congrArg (Bind.bind _) (funext fun p => ih p.1 p.2)
  rw [hloop]
  refine OracleComp.runWithAnswers_run_interpret_invariant 0 hStep answers (HessRunInv P d answers)
    (fun ⟨op, w⟩ s' qs hi => ?_) prog st queries hinv
  cases op with
  | hashId | extract | sign =>
      simp only [hStep, StateT.run, hessH1H2Step, evalH1Pure, interp_norm, map_pure,
        OracleComp.runWithAnswers_pure, OracleComp.runWithAnswersState,
        OracleComp.runWithAnswersOutput, List.append_nil]
      refine ⟨hi.len_eq, ?_⟩
      first
      | exact hi.entries
      | exact fun e he => (List.mem_cons.mp he).elim (fun h => Or.inl (h ▸ rfl)) (hi.entries e)
  | hashMsg =>
      simp only [hStep, StateT.run, hessH1H2Step]
      cases s'.h2Table.find? (fun e => e.point == w) with
      | some e =>
          simp only [evalH1Pure, interp_norm, OracleComp.runWithAnswers_pure,
            OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput, List.append_nil]
          exact ⟨hi.len_eq, hi.entries⟩
      | none =>
          simp only [map_eq_bind_pure_comp, evalH1Pure, interp_norm, Function.comp_def,
            OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
            OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput]
          refine ⟨by simp [hi.len_eq], fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inr ⟨qs.length, by simp, by simp [hi.len_eq], by simp,
              by simp [List.getD_eq_getElem?_getD]⟩
          · rcases hi.entries e he' with h0 | ⟨j, hjl, htj, hqj, hcj⟩
            · exact Or.inl h0
            · exact Or.inr ⟨j, by simp; omega, htj, List.getElem?_append_left hjl ▸ hqj, hcj⟩

/-- Specification of one `runWithAnswers` pass of `hessH2ForkProg`: the returned tag is always
bounded by `queries.length`, and any positive tag `j + 1` certifies verification against `h2 j`,
non-extraction of `idStar`, and that query `j` in `queries` equals the exact `H₂` point of the
recovered commitment. -/
theorem hessH2ForkProg_runWithAnswers_spec (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    {tagOpt : Option ℕ} {res : HessPassResult} {extracted : List (List Bool)}
    {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers 0
      (hessH2ForkProg P d s simA simV f prog) (List.ofFn h2) =
        ((tagOpt, res, extracted), queries)) :
    res.tag ≤ queries.length ∧
      ∀ j : Fin (B + 1), res.tag = j.val + 1 →
        let rW := hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f res.idStar))
          res.uWord res.vWord
        ∃ sigStar msgStar : List Bool,
          hessPairDecoder.decode sigStar = (res.uWord, res.vWord) ∧
          hessVerifyCheckWord P d sigStar (P.G₀.encScalar d (h2 j)) = true ∧
          res.idStar ∉ extracted ∧
          queries[j.val]? = some (encodeHashPoint res.idStar msgStar rW) := by
  rcases Prod.mk.inj hout with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨_, h2'⟩
  rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
  have hinv := hessH1H2Loop_runWithAnswers_inv P.toPairingGroupFamily d s simA simV
    (List.ofFn h2) f prog ⟨[], [], [], 0, 0⟩ [] ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hinv
  rcases hlrun : OracleComp.runWithAnswers 0
    (evalH1Pure f (hessH1H2Loop P.toPairingGroupFamily d s simA simV prog ⟨[], [], [], 0, 0⟩))
    (List.ofFn h2) with ⟨⟨outW, st'⟩, qs⟩
  simp only [hlrun] at hinv
  rcases htri : hessTripleDecoder.decode outW with ⟨idStar, msgStar, sigStar⟩
  rcases huv : hessPairDecoder.decode sigStar with ⟨uWord, vWord⟩
  set pt := encodeHashPoint idStar msgStar (hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f idStar)) uWord vWord)
  dsimp only
  simp only [hessH2ForkProg, hessH1H2From, evalH1Pure_bind, OracleComp.runWithAnswers_map,
    OracleComp.runWithAnswers_bind, hlrun]
  simp only [hessH1H2Finish, htri, huv, evalH1Pure, interp_norm, pure_bind]
  cases hfind : st'.h2Table.find? (fun e => e.point == pt) with
  | some e =>
      simp only [interp_norm, hessPassOutcome, htri, huv, OracleComp.runWithAnswers_pure,
        List.append_nil]
      have hpe := beq_iff_eq.mp (List.find?_some (p := fun e : HessH2Entry => e.point == pt) hfind)
      split_ifs with hwon
      · rcases hinv.entries e (List.mem_of_find?_eq_some hfind) with
          h0 | ⟨j', hjl', htj', hqj', hcj'⟩
        · exact ⟨by simp [h0], fun j hj => by simp [h0] at hj⟩
        · refine ⟨by omega, fun j hj => ?_⟩
          have hjeq : j' = j.val := by omega
          rw [hjeq, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hcj'
          simp only [j.isLt, ↓reduceDIte, Option.getD_some] at hcj'
          simp only [hcj', Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            List.contains_iff_mem] at hwon
          exact ⟨sigStar, msgStar, huv, hwon.1.1, hwon.1.2, by simpa [hpe, hjeq] using hqj'⟩
      · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩
  | none =>
      simp only [map_eq_bind_pure_comp, bind_assoc, interp_norm, pure_bind, Function.comp_def,
        hessPassOutcome, htri, huv, OracleComp.runWithAnswers_query_bind,
        OracleComp.runWithAnswers_pure]
      split_ifs with hwon
      · refine ⟨by simp [hinv.len_eq], fun j hj => ?_⟩
        have hlenEq : qs.length = j.val := by
          have := hinv.len_eq
          omega
        have hhd : ((List.ofFn h2).drop qs.length).headD 0 = h2 j := by
          rw [List.headD_eq_head?_getD, List.head?_drop, hlenEq, List.getElem?_ofFn]
          simp [j.isLt]
        simp only [hhd, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          List.contains_iff_mem] at hwon
        exact ⟨sigStar, msgStar, huv, hwon.1.1, hwon.1.2, by simp [← hlenEq]⟩
      · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩

/-- Tag, query-length, and `validIndex` bounds for one `runWithAnswers` pass of `hessH1H2From`,
shared by `hessBlsForgerBody_eq_twoPass` and `succProbability_hessSimGame_le_idealBlsGame`. -/
theorem hessH2ForkProg_tag_bounds (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded B) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    {res : HessPassResult} {extracted : List (List Bool)} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)) (List.ofFn h2) =
        ((res, extracted), queries)) :
    res.tag ≤ queries.length ∧ queries.length ≤ B + 1 ∧
      (OracleComp.validIndex (B + 1) queries.length
        (if res.tag = 0 then none else some (res.tag - 1))).isSome =
        decide (res.tag ≠ 0) := by
  have hspec := (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2 (by
    simp only [hessH2ForkProg, OracleComp.runWithAnswers_map, hout]
    rfl)).1
  have hlen := (evalH1Pure_isQueryBounded f
    (hessH1H2From_h2Cost P d s simA simV hb ⟨[], [], [], 0, 0⟩)).length_runWithAnswers_le 0
      (List.ofFn h2)
  rw [hout] at hlen
  dsimp only at hlen
  refine ⟨hspec, hlen, ?_⟩
  cases htag : res.tag with
  | zero => simp [OracleComp.validIndex]
  | succ t =>
      have hlt2 : t < queries.length := by omega
      have hlt1 : t < B + 1 := by omega
      simp only [OracleComp.validIndex, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Option.bind_some, hlt1, hlt2, and_self, ↓reduceDIte, Option.isSome_some, ne_eq,
        not_false_eq_true, decide_true]

end ForkModel

end Cslib.Crypto.Protocols.HessIBS
