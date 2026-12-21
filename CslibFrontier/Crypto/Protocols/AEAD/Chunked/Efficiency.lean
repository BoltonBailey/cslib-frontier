/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.Chunked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Efficiency certificate for chunked INT-CTXT reduction

This module supplies the direct strict oracle-PPT efficiency certificate
`Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_chunkCIToSingleCI` for the multi-message chunked
ciphertext-integrity reduction `Cslib.Crypto.Protocols.AEAD.chunkCIToSingleCI`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.encChunkCIQuery`, `Cslib.Crypto.Protocols.AEAD.encChunkCiphertext`,
  `Cslib.Crypto.Protocols.AEAD.encChunkScheduleInput`: canonical bit-string encodings for word-level
  chunked INT-CTXT queries, ciphertexts, and chunk schedules.
* `Cslib.Crypto.Protocols.AEAD.chunkCICodec`, `Cslib.Crypto.Protocols.AEAD.lowerEncQuery`: oracle
  codec and reply-capped word-level single-chunk encryption lowering.
* `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_chunkCIToSingleCI`: direct `IsOraclePPTOn` efficiency
  witness proving that lowering `chunkCIToSingleCI` to `FunctionOracleComp Unit` preserves strict
  oracle-PPT complexity for every polynomial-time chunk schedule and reply bound.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM

/-- Framed bit-string encoding of a word-level `ChunkCIQuery`. -/
enc_structure encChunkCIQuery : ChunkCIQuery (List Bool) (List Bool) where
  chunks : (encList encBits), msgNonce : encBits

/-- Framed bit-string encoding of a word-level `ChunkCiphertext`. -/
enc_structure encChunkCiphertext : ChunkCiphertext (List Bool) (List Bool) where
  msgNonce : encBits, chunks : (encList encBits)

/-- Encoding for the per-chunk schedule input `((caller, msgNonce), (idx, isFinal))`. -/
abbrev encChunkScheduleInput {α : Type} (input : α ↪ List Bool) :
    ((α × List Bool) × ℕ × Bool) ↪ List Bool :=
  encProd (encProd input encBits) (encProd encUnary encBool)

private def chunkCIQueryDecoder : PartialDecoder encChunkCIQuery :=
  PartialDecoder.checked
    (fun word =>
      ((PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
          (PartialDecoder.ofDecoder Decoder.bits)).decode word).map
        fun (p : List (List Bool) × List Bool) => ⟨p.1, p.2⟩)
    (fun q => by
      have h := (PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
        (PartialDecoder.ofDecoder Decoder.bits)).decode_enc (q.chunks, q.msgNonce)
      have hEnc : encChunkCIQuery q = encProd (encList encBits) encBits (q.chunks, q.msgNonce) :=
        rfl
      rw [hEnc, h]
      rfl)
    (by
      have h := (PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
        (PartialDecoder.ofDecoder Decoder.bits)).computable
      realize_ppt)

/-- Oracle codec lifting a word-level chunked INT-CTXT adversary (`FunctionOracleComp Unit`) into
a typed `ProbOracleComp` over `ChunkCIQuery (List Bool) (List Bool)`. -/
def chunkCICodec :
    OracleCodec Unit (ChunkCIQuery (List Bool) (List Bool))
      (fun _ => Option (List (List Bool))) where
  encodeQuery q := ((), encChunkCIQuery q)
  decodeQuery req := chunkCIQueryDecoder.decode req.2
  decodeQuery_eq_some_iff req q := by
    rcases req with ⟨⟨⟩, w⟩
    simp [chunkCIQueryDecoder.decode_eq_some_iff]
  encodeReply _ := encSilentOption (encList encBits)

/-- Lowers a typed single-chunk `EncQuery` call to a reply-capped word-level
`FunctionOracleComp Unit` call matching `NonceCipher.encQueryCodec`. -/
@[expose] noncomputable def lowerEncQuery
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (q : EncQuery (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit (Option (List Bool)) := do
  let r ← List.take (replyBound q) <$>
    ProbOracleComp.query ((), encEncQuery encBits encBits encBits q)
  return if r.headD false then some r.tail else none

private enc_structure encChunkCIRedState :
    ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool) where
  ok : encBool, seenMsgNonces : (encList encBits),
  records : (encList (encForgery encBits encBits encBits))

private structure LowerQueryState where
  idx : ℕ
  ok : Bool
  newRecs : List (Forgery (List Bool) (List Bool) (List Bool))

private enc_structure encLowerQueryState : LowerQueryState where
  idx : encUnary, ok : encBool,
  newRecs : (encList (encForgery encBits encBits encBits))

private noncomputable def lowerOneChunk
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (chunks : List (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ) (idx : ℕ) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  let isFinal := idx + 1 == chunks.length
  let n := cfg.nonce idx isFinal
  let d := cfg.ad idx isFinal
  (Option.map fun c => ⟨c, d, n⟩) <$> lowerEncQuery replyBound ⟨chunks.getD idx [], d, n⟩

private noncomputable def lowerQueryStep
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (chunks : List (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (s : LowerQueryState) : FunctionOracleComp Unit LowerQueryState :=
  if s.ok then
    (Option.elim · ⟨s.idx + 1, false, s.newRecs⟩ fun f => ⟨s.idx + 1, true, f :: s.newRecs⟩) <$>
      lowerOneChunk cfg chunks replyBound (min s.idx chunks.length)
  else
    pure s

private noncomputable def lowerQueryLoop
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool))
    (q : ChunkCIQuery (List Bool) (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ) :
    FunctionOracleComp Unit LowerQueryState :=
  OracleComp.iterate q.chunks.length
    (lowerQueryStep cfg q.chunks replyBound) ⟨0, true, []⟩

private theorem iterate_lowerQueryStep_false
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (chunks : List (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (k idx : ℕ) (newRecs : List (Forgery (List Bool) (List Bool) (List Bool))) :
    OracleComp.iterate k (lowerQueryStep cfg chunks replyBound) ⟨idx, false, newRecs⟩ =
      pure ⟨idx, false, newRecs⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OracleComp.iterate_succ_bind, lowerQueryStep, ih]

private theorem interpret_queryChunkListCI_eq_iterate
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (chunks : List (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (k offset : ℕ) (acc recs : List (Forgery (List Bool) (List Bool) (List Bool)))
    (hk : offset + k = chunks.length) :
    (fun p : Option (List (List Bool)) × List (Forgery (List Bool) (List Bool) (List Bool)) =>
        (p.1.map ((acc.map Forgery.ct).reverse ++ ·), p.2)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery replyBound))
        (queryChunkListCI cfg chunks.length ((chunks.drop offset).zipIdx offset) (acc ++ recs)) =
      (fun s : LowerQueryState =>
          (if s.ok then some (s.newRecs.map Forgery.ct).reverse else none, s.newRecs ++ recs)) <$>
        OracleComp.iterate k (lowerQueryStep cfg chunks replyBound) ⟨offset, true, acc⟩ := by
  induction k generalizing offset acc with
  | zero =>
    simp [List.drop_eq_nil_of_le (show chunks.length ≤ offset by omega), queryChunkListCI,
      OracleComp.interpret_pure]
  | succ k ih =>
    have hlt : offset < chunks.length := by omega
    simp only [List.drop_eq_getElem_cons hlt, List.zipIdx_cons, queryChunkListCI,
      OracleComp.iterate_succ_bind, lowerQueryStep, lowerOneChunk, ↓reduceIte,
      Nat.min_eq_left hlt.le, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some, OracleComp.interpret_bind, ProbOracleComp.interpret_query, map_bind,
      bind_map_left]
    refine congrArg (_ >>= ·) (funext fun
      | none => by simp [OracleComp.interpret_pure, iterate_lowerQueryStep_false]
      | some c => by
        simp only [Option.map_some, Option.elim_some]
        rw [← ih (offset + 1) (⟨c, _, _⟩ :: acc) (by omega)]
        simp [OracleComp.interpret_bind, OracleComp.interpret_pure, ← bind_pure_comp,
          Option.map_map, Function.comp_def])

private noncomputable def lowerChunkCIHandler
    (mcfg : MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (req : Unit × List Bool)
    (st : ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool × ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  match chunkCIQueryDecoder.decode req.2 with
  | none => pure ([], st)
  | some q =>
    let cfg := mcfg.atMsg q.msgNonce
    if st.ok && cfg.validChunks q.chunks && mcfg.validMsgNonce q.msgNonce &&
        decide (q.msgNonce ∉ st.seenMsgNonces) then do
      let sEnd ← lowerQueryLoop cfg q replyBound
      if sEnd.ok then
        pure (encSilentOption (encList encBits) (some (sEnd.newRecs.map Forgery.ct).reverse),
          ⟨true, q.msgNonce :: st.seenMsgNonces, sEnd.newRecs ++ st.records⟩)
      else
        pure ([], ⟨false, st.seenMsgNonces, sEnd.newRecs ++ st.records⟩)
    else
      pure ([], ⟨false, st.seenMsgNonces, st.records⟩)

private theorem lowerChunkCIHandler_eq_interpret
    (mcfg : MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (req : Unit × List Bool)
    (st : ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :
    lowerChunkCIHandler mcfg replyBound req st =
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery replyBound))
        ((chunkCICodec.functionOracle (chunkCIHandler mcfg) req).run st) := by
  dsimp only [lowerChunkCIHandler, lowerQueryLoop, OracleCodec.functionOracle, chunkCICodec]
  cases hdec : chunkCIQueryDecoder.decode req.2 with
  | none => simp [StateT.run_pure]
  | some q =>
    simp only [StateT.run_map]
    change (if _ then _ else _) = OracleComp.interpret _
      ((fun p => (encSilentOption (encList encBits) p.1, p.2)) <$> chunkCIHandler mcfg q st)
    simp only [chunkCIHandler, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs
    · simp only [map_bind, OracleComp.interpret_bind]
      have hIter := interpret_queryChunkListCI_eq_iterate (mcfg.atMsg q.msgNonce) q.chunks
        replyBound q.chunks.length 0 [] st.records (by omega)
      rw [show OracleComp.interpret _ (queryChunkListCI _ _ _ _) = _ by simpa using hIter,
        bind_map_left]
      exact congrArg (_ >>= ·) (funext fun sEnd => by
        cases sEnd.ok <;> simp [OracleComp.interpret_pure, encSilentOption_none])
    · simp [OracleComp.interpret_pure, encSilentOption_none]

private theorem support_length_le {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {prog : α → FunctionOracleComp Unit β}
    (h : IsOraclePPTOn input output prog) :
    ∃ c d, ∀ a b, b ∈ OracleComp.supportWith (fun _ => Set.univ) (prog a) →
      (output b).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := h.length_le
  refine ⟨c, d, fun a b hb => ?_⟩
  obtain ⟨S, o, s, s', hm⟩ := (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hb
  exact hlen a S o s s' b (ProbOracleComp.runWith_eq_run_interpret _ _ _ ▸ hm)

private theorem isOraclePPTOn_lowerOneChunk {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary) :
    IsOraclePPTOn (encProd (encProd input encChunkCIQuery) encUnary)
      (encSilentOption (encForgery encBits encBits encBits))
      (fun p => lowerOneChunk ((mcfg p.1.1).atMsg p.1.2.msgNonce) p.1.2.chunks
        (replyBound p.1.1) p.2) := by
  unfold encChunkScheduleInput at hNonce hAd
  realize_ppt [lowerOneChunk, lowerEncQuery]

private theorem isOraclePPTOn_lowerQueryLoop {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary) :
    IsOraclePPTOn (encProd input encChunkCIQuery) encLowerQueryState
      (fun p => lowerQueryLoop ((mcfg p.1).atMsg p.2.msgNonce) p.2 (replyBound p.1)) := by
  have hOne := isOraclePPTOn_lowerOneChunk mcfg replyBound hNonce hAd hReplyBound
  obtain ⟨c, d, hOneLen⟩ := support_length_le hOne
  refine IsOraclePPTOn.iterateWith_of_bounded_growth
    (growth := fun p => 2 + (2 * (c * (2 * (2 * (input p.1).length + 1 +
      (encChunkCIQuery p.2).length) + 1 + (encChunkCIQuery p.2).length + 1) ^ d) + 1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt [lowerQueryStep])
    (by growth_poly) fun p s next hnext => ?_
  simp only [lowerQueryStep] at hnext
  split_ifs at hnext with hok
  · supp_cases hnext with ⟨opt, hopt, rfl⟩
    cases opt with
    | none => enc_len [Option.elim_none, encLowerQueryState_apply]
    | some f =>
      have hi : min s.idx p.2.chunks.length ≤ (encChunkCIQuery p.2).length :=
        (Nat.min_le_right s.idx p.2.chunks.length).trans
          ((length_le_length_encList encBits p.2.chunks).trans (by enc_len [encChunkCIQuery_apply]))
      have hfLe : (encSilentOption (encForgery encBits encBits encBits) (some f)).length ≤
          c * (2 * (2 * (input p.1).length + 1 + (encChunkCIQuery p.2).length) + 1 +
            (encChunkCIQuery p.2).length + 1) ^ d :=
        (hOneLen (p, min s.idx p.2.chunks.length) (some f) hopt).trans
          (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
      enc_len [Option.elim_some, encLowerQueryState_apply] at hfLe ⊢
  · supp_cases hnext
    omega

private theorem isOraclePPTOn_lowerChunkCIHandler {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hValidChunks : ComputableInPolyTime
      (fun p : α × ChunkCIQuery (List Bool) (List Bool) =>
        ((mcfg p.1).atMsg p.2.msgNonce).validChunks p.2.chunks)
      (encProd input encChunkCIQuery) encBool)
    (hValidMsgNonce : ComputableInPolyTime
      (fun p : α × List Bool => (mcfg p.1).validMsgNonce p.2) (encProd input encBits) encBool)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary) :
    IsOraclePPTOn (encHandlerCall input (encFinEnum Unit) encChunkCIRedState)
      (encProd encBits encChunkCIRedState)
      (fun ⟨a, req, st⟩ => lowerChunkCIHandler (mcfg a) (replyBound a) req st) := by
  have hLoop := isOraclePPTOn_lowerQueryLoop mcfg replyBound hNonce hAd hReplyBound
  have hDec := chunkCIQueryDecoder.computable
  realize_ppt [lowerChunkCIHandler, encHandlerCall]

private theorem lower_chunkCIToSingleCI_eq {α : Type}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (adversary : α → FunctionOracleComp Unit (Option (ChunkCiphertext (List Bool) (List Bool)))) :
    (fun a =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery (replyBound a)))
        (chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a)))) =
    (fun a => do
      let (forge?, st) ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (lowerChunkCIHandler (mcfg a) (replyBound a)))
          (adversary a)).run ⟨true, [], []⟩
      return match forge? with
        | none => none
        | some ct => findForgedChunk ((mcfg a).atMsg ct.msgNonce) st.records ct.chunks) := by
  funext a
  dsimp only [chunkCIToSingleCI, OracleCodec.adapt]
  rw [ProbOracleComp.interpret_simulate, OracleComp.interpret_bind, OracleComp.map_run_interpret
    (IsMonadHom.mk' (OracleComp.interpret_pure _) (OracleComp.interpret_bind _))]
  refine congrArg₂ (· >>= ·) (congrFun (congrArg StateT.run (congrArg
    (OracleComp.interpret · (adversary a)) (funext fun q => funext fun st => ?_))) _)
    (funext fun ⟨forge?, _⟩ => by cases forge? <;> simp [OracleComp.interpret_pure])
  cases q with
  | inl m => simp [OracleComp.sumHandler, StateT.lift, OracleComp.interpret_map,
      ProbOracleComp.interpret_sample, ProbComp.unifFin, OracleComp.interpret_query]
  | inr req =>
    simp only [OracleComp.sumHandler]
    rw [lowerChunkCIHandler_eq_interpret]
    congr 2
    dsimp only [OracleCodec.functionOracle, chunkCICodec]
    cases chunkCIQueryDecoder.decode req.2 <;>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query] <;> rfl

/-- **Direct strict oracle-PPT efficiency certificate for `chunkCIToSingleCI`:** for any
polynomial-time multi-message chunk schedule `mcfg`, polynomial-time reply bound `replyBound`, and
strict oracle-PPT chunked adversary `adversary`, lowering
`chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a))` to `FunctionOracleComp Unit` via
`lowerEncQuery` is strict oracle-PPT (`IsOraclePPTOn`). -/
theorem isOraclePPTOn_chunkCIToSingleCI {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (adversary : α → FunctionOracleComp Unit (Option (ChunkCiphertext (List Bool) (List Bool))))
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hValidChunks : ComputableInPolyTime
      (fun p : α × ChunkCIQuery (List Bool) (List Bool) =>
        ((mcfg p.1).atMsg p.2.msgNonce).validChunks p.2.chunks)
      (encProd input encChunkCIQuery) encBool)
    (hValidMsgNonce : ComputableInPolyTime
      (fun p : α × List Bool => (mcfg p.1).validMsgNonce p.2) (encProd input encBits) encBool)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary)
    (hAdv : IsOraclePPTOn input (encSilentOption encChunkCiphertext) adversary) :
    IsOraclePPTOn input (encSilentOption (encForgery encBits encBits encBits))
      (fun a =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (lowerEncQuery (replyBound a)))
          (chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a)))) := by
  rw [lower_chunkCIToSingleCI_eq]
  obtain ⟨cL, dL, hLoopLen⟩ :=
    support_length_le (isOraclePPTOn_lowerQueryLoop mcfg replyBound hNonce hAd hReplyBound)
  have hRun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := input) (operationEncoding := encFinEnum Unit) (stateEncoding := encChunkCIRedState)
    (handler := fun a => lowerChunkCIHandler (mcfg a) (replyBound a))
    (prepare := id) (initial := fun _ => ⟨true, [], []⟩) (by realize_ppt)
    (isOraclePPTOn_lowerChunkCIHandler mcfg replyBound hNonce hAd hValidChunks hValidMsgNonce
      hReplyBound)
    (.const _) (fun _ _ => True) (fun _ => trivial)
    (growth := fun a w =>
      2 * (2 * w.length + 1) + cL * (2 * (input a).length + 1 + w.length + 1) ^ dL)
    (by growth_poly) fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [lowerChunkCIHandler] at hres
      split at hres
      · supp_cases hres
        exact Nat.le_add_right _ _
      · rename_i q hdec
        have hqWord := (chunkCIQueryDecoder.decode_eq_some_iff req.2 q).mp hdec
        split_ifs at hres with hcond
        · supp_cases hres with ⟨sEnd, hsEnd, hres⟩
          have hRecsLen : (encList (encForgery encBits encBits encBits) sEnd.newRecs).length ≤
              cL * (2 * (input a).length + 1 + req.2.length + 1) ^ dL :=
            (show (encList (encForgery encBits encBits encBits) sEnd.newRecs).length ≤
                (encLowerQueryState sEnd).length by enc_len [encLowerQueryState_apply]).trans
              (by simpa [← hqWord] using hLoopLen (a, q) sEnd hsEnd)
          have hmsgLe : q.msgNonce.length ≤ req.2.length := by
            rw [← hqWord]
            enc_len [encChunkCIQuery_apply]
          rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            enc_len [encChunkCIRedState_apply, encList_append]
        · supp_cases hres
          enc_len [encChunkCIRedState_apply]
  unfold encChunkScheduleInput at hNonce hAd
  realize_ppt [findForgedChunk]

end Cslib.Crypto.Protocols.AEAD
