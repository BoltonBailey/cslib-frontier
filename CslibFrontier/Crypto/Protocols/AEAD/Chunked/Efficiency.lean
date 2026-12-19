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
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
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
  items : List (List Bool)
  idx : ℕ
  revCs? : Option (List (List Bool))
  recs : List (Forgery (List Bool) (List Bool) (List Bool))

private enc_structure encLowerQueryState : LowerQueryState where
  items : (encList encBits), idx : encUnary,
  revCs? : (encSilentOption (encList encBits)),
  recs : (encList (encForgery encBits encBits encBits))

private noncomputable def lowerQueryStep
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (s : LowerQueryState) : FunctionOracleComp Unit LowerQueryState :=
  match s.revCs? with
  | none => pure ⟨s.items.tail, s.idx + 1, none, s.recs⟩
  | some revCs => do
    let m := List.take qWordLen (s.items.headD [])
    let i := min s.idx total
    let isFinal := i + 1 == total
    let n := cfg.nonce i isFinal
    let d := cfg.ad i isFinal
    match ← lowerEncQuery replyBound ⟨m, d, n⟩ with
    | none => pure ⟨s.items.tail, s.idx + 1, none, s.recs⟩
    | some c =>
      pure ⟨s.items.tail, s.idx + 1, some (c :: revCs), ⟨c, d, n⟩ :: s.recs⟩

private theorem not_any_beq_eq_decide_not_mem {β : Type} [BEq β] [LawfulBEq β]
    (xs : List β) (x : β) [Decidable (x ∉ xs)] :
    (!(xs.any fun y => y == x)) = decide (x ∉ xs) := by
  cases h : xs.any (fun y => y == x) with
  | true =>
    rcases List.any_eq_true.mp h with ⟨y, hy, hyx⟩
    rw [Bool.not_true, eq_comm, decide_eq_false_iff_not, not_not]
    exact (beq_iff_eq.mp hyx) ▸ hy
  | false =>
    rw [Bool.not_false, eq_comm, decide_eq_true_eq]
    intro hx
    have hAny : xs.any (fun y => y == x) = true := List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true x⟩
    rw [h] at hAny
    cases hAny

private theorem length_le_length_encList_len (xs : List (List Bool)) :
    xs.length ≤ (encList encBits xs).length := by
  induction xs with
  | nil => simp
  | cons x rest ih => enc_len

private theorem iterate_lowerQueryStep_none
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (k : ℕ) (items : List (List Bool)) (idx : ℕ)
    (recs : List (Forgery (List Bool) (List Bool) (List Bool))) :
    (fun s : LowerQueryState => (s.revCs?.map List.reverse, s.recs)) <$>
      OracleComp.iterate k (lowerQueryStep cfg total qWordLen replyBound)
        ⟨items, idx, none, recs⟩ =
      pure (none, recs) := by
  induction k generalizing items idx with
  | zero => simp
  | succ k ih =>
    simp only [OracleComp.iterate_succ_bind, lowerQueryStep, pure_bind]
    exact ih items.tail (idx + 1)

private theorem interpret_queryChunkListCI_eq_iterate
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (items : List (List Bool)) (offset : ℕ) (revCs : List (List Bool))
    (recs : List (Forgery (List Bool) (List Bool) (List Bool)))
    (hoff : offset + items.length ≤ total) (hlen : ∀ m ∈ items, m.length ≤ qWordLen) :
    (fun p : Option (List (List Bool)) × List (Forgery (List Bool) (List Bool) (List Bool)) =>
        (p.1.map (revCs.reverse ++ ·), p.2)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery replyBound))
        (queryChunkListCI cfg total (items.zipIdx offset) recs) =
      (fun s : LowerQueryState => (s.revCs?.map List.reverse, s.recs)) <$>
        OracleComp.iterate items.length (lowerQueryStep cfg total qWordLen replyBound)
          ⟨items, offset, some revCs, recs⟩ := by
  induction items generalizing offset revCs recs with
  | nil => simp [queryChunkListCI]
  | cons m rest ih =>
    have hmin : min offset total = offset := Nat.min_eq_left (by simp at hoff; omega)
    have htake : List.take qWordLen m = m := List.take_of_length_le (hlen m List.mem_cons_self)
    simp only [List.zipIdx_cons, queryChunkListCI, List.length_cons, OracleComp.iterate_succ_bind,
      lowerQueryStep, List.headD_cons, List.tail_cons, hmin, htake, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, map_bind, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun opt => ?_)
    cases opt with
    | none => simpa using (iterate_lowerQueryStep_none cfg total qWordLen replyBound rest.length
        rest (offset + 1) recs).symm
    | some c =>
      dsimp only
      rw [pure_bind, ← ih (offset + 1) (c :: revCs) _ (by simp at hoff; omega)
        (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, ← bind_pure_comp,
        bind_assoc, pure_bind, Option.map_map, Function.comp_def, List.reverse_cons,
        List.append_assoc, List.singleton_append]

private theorem schedule_field_cap {α : Type} {input : α ↪ List Bool}
    (f : (α × List Bool) × ℕ × Bool → List Bool) {c d : ℕ}
    (hPoly : ∀ p, (encBits (f p)).length ≤ c * ((encChunkScheduleInput input p).length + 1) ^ d)
    (a : α) (q : ChunkCIQuery (List Bool) (List Bool)) {i : ℕ} (hi : i ≤ q.chunks.length)
    (b : Bool) :
    (f ((a, q.msgNonce), (i, b))).length ≤
      c * (2 * (2 * (input a).length + 1 + (encChunkCIQuery q).length) + 1 +
        (2 * (encChunkCIQuery q).length + 1 + 1) + 1) ^ d := by
  have hclen := length_le_length_encList_len q.chunks
  have h0 : (f ((a, q.msgNonce), (i, b))).length ≤
      c * ((encChunkScheduleInput input ((a, q.msgNonce), (i, b))).length + 1) ^ d := by
    simpa only [encBits_apply] using hPoly ((a, q.msgNonce), (i, b))
  refine h0.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
  enc_len [encChunkScheduleInput, encChunkCIQuery_apply]

private theorem schedule_cap_bounds {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {cN dN cD dD cR dR : ℕ}
    (hNPoly : ∀ p : (α × List Bool) × ℕ × Bool,
      (encBits (((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)).length ≤
        cN * ((encChunkScheduleInput input p).length + 1) ^ dN)
    (hDPoly : ∀ p : (α × List Bool) × ℕ × Bool,
      (encBits (((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)).length ≤
        cD * ((encChunkScheduleInput input p).length + 1) ^ dD)
    (hRPoly : ∀ p : α × EncQuery (List Bool) (List Bool) (List Bool),
      (encUnary (replyBound p.1 p.2)).length ≤
        cR * ((encProd input (encEncQuery encBits encBits encBits) p).length + 1) ^ dR)
    (a : α) (q : ChunkCIQuery (List Bool) (List Bool)) :
    let w := (encChunkCIQuery q).length
    let nCap := cN * (2 * (2 * (input a).length + 1 + w) + 1 + (2 * w + 1 + 1) + 1) ^ dN
    let dCap := cD * (2 * (2 * (input a).length + 1 + w) + 1 + (2 * w + 1 + 1) + 1) ^ dD
    let rCap := cR * (2 * (input a).length + 1 + (2 * w + 1 + (2 * dCap + 1) + nCap) + 1) ^ dR
    (∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).nonce i b).length ≤ nCap) ∧
      (∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).ad i b).length ≤ dCap) ∧
      (∀ m, m.length ≤ w → ∀ i ≤ q.chunks.length, ∀ b,
        replyBound a ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
          ((mcfg a).atMsg q.msgNonce).nonce i b⟩ ≤ rCap) := by
  have hN := fun (i : ℕ) (hi : i ≤ q.chunks.length) (b : Bool) => schedule_field_cap
    (fun p => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2) hNPoly a q hi b
  have hD := fun (i : ℕ) (hi : i ≤ q.chunks.length) (b : Bool) => schedule_field_cap
    (fun p => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2) hDPoly a q hi b
  refine ⟨hN, hD, fun m hm i hi b => ?_⟩
  have h0 : replyBound a ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
      ((mcfg a).atMsg q.msgNonce).nonce i b⟩ ≤
      cR * ((encProd input (encEncQuery encBits encBits encBits)
        (a, ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
          ((mcfg a).atMsg q.msgNonce).nonce i b⟩)).length + 1) ^ dR := by
    simpa only [encUnary_apply, List.length_replicate] using
      hRPoly (a, ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b, ((mcfg a).atMsg q.msgNonce).nonce i b⟩)
  refine h0.trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR))
  have hni := hN i hi b
  have hdi := hD i hi b
  dsimp only at hni hdi
  enc_len [encEncQuery_apply]

private theorem lowerQueryStep_support_bounds
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {nCap dCap rCap : ℕ}
    (hn : ∀ i ≤ total, ∀ b, (cfg.nonce i b).length ≤ nCap)
    (hd : ∀ i ≤ total, ∀ b, (cfg.ad i b).length ≤ dCap)
    (hr : ∀ m, m.length ≤ qWordLen → ∀ i ≤ total, ∀ b,
      replyBound ⟨m, cfg.ad i b, cfg.nonce i b⟩ ≤ rCap)
    (s next : LowerQueryState)
    (hnext : next ∈ OracleComp.support (lowerQueryStep cfg total qWordLen replyBound s)) :
    (encLowerQueryState next).length ≤
        (encLowerQueryState s).length + 2 + 2 * (2 * rCap + 2) +
          (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) ∧
      (encList (encForgery encBits encBits encBits) next.recs).length ≤
        (encList (encForgery encBits encBits encBits) s.recs).length +
          (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) := by
  have htail : (encList encBits s.items.tail).length ≤ (encList encBits s.items).length := by
    cases h : s.items with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons]
      enc_len
  simp only [lowerQueryStep] at hnext
  cases hrev : s.revCs? with
  | none =>
    simp only [hrev] at hnext
    supp_cases hnext
    enc_len [encLowerQueryState_apply, hrev]
  | some revCs =>
    simp only [hrev, lowerEncQuery] at hnext
    supp_cases hnext with ⟨r, hrMem, hnext⟩
    rcases hrMem with ⟨a, ⟨raw, _, rfl⟩, rfl⟩
    have hnLe := hn _ (Nat.min_le_right s.idx total) (min s.idx total + 1 == total)
    have hdLe := hd _ (Nat.min_le_right s.idx total) (min s.idx total + 1 == total)
    have hrLe := hr (List.take qWordLen (s.items.headD []))
      (List.length_take_le qWordLen (s.items.headD [])) _ (Nat.min_le_right s.idx total)
      (min s.idx total + 1 == total)
    split_ifs at hnext with hhd
    · supp_cases hnext
      have hcLe : (List.take (replyBound ⟨List.take qWordLen (s.items.headD []),
          cfg.ad (min s.idx total) (min s.idx total + 1 == total),
          cfg.nonce (min s.idx total) (min s.idx total + 1 == total)⟩) raw).tail.length ≤ rCap := by
        rw [List.length_tail]
        exact (Nat.sub_le _ _).trans ((List.length_take_le _ _).trans hrLe)
      enc_len [encLowerQueryState_apply, encForgery_apply, hrev]
    · supp_cases hnext
      enc_len [encLowerQueryState_apply, hrev]

private theorem iterate_lowerQueryStep_recs_le
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {nCap dCap rCap : ℕ}
    (hn : ∀ i ≤ total, ∀ b, (cfg.nonce i b).length ≤ nCap)
    (hd : ∀ i ≤ total, ∀ b, (cfg.ad i b).length ≤ dCap)
    (hr : ∀ m, m.length ≤ qWordLen → ∀ i ≤ total, ∀ b,
      replyBound ⟨m, cfg.ad i b, cfg.nonce i b⟩ ≤ rCap)
    (k : ℕ) (s₀ next : LowerQueryState)
    (hnext : next ∈ OracleComp.support
      (OracleComp.iterate k (lowerQueryStep cfg total qWordLen replyBound) s₀)) :
    (encList (encForgery encBits encBits encBits) next.recs).length ≤
      (encList (encForgery encBits encBits encBits) s₀.recs).length +
        k * (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) := by
  induction k generalizing s₀ with
  | zero =>
    simp only [OracleComp.iterate_zero] at hnext
    supp_cases hnext
    omega
  | succ k ih =>
    simp only [OracleComp.iterate_succ_bind] at hnext
    supp_cases hnext with ⟨mid, hmid, hrest⟩
    have h1 := (lowerQueryStep_support_bounds cfg total qWordLen replyBound hn hd hr s₀ mid hmid).2
    have h2 := ih mid hrest
    rw [Nat.succ_mul]
    omega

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
        !(st.seenMsgNonces.any fun m => m == q.msgNonce) then do
      let sEnd ← OracleComp.iterate q.chunks.length
        (lowerQueryStep cfg q.chunks.length (encChunkCIQuery q).length replyBound)
        ⟨q.chunks, 0, some [], st.records⟩
      match sEnd.revCs? with
      | some revCs =>
        pure (encSilentOption (encList encBits) (some revCs.reverse),
          ⟨true, q.msgNonce :: st.seenMsgNonces, sEnd.recs⟩)
      | none => pure ([], ⟨false, st.seenMsgNonces, sEnd.recs⟩)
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
  dsimp only [lowerChunkCIHandler, OracleCodec.functionOracle, chunkCICodec]
  cases hdec : chunkCIQueryDecoder.decode req.2 with
  | none => simp [StateT.run_pure]
  | some q =>
    have hlen : ∀ m ∈ q.chunks, m.length ≤ (encChunkCIQuery q).length := fun m hm =>
      (length_le_encList_of_mem encBits hm).trans (by enc_len [encChunkCIQuery_apply])
    simp only [StateT.run_map]
    change (if _ then _ else _) = OracleComp.interpret _
      ((fun p => (encSilentOption (encList encBits) p.1, p.2)) <$> chunkCIHandler mcfg q st)
    simp only [chunkCIHandler, ← not_any_beq_eq_decide_not_mem]
    cases st.ok && (mcfg.atMsg q.msgNonce).validChunks q.chunks &&
        mcfg.validMsgNonce q.msgNonce && !(st.seenMsgNonces.any fun m => m == q.msgNonce)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, OracleComp.interpret_pure,
        encSilentOption_none]
    · simp only [↓reduceIte, map_bind, OracleComp.interpret_bind]
      have hIter := interpret_queryChunkListCI_eq_iterate (mcfg.atMsg q.msgNonce)
        q.chunks.length (encChunkCIQuery q).length replyBound q.chunks 0 [] st.records
        (by omega) hlen
      have hId : (fun p : Option (List (List Bool)) ×
          List (Forgery (List Bool) (List Bool) (List Bool)) =>
            (Option.map (fun x => x) p.1, p.2)) = id := funext fun ⟨o, _⟩ => by cases o <;> rfl
      simp only [List.reverse_nil, List.nil_append, hId, id_map] at hIter
      rw [hIter, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun sEnd => ?_)
      cases sEnd.revCs? <;> simp [OracleComp.interpret_pure, encSilentOption_none]

private theorem isOraclePPTOn_lowerQueryStep {α : Type} {input : α ↪ List Bool}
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
    IsOraclePPTOn
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      encLowerQueryState
      (fun p => lowerQueryStep ((mcfg p.1.1.1).atMsg p.1.1.2.msgNonce)
        p.1.1.2.chunks.length (encChunkCIQuery p.1.1.2).length (replyBound p.1.1.1) p.2) := by
  let stepEnc := encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState)
    encLowerQueryState
  have hqWord := (ComputableInPolyTime.encoding_length encChunkCIQuery).comp
    (g := fun p => p.1.1.2) (encIn := stepEnc) (by realize_ppt [stepEnc])
  have hSchedArg : ComputableInPolyTime
      (fun p : ((α × ChunkCIQuery (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) × LowerQueryState =>
        ((p.1.1.1, p.1.1.2.msgNonce),
          (min p.2.idx p.1.1.2.chunks.length,
            min p.2.idx p.1.1.2.chunks.length + 1 == p.1.1.2.chunks.length)))
      stepEnc (encChunkScheduleInput input) := by
    realize_ppt [stepEnc]
  have hStepN := hNonce.comp hSchedArg
  have hStepD := hAd.comp hSchedArg
  unfold lowerQueryStep lowerEncQuery
  realize_ppt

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
  obtain ⟨cN, dN, hNPoly⟩ := hNonce.polyBounded_length.exists_le
  obtain ⟨cD, dD, hDPoly⟩ := hAd.polyBounded_length.exists_le
  obtain ⟨cR, dR, hRPoly⟩ := hReplyBound.polyBounded_length.exists_le
  let nCap (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :=
    cN * (2 * (2 * (input p.1.1).length + 1 + (encChunkCIQuery p.1.2).length) + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + 1) + 1) ^ dN
  let dCap (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :=
    cD * (2 * (2 * (input p.1.1).length + 1 + (encChunkCIQuery p.1.2).length) + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + 1) + 1) ^ dD
  let rCap (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :=
    cR * (2 * (input p.1.1).length + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + (2 * dCap p + 1) + nCap p) + 1) ^ dR
  have hIter : IsOraclePPTOn (encProd (encProd input encChunkCIQuery) encChunkCIRedState)
      encLowerQueryState
      (fun p => OracleComp.iterate p.1.2.chunks.length
        (lowerQueryStep ((mcfg p.1.1).atMsg p.1.2.msgNonce) p.1.2.chunks.length
          (encChunkCIQuery p.1.2).length (replyBound p.1.1))
        ⟨p.1.2.chunks, 0, some [], p.2.records⟩) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      (growth := fun p => 2 + 2 * (2 * rCap p + 2) +
        (2 * (2 * rCap p + 1 + 2 * dCap p + 1 + nCap p) + 1))
      (by realize_ppt) (by realize_ppt)
      (isOraclePPTOn_lowerQueryStep mcfg replyBound hNonce hAd hReplyBound)
      (by
        dsimp only [rCap, dCap, nCap]
        growth_poly) fun p s next hnext => by
        obtain ⟨hN, hD, hR⟩ := schedule_cap_bounds mcfg replyBound hNPoly hDPoly hRPoly p.1.1 p.1.2
        have hB := (lowerQueryStep_support_bounds _ _ _ _ hN hD hR s next hnext).1
        dsimp only [rCap, dCap, nCap]
        omega
  have hDec := chunkCIQueryDecoder.computable.comp
    (g := fun x : α × (Unit × List Bool) ×
        ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool) => x.2.1.2)
    (encIn := encHandlerCall input (encFinEnum Unit) encChunkCIRedState)
    (by realize_ppt [encHandlerCall])
  unfold lowerChunkCIHandler
  realize_ppt [encHandlerCall]

private theorem computableInPolyTime_findForgedChunk {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits) :
    ComputableInPolyTime
      (fun p : (α × ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
          ChunkCiphertext (List Bool) (List Bool) =>
        findForgedChunk ((mcfg p.1.1).atMsg p.2.msgNonce) p.1.2.records p.2.chunks)
      (encProd (encProd input encChunkCIRedState) encChunkCiphertext)
      (encSilentOption (encForgery encBits encBits encBits)) := by
  simp_rw [findForgedChunk, ← not_any_beq_eq_decide_not_mem]
  have hNonce' : ComputableInPolyTime _ (encProd (encProd input encBits) (encProd encUnary encBool))
      encBits := hNonce
  have hAd' : ComputableInPolyTime _ (encProd (encProd input encBits) (encProd encUnary encBool))
      encBits := hAd
  realize_ppt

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
  rw [ProbOracleComp.interpret_simulate, OracleComp.interpret_bind]
  simp only [OracleComp.interpret_pure]
  have hom : IsMonadHom
      (ProbOracleComp (fun _ : EncQuery (List Bool) (List Bool) (List Bool) => Option (List Bool)))
      (FunctionOracleComp Unit)
      (fun {β} => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery (replyBound a)))) :=
    .mk' (OracleComp.interpret_pure _) (OracleComp.interpret_bind _)
  rw [OracleComp.map_run_interpret hom]
  congr 1
  · refine congrFun (congrArg StateT.run (congrArg
      (fun h => OracleComp.interpret h (adversary a)) (funext fun q => funext fun st => ?_))) _
    cases q with
    | inl m => simp [OracleComp.sumHandler, StateT.lift, OracleComp.interpret_map,
        ProbOracleComp.interpret_sample, ProbComp.unifFin, OracleComp.interpret_query]
    | inr req =>
      simp only [OracleComp.sumHandler]
      rw [lowerChunkCIHandler_eq_interpret]
      congr 2
      dsimp only [OracleCodec.functionOracle, chunkCICodec]
      cases chunkCIQueryDecoder.decode req.2 with
      | none => rfl
      | some cq =>
        simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query]
        rfl
  · funext ⟨forge?, st⟩
    cases forge? <;> rfl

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
  obtain ⟨cN, dN, hNPoly⟩ := hNonce.polyBounded_length.exists_le
  obtain ⟨cD, dD, hDPoly⟩ := hAd.polyBounded_length.exists_le
  obtain ⟨cR, dR, hRPoly⟩ := hReplyBound.polyBounded_length.exists_le
  let nCap (a : α) (w : List Bool) :=
    cN * (2 * (2 * (input a).length + 1 + w.length) + 1 + (2 * w.length + 1 + 1) + 1) ^ dN
  let dCap (a : α) (w : List Bool) :=
    cD * (2 * (2 * (input a).length + 1 + w.length) + 1 + (2 * w.length + 1 + 1) + 1) ^ dD
  let rCap (a : α) (w : List Bool) :=
    cR * (2 * (input a).length + 1 + (2 * w.length + 1 + (2 * dCap a w + 1) + nCap a w) + 1) ^ dR
  let outerGrowth (a : α) (w : List Bool) :=
    2 * (2 * w.length + 1) +
      w.length * (2 * (2 * rCap a w + 1 + 2 * dCap a w + 1 + nCap a w) + 1)
  have hRun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := input) (operationEncoding := encFinEnum Unit) (stateEncoding := encChunkCIRedState)
    (handler := fun a => lowerChunkCIHandler (mcfg a) (replyBound a))
    (prepare := id) (initial := fun _ => ⟨true, [], []⟩) (by realize_ppt)
    (isOraclePPTOn_lowerChunkCIHandler mcfg replyBound hNonce hAd hValidChunks hValidMsgNonce
      hReplyBound)
    (.const _) (fun _ _ => True) (fun _ => trivial) (growth := outerGrowth)
    (by dsimp only [outerGrowth, rCap, dCap, nCap]; growth_poly) fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [lowerChunkCIHandler] at hres
      cases hdec : chunkCIQueryDecoder.decode req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        dsimp only
        omega
      | some q =>
        simp only [hdec] at hres
        have hqWord := (chunkCIQueryDecoder.decode_eq_some_iff req.2 q).mp hdec
        have hclen := length_le_length_encList_len q.chunks
        obtain ⟨hN, hD, hR⟩ := schedule_cap_bounds mcfg replyBound hNPoly hDPoly hRPoly a q
        split_ifs at hres with hcond
        · supp_cases hres with ⟨sEnd, hsEnd, hres⟩
          have hRecs := iterate_lowerQueryStep_recs_le ((mcfg a).atMsg q.msgNonce)
            q.chunks.length (encChunkCIQuery q).length (replyBound a) hN hD hR
            q.chunks.length ⟨q.chunks, 0, some [], st.records⟩ sEnd hsEnd
          have hqLe : q.chunks.length ≤ req.2.length := by
            rw [← hqWord]
            enc_len [encChunkCIQuery_apply]
          have hmsgLe : q.msgNonce.length ≤ req.2.length := by
            rw [← hqWord]
            enc_len [encChunkCIQuery_apply]
          have hmul := Nat.mul_le_mul_right
            (2 * (2 * rCap a req.2 + 1 + 2 * dCap a req.2 + 1 + nCap a req.2) + 1) hqLe
          dsimp only [rCap, dCap, nCap] at hmul
          dsimp only at hRecs
          rw [hqWord] at hRecs
          cases hrev : sEnd.revCs? <;> simp only [hrev] at hres <;> supp_cases hres <;>
            enc_len [encChunkCIRedState_apply, outerGrowth, nCap, dCap, rCap]
        · supp_cases hres
          enc_len [encChunkCIRedState_apply]
  have hPost := (computableInPolyTime_findForgedChunk mcfg hNonce hAd).comp
    (g := fun p : (α × Option (ChunkCiphertext (List Bool) (List Bool)) ×
        ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
        ChunkCiphertext (List Bool) (List Bool) => ((p.1.1, p.1.2.2), p.2))
    (encIn := encProd (encProd input (encProd (encSilentOption encChunkCiphertext)
      encChunkCIRedState)) encChunkCiphertext)
    (by realize_ppt)
  realize_ppt

end Cslib.Crypto.Protocols.AEAD
