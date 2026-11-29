/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Shared Word-Level VOLEitH Channels, Verifier, Extractor, and ROM Handler

Shared encoding, total-decoder, memoization, `FAEST.Conversion` verifier/extractor PPT
certificates, distributional correspondences (`VOLE.ROExtractor`), bounded-growth
`romVOLEHandlerWord` infrastructure, and the single-repetition `VOLEITHSoundnessError` bound
(`accept_le_of_soundnessError`) used by the `AnonymousToken.Basic` and
`AnonymousToken.Conservation` ROM bridges.
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-! ### 1. Word-level VOLEitH channels, encodings, and total decoders -/

/-- Three oracle channels exposed to an unextracted word-level VOLEitH ROM adversary:
`sign` (proof-gated issuer / signing query), `leaf` (`H_leaf`), and `fs` (`H_FS`). -/
inductive ROMWordOp where
  /-- Proof-gated token issuance or credit conservation query. -/
  | sign
  /-- Leaf commitment random oracle `H_leaf`. -/
  | leaf
  /-- Fiat–Shamir challenge random oracle `H_FS`. -/
  | fs
  deriving DecidableEq, Repr

/-- Explicit equivalence `ROMWordOp ≃ Fin 3`, witnessing `Finite ROMWordOp` and computable channel
encoding. -/
def romWordOpEquiv : ROMWordOp ≃ Fin 3 where
  toFun
    | .sign => 0
    | .leaf => 1
    | .fs => 2
  invFun
    | ⟨0, _⟩ => .sign
    | ⟨1, _⟩ => .leaf
    | ⟨2, _⟩ => .fs
  left_inv op := by cases op <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance : Finite ROMWordOp :=
  Finite.of_equiv (Fin 3) romWordOpEquiv.symm

/-- Per-channel query-cost indicator for `ROMWordOp`, charging `1` on channel `op` and `0` on
the remaining channels. -/
def romWordOpCost (op : ROMWordOp) (q : ROMWordOp × List Bool) : ℕ :=
  if q.1 = op then 1 else 0

/-- Word-level Fiat–Shamir oracle query `(stmt, iv, coms, dCorr, preMsg)`. -/
structure WordFSQuery where
  /-- Encoded public statement word. -/
  stmt : List Bool
  /-- Proof initialization vector word. -/
  iv : List Bool
  /-- List of leaf commitment digest words. -/
  coms : List (List Bool)
  /-- Witness correction word `d_corr`. -/
  dCorr : List Bool
  /-- Pre-challenge check message word. -/
  preMsg : List Bool
  deriving DecidableEq

/-- Framed layout encoding of `WordFSQuery`. -/
enc_structure encWordFSQuery : WordFSQuery where
  stmt : encBits, iv : encBits, coms : (encList encBits), dCorr : encBits, preMsg : encBits

attribute [fun_prop] encWordFSQuery_stmt_polyTime encWordFSQuery_iv_polyTime
  encWordFSQuery_coms_polyTime encWordFSQuery_dCorr_polyTime encWordFSQuery_preMsg_polyTime
  encWordFSQuery_mk_polyTime

/-- Word-level VOLEitH proof `(iv, coms, dCorr, preMsg, openKeys)`. -/
structure WordVOLEITHProof where
  /-- Proof initialization vector word. -/
  iv : List Bool
  /-- Leaf commitment digests. -/
  coms : List (List Bool)
  /-- Witness correction word `d_corr`. -/
  dCorr : List Bool
  /-- Pre-challenge check message word. -/
  preMsg : List Bool
  /-- Opened seed keys `k_idx` (`idx ≠ Δ`). -/
  openKeys : List (List Bool)
  deriving DecidableEq

/-- Framed layout encoding of `WordVOLEITHProof`. -/
enc_structure encWordVOLEITHProof : WordVOLEITHProof where
  iv : encBits, coms : (encList encBits), dCorr : encBits, preMsg : encBits,
  openKeys : (encList encBits)

attribute [fun_prop] encWordVOLEITHProof_iv_polyTime encWordVOLEITHProof_coms_polyTime
  encWordVOLEITHProof_dCorr_polyTime encWordVOLEITHProof_preMsg_polyTime
  encWordVOLEITHProof_openKeys_polyTime encWordVOLEITHProof_mk_polyTime

/-- Leaf trace type at degree `d` with bit-string seeds, IVs, and raw `(seedOut, com)` outputs. -/
abbrev WordLeafTrace (d : ℕ) :=
  List (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool))

/-- Fiat–Shamir trace type storing `(WordFSQuery, chalBits)` entries. -/
abbrev WordFSTrace := List (WordFSQuery × List Bool)

/-- Combined two-channel word-level lazy ROM trace `(tr_leaf, tr_FS)`. -/
abbrev WordVOLETraceState (d : ℕ) := WordLeafTrace d × WordFSTrace

/-- Equivalence decomposing `LeafQuery d (List Bool) (List Bool)` into framed tuple slots. -/
def wordLeafQueryEquiv (d : ℕ) :
    LeafQuery d (List Bool) (List Bool) ≃ List Bool × (List Bool × Fin (2 ^ d)) where
  toFun q := (q.seed, (q.iv, q.index))
  invFun
    | (sd, (iv, idx)) => ⟨sd, iv, idx⟩
  left_inv q := by cases q; rfl
  right_inv p := by cases p; rfl

/-- Framed encoding of `LeafQuery d (List Bool) (List Bool)`. -/
abbrev encWordLeafQuery (d : ℕ) : LeafQuery d (List Bool) (List Bool) ↪ List Bool :=
  (wordLeafQueryEquiv d).toEmbedding.trans
    (encPair encBits (encPair encBits (encFinEnum (Fin (2 ^ d)))))

/-- Framed encoding of one entry in `WordLeafTrace d`. -/
abbrev encWordLeafEntry (d : ℕ) :
    (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encPair (encWordLeafQuery d) encWordPair

/-- Framed encoding of `WordLeafTrace d`. -/
abbrev encWordLeafTrace (d : ℕ) : WordLeafTrace d ↪ List Bool :=
  encList (encWordLeafEntry d)

/-- Framed encoding of one entry in `WordFSTrace`. -/
abbrev encWordFSEntry : (WordFSQuery × List Bool) ↪ List Bool :=
  encPair encWordFSQuery encBits

/-- Framed encoding of `WordFSTrace`. -/
abbrev encWordFSTrace : WordFSTrace ↪ List Bool :=
  encList encWordFSEntry

/-- Framed encoding of `WordVOLETraceState d`. -/
abbrev encWordVOLETraceState (d : ℕ) : WordVOLETraceState d ↪ List Bool :=
  encPair (encWordLeafTrace d) encWordFSTrace

/-- Encoding of `Fin (2 ^ d) → List Bool` expanded VOLE rows. -/
noncomputable abbrev encWordRows (d : ℕ) : (Fin (2 ^ d) → List Bool) ↪ List Bool :=
  encPi encBits

/-- Encoding of `Fin d → List Bool` verifier VOLE columns. -/
noncomputable abbrev encWordCols (d : ℕ) : (Fin d → List Bool) ↪ List Bool :=
  encPi encBits

/-- Framed encoding of a VOLE check-relation tail `(uVec, preMsg, chal)`. -/
abbrev encVOLECheckTail : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- Encoding of `ROMWordOp` via `encFinEnum (Fin 3)`. -/
def encROMWordOp : ROMWordOp ↪ List Bool :=
  romWordOpEquiv.toEmbedding.trans (encFinEnum (Fin 3))

/-- Total decoder for `encFinEnum (Fin (2 ^ d))`, clamping unary lengths `≥ 2 ^ d`
to `2 ^ d - 1`. -/
def finPow2Decoder (d : ℕ) : Decoder (encFinEnum (Fin (2 ^ d))) where
  decode w := ⟨min w.length (2 ^ d - 1), by
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    omega⟩
  decode_enc i := by
    ext1
    simp only [encFinEnum_fin_apply, encUnary_apply, List.length_replicate]
    have hi : i.val ≤ 2 ^ d - 1 := Nat.le_pred_of_lt i.isLt
    exact Nat.min_eq_left hi
  computable := by
    have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      Decoder.unary.computableInPolyTime
    have hmin : ComputableInPolyTime (fun w : List Bool => min w.length (2 ^ d - 1))
        encBits encUnary :=
      ComputableInPolyTime.unary_min.comp (hlen.prod (ComputableInPolyTime.const (2 ^ d - 1)))
    have hfin : ComputableInPolyTime
        (fun w : List Bool => (⟨min w.length (2 ^ d - 1), by
          have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
          omega⟩ : Fin (2 ^ d)))
        encBits (encFinEnum (Fin (2 ^ d))) :=
      hmin.of_enc_eq fun w => by simp [encFinEnum_fin_apply]
    exact hfin.exists_degree

/-- Total decoder for `encWordLeafQuery d`. -/
def wordLeafQueryDecoder (d : ℕ) : Decoder (encWordLeafQuery d) :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (finPow2Decoder d))).map
    (wordLeafQueryEquiv d).symm (wordLeafQueryEquiv d)
    (wordLeafQueryEquiv d).left_inv
    (fun p => by
      cases p with
      | mk a b => cases b; rfl)

/-- Total decoder for `encWordFSQuery`. -/
def wordFSQueryDecoder : Decoder encWordFSQuery :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits)
      (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun (st, iv, cs, dc, pm) => ⟨st, iv, cs, dc, pm⟩)
    (fun q => (q.stmt, q.iv, q.coms, q.dCorr, q.preMsg))
    (fun _ => rfl)
    (fun (st, iv, cs, dc, pm) => (encWordFSQuery_apply ⟨st, iv, cs, dc, pm⟩).symm)

/-- Total decoder for `encWordVOLEITHProof`. -/
def wordVOLEITHProofDecoder : Decoder encWordVOLEITHProof :=
  (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits)
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))))).map
    (fun (iv, cs, dc, pm, ok) => ⟨iv, cs, dc, pm, ok⟩)
    (fun p => (p.iv, p.coms, p.dCorr, p.preMsg, p.openKeys))
    (fun _ => rfl)
    (fun (iv, cs, dc, pm, ok) => (encWordVOLEITHProof_apply ⟨iv, cs, dc, pm, ok⟩).symm)

/-- Word-level `LeafQuery.seed` projection is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordLeafQuery_seed (d : ℕ) :
    ComputableInPolyTime (fun q : LeafQuery d (List Bool) (List Bool) => q.seed)
      (encWordLeafQuery d) encBits :=
  (ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.of_eq (f := wordLeafQueryEquiv d)
      (encOut := encPair encBits (encPair encBits (encFinEnum (Fin (2 ^ d))))) fun _ => rfl)

/-- Word-level `LeafQuery.iv` projection is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordLeafQuery_iv (d : ℕ) :
    ComputableInPolyTime (fun q : LeafQuery d (List Bool) (List Bool) => q.iv)
      (encWordLeafQuery d) encBits :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.of_eq (f := wordLeafQueryEquiv d)
      (encOut := encPair encBits (encPair encBits (encFinEnum (Fin (2 ^ d))))) fun _ => rfl))

/-- Word-level `LeafQuery.index` projection is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordLeafQuery_index (d : ℕ) :
    ComputableInPolyTime (fun q : LeafQuery d (List Bool) (List Bool) => q.index)
      (encWordLeafQuery d) (encFinEnum (Fin (2 ^ d))) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.of_eq (f := wordLeafQueryEquiv d)
      (encOut := encPair encBits (encPair encBits (encFinEnum (Fin (2 ^ d))))) fun _ => rfl))

/-- Constructing a word-level `LeafQuery` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordLeafQuery_mk (d : ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {seed iv : α → List Bool} {idx : α → Fin (2 ^ d)}
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hiv : ComputableInPolyTime iv encIn encBits)
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin (2 ^ d)))) :
    ComputableInPolyTime (fun a => (⟨seed a, iv a, idx a⟩ : LeafQuery d (List Bool) (List Bool)))
      encIn (encWordLeafQuery d) :=
  (ComputableInPolyTime.of_eq (f := (wordLeafQueryEquiv d).symm)
    (encOut := encWordLeafQuery d) fun p => by
      cases p with | mk s p' => cases p'; rfl).comp (hseed.prod (hiv.prod hidx))

/-! ### 2. Word-level memoization, `FAEST.Conversion`, verifier, and trace extractor -/

/-- Normalize a bit list to fixed width `len` by zero-padding short lists and truncating long
lists; agrees identically with `encBitString len (BitString.ofList len w)`. -/
def normWordBits (len : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate len false).take len

@[simp]
theorem length_normWordBits (len : ℕ) (w : List Bool) :
    (normWordBits len w).length = len := by
  simp [normWordBits]

theorem normWordBits_eq_encBitString (len : ℕ) (w : List Bool) :
    normWordBits len w = encBitString len (BitString.ofList len w) := by
  rw [encBitString_apply, BitString.ofFn_ofList_eq_take, normWordBits]

theorem normWordBits_encBitString (len : ℕ) (b : BitString len) :
    normWordBits len (encBitString len b) = encBitString len b := by
  rw [normWordBits_eq_encBitString, encBitString_apply, encBitString_apply, BitString.ofList_ofFn]

@[fun_prop]
theorem computableInPolyTime_normWordBits {α : Type} {encIn : α ↪ List Bool}
    {len : α → ℕ} {w : α → List Bool}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => normWordBits (len a) (w a)) encIn encBits := by
  unfold normWordBits
  have hrep : ComputableInPolyTime (fun a => List.replicate (len a) false) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hlen
  exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw hrep) hlen

end

public section

/-- View a raw `List (List Bool)` as a `Fin k → BitString len` table, defaulting missing entries to
`0` and normalizing each entry with `BitString.ofList len`. -/
private def listToFinBits (k len : ℕ) (xs : List (List Bool)) : Fin k → BitString len :=
  fun i => BitString.ofList len (xs.getD i.val [])

end

@[expose] public section

/-- Canonicalize a `WordFSQuery` to `(d, comLen, rowLen)` and `normStmt` so word-level lookup
matches typed `FSQuery d comLen rowLen` lookup iff the decoded typed queries agree. -/
def canonicalizeFSQuery (d comLen rowLen : ℕ) (normStmt : List Bool → List Bool)
    (q : WordFSQuery) : WordFSQuery where
  stmt := normStmt q.stmt
  iv := q.iv
  coms := List.ofFn fun i : Fin (2 ^ d) => normWordBits comLen (q.coms.getD i.val [])
  dCorr := normWordBits rowLen q.dCorr
  preMsg := q.preMsg

end

public section

/-- Convert a `WordFSQuery` to a typed `VOLE.FSQuery d comLen rowLen`. -/
def wordFSQueryToTyped {Stmt : Type} (d comLen rowLen : ℕ)
    (decStmt : List Bool → Stmt) (q : WordFSQuery) :
    FSQuery d comLen rowLen Stmt (List Bool) (List Bool) where
  stmt := decStmt q.stmt
  iv := q.iv
  coms := listToFinBits (2 ^ d) comLen q.coms
  dCorr := BitString.ofList rowLen q.dCorr
  preMsg := q.preMsg

end

@[expose] public section

theorem wordFSQueryToTyped_canonicalize {Stmt : Type} (d comLen rowLen : ℕ)
    {encStmt : Stmt ↪ List Bool} (D : Decoder encStmt) (q : WordFSQuery) :
    wordFSQueryToTyped d comLen rowLen D.decode
        (canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q) =
      wordFSQueryToTyped d comLen rowLen D.decode q := by
  cases q
  simp only [wordFSQueryToTyped, canonicalizeFSQuery, D.decode_enc]
  congr 1
  · funext i
    simp only [listToFinBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      i.isLt, ↓reduceDIte, Option.getD_some, normWordBits_eq_encBitString, encBitString_apply,
      BitString.ofList_ofFn]
  · simp only [normWordBits_eq_encBitString, encBitString_apply, BitString.ofList_ofFn]

theorem canonicalizeFSQuery_eq_iff {Stmt : Type} (d comLen rowLen : ℕ)
    {encStmt : Stmt ↪ List Bool} (D : Decoder encStmt) (q₁ q₂ : WordFSQuery) :
    canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q₁ =
        canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q₂ ↔
      wordFSQueryToTyped d comLen rowLen D.decode q₁ =
        wordFSQueryToTyped d comLen rowLen D.decode q₂ := by
  constructor
  · intro h
    rw [← wordFSQueryToTyped_canonicalize d comLen rowLen D q₁,
      ← wordFSQueryToTyped_canonicalize d comLen rowLen D q₂, h]
  · intro h
    have hst : encStmt (D.decode q₁.stmt) = encStmt (D.decode q₂.stmt) :=
      congrArg (fun x => encStmt x.stmt) h
    have hiv : q₁.iv = q₂.iv := congrArg FSQuery.iv h
    have hpm : q₁.preMsg = q₂.preMsg := congrArg FSQuery.preMsg h
    have hdc : normWordBits rowLen q₁.dCorr = normWordBits rowLen q₂.dCorr := by
      simp only [normWordBits_eq_encBitString]
      exact congrArg (encBitString rowLen ∘ FSQuery.dCorr) h
    have hcoms :
        (List.ofFn fun i : Fin (2 ^ d) => normWordBits comLen (q₁.coms.getD i.val [])) =
          List.ofFn fun i : Fin (2 ^ d) => normWordBits comLen (q₂.coms.getD i.val []) := by
      congr 1
      funext i
      simp only [normWordBits_eq_encBitString]
      exact congrArg (fun x => encBitString comLen (x.coms i)) h
    cases q₁; cases q₂
    simp only [canonicalizeFSQuery] at hst hiv hpm hdc hcoms ⊢
    congr

private theorem computableInPolyTime_listOfFn_const {k : ℕ} {α β : Type}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → Fin k → β}
    (hf : ∀ i : Fin k, ComputableInPolyTime (fun a => f a i) encIn encB) :
    ComputableInPolyTime (fun a => List.ofFn (f a)) encIn (encList encB) := by
  induction k with
  | zero =>
    have heq : (fun a => List.ofFn (f a)) = fun _ => [] := by
      funext a; simp [List.ofFn_zero]
    rw [heq]
    exact ComputableInPolyTime.const []
  | succ k ih =>
    have ih' := ih (f := fun a i => f a i.succ) (fun i => hf i.succ)
    have h0 := hf 0
    have heq : (fun a => List.ofFn (f a)) = fun a => f a 0 :: List.ofFn (fun i => f a i.succ) := by
      funext a; exact List.ofFn_succ
    rw [heq]
    fun_prop

private theorem computableInPolyTime_beq_of_enc {K : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) :
    ComputableInPolyTime (fun p : K × K => p.1 == p.2) (encPair encK encK) encBool := by
  have heq : (fun p : K × K => p.1 == p.2) =
      (fun p : List Bool × List Bool => p.1 == p.2) ∘
        fun p : K × K => (encK p.1, encK p.2) := by
    funext p
    simp [encK.injective.eq_iff]
  rw [heq]
  have hbits : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 == p.2)
      (encPair encBits encBits) encBool := by fun_prop
  exact hbits.comp
    (((ComputableInPolyTime.of_eq (f := encK) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.fst encK encK)).prod
    ((ComputableInPolyTime.of_eq (f := encK) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd encK encK)))


private theorem computableInPolyTime_listLookup_of_enc {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : K × List (K × V) => p.2.lookup p.1)
      (encPair encK (encList (encPair encK encV))) (encOption encV) := by
  have heq : (fun p : K × List (K × V) => p.2.lookup p.1) =
      fun p : K × List (K × V) =>
        (p.2.find? fun e => e.1 == p.1).map Prod.snd := by
    funext ⟨k, l⟩
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      by_cases heq' : kv.1 = k
      · subst heq'
        simp [List.lookup, List.find?]
      · have hb1 : (kv.1 == k) = false := beq_false_of_ne heq'
        have hb2 : (k == kv.1) = false := beq_false_of_ne (Ne.symm heq')
        simp [List.lookup, List.find?, hb1, hb2, ih]
  rw [heq]
  have hbeq : ComputableInPolyTime (fun p : (K × List (K × V)) × (K × V) => p.2.1 == p.1.1)
      (encPair (encPair encK (encList (encPair encK encV))) (encPair encK encV)) encBool := by
    have hp := computableInPolyTime_beq_of_enc encK
    exact hp.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
       ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hfind := ComputableInPolyTime.findWithInput (test := fun x e => e.1 == x.1)
    (ComputableInPolyTime.snd encK (encList (encPair encK encV))) hbeq
  fun_prop

private theorem computableInPolyTime_canonicalizeFSQuery {d : ℕ}
    {α : Type} {encIn : α ↪ List Bool}
    {comLen rowLen : α → ℕ} {normStmt : List Bool → List Bool} {q : α → WordFSQuery}
    (hcomLen : ComputableInPolyTime comLen encIn encUnary)
    (hrowLen : ComputableInPolyTime rowLen encIn encUnary)
    (hstmt : ComputableInPolyTime normStmt encBits encBits)
    (hq : ComputableInPolyTime q encIn encWordFSQuery) :
    ComputableInPolyTime
      (fun a => canonicalizeFSQuery d (comLen a) (rowLen a) normStmt (q a))
      encIn encWordFSQuery := by
  have hcoms : ComputableInPolyTime
      (fun a => List.ofFn fun i : Fin (2 ^ d) =>
        normWordBits (comLen a) ((q a).coms.getD i.val []))
      encIn (encList encBits) := by
    refine computableInPolyTime_listOfFn_const fun i => ?_
    refine computableInPolyTime_normWordBits hcomLen ?_
    exact ComputableInPolyTime.listGetDWithInput (encWordFSQuery_coms_polyTime hq)
      (ComputableInPolyTime.const i.val) []
  have hdc : ComputableInPolyTime (fun a => normWordBits (rowLen a) (q a).dCorr) encIn encBits :=
    computableInPolyTime_normWordBits hrowLen (by fun_prop)
  unfold canonicalizeFSQuery
  fun_prop

attribute [local fun_prop] computableInPolyTime_canonicalizeFSQuery

/-- Canonical word-level `H_leaf` memoizer using `BitString.sampleList`. -/
noncomputable def memoizeLeafWord (d : ℕ) (sdLen comLen : ℕ → ℕ)
    (n : ℕ) (q : LeafQuery d (List Bool) (List Bool)) :
    StateT (WordLeafTrace d) ProbComp (List Bool × List Bool) :=
  Cslib.memoize
    (fun _ => do
      let sd ← BitString.sampleList (sdLen n)
      let com ← BitString.sampleList (comLen n)
      pure (sd, com))
    q

/-- Canonical word-level `H_FS` memoizer normalizing queries via `canonicalizeFSQuery` and
sampling `BitString.sampleList (chalLen n)`. -/
noncomputable def memoizeFSWord (d : ℕ) (comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool) (n : ℕ) (q : WordFSQuery) :
    StateT WordFSTrace ProbComp (List Bool) :=
  Cslib.memoize
    (fun _ => BitString.sampleList (chalLen n))
    (canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q)

end

public section

/-- Word-level `FAEST.pairRows`, XORing even and odd pairs at declared bit width `width`. -/
private def pairRowsWord {d : ℕ} (width : ℕ) (rows : Fin (2 ^ (d + 1)) → List Bool) :
    Fin (2 ^ d) → List Bool :=
  fun i => BitString.listXor width [rows (FAEST.pairIndex i false), rows (FAEST.pairIndex i true)]

/-- Word-level `FAEST.oddColumn`, XORing all odd-indexed rows at declared bit width `width`. -/
private def oddColumnWord {d : ℕ} (width : ℕ) (rows : Fin (2 ^ (d + 1)) → List Bool) :
    List Bool :=
  BitString.listXor width (List.ofFn fun i : Fin (2 ^ d) => rows (FAEST.pairIndex i true))

/-- Word-level `FAEST.convertExpandedRows`, returning `(u, qCols)` with width-normalized words. -/
def convertExpandedRowsWord :
    (d width : ℕ) → (Fin (2 ^ d) → List Bool) → List Bool × (Fin d → List Bool)
  | 0, width, rows => (normWordBits width (rows 0), fun i => Fin.elim0 i)
  | d + 1, width, rows =>
    let tail := convertExpandedRowsWord d width (pairRowsWord width rows)
    (tail.1, Fin.cases (oddColumnWord width rows) tail.2)

end

@[expose] public section

theorem convertExpandedRowsWord_eq :
    ∀ (d width : ℕ) (rows : Fin (2 ^ d) → List Bool),
      (convertExpandedRowsWord d width rows).1 = encBitString width
          (FAEST.convertExpandedRows d fun i => BitString.ofList width (rows i)).u ∧
        ∀ j : Fin d, (convertExpandedRowsWord d width rows).2 j =
          encBitString width
            ((FAEST.convertExpandedRows d fun i => BitString.ofList width (rows i)).columns j)
  | 0, width, rows => by
    refine ⟨?_, fun j => Fin.elim0 j⟩
    simp only [convertExpandedRowsWord, FAEST.convertExpandedRows, normWordBits_eq_encBitString]
  | d + 1, width, rows => by
    have hpair :
        (fun i => BitString.ofList width (pairRowsWord width rows i)) =
          FAEST.pairRows (fun i => BitString.ofList width (rows i)) := by
      funext i
      simp only [pairRowsWord, FAEST.pairRows, BitString.ofList_listXor_pair]
    have ih := convertExpandedRowsWord_eq d width (pairRowsWord width rows)
    rw [hpair] at ih
    refine ⟨ih.1, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · simp only [convertExpandedRowsWord, Fin.cases_zero, oddColumnWord,
        FAEST.convertExpandedRows, FAEST.oddColumn, encBitString_apply,
        BitString.listXor_eq_ofFn_sum]
    · intro k
      simpa only [convertExpandedRowsWord, Fin.cases_succ, FAEST.convertExpandedRows] using ih.2 k

private theorem computableInPolyTime_convertExpandedRowsWord (d : ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {width : α → ℕ} {rows : α → Fin (2 ^ d) → List Bool}
    (hwidth : ComputableInPolyTime width encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordRows d)) :
    ComputableInPolyTime (fun a => convertExpandedRowsWord d (width a) (rows a))
      encIn (encPair encBits (encWordCols d)) := by
  induction d with
  | zero =>
    have h0 : ComputableInPolyTime (fun a => normWordBits (width a) (rows a 0)) encIn encBits :=
      computableInPolyTime_normWordBits hwidth
        ((ComputableInPolyTime.pi_apply encBits 0).comp hrows)
    have hcols : ComputableInPolyTime
        (fun _ : α => (fun i : Fin 0 => Fin.elim0 i : Fin 0 → List Bool))
        encIn (encWordCols 0) :=
      ComputableInPolyTime.pi fun i => Fin.elim0 i
    exact h0.prod hcols
  | succ d ih =>
    have hpair : ComputableInPolyTime (fun a => pairRowsWord (width a) (rows a))
        encIn (encWordRows d) := by
      refine ComputableInPolyTime.pi fun i => ?_
      have hi0 := (ComputableInPolyTime.pi_apply encBits (FAEST.pairIndex i false)).comp hrows
      have hi1 := (ComputableInPolyTime.pi_apply encBits (FAEST.pairIndex i true)).comp hrows
      exact ComputableInPolyTime.bitsXorWithInput hwidth
        ((ComputableInPolyTime.cons encBits).comp
          (hi0.prod ((ComputableInPolyTime.cons encBits).comp
            (hi1.prod (ComputableInPolyTime.const [])))))
    have htail := ih hpair
    have hodd : ComputableInPolyTime (fun a => oddColumnWord (width a) (rows a)) encIn encBits := by
      have hlist : ComputableInPolyTime
          (fun a => List.ofFn fun i : Fin (2 ^ d) => rows a (FAEST.pairIndex i true))
          encIn (encList encBits) :=
        computableInPolyTime_listOfFn_const fun i =>
          (ComputableInPolyTime.pi_apply encBits (FAEST.pairIndex i true)).comp hrows
      exact ComputableInPolyTime.bitsXorWithInput hwidth hlist
    have hcols : ComputableInPolyTime
        (fun a => Fin.cases (oddColumnWord (width a) (rows a))
          (convertExpandedRowsWord d (width a) (pairRowsWord (width a) (rows a))).2)
        encIn (encWordCols (d + 1)) := by
      refine ComputableInPolyTime.pi fun j => ?_
      refine Fin.cases ?_ ?_ j
      · exact hodd
      · intro k
        exact (ComputableInPolyTime.pi_apply encBits k).comp htail.snd'
    exact htail.fst'.prod hcols

attribute [local fun_prop] computableInPolyTime_convertExpandedRowsWord

/-- Word-level `VOLE.collectOpenRows`, recursively opening `2 ^ d - 1` leaves via
`memoizeLeafWord` and normalizing expanded rows to width `rowLen n`. -/
noncomputable def collectOpenRowsWord (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (openKeys coms : List (List Bool)) (hidden : Fin (2 ^ d)) :
    (k : ℕ) → k ≤ 2 ^ d →
    StateT (WordLeafTrace d) ProbComp (Option (Fin (2 ^ d) → List Bool))
  | 0, _ => fun tr₁ => pure (some (fun _ => List.replicate (rowLen n) false), tr₁)
  | k + 1, hk => fun tr₁ => do
    let vIdx : Fin (2 ^ d) := ⟨k, hk⟩
    let (rest, tr₁') ← collectOpenRowsWord d sdLen comLen rowLen expand n iv openKeys coms
      hidden k (Nat.le_of_lt hk) tr₁
    if vIdx = 0 then
      pure (rest, tr₁')
    else
      let pIdx := FAEST.xorIndex vIdx hidden
      let q : LeafQuery d (List Bool) (List Bool) := ⟨openKeys.getD pIdx.val [], iv, pIdx⟩
      let (out, tr₁'') ← memoizeLeafWord d sdLen comLen n q tr₁'
      if out.2 = normWordBits (comLen n) (coms.getD pIdx.val []) then
        pure (rest.map fun rows => Function.update rows vIdx
          (normWordBits (rowLen n) (expand n out.1)), tr₁'')
      else
        pure (none, tr₁'')

/-- Word-level VOLEitH verifier over `WordVOLETraceState d`, running `memoizeFSWord`,
`collectOpenRowsWord`, `convertExpandedRowsWord`, and `checkRel`. -/
noncomputable def voleithVerifyWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (normStmt : List Bool → List Bool)
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmt : List Bool) (prf : WordVOLEITHProof) :
    StateT (WordVOLETraceState d) ProbComp Bool := fun roSt => do
  let fsQ : WordFSQuery := ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩
  let (delta, tr₂') ← memoizeFSWord d comLen rowLen chalLen normStmt n fsQ roSt.2
  let hidden := chalToIdx n delta
  let (vRows, tr₁') ← collectOpenRowsWord d sdLen comLen rowLen expand n prf.iv
    prf.openKeys prf.coms hidden (2 ^ d) le_rfl roSt.1
  let ok := vRows.elim false fun rows =>
    let conv := convertExpandedRowsWord d (rowLen n) rows
    let dCorrNorm := normWordBits (rowLen n) prf.dCorr
    checkRel n ck (normStmt stmt) conv.2 dCorrNorm prf.preMsg delta
  pure (ok, (tr₁', tr₂'))

end

public section

/-- Word-level straight-line leaf trace extraction of `u = ∑ rows_i` (`allRows`) padded/truncated to
`rowLen n`, matching `(VOLE.extractVOLEFromTrace ...).u`. -/
private def extractVOLEBitsFromTrace (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (n : ℕ) (tr : WordLeafTrace d)
    (iv : List Bool) (coms : List (List Bool)) : List Bool :=
  BitString.listXor (rowLen n) <| List.ofFn fun idx : Fin (2 ^ d) =>
    let comNorm := normWordBits (comLen n) (coms.getD idx.val [])
    (tr.find? fun (q, (_, com)) =>
        decide (q.iv = iv ∧ q.index = idx ∧ normWordBits (comLen n) com = comNorm)).elim
      (List.replicate (rowLen n) false)
      fun (_, (sd, _)) => normWordBits (rowLen n) (expand n (normWordBits (sdLen n) sd))

/-- Word-level straight-line witness extractor matching `VOLE.extractWitnessFromTrace`. -/
def extractWitnessBitsFromTrace {Wit : Type} (d : ℕ)
    (sdLen comLen rowLen : ℕ → ℕ) (expand : ℕ → List Bool → List Bool)
    (decWit : ℕ → List Bool → Wit) (n : ℕ) (tr : WordLeafTrace d)
    (prf : WordVOLEITHProof) : Wit :=
  let u := extractVOLEBitsFromTrace d sdLen comLen rowLen expand n tr prf.iv prf.coms
  decWit n (BitString.listXor (rowLen n) [prf.dCorr, u])

end

@[expose] public section

/-- Length invariant on `WordVOLETraceState d`: every cached leaf output has widths
`(sdLen n, comLen n)` and every cached FS entry is canonicalized with challenge width
`chalLen n`. -/
def WordTraceLenInv (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool) (n : ℕ) (roSt : WordVOLETraceState d) : Prop :=
  (∀ q sd com, (q, (sd, com)) ∈ roSt.1 → sd.length = sdLen n ∧ com.length = comLen n) ∧
    (∀ q delta, (q, delta) ∈ roSt.2 →
      q = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q ∧ delta.length = chalLen n)

private theorem computableInPolyTime_lookupWordLeaf (d : ℕ) :
    ComputableInPolyTime
      (fun p : LeafQuery d (List Bool) (List Bool) × WordLeafTrace d => p.2.lookup p.1)
      (encPair (encWordLeafQuery d) (encWordLeafTrace d)) (encOption encWordPair) :=
  computableInPolyTime_listLookup_of_enc (encWordLeafQuery d) encWordPair

attribute [local fun_prop] computableInPolyTime_lookupWordLeaf

private theorem computableInPolyTime_lookupWordFS :
    ComputableInPolyTime (fun p : WordFSQuery × WordFSTrace => p.2.lookup p.1)
      (encPair encWordFSQuery encWordFSTrace) (encOption encBits) :=
  computableInPolyTime_listLookup_of_enc encWordFSQuery encBits

attribute [local fun_prop] computableInPolyTime_lookupWordFS

private theorem isPPTOn_memoizeLeafWord (d : ℕ) {sdLen comLen : ℕ → ℕ}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary) :
    IsPPTOn (encPair encUnary (encPair (encWordLeafQuery d) (encWordLeafTrace d)))
      (encPair encWordPair (encWordLeafTrace d))
      (fun p => memoizeLeafWord d sdLen comLen p.1 p.2.1 p.2.2) := by
  have heq :
      (fun p : ℕ × LeafQuery d (List Bool) (List Bool) × WordLeafTrace d =>
        memoizeLeafWord d sdLen comLen p.1 p.2.1 p.2.2) =
        (fun p : ℕ × LeafQuery d (List Bool) (List Bool) × WordLeafTrace d =>
          let opt := p.2.2.lookup p.2.1
          if opt.isSome then pure (opt.getD ([], []), p.2.2)
          else do
            let sd ← BitString.sampleList (sdLen p.1)
            let com ← BitString.sampleList (comLen p.1)
            pure ((sd, com), (p.2.1, (sd, com)) :: p.2.2)) := by
    funext ⟨n, q, tr⟩
    dsimp only [memoizeLeafWord, Cslib.memoize]
    cases tr.lookup q <;> simp
  rw [heq]
  have hlu :
      ComputableInPolyTime
        (fun p : ℕ × LeafQuery d (List Bool) (List Bool) × WordLeafTrace d => p.2.2.lookup p.2.1)
        (encPair encUnary (encPair (encWordLeafQuery d) (encWordLeafTrace d)))
        (encOption encWordPair) := by
    fun_prop
  have hsd' : IsPPTOn (encPair encUnary (encPair (encWordLeafQuery d) (encWordLeafTrace d)))
      encBits (fun p => BitString.sampleList (sdLen p.1)) :=
    (hsd.comp (ComputableInPolyTime.fst _ _)).sampleList
  have hcom' : IsPPTOn (encPair encUnary (encPair (encWordLeafQuery d) (encWordLeafTrace d)))
      encBits (fun p => BitString.sampleList (comLen p.1)) :=
    (hcom.comp (ComputableInPolyTime.fst _ _)).sampleList
  ppt

private theorem isPPTOn_memoizeFSWord (d : ℕ) {comLen rowLen chalLen : ℕ → ℕ}
    {normStmt : List Bool → List Bool}
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hstmt : ComputableInPolyTime normStmt encBits encBits) :
    IsPPTOn (encPair encUnary (encPair encWordFSQuery encWordFSTrace))
      (encPair encBits encWordFSTrace)
      (fun p => memoizeFSWord d comLen rowLen chalLen normStmt p.1 p.2.1 p.2.2) := by
  let EIn := encPair encUnary (encPair encWordFSQuery encWordFSTrace)
  have heq :
      (fun p : ℕ × WordFSQuery × WordFSTrace =>
        memoizeFSWord d comLen rowLen chalLen normStmt p.1 p.2.1 p.2.2) =
        (fun p : ℕ × WordFSQuery × WordFSTrace =>
          let qCan := canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normStmt p.2.1
          let opt := p.2.2.lookup qCan
          if opt.isSome then pure (opt.getD [], p.2.2)
          else do
            let delta ← BitString.sampleList (chalLen p.1)
            pure (delta, (qCan, delta) :: p.2.2)) := by
    funext ⟨n, q, tr⟩
    dsimp only [memoizeFSWord, Cslib.memoize]
    cases tr.lookup (canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q) <;> simp
  rw [heq]
  have hcan :
      ComputableInPolyTime
        (fun p : ℕ × WordFSQuery × WordFSTrace =>
          canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normStmt p.2.1)
        EIn encWordFSQuery := by
    have hcom' : ComputableInPolyTime (fun p : ℕ × WordFSQuery × WordFSTrace => comLen p.1)
        EIn encUnary := hcom.comp (ComputableInPolyTime.fst _ _)
    have hrow' : ComputableInPolyTime (fun p : ℕ × WordFSQuery × WordFSTrace => rowLen p.1)
        EIn encUnary := hrow.comp (ComputableInPolyTime.fst _ _)
    have hq' : ComputableInPolyTime (fun p : ℕ × WordFSQuery × WordFSTrace => p.2.1)
        EIn encWordFSQuery := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    exact computableInPolyTime_canonicalizeFSQuery hcom' hrow' hstmt hq'
  have hlu :
      ComputableInPolyTime
        (fun p : ℕ × WordFSQuery × WordFSTrace =>
          p.2.2.lookup (canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normStmt p.2.1))
        EIn (encOption encBits) := by
    have htr : ComputableInPolyTime (fun p : ℕ × WordFSQuery × WordFSTrace => p.2.2)
        EIn encWordFSTrace := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact (computableInPolyTime_lookupWordFS).comp (hcan.prod htr)
  have hchal' : IsPPTOn EIn encBits (fun p => BitString.sampleList (chalLen p.1)) :=
    (hchal.comp (ComputableInPolyTime.fst _ _)).sampleList
  ppt

private theorem canonicalizeFSQuery_idem (d comLen rowLen : ℕ)
    {normStmt : List Bool → List Bool} (hnormIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    (q : WordFSQuery) :
    canonicalizeFSQuery d comLen rowLen normStmt
        (canonicalizeFSQuery d comLen rowLen normStmt q) =
      canonicalizeFSQuery d comLen rowLen normStmt q := by
  cases q
  simp only [canonicalizeFSQuery, hnormIdem, normWordBits_eq_encBitString, encBitString_apply,
    BitString.ofList_ofFn]
  congr 1
  exact congrArg List.ofFn <| funext fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, BitString.ofList_ofFn]

private theorem mem_support_memoize_iff {K V : Type} [BEq K]
    (sample : K → ProbComp V) (k : K) (tr : List (K × V)) (out : V) (tr' : List (K × V)) :
    (out, tr') ∈ (ProbComp.eval (Cslib.memoize sample k tr)).support ↔
      (∃ v, tr.lookup k = some v ∧ out = v ∧ tr' = tr) ∨
      (tr.lookup k = none ∧ out ∈ (ProbComp.eval (sample k)).support ∧ tr' = (k, out) :: tr) := by
  dsimp only [Cslib.memoize]
  cases hlu : tr.lookup k with
  | some v =>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq,
      Option.some.injEq, reduceCtorEq, false_and, or_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨v, rfl, h1, h2⟩, fun ⟨_, hv, h1, h2⟩ => ⟨h1.trans hv.symm, h2⟩⟩
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
      false_or, true_and]
    exact ⟨fun ⟨v, hv, h1, h2⟩ => ⟨h1 ▸ hv, h1 ▸ h2⟩, fun ⟨ho, h2⟩ => ⟨out, ho, rfl, h2⟩⟩

private theorem memoizeLeafWord_support (d : ℕ) (sdLen comLen : ℕ → ℕ)
    (n : ℕ) (q : LeafQuery d (List Bool) (List Bool)) (tr₁ : WordLeafTrace d)
    (hinv : ∀ q' sd' com', (q', (sd', com')) ∈ tr₁ → sd'.length = sdLen n ∧ com'.length = comLen n)
    {out : List Bool × List Bool} {tr₁' : WordLeafTrace d}
    (hmem : (out, tr₁') ∈ (ProbComp.eval (memoizeLeafWord d sdLen comLen n q tr₁)).support) :
    (∀ q' sd' com', (q', (sd', com')) ∈ tr₁' → sd'.length = sdLen n ∧ com'.length = comLen n) ∧
      out.1.length = sdLen n ∧ out.2.length = comLen n ∧
      (encWordLeafTrace d tr₁').length ≤
        (encWordLeafTrace d tr₁).length +
          2 * (2 * (encWordLeafQuery d q).length + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) +
            1 := by
  dsimp only [memoizeLeafWord] at hmem
  rw [mem_support_memoize_iff] at hmem
  rcases hmem with ⟨v, hlu, rfl, rfl⟩ | ⟨_, hsam, rfl⟩
  · have hv := List.mem_of_lookup_eq_some hlu
    exact ⟨hinv, (hinv q out.1 out.2 hv).1, (hinv q out.1 out.2 hv).2, by omega⟩
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hsam
    rcases hsam with ⟨sd, hsd, com, hcom, rfl⟩
    have hsdLen : sd.length = sdLen n := by
      rw [BitString.eval_sampleList] at hsd
      exact BitString.length_of_mem_support_uniformList hsd
    have hcomLen : com.length = comLen n := by
      rw [BitString.eval_sampleList] at hcom
      exact BitString.length_of_mem_support_uniformList hcom
    refine ⟨fun q' sd' com' he => ?_, hsdLen, hcomLen, ?_⟩
    · rcases List.mem_cons.mp he with hhead | he'
      · obtain ⟨rfl, hp⟩ := Prod.mk.inj hhead
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨hsdLen, hcomLen⟩
      · exact hinv q' sd' com' he'
    · simp only [encWordLeafTrace, encWordLeafEntry, encWordPair, encList_cons,
        List.length_append, length_frame, length_encPair, encBits_apply, hsdLen, hcomLen]
      omega

private theorem memoizeFSWord_support (d : ℕ) (comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool) (hnormIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    (n : ℕ) (q : WordFSQuery) (tr₂ : WordFSTrace)
    (hinv : ∀ q' d', (q', d') ∈ tr₂ →
      q' = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q' ∧ d'.length = chalLen n)
    {delta : List Bool} {tr₂' : WordFSTrace}
    (hmem : (delta, tr₂') ∈
      (ProbComp.eval (memoizeFSWord d comLen rowLen chalLen normStmt n q tr₂)).support) :
    (∀ q' d', (q', d') ∈ tr₂' →
        q' = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q' ∧ d'.length = chalLen n) ∧
      delta.length = chalLen n ∧
      (encWordFSTrace tr₂').length ≤
        (encWordFSTrace tr₂).length +
          2 * (2 * (encWordFSQuery
            (canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q)).length +
            2 * chalLen n + 2) + 1 := by
  dsimp only [memoizeFSWord] at hmem
  let qCan := canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q
  have hcanId : qCan = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt qCan :=
    (canonicalizeFSQuery_idem d (comLen n) (rowLen n) hnormIdem q).symm
  rw [mem_support_memoize_iff] at hmem
  rcases hmem with ⟨v, hlu, rfl, rfl⟩ | ⟨_, hdBits, rfl⟩
  · have hv := List.mem_of_lookup_eq_some hlu
    exact ⟨hinv, (hinv qCan delta hv).2, by omega⟩
  · have hdLen : delta.length = chalLen n := by
      rw [BitString.eval_sampleList] at hdBits
      exact BitString.length_of_mem_support_uniformList hdBits
    refine ⟨fun q' d' he => ?_, hdLen, ?_⟩
    · rcases List.mem_cons.mp he with hhead | he'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        exact ⟨hcanId, hdLen⟩
      · exact hinv q' d' he'
    · simp only [encWordFSTrace, encWordFSEntry, encList_cons, List.length_append,
        length_frame, length_encPair, encBits_apply]
      omega

private theorem computableInPolyTime_update_const {k : ℕ} {α β : Type}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → Fin k → β} (idx : Fin k) {g : α → β}
    (hf : ComputableInPolyTime f encIn (encPi encB))
    (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun a => Function.update (f a) idx (g a)) encIn (encPi encB) := by
  refine ComputableInPolyTime.pi fun i => ?_
  by_cases hi : i = idx
  · subst hi
    simpa only [Function.update_self] using hg
  · have hne : (fun a => Function.update (f a) idx (g a) i) = fun a => f a i := by
      funext a; simp [Function.update_of_ne hi]
    rw [hne]
    exact (ComputableInPolyTime.pi_apply encB i).comp hf

private theorem isPPTOn_collectOpenRowsWord (d : ℕ) {sdLen comLen rowLen : ℕ → ℕ}
    {expand : ℕ → List Bool → List Bool}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (k : ℕ) (hk : k ≤ 2 ^ d) :
    IsPPTOn
      (encPair encUnary (encPair encBits (encPair (encList encBits) (encPair (encList encBits)
        (encPair (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d))))))
      (encPair (encOption (encWordRows d)) (encWordLeafTrace d))
      (fun p => collectOpenRowsWord d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 k hk p.2.2.2.2.2) := by
  let EIn := encPair encUnary (encPair encBits (encPair (encList encBits)
    (encPair (encList encBits) (encPair (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d)))))
  induction k with
  | zero =>
    have hdet :
        ComputableInPolyTime
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d =>
            (some (fun _ : Fin (2 ^ d) => List.replicate (rowLen p.1) false), p.2.2.2.2.2))
          EIn (encPair (encOption (encWordRows d)) (encWordLeafTrace d)) := by
      have hr :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d => rowLen p.1)
            EIn encUnary :=
        hrow.comp (ComputableInPolyTime.fst _ _)
      have hrep :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d => List.replicate (rowLen p.1) false)
            EIn encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp hr
      have hrows :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d =>
              (fun _ : Fin (2 ^ d) => List.replicate (rowLen p.1) false))
            EIn (encWordRows d) :=
        ComputableInPolyTime.pi fun _ => hrep
      have htr : ComputableInPolyTime
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d => p.2.2.2.2.2)
          EIn (encWordLeafTrace d) := by fun_prop
      exact ((ComputableInPolyTime.optionSome (encWordRows d)).comp hrows).prod htr
    simpa only [collectOpenRowsWord] using hdet.isPPTOn
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hk)
    by_cases h0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · have heq0 :
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d =>
            collectOpenRowsWord d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2.1
              p.2.2.2.2.1 (k + 1) hk p.2.2.2.2.2) =
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d =>
            collectOpenRowsWord d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2.1
              p.2.2.2.2.1 k (Nat.le_of_lt hk) p.2.2.2.2.2) := by
        funext p
        simp [collectOpenRowsWord, h0]
      simpa only [heq0] using ih'
    · have hmem := isPPTOn_memoizeLeafWord d hsd hcom
      let EMid := encPair EIn (encPair (encOption (encWordRows d)) (encWordLeafTrace d))
      let EFin := encPair EMid (encPair encWordPair (encWordLeafTrace d))
      have hxor :
          ComputableInPolyTime (fun h : Fin (2 ^ d) => FAEST.xorIndex ⟨k, hk⟩ h)
            (encFinEnum (Fin (2 ^ d))) (encFinEnum (Fin (2 ^ d))) :=
        ComputableInPolyTime.of_finite _
      have hidxf :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d =>
              FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1)
            EIn (encFinEnum (Fin (2 ^ d))) :=
        hxor.comp (by fun_prop : ComputableInPolyTime
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d => p.2.2.2.2.1) EIn (encFinEnum (Fin (2 ^ d))))
      have hidxNat :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d =>
              (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val) EIn encUnary :=
        (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin (2 ^ d)))
          (encOut := encUnary) Fin.val).comp hidxf
      have hopenList :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d => p.2.2.1)
            EIn (encList encBits) := by fun_prop
      have hcomsList :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d => p.2.2.2.1)
            EIn (encList encBits) := by fun_prop
      have hq :
          ComputableInPolyTime
            (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d =>
              (⟨p.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val [],
                p.2.1, FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1⟩ :
                LeafQuery d (List Bool) (List Bool)))
            EIn (encWordLeafQuery d) :=
        computableInPolyTime_wordLeafQuery_mk d
          (ComputableInPolyTime.listGetDWithInput hopenList hidxNat [])
          (by fun_prop) hidxf
      have hleafPrep :
          ComputableInPolyTime
            (fun x : (ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d) =>
              (x.1.1,
                (⟨x.1.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ x.1.2.2.2.2.1).val [],
                  x.1.2.1, FAEST.xorIndex ⟨k, hk⟩ x.1.2.2.2.2.1⟩ :
                  LeafQuery d (List Bool) (List Bool)),
                x.2.2))
            EMid (encPair encUnary (encPair (encWordLeafQuery d) (encWordLeafTrace d))) :=
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((hq.comp (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
      have hleaf :
          IsPPTOn EMid (encPair encWordPair (encWordLeafTrace d))
            (fun x => memoizeLeafWord d sdLen comLen x.1.1
              ⟨x.1.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ x.1.2.2.2.2.1).val [],
                x.1.2.1, FAEST.xorIndex ⟨k, hk⟩ x.1.2.2.2.2.1⟩ x.2.2) :=
        hmem.preprocess hleafPrep
      have hcomNormE :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) =>
              normWordBits (comLen y.1.1.1)
                (y.1.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ y.1.1.2.2.2.2.1).val []))
            EFin encBits := by
        have hp :
            ComputableInPolyTime
              (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                  Fin (2 ^ d) × WordLeafTrace d) ×
                  (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                  ((List Bool × List Bool) × WordLeafTrace d) => y.1.1)
              EFin EIn :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
        exact computableInPolyTime_normWordBits
          (hcom.comp ((ComputableInPolyTime.fst _ _).comp hp))
          (ComputableInPolyTime.listGetDWithInput (hcomsList.comp hp) (hidxNat.comp hp) [])
      have hout2 :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) => y.2.1.2)
            EFin encBits := by
        have hp :
            ComputableInPolyTime
              (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                  Fin (2 ^ d) × WordLeafTrace d) ×
                  (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                  ((List Bool × List Bool) × WordLeafTrace d) => y.2.1)
              EFin encWordPair :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
        exact (ComputableInPolyTime.snd _ _).comp hp
      have hcond :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) =>
              decide (y.2.1.2 = normWordBits (comLen y.1.1.1)
                (y.1.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ y.1.1.2.2.2.2.1).val [])))
            EFin encBool := by
        have hbeq := (computableInPolyTime_beq_of_enc encBits).comp (hout2.prod hcomNormE)
        have hbeqEq :
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) =>
              decide (y.2.1.2 = normWordBits (comLen y.1.1.1)
                (y.1.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ y.1.1.2.2.2.2.1).val []))) =
            fun y =>
              y.2.1.2 == normWordBits (comLen y.1.1.1)
                (y.1.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ y.1.1.2.2.2.2.1).val []) := by
          funext y
          apply Bool.eq_iff_iff.mpr
          simp [beq_iff_eq]
        rw [hbeqEq]
        exact hbeq
      have hrestOpt :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) => y.1.2.1)
            EFin (encOption (encWordRows d)) :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hrowVal :
          ComputableInPolyTime
            (fun z : (((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d)) ×
                (Fin (2 ^ d) → List Bool) =>
              normWordBits (rowLen z.1.1.1.1) (expand z.1.1.1.1 z.1.2.1.1))
            (encPair EFin (encWordRows d)) encBits := by
        have hn :
            ComputableInPolyTime
              (fun z : (((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                  Fin (2 ^ d) × WordLeafTrace d) ×
                  (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                  ((List Bool × List Bool) × WordLeafTrace d)) ×
                  (Fin (2 ^ d) → List Bool) => z.1.1.1.1)
              (encPair EFin (encWordRows d)) encUnary :=
          (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        have hsdOut :
            ComputableInPolyTime
              (fun z : (((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                  Fin (2 ^ d) × WordLeafTrace d) ×
                  (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                  ((List Bool × List Bool) × WordLeafTrace d)) ×
                  (Fin (2 ^ d) → List Bool) => z.1.2.1.1)
              (encPair EFin (encWordRows d)) encBits :=
          (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
        exact computableInPolyTime_normWordBits (hrow.comp hn) (hexp.comp (hn.prod hsdOut))
      have hupd :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) =>
              y.1.2.1.map fun rows => Function.update rows ⟨k, hk⟩
                (normWordBits (rowLen y.1.1.1) (expand y.1.1.1 y.2.1.1)))
            EFin (encOption (encWordRows d)) :=
        ComputableInPolyTime.optionMapWithInput hrestOpt
          (computableInPolyTime_update_const ⟨k, hk⟩ (ComputableInPolyTime.snd EFin (encWordRows d))
            hrowVal)
      have htr2 :
          ComputableInPolyTime
            (fun y : ((ℕ × List Bool × List (List Bool) × List (List Bool) ×
                Fin (2 ^ d) × WordLeafTrace d) ×
                (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
                ((List Bool × List Bool) × WordLeafTrace d) => y.2.2)
            EFin (encWordLeafTrace d) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hfin :
          IsPPTOn EFin (encPair (encOption (encWordRows d)) (encWordLeafTrace d))
            (fun y =>
              if y.2.1.2 = normWordBits (comLen y.1.1.1)
                  (y.1.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ y.1.1.2.2.2.2.1).val []) then
                pure (y.1.2.1.map fun rows => Function.update rows ⟨k, hk⟩
                  (normWordBits (rowLen y.1.1.1) (expand y.1.1.1 y.2.1.1)), y.2.2)
              else
                pure (none, y.2.2)) :=
        IsPPTOn.ite hcond (hupd.prod htr2).isPPTOn
          (((ComputableInPolyTime.const (none : Option (Fin (2 ^ d) → List Bool))).prod
            htr2).isPPTOn)
      dsimp only [EFin] at hfin
      have hstep2 := hleaf.bind_with
        (second := fun x out =>
          if out.1.2 = normWordBits (comLen x.1.1)
              (x.1.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ x.1.2.2.2.2.1).val []) then
            pure (x.2.1.map fun rows => Function.update rows ⟨k, hk⟩
              (normWordBits (rowLen x.1.1) (expand x.1.1 out.1.1)), out.2)
          else
            pure (none, out.2))
        hfin
      dsimp only [EMid, EIn] at hstep2
      have hcomb := ih'.bind_with
        (second := fun p r => do
          let out ← memoizeLeafWord d sdLen comLen p.1
            ⟨p.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val [],
              p.2.1, FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1⟩ r.2
          if out.1.2 = normWordBits (comLen p.1)
              (p.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val []) then
            pure (r.1.map fun rows => Function.update rows ⟨k, hk⟩
              (normWordBits (rowLen p.1) (expand p.1 out.1.1)), out.2)
          else
            pure (none, out.2))
        hstep2
      have heqFun :
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d =>
            collectOpenRowsWord d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2.1
              p.2.2.2.2.1 (k + 1) hk p.2.2.2.2.2) =
          (fun p : ℕ × List Bool × List (List Bool) × List (List Bool) ×
              Fin (2 ^ d) × WordLeafTrace d => do
            let r ← collectOpenRowsWord d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1
              p.2.2.2.1 p.2.2.2.2.1 k (Nat.le_of_lt hk) p.2.2.2.2.2
            let out ← memoizeLeafWord d sdLen comLen p.1
              ⟨p.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val [],
                p.2.1, FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1⟩ r.2
            if out.1.2 = normWordBits (comLen p.1)
                (p.2.2.2.1.getD (FAEST.xorIndex ⟨k, hk⟩ p.2.2.2.2.1).val []) then
              pure (r.1.map fun rows => Function.update rows ⟨k, hk⟩
                (normWordBits (rowLen p.1) (expand p.1 out.1.1)), out.2)
            else
              pure (none, out.2)) := by
        funext p
        simp [collectOpenRowsWord, h0]
      simpa only [heqFun] using hcomb

private theorem collectOpenRowsWord_support (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (openKeys coms : List (List Bool)) (hidden : Fin (2 ^ d)) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ d) (tr₁ : WordLeafTrace d),
      (∀ q' sd' com', (q', (sd', com')) ∈ tr₁ →
        sd'.length = sdLen n ∧ com'.length = comLen n) →
      ∀ {res : Option (Fin (2 ^ d) → List Bool)} {tr₁' : WordLeafTrace d},
        (res, tr₁') ∈ (ProbComp.eval (collectOpenRowsWord d sdLen comLen rowLen expand n iv
          openKeys coms hidden k hk tr₁)).support →
        (∀ q' sd' com', (q', (sd', com')) ∈ tr₁' →
            sd'.length = sdLen n ∧ com'.length = comLen n) ∧
          (encWordLeafTrace d tr₁').length ≤
            (encWordLeafTrace d tr₁).length +
              k * (2 * (2 * (2 * (encList encBits openKeys).length + 2 * iv.length +
                4 * 2 ^ d + 12) + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) + 1)
  | 0, _, tr₁, hinv, res, tr₁', hmem => by
    simp only [collectOpenRowsWord, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hinv, by simp⟩
  | k + 1, hk, tr₁, hinv, res, tr₁', hmem => by
    dsimp only [collectOpenRowsWord] at hmem
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨rest, tr₁Mid⟩, hmid, hrem⟩
    have ih := collectOpenRowsWord_support d sdLen comLen rowLen expand n iv openKeys coms hidden
      k (Nat.le_of_lt hk) tr₁ hinv hmid
    by_cases h0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hrem
      rcases hrem with ⟨rfl, rfl⟩
      refine ⟨ih.1, ?_⟩
      calc (encWordLeafTrace d tr₁').length
          ≤ (encWordLeafTrace d tr₁).length +
              k * (2 * (2 * (2 * (encList encBits openKeys).length + 2 * iv.length +
                4 * 2 ^ d + 12) + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) + 1) := ih.2
        _ ≤ _ := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
    · simp only [h0, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrem
      rcases hrem with ⟨⟨out, tr₁Next⟩, hleaf, hfin⟩
      have hleafSupp := memoizeLeafWord_support d sdLen comLen n _ tr₁Mid ih.1 hleaf
      have htrEq : tr₁' = tr₁Next := by
        by_cases hcomEq : out.2 = normWordBits (comLen n)
            (coms.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [])
        · simp only [hcomEq, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hfin
          exact hfin.2
        · simp only [hcomEq, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hfin
          exact hfin.2
      subst htrEq
      have hkeyLen : (openKeys.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val []).length ≤
          (encList encBits openKeys).length := by
        by_cases hmemL : (FAEST.xorIndex ⟨k, hk⟩ hidden).val < openKeys.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmemL,
            Option.getD_some]
          simpa only [encBits_apply] using
            SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
              openKeys _ (List.getElem_mem hmemL)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hmemL)]
      have hqLen :
          (encWordLeafQuery d ⟨openKeys.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [], iv,
            FAEST.xorIndex ⟨k, hk⟩ hidden⟩).length ≤
            2 * (encList encBits openKeys).length + 2 * iv.length + 4 * 2 ^ d + 12 := by
        have hfinLt : (encFinEnum (Fin (2 ^ d)) (FAEST.xorIndex ⟨k, hk⟩ hidden)).length <
            Nat.card (Fin (2 ^ d)) :=
          length_encFinEnum_lt _
        rw [Nat.card_fin] at hfinLt
        simp only [encWordLeafQuery, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          wordLeafQueryEquiv, Equiv.coe_fn_mk, length_encPair, encBits_apply]
        omega
      refine ⟨hleafSupp.1, ?_⟩
      have hstepLe := hleafSupp.2.2.2
      rw [Nat.add_mul, Nat.one_mul]
      have hq2 :
          2 * (2 * (encWordLeafQuery d ⟨openKeys.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [], iv,
            FAEST.xorIndex ⟨k, hk⟩ hidden⟩).length + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) +
              1 ≤
            2 * (2 * (2 * (encList encBits openKeys).length + 2 * iv.length + 4 * 2 ^ d + 12) +
              2 * (2 * sdLen n + 2 * comLen n + 2) + 2) + 1 := by
        omega
      omega

private theorem isPPTOn_voleithVerifyWord (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand : ℕ → List Bool → List Bool}
    {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {normStmt : List Bool → List Bool}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hidx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encPair encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (hstmt : ComputableInPolyTime normStmt encBits encBits)
    (hrel : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool) =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        (encPair encBits (encPair encBits encBits)))))
      encBool) :
    IsPPTOn
      (encPair encParamInput (encPair encBits (encPair encWordVOLEITHProof
        (encWordVOLETraceState d))))
      (encPair encBool (encWordVOLETraceState d))
      (fun p => voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normStmt
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let EIn := encPair encParamInput (encPair encBits (encPair encWordVOLEITHProof
    (encWordVOLETraceState d)))
  let EMid := encPair EIn (encPair encBits encWordFSTrace)
  let EFin := encPair EMid (encPair (encOption (encWordRows d)) (encWordLeafTrace d))
  have hfs := isPPTOn_memoizeFSWord d hcom hrow hchal hstmt
  have hcol := isPPTOn_collectOpenRowsWord d hsd hcom hrow hexp (2 ^ d) le_rfl
  have hfsPrep :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d =>
          (p.1.1, (⟨p.2.1, p.2.2.1.iv, p.2.2.1.coms, p.2.2.1.dCorr, p.2.2.1.preMsg⟩ :
            WordFSQuery), p.2.2.2.2))
        EIn (encPair encUnary (encPair encWordFSQuery encWordFSTrace)) := by
    have hn : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d => p.1.1)
        EIn encUnary := by fun_prop
    have hst : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d => p.2.1)
        EIn encBits := by fun_prop
    have hprf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d =>
          p.2.2.1)
        EIn encWordVOLEITHProof := by fun_prop
    have htr2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d =>
          p.2.2.2.2)
        EIn encWordFSTrace := by fun_prop
    have hq : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d =>
          (⟨p.2.1, p.2.2.1.iv, p.2.2.1.coms, p.2.2.1.dCorr, p.2.2.1.preMsg⟩ : WordFSQuery))
        EIn encWordFSQuery :=
      encWordFSQuery_mk_polyTime hst (encWordVOLEITHProof_iv_polyTime hprf)
        (encWordVOLEITHProof_coms_polyTime hprf) (encWordVOLEITHProof_dCorr_polyTime hprf)
        (encWordVOLEITHProof_preMsg_polyTime hprf)
    exact hn.prod (hq.prod htr2)
  have hstep1 :
      IsPPTOn EIn (encPair encBits encWordFSTrace)
        (fun p => memoizeFSWord d comLen rowLen chalLen normStmt p.1.1
          ⟨p.2.1, p.2.2.1.iv, p.2.2.1.coms, p.2.2.1.dCorr, p.2.2.1.preMsg⟩ p.2.2.2.2) :=
    hfs.preprocess hfsPrep
  have hcolPrep :
      ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) =>
          (x.1.1.1, x.1.2.2.1.iv, x.1.2.2.1.openKeys, x.1.2.2.1.coms,
            chalToIdx x.1.1.1 x.2.1, x.1.2.2.2.1))
        EMid
        (encPair encUnary (encPair encBits (encPair (encList encBits) (encPair (encList encBits)
          (encPair (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d)))))) := by
    have hp : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1) EMid EIn :=
      ComputableInPolyTime.fst _ _
    have hn : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.1.1) EMid encUnary := by fun_prop
    have hdelta : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.2.1) EMid encBits := by fun_prop
    have hprf : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.2.2.1) EMid encWordVOLEITHProof :=
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp hp
    have hiv : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.2.2.1.iv) EMid encBits :=
      encWordVOLEITHProof_iv_polyTime hprf
    have hopk : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.2.2.1.openKeys) EMid (encList encBits) :=
      encWordVOLEITHProof_openKeys_polyTime hprf
    have hcoms : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.2.2.1.coms) EMid (encList encBits) :=
      encWordVOLEITHProof_coms_polyTime hprf
    have hch : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => chalToIdx x.1.1.1 x.2.1)
        EMid (encFinEnum (Fin (2 ^ d))) :=
      hidx.comp (hn.prod hdelta)
    have htr1 : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace) => x.1.2.2.2.1) EMid (encWordLeafTrace d) := by fun_prop
    exact hn.prod (hiv.prod (hopk.prod (hcoms.prod (hch.prod htr1))))
  have hstep2 :
      IsPPTOn EMid (encPair (encOption (encWordRows d)) (encWordLeafTrace d))
        (fun x => collectOpenRowsWord d sdLen comLen rowLen expand x.1.1.1 x.1.2.2.1.iv
          x.1.2.2.1.openKeys x.1.2.2.1.coms (chalToIdx x.1.1.1 x.2.1) (2 ^ d) le_rfl
          x.1.2.2.2.1) :=
    hcol.preprocess hcolPrep
  have hok :
      ComputableInPolyTime
        (fun y : (((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace)) × (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d) =>
          y.2.1.elim false fun rows =>
            let conv := convertExpandedRowsWord d (rowLen y.1.1.1.1) rows
            let dCorrNorm := normWordBits (rowLen y.1.1.1.1) y.1.1.2.2.1.dCorr
            checkRel y.1.1.1.1 y.1.1.1.2 (normStmt y.1.1.2.1) conv.2 dCorrNorm
              y.1.1.2.2.1.preMsg y.1.2.1)
        EFin encBool := by
    have hv :
        ComputableInPolyTime
          (fun y : (((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d) => y.2.1)
          EFin (encOption (encWordRows d)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hbody :
        ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) =>
            checkRel z.1.1.1.1.1 z.1.1.1.1.2 (normStmt z.1.1.1.2.1)
              (convertExpandedRowsWord d (rowLen z.1.1.1.1.1) z.2).2
              (normWordBits (rowLen z.1.1.1.1.1) z.1.1.1.2.2.1.dCorr)
              z.1.1.1.2.2.1.preMsg z.1.1.2.1)
          (encPair EFin (encWordRows d)) encBool := by
      let EZ := encPair EFin (encWordRows d)
      have hn : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => z.1.1.1.1.1)
          EZ encUnary := by fun_prop
      have hck : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => z.1.1.1.1)
          EZ encParamInput := by fun_prop
      have hst : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => normStmt z.1.1.1.2.1)
          EZ encBits :=
        hstmt.comp (by fun_prop : ComputableInPolyTime _ EZ encBits)
      have hcols : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) =>
            (convertExpandedRowsWord d (rowLen z.1.1.1.1.1) z.2).2)
          EZ (encWordCols d) :=
        (ComputableInPolyTime.snd _ _).comp
          (computableInPolyTime_convertExpandedRowsWord d (hrow.comp hn)
            (ComputableInPolyTime.snd EFin (encWordRows d)))
      have hprf : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => z.1.1.1.2.2.1)
          EZ encWordVOLEITHProof := by fun_prop
      have hdc : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) =>
            normWordBits (rowLen z.1.1.1.1.1) z.1.1.1.2.2.1.dCorr)
          EZ encBits :=
        computableInPolyTime_normWordBits (hrow.comp hn) (encWordVOLEITHProof_dCorr_polyTime hprf)
      have hpm : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => z.1.1.1.2.2.1.preMsg)
          EZ encBits :=
        encWordVOLEITHProof_preMsg_polyTime hprf
      have hdelta : ComputableInPolyTime
          (fun z : ((((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
              (List Bool × WordFSTrace)) ×
              (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)) ×
              (Fin (2 ^ d) → List Bool) => z.1.1.2.1)
          EZ encBits := by fun_prop
      exact hrel.comp (hck.prod (hst.prod (hcols.prod (hdc.prod (hpm.prod hdelta)))))
    exact ComputableInPolyTime.optionElimWithInput hv (ComputableInPolyTime.const false) hbody
  have htr1 :
      ComputableInPolyTime
        (fun y : (((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace)) × (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d) =>
          y.2.2)
        EFin (encWordLeafTrace d) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have htr2 :
      ComputableInPolyTime
        (fun y : (((ℕ × List Bool) × List Bool × WordVOLEITHProof × WordVOLETraceState d) ×
            (List Bool × WordFSTrace)) × (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d) =>
          y.1.2.2)
        EFin encWordFSTrace :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
      (ComputableInPolyTime.fst _ _)
  exact hstep1.bind_with (hstep2.bind_with (hok.prod (htr1.prod htr2)).isPPTOn)

private theorem voleithVerifyWord_support (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (normStmt : List Bool → List Bool)
    (hnormIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmt : List Bool) (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normStmt n roSt)
    {ok : Bool} {roSt' : WordVOLETraceState d}
    (hmem : (ok, roSt') ∈ (ProbComp.eval (voleithVerifyWord d sdLen comLen rowLen chalLen expand
      chalToIdx normStmt checkRel n ck stmt prf roSt)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normStmt n roSt' ∧
      (encWordVOLETraceState d roSt').length ≤
        (encWordVOLETraceState d roSt).length +
          2 ^ d * (2 * (2 * (2 * (encList encBits prf.openKeys).length + 2 * prf.iv.length +
            4 * 2 ^ d + 12) + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) + 1) * 2 +
          (2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen n) (rowLen n) normStmt
            ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).length + 2 * chalLen n + 2) + 1) *
            2 := by
  dsimp only [voleithVerifyWord] at hmem
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨delta, tr₂'⟩, hfs, ⟨vRows, tr₁'⟩, hcol, hfin⟩
  have hfsSupp := memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
    ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩ roSt.2 hinv.2 hfs
  have hcolSupp := collectOpenRowsWord_support d sdLen comLen rowLen expand n prf.iv
    prf.openKeys prf.coms (chalToIdx n delta) (2 ^ d) le_rfl roSt.1 hinv.1 hcol
  have hstEq : roSt' = (tr₁', tr₂') := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
    exact hfin.2
  subst hstEq
  refine ⟨⟨hcolSupp.1, hfsSupp.1⟩, ?_⟩
  simp only [encWordVOLETraceState, length_encPair]
  have h1 := hcolSupp.2
  have h2 := hfsSupp.2.2
  omega

private theorem computableInPolyTime_extractVOLEBitsFromTrace (d : ℕ)
    {sdLen comLen rowLen : ℕ → ℕ} {expand : ℕ → List Bool → List Bool}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
        extractVOLEBitsFromTrace d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair (encWordLeafTrace d) (encPair encBits (encList encBits))))
      encBits := by
  let E := encPair encUnary (encPair (encWordLeafTrace d) (encPair encBits (encList encBits)))
  let EEntry := encPair E (encWordLeafEntry d)
  have hrow' :
      ComputableInPolyTime
        (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) => rowLen p.1)
        E encUnary :=
    hrow.comp (ComputableInPolyTime.fst _ _)
  have hlist :
      ComputableInPolyTime
        (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
          List.ofFn fun idx : Fin (2 ^ d) =>
            (p.2.1.find? fun e =>
                decide (e.1.iv = p.2.2.1 ∧ e.1.index = idx ∧
                  normWordBits (comLen p.1) e.2.2 =
                    normWordBits (comLen p.1) (p.2.2.2.getD idx.val []))).elim
              (List.replicate (rowLen p.1) false)
              fun e => normWordBits (rowLen p.1) (expand p.1 (normWordBits (sdLen p.1) e.2.1)))
        E (encList encBits) := by
    refine computableInPolyTime_listOfFn_const fun idx => ?_
    have htest :
        ComputableInPolyTime
          (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
              (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
            decide (x.2.1.iv = x.1.2.2.1 ∧ x.2.1.index = idx ∧
              normWordBits (comLen x.1.1) x.2.2.2 =
                normWordBits (comLen x.1.1) (x.1.2.2.2.getD idx.val [])))
          EEntry encBool := by
      have hiv1 :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) => x.2.1.iv)
            EEntry encBits := by fun_prop
      have hiv2 :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) => x.1.2.2.1)
            EEntry encBits := by fun_prop
      have hidxEq :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              decide (x.2.1.index = idx))
            EEntry encBool :=
        (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin (2 ^ d))) (encOut := encBool)
          (fun i => decide (i = idx))).comp (by fun_prop)
      have hcom1 :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              normWordBits (comLen x.1.1) x.2.2.2) EEntry encBits :=
        computableInPolyTime_normWordBits
          (hcom.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (by fun_prop)
      have hcomsIn :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) => x.1.2.2.2)
            EEntry (encList encBits) := by fun_prop
      have hcom2 :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              normWordBits (comLen x.1.1) (x.1.2.2.2.getD idx.val [])) EEntry encBits :=
        computableInPolyTime_normWordBits
          (hcom.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.listGetDWithInput hcomsIn (ComputableInPolyTime.const idx.val) [])
      have hivBeq :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              x.2.1.iv == x.1.2.2.1) EEntry encBool := by
        have hp := computableInPolyTime_beq_of_enc encBits
        exact hp.comp (hiv1.prod hiv2)
      have hcomBeq :
          ComputableInPolyTime
            (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              normWordBits (comLen x.1.1) x.2.2.2 ==
                normWordBits (comLen x.1.1) (x.1.2.2.2.getD idx.val [])) EEntry encBool := by
        have hp := computableInPolyTime_beq_of_enc encBits
        exact hp.comp (hcom1.prod hcom2)
      have hconj :
          (fun x : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
              (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
            decide (x.2.1.iv = x.1.2.2.1 ∧ x.2.1.index = idx ∧
              normWordBits (comLen x.1.1) x.2.2.2 =
                normWordBits (comLen x.1.1) (x.1.2.2.2.getD idx.val []))) =
          fun x => (x.2.1.iv == x.1.2.2.1) && decide (x.2.1.index = idx) &&
            (normWordBits (comLen x.1.1) x.2.2.2 ==
              normWordBits (comLen x.1.1) (x.1.2.2.2.getD idx.val [])) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [beq_iff_eq, and_assoc]
      rw [hconj]
      fun_prop
    have htrIn :
        ComputableInPolyTime
          (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) => p.2.1)
          E (encWordLeafTrace d) := by fun_prop
    have hfind := ComputableInPolyTime.findWithInput
      (test := fun p e =>
        decide (e.1.iv = p.2.2.1 ∧ e.1.index = idx ∧
          normWordBits (comLen p.1) e.2.2 =
            normWordBits (comLen p.1) (p.2.2.2.getD idx.val [])))
      htrIn htest
    have hnone :
        ComputableInPolyTime
          (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
            List.replicate (rowLen p.1) false) E encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (hrow.comp (ComputableInPolyTime.fst _ _))
    have hsome :
        ComputableInPolyTime
          (fun q : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
              (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
            normWordBits (rowLen q.1.1)
              (expand q.1.1 (normWordBits (sdLen q.1.1) q.2.2.1))) EEntry encBits := by
      have hn :
          ComputableInPolyTime
            (fun q : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) => q.1.1)
            EEntry encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hsdIn :
          ComputableInPolyTime
            (fun q : (ℕ × WordLeafTrace d × List Bool × List (List Bool)) ×
                (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) =>
              normWordBits (sdLen q.1.1) q.2.2.1) EEntry encBits :=
        computableInPolyTime_normWordBits (hsd.comp hn) (by fun_prop)
      exact computableInPolyTime_normWordBits (hrow.comp hn) (hexp.comp (hn.prod hsdIn))
    exact ComputableInPolyTime.optionElimWithInput hfind hnone hsome
  have heqExt :
      (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
        extractVOLEBitsFromTrace d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
        BitString.listXor (rowLen p.1) <| List.ofFn fun idx : Fin (2 ^ d) =>
          (p.2.1.find? fun e =>
              decide (e.1.iv = p.2.2.1 ∧ e.1.index = idx ∧
                normWordBits (comLen p.1) e.2.2 =
                  normWordBits (comLen p.1) (p.2.2.2.getD idx.val []))).elim
            (List.replicate (rowLen p.1) false)
            fun e => normWordBits (rowLen p.1) (expand p.1 (normWordBits (sdLen p.1) e.2.1))) := by
    funext p
    rfl
  rw [heqExt]
  exact ComputableInPolyTime.bitsXorWithInput hrow' hlist

attribute [local fun_prop] computableInPolyTime_extractVOLEBitsFromTrace

private theorem computableInPolyTime_extractWitnessBitsFromTrace
    {Wit : Type} {encW : Wit ↪ List Bool}
    (d : ℕ) {sdLen comLen rowLen : ℕ → ℕ} {expand : ℕ → List Bool → List Bool}
    {decWit : ℕ → List Bool → Wit}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encPair encUnary encBits) encW) :
    ComputableInPolyTime
      (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof =>
        extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encWordLeafTrace d) encWordVOLEITHProof)) encW := by
  let E := encPair encUnary (encPair (encWordLeafTrace d) encWordVOLEITHProof)
  have htr :
      ComputableInPolyTime (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof => p.2.1)
        E (encWordLeafTrace d) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hprf :
      ComputableInPolyTime (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof => p.2.2)
        E encWordVOLEITHProof :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hargs :
      ComputableInPolyTime
        (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof =>
          (p.1, p.2.1, p.2.2.iv, p.2.2.coms))
        E (encPair encUnary (encPair (encWordLeafTrace d) (encPair encBits (encList encBits)))) :=
    (ComputableInPolyTime.fst _ _).prod
      (htr.prod ((encWordVOLEITHProof_iv_polyTime hprf).prod
        (encWordVOLEITHProof_coms_polyTime hprf)))
  have hu :
      ComputableInPolyTime
        (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof =>
          extractVOLEBitsFromTrace d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.iv p.2.2.coms)
        E encBits :=
    (computableInPolyTime_extractVOLEBitsFromTrace d hsd hcom hrow hexp).comp hargs
  have hrow' :
      ComputableInPolyTime (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof => rowLen p.1)
        E encUnary :=
    hrow.comp (ComputableInPolyTime.fst _ _)
  have hd :
      ComputableInPolyTime (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof => p.2.2.dCorr)
        E encBits :=
    encWordVOLEITHProof_dCorr_polyTime hprf
  have hxor :
      ComputableInPolyTime
        (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof =>
          BitString.listXor (rowLen p.1)
            [p.2.2.dCorr, extractVOLEBitsFromTrace d sdLen comLen rowLen expand
              p.1 p.2.1 p.2.2.iv p.2.2.coms])
        E encBits :=
    ComputableInPolyTime.bitsXorWithInput hrow'
      ((ComputableInPolyTime.cons encBits).comp
        (hd.prod ((ComputableInPolyTime.cons encBits).comp
          (hu.prod (ComputableInPolyTime.const [])))))
  exact hdec.comp ((ComputableInPolyTime.fst _ _).prod hxor)

attribute [local fun_prop] computableInPolyTime_extractWitnessBitsFromTrace

/-!
## 2b. Distributional Correspondence to `VOLE.ROExtractor`
-/

private theorem eval_map_ofList_sampleList (k : ℕ) :
    PMF.map (BitString.ofList k) (BitString.sampleList k).eval =
      (ProbComp.uniform (BitString k)).eval := by
  rw [BitString.eval_sampleList, ProbComp.eval_uniform]
  change PMF.map (BitString.ofList k)
      (PMF.map List.ofFn (Probability.PMF.uniformOfFintype (BitString k))) =
    Probability.PMF.uniformOfFintype (BitString k)
  rw [PMF.map_comp]
  have hid : BitString.ofList k ∘ List.ofFn = id := by
    funext b
    exact BitString.ofList_ofFn b
  rw [hid, PMF.map_id]

private def leafOutputEquiv (sdLen comLen : ℕ) :
    BitString sdLen × BitString comLen ≃ Protocols.VOLE.LeafOutput sdLen comLen where
  toFun p := ⟨p.1, p.2⟩
  invFun o := (o.seedOut, o.com)
  left_inv p := by cases p; rfl
  right_inv o := by cases o; rfl


private theorem eval_uniform_leafOutput (sdLen comLen : ℕ) :
    (ProbComp.uniform (Protocols.VOLE.LeafOutput sdLen comLen)).eval =
      (BitString.sampleList sdLen).eval.bind fun sd =>
        (BitString.sampleList comLen).eval.map fun com =>
          ⟨BitString.ofList sdLen sd, BitString.ofList comLen com⟩ := by
  rw [ProbComp.eval_uniform,
    ← Probability.PMF.uniformOfFintype_map_equiv (leafOutputEquiv sdLen comLen)]
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [← ProbComp.eval_uniform]
  rw [← eval_map_ofList_sampleList sdLen, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun sd _ => ?_
  dsimp only [Function.comp_def]
  rw [PMF.map_comp, ← eval_map_ofList_sampleList comLen, PMF.map_comp]
  rfl

end

public section

/-- Typed representation of a single word-level leaf trace entry. -/
private def repWordLeafEntry (d sdLen comLen : ℕ) :
    Protocols.VOLE.LeafQuery d (List Bool) (List Bool) × List Bool × List Bool →
      Protocols.VOLE.LeafQuery d (List Bool) (List Bool) × Protocols.VOLE.LeafOutput sdLen comLen
  | (q, sd, com) => (q, ⟨BitString.ofList sdLen sd, BitString.ofList comLen com⟩)

/-- Typed representation of a word-level leaf RO trace. -/
def repWordLeafTrace (d sdLen comLen : ℕ) (tr : WordLeafTrace d) :
    Protocols.VOLE.LeafTrace d sdLen comLen (List Bool) (List Bool) :=
  tr.map (repWordLeafEntry d sdLen comLen)

/-- Typed representation of a single word-level Fiat–Shamir trace entry. -/
private def repWordFSEntry {Stmt : Type} (d comLen rowLen chalLen : ℕ)
    (decStmt : List Bool → Stmt) :
    WordFSQuery × List Bool →
      Protocols.VOLE.FSQuery d comLen rowLen Stmt (List Bool) (List Bool) × BitString chalLen
  | (q, delta) =>
      (wordFSQueryToTyped d comLen rowLen decStmt q, BitString.ofList chalLen delta)

/-- Typed representation of a word-level Fiat–Shamir RO trace. -/
def repWordFSTrace {Stmt : Type} (d comLen rowLen chalLen : ℕ)
    (decStmt : List Bool → Stmt) (tr : WordFSTrace) :
    Protocols.VOLE.FSTrace d comLen rowLen Stmt (List Bool) (List Bool) (BitString chalLen) :=
  tr.map (repWordFSEntry d comLen rowLen chalLen decStmt)

/-- Typed representation of the combined word-level VOLE-in-the-head RO trace state. -/
def repWordVOLETraceState {Stmt : Type} (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ) (decStmt : List Bool → Stmt) (n : ℕ) :
    WordVOLETraceState d →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n) Stmt
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
  | (tr₁, tr₂) =>
      (repWordLeafTrace d (sdLen n) (comLen n) tr₁,
        repWordFSTrace d (comLen n) (rowLen n) (chalLen n) decStmt tr₂)

/-- Convert a `WordVOLEITHProof` into a typed `Protocols.VOLE.VOLEITHProof`. -/
def wordProofToTyped (d comLen rowLen : ℕ) (prf : WordVOLEITHProof) :
    Protocols.VOLE.VOLEITHProof d comLen rowLen (List Bool) (List Bool) (List Bool) where
  iv := prf.iv
  coms := listToFinBits (2 ^ d) comLen prf.coms
  dCorr := BitString.ofList rowLen prf.dCorr
  preMsg := prf.preMsg
  openKeys := fun i => prf.openKeys.getD i.val []

end

@[expose] public section

/-- Typed `BitString` view of a word-level PRG seed-expansion function `expand n`. -/
def wordExpandBit (sdLen rowLen : ℕ → ℕ) (expand : ℕ → List Bool → List Bool) (n : ℕ)
    (sd : BitString (sdLen n)) : BitString (rowLen n) :=
  BitString.ofList (rowLen n) (expand n (encBitString (sdLen n) sd))

/-- Typed `BitString` view of a word-level witness decoder `decWit n`. -/
def wordDecWitBit {Wit : Type} (rowLen : ℕ → ℕ) (decWit : ℕ → List Bool → Wit) (n : ℕ)
    (u : BitString (rowLen n)) : Wit :=
  decWit n (encBitString (rowLen n) u)

/-- Typed `BitString` view of a word-level challenge-to-index map `chalToIdx n`. -/
def wordChalToIdxBit (d : ℕ) (chalLen : ℕ → ℕ) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (n : ℕ) (delta : BitString (chalLen n)) : Fin (2 ^ d) :=
  chalToIdx n (encBitString (chalLen n) delta)

/-- Typed `BitString` view of a word-level VOLE-in-the-head algebraic check relation. -/
def wordVOLECheckRelBit {Stmt : Type} (d : ℕ) (rowLen chalLen : ℕ → ℕ)
    (encStmt : Stmt → List Bool)
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool) (stmt : Stmt)
    (qCols : Fin d → BitString (rowLen n)) (dCorr : BitString (rowLen n))
    (preMsg : List Bool) (delta : BitString (chalLen n)) : Bool :=
  checkRel n ck (encStmt stmt) (fun j => encBitString (rowLen n) (qCols j))
    (encBitString (rowLen n) dCorr) preMsg (encBitString (chalLen n) delta)

private theorem repWordLeafTrace_lookup (d sdLen comLen : ℕ)
    (tr₁ : WordLeafTrace d) (q : Protocols.VOLE.LeafQuery d (List Bool) (List Bool)) :
    List.lookup q (repWordLeafTrace d sdLen comLen tr₁) =
      (List.lookup q tr₁).map
        fun p => ⟨BitString.ofList sdLen p.1, BitString.ofList comLen p.2⟩ := by
  induction tr₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', sd, com⟩
    simp only [repWordLeafTrace, List.map_cons, repWordLeafEntry, List.lookup]
    cases q == q'
    · exact ih
    · rfl

private theorem repWordFSTrace_lookup {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d comLen rowLen chalLen : ℕ)
    [BEq (Protocols.VOLE.FSQuery d comLen rowLen Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d comLen rowLen Stmt (List Bool) (List Bool))]
    (tr₂ : WordFSTrace)
    (hcanon : ∀ q delta, (q, delta) ∈ tr₂ →
      q = canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q)
    (q : WordFSQuery) :
    List.lookup (wordFSQueryToTyped d comLen rowLen D.decode q)
        (repWordFSTrace d comLen rowLen chalLen D.decode tr₂) =
      (List.lookup (canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q) tr₂).map
        (BitString.ofList chalLen) := by
  induction tr₂ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', delta⟩
    have hq' := hcanon q' delta (by simp)
    have htl : ∀ q0 d0, (q0, d0) ∈ tl →
        q0 = canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q0 :=
      fun q0 d0 hm => hcanon q0 d0 (by simp [hm])
    simp only [repWordFSTrace, List.map_cons, repWordFSEntry, List.lookup]
    have hiff :
        (wordFSQueryToTyped d comLen rowLen D.decode q ==
            wordFSQueryToTyped d comLen rowLen D.decode q') =
          (canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q == q') := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      conv_rhs => rw [hq']
      exact (canonicalizeFSQuery_eq_iff d comLen rowLen D q q').symm
    rw [hiff]
    cases canonicalizeFSQuery d comLen rowLen (fun w => encStmt (D.decode w)) q == q'
    · exact ih htl
    · rfl

private theorem eval_memoizeLeafWord_eq (d : ℕ) (sdLen comLen : ℕ → ℕ) (n : ℕ)
    (q : Protocols.VOLE.LeafQuery d (List Bool) (List Bool)) (tr₁ : WordLeafTrace d) :
    PMF.map
        (fun x : (List Bool × List Bool) × WordLeafTrace d =>
          (⟨BitString.ofList (sdLen n) x.1.1, BitString.ofList (comLen n) x.1.2⟩,
            repWordLeafTrace d (sdLen n) (comLen n) x.2))
        (memoizeLeafWord d sdLen comLen n q tr₁).eval =
      (Cslib.memoize (fun _ => ProbComp.uniform (Protocols.VOLE.LeafOutput (sdLen n) (comLen n))) q
        (repWordLeafTrace d (sdLen n) (comLen n) tr₁)).eval := by
  unfold memoizeLeafWord
  cases hlook : List.lookup q tr₁ with
  | some p =>
    have hlook' : List.lookup q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) =
        some ⟨BitString.ofList (sdLen n) p.1, BitString.ofList (comLen n) p.2⟩ := by
      rw [repWordLeafTrace_lookup, hlook]; rfl
    rw [Cslib.memoize_of_some _ q tr₁ p hlook,
      Cslib.memoize_of_some _ q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) _ hlook']
    simp [ProbComp.eval_pure, PMF.pure_map]
  | none =>
    have hlook' : List.lookup q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) = none := by
      rw [repWordLeafTrace_lookup, hlook]; rfl
    rw [Cslib.memoize_of_none _ q tr₁ hlook,
      Cslib.memoize_of_none _ q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) hlook']
    simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      eval_uniform_leafOutput, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl

private theorem eval_memoizeFSWord_eq {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d : ℕ) (comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (q : WordFSQuery) (tr₂ : WordFSTrace)
    (hcanon : ∀ q0 delta0, (q0, delta0) ∈ tr₂ →
      q0 = canonicalizeFSQuery d (comLen n) (rowLen n) (fun w => encStmt (D.decode w)) q0) :
    PMF.map
        (fun x : List Bool × WordFSTrace =>
          (BitString.ofList (chalLen n) x.1,
            repWordFSTrace d (comLen n) (rowLen n) (chalLen n) D.decode x.2))
        (memoizeFSWord d comLen rowLen chalLen (fun w => encStmt (D.decode w)) n q tr₂).eval =
      (Cslib.memoize (fun _ => ProbComp.uniform (BitString (chalLen n)))
        (wordFSQueryToTyped d (comLen n) (rowLen n) D.decode q)
        (repWordFSTrace d (comLen n) (rowLen n) (chalLen n) D.decode tr₂)).eval := by
  unfold memoizeFSWord
  set normStmt := fun w => encStmt (D.decode w)
  set qc := canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q
  set qt := wordFSQueryToTyped d (comLen n) (rowLen n) D.decode q
  cases hlook : List.lookup qc tr₂ with
  | some delta =>
    have hlook' : List.lookup qt
        (repWordFSTrace d (comLen n) (rowLen n) (chalLen n) D.decode tr₂) =
        some (BitString.ofList (chalLen n) delta) := by
      rw [repWordFSTrace_lookup D d (comLen n) (rowLen n) (chalLen n) tr₂ hcanon q, hlook]; rfl
    rw [Cslib.memoize_of_some _ qc tr₂ delta hlook,
      Cslib.memoize_of_some _ qt _ _ hlook']
    simp [ProbComp.eval_pure, PMF.pure_map]
  | none =>
    have hlook' : List.lookup qt
        (repWordFSTrace d (comLen n) (rowLen n) (chalLen n) D.decode tr₂) = none := by
      rw [repWordFSTrace_lookup D d (comLen n) (rowLen n) (chalLen n) tr₂ hcanon q, hlook]; rfl
    rw [Cslib.memoize_of_none _ qc tr₂ hlook,
      Cslib.memoize_of_none _ qt _ hlook']
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      ← eval_map_ofList_sampleList (chalLen n), PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun delta _ => ?_
    have hqeq :
        wordFSQueryToTyped d (comLen n) (rowLen n) D.decode qc = qt :=
      wordFSQueryToTyped_canonicalize d (comLen n) (rowLen n) D q
    simp only [repWordFSTrace, List.map_cons, repWordFSEntry, hqeq]

private theorem eval_collectOpenRowsWord_eq (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (n : ℕ) (iv : List Bool)
    (openKeys coms : List (List Bool)) (hidden : Fin (2 ^ d)) (k : ℕ) (hk : k ≤ 2 ^ d)
    (tr₁ : WordLeafTrace d)
    (htr : ∀ q sd com, (q, sd, com) ∈ tr₁ → sd.length = sdLen n ∧ com.length = comLen n) :
    PMF.map
        (fun x : Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d =>
          (x.1.map (fun rows i => BitString.ofList (rowLen n) (rows i)),
            repWordLeafTrace d (sdLen n) (comLen n) x.2))
        (collectOpenRowsWord d sdLen comLen rowLen expand n iv openKeys coms hidden k hk tr₁).eval =
      ((OracleComp.interpret
        (fun q =>
          Cslib.memoize
            (fun _ => ProbComp.uniform (Protocols.VOLE.LeafOutput (sdLen n) (comLen n))) q)
        (Protocols.VOLE.collectOpenRows (wordExpandBit sdLen rowLen expand n) iv
          (fun i => openKeys.getD i.val []) (listToFinBits (2 ^ d) (comLen n) coms)
          hidden k hk)).run (repWordLeafTrace d (sdLen n) (comLen n) tr₁)).eval := by
  induction k generalizing tr₁ with
  | zero =>
    change PMF.map _
        ((pure (some fun _ => List.replicate (rowLen n) false, tr₁) :
          ProbComp (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)).eval) =
      ((pure (some fun _ => (0 : BitString (rowLen n)),
        repWordLeafTrace d (sdLen n) (comLen n) tr₁) :
          ProbComp _).eval)
    simp only [ProbComp.eval_pure, PMF.pure_map]
    have hzero : (fun _ : Fin (2 ^ d) =>
        BitString.ofList (rowLen n) (List.replicate (rowLen n) false)) =
        fun _ : Fin (2 ^ d) => (0 : BitString (rowLen n)) := by
      funext _ i
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        i.isLt, ↓reduceIte]
      rfl
    simp [hzero]
  | succ k ih =>
    have hk' : k ≤ 2 ^ d := Nat.le_of_lt hk
    unfold collectOpenRowsWord Protocols.VOLE.collectOpenRows
    simp only [OracleComp.run_interpret_bind, ProbComp.eval_bind, PMF.map_bind]
    rw [← ih hk' tr₁ htr, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨rest, tr₁'⟩ hmem => ?_
    have htr' : ∀ q sd com, (q, sd, com) ∈ tr₁' → sd.length = sdLen n ∧ com.length = comLen n :=
      (collectOpenRowsWord_support d sdLen comLen rowLen expand n iv openKeys coms hidden k hk'
        tr₁ htr hmem).1
    by_cases hv : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · simp [hv, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
    · simp only [hv, ↓reduceIte, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, ProbComp.eval_bind, PMF.map_bind]
      rw [← eval_memoizeLeafWord_eq d sdLen comLen n _ tr₁', PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨out, tr₁''⟩ hmemOut => ?_
      rcases memoizeLeafWord_support d sdLen comLen n _ tr₁' htr' hmemOut with
        ⟨_, hlen1, hlen2, _⟩
      have hchk :
          (out.2 = normWordBits (comLen n) (coms.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [])) ↔
            (BitString.ofList (comLen n) out.2 =
              listToFinBits (2 ^ d) (comLen n) coms (FAEST.xorIndex ⟨k, hk⟩ hidden)) := by
        have hout2 : encBitString (comLen n) (BitString.ofList (comLen n) out.2) = out.2 :=
          BitString.ofFn_ofList hlen2
        rw [normWordBits_eq_encBitString]
        constructor
        · intro heq
          apply encBitString (comLen n) |>.injective
          exact hout2.trans heq
        · intro heq
          exact hout2.symm.trans (congrArg (encBitString (comLen n)) heq)
      by_cases hok :
          out.2 = normWordBits (comLen n) (coms.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [])
      · have hok' : BitString.ofList (comLen n) out.2 =
            listToFinBits (2 ^ d) (comLen n) coms (FAEST.xorIndex ⟨k, hk⟩ hidden) :=
          hchk.mp hok
        simp only [hok']
        simp only [hok, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
        congr 2
        cases rest with
        | none => rfl
        | some rows =>
          simp only [Option.map_some, Option.some.injEq]
          funext i
          by_cases hi : i = ⟨k, hk⟩
          · subst hi
            simp only [Function.update_self, normWordBits_eq_encBitString, wordExpandBit]
            change BitString.ofList (rowLen n) (List.ofFn _) =
              BitString.ofList (rowLen n) (expand n (List.ofFn _))
            rw [BitString.ofList_ofFn, BitString.ofFn_ofList hlen1]
          · simp [Function.update_of_ne hi]
      · have hok' : ¬ (BitString.ofList (comLen n) out.2 =
            listToFinBits (2 ^ d) (comLen n) coms (FAEST.xorIndex ⟨k, hk⟩ hidden)) :=
          fun hc => hok (hchk.mpr hc)
        simp only [hok']
        simp only [hok, ↓reduceIte, OracleComp.run_interpret_pure, ProbComp.eval_pure,
          PMF.pure_map, Option.map_none]

private theorem eval_interpret_zoomFst {ι S₁ S₂ α : Type} {spec : OracleSpec ι}
    (oracle : (q : ι) → StateT S₁ ProbComp (spec q))
    (program : OracleComp spec α) (s₁ : S₁) (s₂ : S₂) :
    ((OracleComp.interpret
        (fun q => RandomOracle.zoomStateT Prod.fst (fun st c => (c, st.2)) (oracle q))
        program).run (s₁, s₂)).eval =
      PMF.map (fun x => (x.1, (x.2, s₂)))
        ((OracleComp.interpret oracle program).run s₁).eval := by
  induction program using OracleComp.induction generalizing s₁ with
  | pure a => simp [ProbComp.eval_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      RandomOracle.zoomStateT, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private theorem eval_voleithVerifyWord_eq {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool) (stmtWord : List Bool) (prf : WordVOLEITHProof)
    (roSt : WordVOLETraceState d)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen
      (fun w => encStmt (D.decode w)) n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          (fun w => encStmt (D.decode w)) checkRel n ck stmtWord prf roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen (fun s => encStmt s) checkRel n ck)
        (D.decode stmtWord) (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
        Protocols.VOLE.voleithMemoizeProg).run
        (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt)).eval := by
  rcases roSt with ⟨tr₁, tr₂⟩
  have htr₁ : ∀ q sd com, (q, sd, com) ∈ tr₁ → sd.length = sdLen n ∧ com.length = comLen n :=
    hinv.1
  have hcanon₂ : ∀ q delta, (q, delta) ∈ tr₂ →
      q = canonicalizeFSQuery d (comLen n) (rowLen n) (fun w => encStmt (D.decode w)) q :=
    fun q delta hm => (hinv.2 q delta hm).1
  have hfsQ :
      wordFSQueryToTyped d (comLen n) (rowLen n) D.decode
          { stmt := stmtWord, iv := prf.iv, coms := prf.coms,
            dCorr := prf.dCorr, preMsg := prf.preMsg } =
        Protocols.VOLE.VOLEITHProof.fsQuery (D.decode stmtWord)
          (wordProofToTyped d (comLen n) (rowLen n) prf) := rfl
  unfold voleithVerifyWord Protocols.VOLE.voleithVerifyROM ProbOracleComp.runState
  simp only [OracleComp.run_interpret_bind, OracleComp.interpret_sumHandler_liftRight,
    OracleComp.liftRight_query, OracleComp.run_interpret_query,
    Protocols.VOLE.voleithMemoizeProg,
    RandomOracle.zoomStateT, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, repWordVOLETraceState]
  rw [← hfsQ, ← eval_memoizeFSWord_eq D d comLen rowLen chalLen n _ tr₂ hcanon₂,
    PMF.bind_map]
  simp only [PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun p hmemFS => ?_
  rcases p with ⟨delta, tr₂'⟩
  have hlenDelta : delta.length = chalLen n := by
    have hsup := memoizeFSWord_support d comLen rowLen chalLen
      (fun w => encStmt (D.decode w)) (fun w => congrArg encStmt (D.decode_enc _))
      n _ tr₂ hinv.2 hmemFS
    exact hsup.2.1
  have hdeltaWord :
      encBitString (chalLen n) (BitString.ofList (chalLen n) delta) = delta :=
    BitString.ofFn_ofList hlenDelta
  have hidx : chalToIdx n delta =
      wordChalToIdxBit d chalLen chalToIdx n (BitString.ofList (chalLen n) delta) := by
    simp [wordChalToIdxBit, hdeltaWord]
  rw [OracleComp.interpret_sumHandler_liftLeft, eval_interpret_zoomFst]
  simp only [PMF.bind_map, Function.comp_def, ← hidx]
  dsimp only [wordProofToTyped]
  rw [← eval_collectOpenRowsWord_eq d sdLen comLen rowLen expand n prf.iv prf.openKeys
    prf.coms (chalToIdx n delta) (2 ^ d) le_rfl tr₁ htr₁]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun q _ => ?_
  rcases q with ⟨vRows, tr₁'⟩
  cases vRows with
  | none =>
    simp [Option.elim, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
  | some rows =>
    simp only [Option.elim_some, Option.map_some, OracleComp.run_interpret_pure,
      ProbComp.eval_pure, PMF.pure_map, wordVOLECheckRelBit]
    congr 2
    have hconv := convertExpandedRowsWord_eq d (rowLen n) rows
    have hcols :
        (convertExpandedRowsWord d (rowLen n) rows).2 =
          fun j => encBitString (rowLen n)
            ((FAEST.convertExpandedRows d
              fun i => BitString.ofList (rowLen n) (rows i)).columns j) :=
      funext hconv.2
    rw [hcols, normWordBits_eq_encBitString, hdeltaWord]

private theorem find?_repWordLeafTrace (d sdLen comLen : ℕ) (tr : WordLeafTrace d)
    (iv : List Bool) (idx : Fin (2 ^ d)) (coms : List (List Bool)) :
    List.find?
        (fun e =>
          decide (e.1.iv = iv ∧ e.1.index = idx ∧
            e.2.com = listToFinBits (2 ^ d) comLen coms idx))
        (repWordLeafTrace d sdLen comLen tr) =
      Option.map (repWordLeafEntry d sdLen comLen)
        (List.find?
          (fun x =>
            match x with
            | (q, _, com) =>
              decide (q.iv = iv ∧ q.index = idx ∧
                normWordBits comLen com = normWordBits comLen (coms.getD idx.val [])))
          tr) := by
  rw [repWordLeafTrace, List.find?_map]
  congr 1
  congr 1
  funext ⟨q, sd, com⟩
  simp only [Function.comp_apply, repWordLeafEntry, listToFinBits, normWordBits_eq_encBitString,
    EmbeddingLike.apply_eq_iff_eq]
  rfl

private theorem extractWitnessBitsFromTrace_eq {Wit : Type} (d : ℕ)
    (sdLen comLen rowLen : ℕ → ℕ) (expand : ℕ → List Bool → List Bool)
    (decWit : ℕ → List Bool → Wit) (n : ℕ) (tr : WordLeafTrace d) (prf : WordVOLEITHProof) :
    extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n tr prf =
      Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
        (wordDecWitBit rowLen decWit n) (repWordLeafTrace d (sdLen n) (comLen n) tr)
        (wordProofToTyped d (comLen n) (rowLen n) prf) := by
  unfold extractWitnessBitsFromTrace Protocols.VOLE.extractWitnessFromTrace
  dsimp only [wordDecWitBit]
  congr 1
  rw [BitString.listXor_pair]
  congr 1
  dsimp only [wordProofToTyped]
  congr 1
  unfold Protocols.VOLE.extractVOLEFromTrace
  rw [FAEST.convertExpandedRows_u, FAEST.allRows]
  unfold extractVOLEBitsFromTrace
  rw [BitString.listXor_eq_ofFn_sum, BitString.ofList_ofFn]
  refine Finset.sum_congr rfl fun idx _ => ?_
  unfold Protocols.VOLE.extractRowsFromTrace Protocols.VOLE.extractLeafFromTrace
  rw [find?_repWordLeafTrace]
  dsimp only
  generalize hres :
    List.find?
      (fun x : Protocols.VOLE.LeafQuery d (List Bool) (List Bool) × List Bool × List Bool =>
        match x with
        | (q, _, com) =>
          decide (q.iv = prf.iv ∧ q.index = idx ∧
            normWordBits (comLen n) com = normWordBits (comLen n) (prf.coms.getD idx.val [])))
      tr = res
  cases res with
  | none =>
    ext i
    simp only [Option.map_none, Option.elim_none, BitString.ofList,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, ↓reduceIte]
    rfl
  | some hd =>
    rcases hd with ⟨q, sd, com⟩
    simp only [Option.elim_some, Option.map_some, repWordLeafEntry,
      normWordBits_eq_encBitString, wordExpandBit]
    exact BitString.ofList_ofFn _


private def handlerCaller {Caller Op State : Type} :
    Caller × (Op × List Bool) × State → Caller
  | (c, _, _) => c

private def handlerOp {Caller Op State : Type} :
    Caller × (Op × List Bool) × State → Op
  | (_, (op, _), _) => op

private def handlerArg {Caller Op State : Type} :
    Caller × (Op × List Bool) × State → List Bool
  | (_, (_, arg), _) => arg

private def handlerState {Caller Op State : Type} :
    Caller × (Op × List Bool) × State → State
  | (_, _, st) => st

private theorem computableInPolyTime_handlerCaller {Caller Op State : Type}
    {encC : Caller ↪ List Bool} {encO : Op ↪ List Bool} {encS : State ↪ List Bool} :
    ComputableInPolyTime (handlerCaller (Caller := Caller) (Op := Op) (State := State))
      (Probability.encHandlerCall encC encO encS) encC :=
  (ComputableInPolyTime.fst encC
    (encPair (encPair encO encBits) encS)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_handlerOp {Caller Op State : Type}
    {encC : Caller ↪ List Bool} {encO : Op ↪ List Bool} {encS : State ↪ List Bool} :
    ComputableInPolyTime (handlerOp (Caller := Caller) (Op := Op) (State := State))
      (Probability.encHandlerCall encC encO encS) encO := by
  have hreq := ComputableInPolyTime.fst (encPair encO encBits) encS |>.comp
    (ComputableInPolyTime.snd encC (encPair (encPair encO encBits) encS))
  exact (ComputableInPolyTime.fst encO encBits |>.comp hreq).of_enc_eq fun x => by
    rcases x with ⟨c, ⟨op, arg⟩, st⟩; rfl

private theorem computableInPolyTime_handlerArg {Caller Op State : Type}
    {encC : Caller ↪ List Bool} {encO : Op ↪ List Bool} {encS : State ↪ List Bool} :
    ComputableInPolyTime (handlerArg (Caller := Caller) (Op := Op) (State := State))
      (Probability.encHandlerCall encC encO encS) encBits := by
  have hreq := ComputableInPolyTime.fst (encPair encO encBits) encS |>.comp
    (ComputableInPolyTime.snd encC (encPair (encPair encO encBits) encS))
  exact (ComputableInPolyTime.snd encO encBits |>.comp hreq).of_enc_eq fun x => by
    rcases x with ⟨c, ⟨op, arg⟩, st⟩; rfl

private theorem computableInPolyTime_handlerState {Caller Op State : Type}
    {encC : Caller ↪ List Bool} {encO : Op ↪ List Bool} {encS : State ↪ List Bool} :
    ComputableInPolyTime (handlerState (Caller := Caller) (Op := Op) (State := State))
      (Probability.encHandlerCall encC encO encS) encS :=
  (ComputableInPolyTime.snd (encPair encO encBits) encS |>.comp
    (ComputableInPolyTime.snd encC (encPair (encPair encO encBits) encS))).of_enc_eq fun x => by
    rcases x with ⟨c, ⟨op, arg⟩, st⟩; rfl

/-- Shared word-level handler dispatching `.sign` to a caller-supplied signature branch and
`.leaf` / `.fs` to `memoizeLeafWord` / `memoizeFSWord` on `WordVOLETraceState d`. -/
noncomputable def romVOLEHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool)
    (signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      WordOracleComp Unit (List Bool × WordVOLETraceState d))
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool) (roSt : WordVOLETraceState d) :
    WordOracleComp Unit (List Bool × WordVOLETraceState d) :=
  match req.1 with
  | .sign => signBranch caller req.2 roSt
  | .leaf => do
      let outSt ← ProbOracleComp.sample
        (memoizeLeafWord d sdLen comLen caller.1 ((wordLeafQueryDecoder d).decode req.2) roSt.1)
      pure (encPair encBits encBits outSt.1, (outSt.2, roSt.2))
  | .fs => do
      let outSt ← ProbOracleComp.sample
        (memoizeFSWord d comLen rowLen chalLen normStmt caller.1
          (wordFSQueryDecoder.decode req.2) roSt.2)
      pure (outSt.1, (roSt.1, outSt.2))

private theorem isOraclePPTOn_romVOLEHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    {signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      WordOracleComp Unit (List Bool × WordVOLETraceState d)}
    (hsign :
      IsOraclePPTOn
        (encPair encParamInput (encPair encBits (encWordVOLETraceState d)))
        (encPair encBits (encWordVOLETraceState d))
        fun x => signBranch x.1 x.2.1 x.2.2) :
    IsOraclePPTOn
      (Probability.encHandlerCall encParamInput encROMWordOp (encWordVOLETraceState d))
      (encPair encBits (encWordVOLETraceState d))
      fun x =>
        romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch
          (handlerCaller x) (handlerOp x, handlerArg x) (handlerState x) := by
  let encCall := Probability.encHandlerCall encParamInput encROMWordOp (encWordVOLETraceState d)
  let encOut := encPair encBits (encWordVOLETraceState d)
  have hc : ComputableInPolyTime (handlerCaller (Caller := ℕ × List Bool)
      (Op := ROMWordOp) (State := WordVOLETraceState d)) encCall encParamInput :=
    computableInPolyTime_handlerCaller
  have hop : ComputableInPolyTime (handlerOp (Caller := ℕ × List Bool)
      (Op := ROMWordOp) (State := WordVOLETraceState d)) encCall encROMWordOp :=
    computableInPolyTime_handlerOp
  have harg : ComputableInPolyTime (handlerArg (Caller := ℕ × List Bool)
      (Op := ROMWordOp) (State := WordVOLETraceState d)) encCall encBits :=
    computableInPolyTime_handlerArg
  have hst : ComputableInPolyTime (handlerState (Caller := ℕ × List Bool)
      (Op := ROMWordOp) (State := WordVOLETraceState d)) encCall (encWordVOLETraceState d) :=
    computableInPolyTime_handlerState
  have hn : ComputableInPolyTime (fun x => (handlerCaller x).1) encCall encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hc
  have hst1 : ComputableInPolyTime (fun x => (handlerState x).1) encCall (encWordLeafTrace d) :=
    (ComputableInPolyTime.fst (encWordLeafTrace d) encWordFSTrace).comp hst
  have hst2 : ComputableInPolyTime (fun x => (handlerState x).2) encCall encWordFSTrace :=
    (ComputableInPolyTime.snd (encWordLeafTrace d) encWordFSTrace).comp hst
  refine IsOraclePPTOn.finite_cases (tagEncoding := encROMWordOp) hop
    (branch := fun choice x => match choice with
      | .sign => signBranch (handlerCaller x) (handlerArg x) (handlerState x)
      | .leaf => do
          let outSt ← ProbOracleComp.sample
            (memoizeLeafWord d sdLen comLen (handlerCaller x).1
              ((wordLeafQueryDecoder d).decode (handlerArg x)) (handlerState x).1)
          pure (encPair encBits encBits outSt.1, (outSt.2, (handlerState x).2))
      | .fs => do
          let outSt ← ProbOracleComp.sample
            (memoizeFSWord d comLen rowLen chalLen normStmt (handlerCaller x).1
              (wordFSQueryDecoder.decode (handlerArg x)) (handlerState x).2)
          pure (outSt.1, ((handlerState x).1, outSt.2)))
    ?_ |>.congr fun x _ => by
      rcases x with ⟨c, ⟨op, arg⟩, roSt⟩
      cases op <;> simp [handlerCaller, handlerOp, handlerArg, handlerState, romVOLEHandlerWord]
  intro choice
  cases choice
  · exact hsign.preprocess (hc.prod (harg.prod hst))
  · have hq : ComputableInPolyTime (fun x => (wordLeafQueryDecoder d).decode (handlerArg x))
        encCall (encWordLeafQuery d) :=
      (wordLeafQueryDecoder d).computableInPolyTime.comp harg
    have hmemPPT :
        IsOraclePPTOn (Operation := Unit) encCall
          (encPair (encPair encBits encBits) (encWordLeafTrace d))
          fun x => ProbOracleComp.sample
            (memoizeLeafWord d sdLen comLen (handlerCaller x).1
              ((wordLeafQueryDecoder d).decode (handlerArg x)) (handlerState x).1) :=
      (isPPTOn_memoizeLeafWord d hsdLen hcomLen).isOraclePPTOn.preprocess (hn.prod (hq.prod hst1))
    have hpost :
        ComputableInPolyTime
          (fun p => (encPair encBits encBits p.2.1, (p.2.2, (handlerState p.1).2)))
          (encPair encCall (encPair (encPair encBits encBits) (encWordLeafTrace d))) encOut := by
      have hp1 := ComputableInPolyTime.fst encCall
        (encPair (encPair encBits encBits) (encWordLeafTrace d))
      have hp2 := ComputableInPolyTime.snd encCall
        (encPair (encPair encBits encBits) (encWordLeafTrace d))
      have houtWord : ComputableInPolyTime
          (fun p => encPair encBits encBits p.2.1)
          (encPair encCall (encPair (encPair encBits encBits) (encWordLeafTrace d))) encBits :=
        ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.fst (encPair encBits encBits) (encWordLeafTrace d)).comp hp2)
      have htr1' :=
        (ComputableInPolyTime.snd (encPair encBits encBits) (encWordLeafTrace d)).comp hp2
      exact houtWord.prod (htr1'.prod (hst2.comp hp1))
    exact hmemPPT.bind_with (ComputableInPolyTime.isOraclePPTOn hpost)
  · have hq : ComputableInPolyTime (fun x => wordFSQueryDecoder.decode (handlerArg x))
        encCall encWordFSQuery :=
      wordFSQueryDecoder.computableInPolyTime.comp harg
    have hmemPPT :
        IsOraclePPTOn (Operation := Unit) encCall (encPair encBits encWordFSTrace)
          fun x => ProbOracleComp.sample
            (memoizeFSWord d comLen rowLen chalLen normStmt (handlerCaller x).1
              (wordFSQueryDecoder.decode (handlerArg x)) (handlerState x).2) :=
      (isPPTOn_memoizeFSWord d hcomLen hrowLen hchalLen hnormStmt).isOraclePPTOn.preprocess
        (hn.prod (hq.prod hst2))
    have hpost :
        ComputableInPolyTime
          (fun p => (p.2.1, ((handlerState p.1).1, p.2.2)))
          (encPair encCall (encPair encBits encWordFSTrace)) encOut := by
      have hp1 := ComputableInPolyTime.fst encCall (encPair encBits encWordFSTrace)
      have hp2 := ComputableInPolyTime.snd encCall (encPair encBits encWordFSTrace)
      have hdelta := (ComputableInPolyTime.fst encBits encWordFSTrace).comp hp2
      have htr2' := (ComputableInPolyTime.snd encBits encWordFSTrace).comp hp2
      exact hdelta.prod ((hst1.comp hp1).prod htr2')
    exact hmemPPT.bind_with (ComputableInPolyTime.isOraclePPTOn hpost)

private theorem isOraclePPT_run_romVOLEHandlerWord {β : Type} {encOut : β ↪ List Bool}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    (hcanonIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    {signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      WordOracleComp Unit (List Bool × WordVOLETraceState d)}
    (hsign :
      IsOraclePPTOn
        (encPair encParamInput (encPair encBits (encWordVOLETraceState d)))
        (encPair encBits (encWordVOLETraceState d))
        fun x => signBranch x.1 x.2.1 x.2.2)
    (signGrowth : (ℕ × List Bool) → List Bool → ℕ)
    (hsignGrowthPoly :
      PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
        fun p => signGrowth p.1 p.2)
    (hsignPreserve :
      ∀ caller reqWord roSt,
        WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 roSt →
        ∀ res ∈ OracleComp.support (signBranch caller reqWord roSt),
          WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 res.2 ∧
            (encWordVOLETraceState d res.2).length ≤
              (encWordVOLETraceState d roSt).length + signGrowth caller reqWord)
    {A : ℕ → List Bool → Probability.WordOracleComp ROMWordOp β}
    (hA : Probability.IsOraclePPT encOut A) :
    Probability.IsOraclePPT encOut (fun n inp =>
      Prod.fst <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch (n, inp)))
          (A n inp)).run ([], [])) := by
  have hHandler := isOraclePPTOn_romVOLEHandlerWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen hnormStmt hsign
  have hp1 := ComputableInPolyTime.fst encParamInput encBits
  have hp2 := ComputableInPolyTime.snd encParamInput encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encPair encParamInput encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hp1
  let leafGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    2 * (2 * (2 * (encWordLeafQuery d ((wordLeafQueryDecoder d).decode reqWord)).length +
      2 * (2 * sdLen caller.1 + 2 * comLen caller.1 + 2) + 2) + 1)
  have hleafBound :
      PolyBounded
        (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
        fun p => leafGrowth p.1 p.2 := by
    have hq : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
          encWordLeafQuery d ((wordLeafQueryDecoder d).decode p.2))
        (encPair encParamInput encBits) encBits :=
      ComputableInPolyTime.encoding_comp ((wordLeafQueryDecoder d).computableInPolyTime.comp hp2)
    have hqLen :
        PolyBounded
          (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
          fun p => (encWordLeafQuery d ((wordLeafQueryDecoder d).decode p.2)).length := by
      simpa only [encBits_apply] using hq.polyBounded_length
    have hsdB :
        PolyBounded
          (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
          fun p => sdLen p.1.1 := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
        (hsdLen.comp hn).polyBounded_length
    have hcomB :
        PolyBounded
          (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
          fun p => comLen p.1.1 := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
        (hcomLen.comp hn).polyBounded_length
    exact (PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hqLen).add
          ((PolyBounded.const 2).mul
            ((((PolyBounded.const 2).mul hsdB).add ((PolyBounded.const 2).mul hcomB)).add
              (PolyBounded.const 2))) |>.add (PolyBounded.const 2))).add
        (PolyBounded.const 1))
  let fsGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen caller.1) (rowLen caller.1) normStmt
      (wordFSQueryDecoder.decode reqWord))).length + 2 * chalLen caller.1 + 2) + 1
  have hfsBound :
      PolyBounded
        (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
        fun p => fsGrowth p.1 p.2 := by
    have hqfs : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
          wordFSQueryDecoder.decode p.2)
        (encPair encParamInput encBits) encWordFSQuery :=
      wordFSQueryDecoder.computableInPolyTime.comp hp2
    have hqCanon : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
          canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1) normStmt
            (wordFSQueryDecoder.decode p.2))
        (encPair encParamInput encBits) encWordFSQuery :=
      computableInPolyTime_canonicalizeFSQuery (hcomLen.comp hn) (hrowLen.comp hn) hnormStmt hqfs
    have hqLen :
        PolyBounded
          (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
          fun p => (encWordFSQuery (canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1) normStmt
            (wordFSQueryDecoder.decode p.2))).length := by
      simpa only [Function.comp_def, encBits_apply] using
        (ComputableInPolyTime.encoding_comp hqCanon).polyBounded_length
    have hchalB :
        PolyBounded
          (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
          fun p => chalLen p.1.1 := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
        (hchalLen.comp hn).polyBounded_length
    exact (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hqLen).add ((PolyBounded.const 2).mul hchalB) |>.add
        (PolyBounded.const 2))).add (PolyBounded.const 1))
  let growth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    signGrowth caller reqWord + leafGrowth caller reqWord + fsGrowth caller reqWord
  have hgrowth :
      PolyBounded
        (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
        fun p => growth p.1 p.2 :=
    (hsignGrowthPoly.add hleafBound).add hfsBound
  have hrun :=
    IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth
      (input := encParamInput) (stateEncoding := encWordVOLETraceState d)
      (handler := romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch)
      (growth := growth)
      hA ComputableInPolyTime.id'
      (hHandler.congr fun x _ => by
        rcases x with ⟨c, ⟨op, arg⟩, st⟩
        simp [handlerCaller, handlerOp, handlerArg, handlerState])
      (ComputableInPolyTime.const ([], []))
      (fun caller roSt => WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 roSt)
      (fun _ => by simp [WordTraceLenInv]) hgrowth (fun caller req roSt hInv res hres => by
        rcases req with ⟨op, arg⟩
        cases op
        · obtain ⟨hInv', hlen'⟩ := hsignPreserve caller arg roSt hInv res hres
          exact ⟨hInv', hlen'.trans (by dsimp [growth]; omega)⟩
        · simp only [romVOLEHandlerWord, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
            ProbOracleComp.support_sample, OracleComp.supportWith_pure,
            Set.mem_singleton_iff] at hres
          rcases hres with ⟨outSt, houtSt, hresEq⟩
          subst hresEq
          simp only [WordTraceLenInv] at hInv ⊢
          rcases hInv with ⟨hLeafInv, hFSInv⟩
          obtain ⟨hLeafInv', _, _, hLeafLen⟩ := memoizeLeafWord_support d sdLen comLen caller.1
            ((wordLeafQueryDecoder d).decode arg) roSt.1 hLeafInv houtSt
          refine ⟨⟨hLeafInv', hFSInv⟩, ?_⟩
          have hpOld := length_encPair (enc₁ := encWordLeafTrace d) (enc₂ := encWordFSTrace) roSt
          have hpNew :=
            length_encPair (enc₁ := encWordLeafTrace d) (enc₂ := encWordFSTrace) (outSt.2, roSt.2)
          dsimp only [encWordVOLETraceState] at hpOld hpNew ⊢
          dsimp only [growth, leafGrowth] at *
          omega
        · simp only [romVOLEHandlerWord, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
            ProbOracleComp.support_sample, OracleComp.supportWith_pure,
            Set.mem_singleton_iff] at hres
          rcases hres with ⟨outSt, houtSt, hresEq⟩
          subst hresEq
          simp only [WordTraceLenInv] at hInv ⊢
          rcases hInv with ⟨hLeafInv, hFSInv⟩
          obtain ⟨hFSInv', _, hFSLen⟩ := memoizeFSWord_support d comLen rowLen chalLen normStmt
            hcanonIdem caller.1 (wordFSQueryDecoder.decode arg) roSt.2 hFSInv houtSt
          refine ⟨⟨hLeafInv, hFSInv'⟩, ?_⟩
          have hpOld := length_encPair (enc₁ := encWordLeafTrace d) (enc₂ := encWordFSTrace) roSt
          have hpNew :=
            length_encPair (enc₁ := encWordLeafTrace d) (enc₂ := encWordFSTrace) (roSt.1, outSt.2)
          dsimp only [encWordVOLETraceState] at hpOld hpNew ⊢
          dsimp only [growth, fsGrowth] at *
          omega)
  have hm := hrun.map (ComputableInPolyTime.fst encOut (encWordVOLETraceState d))
  refine ⟨inferInstance, (IsOraclePPTOn.congr hm (program' := fun p =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch (p.1, p.2)))
        (A p.1 p.2)).run ([], [])) (fun a _ _ _ => by rcases a with ⟨n, inp⟩; rfl)).2⟩

private theorem eval_runState_simulate {Query Query' State α : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    (O : (q : Query') → StateT State ProbComp (spec' q))
    (handler : (q : Query) → ProbOracleComp spec' (spec q))
    (program : ProbOracleComp spec α) (s : State) :
    ProbComp.eval (((ProbOracleComp.simulate handler program).runState O).run s) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (((handler q).runState O).run st))
        program s := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  refine congrArg (fun x => ProbOracleComp.runWith x program s) ?_
  funext q st
  rw [← ProbOracleComp.eval_runState]

private theorem verifierRows_update {d L : ℕ} (rows : Fin (2 ^ d) → BitString L)
    (i : Fin (2 ^ d)) (r : BitString L) :
    FAEST.verifierRows (Function.update rows i r) i = FAEST.verifierRows rows i := by
  funext j
  simp only [FAEST.verifierRows]
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne]
    intro hx
    apply h
    have hv := congrArg Fin.val hx
    simp only [FAEST.xorIndex] at hv
    have h2 : j.val = (j.val ^^^ i.val) ^^^ i.val := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hv, Nat.xor_self] at h2
    exact Fin.ext (by simpa using h2)

private theorem u_update {d L : ℕ} (rows : Fin (2 ^ d) → BitString L)
    (i : Fin (2 ^ d)) (r : BitString L) :
    (FAEST.convertExpandedRows d (Function.update rows i r)).u =
      (FAEST.convertExpandedRows d rows).u + (rows i + r) := by
  have hupd : Function.update rows i r = rows + Pi.single i (rows i + r) := by
    funext j
    by_cases h : j = i
    · subst h
      simp [← add_assoc, BitString.add_self]
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [FAEST.convertExpandedRows_u, FAEST.convertExpandedRows_u, FAEST.allRows, FAEST.allRows, hupd]
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']

private theorem bitString_cancel {L : ℕ} (a u c y : BitString L) :
    c + (u + (a + (a + u + c + y))) = y := by
  funext k
  simp only [Pi.add_apply]
  generalize a k = p
  generalize u k = q
  generalize c k = s
  generalize y k = t
  revert p q s t
  decide

/-- Single-repetition soundness barrier for `VOLEITHSoundnessError`: under
`VOLEITHSoundnessError ... ε`, any statement `stmt` admitting a non-witness `y` in the image of
`decWit` is accepted with probability at most `2 ^ d * ε` over the uniform challenge `Chal` for
**every** prover table `(rows, dCorr, preMsg)` (honest provers included); multi-repetition soundness
remains open under #7068. -/
theorem accept_le_of_soundnessError {d rowLen : ℕ} {Stmt PreMsg Chal Wit : Type}
    [Fintype Chal] [Nonempty Chal]
    (decWit : BitString rowLen → Wit) (chalToIdx : Chal → Fin (2 ^ d))
    (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (ε : ℝ≥0) (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : PreMsg) (y : BitString rowLen) (hy : Rel stmt (decWit y) = false) :
    (PMF.uniformOfFintype Chal).toOuterMeasure
      {delta : Chal |
        checkRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx delta))).columns
          dCorr preMsg delta = true} ≤ (2 ^ d : ℝ≥0∞) * (ε : ℝ≥0∞) := by
  let acc : (Fin (2 ^ d) → BitString rowLen) → Set Chal := fun rs =>
    {delta : Chal |
      checkRel stmt (FAEST.convertExpandedRows d (FAEST.verifierRows rs (chalToIdx delta))).columns
        dCorr preMsg delta = true}
  let rows' : Fin (2 ^ d) → Fin (2 ^ d) → BitString rowLen := fun i =>
    Function.update rows i (rows i + (FAEST.convertExpandedRows d rows).u + dCorr + y)
  have hu : ∀ i, dCorr + (FAEST.convertExpandedRows d (rows' i)).u = y := fun i => by
    simp only [rows', u_update]
    exact bitString_cancel _ _ _ _
  have hsub : acc rows ⊆ ⋃ i, acc (rows' i) := by
    intro δ hδ
    refine Set.mem_iUnion.mpr ⟨chalToIdx δ, ?_⟩
    change checkRel stmt
      (FAEST.convertExpandedRows d (FAEST.verifierRows (rows' (chalToIdx δ)) (chalToIdx δ))).columns
      dCorr preMsg δ = true
    simp only [rows', verifierRows_update]
    exact hδ
  calc (PMF.uniformOfFintype Chal).toOuterMeasure (acc rows)
      ≤ (PMF.uniformOfFintype Chal).toOuterMeasure (⋃ i, acc (rows' i)) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ i, (PMF.uniformOfFintype Chal).toOuterMeasure (acc (rows' i)) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin (2 ^ d), (ε : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ => hSound stmt (rows' i) dCorr preMsg (by rw [hu]; exact hy)
    _ = (2 ^ d : ℝ≥0∞) * (ε : ℝ≥0∞) := by simp

/-- Decompose `voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε` into its
commitment-collision/FS-binding polynomial-over-`2^comLen` slack and `(Q_FS + m) * ε`. -/
theorem voleithKSBound_eq_slack_add (d comLen Q_leaf Q_FS m : ℕ) (ε : ℝ≥0) :
    voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε =
      (((Q_leaf + m * (2 ^ d - 1)) *
        ((Q_leaf + m * (2 ^ d - 1)) + 2 ^ d * (Q_FS + m)) : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ comLen +
        ((Q_FS + m : ℕ) : ℝ≥0) * ε := by
  dsimp only [voleithKSBound]
  push_cast
  rfl

/-- Convert an `ENNReal` event-probability bound `p true ≤ rhs + ((a + b : ℝ≥0) : ENNReal)` into
a `Game.succProbability` bound `Game.succProbability p ≤ (rhs.toNNReal + a) + b`. -/
theorem succProbability_le_add_of_ennreal {p : PMF Bool} {rhs : ENNReal} (hrhs : rhs ≠ ⊤)
    {a b : ℝ≥0} (h : p true ≤ rhs + (((a + b : ℝ≥0) : ENNReal))) :
    Game.succProbability p ≤ (rhs.toNNReal + a) + b := by
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨hrhs, ENNReal.coe_ne_top⟩) h
  rw [ENNReal.toNNReal_add hrhs ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at hnn
  simpa only [Game.succProbability, add_assoc] using hnn

end

end Cslib.Crypto.AnonymousToken
