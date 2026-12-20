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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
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
dec_structure encWordFSQuery wordFSQueryDecoder : WordFSQuery where
  stmt : Decoder.bits, iv : Decoder.bits, coms : (Decoder.list Decoder.bits),
  dCorr : Decoder.bits, preMsg : Decoder.bits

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
dec_structure encWordVOLEITHProof wordVOLEITHProofDecoder : WordVOLEITHProof where
  iv : Decoder.bits, coms : (Decoder.list Decoder.bits), dCorr : Decoder.bits,
  preMsg : Decoder.bits, openKeys : (Decoder.list Decoder.bits)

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
    have hfin : ComputableInPolyTime
        (fun w : List Bool => (⟨min w.length (2 ^ d - 1), by
          have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
          omega⟩ : Fin (2 ^ d)))
        encBits (encFinEnum (Fin (2 ^ d))) :=
      (ComputableInPolyTime.unary_min.comp
        (Decoder.unary.computableInPolyTime.prod
          (ComputableInPolyTime.const (2 ^ d - 1)))).of_enc_eq
        fun w => by simp [encFinEnum_fin_apply, Decoder.unary]
    exact hfin.exists_degree

/-- Framed encoding of `LeafQuery d (List Bool) (List Bool)`. -/
dec_structure encWordLeafQuery wordLeafQueryDecoder (d : ℕ) :
    LeafQuery d (List Bool) (List Bool) where
  seed : Decoder.bits, iv : Decoder.bits, index : (finPow2Decoder d)

attribute [fun_prop] encWordLeafQuery_seed_polyTime encWordLeafQuery_iv_polyTime
  encWordLeafQuery_index_polyTime encWordLeafQuery_mk_polyTime

/-- Framed encoding of one entry in `WordLeafTrace d`. -/
abbrev encWordLeafEntry (d : ℕ) :
    (LeafQuery d (List Bool) (List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encWordLeafQuery d) encWordPair

/-- Framed encoding of `WordLeafTrace d`. -/
abbrev encWordLeafTrace (d : ℕ) : WordLeafTrace d ↪ List Bool :=
  encList (encWordLeafEntry d)

/-- Framed encoding of one entry in `WordFSTrace`. -/
abbrev encWordFSEntry : (WordFSQuery × List Bool) ↪ List Bool :=
  encProd encWordFSQuery encBits

/-- Framed encoding of `WordFSTrace`. -/
abbrev encWordFSTrace : WordFSTrace ↪ List Bool :=
  encList encWordFSEntry

/-- Framed encoding of `WordVOLETraceState d`. -/
abbrev encWordVOLETraceState (d : ℕ) : WordVOLETraceState d ↪ List Bool :=
  encProd (encWordLeafTrace d) encWordFSTrace

/-- Encoding of `Fin (2 ^ d) → List Bool` expanded VOLE rows. -/
noncomputable abbrev encWordRows (d : ℕ) : (Fin (2 ^ d) → List Bool) ↪ List Bool :=
  encPi encBits

/-- Encoding of `Fin d → List Bool` verifier VOLE columns. -/
noncomputable abbrev encWordCols (d : ℕ) : (Fin d → List Bool) ↪ List Bool :=
  encPi encBits

/-- Framed encoding of a VOLE check-relation tail `(uVec, preMsg, chal)`. -/
abbrev encVOLECheckTail : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Encoding of `ROMWordOp` via `encFinEnum (Fin 3)`. -/
def encROMWordOp : ROMWordOp ↪ List Bool :=
  romWordOpEquiv.toEmbedding.trans (encFinEnum (Fin 3))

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
  realize_ppt [normWordBits]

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
    cases q₁
    cases q₂
    simp only [canonicalizeFSQuery] at hst hiv hpm hdc hcoms ⊢
    congr

/-- `canonicalizeFSQuery` runs in polynomial time. -/
theorem computableInPolyTime_canonicalizeFSQuery {d : ℕ}
    {α : Type} {encIn : α ↪ List Bool}
    {comLen rowLen : α → ℕ} {normStmt : List Bool → List Bool} {q : α → WordFSQuery}
    (hcomLen : ComputableInPolyTime comLen encIn encUnary)
    (hrowLen : ComputableInPolyTime rowLen encIn encUnary)
    (hstmt : ComputableInPolyTime normStmt encBits encBits)
    (hq : ComputableInPolyTime q encIn encWordFSQuery) :
    ComputableInPolyTime
      (fun a => canonicalizeFSQuery d (comLen a) (rowLen a) normStmt (q a))
      encIn encWordFSQuery := by
  realize_ppt [canonicalizeFSQuery]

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
      encIn (encProd encBits (encWordCols d)) := by
  induction d with
  | zero =>
    unfold convertExpandedRowsWord
    refine (by realize_ppt : ComputableInPolyTime (fun a => normWordBits (width a) (rows a 0))
      encIn encBits).prod (ComputableInPolyTime.pi fun i => Fin.elim0 i)
  | succ d ih =>
    have hpair : ComputableInPolyTime (fun a => pairRowsWord (width a) (rows a))
        encIn (encWordRows d) := by
      realize_ppt [pairRowsWord]
    have htail := ih hpair
    have hodd : ComputableInPolyTime (fun a => oddColumnWord (width a) (rows a))
        encIn encBits := by
      realize_ppt [oddColumnWord]
    exact htail.fst'.prod (ComputableInPolyTime.pi fun j =>
      Fin.cases hodd (fun k => (ComputableInPolyTime.pi_apply encBits k).comp htail.snd') j)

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

attribute [local fun_prop] computableInPolyTime_canonicalizeFSQuery
  computableInPolyTime_convertExpandedRowsWord

/-- Length invariant on `WordVOLETraceState d`: every cached leaf output has widths
`(sdLen n, comLen n)` and every cached FS entry is canonicalized with challenge width
`chalLen n`. -/
def WordTraceLenInv (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool) (n : ℕ) (roSt : WordVOLETraceState d) : Prop :=
  (∀ q sd com, (q, (sd, com)) ∈ roSt.1 → sd.length = sdLen n ∧ com.length = comLen n) ∧
    (∀ q delta, (q, delta) ∈ roSt.2 →
      q = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q ∧ delta.length = chalLen n)

private theorem isPPTOn_memoizeLeafWord (d : ℕ) {sdLen comLen : ℕ → ℕ}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd (encWordLeafQuery d) (encWordLeafTrace d)))
      (encProd encWordPair (encWordLeafTrace d))
      (fun p => memoizeLeafWord d sdLen comLen p.1 p.2.1 p.2.2) := by
  realize_ppt [memoizeLeafWord]

private theorem isPPTOn_memoizeFSWord (d : ℕ) {comLen rowLen chalLen : ℕ → ℕ}
    {normStmt : List Bool → List Bool}
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hstmt : ComputableInPolyTime normStmt encBits encBits) :
    IsPPTOn (encProd encUnary (encProd encWordFSQuery encWordFSTrace))
      (encProd encBits encWordFSTrace)
      (fun p => memoizeFSWord d comLen rowLen chalLen normStmt p.1 p.2.1 p.2.2) := by
  realize_ppt [memoizeFSWord]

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
  rw [memoizeLeafWord, ProbComp.eval_memoize] at hmem
  have hsample (out : List Bool × List Bool) (ho : out ∈ (ProbComp.eval (do
      let sd ← BitString.sampleList (sdLen n)
      let com ← BitString.sampleList (comLen n)
      pure (sd, com))).support) : out.1.length = sdLen n ∧ out.2.length = comLen n := by
    supp_cases ho [BitString.eval_sampleList] with ⟨sd, hsd, com, hcom, rfl⟩
    exact ⟨BitString.length_of_mem_support_uniformList hsd,
      BitString.length_of_mem_support_uniformList hcom⟩
  obtain ⟨hout, htrace⟩ := RandomOracle.memoize_invariant _
    (fun _ (value : List Bool × List Bool) => value.1.length = sdLen n ∧ value.2.length = comLen n)
    q tr₁ (fun e he => hinv e.1 e.2.1 e.2.2 he) hsample (out, tr₁') hmem
  refine ⟨fun k sd com he => htrace (k, sd, com) he, hout.1, hout.2, ?_⟩
  have hsize := memoize_cache_growth_le (encWordLeafQuery d) encWordPair _ q tr₁
    (2 * sdLen n + 1 + comLen n) (fun value hv => by
      obtain ⟨hsd, hcom⟩ := hsample value hv
      simp [encWordPair, hsd, hcom]) (out, tr₁') hmem
  change (encWordLeafTrace d tr₁').length ≤ (encWordLeafTrace d tr₁).length +
    4 * (encWordLeafQuery d q).length + 2 * (2 * sdLen n + 1 + comLen n) + 3 at hsize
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
  rw [memoizeFSWord, ProbComp.eval_memoize] at hmem
  let qCan := canonicalizeFSQuery d (comLen n) (rowLen n) normStmt q
  have hsample (value : List Bool) (hv : value ∈ (ProbComp.eval
      (BitString.sampleList (chalLen n))).support) : value.length = chalLen n := by
    rw [BitString.eval_sampleList] at hv
    exact BitString.length_of_mem_support_uniformList hv
  obtain ⟨hout, htrace⟩ := RandomOracle.memoize_invariant _
    (fun k value => k = canonicalizeFSQuery d (comLen n) (rowLen n) normStmt k ∧
      value.length = chalLen n)
    qCan tr₂ (fun e he => hinv e.1 e.2 he)
    (fun value hv => ⟨(canonicalizeFSQuery_idem d _ _ hnormIdem q).symm, hsample value hv⟩)
    (delta, tr₂') hmem
  refine ⟨fun k v he => htrace (k, v) he, hout.2, ?_⟩
  have hsize := memoize_cache_growth_le encWordFSQuery encBits _ qCan tr₂ (chalLen n)
    (fun value hv => (hsample value hv).le) (delta, tr₂') hmem
  change (encWordFSTrace tr₂').length ≤ (encWordFSTrace tr₂).length +
    4 * (encWordFSQuery qCan).length + 2 * chalLen n + 3 at hsize
  change _ ≤ _ + (2 * (2 * (encWordFSQuery qCan).length + 2 * chalLen n + 2) + 1)
  omega

/-- Private input record `(n, iv, openKeys, coms, hidden, tr₁)` for `isPPTOn_collectOpenRowsWord`,
eliminating depth-6 `.2.2.2.2.2` projection chains across the induction proof. -/
private structure CollectOpenIn (d : ℕ) where
  /-- Security parameter (unary-encoded). -/
  secParam : ℕ
  /-- Commitment initialization vector. -/
  iv : List Bool
  /-- Opened leaf keys. -/
  openKeys : List (List Bool)
  /-- Leaf commitments. -/
  coms : List (List Bool)
  /-- Hidden leaf challenge index. -/
  hidden : Fin (2 ^ d)
  /-- Accumulated leaf-oracle trace. -/
  trace : WordLeafTrace d

/-- Private right-nested encoding of `CollectOpenIn d` (`secParam` unary, `iv`, `openKeys`,
`coms`, `hidden`, `trace`), bit-for-bit identical to the former 6-level `encProd` tuple encoding. -/
private enc_structure encCollectOpenIn (d : ℕ) : CollectOpenIn d where
  secParam : encUnary,
  iv : encBits,
  openKeys : (encList encBits),
  coms : (encList encBits),
  hidden : (encFinEnum (Fin (2 ^ d))),
  trace : (encWordLeafTrace d)

private theorem isPPTOn_collectOpenRowsWord (d : ℕ) {sdLen comLen rowLen : ℕ → ℕ}
    {expand : ℕ → List Bool → List Bool}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits)
    (k : ℕ) (hk : k ≤ 2 ^ d) :
    IsPPTOn (encCollectOpenIn d)
      (encProd (encSilentOption (encWordRows d)) (encWordLeafTrace d))
      (fun p => collectOpenRowsWord d sdLen comLen rowLen expand p.secParam p.iv p.openKeys
        p.coms p.hidden k hk p.trace) := by
  induction k with
  | zero =>
    realize_ppt [collectOpenRowsWord]
  | succ k ih =>
    have _ := ih (Nat.le_of_lt hk)
    by_cases h0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · simp only [collectOpenRowsWord, h0, ↓reduceIte, Prod.mk.eta, bind_pure]
      exact ih (Nat.le_of_lt hk)
    · have _ := isPPTOn_memoizeLeafWord d hsd hcom
      simp only [collectOpenRowsWord, h0, ↓reduceIte]
      realize_ppt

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
    supp_cases hmem [collectOpenRowsWord]
    exact ⟨hinv, by simp⟩
  | k + 1, hk, tr₁, hinv, res, tr₁', hmem => by
    dsimp only [collectOpenRowsWord] at hmem
    supp_cases hmem with ⟨⟨rest, tr₁Mid⟩, hmid, hrem⟩
    have ih := collectOpenRowsWord_support d sdLen comLen rowLen expand n iv openKeys coms hidden
      k (Nat.le_of_lt hk) tr₁ hinv hmid
    by_cases h0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · supp_cases hrem [h0]
      refine ⟨ih.1, ?_⟩
      have := ih.2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [h0, ↓reduceIte] at hrem
      supp_cases hrem with ⟨⟨out, tr₁Next⟩, hleaf, hfin⟩
      have hleafSupp := memoizeLeafWord_support d sdLen comLen n _ tr₁Mid ih.1 hleaf
      have htrEq : tr₁' = tr₁Next := by supp_cases hfin [apply_ite ProbComp.eval] <;> rfl
      subst htrEq
      have hkeyLen : (openKeys.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val []).length ≤
          (encList encBits openKeys).length := by
        by_cases hmemL : (FAEST.xorIndex ⟨k, hk⟩ hidden).val < openKeys.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmemL, Option.getD_some]
          simpa only [encBits_apply] using
            SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
              openKeys _ (List.getElem_mem hmemL)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hmemL)]
      have hqLen :
          (encWordLeafQuery d ⟨openKeys.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [], iv,
            FAEST.xorIndex ⟨k, hk⟩ hidden⟩).length ≤
            2 * (encList encBits openKeys).length + 2 * iv.length + 4 * 2 ^ d + 12 := by
        have hfinLt := length_encFinEnum_lt (FAEST.xorIndex ⟨k, hk⟩ hidden)
        rw [Nat.card_fin] at hfinLt
        enc_len [encWordLeafQuery_apply]
      refine ⟨hleafSupp.1, ?_⟩
      have hstepLe := hleafSupp.2.2.2
      have := ih.2
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- `voleithVerifyWord` is uniform strict PPT in its statement, proof, and RO trace state. -/
theorem isPPTOn_voleithVerifyWord (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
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
      (encProd encUnary encBits) encBits)
    (hidx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encProd encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (hstmt : ComputableInPolyTime normStmt encBits encBits)
    (hrel : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool) =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        (encProd encBits (encProd encBits encBits)))))
      encBool) :
    IsPPTOn
      (encProd encParamInput (encProd encBits (encProd encWordVOLEITHProof
        (encWordVOLETraceState d))))
      (encProd encBool (encWordVOLETraceState d))
      (fun p => voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normStmt
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := isPPTOn_memoizeFSWord d hcom hrow hchal hstmt
  have _ := (isPPTOn_collectOpenRowsWord d hsd hcom hrow hexp (2 ^ d) le_rfl).preprocess
    (by realize_ppt : ComputableInPolyTime
      (fun (n, iv, openKeys, coms, hidden, trace) =>
        CollectOpenIn.mk n iv openKeys coms hidden trace)
      (encProd encUnary (encProd encBits (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d))))))
      (encCollectOpenIn d))
  realize_ppt [voleithVerifyWord]

/-- Support invariant and encoded-trace length bound for `voleithVerifyWord`. -/
theorem voleithVerifyWord_support (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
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
  supp_cases hmem [voleithVerifyWord] with ⟨⟨delta, tr₂'⟩, hfs, ⟨vRows, tr₁'⟩, hcol, _, rfl⟩
  have hfsSupp := memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
    ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩ roSt.2 hinv.2 hfs
  have hcolSupp := collectOpenRowsWord_support d sdLen comLen rowLen expand n prf.iv
    prf.openKeys prf.coms (chalToIdx n delta) (2 ^ d) le_rfl roSt.1 hinv.1 hcol
  refine ⟨⟨hcolSupp.1, hfsSupp.1⟩, ?_⟩
  have h1 := hcolSupp.2
  have h2 := hfsSupp.2.2
  enc_len [encWordVOLETraceState, length_encProd]

/-- Encoded trace-growth upper bound for one `voleithVerifyWord` call at security parameter `n`,
public statement `stmt`, opening proof `prf`, and statement normalizer `normStmt`. -/
def voleithVerifyWordGrowth (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool) (n : ℕ) (stmt : List Bool) (prf : WordVOLEITHProof) :
    ℕ :=
  2 ^ d * (2 * (2 * (2 * (encList encBits prf.openKeys).length + 2 * prf.iv.length +
    4 * 2 ^ d + 12) + 2 * (2 * sdLen n + 2 * comLen n + 2) + 2) + 1) * 2 +
  (2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen n) (rowLen n) normStmt
    ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).length + 2 * chalLen n + 2) + 1) * 2

/-- `voleithVerifyWordGrowth` is polynomially bounded whenever `sdLen`, `comLen`, `rowLen`,
`chalLen`, `normStmt`, `stmt`, and `prf` are computable in polynomial time. -/
theorem polyBounded_voleithVerifyWordGrowth (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    (stmt : (ℕ × List Bool) → List Bool → List Bool)
    (hstmt : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => stmt p.1 p.2)
      (encProd encParamInput encBits) encBits)
    (prf : List Bool → WordVOLEITHProof)
    (hprf : ComputableInPolyTime prf encBits encWordVOLEITHProof) :
    PolyBounded
      (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
      fun ⟨⟨n, pk⟩, w⟩ => voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normStmt
        n (stmt (n, pk) w) (prf w) := by
  change PolyBounded
      (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
      fun p => voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normStmt
        p.1.1 (stmt p.1 p.2) (prf p.2)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => prf p.2)
      (encProd encParamInput encBits) encWordVOLEITHProof :=
    hprf.comp (.snd _ _)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => stmt p.1 p.2)
      (encProd encParamInput encBits) encBits :=
    hstmt
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1) normStmt
          ⟨stmt p.1 p.2, (prf p.2).iv, (prf p.2).coms, (prf p.2).dCorr, (prf p.2).preMsg⟩)
      (encProd encParamInput encBits) encWordFSQuery :=
    computableInPolyTime_canonicalizeFSQuery (d := d)
      (by realize_ppt) (by realize_ppt) hnormStmt (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (prf p.2).iv)
      (encProd encParamInput encBits) encBits := by realize_ppt
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (prf p.2).openKeys)
      (encProd encParamInput encBits) (encList encBits) := by realize_ppt
  growth_poly [voleithVerifyWordGrowth]

/-- Support preservation and `voleithVerifyWordGrowth` bound for `voleithVerifyWord`. -/
theorem voleithVerifyWord_support_growth (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (normStmt : List Bool → List Bool) (hnormIdem : ∀ w, normStmt (normStmt w) = normStmt w)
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
          voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normStmt n stmt prf := by
  simpa only [voleithVerifyWordGrowth, Nat.add_assoc] using
    voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx normStmt hnormIdem
      checkRel n ck stmt prf roSt hinv hmem

private theorem computableInPolyTime_extractVOLEBitsFromTrace (d : ℕ)
    {sdLen comLen rowLen : ℕ → ℕ} {expand : ℕ → List Bool → List Bool}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × WordLeafTrace d × List Bool × List (List Bool) =>
        extractVOLEBitsFromTrace d sdLen comLen rowLen expand p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encWordLeafTrace d) (encProd encBits (encList encBits))))
      encBits := by
  unfold extractVOLEBitsFromTrace
  exact ComputableInPolyTime.bitsXorWithInput (by realize_ppt)
    (ComputableInPolyTime.ofFn fun idx => by realize_ppt)

attribute [local fun_prop] computableInPolyTime_extractVOLEBitsFromTrace

/-- `extractWitnessBitsFromTrace` runs in polynomial time. -/
theorem computableInPolyTime_extractWitnessBitsFromTrace
    {Wit : Type} {encW : Wit ↪ List Bool}
    (d : ℕ) {sdLen comLen rowLen : ℕ → ℕ} {expand : ℕ → List Bool → List Bool}
    {decWit : ℕ → List Bool → Wit}
    (hsd : ComputableInPolyTime sdLen encUnary encUnary)
    (hcom : ComputableInPolyTime comLen encUnary encUnary)
    (hrow : ComputableInPolyTime rowLen encUnary encUnary)
    (hexp : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encProd encUnary encBits) encW) :
    ComputableInPolyTime
      (fun p : ℕ × WordLeafTrace d × WordVOLEITHProof =>
        extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encWordLeafTrace d) encWordVOLEITHProof)) encW := by
  realize_ppt [extractWitnessBitsFromTrace]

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
  trans ((PMF.uniformOfFintype (BitString sdLen)).bind fun sd =>
      (PMF.uniformOfFintype (BitString comLen)).map fun com =>
        (⟨sd, com⟩ : Protocols.VOLE.LeafOutput sdLen comLen))
  · rw [ProbComp.eval_uniform]
    relabel_uniform (leafOutputEquiv sdLen comLen)
  · simp only [← ProbComp.eval_uniform, ← eval_map_ofList_sampleList, PMF.bind_map, PMF.map_comp]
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
@[expose] def repWordVOLETraceState {Stmt : Type} (d : ℕ)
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
          let (out, tr') := x
          (⟨BitString.ofList (sdLen n) out.1, BitString.ofList (comLen n) out.2⟩,
            repWordLeafTrace d (sdLen n) (comLen n) tr'))
        (memoizeLeafWord d sdLen comLen n q tr₁).eval =
      (Cslib.memoize (fun _ => ProbComp.uniform (Protocols.VOLE.LeafOutput (sdLen n) (comLen n))) q
        (repWordLeafTrace d (sdLen n) (comLen n) tr₁)).eval := by
  unfold memoizeLeafWord
  cases hlook : List.lookup q tr₁ with
  | some p =>
    have hlook' : List.lookup q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) =
        some ⟨BitString.ofList (sdLen n) p.1, BitString.ofList (comLen n) p.2⟩ := by
      rw [repWordLeafTrace_lookup, hlook]
      rfl
    rw [Cslib.memoize_of_some _ q tr₁ p hlook,
      Cslib.memoize_of_some _ q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) _ hlook']
    simp [ProbComp.eval_pure, PMF.pure_map]
  | none =>
    have hlook' : List.lookup q (repWordLeafTrace d (sdLen n) (comLen n) tr₁) = none := by
      rw [repWordLeafTrace_lookup, hlook]
      rfl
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
      rw [repWordFSTrace_lookup D d (comLen n) (rowLen n) (chalLen n) tr₂ hcanon q, hlook]
      rfl
    rw [Cslib.memoize_of_some _ qc tr₂ delta hlook,
      Cslib.memoize_of_some _ qt _ _ hlook']
    simp [ProbComp.eval_pure, PMF.pure_map]
  | none =>
    have hlook' : List.lookup qt
        (repWordFSTrace d (comLen n) (rowLen n) (chalLen n) D.decode tr₂) = none := by
      rw [repWordFSTrace_lookup D d (comLen n) (rowLen n) (chalLen n) tr₂ hcanon q, hlook]
      rfl
    rw [Cslib.memoize_of_none _ qc tr₂ hlook,
      Cslib.memoize_of_none _ qt _ hlook']
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      ← eval_map_ofList_sampleList (chalLen n), PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun delta _ => ?_
    have hqeq :
        wordFSQueryToTyped d (comLen n) (rowLen n) D.decode qc = qt :=
      wordFSQueryToTyped_canonicalize d (comLen n) (rowLen n) D q
    simp only [repWordFSTrace, List.map_cons, repWordFSEntry, hqeq]

private theorem bitString_ofList_replicate_false (L : ℕ) :
    BitString.ofList L (List.replicate L false) = 0 := by
  funext i
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_replicate,
    i.isLt, ↓reduceIte]
  rfl

private theorem ofList_eq_listToFinBits_iff {k L : ℕ} {out : List Bool}
    (hout : out.length = L) (coms : List (List Bool)) (idx : Fin k) :
    out = normWordBits L (coms.getD idx.val []) ↔
      BitString.ofList L out = listToFinBits k L coms idx := by
  have hnorm : encBitString L (BitString.ofList L out) = out := BitString.ofFn_ofList hout
  rw [normWordBits_eq_encBitString]
  exact ⟨fun heq => (encBitString L).injective (hnorm.trans heq),
    fun heq => hnorm.symm.trans (congrArg (encBitString L) heq)⟩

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
    change PMF.map _ ((pure (some fun _ => List.replicate (rowLen n) false, tr₁) :
      ProbComp (Option (Fin (2 ^ d) → List Bool) × WordLeafTrace d)).eval) =
      ((pure (some fun _ => (0 : BitString (rowLen n)),
        repWordLeafTrace d (sdLen n) (comLen n) tr₁) : ProbComp _).eval)
    simp only [ProbComp.eval_pure, PMF.pure_map]
    simp [bitString_ofList_replicate_false]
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
      have hchk := ofList_eq_listToFinBits_iff hlen2 coms (FAEST.xorIndex ⟨k, hk⟩ hidden)
      by_cases hok :
          out.2 = normWordBits (comLen n) (coms.getD (FAEST.xorIndex ⟨k, hk⟩ hidden).val [])
      · simp only [hchk.mp hok]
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

/-- Distributional correspondence between `voleithVerifyWord` and typed `voleithVerifyROM`. -/
theorem eval_voleithVerifyWord_eq {Stmt : Type} {encStmt : Stmt ↪ List Bool}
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

/-- Exact agreement between `extractWitnessBitsFromTrace` and typed
`VOLE.extractWitnessFromTrace`. -/
theorem extractWitnessBitsFromTrace_eq {Wit : Type} (d : ℕ)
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
    simp only [Option.map_none, Option.elim_none]
    exact bitString_ofList_replicate_false (rowLen n)
  | some hd =>
    rcases hd with ⟨q, sd, com⟩
    simp only [Option.elim_some, Option.map_some, repWordLeafEntry,
      normWordBits_eq_encBitString, wordExpandBit]
    exact BitString.ofList_ofFn _


/-- Encoding of `WordVOLETraceState d` paired with an extra handler shadow state `σ`. -/
abbrev encWordVOLEWithState (d : ℕ) {σ : Type} (encσ : σ ↪ List Bool) :
    (WordVOLETraceState d × σ) ↪ List Bool :=
  encProd (encWordVOLETraceState d) encσ

/-- Shared word-level handler dispatching `.sign` to a caller-supplied signature branch on
`WordVOLETraceState d × σ` and `.leaf` / `.fs` to `memoizeLeafWord` / `memoizeFSWord` while
preserving the extra shadow state `σ`. -/
noncomputable def romVOLEHandlerWordWith {σ : Type} (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ) (normStmt : List Bool → List Bool)
    (signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d × σ →
      FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × σ)))
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool) (st : WordVOLETraceState d × σ) :
    FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × σ)) :=
  let ((leafTr, fsTr), sh) := st
  match req.1 with
  | .sign => signBranch caller req.2 ((leafTr, fsTr), sh)
  | .leaf => do
      let outSt ← ProbOracleComp.sample
        (memoizeLeafWord d sdLen comLen caller.1 ((wordLeafQueryDecoder d).decode req.2) leafTr)
      pure (encProd encBits encBits outSt.1, ((outSt.2, fsTr), sh))
  | .fs => do
      let outSt ← ProbOracleComp.sample
        (memoizeFSWord d comLen rowLen chalLen normStmt caller.1
          (wordFSQueryDecoder.decode req.2) fsTr)
      pure (outSt.1, ((leafTr, outSt.2), sh))

private theorem isOraclePPTOn_romVOLEHandlerWordWith {σ : Type} {encσ : σ ↪ List Bool}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    {signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d × σ →
      FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × σ))}
    (hsign :
      IsOraclePPTOn
        (encProd encParamInput (encProd encBits (encWordVOLEWithState d encσ)))
        (encProd encBits (encWordVOLEWithState d encσ))
        fun ⟨caller, arg, st⟩ => signBranch caller arg st) :
    IsOraclePPTOn
      (Probability.encHandlerCall encParamInput encROMWordOp (encWordVOLEWithState d encσ))
      (encProd encBits (encWordVOLEWithState d encσ))
      fun ⟨caller, req, st⟩ =>
        romVOLEHandlerWordWith d sdLen comLen rowLen chalLen normStmt signBranch
          caller req st := by
  have _ := isPPTOn_memoizeLeafWord d hsdLen hcomLen
  have _ := isPPTOn_memoizeFSWord d hcomLen hrowLen hchalLen hnormStmt
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encROMWordOp)
    (tag := fun x : (ℕ × List Bool) × (ROMWordOp × List Bool) × (WordVOLETraceState d × σ) =>
      x.2.1.1)
    (by realize_ppt)
    (branch := fun choice x => match choice with
      | .sign => signBranch x.1 x.2.1.2 x.2.2
      | .leaf => do
          let outSt ← ProbOracleComp.sample
            (memoizeLeafWord d sdLen comLen x.1.1 ((wordLeafQueryDecoder d).decode x.2.1.2)
              x.2.2.1.1)
          pure (encProd encBits encBits outSt.1, ((outSt.2, x.2.2.1.2), x.2.2.2))
      | .fs => do
          let outSt ← ProbOracleComp.sample
            (memoizeFSWord d comLen rowLen chalLen normStmt x.1.1
              (wordFSQueryDecoder.decode x.2.1.2) x.2.2.1.2)
          pure (outSt.1, ((x.2.2.1.1, outSt.2), x.2.2.2)))
    fun choice => by cases choice <;> dsimp only <;> realize_ppt).congr fun x _ _ _ => by
      rcases x with ⟨c, ⟨op, arg⟩, st⟩
      cases op <;> rfl

/-- Shared word-level handler dispatching `.sign` to a caller-supplied signature branch and
`.leaf` / `.fs` to `memoizeLeafWord` / `memoizeFSWord` on `WordVOLETraceState d`. -/
noncomputable def romVOLEHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (normStmt : List Bool → List Bool)
    (signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      FunctionOracleComp Unit (List Bool × WordVOLETraceState d))
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool) (roSt : WordVOLETraceState d) :
    FunctionOracleComp Unit (List Bool × WordVOLETraceState d) :=
  match req.1 with
  | .sign => signBranch caller req.2 roSt
  | .leaf => do
      let outSt ← ProbOracleComp.sample
        (memoizeLeafWord d sdLen comLen caller.1 ((wordLeafQueryDecoder d).decode req.2) roSt.1)
      pure (encProd encBits encBits outSt.1, (outSt.2, roSt.2))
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
      FunctionOracleComp Unit (List Bool × WordVOLETraceState d)}
    (hsign :
      IsOraclePPTOn
        (encProd encParamInput (encProd encBits (encWordVOLETraceState d)))
        (encProd encBits (encWordVOLETraceState d))
        fun x => signBranch x.1 x.2.1 x.2.2) :
    IsOraclePPTOn
      (Probability.encHandlerCall encParamInput encROMWordOp (encWordVOLETraceState d))
      (encProd encBits (encWordVOLETraceState d))
      fun x =>
        romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch x.1 x.2.1 x.2.2 := by
  have _ := isPPTOn_memoizeLeafWord d hsdLen hcomLen
  have _ := isPPTOn_memoizeFSWord d hcomLen hrowLen hchalLen hnormStmt
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encROMWordOp)
    (tag := fun x : (ℕ × List Bool) × (ROMWordOp × List Bool) × WordVOLETraceState d => x.2.1.1)
    (by realize_ppt)
    (branch := fun choice x => match choice with
      | .sign => signBranch x.1 x.2.1.2 x.2.2
      | .leaf => do
          let outSt ← ProbOracleComp.sample
            (memoizeLeafWord d sdLen comLen x.1.1 ((wordLeafQueryDecoder d).decode x.2.1.2)
              x.2.2.1)
          pure (encProd encBits encBits outSt.1, (outSt.2, x.2.2.2))
      | .fs => do
          let outSt ← ProbOracleComp.sample
            (memoizeFSWord d comLen rowLen chalLen normStmt x.1.1
              (wordFSQueryDecoder.decode x.2.1.2) x.2.2.2)
          pure (outSt.1, (x.2.2.1, outSt.2)))
    fun choice => by cases choice <;> dsimp only <;> realize_ppt).congr fun x _ _ _ => by
      rcases x with ⟨c, ⟨op, arg⟩, roSt⟩
      cases op <;> rfl

attribute [local fun_prop] computableInPolyTime_canonicalizeFSQuery

/-- Running any oracle-PPT `ROMWordOp` adversary under `romVOLEHandlerWord` preserves
`IsOraclePPT` whenever the signature branch is oracle-PPT and preserves `WordTraceLenInv` with
polynomially bounded trace growth. -/
theorem isOraclePPT_run_romVOLEHandlerWord {β : Type} {encOut : β ↪ List Bool}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    (hcanonIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    {signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      FunctionOracleComp Unit (List Bool × WordVOLETraceState d)}
    (hsign :
      IsOraclePPTOn
        (encProd encParamInput (encProd encBits (encWordVOLETraceState d)))
        (encProd encBits (encWordVOLETraceState d))
        fun x => signBranch x.1 x.2.1 x.2.2)
    (signGrowth : (ℕ × List Bool) → List Bool → ℕ)
    (hsignGrowthPoly :
      PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
        fun p => signGrowth p.1 p.2)
    (hsignPreserve :
      ∀ caller reqWord roSt,
        WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 roSt →
        ∀ res ∈ OracleComp.support (signBranch caller reqWord roSt),
          WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 res.2 ∧
            (encWordVOLETraceState d res.2).length ≤
              (encWordVOLETraceState d roSt).length + signGrowth caller reqWord)
    {A : ℕ → List Bool → Probability.FunctionOracleComp ROMWordOp β}
    (hA : Probability.IsOraclePPT encOut A) :
    Probability.IsOraclePPT encOut (fun n inp =>
      Prod.fst <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch (n, inp)))
          (A n inp)).run ([], [])) := by
  have hHandler := isOraclePPTOn_romVOLEHandlerWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen hnormStmt hsign
  let leafGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    2 * (2 * (2 * (encWordLeafQuery d ((wordLeafQueryDecoder d).decode reqWord)).length +
      2 * (2 * sdLen caller.1 + 2 * comLen caller.1 + 2) + 2) + 1)
  let fsGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen caller.1) (rowLen caller.1) normStmt
      (wordFSQueryDecoder.decode reqWord))).length + 2 * chalLen caller.1 + 2) + 1
  let growth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    signGrowth caller reqWord + leafGrowth caller reqWord + fsGrowth caller reqWord
  have hgrowth :
      PolyBounded
        (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
        fun p => growth p.1 p.2 := by
    have _ : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
          (wordLeafQueryDecoder d).decode p.2)
        (encProd encParamInput encBits) (encWordLeafQuery d) := by realize_ppt
    have _ : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
          canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1) normStmt
            (wordFSQueryDecoder.decode p.2))
        (encProd encParamInput encBits) encWordFSQuery := by realize_ppt
    growth_poly
  have hrun :=
    IsOraclePPT.run_interpret_preprocess_open_of_bounded_growth
      (input := encParamInput) (stateEncoding := encWordVOLETraceState d)
      (handler := romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt signBranch)
      (growth := growth)
      hA ComputableInPolyTime.id' hHandler
      (ComputableInPolyTime.const ([], []))
      (fun caller roSt => WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 roSt)
      (fun _ => by simp [WordTraceLenInv]) hgrowth (fun caller req roSt hInv res hres => by
        rcases req with ⟨op, arg⟩
        cases op
        · obtain ⟨hInv', hlen'⟩ := hsignPreserve caller arg roSt hInv res hres
          exact ⟨hInv', hlen'.trans (by dsimp [growth]; omega)⟩
        · supp_cases hres [romVOLEHandlerWord, OracleComp.support, ProbOracleComp.support_sample]
            with ⟨outSt, houtSt, rfl⟩
          obtain ⟨hLeafInv', _, _, hLeafLen⟩ := memoizeLeafWord_support d sdLen comLen caller.1
            ((wordLeafQueryDecoder d).decode arg) roSt.1 hInv.1 houtSt
          refine ⟨⟨hLeafInv', hInv.2⟩, ?_⟩
          enc_len [encWordVOLETraceState, length_encProd, growth, leafGrowth]
        · supp_cases hres [romVOLEHandlerWord, OracleComp.support, ProbOracleComp.support_sample]
            with ⟨outSt, houtSt, rfl⟩
          obtain ⟨hFSInv', _, hFSLen⟩ := memoizeFSWord_support d comLen rowLen chalLen normStmt
            hcanonIdem caller.1 (wordFSQueryDecoder.decode arg) roSt.2 hInv.2 houtSt
          refine ⟨⟨hInv.1, hFSInv'⟩, ?_⟩
          enc_len [encWordVOLETraceState, length_encProd, growth, fsGrowth])
  realize_ppt

/-- Budget-indexed `IsOraclePPT` preservation for `romVOLEHandlerWordWith`: handles `.leaf` and
`.fs` polynomial state growth and `WordTraceLenInv` preservation once for any extra shadow state
`σ` and query-budgeted `ROMWordOp` adversary `A`. -/
theorem isOraclePPT_run_romVOLEHandlerWordWith_of_budget {β σ : Type}
    {encOut : β ↪ List Bool} {encσ : σ ↪ List Bool}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {normStmt : List Bool → List Bool}
    (hnormStmt : ComputableInPolyTime normStmt encBits encBits)
    (hcanonIdem : ∀ w, normStmt (normStmt w) = normStmt w)
    (initσ : σ)
    {signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d × σ →
      FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × σ))}
    (hsign :
      IsOraclePPTOn
        (encProd encParamInput (encProd encBits (encWordVOLEWithState d encσ)))
        (encProd encBits (encWordVOLEWithState d encσ))
        fun ⟨caller, arg, st⟩ => signBranch caller arg st)
    {A : ℕ → List Bool → Probability.FunctionOracleComp ROMWordOp β}
    (hA : Probability.IsOraclePPT encOut A)
    (budget : (ℕ × List Bool) → ℕ)
    (hbudgetComp : ComputableInPolyTime budget encParamInput encUnary)
    (hAqb : ∀ a, (A a.1 a.2).IsQueryBounded (budget a))
    (hAql : ∀ a, (A a.1 a.2).QueriesSatisfy (fun q => q.2.length ≤ budget a))
    (shInv : (ℕ × List Bool) → ℕ → σ → Prop)
    (hshInit : ∀ a, shInv a 0 initσ)
    (hshMono : ∀ a k s, shInv a k s → shInv a (k + 1) s)
    (signGrowth : (ℕ × List Bool) → ℕ)
    (hsignGrowthPoly : PolyBounded (fun a => (encParamInput a).length) signGrowth)
    (hsignPreserve :
      ∀ a k arg roSt sh, k < budget a → arg.length ≤ budget a →
        WordTraceLenInv d sdLen comLen rowLen chalLen normStmt a.1 roSt → shInv a k sh →
        ∀ out roSt' sh', (out, (roSt', sh')) ∈ OracleComp.support (signBranch a arg (roSt, sh)) →
          (WordTraceLenInv d sdLen comLen rowLen chalLen normStmt a.1 roSt' ∧
            shInv a (k + 1) sh') ∧
          (encWordVOLEWithState d encσ (roSt', sh')).length ≤
            (encWordVOLEWithState d encσ (roSt, sh)).length + signGrowth a) :
    Probability.IsOraclePPT encOut (fun n inp =>
      Prod.fst <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (romVOLEHandlerWordWith d sdLen comLen rowLen chalLen normStmt signBranch (n, inp)))
          (A n inp)).run (([], []), initσ)) := by
  obtain ⟨sdC, sdD, hsdB⟩ := hsdLen.polyBounded_length.exists_le
  obtain ⟨comC, comD, hcomB⟩ := hcomLen.polyBounded_length.exists_le
  obtain ⟨chC, chD, hchB⟩ := hchalLen.polyBounded_length.exists_le
  obtain ⟨lfC, lfD, hlfB⟩ :=
    (wordLeafQueryDecoder d).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨fsqC, fsqD, hfsqB⟩ := wordFSQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  have hcanonFS : ComputableInPolyTime
      (fun p : ℕ × WordFSQuery => canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normStmt p.2)
      (encProd encUnary encWordFSQuery) encWordFSQuery :=
    computableInPolyTime_canonicalizeFSQuery (d := d) (by realize_ppt) (by realize_ppt)
      hnormStmt (by realize_ppt)
  obtain ⟨fsC, fsD, hfsB⟩ := hcanonFS.polyBounded_length.exists_le
  let sdMax (a : ℕ × List Bool) : ℕ := sdC * ((encParamInput a).length + 1) ^ sdD
  let comMax (a : ℕ × List Bool) : ℕ := comC * ((encParamInput a).length + 1) ^ comD
  let chMax (a : ℕ × List Bool) : ℕ := chC * ((encParamInput a).length + 1) ^ chD
  let lfMax (a : ℕ × List Bool) : ℕ := lfC * (budget a + 1) ^ lfD
  let fsqMax (a : ℕ × List Bool) : ℕ := fsqC * (budget a + 1) ^ fsqD
  let fsOutMax (a : ℕ × List Bool) : ℕ :=
    fsC * (2 * (encParamInput a).length + fsqMax a + 2) ^ fsD
  let leafStep (a : ℕ × List Bool) : ℕ :=
    2 * (2 * (2 * lfMax a + 2 * (2 * sdMax a + 2 * comMax a + 2) + 2) + 1)
  let fsStep (a : ℕ × List Bool) : ℕ := 2 * (2 * fsOutMax a + 2 * chMax a + 2) + 1
  let growth (a : ℕ × List Bool) : ℕ := signGrowth a + 2 * (leafStep a + fsStep a)
  have hbudgetPoly : PolyBounded (fun a => (encParamInput a).length) budget := by
    simpa only [encUnary_apply, List.length_replicate] using hbudgetComp.polyBounded_length
  have hHandler := isOraclePPTOn_romVOLEHandlerWordWith (encσ := encσ) d sdLen comLen rowLen
    chalLen hsdLen hcomLen hrowLen hchalLen hnormStmt hsign
  have hrun := hA.on.run_interpret_preprocess_open_of_budget (input := encParamInput)
    (operationEncoding := encROMWordOp) (stateEncoding := encWordVOLEWithState d encσ)
    (handler := romVOLEHandlerWordWith d sdLen comLen rowLen chalLen normStmt signBranch)
    (prepare := id) (initial := fun _ => (([], []), initσ))
    (budget := budget) (growth := growth) ComputableInPolyTime.id' hHandler
    (ComputableInPolyTime.const (([], []), initσ)) hbudgetComp hAqb hAql
    (fun a k st => WordTraceLenInv d sdLen comLen rowLen chalLen normStmt a.1 st.1 ∧ shInv a k st.2)
    (fun a => ⟨by simp [WordTraceLenInv], hshInit a⟩)
    (by
      dsimp only [growth, leafStep, fsStep, fsOutMax, fsqMax, lfMax, chMax, comMax, sdMax]
      growth_poly [hbudgetPoly, hsignGrowthPoly])
    (fun a k ⟨op, arg⟩ ⟨roSt, sh⟩ hk harg ⟨hroInv, hsh⟩ res hres => by
      dsimp only at harg hroInv hsh
      have haLen : a.1 ≤ (encParamInput a).length := by
        dsimp only [encParamInput]
        enc_len [encUnary_apply]
      cases op with
      | sign =>
        obtain ⟨hInv', hlen'⟩ :=
          hsignPreserve a k arg roSt sh hk harg hroInv hsh res.1 res.2.1 res.2.2 hres
        refine ⟨hInv', hlen'.trans ?_⟩
        dsimp only [growth]
        omega
      | leaf =>
        supp_cases hres [romVOLEHandlerWordWith, OracleComp.support, ProbOracleComp.support_sample]
          with ⟨outSt, houtSt, rfl⟩
        obtain ⟨hLeafInv', _, _, hLeafLen⟩ := memoizeLeafWord_support d sdLen comLen a.1
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hroInv.1 houtSt
        have hsdA : sdLen a.1 ≤ sdMax a :=
          (by simpa [encUnary_apply] using hsdB a.1 : sdLen a.1 ≤ _).trans (by
            dsimp only [sdMax]
            gcongr)
        have hcomA : comLen a.1 ≤ comMax a :=
          (by simpa [encUnary_apply] using hcomB a.1 : comLen a.1 ≤ _).trans (by
            dsimp only [comMax]
            gcongr)
        have hlfA : (encWordLeafQuery d ((wordLeafQueryDecoder d).decode arg)).length ≤ lfMax a :=
          (hlfB arg).trans (by
            dsimp only [lfMax]
            gcongr lfC * ?_ ^ lfD
            enc_len [encBits_apply])
        refine ⟨⟨⟨hLeafInv', hroInv.2⟩, hshMono a k sh hsh⟩, ?_⟩
        dsimp only [encWordVOLEWithState, encWordVOLETraceState, growth, leafStep]
        enc_len [length_encProd]
      | fs =>
        supp_cases hres [romVOLEHandlerWordWith, OracleComp.support, ProbOracleComp.support_sample]
          with ⟨outSt, houtSt, rfl⟩
        obtain ⟨hFSInv', _, hFSLen⟩ := memoizeFSWord_support d comLen rowLen chalLen normStmt
          hcanonIdem a.1 (wordFSQueryDecoder.decode arg) roSt.2 hroInv.2 houtSt
        have hchA : chalLen a.1 ≤ chMax a :=
          (by simpa [encUnary_apply] using hchB a.1 : chalLen a.1 ≤ _).trans (by
            dsimp only [chMax]
            gcongr)
        have hfsqA : (encWordFSQuery (wordFSQueryDecoder.decode arg)).length ≤ fsqMax a :=
          (hfsqB arg).trans (by
            dsimp only [fsqMax]
            gcongr fsqC * ?_ ^ fsqD
            enc_len [encBits_apply])
        have hfsA : (encWordFSQuery (canonicalizeFSQuery d (comLen a.1) (rowLen a.1) normStmt
            (wordFSQueryDecoder.decode arg))).length ≤ fsOutMax a :=
          (hfsB (a.1, wordFSQueryDecoder.decode arg)).trans (by
            dsimp only [fsOutMax]
            gcongr fsC * ?_ ^ fsD
            enc_len [encUnary_apply])
        refine ⟨⟨⟨hroInv.1, hFSInv'⟩, hshMono a k sh hsh⟩, ?_⟩
        dsimp only [encWordVOLEWithState, encWordVOLETraceState, growth, fsStep]
        enc_len [length_encProd])
  rw [IsOraclePPT]
  realize_ppt

private theorem romVOLEWord_leaf_step {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (arg : List Bool) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt)
    {β : Type} (f : List Bool →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        Stmt (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) → β) :
    PMF.map (fun outSt =>
        f (encProd encBits encBits outSt.1)
          (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n (outSt.2, roSt.2)))
      (memoizeLeafWord d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1).eval =
    PMF.map (fun outSt :
          Protocols.VOLE.LeafOutput (sdLen n) (comLen n) ×
            Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
              Stmt (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) =>
        f (encProd encBits encBits
            (encBitString (sdLen n) outSt.1.seedOut, encBitString (comLen n) outSt.1.com))
          outSt.2)
      ((Protocols.VOLE.voleithMemoizeProg (Stmt := Stmt) (Chal := BitString (chalLen n))
        (Sum.inl ((wordLeafQueryDecoder d).decode arg))).run
        (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt)).eval := by
  simp only [Protocols.VOLE.voleithMemoizeProg, StateT.run, OracleComp.sumHandler,
    RandomOracle.zoomStateT, repWordVOLETraceState, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
  have hlen := memoizeLeafWord_support d sdLen comLen n
    ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
  simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1,
    BitString.ofFn_ofList hlen.2.2.1]

private theorem romVOLEWord_fs_step {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (arg : List Bool) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt)
    {β : Type} (f : List Bool →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        Stmt (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) → β) :
    PMF.map (fun outSt =>
        f outSt.1
          (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n (roSt.1, outSt.2)))
      (memoizeFSWord d comLen rowLen chalLen (fun w => encStmt (D.decode w)) n
        (wordFSQueryDecoder.decode arg) roSt.2).eval =
    PMF.map (fun outSt => f (encBitString (chalLen n) outSt.1) outSt.2)
      ((Protocols.VOLE.voleithMemoizeProg (Stmt := Stmt) (Chal := BitString (chalLen n))
        (Sum.inr (wordFSQueryToTyped d (comLen n) (rowLen n) D.decode
          (wordFSQueryDecoder.decode arg)))).run
        (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt)).eval := by
  simp only [Protocols.VOLE.voleithMemoizeProg, StateT.run, OracleComp.sumHandler,
    RandomOracle.zoomStateT, repWordVOLETraceState, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [← eval_memoizeFSWord_eq D d comLen rowLen chalLen n
    (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hmem => (hs.2 q0 d0 hmem).1]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
  have hlen := memoizeFSWord_support d comLen rowLen chalLen
    (fun w => encStmt (D.decode w)) (fun w => congrArg encStmt (D.decode_enc _))
    n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
  simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1]

/-- Shared word-to-typed bisimulation over `WordVOLETraceState d × State`: reduces `runWith`
equivalence between any word-level handler `lhsHandler` and typed handler `rhsHandler` to their
`.sign` branches whenever `.leaf` and `.fs` implement `memoizeLeafWord`/`memoizeFSWord` on the
word side and `voleithMemoizeProg` on the typed side. -/
private theorem runWith_romVOLEWord_bisim
    {Stmt State α : Type} {encStmt : Stmt ↪ List Bool} (D : Decoder encStmt)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (lhsHandler :
      ROMWordOp × List Bool → StateT (WordVOLETraceState d × State) PMF (List Bool))
    (rhsHandler :
      ROMWordOp × List Bool →
        StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          Stmt (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × State)
          PMF (List Bool))
    (hSignPres : ∀ arg roSt st,
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt →
      ∀ a roSt' st', (a, (roSt', st')) ∈ (lhsHandler (.sign, arg) (roSt, st)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt')
    (hSignSim : ∀ arg roSt st,
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt →
      PMF.map (Prod.map id
          (Prod.map (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n) id))
        (lhsHandler (.sign, arg) (roSt, st)) =
      rhsHandler (.sign, arg)
        (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt, st))
    (hLeafLhs : ∀ arg roSt st,
      lhsHandler (.leaf, arg) (roSt, st) =
      PMF.map (fun outSt => (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), st)))
        (memoizeLeafWord d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1).eval)
    (hFsLhs : ∀ arg roSt st,
      lhsHandler (.fs, arg) (roSt, st) =
      PMF.map (fun outSt => (outSt.1, ((roSt.1, outSt.2), st)))
        (memoizeFSWord d comLen rowLen chalLen (fun w => encStmt (D.decode w)) n
          (wordFSQueryDecoder.decode arg) roSt.2).eval)
    (hLeafRhs : ∀ arg roSt st,
      rhsHandler (.leaf, arg) (roSt, st) =
      PMF.map (fun outSt =>
        (encProd encBits encBits
          (encBitString (sdLen n) outSt.1.seedOut, encBitString (comLen n) outSt.1.com),
          (outSt.2, st)))
        ((Protocols.VOLE.voleithMemoizeProg (Stmt := Stmt) (Chal := BitString (chalLen n))
          (Sum.inl ((wordLeafQueryDecoder d).decode arg))).run roSt).eval)
    (hFsRhs : ∀ arg roSt st,
      rhsHandler (.fs, arg) (roSt, st) =
      PMF.map (fun outSt => (encBitString (chalLen n) outSt.1, (outSt.2, st)))
        ((Protocols.VOLE.voleithMemoizeProg (Stmt := Stmt) (Chal := BitString (chalLen n))
          (Sum.inr (wordFSQueryToTyped d (comLen n) (rowLen n) D.decode
            (wordFSQueryDecoder.decode arg)))).run roSt).eval)
    (prog : FunctionOracleComp ROMWordOp α) (s0 : State) :
    PMF.map (Prod.map id
        (Prod.map (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n) id))
      (ProbOracleComp.runWith lhsHandler prog (([], []), s0)) =
    ProbOracleComp.runWith rhsHandler prog (([], []), s0) := by
  let represent := fun s : WordVOLETraceState d × State =>
    (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n s.1, s.2)
  let inv := fun s : WordVOLETraceState d × State =>
    WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n s.1
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant lhsHandler rhsHandler represent inv
    (fun ⟨op, arg⟩ ⟨roSt, st⟩ hs a ⟨roSt', st'⟩ ha => by
      cases op with
      | sign => exact hSignPres arg roSt st hs a roSt' st' ha
      | leaf =>
        rw [hLeafLhs] at ha
        supp_cases ha
        exact ⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 ‹_›).1, hs.2⟩
      | fs =>
        rw [hFsLhs] at ha
        supp_cases ha
        exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen
          (fun w => encStmt (D.decode w)) (fun w => congrArg encStmt (D.decode_enc _))
          n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 ‹_›).1⟩)
    (fun ⟨op, arg⟩ ⟨roSt, st⟩ hs => by
      cases op with
      | sign => exact hSignSim arg roSt st hs
      | leaf =>
        rw [hLeafLhs, hLeafRhs]
        simpa only [represent, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
          romVOLEWord_leaf_step D d sdLen comLen rowLen chalLen n arg roSt hs
            (fun y ro' => (y, ro', st))
      | fs =>
        rw [hFsLhs, hFsRhs]
        simpa only [represent, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
          romVOLEWord_fs_step D d sdLen comLen rowLen chalLen n arg roSt hs
            (fun y ro' => (y, ro', st)))
    prog (([], []), s0) (by simp [inv, WordTraceLenInv])
  have hRep0 : represent (([], []), s0) = (([], []), s0) := by
    simp [represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace]
  rwa [hRep0] at hBisim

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
        Finset.sum_le_sum fun i _ => hSound stmt (rows' i) dCorr preMsg (hu i ▸ hy)
    _ = (2 ^ d : ℝ≥0∞) * (ε : ℝ≥0∞) := by simp

/-- Commitment-collision / Fiat–Shamir binding slack term in `voleithKSBound`. -/
noncomputable def voleithComSlack (d : ℕ) (comLen Q_leaf Q_FS m : ℕ → ℕ) (n : ℕ) : ℝ≥0 :=
  (((Q_leaf n + m n * (2 ^ d - 1)) *
    ((Q_leaf n + m n * (2 ^ d - 1)) + 2 ^ d * (Q_FS n + m n)) : ℕ) : ℝ≥0) /
    (2 : ℝ≥0) ^ comLen n

/-- The commitment-collision slack `voleithComSlack` is negligible whenever `m`, `Q_leaf`, and
`Q_FS` are polynomially bounded and `fun n => (2 ^ comLen n)⁻¹` is negligible. -/
theorem negligible_voleithComSlack (d : ℕ) {comLen Q_leaf Q_FS m : ℕ → ℕ}
    (hcomNeg : Negligible fun n => (2 ^ comLen n)⁻¹)
    (hmPoly : PolynomiallyBounded m) (hQleafPoly : PolynomiallyBounded Q_leaf)
    (hQFSPoly : PolynomiallyBounded Q_FS) :
    Negligible (voleithComSlack d comLen Q_leaf Q_FS m) := by
  let numPoly : ℕ → ℕ := fun n =>
    (Q_leaf n + m n * (2 ^ d - 1)) *
      (Q_leaf n + m n * (2 ^ d - 1) + 2 ^ d * (Q_FS n + m n))
  change Negligible fun n => (numPoly n : ℝ≥0) / (2 : ℝ≥0) ^ comLen n
  negligible [numPoly]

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
  ennreal_to_nnreal [Game.succProbability, add_assoc] using h

/-- Extract a polynomial public-key bit-length bound `pk.length ≤ pkBound n` from
`S.keyGen_ppt`. -/
theorem exists_keyGen_pk_length_bound (S : WordSignatureScheme) :
    ∃ pkBound : ℕ → ℕ,
      ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support → pk.length ≤ pkBound n := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  refine ⟨fun n => cpk * (n + 1) ^ dpk, fun n pk sk hmem => ?_⟩
  have hle := hpkRaw n (pk, sk) hmem
  enc_len at hle ⊢

end

public section

/-! ### 3. Shared word-to-typed ROM handler, query-cost transfer, and verify-gated bisimulation -/

/-- Translate a single `ROMWordOp × List Bool` query into a typed
`SignSpec ⊕ₒ Protocols.VOLE.VOLEITHROSpec` query by mapping `.sign` via
`decodeSign`/`encodeSign`, `.leaf` via `wordLeafQueryDecoder`, and `.fs` via
`wordFSQueryDecoder`/`wordFSQueryToTyped`. -/
noncomputable def romWordToTypedHandler {SignQ Stmt : Type} {SignSpec : OracleSpec SignQ}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (decStmt : List Bool → Stmt) (decodeSign : List Bool → SignQ)
    (encodeSign : (q : SignQ) → SignSpec q → List Bool)
    (n : ℕ) (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (SignSpec ⊕ₒ Protocols.VOLE.VOLEITHROSpec d (sdLen n) (comLen n) (rowLen n)
        Stmt (List Bool) (List Bool) (List Bool) (BitString (chalLen n)))
      (List Bool) :=
  match q.1 with
  | .sign =>
    let qTyped := decodeSign q.2
    encodeSign qTyped <$> ProbOracleComp.query (Sum.inl qTyped)
  | .leaf =>
    let ql := (wordLeafQueryDecoder d).decode q.2
    (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
      encProd encBits encBits
        (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
    let qfs := wordFSQueryDecoder.decode q.2
    let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n) decStmt qfs
    encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Channel reduction equation for `romWordToTypedHandler` on `.sign` queries. -/
@[simp, scoped grind =]
theorem romWordToTypedHandler_sign {SignQ Stmt : Type} {SignSpec : OracleSpec SignQ}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (decStmt : List Bool → Stmt) (decodeSign : List Bool → SignQ)
    (encodeSign : (q : SignQ) → SignSpec q → List Bool) (n : ℕ) (arg : List Bool) :
    romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n
        (.sign, arg) =
      encodeSign (decodeSign arg) <$> ProbOracleComp.query (Sum.inl (decodeSign arg)) := by
  rfl

/-- Channel reduction equation for `romWordToTypedHandler` on `.leaf` queries. -/
@[simp, scoped grind =]
theorem romWordToTypedHandler_leaf {SignQ Stmt : Type} {SignSpec : OracleSpec SignQ}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (decStmt : List Bool → Stmt) (decodeSign : List Bool → SignQ)
    (encodeSign : (q : SignQ) → SignSpec q → List Bool) (n : ℕ) (arg : List Bool) :
    romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n
        (.leaf, arg) =
      (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
        encProd encBits encBits
          (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
        ProbOracleComp.query (Sum.inr (Sum.inl ((wordLeafQueryDecoder d).decode arg))) := by
  rfl

/-- Channel reduction equation for `romWordToTypedHandler` on `.fs` queries. -/
@[simp, scoped grind =]
theorem romWordToTypedHandler_fs {SignQ Stmt : Type} {SignSpec : OracleSpec SignQ}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (decStmt : List Bool → Stmt) (decodeSign : List Bool → SignQ)
    (encodeSign : (q : SignQ) → SignSpec q → List Bool) (n : ℕ) (arg : List Bool) :
    romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n
        (.fs, arg) =
      encBitString (chalLen n) <$>
        ProbOracleComp.query (Sum.inr (Sum.inr
          (wordFSQueryToTyped d (comLen n) (rowLen n) decStmt
            (wordFSQueryDecoder.decode arg)))) := by
  rfl

/-- Transfer three-channel word-level query-cost bounds (`signCostIn`, `romWordOpCost .leaf`,
`romWordOpCost .fs`) under `guard` through a guarded `romWordToTypedHandler` simulation into
typed `(signCostOut, voleithLeafCost, voleithFSCost)` bounds. -/
theorem isCostBounded_romWordToTypedBounded
    {SignQ Stmt Out : Type} {SignSpec : OracleSpec SignQ}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (decStmt : List Bool → Stmt) (decodeSign : List Bool → SignQ)
    (encodeSign : (q : SignQ) → SignSpec q → List Bool)
    (n : ℕ) {guard : Prop} [Decidable guard] (fallback : Out)
    (prog : FunctionOracleComp ROMWordOp Out)
    {signCostIn : ROMWordOp × List Bool → ℕ} {signCostOut : SignQ → ℕ}
    (hSignCost : ∀ arg, signCostOut (decodeSign arg) ≤ signCostIn (.sign, arg))
    {m Q_leaf Q_FS : ℕ}
    (hm : guard → OracleComp.IsCostBounded (Sum.elim (fun _ => 0) signCostIn) prog m)
    (hleaf : guard →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) prog Q_leaf)
    (hfs : guard →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (romWordOpCost .fs)) prog Q_FS) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim signCostOut (fun _ => 0)))
        (if guard then
          ProbOracleComp.simulate
            (romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n)
            prog
        else pure fallback) m ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (if guard then
          ProbOracleComp.simulate
            (romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n)
            prog
        else pure fallback) Q_leaf ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (if guard then
          ProbOracleComp.simulate
            (romWordToTypedHandler d sdLen comLen rowLen chalLen decStmt decodeSign encodeSign n)
            prog
        else pure fallback) Q_FS := by
  by_cases h : guard
  · simp only [h, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => ?_) (hm h)
      cases op
      · rw [romWordToTypedHandler_sign, OracleComp.isCostBounded_map_iff]
        exact (ProbOracleComp.isCostBounded_query _ _).mono (by simpa using hSignCost arg)
      · rw [romWordToTypedHandler_leaf, OracleComp.isCostBounded_map_iff]
        exact (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
      · rw [romWordToTypedHandler_fs, OracleComp.isCostBounded_map_iff]
        exact (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => by
        cases op <;> simpa [romWordToTypedHandler, romWordOpCost,
          OracleComp.isCostBounded_map_iff, Protocols.VOLE.voleithLeafCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithLeafCost])) (hleaf h)
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => by
        cases op <;> simpa [romWordToTypedHandler, romWordOpCost,
          OracleComp.isCostBounded_map_iff, Protocols.VOLE.voleithFSCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithFSCost])) (hfs h)
  · simp only [h, ↓reduceIte]
    exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

/-- Specialization of `eval_voleithVerifyWord_eq` to a canonically encoded statement
`encStmt stmt`, discharging `D.decode (encStmt stmt) = stmt`. -/
theorem eval_voleithVerifyWord_enc_eq {Stmt : Type} {encStmt : Stmt ↪ List Bool}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool) (stmt : Stmt) (prf : WordVOLEITHProof)
    (roSt : WordVOLETraceState d)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen
      (fun w => encStmt (D.decode w)) n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          (fun w => encStmt (D.decode w)) checkRel n ck (encStmt stmt) prf roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encStmt checkRel n ck)
        stmt (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
        Protocols.VOLE.voleithMemoizeProg).run
        (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt)).eval := by
  simpa only [D.decode_enc] using
    eval_voleithVerifyWord_eq D d sdLen comLen rowLen chalLen expand chalToIdx checkRel n ck
      (encStmt stmt) prf roSt hinv

/-- Word-level `ProbComp` handler mirroring `Protocols.VOLE.verifyGatedHandlerProg` via
`voleithVerifyWord`, `memoizeLeafWord`, and `memoizeFSWord`: answers `.sign` via `gateWord`
(`none` to `onBypass`, `some (stmt, prf)` to `voleithVerifyWord` then `onAccept`/`onReject`),
`.leaf` via `memoizeLeafWord`, and `.fs` via `memoizeFSWord`. -/
noncomputable def verifyGatedHandlerWord {Req Stmt Log : Type} {encStmt : Stmt ↪ List Bool}
    {Resp : OracleSpec Req} (D : Decoder encStmt)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (decodeSign : List Bool → Req)
    (encodeSign : (q : Req) → Resp q → List Bool)
    (gateWord : List Bool → Log → Option (Stmt × WordVOLEITHProof))
    (onBypass : (req : Req) → Log → ProbComp (Resp req × Log))
    (onReject : (req : Req) → Resp req)
    (onAccept : (req : Req) → Log → ProbComp (Resp req × Log))
    (n : ℕ) (ck : List Bool) (q : ROMWordOp × List Bool) :
    StateT (WordVOLETraceState d × Log) ProbComp (List Bool) :=
  fun (roSt, log) =>
    let normStmt := fun w => encStmt (D.decode w)
    match q.1 with
    | .sign =>
      let qTyped := decodeSign q.2
      match gateWord q.2 log with
      | none => do
        let out ← onBypass qTyped log
        pure (encodeSign qTyped out.1, (roSt, out.2))
      | some (stmt, prf) => do
        let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normStmt checkRel n ck (encStmt stmt) prf roSt
        if vRes.1 = true then do
          let out ← onAccept qTyped log
          pure (encodeSign qTyped out.1, (vRes.2, out.2))
        else
          pure (encodeSign qTyped (onReject qTyped), (vRes.2, log))
    | .leaf => do
      let outSt ← memoizeLeafWord d sdLen comLen n ((wordLeafQueryDecoder d).decode q.2) roSt.1
      pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), log))
    | .fs => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normStmt n
        (wordFSQueryDecoder.decode q.2) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), log))

/-- Exact `PMF` bisimulation equating a `ROMWordOp` program run under `verifyGatedHandlerWord`
with its `romWordToTypedHandler` simulation run under `Protocols.VOLE.verifyGatedHandlerProg`,
whenever `gateWord` agrees with `gate` up to `wordProofToTyped`. -/
theorem eval_runState_verifyGatedHandlerWord_eq
    {Req Stmt Log α : Type} {encStmt : Stmt ↪ List Bool}
    {Resp : OracleSpec Req} (D : Decoder encStmt)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (decodeSign : List Bool → Req)
    (encodeSign : (q : Req) → Resp q → List Bool)
    (n : ℕ) (ck : List Bool)
    (gateWord : List Bool → Log → Option (Stmt × WordVOLEITHProof))
    (gate : Req → Log →
      Option (Stmt × Protocols.VOLE.VOLEITHProof d (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool)))
    (hgate : ∀ arg log,
      (gateWord arg log).map (Prod.map id (wordProofToTyped d (comLen n) (rowLen n))) =
        gate (decodeSign arg) log)
    (onBypass : (req : Req) → Log → ProbComp (Resp req × Log))
    (onReject : (req : Req) → Resp req)
    (onAccept : (req : Req) → Log → ProbComp (Resp req × Log))
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (prog : FunctionOracleComp ROMWordOp α) (log₀ : Log) :
    PMF.map (Prod.map id
        (Prod.map (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n) id))
      ((prog.runState (verifyGatedHandlerWord D d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel decodeSign encodeSign gateWord onBypass onReject onAccept n ck)).run
        (([], []), log₀)).eval =
      (((ProbOracleComp.simulate
          (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n)
          prog).runState
        (Protocols.VOLE.verifyGatedHandlerProg (Resp := Resp)
          (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n) gate
          (wordVOLECheckRelBit d rowLen chalLen encStmt checkRel n ck)
          onBypass onReject onAccept)).run (([], []), log₀)).eval := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  refine runWith_romVOLEWord_bisim D d sdLen comLen rowLen chalLen n
    (fun q st => (verifyGatedHandlerWord D d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      decodeSign encodeSign gateWord onBypass onReject onAccept n ck q st).eval)
    (fun q st => ProbOracleComp.runWith
      (fun qT stT => ProbComp.eval
        ((Protocols.VOLE.verifyGatedHandlerProg (Resp := Resp)
          (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n) gate
          (wordVOLECheckRelBit d rowLen chalLen encStmt checkRel n ck)
          onBypass onReject onAccept qT).run stT))
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q) st)
    (fun arg roSt log hs a roSt' log' ha => ?_)
    (fun arg roSt log hs => ?_)
    (fun _ _ _ => by simp only [verifyGatedHandlerWord, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, Function.comp_def])
    (fun _ _ _ => by simp only [verifyGatedHandlerWord, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, Function.comp_def])
    (fun _ _ _ => by simp only [romWordToTypedHandler_leaf,
      Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
      Function.comp_def, PMF.map])
    (fun _ _ _ => by simp only [romWordToTypedHandler_fs,
      Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
      Function.comp_def, PMF.map])
    prog log₀
  · dsimp only [verifyGatedHandlerWord] at ha
    cases hgw : gateWord arg log with
    | none =>
      rw [hgw] at ha
      supp_cases ha
      exact hs
    | some sp =>
      rw [hgw] at ha
      supp_cases ha [apply_ite ProbComp.eval]
      all_goals
        exact (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          (fun w => encStmt (D.decode w)) (fun w => congrArg encStmt (D.decode_enc _))
          checkRel n ck _ _ roSt hs ‹_›).1
  · simp only [verifyGatedHandlerWord, romWordToTypedHandler_sign,
      Protocols.VOLE.verifyGatedHandlerProg, StateT.run, repWordVOLETraceState,
      runWith_norm, pmf_norm]
    have hg := hgate arg log
    cases hgw : gateWord arg log with
    | none =>
      rw [hgw, Option.map_none] at hg
      rw [← hg]
      simp only [repWordVOLETraceState, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
    | some sp =>
      rw [hgw, Option.map_some] at hg
      rw [← hg]
      dsimp only [Prod.map, id_eq]
      have hv := eval_voleithVerifyWord_enc_eq D d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel n ck sp.1 sp.2 roSt hs
      dsimp only [repWordVOLETraceState, StateT.run] at hv
      rw [ProbComp.eval_bind, ProbComp.eval_bind, ← hv]
      simp only [pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun vRes => ?_)
      split_ifs <;> simp only [pmf_norm, Prod.map, id_eq, repWordVOLETraceState]

/-- Exact `ProbOracleComp.runWith` equivalence between a word-level `romVOLEHandlerWordWith`
extractor with shadow state `σ` and a typed `VOLEITHROSpec` extractor wrapped with
`romWordToTypedHandler` and a reply-decoding adapter `replyAdapter`: handles `.leaf`, `.fs`, and
`((roSt, sh), extSt)` state reassociation once and reduces the proof to `.sign`-branch invariant
preservation and single-step bisimulation. -/
theorem runWith_romVOLEHandlerWordWith_eq_simulate
    {SignQ Stmt ExtQ σ State α : Type} {encStmt : Stmt ↪ List Bool}
    {SignSpec : OracleSpec SignQ} {ExtSpec : OracleSpec ExtQ}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d × σ →
      FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × σ)))
    (decodeSign : List Bool → SignQ) (encodeSign : (q : SignQ) → SignSpec q → List Bool)
    (replyAdapter : (q : ExtQ) → FunctionOracleComp Unit (ExtSpec q))
    (typedHandler :
      (q : SignQ ⊕ (Protocols.VOLE.LeafQuery d (List Bool) (List Bool) ⊕
        Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))) →
      StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n) Stmt
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × σ)
        (ProbOracleComp ExtSpec) ((SignSpec ⊕ₒ Protocols.VOLE.VOLEITHROSpec d (sdLen n)
          (comLen n) (rowLen n) Stmt (List Bool) (List Bool) (List Bool)
          (BitString (chalLen n))) q))
    (hTypedRO : ∀ qRO roSt sh,
      (typedHandler (.inr qRO)).run (roSt, sh) = do
        let res ← ProbOracleComp.sample ((Protocols.VOLE.voleithMemoizeProg qRO).run roSt)
        pure (res.1, (res.2, sh)))
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (inp : List Bool) (sh₀ : σ)
    (hSign : ∀ arg roSt sh st,
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt →
      PMF.map (fun ⟨⟨a, roSt', sh'⟩, st'⟩ => (a,
          repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt', sh', st'))
        (ProbOracleComp.runWith oracle (signBranch (n, inp) arg (roSt, sh)) st) =
      PMF.map (fun ⟨⟨a, roSt', sh'⟩, st'⟩ => (encodeSign (decodeSign arg) a, roSt', sh', st'))
        (ProbOracleComp.runWith (fun q s => ProbOracleComp.runWith oracle (replyAdapter q) s)
          ((typedHandler (.inl (decodeSign arg))).run
            (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt, sh)) st) ∧
      ∀ a roSt' sh' st', ((a, roSt', sh'), st') ∈
        (ProbOracleComp.runWith oracle (signBranch (n, inp) arg (roSt, sh)) st).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt')
    (prog : FunctionOracleComp ROMWordOp α) (extSt : State) :
    ProbOracleComp.runWith oracle
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWordWith d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
            signBranch (n, inp))) prog).run (([], []), sh₀)) extSt =
    ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate replyAdapter
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            typedHandler)
          (ProbOracleComp.simulate
            (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n)
            prog)).run (([], []), sh₀))) extSt := by
  let lhsStep : ROMWordOp × List Bool →
      StateT (WordVOLETraceState d × (σ × State)) PMF (List Bool) :=
    fun q ⟨roSt, sh, st⟩ => PMF.map (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2))
      (ProbOracleComp.runWith oracle
        (romVOLEHandlerWordWith d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
          signBranch (n, inp) q (roSt, sh)) st)
  let rhsStep : ROMWordOp × List Bool →
      StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n) Stmt
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × (σ × State))
        PMF (List Bool) :=
    fun q ⟨roSt, sh, st⟩ => ProbOracleComp.runWith
      (fun qT s => PMF.map (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2))
        (ProbOracleComp.runWith (fun r t => ProbOracleComp.runWith oracle (replyAdapter r) t)
          ((typedHandler qT).run (s.1, s.2.1)) s.2.2))
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q)
      (roSt, sh, st)
  have hBisim := runWith_romVOLEWord_bisim D d sdLen comLen rowLen chalLen n lhsStep rhsStep
    (fun arg ⟨ro₁, ro₂⟩ ⟨sh, st⟩ hs a roSt' ⟨sh', st'⟩ ha => by
      rcases (PMF.mem_support_map_iff ..).mp ha with ⟨⟨⟨a', ro', s''⟩, t'⟩, hm, hEq⟩
      dsimp only [romVOLEHandlerWordWith] at hm hEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hEq
      exact (hSign arg (ro₁, ro₂) sh st hs).2 _ roSt' sh' st' hm)
    (fun arg ⟨ro₁, ro₂⟩ ⟨sh, st⟩ hs => by
      dsimp only [lhsStep, rhsStep]
      simp only [romVOLEHandlerWordWith, romWordToTypedHandler_sign, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
      exact (hSign arg (ro₁, ro₂) sh st hs).1)
    (fun _ _ _ => by simp only [lhsStep, romVOLEHandlerWordWith, runWith_norm, pmf_norm,
      PMF.map, Function.comp_def])
    (fun _ _ _ => by simp only [lhsStep, romVOLEHandlerWordWith, runWith_norm, pmf_norm,
      PMF.map, Function.comp_def])
    (fun _ _ _ => by simp only [rhsStep, romWordToTypedHandler_leaf, hTypedRO, runWith_norm,
      pmf_norm, Function.comp_def, PMF.map])
    (fun _ _ _ => by simp only [rhsStep, romWordToTypedHandler_fs, hTypedRO, runWith_norm,
      pmf_norm, Function.comp_def, PMF.map])
    prog (sh₀, extSt)
  let assoc {A B C : Type} : (A × B) × C → A × (B × C) := fun s => (s.1.1, s.1.2, s.2)
  simp only [runWith_norm]
  have hL := congrArg (PMF.map fun x => (x.1, x.2.2.2)) (ProbOracleComp.runWith_map_state
    (fun q s => PMF.map (fun x => (x.1.1, x.1.2, x.2)) (ProbOracleComp.runWith oracle
      (romVOLEHandlerWordWith d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
        signBranch (n, inp) q s.1) s.2)) lhsStep assoc
    (fun q ⟨⟨roSt, sh⟩, st⟩ => by simp only [lhsStep, assoc, PMF.map_comp, Function.comp_def])
    prog ((([], []), sh₀), extSt))
  have hR := congrArg (PMF.map fun x => (x.1, x.2.2.2)) (ProbOracleComp.runWith_map_state
    (fun q s => ProbOracleComp.runWith (fun qT t => PMF.map (fun x => (x.1.1, x.1.2, x.2))
      (ProbOracleComp.runWith (fun r u => ProbOracleComp.runWith oracle (replyAdapter r) u)
        ((typedHandler qT).run t.1) t.2))
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q) s)
    rhsStep assoc (fun q ⟨⟨roSt, sh⟩, st⟩ => ProbOracleComp.runWith_map_state _ _ assoc
      (fun qT ⟨⟨ro', sh'⟩, st'⟩ => by simp only [assoc, PMF.map_comp, Function.comp_def])
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q)
      ((roSt, sh), st)) prog ((([], []), sh₀), extSt))
  have hMid := congrArg (PMF.map fun x => (x.1, x.2.2.2)) hBisim
  simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] at hL hR hMid ⊢
  exact hL.trans (hMid.trans hR.symm)

/-- Exact `ProbOracleComp.runWith` equivalence between a word-level `romVOLEHandlerWord`
extractor and a typed `VOLEITHROSpec` extractor wrapped with `romWordToTypedHandler` and a
reply-decoding adapter `replyAdapter`: handles the `.leaf` and `.fs` channels once and reduces
the proof to `.sign`-branch invariant preservation and single-step bisimulation. -/
theorem runWith_romVOLEHandlerWord_eq_simulate
    {SignQ Stmt ExtQ State α : Type} {encStmt : Stmt ↪ List Bool}
    {SignSpec : OracleSpec SignQ} {ExtSpec : OracleSpec ExtQ}
    (D : Decoder encStmt) (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    [BEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    [LawfulBEq (Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))]
    (signBranch : (ℕ × List Bool) → List Bool → WordVOLETraceState d →
      FunctionOracleComp Unit (List Bool × WordVOLETraceState d))
    (decodeSign : List Bool → SignQ) (encodeSign : (q : SignQ) → SignSpec q → List Bool)
    (replyAdapter : (q : ExtQ) → FunctionOracleComp Unit (ExtSpec q))
    (typedHandler :
      (q : SignQ ⊕ (Protocols.VOLE.LeafQuery d (List Bool) (List Bool) ⊕
        Protocols.VOLE.FSQuery d (comLen n) (rowLen n) Stmt (List Bool) (List Bool))) →
      StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n) Stmt
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)))
        (ProbOracleComp ExtSpec) ((SignSpec ⊕ₒ Protocols.VOLE.VOLEITHROSpec d (sdLen n)
          (comLen n) (rowLen n) Stmt (List Bool) (List Bool) (List Bool)
          (BitString (chalLen n))) q))
    (hTypedRO : ∀ qRO roSt,
      (typedHandler (.inr qRO)).run roSt = do
        let res ← ProbOracleComp.sample ((Protocols.VOLE.voleithMemoizeProg qRO).run roSt)
        pure (res.1, res.2))
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (inp : List Bool)
    (hSignPres : ∀ arg roSt st,
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt →
      ∀ a roSt' st', ((a, roSt'), st') ∈
        (ProbOracleComp.runWith oracle (signBranch (n, inp) arg roSt) st).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt')
    (hSignSim : ∀ arg roSt st,
      WordTraceLenInv d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w)) n roSt →
      PMF.map (fun ⟨⟨a, roSt'⟩, st'⟩ => (a,
          repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt', st'))
        (ProbOracleComp.runWith oracle (signBranch (n, inp) arg roSt) st) =
      PMF.map (fun ⟨⟨a, roSt'⟩, st'⟩ => (encodeSign (decodeSign arg) a, roSt', st'))
        (ProbOracleComp.runWith (fun q s => ProbOracleComp.runWith oracle (replyAdapter q) s)
          ((typedHandler (.inl (decodeSign arg))).run
            (repWordVOLETraceState d sdLen comLen rowLen chalLen D.decode n roSt)) st))
    (prog : FunctionOracleComp ROMWordOp α) (extSt : State) :
    ProbOracleComp.runWith oracle
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
            signBranch (n, inp))) prog).run ([], [])) extSt =
    ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate replyAdapter
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            typedHandler)
          (ProbOracleComp.simulate
            (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n)
            prog)).run ([], []))) extSt := by
  let sbW : (ℕ × List Bool) → List Bool → WordVOLETraceState d × Unit →
      FunctionOracleComp Unit (List Bool × (WordVOLETraceState d × Unit)) :=
    fun c a st => (fun x => (x.1, (x.2, ()))) <$> signBranch c a st.1
  let thW : (q : _) → StateT (_ × Unit) (ProbOracleComp ExtSpec)
      ((SignSpec ⊕ₒ Protocols.VOLE.VOLEITHROSpec d (sdLen n) (comLen n) (rowLen n) Stmt
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n))) q) :=
    fun q st => (fun x => (x.1, (x.2, ()))) <$> (typedHandler q).run st.1
  let liftSt {A : Type} : A × State → (A × Unit) × State := fun s => ((s.1, ()), s.2)
  have hW := runWith_romVOLEHandlerWordWith_eq_simulate D d sdLen comLen rowLen chalLen n sbW
    decodeSign encodeSign replyAdapter thW
    (fun qRO roSt () => by
      simpa only [thW, StateT.run, map_bind, map_pure] using
        congrArg ((fun x => (x.1, x.2, ())) <$> ·) (hTypedRO qRO roSt)) oracle inp ()
    (fun arg roSt () st hs => ⟨by
      simpa only [sbW, thW, StateT.run, ProbOracleComp.runWith_map, PMF.map_comp,
        Function.comp_def, Prod.map, id_eq] using
        congrArg (PMF.map fun x => (x.1, x.2.1, (), x.2.2)) (hSignSim arg roSt st hs),
      fun a roSt' () st' ha => by
        supp_cases ha [sbW, runWith_norm]
        exact hSignPres arg roSt st hs _ _ _ ‹_›⟩) prog extSt
  simp only [runWith_norm] at hW ⊢
  have hL := congrArg (PMF.map fun x => (x.1, x.2.2)) (ProbOracleComp.runWith_map_state
    (fun q s => PMF.map (fun x => (x.1.1, x.1.2, x.2)) (ProbOracleComp.runWith oracle
      (romVOLEHandlerWord d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
        signBranch (n, inp) q s.1) s.2))
    (fun q s => PMF.map (fun x => (x.1.1, x.1.2, x.2)) (ProbOracleComp.runWith oracle
      (romVOLEHandlerWordWith d sdLen comLen rowLen chalLen (fun w => encStmt (D.decode w))
        sbW (n, inp) q s.1) s.2)) liftSt
    (fun ⟨op, arg⟩ ⟨roSt, st⟩ => by
      cases op <;> simp only [romVOLEHandlerWord, romVOLEHandlerWordWith, sbW, liftSt, runWith_norm,
        pmf_norm, PMF.map_comp, Function.comp_def, Prod.map, id_eq])
    prog (([], []), extSt))
  have hR := congrArg (PMF.map fun x => (x.1, x.2.2)) (ProbOracleComp.runWith_map_state
    (fun q s => ProbOracleComp.runWith (fun qT t => PMF.map (fun x => (x.1.1, x.1.2, x.2))
      (ProbOracleComp.runWith (fun r u => ProbOracleComp.runWith oracle (replyAdapter r) u)
        ((typedHandler qT).run t.1) t.2))
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q) s)
    (fun q s => ProbOracleComp.runWith (fun qT t => PMF.map (fun x => (x.1.1, x.1.2, x.2))
      (ProbOracleComp.runWith (fun r u => ProbOracleComp.runWith oracle (replyAdapter r) u)
        ((thW qT).run t.1) t.2))
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q) s)
    liftSt (fun q ⟨roSt, st⟩ => ProbOracleComp.runWith_map_state _ _ liftSt
      (fun qT ⟨ro', st'⟩ => by
        simp only [thW, liftSt, StateT.run, runWith_norm, pmf_norm, PMF.map_comp,
          Function.comp_def, Prod.map, id_eq])
      (romWordToTypedHandler d sdLen comLen rowLen chalLen D.decode decodeSign encodeSign n q)
      (roSt, st)) prog (([], []), extSt))
  simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, StateT.run] at hW hL hR ⊢
  exact hL.trans (hW.trans hR.symm)

end

end Cslib.Crypto.AnonymousToken
