/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.KeyOnlyPolyTime
public import CslibFrontier.Crypto.Computational.MLDSA.PublicPairSigning
public import CslibFrontier.Crypto.Primitives.Hash.Keccak.Efficient
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ToChunks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time encodings and deterministic routines for FIPS 204 ML-DSA

Provides canonical bitstring encodings, strict partial decoders, and honest deterministic
polynomial-time implementations (over residue and byte lists, with zero lookup tables over key,
mask, polynomial, or signature spaces) for the FIPS 204 byte-level public-pair signing simulator
and self-target witness extractor ([NISTFIPS204], [BaiEtAl2021Dilithium]).

All operations run on canonical byte/residue lists rather than finite lookup tables:
* `encodePublic` packs `Power2Round` high bits via `power2RoundResidue`;
* `sampleInBallBytes` executes Algorithm 29's Fisher–Yates shuffle via `List.foldl`;
* `finishSimulatedAttempt` and `encodeSignature` compute verifier commitments, hint bits
  (`makeHint`), signed-coefficient packing, and Algorithm 20 hint packing;
* `sigDecode` and `extractFull` unpack canonical signatures and reuse `ofCompressedForgeryWord`.

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.encFixedBytes`, `encZModQ`, `encPoly`, `encPolyVec`, `encIntVec`,
  `encFullPublicKey`, `encSelfTargetCandidate`, `encSelfTargetCandidateOption`, `encSigningReply`,
  `encSigningQuery`, `decSigningQuery`, `encForgery`, `PublicPairInput`, `encPublicPairInput`,
  `encTerminalSigningWrite`: canonical encodings and strict partial decoders.
* `Cslib.Crypto.MLDSA.FIPS204.readWithRevWrites`, `extractFullFromReads`: prefix-override lookup
  over chronological signing writes and pure extraction from SHAKE256 read bytes.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.computableInPolyTime_encodePublic`,
  `computableInPolyTime_formatMessage`, `computableInPolyTime_representativeInput`,
  `computableInPolyTime_commitmentInput`, `computableInPolyTime_sampleInBallBytes`,
  `computableInPolyTime_highBitsModuleSIS`, `computableInPolyTime_simulateAttempt`,
  `computableInPolyTime_extractFullFromReads`, `computableInPolyTime_readWithRevWrites`: honest
  polynomial-time certificates for the FIPS 204 byte-level subroutines.

## References

* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204], Algorithms 3, 6–8, 17, 19–22, 26–27, 29, 39–40.
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium], §6.2.1, Appendix B.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne length_toChunks)

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Canonical encodings and strict partial decoders -/

/-- Canonical fixed-length byte-array encoding as a framed list of 8-bit LE bytes, definitionally
identical to `Keccak.encByteStringLE ∘ FixedBytes.toList`. -/
abbrev encFixedBytes (n : ℕ) : FixedBytes n ↪ List Bool :=
  encFinFn n Keccak.encByteLE

/-- Canonical binary-residue encoding of `ZMod 8380417` via `encNat ∘ ZMod.val`. -/
@[expose] def encZModQ : ZMod 8380417 ↪ List Bool where
  toFun z := encNat z.val
  inj' _ _ h := ZMod.val_injective 8380417 (encNat.injective h)

/-- Canonical polynomial encoding as a framed list of 256 binary residues, definitionally identical
to `encList encNat ∘ polyResidues`. -/
abbrev encPoly : Poly ↪ List Bool :=
  encFinFn 256 encZModQ

/-- Canonical polynomial-vector encoding, definitionally identical to
`encPolyVecResidues ∘ polyVecResidues`. -/
abbrev encPolyVec (rows : ℕ) : (Fin rows → Poly) ↪ List Bool :=
  encFinFn rows encPoly

/-- Canonical signed integer-vector encoding, definitionally identical to
`encIntVecLists ∘ intVecLists`. -/
abbrev encIntVec (rows : ℕ) : (Fin rows → Fin 256 → ℤ) ↪ List Bool :=
  encFinFn rows (encFinFn 256 encIntBin)

/-- Encoding of an uncompressed ML-DSA public key `(A, t)` at level `s`, reusing
`MLDSA.encodePublicKey` (`ModuleLWE.encodeSample`). -/
@[expose] def encFullPublicKey (s : Level) : MLDSA.PublicKey s.params ↪ List Bool where
  toFun := encodePublicKey
  inj' := by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    exact encodePublicKey_injective

/-- Encoding of a `SelfTargetCandidate` at level `s`, reusing `MLDSA.encodeSelfTargetCandidate`. -/
@[expose] def encSelfTargetCandidate (s : Level) : SelfTargetCandidate s.params ↪ List Bool where
  toFun := encodeSelfTargetCandidate s.params
  inj' := by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    exact encodeSelfTargetCandidate_injective

/-- Optional self-target candidate encoding using `encSilentOption`. -/
abbrev encSelfTargetCandidateOption (s : Level) :
    Option (SelfTargetCandidate s.params) ↪ List Bool :=
  encSilentOption (encSelfTargetCandidate s)

/-- Optional encoded signing reply (`Option (List Byte)`) using `encSilentOption`. -/
abbrev encSigningReply : Option (List Byte) ↪ List Bool :=
  encSilentOption Keccak.encByteStringLE

/-- Encoding of a classical signing query `(context, message)`: framed LE byte string `context`
followed by raw bit string `message`. -/
enc_structure encSigningQuery : SigningQuery where
  context : Keccak.encByteStringLE, message : encBits

/-- Encoding of a FIPS 204 forgery `(context, message, signature)`: framed LE byte string
`context`, framed raw bit string `message`, and LE byte string `signature`. -/
enc_structure encForgery : Forgery where
  context : Keccak.encByteStringLE, message : encBits, signature : Keccak.encByteStringLE

/-- Public input to the FIPS 204 public-pair signing simulator and witness extractor at level `s`:
the 32-byte public matrix seed `rho` paired with the full unrounded public key `(A, t)`. -/
@[ext] structure PublicPairInput (s : Level) where
  /-- The 32-byte public matrix seed `ρ`. -/
  rho : FixedBytes 32
  /-- The full unrounded ML-DSA public key pair `(A, t)`. -/
  pair : MLDSA.PublicKey s.params

/-- Encoding of `PublicPairInput s`: framed 32-byte seed `rho` followed by `encFullPublicKey s`. -/
enc_structure encPublicPairInput (s : Level) : PublicPairInput s where
  rho : (encFixedBytes 32), pair : (encFullPublicKey s)

/-- Encoding of a `TerminalSigningWrite s` in declaration order: framed `request`, `point`,
`address`, `digest`, and trailing `reply`. -/
enc_structure encTerminalSigningWrite (s : Level) : TerminalSigningWrite s where
  request : encSigningQuery, point : (encIntVec s.params.k), address : encBits,
  digest : (encFixedBytes (digestBytes s)), reply : encSigningReply

private theorem encList_eq_map {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → β) (hf : ∀ a, encA a = encB (f a)) (l : List α) :
    encList encA l = encList encB (l.map f) := by
  rw [encList_eq_encList_bits_map encA, encList_eq_encList_bits_map encB, List.map_map]
  exact congrArg (encList encBits) (List.map_congr_left fun a _ => hf a)

private theorem encPoly_eq_polyResidues (c : Poly) :
    encPoly c = encList encNat (polyResidues c) := by
  rw [encPoly, encFinFn_apply, encList_eq_map encZModQ encNat ZMod.val (fun _ => rfl),
    List.map_ofFn]
  congr 1

/-- `encPolyVec` agrees identically with `encPolyVecResidues ∘ polyVecResidues`. -/
theorem encPolyVec_eq_polyVecResidues {rows : ℕ} (v : Fin rows → Poly) :
    encPolyVec rows v = encPolyVecResidues (polyVecResidues v) := by
  rw [encPolyVec, encPolyVecResidues, encFinFn_apply,
    encList_eq_map encPoly (encList encNat) polyResidues encPoly_eq_polyResidues, List.map_ofFn]
  exact congrArg encPolyVecResidues (by simp only [polyVecResidues, Function.comp_def])

private theorem encIntVec_eq_intVecLists {rows : ℕ} (w : Fin rows → Fin 256 → ℤ) :
    encIntVec rows w = encIntVecLists (intVecLists w) := by
  rw [encIntVec, encIntVecLists, encFinFn_apply,
    encList_eq_map (encFinFn 256 encIntBin) (encList encIntBin) (fun f => List.ofFn f)
      (fun _ => rfl),
    List.map_ofFn]
  exact congrArg encIntVecLists (by simp only [intVecLists, Function.comp_def])

private theorem cpt_byteValNat {α : Type} {input : α ↪ List Bool}
    {b : α → Byte} (hb : ComputableInPolyTime b input Keccak.encByteLE) :
    ComputableInPolyTime (fun x => (b x).val) input encNat := by
  have hbits : ComputableInPolyTime (fun x => Keccak.byteBitsLE (b x)) input encBits :=
    hb.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsLsbValue hbits).of_enc_eq fun x => by
    simp only [Keccak.byteBitsLE, BitString.lsbValue_lowBits (b x).isLt]

@[local fun_prop]
private theorem cpt_byteValUnary {α : Type} {input : α ↪ List Bool}
    {b : α → Byte} (hb : ComputableInPolyTime b input Keccak.encByteLE) :
    ComputableInPolyTime (fun x => (b x).val) input encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (cpt_byteValNat hb) (ComputableInPolyTime.const 256)
    fun x => (b x).isLt.le

@[local fun_prop]
private theorem cpt_byteOfNatUnary {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => Fin.ofNat 256 (n x)) input Keccak.encByteLE := by
  have hmod : ComputableInPolyTime (fun x => n x % 256) input encNat := by
    realize_ppt
  exact (ComputableInPolyTime.bitsLow (ComputableInPolyTime.const 8) hmod).of_enc_eq fun x => by
    simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE, Fin.val_ofNat,
      encBits_apply]

/-- Strict partial decoder for `encSigningQuery`, accepting exactly canonical `SigningQuery`
encodings and returning `none` on malformed words. -/
def decSigningQuery : PartialDecoder encSigningQuery :=
  let raw := PartialDecoder.pair Keccak.decByteStringLE (PartialDecoder.ofDecoder Decoder.bits)
  { decode := fun w => (raw.decode w).map fun p => ⟨p.1, p.2⟩
    decode_eq_some_iff := fun w q => by
      simp only [Option.map_eq_some_iff, raw.decode_eq_some_iff, encSigningQuery_apply]
      constructor
      · rintro ⟨⟨c, m⟩, h, rfl⟩
        exact h
      · intro h
        exact ⟨⟨q.context, q.message⟩, h, rfl⟩
    computable := by
      have hraw := raw.computable
      realize_ppt }

/-! ### Write-list lookup routines -/

/-- Applying the most recent matching write in `revWrites` (reverse chronological order) to a
fixed-length `n`-byte read `baseBytes` from the base SHAKE256 stream. -/
@[expose] def readWithRevWrites {s : Level} (revWrites : List (TerminalSigningWrite s))
    (addr : List Bool) (n : ℕ) (baseBytes : List Byte) : List Byte :=
  (revWrites.find? (fun w => w.address == addr)).elim baseBytes fun w =>
    w.digest.toList.take n ++ baseBytes.drop (digestBytes s)

private theorem readWithPrefix_writeCommitment_eq {s : Level} (H : Xofs)
    (addr x : List Bool) (d : FixedBytes (digestBytes s)) (n : ℕ) :
    (H.writeCommitment addr d.toList).h256.read x n =
      if addr == x then d.toList.take n ++ (H.h256.read x n).drop (digestBytes s)
      else H.h256.read x n := by
  by_cases h : x = addr
  · subst h
    simp [Xofs.writeCommitment, ExtendableOutput.withPrefixes, ExtendableOutput.readWithPrefix]
  · have hne : addr ≠ x := Ne.symm h
    simp [Xofs.writeCommitment, ExtendableOutput.withPrefixes, h, hne]

/-- For any valid `TerminalSigningWrite.History s base tr writes G`, reading `n` bytes at `addr`
from `G.h256` equals `readWithRevWrites writes.reverse addr n (base.h256.read addr n)`. -/
theorem readWithRevWrites_eq_of_history {s : Level} {base G : Xofs} {tr : List Byte}
    {writes : List (TerminalSigningWrite s)}
    (h : TerminalSigningWrite.History s base tr writes G) (addr : List Bool) (n : ℕ) :
    readWithRevWrites writes.reverse addr n (base.h256.read addr n) = G.h256.read addr n := by
  induction h with
  | initial => rfl
  | @append past G' _ q w d r x _ ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      readWithPrefix_writeCommitment_eq]
    by_cases heq : (x == addr) = true
    · simp only [readWithRevWrites, List.find?_cons, heq, Option.elim_some, ↓reduceIte]
      by_cases hn : n ≤ digestBytes s
      · have hdrop1 : (G'.h256.read addr n).drop (digestBytes s) = [] :=
          List.drop_eq_nil_of_le ((G'.h256.length_read addr n).le.trans hn)
        have hdrop2 : (base.h256.read addr n).drop (digestBytes s) = [] :=
          List.drop_eq_nil_of_le ((base.h256.length_read addr n).le.trans hn)
        rw [hdrop1, hdrop2]
      · rw [← ih]
        cases hfind : past.reverse.find? (fun v => v.address == addr) with
        | none => simp [readWithRevWrites, hfind]
        | some v =>
          simp only [readWithRevWrites, hfind, Option.elim_some]
          have htake : (v.digest.toList.take n).length = digestBytes s := by
            rw [List.length_take, FixedBytes.length_toList, Nat.min_eq_right (by omega)]
          rw [List.drop_left' htake]
    · simp only [readWithRevWrites, List.find?_cons, heq, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Computing `readWithRevWrites` on `revWrites`, `addr`, unary `n`, and `baseBytes` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_readWithRevWrites {s : Level} {α : Type} {input : α ↪ List Bool}
    {revWrites : α → List (TerminalSigningWrite s)} {addr : α → List Bool} {n : α → ℕ}
    {baseBytes : α → List Byte}
    (hw : ComputableInPolyTime revWrites input (encList (encTerminalSigningWrite s)))
    (ha : ComputableInPolyTime addr input encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime baseBytes input Keccak.encByteStringLE) :
    ComputableInPolyTime
      (fun x => readWithRevWrites (revWrites x) (addr x) (n x) (baseBytes x))
      input Keccak.encByteStringLE := by
  have hfind : ComputableInPolyTime
      (fun x => (revWrites x).find? (fun w => w.address == addr x))
      input (encSilentOption (encTerminalSigningWrite s)) :=
    ComputableInPolyTime.findWithInput hw (by realize_ppt)
  have hdig : ComputableInPolyTime
      (fun w : TerminalSigningWrite s => w.digest.toList)
      (encTerminalSigningWrite s) Keccak.encByteStringLE :=
    (by realize_ppt : ComputableInPolyTime (fun w : TerminalSigningWrite s => w.digest)
      (encTerminalSigningWrite s) (encFixedBytes (digestBytes s))).of_enc_eq fun _ => rfl
  have _ := hdig
  unfold readWithRevWrites
  exact hfind.optionElimWithInput hb (by realize_ppt)

/-! ### Bit-packing, message formatting, and public-key encoding -/

/-- Native fixed-width coefficient packing over nested `ℕ` lists, matching `packCoeffs`. -/
private def packCoeffsLists (width : ℕ) (rows : List (List ℕ)) : List Byte :=
  let bits := rows.flatMap fun poly => poly.flatMap fun c => BitString.lowBits width c
  Keccak.bitsToBytesLE (bits.length / 8) bits

private theorem bitsToBytesLE_eq_toChunks_map {bits : List Bool} (hdiv : 8 ∣ bits.length) :
    Keccak.bitsToBytesLE (bits.length / 8) bits = (bits.toChunks 8).map Keccak.bitsToByteLE := by
  let bytes := (bits.toChunks 8).map Keccak.bitsToByteLE
  have hlen : bytes.length = bits.length / 8 := by
    simp only [bytes, List.length_map, length_toChunks (by decide : 0 < 8)]
    obtain ⟨m, hm⟩ := hdiv
    omega
  have hbits : Keccak.bytesToBitsLE bytes = bits := Keccak.bytesToBitsLE_toChunks hdiv
  calc
    Keccak.bitsToBytesLE (bits.length / 8) bits
        = Keccak.bitsToBytesLE bytes.length (Keccak.bytesToBitsLE bytes) := by rw [hlen, hbits]
    _ = bytes := Keccak.bitsToBytesLE_bytesToBitsLE rfl

private theorem packCoeffsLists_eq {rows width : ℕ} (coeff : Fin rows → Fin 256 → ℕ) :
    packCoeffsLists width (List.ofFn fun i => List.ofFn fun j => coeff i j) =
      packCoeffs width coeff := by
  have hbits : ((List.ofFn fun i : Fin rows => List.ofFn fun j : Fin 256 => coeff i j).flatMap
      fun poly => poly.flatMap fun c => BitString.lowBits width c) =
      ((List.finRange rows).flatMap fun i =>
        (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)) := by
    simp only [List.ofFn_eq_map, List.flatMap_map]
  have hlen : ((List.finRange rows).flatMap fun i =>
      (List.finRange 256).flatMap fun j => BitString.lowBits width (coeff i j)).length =
      rows * (256 * width) := by
    simp only [List.length_flatMap, BitString.length_lowBits, List.map_const',
      List.length_finRange, List.sum_replicate_nat]
  have hdiv : 8 ∣ rows * (256 * width) := ⟨rows * (32 * width), by ring⟩
  unfold packCoeffsLists packCoeffs
  rw [hbits, bitsToBytesLE_eq_toChunks_map (hlen ▸ hdiv)]

@[local fun_prop]
private theorem computable_packCoeffsLists {α : Type} {input : α ↪ List Bool}
    {width : α → ℕ} {rows : α → List (List ℕ)}
    (hw : ComputableInPolyTime width input encUnary)
    (hr : ComputableInPolyTime rows input encPolyVecResidues) :
    ComputableInPolyTime (fun x => packCoeffsLists (width x) (rows x))
      input Keccak.encByteStringLE := by
  have hpolyBits : ComputableInPolyTime
      (fun p : ℕ × List ℕ => p.2.flatMap fun c => BitString.lowBits p.1 c)
      (encProd encUnary (encList encNat)) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (by realize_ppt)
      (ComputableInPolyTime.bitsLow (by realize_ppt) (by realize_ppt))
  have hallBits : ComputableInPolyTime
      (fun x => (rows x).flatMap fun poly => poly.flatMap fun c => BitString.lowBits (width x) c)
      input encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput hr
      (hpolyBits.comp ((hw.comp (ComputableInPolyTime.fst' .id')).prod
        (ComputableInPolyTime.snd' .id')))
  have hcount : ComputableInPolyTime
      (fun x => ((rows x).flatMap fun poly =>
        poly.flatMap fun c => BitString.lowBits (width x) c).length / 8)
      input encUnary := by
    realize_ppt
  exact Keccak.computableInPolyTime_bitsToBytesLE hcount hallBits

/-- Computing `encodePublic s inp.rho.toList inp.pair.t` from `encPublicPairInput s` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_encodePublic (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} (hinp : ComputableInPolyTime inp input (encPublicPairInput s)) :
    ComputableInPolyTime (fun x => encodePublic s (inp x).rho.toList (inp x).pair.t)
      input Keccak.encByteStringLE := by
  have hrho : ComputableInPolyTime (fun x => (inp x).rho.toList) input Keccak.encByteStringLE :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).rho) input
      (encFixedBytes 32)).of_enc_eq fun _ => rfl
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hhigh : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).2.map
        (List.map fun r => (power2RoundResidue 13 r).1.toNat))
      input encPolyVecResidues := by
    realize_ppt
  have hpack := computable_packCoeffsLists (ComputableInPolyTime.const 10) hhigh
  refine ((ComputableInPolyTime.listAppend Keccak.encByteLE).comp (hrho.prod hpack)).of_enc_eq
    fun x => congrArg Keccak.encByteStringLE ?_
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  simp only [encodePublic, sampleKeyResidues_encodePublicKey, polyVecResidues, polyResidues,
    List.map_ofFn, Function.comp_def, power2RoundResidue_val]
  congr 1
  exact (packCoeffsLists_eq fun i j => (power2Round 8380417 13 ((inp x).pair.t i j)).1.toNat).symm

/-- Computing `formatMessage q.message q.context` from `encSigningQuery` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_formatMessage {α : Type} {input : α ↪ List Bool}
    {ctx : α → List Byte} {msg : α → List Bool}
    (hctx : ComputableInPolyTime ctx input Keccak.encByteStringLE)
    (hmsg : ComputableInPolyTime msg input encBits) :
    ComputableInPolyTime (fun x => formatMessage (msg x) (ctx x)) input encBits := by
  have hhdr : ComputableInPolyTime
      (fun x => (0 : Byte) :: Fin.ofNat 256 (ctx x).length :: ctx x)
      input Keccak.encByteStringLE := by
    realize_ppt
  unfold formatMessage
  exact ComputableInPolyTime.bitsAppend (Keccak.computableInPolyTime_bytesToBitsLE.comp hhdr) hmsg

/-- Computing `representativeInput tr formatted` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_representativeInput {α : Type} {input : α ↪ List Bool}
    {tr : α → List Byte} {formatted : α → List Bool}
    (htr : ComputableInPolyTime tr input Keccak.encByteStringLE)
    (hf : ComputableInPolyTime formatted input encBits) :
    ComputableInPolyTime (fun x => representativeInput (tr x) (formatted x)) input encBits := by
  unfold representativeInput
  exact ComputableInPolyTime.bitsAppend (Keccak.computableInPolyTime_bytesToBitsLE.comp htr) hf

/-- Computing `commitmentInput s w μ` from `encIntVec s.params.k` and `encBits` is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_commitmentInput (s : Level) {α : Type} {input : α ↪ List Bool}
    {w : α → Fin s.params.k → Fin 256 → ℤ} {μ : α → List Bool}
    (hw : ComputableInPolyTime w input (encIntVec s.params.k))
    (hμ : ComputableInPolyTime μ input encBits) :
    ComputableInPolyTime (fun x => commitmentInput s (w x) (μ x)) input encBits := by
  let width := ((s.params.q - 1) / (2 * s.params.γ₂) - 1).log2 + 1
  have hwList : ComputableInPolyTime (fun x => intVecLists (w x)) input encIntVecLists :=
    hw.of_enc_eq fun x => (encIntVec_eq_intVecLists (w x)).symm
  have hnat : ComputableInPolyTime (fun x => (intVecLists (w x)).map (List.map Int.toNat))
      input encPolyVecResidues := by
    realize_ppt
  have hpack := computable_packCoeffsLists (ComputableInPolyTime.const width) hnat
  refine (ComputableInPolyTime.bitsAppend hμ
      (Keccak.computableInPolyTime_bytesToBitsLE.comp hpack)).of_enc_eq fun x =>
    congrArg encBits ?_
  simp only [commitmentInput, intVecLists, List.map_ofFn, Function.comp_def]
  congr 2
  exact (packCoeffsLists_eq fun i j => (w x i j).toNat).symm

/-! ### Algorithm 29 (`sampleInBallBytes`) in polynomial time -/

/-- One Fisher–Yates swap step of Algorithm 29 over a 256-entry residue list: swaps indices `i`
and `j` (`j ≤ i < 256`) and writes the sign residue at `j`. -/
private def sampleInBallStep (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) : ℕ × ℕ × List ℕ :=
  let (i, rem, c) := st
  match rem with
  | 0 => (i, 0, c)
  | k + 1 =>
    if i < b.val then (i, k + 1, c)
    else
      let val : ℕ := if signs.getD (i - base) false then 8380416 else 1
      ((i + 1), k, (c.set i (c.getD b.val 0)).set b.val val)

/-- Honest Algorithm 29 (`SampleInBall`) on raw byte lists, returning canonical residue lists mod
`8380417` via a single `List.foldl` over `bytes.drop 8`. -/
private def sampleInBallResidues (s : Level) (bytes : List Byte) : Option (List ℕ) :=
  let base := 256 - s.params.τ
  let signs := Keccak.bytesToBitsLE (bytes.take 8)
  let init : ℕ × ℕ × List ℕ := (base, s.params.τ, List.replicate 256 0)
  let final := (bytes.drop 8).foldl (sampleInBallStep base signs) init
  if final.2.1 == 0 then some final.2.2 else none

private theorem sampleInBallStep_length (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) (hl : st.2.2.length = 256) :
    (sampleInBallStep base signs st b).2.2.length = 256 := by
  rcases st with ⟨i, rem, c⟩
  cases rem with
  | zero => exact hl
  | succ k =>
    simp only [sampleInBallStep]
    by_cases h1 : i < b.val
    · simp only [h1, ↓reduceIte, hl]
    · simp only [h1, ↓reduceIte, List.length_set, hl]

private theorem sampleInBallStep_entries_lt (base : ℕ) (signs : List Bool)
    (st : ℕ × ℕ × List ℕ) (b : Byte) (hlt : ∀ x ∈ st.2.2, x < 8380417) :
    ∀ x ∈ (sampleInBallStep base signs st b).2.2, x < 8380417 := by
  rcases st with ⟨i, rem, c⟩
  cases rem with
  | zero => exact hlt
  | succ k =>
    simp only [sampleInBallStep]
    by_cases h1 : i < b.val
    · simp only [h1, ↓reduceIte]; exact hlt
    · simp only [h1, ↓reduceIte]
      intro x hx
      let val : ℕ := if signs.getD (i - base) false then 8380416 else 1
      have hval : val < 8380417 := by dsimp only [val]; split_ifs <;> decide
      have hget : c.getD b.val 0 < 8380417 := by
        by_cases hb : b.val < c.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
          exact hlt _ (List.getElem_mem hb)
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hb),
            Option.getD_none]
          decide
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      by_cases hidx_b : b.val = idx
      · subst hidx_b; rw [List.getElem_set_self (by simpa using hidx)]; exact hval
      · rw [List.getElem_set_ne hidx_b]
        by_cases hidx_i : i = idx
        · subst hidx_i; rw [List.getElem_set_self (by simpa using hidx)]; exact hget
        · rw [List.getElem_set_ne hidx_i]
          exact hlt _ (List.getElem_mem (by simpa using hidx))

private theorem foldl_sampleInBallStep_done (base : ℕ) (signs : List Bool)
    (i : ℕ) (c : List ℕ) (bs : List Byte) :
    bs.foldl (sampleInBallStep base signs) (i, 0, c) = (i, 0, c) := by
  induction bs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem foldl_sampleInBallStep_eq_parse (s : Level) (signs : List Bool)
    (i rem : ℕ) (hi : 256 - s.params.τ ≤ i) (hir : i + rem = 256)
    (bs : List Byte) (c : List ℕ) (hlen : c.length = 256)
    (hzero : ∀ j : Fin 256, i ≤ j.val → c.getD j.val 0 = 0) :
    let fin := bs.foldl (sampleInBallStep (256 - s.params.τ) signs) (i, rem, c)
    match ChallengeRow.parse i rem bs with
    | none => fin.2.1 ≠ 0
    | some t =>
      fin.2.1 = 0 ∧ fin.2.2.length = 256 ∧
        ∀ j : Fin 256,
          let f : Fin 256 → ZMod 8380417 := fun k =>
            if k.val < i then (c.getD k.val 0 : ZMod 8380417)
            else if signs[k.val - (256 - s.params.τ)]! then -1 else 1
          (fin.2.2.getD j.val 0 : ZMod 8380417) = f (t.perm.symm j) := by
  induction bs generalizing i rem c with
  | nil =>
    cases rem with
    | zero =>
      simp [ChallengeRow.parse_zero, ChallengeRow.Trace.perm, hlen,
        show ∀ j : Fin 256, j.val < i from fun j => by omega]
    | succ k => simp [ChallengeRow.parse_nil]
  | cons b rest ih =>
    cases rem with
    | zero =>
      simp only [foldl_sampleInBallStep_done, ChallengeRow.parse_zero, ChallengeRow.Trace.perm,
        Equiv.refl_symm, Equiv.refl_apply, hlen, show ∀ j : Fin 256, j.val < i from fun j => by
          omega, ↓reduceIte, true_and, implies_true]
    | succ k =>
      rw [ChallengeRow.parse_cons]
      simp only [List.foldl_cons, sampleInBallStep]
      by_cases hlt : i < b.val
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        cases hp : ChallengeRow.parse i (k + 1) rest <;>
          simpa [hp, ChallengeRow.Trace.perm] using ih i (k + 1) hi hir c hlen hzero
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        have hilt : i < 256 := by omega
        set val : ℕ := if signs.getD (i - (256 - s.params.τ)) false then 8380416 else 1
        set c' := (c.set i (c.getD b.val 0)).set b.val val
        have hlen' : c'.length = 256 := by simp [c', hlen]
        have hzero' : ∀ j : Fin 256, i + 1 ≤ j.val → c'.getD j.val 0 = 0 := fun j hj => by
          simp only [c', getD_set_ne (by omega : b.val ≠ j.val),
            getD_set_ne (by omega : i ≠ j.val)]
          exact hzero j (by omega)
        have hstep := ih (i + 1) k (by omega) (by omega) c' hlen' hzero'
        cases hp : ChallengeRow.parse (i + 1) k rest with
        | none => simpa [hp] using hstep
        | some t =>
          simp only [hp, Option.map_some] at hstep ⊢
          refine ⟨hstep.1, hstep.2.1, fun j => ?_⟩
          rw [hstep.2.2 j, ChallengeRow.Trace.perm, Equiv.symm_trans_apply, Equiv.symm_swap]
          generalize t.perm.symm j = u
          have hfi : (Fin.ofNat 256 i : Fin 256) = ⟨i, hilt⟩ := Fin.ext (Nat.mod_eq_of_lt hilt)
          have hvalCast : (val : ZMod 8380417) =
              if signs[i - (256 - s.params.τ)]! then -1 else 1 := by
            simp only [val, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              Bool.default_bool]
            cases Option.getD signs[i - (256 - s.params.τ)]? false <;> decide
          by_cases hub : u = b
          · subst hub
            simp only [show u.val < i + 1 by omega, ↓reduceIte, hfi, Equiv.swap_apply_right,
              lt_irrefl, c', getD_set_self (by simp [hlen] :
                u.val < (c.set i (c.getD u.val 0)).length), hvalCast]
          · by_cases hui : u = ⟨i, hilt⟩
            · subst hui
              have hne : b.val ≠ i := fun h => hub (Fin.ext h.symm)
              simp only [show i < i + 1 by omega, ↓reduceIte, hfi, Equiv.swap_apply_left,
                show b.val < i by omega, c', getD_set_ne hne,
                getD_set_self (hlen.symm ▸ hilt)]
            · have hne2 : i ≠ u.val := fun h => hui (Fin.ext h.symm)
              rw [hfi, Equiv.swap_apply_of_ne_of_ne hui hub]
              by_cases hlt' : u.val < i
              · simp only [show u.val < i + 1 by omega, hlt', ↓reduceIte, c',
                  getD_set_ne (fun h => hub (Fin.ext h.symm)), getD_set_ne hne2]
              · simp only [show ¬ u.val < i + 1 by omega, hlt', ↓reduceIte]

private theorem sampleInBallResidues_eq (s : Level) (bytes : List Byte) :
    sampleInBallResidues s bytes = (sampleInBallBytes s bytes).map polyResidues := by
  have hbase : 256 - s.params.τ + s.params.τ = 256 := by cases s <;> decide
  set signs := Keccak.bytesToBitsLE (bytes.take 8)
  set fin := (bytes.drop 8).foldl (sampleInBallStep (256 - s.params.τ) signs)
    (256 - s.params.τ, s.params.τ, List.replicate 256 0)
  have hfold := foldl_sampleInBallStep_eq_parse s signs (256 - s.params.τ) s.params.τ le_rfl hbase
    (bytes.drop 8) (List.replicate 256 0) List.length_replicate
    (fun j _ => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, j.isLt, ↓reduceIte,
        Option.getD_some])
  have hlt_all : ∀ x ∈ fin.2.2, x < 8380417 :=
    (bytes.drop 8).foldlRecOn (motive := fun st => ∀ x ∈ st.2.2, x < 8380417) _
      (fun x hx => by obtain rfl := List.eq_of_mem_replicate hx; decide)
      (fun st hst b _ => sampleInBallStep_entries_lt _ _ st b hst)
  unfold sampleInBallResidues sampleInBallBytes
  cases hp : ChallengeRow.parse (256 - s.params.τ) s.params.τ (bytes.drop 8) with
  | none =>
    simp only [hp] at hfold
    have hbeq : (((bytes.drop 8).foldl
        (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE (bytes.take 8)))
        (256 - s.params.τ, s.params.τ, List.replicate 256 0)).2.1 == 0) = false :=
      beq_false_of_ne hfold
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,
      Option.map_none]
  | some t =>
    simp only [hp] at hfold
    obtain ⟨hrem, hlen, hval⟩ := hfold
    simp only [fin, signs] at hrem hlen hval hlt_all ⊢
    simp only [hrem, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some, Option.some.injEq]
    refine List.ext_getElem (by simp only [hlen, polyResidues, List.length_ofFn]) fun j hj _ => ?_
    have hj256 : j < 256 := hlen ▸ hj
    have hcast := hval ⟨j, hj256⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hcast
    have heq : (fin.2.2[j] : ZMod 8380417).val = fin.2.2[j] := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_all _ (List.getElem_mem hj))]
    simp only [polyResidues, List.getElem_ofFn, Function.comp_apply]
    rw [← heq, hcast]
    congr 1
    simp only [signedTail]
    by_cases h1 : (t.perm.symm ⟨j, hj256⟩).val < 256 - s.params.τ
    · simp only [h1, ↓reduceIte, List.getElem?_replicate, (t.perm.symm ⟨j, hj256⟩).isLt,
        Option.getD_some, Nat.cast_zero]
    · simp only [h1, ↓reduceIte]

/-- Computing `sampleInBallBytes s bytes` via Algorithm 29 is polynomial-time under
`(Keccak.encByteStringLE, encSilentOption encPoly)`. -/
@[fun_prop]
theorem computableInPolyTime_sampleInBallBytes (s : Level) {α : Type} {input : α ↪ List Bool}
    {bytes : α → List Byte} (hbs : ComputableInPolyTime bytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => sampleInBallBytes s (bytes x)) input
      (encSilentOption encPoly) := by
  let encSt := encProd encUnary (encProd encUnary (encList encNat))
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × (ℕ × ℕ × List ℕ)) × Byte =>
        sampleInBallStep (256 - s.params.τ) p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encSt) Keccak.encByteLE) encSt :=
    (by realize_ppt : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × ℕ × List ℕ)) × Byte =>
          if p.1.2.2.1 == 0 then (p.1.2.1, 0, p.1.2.2.2)
          else if p.1.2.1 < p.2.val then (p.1.2.1, p.1.2.2.1, p.1.2.2.2)
          else
            let val : ℕ := if p.1.1.getD (p.1.2.1 - (256 - s.params.τ)) false then 8380416 else 1
            (p.1.2.1 + 1, p.1.2.2.1 - 1,
              (p.1.2.2.2.set p.1.2.1 (p.1.2.2.2.getD p.2.val 0)).set p.2.val val))
        (encProd (encProd encBits encSt) Keccak.encByteLE) encSt).of_enc_eq
      fun ⟨⟨_, ⟨_, rem, _⟩⟩, _⟩ => by cases rem <;> rfl
  let inv (st : ℕ × ℕ × List ℕ) : Prop :=
    st.1 + st.2.1 = 256 ∧ st.2.2.length = 256 ∧ ∀ v ∈ st.2.2, v < 8380417
  have hfold : ComputableInPolyTime
      (fun x => (bytes x |>.drop 8).foldl
        (sampleInBallStep (256 - s.params.τ) (Keccak.bytesToBitsLE ((bytes x).take 8)))
        (256 - s.params.τ, s.params.τ, List.replicate 256 0))
      input encSt :=
    ComputableInPolyTime.foldlWith_inv
      (par := fun x => Keccak.bytesToBitsLE ((bytes x).take 8))
      (list := fun x => (bytes x).drop 8)
      (init := fun _ => (256 - s.params.τ, s.params.τ, List.replicate 256 0))
      (step := sampleInBallStep (256 - s.params.τ))
      (by realize_ppt) (by realize_ppt) (.const _) hstep (fun _ st => inv st)
      (fun _ => ⟨by cases s <;> decide, List.length_replicate,
        fun v hv => by obtain rfl := List.eq_of_mem_replicate hv; decide⟩)
      (fun _ ⟨i, rem, c⟩ b _ ⟨hsum, hlen, hlt⟩ =>
        ⟨by dsimp only at hsum
            cases rem with
            | zero => exact hsum
            | succ k => simp only [sampleInBallStep]; split_ifs <;> dsimp only <;> omega,
          sampleInBallStep_length _ _ _ _ hlen, sampleInBallStep_entries_lt _ _ _ _ hlt⟩)
      (.const (256 * 80 + 2000))
      (fun _ ⟨i, rem, c⟩ ⟨hsum, hlen, hlt⟩ => by
        dsimp only at hsum hlen hlt
        have hclen : (encList encNat c).length ≤ 256 * (2 * 24 + 1) :=
          length_encList_le_mul encNat hlen.le fun v hv =>
            length_encNat_le_of_lt_two_pow (lt_trans (hlt v hv) (by decide))
        dsimp only [encSt]
        enc_len)
  have hres : ComputableInPolyTime (fun x => sampleInBallResidues s (bytes x)) input
      (encSilentOption (encList encNat)) := by
    unfold sampleInBallResidues
    realize_ppt
  exact hres.of_enc_eq fun x => by
    rw [sampleInBallResidues_eq]
    cases h : sampleInBallBytes s (bytes x) with
    | none => rfl
    | some c =>
      simp only [Option.map_some, encSilentOption_some, encPoly_eq_polyResidues]

/-! ### Module-SIS high bits, simulated attempt finishing, and signature encoding -/

/-- Native `HighBits(A y)` on residue lists, returning `intVecLists`. -/
private def highBitsModuleSISResidues (P : Params) (A : List (List (List ℕ)))
    (y : List (List ℕ)) : List (List ℤ) :=
  highBitsVecResidues P ((List.range P.k).map fun i =>
    negacyclicInnerResidues P.n P.q (A.getD i []) y)

private theorem highBitsModuleSISResidues_eq {P : Params} [NeZero P.q] (pk : PublicKey P)
    (y : Fin P.ℓ → Fin P.n → ZMod P.q) :
    highBitsModuleSISResidues P (List.ofFn fun i => polyVecResidues (pk.A i)) (polyVecResidues y) =
      intVecLists (highBitsVec P (moduleSISMap pk.A y)) := by
  have hmul : ((List.range P.k).map fun i =>
      negacyclicInnerResidues P.n P.q
        ((List.ofFn fun r => polyVecResidues (pk.A r)).getD i []) (polyVecResidues y)) =
      polyVecResidues (moduleSISMap pk.A y) := by
    refine List.ext_getElem (by simp only [polyVecResidues, List.length_map, List.length_range,
      List.length_ofFn]) fun i hi _ => ?_
    have hik : i < P.k := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hik, ↓reduceDIte, Option.getD_some]
    rw [negacyclicInnerResidues_polyVecResidues]
    simp only [polyVecResidues, List.getElem_ofFn, moduleSISMap]
    rfl
  rw [highBitsModuleSISResidues, hmul, highBitsVecResidues_eq]

/-- Computing `highBitsVec s.params (moduleSISMap inp.pair.A y)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_highBitsModuleSIS (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {y : α → Fin s.params.ℓ → Poly}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hy : ComputableInPolyTime y input (encPolyVec s.params.ℓ)) :
    ComputableInPolyTime (fun x => highBitsVec s.params (moduleSISMap (inp x).pair.A (y x)))
      input (encIntVec s.params.k) := by
  have hpkBits : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime
      (fun x => (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).1)
      input encMatrixResidues := by
    realize_ppt
  have hyRes : ComputableInPolyTime (fun x => polyVecResidues (y x)) input encPolyVecResidues :=
    hy.of_enc_eq fun x => (encPolyVec_eq_polyVecResidues (y x)).symm
  have hcalc : ComputableInPolyTime
      (fun x => highBitsModuleSISResidues s.params
        (sampleKeyResidues s.params (encodePublicKey (inp x).pair)).1 (polyVecResidues (y x)))
      input encIntVecLists := by
    have _ := Cslib.computableInPolyTime_negacyclicMulResidues
    realize_ppt [highBitsModuleSISResidues]
  exact hcalc.of_enc_eq fun x => by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    rw [encIntVec_eq_intVecLists, sampleKeyResidues_encodePublicKey, highBitsModuleSISResidues_eq]

/-- Native `MakeHint` on canonical residues `(z, r)`. -/
private def makeHintResidue (q γ₂ z r : ℕ) : Bool :=
  decide ((decomposeResidue q γ₂ r).1 ≠ (decomposeResidue q γ₂ ((r + z) % q)).1)

private theorem makeHintResidue_val {q γ₂ : ℕ} [NeZero q] (z r : ZMod q) :
    makeHintResidue q γ₂ z.val r.val = makeHint q γ₂ z r := by
  have hadd : ((r + z : ZMod q).val) = (r.val + z.val) % q := ZMod.val_add r z
  by_cases h : (decompose q γ₂ r).1 = (decompose q γ₂ (r + z)).1 <;>
    simp [makeHintResidue, makeHint, highBits, ← hadd, decomposeResidue_eq, h]

@[local fun_prop]
private theorem cpt_makeHintResidue {α : Type} {input : α ↪ List Bool}
    {q γ₂ z r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ : ComputableInPolyTime γ₂ input encNat)
    (hz : ComputableInPolyTime z input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => makeHintResidue (q x) (γ₂ x) (z x) (r x)) input encBool := by
  realize_ppt [makeHintResidue]

/-- Native Algorithm 20 hint packing over Boolean hint lists. -/
private def encodeHintBits (s : Level) (h : List (List Bool)) : List Byte :=
  let rows : List (List Byte) := (List.range s.params.k).map fun i =>
    ((List.range s.params.n).filter fun j => (h.getD i []).getD j false).map (Fin.ofNat 256)
  let flat := rows.flatten
  let ends : List Byte := (List.range s.params.k).map fun i =>
    Fin.ofNat 256 (rows.take (i + 1)).flatten.length
  flat ++ List.replicate (hintLimit s - flat.length) 0 ++ ends

@[local fun_prop]
private theorem cpt_encodeHintBits (s : Level) {α : Type} {input : α ↪ List Bool}
    {h : α → List (List Bool)} (hh : ComputableInPolyTime h input encCompressedHintVec) :
    ComputableInPolyTime (fun x => encodeHintBits s (h x)) input Keccak.encByteStringLE := by
  have hrows : ComputableInPolyTime
      (fun x => (List.range s.params.k).map fun i =>
        ((List.range s.params.n).filter fun j => ((h x).getD i []).getD j false).map
          (Fin.ofNat 256))
      input (encList Keccak.encByteStringLE) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt)
      ((ComputableInPolyTime.map (cpt_byteOfNatUnary .id')).comp
        (ComputableInPolyTime.filterWithInput (by realize_ppt) (by realize_ppt)))
  have _ : ComputableInPolyTime (fun rows : List (List Byte) => rows.flatten)
      (encList Keccak.encByteStringLE) Keccak.encByteStringLE :=
    ComputableInPolyTime.flatten Keccak.encByteLE
  unfold encodeHintBits
  realize_ppt

private theorem encodeHintBits_eq (s : Level) (h : Fin s.params.k → Fin 256 → Bool) :
    encodeHintBits s (hintVecBits h) = encodeHint h := by
  have hrows : ((List.range s.params.k).map fun i => ((List.range s.params.n).filter fun j =>
      ((hintVecBits h).getD i []).getD j false).map (Fin.ofNat 256)) = hintRows h := by
    refine List.ext_getElem (by simp [hintRows]) fun i hi _ => ?_
    have hik : i < s.params.k := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, hintRows, List.getElem_ofFn,
      show List.range s.params.n = (List.finRange 256).map Fin.val from
        List.ext_getElem (by cases s <;> simp) fun _ _ _ => by simp,
      List.filter_map, List.map_map]
    rw [show ((fun j => ((hintVecBits h).getD i []).getD j false) ∘ Fin.val) = h ⟨i, hik⟩ from
        funext fun a => by
          simp only [Function.comp_apply, hintVecBits, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, hik, a.isLt, ↓reduceDIte, Option.getD_some],
      show (Fin.ofNat 256 ∘ Fin.val : Fin 256 → Byte) = id from funext fun _ => Fin.ext (by simp),
      List.map_id]
  simp only [encodeHintBits, encodeHint, hrows]
  congr 1
  exact List.ext_getElem (by simp) fun _ _ _ => by simp

/-- Native signed-coefficient packing (`packSigned`) over residue lists. -/
private def packSignedResidues (q width upper : ℕ) (z : List (List ℕ)) : List Byte :=
  packCoeffsLists width (z.map fun poly => poly.map fun r =>
    ((upper : ℤ) - valMinAbsResidue q r).toNat)

@[local fun_prop]
private theorem cpt_packSignedResidues (q width upper : ℕ) {α : Type} {input : α ↪ List Bool}
    {z : α → List (List ℕ)} (hz : ComputableInPolyTime z input encPolyVecResidues) :
    ComputableInPolyTime (fun x => packSignedResidues q width upper (z x)) input
      Keccak.encByteStringLE := by
  unfold packSignedResidues
  exact computable_packCoeffsLists (.const _) (by realize_ppt)

private theorem packSignedResidues_eq {rows : ℕ} (width upper : ℕ) (v : Fin rows → Poly) :
    packSignedResidues 8380417 width upper (polyVecResidues v) = packSigned width upper v := by
  unfold packSignedResidues packSigned
  have hmap : (polyVecResidues v).map (fun poly => poly.map fun r =>
      ((upper : ℤ) - valMinAbsResidue 8380417 r).toNat) =
      List.ofFn fun i => List.ofFn fun j => ((upper : ℤ) - (v i j).valMinAbs).toNat := by
    simp only [polyVecResidues, polyResidues, List.map_ofFn, Function.comp_def,
      valMinAbsResidue_val]
  rw [hmap, packCoeffsLists_eq]

/-- Native hint-bit matrix `makeHint(-c t₀, r + c t₀)` over residue lists. -/
private def hintMatrixResidues (s : Level) (r ct0 : List (List ℕ)) : List (List Bool) :=
  (List.range s.params.k).map fun i =>
    (List.range s.params.n).map fun j =>
      let ct := (ct0.getD i []).getD j 0
      makeHintResidue s.params.q s.params.γ₂
        ((s.params.q - ct % s.params.q) % s.params.q)
        ((((r.getD i []).getD j 0) + ct) % s.params.q)

@[local fun_prop]
private theorem cpt_hintMatrixResidues (s : Level) {α : Type} {input : α ↪ List Bool}
    {r ct0 : α → List (List ℕ)}
    (hr : ComputableInPolyTime r input encPolyVecResidues)
    (hct0 : ComputableInPolyTime ct0 input encPolyVecResidues) :
    ComputableInPolyTime (fun x => hintMatrixResidues s (r x) (ct0 x)) input
      encCompressedHintVec := by
  have hrow : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × ℕ => (List.range s.params.n).map fun j =>
        let ct := (q.1.2.getD q.2 []).getD j 0
        makeHintResidue s.params.q s.params.γ₂
          ((s.params.q - ct % s.params.q) % s.params.q)
          ((((q.1.1.getD q.2 []).getD j 0) + ct) % s.params.q))
      (encProd (encProd encPolyVecResidues encPolyVecResidues) encUnary) (encList encBool) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt) (by realize_ppt)
  have hmat : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) =>
      hintMatrixResidues s p.1 p.2)
      (encProd encPolyVecResidues encPolyVecResidues) encCompressedHintVec :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range s.params.k)) hrow
  exact hmat.comp (hr.prod hct0)

/-- Native public-pair attempt finish: checks `ResponseShort`, `LowBitsShort`, `LowProductShort`,
and `hintWeight ≤ ω`, returning `(HighBits(r), encodeSignature σ)` on success. -/
private def simulateAttemptResidues (s : Level) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) (d : List Byte) :
    Option (List (List ℤ) × List Byte) :=
  if responseShortResidues s.params z then
    let r := verifierCommitmentResidues s.params A t z c
    let lowOk := r.all fun poly => poly.all fun v =>
      decide (|(decomposeResidue s.params.q s.params.γ₂ v).2| <
        (s.params.γ₂ : ℤ) - s.params.β)
    if lowOk then
      let tLow := publicKeyLowPartResidues s.params.q 13 t
      let ct0 := (List.range s.params.k).map fun i =>
        negacyclicMulResidues s.params.n s.params.q c (tLow.getD i [])
      let prodOk := ct0.all fun poly => poly.all fun v =>
        decide (|valMinAbsResidue s.params.q v| < s.params.γ₂)
      let hints := hintMatrixResidues s r ct0
      let weight := (hints.flatten.filter id).length
      if prodOk && decide (weight ≤ hintLimit s) then
        let w1 := highBitsVecResidues s.params r
        let sig := d ++ packSignedResidues s.params.q (s.params.γ₁.log2 + 1) s.params.γ₁ z ++
          encodeHintBits s hints
        some (w1, sig)
      else none
    else none
  else none

private theorem map_range_eq_hintVecBits {k : ℕ} (f : ℕ → ℕ → Bool)
    (h : Fin k → Fin 256 → Bool)
    (hfg : ∀ (i : Fin k) (j : Fin 256), f i.val j.val = h i j) :
    ((List.range k).map fun i => (List.range 256).map fun j => f i j) = hintVecBits h := by
  refine List.ext_getElem (by simp only [hintVecBits, List.length_map, List.length_range,
    List.length_ofFn]) fun i hi _ => ?_
  have hik : i < k := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, hintVecBits, List.getElem_ofFn]
  refine List.ext_getElem (by simp only [List.length_map, List.length_range,
    List.length_ofFn]) fun j hj _ => ?_
  have hjn : j < 256 := by simpa only [List.length_map, List.length_range] using hj
  simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using hfg ⟨i, hik⟩ ⟨j, hjn⟩

private theorem polyVecResidues_all_eq_decide {m : ℕ} (v : Fin m → Poly)
    (p : ℕ → Prop) [DecidablePred p] (q : ZMod 8380417 → Prop)
    {P : Prop} [Decidable P]
    (hpq : ∀ x : ZMod 8380417, p x.val ↔ q x) (hP : (∀ i j, q (v i j)) ↔ P) :
    ((polyVecResidues v).all fun poly => poly.all fun r => decide (p r)) = decide P := by
  apply Bool.eq_iff_iff.mpr
  simp only [polyVecResidues, polyResidues, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, hpq, hP]

private theorem simulateAttemptResidues_eq (s : Level) (pk : MLDSA.PublicKey s.params)
    (c : Poly) (d : FixedBytes (digestBytes s)) (z : Fin s.params.ℓ → Poly) :
    simulateAttemptResidues s (List.ofFn fun i => polyVecResidues (pk.A i))
        (polyVecResidues pk.t) (polyVecResidues z) (polyResidues c) d.toList =
      (if ResponseShort s.params z then
        (finishSimulatedAttempt s.params 13 (hintLimit s) pk c z).map fun tr =>
          (intVecLists tr.commitment,
            encodeSignature s ⟨d.toList, tr.signature.z, tr.signature.h⟩)
      else none) := by
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  simp only [simulateAttemptResidues, finishSimulatedAttempt, responseShortResidues_eq]
  by_cases hz : ResponseShort s.params z
  · simp only [hz, decide_true, ↓reduceIte, verifierCommitmentResidues_eq pk z c]
    set r := verifierCommitment s.params pk z c
    rw [polyVecResidues_all_eq_decide r
        (fun v => |(decomposeResidue s.params.q s.params.γ₂ v).2| < (s.params.γ₂ : ℤ) - s.params.β)
        (fun x => |lowBits s.params.q s.params.γ₂ x| < (s.params.γ₂ : ℤ) - s.params.β)
        (fun x => by simp only [lowBits, decomposeResidue_eq])
        (Iff.rfl : _ ↔ LowBitsShort s.params r),
      publicKeyLowPartResidues_eq s.params 13 pk]
    let ct0_typed : Fin s.params.k → Poly := fun i =>
      negacyclicMul c (publicKeyLowPart s.params 13 pk i)
    have hct0 : ((List.range s.params.k).map fun i => negacyclicMulResidues s.params.n s.params.q
        (polyResidues c) ((polyVecResidues (publicKeyLowPart s.params 13 pk)).getD i [])) =
        polyVecResidues ct0_typed := by
      refine List.ext_getElem (by simp [polyVecResidues]) fun i hi _ => ?_
      have hik : i < s.params.k := by simpa using hi
      simpa only [List.getElem_map, List.getElem_range, polyVecResidues, polyResidues,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hik, ↓reduceDIte, Option.getD_some,
        List.getElem_ofFn, ct0_typed] using
        negacyclicMulResidues_ofFn (NeZero.pos s.params.q) c
          (publicKeyLowPart s.params 13 pk ⟨i, hik⟩)
    let h_typed : Fin s.params.k → Fin 256 → Bool := fun i =>
      makeHintVec s.params.q s.params.γ₂ (-ct0_typed i) (r i + ct0_typed i)
    have hhints : hintMatrixResidues s (polyVecResidues r) (polyVecResidues ct0_typed) =
        hintVecBits h_typed := by
      refine map_range_eq_hintVecBits _ h_typed fun i j => ?_
      simp only [polyVecResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        i.isLt, j.isLt, ↓reduceDIte, Option.getD_some, h_typed, makeHintVec, Pi.neg_apply,
        Pi.add_apply, Nat.mod_eq_of_lt (ct0_typed i j).val_lt, ← ZMod.neg_val', ← ZMod.val_add]
      exact makeHintResidue_val (q := 8380417) (-ct0_typed i j) (r i j + ct0_typed i j)
    have hwt : ((hintVecBits h_typed).flatten.filter id).length = hintWeight s.params h_typed := by
      simp only [List.filter_flatten, List.length_flatten, hintVecBits, hintWeight, List.map_ofFn,
        Function.comp_def, List.sum_ofFn, ← List.countP_eq_length_filter]
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [List.ofFn_eq_map, List.countP_map, Function.id_comp] using
          (Fin.countP_eq_countP_map_finRange (h_typed i)).symm
    simp only [hct0, polyVecResidues_all_eq_decide ct0_typed
        (fun v => |valMinAbsResidue s.params.q v| < s.params.γ₂)
        (fun x => |x.valMinAbs| < s.params.γ₂) (fun x => by rw [valMinAbsResidue_val])
        (Iff.rfl : _ ↔ LowProductShort s.params ct0_typed),
      hhints, hwt, guard, Option.pure_def, Option.bind_eq_bind]
    by_cases hlb : LowBitsShort s.params r <;>
      by_cases hlp : LowProductShort s.params ct0_typed <;>
      by_cases hhw : hintWeight s.params h_typed ≤ hintLimit s
    all_goals
      dsimp only [ct0_typed, h_typed] at hlp hhw ⊢
      simp only [hlb, hlp, hhw, and_self, and_false, false_and, decide_true, decide_false,
        Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        show (failure : Option Unit) = none from rfl, Option.bind_some, Option.bind_none,
        Option.map_some, Option.map_none, highBitsVecResidues_eq, packSignedResidues_eq,
        encodeHintBits_eq, encodeSignature]
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Computing the public-pair simulated attempt result `(point, signature)` (or `none` on abort)
from `(inp, d, c, z)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_simulateAttempt (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {d : α → FixedBytes (digestBytes s)}
    {c : α → Poly} {z : α → Fin s.params.ℓ → Poly}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hd : ComputableInPolyTime d input (encFixedBytes (digestBytes s)))
    (hc : ComputableInPolyTime c input encPoly)
    (hz : ComputableInPolyTime z input (encPolyVec s.params.ℓ)) :
    ComputableInPolyTime
      (fun x => if ResponseShort s.params (z x) then
        (finishSimulatedAttempt s.params 13 (hintLimit s) (inp x).pair (c x) (z x)).map fun tr =>
          (tr.commitment, encodeSignature s ⟨(d x).toList, tr.signature.z, tr.signature.h⟩)
        else none)
      input (encSilentOption (encProd (encIntVec s.params.k) Keccak.encByteStringLE)) := by
  have _ : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x => polyVecResidues (z x)) input encPolyVecResidues :=
    hz.of_enc_eq fun x => (encPolyVec_eq_polyVecResidues (z x)).symm
  have _ : ComputableInPolyTime (fun x => polyResidues (c x)) input (encList encNat) :=
    hc.of_enc_eq fun x => (encPoly_eq_polyResidues (c x)).symm
  have _ : ComputableInPolyTime (fun x => (d x).toList) input Keccak.encByteStringLE :=
    hd.of_enc_eq fun _ => rfl
  have _ := Cslib.computableInPolyTime_negacyclicMulResidues
  let keyOf (x : α) := sampleKeyResidues s.params (encodePublicKey (inp x).pair)
  let rOf (x : α) := verifierCommitmentResidues s.params (keyOf x).1 (keyOf x).2
    (polyVecResidues (z x)) (polyResidues (c x))
  let ct0Of (x : α) := (List.range s.params.k).map fun i =>
    negacyclicMulResidues s.params.n s.params.q (polyResidues (c x))
      ((publicKeyLowPartResidues s.params.q 13 (keyOf x).2).getD i [])
  have hr : ComputableInPolyTime rOf input encPolyVecResidues := by realize_ppt
  have hct0 : ComputableInPolyTime ct0Of input encPolyVecResidues := by polytime
  have hlow : ComputableInPolyTime (fun x => (rOf x).all fun poly => poly.all fun v =>
      decide (|(decomposeResidue s.params.q s.params.γ₂ v).2| <
        (s.params.γ₂ : ℤ) - s.params.β)) input encBool := by
    simp only [Int.abs_eq_natAbs]
    polytime
  have _ : ComputableInPolyTime (fun x => (ct0Of x).all fun poly => poly.all fun v =>
      decide (|valMinAbsResidue s.params.q v| < s.params.γ₂)) input encBool := by
    simp only [Int.abs_eq_natAbs]
    polytime
  have _ := cpt_hintMatrixResidues s hr hct0
  have hpair : ComputableInPolyTime (fun x =>
      some (highBitsVecResidues s.params (rOf x),
        (d x).toList ++ packSignedResidues s.params.q (s.params.γ₁.log2 + 1) s.params.γ₁
          (polyVecResidues (z x)) ++ encodeHintBits s (hintMatrixResidues s (rOf x) (ct0Of x))))
      input (encSilentOption (encProd encIntVecLists Keccak.encByteStringLE)) := by realize_ppt
  have hsim : ComputableInPolyTime
      (fun x => simulateAttemptResidues s (keyOf x).1 (keyOf x).2
        (polyVecResidues (z x)) (polyResidues (c x)) (d x).toList)
      input (encSilentOption (encProd encIntVecLists Keccak.encByteStringLE)) :=
    (ComputableInPolyTime.ite (by realize_ppt)
      (ComputableInPolyTime.ite hlow
        (ComputableInPolyTime.ite (by realize_ppt) hpair (.const none)) (.const none))
      (.const none)).of_enc_eq fun _ => rfl
  refine hsim.of_enc_eq fun x => ?_
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  dsimp only [keyOf]
  rw [sampleKeyResidues_encodePublicKey, simulateAttemptResidues_eq]
  by_cases hshort : ResponseShort s.params (z x)
  · simp only [hshort, ↓reduceIte]
    cases finishSimulatedAttempt s.params 13 (hintLimit s) (inp x).pair (c x) (z x) with
    | none => rfl
    | some tr =>
      simp only [Option.map_some, encSilentOption_some, encProd_apply, encIntVec_eq_intVecLists]
  · simp only [hshort, ↓reduceIte, encSilentOption_none]

/-! ### Algorithm 27 (`sigDecode`) and self-target witness extraction (`extractFull`) -/

/-- Native validity check for one packed Algorithm 21 hint row `[prev, cur)`. -/
private def unpackHintRowOk (ω : ℕ) (bytes : List Byte) (prev cur : ℕ) : Bool :=
  let row := (bytes.drop prev).take (cur - prev)
  decide (prev ≤ cur ∧ cur ≤ ω) &&
    ((List.range row.length).all fun a =>
      (List.range row.length).all fun b =>
        if a < b then decide ((row.getD a 0).val < (row.getD b 0).val) else true)

@[local fun_prop]
private theorem cpt_unpackHintRowOk (ω : ℕ) {α : Type} {input : α ↪ List Bool}
    {bytes : α → List Byte} {prev cur : α → ℕ}
    (hb : ComputableInPolyTime bytes input Keccak.encByteStringLE)
    (hp : ComputableInPolyTime prev input encUnary)
    (hc : ComputableInPolyTime cur input encUnary) :
    ComputableInPolyTime (fun x => unpackHintRowOk ω (bytes x) (prev x) (cur x)) input encBool := by
  unfold unpackHintRowOk
  polytime

/-- Native Algorithm 21 hint unpacking returning `Option (List (List Bool))` on raw byte lists. -/
private def unpackHintBits (s : Level) (bytes : List Byte) : Option (List (List Bool)) :=
  if bytes.length != hintLimit s + s.params.k then none
  else
    let ends : List ℕ := 0 :: (List.range s.params.k).map fun i =>
      (bytes.getD (hintLimit s + i) 0).val
    let rowsOk := (List.range s.params.k).all fun i =>
      unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)
    let lastEnd := ends.getD s.params.k 0
    let padOk := ((bytes.take (hintLimit s)).drop lastEnd).all fun b => b == 0
    if rowsOk && padOk then
      some <| (List.range s.params.k).map fun i =>
        let prev := ends.getD i 0
        let cur := ends.getD (i + 1) 0
        let row := (bytes.drop prev).take (cur - prev)
        (List.range s.params.n).map fun j => row.any fun b => b.val == j
    else none

@[local fun_prop]
private theorem cpt_unpackHintBits (s : Level) {α : Type} {input : α ↪ List Bool}
    {bytes : α → List Byte} (hb : ComputableInPolyTime bytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => unpackHintBits s (bytes x)) input
      (encSilentOption encCompressedHintVec) := by
  let endsOf (x : α) : List ℕ :=
    0 :: (List.range s.params.k).map fun i => ((bytes x).getD (hintLimit s + i) 0).val
  have _ : ComputableInPolyTime endsOf input (encList encUnary) := by realize_ppt
  have _ : ComputableInPolyTime (fun x => (List.range s.params.k).all fun i =>
      unpackHintRowOk (hintLimit s) (bytes x) ((endsOf x).getD i 0) ((endsOf x).getD (i + 1) 0))
      input encBool := by polytime
  have _ : ComputableInPolyTime (fun x => (List.range s.params.k).map fun i =>
      let prev := (endsOf x).getD i 0
      let cur := (endsOf x).getD (i + 1) 0
      let row := ((bytes x).drop prev).take (cur - prev)
      (List.range s.params.n).map fun j => row.any fun b => b.val == j)
      input encCompressedHintVec := by polytime
  unfold unpackHintBits
  change ComputableInPolyTime
    (fun x => if (bytes x).length != hintLimit s + s.params.k then none
      else if ((List.range s.params.k).all fun i =>
            unpackHintRowOk (hintLimit s) (bytes x) ((endsOf x).getD i 0)
              ((endsOf x).getD (i + 1) 0)) &&
          (((bytes x).take (hintLimit s)).drop ((endsOf x).getD s.params.k 0)).all
            (fun b => b == 0) then
        some <| (List.range s.params.k).map fun i =>
          let prev := (endsOf x).getD i 0
          let cur := (endsOf x).getD (i + 1) 0
          let row := ((bytes x).drop prev).take (cur - prev)
          (List.range s.params.n).map fun j => row.any fun b => b.val == j
      else none) _ _
  realize_ppt

private theorem unpackHintRowOk_eq (ω : ℕ) (bytes : List Byte) (prev cur : ℕ) :
    unpackHintRowOk ω bytes prev cur =
      decide (prev ≤ cur ∧ cur ≤ ω ∧ ((bytes.drop prev).take (cur - prev)).Pairwise (· < ·)) := by
  apply Bool.eq_iff_iff.mpr
  rw [unpackHintRowOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  set row := (bytes.drop prev).take (cur - prev)
  simp only [List.all_eq_true, List.mem_range, List.pairwise_iff_getElem]
  refine ⟨fun h a b ha hb hab => ?_, fun h a ha b hb => ?_⟩
  · simpa [hab, ha, hb, List.getD_eq_getElem?_getD, ← Fin.lt_def] using h a ha b hb
  · split_ifs with hab
    · simpa [ha, hb, List.getD_eq_getElem?_getD, ← Fin.lt_def] using h a b ha hb hab
    · rfl

private theorem unpackHintBits_eq (s : Level) (bytes : List Byte) :
    unpackHintBits s bytes = (unpackHint s bytes).map hintVecBits := by
  let ends : List ℕ := 0 :: (List.range s.params.k).map fun i =>
    (bytes.getD (hintLimit s + i) 0).val
  have hend (i : ℕ) (hi : i ≤ s.params.k) : ends.getD i 0 = hintEnd (hintLimit s) bytes i := by
    cases i with
    | zero => rfl
    | succ j => simp [ends, Nat.lt_of_succ_le hi, hintEnd]
  have hrowsEq :
      ((List.range s.params.k).all fun i =>
        unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)) =
      ((List.range s.params.k).all fun i =>
        decide (hintEnd (hintLimit s) bytes i ≤ hintEnd (hintLimit s) bytes (i + 1) ∧
          hintEnd (hintLimit s) bytes (i + 1) ≤ hintLimit s ∧
          (hintRow (hintLimit s) bytes i).Pairwise (· < ·))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    exact forall_congr' fun i => imp_congr_right fun hi => by
      rw [unpackHintRowOk_eq, hend i hi.le, hend (i + 1) hi, hintRow]
  unfold unpackHintBits unpackHint
  dsimp only
  by_cases hlen : bytes.length = hintLimit s + s.params.k
  · simp only [hlen, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]
    rw [show ((List.range s.params.k).all fun i =>
          unpackHintRowOk (hintLimit s) bytes (ends.getD i 0) (ends.getD (i + 1) 0)) = _ from
        hrowsEq,
      show ends.getD s.params.k 0 = _ from hend s.params.k le_rfl]
    split_ifs
    · simp only [Option.map_some, Option.some.injEq]
      refine map_range_eq_hintVecBits _ _ fun i j => ?_
      rw [List.contains_eq_mem, show (bytes.drop (ends.getD i.val 0)).take
          (ends.getD (i.val + 1) 0 - ends.getD i.val 0) = hintRow (hintLimit s) bytes i.val by
        rw [hend i.val i.isLt.le, hend (i.val + 1) i.isLt, hintRow]]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun ⟨b, hb, hbj⟩ => (Fin.ext hbj : b = j) ▸ hb, fun hm => ⟨j, hm, rfl⟩⟩
    · rfl
  · simp [hlen]

/-- Native Algorithm 27 signature decoding returning `(digestBytes, zResidues, hintBits)`. -/
private def sigDecodeResidues (s : Level) (bytes : List Byte) :
    Option (List Byte × List (List ℕ) × List (List Bool)) :=
  let width := s.params.γ₁.log2 + 1
  let hintOffset := digestBytes s + 32 * width * s.params.ℓ
  if bytes.length != hintOffset + hintLimit s + s.params.k then none
  else
    (unpackHintBits s (bytes.drop hintOffset)).elim none fun hints =>
      let bits := Keccak.bytesToBitsLE (bytes.drop (digestBytes s))
      let z := (List.range s.params.ℓ).map fun i =>
        (List.range s.params.n).map fun j =>
          let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
          ((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ) |>.toNat
      some (bytes.take (digestBytes s), z, hints)

@[local fun_prop]
private theorem cpt_sigDecodeResidues (s : Level) {α : Type} {input : α ↪ List Bool}
    {bytes : α → List Byte} (hb : ComputableInPolyTime bytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => sigDecodeResidues s (bytes x)) input
      (encSilentOption (encProd Keccak.encByteStringLE
        (encProd encPolyVecResidues encCompressedHintVec))) := by
  unfold sigDecodeResidues
  polytime

private theorem sigDecodeResidues_eq (s : Level) (bytes : List Byte) :
    sigDecodeResidues s bytes = (sigDecode s bytes).map fun σ =>
      (σ.digest, polyVecResidues σ.z, hintVecBits σ.h) := by
  unfold sigDecodeResidues sigDecode
  by_cases hlen : bytes.length =
      digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ + hintLimit s + s.params.k
  · simp only [hlen, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some, unpackHintBits_eq]
    cases unpackHint s (bytes.drop (digestBytes s + 32 * (s.params.γ₁.log2 + 1) * s.params.ℓ)) with
    | none => rfl
    | some hints =>
      simp only [Option.map_some, Option.elim_some, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq, true_and, and_true]
      refine List.ext_getElem (by simp [polyVecResidues]) fun i _ _ => ?_
      simp only [List.getElem_map, List.getElem_range, polyVecResidues, List.getElem_ofFn]
      refine List.ext_getElem (by simp only [polyResidues, List.length_map, List.length_range,
        List.length_ofFn]) fun j _ _ => ?_
      simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
        Vector.getElem_ofFn, unpackCoeff]
      simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat] using
        (ZMod.toNat_emod_eq_val (m := 8380417) ((s.params.γ₁ : ℤ) -
          (BitString.lsbValue (((Keccak.bytesToBitsLE (bytes.drop (digestBytes s))).drop
            ((s.params.γ₁.log2 + 1) * (256 * i + j))).take (s.params.γ₁.log2 + 1)) : ℤ)))
  · simp [hlen, guard]

/-- Pure classical extraction `extractFull` given the two base-SHAKE256 oracle replies:
`repBytes = H.h256.read (representativeInput tr (formattedMessage f)) 64` and
`ballBytes = H.h256.readBytes (f.signature.take (digestBytes s)) 221`. -/
@[expose] def extractFullFromReads (s : Level) (inp : PublicPairInput s) (f : Forgery)
    (repBytes ballBytes : List Byte) : Option (SelfTargetCandidate s.params) := do
  let σ ← sigDecode s f.signature
  let c ← sampleInBallBytes s ballBytes
  return candidate s inp.pair (Keccak.bytesToBitsLE repBytes) σ c

/-- When supplied the genuine `H.h256` reads for `f`, `extractFullFromReads` equals
`H.extractFull s inp.rho inp.pair.A inp.pair.t f`. -/
theorem extractFullFromReads_eq (s : Level) (H : Xofs) (inp : PublicPairInput s) (f : Forgery) :
    let pk := encodePublic s inp.rho.toList inp.pair.t
    let tr := H.h256.readBytes pk 64
    extractFullFromReads s inp f
      (H.h256.read (representativeInput tr (formattedMessage f)) 64)
      (H.h256.readBytes (f.signature.take (digestBytes s)) 221) =
      H.extractFull s inp.rho inp.pair.A inp.pair.t f := by
  unfold extractFullFromReads Xofs.extractFull Xofs.sampleInBall Xofs.messageRepresentative
    Xofs.representativeFromTr
  cases hs : sigDecode s f.signature with
  | none => rfl
  | some σ =>
    have hdig : f.signature.take (digestBytes s) = σ.digest := digest_of_sigDecode hs
    simp [hdig]

/-- Computing `extractFullFromReads` from `(inp, f, repBytes, ballBytes)` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extractFullFromReads (s : Level) {α : Type} {input : α ↪ List Bool}
    {inp : α → PublicPairInput s} {f : α → Forgery} {repBytes ballBytes : α → List Byte}
    (hinp : ComputableInPolyTime inp input (encPublicPairInput s))
    (hf : ComputableInPolyTime f input encForgery)
    (hrep : ComputableInPolyTime repBytes input Keccak.encByteStringLE)
    (hball : ComputableInPolyTime ballBytes input Keccak.encByteStringLE) :
    ComputableInPolyTime (fun x => extractFullFromReads s (inp x) (f x) (repBytes x) (ballBytes x))
      input (encSelfTargetCandidateOption s) := by
  have hsig : ComputableInPolyTime (fun x => sigDecodeResidues s (f x).signature) input
      (encSilentOption (encProd Keccak.encByteStringLE
        (encProd encPolyVecResidues encCompressedHintVec))) := by
    realize_ppt
  have hcRes : ComputableInPolyTime
      (fun x => (sampleInBallBytes s (ballBytes x)).map polyResidues) input
      (encSilentOption (encList encNat)) :=
    (computableInPolyTime_sampleInBallBytes s hball).of_enc_eq fun x => by
      cases sampleInBallBytes s (ballBytes x) with
      | none => rfl
      | some c => simp only [Option.map_some, encSilentOption_some, encPoly_eq_polyResidues]
  have _ : ComputableInPolyTime (fun x => encodePublicKey (inp x).pair) input encBits :=
    (by realize_ppt : ComputableInPolyTime (fun x => (inp x).pair) input
      (encFullPublicKey s)).of_enc_eq fun _ => rfl
  have hword : ComputableInPolyTime
      (fun x =>
        (sigDecodeResidues s (f x).signature).elim none fun sr =>
          ((sampleInBallBytes s (ballBytes x)).map polyResidues).elim none fun c =>
            let (A, t) := sampleKeyResidues s.params (encodePublicKey (inp x).pair)
            some (ofCompressedForgeryWord s.params 13 A t
              ⟨Keccak.bytesToBitsLE (repBytes x), sr.2.1, sr.2.2, c⟩))
      input (encSilentOption encBits) := by
    refine hsig.optionElimWithInput (.const none) ?_
    refine (hcRes.comp (.fst' .id')).optionElimWithInput (.const none) ?_
    realize_ppt
  exact hword.of_enc_eq fun x => by
    have : NeZero s.params.q := ⟨by cases s <;> decide⟩
    rw [sigDecodeResidues_eq]
    unfold extractFullFromReads
    cases hs : sigDecode s (f x).signature with
    | none => rfl
    | some σ =>
      cases hcb : sampleInBallBytes s (ballBytes x) with
      | none => rfl
      | some c =>
        simp only [Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, encSilentOption_some, encSelfTargetCandidate,
          Function.Embedding.coeFn_mk, candidate, sampleKeyResidues_encodePublicKey, encBits_apply]
        congr 1
        exact (ofCompressedForgeryWord_eq s.params 13 (inp x).pair
          (Keccak.bytesToBitsLE (repBytes x)) ⟨σ.z, σ.h, c⟩).symm

end Cslib.Crypto.MLDSA.FIPS204
