/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.MsgVector
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level BBS+ Vector Signatures and Strict PPT Certificates

This module wraps the algebraic BBS+ signature scheme in
`CslibFrontier.Crypto.Computational.BBSPlusSig` at the bit-string word level over pairing group
families (`DecodablePairingGroupFamily` for key generation and signing, and
`BiDecodablePairingGroupFamily` for verification):

* Group elements in `P.G₀.Carrier d` carry canonical bit-string encodings `P.decode₀` and
  polynomial-time membership tests `P.isElem₀`, while public keys also include a non-identity
  element `x • g₁` in `P.G₁.Carrier d` validated via `P.isElem₁ (d, xWord)` and
  `xWord != P.G₁.encode d 0`.
* `bbsVectorKeyGen`, `bbsVectorSign`, and `bbsVectorVerify` operate on canonical `encList encNat`
  message vectors encoding `Fin r → ZMod q`. Key generation remaps `x % q = 0` to `1` so every
  generated public key is non-identity.
* Strict-PPT and plain polynomial-time certificates (`isPPTOn_bbsVectorKeyGen`,
  `isPPTOn_bbsVectorSign`, `computableInPolyTime_bbsVectorVerify`) are proved alongside verification
  characterization (`bbsVectorVerify_encode_iff`) and completeness (`bbsVectorVerify_sign`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.toBBSParams`: pairing adapter to `Params`.
* `Cslib.Crypto.BBSPlusSig.GroupTripleWord`, `Cslib.Crypto.BBSPlusSig.PKPayloadWord`,
  `Cslib.Crypto.BBSPlusSig.SKPayloadWord`, `Cslib.Crypto.BBSPlusSig.SigPayloadWord`: word-level
  parameter-triple, key, and signature records with framing encodings (`encGroupTripleWord`,
  `encPKPayloadWord`, `encSKPayloadWord`, `encSigPayloadWord`).
* `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen`, `Cslib.Crypto.BBSPlusSig.bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify`: word-level BBS+ algorithms.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorKeyGen`,
  `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.computableInPolyTime_bbsVectorVerify`: efficiency certificates.
* `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen_eval_eq`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorSign_eval_eq`: probabilistic law characterizations.
* `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_encode_iff`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_xWord_valid`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_sign`: verification equivalence, public-key validation,
  and completeness.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing adapter and nonzero modular helper -/

/-- View a `PairingGroupFamily` at parameters `d` with `G₀` generators `(g₀, h₀, h)` as
`BBSPlusSig.Params`. -/
@[expose] def toBBSParams (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r where
  g₀ := g₀
  h₀ := h₀
  h := h
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Nonzero modular representative: maps `a` with `a % q = 0` to `1`, keeping all nonzero
residues modulo prime `q`. -/
private def nonzeroModOrOne (q a : ℕ) : ℕ :=
  if a % q == 0 then 1 else a % q

@[local fun_prop]
private theorem computableInPolyTime_nonzeroModOrOne {α : Type} {enc : α ↪ List Bool}
    {q a : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => nonzeroModOrOne (q x) (a x)) enc encNat := by
  unfold nonzeroModOrOne
  have hmod := ComputableInPolyTime.binary_mod' ha hq
  exact ComputableInPolyTime.ite_decide (hmod.beq (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 1) hmod

private theorem nonzeroModOrOne_cast {q : ℕ} [Fact q.Prime] (a : ℕ) :
    ((nonzeroModOrOne q a : ℕ) : ZMod q) = if (a : ZMod q) = 0 then 1 else (a : ZMod q) := by
  unfold nonzeroModOrOne
  have hmod0 : (a % q == 0) = true ↔ (a : ZMod q) = 0 := by
    rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  by_cases h0 : (a : ZMod q) = 0
  · simp only [h0, hmod0.mpr h0, ↓reduceIte, Nat.cast_one]
  · have h0' : (a % q == 0) = false := Bool.eq_false_iff.mpr fun h1 => h0 (hmod0.mp h1)
    simp only [h0, h0', Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod]

/-! ### Canonical word encodings and partial decoders -/

/-- Encoded `G₀` parameter triple `(g₀Word, h₀Word, hWords)` for BBS+ keys. -/
structure GroupTripleWord where
  /-- Encoded primary generator `g₀ ∈ G₀`. -/
  g₀Word : List Bool
  /-- Encoded blinding base `h₀ ∈ G₀`. -/
  h₀Word : List Bool
  /-- Encoded list of message bases `[h₁, …, h_r]` in `G₀`. -/
  hWords : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `GroupTripleWord`: `g₀Word` and `h₀Word` are self-delimitingly framed
via `encProd`, followed unframed by `hWords : List (List Bool)` (`encList encBits`). -/
enc_structure encGroupTripleWord : GroupTripleWord where
  g₀Word : encBits, h₀Word : encBits, hWords : (encList encBits)

/-- Word-level BBS+ public-key payload pairing `triple : GroupTripleWord` with `xWord = x • g₁`. -/
structure PKPayloadWord where
  /-- Encoded `G₀` parameter triple `(g₀, h₀, h)`. -/
  triple : GroupTripleWord
  /-- Encoded public key element `x • g₁` in `G₁`. -/
  xWord : List Bool
  deriving DecidableEq

/-- Bit-string encoding of `PKPayloadWord`: `triple` is framed via `encProd`, followed unframed by
`xWord` (`encBits`). -/
enc_structure encPKPayloadWord : PKPayloadWord where
  triple : encGroupTripleWord, xWord : encBits

/-- Word-level BBS+ secret-key payload pairing `triple : GroupTripleWord` with `xNat`. -/
structure SKPayloadWord where
  /-- Encoded `G₀` parameter triple `(g₀, h₀, h)`. -/
  triple : GroupTripleWord
  /-- Secret exponent `x` in `ℕ` (canonical keys satisfy `xNat < q`). -/
  xNat : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `SKPayloadWord`: `triple` is framed via `encProd`, followed unframed by
`xNat` (`encNat`). -/
enc_structure encSKPayloadWord : SKPayloadWord where
  triple : encGroupTripleWord, xNat : encNat

/-- Word-level BBS+ signature payload `(aWord, eNat, sNat)`. -/
structure SigPayloadWord where
  /-- Encoded signature group element `A ∈ G₀`. -/
  aWord : List Bool
  /-- Exponent scalar `e` in `ℕ` (canonical signatures satisfy `eNat < q`). -/
  eNat : ℕ
  /-- Randomization scalar `s` in `ℕ` (canonical signatures satisfy `sNat < q`). -/
  sNat : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `SigPayloadWord`: `aWord` and `eNat` are self-delimitingly framed via
`encProd`, followed unframed by `sNat` (`encNat`). -/
enc_structure encSigPayloadWord : SigPayloadWord where
  aWord : encBits, eNat : encNat, sNat : encNat

@[local fun_prop]
private theorem computableInPolyTime_partialDecoder_decode {α β : Type}
    {encIn : α ↪ List Bool} {enc : β ↪ List Bool} (D : PartialDecoder enc) {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => D.decode (w x)) encIn (encSilentOption enc) :=
  D.computable.comp hw

private def partialDecoderOfStruct {F S : Type} {encF : F ↪ List Bool} {encS : S ↪ List Bool}
    (raw : PartialDecoder encF) (toS : F → S) (ofS : S → F)
    (hleft : ∀ x, ofS (toS x) = x) (hright : ∀ s, toS (ofS s) = s)
    (henc : ∀ s, encS s = encF (ofS s)) : PartialDecoder encS where
  decode w := (raw.decode w).map toS
  decode_eq_some_iff w s := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [henc, hleft]
      exact (raw.decode_eq_some_iff w x).mp hx
    · intro h
      exact ⟨ofS s, (raw.decode_eq_some_iff w (ofS s)).mpr (henc s ▸ h), hright s⟩
  computable := raw.computable.of_enc_eq fun w => by
    cases h : raw.decode w with
    | none => rfl
    | some x => simp [encSilentOption_some, henc, hleft]

private def groupTripleDecoder : PartialDecoder encGroupTripleWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))))
    (fun (g₀W, h₀W, hWs) => ⟨g₀W, h₀W, hWs⟩) (fun t => (t.g₀Word, t.h₀Word, t.hWords))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Partial decoder for BBS+ public-key payload words. -/
def pkPayloadDecoder : PartialDecoder encPKPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.bits))
    (fun (triple, xW) => ⟨triple, xW⟩) (fun p => (p.triple, p.xWord))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private def skPayloadDecoder : PartialDecoder encSKPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.nat))
    (fun (triple, xN) => ⟨triple, xN⟩) (fun p => (p.triple, p.xNat))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Canonical strict partial decoder for BBS+ signature payloads `(aWord, eNat, sNat)`. -/
def sigPayloadDecoder : PartialDecoder encSigPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat)
        (PartialDecoder.ofDecoder Decoder.nat)))
    (fun (aW, eN, sN) => ⟨aW, eN, sN⟩) (fun s => (s.aWord, s.eNat, s.sNat))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Bounded `G₀` linear combination helper -/

private theorem addScaledList_msgCommit (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    P.G₀.addScaledList d (r + 1) (P.G₀.encode d g₀)
        (s.val :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i)) =
      P.G₀.encode d (msgCommit (toBBSParams P d r g₀ h₀ h) s m) := by
  have hstep :
      P.G₀.add (d, P.G₀.encode d g₀, P.G₀.smul (d, s.val, P.G₀.encode d h₀)) =
        P.G₀.encode d (g₀ + s • h₀) := by
    rw [P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode]
  simp only [PrimeOrderGroupFamily.addScaledList, List.headD_cons, List.tail_cons, hstep]
  exact P.G₀.addScaledList_ofFn d r (g₀ + s • h₀) m h

/-! ### Word-level BBS+ key generation, signing, and verification -/

/-- Map scalar exponents `cs` into encoded `P.G₀` elements `c • g₀`. -/
private def mkG₀WordsFromList (P : PairingGroupFamily) (d : P.G₀.Desc) (cs : List ℕ) :
    List (List Bool) :=
  cs.map fun c => P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d))

@[local fun_prop]
private theorem computableInPolyTime_mkG₀WordsFromList (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {cs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hcs : ComputableInPolyTime cs enc (encList encNat)) :
    ComputableInPolyTime (fun x => mkG₀WordsFromList P (d x) (cs x)) enc (encList encBits) := by
  realize_ppt [mkG₀WordsFromList]

/-- Deterministic postprocessing turning sampled key-generation exponents `zs` into `(pkWord,
skWord)`, remapping `x % q = 0` to `1` so the issuer public key `x • g₁` is always non-identity. -/
private def bbsKeyGenFinish (P : PairingGroupFamily) (d : P.G₀.Desc)
    (zs : List ℕ) : List Bool × List Bool :=
  let q := P.G₀.order d
  let g₀Gen := P.G₀.encode d (P.G₀.generator d)
  let a₀ := zs.headD 0
  let b₀ := zs.tail.headD 0
  let x := nonzeroModOrOne q (zs.tail.tail.headD 0)
  let cs := zs.tail.tail.tail
  let triple : GroupTripleWord :=
    ⟨P.G₀.smul (d, a₀, g₀Gen), P.G₀.smul (d, b₀, g₀Gen), mkG₀WordsFromList P d cs⟩
  let xWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (encPKPayloadWord ⟨triple, xWord⟩, encSKPayloadWord ⟨triple, x % q⟩)

/-- Sample BBS+ public parameters `(g₀, h₀, h)` in `P.G₀` and nonzero secret key `x` (`pk = x • g₁`,
remapping `xRaw % q = 0` to `1`), then encode `(pkWord, skWord)`. -/
noncomputable def bbsVectorKeyGen (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P.toPairingGroupFamily d (List.ofFn zs)) <$>
    OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)

private theorem computableInPolyTime_bbsKeyGenFinish (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {zs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hzs : ComputableInPolyTime zs enc (encList encNat)) :
    ComputableInPolyTime (fun x => bbsKeyGenFinish P (d x) (zs x))
      enc (encProd encBits encBits) := by
  realize_ppt [bbsKeyGenFinish]

private theorem bbsKeyGenFinish_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (zs : Fin (r + 3) → ℕ) :
    bbsKeyGenFinish P d (List.ofFn zs) =
      let q := P.G₀.order d
      let x : ZMod q := if (zs 2 : ZMod q) = 0 then 1 else (zs 2 : ZMod q)
      let triple : GroupTripleWord :=
        ⟨P.G₀.encode d ((zs 0 : ZMod q) • P.G₀.generator d),
         P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
         List.ofFn fun i : Fin r =>
           P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)⟩
      (encPKPayloadWord ⟨triple, P.G₁.encode d (x • P.G₁.generator d)⟩,
        encSKPayloadWord ⟨triple, x.val⟩) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have h0 : (List.ofFn zs).headD 0 = zs 0 := by rw [List.ofFn_succ]; rfl
  have ht1 : (List.ofFn zs).tail = List.ofFn fun i : Fin (r + 2) => zs i.succ := by
    rw [List.ofFn_succ, List.tail_cons]
  have h1 : (List.ofFn zs).tail.headD 0 = zs 1 := by
    rw [ht1, List.ofFn_succ]; rfl
  have ht2 : (List.ofFn zs).tail.tail = List.ofFn fun i : Fin (r + 1) => zs i.succ.succ := by
    rw [ht1, List.ofFn_succ, List.tail_cons]
  have h2 : (List.ofFn zs).tail.tail.headD 0 = zs 2 := by
    rw [ht2, List.ofFn_succ]; rfl
  have ht3 : (List.ofFn zs).tail.tail.tail =
      List.ofFn fun i : Fin r => zs ⟨i.val + 3, by omega⟩ := by
    rw [ht2, List.ofFn_succ, List.tail_cons]
    congr 1
  have hxMod : nonzeroModOrOne (P.G₀.order d) (zs 2) % P.G₀.order d =
      (if (zs 2 : ZMod (P.G₀.order d)) = 0 then (1 : ZMod (P.G₀.order d))
        else (zs 2 : ZMod (P.G₀.order d))).val := by
    rw [← ZMod.val_natCast, nonzeroModOrOne_cast]
  simp only [bbsKeyGenFinish, mkG₀WordsFromList, h0, h1, h2, ht3, List.map_ofFn,
    P.G₀.smul_encode, P.G₁.smul_encode, nonzeroModOrOne_cast, hxMod, Function.comp_def]

/-- Exact law characterization of `bbsVectorKeyGen` in terms of `r + 3` raw exponent samples. -/
theorem bbsVectorKeyGen_eval_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r n : ℕ) :
    ProbComp.eval (bbsVectorKeyGen P d r n) =
      (Probability.PMF.piFin (fun _ : Fin (r + 3) => ProbComp.eval (P.G₀.sampleExp n d))).map
        fun zs =>
          let q := P.G₀.order d
          let x : ZMod q := if (zs 2 : ZMod q) = 0 then 1 else (zs 2 : ZMod q)
          let triple : GroupTripleWord :=
            ⟨P.G₀.encode d ((zs 0 : ZMod q) • P.G₀.generator d),
             P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
             List.ofFn fun i : Fin r =>
               P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)⟩
          (encPKPayloadWord ⟨triple, P.G₁.encode d (x • P.G₁.generator d)⟩,
           encSKPayloadWord ⟨triple, x.val⟩) := by
  simp only [bbsVectorKeyGen, ProbComp.eval_map, OracleComp.replicateFin_eq_pi,
    ProbComp.eval_pi_eq_piFin]
  exact congrArg (fun fn => (Probability.PMF.piFin _).map fn)
    (funext fun zs => bbsKeyGenFinish_ofFn P.toPairingGroupFamily d r zs)

private theorem isPPTOn_bbsKeyGenTuple (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)
      (fun p : ℕ × P.G₀.Desc => OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)) :=
  IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)) (r + 3)

private theorem computableInPolyTime_bbsKeyGenWrap (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) =>
        bbsKeyGenFinish P pair.1.2 (List.ofFn pair.2))
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat))
      (encProd encBits encBits) := by
  have hl : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => List.ofFn pair.2)
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)) (encList encNat) :=
    (ComputableInPolyTime.snd (encProd encUnary P.G₀.encDesc)
      (encFinFn (r + 3) encNat)).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => pair.1.2)
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)) P.G₀.encDesc := by
    polytime
  exact computableInPolyTime_bbsKeyGenFinish P hd hl

private theorem isPPTOn_bbsKeyGenAux (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc =>
        (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P p.2 (List.ofFn zs)) <$>
          OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)) := by
  have hcomp : IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits) fun p => do
      let zs ← OracleComp.replicateFin (r + 3) (P.G₀.sampleExp p.1 p.2)
      return bbsKeyGenFinish P p.2 (List.ofFn zs) :=
    (isPPTOn_bbsKeyGenTuple P r).bind_with (computableInPolyTime_bbsKeyGenWrap P r).isPPTOn
  exact hcomp.congr fun p => by simp [bind_pure_comp]

/-- Uniform strict-PPT certificate for `bbsVectorKeyGen` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem isPPTOn_bbsVectorKeyGen (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc => bbsVectorKeyGen P p.2 r p.1) :=
  isPPTOn_bbsKeyGenAux P.toPairingGroupFamily r

/-- Word-level BBS+ signing on canonical `r`-message vectors. Returns `[]` on malformed secret keys
or messages. Remaps `(x + eRaw) % q = 0` to `1` modulo `q` (introducing a `1 / q` bias relative
to uniform `e`, avoiding `x + e = 0` while keeping every step total strict-PPT). -/
noncomputable def bbsVectorSign (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool) : ProbComp (List Bool) := do
  match skPayloadDecoder.decode skWord, natListDecoder.decode msgWord with
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xNat⟩, some mNats =>
    let q := P.G₀.order d
    if P.isElem₀ (d, g₀Word) && P.isElem₀ (d, h₀Word) && (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w)) && (mNats.length == r) &&
        mNats.all (· < q) then
      let eRaw ← P.G₀.sampleExp n d
      let sRaw ← P.G₀.sampleExp n d
      let eNat := (nonzeroModOrOne q (xNat + eRaw) + (q - xNat % q)) % q
      let sNat := sRaw % q
      let commitWord := P.G₀.addScaledList d (r + 1) g₀Word (sNat :: mNats) (h₀Word :: hWords)
      let invExp := BinaryGcd.modInv ((xNat + eNat) % q) q
      let aWord := P.G₀.smul (d, invExp, commitWord)
      return encSigPayloadWord ⟨aWord, eNat, sNat⟩
    else
      return []
  | _, _ => return []

/-- Uniform strict-PPT certificate for `bbsVectorSign` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem isPPTOn_bbsVectorSign (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        bbsVectorSign P p.1 p.2.1 r p.2.2.1 p.2.2.2) := by
  realize_ppt [bbsVectorSign]

/-- Deterministic word-level BBS+ verification on canonical `r`-message vectors over a
`BiDecodablePairingGroupFamily`. Validates canonical `G₀` membership (`P.isElem₀`) for `g₀Word`,
`h₀Word`, `hWords`, and `aWord`, canonical non-identity `G₁` membership
(`P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0)`) for the issuer public key `xWord`, and
canonical scalar bounds `< q`. -/
def bbsVectorVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) : Bool :=
  match pkPayloadDecoder.decode pkWord, natListDecoder.decode msgWord,
      sigPayloadDecoder.decode sigWord with
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xWord⟩, some mNats, some ⟨aWord, eNat, sNat⟩ =>
    let q := P.G₀.order d
    if P.isElem₀ (d, g₀Word) && P.isElem₀ (d, h₀Word) && (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w)) &&
        P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0) &&
        (mNats.length == r) && mNats.all (· < q) &&
        P.isElem₀ (d, aWord) && (eNat < q) && (sNat < q) then
      let commitWord := P.G₀.addScaledList d (r + 1) g₀Word (sNat :: mNats) (h₀Word :: hWords)
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      let rhsPK := P.G₁.add (d, xWord, P.G₁.smul (d, eNat, g₁Word))
      P.pairEncoded (d, aWord, rhsPK) == P.pairEncoded (d, commitWord, g₁Word)
    else false
  | _, _, _ => false

/-- Polynomial-time certificate for `bbsVectorVerify` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem computableInPolyTime_bbsVectorVerify
    (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        bbsVectorVerify P p.1 r p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  realize_ppt [bbsVectorVerify, bne]

/-! ### Completeness and verification equivalence -/

/-- Word-level verification on canonically encoded public key, `r`-message vector, and signature
agrees with non-identity `pk ≠ 0` together with algebraic `BBSPlusSig.Verify`. -/
theorem bbsVectorVerify_encode_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (m : Fin r → ZMod (P.G₀.order d)) (sig : Sig (P.G₀.Carrier d) (P.G₀.order d)) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let sigWord := encSigPayloadWord ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ↔
      pk ≠ 0 ∧ Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk m sig := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkWord sigWord
  have hpkDec : pkPayloadDecoder.decode pkWord =
      some ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d pk⟩ := pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  have hsigDec : sigPayloadDecoder.decode sigWord =
      some ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩ := sigPayloadDecoder.decode_enc _
  have hallM := list_ofFn_zmodVal_all_lt m
  have his : ∀ x : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d x) = true :=
    fun x => P.toDecodableG₀.isElem_encode d x
  have his₁ : P.isElem₁ (d, P.G₁.encode d pk) = true := P.G₁Dec.isElem_encode d pk
  have hallH : (List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
      (fun w => P.isElem₀ (d, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact his (h i)
  have hcomm := addScaledList_msgCommit P.toPairingGroupFamily d r g₀ h₀ h sig.s m
  have hrhs : P.G₁.add (d, P.G₁.encode d pk,
      P.G₁.smul (d, sig.e.val, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.encode d (pk + sig.e • P.G₁.generator d) := by
    rw [P.G₁.smul_encode, ZMod.natCast_zmod_val, P.G₁.add_encode]
  by_cases hpk : pk = 0
  · subst hpk
    simp only [bbsVectorVerify, hpkDec, hmDec, hsigDec, his, his₁, bne_self_eq_false,
      List.length_ofFn, beq_self_eq_true, hallH, hallM, ZMod.val_lt, decide_true, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
  · have hne : (P.G₁.encode d pk != P.G₁.encode d 0) = true :=
      bne_iff_ne.mpr ((P.G₁.encode_injective d).ne hpk)
    simp only [bbsVectorVerify, hpkDec, hmDec, hsigDec, his, his₁, hne, List.length_ofFn,
      beq_self_eq_true, hallH, hallM, ZMod.val_lt, decide_true, Bool.true_and, ↓reduceIte,
      hcomm, hrhs, P.pairEncoded_encode, beq_iff_eq, (P.GT.encode_injective d).eq_iff, hpk, ne_eq,
      not_false_eq_true, true_and]
    rfl

/-- Any accepting `bbsVectorVerify` call validates that `pkWord` decodes to a `PKPayloadWord` whose
`G₁` public-key word `pk.xWord` is a canonical non-identity group encoding
(`P.isElem₁ (d, pk.xWord) = true` and `pk.xWord = P.G₁.encode d pk₁` with `pk₁ ≠ 0`). -/
theorem bbsVectorVerify_xWord_valid (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r pkWord msgWord sigWord = true) :
    ∃ (pk : PKPayloadWord) (pk₁ : P.G₁.Carrier d),
      pkWord = encPKPayloadWord pk ∧
        pk.xWord = P.G₁.encode d pk₁ ∧
        P.isElem₁ (d, pk.xWord) = true ∧
        pk₁ ≠ 0 := by
  dsimp only [bbsVectorVerify] at hver
  cases hpk : pkPayloadDecoder.decode pkWord with
  | none => simp [hpk] at hver
  | some pk =>
    cases hm : natListDecoder.decode msgWord with
    | none => simp [hpk, hm] at hver
    | some mNats =>
      cases hsig : sigPayloadDecoder.decode sigWord with
      | none => simp [hpk, hm, hsig] at hver
      | some sigVal =>
        simp only [hpk, hm, hsig] at hver
        split_ifs at hver with hok
        simp only [Bool.and_eq_true, bne_iff_ne] at hok
        have his₁ : P.isElem₁ (d, pk.xWord) = true := hok.1.1.1.1.1.1.2
        have hne₁ : pk.xWord ≠ P.G₁.encode d 0 := hok.1.1.1.1.1.2
        cases hdec : P.decode₁ d pk.xWord with
        | none =>
          simp [BiDecodablePairingGroupFamily.isElem₁, DecodablePrimeOrderGroupFamily.isElem,
            BiDecodablePairingGroupFamily.G₁Dec, hdec] at his₁
        | some pk₁ =>
          have hxW : pk.xWord = P.G₁.encode d pk₁ := P.encode₁_eq_of_decode₁_eq_some hdec
          have hpkNe : pk₁ ≠ 0 := fun h0 => hne₁ (hxW.trans (congrArg (P.G₁.encode d) h0))
          exact ⟨pk, pk₁, ((pkPayloadDecoder.decode_eq_some_iff pkWord pk).mp hpk).symm,
            hxW, his₁, hpkNe⟩

/-- Extract decoded message vector, group element, non-identity public-key witness, and scalars
from a valid word-level verification check. -/
theorem bbsVectorVerify_unpack (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d)
    (msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r
      (encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk₁⟩)
      msgWord sigWord = true) :
    ∃ (m : Fin r → ZMod (P.G₀.order d)) (a : P.G₀.Carrier d) (e s : ZMod (P.G₀.order d)),
      msgWord = encodeMsgVector m ∧
        sigWord = encSigPayloadWord ⟨P.G₀.encode d a, e.val, s.val⟩ ∧
        pk₁ ≠ 0 ∧
        Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk₁ m ⟨a, e, s⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hver0 := hver
  dsimp only [bbsVectorVerify] at hver0
  rw [pkPayloadDecoder.decode_enc] at hver0
  cases hm : natListDecoder.decode msgWord with
  | none => simp [hm] at hver0
  | some mNats =>
    cases hsig : sigPayloadDecoder.decode sigWord with
    | none => simp [hm, hsig] at hver0
    | some sigVal =>
      rcases sigVal with ⟨aWord, eNat, sNat⟩
      simp only [hm, hsig] at hver0
      split_ifs at hver0 with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
      have hmLen : mNats.length = r := hok.1.1.1.1.2
      have hmLt : ∀ v ∈ mNats, v < q := hok.1.1.1.2
      have haElem : P.isElem₀ (d, aWord) = true := hok.1.1.2
      have heLt : eNat < q := hok.1.2
      have hsLt : sNat < q := hok.2
      cases hdec : P.decode₀ d aWord with
      | none => simp [DecodablePairingGroupFamily.isElem₀,
          DecodablePrimeOrderGroupFamily.isElem, DecodablePairingGroupFamily.toDecodableG₀,
          hdec] at haElem
      | some a =>
        have haW : aWord = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some hdec
        let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
        have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
          List.ext_getElem (by simp [hmLen]) fun i hi1 _ => by
            have hiLt := hmLt mNats[i] (List.getElem_mem hi1)
            simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt hiLt, List.getD_eq_getElem?_getD, hi1]
        have hmEnc : msgWord = encodeMsgVector m := by
          have hdecM := ((natListDecoder.decode_eq_some_iff msgWord mNats).mp hm).symm
          rw [hdecM, hmList]
          rfl
        let e : ZMod q := (eNat : ZMod q)
        let s : ZMod q := (sNat : ZMod q)
        have heVal : e.val = eNat := by simp [e, ZMod.val_natCast, Nat.mod_eq_of_lt heLt]
        have hsVal : s.val = sNat := by simp [s, ZMod.val_natCast, Nat.mod_eq_of_lt hsLt]
        have hsigEnc : sigWord = encSigPayloadWord ⟨P.G₀.encode d a, e.val, s.val⟩ := by
          rw [← haW, heVal, hsVal]
          exact ((sigPayloadDecoder.decode_eq_some_iff sigWord _).mp hsig).symm
        rw [hmEnc, hsigEnc] at hver
        have ⟨hpkNe, hverify⟩ := (bbsVectorVerify_encode_iff P d r g₀ h₀ h pk₁ m ⟨a, e, s⟩).mp hver
        exact ⟨m, a, e, s, hmEnc, hsigEnc, hpkNe, hverify⟩

private theorem bbsVectorSign_word_cast_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) (eRaw sRaw : ℕ) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let eNat := (nonzeroModOrOne q (x.val + eRaw) + (q - x.val % q)) % q
    let sNat := sRaw % q
    let e : ZMod q := (if (eRaw : ZMod q) + x = 0 then 1 else (eRaw : ZMod q) + x) - x
    encSigPayloadWord ⟨P.G₀.smul (d, BinaryGcd.modInv ((x.val + eNat) % q) q,
      P.G₀.addScaledList d (r + 1) (P.G₀.encode d g₀) (sNat :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i))), eNat, sNat⟩ =
      encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
        e.val, ((sRaw : ZMod q)).val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params eNat sNat e
  have hqPos : 0 < q := hprime.elim.pos
  have hsum : (((x.val + eRaw) : ℕ) : ZMod q) = (eRaw : ZMod q) + x := by
    push_cast; rw [ZMod.natCast_zmod_val, add_comm]
  have hnz : ((nonzeroModOrOne q (x.val + eRaw) : ℕ) : ZMod q) =
      if (eRaw : ZMod q) + x = 0 then 1 else (eRaw : ZMod q) + x := by
    rw [nonzeroModOrOne_cast, hsum]
  have heCast : (eNat : ZMod q) = e := by
    dsimp only [eNat, e]
    rw [ZMod.natCast_mod, Nat.cast_add, hnz, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val,
      sub_eq_add_neg]
  have heVal : eNat = e.val := by
    rw [← heCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqPos)]
  have hxeNE : x + e ≠ 0 := by
    dsimp only [e]; split_ifs with hz
    · simp
    · simpa [add_sub_cancel, add_comm] using hz
  have hxMod : ((x.val + eNat) % q : ℕ) ≠ 0 := fun h0 => by
    apply hxeNE
    have h1 := (ZMod.natCast_eq_zero_iff (x.val + eNat) q).mpr (Nat.dvd_of_mod_eq_zero h0)
    push_cast at h1; rwa [ZMod.natCast_zmod_val, heCast] at h1
  have hcop : Nat.Coprime ((x.val + eNat) % q) q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hxMod) (Nat.mod_lt _ hqPos))).symm
  have hinv : ((BinaryGcd.modInv ((x.val + eNat) % q) q : ℕ) : ZMod q) = (x + e)⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hqPos hcop, ZMod.natCast_zmod_val, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_zmod_val, heCast]
  have hsVal : sNat = ((sRaw : ZMod q)).val := by simp [sNat, ZMod.val_natCast]
  have hcomm := addScaledList_msgCommit P.toPairingGroupFamily d r g₀ h₀ h (sRaw : ZMod q) m
  rw [← hsVal] at hcomm
  rw [hcomm, P.G₀.smul_encode, hinv, heVal, hsVal]
  rfl

/-- Exact probabilistic law characterization of `bbsVectorSign` on well-formed secret keys and
encoded `r`-message vectors. -/
theorem bbsVectorSign_eval_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let skWord := encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩
    ProbComp.eval (bbsVectorSign P n d r skWord (encodeMsgVector m)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun z =>
        (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
          let e := (if z + x = 0 then 1 else z + x) - x
          encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, ((sRaw : ZMod q)).val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q params skWord
  have hallM := list_ofFn_zmodVal_all_lt m
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  dsimp only [bbsVectorSign]
  rw [skPayloadDecoder.decode_enc, hmDec]
  dsimp only
  have hcond : (P.isElem₀ (d, P.G₀.encode d g₀) && P.isElem₀ (d, P.G₀.encode d h₀) &&
      ((List.ofFn fun i => P.G₀.encode d (h i)).length == r) &&
      (List.ofFn fun i => P.G₀.encode d (h i)).all (fun w => P.isElem₀ (d, w)) &&
      ((List.ofFn fun i : Fin r => (m i).val).length == r) &&
      (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d)) = true := by
    simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode, hallM]
  rw [hcond]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map]
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun eRaw => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
  exact congrArg PMF.pure (bbsVectorSign_word_cast_eq P d r g₀ h₀ h x m eRaw sRaw)

private theorem bbsVectorSign_canonical_extract (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (bbsVectorSign P n d r
      (encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩)
      (encodeMsgVector m))).support) :
    ∃ e s : ZMod (P.G₀.order d), x + e ≠ 0 ∧
      let sig := signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s
      sigWord = encSigPayloadWord ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  rw [bbsVectorSign_eval_eq] at hsig
  supp_cases hsig with ⟨z, -, sRaw, -, rfl⟩
  refine ⟨(if z + x = 0 then 1 else z + x) - x, (sRaw : ZMod q), ?_, rfl⟩
  split_ifs with h0
  · rw [add_sub_cancel]
    exact one_ne_zero
  · simpa [add_comm] using h0

/-- Completeness of word-level BBS+ signatures: every signature in the support of `bbsVectorSign`
for a key pair in the support of `bbsVectorKeyGen` passes `bbsVectorVerify`. -/
theorem bbsVectorVerify_sign (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈
      (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈
      (ProbComp.eval (bbsVectorSign P.toDecodablePairingGroupFamily n d r skWord
        (encodeMsgVector m))).support) :
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [bbsVectorKeyGen_eval_eq] at hkeys
  simp only [PMF.mem_support_map_iff] at hkeys
  obtain ⟨zs, _, hpairEq⟩ := hkeys
  rcases hpairEq with ⟨rfl, rfl⟩
  let q := P.G₀.order d
  let x : ZMod q := if (zs 2 : ZMod q) = 0 then 1 else (zs 2 : ZMod q)
  have hx0 : x ≠ 0 := by
    dsimp only [x]
    split_ifs with h0
    · exact one_ne_zero
    · exact h0
  have hpk0 : x • P.G₁.generator d ≠ 0 := fun h =>
    hx0 (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h))
  let g₀ := (zs 0 : ZMod q) • P.G₀.generator d
  let h₀ := (zs 1 : ZMod q) • P.G₀.generator d
  let h : Fin r → P.G₀.Carrier d :=
    fun i => (zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d
  obtain ⟨e, s, hxe, hsigEq⟩ :=
    bbsVectorSign_canonical_extract P.toDecodablePairingGroupFamily n d r g₀ h₀ h x m hsig
  rw [hsigEq]
  exact (bbsVectorVerify_encode_iff P d r g₀ h₀ h (x • P.G₁.generator d) m
    (signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s)).mpr
    ⟨hpk0, verify_signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s hxe⟩

section ConcreteChecks

private example : nonzeroModOrOne 7 0 = 1 ∧ nonzeroModOrOne 7 7 = 1 ∧
    nonzeroModOrOne 7 4 = 4 := by
  decide

end ConcreteChecks

end Cslib.Crypto.BBSPlusSig
