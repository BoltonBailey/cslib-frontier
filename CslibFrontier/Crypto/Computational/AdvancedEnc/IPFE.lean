/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
meta import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# DDH-based Inner-Product Functional Encryption (`IPFE`)

Library-original formulation inspired by Abdalla–Bourse–De Caro–Pointcheval (PKC 2015) of a 1-slot
DDH-based Inner-Product Functional Encryption scheme over any `PrimeOrderGroupFamily`, building
directly on the selective functional-encryption games in
`CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption`.

## Main definitions & results

* `IPFEMpk`, `IPFEMsk`, `IPFESk`, `IPFECiphertext`, `ipfeSetup`, `ipfeKeyGen`, `ipfeEncrypt`,
  `ipfeDecryptWord`, `ipfeDecryptWord_eq_some_iff`, `ipfeFE`, `ipfeFunctionality`,
  `ipfeFE_correct`: strict-PPT scheme algorithms, validated word-level decryption over
  `DecodablePrimeOrderGroupFamily` rejecting length mismatches and non-subgroup words with `none`,
  and exact algebraic correctness recovering `some (F.encode d (⟨y, x⟩ • g))`.
* `ipfeSelectiveGame`, `IPFESelectiveINDCPA`: selective IND-CPA game over `PrimeOrderGroupFamily`.
* `ipfeToDDHDistinguisher`, `isPPT_ipfeToDDHDistinguisher`, `advantage_ipfeSelectiveGame_le`,
  `DDH.ipfe_selectiveINDCPA`: concrete and asymptotic uniform strict-PPT selective IND-CPA
  reduction from `PrimeOrderGroupFamily.DDH`.
* Negative attacks and non-vacuity witnesses: `leakyIPFESelectiveGame`, `leakyIPFEAdversary`,
  `isPPT_leakyIPFEAdversary`, `leakyIPFE_selective_advantage_eq_one`, `ipfeConstGroupAdversary`,
  `isPPT_ipfeConstGroupAdversary`, `ipfeConstGroup_advantage_eq_one`,
  `not_ipfeSelectiveINDCPA_const`, `ipfe_nondegenerate_q7_witness`, `ipfeConcreteSlack_lt_one`.

## References

* [M. Abdalla, F. Bourse, A. De Caro, D. Pointcheval, *Simple Functional Encryption Schemes for
  Inner Products*][AbdallaBourseDeCaroPointcheval2015] (PKC 2015; bibliographic background; exact
  section/page locators not verified in this formalization).
-/

public section

namespace Cslib.Crypto.AdvancedEnc

open Probability Turing.MultiTapeTM
open scoped NNReal PrimeOrderGroupFamily

/-! ### Inner-Product Functional Encryption (`IPFE`) over `PrimeOrderGroupFamily` -/

/-- Master public key of DDH-based Inner-Product Functional Encryption: public group description
`desc`, vector dimension `dim` (unary), and encoded elements `[s₀ • g, …, s_{ℓ-1} • g]`. -/
structure IPFEMpk (F : PrimeOrderGroupFamily) where
  /-- Public group parameters selecting the prime-order group. -/
  desc : F.Desc
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Encoded public-key group elements `[s₀ • g, …, s_{ℓ-1} • g]`. -/
  pkWords : List (List Bool)

/-- Bit-string encoding of `IPFEMpk F` with `dim` in unary (`encUnary`). -/
enc_structure encIPFEMpk (F : PrimeOrderGroupFamily) : IPFEMpk F where
  desc : F.encDesc,
  dim : encUnary,
  pkWords : (encList encBits)

/-- Master secret key of DDH-based IPFE: dimension `dim` and secret exponent vector `skExps`. -/
structure IPFEMsk where
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Secret exponent vector `[s₀, …, s_{ℓ-1}]`. -/
  skExps : List ℕ

/-- Bit-string encoding of `IPFEMsk` with `dim` in unary and `skExps` in binary. -/
enc_structure encIPFEMsk : IPFEMsk where
  dim : encUnary,
  skExps : (encList encNat)

/-- Function secret key of DDH-based IPFE: weight vector `vec = y` paired with `⟨y, s⟩ mod q`. -/
structure IPFESk where
  /-- Weight vector `y` of length `ℓ`. -/
  vec : List ℕ
  /-- Inner-product scalar `⟨y, s⟩ mod q`. -/
  skScalar : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPFESk`. -/
enc_structure encIPFESk : IPFESk where
  vec : (encList encNat),
  skScalar : encNat

/-- Ciphertext of DDH-based IPFE: ephemeral `c0Word = r • g` and coordinate ciphertexts `cWords`. -/
structure IPFECiphertext where
  /-- Ephemeral element `r • g`. -/
  c0Word : List Bool
  /-- Coordinate ciphertexts `[r • mpk_i + x_i • g]`. -/
  cWords : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `IPFECiphertext`. -/
enc_structure encIPFECiphertext : IPFECiphertext where
  c0Word : encBits,
  cWords : (encList encBits)

/-- Decode a canonical `List ℕ` vector word of exact length `ℓ`. -/
@[expose] def decodeIPFEVec (ℓ : ℕ) (w : List Bool) : Option (List ℕ) :=
  ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode w).elim none fun v =>
    if decide (v.length = ℓ) then some v else none

/-- Characterization of `decodeIPFEVec ℓ w = some v`. -/
@[scoped grind =]
theorem decodeIPFEVec_eq_some_iff {ℓ : ℕ} {w : List Bool} {v : List ℕ} :
    decodeIPFEVec ℓ w = some v ↔ encList encNat v = w ∧ v.length = ℓ := by
  let dec : PartialDecoder (encList encNat) :=
    PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)
  change (dec.decode w).elim none (fun u => if decide (u.length = ℓ) then some u else none) =
    some v ↔ _
  cases h : dec.decode w with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff, not_and]
    intro heq
    rw [dec.decode_eq_none_iff] at h
    exact (h ⟨v, heq⟩).elim
  | some u =>
    have hu : encList encNat u = w := (dec.decode_eq_some_iff w u).mp h
    simp only [Option.elim_some]
    split_ifs with hlen
    · simp only [decide_eq_true_eq] at hlen
      exact ⟨fun hv => by
        cases hv
        exact ⟨hu, hlen⟩,
        fun ⟨hw, _⟩ => congrArg some ((encList encNat).injective (hu.trans hw.symm))⟩
    · simp only [false_iff]
      rintro ⟨hw, hvl⟩
      have hueq : u = v := (encList encNat).injective (hu.trans hw.symm)
      exact hlen (decide_eq_true (hueq ▸ hvl))

/-- Round-trip of `decodeIPFEVec` on a valid vector of length `ℓ`. -/
@[simp, scoped grind =]
theorem decodeIPFEVec_encList {ℓ : ℕ} {v : List ℕ} (hv : v.length = ℓ) :
    decodeIPFEVec ℓ (encList encNat v) = some v :=
  decodeIPFEVec_eq_some_iff.mpr ⟨rfl, hv⟩

/-- `decodeIPFEVec` is computable in polynomial time (unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_decodeIPFEVec {γ : Type} {encIn : γ ↪ List Bool}
    {ℓ : γ → ℕ} {w : γ → List Bool}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeIPFEVec (ℓ a) (w a))
      encIn (encSilentOption (encList encNat)) := by
  have hdec := (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).computable.comp hw
  have hcond : ComputableInPolyTime (fun p : γ × List ℕ => decide (p.2.length = ℓ p.1))
      (encProd encIn (encList encNat)) encBool :=
    ComputableInPolyTime.of_enc_eq
      (by realize_ppt : ComputableInPolyTime
        (fun p : γ × List ℕ => decide (p.2.length ≤ ℓ p.1) && decide (ℓ p.1 ≤ p.2.length))
        (encProd encIn (encList encNat)) encBool)
      fun p => congrArg encBool (Bool.eq_iff_iff.mpr (by simp; omega))
  unfold decodeIPFEVec
  exact hdec.optionElimWithInput (.const none)
    (ComputableInPolyTime.ite hcond (by realize_ppt) (.const none))

private theorem length_of_mem_support_replicate {α : Type} {k : ℕ} {p : ProbComp α} {l : List α}
    (hl : l ∈ (ProbComp.eval (OracleComp.replicate k p)).support) : l.length = k :=
  ((ProbComp.mem_support_replicate_iff k p l).mp hl).1

/-- Deterministic IPFE public-key construction from group parameters `d`, dimension `ℓ`, and secret
exponent list `skExps`. -/
@[expose] def ipfeMpkOf (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (skExps : List ℕ) : IPFEMpk F where
  desc := d
  dim := ℓ
  pkWords := skExps.map fun s => F.smul (d, s, F.encode d (F.generator d))

/-- `ipfeMpkOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeMpkOf (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {ℓ : γ → ℕ} {s : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeMpkOf F (d a) (ℓ a) (s a)) encIn (encIPFEMpk F) := by
  have hstep : ComputableInPolyTime
      (fun p : F.Desc × ℕ => F.smul (p.1, p.2, F.encode p.1 (F.generator p.1)))
      (encProd F.encDesc encNat) encBits := by realize_ppt
  exact encIPFEMpk_mk_polyTime F hd hℓ (ComputableInPolyTime.mapWith hstep hd hs)

/-- Strict-PPT IPFE setup sampling `ℓ` exponents via `F.sampleExp (n + ℓ) d` (total statistical
distance at most `1 / 2 ^ n` from exact uniform on `Fin ℓ → ZMod q`). -/
@[expose] noncomputable def ipfeSetup (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    ProbComp (IPFEMpk F × IPFEMsk) := do
  let skExps ← OracleComp.replicate ℓ (F.sampleExp (n + ℓ) d)
  return (ipfeMpkOf F d ℓ skExps, ⟨ℓ, skExps⟩)

/-- `ipfeSetup` is uniform strict PPT. -/
theorem isPPTOn_ipfeSetup (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ℓ n : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn (encProd (encIPFEMpk F) encIPFEMsk)
      (fun a => ipfeSetup F (d a) (ℓ a) (n a)) :=
  (((F.isPPTOn_sampleExp (hn.unary_add' hℓ) hd).replicate hℓ).map_with
    (f := fun a s => (ipfeMpkOf F (d a) (ℓ a) s, (⟨ℓ a, s⟩ : IPFEMsk))) (by fun_prop)).congr
    fun _ => by simp [ipfeSetup, bind_pure_comp]

/-- Deterministic IPFE key generation returning `⟨y, dotProductNat (F.order d) y msk.skExps⟩`. -/
@[expose] def ipfeKeyGen (F : PrimeOrderGroupFamily) (d : F.Desc) (msk : IPFEMsk)
    (y : List ℕ) : IPFESk where
  vec := y
  skScalar := PrimeOrderGroupFamily.dotProductNat (F.order d) y msk.skExps

/-- `ipfeKeyGen` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeKeyGen (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {msk : γ → IPFEMsk} {y : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hmsk : ComputableInPolyTime msk encIn encIPFEMsk)
    (hy : ComputableInPolyTime y encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeKeyGen F (d a) (msk a) (y a)) encIn encIPFESk :=
  encIPFESk_mk_polyTime hy (F.computableInPolyTime_dotProductNat hd hy (by fun_prop))

/-- Deterministic IPFE encryption given randomness `r`: `c0 = r • g`,
`c_i = r • mpk_i + x_i • g`. -/
@[expose] def ipfeEncryptWith (F : PrimeOrderGroupFamily) (mpk : IPFEMpk F)
    (x : List ℕ) (r : ℕ) : IPFECiphertext where
  c0Word := F.smul (mpk.desc, r, F.encode mpk.desc (F.generator mpk.desc))
  cWords := (mpk.pkWords.zip x).map fun p =>
    F.add (mpk.desc, F.smul (mpk.desc, r, p.1),
      F.smul (mpk.desc, p.2, F.encode mpk.desc (F.generator mpk.desc)))

/-- `ipfeEncryptWith` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ipfeEncryptWith (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {mpk : γ → IPFEMpk F} {x : γ → List ℕ} {r : γ → ℕ}
    (hmpk : ComputableInPolyTime mpk encIn (encIPFEMpk F))
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => ipfeEncryptWith F (mpk a) (x a) (r a))
      encIn encIPFECiphertext := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × ℕ) × (List Bool × ℕ) =>
        let ctx := p.1
        let d := ctx.1
        let entry := p.2
        F.add (d, F.smul (d, ctx.2, entry.1),
          F.smul (d, entry.2, F.encode d (F.generator d))))
      (encProd (encProd F.encDesc encNat) (encProd encBits encNat)) encBits := by realize_ppt
  have hdesc : ComputableInPolyTime (fun a => (mpk a).desc) encIn F.encDesc := by fun_prop
  have hzip : ComputableInPolyTime (fun a => (mpk a).pkWords.zip (x a)) encIn
      (encList (encProd encBits encNat)) := by realize_ppt
  have hc0 : ComputableInPolyTime
      (fun a => F.smul ((mpk a).desc, r a, F.encode (mpk a).desc (F.generator (mpk a).desc)))
      encIn encBits :=
    F.computableInPolyTime_smul_comp hdesc hr (F.computableInPolyTime_encode_generator hdesc)
  exact encIPFECiphertext_mk_polyTime hc0
    (ComputableInPolyTime.mapWith hstep (hdesc.prod hr) hzip)

/-- Strict-PPT IPFE encryption sampling `r ← F.sampleExp n mpk.desc`. -/
@[expose] noncomputable def ipfeEncrypt (F : PrimeOrderGroupFamily) (n : ℕ)
    (mpk : IPFEMpk F) (x : List ℕ) : ProbComp IPFECiphertext := do
  let r ← F.sampleExp n mpk.desc
  return ipfeEncryptWith F mpk x r

/-- `ipfeEncrypt` is uniform strict PPT. -/
theorem isPPTOn_ipfeEncrypt (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {mpk : γ → IPFEMpk F} {x : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hmpk : ComputableInPolyTime mpk encIn (encIPFEMpk F))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    IsPPTOn encIn encIPFECiphertext (fun a => ipfeEncrypt F (n a) (mpk a) (x a)) :=
  ((F.isPPTOn_sampleExp hn (encIPFEMpk_desc_polyTime F hmpk)).map_with
    (f := fun a r => ipfeEncryptWith F (mpk a) (x a) r) (by fun_prop)).congr
    fun _ => by simp [ipfeEncrypt, bind_pure_comp]

/-- Deterministic word-level IPFE decryption over a `DecodablePrimeOrderGroupFamily`: checks that
`ct.cWords.length == sk.vec.length` and that `ct.c0Word` and every word in `ct.cWords` are
canonical elements of `F.Carrier d` (`F.isElem`), returning `none` on malformed inputs and
`some (F.encode d (⟨y, x⟩ • g))` on honest ciphertexts via `cappedAddFold` and `wordSub`. -/
@[expose] noncomputable def ipfeDecryptWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : IPFESk) (ct : IPFECiphertext) : Option (List Bool) :=
  if ct.cWords.length == sk.vec.length && F.isElem (d, ct.c0Word) &&
      ct.cWords.all (fun w => F.isElem (d, w)) then
    let terms := (sk.vec.zip ct.cWords).map fun p => F.smul (d, p.1, p.2)
    let acc := F.cappedAddFold (F.elemLenBound d) d (F.encode d 0) terms
    some (F.wordSub d acc (F.smul (d, sk.skScalar, ct.c0Word)))
  else
    none

/-- `ipfeDecryptWord` is computable in polynomial time on all inputs. -/
@[fun_prop] theorem computableInPolyTime_ipfeDecryptWord (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {sk : γ → IPFESk} {ct : γ → IPFECiphertext}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encIPFESk)
    (hct : ComputableInPolyTime ct encIn encIPFECiphertext) :
    ComputableInPolyTime (fun a => ipfeDecryptWord F (d a) (sk a) (ct a))
      encIn (encSilentOption encBits) := by
  have hlen : ComputableInPolyTime (fun a => (ct a).cWords.length == (sk a).vec.length)
      encIn encBool := by
    have hc : ComputableInPolyTime (fun a => (ct a).cWords.length) encIn encUnary :=
      ComputableInPolyTime.length_list' (encA := encBits) (by fun_prop)
    have hv : ComputableInPolyTime (fun a => (sk a).vec.length) encIn encUnary :=
      ComputableInPolyTime.length_list' (encA := encNat) (by fun_prop)
    exact (hc.decide_eq' hv).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hall : ComputableInPolyTime (fun a => (ct a).cWords.all fun w => F.isElem (d a, w))
      encIn encBool :=
    ComputableInPolyTime.allWith F.computableInPolyTime_isElem hd (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun a => (ct a).cWords.length == (sk a).vec.length && F.isElem (d a, (ct a).c0Word) &&
        (ct a).cWords.all fun w => F.isElem (d a, w)) encIn encBool :=
    (hlen.bool_and' (by fun_prop)).bool_and' hall
  have hstep : ComputableInPolyTime (fun p : F.Desc × (ℕ × List Bool) =>
      let entry := p.2
      F.smul (p.1, entry.1, entry.2))
      (encProd F.encDesc (encProd encNat encBits)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => (sk a).vec.zip (ct a).cWords) encIn
      (encList (encProd encNat encBits)) := by realize_ppt
  have hterms := ComputableInPolyTime.mapWith hstep hd hzip
  have hacc := F.computableInPolyTime_cappedAddFold (F.computableInPolyTime_elemLenBound hd) hd
    (F.computableInPolyTime_encode_zero hd) hterms
  have hsmul : ComputableInPolyTime (fun a => F.smul (d a, (sk a).skScalar, (ct a).c0Word))
      encIn encBits :=
    F.computableInPolyTime_smul_comp hd (by fun_prop) (by fun_prop)
  unfold ipfeDecryptWord
  exact ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.optionSome encBits).comp
      (F.computableInPolyTime_wordSub hd hacc hsmul))
    (.const none)

/-- Exact acceptance characterization of `ipfeDecryptWord`: decryption yields `some out` if and
only if `ct.cWords.length = sk.vec.length` and all ciphertext components are canonical encodings
`ct.c0Word = F.encode d c0` and `ct.cWords = cs.map (F.encode d)`, in which case `out` is the
canonical encoding of `∑ (y_i • c_i) - sk.skScalar • c0`. -/
theorem ipfeDecryptWord_eq_some_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : IPFESk) (ct : IPFECiphertext) (out : List Bool) :
    ipfeDecryptWord F d sk ct = some out ↔
      ct.cWords.length = sk.vec.length ∧
        ∃ (c0 : F.Carrier d) (cs : List (F.Carrier d)),
          ct.c0Word = F.encode d c0 ∧
          ct.cWords = cs.map (F.encode d) ∧
          out = F.encode d
            ((((sk.vec.zip cs).map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) -
              (sk.skScalar : ZMod (F.order d)) • c0) := by
  have hcalc : ∀ (c0 : F.Carrier d) (cs : List (F.Carrier d)),
      F.wordSub d
        (F.cappedAddFold (F.elemLenBound d) d (F.encode d 0)
          ((sk.vec.zip (cs.map (F.encode d))).map fun p => F.smul (d, p.1, p.2)))
        (F.smul (d, sk.skScalar, F.encode d c0)) =
      F.encode d
        ((((sk.vec.zip cs).map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) -
          (sk.skScalar : ZMod (F.order d)) • c0) := fun c0 cs => by
    have hterms : ((sk.vec.zip (cs.map (F.encode d))).map fun p => F.smul (d, p.1, p.2)) =
        ((sk.vec.zip cs).map fun p => (p.1 : ZMod (F.order d)) • p.2).map (F.encode d) := by
      rw [List.zip_map_right, List.map_map, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, F.smul_encode]
    rw [hterms,
      F.cappedAddFold_eq_encode (F.elemLenBound d) d (F.length_encode_le_elemLenBound d) 0,
      zero_add, F.smul_encode, F.wordSub_encode]
  unfold ipfeDecryptWord
  constructor
  · intro h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨hlen, hc0⟩, hall⟩
    obtain ⟨c0, _, hc0_eq⟩ := F.exists_decode_eq_some_of_isElem hc0
    let cs : List (F.Carrier d) := ct.cWords.map fun w => (F.decode d w).getD 0
    have hcs : ct.cWords = cs.map (F.encode d) := by
      simp only [cs, List.map_map, Function.comp_def, F.encode_decode_getD]
      exact ((List.map_congr_left fun w hw => by simp [hall w hw]).trans (List.map_id _)).symm
    refine ⟨hlen, c0, cs, hc0_eq.symm, hcs, ?_⟩
    rw [← h, ← hc0_eq, hcs, hcalc c0 cs]
  · rintro ⟨hlen, c0, cs, hc0, hcs, rfl⟩
    have hcond : (ct.cWords.length == sk.vec.length && F.isElem (d, ct.c0Word) &&
        ct.cWords.all fun w => F.isElem (d, w)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hlen, hc0, F.isElem_encode,
        true_and]
      intro w hw
      rw [hcs, List.mem_map] at hw
      rcases hw with ⟨c, _, rfl⟩
      exact F.isElem_encode d c
    simp only [hcond, ↓reduceIte]
    rw [hc0, hcs, hcalc c0 cs]

private theorem ipfe_sum_identity (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) :
    ∀ (s x y : List ℕ), s.length = x.length → x.length = y.length →
      (((y.zip ((s.zip x).map fun p =>
          ((r : ZMod (F.order d)) * (p.1 : ZMod (F.order d)) + (p.2 : ZMod (F.order d))) •
            F.generator d)).map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) =
        (((r : ZMod (F.order d)) *
            ((y.zip s).map fun p => (p.1 : ZMod (F.order d)) * (p.2 : ZMod (F.order d))).sum +
          ((y.zip x).map fun p => (p.1 : ZMod (F.order d)) * (p.2 : ZMod (F.order d))).sum) •
          F.generator d)
  | [], [], [], _, _ => by simp
  | s₀ :: ss, x₀ :: xs, y₀ :: ys, hsx, hxy => by
    simp only [List.length_cons, Nat.succ.injEq] at hsx hxy
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, smul_smul,
      ipfe_sum_identity F d r ss xs ys hsx hxy, ← add_smul]
    congr 1
    ring

/-- **Exact algebraic correctness of DDH-IPFE**: for every secret vector `s`, message `x`, query
vector `y` of common length `ℓ`, and randomness `r`, `ipfeDecryptWord` accepts the honest
ciphertext and recovers `some (F.encode d (⟨y, x⟩ • g))`. -/
theorem ipfeDecryptWord_ipfeEncryptWith (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {s x y : List ℕ} (hs : s.length = ℓ) (hx : x.length = ℓ) (hy : y.length = ℓ) (r : ℕ) :
    ipfeDecryptWord F d (ipfeKeyGen F.toPrimeOrderGroupFamily d ⟨ℓ, s⟩ y)
        (ipfeEncryptWith F.toPrimeOrderGroupFamily
          (ipfeMpkOf F.toPrimeOrderGroupFamily d ℓ s) x r) =
      some (F.encode d ((PrimeOrderGroupFamily.dotProductNat (F.order d) y x : ZMod (F.order d)) •
        F.generator d)) := by
  let elems : List (F.Carrier d) :=
    (s.zip x).map fun p =>
      ((r : ZMod (F.order d)) * (p.1 : ZMod (F.order d)) + (p.2 : ZMod (F.order d))) •
        F.generator d
  have hcWords : (ipfeEncryptWith F.toPrimeOrderGroupFamily
      (ipfeMpkOf F.toPrimeOrderGroupFamily d ℓ s) x r).cWords = elems.map (F.encode d) := by
    simp only [ipfeEncryptWith, ipfeMpkOf, elems, List.zip_map_left, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, F.smul_encode, F.add_encode,
      smul_smul, ← add_smul]
  rw [ipfeDecryptWord_eq_some_iff]
  refine ⟨by simp [hcWords, elems, ipfeKeyGen, hs, hx, hy], (r : ZMod (F.order d)) • F.generator d,
    elems, by simp [ipfeEncryptWith, ipfeMpkOf, F.smul_encode], hcWords, ?_⟩
  simp only [ipfeKeyGen, elems, ipfe_sum_identity F.toPrimeOrderGroupFamily d r s x y
    (hs.trans hx.symm) (hx.trans hy.symm), smul_smul, ← sub_smul,
    PrimeOrderGroupFamily.dotProductNat_cast]
  congr 2
  ring

/-- Inner-product functionality for `F` at group parameters `d` and dimension `ℓ`: the null
identifier is the zero vector `List.replicate ℓ 0`, and any vector `y` of length `ℓ` maps `x` of
length `ℓ` to `some (F.encode d (⟨y, x⟩ • g))`. -/
@[expose] def ipfeFunctionality (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) :
    FE.Functionality (List ℕ) (List ℕ) (List Bool) where
  eval y x :=
    if y.length == ℓ && x.length == ℓ then
      some (F.encode d ((PrimeOrderGroupFamily.dotProductNat (F.order d) y x :
        ZMod (F.order d)) • F.generator d))
    else
      none
  null := List.replicate ℓ 0

/-- The typed DDH-IPFE scheme over a `DecodablePrimeOrderGroupFamily`, bundled as a
`Cslib.Crypto.FE` record whose `decrypt` validates ciphertext length and subgroup membership. -/
@[expose] noncomputable def ipfeFE (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    FE (IPFEMpk F.toPrimeOrderGroupFamily) IPFEMsk (List ℕ) IPFESk (List ℕ) IPFECiphertext
      (List Bool) where
  setup := ipfeSetup F.toPrimeOrderGroupFamily d ℓ n
  keyGen msk y := pure (ipfeKeyGen F.toPrimeOrderGroupFamily d msk y)
  encrypt mpk x := ipfeEncrypt F.toPrimeOrderGroupFamily n mpk x
  decrypt sk ct := ipfeDecryptWord F d sk ct

/-- **Correctness of `ipfeFE`** for `ipfeFunctionality F.toPrimeOrderGroupFamily d ℓ`. -/
theorem ipfeFE_correct (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ℓ n : ℕ) :
    (ipfeFE F d ℓ n).Correct (ipfeFunctionality F.toPrimeOrderGroupFamily d ℓ) := by
  intro keys hkeys y x out hout sk hsk ct hct
  simp only [ipfeFunctionality] at hout
  split_ifs at hout with hlen
  simp only [Bool.and_eq_true, beq_iff_eq] at hlen
  simp only [Option.some.injEq] at hout
  supp_cases hkeys [ipfeFE, ipfeSetup] with ⟨skExps, hrep, rfl⟩
  supp_cases hsk [ipfeFE] with rfl
  supp_cases hct [ipfeFE, ipfeEncrypt] with ⟨r, _, rfl⟩
  simp only [ipfeFE, ← hout]
  exact ipfeDecryptWord_ipfeEncryptWith F d (length_of_mem_support_replicate hrep) hlen.2 hlen.1 r

/-! ### Selective IND-CPA game and ABDP15 DDH reduction for IPFE -/

/-- Guarded key-generation oracle for IPFE selective IND-CPA. -/
@[expose] def ipfeSelectiveKeyOracle (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (skExps : List ℕ) (pair : MessagePair (List ℕ)) (req : Unit × List Bool) :
    ProbComp (List Bool) :=
  (decodeIPFEVec ℓ req.2).elim (pure []) fun y =>
    if decide (PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₀ =
        PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₁) then
      pure (encIPFESk (ipfeKeyGen F d ⟨ℓ, skExps⟩ y))
    else
      pure []

/-- Challenge-pair validity predicate for IPFE at dimension `ℓ`: both messages have length `ℓ`. -/
@[expose] def ipfeValidPair (ℓ : ℕ) (pair : MessagePair (List ℕ)) : Bool :=
  decide (pair.msg₀.length = ℓ) && decide (pair.msg₁.length = ℓ)

/-- Concrete selective IND-CPA game for strict-PPT DDH-IPFE over an arbitrary group setup law
`setup : ℕ → PMF F.Desc` and dimension schedule `ℓ : ℕ → ℕ`. -/
@[expose] noncomputable def ipfeSelectiveGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let (mpk, msk) ← ipfeSetup F d (ℓ n) n
      let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate (ℓ n) 0))
      let oracle := ipfeSelectiveKeyOracle F d (ℓ n) msk.skExps pair
      let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
      let ct ← ipfeEncrypt F n mpk (pair.select bit)
      (A.guess n st₁ (encIPFECiphertext ct)).run oracle
    else
      return false

/-- Asymptotic selective IND-CPA security predicate for strict-PPT DDH-IPFE over `setup` and `ℓ`. -/
@[expose] def IPFESelectiveINDCPA (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (ℓ : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ipfeSelectiveGame F setup ℓ A false n)
    (fun A n => ipfeSelectiveGame F setup ℓ A true n)
    (SelectiveFEAdversaryOf.IsPPT (encList encNat))

/-- Caller state bundled for the ABDP15 DDH-to-IPFE reduction. -/
structure IPFESimCaller (F : PrimeOrderGroupFamily) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Group parameters from the DDH challenge. -/
  desc : F.Desc
  /-- Vector dimension `ℓ`. -/
  dim : ℕ
  /-- Committed challenge message pair `(x₀, x₁)`. -/
  pair : MessagePair (List ℕ)
  /-- Sampled blinding exponents `β = [β₀, …, β_{ℓ-1}]`. -/
  beta : List ℕ

-- Proof-internal bit-string encoding of `IPFESimCaller F`.
private enc_structure encIPFESimCaller (F : PrimeOrderGroupFamily) : IPFESimCaller F where
  secParam : encUnary,
  desc : F.encDesc,
  dim : encUnary,
  pair : (encMessagePair (encList encNat)),
  beta : (encList encNat)

/-- Difference vector `Δ = (x₁ - x₀) mod q` used in the ABDP15 DDH embedding. -/
@[expose] def ipfeDelta (q : ℕ) (pair : MessagePair (List ℕ)) : List ℕ :=
  PrimeOrderGroupFamily.vecSubMod q pair.msg₁ pair.msg₀

/-- Simulated master public key in the ABDP15 DDH reduction: `mpk_i = Δ_i • u + β_i • g`. -/
@[expose] def ipfeSimMpk (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ) (uWord : List Bool)
    (delta beta : List ℕ) : IPFEMpk F where
  desc := d
  dim := ℓ
  pkWords := (delta.zip beta).map fun p =>
    F.add (d, F.smul (d, p.1, uWord), F.smul (d, p.2, F.encode d (F.generator d)))

/-- Simulated challenge ciphertext in the ABDP15 DDH reduction: `ct₀ = v`,
`ct_i = Δ_i • w + β_i • v + x_i • g`. -/
@[expose] def ipfeSimCiphertext (F : PrimeOrderGroupFamily) (d : F.Desc)
    (vWord wWord : List Bool) (delta beta x : List ℕ) : IPFECiphertext where
  c0Word := vWord
  cWords := ((delta.zip beta).zip x).map fun ⟨⟨δ, β⟩, xi⟩ =>
    F.add (d,
      F.add (d, F.smul (d, δ, wWord), F.smul (d, β, vWord)),
      F.smul (d, xi, F.encode d (F.generator d)))

/-- Simulated key-generation oracle answering admissible queries with `⟨y, β⟩ mod q`. -/
@[expose] def ipfeSimKeyOracle (F : PrimeOrderGroupFamily) (c : IPFESimCaller F)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  ipfeSelectiveKeyOracle F c.desc c.dim c.beta c.pair req

/-- Post-sampling body of `ipfeToDDHDistinguisher` for a given `DDHInput`, `pair`, `st₀`, `beta`. -/
@[expose] noncomputable def ipfeSimBody (F : PrimeOrderGroupFamily) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) (pair : MessagePair (List ℕ)) (st₀ : A.State₀)
    (beta : List ℕ) : ProbComp Bool := do
  let delta := ipfeDelta (F.order d) pair
  let mpk := ipfeSimMpk F d ℓ (F.encode d u) delta beta
  let skNull := encIPFESk (ipfeKeyGen F d ⟨ℓ, beta⟩ (List.replicate ℓ 0))
  let oracle := ipfeSimKeyOracle F ⟨n, d, ℓ, pair, beta⟩
  let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
  let ct := ipfeSimCiphertext F d (F.encode d v) (F.encode d w) delta beta (pair.select bit)
  (A.guess n st₁ (encIPFECiphertext ct)).run oracle

/-- **ABDP15 DDH distinguisher reduction** from a selective IPFE adversary `A` and bit `bit`. -/
@[expose] noncomputable def ipfeToDDHDistinguisher (F : PrimeOrderGroupFamily) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let beta ← OracleComp.replicate (ℓ n) (F.sampleExp (n + ℓ n) d)
      ipfeSimBody F (ℓ n) A bit n d u v w pair st₀ beta
    else
      return false

/-! ### Uniform strict-PPT certificate for `ipfeToDDHDistinguisher` -/

@[local fun_prop]
private theorem computableInPolyTime_ipfeValidPair {γ : Type} {encIn : γ ↪ List Bool}
    {ℓ : γ → ℕ} {pair : γ → MessagePair (List ℕ)}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair (encList encNat))) :
    ComputableInPolyTime (fun a => ipfeValidPair (ℓ a) (pair a)) encIn encBool :=
  ComputableInPolyTime.of_enc_eq
    (by realize_ppt : ComputableInPolyTime
      (fun a =>
        (decide ((pair a).msg₀.length ≤ ℓ a) && decide (ℓ a ≤ (pair a).msg₀.length)) &&
          (decide ((pair a).msg₁.length ≤ ℓ a) && decide (ℓ a ≤ (pair a).msg₁.length)))
      encIn encBool)
    fun a => congrArg encBool (Bool.eq_iff_iff.mpr (by simp [ipfeValidPair]; omega))

@[local fun_prop]
private theorem computableInPolyTime_ipfeDelta (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pair : γ → MessagePair (List ℕ)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpair : ComputableInPolyTime pair encIn (encMessagePair (encList encNat))) :
    ComputableInPolyTime (fun a => ipfeDelta (F.order (d a)) (pair a)) encIn (encList encNat) :=
  PrimeOrderGroupFamily.computableInPolyTime_vecSubMod (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_ipfeSimMpk (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {ℓ : γ → ℕ} {uWord : γ → List Bool} {delta beta : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hdelta : ComputableInPolyTime delta encIn (encList encNat))
    (hbeta : ComputableInPolyTime beta encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeSimMpk F (d a) (ℓ a) (uWord a) (delta a) (beta a))
      encIn (encIPFEMpk F) := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × (ℕ × ℕ) =>
        let ctx := p.1
        let d := ctx.1
        let entry := p.2
        F.add (d, F.smul (d, entry.1, ctx.2),
          F.smul (d, entry.2, F.encode d (F.generator d))))
      (encProd (encProd F.encDesc encBits) (encProd encNat encNat)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => (delta a).zip (beta a)) encIn
      (encList (encProd encNat encNat)) := by realize_ppt
  exact encIPFEMpk_mk_polyTime F hd hℓ (ComputableInPolyTime.mapWith hstep (hd.prod hu) hzip)

@[local fun_prop]
private theorem computableInPolyTime_ipfeSimCiphertext (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {vWord wWord : γ → List Bool} {delta beta x : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hv : ComputableInPolyTime vWord encIn encBits)
    (hw : ComputableInPolyTime wWord encIn encBits)
    (hdelta : ComputableInPolyTime delta encIn (encList encNat))
    (hbeta : ComputableInPolyTime beta encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => ipfeSimCiphertext F (d a) (vWord a) (wWord a) (delta a) (beta a) (x a))
      encIn encIPFECiphertext := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool × List Bool) × ((ℕ × ℕ) × ℕ) =>
        let ctx := p.1
        let d := ctx.1
        let vw := ctx.2
        let entry := p.2
        let db := entry.1
        F.add (d,
          F.add (d, F.smul (d, db.1, vw.2), F.smul (d, db.2, vw.1)),
          F.smul (d, entry.2, F.encode d (F.generator d))))
      (encProd (encProd F.encDesc (encProd encBits encBits))
        (encProd (encProd encNat encNat) encNat)) encBits := by realize_ppt
  have hzip : ComputableInPolyTime (fun a => ((delta a).zip (beta a)).zip (x a)) encIn
      (encList (encProd (encProd encNat encNat) encNat)) := by realize_ppt
  exact encIPFECiphertext_mk_polyTime hv
    (ComputableInPolyTime.mapWith hstep (hd.prod (hv.prod hw)) hzip)

-- Bundled post-commit context inside `ipfeToDDHDistinguisher`.
private structure IPFESimCommit (F : PrimeOrderGroupFamily) (State₀ : Type) where
  ddh : F.DDHInput
  pair : MessagePair (List ℕ)
  state₀ : State₀

private enc_structure encIPFESimCommit (F : PrimeOrderGroupFamily) (State₀ : Type)
    (encState₀ : State₀ ↪ List Bool) : IPFESimCommit F State₀ where
  ddh : F.encDDHInput,
  pair : (encMessagePair (encList encNat)),
  state₀ : encState₀

-- Bundled post-sampling context inside `ipfeToDDHDistinguisher`.
private structure IPFESimCtx (F : PrimeOrderGroupFamily) (State₀ : Type) where
  ddh : F.DDHInput
  pair : MessagePair (List ℕ)
  state₀ : State₀
  beta : List ℕ

private enc_structure encIPFESimCtx (F : PrimeOrderGroupFamily) (State₀ : Type)
    (encState₀ : State₀ ↪ List Bool) : IPFESimCtx F State₀ where
  ddh : F.encDDHInput,
  pair : (encMessagePair (encList encNat)),
  state₀ : encState₀,
  beta : (encList encNat)

private theorem isPPTOn_ipfeSimKeyOracle (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd (encIPFESimCaller F) (encProd encUnit encBits)) encBits
      (fun p => ipfeSimKeyOracle F p.1 p.2) := by
  let encP := encProd (encIPFESimCaller F) (encProd encUnit encBits)
  have hdec : ComputableInPolyTime
      (fun p : IPFESimCaller F × (Unit × List Bool) =>
        let req := p.2
        decodeIPFEVec p.1.dim req.2)
      encP (encSilentOption (encList encNat)) := by realize_ppt
  have hsk : ComputableInPolyTime
      (fun q : (IPFESimCaller F × (Unit × List Bool)) × List ℕ =>
        encIPFESk (ipfeKeyGen F q.1.1.desc ⟨q.1.1.dim, q.1.1.beta⟩ q.2))
      (encProd encP (encList encNat)) encBits :=
    ComputableInPolyTime.of_enc_eq (by realize_ppt) fun _ => rfl
  have hdet := hdec.optionElimWithInput
    (body := fun p y =>
      if decide (PrimeOrderGroupFamily.dotProductNat (F.order p.1.desc) y p.1.pair.msg₀ =
          PrimeOrderGroupFamily.dotProductNat (F.order p.1.desc) y p.1.pair.msg₁) then
        encIPFESk (ipfeKeyGen F p.1.desc ⟨p.1.dim, p.1.beta⟩ y) else [])
    (.const []) (ComputableInPolyTime.ite (by realize_ppt) hsk (.const []))
  refine hdet.isPPTOn.congr fun p => ?_
  unfold ipfeSimKeyOracle ipfeSelectiveKeyOracle
  dsimp only [Function.comp_def]
  cases decodeIPFEVec p.1.dim p.2.2 with
  | none => rfl
  | some y =>
    dsimp only [Option.elim_some]
    split_ifs <;> rfl

private theorem isPPTOn_ipfeSimKeyOracle_of (F : PrimeOrderGroupFamily) {α : Type}
    {encA : α ↪ List Bool} {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {ddh : α → F.DDHInput} {pair : α → MessagePair (List ℕ)} {beta : α → List ℕ}
    (hddh : ComputableInPolyTime ddh encA F.encDDHInput)
    (hpair : ComputableInPolyTime pair encA (encMessagePair (encList encNat)))
    (hbeta : ComputableInPolyTime beta encA (encList encNat)) :
    IsPPTOn (encProd encA (encProd encUnit encBits)) encBits
      (fun p => ipfeSimKeyOracle F ⟨(ddh p.1).secParam, (ddh p.1).groupParameters,
        ℓ (ddh p.1).secParam, pair p.1, beta p.1⟩ p.2) :=
  ((isPPTOn_ipfeSimKeyOracle F).preprocess (input := encProd encA (encProd encUnit encBits))
    (prepare := fun p : α × (Unit × List Bool) =>
      (⟨(ddh p.1).secParam, (ddh p.1).groupParameters, ℓ (ddh p.1).secParam,
        pair p.1, beta p.1⟩, p.2))
    (by realize_ppt)).congr fun _ => rfl

private theorem isPPTOn_ipfeSimPre (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) :
    IsPPTOn (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁ fun c =>
      (A.preQuery c.ddh.secParam c.state₀
        (encIPFEMpk F (ipfeSimMpk F c.ddh.groupParameters (ℓ c.ddh.secParam)
          (F.encode c.ddh.groupParameters c.ddh.leftPublic)
          (ipfeDelta (F.order c.ddh.groupParameters) c.pair) c.beta))
        (encIPFESk (ipfeKeyGen F c.ddh.groupParameters ⟨ℓ c.ddh.secParam, c.beta⟩
          (List.replicate (ℓ c.ddh.secParam) 0)))).run
        (ipfeSimKeyOracle F ⟨c.ddh.secParam, c.ddh.groupParameters, ℓ c.ddh.secParam,
          c.pair, c.beta⟩) := by
  let encC := encIPFESimCtx F A.State₀ A.encState₀
  have hmpkW : ComputableInPolyTime
      (fun c : IPFESimCtx F A.State₀ =>
        encIPFEMpk F (ipfeSimMpk F c.ddh.groupParameters (ℓ c.ddh.secParam)
          (F.encode c.ddh.groupParameters c.ddh.leftPublic)
          (ipfeDelta (F.order c.ddh.groupParameters) c.pair) c.beta)) encC encBits :=
    ComputableInPolyTime.of_enc_eq (by realize_ppt) fun _ => rfl
  have hskNull : ComputableInPolyTime
      (fun c : IPFESimCtx F A.State₀ =>
        encIPFESk (ipfeKeyGen F c.ddh.groupParameters ⟨ℓ c.ddh.secParam, c.beta⟩
          (List.replicate (ℓ c.ddh.secParam) 0))) encC encBits :=
    ComputableInPolyTime.of_enc_eq (by realize_ppt) fun _ => rfl
  exact hA.preQuery.isPPTOn_run (operationEncoding := encUnit)
    (encFESelectivePreInput_mk_polyTime A.State₀ A.encState₀ (by fun_prop) (by fun_prop) hmpkW
      hskNull)
    (isPPTOn_ipfeSimKeyOracle_of F hℓ (by fun_prop) (by fun_prop) (by fun_prop))

private noncomputable def ipfeSimGuessStep (F : PrimeOrderGroupFamily) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (c : IPFESimCtx F A.State₀)
    (st₁ : A.State₁) : ProbComp Bool :=
  (A.guess c.ddh.secParam st₁
    (encIPFECiphertext (ipfeSimCiphertext F c.ddh.groupParameters
      (F.encode c.ddh.groupParameters c.ddh.rightPublic)
      (F.encode c.ddh.groupParameters c.ddh.candidateShared)
      (ipfeDelta (F.order c.ddh.groupParameters) c.pair) c.beta (c.pair.select bit)))).run
    (ipfeSimKeyOracle F ⟨c.ddh.secParam, c.ddh.groupParameters, ℓ c.ddh.secParam,
      c.pair, c.beta⟩)

private theorem isPPTOn_ipfeSimGuess (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) (bit : Bool) :
    IsPPTOn (encProd (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁) encBool
      (fun s => ipfeSimGuessStep F ℓ A bit s.1 s.2) := by
  let encS := encProd (encIPFESimCtx F A.State₀ A.encState₀) A.encState₁
  have hsel : ComputableInPolyTime (fun s : IPFESimCtx F A.State₀ × A.State₁ =>
      s.1.pair.select bit) encS (encList encNat) := by
    cases bit <;> simp only [MessagePair.select_false, MessagePair.select_true] <;> realize_ppt
  have hctW : ComputableInPolyTime
      (fun s : IPFESimCtx F A.State₀ × A.State₁ =>
        encIPFECiphertext (ipfeSimCiphertext F s.1.ddh.groupParameters
          (F.encode s.1.ddh.groupParameters s.1.ddh.rightPublic)
          (F.encode s.1.ddh.groupParameters s.1.ddh.candidateShared)
          (ipfeDelta (F.order s.1.ddh.groupParameters) s.1.pair) s.1.beta (s.1.pair.select bit)))
      encS encBits :=
    ComputableInPolyTime.of_enc_eq (by realize_ppt) fun _ => rfl
  exact hA.guess.isPPTOn_run (operationEncoding := encUnit)
    (encFEGuessInput_mk_polyTime A.State₁ A.encState₁ (by fun_prop) (by fun_prop) hctW)
    (isPPTOn_ipfeSimKeyOracle_of F (encA := encS) hℓ
      (ddh := fun s => s.1.ddh) (pair := fun s => s.1.pair) (beta := fun s => s.1.beta)
      (by fun_prop) (by fun_prop) (by fun_prop))

/-- **Uniform strict-PPT certificate for `ipfeToDDHDistinguisher`**: for any unary polynomial-time
dimension schedule `ℓ` and uniform strict (oracle) PPT selective adversary `A`, the ABDP15 DDH
reduction `ipfeToDDHDistinguisher F ℓ A bit` is uniform strict PPT (`DDHDistinguisher.IsPPT`). -/
theorem isPPT_ipfeToDDHDistinguisher (F : PrimeOrderGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : SelectiveFEAdversaryOf (List ℕ)} (hA : A.IsPPT (encList encNat)) (bit : Bool) :
    (ipfeToDDHDistinguisher F ℓ A bit).IsPPT := by
  let encK := encIPFESimCommit F A.State₀ A.encState₀
  have hcommit : IsPPTOn F.encDDHInput encK fun ddh =>
      (fun p => (⟨ddh, p.1, p.2⟩ : IPFESimCommit F A.State₀)) <$> A.commit ddh.secParam :=
    (hA.commit.preprocess (input := F.encDDHInput) (prepare := fun x : F.DDHInput => x.secParam)
      (by fun_prop)).map_with (by fun_prop)
  have hbody : IsPPTOn (encProd encK (encList encNat)) encBool fun p =>
      ipfeSimBody F (ℓ p.1.ddh.secParam) A bit p.1.ddh.secParam p.1.ddh.groupParameters
        p.1.ddh.leftPublic p.1.ddh.rightPublic p.1.ddh.candidateShared p.1.pair p.1.state₀ p.2 :=
    (((isPPTOn_ipfeSimPre F hℓ hA).bind_with (isPPTOn_ipfeSimGuess F hℓ hA bit)).preprocess
      (input := encProd encK (encList encNat))
      (prepare := fun p : IPFESimCommit F A.State₀ × List ℕ =>
        (⟨p.1.ddh, p.1.pair, p.1.state₀, p.2⟩ : IPFESimCtx F A.State₀))
      (by fun_prop)).congr fun _ => rfl
  exact (hcommit.bind (second := fun k : IPFESimCommit F A.State₀ =>
      if ipfeValidPair (ℓ k.ddh.secParam) k.pair then
        do
          let beta ← OracleComp.replicate (ℓ k.ddh.secParam)
            (F.sampleExp (k.ddh.secParam + ℓ k.ddh.secParam) k.ddh.groupParameters)
          ipfeSimBody F (ℓ k.ddh.secParam) A bit k.ddh.secParam k.ddh.groupParameters
            k.ddh.leftPublic k.ddh.rightPublic k.ddh.candidateShared k.pair k.state₀ beta
      else return false) (by realize_ppt)).congr fun _ => by
    simp [ipfeToDDHDistinguisher, map_eq_bind_pure_comp]

/-! ### Exact algebraic identities and security proof for ABDP15 DDH-IPFE -/

private def ipfeDeltaFin {q ℓ : ℕ} (pair : MessagePair (List ℕ))
    (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ) : Fin ℓ → ZMod q :=
  fun i => (pair.msg₁[i.val]'(h₁ ▸ i.isLt) : ZMod q) - (pair.msg₀[i.val]'(h₀ ▸ i.isLt) : ZMod q)

private theorem length_ipfeDelta {q ℓ : ℕ} {pair : MessagePair (List ℕ)}
    (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ) :
    (ipfeDelta q pair).length = ℓ := by
  simp [ipfeDelta, PrimeOrderGroupFamily.vecSubMod, h₀, h₁]

private theorem ipfeDelta_getElem_cast {q ℓ : ℕ} [NeZero q] {pair : MessagePair (List ℕ)}
    (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ) {i : ℕ} (hi : i < ℓ) :
    ((ipfeDelta q pair)[i]'(length_ipfeDelta h₀ h₁ ▸ hi) : ZMod q) =
      ipfeDeltaFin (q := q) pair h₀ h₁ ⟨i, hi⟩ := by
  simp only [ipfeDelta, PrimeOrderGroupFamily.vecSubMod, List.getElem_map, List.getElem_zip,
    PrimeOrderGroupFamily.subModNat, ipfeDeltaFin]
  rw [ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod]

private theorem ipfeSimMpk_eq_ipfeMpkOf (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) :
    ipfeSimMpk F d ℓ (F.encode d (a • F.generator d)) (ipfeDelta (F.order d) pair)
        (List.ofFn fun i => (β i).val) =
      ipfeMpkOf F d ℓ
        (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) := by
  unfold ipfeSimMpk ipfeMpkOf
  refine congrArg (IPFEMpk.mk d ℓ) (List.ext_getElem (by simp [length_ipfeDelta h₀ h₁])
    fun i hi₁ _ => ?_)
  have hi : i < ℓ := by simpa [length_ipfeDelta h₀ h₁] using hi₁
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, F.add_encode,
    smul_smul, ← add_smul, ZMod.natCast_zmod_val, ipfeDelta_getElem_cast h₀ h₁ hi, mul_comm]

private theorem dotProductNat_eq_sum_fin {q ℓ : ℕ} (y v : List ℕ)
    (hy : y.length = ℓ) (hv : v.length = ℓ) :
    (PrimeOrderGroupFamily.dotProductNat q y v : ZMod q) =
      ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (v[i.val]'(hv ▸ i.isLt) : ZMod q) := by
  rw [PrimeOrderGroupFamily.dotProductNat_cast]
  have hzip : (y.zip v).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin ℓ =>
        (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (v[i.val]'(hv ▸ i.isLt) : ZMod q) := by
    apply List.ext_getElem (by simp [hy, hv])
    intro i _ _
    simp [List.getElem_zip]
  rw [hzip, List.sum_ofFn]

private theorem ipfeKeyGen_shift_of_admissible (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) {y : List ℕ} (hy : y.length = ℓ)
    (hadm : PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₀ =
      PrimeOrderGroupFamily.dotProductNat (F.order d) y pair.msg₁) :
    ipfeKeyGen F d
        ⟨ℓ, List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val⟩ y =
      ipfeKeyGen F d ⟨ℓ, List.ofFn fun i => (β i).val⟩ y := by
  let q := F.order d
  let Δ := ipfeDeltaFin (q := q) pair h₀ h₁
  unfold ipfeKeyGen
  congr 1
  have hlt₁ := PrimeOrderGroupFamily.dotProductNat_lt (F.prime_order d).pos y
    (List.ofFn fun i => (a * Δ i + β i).val)
  have hlt₂ := PrimeOrderGroupFamily.dotProductNat_lt (F.prime_order d).pos y
    (List.ofFn fun i => (β i).val)
  suffices hcast :
      (PrimeOrderGroupFamily.dotProductNat q y (List.ofFn fun i => (a * Δ i + β i).val) : ZMod q) =
        (PrimeOrderGroupFamily.dotProductNat q y (List.ofFn fun i => (β i).val) : ZMod q) by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hΔ0 : ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * Δ i = 0 := by
    have hadm' : (PrimeOrderGroupFamily.dotProductNat q y pair.msg₀ : ZMod q) =
        (PrimeOrderGroupFamily.dotProductNat q y pair.msg₁ : ZMod q) := congrArg Nat.cast hadm
    rw [dotProductNat_eq_sum_fin y pair.msg₀ hy h₀,
      dotProductNat_eq_sum_fin y pair.msg₁ hy h₁] at hadm'
    simp only [Δ, ipfeDeltaFin, mul_sub, Finset.sum_sub_distrib, hadm', sub_self]
  rw [dotProductNat_eq_sum_fin _ _ hy (by simp), dotProductNat_eq_sum_fin _ _ hy (by simp)]
  simp only [List.getElem_ofFn, ZMod.natCast_zmod_val]
  calc ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * (a * Δ i + β i)
      = a * (∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * Δ i) +
          ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * β i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i : Fin ℓ, (y[i.val]'(hy ▸ i.isLt) : ZMod q) * β i := by rw [hΔ0, mul_zero, zero_add]

private theorem ipfeSimCiphertext_real_eq_encryptWith (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ℓ : ℕ} {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (a b : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) (bit : Bool) :
    ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d ((a * b) • F.generator d))
        (ipfeDelta (F.order d) pair) (List.ofFn fun i => (β i).val) (pair.select bit) =
      ipfeEncryptWith F
        (ipfeMpkOf F d ℓ
          (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val))
        (pair.select bit) b.val := by
  have hsel : (pair.select bit).length = ℓ := by cases bit <;> simp [h₀, h₁]
  unfold ipfeSimCiphertext ipfeEncryptWith ipfeMpkOf
  congr 1
  · simp [F.smul_encode]
  · refine List.ext_getElem (by simp [length_ipfeDelta h₀ h₁, hsel]) fun i hi₁ _ => ?_
    have hi : i < ℓ := by simpa [length_ipfeDelta h₀ h₁, hsel] using hi₁
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode, F.add_encode,
      smul_smul, ← add_smul, ZMod.natCast_zmod_val, ipfeDelta_getElem_cast h₀ h₁ hi]
    congr 2
    ring

private theorem ipfeSimCiphertext_random_shift (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (b c : ZMod (F.order d)) (beta : List ℕ) (hβ : beta.length = ℓ) :
    ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d ((c + 1) • F.generator d))
        (ipfeDelta (F.order d) pair) beta pair.msg₀ =
      ipfeSimCiphertext F d (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d))
        (ipfeDelta (F.order d) pair) beta pair.msg₁ := by
  unfold ipfeSimCiphertext
  congr 1
  refine List.ext_getElem (by simp [ipfeDelta, PrimeOrderGroupFamily.vecSubMod, h₀, h₁, hβ])
    fun i hi₁ _ => ?_
  have hi : i < ℓ := by simpa [ipfeDelta, PrimeOrderGroupFamily.vecSubMod, h₀, h₁, hβ] using hi₁
  simp only [List.getElem_map, List.getElem_zip, F.smul_encode, F.add_encode, smul_smul, ← add_smul,
    ipfeDelta_getElem_cast h₀ h₁ hi, ipfeDeltaFin]
  congr 2
  ring

/-- **Exact vanishing in DDH-Random**: in the random DDH game (`w = c • g`), the uniform relabeling
`c ↦ c + 1` maps `Δ_i • ((c + 1) • g) + (x₀)_i • g = Δ_i • (c • g) + (x₁)_i • g`, so
`ipfeToDDHDistinguisher` has the **exact same output distribution** for `bit = false` and
`bit = true`. -/
theorem ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ) (A : SelectiveFEAdversaryOf (List ℕ)) (n : ℕ) :
    F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n =
      F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
    ipfeToDDHDistinguisher, ipfeSimBody, ProbComp.eval_bind, apply_ite ProbComp.eval,
    ProbComp.eval_pure]
  peel_binds d a b
  relabel_uniform ← (Equiv.addRight (1 : ZMod (F.order d))) with c
  peel_binds commit
  rcases commit with ⟨pair, st₀⟩
  by_cases hv : ipfeValidPair (ℓ n) pair = true
  · have hlen := Bool.and_eq_true_iff.mp hv
    simp only [hv, ↓reduceIte, MessagePair.select_false, MessagePair.select_true]
    peel_binds beta st₁
    exact congrArg (fun ct => ProbComp.eval ((A.guess n st₁ (encIPFECiphertext ct)).run _))
      (ipfeSimCiphertext_random_shift F d (of_decide_eq_true hlen.1) (of_decide_eq_true hlen.2)
        b c beta (length_of_mem_support_replicate beta_mem))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private noncomputable def ipfeSelectiveOn (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair ℓ pair then
      let (mpk, msk) ← ipfeSetup F d ℓ n
      let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate ℓ 0))
      let oracle := ipfeSelectiveKeyOracle F d ℓ msk.skExps pair
      let st₁ ← (A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle
      let ct ← ipfeEncrypt F n mpk (pair.select bit)
      (A.guess n st₁ (encIPFECiphertext ct)).run oracle
    else
      return false

private noncomputable def ipfeRealBody (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ)
    (pair : MessagePair (List ℕ)) (st₀ : A.State₀) (sList : List ℕ) (r : ℕ) : Game :=
  let mpk := ipfeMpkOf F d ℓ sList
  let skNull := encIPFESk (ipfeKeyGen F d ⟨ℓ, sList⟩ (List.replicate ℓ 0))
  let oracle := ipfeSelectiveKeyOracle F d ℓ sList pair
  (ProbComp.eval ((A.preQuery n st₀ (encIPFEMpk F mpk) skNull).run oracle)).bind fun st₁ =>
    ProbComp.eval ((A.guess n st₁ (encIPFECiphertext
      (ipfeEncryptWith F mpk (pair.select bit) r))).run oracle)

private noncomputable def ipfeSelectiveIdealOn (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (A.commit n)).bind fun ⟨pair, st₀⟩ =>
    if ipfeValidPair ℓ pair then
      (PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun s =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val
    else
      PMF.pure false

private theorem ipfeEncryptWith_natCast_val (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (sList x : List ℕ) (r : ℕ) :
    ipfeEncryptWith F (ipfeMpkOf F d ℓ sList) x r =
      ipfeEncryptWith F (ipfeMpkOf F d ℓ sList) x (r : ZMod (F.order d)).val := by
  simp only [ipfeEncryptWith, ipfeMpkOf, List.zip_map_left, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq, F.smul_encode, ZMod.natCast_zmod_val]

private theorem advantage_ipfeSelective_ideal_le (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) :
    Game.advantage (ipfeSelectiveOn F d ℓ A bit n) (ipfeSelectiveIdealOn F d ℓ A bit n) ≤
      2 / 2 ^ n := by
  simp only [ipfeSelectiveOn, ipfeSelectiveIdealOn, ipfeSetup, ipfeEncrypt, bind_assoc, pure_bind,
    ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
  peel_binds commit
  rcases commit with ⟨pair, st₀⟩
  by_cases hv : ipfeValidPair ℓ pair = true
  · simp only [hv, ↓reduceIte]
    let kReal (sList : List ℕ) : Game :=
      (ProbComp.eval (F.sampleExp n d)).bind fun r => ipfeRealBody F d ℓ A bit n pair st₀ sList r
    refine (congrArg (Game.advantage · _) (?_ : _ =
      (ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp (n + ℓ) d))).bind kReal)).trans_le ?_
    · peel_binds sList
      dsimp only [kReal, ipfeRealBody]
      pmf_swap
    · game_trans [(PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind
        fun s => kReal (List.ofFn fun i => (s i).val)]
      · simpa only [PMF.bind_map, Function.comp_def] using
          Game.advantage_bind_le_of_closeTo (F.closeTo_replicate_sampleExp n ℓ d) kReal
      · peel_binds s
        simpa only [kReal, ipfeRealBody, ipfeEncryptWith_natCast_val, ZMod.natCast_zmod_val] using
          F.advantage_bind_sampleExp_le n d fun r : ZMod (F.order d) =>
            ipfeRealBody F d ℓ A bit n pair st₀ (List.ofFn fun i => (s i).val) r.val
      · rw [← add_div, one_add_one_eq_two]
  · simp [hv]

private theorem dotProductNat_replicate_zero (q ℓ : ℕ) (v : List ℕ) :
    PrimeOrderGroupFamily.dotProductNat q (List.replicate ℓ 0) v = 0 := by
  unfold PrimeOrderGroupFamily.dotProductNat
  induction ℓ generalizing v with
  | zero => simp
  | succ k ih => cases v with | nil => simp | cons _ xs => simp [List.replicate_succ, ih]

private theorem ipfeSimBody_real_eq_realBody (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ)
    {pair : MessagePair (List ℕ)} (h₀ : pair.msg₀.length = ℓ) (h₁ : pair.msg₁.length = ℓ)
    (st₀ : A.State₀) (a b : ZMod (F.order d)) (β : Fin ℓ → ZMod (F.order d)) :
    ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d) (b • F.generator d)
        ((a * b) • F.generator d) pair st₀ (List.ofFn fun i => (β i).val)) =
      ipfeRealBody F d ℓ A bit n pair st₀
        (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) b.val := by
  have horacle : ipfeSimKeyOracle F ⟨n, d, ℓ, pair, List.ofFn fun i => (β i).val⟩ =
      ipfeSelectiveKeyOracle F d ℓ
        (List.ofFn fun i => (a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i + β i).val) pair := by
    funext req
    unfold ipfeSimKeyOracle ipfeSelectiveKeyOracle
    cases hdec : decodeIPFEVec ℓ req.2 with
    | none => rfl
    | some y =>
      simp only [Option.elim_some]
      split_ifs with hadm
      · rw [ipfeKeyGen_shift_of_admissible F d h₀ h₁ a β
          (decodeIPFEVec_eq_some_iff.mp hdec).2 (of_decide_eq_true hadm)]
      · rfl
  simp only [ipfeSimBody, ipfeRealBody, ProbComp.eval_bind,
    ipfeSimMpk_eq_ipfeMpkOf F d h₀ h₁ a β,
    ipfeSimCiphertext_real_eq_encryptWith F d h₀ h₁ a b β bit,
    ← ipfeKeyGen_shift_of_admissible F d h₀ h₁ a β List.length_replicate
      (by rw [dotProductNat_replicate_zero, dotProductNat_replicate_zero]), horacle]

private theorem advantage_ddhReal_ipfeIdeal_le (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (ipfeToDDHDistinguisher F (fun _ => ℓ) A bit n d)))
      (ipfeSelectiveIdealOn F d ℓ A bit n) ≤ 1 / 2 ^ n := by
  simp only [eval_ddhRealExperiment, ipfeToDDHDistinguisher, ipfeSelectiveIdealOn,
    ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
  peel_binds commit
  rcases commit with ⟨pair, st₀⟩
  by_cases hv : ipfeValidPair ℓ pair = true
  · obtain ⟨h₀, h₁⟩ : pair.msg₀.length = ℓ ∧ pair.msg₁.length = ℓ := by
      simpa [ipfeValidPair] using hv
    simp only [hv, ↓reduceIte]
    let sim (a b : ZMod (F.order d)) (beta : List ℕ) : Game :=
      ProbComp.eval (ipfeSimBody F ℓ A bit n d (a • F.generator d) (b • F.generator d)
        ((a * b) • F.generator d) pair st₀ beta)
    refine (congrArg (Game.advantage _) (?_ : _ =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).bind fun β =>
            sim a b (List.ofFn fun i => (β i).val))).trans_le ?_
    · symm
      drop_uniform with a
      peel_binds r
      simp_rw [sim, ipfeSimBody_real_eq_realBody F d A bit n h₀ h₁ st₀ a r]
      relabel_uniform (Equiv.addLeft fun i => a * ipfeDeltaFin (q := F.order d) pair h₀ h₁ i)
    · peel_binds a b
      simpa only [PMF.bind_map, Function.comp_def] using
        Game.advantage_bind_le_of_closeTo (F.closeTo_replicate_sampleExp n ℓ d) (sim a b)
  · simp [hv, PMF.bind_const]

/-- **Concrete ABDP15 DDH-to-IPFE advantage bound**: for any group setup law `setup`, any
dimension schedule `ℓ`, any selective adversary `A`, and every security parameter `n`, the
selective IND-CPA advantage of `A` against strict-PPT DDH-IPFE is bounded by the sum of the DDH
advantages of `ipfeToDDHDistinguisher ... false` and `ipfeToDDHDistinguisher ... true` plus the
explicit `sampleExp` sampling slack `6 / 2 ^ n` (strictly `< 1` for all `n ≥ 3`). -/
theorem advantage_ipfeSelectiveGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (n : ℕ) :
    Game.advantage (ipfeSelectiveGame F setup ℓ A false n)
        (ipfeSelectiveGame F setup ℓ A true n) ≤
      Game.advantage
          (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A false) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A false) n) +
        Game.advantage
          (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A true) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F ℓ A true) n) +
        6 / 2 ^ n := by
  have hreal : ∀ bit : Bool,
      Game.advantage (ipfeSelectiveGame F setup ℓ A bit n)
        (F.ddhRealGame setup (ipfeToDDHDistinguisher F ℓ A bit) n) ≤ 3 / 2 ^ n := fun bit => by
    simp only [ipfeSelectiveGame, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup,
      PMF.monad_bind_eq_bind]
    peel_binds d
    change Game.advantage (ipfeSelectiveOn F d (ℓ n) A bit n)
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (ipfeToDDHDistinguisher F (fun _ => ℓ n) A bit n d))) ≤ _
    game_trans using [advantage_ipfeSelective_ideal_le F d (ℓ n) A bit n,
      advantage_ddhReal_ipfeIdeal_le F d (ℓ n) A bit n]
  game_trans using [hreal false, le_rfl,
    ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true F setup ℓ A n, le_rfl, hreal true]

/-- **DDH implies selective IND-CPA security of strict-PPT Inner-Product Functional Encryption**
(library formulation of the ABDP15 1-slot DDH-IPFE reduction over `PrimeOrderGroupFamily`): under
`F.DDH setup` and any unary polynomial-time dimension schedule `ℓ`, every uniform strict (oracle)
PPT selective adversary has negligible advantage in `ipfeSelectiveGame F setup ℓ`. -/
theorem DDH.ipfe_selectiveINDCPA {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IPFESelectiveINDCPA F setup ℓ := by
  intro A hA
  have h₀ := hDDH _ (isPPT_ipfeToDDHDistinguisher F hℓ hA false)
  have h₁ := hDDH _ (isPPT_ipfeToDDHDistinguisher F hℓ hA true)
  negligible using fun n => advantage_ipfeSelectiveGame_le F setup ℓ A n


/-! ### IPFE negative attack witnesses and non-vacuity checks -/

private def ipfeCtDecoder : PartialDecoder (encProd encBits (encList encBits)) :=
  PartialDecoder.pair (.ofDecoder Decoder.bits) (PartialDecoder.list (.ofDecoder Decoder.bits))

private def ipfeMpkDecoder :
    PartialDecoder (encProd encBits (encProd encBits (encList encBits))) :=
  PartialDecoder.pair (.ofDecoder Decoder.bits)
    (PartialDecoder.pair (.ofDecoder Decoder.bits) (PartialDecoder.list (.ofDecoder Decoder.bits)))

private def ipfeLeakedMpkDecoder :
    PartialDecoder (encProd encBits (encProd encBits (encList encNat))) :=
  PartialDecoder.pair (.ofDecoder Decoder.bits)
    (PartialDecoder.pair (.ofDecoder Decoder.bits) (PartialDecoder.list (.ofDecoder Decoder.nat)))

private def decodeIPFECt (w : List Bool) : IPFECiphertext :=
  (ipfeCtDecoder.decode w).elim ⟨[], []⟩ fun (c0, cWords) => ⟨c0, cWords⟩

private theorem decodeIPFECt_enc (ct : IPFECiphertext) :
    decodeIPFECt (encIPFECiphertext ct) = ct := by
  have hraw : encIPFECiphertext ct = encProd encBits (encList encBits) (ct.c0Word, ct.cWords) := by
    simp [encIPFECiphertext_apply]
  rw [decodeIPFECt, hraw, ipfeCtDecoder.decode_enc]
  rfl

@[local fun_prop] private theorem computableInPolyTime_decodeIPFECt {γ : Type}
    {encIn : γ ↪ List Bool} {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeIPFECt (w a)) encIn encIPFECiphertext :=
  (ipfeCtDecoder.computable.comp hw).optionElimWithInput
    (.const (⟨[], []⟩ : IPFECiphertext))
    ((by realize_ppt : ComputableInPolyTime
      (fun p : γ × (List Bool × List (List Bool)) =>
        let ct := p.2
        (⟨ct.1, ct.2⟩ : IPFECiphertext))
      (encProd encIn (encProd encBits (encList encBits))) encIPFECiphertext).of_enc_eq fun _ => rfl)

private def decodeIPFELeakedMskExps (w : List Bool) : List ℕ :=
  (ipfeLeakedMpkDecoder.decode w).elim [] fun (_, (_, exps)) => exps

private theorem decodeIPFELeakedMskExps_enc (F : PrimeOrderGroupFamily) (mpk : IPFEMpk F)
    (msk : IPFEMsk) :
    decodeIPFELeakedMskExps (encProd (encIPFEMpk F) encIPFEMsk (mpk, msk)) = msk.skExps := by
  have hraw : encProd (encIPFEMpk F) encIPFEMsk (mpk, msk) =
      encProd encBits (encProd encBits (encList encNat))
        (encIPFEMpk F mpk, (encUnary msk.dim, msk.skExps)) := by
    simp [encProd, encIPFEMsk_apply]
  rw [decodeIPFELeakedMskExps, hraw, ipfeLeakedMpkDecoder.decode_enc]
  rfl

@[local fun_prop] private theorem computableInPolyTime_decodeIPFELeakedMskExps {γ : Type}
    {encIn : γ ↪ List Bool} {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeIPFELeakedMskExps (w a)) encIn (encList encNat) :=
  (ipfeLeakedMpkDecoder.computable.comp hw).optionElimWithInput (.const [])
    ((by realize_ppt : ComputableInPolyTime
      (fun p : γ × (List Bool × (List Bool × List ℕ)) =>
        let pair := p.2
        let msk := pair.2
        msk.2)
      (encProd encIn (encProd encBits (encProd encBits (encList encNat))))
      (encList encNat)).of_enc_eq fun _ => rfl)

private def decodeIPFEPkHead (w : List Bool) : List Bool :=
  (ipfeMpkDecoder.decode w).elim [] fun (_, (_, pkWords)) => pkWords.headD []

private theorem decodeIPFEPkHead_enc (F : PrimeOrderGroupFamily) (mpk : IPFEMpk F) :
    decodeIPFEPkHead (encIPFEMpk F mpk) = mpk.pkWords.headD [] := by
  have hraw : encIPFEMpk F mpk =
      encProd encBits (encProd encBits (encList encBits))
        (F.encDesc mpk.desc, (encUnary mpk.dim, mpk.pkWords)) := by
    simp [encIPFEMpk_apply]
  rw [decodeIPFEPkHead, hraw, ipfeMpkDecoder.decode_enc]
  rfl

@[local fun_prop] private theorem computableInPolyTime_decodeIPFEPkHead {γ : Type}
    {encIn : γ ↪ List Bool} {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeIPFEPkHead (w a)) encIn encBits :=
  (ipfeMpkDecoder.computable.comp hw).optionElimWithInput (.const [])
    ((by realize_ppt : ComputableInPolyTime
      (fun p : γ × (List Bool × (List Bool × List (List Bool))) =>
        let pair := p.2
        let rest := pair.2
        rest.2.headD [])
      (encProd encIn (encProd encBits (encProd encBits (encList encBits)))) encBits).of_enc_eq
      fun _ => rfl)

/-- Broken IPFE variant whose master public key leaks the entire master secret key `msk`. -/
@[expose] noncomputable def leakyIPFESelectiveGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ℓ : ℕ → ℕ)
    (A : SelectiveFEAdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval do
    let (pair, st₀) ← A.commit n
    if ipfeValidPair (ℓ n) pair then
      let (mpk, msk) ← ipfeSetup F d (ℓ n) n
      let leakedMpk := encProd (encIPFEMpk F) encIPFEMsk (mpk, msk)
      let skNull := encIPFESk (ipfeKeyGen F d msk (List.replicate (ℓ n) 0))
      let oracle := ipfeSelectiveKeyOracle F d (ℓ n) msk.skExps pair
      let st₁ ← (A.preQuery n st₀ leakedMpk skNull).run oracle
      let ct ← ipfeEncrypt F n mpk (pair.select bit)
      (A.guess n st₁ (encIPFECiphertext ct)).run oracle
    else
      return false

private theorem wordSub_ipfeEncryptWith_headD (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (s₀ : ℕ) (ss : List ℕ) (x₀ : ℕ) (xs : List ℕ) (r : ℕ) :
    let ct := ipfeEncryptWith F (ipfeMpkOf F d ℓ (s₀ :: ss)) (x₀ :: xs) r
    F.wordSub d (ct.cWords.headD []) (F.smul (d, s₀, ct.c0Word)) =
      F.encode d ((x₀ : ZMod (F.order d)) • F.generator d) := by
  simp only [ipfeEncryptWith, ipfeMpkOf, List.map_cons, List.zip_cons_cons, List.headD_cons,
    F.smul_encode, F.add_encode, F.wordSub_encode, smul_smul, ← add_smul, ← sub_smul]
  congr 2
  ring

/-- Selective adversary attacking `leakyIPFESelectiveGame` on `x₀ = [1, 2]`, `x₁ = [2, 0]`
(`ℓ = 2`): queries the non-zero admissible key `y = [2, 1]` and uses the leaked `msk` to decrypt
coordinate `[1, 0]`. -/
noncomputable def leakyIPFEAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) :
    SelectiveFEAdversaryOf (List ℕ) where
  State₀ := Unit
  encState₀ := encUnit
  State₁ := List Bool
  encState₁ := encBits
  commit _ := pure (⟨[1, 2], [2, 0]⟩, ())
  preQuery _ _ leakedMpk _ := do
    let _ ← ProbOracleComp.query ((), encList encNat [2, 1])
    return leakedMpk
  guess _ leakedMpk ctWord :=
    let ct := decodeIPFECt ctWord
    let s₀ := (decodeIPFELeakedMskExps leakedMpk).headD 0
    let decWord := F.wordSub d (ct.cWords.headD []) (F.smul (d, s₀, ct.c0Word))
    pure (decide (decWord = F.encode d ((2 : ZMod (F.order d)) • F.generator d)))

/-- Uniform strict (oracle) PPT certificate for `leakyIPFEAdversary F d` (input-reading,
oracle-querying `SelectiveFEAdversaryOf.IsPPT (encList encNat)` witness). -/
theorem isPPT_leakyIPFEAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (leakyIPFEAdversary F d).IsPPT (encList encNat) where
  commit := by realize_ppt [leakyIPFEAdversary]
  preQuery := isOraclePPTOn_constQuery_ignore (encList encNat [2, 1])
    (by fun_prop : ComputableInPolyTime (fun x : FESelectivePreInput Unit => x.mpk)
      (encFESelectivePreInput Unit encUnit) encBits)
  guess := by
    let encG := encFEGuessInput (List Bool) encBits
    have hdec : ComputableInPolyTime
        (fun x : FEGuessInput (List Bool) =>
          let ct := decodeIPFECt x.ct
          F.wordSub d (ct.cWords.headD [])
            (F.smul (d, (decodeIPFELeakedMskExps x.state).headD 0, ct.c0Word)))
        encG encBits := by realize_ppt
    have hcmp := hdec.decide_eq' (.const (F.encode d ((2 : ZMod (F.order d)) • F.generator d)))
    exact (hcmp.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => rfl

/-- **Negative attack witness for broken (key-leaking) IPFE**: on any prime-order group `d`,
`leakyIPFEAdversary F d` breaks `leakyIPFESelectiveGame` at `ℓ = 2` with advantage `1`. -/
theorem leakyIPFE_selective_advantage_eq_one (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    Game.advantage
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) false n)
      (leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) true n) = 1 := by
  have h12 : F.generator d ≠ ((2 : ZMod (F.order d)) • F.generator d) := by
    intro h
    have h12' : (1 : ZMod (F.order d)) = 2 := F.smul_generator_injective d (by simpa using h)
    exact one_ne_zero (by linear_combination -h12' : (1 : ZMod (F.order d)) = 0)
  have heval : ∀ bit : Bool,
      leakyIPFESelectiveGame F (fun _ => PMF.pure d) (fun _ => 2)
        (leakyIPFEAdversary F d) bit n = PMF.pure bit := by
    intro bit
    simp only [leakyIPFESelectiveGame, leakyIPFEAdversary, ipfeValidPair, ipfeSetup, ipfeEncrypt,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      List.length_cons, List.length_nil, decide_true, Bool.and_self, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, bind_assoc,
      pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun s hs => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun r _ => ?_).trans (PMF.bind_const _ _)
    rcases List.length_eq_two.mp (length_of_mem_support_replicate hs) with ⟨s₀, s₁, rfl⟩
    simp only [decodeIPFELeakedMskExps_enc, decodeIPFECt_enc, List.headD_cons]
    cases bit
    · simp only [MessagePair.select_false, wordSub_ipfeEncryptWith_headD, Nat.cast_one, one_smul,
        (F.encode_injective d).eq_iff, h12, decide_false]
    · simp only [MessagePair.select_true, wordSub_ipfeEncryptWith_headD, Nat.cast_ofNat,
        decide_true]
  rw [heval false, heval true]
  simp [Game.succProbability]

private noncomputable def ipfeConstGroupTable (F : PrimeOrderGroupFamily) (d : F.Desc) :
    List (ℕ × List Bool) :=
  (List.range (F.order d)).map fun s => (s, F.smul (d, s, F.encode d (F.generator d)))

/-- Uniform strict (oracle) PPT adversary breaking `ipfeSelectiveGame` directly on any constant
prime-order group setup `fun _ => PMF.pure d` at dimension `ℓ = 1`: queries the admissible key
`[0]`, recovers `s₀ mod q` from `mpk` via the constant table `ipfeConstGroupTable F d`, and
decrypts `[1]` to distinguish `x₀ = [0]` from `x₁ = [1]`. -/
noncomputable def ipfeConstGroupAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) :
    SelectiveFEAdversaryOf (List ℕ) where
  State₀ := Unit
  encState₀ := encUnit
  State₁ := ℕ
  encState₁ := encNat
  commit _ := pure (⟨[0], [1]⟩, ())
  preQuery _ _ mpkWord _ := do
    let _ ← ProbOracleComp.query ((), encList encNat [0])
    let pk₀ := decodeIPFEPkHead mpkWord
    let found := (ipfeConstGroupTable F d).find? fun entry => entry.2 == pk₀
    return found.elim 0 Prod.fst
  guess _ s₀ ctWord :=
    let ct := decodeIPFECt ctWord
    let decWord := F.wordSub d (ct.cWords.headD []) (F.smul (d, s₀, ct.c0Word))
    pure (decide (decWord = F.encode d (F.generator d)))

/-- Uniform strict (oracle) PPT certificate for `ipfeConstGroupAdversary F d`. -/
theorem isPPT_ipfeConstGroupAdversary (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (ipfeConstGroupAdversary F d).IsPPT (encList encNat) where
  commit := by realize_ppt [ipfeConstGroupAdversary]
  preQuery := isOraclePPTOn_constQuery_ignore (encList encNat [0])
    (by
      let encPre := encFESelectivePreInput Unit encUnit
      have htest : ComputableInPolyTime
          (fun p : FESelectivePreInput Unit × (ℕ × List Bool) =>
            p.2.2 == decodeIPFEPkHead p.1.mpk)
          (encProd encPre (encProd encNat encBits)) encBool :=
        ComputableInPolyTime.of_enc_eq
          (by realize_ppt : ComputableInPolyTime
            (fun p : FESelectivePreInput Unit × (ℕ × List Bool) =>
              decide (p.2.2 = decodeIPFEPkHead p.1.mpk))
            (encProd encPre (encProd encNat encBits)) encBool)
          fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      have hfind : ComputableInPolyTime
          (fun x : FESelectivePreInput Unit =>
            (ipfeConstGroupTable F d).find? fun entry => entry.2 == decodeIPFEPkHead x.mpk)
          encPre (encSilentOption (encProd encNat encBits)) :=
        ComputableInPolyTime.findWithInput (.const (ipfeConstGroupTable F d)) htest
      exact hfind.optionElimWithInput (.const (0 : ℕ)) (by fun_prop))
  guess := by
    let encG := encFEGuessInput ℕ encNat
    have hdec : ComputableInPolyTime
        (fun x : FEGuessInput ℕ =>
          let ct := decodeIPFECt x.ct
          F.wordSub d (ct.cWords.headD []) (F.smul (d, x.state, ct.c0Word)))
        encG encBits := by realize_ppt
    have hcmp := hdec.decide_eq' (.const (F.encode d (F.generator d)))
    exact (hcmp.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => rfl

private theorem find_ipfeConstGroupTable_smul (F : PrimeOrderGroupFamily) (d : F.Desc) (s₀ : ℕ) :
    let pk₀ := F.smul (d, s₀, F.encode d (F.generator d))
    ∃ s₀' w, (ipfeConstGroupTable F d).find? (fun e => e.2 == pk₀) = some (s₀', w) ∧
      ipfeMpkOf F d 1 [s₀] = ipfeMpkOf F d 1 [s₀'] := by
  intro pk₀
  have hmem : (s₀ % F.order d, pk₀) ∈ ipfeConstGroupTable F d := by
    refine List.mem_map.mpr
      ⟨s₀ % F.order d, List.mem_range.mpr (Nat.mod_lt s₀ (F.prime_order d).pos), Prod.ext rfl ?_⟩
    simp only [pk₀, F.smul_encode, ZMod.natCast_mod]
  have hfound : ∃ entry, (ipfeConstGroupTable F d).find? (fun e => e.2 == pk₀) = some entry := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨(s₀ % F.order d, pk₀), hmem, beq_self_eq_true pk₀⟩
  rcases hfound with ⟨⟨s₀', w⟩, hfind⟩
  have hw_eq : w = pk₀ := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  rcases List.mem_map.mp (List.mem_of_find?_eq_some hfind) with ⟨t, _, ht⟩
  rcases Prod.mk.inj ht with ⟨rfl, hw'⟩
  exact ⟨t, w, hfind, by simp [ipfeMpkOf, pk₀, hw'.trans hw_eq]⟩

/-- **Direct negative attack on `ipfeSelectiveGame` (constant group)**: on any fixed prime-order
group `d`, `ipfeConstGroupAdversary F d` breaks `ipfeSelectiveGame F (fun _ => PMF.pure d)
(fun _ => 1)` with exact advantage `1`. -/
theorem ipfeConstGroup_advantage_eq_one (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    Game.advantage
      (ipfeSelectiveGame F (fun _ => PMF.pure d) (fun _ => 1)
        (ipfeConstGroupAdversary F d) false n)
      (ipfeSelectiveGame F (fun _ => PMF.pure d) (fun _ => 1)
        (ipfeConstGroupAdversary F d) true n) = 1 := by
  have heval : ∀ bit : Bool,
      ipfeSelectiveGame F (fun _ => PMF.pure d) (fun _ => 1)
        (ipfeConstGroupAdversary F d) bit n = PMF.pure bit := by
    intro bit
    simp only [ipfeSelectiveGame, ipfeConstGroupAdversary, ipfeValidPair, ipfeSetup, ipfeEncrypt,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      List.length_cons, List.length_nil, decide_true, Bool.and_self, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, bind_assoc,
      pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun s hs => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure bit)
      fun r _ => ?_).trans (PMF.bind_const _ _)
    rcases List.length_eq_one_iff.mp (length_of_mem_support_replicate hs) with ⟨s₀, rfl⟩
    rcases find_ipfeConstGroupTable_smul F d s₀ with ⟨s₀', w, hfind, hmpk_eq⟩
    simp only [decodeIPFEPkHead_enc, decodeIPFECt_enc, ipfeMpkOf, List.map_cons, List.headD_cons]
    change PMF.pure (decide (
      let ct := ipfeEncryptWith F (ipfeMpkOf F d 1 [s₀])
        ((⟨[0], [1]⟩ : MessagePair _).select bit) r
      F.wordSub d (ct.cWords.headD [])
        (F.smul (d, ((ipfeConstGroupTable F d).find? fun entry =>
          entry.2 == F.smul (d, s₀, F.encode d (F.generator d))).elim 0 Prod.fst, ct.c0Word)) =
      F.encode d (F.generator d))) = PMF.pure bit
    rw [hfind, Option.elim_some, hmpk_eq]
    cases bit
    · simp only [MessagePair.select_false, wordSub_ipfeEncryptWith_headD, Nat.cast_zero, zero_smul,
        (F.encode_injective d).eq_iff, (F.generator_ne_zero d).symm, decide_false]
    · simp only [MessagePair.select_true, wordSub_ipfeEncryptWith_headD, Nat.cast_one, one_smul,
        decide_true]
  rw [heval false, heval true]
  simp [Game.succProbability]

/-- **Direct refutation of `IPFESelectiveINDCPA` on a constant group**: `IPFESelectiveINDCPA`
fails for any constant prime-order group setup `fun _ => PMF.pure d` at `ℓ = 1`. -/
theorem not_ipfeSelectiveINDCPA_const (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ IPFESelectiveINDCPA F (fun _ => PMF.pure d) (fun _ => 1) := fun h =>
  not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h (ipfeConstGroupAdversary F d) (isPPT_ipfeConstGroupAdversary F d)).congr
      (ipfeConstGroup_advantage_eq_one F d))

/-- Non-degenerate concrete IPFE parameter check (`q = 7`, `ℓ = 2`): `x₀ = [1, 2] ≠ [2, 0] = x₁`,
`y = [2, 1]` is admissible (`⟨y, x₀⟩ = 4 = ⟨y, x₁⟩ mod 7`), and `y' = [1, 0]` distinguishes them. -/
theorem ipfe_nondegenerate_q7_witness :
    Nat.Prime 7 ∧
      ([1, 2] : List ℕ) ≠ [2, 0] ∧
      PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [1, 2] =
        PrimeOrderGroupFamily.dotProductNat 7 [2, 1] [2, 0] ∧
      PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [1, 2] ≠
        PrimeOrderGroupFamily.dotProductNat 7 [1, 0] [2, 0] := by
  decide

/-- Concrete `< 1` regime check for the `sampleExp` sampling slack `6 / 2 ^ n` in
`advantage_ipfeSelectiveGame_le`: strictly below `1` whenever `3 ≤ n`. -/
theorem ipfeConcreteSlack_lt_one {n : ℕ} (hn : 3 ≤ n) : (6 : ℝ≥0) / (2 : ℝ≥0) ^ n < 1 := by
  rw [div_lt_one (by positivity)]
  have h8 : (8 : ℕ) ≤ 2 ^ n :=
    (by norm_num : (8 : ℕ) = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by norm_num) hn)
  exact_mod_cast (by omega : 6 < 2 ^ n)

end Cslib.Crypto.AdvancedEnc
