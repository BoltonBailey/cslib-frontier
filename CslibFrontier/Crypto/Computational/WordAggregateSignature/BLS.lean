/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.WordAggregateSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Naive BLS aggregate signatures and the rogue-key attack

This module instantiates the **naive** Boneh–Lynn–Shacham (BLS) aggregate signature scheme
([BonehShoup2023], Section 15.5.2, equation (15.10), p. 630)—without message augmentation or
proofs of possession ([BonehShoup2023], Section 15.5.3)—as a `WordAggregateSignatureScheme` over a
`BiDecodablePairingGroupFamily` (`Cslib.Crypto.BiDecodablePairingGroupFamily`, imported from
`CslibFrontier.Crypto.Computational.Pairing.Decodable`), and formalizes the rogue public-key attack
([BonehShoup2023], Section 15.5.2.1, equation (15.12), p. 631) refuting aggregate unforgeability
(`not_asig_naiveBLS` : `¬ (naiveBLS P d hd H hH).ASIG`, refuting Attack Game 15.2 / Definition
15.5 of [BonehShoup2023], Section 15.5.2.2, p. 632, tracked in `#5739`).

Given a target public key `pk₁ = sk₁ • g₁ ∈ G₁`, the rogue-key adversary `rogueKeyForger` chooses
any scalar `skAdv : ℕ` and fresh message `msg`, publishes the rogue second key
`pk₂ = skAdv • g₁ - pk₁` (computed in word form as `skAdv • g₁ + (q - 1) • pk₁`) with no signing
queries, and outputs `([pk₁, pk₂], [msg, msg], skAdv • H(msg))`. By bilinearity of `P.pair`,
`e(skAdv • H(msg), g₁) = e(H(msg), pk₁) + e(H(msg), pk₂)`, so the forgery wins
`WordAggregateSignatureScheme.asigGame` with probability `1` at every security parameter `n`
(`succProbability_asigGame_rogueKeyForger`).

## Scope

* **Model and issue tracking (`#5739`):** Formalizes naive BLS aggregate signatures (`naiveBLS`)
  and the rogue-key attack (`rogueKeyForger`) directly against
  `WordAggregateSignatureScheme.ASIG` / `asigGame`
  (`CslibFrontier/Crypto/Computational/WordAggregateSignature.lean`) and `PairingGroupFamily` /
  `BiDecodablePairingGroupFamily` (`CslibFrontier/Crypto/Computational/Pairing.lean`,
  `CslibFrontier/Crypto/Computational/Pairing/Decodable.lean`), matching [BonehShoup2023],
  Section 15.5.2 (pp. 630–632). Single-user BLS EUF-CMA security is in
  `CslibFrontier/Crypto/Computational/Pairing/BLSSecurity.lean`; rogue-key defenses (message
  augmentation or proofs of possession, [BonehShoup2023], Section 15.5.3, pp. 633–634) are not
  formalized here.
* **Parameter tagging (`WordAggregateSignatureScheme.base`):** Because
  `WordAggregateSignatureScheme.base` is a `WordSignatureScheme` whose `sign` and `verify` do not
  receive `param`, `naiveBLS` takes a deterministic polynomial-time group schedule
  `d : ℕ → P.G₀.Desc` and tags public keys, secret keys, and `param` with the unary security
  parameter `n`. Aggregate correctness (`aggregateVerify_aggregate_naiveBLS`) is proved for every
  equal-length vector whose public keys carry the matching parameter `n` (which covers all keys
  sampled by `base.keyGen n`).
* **Hash function (`H`):** Modeled as a deterministic polynomial-time map `(d' : P.G₀.Desc) →
  List Bool → P.G₀.Carrier d'`; the rogue-key attack wins with probability `1` for every such `H`
  and every schedule `d`.

## Main definitions

* `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLS`: naive BLS aggregate signature scheme
  ([BonehShoup2023], §15.5.2, eq. (15.10), p. 630) over a `BiDecodablePairingGroupFamily`.
* `Cslib.Crypto.WordAggregateSignatureScheme.rogueKeyForger`: deterministic strict PPT rogue-key
  forger over any `PairingGroupFamily`, computing `pk₂ = skAdv • g₁ - pk₁` ([BonehShoup2023],
  §15.5.2.1, eq. (15.12), p. 631).

## Main results

* `Cslib.Crypto.WordAggregateSignatureScheme.blsParamIdx_of_mem_support_blsBase_keyGen`: keys
  sampled by `blsBase.keyGen n` carry parameter tag `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.aggregateVerify_aggregate_naiveBLS`: completeness of
  aggregation on equal-length valid signatures whose public keys match parameter `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.isOraclePPT_rogueKeyForger`,
  `Cslib.Crypto.WordAggregateSignatureScheme.succProbability_asigGame_rogueKeyForger`: the
  rogue-key forger is strict oracle-PPT and succeeds with probability `1` at every `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.not_asig_naiveBLS`: naive BLS fails
  `WordAggregateSignatureScheme.ASIG` for every `BiDecodablePairingGroupFamily`, polynomial-time
  group schedule `d`, and polynomial-time hash `H` ([BonehShoup2023], §15.5.2.2, Attack Game 15.2 /
  Definition 15.5, p. 632).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.4 (Definition 15.2, p. 625) and Section 15.5.2 (equation (15.10), equation (15.12),
  Attack Game 15.2, Definition 15.5, pp. 630–632).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM AggregateSignature
open scoped NNReal ENNReal

namespace WordAggregateSignatureScheme

/-- Decode the unary parameter prefix of a word framed by `encProd encUnary _`. -/
@[expose] def blsParamIdx (w : List Bool) : ℕ :=
  ((Decoder.unary.pair Decoder.bits).decode w).fst

@[simp, nolint simpNF]
theorem blsParamIdx_enc {α : Type} (enc : α ↪ List Bool) (n : ℕ) (a : α) :
    blsParamIdx (encProd encUnary enc (n, a)) = n := by
  simp only [blsParamIdx, Decoder.pair, encProd_apply, undelimit_delimit_append, Decoder.unary,
    encUnary_apply, List.length_replicate]

@[local fun_prop]
private theorem computableInPolyTime_blsParamIdx_app {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => blsParamIdx (w a)) enc encUnary :=
  ((Decoder.unary.pair Decoder.bits).computableInPolyTime.comp hw).fst'

private abbrev optionGroupStep {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (elem : ℕ → α → Option (List Bool)) (n : ℕ) (acc : Option (List Bool)) (a : α) :
    Option (List Bool) :=
  acc.elim none fun accW =>
    (elem n a).elim none fun elemW => some (F.add (d n, accW, elemW))

private abbrev blsAggregateElem (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (sig : List Bool) : Option (List Bool) :=
  if P.isElem₀ (d n, sig) then some sig else none

private abbrev blsVerifyElem (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (pair : List Bool × List Bool) : Option (List Bool) :=
  let dn := d n
  let pkWord := ((Decoder.unary.pair Decoder.bits).decode pair.fst).snd
  if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.isElem₁ (dn, pkWord) then
    some (P.pairEncoded (dn, P.G₀.encode dn (H dn pair.snd), pkWord))
  else
    none

private theorem blsIsElem₀_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₀.Carrier d) : P.isElem₀ (d, P.G₀.encode d x) = true :=
  P.toDecodableG₀.isElem_encode d x

private theorem blsIsElem₁_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₁.Carrier d) : P.isElem₁ (d, P.G₁.encode d x) = true :=
  P.G₁Dec.isElem_encode d x

private theorem blsExists_encode₀ {P : BiDecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} (h : P.isElem₀ (d, w) = true) :
    ∃ x : P.G₀.Carrier d, w = P.G₀.encode d x :=
  (Option.isSome_iff_exists.mp h).imp fun _ => P.encode_eq_of_decode₀_eq_some

private theorem blsExists_encode₁ {P : BiDecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} (h : P.isElem₁ (d, w) = true) :
    ∃ x : P.G₁.Carrier d, w = P.G₁.encode d x :=
  (P.G₁Dec.exists_decode_eq_some_of_isElem h).imp fun _ hx => hx.2.symm

/-- Single-signature verification predicate for naive BLS signatures. -/
@[expose] def blsBaseVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (pk msg sig : List Bool) : Bool :=
  let dec := (Decoder.unary.pair Decoder.bits).decode pk
  let dn := d dec.fst
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let h := P.G₀.encode dn (H dn msg)
  (pk == encProd encUnary encBits (dec.fst, dec.snd)) &&
    P.isElem₀ (dn, sig) &&
    P.isElem₁ (dn, dec.snd) &&
    (P.pairEncoded (dn, sig, g₁) == P.pairEncoded (dn, h, dec.snd))

/-- Deterministic aggregate signature computation for naive BLS. -/
@[expose] def naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (param : List Bool) (sigs : List (List Bool)) : List Bool :=
  let n := blsParamIdx param
  let dn := d n
  (sigs.foldl
    (fun acc sig => acc.elim none fun accW =>
      (if P.isElem₀ (dn, sig) then some sig else none).elim none fun elemW =>
        some (P.G₀.add (dn, accW, elemW)))
    (some (P.G₀.encode dn 0))).getD (P.G₀.encode dn 0)

/-- Deterministic aggregate signature verification predicate for naive BLS. -/
@[expose] def naiveBLSAggregateVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (param : List Bool)
    (pks ms : List (List Bool)) (sigAg : List Bool) : Bool :=
  let n := blsParamIdx param
  let dn := d n
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let accOpt := (pks.zip ms).foldl
    (fun acc pair => acc.elim none fun accW =>
      (let pkWord := ((Decoder.unary.pair Decoder.bits).decode pair.fst).snd
       if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.isElem₁ (dn, pkWord) then
         some (P.pairEncoded (dn, P.G₀.encode dn (H dn pair.snd), pkWord))
       else none).elim none fun elemW => some (P.GT.add (dn, accW, elemW)))
    (some (P.GT.encode dn 0))
  (param == encProd encUnary P.G₀.encDesc (n, dn)) &&
    (pks.length == ms.length) &&
    P.isElem₀ (dn, sigAg) &&
    (accOpt == some (P.pairEncoded (dn, sigAg, g₁)))

private theorem computableInPolyTime_optionGroupFold
    {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {elem : ℕ → α → Option (List Bool)}
    (helemPoly : ComputableInPolyTime (fun p : ℕ × α => elem p.1 p.2)
      (encProd encUnary encA) (encSilentOption encBits))
    (helem : ∀ n a w, elem n a = some w → ∃ y : F.Carrier (d n), w = F.encode (d n) y)
    {par : γ → ℕ} {list : γ → List α}
    (hpar : ComputableInPolyTime par encIn encUnary)
    (hlist : ComputableInPolyTime list encIn encL) :
    ComputableInPolyTime
      (fun x => (list x).foldl (optionGroupStep F d elem (par x)) (some (F.encode (d (par x)) 0)))
      encIn (encSilentOption encBits) := by
  refine ComputableInPolyTime.foldlWith_inv hpar hlist (by realize_ppt)
    (step := optionGroupStep F d elem) (by realize_ppt [optionGroupStep])
    (fun x acc => ∀ w, acc = some w → ∃ y : F.Carrier (d (par x)), w = F.encode (d (par x)) y)
    (fun _ _ hw => ⟨0, (Option.some.inj hw).symm⟩)
    (fun x acc a _ hacc w hw => by
      cases acc <;> simp only [optionGroupStep, Option.elim_none, Option.elim_some,
        reduceCtorEq] at hw
      cases heq : elem (par x) a <;> simp only [heq, Option.elim_none, Option.elim_some,
        reduceCtorEq, Option.some.injEq] at hw
      obtain ⟨y, rfl⟩ := hacc _ rfl
      obtain ⟨z, rfl⟩ := helem _ _ _ heq
      exact ⟨y + z, hw.symm.trans (F.add_encode _ _ _)⟩)
    ((F.computableInPolyTime_elemLenBound (hd.comp hpar)).unary_add' (.const 1)).polyBounded
    fun _ _ hacc => length_encOption_le encBits fun w hw =>
      (hacc w hw).elim fun y hy => hy ▸ F.length_encode_le_elemLenBound _ y

private theorem computableInPolyTime_blsBaseVerify (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => blsBaseVerify P d H t.fst t.snd.fst t.snd.snd)
      (encProd encBits (encProd encBits encBits)) encBool := by
  realize_ppt [blsBaseVerify]

private theorem computableInPolyTime_naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
        naiveBLSAggregateWord P d t.fst t.snd.snd.snd)
      (encProd encBits (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
      encBits := by
  have _ := computableInPolyTime_optionGroupFold P.G₀ hd (elem := blsAggregateElem P d)
    (by realize_ppt [blsAggregateElem])
    (fun n sig w hw => by
      dsimp only [blsAggregateElem] at hw
      split_ifs at hw with his
      exact Option.some.inj hw ▸ blsExists_encode₀ his)
    (encIn := encProd encBits
      (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
    (par := fun t => blsParamIdx t.1) (list := fun t => t.2.2.2) (by realize_ppt) (by realize_ppt)
  realize_ppt [naiveBLSAggregateWord]

private theorem computableInPolyTime_naiveBLSAggregateVerify (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        naiveBLSAggregateVerify P d H t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd)
      (encProd encBits (encProd (encList encBits) (encProd (encList encBits) encBits)))
      encBool := by
  have _ := computableInPolyTime_optionGroupFold P.GT.toFamily hd (elem := blsVerifyElem P d H)
    (by realize_ppt [blsVerifyElem])
    (fun n pr w hw => by
      dsimp only [blsVerifyElem] at hw
      split_ifs at hw with hcond
      obtain ⟨u, hu⟩ := blsExists_encode₁ (Bool.and_eq_true _ _ |>.mp hcond).2
      exact ⟨P.pair (d n) (H (d n) pr.2) u, by
        rw [← Option.some.inj hw, hu, P.pairEncoded_encode]⟩)
    (encIn := encProd encBits (encProd (encList encBits) (encProd (encList encBits) encBits)))
    (par := fun t => blsParamIdx t.1) (list := fun t => t.2.1.zip t.2.2.1)
    (by realize_ppt) (by realize_ppt)
  realize_ppt [naiveBLSAggregateVerify]

private noncomputable abbrev blsBaseKeyGen (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let dn := d n
  let α ← P.G₀.sampleExp n dn
  let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
  return (encProd encUnary encBits (n, pkWord), encProd encUnary encNat (n, α))

private noncomputable abbrev blsBaseSign (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (sk msg : List Bool) :
    ProbComp (List Bool) :=
  let dec := (Decoder.unary.pair Decoder.nat).decode sk
  let dn := d dec.fst
  pure (P.G₀.smul (dn, dec.snd, P.G₀.encode dn (H dn msg)))

private theorem blsBase_keyGen_ppt (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (blsBaseKeyGen P d) := by
  realize_ppt [blsBaseKeyGen]

private theorem blsBase_sign_ppt (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    IsPPTOn (encProd encBits encBits) encBits fun p => blsBaseSign P d H p.1 p.2 := by
  realize_ppt [blsBaseSign]

private theorem blsBase_verify_sign (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (pk sk : List Bool) (hkeys : (pk, sk) ∈ (blsBaseKeyGen P d n).eval.support)
    (msg sig : List Bool) (hsig : sig ∈ (blsBaseSign P d H sk msg).eval.support) :
    blsBaseVerify P d H pk msg sig = true := by
  supp_cases hkeys with ⟨α, _, rfl, rfl⟩
  supp_cases hsig
  dsimp only [blsBaseVerify]
  rw [Decoder.decode_enc, Decoder.decode_enc]
  simp only [beq_self_eq_true, P.G₁.smul_encode, P.G₀.smul_encode, blsIsElem₀_encode,
    blsIsElem₁_encode, P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply,
    Bool.and_self]

/-- Underlying BLS single-signature `WordSignatureScheme` over a `BiDecodablePairingGroupFamily`,
parameterized by a polynomial-time group schedule `d : ℕ → P.G₀.Desc` and hash `H`. -/
noncomputable def blsBase (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    WordSignatureScheme where
  keyGen := blsBaseKeyGen P d
  sign := blsBaseSign P d H
  verify := blsBaseVerify P d H
  keyGen_ppt := blsBase_keyGen_ppt P d hd
  sign_ppt := blsBase_sign_ppt P d hd H hH
  verify_polyTime := computableInPolyTime_blsBaseVerify P hd hH
  verify_sign := blsBase_verify_sign P d H

/-- Naive BLS aggregate signature scheme ([BonehShoup2023], Section 15.5.2, equation (15.10),
p. 630, without message augmentation or proofs of possession) instantiated as a
`WordAggregateSignatureScheme` over a `BiDecodablePairingGroupFamily`. -/
noncomputable def naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    WordAggregateSignatureScheme where
  setup n := pure (encProd encUnary P.G₀.encDesc (n, d n))
  setup_ppt := (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'.prod hd)).isPPTOn
  base := blsBase P d hd H hH
  aggregate param _ _ sigs := pure (naiveBLSAggregateWord P d param sigs)
  aggregate_ppt := (computableInPolyTime_naiveBLSAggregateWord P hd).isPPTOn
  aggregateVerify := naiveBLSAggregateVerify P d H
  aggregateVerify_polyTime := computableInPolyTime_naiveBLSAggregateVerify P hd hH

/-- Definitional equation unfolding `(blsBase P d hd H hH).verify` to `blsBaseVerify`. -/
theorem blsBase_verify_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (blsBase P d hd H hH).verify = blsBaseVerify P d H := by
  simp only [blsBase]

/-- Public keys sampled by `(blsBase P d hd H hH).keyGen n` carry unary parameter tag `n`. -/
theorem blsParamIdx_of_mem_support_blsBase_keyGen (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval ((blsBase P d hd H hH).keyGen n)).support) :
    blsParamIdx pk = n := by
  supp_cases hmem [blsBase]
  exact blsParamIdx_enc _ _ _

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).setup`. -/
theorem naiveBLS_setup_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) (n : ℕ) :
    (naiveBLS P d hd H hH).setup n = pure (encProd encUnary P.G₀.encDesc (n, d n)) := by
  simp only [naiveBLS]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).base` to `blsBase`. -/
theorem naiveBLS_base_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (naiveBLS P d hd H hH).base = blsBase P d hd H hH := by
  simp only [naiveBLS]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).aggregate` to
`naiveBLSAggregateWord`. -/
theorem naiveBLS_aggregate_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (param : List Bool) (pks ms sigs : List (List Bool)) :
    (naiveBLS P d hd H hH).aggregate param pks ms sigs =
      pure (naiveBLSAggregateWord P d param sigs) := by
  simp only [naiveBLS]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).aggregateVerify` to
`naiveBLSAggregateVerify`. -/
theorem naiveBLS_aggregateVerify_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (naiveBLS P d hd H hH).aggregateVerify = naiveBLSAggregateVerify P d H := by
  simp only [naiveBLS]

/-- `naiveBLSAggregateVerify` rejects non-canonical or mismatched setup parameters. -/
theorem naiveBLSAggregateVerify_eq_false_of_param_ne (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : param ≠ encProd encUnary P.G₀.encDesc (blsParamIdx param, d (blsParamIdx param))) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  simp only [naiveBLSAggregateVerify, beq_false_of_ne h, Bool.false_and]

/-- `naiveBLSAggregateVerify` rejects mismatched public-key and message list lengths. -/
theorem naiveBLSAggregateVerify_eq_false_of_length_ne (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : pks.length ≠ ms.length) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  simp only [naiveBLSAggregateVerify, beq_false_of_ne h, Bool.and_false, Bool.false_and]

/-- `naiveBLSAggregateVerify` rejects non-canonical or out-of-group aggregate signatures. -/
theorem naiveBLSAggregateVerify_eq_false_of_not_isElem₀ (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : P.isElem₀ (d (blsParamIdx param), sigAg) = false) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  simp only [naiveBLSAggregateVerify, h, Bool.and_false, Bool.false_and]

/-- Honest aggregate verification completeness for `naiveBLS`: for every equal-length vector of
signatures passing `base.verify` under public keys carrying parameter `n`, aggregating them passes
`aggregateVerify`. -/
theorem aggregateVerify_aggregate_naiveBLS (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {param : List Bool}
    (hparam : param ∈ (ProbComp.eval ((naiveBLS P d hd H hH).setup n)).support)
    {pks ms sigs : List (List Bool)} (hlen₁ : pks.length = ms.length)
    (hlen₂ : ms.length = sigs.length)
    (hpks : ∀ pk ∈ pks, blsParamIdx pk = n)
    (hver : ∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
      (naiveBLS P d hd H hH).base.verify pks[i] ms[i] sigs[i] = true)
    {sigAg : List Bool}
    (hsigAg : sigAg ∈
      (ProbComp.eval ((naiveBLS P d hd H hH).aggregate param pks ms sigs)).support) :
    (naiveBLS P d hd H hH).aggregateVerify param pks ms sigAg = true := by
  supp_cases hparam [naiveBLS]
  supp_cases hsigAg [naiveBLS_aggregate_eq, naiveBLSAggregateWord]
  have hfold : ∀ (accSig : P.G₀.Carrier (d n)), ∃ totalSig : P.G₀.Carrier (d n),
      sigs.foldl (optionGroupStep P.G₀ d (blsAggregateElem P d) n)
          (some (P.G₀.encode (d n) accSig)) = some (P.G₀.encode (d n) totalSig) ∧
        (pks.zip ms).foldl (optionGroupStep P.GT.toFamily d (blsVerifyElem P d H) n)
          (some (P.GT.encode (d n) (P.pair (d n) accSig (P.G₁.generator (d n))))) =
          some (P.GT.encode (d n) (P.pair (d n) totalSig (P.G₁.generator (d n)))) := by
    induction pks generalizing ms sigs with
    | nil =>
      rcases ms with _ | _ <;> rcases sigs with _ | _ <;>
        first | exact fun accSig => ⟨accSig, rfl, rfl⟩ | simp at hlen₁ hlen₂
    | cons pk pks ih =>
      rcases ms with _ | ⟨m, ms⟩ <;> rcases sigs with _ | ⟨s, sigs⟩ <;> simp at hlen₁ hlen₂
      intro accSig
      have hv0 := hver 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      dsimp only [naiveBLS, blsBase, blsBaseVerify, List.getElem_cons_zero] at hv0
      rw [show ((Decoder.unary.pair Decoder.bits).decode pk).1 = n from
        hpks pk List.mem_cons_self] at hv0
      simp only [Bool.and_eq_true, beq_iff_eq] at hv0
      rcases hv0 with ⟨⟨⟨hpk, hs⟩, hpkW⟩, hpair⟩
      obtain ⟨σ, rfl⟩ := blsExists_encode₀ hs
      obtain ⟨u, hu⟩ := blsExists_encode₁ hpkW
      rw [hu] at hpk hpair
      subst hpk
      simpa only [List.foldl_cons, List.zip_cons_cons, optionGroupStep, blsAggregateElem,
        blsVerifyElem, Option.elim_some, Decoder.decode_enc, beq_self_eq_true, Bool.and_self,
        blsIsElem₀_encode, blsIsElem₁_encode, ↓reduceIte, P.G₀.add_encode, P.pairEncoded_encode,
        P.GT.add_encode,
        ← P.GT.encode_injective (d n) (by simpa only [P.pairEncoded_encode] using hpair),
        ← LinearMap.add_apply, ← map_add] using
        ih hlen₁ hlen₂ (fun _ hm => hpks _ (List.mem_cons_of_mem _ hm))
          (fun i h₁ h₂ h₃ => hver (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
            (Nat.succ_lt_succ h₃)) (accSig + σ)
  obtain ⟨totalSig, hfoldSig, hfoldGT⟩ := hfold 0
  simp only [map_zero, LinearMap.zero_apply] at hfoldGT
  dsimp only [naiveBLS, naiveBLSAggregateVerify]
  rw [blsParamIdx_enc, hfoldSig, Option.getD_some, hfoldGT]
  simp only [blsIsElem₀_encode, P.pairEncoded_encode, hlen₁, beq_self_eq_true, Bool.and_self]

/-- Deterministic strict PPT rogue-key adversary ([BonehShoup2023], Section 15.5.2.1, equation
(15.12), p. 631): given target key `pk`, computes the rogue key `pk₂ = skAdv • g₁ - pk` (as
`skAdv • g₁ + (q - 1) • pk`), makes zero signing queries, and outputs
`([pk, pk₂], [msg, msg], skAdv • H(msg))`. -/
@[expose] def rogueKeyForger (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool) :
    ASIGForger :=
  fun ⟨⟨n, _⟩, pk⟩ =>
    let dn := d n
    let g₁ := P.G₁.encode dn (P.G₁.generator dn)
    let pkWord := ((Decoder.unary.pair Decoder.bits).decode pk).snd
    let advPK := P.G₁.smul (dn, skAdv, g₁)
    let invPk := P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)
    let rogueWord := P.G₁.add (dn, advPK, invPk)
    let pk₂ := encProd encUnary encBits (n, rogueWord)
    let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
    pure ([pk, pk₂], [msg, msg], sigAg)

/-- `rogueKeyForger` is uniform strict oracle-PPT (`IsOraclePPTOn asigInputEnc asigOutputEnc`). -/
theorem isOraclePPT_rogueKeyForger (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) :
    IsOraclePPTOn asigInputEnc asigOutputEnc (rogueKeyForger P d H skAdv msg) := by
  realize_ppt [rogueKeyForger]

/-- Concrete rogue-key verification witness: pairing any target key word `u : P.G₁.Carrier (d n)`
with `pk₂ = (skAdv • g₁) + (q - 1) • u` passes `naiveBLSAggregateVerify` on `[msg, msg]` with
`sigAg = skAdv • H(msg)`. -/
theorem aggregateVerify_naiveBLS_roguePair (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n skAdv : ℕ) (u : P.G₁.Carrier (d n)) (msg : List Bool) :
    let dn := d n
    let pk := encProd encUnary encBits (n, P.G₁.encode dn u)
    let rogueWord := P.G₁.add (dn, P.G₁.smul (dn, skAdv, P.G₁.encode dn (P.G₁.generator dn)),
      P.G₁.smul (dn, P.G₀.order dn - 1, P.G₁.encode dn u))
    let pk₂ := encProd encUnary encBits (n, rogueWord)
    let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
    naiveBLSAggregateVerify P d H (encProd encUnary P.G₀.encDesc (n, dn))
      [pk, pk₂] [msg, msg] sigAg = true := by
  have : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  dsimp only [naiveBLSAggregateVerify]
  rw [blsParamIdx_enc]
  simp only [P.G₁.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₁.add_encode,
    P.G₀.smul_encode, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
    Decoder.decode_enc, Option.elim_some, blsIsElem₀_encode, blsIsElem₁_encode, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, P.pairEncoded_encode, P.GT.add_encode, zero_add, ← map_add,
    add_add_neg_cancel'_right, LinearMap.map_smul, LinearMap.smul_apply, List.length_cons]

/-- At every security parameter `n`, `rogueKeyForger` wins Attack Game 15.2 against `naiveBLS`
with exact success probability `1`. -/
theorem succProbability_asigGame_rogueKeyForger (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((naiveBLS P d hd H hH).asigGame
          (rogueKeyForger P.toPairingGroupFamily d H skAdv msg) n)) =
      1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [asigGame, naiveBLS, blsBase, rogueKeyForger, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runState_pure, StateT.run_pure, PMF.bind_bind, PMF.pure_bind, Decoder.decode_enc]
  drop_uniform with α
  rw [P.G₁.smul_encode, aggregateVerify_naiveBLS_roguePair]
  simp [asigFresh]

/-- **Attack Game 15.2 / Definition 15.5 refutation ([BonehShoup2023], Section 15.5.2.2, p. 632):**
naive BLS aggregate signatures (without message augmentation or proofs of possession) are
not `ASIG`-secure for any `BiDecodablePairingGroupFamily`, polynomial-time group schedule `d`, or
polynomial-time hash `H`. -/
theorem not_asig_naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ¬ (naiveBLS P d hd H hH).ASIG := fun hASIG =>
  not_negligible_const one_ne_zero <| negligible_of_le
    (hASIG.negligible_succProbability _
      (isOraclePPT_rogueKeyForger P.toPairingGroupFamily hd hH 1 []))
    fun n => (succProbability_asigGame_rogueKeyForger P hd hH 1 [] n).ge

end WordAggregateSignatureScheme

end Cslib.Crypto
