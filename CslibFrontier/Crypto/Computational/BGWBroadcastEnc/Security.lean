/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE
public import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level asymmetric static IND-CPA security step for Boneh–Gentry–Waters broadcast encryption

This module formalizes an asymmetric word-level Boneh–Gentry–Waters (BGW) broadcast encryption
key encapsulation scheme over a pairing-group family `P : PairingGroupFamily` and proves an
original asymmetric word-level selective-set real-or-random static IND-CPA security step
(`DecisionBDHEHard.staticIndCpa`) under the novel assumption `DecisionBDHEHard` (tracking `#5293`,
rather than the cited Boneh–Gentry–Waters CRYPTO 2005 theorem over fixed symmetric groups).

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.PublicKey`, `Cslib.Crypto.BGWBroadcastEnc.SecretKey`,
  `Cslib.Crypto.BGWBroadcastEnc.HeaderWord`: word-level key and ciphertext types with
  `enc_structure` bit-string encodings.
* `Cslib.Crypto.BGWBroadcastEnc.bgwKeyGen`, `Cslib.Crypto.BGWBroadcastEnc.bgwExtract`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwCorruptedKeys`, `Cslib.Crypto.BGWBroadcastEnc.bgwEncap`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap`: word-level BGW algorithms and strict-PPT certificates.
* `Cslib.Crypto.BGWBroadcastEnc.StaticAdversary`, `Cslib.Crypto.BGWBroadcastEnc.bgwRealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwRandomGame`, `Cslib.Crypto.BGWBroadcastEnc.StaticINDCPA`:
  original selective-set real-or-random static IND-CPA game and security predicate.
* `Cslib.Crypto.BGWBroadcastEnc.bdheSimTuple`, `Cslib.Crypto.BGWBroadcastEnc.bdheAdversary`:
  word-level BDHE simulator tuple and uniform strict-PPT Decision `ℓ`-BDHE reduction.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_bgwEncap`: encapsulation/decapsulation correctness for
  uncorrupted users in `S`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwEncap_map_c₀_key`: output `(c₀Word, key)` law on `bgwKeyGen`
  keys.
* `Cslib.Crypto.BGWBroadcastEnc.computableInPolyTime_bdheSimTuple`,
  `Cslib.Crypto.BGWBroadcastEnc.isPPT_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwGame_le`,
  `Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard.staticIndCpa`: original asymmetric static IND-CPA
  step under novel `DecisionBDHEHard`.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Helper lemmas for negation and BGW masked group sums -/

/-- Target user subset `{j : Fin ℓ | S.getD j.val false = true}`. -/
private def targetSet (S : List Bool) (ℓ : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true

/-- Selected encoded summands for BGW mask addition: `table.getD (ℓ + offset - j) []` for all
`j < ℓ` with `S.getD j false = true` and `j ≠ skip`. -/
private def bgwMaskSummands (table : List (List Bool)) (S : List Bool)
    (ℓ offset skip : ℕ) : List (List Bool) :=
  ((List.range ℓ).filter fun j => S.getD j false && decide (j ≠ skip)).map fun j =>
    table.getD (ℓ + offset - j) []

/-- Word-level BGW mask sum built on `PrimeOrderGroupFamily.cappedAddFold` over
`bgwMaskSummands table S ℓ offset skip`. -/
private def bgwMaskSum (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (initWord : List Bool) : List Bool :=
  F.cappedAddFold cap d initWord (bgwMaskSummands table S ℓ offset skip)

private theorem bgwMaskSum_eq (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (init : F.Carrier d) (elem : ℕ → F.Carrier d)
    (htab : ∀ j < ℓ, S.getD j false = true → j ≠ skip →
      table.getD (ℓ + offset - j) [] = F.encode d (elem j)) :
    bgwMaskSum F cap d table S ℓ offset skip (F.encode d init) =
      F.encode d (init + ∑ j ∈ (targetSet S ℓ).filter (fun j : Fin ℓ => j.val ≠ skip),
        elem j.val) := by
  let idx := (List.range ℓ).filter fun j => S.getD j false && decide (j ≠ skip)
  rw [bgwMaskSum, show bgwMaskSummands table S ℓ offset skip = (idx.map elem).map (F.encode d) by
      rw [bgwMaskSummands, List.map_map]
      exact List.map_congr_left fun j hj => by
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
        exact htab j hj.1 hj.2.1 hj.2.2,
    F.cappedAddFold_eq_encode cap d hcap init (idx.map elem),
    ← List.sum_toFinset elem ((List.nodup_range (n := ℓ)).filter _),
    show idx.toFinset = ((targetSet S ℓ).filter (fun j : Fin ℓ => j.val ≠ skip)).map
        ⟨Fin.val, Fin.val_injective⟩ by
      ext b
      simp only [idx, targetSet, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨b, h1⟩, h2, rfl⟩, fun ⟨j, h2, h1⟩ => h1 ▸ ⟨j.isLt, h2⟩⟩,
    Finset.sum_map]
  rfl

@[local fun_prop]
private theorem computableInPolyTime_bgwMaskSummands {γ : Type} {encIn : γ ↪ List Bool}
    {table : γ → List (List Bool)} {S : γ → List Bool} {ℓ offset skip : γ → ℕ}
    (htable : ComputableInPolyTime table encIn (encList encBits))
    (hS : ComputableInPolyTime S encIn encBits)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hoffset : ComputableInPolyTime offset encIn encUnary)
    (hskip : ComputableInPolyTime skip encIn encUnary) :
    ComputableInPolyTime
      (fun a => bgwMaskSummands (table a) (S a) (ℓ a) (offset a) (skip a))
      encIn (encList encBits) := by
  realize_ppt [bgwMaskSummands]

@[local fun_prop]
private theorem computableInPolyTime_bgwMaskSum (F : PrimeOrderGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {cap : γ → ℕ} {d : γ → F.Desc}
    {table : γ → List (List Bool)} {S : γ → List Bool}
    {ℓ offset skip : γ → ℕ} {initWord : γ → List Bool}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (htable : ComputableInPolyTime table encIn (encList encBits))
    (hS : ComputableInPolyTime S encIn encBits)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hoffset : ComputableInPolyTime offset encIn encUnary)
    (hskip : ComputableInPolyTime skip encIn encUnary)
    (hinit : ComputableInPolyTime initWord encIn encBits) :
    ComputableInPolyTime
      (fun a => bgwMaskSum F (cap a) (d a) (table a) (S a) (ℓ a) (offset a) (skip a) (initWord a))
      encIn encBits := by
  realize_ppt [bgwMaskSum]

/-! ### Word-level types and encodings -/

/-- Word-level BGW public key. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
  pk₁ : List (List Bool)
  /-- Companion `G₁` power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
  pk₂ : List (List Bool)
  /-- Public verification element `v = γ • g₁`. -/
  vWord : List Bool

/-- Bit-string encoding of `PublicKey P` with `numUsers` in unary (`encUnary`): right-nested
5-part layout `(desc, numUsers, pk₁, pk₂, vWord)` using `P.G₀.encDesc`, `encUnary`,
`encList encBits`, `encList encBits`, and `encBits`, with every field except `vWord` framed. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc,
  numUsers : encUnary,
  pk₁ : (encList encBits),
  pk₂ : (encList encBits),
  vWord : encBits

/-- Word-level BGW master secret key. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Master exponent representative `α : ℕ` modulo `P.G₀.order desc`. -/
  αNat : ℕ
  /-- Master exponent representative `γ : ℕ` modulo `P.G₀.order desc`. -/
  γNat : ℕ

/-- Bit-string encoding of `SecretKey P` with `numUsers` in unary (`encUnary`) and `αNat`, `γNat`
in binary (`encNat`): right-nested 4-part layout `(desc, numUsers, αNat, γNat)` using
`P.G₀.encDesc`, `encUnary`, `encNat`, and `encNat`, with every field except `γNat` framed. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc,
  numUsers : encUnary,
  αNat : encNat,
  γNat : encNat

/-- Word-level BGW broadcast ciphertext header `(c₀, c₁)` in `G₁ × G₁`. -/
structure HeaderWord where
  /-- First header component `c₀ = t • g₁`. -/
  c₀Word : List Bool
  /-- Second header component `c₁ = t • (v + ∑ j ∈ S, pk₂[ℓ - j])`. -/
  c₁Word : List Bool
  deriving DecidableEq

/-- Injective bit-string encoding for `HeaderWord`. -/
enc_structure encHeaderWord : HeaderWord where
  c₀Word : encBits,
  c₁Word : encBits

/-! ### Word-level BGW algorithms and strict-PPT certificates -/

/-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]` built via
`PrimeOrderGroupFamily.powerTableWord` by blanking entry `ℓ + 1`. -/
def bgwPk₁Table (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    List (List Bool) :=
  ((P.G₀.powerTableWord d (ℓ + ℓ) α).zipIdx).map fun p => if p.2 = ℓ + 1 then [] else p.1

/-- `bgwPk₁Table` agrees with the symbolic punctured power table `bdheG₁Powers`. -/
theorem bgwPk₁Table_eq_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    bgwPk₁Table P d α ℓ = bdheG₁Powers P d ℓ (α : ZMod (P.G₀.order d)) := by
  refine List.ext_getElem (by simp [bgwPk₁Table, bdheG₁Powers, two_mul]) fun k _ _ => ?_
  simp only [bgwPk₁Table, bdheG₁Powers, List.getElem_map, List.getElem_zipIdx,
    List.getElem_range, Nat.zero_add, pkPow]
  split_ifs <;> first | rfl | exact P.G₀.getElem_powerTableWord d (ℓ + ℓ) α _

/-- Polynomial-time certificate for `bgwPk₁Table`. -/
@[fun_prop] theorem computableInPolyTime_bgwPk₁Table (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {α ℓ : γ → ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hα : ComputableInPolyTime α encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun a => bgwPk₁Table P (d a) (α a) (ℓ a))
      encIn (encList encBits) :=
  ComputableInPolyTime.mapWith
    (f := fun x : γ × (List Bool × ℕ) => if x.2.2 = ℓ x.1 + 1 then [] else x.2.1)
    (by realize_ppt) .id' ((ComputableInPolyTime.zipIdx encBits).comp (by realize_ppt))

/-- Word-level BGW key generation for security parameter `n`, group parameters `d`, and user
count `ℓ`. -/
@[expose] noncomputable def bgwKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (ℓ : ℕ) : ProbComp (PublicKey P × SecretKey P) := do
  let α ← P.G₀.sampleExp n d
  let γ ← P.G₀.sampleExp n d
  let v := P.G₁.smul (d, γ, P.G₁.encode d (P.G₁.generator d))
  let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d α ℓ, P.G₁.toFamily.powerTableWord d ℓ α, v⟩
  return (pk, ⟨d, ℓ, α, γ⟩)

/-- Uniform strict-PPT certificate for `bgwKeyGen`. -/
theorem isPPTOn_bgwKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary))
      (encProd (encPublicKey P) (encSecretKey P))
      (fun ⟨n, d, ℓ⟩ => bgwKeyGen P n d ℓ) := by
  realize_ppt [bgwKeyGen]

/-- Word-level secret-key extraction for user `i` (`0`-indexed). -/
def bgwExtract (P : PairingGroupFamily) (sk : SecretKey P) (i : ℕ) : List Bool :=
  P.G₀.smul (sk.desc, sk.γNat * powMod (P.G₀.order sk.desc) sk.αNat (i + 1),
    P.G₀.encode sk.desc (P.G₀.generator sk.desc))

/-- `bgwExtract P sk i` encodes `(sk.γNat * sk.αNat ^ (i + 1)) • P.G₀.generator sk.desc` over
`ZMod (P.G₀.order sk.desc)`. -/
theorem bgwExtract_eq (P : PairingGroupFamily) (sk : SecretKey P) (i : ℕ) :
    bgwExtract P sk i =
      P.G₀.encode sk.desc
        (((sk.γNat : ZMod (P.G₀.order sk.desc)) *
          (sk.αNat : ZMod (P.G₀.order sk.desc)) ^ (i + 1)) • P.G₀.generator sk.desc) := by
  simp [bgwExtract, P.G₀.smul_encode, powMod_of_ne_zero (P.G₀.prime_order sk.desc).ne_zero,
    ZMod.natCast_mod]

/-- Polynomial-time certificate for `bgwExtract`. -/
@[fun_prop] theorem computableInPolyTime_bgwExtract (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {sk : γ → SecretKey P} {i : γ → ℕ}
    (hsk : ComputableInPolyTime sk encIn (encSecretKey P))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => bgwExtract P (sk a) (i a)) encIn encBits := by
  have hexp : ComputableInPolyTime
      (fun a => powMod (P.G₀.order (sk a).desc) (sk a).αNat (i a + 1))
      encIn encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  realize_ppt [bgwExtract]

/-- List of secret keys for all users outside `S` (`[]` for `i ∈ S`, and `bgwExtract P sk i` for
`i ∉ S`). -/
@[expose] def bgwCorruptedKeys (P : PairingGroupFamily) (sk : SecretKey P)
    (S : List Bool) : List (List Bool) :=
  (List.range sk.numUsers).map fun i =>
    if S.getD i false then [] else bgwExtract P sk i

/-- Deterministic header encapsulation for exponent `tNat : ℕ`. -/
private noncomputable def bgwEncapHeader (P : PairingGroupFamily) (pk : PublicKey P)
    (S : List Bool) (tNat : ℕ) : HeaderWord :=
  let c₀ := P.G₁.smul (pk.desc, tNat, pk.pk₂.getD 0 [])
  let acc := bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound pk.desc) pk.desc pk.pk₂ S
    pk.numUsers 0 pk.numUsers pk.vWord
  let c₁ := P.G₁.smul (pk.desc, tNat, acc)
  ⟨c₀, c₁⟩

/-- Deterministic session-key derivation for exponent `tNat : ℕ`. -/
private def bgwEncapKey (P : PairingGroupFamily) (pk : PublicKey P) (tNat : ℕ) : List Bool :=
  let base := P.pairEncoded (pk.desc, pk.pk₁.getD 1 [], pk.pk₂.getD pk.numUsers [])
  P.GT.smul (pk.desc, tNat, base)

/-- Polynomial-time certificate for `bgwEncapHeader`. -/
@[local fun_prop] private theorem computableInPolyTime_bgwEncapHeader (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {pk : γ → PublicKey P} {S : γ → List Bool} {tNat : γ → ℕ}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P))
    (hS : ComputableInPolyTime S encIn encBits)
    (ht : ComputableInPolyTime tNat encIn encNat) :
    ComputableInPolyTime (fun a => bgwEncapHeader P (pk a) (S a) (tNat a))
      encIn encHeaderWord := by
  realize_ppt [bgwEncapHeader]

/-- Polynomial-time certificate for `bgwEncapKey`. -/
@[local fun_prop] private theorem computableInPolyTime_bgwEncapKey (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {pk : γ → PublicKey P} {tNat : γ → ℕ}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P))
    (ht : ComputableInPolyTime tNat encIn encNat) :
    ComputableInPolyTime (fun a => bgwEncapKey P (pk a) (tNat a)) encIn encBits := by
  realize_ppt [bgwEncapKey]

/-- Word-level BGW broadcast encapsulation `(hdr, key)` for security parameter `n`, public key `pk`,
and receiver set `S`. -/
noncomputable def bgwEncap (P : PairingGroupFamily) (n : ℕ) (pk : PublicKey P)
    (S : List Bool) : ProbComp (HeaderWord × List Bool) := do
  let t ← P.G₀.sampleExp n pk.desc
  return (bgwEncapHeader P pk S t, bgwEncapKey P pk t)

/-- Uniform strict-PPT certificate for `bgwEncap`. -/
theorem isPPTOn_bgwEncap (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) encBits))
      (encProd encHeaderWord encBits)
      (fun ⟨n, pk, S⟩ => bgwEncap P n pk S) := by
  realize_ppt [bgwEncap]

/-- Word-level BGW decapsulation for user `i` (`0`-indexed) with secret key word `d_iWord`. -/
noncomputable def bgwDecap (P : PairingGroupFamily) (pk : PublicKey P) (S : List Bool)
    (i : ℕ) (d_iWord : List Bool) (hdr : HeaderWord) : List Bool :=
  let lhs := P.pairEncoded (pk.desc, pk.pk₁.getD (i + 1) [], hdr.c₁Word)
  let mask := bgwMaskSum P.G₀ (P.G₀.elemLenBound pk.desc) pk.desc pk.pk₁ S pk.numUsers
    (1 + i) i d_iWord
  let rhs := P.pairEncoded (pk.desc, mask, hdr.c₀Word)
  P.GT.add (pk.desc, lhs, P.GT.smul (pk.desc, P.G₀.order pk.desc - 1, rhs))

/-- Polynomial-time certificate for `bgwDecap`. -/
@[fun_prop] theorem computableInPolyTime_bgwDecap (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {pk : γ → PublicKey P} {S : γ → List Bool}
    {i : γ → ℕ} {d_iWord : γ → List Bool} {hdr : γ → HeaderWord}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P))
    (hS : ComputableInPolyTime S encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hdi : ComputableInPolyTime d_iWord encIn encBits)
    (hhdr : ComputableInPolyTime hdr encIn encHeaderWord) :
    ComputableInPolyTime (fun a => bgwDecap P (pk a) (S a) (i a) (d_iWord a) (hdr a))
      encIn encBits := by
  realize_ppt [bgwDecap]

/-! ### Correctness of word-level BGW encapsulation and decapsulation -/

private theorem bgwEncapHeader_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α γ : ZMod (P.G₀.order d)) (S : List Bool) (tNat : ℕ) (pk₁ : List (List Bool)) :
    bgwEncapHeader P ⟨d, ℓ, pk₁, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (γ • P.G₁.generator d)⟩ S tNat =
      ⟨P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) tNat).c₀,
       P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) tNat).c₁⟩ := by
  simp only [bgwEncapHeader, encHeader,
    P.G₁.toFamily.getD_powerTable d ℓ α (Nat.zero_le _),
    bgwMaskSum_eq P.G₁.toFamily _ d (P.G₁.toFamily.length_encode_le_elemLenBound d)
      (P.G₁.toFamily.powerTable d ℓ α) S ℓ 0 ℓ (γ • P.G₁.generator d)
      (fun j => pkPow (P.G₁.generator d) α (ℓ - j))
      (fun j _ _ _ => by simpa [pkPow] using P.G₁.toFamily.getD_powerTable d ℓ α (Nat.sub_le ℓ j)),
    Finset.filter_true_of_mem fun (j : Fin ℓ) _ => j.isLt.ne, P.G₁.smul_encode, pow_zero, one_smul]

private theorem bgwEncapKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (tNat : ℕ) (v : List Bool) :
    bgwEncapKey P ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α, v⟩ tNat =
      P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ α tNat) := by
  simp only [bgwEncapKey, getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega),
    P.G₁.toFamily.getD_powerTable d ℓ α le_rfl, P.pairEncoded_encode, P.GT.smul_encode,
    pkPow, sessionKey, P.pair_smul_generator_smul_generator, smul_smul, pow_one, P.pair_generator]
  exact congrArg (fun x => P.GT.encode d (x • P.GT.generator d)) (by ring)

/-- Output `(hdr.c₀Word, key)` distribution of `bgwEncap P n pk S` on a `bgwKeyGen P n d ℓ` public
key (`1 ≤ ℓ`): each sample `tNat ← P.G₀.sampleExp n d` emits `c₀Word = P.G₁.encode d (tNat • g₁)`
and `key = P.GT.encode d (sessionKey (P.pair d) g₀ g₁ ℓ αNat tNat)`. -/
theorem bgwEncap_map_c₀_key (P : PairingGroupFamily) (n : ℕ) (S : List Bool)
    {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (αNat γNat : ℕ) :
    let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d αNat ℓ, P.G₁.toFamily.powerTableWord d ℓ αNat,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    ((ProbComp.eval (bgwEncap P n pk S)).map fun p => (p.1.c₀Word, p.2)) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun tNat : ℕ =>
        (P.G₁.encode d ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d),
         P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ
           (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d)))) := by
  intro pk
  simp only [bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, pk, bgwPk₁Table_eq_bdheG₁Powers,
    P.G₁.toFamily.powerTableWord_eq_powerTable, P.G₁.smul_encode, bgwEncapHeader_eq,
    bgwEncapKey_eq P d hℓ, encHeader]

private theorem bgwDecap_eq_decKeyWith (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (S : List Bool) {i : ℕ} (hi : i < ℓ)
    (pk₂ : List (List Bool)) (v : List Bool) (d_i : P.G₀.Carrier d)
    (hdrElem : Header (P.G₁.Carrier d)) :
    bgwDecap P ⟨d, ℓ, bdheG₁Powers P d ℓ α, pk₂, v⟩ S i (P.G₀.encode d d_i)
        ⟨P.G₁.encode d hdrElem.c₀, P.G₁.encode d hdrElem.c₁⟩ =
      P.GT.encode d (decKeyWith (P.pair d) (fun k _ => pkPow (P.G₀.generator d) α k)
        d_i (targetSet S ℓ) ⟨i, hi⟩ hdrElem) := by
  simp only [bgwDecap, getD_bdheG₁Powers P d ℓ α (k := i + 1) (by omega) (by omega),
    bgwMaskSum_eq P.G₀ _ d (P.G₀.length_encode_le_elemLenBound d) _ S ℓ (1 + i) i d_i
      (fun j => pkPow (P.G₀.generator d) α (ℓ + 1 + i - j)) (fun j hj _ hne => by
        simpa [show ℓ + (1 + i) - j = ℓ + 1 + i - j by omega] using
          getD_bdheG₁Powers P d ℓ α (k := ℓ + (1 + i) - j) (by omega) (by omega)),
    P.pairEncoded_encode, P.GT.add_encode, P.GT.smul_encode, ZMod.natCast_self_sub_one,
    neg_one_smul, ← sub_eq_add_neg, decKeyWith]
  congr 5
  exact Finset.sum_congr (Finset.ext fun j => by simp [Fin.ext_iff, and_comm])
    fun j hj => by rw [dite_eq_right (Finset.ne_of_mem_erase hj)]

/-- Correctness of word-level BGW encapsulation and decapsulation: whenever `(pk, sk)` comes from
`bgwKeyGen P n d ℓ`, `i < ℓ` belongs to `S` (`S.getD i false = true`), and `(hdr, key)` comes
from `bgwEncap P n pk S`, `bgwDecap P pk S i (bgwExtract P sk i) hdr = key`. -/
theorem bgwDecap_bgwEncap (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ}
    (S : List Bool) {i : ℕ} (hi : i < ℓ) (hS : S.getD i false = true)
    {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen P n d ℓ)).support)
    {hdr : HeaderWord} {key : List Bool}
    (he : (hdr, key) ∈ (ProbComp.eval (bgwEncap P n pk S)).support) :
    bgwDecap P pk S i (bgwExtract P sk i) hdr = key := by
  supp_cases hk [bgwKeyGen] with ⟨αNat, _, γNat, _, rfl, rfl⟩
  supp_cases he [bgwEncap] with ⟨tNat, _, rfl, rfl⟩
  simp only [bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
    P.G₁.smul_encode, bgwExtract_eq, bgwEncapHeader_eq, bgwEncapKey_eq P d (ℓ := ℓ) (by omega)]
  rw [bgwDecap_eq_decKeyWith P d ℓ _ S hi,
    decKeyWith_eq_decKey_of_agree (P.pair d) (P.G₀.generator d) _ _ (fun _ _ _ _ => rfl)]
  exact congrArg (P.GT.encode d) (decKey_encHeader (P.pair d) (P.G₀.generator d)
    (P.G₁.generator d) _ _ (S := targetSet S ℓ) (i := ⟨i, hi⟩) (by simpa [targetSet] using hS) _)

/-! ### Static IND-CPA game, uniform reduction, and security theorem -/

/-- Input bundle passed to the second stage (`distinguish`) of a `StaticAdversary`. -/
structure DistinguishInput (P : PairingGroupFamily) (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Generated BGW public key. -/
  pk : PublicKey P
  /-- Corrupted user secret keys (`[]` for `i ∈ S`, `bgwExtract sk i` for `i ∉ S`). -/
  corruptedKeys : List (List Bool)
  /-- Challenge ciphertext header. -/
  hdr : HeaderWord
  /-- Candidate session key (`bgwEncapKey` in real game, uniform target element in random). -/
  candKey : List Bool
  /-- Adversary state carried from `choose`. -/
  state : State

section
variable {State : Type}
/-- Bit-string encoding of `DistinguishInput P State` with `secParam` in unary (`encUnary`):
right-nested 6-part layout `(secParam, pk, corruptedKeys, hdr, candKey, state)` using
`encUnary`, `encPublicKey P`, `encList encBits`, `encHeaderWord`, `encBits`, and `encState`, with
every field except `state` framed. -/
enc_structure encDistinguishInput (P : PairingGroupFamily) (encState : State ↪ List Bool) :
    DistinguishInput P State where
  secParam : encUnary,
  pk : (encPublicKey P),
  corruptedKeys : (encList encBits),
  hdr : encHeaderWord,
  candKey : encBits,
  state : encState
end

/-- Two-stage static selective-set IND-CPA adversary against word-level BGW broadcast encryption. -/
structure StaticAdversary (P : PairingGroupFamily) where
  /-- State carried from target-set selection to distinguishing. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, d)` before `pk` is generated, select target receiver set bitmask `S` and
  internal state. -/
  choose : ℕ → P.G₀.Desc → ProbComp (List Bool × State)
  /-- Stage 2: distinguish a single real vs. random candidate key given
  `(n, pk, keys, hdr, key, st)`. -/
  distinguish : DistinguishInput P State → ProbComp Bool

/-- Uniform strict-PPT predicate on `StaticAdversary P`. -/
@[expose] def StaticAdversary.IsPPT {P : PairingGroupFamily} (A : StaticAdversary P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits A.encState)
    (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encDistinguishInput P A.encState) encBool A.distinguish

/-- Real-key static IND-CPA game for word-level BGW broadcast encryption. -/
@[expose] noncomputable def bgwRealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let (hdr, key) ← ProbComp.eval (bgwEncap P n pk S)
  ProbComp.eval (A.distinguish ⟨n, pk, bgwCorruptedKeys P sk S, hdr, key, st⟩)

/-- Random-key static real-or-random IND-CPA game for word-level BGW broadcast encryption:
samples a separate candidate key `z • P.GT.generator d` via `P.G₀.sampleExp n d`, which is
approximately uniform because the fixed fair-bit sampler cannot be exact uniform over every
group order (for example order `7`); the existing sampling-loss proof accounts for this gap. -/
@[expose] noncomputable def bgwRandomGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let (hdr, _) ← ProbComp.eval (bgwEncap P n pk S)
  let z ← ProbComp.eval (P.G₀.sampleExp n d)
  let key := P.GT.smul (d, z, P.GT.encode d (P.GT.generator d))
  ProbComp.eval (A.distinguish ⟨n, pk, bgwCorruptedKeys P sk S, hdr, key, st⟩)

/-- Original selective-set real-or-random static IND-CPA security notion for word-level BGW
broadcast encryption over `P`, parameterized by schedule `ℓ` and setup law `setup`: `choose`
receives descriptor `d` before `pk` is generated and stage 2 sees one candidate key in
`bgwRealGame` vs. `bgwRandomGame` (whereas Boneh–Gentry–Waters §2.1, Definitions 1–2 present
both candidates in random order). -/
@[expose] def StaticINDCPA (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : StaticAdversary P, A.IsPPT →
    Negligible fun n => Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n)

/-- Pure polynomial-time simulator mapping `(inp, S, rNat)` to the simulated BGW public key,
corrupted secret keys, and challenge header word. -/
noncomputable def bdheSimTuple (P : PairingGroupFamily) (inp : BDHEInput P)
    (S : List Bool) (rNat : ℕ) : PublicKey P × List (List Bool) × HeaderWord :=
  let d := inp.desc
  let ℓ := (inp.g₂Powers.drop 1).length
  let negR₁ := P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, inp.g₂Powers.getD 0 []))
  let sum₁ := bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound d) d inp.g₂Powers S ℓ 0 ℓ negR₁
  let vSim := P.G₁.smul (d, P.G₀.order d - 1, sum₁)
  let pkSim : PublicKey P := ⟨d, ℓ, inp.g₁Powers, inp.g₂Powers, vSim⟩
  let keysSim := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else
      let negInit := P.G₀.smul (d, P.G₀.order d - 1,
        P.G₀.smul (d, rNat, inp.g₁Powers.getD (i + 1) []))
      let sum₀ := bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d inp.g₁Powers S ℓ (1 + i) i negInit
      P.G₀.smul (d, P.G₀.order d - 1, sum₀)
  let hdrSim : HeaderWord := ⟨inp.hWord, P.G₁.smul (d, rNat, inp.hWord)⟩
  (pkSim, keysSim, hdrSim)

/-- Polynomial-time certificate for `bdheSimTuple`. -/
@[local fun_prop] theorem computableInPolyTime_bdheSimTuple (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {inp : γ → BDHEInput P} {S : γ → List Bool} {rNat : γ → ℕ}
    (hinp : ComputableInPolyTime inp encIn (encBDHEInput P))
    (hS : ComputableInPolyTime S encIn encBits)
    (hr : ComputableInPolyTime rNat encIn encNat) :
    ComputableInPolyTime (fun a => bdheSimTuple P (inp a) (S a) (rNat a))
      encIn (encProd (encPublicKey P) (encProd (encList encBits) encHeaderWord)) := by
  realize_ppt [bdheSimTuple]

/-- Uniform strict-PPT Decision `ℓ`-BDHE distinguisher built from a `StaticAdversary P`. -/
@[expose] noncomputable def bdheAdversary (P : PairingGroupFamily) (A : StaticAdversary P) :
    BDHEAdversary P := fun n inp => do
  let (S, st) ← A.choose n inp.desc
  let rNat ← P.G₀.sampleExp n inp.desc
  let (pkSim, keysSim, hdrSim) := bdheSimTuple P inp S rNat
  A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩

/-- If `A` is uniform strict-PPT, then `bdheAdversary P A` satisfies `BDHEAdversary.IsPPT`. -/
theorem isPPT_bdheAdversary (P : PairingGroupFamily) {A : StaticAdversary P} (hA : A.IsPPT) :
    (bdheAdversary P A).IsPPT := by
  rcases hA with ⟨hchoose, hdist⟩
  realize_ppt [BDHEAdversary.IsPPT, bdheAdversary]

private theorem bdheSim_vSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (rNat : ℕ) (S : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₂P := P.G₁.toFamily.powerTable d ℓ α
    P.G₁.smul (d, P.G₀.order d - 1,
      bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound d) d g₂P S ℓ 0 ℓ
        (P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, g₂P.getD 0 [])))) =
      P.G₁.encode d (γ • P.G₁.generator d) := by
  intro γ g₂P
  simp only [show g₂P.getD 0 [] = P.G₁.encode d (P.G₁.generator d) by
      simpa [g₂P] using P.G₁.toFamily.getD_powerTable d ℓ α (Nat.zero_le ℓ),
    P.G₁.smul_encode,
    bgwMaskSum_eq P.G₁.toFamily _ d (P.G₁.toFamily.length_encode_le_elemLenBound d) g₂P S ℓ 0 ℓ _
      (fun j => α ^ (ℓ - j) • P.G₁.generator d) (fun j _ _ _ =>
        P.G₁.toFamily.getD_powerTable d ℓ α (Nat.sub_le ℓ j)),
    Finset.filter_true_of_mem fun (j : Fin ℓ) _ => j.isLt.ne, ZMod.natCast_self_sub_one,
    neg_one_smul, neg_add, neg_neg, ← sub_eq_add_neg, γ, sub_smul, Finset.sum_smul]

private theorem bdheSim_keysSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (rNat : ℕ) (S : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₁P := bdheG₁Powers P d ℓ α
    ((List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.smul (d, P.G₀.order d - 1,
        bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d g₁P S ℓ (1 + i) i
          (P.G₀.smul (d, P.G₀.order d - 1, P.G₀.smul (d, rNat, g₁P.getD (i + 1) []))))) =
    (List.range ℓ).map fun i =>
      if S.getD i false then [] else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d) := by
  intro γ g₁P
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  split_ifs with hSi
  · rfl
  · simp only [show g₁P.getD (i + 1) [] = P.G₀.encode d (α ^ (i + 1) • P.G₀.generator d) from
        getD_bdheG₁Powers P d ℓ α (k := i + 1) (by omega) (by omega),
      P.G₀.smul_encode,
      bgwMaskSum_eq P.G₀ _ d (P.G₀.length_encode_le_elemLenBound d) g₁P S ℓ (1 + i) i _
        (fun j => α ^ (ℓ + 1 + i - j) • P.G₀.generator d) (fun j hj _ hne => by
          simpa [show ℓ + (1 + i) - j = ℓ + 1 + i - j by omega, pkPow] using
            getD_bdheG₁Powers P d ℓ α (k := ℓ + (1 + i) - j) (by omega) (by omega)),
      Finset.filter_true_of_mem (s := targetSet S ℓ) (p := fun j : Fin ℓ => j.val ≠ i)
        fun j hj hEq => hSi (hEq ▸ (Finset.mem_filter.mp hj).2),
      ZMod.natCast_self_sub_one, neg_add, neg_neg, neg_one_mul, neg_smul, one_smul,
      ← sub_eq_add_neg, γ, sub_mul, sub_smul, smul_smul, Finset.sum_mul, Finset.sum_smul]
    refine congrArg (fun x => P.G₀.encode d (_ - x)) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← pow_add, show ℓ - j.val + (i + 1) = ℓ + 1 + i - j.val by omega]

private theorem bdheSimTuple_eq_real (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α t : ZMod (P.G₀.order d)) (rNat : ℕ) (S candWord : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let inp : BDHEInput P :=
      ⟨d, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (t • P.G₁.generator d), candWord⟩
    let pk : PublicKey P :=
      ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (γ • P.G₁.generator d)⟩
    let keys := (List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
    let hdr : HeaderWord :=
      ⟨P.G₁.encode d (t • P.G₁.generator d),
        P.G₁.encode d (t • (γ • P.G₁.generator d +
          ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
    bdheSimTuple P inp S rNat = (pk, keys, hdr) := by
  intro γ inp pk keys hdr
  simp only [bdheSimTuple, show (inp.g₂Powers.drop 1).length = ℓ by simp [inp], Prod.mk.injEq]
  refine ⟨by simpa [pk, inp] using bdheSim_vSim_eq P d ℓ α rNat S,
    bdheSim_keysSim_eq P d ℓ α rNat S, ?_⟩
  simp only [inp, hdr, HeaderWord.mk.injEq, P.G₁.smul_encode, γ, sub_smul, pkPow, Finset.sum_smul,
    sub_add_cancel, true_and]
  rw [smul_smul, mul_comm _ t, ← smul_smul]

private noncomputable def bgwEvalTuple (P : PairingGroupFamily) (ℓ n : ℕ) (d : P.G₀.Desc)
    (A : StaticAdversary P) (S : List Bool) (st : A.State)
    (α γ t : ZMod (P.G₀.order d)) (candWord : List Bool) : Game :=
  let pk : PublicKey P :=
    ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
      P.G₁.encode d (γ • P.G₁.generator d)⟩
  let keys := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
  let hdr : HeaderWord :=
    ⟨P.G₁.encode d (t • P.G₁.generator d),
      P.G₁.encode d (t • (γ • P.G₁.generator d +
        ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
  ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, candWord, st⟩)

private theorem bdheAdversary_eval_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (A : StaticAdversary P) (α t : ZMod (P.G₀.order d)) (candWord : List Bool) :
    ProbComp.eval (bdheAdversary P A n ⟨d, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
      P.G₁.encode d (t • P.G₁.generator d), candWord⟩) =
    (ProbComp.eval (A.choose n d)).bind fun p =>
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
      bgwEvalTuple P ℓ n d A p.1 p.2 α
        ((rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet p.1 ℓ, α ^ (ℓ - j.val))
        t candWord := by
  simp only [bdheAdversary, ProbComp.eval_bind]
  peel_binds p rNat
  rw [bdheSimTuple_eq_real P d ℓ α t rNat p.1 candWord]
  rfl

private noncomputable def bgwIdealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let p ← ProbComp.eval (A.choose n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let cand ← sampleCand d α t
  bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t cand

private theorem advantage_bgwIdeal_bdhe_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ)
    (sampleCand : ∀ d : P.G₀.Desc, ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool)) :
    Game.advantage (bgwIdealGame P ℓ setup A sampleCand n)
      (do
        let d ← setup n
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        let inp : BDHEInput P :=
          ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
            P.G₁.encode d (t • P.G₁.generator d), cand⟩
        ProbComp.eval (bdheAdversary P A n inp)) ≤ 1 / 2 ^ n := by
  unfold bgwIdealGame
  peel_binds d
  simp only [PMF.monad_bind_eq_bind, bdheAdversary_eval_eq]
  generalize bgwEvalTuple P (ℓ n) n d A = k
  rw [show ((ProbComp.eval (A.choose n d)).bind fun p =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
              (sampleCand d α t).bind fun cand => k p.1 p.2 α γ t cand) =
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
          (sampleCand d α t).bind fun cand =>
            (ProbComp.eval (A.choose n d)).bind fun p =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
                k p.1 p.2 α γ t cand) by pmf_swap]
  peel_binds α t cand p
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.subRight (∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val))),
    Game.advantage_comm]
  simpa only [Function.comp_def, Equiv.subRight_apply] using
    P.G₀.advantage_bind_sampleExp_le n d fun r =>
      k p.1 p.2 α (r - ∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val)) t cand

private theorem advantage_bgwReal_bdheReal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (n : ℕ) (hℓ : 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) :
    Game.advantage (bgwRealGame P ℓ setup A n)
        (bdheRealGame P ℓ setup (bdheAdversary P A) n) ≤ 4 / 2 ^ n := by
  let sampleCand (d : P.G₀.Desc) (α t : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t))
  game_trans [bgwIdealGame P ℓ setup A sampleCand n]
  · unfold bgwRealGame bgwIdealGame
    peel_binds d p
    rcases p with ⟨S, st⟩
    simpa only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      bgwEvalTuple, bgwCorruptedKeys, bgwExtract_eq, bgwPk₁Table_eq_bdheG₁Powers,
      P.G₁.toFamily.powerTableWord_eq_powerTable, P.G₁.smul_encode, bgwEncapHeader_eq,
      bgwEncapKey_eq P d hℓ, encHeader, sampleCand] using
      P.G₀.advantage_bind_sampleExp_triple_le n d fun α γ t => bgwEvalTuple P (ℓ n) n d A S st α γ t
        (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t))
  · simpa only [bdheRealGame, sampleCand, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind] using advantage_bgwIdeal_bdhe_le P ℓ setup A n sampleCand
  · rw [← add_div]
    norm_num

private theorem advantage_bgwRandom_bdheRandom_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) :
    Game.advantage (bgwRandomGame P ℓ setup A n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) ≤ 5 / 2 ^ n := by
  let sampleCand (d : P.G₀.Desc) (_ _ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z => P.GT.encode d (z • P.GT.generator d)
  game_trans [bgwIdealGame P ℓ setup A sampleCand n]
  · unfold bgwRandomGame bgwIdealGame
    peel_binds d p
    rcases p with ⟨S, st⟩
    let U := PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let f α γ t := (ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
      bgwEvalTuple P (ℓ n) n d A S st α γ t
        (P.GT.encode d ((zNat : ZMod (P.G₀.order d)) • P.GT.generator d))
    game_trans [U.bind fun α => U.bind fun γ => U.bind fun t => f α γ t]
    · simpa only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, bgwEvalTuple, bgwCorruptedKeys,
        bgwExtract_eq, bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
        P.G₁.smul_encode, P.GT.smul_encode, bgwEncapHeader_eq, encHeader, f] using
        P.G₀.advantage_bind_sampleExp_triple_le n d f
    · peel_binds α γ t
      simpa only [f, sampleCand, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def] using
        P.G₀.advantage_bind_sampleExp_le n d fun z =>
          bgwEvalTuple P (ℓ n) n d A S st α γ t (P.GT.encode d (z • P.GT.generator d))
    · exact le_rfl
  · simpa only [bdheRandomGame, sampleCand, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def] using advantage_bgwIdeal_bdhe_le P ℓ setup A n sampleCand
  · simp only [← add_div]
    norm_num

/-- Quantitative security reduction for word-level BGW broadcast encryption: any `StaticAdversary P`
advantage between `bgwRealGame` and `bgwRandomGame` is bounded by the `DecisionBDHEHard` advantage
of `bdheAdversary P A` plus `9 / 2 ^ n`. -/
theorem advantage_bgwGame_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) :
    Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n) ≤
      Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) + 9 / 2 ^ n := by
  have h1 := advantage_bgwReal_bdheReal_le P ℓ n hℓ setup A
  have h2 := advantage_bgwRandom_bdheRandom_le P ℓ setup A n
  game_trans [bdheRealGame P ℓ setup (bdheAdversary P A) n,
    bdheRandomGame P ℓ setup (bdheAdversary P A) n] using [h1, le_rfl, h2]

/-- Original asymmetric word-level selective-set real-or-random static IND-CPA step under the
novel assumption `DecisionBDHEHard P setup` (tracking issue `#5293`, and **not** the cited
Boneh–Gentry–Waters CRYPTO 2005 theorem over symmetric fixed groups): for every polynomially
bounded user-count schedule `ℓ` with `1 ≤ ℓ n`, word-level BGW broadcast encryption satisfies
`StaticINDCPA P ℓ setup`. -/
theorem DecisionBDHEHard.staticIndCpa {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (hbdhe : DecisionBDHEHard P setup) {ℓ : ℕ → ℕ} (hpoly : PolynomiallyBounded ℓ)
    (hℓ : ∀ n, 1 ≤ ℓ n) : StaticINDCPA P ℓ setup := by
  intro A hA
  have hbdhe' := hbdhe ℓ hpoly hℓ (bdheAdversary P A) (isPPT_bdheAdversary P hA)
  negligible using fun n => advantage_bgwGame_le P ℓ n (hℓ n) setup A

end Cslib.Crypto.BGWBroadcastEnc
