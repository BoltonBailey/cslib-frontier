/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Protocols.FROST
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level FROST threshold Schnorr signature scheme

This module gives the word-level algorithms, polynomial-time / strict-PPT certificates, and
Shamir-threshold completeness bridges for **FROST** (Komlo and Goldberg, SAC 2020) over a
`PrimeOrderGroupFamily`, connecting directly to the algebraic core in
`Cslib.Crypto.Protocols.FROST` and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean`.

## Scope and model

* Party identities are natural numbers `0, …, parties - 1` evaluated at Shamir points
  `1, …, parties` modulo the group order `q = F.order d` (requiring `parties < q`), matching
  `lagrangeWeightNat` in `CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation`.
* Here `threshold` denotes the minimum quorum size (`1 ≤ threshold ≤ parties`), so the Shamir
  sharing polynomial has degree `< threshold` (that is, `threshold - 1` in `Shamir.Params`).
* Random-oracle queries `H_bind` and `H_sig` are multiplexed onto a single shared word random
  oracle via explicit domain-separation tags `false` (`frostBindPayload`) and `true`
  (`frostSigPayload`).
* Incoming corrupted round-1 commitments in a signing session are validated using an external
  polynomial-time group-membership predicate `isElem : F.Desc × List Bool → Bool` characterizing
  `Set.range (F.encode d)`.
* The signing oracle `frostSignSession` models a **single-round, session-scoped non-concurrent**
  trusted-dealer FROST signing query `(quorum, msg, corruptCommits)` returning all honest partial
  commitments and partial signatures at once. Static-corruption single-round EUF-CMA security
  (Shamir equivocation, two-pass forking reduction, and the reduction from
  `PrimeOrderGroupFamily.DiscreteLog`) plus interactive two-round / concurrent ROS sessions and
  Pedersen DKG setup are deferred to follow-up layers tracked under `#5293`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTCommitWord`, `FROSTSignReq`, `FROSTShareReply`,
  `decFROSTCommitWord`, `decFROSTSignReq`: word-level wire and interface types with encodings and
  total decoders.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostBindPayload`, `frostSigPayload`: domain-separated
  and injective random-oracle inputs for binding factors and signature challenges.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostLagrangeWeight`: word-level Shamir Lagrange weights.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostKeyGen`, `frostCommitPair`,
  `frostBoundCommitWord`, `frostGroupCommitWord`, `frostPartialSignWord`,
  `frostVerifyShareWord`, `frostAggregateWord`, `frostVerifyWord`, `frostSignSession`: word-level
  FROST algorithms and certificates.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_frostKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostSignSession`: native strict PPT /
  oracle-PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.frost_honest_completeness`: honest key generation,
  quorum signing, aggregation, and aggregate verification accept with probability `1` against the
  lazy shared ROM.

## References

* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020
  (§§2.1, 4 for quorum and Shamir interpolation setup; §6.1 for correctness).
* RFC 9591, *The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round
  Schnorr Signatures*, Section 5 (<https://www.rfc-editor.org/rfc/rfc9591.html#section-5>).
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 22.1.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Turing.MultiTapeTM
open Cslib.Crypto.Protocols.FROST Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Wire types, decoders, and domain-separated ROM payloads -/

/-- Word-level FROST round-1 commitment pair `(D_i, E_i)`. -/
structure FROSTCommitWord where
  /-- Encoded hiding commitment `D_i = d_i • g`. -/
  D : List Bool
  /-- Encoded binding commitment `E_i = e_i • g`. -/
  E : List Bool
  deriving DecidableEq

/-- Framing encoding of `FROSTCommitWord`. -/
enc_structure encFROSTCommitWord : FROSTCommitWord where
  D : encBits, E : encBits

/-- Total polynomial-time decoder for `FROSTCommitWord`. -/
def decFROSTCommitWord : Decoder encFROSTCommitWord :=
  (Decoder.bits.pair Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.D, c.E)) (fun _ => rfl) (fun _ => rfl)

/-- Binary prefix-free framing encoding of a `(party, commitment)` association list
(`encList (encProd encNat encFROSTCommitWord)`), encoding pairs in order with length and field
delimiters for `ComputableInPolyTime` parsing. -/
abbrev encFROSTCommitMap : List (ℕ × FROSTCommitWord) ↪ List Bool :=
  encList (encProd encNat encFROSTCommitWord)

/-- Word-level FROST signing session request `(quorum, msg, corruptCommits)`. -/
structure FROSTSignReq where
  /-- Participating signer party indices. -/
  quorum : List ℕ
  /-- Message word to sign. -/
  msg : List Bool
  /-- Round-1 commitments supplied by statically corrupted signers. -/
  corruptCommits : List (ℕ × FROSTCommitWord)

/-- Framing encoding of `FROSTSignReq`. -/
enc_structure encFROSTSignReq : FROSTSignReq where
  quorum : (encList encNat), msg : encBits, corruptCommits : encFROSTCommitMap

/-- Total polynomial-time decoder for `FROSTSignReq`. -/
def decFROSTSignReq : Decoder encFROSTSignReq :=
  (Decoder.nat.list.pair
    (Decoder.bits.pair (Decoder.nat.pair decFROSTCommitWord).list)).map
    (fun (q, m, cc) => ⟨q, m, cc⟩)
    (fun r => (r.quorum, r.msg, r.corruptCommits))
    (fun _ => rfl) (fun _ => rfl)

/-- Word-level honest signer reply `(party, commit, response)`. -/
structure FROSTShareReply where
  /-- Honest signer party index. -/
  party : ℕ
  /-- Honest signer's round-1 commitment pair `(D_i, E_i)`. -/
  commit : FROSTCommitWord
  /-- Encoded partial signature scalar `z_i`. -/
  response : List Bool

/-- Framing encoding of `FROSTShareReply`. -/
enc_structure encFROSTShareReply : FROSTShareReply where
  party : encNat, commit : encFROSTCommitWord, response : encBits

variable (F : PrimeOrderGroupFamily)

/-- Domain-separated input to `H_bind(i, msg, B)` with prefix tag `false`. Includes `(d, pk)`
and full commitment list `B`. -/
def frostBindPayload (d : F.Desc) (pk : List Bool) (i : ℕ) (msg : List Bool)
    (B : List (ℕ × FROSTCommitWord)) : List Bool :=
  false :: encProd F.encDesc
    (encProd encBits (encProd encNat
      (encProd encBits encFROSTCommitMap)))
    (d, pk, i, msg, B)

/-- Domain-separated input to `H_sig(R, pk, msg)` with prefix tag `true`. -/
def frostSigPayload (d : F.Desc) (R pk msg : List Bool) : List Bool :=
  true :: encProd F.encDesc (encProd encBits (encProd encBits encBits)) (d, R, pk, msg)

@[simp]
theorem frostBindPayload_ne_frostSigPayload (d d' : F.Desc) (pk pk' R : List Bool) (i : ℕ)
    (msg msg' : List Bool) (B : List (ℕ × FROSTCommitWord)) :
    F.frostBindPayload d pk i msg B ≠ F.frostSigPayload d' R pk' msg' := by
  simp [frostBindPayload, frostSigPayload]

theorem frostBindPayload_injective {d₁ d₂ : F.Desc} {pk₁ pk₂ msg₁ msg₂ : List Bool} {i₁ i₂ : ℕ}
    {B₁ B₂ : List (ℕ × FROSTCommitWord)}
    (h : F.frostBindPayload d₁ pk₁ i₁ msg₁ B₁ = F.frostBindPayload d₂ pk₂ i₂ msg₂ B₂) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ i₁ = i₂ ∧ msg₁ = msg₂ ∧ B₁ = B₂ := by
  simpa [frostBindPayload, Prod.ext_iff] using h

theorem frostSigPayload_injective {d₁ d₂ : F.Desc} {R₁ R₂ pk₁ pk₂ msg₁ msg₂ : List Bool}
    (h : F.frostSigPayload d₁ R₁ pk₁ msg₁ = F.frostSigPayload d₂ R₂ pk₂ msg₂) :
    d₁ = d₂ ∧ R₁ = R₂ ∧ pk₁ = pk₂ ∧ msg₁ = msg₂ := by
  simpa [frostSigPayload, Prod.ext_iff] using h

@[fun_prop]
theorem computableInPolyTime_frostBindPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pk msg : α → List Bool} {i : α → ℕ}
    {B : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hpk : ComputableInPolyTime pk enc encBits)
    (hi : ComputableInPolyTime i enc encNat) (hmsg : ComputableInPolyTime msg enc encBits)
    (hB : ComputableInPolyTime B enc encFROSTCommitMap) :
    ComputableInPolyTime (fun a => F.frostBindPayload (d a) (pk a) (i a) (msg a) (B a))
      enc encBits := by
  realize_ppt [frostBindPayload]

@[fun_prop]
theorem computableInPolyTime_frostSigPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {R pk msg : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hR : ComputableInPolyTime R enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => F.frostSigPayload (d a) (R a) (pk a) (msg a))
      enc encBits := by
  realize_ppt [frostSigPayload]

/-! ### 2. Shamir Lagrange weights and node distinctness -/

/-- Word-level Lagrange weight at `0` for signer `i` in `quorum` over Shamir points `j + 1`. -/
def frostLagrangeWeight (q : ℕ) (quorum : List ℕ) (i : ℕ) : ℕ :=
  lagrangeWeightNat q (quorum.map (· + 1)) (i + 1) 0

@[fun_prop]
theorem computableInPolyTime_frostLagrangeWeight {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum : α → List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hquorum : ComputableInPolyTime quorum enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLagrangeWeight (F.order (d a)) (quorum a) (i a))
      enc encNat :=
  computableInPolyTime_lagrangeWeightNat hd (by realize_ppt) (by realize_ppt) (.const 0)

theorem shamirNodes_nodup_zmod {q : ℕ} {nodes : List ℕ}
    (hnodup : nodes.Nodup) (hlt : ∀ j ∈ nodes, j < q) :
    ((nodes.map (· + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_map, List.nodup_map_iff_inj_on hnodup]
  intro a ha b hb hab
  have heq : a % q = b % q := (ZMod.natCast_eq_natCast_iff' a b q).mp
    (add_right_cancel (by simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using hab))
  rwa [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at heq

/-! ### 3. Word-level FROST algorithms and certificates -/

/-- Honest Shamir-threshold FROST key generation on `(n, d, parties, threshold)`: samples
`threshold` coefficients via `sampleExp` to define a sharing polynomial `f` of degree
`< threshold`, and returns `(pk, vks, shares)` with `pk = f(0) • g`,
`shares = [f(1), …, f(parties)]`, and `vks = [f(1) • g, …, f(parties) • g]`. -/
noncomputable def frostKeyGen (n : ℕ) (d : F.Desc) (parties threshold : ℕ) :
    ProbComp (List Bool × List (List Bool) × List ℕ) := do
  let coeffs ← OracleComp.replicate threshold (F.sampleExp n d)
  let sk := coeffs.headD 0 % F.order d
  let pk := F.smul (d, sk, F.encode d (F.generator d))
  let shares := (List.range parties).map fun i =>
    Polynomial.evalCoeffListMod (F.order d) (i + 1) coeffs
  let vks := shares.map fun s => F.smul (d, s, F.encode d (F.generator d))
  return (pk, vks, shares)

theorem isPPTOn_frostKeyGen :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      (encProd encBits (encProd (encList encBits) (encList encNat)))
      (fun p : ℕ × F.Desc × ℕ × ℕ => F.frostKeyGen p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  realize_ppt [frostKeyGen]

/-- Word-level round-1 commitment pair `(d • g, e • g)`. -/
def frostCommitPair (d : F.Desc) (dNonce eNonce : ℕ) : FROSTCommitWord :=
  ⟨F.smul (d, dNonce % F.order d, F.encode d (F.generator d)),
    F.smul (d, eNonce % F.order d, F.encode d (F.generator d))⟩

theorem frostCommitPair_encode (d : F.Desc) (dNonce eNonce : ℕ) :
    F.frostCommitPair d dNonce eNonce =
      let cp := commitNonces (F.generator d) (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
      ⟨F.encode d cp.D, F.encode d cp.E⟩ := by
  simp [frostCommitPair, commitNonces, F.smul_encode]

@[fun_prop]
theorem computableInPolyTime_frostCommitPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dNonce eNonce : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dNonce enc encNat)
    (hen : ComputableInPolyTime eNonce enc encNat) :
    ComputableInPolyTime (fun a => F.frostCommitPair (d a) (dNonce a) (eNonce a))
      enc encFROSTCommitWord := by
  realize_ppt [frostCommitPair]

/-- Word-level bound commitment `D + rho • E`. -/
def frostBoundCommitWord (d : F.Desc) (cp : FROSTCommitWord) (rho : ℕ) : List Bool :=
  F.add (d, cp.D, F.smul (d, rho, cp.E))

theorem frostBoundCommitWord_encode (d : F.Desc) (cp : CommitPair (F.Carrier d)) (rho : ℕ) :
    F.frostBoundCommitWord d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho =
      F.encode d (boundCommit cp (rho : ZMod (F.order d))) := by
  simp [frostBoundCommitWord, boundCommit, F.smul_encode, F.add_encode]

/-- Aggregate group commitment word `∑ (D_i + rho_i • E_i)` over pairs `(commit, rho)`.
Guards every step with `isElem` so `ComputableInPolyTime` holds on arbitrary input words while
matching exact group addition on canonical inputs. -/
def frostGroupCommitWord (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (items : List (FROSTCommitWord × ℕ)) : List Bool :=
  items.foldl (fun acc (cp, rho) =>
    if isElem (d, cp.D) && isElem (d, cp.E) then
      F.add (d, acc, F.frostBoundCommitWord d cp rho)
    else acc) (F.encode d 0)

theorem computableInPolyTime_frostGroupCommitWord {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {d : α → F.Desc} {items : α → List (FROSTCommitWord × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hitems : ComputableInPolyTime items enc (encList (encProd encFROSTCommitWord encNat))) :
    ComputableInPolyTime (fun a => F.frostGroupCommitWord isElem (d a) (items a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := F.encDesc) (encA := encProd encFROSTCommitWord encNat) (encL := encList _)
    (encB := encBits)
    (step := fun d acc item =>
      if isElem (d, item.1.D) && isElem (d, item.1.E) then
        F.add (d, acc, F.frostBoundCommitWord d item.1 item.2)
      else acc)
    hd hitems (F.computableInPolyTime_encode_zero hd) (by realize_ppt [frostBoundCommitWord])
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun _ => ⟨0, rfl⟩) ?_
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    (by growth_poly) (fun a _ _ _ ⟨g, hg⟩ => by simpa [← hg] using hlen (d a) g)).1
  rintro a _ _ ⟨⟨D, E⟩, rho⟩ _ ⟨g, rfl⟩
  by_cases hvalid : isElem (d a, D) && isElem (d a, E)
  · obtain ⟨Dg, rfl⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).1
    obtain ⟨Eg, rfl⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).2
    exact ⟨g + (Dg + (rho : ZMod (F.order (d a))) • Eg),
      by simp [hvalid, frostBoundCommitWord, F.smul_encode, F.add_encode]⟩
  · exact ⟨g, by simp [hvalid]⟩

theorem frostGroupCommitWord_encode {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (items : List (CommitPair (F.Carrier d) × ℕ)) :
    F.frostGroupCommitWord isElem d
        (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) =
      F.encode d (items.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum := by
  suffices ∀ init : F.Carrier d,
      (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)).foldl
        (fun acc (cp, rho) =>
          if isElem (d, cp.D) && isElem (d, cp.E) then
            F.add (d, acc, F.frostBoundCommitWord d cp rho)
          else acc) (F.encode d init) =
        F.encode d (init + (items.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum) by
    simpa [frostGroupCommitWord] using this 0
  induction items with
  | nil => simp
  | cons item rest ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, (hmem d _).mpr ⟨item.1.D, rfl⟩,
      (hmem d _).mpr ⟨item.1.E, rfl⟩, Bool.and_self, ↓reduceIte, frostBoundCommitWord_encode,
      F.add_encode, List.sum_cons]
    simpa [add_assoc] using ih (init + boundCommit item.1 (item.2 : ZMod (F.order d)))

/-- Word-level partial signature `((d + e * ρ + λ * s * c) % q).bits`. -/
def frostPartialSignWord (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) : List Bool :=
  ((dNonce + eNonce * rho + lam * share * c) % F.order d).bits

@[fun_prop]
theorem computableInPolyTime_frostPartialSignWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dN eN rho lam share c : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) (hrho : ComputableInPolyTime rho enc encNat)
    (hlam : ComputableInPolyTime lam enc encNat) (hsh : ComputableInPolyTime share enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => F.frostPartialSignWord (d a) (dN a) (eN a) (rho a) (lam a)
      (share a) (c a)) enc encBits := by
  realize_ppt [frostPartialSignWord]

theorem frostPartialSignWord_encode (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) :
    F.frostPartialSignWord d dNonce eNonce rho lam share c =
      F.encScalar d (partialSign (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
        rho lam share c) := by
  simp only [frostPartialSignWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    partialSign, effectiveNonce, ← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul]

/-- Word-level individual share verification reusing `F.encodeSchnorrVerify`: checks
`boundCommit cp rho = z • g - (c * lam) • vk`. -/
def frostVerifyShareWord (d : F.Desc) (cp : FROSTCommitWord) (rho lam c : ℕ)
    (vk zWord : List Bool) : Bool :=
  F.encodeSchnorrVerify d vk (F.frostBoundCommitWord d cp rho) ((c * lam).bits) zWord

theorem frostVerifyShareWord_encode_iff (d : F.Desc) (cp : CommitPair (F.Carrier d))
    (rho lam c : ℕ) (vk : F.Carrier d) (z : ZMod (F.order d)) :
    F.frostVerifyShareWord d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho lam c (F.encode d vk)
        z.val.bits = true ↔
      verifyShare (F.generator d) cp rho lam c vk z := by
  simp [frostVerifyShareWord, frostBoundCommitWord_encode, (F.encode_injective d).eq_iff,
    ofBits_bits, verifyShare, eq_sub_iff_add_eq, eq_comm]

/-- Word-level aggregate signature `(R, (∑ z_i) % q)` encoded as `encProd encBits encBits`. -/
def frostAggregateWord (d : F.Desc) (R : List Bool) (zs : List (List Bool)) : List Bool :=
  let sumZ := zs.foldl (fun acc zw => (acc + ofBits zw) % F.order d) 0
  encProd encBits encBits (R, sumZ.bits)

theorem frostAggregateWord_encode (d : F.Desc) (R : F.Carrier d) (zs : List (ZMod (F.order d))) :
    F.frostAggregateWord d (F.encode d R) (zs.map fun z => z.val.bits) =
      let sig : Sig (F.Carrier d) (F.order d) := ⟨R, zs.sum⟩
      encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z) := by
  have hfold (acc : ℕ) (hacc : acc < F.order d) :
      (zs.map fun z => z.val.bits).foldl (fun a zw => (a + ofBits zw) % F.order d) acc =
        ((acc : ZMod (F.order d)) + zs.sum).val := by
    induction zs generalizing acc with
    | nil => simp [ZMod.val_natCast_of_lt hacc]
    | cons z rest ih =>
      rw [List.map_cons, List.foldl_cons, ih _ (Nat.mod_lt _ (F.prime_order d).pos)]
      simp [ofBits_bits, add_assoc]
  simp [frostAggregateWord, encScalar, encNat_apply, hfold 0 (F.prime_order d).pos]

/-- Word-level FROST verification in the ROM: decodes `(R, z)` via the total pair decoder, queries
`H_sig(R, pk, msg)` truncated to `width` bits, and checks `F.encodeSchnorrVerify`. -/
def frostVerifyWord (d : F.Desc) (width : ℕ) (pk msg sig : List Bool) :
    FunctionOracleComp Unit Bool := do
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  let c ← List.take width <$> ProbOracleComp.query ((), F.frostSigPayload d tz.1 pk msg)
  return F.encodeSchnorrVerify d pk tz.1 c tz.2

theorem isOraclePPTOn_frostVerifyWord :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.frostVerifyWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  realize_ppt [frostVerifyWord]

theorem frostVerifyWord_encode_eq (d : F.Desc) (width : ℕ) (pk : F.Carrier d)
    (msg : List Bool) (sig : Sig (F.Carrier d) (F.order d)) {Store : Type}
    (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store)
    (cBits : List Bool) (store' : Store)
    (hdet : handler ((), F.frostSigPayload d (F.encode d sig.R) (F.encode d pk) msg) st =
      PMF.pure (cBits, store')) :
    ProbOracleComp.runWith handler
        (F.frostVerifyWord d width (F.encode d pk) msg
          (encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z))) st =
      PMF.pure
        (decide (verify (F.generator d)
          (fun R' pk' m' =>
            if R' = sig.R ∧ pk' = pk ∧ m' = msg then
              (ofBits (cBits.take width) : ZMod (F.order d))
            else 0)
          pk msg sig), store') := by
  simp only [frostVerifyWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hdet, _root_.PMF.pure_map,
    _root_.PMF.pure_bind, (Decoder.bits.pair Decoder.bits).decode_enc, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply]
  congr 2
  simp [(F.encode_injective d).eq_iff, ofBits_bits, verify, eq_sub_iff_add_eq, eq_comm]

/-! ### 4. Session-scoped non-concurrent signing oracle and completeness -/

/-- Check that `quorum` has no duplicates, every index lies below `parties`, and its size is in
`[threshold, parties]`. -/
def frostQuorumValid (parties threshold : ℕ) (quorum : List ℕ) : Bool :=
  quorum.all (fun i => decide (quorum.count i = 1) && decide (i < parties)) &&
    decide (threshold ≤ quorum.length) && decide (quorum.length ≤ parties)

theorem frostQuorumValid_iff (parties threshold : ℕ) (quorum : List ℕ) :
    frostQuorumValid parties threshold quorum = true ↔
      quorum.Nodup ∧ (∀ i ∈ quorum, i < parties) ∧
        threshold ≤ quorum.length ∧ quorum.length ≤ parties := by
  simp only [frostQuorumValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_eq_one, forall_and, and_assoc]

@[fun_prop]
theorem computableInPolyTime_frostQuorumValid {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {quorum : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat)) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool := by
  realize_ppt [frostQuorumValid]

/-- Look up party `i`'s commitment pair in `corruptCommits`. -/
def frostLookupCommit (corruptCommits : List (ℕ × FROSTCommitWord)) (i : ℕ) : FROSTCommitWord :=
  (corruptCommits.lookup i).getD ⟨[], []⟩

@[fun_prop]
theorem computableInPolyTime_frostLookupCommit {α : Type} {enc : α ↪ List Bool}
    {cc : α → List (ℕ × FROSTCommitWord)} {i : α → ℕ}
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLookupCommit (cc a) (i a)) enc encFROSTCommitWord := by
  realize_ppt [frostLookupCommit]

/-- Validate that every corrupted party `i ∈ quorum` (`corrupt.contains i`) has a canonical group
commitment pair in `corruptCommits` accepted by `isElem`. -/
def frostCorruptCommitsValid (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (corrupt quorum : List ℕ) (corruptCommits : List (ℕ × FROSTCommitWord)) : Bool :=
  quorum.all fun i =>
    if corrupt.contains i then
      match corruptCommits.lookup i with
      | some cp => isElem (d, cp.D) && isElem (d, cp.E)
      | none => false
    else true

@[fun_prop]
theorem computableInPolyTime_frostCorruptCommitsValid {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : α → F.Desc} {corrupt quorum : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap) :
    ComputableInPolyTime
      (fun a => F.frostCorruptCommitsValid isElem (d a) (corrupt a) (quorum a) (cc a))
      enc encBool := by
  realize_ppt [frostCorruptCommitsValid]

/-- Assemble the round-1 commitment list `B` over `quorum` from corrupted commitments and honest
nonces. -/
def frostSessionCommitsB (d : F.Desc) (quorum corrupt : List ℕ)
    (corruptCommits : List (ℕ × FROSTCommitWord))
    (honestNonces : List (ℕ × ℕ × ℕ)) : List (ℕ × FROSTCommitWord) :=
  quorum.map fun i =>
    if corrupt.contains i then (i, frostLookupCommit corruptCommits i)
    else (honestNonces.lookup i).elim (i, ⟨[], []⟩)
      fun de => (i, F.frostCommitPair d de.1 de.2)

@[fun_prop]
theorem computableInPolyTime_frostSessionCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat)))) :
    ComputableInPolyTime
      (fun a => F.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
      enc encFROSTCommitMap := by
  realize_ppt [frostSessionCommitsB]

/-- Compute the honest signer partial-signature replies for `commitsB` and `rhoNats`. -/
def frostSessionReplies (d : F.Desc) (quorum corrupt shares : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (honestNonces : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) (cNat : ℕ) : List FROSTShareReply :=
  ((commitsB.zip rhoNats).filter fun ((i, _), _) => !corrupt.contains i).map
    fun ((i, cp), rho) =>
      (honestNonces.lookup i).elim ⟨i, cp, []⟩ fun (dNonce, eNonce) =>
        ⟨i, cp, F.frostPartialSignWord d dNonce eNonce rho
          (frostLagrangeWeight (F.order d) quorum i) (shares.getD i 0) cNat⟩

@[fun_prop]
theorem computableInPolyTime_frostSessionReplies {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt shares : α → List ℕ}
    {commitsB : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    {rhoNats : α → List ℕ} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime (fun a => F.frostSessionReplies (d a) (quorum a) (corrupt a)
      (shares a) (commitsB a) (hn a) (rhoNats a) (cNat a))
      enc (encList encFROSTShareReply) := by
  unfold frostSessionReplies
  simp_rw [List.getD_eq_getElem?_getD]
  realize_ppt

/-- Non-concurrent single-call FROST signing session oracle:
decodes `(quorum, msg, corruptCommits)` via `decFROSTSignReq`, validates the quorum and
corrupted commitments, samples fresh nonces for honest parties `i ∈ quorum \ corrupt`, queries
`H_bind` for every participant in `quorum`, queries `H_sig`, and returns honest
`(i, (D_i, E_i), z_i)` replies wrapped in `encSilentOption`. -/
noncomputable def frostSignSession (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt : List ℕ) (shares : List ℕ) (reqWord : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits then
    let honest := req.quorum.filter fun i => !corrupt.contains i
    let honestNonces ← ProbOracleComp.sample
      (honest.mapM fun i => do
        let dN ← F.sampleExp n d
        let eN ← F.sampleExp n d
        return (i, dN % F.order d, eN % F.order d))
    let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
    let rhoBits ← req.quorum.mapM fun i =>
      List.take width <$> ProbOracleComp.query
        ((), F.frostBindPayload d pk i req.msg commitsB)
    let rhoNats := rhoBits.map ofBits
    let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
    let cBits ← List.take width <$> ProbOracleComp.query
      ((), F.frostSigPayload d R pk req.msg)
    let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces rhoNats
      (ofBits cBits)
    return encSilentOption (encList encFROSTShareReply) (some replies)
  else
    return encSilentOption (encList encFROSTShareReply) none

theorem isOraclePPTOn_frostSignSession {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {n : α → ℕ} {d : α → F.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      F.frostSignSession isElem (n a) (d a) (parties a) (threshold a) (width a)
        (pk a) (corrupt a) (shares a) (reqWord a)) := by
  unfold frostSignSession
  refine IsOraclePPTOn.ite (by realize_ppt) ?_ (by realize_ppt)
  let E₃ := encProd enc (encList (encProd encNat (encProd encNat encNat)))
  have hsamp : IsPPTOn enc (encList (encProd encNat (encProd encNat encNat)))
      (fun a => ((decFROSTSignReq.decode (reqWord a)).quorum.filter
        fun i => !(corrupt a).contains i).mapM fun i => do
          let dN ← F.sampleExp (n a) (d a)
          let eN ← F.sampleExp (n a) (d a)
          return (i, dN % F.order (d a), eN % F.order (d a))) := by
    have _ : IsPPTOn (encProd enc encNat) encNat (fun x : α × ℕ => F.sampleExp (n x.1) (d x.1)) :=
      F.isPPTOn_sampleExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    have _ : IsPPTOn (encProd (encProd enc encNat) encNat) encNat
        (fun x : (α × ℕ) × ℕ => F.sampleExp (n x.1.1) (d x.1.1)) :=
      F.isPPTOn_sampleExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    realize_ppt
  refine hsamp.isOraclePPTOn.bind_with ?_
  have hbind : ComputableInPolyTime (fun s : α × List (ℕ × ℕ × ℕ) =>
      let req := decFROSTSignReq.decode (reqWord s.1)
      let commitsB := F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2
      req.quorum.map fun i => F.frostBindPayload (d s.1) (pk s.1) i req.msg commitsB)
      E₃ (encList encBits) := by realize_ppt
  have hrho := IsOraclePPTOn.mapM_query_take () hbind (hw.comp (ComputableInPolyTime.fst enc _))
  simp only [List.mapM_map, Function.comp_def] at hrho
  refine hrho.bind_with ?_
  have _ : ComputableInPolyTime
      (fun p : F.Desc × List (FROSTCommitWord × ℕ) => F.frostGroupCommitWord isElem p.1 p.2)
      (encProd F.encDesc (encList (encProd encFROSTCommitWord encNat))) encBits :=
    F.computableInPolyTime_frostGroupCommitWord hisElem hmem (by fun_prop) (by fun_prop)
  realize_ppt

/-- Completeness helper: key tuple support characterization for `frostKeyGen`. -/
private theorem frostKeyGen_mem_support {n : ℕ} {d : F.Desc} {parties threshold : ℕ}
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support) :
    ∃ coeffs : List ℕ, coeffs.length = threshold ∧
      let f : Polynomial (ZMod (F.order d)) := Polynomial.ofCoeffList (coeffs.map Nat.cast)
      pk = F.encode d (f.eval 0 • F.generator d) ∧
      shares.length = parties ∧
      (∀ i < parties, (shares.getD i 0 : ZMod (F.order d)) = f.eval (i + 1 : ZMod (F.order d))) ∧
      vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  supp_cases hkey [frostKeyGen]
  rename_i coeffs hcoeffs
  refine ⟨coeffs, ((ProbComp.mem_support_replicate_iff _ _ _).mp hcoeffs).1, ?_, by simp,
    fun i hi => by simp [List.getD_eq_getElem?_getD, hi, Polynomial.natCast_evalCoeffListMod],
    by simp [F.smul_encode]⟩
  rw [Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
  cases coeffs <;> simp [F.smul_encode]

private theorem sum_lagrange_shares_eq_sk (d : F.Desc) {parties threshold : ℕ}
    (hp : parties < F.order d) {coeffs : List ℕ} (hlen : coeffs.length = threshold)
    {quorum : List ℕ} (hq : frostQuorumValid parties threshold quorum = true) :
    (quorum.map fun i =>
      (frostLagrangeWeight (F.order d) quorum i : ZMod (F.order d)) *
        (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).eval
          (i + 1 : ZMod (F.order d))).sum =
      (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).eval 0 := by
  obtain ⟨hnodup, hlt, hthresh, _⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hdeg : (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).degree <
      (quorum.map (· + 1)).length := by
    rcases coeffs with _ | ⟨c, cs⟩
    · simp
    · have hnd := Polynomial.natDegree_ofCoeffList_le
        ((c :: cs).map (Nat.cast : ℕ → ZMod (F.order d)))
      rw [List.length_map, hlen] at hnd
      rw [List.length_map]
      simp only [List.length_cons] at hlen
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  simpa only [Nat.cast_zero, List.map_map, Function.comp_def, frostLagrangeWeight, Nat.cast_add,
    Nat.cast_one] using
    (eval_eq_sum_lagrangeWeightNat_mul_eval (q := F.order d)
      (shamirNodes_nodup_zmod hnodup fun j hj => (hlt j hj).trans hp) hdeg 0).symm

/-- Lazy `width`-bit uniform random oracle for FROST correctness proofs, built on
`Cslib.memoize`. -/
noncomputable def frostLazyROM (width : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString width)) PMF (List Bool) :=
  fun q st =>
    (Cslib.memoize (fun _ => PMF.uniformOfFintype (BitString width)) q.2 st).map
      (Prod.map List.ofFn id)

private theorem runWith_mapM_query_spec {width : ℕ} {α : Type} (qs : List α)
    (f : α → List Bool) {anws : List (List Bool)}
    {st st' : List (List Bool × BitString width)}
    (h : (anws, st') ∈ (ProbOracleComp.runWith (frostLazyROM width)
      (qs.mapM fun i => List.take width <$> ProbOracleComp.query ((), f i)) st).support) :
    ∃ bs : List (BitString width),
      anws = bs.map List.ofFn ∧
      bs.length = qs.length ∧
      (∀ p ∈ qs.zip bs, st'.lookup (f p.1) = some p.2) ∧
      ∀ k v, st.lookup k = some v → st'.lookup k = some v := by
  induction qs generalizing anws st with
  | nil =>
    supp_cases h [List.mapM_nil, ProbOracleComp.runWith_pure]
    exact ⟨[], rfl, rfl, by simp, fun _ _ => id⟩
  | cons q qs ih =>
    supp_cases h [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, frostLazyROM, Prod.map, id_eq]
    rename_i p₁ hb p₂ hrest
    rcases p₂ with ⟨anws', st₂⟩
    obtain ⟨hlq, hpres₁, -⟩ := Cslib.RandomOracle.mem_support_memoize_lookup _ _ hb
    obtain ⟨bs, rfl, hlen, hlkp, hpres₂⟩ := ih hrest
    refine ⟨p₁.1 :: bs, by simp [List.take_of_length_le], congrArg Nat.succ hlen,
      fun p hp => ?_, fun k v hk => hpres₂ k v (hpres₁ k v hk)⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hpres₂ _ _ hlq
    · exact hlkp p hp

private theorem honestNonces_lookup_mem {n : ℕ} {d : F.Desc} {qs : List ℕ} (hnodup : qs.Nodup)
    {nonces : List (ℕ × ℕ × ℕ)}
    (h : nonces ∈ (ProbComp.eval (qs.mapM fun i => do
      let dN ← F.sampleExp n d
      let eN ← F.sampleExp n d
      return (i, dN % F.order d, eN % F.order d))).support) :
    ∀ i ∈ qs, ∃ de, nonces.lookup i = some de := by
  induction qs generalizing nonces with
  | nil => simp
  | cons q qs ih =>
    supp_cases h [List.mapM_cons]
    rename_i dN _ eN _ rest hrest
    rintro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨(dN % F.order d, eN % F.order d), by simp [List.lookup]⟩
    · have hne : (i == q) = false :=
        beq_false_of_ne fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hi)
      simpa [List.lookup, hne] using ih (List.nodup_cons.mp hnodup).2 hrest i hi

private theorem frostSession_commits_replies_spec (d : F.Desc) {parties : ℕ}
    (quorum fullQuorum shares : List ℕ) (vks : List (List Bool)) (coeffs : List ℕ)
    (hvks : vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d))
    (hshLen : shares.length = parties) (hlt : ∀ i ∈ quorum, i < parties)
    (hsh : ∀ i < parties, (shares.getD i 0 : ZMod (F.order d)) =
      (Polynomial.ofCoeffList (coeffs.map Nat.cast)).eval (i + 1 : ZMod (F.order d)))
    (nonces : List (ℕ × ℕ × ℕ)) (hnonces : ∀ i ∈ quorum, ∃ de, nonces.lookup i = some de)
    (rhoNats : List ℕ) (hlen : rhoNats.length = quorum.length) (cNat : ℕ) :
    let f : Polynomial (ZMod (F.order d)) := Polynomial.ofCoeffList (coeffs.map Nat.cast)
    let aggCommits := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)), p.2)
    let partials := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      partialSign (⟨de.1, de.2⟩ : NoncePair (F.order d))
        p.2 (frostLagrangeWeight (F.order d) fullQuorum p.1) (shares.getD p.1 0) cNat
    let commitsB := F.frostSessionCommitsB d quorum [] [] nonces
    let replies := F.frostSessionReplies d fullQuorum [] shares commitsB nonces rhoNats cNat
    replies.map FROSTShareReply.party = quorum ∧
      replies.map (fun r => (r.party, r.commit)) = commitsB ∧
      (commitsB.map Prod.snd).zip rhoNats =
        aggCommits.map (fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) ∧
      replies.map FROSTShareReply.response = partials.map (fun z => z.val.bits) ∧
      (∀ p ∈ replies.zip rhoNats, F.frostVerifyShareWord d p.1.commit p.2
        (frostLagrangeWeight (F.order d) fullQuorum p.1.party) cNat
        (vks.getD p.1.party []) p.1.response = true) ∧
      partials.sum • F.generator d =
        (aggCommits.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum +
          (cNat : ZMod (F.order d)) • ((quorum.map fun i =>
            (frostLagrangeWeight (F.order d) fullQuorum i : ZMod (F.order d)) *
              f.eval (i + 1 : ZMod (F.order d))).sum • F.generator d) := by
  induction quorum generalizing rhoNats with
  | nil => simp [frostSessionCommitsB, frostSessionReplies]
  | cons q qs ih =>
    rcases rhoNats with _ | ⟨rho, rs⟩
    · simp at hlen
    · obtain ⟨⟨dN, eN⟩, hq⟩ := hnonces q List.mem_cons_self
      obtain ⟨ihp, ihcB, ih₁, ih₂, ih₃, ih₄⟩ := ih (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
        (fun i hi => hnonces i (List.mem_cons_of_mem _ hi)) rs (Nat.succ.inj hlen)
      simp only [frostSessionCommitsB, frostSessionReplies, List.map_cons, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, hq, Option.elim_some, List.zip_cons_cons,
        List.filter_cons, Bool.not_false, frostCommitPair_encode, frostPartialSignWord_encode,
        encScalar, Function.Embedding.coeFn_mk, encNat_apply, Option.getD_some,
        List.mem_cons, List.sum_cons, add_smul, smul_add] at ihp ihcB ih₁ ih₂ ih₃ ih₄ ⊢
      refine ⟨congrArg _ ihp, congrArg _ ihcB, congrArg _ ih₁, congrArg _ ih₂,
        fun p hp => hp.elim (fun heq => ?_) (ih₃ p), ?_⟩
      · subst heq
        rw [show vks.getD q [] =
              F.encode d ((shares.getD q 0 : ZMod (F.order d)) • F.generator d) by
          simp [hvks, List.getD_eq_getElem?_getD, hshLen, hlt q List.mem_cons_self]]
        exact (F.frostVerifyShareWord_encode_iff d _ rho _ cNat _ _).mpr
          (verifyShare_partialSign _ (⟨dN, eN⟩ : NoncePair (F.order d)) rho _ _ cNat)
      · rw [ih₄]
        simp only [hsh q (hlt q List.mem_cons_self), partialSign, effectiveNonce, commitNonces,
          boundCommit, add_smul, ← mul_smul]
        rw [mul_comm (rho : ZMod (F.order d)), mul_comm _ (cNat : ZMod (F.order d))]
        abel_nf

/-- Honest quorum signing, ROM-bound share verification, commitment/share aggregation, and
aggregate Schnorr verification accept with probability `1` in the lazy shared ROM: every reply's
binding factor `rhoBits` matches `store'.lookup (frostBindPayload ...)`, each share verifies under
that exact ROM binding factor, `R` equals `frostGroupCommitWord` aggregated from those replies and
binding factors, and `frostVerifyWord` accepts the aggregated signature. -/
theorem frost_honest_completeness {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ)
    (hp : parties < F.order d)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support)
    {quorum : List ℕ} (hq : frostQuorumValid parties threshold quorum = true)
    (msg : List Bool) {store : List (List Bool × BitString width)}
    {repliesWord : List Bool} {store' : List (List Bool × BitString width)}
    (hsig : (repliesWord, store') ∈
      (ProbOracleComp.runWith (frostLazyROM width)
        (F.frostSignSession isElem n d parties threshold width pk [] shares
          (encFROSTSignReq ⟨quorum, msg, []⟩)) store).support) :
    ∃ (replies : List FROSTShareReply) (rhoBits : List (BitString width))
      (R : F.Carrier d) (c : BitString width),
      repliesWord = encSilentOption (encList encFROSTShareReply) (some replies) ∧
      replies.map FROSTShareReply.party = quorum ∧
      rhoBits.length = replies.length ∧
      (∀ p ∈ replies.zip rhoBits,
        store'.lookup
            (F.frostBindPayload d pk p.1.party msg
              (replies.map fun r => (r.party, r.commit))) = some p.2 ∧
          F.frostVerifyShareWord d p.1.commit (ofBits (List.ofFn p.2))
            (frostLagrangeWeight (F.order d) quorum p.1.party)
            (ofBits (List.ofFn c)) (vks.getD p.1.party []) p.1.response = true) ∧
      F.encode d R = F.frostGroupCommitWord isElem d
        ((replies.zip rhoBits).map fun p => (p.1.commit, ofBits (List.ofFn p.2))) ∧
      store'.lookup (F.frostSigPayload d (F.encode d R) pk msg) = some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (F.frostVerifyWord d width pk msg
            (F.frostAggregateWord d (F.encode d R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨coeffs, hclen, rfl, hshLen, hsh, hvks⟩ := F.frostKeyGen_mem_support hkey
  obtain ⟨hnodup, hlt, _, _⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hcv : F.frostCorruptCommitsValid isElem d [] quorum [] = true := by
    simp [frostCorruptCommitsValid]
  supp_cases hsig [frostSignSession, decFROSTSignReq.decode_enc, hq, hcv, List.contains_nil,
    Bool.not_false, List.filter_true, Bool.and_self, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, frostLazyROM, Prod.map, id_eq]
  rename_i nonces hnonces' p₁ hrho p₂ hc
  rcases p₁ with ⟨rhoRaw, st₁⟩
  rcases p₂ with ⟨c, stRaw'⟩
  dsimp only at hrho hc ⊢
  obtain ⟨hlookSig, hpresSig, -⟩ := Cslib.RandomOracle.mem_support_memoize_lookup _ _ hc
  obtain ⟨rhoBits, rfl, hrhoLen, hlkpBind, -⟩ := runWith_mapM_query_spec quorum _ hrho
  have htake : List.take width (List.ofFn c) = List.ofFn c := List.take_of_length_le (by simp)
  rw [htake]
  set rhoNats := (rhoBits.map List.ofFn).map ofBits
  obtain ⟨hparties, hcommitsB, hcB, hrp, hverShares, hsum⟩ :=
    F.frostSession_commits_replies_spec d quorum quorum shares vks coeffs hvks hshLen hlt hsh
      nonces (honestNonces_lookup_mem F hnodup hnonces') rhoNats (by simp [rhoNats, hrhoLen])
      (ofBits (List.ofFn c))
  set replies := F.frostSessionReplies d quorum [] shares
    (F.frostSessionCommitsB d quorum [] [] nonces) nonces rhoNats (ofBits (List.ofFn c))
  set R : F.Carrier d := ((quorum.zip rhoNats).map fun p =>
    let de := (nonces.lookup p.1).getD (0, 0)
    boundCommit (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)))
      (p.2 : ZMod (F.order d))).sum
  have hRword : F.frostGroupCommitWord isElem d
      ((F.frostSessionCommitsB d quorum [] [] nonces).map Prod.snd |>.zip rhoNats) =
      F.encode d R := by
    rw [hcB, frostGroupCommitWord_encode F hmem]
    simp [R, List.map_map, Function.comp_def]
  rw [hRword] at hlookSig
  refine ⟨replies, rhoBits, R, c, rfl, hparties, by rw [hrhoLen, ← hparties, List.length_map],
    fun p hp => ⟨?_, ?_⟩, ?_, hlookSig, ?_⟩
  · rw [hcommitsB]
    refine hpresSig _ _ (hlkpBind (p.1.party, p.2) ?_)
    rw [← hparties, List.zip_map_left]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · refine hverShares (p.1, ofBits (List.ofFn p.2)) ?_
    rw [show rhoNats = rhoBits.map (ofBits ∘ List.ofFn) by simp [rhoNats, List.map_map],
      List.zip_map_right]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · rw [← hRword]
    congr 1
    rw [← hcommitsB, List.map_map, show rhoNats = rhoBits.map (ofBits ∘ List.ofFn) by
      simp [rhoNats, List.map_map], List.zip_map_left, List.zip_map_right, List.map_map]
    rfl
  · rw [hrp, frostAggregateWord_encode, F.frostVerifyWord_encode_eq d width _ msg ⟨R, _⟩
      (frostLazyROM width) stRaw' (List.ofFn c) stRaw'
      (by simp [frostLazyROM, Cslib.memoize_of_some _ _ _ c hlookSig])]
    dsimp only at hsum
    rw [sum_lagrange_shares_eq_sk F d hp hclen hq] at hsum
    congr 2
    simpa only [verify, decide_eq_true_eq, ↓reduceIte, and_self, htake, R, List.map_map,
      Function.comp_def] using hsum

end Cslib.Crypto.PrimeOrderGroupFamily
