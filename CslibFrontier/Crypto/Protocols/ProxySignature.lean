/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

/-!
# Warrant-based Schnorr proxy signatures: fixed-group algebraic core

This module formalizes the fixed-group algebraic core of an unweighted two-Schnorr warrant-based
proxy signature key-addition variant (inspired by Kim-Park-Won, ICICS 1997, and Mambo, Usuda, and
Okamoto, ACM CCS 1996 / IEICE Transactions on Fundamentals 1996) over an additive `ZMod q`-module
`G`, reusing `Cslib.Crypto.Protocols.SigmaProtocol.schnorr` and `linearExtract` from
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Linear.lean`.

An original signer holding `(skO, pkO = skO • g)` delegates signing authority for a warrant `w : W`
to a proxy signer holding `(skP, pkP = skP • g)` via a confidential `Delegation` tuple
`(warrant, commitK, respSigma)` binding `pkP` (but not `pkO`) inside the delegation hash:
`respSigma • g = commitK + Hw warrant pkP commitK • pkO`. Unlike KPW97's proxy-protected key
addition and the challenge-weighted Schnorr KPW variant in Boldyreva, Palacio, and Warinschi (BPW)
(IACR ePrint 2003/096 / *Journal of Cryptology* 25 (2012)), which weight `skP` and `pkP` by the
delegation challenge (`sigma_p = sigma + e * skP`, `pk_p = K + e • (pkO + pkP)`), this variant
leaves `+ skP` and `+ pkP` unweighted: the proxy signer keeps `respSigma` secret, derives
`deriveProxySk skP del = del.respSigma + skP` for the derived proxy public key
`proxyPubKey Hw pkO pkP warrant commitK = commitK + Hw warrant pkP commitK • pkO + pkP`, and
outputs a public `ProxySig` containing `(warrant, commitK, sigR, sigS)` without `respSigma` (with
`Hm` omitting `(pkO, pkP)`). Public verifiers check only the Schnorr verification equation under
`proxyPubKey`.

## Main definitions

* `Cslib.Crypto.Protocols.ProxySignature.Delegation`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxySig`: confidential warrant delegation and public
  proxy signature structures (with `ProxySig` omitting `respSigma`).
* `Cslib.Crypto.Protocols.ProxySignature.delegate`,
  `Cslib.Crypto.Protocols.ProxySignature.deriveProxySk`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.sign`: delegation, proxy key derivation, and proxy
  signing.
* `Cslib.Crypto.Protocols.ProxySignature.verifyDelegationWith`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySigWith`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySig`: challenge-parameterized and
  hash-specialized verifiers delegating directly to `SigmaProtocol.schnorr`.
* `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySk`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySignerSk`: two-fork witness extractors
  delegating to `SigmaProtocol.linearExtract`.

## Main results

All results below are fixed-group exact algebraic identities, extraction theorems, and hijacking
rejection statements (no computational security claim):

* `Cslib.Crypto.Protocols.ProxySignature.deriveProxySk_smul_eq_proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyDelegation_delegate`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySig_sign`: proxy key consistency and honest
  delegation/signature completeness for any nonzero `q : ℕ` (`[NeZero q]`).
* `Cslib.Crypto.Protocols.ProxySignature.verifyDelegation_hijack_eq_false`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyProxySig_hijack_eq_false`: rejection
  (`[Fact q.Prime]`) of forwarding a delegation `del` bound to `pkP`, or naively reusing `del` via
  `sign` with `deriveProxySk skE del`, under a well-formed `(skE, pkE)` whenever `pkO ≠ 0` and `Hw`
  distinguishes `pkE` from `pkP`.
* `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk_smul_eq_pkO`,
  `Cslib.Crypto.Protocols.ProxySignature.extractOriginalSk_of_delegation_fork`: two-fork original
  secret-key extraction (`[Fact q.Prime]`).
* `Cslib.Crypto.Protocols.ProxySignature.extractProxySk_smul_eq_proxyPubKey`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySignerSk_smul_eq_pkP`,
  `Cslib.Crypto.Protocols.ProxySignature.extractProxySk_of_sig_fork`: two-fork proxy-key
  extraction and proxy-signer key extraction given the honest proxy's `del.respSigma`
  (`[Fact q.Prime]`).

## Scope

Fixed-group algebraic completeness, key consistency, two-fork special soundness, and rejection of
naive delegation reuse over an additive `ZMod q`-module `G`. The formalized equations capture an
**unweighted** two-Schnorr key-addition variant with `pkP` bound inside `Hw w pkP commitK`,
omitting KPW97's delegation-challenge weight on `skP` and `pkP` (consistent with the remark in
`CslibFrontier/Crypto/Protocols/ProxySignature/Concrete.lean` and distinct from both the
challenge-weighted Schnorr KPW variant in Boldyreva, Palacio, and Warinschi, IACR ePrint 2003/096 /
*Journal of Cryptology* 25 (2012), and BPW's Triple-Schnorr construction, which is cited below as
historical context). Plain Schnorr fixed-challenge special HVZK is already proved by
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr_specialHVZK`.

**Lack of proxy protection (original-signer `pkP`-cancellation attack):** Because `+ pkP` is
unweighted in `proxyPubKey Hw pkO pkP w commitK = commitK + Hw w pkP commitK • pkO + pkP`, this
unweighted two-Schnorr variant does **not** defend against rogue-key attacks or provide proxy
protection against a dishonest original signer. Given only `skO` (`pkO = skO • g`) and any target
`pkP` (without knowing `skP`), setting `commitK := k • g - pkP` and
`skForge := k + Hw w pkP commitK * skO` yields
`skForge • g = k • g + Hw w pkP commitK • pkO = proxyPubKey Hw pkO pkP w commitK`, so
`⟨w, commitK, r • g, r + Hm w commitK m (r • g) * skForge⟩` passes `verifyProxySig` for any
`w`, `m`, `Hw`, `Hm`, `k`, and `r`. This probability-`1` forgery is formalized in
`Cslib.Crypto.Protocols.ProxySignature.succProbability_origSignerRogue_eq_one`
(`CslibFrontier/Crypto/Protocols/ProxySignature/Concrete.lean`) and in the random-oracle model by
`Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_proxyProtected_unweighted`
(`CslibFrontier/Crypto/Computational/ProxySignature/Scheme.lean`). By contrast, under the
challenge-weighted public key `commitK + e • (pkO + pkP)` with `e = Hw w pkP commitK`, the same
`commitK := k • g - pkP` produces `k • g + e • pkO + (e - 1) • pkP`, failing to cancel `pkP` for
prime `q` whenever `e ≠ 1` and `pkP ≠ 0`. Accordingly, `extractProxySignerSk_smul_eq_pkP` requires a
valid delegation `del` satisfying `verifyDelegation g Hw pkO pkP del = true`.

**Omitted key bindings in `Hw` and `Hm` (rogue-`pkO'` re-attribution):** Because `Hw` takes
`(w, pkP, commitK)` without `pkO` and `Hm` takes `(w, commitK, m, sigR)` without `(pkO, pkP)`, any
accepting signature `sig = ⟨w, K, R, s⟩` under `(pkO, pkP)` can be re-attributed to `(pkO', pkE)`
for prime `q` and any `pkE` with `cE := Hw w pkE K ≠ 0` by setting
`pkO' := cE⁻¹ • (Hw w pkP K • pkO + pkP - pkE)`, which preserves `proxyPubKey` and `Hm`.

Computational discrete-logarithm security, adaptive ROM/EUF-CMA proxy-unforgeability games,
warrant-semantics validation, and PPT encodings are out of scope. No section, theorem, or page
locators of the cited papers are claimed.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996.
* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures: Delegation of the Power to Sign Messages*,
  IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences, 1996.
* S. Kim, S. Park, and D. Won, *Proxy Signatures, Revisited*, ICICS 1997.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, IACR ePrint 2003/096 / *Journal of Cryptology* 25 (2012).
-/

public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Crypto.Protocols.SigmaProtocol

/-- Confidential warrant-bound delegation tuple `(warrant, commitK, respSigma)` sent from the
original signer to the proxy signer; `respSigma` must remain secret to the proxy signer. -/
@[ext]
structure Delegation (G W : Type) (q : ℕ) where
  /-- Authorization warrant specifying permitted messages or scope. -/
  warrant : W
  /-- Ephemeral delegation commitment `commitK = k • g`. -/
  commitK : G
  /-- Secret delegation scalar `respSigma = k + Hw warrant pkP commitK * skO`. -/
  respSigma : ZMod q

/-- Computable equality for `Delegation G W q` without redundant `[DecidableEq (ZMod q)]`. -/
instance instDecidableEqDelegation {G W : Type} {q : ℕ} [DecidableEq G] [DecidableEq W] :
    DecidableEq (Delegation G W q)
  | ⟨w₁, k₁, s₁⟩, ⟨w₂, k₂, s₂⟩ =>
    if hw : w₁ = w₂ then
      if hk : k₁ = k₂ then
        if hs : s₁ = s₂ then isTrue (by subst hw hk hs; rfl)
        else isFalse fun h => hs (congrArg Delegation.respSigma h)
      else isFalse fun h => hk (congrArg Delegation.commitK h)
    else isFalse fun h => hw (congrArg Delegation.warrant h)

/-- Public proxy signature tuple `(warrant, commitK, sigR, sigS)` omitting `respSigma`. -/
@[ext]
structure ProxySig (G W : Type) (q : ℕ) where
  /-- Authorization warrant bound into the delegation. -/
  warrant : W
  /-- Public delegation commitment `commitK = k • g`. -/
  commitK : G
  /-- Ephemeral signing commitment `sigR = r • g`. -/
  sigR : G
  /-- Schnorr response `sigS = r + Hm warrant commitK m sigR * skProxy`. -/
  sigS : ZMod q

/-- Computable equality for `ProxySig G W q` without redundant `[DecidableEq (ZMod q)]`. -/
instance instDecidableEqProxySig {G W : Type} {q : ℕ} [DecidableEq G] [DecidableEq W] :
    DecidableEq (ProxySig G W q)
  | ⟨w₁, k₁, r₁, s₁⟩, ⟨w₂, k₂, r₂, s₂⟩ =>
    if hw : w₁ = w₂ then
      if hk : k₁ = k₂ then
        if hr : r₁ = r₂ then
          if hs : s₁ = s₂ then isTrue (by subst hw hk hr hs; rfl)
          else isFalse fun h => hs (congrArg ProxySig.sigS h)
        else isFalse fun h => hr (congrArg ProxySig.sigR h)
      else isFalse fun h => hk (congrArg ProxySig.commitK h)
    else isFalse fun h => hw (congrArg ProxySig.warrant h)

section Operations

variable {q : ℕ} {G W M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Create a Schnorr warrant delegation binding proxy public key `pkP` (omitting `pkO` from `Hw`),
using original signer secret `skO` and nonce `k`. -/
@[expose] def delegate (g : G) (Hw : W → G → G → ZMod q) (skO : ZMod q) (w : W) (pkP : G)
    (k : ZMod q) : Delegation G W q :=
  ⟨w, k • g, k + Hw w pkP (k • g) * skO⟩

/-- Derive the unweighted proxy signing secret key `del.respSigma + skP` from a delegation and
`skP` (omitting KPW97's delegation-challenge weight on `skP`). -/
@[expose] def deriveProxySk (skP : ZMod q) (del : Delegation G W q) : ZMod q :=
  del.respSigma + skP

/-- Unweighted public verification key `commitK + Hw w pkP commitK • pkO + pkP` induced by
`(w, commitK)` and `(pkO, pkP)` (omitting KPW97's delegation-challenge weight on `pkP`). -/
@[expose] def proxyPubKey (Hw : W → G → G → ZMod q) (pkO pkP : G) (w : W) (commitK : G) : G :=
  commitK + Hw w pkP commitK • pkO + pkP

/-- Sign a message `m` under delegation `del` using derived proxy secret `skProxy` and nonce `r`
(with `Hm` omitting `(pkO, pkP)`), outputting only public signature fields. -/
@[expose] def sign (g : G) (Hm : W → G → M → G → ZMod q) (skProxy : ZMod q)
    (del : Delegation G W q) (m : M) (r : ZMod q) : ProxySig G W q :=
  ⟨del.warrant, del.commitK, r • g, r + Hm del.warrant del.commitK m (r • g) * skProxy⟩

variable [NeZero q] [DecidableEq G]

/-- Verify a delegation against explicit challenge `c` via `SigmaProtocol.schnorr`. -/
@[expose] noncomputable def verifyDelegationWith (g pkO : G) (c : ZMod q)
    (del : Delegation G W q) : Bool :=
  (schnorr (Function.Embedding.refl (ZMod q)) g).verify pkO del.commitK c del.respSigma

/-- Verify a delegation `del` intended for proxy public key `pkP` using delegation hash `Hw`. -/
@[expose] noncomputable def verifyDelegation (g : G) (Hw : W → G → G → ZMod q) (pkO pkP : G)
    (del : Delegation G W q) : Bool :=
  verifyDelegationWith g pkO (Hw del.warrant pkP del.commitK) del

/-- Verify a proxy signature against explicit signing challenge `e` under `proxyPubKey` via
`SigmaProtocol.schnorr`. -/
@[expose] noncomputable def verifyProxySigWith (g : G) (Hw : W → G → G → ZMod q) (pkO pkP : G)
    (e : ZMod q) (sig : ProxySig G W q) : Bool :=
  (schnorr (Function.Embedding.refl (ZMod q)) g).verify
    (proxyPubKey Hw pkO pkP sig.warrant sig.commitK) sig.sigR e sig.sigS

/-- Verify a proxy signature `sig` on message `m` under `(pkO, pkP)` using delegation hash `Hw`
and message hash `Hm`. -/
@[expose] noncomputable def verifyProxySig (g : G) (Hw : W → G → G → ZMod q)
    (Hm : W → G → M → G → ZMod q) (pkO pkP : G) (m : M) (sig : ProxySig G W q) : Bool :=
  verifyProxySigWith g Hw pkO pkP (Hm sig.warrant sig.commitK m sig.sigR) sig

end Operations

section Completeness

variable {q : ℕ} [NeZero q] {G W M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

private theorem verifyDelegationWith_iff (g pkO : G) (c : ZMod q) (del : Delegation G W q) :
    verifyDelegationWith g pkO c del = true ↔
      (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
        pkO del.commitK c del.respSigma := by
  rfl

private theorem verifyProxySigWith_iff (g : G) (Hw : W → G → G → ZMod q) (pkO pkP : G)
    (e : ZMod q) (sig : ProxySig G W q) :
    verifyProxySigWith g Hw pkO pkP e sig = true ↔
      (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
        (proxyPubKey Hw pkO pkP sig.warrant sig.commitK) sig.sigR e sig.sigS := by
  rfl

/-- Any valid delegation for `pkP` makes `(deriveProxySk skP del) • g` equal
`proxyPubKey Hw pkO pkP del.warrant del.commitK` whenever `pkP = skP • g`. -/
theorem deriveProxySk_smul_eq_proxyPubKey {g : G} {Hw : W → G → G → ZMod q} {pkO pkP : G}
    {skP : ZMod q} (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO pkP del = true) :
    deriveProxySk skP del • g = proxyPubKey Hw pkO pkP del.warrant del.commitK := by
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff] at hdel
  simp only [deriveProxySk, proxyPubKey, add_smul, hdel, hpkP, Function.Embedding.refl_apply]

/-- An honest delegation produced by `delegate` passes `verifyDelegation` for `[NeZero q]`. -/
theorem verifyDelegation_delegate (g : G) (Hw : W → G → G → ZMod q) {pkO : G} {skO : ZMod q}
    (hpkO : pkO = skO • g) (w : W) (pkP : G) (k : ZMod q) :
    verifyDelegation g Hw pkO pkP (delegate g Hw skO w pkP k) = true := by
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff]
  simp only [delegate, add_smul, mul_smul, Function.Embedding.refl_apply, hpkO]

/-- An honest proxy signature produced by `sign` with `deriveProxySk skP del` passes
`verifyProxySig` whenever `del` is valid for `pkP` and `pkP = skP • g`. -/
theorem verifyProxySig_sign (g : G) (Hw : W → G → G → ZMod q) (Hm : W → G → M → G → ZMod q)
    {pkO pkP : G} {skP : ZMod q} (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO pkP del = true) (m : M) (r : ZMod q) :
    verifyProxySig g Hw Hm pkO pkP m (sign g Hm (deriveProxySk skP del) del m r) = true := by
  simp only [verifyProxySig, verifyProxySigWith_iff, schnorr_accepts_iff]
  simp only [sign, add_smul, mul_smul, Function.Embedding.refl_apply,
    deriveProxySk_smul_eq_proxyPubKey hpkP hdel]

end Completeness

section HijackingAndExtraction

variable {q : ℕ} [Fact q.Prime] {G W M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- **Cross-proxy hijacking rejection (delegation)**: a valid delegation `del` bound to `pkP`
fails `verifyDelegation` for any other proxy key `pkE` whose delegation hash differs from `pkP`'s,
provided `pkO ≠ 0`. -/
theorem verifyDelegation_hijack_eq_false {g : G} {Hw : W → G → G → ZMod q} {pkO pkP pkE : G}
    (hpkO : pkO ≠ 0) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO pkP del = true)
    (hhash : Hw del.warrant pkE del.commitK ≠ Hw del.warrant pkP del.commitK) :
    verifyDelegation g Hw pkO pkE del = false := by
  by_contra hbad
  have htrue : verifyDelegation g Hw pkO pkE del = true := Bool.eq_true_of_not_eq_false hbad
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff,
    Function.Embedding.refl_apply] at hdel htrue
  have hsub : (Hw del.warrant pkE del.commitK - Hw del.warrant pkP del.commitK) • pkO = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (htrue.symm.trans hdel)
  rcases smul_eq_zero.mp hsub with hc | hp
  · exact hhash (sub_eq_zero.mp hc)
  · exact hpkO hp

/-- **Cross-proxy hijacking rejection (signing)**: an eavesdropper holding a well-formed key pair
`(skE, pkE = skE • g)` and a valid delegation `del` issued for `pkP` fails `verifyProxySig` under
`(pkO, pkE)` when naively reusing `del` via `sign` with `deriveProxySk skE del`, provided
`pkO ≠ 0`, `Hw` distinguishes `pkE` from `pkP`, and `Hm` is nonzero. -/
theorem verifyProxySig_hijack_eq_false {g : G} {Hw : W → G → G → ZMod q}
    {Hm : W → G → M → G → ZMod q} {pkO pkP pkE : G} {skE : ZMod q} (hpkO : pkO ≠ 0)
    (hpkE : pkE = skE • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO pkP del = true)
    (hhash : Hw del.warrant pkE del.commitK ≠ Hw del.warrant pkP del.commitK)
    (m : M) (r : ZMod q) (hm : Hm del.warrant del.commitK m (r • g) ≠ 0) :
    verifyProxySig g Hw Hm pkO pkE m (sign g Hm (deriveProxySk skE del) del m r) = false := by
  by_contra hbad
  have htrue : verifyProxySig g Hw Hm pkO pkE m
      (sign g Hm (deriveProxySk skE del) del m r) = true := Bool.eq_true_of_not_eq_false hbad
  simp only [verifyProxySig, verifyProxySigWith_iff, schnorr_accepts_iff, sign,
    Function.Embedding.refl_apply] at htrue
  have hdiff : Hm del.warrant del.commitK m (r • g) • (deriveProxySk skE del • g) =
      Hm del.warrant del.commitK m (r • g) •
        proxyPubKey Hw pkO pkE del.warrant del.commitK := by
    rw [← mul_smul]
    exact add_left_cancel (by simpa only [add_smul, mul_smul] using htrue)
  have hkey : deriveProxySk skE del • g = proxyPubKey Hw pkO pkE del.warrant del.commitK := by
    rw [← inv_smul_smul₀ hm (deriveProxySk skE del • g), hdiff, inv_smul_smul₀ hm]
  have hhijack : verifyDelegation g Hw pkO pkE del = true := by
    simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff,
      Function.Embedding.refl_apply]
    simp only [deriveProxySk, proxyPubKey, add_smul, ← hpkE] at hkey
    exact add_right_cancel hkey
  exact absurd hhijack (Bool.eq_false_iff.mp (verifyDelegation_hijack_eq_false hpkO hdel hhash))

/-- Extract a candidate original signer secret from two delegations sharing `commitK`. -/
@[expose] def extractOriginalSk (c₁ c₂ : ZMod q) (del₁ del₂ : Delegation G W q) : ZMod q :=
  linearExtract (Function.Embedding.refl (ZMod q))
    del₁.commitK del₁.commitK c₁ del₁.respSigma c₂ del₂.respSigma

/-- Extract a candidate derived proxy secret from two proxy signatures sharing `sigR`. -/
@[expose] def extractProxySk (e₁ e₂ : ZMod q) (sig₁ sig₂ : ProxySig G W q) : ZMod q :=
  linearExtract (Function.Embedding.refl (ZMod q))
    sig₁.sigR sig₁.sigR e₁ sig₁.sigS e₂ sig₂.sigS

/-- Isolate the proxy signer's own secret key `skP` by subtracting an honest proxy delegation scalar
`respSigma` from the extracted proxy signing key. -/
@[expose] def extractProxySignerSk (respSigma e₁ e₂ : ZMod q) (sig₁ sig₂ : ProxySig G W q) :
    ZMod q :=
  extractProxySk e₁ e₂ sig₁ sig₂ - respSigma

/-- Two accepting delegations with the same `commitK` and distinct challenges extract a witness `w`
satisfying `w • g = pkO` via `SigmaProtocol.schnorr_specialSoundness`. -/
theorem extractOriginalSk_smul_eq_pkO {g pkO : G} {c₁ c₂ : ZMod q} {del₁ del₂ : Delegation G W q}
    (hc : c₁ ≠ c₂) (hk : del₁.commitK = del₂.commitK)
    (h₁ : verifyDelegationWith g pkO c₁ del₁ = true)
    (h₂ : verifyDelegationWith g pkO c₂ del₂ = true) :
    extractOriginalSk c₁ c₂ del₁ del₂ • g = pkO := by
  rw [verifyDelegationWith_iff] at h₁ h₂
  rw [hk] at h₁
  simpa only [extractOriginalSk, linearExtract] using
    schnorr_specialSoundness pkO del₂.commitK c₁ del₁.respSigma c₂ del₂.respSigma hc h₁ h₂

/-- When `g ≠ 0` and `pkO = skO • g`, a delegation fork recovers `skO` exactly. -/
theorem extractOriginalSk_of_delegation_fork {g pkO : G} {skO c₁ c₂ : ZMod q}
    (hg : g ≠ 0) (hpkO : pkO = skO • g) {del₁ del₂ : Delegation G W q}
    (hc : c₁ ≠ c₂) (hk : del₁.commitK = del₂.commitK)
    (h₁ : verifyDelegationWith g pkO c₁ del₁ = true)
    (h₂ : verifyDelegationWith g pkO c₂ del₂ = true) :
    extractOriginalSk c₁ c₂ del₁ del₂ = skO :=
  smul_left_injective (ZMod q) hg ((extractOriginalSk_smul_eq_pkO hc hk h₁ h₂).trans hpkO)

/-- Two accepting proxy signatures sharing `(warrant, commitK, sigR)` with distinct challenges
extract `skProxy` satisfying `skProxy • g = proxyPubKey` via `schnorr_specialSoundness`. -/
theorem extractProxySk_smul_eq_proxyPubKey {g : G} {Hw : W → G → G → ZMod q} {pkO pkP : G}
    {e₁ e₂ : ZMod q} {sig₁ sig₂ : ProxySig G W q} (he : e₁ ≠ e₂)
    (hw : sig₁.warrant = sig₂.warrant) (hk : sig₁.commitK = sig₂.commitK)
    (hr : sig₁.sigR = sig₂.sigR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySk e₁ e₂ sig₁ sig₂ • g = proxyPubKey Hw pkO pkP sig₁.warrant sig₁.commitK := by
  rw [verifyProxySigWith_iff] at h₁ h₂
  have hs₁ : (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
      (proxyPubKey Hw pkO pkP sig₁.warrant sig₁.commitK) sig₂.sigR e₁ sig₁.sigS := hr ▸ h₁
  have hs₂ : (schnorr (Function.Embedding.refl (ZMod q)) g).Accepts
      (proxyPubKey Hw pkO pkP sig₁.warrant sig₁.commitK) sig₂.sigR e₂ sig₂.sigS :=
    hw ▸ hk ▸ h₂
  simpa only [extractProxySk, linearExtract] using
    schnorr_specialSoundness (proxyPubKey Hw pkO pkP sig₁.warrant sig₁.commitK) sig₂.sigR
      e₁ sig₁.sigS e₂ sig₂.sigS he hs₁ hs₂

/-- Given a valid delegation `del` matching `(sig₁.warrant, sig₁.commitK)`, subtracting
`del.respSigma` from the extracted proxy key isolates a witness for `pkP`. -/
theorem extractProxySignerSk_smul_eq_pkP {g : G} {Hw : W → G → G → ZMod q} {pkO pkP : G}
    {del : Delegation G W q} (hdel : verifyDelegation g Hw pkO pkP del = true)
    {e₁ e₂ : ZMod q} {sig₁ sig₂ : ProxySig G W q} (he : e₁ ≠ e₂)
    (hdw : sig₁.warrant = del.warrant) (hdk : sig₁.commitK = del.commitK)
    (hw : sig₁.warrant = sig₂.warrant) (hk : sig₁.commitK = sig₂.commitK)
    (hr : sig₁.sigR = sig₂.sigR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySignerSk del.respSigma e₁ e₂ sig₁ sig₂ • g = pkP := by
  have hproxy := extractProxySk_smul_eq_proxyPubKey he hw hk hr h₁ h₂
  simp only [verifyDelegation, verifyDelegationWith_iff, schnorr_accepts_iff,
    Function.Embedding.refl_apply] at hdel
  simp only [extractProxySignerSk, sub_smul, hproxy, hdw, hdk, proxyPubKey, hdel,
    add_sub_cancel_left]

/-- When `g ≠ 0` and `pkP = skP • g`, a proxy-signature fork together with a valid delegation
`del` matching `(sig₁.warrant, sig₁.commitK)` recovers both `deriveProxySk skP del` and `skP`. -/
theorem extractProxySk_of_sig_fork {g : G} {Hw : W → G → G → ZMod q} {pkO pkP : G} {skP : ZMod q}
    (hg : g ≠ 0) (hpkP : pkP = skP • g) {del : Delegation G W q}
    (hdel : verifyDelegation g Hw pkO pkP del = true) {e₁ e₂ : ZMod q} {sig₁ sig₂ : ProxySig G W q}
    (he : e₁ ≠ e₂) (hdw : sig₁.warrant = del.warrant) (hdk : sig₁.commitK = del.commitK)
    (hw : sig₁.warrant = sig₂.warrant) (hk : sig₁.commitK = sig₂.commitK)
    (hr : sig₁.sigR = sig₂.sigR)
    (h₁ : verifyProxySigWith g Hw pkO pkP e₁ sig₁ = true)
    (h₂ : verifyProxySigWith g Hw pkO pkP e₂ sig₂ = true) :
    extractProxySk e₁ e₂ sig₁ sig₂ = deriveProxySk skP del ∧
      extractProxySignerSk del.respSigma e₁ e₂ sig₁ sig₂ = skP := by
  have hskP : extractProxySignerSk del.respSigma e₁ e₂ sig₁ sig₂ = skP :=
    smul_left_injective (ZMod q) hg
      ((extractProxySignerSk_smul_eq_pkP hdel he hdw hdk hw hk hr h₁ h₂).trans hpkP)
  refine ⟨?_, hskP⟩
  rw [← hskP, extractProxySignerSk, deriveProxySk, add_comm, sub_add_cancel]

end HijackingAndExtraction

section BoundaryWitnesses

/-- Unweighted `pkP`-cancellation witness: with `commitK := k • g - pkP` and
`skForge := k + Hw w pkP commitK * skO`, a dishonest original signer knowing only `skO` produces an
accepting `ProxySig` under `verifyProxySig` for any target `pkP` without knowing `skP`. -/
private example {q : ℕ} [NeZero q] {G W M : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (Hw : W → G → G → ZMod q) (Hm : W → G → M → G → ZMod q)
    (skO k r : ZMod q) (pkP : G) (w : W) (m : M) :
    let pkO := skO • g
    let commitK := k • g - pkP
    let skForge := k + Hw w pkP commitK * skO
    let sigR := r • g
    let sig : ProxySig G W q := ⟨w, commitK, sigR, r + Hm w commitK m sigR * skForge⟩
    verifyProxySig g Hw Hm pkO pkP m sig = true := by
  have hkey : (k + Hw w pkP (k • g - pkP) * skO) • g =
      proxyPubKey Hw (skO • g) pkP w (k • g - pkP) := by
    simp only [proxyPubKey, add_smul, mul_smul]
    abel
  dsimp only
  rw [verifyProxySig, verifyProxySigWith_iff, schnorr_accepts_iff]
  simp only [Function.Embedding.refl_apply, add_smul, mul_smul, hkey]

/-- Weighted cancellation-obstruction witness: under KPW97/BPW challenge-weighted key addition
`commitK + e • (pkO + pkP)` with `e := Hw w pkP commitK`, the cancellation commitment
`commitK := k • g - pkP` yields `k • g + e • pkO + (e - 1) • pkP`, which differs from
`(k + e * skO) • g` for prime `q` whenever `e ≠ 1` and `pkP ≠ 0`. -/
private example {q : ℕ} [Fact q.Prime] {G W : Type} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (Hw : W → G → G → ZMod q) (skO k : ZMod q) (pkP : G) (w : W)
    (he : Hw w pkP (k • g - pkP) ≠ 1) (hpkP : pkP ≠ 0) :
    let pkO := skO • g
    let commitK := k • g - pkP
    let e := Hw w pkP commitK
    commitK + e • (pkO + pkP) = k • g + e • pkO + (e - 1) • pkP ∧
      commitK + e • (pkO + pkP) ≠ (k + e * skO) • g := by
  dsimp only
  set e := Hw w pkP (k • g - pkP)
  have hid : (k • g - pkP) + e • (skO • g + pkP) = k • g + e • (skO • g) + (e - 1) • pkP := by
    rw [smul_add, sub_smul, one_smul]
    abel
  refine ⟨hid, fun h => ?_⟩
  rw [hid, add_smul, mul_smul] at h
  have hzero : (e - 1) • pkP = 0 := add_left_cancel (by simpa only [add_zero] using h)
  rcases smul_eq_zero.mp hzero with hc | hp
  · exact he (sub_eq_zero.mp hc)
  · exact hpkP hp

/-- Omitted hash-binding witness (rogue-`pkO'` re-attribution): because `Hw` omits `pkO` and `Hm`
omits `(pkO, pkP)`, any accepting signature `sig` under `(pkO, pkP)` also verifies under
`(pkO', pkE)` for `pkO' := cE⁻¹ • (Hw w pkP K • pkO + pkP - pkE)` whenever
`cE := Hw w pkE K ≠ 0`. -/
private example {q : ℕ} [Fact q.Prime] {G W M : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (Hw : W → G → G → ZMod q) (Hm : W → G → M → G → ZMod q)
    (pkO pkP pkE : G) (m : M) (sig : ProxySig G W q)
    (hsig : verifyProxySig g Hw Hm pkO pkP m sig = true)
    (hcE : Hw sig.warrant pkE sig.commitK ≠ 0) :
    let pkO' := (Hw sig.warrant pkE sig.commitK)⁻¹ •
      (Hw sig.warrant pkP sig.commitK • pkO + pkP - pkE)
    proxyPubKey Hw pkO' pkE sig.warrant sig.commitK =
        proxyPubKey Hw pkO pkP sig.warrant sig.commitK ∧
      verifyProxySig g Hw Hm pkO' pkE m sig = true := by
  dsimp only
  have hpk : proxyPubKey Hw
      ((Hw sig.warrant pkE sig.commitK)⁻¹ •
        (Hw sig.warrant pkP sig.commitK • pkO + pkP - pkE))
      pkE sig.warrant sig.commitK =
      proxyPubKey Hw pkO pkP sig.warrant sig.commitK := by
    simp only [proxyPubKey, smul_inv_smul₀ hcE]
    abel
  refine ⟨hpk, ?_⟩
  simpa only [verifyProxySig, verifyProxySigWith, hpk] using hsig

end BoundaryWitnesses

end Cslib.Crypto.Protocols.ProxySignature
