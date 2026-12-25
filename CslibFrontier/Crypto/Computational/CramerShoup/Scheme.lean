/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData
public import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Multiplicative Cramer–Shoup Encryption Scheme and Adaptive Projective-Hash Rejection

This module formalizes the **Multiplicative Cramer–Shoup public-key encryption scheme**
($\mathcal{E}_{\mathrm{MCS}}$, [Boneh and Shoup, Section 12.5.3, Section 12.7, and Exercise 12.27,
printed pp. 488–493, 501–502, 521–522][BonehShoup2023], over an arbitrary associated-data type
`AD : Type`) over a `PrimeOrderGroupFamily`, proves its algebraic and word-level
decryption correctness and polynomial-time computability certificates, and establishes the
**adaptive Lemma 12.8 projective-hash rejection bound** and **Lemma 12.6 one-time group-mask
challenge blindness** (the hops `cramerShoupGame3` $\to$ `cramerShoupGame3Half` $\to$
`cramerShoupGame4` $\to$ `cramerShoupGame5`, covering Games 4 $\to$ 5 $\to$ 6 in the proof of
Theorem 12.9, printed pp. 492–493)
against an adaptive `ADCCA2AdversaryOf Msg AD`. Groups are written additively as
`ZMod (F.order d)`-modules (matching `DiscreteLog`, `DiffieHellman`, `ElGamal`, and
`ProjectiveHash`).

## Source Statements ([BonehShoup2023], Sections 12.5.1–12.5.3, 12.7 & Exercise 12.27)

Verbatim from [BonehShoup2023], Section 12.7, Definition 12.7 (printed pp. 501–502):
> **Definition 12.7 (CCA and 1CCA security with associated data).** The definition of CCA
> security for ordinary public-key encryption schemes carries over naturally to AD public-key
> encryption schemes. Attack Game 12.1 is modified as follows. For encryption queries, in
> addition to a pair of messages $(m_{i0}, m_{i1})$, the adversary also submits associated data
> $d_i$, and the challenger computes $c_i \xleftarrow{R} E(pk, m_{ib}, d_i)$. For decryption
> queries, in addition to a ciphertext $\hat{c}_j$, the adversary submits associated data
> $\hat{d}_j$, and the challenger computes $\hat{m}_j \leftarrow D(sk, \hat{c}_j, \hat{d}_j)$.
> The restriction is that the pair $(\hat{c}_j, \hat{d}_j)$ may not be among the pairs
> $(c_1, d_1), (c_2, d_2), \ldots$ corresponding to previous encryption queries. An adversary
> $\mathcal{A}$'s advantage in this game is denoted
> $\text{CCA}^{\text{ad}}\text{adv}[\mathcal{A}, \mathcal{E}]$, and the scheme is said to be CCA
> secure if this advantage is negligible for all efficient adversaries $\mathcal{A}$. If we
> restrict the adversary to a single encryption query, as in Definition 12.2, the advantage is
> denoted $\text{1CCA}^{\text{ad}}\text{adv}[\mathcal{A}, \mathcal{E}]$, and the scheme is said
> to be 1CCA secure if this advantage is negligible for all efficient adversaries $\mathcal{A}$.

Verbatim from [BonehShoup2023], Sections 12.5.1–12.5.2 (Lemma 12.6 in §12.5.1, printed p. 486;
Lemma 12.8 in §12.5.2, printed p. 488):
> **Lemma 12.6.** In Attack Game 12.4, $\Pr[W_0] = \Pr[W_1]$ for all adversaries $\mathcal{A}$.
> …
> **Lemma 12.8.** In Attack Game 12.5, for any adversary $\mathcal{A}$ that outputs at most $Q$
> tuples, the probability that it wins is at most $Q/q$.

Verbatim from [BonehShoup2023], Section 12.5.3 (printed pp. 488–493):
> - the key generation algorithm runs as follows:
>   $$\begin{aligned}
>   G() :=\quad & \alpha \xleftarrow{R} \mathbb{Z}_q,\; u \leftarrow g^\alpha,\;
>     \sigma, \tau \xleftarrow{R} \mathbb{Z}_q,\; h \leftarrow g^\sigma u^\tau \\
>   & \sigma_1, \tau_1, \sigma_2, \tau_2 \xleftarrow{R} \mathbb{Z}_q,\;
>     h_1 \leftarrow g^{\sigma_1} u^{\tau_1},\; h_2 \leftarrow g^{\sigma_2} u^{\tau_2} \\
>   & pk \leftarrow (u, h, h_1, h_2),\;
>     sk \leftarrow (\sigma, \tau, \sigma_1, \tau_1, \sigma_2, \tau_2),\;
>     \text{output } (pk, sk);
>   \end{aligned}$$
> …
> **Game 5.** We again widen the rejection rule at line (5), replacing it with:
> $$(5) \qquad \text{if } \hat{v}^\alpha \ne \hat{w} \text{ or }
>   \mathit{Coll}_{u,v}(\hat{u}, \hat{v}) \text{ or } z' \ne f'(\hat{v}, \hat{w}, \hat{\rho})$$
> So this rule will reject the ciphertext if $(\hat{v}, \hat{w}) \notin L_u$.
> Let $Z_5$ be the event that in Game 5, some decryption query, which would not have triggered the
> rejection rule of Game 4, does trigger the wider rejection rule in Game 5. Clearly, Games 4 and 5
> proceed identically unless event $Z_5$ occurs. By the Difference Lemma, we have
> $$|\Pr[W_4] - \Pr[W_5]| \le \Pr[Z_5]. \quad (12.26)$$
> We will argue that $\Pr[Z_5] \le Q_d / q$. $(12.27)$
> …
> **Game 6.** Everything we did so far was leading to this point, which is the crux of the proof. We
> replace line (2) in Fig. 12.3 with $z \xleftarrow{R} \mathbb{G}$. We claim that
> $\Pr[W_6] = \Pr[W_5]$. $(12.28)$ This follows from Lemma 12.6, and the fact that in processing
> decryption queries in Game 5, we only need to evaluate $f(\hat{v}, \hat{w})$ at points
> $(\hat{v}, \hat{w}) \in L_u$.
> …
> **Remark 12.3 (Group membership verification).** For reasons similar to that discussed in
> Remark 12.1, it is essential that given a ciphertext $(v, w, z', c)$, the decryption algorithm for
> $\mathcal{E}_{\mathrm{CS}}$ verifies that $v$ and $w$ are in $\mathbb{G}$. It is not necessary to
> explicitly check that $z'$ is in $\mathbb{G}$, since the check that
> $v^{\sigma_1 + \rho \sigma_2} w^{\tau_1 + \rho \tau_2} = z'$ implies that $z'$ is in $\mathbb{G}$.

Verbatim from [BonehShoup2023], Exercise 12.27 (printed pp. 521–522):
> **12.27 (Multiplicative Cramer-Shoup encryption).** Consider the following multiplicative version
> of the Cramer-Shoup encryption scheme (presented in Section 12.5) that supports associated data
> (see Section 12.7) coming from a set $\mathcal{D}$. Let $\mathbb{G}$ be a cyclic group of prime
> order $q$ with generator $g \in \mathbb{G}$. Let
> $H' : \mathbb{G}^3 \times \mathcal{D} \to \mathbb{Z}_q$ be a hash function. The encryption scheme
> $\mathcal{E}_{\mathrm{MCS}} = (G, E, D)$ is defined over $(\mathbb{G}, \mathcal{D}, \mathbb{G}^4)$
> as follows. Key generation is exactly as in $\mathcal{E}_{\mathrm{CS}}$. For a given public key
> $pk = (u, h, h_1, h_2) \in \mathbb{G}^4$ message $m \in \mathbb{G}$, and associated data
> $d \in \mathcal{D}$, the encryption algorithm runs as follows:
> $$E(pk, m, d) := \beta \xleftarrow{R} \mathbb{Z}_q,\; v \leftarrow g^\beta,\;
>   w \leftarrow u^\beta,\; e \leftarrow h^\beta \cdot m,\;
>   \rho \leftarrow H'(v, w, e, d),\; z' \leftarrow (h_1 h_2^\rho)^\beta,\;
>   \text{output } (v, w, e, z').$$
> For a given secret key
> $sk = (\sigma, \tau, \sigma_1, \tau_1, \sigma_2, \tau_2) \in \mathbb{Z}_q^6$ and a ciphertext
> $(v, w, e, z') \in \mathbb{G}^4$, and associated data $d \in \mathcal{D}$, the decryption
> algorithm runs as follows:
> $$D(sk, (v, w, e, z', d)) := \rho \leftarrow H'(v, w, e, d);\;
>   \text{if } v^{\sigma_1 + \rho \sigma_2} w^{\tau_1 + \rho \tau_2} = z'
>   \text{ then output } e / (v^\sigma w^\tau) \text{ else output reject}.$$
> Show that $\mathcal{E}_{\mathrm{MCS}}$ is CCA secure, provided $H'$ is collision resistant and the
> DDH assumption holds for $\mathbb{G}$.

## Existing Notions Considered

* `Cslib.Crypto.PrimeOrderGroupFamily` (`DiffieHellman.lean`) and `ElGamal` (`ElGamal.lean`):
  reused for group descriptions, carriers, generators, encodings, and word-level group operations.
* `Cslib.Crypto.ProjectiveHash`
  (`CslibFrontier/Crypto/Computational/CramerShoup/ProjectiveHash.lean`): reused for `projHash`,
  `projHashAux`, `projHash2`, `projHash2Aux`, fiber identities, `projHashFiberEquiv`,
  `projHash2QueryFiberEquiv`, and `uniform_projHash_fiber_add`.
* `Cslib.Crypto.Encryption.ADCCA2AdversaryOf`
  (`CslibFrontier/Crypto/Computational/Encryption/CCA/AssociatedData.lean`) and
  `Cslib.Crypto.isCollisionFor` (`CollisionResistant.lean`): reused for adaptive 1CCA-AD
  adversaries and Phase 2 hash collisions in `ZMod (F.order d)`.
* `Cslib.Crypto.Game` (`Game.lean`, `CslibFrontier/Crypto/Game/UntilBad.lean`):
  reused for `runStatelessOracle`,
  `advantage_runStatelessOracle_bind_le`, `bind_runStatelessOracle_comm`,
  `advantage_runStatelessOracle_le_of_support`, `advantage_bind_le_nnreal`,
  `advantage_bind_le_of_support`, `advantage_bind_comm`, and
  `advantage_uniform_bind_of_eq_of_ne`.

## Main definitions and results

* `CramerShoupSK`, `CramerShoupPublicKey`, `CramerShoupCiphertext`, `CramerShoupTripleExponents`,
  `encCramerShoupSK`, `encCramerShoupPublicKeyWords`, `encCramerShoupCiphertextWords`,
  `encCramerShoupTripleExponents`: named record types and canonical bit-string encodings for
  Cramer–Shoup secret keys, public keys, ciphertexts, and triple exponent draws.
* `cramerShoupHashMod`, `cramerShoupPublicKey`, `cramerShoupEncrypt`, `cramerShoupDecrypt`,
  `encodeCramerShoupPublicKey`, `encodeCramerShoupEncrypt`, `encodeCramerShoupChallenge`,
  `decodeCramerShoup`: algebraic and word-level Multiplicative Cramer–Shoup operations.
* `cramerShoupDecrypt_cramerShoupEncrypt`, `decodeCramerShoup_encode`,
  `decodeCramerShoup_cramerShoupEncrypt`, `computableInPolyTime_encodeCramerShoupPublicKey`,
  `computableInPolyTime_encodeCramerShoupEncrypt`,
  `computableInPolyTime_encodeCramerShoupChallenge`, `computableInPolyTime_decodeCramerShoup`:
  decryption correctness and polynomial-time computability certificates.
* `isCramerShoupHashInput`, `isCramerShoupHashInput_iff`,
  `computableInPolyTime_isCramerShoupHashInput`,
  `decodeCramerShoup_eq_none_of_isCramerShoupHashInput_eq_false`: the well-formed inputs
  $\mathbb{G}^3 \times \mathcal{D}$ of the hash $H'$, on which the security theorems assume
  collision resistance; they are exactly the encoded tuples, membership is decidable in polynomial
  time, and decryption rejects every ciphertext whose hashed tuple is not well-formed.
* `cramerShoupGame3`, `cramerShoupGame3Half`, `cramerShoupGame4`, `cramerShoupGame5`,
  `advantage_cramerShoupGame3_game3Half_le`, `advantage_cramerShoupGame3Half_game4_le`,
  `advantage_cramerShoupGame3_game4_le`, `cramerShoupGame5_false_eq_true`,
  `advantage_cramerShoupGame4_game5_le`: the adaptive Lemma 12.8 projective-hash rejection bounds
  (`Q₁ / m`, `Q₂ / m`, `(Q₁ + Q₂) / m`) and Lemma 12.6 one-time group-mask bound (`1 / m`).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM ProjectiveHash Encryption Game
open scoped ENNReal NNReal

/-! ### Domain records and canonical bit-string encodings -/

/-- A 6-exponent Cramer–Shoup secret key `(s, t, s₁, t₁, s₂, t₂)` over exponent type `α`
([BonehShoup2023], Section 12.5.3, printed p. 489). -/
structure CramerShoupSK (α : Type) where
  /-- First payload projective-hash exponent `s` (written `σ` in the group). -/
  s : α
  /-- Second payload projective-hash exponent `t` (written `τ` in the group). -/
  t : α
  /-- First verification projective-hash exponent `s₁` (written `σ₁` in the group). -/
  s₁ : α
  /-- Second verification projective-hash exponent `t₁` (written `τ₁` in the group). -/
  t₁ : α
  /-- Third verification projective-hash exponent `s₂` (written `σ₂` in the group). -/
  s₂ : α
  /-- Fourth verification projective-hash exponent `t₂` (written `τ₂` in the group). -/
  t₂ : α
  deriving DecidableEq, Repr

/-- Apply `f` componentwise to the six secret exponents of a `CramerShoupSK`. -/
def CramerShoupSK.map {α β : Type} (f : α → β) (sk : CramerShoupSK α) : CramerShoupSK β :=
  ⟨f sk.s, f sk.t, f sk.s₁, f sk.t₁, f sk.s₂, f sk.t₂⟩

/-- Encoding of a 6-exponent natural-number secret key `CramerShoupSK ℕ` as the grouped pair of
pairs `((s, t), ((s₁, t₁), (s₂, t₂)))`, preserving the exact wire layout of three framed `(ℕ × ℕ)`
projective-hash key pairs. -/
def encCramerShoupSK : CramerShoupSK ℕ ↪ List Bool :=
  encOfEquiv
    { toFun sk := ((sk.s, sk.t), ((sk.s₁, sk.t₁), (sk.s₂, sk.t₂)))
      invFun | ((s, t), ((s₁, t₁), (s₂, t₂))) => ⟨s, t, s₁, t₁, s₂, t₂⟩
      left_inv | ⟨_, _, _, _, _, _⟩ => rfl
      right_inv | ((_, _), ((_, _), (_, _))) => rfl }
    (encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encNat encNat)))

@[simp]
theorem encCramerShoupSK_apply (sk : CramerShoupSK ℕ) :
    encCramerShoupSK sk =
      encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encNat encNat))
        ((sk.s, sk.t), ((sk.s₁, sk.t₁), (sk.s₂, sk.t₂))) := rfl

section CramerShoupSKFields

variable {γ : Type} {encIn : γ ↪ List Bool} {g : γ → CramerShoupSK ℕ}

private theorem encCramerShoupSK_fields_polyTime :
    ComputableInPolyTime
      (fun sk : CramerShoupSK ℕ => ((sk.s, sk.t), ((sk.s₁, sk.t₁), (sk.s₂, sk.t₂))))
      encCramerShoupSK
      (encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encNat encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[scoped fun_prop]
theorem encCramerShoupSK_s_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).s) encIn encNat :=
  encCramerShoupSK_fields_polyTime.fst'.fst'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_t_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).t) encIn encNat :=
  encCramerShoupSK_fields_polyTime.fst'.snd'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_s₁_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).s₁) encIn encNat :=
  encCramerShoupSK_fields_polyTime.snd'.fst'.fst'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_t₁_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).t₁) encIn encNat :=
  encCramerShoupSK_fields_polyTime.snd'.fst'.snd'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_s₂_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).s₂) encIn encNat :=
  encCramerShoupSK_fields_polyTime.snd'.snd'.fst'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_t₂_polyTime (h : ComputableInPolyTime g encIn encCramerShoupSK) :
    ComputableInPolyTime (fun a => (g a).t₂) encIn encNat :=
  encCramerShoupSK_fields_polyTime.snd'.snd'.snd'.comp h

@[scoped fun_prop]
theorem encCramerShoupSK_mk_polyTime {s t s₁ t₁ s₂ t₂ : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hs₁ : ComputableInPolyTime s₁ encIn encNat)
    (ht₁ : ComputableInPolyTime t₁ encIn encNat)
    (hs₂ : ComputableInPolyTime s₂ encIn encNat)
    (ht₂ : ComputableInPolyTime t₂ encIn encNat) :
    ComputableInPolyTime
      (fun a => CramerShoupSK.mk (s a) (t a) (s₁ a) (t₁ a) (s₂ a) (t₂ a))
      encIn encCramerShoupSK :=
  ComputableInPolyTime.of_enc_eq
    ((hs.prod ht).prod ((hs₁.prod ht₁).prod (hs₂.prod ht₂))) fun _ => rfl

end CramerShoupSKFields

/-- A 4-component Cramer–Shoup public key `(u, h, h₁, h₂)` over carrier or word type `α`
([BonehShoup2023], Section 12.5.3, printed p. 489). -/
structure CramerShoupPublicKey (α : Type) where
  /-- Base element `u = α • g`. -/
  u : α
  /-- Payload projective-hash key `h = σ • g + τ • u`. -/
  h : α
  /-- First verification projective-hash key `h₁ = σ₁ • g + τ₁ • u`. -/
  h₁ : α
  /-- Second verification projective-hash key `h₂ = σ₂ • g + τ₂ • u`. -/
  h₂ : α
  deriving DecidableEq, Repr

/-- Apply `f` componentwise to the four components of a `CramerShoupPublicKey`. -/
def CramerShoupPublicKey.map {α β : Type} (f : α → β) (pk : CramerShoupPublicKey α) :
    CramerShoupPublicKey β :=
  ⟨f pk.u, f pk.h, f pk.h₁, f pk.h₂⟩

/-- Canonical right-nested framing of a 4-component word public key
`CramerShoupPublicKey (List Bool)`: `u`, `h`, and `h₁` are framed, followed by `h₂`. -/
enc_structure encCramerShoupPublicKeyWords : CramerShoupPublicKey (List Bool) where
  u : encBits, h : encBits, h₁ : encBits, h₂ : encBits

/-- A 4-component Multiplicative Cramer–Shoup ciphertext `(v, w, e, z')` over carrier or word type
`α` ([BonehShoup2023], Exercise 12.27, printed pp. 521–522). -/
structure CramerShoupCiphertext (α : Type) where
  /-- First ephemeral element `v = β • g`. -/
  v : α
  /-- Second ephemeral element `w = β • u`. -/
  w : α
  /-- Masked message element `e = β • h + m`. -/
  e : α
  /-- Verification tag `z' = β • (h₁ + ρ • h₂)`. -/
  z' : α
  deriving DecidableEq, Repr

/-- Apply `f` componentwise to the four components of a `CramerShoupCiphertext`. -/
def CramerShoupCiphertext.map {α β : Type} (f : α → β) (ct : CramerShoupCiphertext α) :
    CramerShoupCiphertext β :=
  ⟨f ct.v, f ct.w, f ct.e, f ct.z'⟩

/-- Canonical right-nested framing of a 4-component word ciphertext
`CramerShoupCiphertext (List Bool)`: `v`, `w`, and `e` are framed, followed by `z'`. -/
enc_structure encCramerShoupCiphertextWords : CramerShoupCiphertext (List Bool) where
  v : encBits, w : encBits, e : encBits, z' : encBits

/-- A 3-tuple of sampled natural-number exponents `(a, b, c)` for Cramer–Shoup reductions. -/
structure CramerShoupTripleExponents where
  /-- Public-key base exponent `a`. -/
  a : ℕ
  /-- First challenge exponent `b`. -/
  b : ℕ
  /-- Second challenge exponent `c`. -/
  c : ℕ
  deriving DecidableEq, Repr

/-- Canonical right-nested encoding of `CramerShoupTripleExponents`: `a` and `b` are framed in
binary, followed by `c`. -/
enc_structure encCramerShoupTripleExponents : CramerShoupTripleExponents where
  a : encNat, b : encNat, c : encNat

/-! ### Framing for 4-tuples of bit strings -/

/-- Canonical framing of a 4-tuple of bit strings. -/
def encBits4 : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits encBits))

/-- Unpack a canonically framed 4-tuple of bit strings. -/
def decodeBits4 (w : List Bool) : List Bool × List Bool × List Bool × List Bool :=
  let r1 := dropDelimited w
  let r2 := dropDelimited r1
  (undelimit w, undelimit r1, undelimit r2, dropDelimited r2)

@[simp]
theorem decodeBits4_encBits4 (p : List Bool × List Bool × List Bool × List Bool) :
    decodeBits4 (encBits4 p) = p := by
  rcases p with ⟨a, b, c, d⟩
  simp only [encBits4, decodeBits4, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- Unpack a canonically framed 4-component `CramerShoupPublicKey (List Bool)`. -/
def decodeCramerShoupPublicKeyWords (w : List Bool) : CramerShoupPublicKey (List Bool) :=
  let (u, h, h₁, h₂) := decodeBits4 w
  ⟨u, h, h₁, h₂⟩

theorem decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords
    (pk : CramerShoupPublicKey (List Bool)) :
    decodeCramerShoupPublicKeyWords (encCramerShoupPublicKeyWords pk) = pk :=
  congrArg (fun (u, h, h₁, h₂) => (⟨u, h, h₁, h₂⟩ : CramerShoupPublicKey _))
    (decodeBits4_encBits4 (pk.u, pk.h, pk.h₁, pk.h₂))

@[simp]
theorem decodeCramerShoupPublicKeyWords_encBits4 (u h h₁ h₁' : List Bool) :
    decodeCramerShoupPublicKeyWords (encBits4 (u, h, h₁, h₁')) = ⟨u, h, h₁, h₁'⟩ :=
  decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords ⟨u, h, h₁, h₁'⟩

/-- Unpack a canonically framed 4-component `CramerShoupCiphertext (List Bool)`. -/
def decodeCramerShoupCiphertextWords (w : List Bool) : CramerShoupCiphertext (List Bool) :=
  let (v, w', e, z') := decodeBits4 w
  ⟨v, w', e, z'⟩

theorem decodeCramerShoupCiphertextWords_encCramerShoupCiphertextWords
    (ct : CramerShoupCiphertext (List Bool)) :
    decodeCramerShoupCiphertextWords (encCramerShoupCiphertextWords ct) = ct :=
  congrArg (fun (v, w, e, z') => (⟨v, w, e, z'⟩ : CramerShoupCiphertext _))
    (decodeBits4_encBits4 (ct.v, ct.w, ct.e, ct.z'))

@[simp]
theorem decodeCramerShoupCiphertextWords_encBits4 (v w e z' : List Bool) :
    decodeCramerShoupCiphertextWords (encBits4 (v, w, e, z')) = ⟨v, w, e, z'⟩ :=
  decodeCramerShoupCiphertextWords_encCramerShoupCiphertextWords ⟨v, w, e, z'⟩

/-- Extract the framed `(v, w, e, ad)` 4-tuple from an encoded 4-component ciphertext `ct` and
associated-data bit string `ad`. -/
def extractCramerShoupTuple (ct ad : List Bool) : List Bool :=
  let parts := decodeCramerShoupCiphertextWords ct
  encBits4 (parts.v, parts.w, parts.e, ad)

theorem extractCramerShoupTuple_encCramerShoupCiphertextWords
    (ct : CramerShoupCiphertext (List Bool)) (ad : List Bool) :
    extractCramerShoupTuple (encCramerShoupCiphertextWords ct) ad =
      encBits4 (ct.v, ct.w, ct.e, ad) := by
  simp only [extractCramerShoupTuple,
    decodeCramerShoupCiphertextWords_encCramerShoupCiphertextWords]

@[simp]
theorem extractCramerShoupTuple_encBits4 (v w e z' ad : List Bool) :
    extractCramerShoupTuple (encBits4 (v, w, e, z')) ad = encBits4 (v, w, e, ad) :=
  extractCramerShoupTuple_encCramerShoupCiphertextWords ⟨v, w, e, z'⟩ ad

/-- Unpack a decryption-oracle query `req` into `(ct, ad)`: when `hasAD = true`, unpack the framed
pair `(undelimit req, dropDelimited req)`; when `hasAD = false`, treat `req` as `ct` with empty
associated data `[]`. -/
def splitCramerShoupQuery (hasAD : Bool) (req : List Bool) : List Bool × List Bool :=
  if hasAD then (undelimit req, dropDelimited req) else (req, [])

/-- `decodeBits4` is computable in polynomial time. -/
theorem computableInPolyTime_decodeBits4 :
    ComputableInPolyTime decodeBits4 encBits
      (encProd encBits (encProd encBits (encProd encBits encBits))) := by
  polytime [decodeBits4]

/-- `decodeCramerShoupPublicKeyWords` is computable in polynomial time. -/
theorem computableInPolyTime_decodeCramerShoupPublicKeyWords :
    ComputableInPolyTime decodeCramerShoupPublicKeyWords encBits encCramerShoupPublicKeyWords := by
  have := computableInPolyTime_decodeBits4
  polytime [decodeCramerShoupPublicKeyWords]

/-- `decodeCramerShoupCiphertextWords` is computable in polynomial time. -/
theorem computableInPolyTime_decodeCramerShoupCiphertextWords :
    ComputableInPolyTime decodeCramerShoupCiphertextWords encBits
      encCramerShoupCiphertextWords := by
  have := computableInPolyTime_decodeBits4
  polytime [decodeCramerShoupCiphertextWords]

/-- `extractCramerShoupTuple` is computable in polynomial time. -/
theorem computableInPolyTime_extractCramerShoupTuple :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => extractCramerShoupTuple p.1 p.2)
      (encProd encBits encBits) encBits := by
  have := computableInPolyTime_decodeCramerShoupCiphertextWords
  polytime [extractCramerShoupTuple]

/-- `splitCramerShoupQuery` is computable in polynomial time. -/
theorem computableInPolyTime_splitCramerShoupQuery (hasAD : Bool) :
    ComputableInPolyTime (splitCramerShoupQuery hasAD) encBits (encProd encBits encBits) := by
  cases hasAD <;> realize_ppt [splitCramerShoupQuery]

variable (F : PrimeOrderGroupFamily)

/-! ### Algebraic Multiplicative Cramer–Shoup ([BonehShoup2023], Section 12.5.3 & Exercise 12.27) -/

/-- The $\mathbb{Z}_q$-valued hash family $H'_d(x) = (\mathrm{ofBits}(H(d, x)) : \mathbb{Z}_q)$
induced by a word-level hash function `H : F.Desc × List Bool → List Bool`
([BonehShoup2023], Exercise 12.27, printed p. 521). -/
def cramerShoupHashMod (H : F.Desc × List Bool → List Bool) (d : F.Desc) (x : List Bool) :
    ZMod (F.order d) :=
  (ofBits (H (d, x)) : ZMod (F.order d))

/-- Encode a triple of group elements `(v, w, e) : F.Carrier d × F.Carrier d × F.Carrier d` together
with an encoded associated-data word `ad : List Bool` as a framed 4-tuple bit string. -/
def encodeCramerShoupTuple (d : F.Desc) (v w e : F.Carrier d) (ad : List Bool) : List Bool :=
  encBits4 (F.encode d v, F.encode d w, F.encode d e, ad)

/-- The well-formed inputs of the hash `cramerShoupHashMod H d`: the words of
$\mathbb{G}^3 \times \mathcal{D}$, the domain of $H'$ in [BonehShoup2023], Exercise 12.27
(printed p. 521). A word is accepted when it is a canonically framed 4-tuple
`encBits4 (v, w, e, ad)` whose first three components `isElem` accepts as group elements of `d`.
With associated data (`hasAD = true`) the component `ad` may be any word, since decryption accepts
any associated-data word; without it (`hasAD = false`) it must be `[]`, the only associated data
the scheme then hashes. `isCramerShoupHashInput_iff` shows that these are exactly the words
`encodeCramerShoupTuple d v w e ad`. -/
def isCramerShoupHashInput (hasAD : Bool) (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (x : List Bool) : Bool :=
  let (v, w, e, ad) := decodeBits4 x
  (encBits4 (v, w, e, ad) == x) && isElem (d, v) && isElem (d, w) && isElem (d, e) &&
    (hasAD || ad == [])

/-- When `isElem` accepts exactly the group-element words, `isCramerShoupHashInput` accepts exactly
the encoded tuples `encodeCramerShoupTuple d v w e ad` of $\mathbb{G}^3 \times \mathcal{D}$, with
`ad = []` when `hasAD = false`. -/
theorem isCramerShoupHashInput_iff (hasAD : Bool) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (x : List Bool) :
    F.isCramerShoupHashInput hasAD isElem d x = true ↔
      ∃ (v w e : F.Carrier d) (ad : List Bool), (hasAD = true ∨ ad = []) ∧
        F.encodeCramerShoupTuple d v w e ad = x := by
  refine ⟨fun h => ?_, fun ⟨v, w, e, ad, had, h⟩ => by
    subst h; simp [isCramerShoupHashInput, encodeCramerShoupTuple, (hmem d _).mpr ⟨_, rfl⟩, had]⟩
  rcases hparts : decodeBits4 x with ⟨a, b, c, ad⟩
  simp only [isCramerShoupHashInput, hparts, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    hmem, Set.mem_range] at h
  obtain ⟨⟨⟨⟨hx, v, rfl⟩, w, rfl⟩, e, rfl⟩, had⟩ := h
  exact ⟨v, w, e, ad, had, hx⟩

/-- `isCramerShoupHashInput` is decidable in polynomial time whenever `isElem` is. -/
theorem computableInPolyTime_isCramerShoupHashInput (hasAD : Bool)
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime (fun ⟨d, x⟩ => F.isCramerShoupHashInput hasAD isElem d x)
      (encProd F.encDesc encBits) encBool := by
  have := computableInPolyTime_decodeBits4
  polytime [isCramerShoupHashInput, encBits4]

/-- Algebraic Cramer–Shoup public key `pk = ⟨u, h, h₁, h₂⟩` generated from secret exponents
`(α, σ, τ, σ₁, τ₁, σ₂, τ₂)` ([BonehShoup2023], Section 12.5.3, printed p. 489). -/
def cramerShoupPublicKey (d : F.Desc) (α σ τ σ₁ τ₁ σ₂ τ₂ : ZMod (F.order d)) :
    CramerShoupPublicKey (F.Carrier d) :=
  let u := α • F.generator d; let h := projHashAux F d σ τ u
  let h₁₂ := projHash2Aux F d σ₁ τ₁ σ₂ τ₂ u
  ⟨u, h, h₁₂.1, h₁₂.2⟩

/-- Algebraic Multiplicative Cramer–Shoup encryption $E(pk, m, ad; \beta) = (v, w, e, z')$
([BonehShoup2023], Exercise 12.27, printed p. 521). -/
def cramerShoupEncrypt (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (pk : CramerShoupPublicKey (F.Carrier d))
    (m : F.Carrier d) (ad : List Bool) (β : ZMod (F.order d)) :
    CramerShoupCiphertext (F.Carrier d) :=
  let v := β • F.generator d; let w := β • pk.u; let e := β • pk.h + m
  let ρ := F.cramerShoupHashMod H d (F.encodeCramerShoupTuple d v w e ad)
  ⟨v, w, e, β • (pk.h₁ + ρ • pk.h₂)⟩

/-- Under a genuine public key `cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂`, the components of
`cramerShoupEncrypt` coincide with projective hash evaluation (`Game 0 = Game 1`,
[BonehShoup2023], Section 12.5.3, equation (12.21), printed p. 490). -/
theorem cramerShoupEncrypt_cramerShoupPublicKey (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (α σ τ σ₁ τ₁ σ₂ τ₂ β : ZMod (F.order d)) (m : F.Carrier d) (ad : List Bool) :
    F.cramerShoupEncrypt H d (F.cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂) m ad β =
      let v := β • F.generator d
      let w := (α * β) • F.generator d
      let e := projHash F d σ τ v w + m
      let ρ := F.cramerShoupHashMod H d (F.encodeCramerShoupTuple d v w e ad)
      let z' := projHash2 F d σ₁ τ₁ σ₂ τ₂ ρ v w
      ⟨v, w, e, z'⟩ := by
  have hw : β • (α • F.generator d) = (α * β) • F.generator d := by rw [smul_smul, mul_comm]
  simp only [cramerShoupEncrypt, cramerShoupPublicKey, ← hw, projHash_smul_generator,
    projHash2_smul_generator]

/-- Algebraic Multiplicative Cramer-Shoup decryption $D(sk, (v, w, e, z'), ad)$
(after [BonehShoup2023], Exercise 12.27, printed p. 522, with non-identity ciphertext rejection):
reject identity components `v = 0` or `w = 0`, check
$f'_{\sigma_1,\tau_1,\sigma_2,\tau_2}(v, w, \rho) = z'$ where $\rho = H'(v, w, e, ad)$, and if
all pass output `some (e - f_{σ,τ}(v, w))`. Rejecting `v = 0` or `w = 0` is a library-hardening
deviation from Exercise 12.27, whose textbook decryption outputs $e / (v^\sigma w^\tau)$ whenever
the tag equation holds without rejecting identity components (and therefore accepts honest
$\beta = 0$ ciphertexts). -/
def cramerShoupDecrypt
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (sk : CramerShoupSK (ZMod (F.order d)))
    (ct : CramerShoupCiphertext (F.Carrier d)) (ad : List Bool) :
    Option (F.Carrier d) :=
  let ρ := F.cramerShoupHashMod H d (F.encodeCramerShoupTuple d ct.v ct.w ct.e ad)
  if ct.v ≠ 0 ∧ ct.w ≠ 0 ∧ projHash2 F d sk.s₁ sk.t₁ sk.s₂ sk.t₂ ρ ct.v ct.w = ct.z' then
    some (ct.e - projHash F d sk.s sk.t ct.v ct.w)
  else
    none

/-- **Algebraic Cramer-Shoup decryption correctness** ([BonehShoup2023], Section 12.5.3 &
Exercise 12.27, printed pp. 489, 521-522): decrypting an honest encryption under a nonzero base
exponent `α ≠ 0` and nonzero encryption exponent `β ≠ 0` with `⟨σ, τ, σ₁, τ₁, σ₂, τ₂⟩` and the
same associated data `ad` recovers `some m`. -/
@[simp]
theorem cramerShoupDecrypt_cramerShoupEncrypt
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (α σ τ σ₁ τ₁ σ₂ τ₂ β : ZMod (F.order d)) (hα : α ≠ 0) (hβ : β ≠ 0)
    (m : F.Carrier d) (ad : List Bool) :
    F.cramerShoupDecrypt H d ⟨σ, τ, σ₁, τ₁, σ₂, τ₂⟩
      (F.cramerShoupEncrypt H d (F.cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂) m ad β) ad =
      some m := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hβg : β • F.generator d ≠ 0 := by
    intro h
    exact hβ ((F.smul_generator_bijective d).1 (by simpa only [zero_smul] using h))
  have hαβg : (α * β) • F.generator d ≠ 0 := by
    intro h
    exact mul_ne_zero hα hβ ((F.smul_generator_bijective d).1 (by simpa only [zero_smul] using h))
  rw [F.cramerShoupEncrypt_cramerShoupPublicKey]
  simp only [cramerShoupDecrypt, hβg, hαβg, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
    add_sub_cancel_left]

/-! ### Word-level polynomial-time Cramer–Shoup operations -/

/-- Word-level universal projective hash `f_{s,t}(v, w) = s • v + t • w`. -/
def encodeProjHash (d : F.Desc) (s t : ℕ) (v w : List Bool) : List Bool :=
  F.add (d, F.smul (d, s, v), F.smul (d, t, w))

@[simp]
theorem encodeProjHash_encode (d : F.Desc) (s t : ℕ) (v w : F.Carrier d) :
    F.encodeProjHash d s t (F.encode d v) (F.encode d w) =
      F.encode d (projHash F d (s : ZMod (F.order d)) (t : ZMod (F.order d)) v w) := by
  simp only [encodeProjHash, F.smul_encode, F.add_encode, projHash]

/-- Word-level public projection `h = f_{s,t}(g, u) = s • g + t • u`. -/
def encodeProjHashAux (d : F.Desc) (s t : ℕ) (u : List Bool) : List Bool :=
  F.encodeProjHash d s t (F.encode d (F.generator d)) u

@[simp]
theorem encodeProjHashAux_encode (d : F.Desc) (s t : ℕ) (u : F.Carrier d) :
    F.encodeProjHashAux d s t (F.encode d u) =
      F.encode d (projHashAux F d (s : ZMod (F.order d)) (t : ZMod (F.order d)) u) := by
  simp only [encodeProjHashAux, encodeProjHash_encode, projHashAux]

/-- Word-level $\text{universal}_2$ projective hash
`f'_{s₁,t₁,s₂,t₂}(v, w, r) = f_{s₁,t₁}(v, w) + r • f_{s₂,t₂}(v, w)`. -/
def encodeProjHash2 (d : F.Desc) (s₁ t₁ s₂ t₂ r : ℕ) (v w : List Bool) : List Bool :=
  F.add (d, F.encodeProjHash d s₁ t₁ v w, F.smul (d, r, F.encodeProjHash d s₂ t₂ v w))

@[simp]
theorem encodeProjHash2_encode (d : F.Desc) (s₁ t₁ s₂ t₂ r : ℕ) (v w : F.Carrier d) :
    F.encodeProjHash2 d s₁ t₁ s₂ t₂ r (F.encode d v) (F.encode d w) =
      F.encode d (projHash2 F d (s₁ : ZMod (F.order d)) (t₁ : ZMod (F.order d))
        (s₂ : ZMod (F.order d)) (t₂ : ZMod (F.order d)) (r : ZMod (F.order d)) v w) := by
  simp only [encodeProjHash2, encodeProjHash_encode, F.smul_encode, F.add_encode,
    projHash2_eq_projHash_add]

/-- Encode a `CramerShoupPublicKey (F.Carrier d)` together with `d : F.Desc` as the public key word
presented to a 1CCA adversary. -/
def encodeCramerShoupPublicKeyValues (d : F.Desc)
    (pk : CramerShoupPublicKey (F.Carrier d)) : List Bool :=
  encProd F.encDesc encCramerShoupPublicKeyWords (d, pk.map (F.encode d))

/-- Word-level Cramer–Shoup public key generation from `d : F.Desc`, an encoded
`u = encode (α • g)`, and natural-number secret key `sk : CramerShoupSK ℕ`. -/
def encodeCramerShoupPublicKey (d : F.Desc) (u : List Bool)
    (sk : CramerShoupSK ℕ) : List Bool :=
  encProd F.encDesc encCramerShoupPublicKeyWords
    (d, ⟨u, F.encodeProjHashAux d sk.s sk.t u,
      F.encodeProjHashAux d sk.s₁ sk.t₁ u,
      F.encodeProjHashAux d sk.s₂ sk.t₂ u⟩)

@[simp]
theorem encodeCramerShoupPublicKey_encode (d : F.Desc) (α : ZMod (F.order d))
    (sk : CramerShoupSK ℕ) :
    F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d)) sk =
      F.encodeCramerShoupPublicKeyValues d
        (F.cramerShoupPublicKey d α
          (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) := by
  simp only [encodeCramerShoupPublicKey, encodeCramerShoupPublicKeyValues,
    CramerShoupPublicKey.map, encodeProjHashAux_encode, cramerShoupPublicKey, projHash2Aux]

/-- Encode a `CramerShoupCiphertext (F.Carrier d)` as a canonically framed bit string. -/
def encodeCramerShoupCiphertext (d : F.Desc)
    (ct : CramerShoupCiphertext (F.Carrier d)) : List Bool :=
  encCramerShoupCiphertextWords (ct.map (F.encode d))

/-- Word-level Cramer–Shoup encryption from the word public key `pk`, encoded message `m`, encoded
associated data `ad`, and randomness `b : ℕ`. -/
def encodeCramerShoupEncrypt (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (pk : CramerShoupPublicKey (List Bool)) (m ad : List Bool) (b : ℕ) : List Bool :=
  let v := F.smul (d, b, F.encode d (F.generator d)); let w := F.smul (d, b, pk.u)
  let e := F.add (d, F.smul (d, b, pk.h), m)
  let r := ofBits (H (d, encBits4 (v, w, e, ad)))
  encCramerShoupCiphertextWords
    ⟨v, w, e, F.smul (d, b, F.add (d, pk.h₁, F.smul (d, r, pk.h₂)))⟩

@[simp]
theorem encodeCramerShoupEncrypt_encode (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (pk : CramerShoupPublicKey (F.Carrier d))
    (m : F.Carrier d) (ad : List Bool) (b : ℕ) :
    F.encodeCramerShoupEncrypt H d (pk.map (F.encode d)) (F.encode d m) ad b =
      F.encodeCramerShoupCiphertext d
        (F.cramerShoupEncrypt H d pk m ad (b : ZMod (F.order d))) := by
  simp only [encodeCramerShoupEncrypt, encodeCramerShoupCiphertext, CramerShoupPublicKey.map,
    CramerShoupCiphertext.map, cramerShoupEncrypt, encodeCramerShoupTuple, cramerShoupHashMod,
    F.smul_encode, F.add_encode]

/-- Word-level Game 1 challenge encryption from `(v, w)` (encoded group elements), secret key
`sk`, encoded message `m`, and encoded associated data `ad` ([BonehShoup2023], Section 12.5.3,
Game 1, printed p. 490, and Exercise 12.27, printed pp. 521–522). -/
def encodeCramerShoupChallenge (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (v w m ad : List Bool) : List Bool :=
  let e := F.add (d, F.encodeProjHash d sk.s sk.t v w, m)
  let r := ofBits (H (d, encBits4 (v, w, e, ad)))
  encCramerShoupCiphertextWords
    ⟨v, w, e, F.encodeProjHash2 d sk.s₁ sk.t₁ sk.s₂ sk.t₂ r v w⟩

@[simp]
theorem encodeCramerShoupChallenge_encode (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (v w m : F.Carrier d) (ad : List Bool) :
    F.encodeCramerShoupChallenge H d sk (F.encode d v) (F.encode d w) (F.encode d m) ad =
      let e := projHash F d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d)) v w + m
      let ρ := F.cramerShoupHashMod H d (F.encodeCramerShoupTuple d v w e ad)
      let z' := projHash2 F d
        (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
        (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d)) ρ v w
      F.encodeCramerShoupCiphertext d ⟨v, w, e, z'⟩ := by
  simp only [encodeCramerShoupChallenge, encodeProjHash_encode, F.add_encode,
    encodeProjHash2_encode, encodeCramerShoupTuple, cramerShoupHashMod,
    encodeCramerShoupCiphertext, CramerShoupCiphertext.map]

/-- Word-level Cramer-Shoup decryption (after [BonehShoup2023], Section 12.5.3, Remark 12.3, and
Exercise 12.27, printed pp. 489, 493, 522, with non-identity ciphertext rejection): given
`(d, sk, ct, ad)`, unpack `parts := decodeCramerShoupCiphertextWords ct`, check canonical framing
`encCramerShoupCiphertextWords parts == ct`, check group membership
`isElem (d, parts.v) && isElem (d, parts.w) && isElem (d, parts.e)`, reject identity ciphertext
components `(parts.v != F.encode d 0) && (parts.w != F.encode d 0)`, and check
`encodeProjHash2 d s₁ t₁ s₂ t₂ r parts.v parts.w == parts.z'` where
`r = ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad)))`; if all pass, return
`some (encode (e - f_{s,t}(v, w)))`, else `none`. As in `cramerShoupDecrypt`, rejecting
`parts.v == F.encode d 0` or `parts.w == F.encode d 0` is a library-hardening deviation beyond
Exercise 12.27 (and Remark 12.3, which specifies group-membership verification on `v` and `w`),
whose textbook decryption outputs $e / (v^\sigma w^\tau)$ without rejecting identity
components. -/
def decodeCramerShoup (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (ct ad : List Bool) : Option (List Bool) :=
  let parts := decodeCramerShoupCiphertextWords ct
  let zero := F.encode d 0
  let r := ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad)))
  if (encCramerShoupCiphertextWords parts == ct) &&
      isElem (d, parts.v) && isElem (d, parts.w) && isElem (d, parts.e) &&
      (parts.v != zero) && (parts.w != zero) &&
      (F.encodeProjHash2 d sk.s₁ sk.t₁ sk.s₂ sk.t₂ r parts.v parts.w == parts.z') then
    some (F.add (d, parts.e,
      F.encodeGroupNeg d (F.encodeProjHash d sk.s sk.t parts.v parts.w)))
  else
    none

/-- **Word-level Cramer-Shoup decryption matches algebraic `cramerShoupDecrypt` on encoded
ciphertexts**. -/
theorem decodeCramerShoup_encode
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (sk : CramerShoupSK ℕ)
    (ct : CramerShoupCiphertext (F.Carrier d)) (ad : List Bool) :
    F.decodeCramerShoup H isElem d sk (F.encodeCramerShoupCiphertext d ct) ad =
      (F.cramerShoupDecrypt H d (sk.map Nat.cast) ct ad).map (F.encode d) := by
  have hE (x : F.Carrier d) : isElem (d, F.encode d x) = true := (hmem d _).mpr ⟨x, rfl⟩
  simp only [decodeCramerShoup, encodeCramerShoupCiphertext, CramerShoupCiphertext.map,
    CramerShoupSK.map, decodeCramerShoupCiphertextWords_encCramerShoupCiphertextWords,
    beq_self_eq_true, hE, Bool.true_and, encodeProjHash2_encode, encodeProjHash_encode,
    encodeGroupNeg_encode, F.add_encode, cramerShoupDecrypt, encodeCramerShoupTuple,
    cramerShoupHashMod, sub_eq_add_neg, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    (F.encode_injective d).eq_iff, (F.encode_injective d).ne_iff, and_assoc]
  split_ifs <;> rfl

/-- Decryption rejects every ciphertext whose hashed tuple `extractCramerShoupTuple ct ad` is not a
well-formed hash input: a ciphertext that decrypts has group-element components `v`, `w`, `e`. -/
theorem decodeCramerShoup_eq_none_of_isCramerShoupHashInput_eq_false (hasAD : Bool)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (ct ad : List Bool) (had : hasAD = true ∨ ad = [])
    (h : F.isCramerShoupHashInput hasAD isElem d (extractCramerShoupTuple ct ad) = false) :
    F.decodeCramerShoup H isElem d sk ct ad = none := by
  simp only [isCramerShoupHashInput, extractCramerShoupTuple, decodeBits4_encBits4,
    beq_self_eq_true, Bool.true_and,
    show (hasAD || ad == []) = true by rcases had with rfl | rfl <;> simp, Bool.and_true] at h
  simp only [decodeCramerShoup]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    have htri : (isElem (d, (decodeCramerShoupCiphertextWords ct).v) &&
        isElem (d, (decodeCramerShoupCiphertextWords ct).w) &&
        isElem (d, (decodeCramerShoupCiphertextWords ct).e)) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨⟨hc.1.1.1.1.1.2, hc.1.1.1.1.2⟩, hc.1.1.1.2⟩
    exact Bool.noConfusion (htri.symm.trans h)
  · rfl

/-- **Word-level Cramer-Shoup decryption of an honest encryption recovers
`some (F.encode d m)`** whenever both base exponent `α` and randomness `β` are nonzero. -/
@[simp]
theorem decodeCramerShoup_cramerShoupEncrypt
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (α β : ZMod (F.order d)) (hα : α ≠ 0) (hβ : β ≠ 0)
    (sk : CramerShoupSK ℕ) (m : F.Carrier d) (ad : List Bool) :
    F.decodeCramerShoup H isElem d sk
      (F.encodeCramerShoupCiphertext d
        (F.cramerShoupEncrypt H d
          (F.cramerShoupPublicKey d α
            (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
            (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
            (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d)))
          m ad β)) ad = some (F.encode d m) := by
  rw [F.decodeCramerShoup_encode H isElem hmem]
  simp only [CramerShoupSK.map,
    F.cramerShoupDecrypt_cramerShoupEncrypt H d α _ _ _ _ _ _ β hα hβ m ad, Option.map_some]

/-! ### Polynomial-time certificates for word-level operations -/

/-- Word-level Cramer–Shoup public key generation is computable in polynomial time. -/
theorem computableInPolyTime_encodeCramerShoupPublicKey :
    ComputableInPolyTime
      (fun ⟨d, u, sk⟩ => F.encodeCramerShoupPublicKey d u sk)
      (encProd F.encDesc (encProd encBits encCramerShoupSK)) encBits := by
  polytime [encodeCramerShoupPublicKey, encodeProjHashAux, encodeProjHash]

/-- Word-level Cramer–Shoup secret-key challenge encryption `encodeCramerShoupChallenge` is
computable in polynomial time whenever `H` is. -/
theorem computableInPolyTime_encodeCramerShoupChallenge
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun ⟨d, sk, v, w, m, ad⟩ => F.encodeCramerShoupChallenge H d sk v w m ad)
      (encProd F.encDesc (encProd encCramerShoupSK
        (encProd encBits (encProd encBits (encProd encBits encBits)))))
      encBits := by
  polytime [encodeCramerShoupChallenge, encodeProjHash2, encodeProjHash, encBits4]

/-- Word-level Cramer–Shoup encryption is computable in polynomial time whenever `H` is. -/
theorem computableInPolyTime_encodeCramerShoupEncrypt
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun ⟨d, pk, m, ad, b⟩ => F.encodeCramerShoupEncrypt H d pk m ad b)
      (encProd F.encDesc
        (encProd encCramerShoupPublicKeyWords (encProd encBits (encProd encBits encNat))))
      encBits := by
  polytime [encodeCramerShoupEncrypt]

/-- **Word-level Cramer–Shoup decryption is computable in polynomial time** whenever `H` and
`isElem` are computable in polynomial time. -/
theorem computableInPolyTime_decodeCramerShoup
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun ⟨d, sk, ct, ad⟩ => F.decodeCramerShoup H isElem d sk ct ad)
      (encProd F.encDesc (encProd encCramerShoupSK (encProd encBits encBits)))
      (encSilentOption encBits) := by
  have := computableInPolyTime_decodeCramerShoupCiphertextWords
  unfold decodeCramerShoup
  exact ComputableInPolyTime.ite
    (by polytime [encodeProjHash2, encodeProjHash, encBits4])
    (by polytime [encodeProjHash, encodeGroupNeg]) (.const none)

/-! ### Collision detection and decryption oracle replies -/

/-- Test whether a Phase 2 ciphertext query `(ct_q, ad_q)` yields a `cramerShoupHashMod H d`
collision with the challenge `(ct, ad)` on their `(v, w, e, ad)` tuples. -/
def isCramerShoupCollision
    (H : F.Desc × List Bool → List Bool)
    (d : F.Desc) (ct_q ad_q ct ad : List Bool) : Bool :=
  let x := extractCramerShoupTuple ct_q ad_q
  let y := extractCramerShoupTuple ct ad
  (x != y) && ((ofBits (H (d, x)) % F.order d) == (ofBits (H (d, y)) % F.order d))

/-- `isCramerShoupCollision` coincides with `isCollisionFor (F.cramerShoupHashMod H)` on the
extracted `(v, w, e, ad)` tuples. -/
theorem isCramerShoupCollision_eq_isCollisionFor
    (H : F.Desc × List Bool → List Bool)
    (n : ℕ) (d : F.Desc) (ct_q ad_q ct ad : List Bool) :
    F.isCramerShoupCollision H d ct_q ad_q ct ad =
      isCollisionFor (F.cramerShoupHashMod H) (fun _ _ _ => true) n d
        (extractCramerShoupTuple ct_q ad_q) (extractCramerShoupTuple ct ad) := by
  rw [Bool.eq_iff_iff]
  simp only [isCramerShoupCollision, isCollisionFor, cramerShoupHashMod,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    ZMod.natCast_eq_natCast_iff']


/-- Stateless Phase 1 decryption reply for Cramer–Shoup (`hasAD = true` for `cca2ADPhase1Oracle`,
`hasAD = false` for `cca2Phase1Oracle`). -/
def cramerShoupPhase1Reply
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (sk : CramerShoupSK ℕ) (req : List Bool) : List Bool :=
  let q := splitCramerShoupQuery hasAD req
  encSilentOption encBits (F.decodeCramerShoup H isElem d sk q.1 q.2)

/-- Stateless Phase 2 decryption reply that rejects the challenge `(ct, ad)` and any query
`(ct_q, ad_q)` colliding with `(ct, ad)` under `cramerShoupHashMod H d`. -/
def cramerShoupCollisionPhase2Reply
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (sk : CramerShoupSK ℕ) (ct ad req : List Bool) : List Bool :=
  let q := splitCramerShoupQuery hasAD req
  if ((q.1 == ct) && (q.2 == ad)) || F.isCramerShoupCollision H d q.1 q.2 ct ad then
    []
  else
    encSilentOption encBits (F.decodeCramerShoup H isElem d sk q.1 q.2)

/-! ### Canonical secret-key conversion and hybrid Games 3–5 -/

/-- Convert six `ZMod (F.order d)` exponents `(σ, τ, σ₁, τ₁, σ₂, τ₂)` into their canonical natural
number representatives `⟨σ.val, τ.val, σ₁.val, τ₁.val, σ₂.val, τ₂.val⟩`. -/
def skNatOfZMod (d : F.Desc) (σ τ σ₁ τ₁ σ₂ τ₂ : ZMod (F.order d)) : CramerShoupSK ℕ :=
  ⟨σ.val, τ.val, σ₁.val, τ₁.val, σ₂.val, τ₂.val⟩

/-- **Game 3** (corresponding to Game 4 of [BonehShoup2023], Section 12.5.3, printed p. 492,
adapted to $\mathcal{E}_{\mathrm{MCS}}$ with associated data): Phase 1 uses `cramerShoupPhase1Reply`
and Phase 2 rejects both `(ct, ad)` and any ciphertext query `(ct_q, ad_q)` whose `(v, w, e, ad)`
tuple collides with `(ct, ad)` under `cramerShoupHashMod H d`
(`cramerShoupCollisionPhase2Reply`). -/
noncomputable def cramerShoupGame3
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n; let U := PMF.uniformOfFintype (ZMod (F.order d))
  let α ← U; let β ← U; let γ ← U; let σ ← U; let τ ← U; let σ₁ ← U; let τ₁ ← U; let σ₂ ← U
  let τ₂ ← U
  let sk := F.skNatOfZMod d σ τ σ₁ τ₁ σ₂ τ₂
  let u := F.encode d (α • F.generator d); let v := F.encode d (β • F.generator d)
  let w := F.encode d (γ • F.generator d)
  let pk := F.encodeCramerShoupPublicKey d u sk
  runStatelessOracle (F.cramerShoupPhase1Reply hasAD H isElem d sk)
    (adversary.choose n pk) fun choice =>
    let m₀ := encodeMsg (d, choice.msg₀); let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let m := if bit then m₁ else m₀
      let ct := F.encodeCramerShoupChallenge H d sk v w m ad
      runStatelessOracle (F.cramerShoupCollisionPhase2Reply hasAD H isElem d sk ct ad)
        (adversary.guess n choice.state ct) PMF.pure
    else
      PMF.pure false

/-! ### Projective-hash rejection (Games 3.5, 4, and 5) and concrete 1CCA bound -/

/-- Decryption helper for `cramerShoupGame4` (Game 5 of [BonehShoup2023], Section 12.5.3, printed
p. 492): on the fiber `σ = δ - α * τ`, `σ₁ = δ₁ - α * τ₁`, `σ₂ = δ₂ - α * τ₂`, reject any
ciphertext whose `(v', w')` pair does not satisfy `w' == F.smul (d, α.val, v')`, and otherwise
decrypt using `(δ, 0, δ₁, 0, δ₂, 0)` (which agrees with `(σ, τ, σ₁, τ₁, σ₂, τ₂)` on all
Diffie–Hellman queries by `projHash_fiber_eq` and `projHash2_fiber_dh`). -/
def decodeCramerShoupDH
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (α δ δ₁ δ₂ : ZMod (F.order d)) (ct ad : List Bool) : Option (List Bool) :=
  let parts := decodeCramerShoupCiphertextWords ct
  if parts.w == F.smul (d, α.val, parts.v) then
    F.decodeCramerShoup H isElem d (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0) ct ad
  else
    none

/-- Stateless Phase 1 decryption reply for Game 3.5 and Game 4, rejecting non-DH queries. -/
def cramerShoupDHPhase1Reply
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (α δ δ₁ δ₂ : ZMod (F.order d)) (req : List Bool) : List Bool :=
  let q := splitCramerShoupQuery hasAD req
  encSilentOption encBits (F.decodeCramerShoupDH H isElem d α δ δ₁ δ₂ q.1 q.2)

/-- Stateless Phase 2 decryption reply for Game 4, rejecting `(ct, ad)`, `H'`-collisions with
`(ct, ad)`, and non-DH queries. -/
def cramerShoupDHPhase2Reply
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (α δ δ₁ δ₂ : ZMod (F.order d)) (ct ad req : List Bool) : List Bool :=
  let q := splitCramerShoupQuery hasAD req
  if ((q.1 == ct) && (q.2 == ad)) || F.isCramerShoupCollision H d q.1 q.2 ct ad then
    []
  else
    encSilentOption encBits (F.decodeCramerShoupDH H isElem d α δ δ₁ δ₂ q.1 q.2)

/-- Bad-event predicate for `cramerShoupGame3` $\to$ `cramerShoupGame4` (Games 4 $\to$ 5 of
[BonehShoup2023], Section 12.5.3, equations (12.26)-(12.27), printed pp. 492-493):
`ct_q = encCramerShoupCiphertextWords ⟨v', w', e', z'⟩` is a syntactically well-formed non-DH
ciphertext with non-identity `v', w'` (`w' != F.smul (d, α.val, v')`) whose tag `z'` matches
`encodeProjHash2` on `(v', w', e', ad_q)`. -/
def isCramerShoupBadDH
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : F.Desc) (α : ZMod (F.order d))
    (sk : CramerShoupSK ℕ) (ct_q ad_q : List Bool) : Bool :=
  let parts := decodeCramerShoupCiphertextWords ct_q
  let zero := F.encode d 0
  let r := ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad_q)))
  (encCramerShoupCiphertextWords parts == ct_q) &&
    isElem (d, parts.v) && isElem (d, parts.w) && isElem (d, parts.e) &&
    (parts.v != zero) && (parts.w != zero) &&
    (parts.w != F.smul (d, α.val, parts.v)) &&
    (F.encodeProjHash2 d sk.s₁ sk.t₁ sk.s₂ sk.t₂ r parts.v parts.w == parts.z')

private theorem encodeCramerShoupPublicKey_fiber_eq (d : F.Desc)
    (α δ τ δ₁ τ₁ δ₂ τ₂ : ZMod (F.order d)) :
    F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d))
      (F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂) =
    F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d))
      (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0) := by
  simp only [encodeCramerShoupPublicKey_encode, cramerShoupPublicKey, skNatOfZMod,
    ZMod.natCast_zmod_val, projHash2Aux, projHashAux_generator_smul, sub_add_cancel,
    mul_zero, add_zero]

private theorem encodeCramerShoupChallenge_fiber_eq
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (α β γ δ τ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) (m ad : List Bool) :
    let v := F.encode d (β • F.generator d); let w := F.encode d (γ • F.generator d)
    let e := F.add (d, F.encodeProjHash d (δ - α * τ).val τ.val v w, m)
    let ρ := F.cramerShoupHashMod H d (encBits4 (v, w, e, ad))
    F.encodeCramerShoupChallenge H d
      (F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
        (δ₂ - α * τ₂) τ₂) v w m ad =
      encBits4 (v, w, e, F.encode d ((β * (δ₁ + ρ * δ₂) + (γ - α * β) * ξ) • F.generator d)) := by
  simp only [encodeCramerShoupChallenge, skNatOfZMod, encodeProjHash2_encode,
    ZMod.natCast_zmod_val, cramerShoupHashMod, projHash2_fiber_challenge_eq]
  rfl

private theorem decodeCramerShoup_fiber_eq_decodeCramerShoupDH_of_not_bad
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (α δ τ δ₁ τ₁ δ₂ τ₂ : ZMod (F.order d)) (ct_q ad_q : List Bool)
    (hbad : F.isCramerShoupBadDH H isElem d α
      (F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂) ct_q ad_q = false) :
    F.decodeCramerShoup H isElem d
      (F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂) ct_q ad_q =
    F.decodeCramerShoupDH H isElem d α δ δ₁ δ₂ ct_q ad_q := by
  unfold decodeCramerShoupDH
  let parts := decodeCramerShoupCiphertextWords ct_q
  rcases Bool.eq_false_or_eq_true (parts.w == F.smul (d, α.val, parts.v)) with hdh | hdh
  · simp only [parts, hdh, ↓reduceIte, decodeCramerShoup]
    by_cases hv : isElem (d, parts.v) = true
    · obtain ⟨vElem, hvElem⟩ := (hmem d _).mp hv
      obtain ⟨β', rfl⟩ := F.smul_generator_surjective d vElem
      have hwElem : parts.w = F.encode d ((α * β') • F.generator d) := by
        rw [beq_iff_eq.mp hdh, ← hvElem, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
      simp only [parts, skNatOfZMod, ← hvElem, hwElem, encodeProjHash_encode,
        encodeProjHash2_encode, ZMod.natCast_zmod_val, ZMod.val_zero, Nat.cast_zero,
        projHash_fiber_eq, projHash2_fiber_dh, sub_self, zero_mul, add_zero]
      simp [projHash, smul_smul, mul_comm]
    · simp [parts, hv]
  · simp only [isCramerShoupBadDH, parts, bne, hdh, Bool.not_false, Bool.and_true] at hbad
    simp only [parts, hdh, Bool.false_eq_true, ↓reduceIte, decodeCramerShoup, bne, hbad]

private theorem tsum_and_isCramerShoupBadDH_le
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (α : ZMod (F.order d))
    (sk : ZMod (F.order d) → CramerShoupSK ℕ)
    (cond : Bool) (ct_q ad_q : List Bool)
    (hequiv : ∀ β' γ' : ZMod (F.order d), γ' ≠ α * β' →
      ∃ e : ZMod (F.order d) ≃ ZMod (F.order d), ∀ τ,
        let parts := decodeCramerShoupCiphertextWords ct_q
        projHash2 F d
          ((sk τ).s₁ : ZMod (F.order d)) ((sk τ).t₁ : ZMod (F.order d))
          ((sk τ).s₂ : ZMod (F.order d)) ((sk τ).t₂ : ZMod (F.order d))
          (ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad_q))) : ZMod (F.order d))
          (β' • F.generator d) (γ' • F.generator d) = e τ • F.generator d) :
    (∑' τ : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) τ *
      if (cond && F.isCramerShoupBadDH H isElem d α (sk τ) ct_q ad_q)
      then (1 : ℝ≥0∞) else 0) ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  let parts := decodeCramerShoupCiphertextWords ct_q
  rcases Bool.eq_false_or_eq_true
      ((encCramerShoupCiphertextWords parts == ct_q) && isElem (d, parts.v) &&
        isElem (d, parts.w) && isElem (d, parts.e) &&
        (parts.v != F.encode d 0) && (parts.w != F.encode d 0) &&
        (parts.w != F.smul (d, α.val, parts.v))) with
      hpre | hpre
  · have hpre' := hpre
    simp only [Bool.and_eq_true, hmem, Set.mem_range, bne_iff_ne] at hpre'
    obtain ⟨⟨⟨⟨⟨⟨-, vElem, hvElem⟩, wElem, hwElem⟩, -⟩, -⟩, -⟩, hne⟩ := hpre'
    obtain ⟨β', rfl⟩ := F.smul_generator_surjective d vElem
    obtain ⟨γ', rfl⟩ := F.smul_generator_surjective d wElem
    obtain ⟨e_equiv, he_equiv⟩ := hequiv β' γ' fun h => hne (by
      rw [← hvElem, ← hwElem, h, F.smul_encode, ZMod.natCast_zmod_val, smul_smul])
    have hbad (τ) : F.isCramerShoupBadDH H isElem d α (sk τ) ct_q ad_q =
        (F.encode d (e_equiv τ • F.generator d) == parts.z') := by
      dsimp only [isCramerShoupBadDH]
      rw [show _ = true from hpre, Bool.true_and]
      generalize hr : ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad_q))) = r
      rw [← hvElem, ← hwElem, encodeProjHash2_encode, ← hr, he_equiv τ]
    refine (tsum_le_tsum fun τ => mul_le_mul_of_nonneg_left
      (c := if F.encode d (e_equiv τ • F.generator d) == parts.z' then (1 : ℝ≥0∞) else 0)
      (by rw [hbad]; split_ifs <;> simp_all) zero_le).trans ?_
    by_cases hz : parts.z' ∈ Set.range (F.encode d)
    · obtain ⟨tElem, ht⟩ := hz
      obtain ⟨ζ, rfl⟩ := F.smul_generator_surjective d tElem
      have heq (τ) : (F.encode d (e_equiv τ • F.generator d) == parts.z') =
          decide (τ = e_equiv.symm ζ) := by
        rw [← ht, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, (F.encode_injective d).eq_iff,
          (F.smul_generator_bijective d).1.eq_iff, ← e_equiv.eq_symm_apply]
      simp [heq, mul_ite, PMF.uniformOfFintype_apply, ZMod.card]
    · simp [fun τ => beq_eq_false_iff_ne.mpr fun h => hz ⟨e_equiv τ • F.generator d, h⟩]
  · dsimp only [parts] at hpre
    simp only [isCramerShoupBadDH, hpre, Bool.false_and, Bool.and_false]
    simp

private theorem tsum_isCramerShoupBadDH_phase2_le
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (α β γ δ τ δ₁ δ₂ ξ : ZMod (F.order d)) (e ad ct_q ad_q : List Bool) :
    let v := F.encode d (β • F.generator d); let w := F.encode d (γ • F.generator d)
    let ρ := F.cramerShoupHashMod H d (encBits4 (v, w, e, ad))
    let ct := encBits4 (v, w, e,
      F.encode d ((β * (δ₁ + ρ * δ₂) + (γ - α * β) * ξ) • F.generator d))
    (∑' τ₂ : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) τ₂ *
      if (!(((ct_q == ct) && (ad_q == ad)) || F.isCramerShoupCollision H d ct_q ad_q ct ad) &&
        F.isCramerShoupBadDH H isElem d α
          (F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
            (δ₂ - α * τ₂) τ₂) ct_q ad_q)
      then (1 : ℝ≥0∞) else 0) ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  intro v w ρ ct
  let parts := decodeCramerShoupCiphertextWords ct_q
  let ρ' : ZMod (F.order d) := ofBits (H (d, encBits4 (parts.v, parts.w, parts.e, ad_q)))
  by_cases hρ : ρ' = ρ
  · refine (tsum_congr fun τ₂ => congrArg (_ * ·) (ite_eq_right fun h => False.elim ?_)).trans_le
      (by simp)
    simp only [isCramerShoupCollision, isCramerShoupBadDH, extractCramerShoupTuple, ct,
      decodeCramerShoupCiphertextWords_encBits4, skNatOfZMod, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      beq_iff_eq] at h
    obtain ⟨⟨hne_pair, hcoll⟩, ⟨⟨⟨⟨⟨⟨⟨hframe, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, htag⟩⟩ := h
    obtain ⟨hv_eq, hw_eq, he_eq, had_eq⟩ : parts.v = v ∧ parts.w = w ∧ parts.e = e ∧ ad_q = ad := by
      simpa only [Prod.mk.injEq] using encBits4.injective
        (hcoll.elim id fun hmod => absurd ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hρ) hmod)
    rw [hv_eq, hw_eq, he_eq, had_eq, encodeProjHash2_encode] at htag
    simp only [ZMod.natCast_zmod_val,
      show (ofBits (H (d, encBits4 (v, w, e, ad))) : ZMod (F.order d)) = ρ from rfl,
      projHash2_fiber_challenge_eq] at htag
    exact hne_pair.elim (fun hne => hne (by
      rw [← show encBits4 (parts.v, parts.w, parts.e, parts.z') = ct_q from hframe,
        hv_eq, hw_eq, he_eq, ← htag]))
      (· had_eq)
  · exact F.tsum_and_isCramerShoupBadDH_le H isElem hmem d α
      (fun τ₂ => F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
        (δ₂ - α * τ₂) τ₂)
      _ ct_q ad_q fun β' γ' hγ' => ⟨projHash2QueryFiberEquiv F d hγ' hρ δ₁ δ₂ ξ, fun τ₂ => by
        simp only [skNatOfZMod, ZMod.natCast_zmod_val, projHash2_fiber_query_eq,
          projHash2QueryFiberEquiv_apply, ρ', parts]⟩

theorem div_order_le_div_of_le {d : F.Desc} {Q m : ℕ} (hm0 : 0 < m) (hm : m ≤ F.order d) :
    (Q : ℝ≥0) / (F.order d : ℝ≥0) ≤ (Q : ℝ≥0) / (m : ℝ≥0) := by
  exact div_le_div_of_nonneg_left zero_le (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hm)

/-- Phase 1 query bound on honest public keys at security parameter `n`. -/
def HonestPhase1QueryBound {Msg AD : Type} (setup : ℕ → PMF F.Desc)
    (adversary : ADCCA2AdversaryOf Msg AD) (n Q₁ : ℕ) : Prop :=
  ∀ d ∈ (setup n).support, ∀ α δ δ₁ δ₂ : ZMod (F.order d),
    (adversary.choose n
      (F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d))
        (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0))).IsQueryBounded Q₁

/-- Phase 2 query bound on honest Phase 1 states and challenge ciphertexts at parameter `n`. -/
def HonestPhase2QueryBound (hasAD : Bool) {Msg AD : Type}
    (encodeAD : F.Desc × AD → List Bool) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (n Q₂ : ℕ) : Prop :=
  ∀ d ∈ (setup n).support, ∀ α β γ δ τ δ₁ δ₂ ξ : ZMod (F.order d),
    ∀ choiceOut ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (s : Unit) =>
          pure (F.cramerShoupDHPhase1Reply hasAD H isElem d α δ δ₁ δ₂ req.2, s)))
      (adversary.choose n
        (F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d))
          (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0)))).run ())).support,
    ∀ mElem : F.Carrier d,
      let v := F.encode d (β • F.generator d); let w := F.encode d (γ • F.generator d)
      let e := F.encode d (projHash F d (δ - α * τ) τ (β • F.generator d) (γ • F.generator d) +
        mElem)
      let ad := encodeAD (d, choiceOut.1.ad)
      let ρ := F.cramerShoupHashMod H d (encBits4 (v, w, e, ad))
      let ct := encBits4 (v, w, e,
        F.encode d ((β * (δ₁ + ρ * δ₂) + (γ - α * β) * ξ) • F.generator d))
      (adversary.guess n choiceOut.1.state ct).IsQueryBounded Q₂

/-- **Game 3.5** (intermediate hybrid between `cramerShoupGame3` and `cramerShoupGame4`, which
correspond to Games 4 and 5 of [BonehShoup2023], Section 12.5.3, printed pp. 491–492): under the
fiber change of variables `σ = δ - α * τ`, `σ₁ = δ₁ - α * τ₁`, `σ₂ = δ₂ - α * τ₂`, replace
Phase 1's decryption oracle `cramerShoupPhase1Reply` with `cramerShoupDHPhase1Reply` (rejecting
non-DH queries in Phase 1). -/
noncomputable def cramerShoupGame3Half
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n; let U := PMF.uniformOfFintype (ZMod (F.order d))
  let α ← U; let β ← U; let γ ← U; let δ ← U; let τ ← U; let δ₁ ← U; let τ₁ ← U; let δ₂ ← U
  let τ₂ ← U
  let sk := F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂
  let u := F.encode d (α • F.generator d); let v := F.encode d (β • F.generator d)
  let w := F.encode d (γ • F.generator d)
  let pk := F.encodeCramerShoupPublicKey d u (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0)
  runStatelessOracle (F.cramerShoupDHPhase1Reply hasAD H isElem d α δ δ₁ δ₂)
    (adversary.choose n pk) fun choice =>
    let m₀ := encodeMsg (d, choice.msg₀); let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let m := if bit then m₁ else m₀
      let ct := F.encodeCramerShoupChallenge H d sk v w m ad
      runStatelessOracle (F.cramerShoupCollisionPhase2Reply hasAD H isElem d sk ct ad)
        (adversary.guess n choice.state ct) PMF.pure
    else
      PMF.pure false

/-- **Game 3 $\to$ Game 3.5 bound**: replacing `cramerShoupPhase1Reply` with
`cramerShoupDHPhase1Reply` changes the game advantage by at most `Q₁ / m` whenever Phase 1 makes at
most `Q₁` queries on every honest public key. -/
theorem advantage_cramerShoupGame3_game3Half_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n Q₁ m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ₁ : F.HonestPhase1QueryBound setup adversary n Q₁) :
    Game.advantage
      (F.cramerShoupGame3 hasAD encodeMsg encodeAD setup H isElem adversary bit n)
      (F.cramerShoupGame3Half hasAD encodeMsg encodeAD setup H isElem adversary bit n) ≤
      (Q₁ : ℝ≥0) / (m : ℝ≥0) := by
  dsimp only [cramerShoupGame3, cramerShoupGame3Half, PMF.monad_bind_eq_bind]
  peel_binds d α β γ
  rw [← PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ => α * τ)]
  peel_binds δ τ
  rw [← PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ => α * τ)]
  peel_binds δ₁
  conv_lhs => enter [1, 2, τ₁]; rw [← PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ => α * τ)]
  simp only [F.encodeCramerShoupPublicKey_fiber_eq]
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  rw [advantage_bind_comm U U]
  peel_binds δ₂
  rw [advantage_bind_comm U U]
  peel_binds τ₂
  let sk (τ₁) := F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂
  exact (advantage_runStatelessOracle_bind_le U _ _
    (fun τ₁ req => F.isCramerShoupBadDH H isElem d α (sk τ₁)
      (splitCramerShoupQuery hasAD req).1 (splitCramerShoupQuery hasAD req).2)
    _ (hQ₁ d d_mem α δ δ₁ δ₂)
    (fun τ₁ req hbad => by
      simp only [cramerShoupPhase1Reply, cramerShoupDHPhase1Reply,
        F.decodeCramerShoup_fiber_eq_decodeCramerShoupDH_of_not_bad H isElem hmem d α δ τ δ₁ τ₁
          δ₂ τ₂ _ _ hbad])
    (fun req => by
      simpa only [Bool.true_and] using F.tsum_and_isCramerShoupBadDH_le H isElem hmem d α sk true
        (splitCramerShoupQuery hasAD req).1 (splitCramerShoupQuery hasAD req).2 fun β' γ' hγ' =>
          let parts := decodeCramerShoupCiphertextWords (splitCramerShoupQuery hasAD req).1
          let ρ' : ZMod (F.order d) := ofBits (H (d, encBits4 (parts.v, parts.w, parts.e,
            (splitCramerShoupQuery hasAD req).2)))
          ⟨(Equiv.addRight (ρ' * τ₂)).trans (projHashFiberEquiv F d hγ' (δ₁ + ρ' * δ₂)),
            fun τ₁ => by
              simp only [sk, skNatOfZMod, ZMod.natCast_zmod_val, projHash2_fiber_eq,
                Equiv.trans_apply, Equiv.coe_addRight, projHashFiberEquiv_apply, ρ',
                parts]⟩)).trans
      (F.div_order_le_div_of_le hm0 (hm d d_mem))

/-- **Game 4** (corresponding to Game 5 of [BonehShoup2023], Section 12.5.3, printed p. 492,
adapted to $\mathcal{E}_{\mathrm{MCS}}$ with associated data): both Phase 1 and Phase 2 decryption
oracles reject any non-DH ciphertext query (`w' != F.smul (d, α.val, v')`) via
`decodeCramerShoupDH`. -/
noncomputable def cramerShoupGame4
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n; let U := PMF.uniformOfFintype (ZMod (F.order d))
  let α ← U; let β ← U; let γ ← U; let δ ← U; let τ ← U; let δ₁ ← U; let τ₁ ← U; let δ₂ ← U
  let τ₂ ← U
  let sk := F.skNatOfZMod d (δ - α * τ) τ (δ₁ - α * τ₁) τ₁ (δ₂ - α * τ₂) τ₂
  let u := F.encode d (α • F.generator d); let v := F.encode d (β • F.generator d)
  let w := F.encode d (γ • F.generator d)
  let pk := F.encodeCramerShoupPublicKey d u (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0)
  runStatelessOracle (F.cramerShoupDHPhase1Reply hasAD H isElem d α δ δ₁ δ₂)
    (adversary.choose n pk) fun choice =>
    let m₀ := encodeMsg (d, choice.msg₀); let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let m := if bit then m₁ else m₀
      let ct := F.encodeCramerShoupChallenge H d sk v w m ad
      runStatelessOracle (F.cramerShoupDHPhase2Reply hasAD H isElem d α δ δ₁ δ₂ ct ad)
        (adversary.guess n choice.state ct) PMF.pure
    else
      PMF.pure false

private theorem exists_encode_selected_msg {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : F.Desc} {m₀ m₁ : List Bool} (bit : Bool)
    (hvalid : (isElem (d, m₀) && isElem (d, m₁)) = true) :
    ∃ mElem : F.Carrier d, F.encode d mElem = if bit then m₁ else m₀ := by
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨h0, h1⟩
  exact (hmem d _).mp (by cases bit <;> assumption)

/-- **Game 3.5 $\to$ Game 4 bound**: replacing `cramerShoupCollisionPhase2Reply` with
`cramerShoupDHPhase2Reply` changes the game advantage by at most `Q₂ / m` whenever Phase 2 makes at
most `Q₂` queries on every honest Phase 1 state and challenge ciphertext. -/
theorem advantage_cramerShoupGame3Half_game4_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n Q₂ m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ₂ : F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n Q₂) :
    Game.advantage
      (F.cramerShoupGame3Half hasAD encodeMsg encodeAD setup H isElem adversary bit n)
      (F.cramerShoupGame4 hasAD encodeMsg encodeAD setup H isElem adversary bit n) ≤
      (Q₂ : ℝ≥0) / (m : ℝ≥0) := by
  dsimp only [cramerShoupGame3Half, cramerShoupGame4, PMF.monad_bind_eq_bind]
  peel_binds d α β γ δ τ δ₁
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  rw [advantage_bind_comm U U]
  peel_binds δ₂
  pmf_hoist [bind_runStatelessOracle_comm] (runStatelessOracle _ _)
  peel_binds choiceOut
  by_cases hvalid : (isElem (d, encodeMsg (d, choiceOut.1.msg₀)) &&
      isElem (d, encodeMsg (d, choiceOut.1.msg₁))) = true
  · simp only [hvalid, ↓reduceIte]
    obtain ⟨mElem, hmElem⟩ := F.exists_encode_selected_msg hmem bit hvalid
    let v := F.encode d (β • F.generator d); let w := F.encode d (γ • F.generator d)
    let m_msg := if bit then encodeMsg (d, choiceOut.1.msg₁) else encodeMsg (d, choiceOut.1.msg₀)
    let ad := encodeAD (d, choiceOut.1.ad)
    let e := F.add (d, F.encodeProjHash d (δ - α * τ).val τ.val v w, m_msg)
    let ρ := F.cramerShoupHashMod H d (encBits4 (v, w, e, ad))
    conv_lhs => args <;> rw [← PMF.uniformOfFintype_bind_bind_sub_right U (fun τ₂ => ρ * τ₂)]
    peel_binds ξ
    let ct₀ := encBits4 (v, w, e,
      F.encode d ((β * (δ₁ + ρ * δ₂) + (γ - α * β) * ξ) • F.generator d))
    have hct (τ₂) : F.encodeCramerShoupChallenge H d (F.skNatOfZMod d (δ - α * τ) τ
        (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂) (δ₂ - α * τ₂) τ₂) v w m_msg ad = ct₀ :=
      F.encodeCramerShoupChallenge_fiber_eq H d α β γ δ τ δ₁ δ₂ ξ τ₂ m_msg ad
    dsimp only [v, w, m_msg, ad] at hct
    simp_rw [hct]
    exact (advantage_runStatelessOracle_bind_le U _ _
      (fun τ₂ req => let q := splitCramerShoupQuery hasAD req
        !(((q.1 == ct₀) && (q.2 == ad)) || F.isCramerShoupCollision H d q.1 q.2 ct₀ ad) &&
          F.isCramerShoupBadDH H isElem d α (F.skNatOfZMod d (δ - α * τ) τ
            (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂) (δ₂ - α * τ₂) τ₂) q.1 q.2) _
      (by simpa only [ct₀, e, v, w, ad, ρ, m_msg, ← hmElem, encodeProjHash_encode, F.add_encode,
        ZMod.natCast_zmod_val] using hQ₂ d d_mem α β γ δ τ δ₁ δ₂ ξ choiceOut choiceOut_mem mElem)
      (fun τ₂ req hbad => by
        simp only [cramerShoupCollisionPhase2Reply, cramerShoupDHPhase2Reply]
        split_ifs with hrej
        · rfl
        · dsimp only [ct₀, v, w, e, ad, ρ, m_msg] at hbad hrej
          rw [Bool.eq_false_iff.mpr hrej, Bool.not_false, Bool.true_and] at hbad
          exact congrArg (encSilentOption encBits)
            (F.decodeCramerShoup_fiber_eq_decodeCramerShoupDH_of_not_bad H isElem hmem d α δ τ δ₁
              (ξ - ρ * τ₂) δ₂ τ₂ _ _ hbad))
      (fun req => F.tsum_isCramerShoupBadDH_phase2_le H isElem hmem d α β γ δ τ δ₁ δ₂ ξ e ad
        (splitCramerShoupQuery hasAD req).1 (splitCramerShoupQuery hasAD req).2)).trans
      (F.div_order_le_div_of_le hm0 (hm d d_mem))
  · simp [hvalid]

/-- **Game 3 $\to$ Game 4 bound** (Games 4 $\to$ 5 of [BonehShoup2023], Section 12.5.3,
equations (12.26)–(12.27), printed pp. 492–493, using Lemma 12.8, printed p. 488): if `isElem`
accepts exactly the encodings of group elements, every supported group has order at least `m > 0`,
and Phase 1 and Phase 2 make at most `Q₁` and `Q₂` queries on honest inputs
(`HonestPhase1QueryBound`, `HonestPhase2QueryBound`), then replacing both Phase 1 and Phase 2
decryption oracles with their DH-restricted counterparts changes the game advantage by at most
`(Q₁ + Q₂) / m`. -/
theorem advantage_cramerShoupGame3_game4_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n Q₁ Q₂ m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ₁ : F.HonestPhase1QueryBound setup adversary n Q₁)
    (hQ₂ : F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n Q₂) :
    Game.advantage
      (F.cramerShoupGame3 hasAD encodeMsg encodeAD setup H isElem adversary bit n)
      (F.cramerShoupGame4 hasAD encodeMsg encodeAD setup H isElem adversary bit n) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0) / (m : ℝ≥0) := by
  game_trans [F.cramerShoupGame3Half hasAD encodeMsg encodeAD setup H isElem adversary bit n]
    using [
      F.advantage_cramerShoupGame3_game3Half_le hasAD encodeMsg encodeAD setup H isElem hmem
        adversary bit n Q₁ m hm0 hm hQ₁,
      F.advantage_cramerShoupGame3Half_game4_le hasAD encodeMsg encodeAD setup H isElem hmem
        adversary bit n Q₂ m hm0 hm hQ₂]
  exact le_of_eq (by push_cast; ring)

/-- **Game 5** (corresponding to Game 6 of [BonehShoup2023], Section 12.5.3, printed p. 493, adapted
to $\mathcal{E}_{\mathrm{MCS}}$ with associated data): replace the masked challenge component
`e = projHash F d (δ - α * τ) τ v w + m` by a uniform independent group element `ζ • g`, making the
entire experiment independent of the challenge bit `bit`. -/
noncomputable def cramerShoupGame5
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (_bit : Bool) (n : ℕ) : Game := do
  let d ← setup n; let U := PMF.uniformOfFintype (ZMod (F.order d))
  let α ← U; let β ← U; let γ ← U; let δ ← U; let ζ ← U; let δ₁ ← U; let τ₁ ← U; let δ₂ ← U
  let τ₂ ← U
  let u := F.encode d (α • F.generator d); let v := F.encode d (β • F.generator d)
  let w := F.encode d (γ • F.generator d)
  let pk := F.encodeCramerShoupPublicKey d u (F.skNatOfZMod d δ 0 δ₁ 0 δ₂ 0)
  runStatelessOracle (F.cramerShoupDHPhase1Reply hasAD H isElem d α δ δ₁ δ₂)
    (adversary.choose n pk) fun choice =>
    let m₀ := encodeMsg (d, choice.msg₀); let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let e := F.encode d (ζ • F.generator d)
      let r := ofBits (H (d, encBits4 (v, w, e, ad)))
      let z' := F.encodeProjHash2 d (δ₁ - α * τ₁).val τ₁.val (δ₂ - α * τ₂).val τ₂.val r v w
      let ct := encBits4 (v, w, e, z')
      runStatelessOracle (F.cramerShoupDHPhase2Reply hasAD H isElem d α δ δ₁ δ₂ ct ad)
        (adversary.guess n choice.state ct) PMF.pure
    else
      PMF.pure false

/-- In `cramerShoupGame5`, the challenge bit is unused, so the `false` and `true` experiments are
identical. -/
theorem cramerShoupGame5_false_eq_true
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (n : ℕ) :
    F.cramerShoupGame5 hasAD encodeMsg encodeAD setup H isElem adversary false n =
      F.cramerShoupGame5 hasAD encodeMsg encodeAD setup H isElem adversary true n :=
  rfl

/-- **Game 4 $\to$ Game 5 bound** (Games 5 $\to$ 6 of [BonehShoup2023], Section 12.5.3, with the
non-DH-triple step of its Game 3 folded in; equations (12.23) and (12.28), printed pp. 492–493,
using Lemma 12.6, printed p. 486): suppose `isElem` accepts exactly the encodings of group elements
and every supported group has order at least `m > 0`. Whenever `γ ≠ α * β`,
`projHash F d (δ - α * τ) τ (β • g) (γ • g) + m` is uniformly distributed over `F.Carrier d` by
`uniform_projHash_fiber_add` (Lemma 12.6), so `cramerShoupGame4` and `cramerShoupGame5` differ
only on the event `γ = α * β` of probability `1 / F.order d ≤ 1 / m`. -/
theorem advantage_cramerShoupGame4_game5_le
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) (n m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage
      (F.cramerShoupGame4 hasAD encodeMsg encodeAD setup H isElem adversary bit n)
      (F.cramerShoupGame5 hasAD encodeMsg encodeAD setup H isElem adversary bit n) ≤
      1 / (m : ℝ≥0) := by
  dsimp only [cramerShoupGame4, cramerShoupGame5, PMF.monad_bind_eq_bind]
  peel_binds d α β
  refine (advantage_uniform_bind_of_eq_of_ne (α * β) _ _ fun γ hγ => ?_).trans
    (by simpa only [Nat.cast_one] using F.div_order_le_div_of_le (Q := 1) hm0 (hm d d_mem))
  iterate 4 pmf_hoist (occ := 6) (PMF.uniformOfFintype _)
  iterate 4 pmf_hoist (occ := 12) (PMF.uniformOfFintype _)
  pmf_swap with δ₁ τ₁ δ₂ τ₂ δ
  pmf_hoist [bind_runStatelessOracle_comm] (runStatelessOracle _ _)
  refine congrArg _ (funext fun choice => ?_)
  by_cases hvalid : (isElem (d, encodeMsg (d, choice.msg₀)) &&
      isElem (d, encodeMsg (d, choice.msg₁))) = true
  · simp only [hvalid, ↓reduceIte]
    obtain ⟨mElem, hmElem⟩ := F.exists_encode_selected_msg hmem bit hvalid
    have hce (a b c e) : encCramerShoupCiphertextWords ⟨a, b, c, e⟩ = encBits4 (a, b, c, e) := rfl
    simp only [encodeCramerShoupChallenge, skNatOfZMod, ← hmElem, encodeProjHash_encode,
      F.add_encode, ZMod.natCast_zmod_val, hce]
    exact uniform_projHash_fiber_add F d hγ δ mElem fun e_elem =>
      let v := F.encode d (β • F.generator d); let w := F.encode d (γ • F.generator d)
      let e := F.encode d e_elem; let ad := encodeAD (d, choice.ad)
      let ct := encBits4 (v, w, e, F.encodeProjHash2 d (δ₁ - α * τ₁).val τ₁.val
        (δ₂ - α * τ₂).val τ₂.val (ofBits (H (d, encBits4 (v, w, e, ad)))) v w)
      runStatelessOracle (F.cramerShoupDHPhase2Reply hasAD H isElem d α δ δ₁ δ₂ ct ad)
        (adversary.guess n choice.state ct) PMF.pure
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]

end Cslib.Crypto.PrimeOrderGroupFamily
