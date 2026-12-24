/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.UniformRelabel

/-!
# Verifiable `2HashDH` UC VOPRF: Protocol, Chaum–Pedersen DLEQ, and Local Random Oracle

This module defines the two-party verifiable `2HashDH` oblivious pseudorandom function protocol
`voprfReal = voprfHybrid^voprfRO` (adapting IRTF RFC 9497, Sections 3.1 and 3.3.2, mode `0x01`;
[JareckiKiayiasKrawczyk2014], locator not verified) over a `DecodablePrimeOrderGroupFamily` `F` in
`cslib-frontier`'s call-bounded, pull-based, static-corruption, programmable-RO UC port model
(`CslibFrontier.Crypto.Protocols.UC.Execution`, `Cslib.Crypto.Protocols.UC.fro`).

The protocol evaluates $F'_k(x) = H_2(x, k \cdot H_1(d, x))$ under a committed public key
$\mathrm{pk} = k \cdot g$ and attaches a Fiat–Shamir Chaum–Pedersen DLEQ proof $\pi = (c, s)$
proving $\log_g(\mathrm{pk}) = \log_a(b)$ for each blinded evaluation $(a, b)$
([ChaumPedersen1992], [FiatShamir1986], [BonehShoup2023], Sections 19.5.2 and 20.3.3).

```text
┌──────────────────────────────────────────────────────────────────────────────┐
│  Protocol voprfReal = voprfHybrid^voprfRO  (Server P₀, Client P₁; group F)   │
├──────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   d ← gen κ; pubKey := none                                     │
│                if 0 ∉ C: sk ← (ZMod q)ˣ  else: sk := 0                       │
│  Key publish:  publishPK (0 ∉ C)    ──▶ pubKey := some (sk • g)    (once)    │
│                registerPK pk (0∈C)  ──▶ pubKey := some pk (once, isElem∧≠0)  │
│  RO voprfRO:   H₁(d', x) ← (ZMod q')ˣ • g_{d'}  (always ≠ 0)                 │
│                H₂(x, u)  ← {0, ..., 2^(outBits κ) - 1}                       │
│                H_chal(d', pk, a, b, t₁, t₂) ← ZMod q'                        │
│                                                                              │
│  Client P₁ (eval x)        Network (VOPRFNetQ)         Server P₀ (allow)     │
│    h ← H₁(d, x)                                        allowed += 1          │
│    r ← (ZMod q)ˣ                                                             │
│    a := r • h  ──readBlinded──▶ a ──deliverToServer──▶ if used<allowed       │
│                                                         ∧ authOk             │
│                                                         ∧ isElem(d,a) ∧ a≠0: │
│                                                        b := sk • a           │
│                                                        r' ← ZMod q           │
│                                                        c ← H_chal(pk,a,b,    │
│                                                              r'•g, r'•a)     │
│                                                        s := r' - c * sk      │
│    if authOk   ◀─deliverToClient─ (b,(c,s)) ◀─readResp─ used += 1            │
│     ∧ isElem(d,b) ∧ b≠0 ∧ c<q ∧ s<q                                          │
│     ∧ H_chal(pk,a,b,s•g+c•pk,s•a+c•b) = c:                                   │
│      u := r⁻¹ • b                                                            │
│      ready := H₂(x, u)                                 Server serverEval x:  │
│    (poll ──▶ ready)                                      H₂(x, sk • H₁(d,x)) │
│                                                                              │
│  authOk: deliverToServer: 1 ∈ C ∨ (serverResp = none ∧ blinded = some a)     │
│          deliverToClient: 0 ∈ C ∨ serverResp = some (b, (c, s))              │
└──────────────────────────────────────────────────────────────────────────────┘
```

## Model-specific mechanics, implicit setup/channels, and RFC 9497 deviations

* **Implicit authenticated, single-in-flight, no-replay channels (not `fauth`):** When the sender
  is honest, `allowVDeliverToServer` (`1 ∉ C`: requires `serverResp.isNone` and
  `blinded == some a`) and `allowVDeliverToClient` (`0 ∉ C`: requires `serverResp == some resp`)
  bake an implicit authenticated, single-in-flight, no-replay point-to-point channel directly into
  `VOPRFProtoState`, rather than composing with an explicit `fauth` hybrid functionality. Under
  `C = ∅`, tampered or replayed wire deliveries are silent no-ops (`pure (.ack, s)` before
  querying `H_chal`). When the sender is corrupted (`1 ∈ C` for `deliverToServer`, `0 ∈ C` for
  `deliverToClient`), `authOk = true` and the adversary may inject arbitrary valid non-identity
  group words (and canonical proof scalars on `deliverToClient`).
* **Implicit trusted group setup (not `fcrs`), write-once `pubKey` (not `freg`), and `serverEval`
  timing:** `voprfHybrid` draws the group description `d ← gen κ` inside `init` (implicit trusted
  setup, not an explicit `fcrs` hybrid). For all corruption sets `C`, `pubKey` starts at `none`
  and is stored in shared state via write-once `publishPK` (`0 ∉ C`, publishing `some (sk • g)`)
  or `registerPK pk` (`0 ∈ C`, committing a valid non-identity word `pk`), giving both parties and
  the adversary a single non-equivocating key view without an explicit `freg` hybrid. This mirrors
  `fvoprf`'s write-once `registerKey` so the honest-server simulator `voprfSim` can sample its own
  `sk` and register `pk = sk • g` in strict PPT without inverting discrete logarithms. Honest
  server `serverEval` does not check `pubKey.isSome` and is permitted prior to `publishPK`
  (server `0` already holds `sk` from `init`).
* **Fixed `Fin 2` single-client/single-pending-slot scope and pull-only wire buffers:** Like
  `fvoprf`, this protocol models two fixed parties (`0 : Fin 2` server, `1 : Fin 2` client) in a
  single session with at most one pending honest-client request (`clientPending`) and one outgoing
  honest-server response (`serverResp`); concurrent honest and corrupted clients sharing a server
  are outside this model. Honest-client blinded messages wait in `clientPending` (`readBlinded`)
  and honest-server responses wait in `serverResp` (`readResponse`).
* **Non-identity and canonical scalar checks:** Honest server keys are drawn uniformly from the
  nonzero scalars `(ZMod q)ˣ` (matching RFC 9497 Section 3.2.1 `skS ∈ [1, q - 1]`), and `H₁`
  always outputs elements of `(ZMod q)ˣ • g` (never `0`). `registerPK`, `allowVDeliverToServer`,
  and `allowVDeliverToClient` enforce valid canonical encodings (`F.isElem`) and reject the group
  identity `F.encode d 0`; `allowVDeliverToClient` additionally enforces canonical proof scalars
  `chal < F.order d` and `resp < F.order d`.
* **Fiat–Shamir Chaum–Pedersen sign convention:** The prover sets `s = (r - c * sk) mod q` and the
  verifier reconstructs `t₁ = s • g + c • pk` and `t₂ = s • a + c • b`, using only `F.add` and
  `F.smul` on words. `dleqVerifyTranscript_accepts_chaumPedersen` links this equation directly to
  `SigmaProtocol.chaumPedersen` via the negating challenge embedding `Equiv.neg`.
* **Material deviations from RFC 9497 mode `0x01`:**
  - *Unbatched DLEQ without `ComputeComposites` or DSTs:* `dleqCommitTranscript` and
    `dleqVerifyTranscript` hash `(desc, pk, a, b, t₁, t₂)` directly via `VOPRFROQuery.hashChal`
    without RFC 9497's batched `ComputeComposites` or domain-separation tags (DSTs).
  - *`hashOut` omits `desc`/context:* `VOPRFROQuery.hashOut` hashes `(input, elem)` without `desc`,
    mode byte, ciphersuite identifier, or RFC 9497 context framing.
  - *Silent drop preserving `clientPending` instead of `VerifyError` abort:* on a failing DLEQ
    check (`H_chal ≠ resp.proof.chal`), `deliverToClient` returns `(.ack, s)` leaving
    `clientPending` intact for repeated attempts (`voprf_rejects_bad_proof`) rather than aborting
    the client session with `VerifyError`. (Under `C = {0}`, permitting retries strengthens a
    corrupted server and each attempt is counted by `voprfChalCost` in `Security.lean`.)

## Scope

This module defines the DLEQ proof and transcript structures, word-level DLEQ helpers and their
connection to `SigmaProtocol.chaumPedersen`, `voprfRO`, `voprfHybrid`, and `voprfReal`. It proves
honest-run correctness (`voprfHonestRun_runWith`, `voprfHonestRun_eval`,
`voprfHonestRun_eq_serverEval`), invalid-proof rejection (`voprf_rejects_bad_proof`),
false-statement challenge uniqueness (`dleq_false_statement_unique_chal`), and polynomial call
budgets (`voprfRO_polyBounded`, `voprfHybrid_polyBounded`, `voprfReal_polyBounded`: constant `1`
for `voprfRO`; constant overhead over `pGen` for `voprfHybrid` and `voprfReal`).

The unified simulator `voprfSim` lives in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sim`, and the unified flagged coupling and
concrete UC advantage bounds live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security` (part of `#17987`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.DLEQProof`, `Cslib.Crypto.Protocols.UC.VOPRF.DLEQTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFServerResp`: DLEQ proof, challenge transcript, and server
  response records.
* `Cslib.Crypto.Protocols.UC.VOPRF.dleqCommitTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleqVerifyTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleqRespond`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dlogCarrier`: word-level Chaum–Pedersen DLEQ and group helpers.
* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFROQuery`, `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFROValue`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfROSample`, `Cslib.Crypto.Protocols.UC.VOPRF.voprfRO`:
  domain-separated local random oracle for `H₁`, `H₂`, and `H_chal`.
* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFNetQ`, `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFNetR`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFProtoState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.allowVDeliverToServer`,
  `Cslib.Crypto.Protocols.UC.VOPRF.allowVDeliverToClient`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybridHandle`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybrid`, `Cslib.Crypto.Protocols.UC.VOPRF.voprfReal`:
  `fro`-hybrid (with implicit setup, write-once `pubKey`, and honest-sender wire authentication)
  and composed real VOPRF protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.dleqVerifyTranscript_eq_commitTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleqVerifyTranscript_accepts_chaumPedersen`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleq_false_statement_unique_chal`: algebraic completeness,
  `SigmaProtocol.chaumPedersen` equivalence, and false-statement challenge uniqueness.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestRun_runWith`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestRun_eval`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestRun_eq_serverEval`: honest-run completeness under
  `C = ∅` (both pre- and post-`publishPK`) and exact agreement with `serverEval`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprf_rejects_bad_proof`: honest client silently drops and
  leaves state unchanged (preserving `clientPending`) whenever `H_chal` disagrees with
  `resp.proof.chal`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfRO_polyBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfReal_polyBounded`: polynomial call budgets (constant `1`
  for `voprfRO`; constant overhead over `pGen` for `voprfHybrid` and `voprfReal`).

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF protocol.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof of equality of discrete logarithms.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986] (locator not verified): Fiat–Shamir transform.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 11.6.3 (pp. 454–456), 19.5.2, and 20.3.3 (Sections 19.5.2 and 20.3.3 locators not
  verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols.
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial
open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### DLEQ proof structures and algebraic helpers -/

/-- Non-interactive Chaum–Pedersen DLEQ proof `π = (c, s)` for `(g, pk, a, b)`. -/
structure DLEQProof : Type where
  /-- Fiat–Shamir challenge scalar in `{0, …, F.order d - 1}`. -/
  chal : ℕ
  /-- Chaum–Pedersen response scalar `s = (r - c * sk) mod q`. -/
  resp : ℕ
  deriving DecidableEq, Repr

/-- Transcript components hashed by `H_chal(desc, pk, a, b, t₁, t₂)`. -/
structure DLEQTranscript : Type where
  /-- Server public key word `pk`. -/
  pk : List Bool
  /-- Blinded input group element word `a`. -/
  blinded : List Bool
  /-- Evaluated group element word `b`. -/
  evaluated : List Bool
  /-- First commitment word `t₁ = r • g = s • g + c • pk`. -/
  commitG : List Bool
  /-- Second commitment word `t₂ = r • a = s • a + c • b`. -/
  commitA : List Bool
  deriving DecidableEq, Repr

/-- Server evaluation response pairing the evaluated group element `b` with its DLEQ proof `π`. -/
structure VOPRFServerResp : Type where
  /-- Evaluated blinded group element word `b = sk • a`. -/
  evalElem : List Bool
  /-- Chaum–Pedersen DLEQ proof of `log_g(pk) = log_a(b)`. -/
  proof : DLEQProof
  deriving DecidableEq, Repr

/-- Prover commitment transcript `(pk, a, b, r • g, r • a)` on group-element words. -/
@[expose] def dleqCommitTranscript (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk a b : List Bool) (r : ZMod (F.order d)) : DLEQTranscript where
  pk := pk
  blinded := a
  evaluated := b
  commitG := F.encode d (r • F.generator d)
  commitA := F.smul (d, r.val, a)

/-- Verifier reconstructed transcript `(pk, a, b, s • g + c • pk, s • a + c • b)` on words. -/
@[expose] def dleqVerifyTranscript (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk a b : List Bool) (π : DLEQProof) : DLEQTranscript where
  pk := pk
  blinded := a
  evaluated := b
  commitG := F.add (d, F.smul (d, π.resp, F.encode d (F.generator d)), F.smul (d, π.chal, pk))
  commitA := F.add (d, F.smul (d, π.resp, a), F.smul (d, π.chal, b))

/-- Chaum–Pedersen prover response scalar `(r - c * sk).val`. -/
@[expose] def dleqRespond (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r c sk : ZMod (F.order d)) : ℕ :=
  (r - c * sk).val

/-- Algebraic completeness of the word-level Chaum–Pedersen transcript equation: for `pk = sk • g`
and `b = sk • a`, reconstructing from `(c, r - c * sk)` recovers `(r • g, r • a)`. -/
theorem dleqVerifyTranscript_eq_commitTranscript (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk r c : ZMod (F.order d)) {a : List Bool} (ha : F.isElem (d, a) = true) :
    dleqVerifyTranscript F d (F.encode d (sk • F.generator d)) a (F.smul (d, sk.val, a))
        { chal := c.val, resp := dleqRespond F d r c sk } =
      dleqCommitTranscript F d (F.encode d (sk • F.generator d)) a (F.smul (d, sk.val, a)) r := by
  obtain ⟨A, -, rfl⟩ := F.exists_decode_eq_some_of_isElem ha
  have h1 : (r - c * sk) • F.generator d + c • (sk • F.generator d) = r • F.generator d := by
    rw [smul_smul, ← add_smul, sub_add_cancel]
  have h2 : (r - c * sk) • A + c • (sk • A) = r • A := by
    rw [smul_smul, ← add_smul, sub_add_cancel]
  simp only [dleqVerifyTranscript, dleqCommitTranscript, dleqRespond, F.smul_encode, F.add_encode,
    ZMod.natCast_zmod_val, h1, h2]

/-- Word-level DLEQ transcript reconstruction matches `SigmaProtocol.chaumPedersen` acceptance with
the negating challenge embedding `Equiv.neg (ZMod (F.order d))`. -/
theorem dleqVerifyTranscript_accepts_chaumPedersen (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (PK A B T₁ T₂ : F.Carrier d) (π : DLEQProof) :
    dleqVerifyTranscript F d (F.encode d PK) (F.encode d A) (F.encode d B) π =
        { pk := F.encode d PK, blinded := F.encode d A, evaluated := F.encode d B,
          commitG := F.encode d T₁, commitA := F.encode d T₂ } ↔
      (SigmaProtocol.chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
        (F.generator d)).Accepts (A, PK, B) (T₁, T₂)
        (π.chal : ZMod (F.order d)) (π.resp : ZMod (F.order d)) := by
  simp only [dleqVerifyTranscript, DLEQTranscript.mk.injEq, true_and, F.smul_encode, F.add_encode,
    (F.encode_injective d).eq_iff, SigmaProtocol.chaumPedersen_accepts_iff,
    Equiv.toEmbedding_apply, Equiv.neg_apply, neg_smul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨eq_add_neg_iff_add_eq.mpr h1, eq_add_neg_iff_add_eq.mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨eq_add_neg_iff_add_eq.mp h1, eq_add_neg_iff_add_eq.mp h2⟩

/-- **False-statement challenge uniqueness for Chaum–Pedersen DLEQ:** if `B ≠ sk • A` (so
`(A, sk • g, B)` is not a DH triple), then for any fixed commitment `(T₁, T₂)` at most one
challenge `c : ZMod (F.order d)` admits a valid response `s` satisfying `s • g + c • (sk • g) = T₁`
and `s • A + c • B = T₂`. Derived directly from `SigmaProtocol.chaumPedersen_specialSoundness`. -/
theorem dleq_false_statement_unique_chal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {sk : ZMod (F.order d)} {A B T₁ T₂ : F.Carrier d} (hfalse : B ≠ sk • A)
    {c₁ c₂ s₁ s₂ : ZMod (F.order d)}
    (h1 : s₁ • F.generator d + c₁ • (sk • F.generator d) = T₁ ∧ s₁ • A + c₁ • B = T₂)
    (h2 : s₂ • F.generator d + c₂ • (sk • F.generator d) = T₁ ∧ s₂ • A + c₂ • B = T₂) :
    c₁ = c₂ := by
  by_contra hne
  have ha1 : (SigmaProtocol.chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
      (F.generator d)).Accepts (A, sk • F.generator d, B) (T₁, T₂) c₁ s₁ := by
    simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.toEmbedding_apply, Equiv.neg_apply,
      neg_smul]
    exact ⟨eq_add_neg_iff_add_eq.mpr h1.1, eq_add_neg_iff_add_eq.mpr h1.2⟩
  have ha2 : (SigmaProtocol.chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
      (F.generator d)).Accepts (A, sk • F.generator d, B) (T₁, T₂) c₂ s₂ := by
    simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.toEmbedding_apply, Equiv.neg_apply,
      neg_smul]
    exact ⟨eq_add_neg_iff_add_eq.mpr h2.1, eq_add_neg_iff_add_eq.mpr h2.2⟩
  have ⟨hpk, hB⟩ := SigmaProtocol.chaumPedersen_specialSoundness
    (ι := (Equiv.neg (ZMod (F.order d))).toEmbedding) (g := F.generator d)
    (A, sk • F.generator d, B) (T₁, T₂) c₁ s₁ c₂ s₂ hne ha1 ha2
  have hβ : SigmaProtocol.linearExtract (Equiv.neg (ZMod (F.order d))).toEmbedding
      (A, sk • F.generator d, B) (T₁, T₂) c₁ s₁ c₂ s₂ = sk :=
    F.smul_generator_injective d hpk
  exact hfalse (hB.symm.trans (congrArg (· • A) hβ))

/-- Mathematical discrete logarithm in `F.Carrier d` with respect to `F.generator d`
(noncomputable inverse of `F.smul_generator_bijective d`, used in algebraic soundness predicates).
-/
noncomputable def dlogCarrier (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    F.Carrier d → ZMod (F.order d) :=
  (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm

@[simp] theorem dlogCarrier_smul_generator (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) : dlogCarrier F d (k • F.generator d) = k :=
  (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm_apply_apply k

@[simp] theorem dlogCarrier_smul_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) : dlogCarrier F d x • F.generator d = x :=
  (Equiv.ofBijective _ (F.smul_generator_bijective d)).apply_symm_apply x

/-- A unit scalar multiple of the generator never encodes to the group identity `0`. -/
theorem encode_unit_smul_generator_ne_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) : F.encode d (u • F.generator d) ≠ F.encode d 0 := by
  intro h
  have hz : (u : ZMod (F.order d)) • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    simpa [Units.smul_def] using F.encode_injective d h
  exact u.ne_zero (F.smul_generator_injective d hz)

/-! ### Local random oracle `voprfRO` -/

/-- Domain-separated queries to `voprfRO`: `H₁` (`hashGroup`), `H₂` (`hashOut`), and `H_chal`
(`hashChal` for Fiat–Shamir Chaum–Pedersen DLEQ challenges). -/
inductive VOPRFROQuery (F : DecodablePrimeOrderGroupFamily) : Type
  /-- Hash `input` to `u • g` for uniform `u : (ZMod (F.order desc))ˣ` (always nonzero). -/
  | hashGroup (desc : F.Desc) (input : List Bool)
  /-- Hash `(input, elem)` to a uniform `outBits κ`-bit digest. -/
  | hashOut (input : List Bool) (elem : List Bool)
  /-- Fiat–Shamir challenge hash `H_chal(desc, tr) ∈ {0, …, F.order desc - 1}`. -/
  | hashChal (desc : F.Desc) (tr : DLEQTranscript)

/-- Replies of `voprfRO`. -/
inductive VOPRFROValue : Type
  /-- Encoded nonzero element of `F.Carrier d` returned by `H₁`. -/
  | groupElem (word : List Bool)
  /-- `outBits κ`-bit digest returned by `H₂`. -/
  | digest (val : ℕ)
  /-- Scalar challenge in `{0, …, F.order d - 1}` returned by `H_chal`. -/
  | chal (val : ℕ)
  deriving DecidableEq, Repr

instance (F : DecodablePrimeOrderGroupFamily) : BEq (VOPRFROQuery F) where
  beq
    | .hashGroup d₁ x₁, .hashGroup d₂ x₂ => F.encDesc d₁ == F.encDesc d₂ && x₁ == x₂
    | .hashOut x₁ w₁, .hashOut x₂ w₂ => x₁ == x₂ && w₁ == w₂
    | .hashChal d₁ t₁, .hashChal d₂ t₂ => F.encDesc d₁ == F.encDesc d₂ && t₁ == t₂
    | _, _ => false

instance (F : DecodablePrimeOrderGroupFamily) : LawfulBEq (VOPRFROQuery F) where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> try exact Bool.noConfusion h
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
    · change (_ == _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [h.1, h.2]
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
  rfl {a} := by
    cases a
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true; simp
    · change (_ == _ && _ == _) = true; simp
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true; simp

/-- Fresh-answer sampler for `voprfRO`. -/
@[expose] noncomputable def voprfROSample (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) : VOPRFROQuery F → ProbComp VOPRFROValue
  | .hashGroup d _ => do
    let (_, w) ← sampleUnitElem F d
    return .groupElem w
  | .hashOut _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y
  | .hashChal d _ => do
    let c ← ProbComp.uniform (ZMod (F.order d))
    return .chal c.val

/-- Local random oracle $\mathcal{F}_{\mathrm{ro}}$ for `voprfReal` instantiating `UC.fro 2`. -/
noncomputable abbrev voprfRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (VOPRFROQuery F) VOPRFROValue (VOPRFROQuery F) VOPRFROValue :=
  fro 2 (voprfROSample F outBits)

/-- `voprfRO F outBits` has polynomial call budget `1`. -/
theorem voprfRO_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (voprfRO F outBits).toProtocol.PolyBounded 1 := by
  have hb : ∀ κ q, (voprfROSample F outBits κ q).IsQueryBounded 1 := by
    intro κ q; cases q with
    | hashGroup d _ => exact (sampleUnitElem_isQueryBounded F d).bind_pure
    | hashOut _ _ => exact (dyadicSample_isQueryBounded outBits κ).bind_pure
    | hashChal d _ => exact (ProbComp.isQueryBounded_uniform (ZMod (F.order d))).bind_pure
  simpa only [Polynomial.C_1] using fro_polyBounded 2 hb

/-- Extract the encoded group word from a `voprfRO` reply to `hashGroup`. -/
@[expose] def extractVGroupElem : Option VOPRFROValue → List Bool
  | some (.groupElem w) => w
  | _ => []

/-- Extract the digest from a `voprfRO` reply to `hashOut`. -/
@[expose] def extractVDigest : Option VOPRFROValue → ℕ
  | some (.digest y) => y
  | _ => 0

/-- Extract the scalar challenge from a `voprfRO` reply to `hashChal`. -/
@[expose] def extractVChal : Option VOPRFROValue → ℕ
  | some (.chal c) => c
  | _ => 0

/-! ### Verifiable `2HashDH` VOPRF hybrid and composed real protocols -/

/-- Own network queries of `voprfHybrid`. -/
inductive VOPRFNetQ : Type
  /-- Read the sampled group description `d` and committed server public key `pubKey`. -/
  | readParams
  /-- Honest server (`0 ∉ C`) publishes its committed public key `sk • g` once (write-once). -/
  | publishPK
  /-- Corrupted server (`0 ∈ C`) commits its valid non-identity public key word `pk` (write-once).
  -/
  | registerPK (pk : List Bool)
  /-- Read the honest client's pending blinded element `a`. -/
  | readBlinded
  /-- Deliver a blinded element `a` to honest server `0`. -/
  | deliverToServer (a : List Bool)
  /-- Read the honest server's outgoing response `(b, π)`. -/
  | readResponse
  /-- Deliver a server response `(b, π)` to honest client `1`. -/
  | deliverToClient (resp : VOPRFServerResp)
  deriving DecidableEq, Repr

/-- Own network replies of `voprfHybrid`. -/
inductive VOPRFNetR (Desc : Type) : Type
  /-- Public group description `d` and optional committed public key `pk`. -/
  | params (d : Desc) (pk : Option (List Bool))
  /-- Optional blinded wire element. -/
  | blinded (w : Option (List Bool))
  /-- Optional server response `(b, π)`. -/
  | response (r : Option VOPRFServerResp)
  /-- Delivery or registration acknowledgment. -/
  | ack
  deriving DecidableEq, Repr

/-- Full network queries of `voprfReal`. -/
abbrev VOPRFRealNetQ (F : DecodablePrimeOrderGroupFamily) : Type :=
  VOPRFNetQ ⊕ RoutedNetQ 2 (VOPRFROQuery F) (VOPRFROQuery F)

/-- Full network replies of `voprfReal`. -/
abbrev VOPRFRealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  VOPRFNetR F.Desc ⊕ RoutedNetR VOPRFROValue VOPRFROValue

/-- Local state of `voprfHybrid F gen`. -/
structure VOPRFProtoState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description sampled at initialization. -/
  desc : F.Desc
  /-- Server `0`'s nonzero secret key exponent in `{1, …, F.order desc - 1}` (`0` when `0 ∈ C`). -/
  key : ℕ
  /-- Committed server public key word (`none` at init; write-once via `publishPK` when `0 ∉ C` or
  `registerPK` when `0 ∈ C`). -/
  pubKey : Option (List Bool) := none
  /-- Number of evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by server `0`. -/
  used : ℕ := 0
  /-- Outgoing honest-server response `(b = key • a, π)`, if present. -/
  serverResp : Option VOPRFServerResp := none
  /-- Active honest-client session awaiting response delivery. -/
  clientPending : Option ClientSession := none
  /-- Most recent honest-client digest ready for `poll`. -/
  clientReady : Option ℕ := none

/-- Query `voprfRO` as party `i` inside `voprfHybrid`. -/
@[expose] def callVRO {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (q : VOPRFROQuery F) :
    ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue) (Option VOPRFROValue) :=
  ProbOracleComp.query (spec := partySpec 2 (VOPRFROQuery F) VOPRFROValue) (i, q)

/-- Shared server-wire admission predicate for `deliverToServer a` across `voprfHybridHandle` and
`voprfSim`: requires server `0` honest, `used < allowed`, valid `F.isElem (desc, a)`, non-identity
`a ≠ F.encode desc 0`, and (when client `1` is honest) no prior `serverResp` with `a` matching the
pending blinded word. -/
@[expose] def allowVDeliverToServer (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (used allowed : ℕ) (serverResp : Option VOPRFServerResp)
    (blinded : Option (List Bool)) (a : List Bool) : Bool :=
  let authOk : Bool := if (1 : Fin 2) ∈ C then true else serverResp.isNone && (blinded == some a)
  decide ((0 : Fin 2) ∉ C) && decide (used < allowed) && authOk &&
    F.isElem (desc, a) && (a != F.encode desc 0)

/-- Shared client-wire admission predicate for `deliverToClient resp` across `voprfHybridHandle`
and `voprfSim`: requires client `1` honest, valid non-identity
`F.isElem (desc, resp.evalElem) ∧ resp.evalElem ≠ F.encode desc 0`, canonical proof scalars
`resp.proof.chal < F.order desc` and `resp.proof.resp < F.order desc`, and (when server `0` is
honest) `resp` matching `serverResp`. -/
@[expose] def allowVDeliverToClient (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (serverResp : Option VOPRFServerResp) (resp : VOPRFServerResp) : Bool :=
  let authOk : Bool := if (0 : Fin 2) ∈ C then true else serverResp == some resp
  decide ((1 : Fin 2) ∉ C) && authOk && F.isElem (desc, resp.evalElem) &&
    (resp.evalElem != F.encode desc 0) &&
    decide (resp.proof.chal < F.order desc) && decide (resp.proof.resp < F.order desc)

/-- Explicit transition handler of `voprfHybrid F gen` on `VOPRFProtoState F`. -/
@[expose] noncomputable def voprfHybridHandle (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (q : (Fin 2 × VOPRFInput) ⊕ VOPRFNetQ) (s : VOPRFProtoState F) :
    ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue)
      (protocolSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFNetQ
        (VOPRFNetR F.Desc) q × VOPRFProtoState F) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      if (0 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (s.pubKey.map (.params s.desc), s)
        | .allow => pure (none, { s with allowed := s.allowed + 1 })
        | .serverEval inp => do
          let hOpt ← callVRO 0 (.hashGroup s.desc inp)
          let u := F.smul (s.desc, s.key, extractVGroupElem hOpt)
          let yOpt ← callVRO 0 (.hashOut inp u)
          return (some (.value (extractVDigest yOpt)), s)
        | .eval _ | .poll => pure (none, s)
    else
      if (1 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (s.pubKey.map (.params s.desc), s)
        | .eval inp => match s.clientPending with
          | none => do
            let hOpt ← callVRO 1 (.hashGroup s.desc inp)
            let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc))ˣ)
            let sc := UnitScalar.ofUnit r
            let a := blindWord F s.desc sc (extractVGroupElem hOpt)
            return (none, { s with
              clientPending := some { input := inp, blind := sc, blindedMsg := a }
              clientReady := none })
          | some _ => pure (none, s)
        | .poll => pure (s.clientReady.map .value, s)
        | .serverEval _ | .allow => pure (none, s)
  | .inr netQ => match netQ with
    | .readParams => pure (.params s.desc s.pubKey, s)
    | .publishPK =>
      if (0 : Fin 2) ∉ C ∧ s.pubKey.isNone then
        let pk := F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)
        pure (.ack, { s with pubKey := some pk })
      else pure (.ack, s)
    | .registerPK pk =>
      if (0 : Fin 2) ∈ C ∧ s.pubKey.isNone ∧ F.isElem (s.desc, pk) = true ∧
          pk ≠ F.encode s.desc 0 then
        pure (.ack, { s with pubKey := some pk })
      else pure (.ack, s)
    | .readBlinded => pure (.blinded (s.clientPending.map (·.blindedMsg)), s)
    | .readResponse => pure (.response s.serverResp, s)
    | .deliverToServer a => match s.pubKey with
      | none => pure (.ack, s)
      | some pk =>
        if allowVDeliverToServer F C s.desc s.used s.allowed s.serverResp
            (s.clientPending.map (·.blindedMsg)) a then do
          let b := F.smul (s.desc, s.key, a)
          let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc)))
          let tr := dleqCommitTranscript F s.desc pk a b r
          let cOpt ← callVRO 0 (.hashChal s.desc tr)
          let c := extractVChal cOpt
          let sResp := dleqRespond F s.desc r (c : ZMod (F.order s.desc))
            (s.key : ZMod (F.order s.desc))
          return (.ack, { s with
            serverResp := some { evalElem := b, proof := { chal := c, resp := sResp } }
            used := s.used + 1 })
        else pure (.ack, s)
    | .deliverToClient resp => match s.pubKey, s.clientPending with
      | some pk, some sess =>
        if allowVDeliverToClient F C s.desc s.serverResp resp then do
          let tr := dleqVerifyTranscript F s.desc pk sess.blindedMsg resp.evalElem resp.proof
          let cOpt ← callVRO 1 (.hashChal s.desc tr)
          if cOpt == some (.chal resp.proof.chal) then do
            let yOpt ← callVRO 1
              (.hashOut sess.input (unblindWord F s.desc sess.blind resp.evalElem))
            let resp' := if (0 : Fin 2) ∈ C then s.serverResp else none
            return (.ack, { s with
              serverResp := resp', clientPending := none
              clientReady := some (extractVDigest yOpt) })
          else pure (.ack, s)
        else pure (.ack, s)
      | _, _ => pure (.ack, s)

/-- Two-party verifiable `2HashDH` VOPRF hybrid protocol (adapting RFC 9497 mode `0x01`; see the
module docstring for material deviations) in the `fro`-hybrid model with implicit trusted group
setup `gen κ` (not `fcrs`), shared non-equivocating write-once `pubKey` (not `freg`), implicit
authenticated single-in-flight no-replay channels when the sender is honest
(`allowVDeliverToServer` / `allowVDeliverToClient`, not `fauth`), and fixed `Fin 2`
single-client/single-pending-slot scope. `pubKey` starts at `none` for all corruption sets and is
set once via `publishPK` (`0 ∉ C`) or `registerPK` (`0 ∈ C`); `serverEval` is permitted prior to
`publishPK`. -/
@[expose] noncomputable def voprfHybrid (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFNetQ (VOPRFNetR F.Desc)
      (VOPRFROQuery F) VOPRFROValue := fun κ C => {
  State := VOPRFProtoState F
  init := do
    let d ← gen κ
    if (0 : Fin 2) ∈ C then
      return { desc := d, key := 0, pubKey := none }
    else
      let k ← ProbComp.uniform (ZMod (F.order d))ˣ
      return { desc := d, key := (k : ZMod (F.order d)).val, pubKey := none }
  handle q s := voprfHybridHandle F C q s }

/-- Composed real-world verifiable `2HashDH` VOPRF protocol `voprfHybrid^voprfRO`. -/
@[expose] noncomputable def voprfReal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetQ F) (VOPRFRealNetR F) :=
  compose (voprfHybrid F gen) (voprfRO F outBits).toProtocol

/-! ### Honest-run correctness and invalid-proof rejection -/

/-- Stateless random-oracle answerer for `voprfHybridHandle` induced by deterministic functions
`H₁`, `H₂`, and `H_chal`. -/
@[expose] noncomputable def fixedVOPRFRO (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d)) :
    (q : Fin 2 × VOPRFROQuery F) → Unit → PMF (Option VOPRFROValue × Unit) :=
  fun (_, q) _ =>
    PMF.pure (some (match q with
      | .hashGroup d x => .groupElem (F.encode d (H₁ d x))
      | .hashOut x w => .digest (H₂ x w)
      | .hashChal d tr => .chal (Hchal d tr).val), ())

/-- Honest-run sequence of `voprfHybridHandle` under `C = ∅`: `publishPK`, server `allow`, client
`eval x`, `readBlinded`, `deliverToServer`, `readResponse`, `deliverToClient`, and client `poll`. -/
@[expose] noncomputable def voprfHonestRun (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (s : VOPRFProtoState F) :
    ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue)
      (Option (VOPRFOutput F.Desc (List Bool)) × VOPRFProtoState F) := do
  let (_, s₀) ← voprfHybridHandle F ∅ (.inr .publishPK) s
  let (_, s₁) ← voprfHybridHandle F ∅ (.inl (0, .allow)) s₀
  let (_, s₂) ← voprfHybridHandle F ∅ (.inl (1, .eval x)) s₁
  let (rB, s₃) ← voprfHybridHandle F ∅ (.inr .readBlinded) s₂
  match (rB : VOPRFNetR F.Desc) with
  | VOPRFNetR.blinded (some a) =>
    let (_, s₄) ← voprfHybridHandle F ∅ (.inr (.deliverToServer a)) s₃
    let (rR, s₅) ← voprfHybridHandle F ∅ (.inr .readResponse) s₄
    match (rR : VOPRFNetR F.Desc) with
    | VOPRFNetR.response (some resp) =>
      let (_, s₆) ← voprfHybridHandle F ∅ (.inr (.deliverToClient resp)) s₅
      voprfHybridHandle F ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

/-- Exact post-state honest-run correctness of `voprfHybridHandle` under `C = ∅`: against any
deterministic oracle `(H₁, H₂, H_chal)` where `H₁ s.desc x ≠ 0`, running `voprfHonestRun F x s`
from an idle honest state with `s.pubKey` either `none` or already committed to
`F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)`, nonzero key scalar
`(s.key : ZMod (F.order s.desc)) ≠ 0`, and `s.used ≤ s.allowed` passes DLEQ verification, returns
`some (.value (H₂ x (s.key • H₁ s.desc x)))` with probability `1`, and leaves the state idle with
`pubKey` published and `allowed`/`used` incremented by `1` so subsequent honest runs compose. -/
theorem voprfHonestRun_runWith (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (x : List Bool) (s : VOPRFProtoState F)
    (hpk : s.pubKey = none ∨
      s.pubKey = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0)
    (hH1 : H₁ s.desc x ≠ 0) (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.used ≤ s.allowed) :
    ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal) (voprfHonestRun F x s) () =
      let y := H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))
      PMF.pure ((some (.value y), { s with
        pubKey := some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc))
        allowed := s.allowed + 1
        used := s.used + 1
        serverResp := none
        clientPending := none
        clientReady := some y }), ()) := by
  let sk : ZMod (F.order s.desc) := (s.key : ZMod (F.order s.desc))
  have hpub : voprfHybridHandle F ∅ (.inr .publishPK) s =
      pure (.ack, { s with
        pubKey := some (F.encode s.desc
          ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)) }) := by
    cases s
    dsimp only at hpk
    rcases hpk with hpk | hpk <;> simp [voprfHybridHandle, hpk]
  rw [voprfHonestRun, hpub]
  simp only [voprfHybridHandle, callVRO, fixedVOPRFRO, extractVGroupElem,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, Finset.notMem_empty, ↓reduceIte, hp,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_bind]
  drop_uniform with r
  let a := blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x))
  have haElem : F.isElem (s.desc, a) = true := by
    simp only [a, blindWord_ofUnit_encode, F.isElem_encode]
  have haNeZero : a ≠ F.encode s.desc 0 := by
    intro heq
    have hsm : r • H₁ s.desc x = 0 := F.encode_injective s.desc (by
      simpa only [a, blindWord_ofUnit_encode] using heq)
    exact hH1 (by simpa [inv_smul_smul] using congrArg (r⁻¹ • ·) hsm)
  have hallowS : allowVDeliverToServer F ∅ s.desc s.used (s.allowed + 1) s.serverResp
      (some a) a = true := by
    simp [allowVDeliverToServer, hr, Nat.lt_succ_of_le hu, haElem, bne_iff_ne.mpr haNeZero]
  have hbElem : F.isElem (s.desc, F.smul (s.desc, s.key, a)) = true := by
    simp only [a, blindWord_ofUnit_encode, F.smul_encode, F.isElem_encode]
  have hbNeZero : F.smul (s.desc, s.key, a) ≠ F.encode s.desc 0 := by
    intro heq
    have hsm : (sk * (r : ZMod (F.order s.desc))) • H₁ s.desc x = 0 := by
      rw [mul_smul, ← Units.smul_def]
      exact F.encode_injective s.desc (by
        simpa only [a, blindWord_ofUnit_encode, F.smul_encode, sk] using heq)
    have hnz : sk * (r : ZMod (F.order s.desc)) ≠ 0 := mul_ne_zero hkey r.ne_zero
    have h0 := congrArg (fun v => (sk * (r : ZMod (F.order s.desc)))⁻¹ • v) hsm
    exact hH1 (by simpa only [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] using h0)
  have hskSmul : F.smul (s.desc, s.key, a) = F.smul (s.desc, sk.val, a) := by
    simp only [a, blindWord_ofUnit_encode, F.smul_encode, ZMod.natCast_zmod_val, sk]
  simp only [a] at hallowS
  simp only [Option.map_some, hallowS, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbComp.eval_uniform, fixedVOPRFRO, extractVChal, PMF.pure_bind, PMF.bind_bind]
  drop_uniform with rN
  let b := F.smul (s.desc, s.key, a)
  let cz := Hchal s.desc
    (dleqCommitTranscript F s.desc (F.encode s.desc (sk • F.generator s.desc)) a b rN)
  let resp : VOPRFServerResp :=
    { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F s.desc rN cz.val sk } }
  have hallowC : allowVDeliverToClient F ∅ s.desc (some resp) resp = true := by
    simp [allowVDeliverToClient, resp, b, hbElem, bne_iff_ne.mpr hbNeZero, ZMod.val_lt, dleqRespond]
  have htr : dleqVerifyTranscript F s.desc (F.encode s.desc (sk • F.generator s.desc)) a b
      resp.proof =
      dleqCommitTranscript F s.desc (F.encode s.desc (sk • F.generator s.desc)) a b rN := by
    dsimp only [resp, b]
    rw [ZMod.natCast_zmod_val, hskSmul]
    exact dleqVerifyTranscript_eq_commitTranscript F s.desc sk rN cz haElem
  dsimp only [resp, cz, b, a, sk] at hallowC htr
  simp only [hallowC, htr, beq_self_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, fixedVOPRFRO, extractVDigest,
    PMF.pure_bind, unblindWord_smul_blindWord, Option.map_some]

/-- Honest-run correctness of `voprfHybridHandle` under `C = ∅`: against any deterministic oracle
`(H₁, H₂, H_chal)` where `H₁ s.desc x ≠ 0`, running `publishPK`, `allow`, `eval x`, `readBlinded`,
`deliverToServer`, `readResponse`, `deliverToClient`, and `poll` from an idle honest state with
`s.pubKey = none` or `s.pubKey = some (F.encode s.desc ((s.key : ZMod _) • F.generator s.desc))`,
`(s.key : ZMod (F.order s.desc)) ≠ 0`, and `s.used ≤ s.allowed` passes DLEQ verification and
returns `some (.value (H₂ x (s.key • H₁ s.desc x)))` with probability `1`. -/
theorem voprfHonestRun_eval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (x : List Bool) (s : VOPRFProtoState F)
    (hpk : s.pubKey = none ∨
      s.pubKey = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0)
    (hH1 : H₁ s.desc x ≠ 0) (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal) (voprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      PMF.pure (some (.value
        (H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))))) := by
  rw [voprfHonestRun_runWith F H₁ H₂ Hchal x s hpk hkey hH1 hp hr hu]
  simp only [PMF.pure_map]

/-- Honest-run agreement with `serverEval`: under `C = ∅`, an honest verifiable oblivious evaluation
of `x` (either before or after `publishPK`) returns the exact same output distribution as direct
server evaluation `serverEval x`. -/
theorem voprfHonestRun_eq_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (x : List Bool) (s : VOPRFProtoState F)
    (hpk : s.pubKey = none ∨
      s.pubKey = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0)
    (hH1 : H₁ s.desc x ≠ 0) (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal) (voprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      (ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal)
        (voprfHybridHandle F ∅ (.inl (0, .serverEval x)) s) ()).map
        (fun ((out, _), _) => out) := by
  rw [voprfHonestRun_eval F H₁ H₂ Hchal x s hpk hkey hH1 hp hr hu]
  simp [voprfHybridHandle, callVRO, fixedVOPRFRO, extractVGroupElem, extractVDigest]

/-- **Invalid-proof rejection:** when `H_chal` returns a challenge different from `resp.proof.chal`,
`deliverToClient resp` silently drops the response and leaves `s` completely unchanged (unlike
RFC 9497's `VerifyError` abort, `clientPending` stays open for retries and `clientReady` is
unmodified). -/
theorem voprf_rejects_bad_proof (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (s : VOPRFProtoState F) (resp : VOPRFServerResp)
    (hbad : ∀ pk sess, s.pubKey = some pk → s.clientPending = some sess →
      (Hchal s.desc
        (dleqVerifyTranscript F s.desc pk sess.blindedMsg resp.evalElem resp.proof)).val ≠
        resp.proof.chal) :
    ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal)
        (voprfHybridHandle F C (.inr (.deliverToClient resp)) s) () =
      PMF.pure ((VOPRFNetR.ack, s), ()) := by
  simp only [voprfHybridHandle]
  cases hpk : s.pubKey with
  | none => simp [ProbOracleComp.runWith_pure]
  | some pk =>
    cases hp : s.clientPending with
    | none => simp [ProbOracleComp.runWith_pure]
    | some sess =>
      by_cases ha : allowVDeliverToClient F C s.desc s.serverResp resp = true
      · have hne : (Hchal s.desc
            (dleqVerifyTranscript F s.desc pk sess.blindedMsg resp.evalElem resp.proof)).val ≠
            resp.proof.chal := hbad pk sess hpk hp
        simp [ha, callVRO, fixedVOPRFRO, hne, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
      · simp [ha, ProbOracleComp.runWith_pure]

/-! ### Protocol call budgets -/

/-- `voprfHybrid F gen` has polynomial call budget `pGen + 2` when `gen` has budget `pGen`. -/
theorem voprfHybrid_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (voprfHybrid F gen).PolyBounded (pGen + Polynomial.C 2) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_C]
  refine ⟨((hgen κ).bind (m := 1) fun d => by
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact .pure _ 1
      · simp only [h0, ↓reduceIte]
        exact (ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ).bind_pure).mono (by omega),
    fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · dsimp only [voprfHybrid, StateT.run, voprfHybridHandle]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · cases x with
      | serverEval inp =>
        dsimp only [callVRO]
        exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure).mono (by omega)
      | _ => exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · cases x with
      | eval inp =>
        cases s.clientPending with
        | none =>
          dsimp only [callVRO]
          exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
            (Machine.isQueryBounded_sample
              (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc))ˣ)).bind_pure).mono
            (by omega)
        | some _ => exact OracleComp.IsCostBounded.pure _ _
      | _ => exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readParams | readBlinded | readResponse => exact OracleComp.IsCostBounded.pure _ _
    | publishPK | registerPK _ =>
      dsimp only [voprfHybrid, StateT.run, voprfHybridHandle]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverToServer a =>
      dsimp only [voprfHybrid, StateT.run, voprfHybridHandle]
      cases s.pubKey with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some pk =>
        dsimp only [callVRO]; split_ifs
        · exact ((Machine.isQueryBounded_sample
              (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc)))).bind fun _ =>
            (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure).mono (by omega)
        · exact OracleComp.IsCostBounded.pure _ _
    | deliverToClient resp =>
      dsimp only [voprfHybrid, StateT.run, voprfHybridHandle]
      cases s.pubKey with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some pk =>
        cases s.clientPending with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some sess =>
          dsimp only [callVRO]
          by_cases hc : allowVDeliverToClient F C s.desc s.serverResp resp = true
          · simp only [hc, ↓reduceIte]
            exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun cOpt =>
              by
                by_cases hch : (cOpt == some (.chal resp.proof.chal)) = true
                · simp only [hch, ↓reduceIte]
                  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
                · simp only [hch, Bool.false_eq_true, ↓reduceIte]
                  exact .pure _ 1).mono (by omega)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact OracleComp.IsCostBounded.pure _ _

/-- `voprfReal F gen outBits` has polynomial call budget whenever `gen` does. -/
theorem voprfReal_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ} (outBits : ℕ → ℕ)
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (voprfReal F gen outBits).PolyBounded ((pGen + Polynomial.C 2 + 1) * (1 + 1) + 1) :=
  compose_polyBounded (voprfHybrid_polyBounded F hgen) (voprfRO_polyBounded F outBits)

end Cslib.Crypto.Protocols.UC.VOPRF
