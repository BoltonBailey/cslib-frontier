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
public import CslibFrontier.Crypto.Protocols.UC.Functionality.POPRF
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# `3HashSDHI` UC Partially Oblivious PRF: Protocol and Local Random Oracle

This module defines the two-party partially oblivious pseudorandom function (`POPRF`, `3HashSDHI`,
RFC 9497 mode `0x02`) protocol `poprfReal = poprfHybrid^poprfRO` over a
`DecodablePrimeOrderGroupFamily` `F` in the local $\mathcal{F}_{\mathrm{ro}}$-hybrid call-bounded
pull-based static-corruption UC port model (`CslibFrontier/Crypto/Protocols/UC/Composition.lean`),
together with a bridge to `SigmaProtocol.chaumPedersen`, per-handler honest-step lemmas, honest-run
correctness, zero-tweak abort safety, invalid-DLEQ rejection, and constant-polynomial call-budget
certificates.

In additive group notation over `F.Carrier d` of prime order `q = F.order d` with generator
`g = F.generator d`, the protocol evaluates:
$$F_{\mathrm{sk}}(\mathrm{info}, x) =
  H_2(x, \mathrm{info}, (\mathrm{sk} + H_3(d, \mathrm{info}))^{-1} \bullet H_1(d, x))$$
whenever the tweaked key scalar $t = \mathrm{sk} + H_3(d, \mathrm{info}) \in \mathbb{Z}_q$ is
nonzero (aborting cleanly when $t = 0$), accompanied by a Fiat–Shamir Chaum–Pedersen DLEQ proof
`π = (c, s)` in RFC 9497's subtraction sign convention (`s = w - c * t`, verifier recomputing
`t₁ = s • g + c • tweakedPK` and `t₂ = s • b + c • a`) for `(g, tweakedPK, b, a)` with
`tweakedPK = pk + H₃(d, info) • g = t • g` and `t • b = a` (after Tyagi et al., EUROCRYPT 2022 /
ePrint 2021/864 `3HashSDHI`, locator not verified;
IRTF RFC 9497, Sections 2.2.1-2.2.2 DLEQ subtraction sign convention `s = r - c * k`, Section 3.1
`modePOPRF = 0x02`, Section 3.3.3 POPRF Protocol, and Section 7.2.2 `3HashSDHI`; Chaum-Pedersen
DLEQ [ChaumPedersen1992], locator not verified, and [BonehShoup2023], Section 19.5.2; Fiat-Shamir
[FiatShamir1986], locator not verified).

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  Protocol poprfReal = poprfHybrid^poprfRO  (Server P₀, Client P₁; group F) │
├────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   d ← gen κ; sk ← ZMod q; serverPK := none                    │
│  Key publish:  publishPK (0 ∉ C)   ──▶  serverPK := some (sk • g) (once)   │
│                registerPK pk (0∈C) ──▶  serverPK := some pk       (once)   │
│  RO poprfRO:   H₁(d', x)       ← (ZMod q')ˣ • g_{d'}  (always ≠ 0)         │
│                H₃(d', info)    ← ZMod q'                                   │
│                H₂(x, info, u)  ← {0, ..., 2^(outBits κ) - 1}               │
│                H_chal(d',Y,B,A,T₁,T₂) ← ZMod q'                            │
│                                                                            │
│  Client P₁ (eval info x)      Network (POPRFNetQ)     Server P₀ (allow)    │
│    h ← H₁(d, x)                                       allowedLog += info   │
│    r ← (ZMod q)ˣ                                                           │
│    a := r • h  ─readBlinded─▶ (info,a) ─deliverToServer─▶                  │
│                                                       m ← H₃(d, info)      │
│                                                       t := sk + m          │
│                                                       if t = 0: abort!     │
│                                                       b := t⁻¹ • a         │
│                                                       π ← DLEQ(t;g,t•g,b,a)│
│    check isElem(d,b) ◀─deliverToClient─ (b,π) ◀──     usedLog += info      │
│    m ← H₃(d, info)                                                         │
│    tweakedPK := pk + m • g ≠ 0                                             │
│    verify DLEQ(g, tweakedPK, b, a, π) via H_chal                           │
│    u := r⁻¹ • b; ready := H₂(x, info, u)                                   │
└────────────────────────────────────────────────────────────────────────────┘
```

## Model-specific mechanics (pull vs. textbook push) and library reuse

* **Pull-only wire buffers and per-`allow` ticket timing:** Honest-client requests wait in
  `clientPending` until read by `readBlinded` and delivered via `deliverToServer info a`; honest
  server responses wait in `serverResp` until read by `readResponse` and delivered via
  `deliverToClient b π`. Server `0` pre-authorizes metadata via `allow info` (`allowedLog`), and
  `deliverToServer` consumes one per-`info` ticket (`usedLog`) only when `t = sk + H₃(d, info) ≠ 0`.
* **Delayed write-once public-key publication (`publishPK` / `registerPK`):** `serverPK` starts at
  `none` for all corruption sets `C`. When `0 ∉ C`, `publishPK` publishes
  `some (F.encode d (sk • g))` once; when `0 ∈ C`, `registerPK pk` commits a valid non-identity
  group element `pk` (`F.isElem (d, pk) ∧ pk ≠ F.encode d 0`) once. Both `allowDeliverToServer`
  and `allowDeliverToClient` require `serverPK.isSome`. This mirrors `fpoprf`'s write-once
  `registerKey` so a downstream honest-server simulator can sample its own `sk` and publish
  `pk = sk • g` without inverting discrete logarithms via `Classical.choose`.
* **Chaum–Pedersen Sigma-protocol bridge:** `dleqRecompute_iff_chaumPedersen_accepts` bridges the
  word-level recomputation functions `dleqRecomputeT1`/`dleqRecomputeT2` directly to
  `SigmaProtocol.chaumPedersen` instantiated with the negating challenge embedding
  `(Equiv.neg (ZMod (F.order d))).toEmbedding` (matching RFC 9497's subtraction sign convention
  `s = w - c * t` used in `BatchedDLEQ`, `WordPPT`, and `UCVOPRF/Protocol`). `poprfHybridHandle`
  wraps the word-level recomputation inside `UC.fro` rather than importing
  `chaumPedersenProbFamily` or `Protocols.DLEQVRF` directly because `poprfHybrid` runs in the
  call-bounded UC programmable-RO hybrid model with exact uniform `ZMod q` nonces, client
  blinding/unblinding, and metadata key tweaking `pk + H₃(d, info) • g`.
* **Non-identity checks, strict challenge check, and zero-tweak abort:** `deliverToServer`
  enforces `serverPK.isSome`, `F.isElem (d, a) = true`, and `a ≠ F.encode d 0` (matching RFC
  9497's non-identity check). Both `deliverToServer` and `serverEval` abort cleanly when
  `sk + H₃(d, info) = 0`. Honest clients reject responses whenever `tweakedPK = F.encode d 0`,
  the challenge oracle returns `none` (`cOpt == some (.scalar π.challenge)`, even for
  `π.challenge = 0`), or DLEQ verification fails.
* **Call-budget scope:** `poprfRO_polyBounded`, `poprfHybrid_polyBounded`, and
  `poprfReal_polyBounded` certify oracle/coin query counts in the call-bounded UC layer, not
  Turing-machine runtime.

## Scope

This module defines `poprfRO`, `poprfHybrid`, and `poprfReal`, proves honest-run correctness,
`serverEval` agreement, zero-tweak abort safety, invalid-proof rejection, the Chaum–Pedersen
bridge, and constant-polynomial call budgets. **UC simulation, function-table lifts, corrupted-
server soundness/obliviousness, and the deferred honest-server reduction to one-more gap strong
Diffie–Hellman inversion (`OM-Gap-SDHI`) are not proved here** and remain tracked in #17987.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.DLEQProof`, `Cslib.Crypto.Protocols.UC.POPRF.tweakPKWord`,
  `Cslib.Crypto.Protocols.UC.POPRF.dleqRecomputeT1`,
  `Cslib.Crypto.Protocols.UC.POPRF.dleqRecomputeT2`: word-level tweaked-key and Chaum–Pedersen
  DLEQ proof operations.
* `Cslib.Crypto.Protocols.UC.POPRF.POPRFROQuery`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFROValue`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfROSample`, `Cslib.Crypto.Protocols.UC.POPRF.poprfRO`: local
  four-domain random oracle for `H₁`, `H₃`, `H₂`, and `H_chal`.
* `Cslib.Crypto.Protocols.UC.POPRF.POPRFClientSession`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFBlindedReq`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFServerResp`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFNetQ`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFNetR`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFProtoState`,
  `Cslib.Crypto.Protocols.UC.POPRF.allowDeliverToServer`,
  `Cslib.Crypto.Protocols.UC.POPRF.allowDeliverToClient`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybrid`, `Cslib.Crypto.Protocols.UC.POPRF.poprfReal`:
  `fro`-hybrid and composed real `3HashSDHI` protocols.
* `Cslib.Crypto.Protocols.UC.POPRF.fixedPOPRFRO`, `Cslib.Crypto.Protocols.UC.POPRF.poprfHonestRun`:
  deterministic-oracle answerer and full honest-run sequence under `C = ∅`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.dleqRecompute_iff_chaumPedersen_accepts`,
  `Cslib.Crypto.Protocols.UC.POPRF.dleqRecompute_honest`: bridge to
  `SigmaProtocol.chaumPedersen` and honest commitment recomputation.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_publishPK`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_allow`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_eval_none`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_readBlinded`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_deliverToServer_honest`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_readResponse`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_deliverToClient_honest`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_poll`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_serverEval`: per-handler honest-step lemmas.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfHonestRun_eval`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHonestRun_eq_serverEval`: honest-run correctness and exact
  agreement with `serverEval` whenever `sk + H₃(d, info) ≠ 0`.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_zeroTweak_abort_server`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_zeroTweak_abort_serverEval`: zero-tweak abort
  safety when `sk + H₃(d, info) = 0`.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_reject_invalid_proof`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybridHandle_reject_none_challenge`: invalid-DLEQ-proof
  and missing/mismatched-challenge (`cOpt ≠ some (.scalar π.challenge)`) rejection on
  `deliverToClient`.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfROSample_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfRO_polyBounded`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfReal_polyBounded`: constant-polynomial call budgets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992]
  (locator not verified): Chaum–Pedersen DLEQ proof of discrete-logarithm equality.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986] (locator not verified): Fiat–Shamir transform.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456) and Section 19.5.2 (pp. 777–778): OPRF and Chaum–Pedersen
  background.
* N. Tyagi, S. Celi, T. Ristenpart, N. Sullivan, S. Tessaro, and C. A. Wood, *A Fast and Simple
  Partially Oblivious PRF, with Applications*, EUROCRYPT 2022 / IACR ePrint 2021/864 (`3HashSDHI`,
  `OM-Gap-SDHI` mathematical background; locator not verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], IRTF RFC 9497, December
  2023, Sections 2.2.1-2.2.2 (`GenerateProof` subtraction convention `s = r - c * k` and
  `VerifyProof` commitment reconstruction), Section 3.1 (`modePOPRF = 0x02`), Section 3.3.3 (POPRF
  Protocol: `Blind`, `BlindEvaluate`, `Finalize`, and `Evaluate`), and Section 7.2.2 (POPRF
  Assumptions, `3HashSDHI`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial
open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Tweaked keys and Chaum–Pedersen DLEQ word helpers -/

/-- Compact Fiat–Shamir Chaum–Pedersen DLEQ proof `(c, s)` with canonical natural-number
representatives in `{0, ..., q - 1}` (RFC 9497 subtraction convention `s = w - c * t`). -/
structure DLEQProof : Type where
  /-- Fiat–Shamir challenge scalar `c`. -/
  challenge : ℕ
  /-- Chaum–Pedersen response scalar `s = (w - c * t) mod q`. -/
  response : ℕ
  deriving DecidableEq, Repr

/-- Word-level tweaked public key `pk + m • g`. -/
@[expose] def tweakPKWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk : List Bool) (m : ℕ) : List Bool :=
  F.add (d, pk, F.smul (d, m, F.encode d (F.generator d)))

/-- On an encoded public key `sk • g`, `tweakPKWord` computes `(sk + m) • g`. -/
@[simp] theorem tweakPKWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (m : ℕ) :
    tweakPKWord F d (F.encode d (sk • F.generator d)) m =
      F.encode d ((sk + (m : ZMod (F.order d))) • F.generator d) := by
  dsimp only [tweakPKWord]
  rw [F.smul_encode, F.add_encode, add_smul]

/-- Recompute the first Chaum–Pedersen commitment `s • g + c • tweakedPK` on encoded words
(RFC 9497 subtraction sign convention). -/
@[expose] def dleqRecomputeT1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tweakedPK : List Bool) (π : DLEQProof) : List Bool :=
  F.add (d, F.smul (d, π.response, F.encode d (F.generator d)),
    F.smul (d, π.challenge, tweakedPK))

/-- Recompute the second Chaum–Pedersen commitment `s • b + c • a` on encoded words
(RFC 9497 subtraction sign convention). -/
@[expose] def dleqRecomputeT2 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (b a : List Bool) (π : DLEQProof) : List Bool :=
  F.add (d, F.smul (d, π.response, b), F.smul (d, π.challenge, a))

/-- `dleqRecomputeT1` decodes to `s • g + c • Y` on an encoded `Y : F.Carrier d`. -/
theorem dleqRecomputeT1_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (Y : F.Carrier d) (c s : ZMod (F.order d)) :
    dleqRecomputeT1 F d (F.encode d Y) ⟨c.val, s.val⟩ =
      F.encode d (s • F.generator d + c • Y) := by
  dsimp only [dleqRecomputeT1]
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `dleqRecomputeT2` decodes to `s • B + c • A` on encoded `B, A : F.Carrier d`. -/
theorem dleqRecomputeT2_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (B A : F.Carrier d) (c s : ZMod (F.order d)) :
    dleqRecomputeT2 F d (F.encode d B) (F.encode d A) ⟨c.val, s.val⟩ =
      F.encode d (s • B + c • A) := by
  dsimp only [dleqRecomputeT2]
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Bridge between word-level DLEQ commitment recomputation (`dleqRecomputeT1`, `dleqRecomputeT2`)
in RFC 9497's subtraction sign convention and acceptance of the canonical Chaum–Pedersen Sigma
protocol `SigmaProtocol.chaumPedersen` instantiated with challenge negation
`(Equiv.neg (ZMod (F.order d))).toEmbedding`. -/
theorem dleqRecompute_iff_chaumPedersen_accepts (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (B Y A T₁ T₂ : F.Carrier d) (c s : ZMod (F.order d)) :
    (dleqRecomputeT1 F d (F.encode d Y) ⟨c.val, s.val⟩ = F.encode d T₁ ∧
      dleqRecomputeT2 F d (F.encode d B) (F.encode d A) ⟨c.val, s.val⟩ = F.encode d T₂) ↔
      (SigmaProtocol.chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
        (F.generator d)).Accepts (B, Y, A) (T₁, T₂) c s := by
  rw [dleqRecomputeT1_encode, dleqRecomputeT2_encode, SigmaProtocol.chaumPedersen_accepts_iff]
  simp only [Equiv.toEmbedding_apply, Equiv.neg_apply, neg_smul, (F.encode_injective d).eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨eq_add_neg_iff_add_eq.mpr h1, eq_add_neg_iff_add_eq.mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨eq_add_neg_iff_add_eq.mp h1, eq_add_neg_iff_add_eq.mp h2⟩

/-- Honest Chaum–Pedersen commitment recomputation in RFC 9497's subtraction sign convention:
when `t • g = Y`, `t • B = A`, and `s = w - c * t`, `dleqRecomputeT1` and `dleqRecomputeT2`
recover `w • g` and `w • B`. -/
theorem dleqRecompute_honest (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t w c : ZMod (F.order d)) (B A : F.Carrier d) (hB : t • B = A) :
    dleqRecomputeT1 F d (F.encode d (t • F.generator d)) ⟨c.val, (w - c * t).val⟩ =
      F.encode d (w • F.generator d) ∧
    dleqRecomputeT2 F d (F.encode d B) (F.encode d A) ⟨c.val, (w - c * t).val⟩ =
      F.encode d (w • B) := by
  rw [dleqRecomputeT1_encode, dleqRecomputeT2_encode]
  have h1 : (w - c * t) • F.generator d + c • (t • F.generator d) = w • F.generator d := by
    rw [smul_smul, ← add_smul, sub_add_cancel]
  have h2 : (w - c * t) • B + c • A = w • B := by
    rw [← hB, smul_smul, ← add_smul, sub_add_cancel]
  exact ⟨congrArg (F.encode d) h1, congrArg (F.encode d) h2⟩

/-! ### Local four-domain random oracle `poprfRO` -/

/-- Domain-separated queries to `poprfRO`: `H₁` (`hashGroup`), `H₃` (`hashInfo`),
`H₂` (`hashOut`), and `H_chal` (`hashChal`). -/
inductive POPRFROQuery (F : DecodablePrimeOrderGroupFamily) : Type
  /-- `H₁(d, x)`: hash `input` to a uniform non-identity group element `h₁ • g`. -/
  | hashGroup (desc : F.Desc) (input : List Bool)
  /-- `H₃(d, info)`: hash public metadata `info` to a uniform scalar in `ZMod (F.order d)`. -/
  | hashInfo (desc : F.Desc) (info : List Bool)
  /-- `H₂(x, info, u)`: finalization hash to a uniform `outBits κ`-bit digest. -/
  | hashOut (input : List Bool) (info : List Bool) (elem : List Bool)
  /-- `H_chal(d, tweakedPK, b, a, t₁, t₂)`: Fiat–Shamir DLEQ challenge scalar in
  `ZMod (F.order d)`. -/
  | hashChal (desc : F.Desc) (tweakedPK evalElem blindedElem t1 t2 : List Bool)

/-- Replies of `poprfRO`. -/
inductive POPRFROValue : Type
  /-- Encoded nonzero element of `F.Carrier d` returned by `H₁`. -/
  | groupElem (word : List Bool)
  /-- Canonical scalar representative in `{0, ..., q - 1}` returned by `H₃` or `H_chal`. -/
  | scalar (val : ℕ)
  /-- `outBits κ`-bit digest returned by `H₂`. -/
  | digest (val : ℕ)
  deriving DecidableEq, Repr

instance (F : DecodablePrimeOrderGroupFamily) : BEq (POPRFROQuery F) where
  beq
    | .hashGroup d₁ x₁, .hashGroup d₂ x₂ => F.encDesc d₁ == F.encDesc d₂ && x₁ == x₂
    | .hashInfo d₁ i₁, .hashInfo d₂ i₂ => F.encDesc d₁ == F.encDesc d₂ && i₁ == i₂
    | .hashOut x₁ i₁ w₁, .hashOut x₂ i₂ w₂ => x₁ == x₂ && i₁ == i₂ && w₁ == w₂
    | .hashChal d₁ y₁ b₁ a₁ t₁ u₁, .hashChal d₂ y₂ b₂ a₂ t₂ u₂ =>
      F.encDesc d₁ == F.encDesc d₂ && y₁ == y₂ && b₁ == b₂ && a₁ == a₂ && t₁ == t₂ && u₁ == u₂
    | _, _ => false

instance (F : DecodablePrimeOrderGroupFamily) : LawfulBEq (POPRFROQuery F) where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> try exact Bool.noConfusion h
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
    · change (_ == _ && _ == _ && _ == _) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, h.2]
    · change (F.encDesc _ == F.encDesc _ && _ == _ && _ == _ && _ == _ && _ == _ && _ == _) = true
        at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [F.encDesc.injective h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
  rfl {a} := by
    cases a
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true
      simp
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true
      simp
    · change (_ == _ && _ == _ && _ == _) = true
      simp
    · change (F.encDesc _ == F.encDesc _ && _ == _ && _ == _ && _ == _ && _ == _ && _ == _) = true
      simp

/-- Fresh-answer sampler for `poprfRO`. -/
@[expose] noncomputable def poprfROSample (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) : POPRFROQuery F → ProbComp POPRFROValue
  | .hashGroup d _ => do
    let (_, w) ← sampleUnitElem F d
    return .groupElem w
  | .hashInfo d _ => do
    let m ← ProbComp.uniform (ZMod (F.order d))
    return .scalar m.val
  | .hashOut _ _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y
  | .hashChal d _ _ _ _ _ => do
    let c ← ProbComp.uniform (ZMod (F.order d))
    return .scalar c.val

/-- Local four-domain random oracle $\mathcal{F}_{\mathrm{ro}}$ instantiating `UC.fro 2`. -/
noncomputable abbrev poprfRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (POPRFROQuery F) POPRFROValue (POPRFROQuery F) POPRFROValue :=
  fro 2 (poprfROSample F outBits)

/-- Every single `poprfROSample` query consumes at most `1` private coin draw. -/
theorem poprfROSample_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (q : POPRFROQuery F) : (poprfROSample F outBits κ q).IsQueryBounded 1 := by
  cases q with
  | hashGroup d _ => exact (sampleUnitElem_isQueryBounded F d).bind_pure
  | hashInfo d _ => exact (ProbComp.isQueryBounded_uniform (ZMod (F.order d))).bind_pure
  | hashOut _ _ _ => exact (dyadicSample_isQueryBounded outBits κ).bind_pure
  | hashChal d _ _ _ _ _ => exact (ProbComp.isQueryBounded_uniform (ZMod (F.order d))).bind_pure

/-- `poprfRO F outBits` has polynomial call budget `1`. -/
theorem poprfRO_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (poprfRO F outBits).toProtocol.PolyBounded 1 := by
  simpa only [Polynomial.C_1] using fro_polyBounded 2 (poprfROSample_isQueryBounded F outBits)

/-- Extract the encoded group word from a `poprfRO` reply to `hashGroup`. -/
@[expose] def extractPOPRFGroupElem : Option POPRFROValue → List Bool
  | some (.groupElem w) => w
  | _ => []

/-- Extract the canonical scalar representative from a `poprfRO` reply to `hashInfo`/`hashChal`. -/
@[expose] def extractPOPRFScalar : Option POPRFROValue → ℕ
  | some (.scalar m) => m
  | _ => 0

/-- Extract the digest from a `poprfRO` reply to `hashOut`. -/
@[expose] def extractPOPRFDigest : Option POPRFROValue → ℕ
  | some (.digest y) => y
  | _ => 0

/-! ### `3HashSDHI` POPRF hybrid and composed real protocols -/

/-- Active honest-client session stored in `POPRFProtoState`. -/
structure POPRFClientSession : Type where
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Private client input `x`. -/
  input : List Bool
  /-- Blinding unit `r` and its inverse `r⁻¹`. -/
  blind : UnitScalar
  /-- Blinded message `a = r • H₁(d, x)` exposed on the network. -/
  blindedMsg : List Bool
  deriving DecidableEq, Repr

/-- Public blinded request `(info, a)` exposed on the network (never leaks private input `x`). -/
structure POPRFBlindedReq : Type where
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Blinded element `a`. -/
  blindedMsg : List Bool
  deriving DecidableEq, Repr

/-- Outgoing server response `(info, b, π)` exposed on the network. -/
structure POPRFServerResp : Type where
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Evaluated element `b = (sk + H₃(d, info))⁻¹ • a`. -/
  evalElem : List Bool
  /-- Fiat–Shamir Chaum–Pedersen DLEQ proof for `(g, tweakedPK, b, a)`. -/
  proof : DLEQProof
  deriving DecidableEq, Repr

/-- Own network queries of `poprfHybrid`. -/
inductive POPRFNetQ : Type
  /-- Read the sampled group description `d`. -/
  | readParams
  /-- Read the server's committed public key `pk` (if published/registered). -/
  | readPK
  /-- Honest server (`0 ∉ C`) publishes its committed public key `sk • g` once (write-once). -/
  | publishPK
  /-- Corrupted server (`0 ∈ C`) registers its committed public key once (requiring
  `F.isElem (d, pk) ∧ pk ≠ F.encode d 0`). -/
  | registerPK (pk : List Bool)
  /-- Read the honest client's pending `(info, a)`. -/
  | readBlinded
  /-- Deliver a blinded request `(info, a)` to honest server `0`. -/
  | deliverToServer (info : List Bool) (a : List Bool)
  /-- Read the honest server's outgoing response `(info, b, π)`. -/
  | readResponse
  /-- Deliver an evaluated element and DLEQ proof `(b, π)` to honest client `1`. -/
  | deliverToClient (b : List Bool) (proof : DLEQProof)
  deriving DecidableEq, Repr

/-- Own network replies of `poprfHybrid`. -/
inductive POPRFNetR (Desc : Type) : Type
  /-- Public group description `d`. -/
  | params (d : Desc)
  /-- Optional committed server public key. -/
  | pubKey (pk : Option (List Bool))
  /-- Optional pending blinded request `(info, a)`. -/
  | blinded (req : Option POPRFBlindedReq)
  /-- Optional outgoing server response `(info, b, π)`. -/
  | resp (r : Option POPRFServerResp)
  /-- Delivery, publication, or registration acknowledgment. -/
  | ack
  deriving DecidableEq, Repr

/-- Full network queries of `poprfReal`. -/
abbrev POPRFRealNetQ (F : DecodablePrimeOrderGroupFamily) : Type :=
  POPRFNetQ ⊕ RoutedNetQ 2 (POPRFROQuery F) (POPRFROQuery F)

/-- Full network replies of `poprfReal`. -/
abbrev POPRFRealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  POPRFNetR F.Desc ⊕ RoutedNetR POPRFROValue POPRFROValue

/-- Local state of `poprfHybrid F gen`. -/
structure POPRFProtoState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description sampled at initialization. -/
  desc : F.Desc
  /-- Server `0`'s secret key exponent in `{0, ..., F.order desc - 1}`. -/
  key : ℕ
  /-- Committed server public key (`none` at init; write-once via `publishPK` if `0 ∉ C` or
  `registerPK` if `0 ∈ C`). -/
  serverPK : Option (List Bool) := none
  /-- Log of server-authorized metadata strings. -/
  allowedLog : List (List Bool) := []
  /-- Log of blinded requests answered by honest server `0`. -/
  usedLog : List (List Bool) := []
  /-- Outgoing honest-server response `(info, b, π)`, if present. -/
  serverResp : Option POPRFServerResp := none
  /-- Active honest-client session awaiting response delivery. -/
  clientPending : Option POPRFClientSession := none
  /-- Most recent honest-client digest ready for `poll`. -/
  clientReady : Option ℕ := none

/-- Query `poprfRO` as party `i` inside `poprfHybrid`. -/
@[expose] def callPOPRFRO {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (q : POPRFROQuery F) :
    ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue) (Option POPRFROValue) :=
  ProbOracleComp.query (spec := partySpec 2 (POPRFROQuery F) POPRFROValue) (i, q)

/-- Shared server-wire admission predicate for `deliverToServer info a`: requires server `0`
honest, committed `serverPK`, `usedLog.count info < allowedLog.count info`, valid non-identity
group element `a` (`F.isElem (desc, a) ∧ a ≠ F.encode desc 0`), and (when client `1` is honest) no
prior `serverResp` with `(info, a)` matching `blinded`. -/
@[expose] def allowDeliverToServer (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (serverPK : Option (List Bool)) (usedLog allowedLog : List (List Bool))
    (serverResp : Option POPRFServerResp) (blinded : Option POPRFBlindedReq)
    (info a : List Bool) : Bool :=
  let authOk : Bool :=
    if (1 : Fin 2) ∈ C then true
    else serverResp.isNone && (blinded == some { info := info, blindedMsg := a })
  decide ((0 : Fin 2) ∉ C) && serverPK.isSome &&
    decide (usedLog.count info < allowedLog.count info) &&
    authOk && F.isElem (desc, a) && (a != F.encode desc 0)

/-- Shared client-wire admission predicate for `deliverToClient b π`: requires client `1` honest,
committed `serverPK`, valid non-identity `F.isElem (desc, b) ∧ b ≠ F.encode desc 0` (matching
RFC 9497 `DeserializeElement`), in-range proof scalars `π.challenge < q` and `π.response < q`, and
(when server `0` is honest) `(info, b, π)` matching `serverResp`. -/
@[expose] def allowDeliverToClient (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (serverPK : Option (List Bool)) (serverResp : Option POPRFServerResp)
    (info b : List Bool) (π : DLEQProof) : Bool :=
  let authOk : Bool :=
    if (0 : Fin 2) ∈ C then true
    else serverResp == some { info := info, evalElem := b, proof := π }
  decide ((1 : Fin 2) ∉ C) && serverPK.isSome && authOk && F.isElem (desc, b) &&
    (b != F.encode desc 0) &&
    decide (π.challenge < F.order desc) && decide (π.response < F.order desc)

/-- Explicit transition handler of `poprfHybrid F gen` on `POPRFProtoState F`. -/
@[expose] noncomputable def poprfHybridHandle (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (q : (Fin 2 × POPRFInput) ⊕ POPRFNetQ) (s : POPRFProtoState F) :
    ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue)
      (protocolSpec 2 POPRFInput (POPRFOutput F.Desc) POPRFNetQ (POPRFNetR F.Desc) q ×
        POPRFProtoState F) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      if (0 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .publicKey => pure (s.serverPK.map .publicKey, s)
        | .allow info => pure (none, { s with allowedLog := info :: s.allowedLog })
        | .serverEval info inp => do
          let mOpt ← callPOPRFRO 0 (.hashInfo s.desc info)
          let t : ZMod (F.order s.desc) :=
            (s.key : ZMod (F.order s.desc)) + (extractPOPRFScalar mOpt : ZMod (F.order s.desc))
          if t == 0 then pure (none, s)
          else
            let hOpt ← callPOPRFRO 0 (.hashGroup s.desc inp)
            let u := F.smul (s.desc, (t⁻¹ : ZMod (F.order s.desc)).val,
              extractPOPRFGroupElem hOpt)
            let yOpt ← callPOPRFRO 0 (.hashOut inp info u)
            return (some (.value (extractPOPRFDigest yOpt)), s)
        | .eval _ _ | .poll => pure (none, s)
    else
      if (1 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .publicKey => pure (s.serverPK.map .publicKey, s)
        | .eval info inp => match s.clientPending with
          | none => do
            let hOpt ← callPOPRFRO 1 (.hashGroup s.desc inp)
            let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc))ˣ)
            let sc := UnitScalar.ofUnit r
            let a := blindWord F s.desc sc (extractPOPRFGroupElem hOpt)
            return (none, { s with
              clientPending := some { info := info, input := inp, blind := sc, blindedMsg := a }
              clientReady := none })
          | some _ => pure (none, s)
        | .poll => pure (s.clientReady.map .value, s)
        | .serverEval _ _ | .allow _ => pure (none, s)
  | .inr netQ => match netQ with
    | .readParams => pure (.params s.desc, s)
    | .readPK => pure (.pubKey s.serverPK, s)
    | .publishPK =>
      if decide ((0 : Fin 2) ∉ C) && s.serverPK.isNone then
        let pk := F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)
        pure (.ack, { s with serverPK := some pk })
      else pure (.ack, s)
    | .registerPK pk =>
      if decide ((0 : Fin 2) ∈ C) && s.serverPK.isNone &&
          F.isElem (s.desc, pk) && (pk != F.encode s.desc 0) then
        pure (.ack, { s with serverPK := some pk })
      else pure (.ack, s)
    | .readBlinded =>
      pure (.blinded (s.clientPending.map fun sess =>
        { info := sess.info, blindedMsg := sess.blindedMsg }), s)
    | .readResponse => pure (.resp s.serverResp, s)
    | .deliverToServer info a =>
      if allowDeliverToServer F C s.desc s.serverPK s.usedLog s.allowedLog s.serverResp
          (s.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
          info a then do
        let mOpt ← callPOPRFRO 0 (.hashInfo s.desc info)
        let t : ZMod (F.order s.desc) :=
          (s.key : ZMod (F.order s.desc)) + (extractPOPRFScalar mOpt : ZMod (F.order s.desc))
        if t == 0 then pure (.ack, s)
        else
          let b := F.smul (s.desc, (t⁻¹ : ZMod (F.order s.desc)).val, a)
          let tweakedPK := F.encode s.desc (t • F.generator s.desc)
          let w ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc)))
          let t1 := F.encode s.desc (w • F.generator s.desc)
          let t2 := F.smul (s.desc, w.val, b)
          let cOpt ← callPOPRFRO 0 (.hashChal s.desc tweakedPK b a t1 t2)
          let cMod : ZMod (F.order s.desc) := (extractPOPRFScalar cOpt : ZMod (F.order s.desc))
          let sResp : ZMod (F.order s.desc) := w - cMod * t
          let π : DLEQProof := { challenge := cMod.val, response := sResp.val }
          return (.ack, { s with
            serverResp := some { info := info, evalElem := b, proof := π }
            usedLog := info :: s.usedLog })
      else pure (.ack, s)
    | .deliverToClient b π => match s.clientPending with
      | some sess =>
        if allowDeliverToClient F C s.desc s.serverPK s.serverResp sess.info b π then
          match s.serverPK with
          | none => pure (.ack, s)
          | some pk => do
            let mOpt ← callPOPRFRO 1 (.hashInfo s.desc sess.info)
            let tweakedPK := tweakPKWord F s.desc pk (extractPOPRFScalar mOpt)
            if tweakedPK == F.encode s.desc 0 then pure (.ack, s)
            else
              let t1 := dleqRecomputeT1 F s.desc tweakedPK π
              let t2 := dleqRecomputeT2 F s.desc b sess.blindedMsg π
              let cOpt ← callPOPRFRO 1 (.hashChal s.desc tweakedPK b sess.blindedMsg t1 t2)
              if cOpt == some (.scalar π.challenge) then
                let yOpt ← callPOPRFRO 1 (.hashOut sess.input sess.info
                  (unblindWord F s.desc sess.blind b))
                let resp' := if (0 : Fin 2) ∈ C then s.serverResp else none
                return (.ack, { s with
                  serverResp := resp', clientPending := none,
                  clientReady := some (extractPOPRFDigest yOpt) })
              else pure (.ack, s)
        else pure (.ack, s)
      | none => pure (.ack, s)

/-- Two-party `3HashSDHI` POPRF hybrid protocol in the `fro`-hybrid model. `serverPK` starts at
`none` for all corruption sets and is set once via `publishPK` (`0 ∉ C`) or `registerPK`
(`0 ∈ C`). -/
@[expose] noncomputable def poprfHybrid (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 POPRFInput (POPRFOutput F.Desc) POPRFNetQ (POPRFNetR F.Desc)
      (POPRFROQuery F) POPRFROValue := fun κ C => {
  State := POPRFProtoState F
  init := do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))
    return { desc := d, key := k.val, serverPK := none }
  handle q s := poprfHybridHandle F C q s }

/-- Composed real-world `3HashSDHI` POPRF protocol `poprfHybrid^poprfRO`. -/
@[expose] noncomputable def poprfReal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F) :=
  compose (poprfHybrid F gen) (poprfRO F outBits).toProtocol

/-! ### Per-handler honest-step lemmas, honest-run correctness, and abort/rejection safety -/

/-- Stateless random-oracle answerer for `poprfHybridHandle` induced by functions
`(H₁, H₃, H₂, H_chal)`. -/
@[expose] noncomputable def fixedPOPRFRO (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d)) :
    (q : Fin 2 × POPRFROQuery F) → Unit → PMF (Option POPRFROValue × Unit) :=
  fun (_, q) _ =>
    PMF.pure (some (match q with
      | .hashGroup d x => .groupElem (F.encode d (H₁ d x • F.generator d))
      | .hashInfo d info => .scalar (H₃ d info).val
      | .hashOut x info w => .digest (H₂ x info w)
      | .hashChal d y b a t1 t2 => .scalar (Hchal d y b a t1 t2).val), ())

/-- Honest-run sequence of `poprfHybridHandle` under `C = ∅`: `publishPK`, server `allow info`,
client `eval info x`, `readBlinded`, `deliverToServer`, `readResponse`, `deliverToClient`, and
`poll`. -/
@[expose] noncomputable def poprfHonestRun (F : DecodablePrimeOrderGroupFamily)
    (info x : List Bool) (s : POPRFProtoState F) :
    ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue)
      (Option (POPRFOutput F.Desc) × POPRFProtoState F) := do
  let (_, s₀) ← poprfHybridHandle F ∅ (.inr .publishPK) s
  let (_, s₁) ← poprfHybridHandle F ∅ (.inl (0, .allow info)) s₀
  let (_, s₂) ← poprfHybridHandle F ∅ (.inl (1, .eval info x)) s₁
  let (rB, s₃) ← poprfHybridHandle F ∅ (.inr .readBlinded) s₂
  match (rB : POPRFNetR F.Desc) with
  | POPRFNetR.blinded (some req) =>
    let (_, s₄) ← poprfHybridHandle F ∅ (.inr (.deliverToServer req.info req.blindedMsg)) s₃
    let (rR, s₅) ← poprfHybridHandle F ∅ (.inr .readResponse) s₄
    match (rR : POPRFNetR F.Desc) with
    | POPRFNetR.resp (some resp) =>
      let (_, s₆) ← poprfHybridHandle F ∅ (.inr (.deliverToClient resp.evalElem resp.proof)) s₅
      poprfHybridHandle F ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

private theorem encode_smul_ne_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {c : ZMod (F.order d)} (hc : c ≠ 0) :
    F.encode d (c • F.generator d) ≠ F.encode d 0 := by
  intro h
  have h0 : c • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    rw [zero_smul]
    exact F.encode_injective d h
  exact hc (F.smul_generator_injective d h0)

/-- Honest `publishPK` step: when `0 ∉ C` and `s.serverPK` is either `none` or already
`some (F.encode s.desc (sk • g))`, `publishPK` produces `serverPK = some (sk • g)`. -/
theorem poprfHybridHandle_publishPK (F : DecodablePrimeOrderGroupFamily) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (s : POPRFProtoState F)
    (hpk : s.serverPK = none ∨
      s.serverPK = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc))) :
    poprfHybridHandle F C (.inr .publishPK) s =
      pure (.ack, { s with
        serverPK :=
          some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)) }) := by
  rcases hpk with h | h
  · simp [poprfHybridHandle, h0, h]
  · simp only [poprfHybridHandle, h0, h, not_false_eq_true, decide_true, Option.isNone_some,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    congr 2
    cases s
    simp only [POPRFProtoState.mk.injEq, true_and, and_true] at h ⊢
    exact h

/-- Honest `allow info` step: when `0 ∉ C`, prepends `info` to `allowedLog`. -/
theorem poprfHybridHandle_allow (F : DecodablePrimeOrderGroupFamily) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (info : List Bool) (s : POPRFProtoState F) :
    poprfHybridHandle F C (.inl (0, .allow info)) s =
      pure (none, { s with allowedLog := info :: s.allowedLog }) := by
  simp [poprfHybridHandle, h0]

/-- Honest `poll` step: when `1 ∉ C`, returns `s.clientReady.map .value` without modifying
state. -/
theorem poprfHybridHandle_poll (F : DecodablePrimeOrderGroupFamily) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (s : POPRFProtoState F) :
    poprfHybridHandle F C (.inl (1, .poll)) s = pure (s.clientReady.map .value, s) := by
  simp [poprfHybridHandle, h1]

/-- Network `readBlinded` step: returns the projected public client request without modifying
state. -/
theorem poprfHybridHandle_readBlinded (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (s : POPRFProtoState F) :
    poprfHybridHandle F C (.inr .readBlinded) s =
      pure (.blinded (s.clientPending.map fun sess =>
        { info := sess.info, blindedMsg := sess.blindedMsg }), s) := rfl

/-- Network `readResponse` step: returns the buffered server response without modifying state. -/
theorem poprfHybridHandle_readResponse (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (s : POPRFProtoState F) :
    poprfHybridHandle F C (.inr .readResponse) s = pure (.resp s.serverResp, s) := rfl

/-- Honest client `eval info x` step from an idle slot (`s.clientPending = none`) under
`fixedPOPRFRO`: draws a uniform blinding unit `r` and stores `blindedMsg = (r * H₁(d, x)) • g`. -/
theorem poprfHybridHandle_eval_none (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (info x : List Bool)
    (s : POPRFProtoState F) (hp : s.clientPending = none) :
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
        (poprfHybridHandle F C (.inl (1, .eval info x)) s) () =
      (ProbComp.eval (ProbComp.uniform (ZMod (F.order s.desc))ˣ)).bind fun r =>
        PMF.pure ((none, { s with
          clientPending := some {
            info := info, input := x, blind := UnitScalar.ofUnit r,
            blindedMsg := F.encode s.desc
              (((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) •
                F.generator s.desc) }
          clientReady := none }), ()) := by
  simp only [poprfHybridHandle, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, h1, hp,
    callPOPRFRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fixedPOPRFRO,
    PMF.pure_bind, extractPOPRFGroupElem, ProbOracleComp.runWith_sample, PMF.bind_map,
    ProbOracleComp.runWith_pure]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_apply]
  rw [blindWord_ofUnit_encode, Units.smul_def, Units.smul_def, smul_smul, Units.val_mul]

/-- Honest `deliverToServer` step under `fixedPOPRFRO`: when `allowDeliverToServer = true` and
`t = sk + H₃(d, info) ≠ 0`, evaluates `b = t⁻¹ • (aSc • g)`, samples a Chaum–Pedersen nonce `w`,
and records the DLEQ proof in `serverResp` while logging `info` in `usedLog`. -/
theorem poprfHybridHandle_deliverToServer_honest (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (C : Finset (Fin 2)) (info : List Bool) (s : POPRFProtoState F) (aSc : ZMod (F.order s.desc))
    (hallow : allowDeliverToServer F C s.desc s.serverPK s.usedLog s.allowedLog s.serverResp
      (s.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
      info (F.encode s.desc (aSc • F.generator s.desc)) = true)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info ≠ 0) :
    let t : ZMod (F.order s.desc) := (s.key : ZMod (F.order s.desc)) + H₃ s.desc info
    let A : F.Carrier s.desc := aSc • F.generator s.desc
    let B : F.Carrier s.desc := (t⁻¹ * aSc) • F.generator s.desc
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
        (poprfHybridHandle F C (.inr (.deliverToServer info (F.encode s.desc A))) s) () =
      (ProbComp.eval (ProbComp.uniform (ZMod (F.order s.desc)))).bind fun w =>
        let c := Hchal s.desc (F.encode s.desc (t • F.generator s.desc))
          (F.encode s.desc B) (F.encode s.desc A)
          (F.encode s.desc (w • F.generator s.desc)) (F.encode s.desc (w • B))
        let resp : POPRFServerResp :=
          { info := info, evalElem := F.encode s.desc B,
            proof := { challenge := c.val, response := (w - c * t).val } }
        PMF.pure
          ((.ack, { s with serverResp := some resp, usedLog := info :: s.usedLog }), ()) := by
  intro t A B
  have ht_beq : (t == 0) = false := beq_false_of_ne ht
  simp only [poprfHybridHandle, hallow, ↓reduceIte, callPOPRFRO, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    fixedPOPRFRO, PMF.pure_bind, extractPOPRFScalar, ZMod.natCast_zmod_val, ht_beq,
    Bool.false_eq_true, F.smul_encode, smul_smul, PMF.bind_map, A, B, t]
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  simp only [Function.comp_apply]

/-- Honest `deliverToClient` step under `fixedPOPRFRO` and `C = ∅`: verifies the honest
Chaum–Pedersen DLEQ proof against `tweakedPK = (sk + H₃(d, info)) • g ≠ 0`, unblinds
`r⁻¹ • ((t⁻¹ * (r * h₁)) • g) = (t⁻¹ * h₁) • g`, and writes `H₂(x, info, (t⁻¹ * h₁) • g)` to
`clientReady`. -/
theorem poprfHybridHandle_deliverToClient_honest (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (info x : List Bool) (s : POPRFProtoState F) (r : (ZMod (F.order s.desc))ˣ)
    (w : ZMod (F.order s.desc))
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info ≠ 0)
    (hpk : s.serverPK =
      some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hp : s.clientPending = some {
      info := info, input := x, blind := UnitScalar.ofUnit r,
      blindedMsg := F.encode s.desc
        (((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) •
          F.generator s.desc) })
    (hresp :
      let t : ZMod (F.order s.desc) := (s.key : ZMod (F.order s.desc)) + H₃ s.desc info
      let A : F.Carrier s.desc :=
        ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) • F.generator s.desc
      let B : F.Carrier s.desc :=
        (t⁻¹ * ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc))) •
          F.generator s.desc
      let c := Hchal s.desc (F.encode s.desc (t • F.generator s.desc))
        (F.encode s.desc B) (F.encode s.desc A)
        (F.encode s.desc (w • F.generator s.desc)) (F.encode s.desc (w • B))
      s.serverResp = some {
        info := info, evalElem := F.encode s.desc B,
        proof := { challenge := c.val, response := (w - c * t).val } }) :
    let t : ZMod (F.order s.desc) := (s.key : ZMod (F.order s.desc)) + H₃ s.desc info
    let A : F.Carrier s.desc :=
      ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) • F.generator s.desc
    let B : F.Carrier s.desc :=
      (t⁻¹ * ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc))) •
        F.generator s.desc
    let c := Hchal s.desc (F.encode s.desc (t • F.generator s.desc))
      (F.encode s.desc B) (F.encode s.desc A)
      (F.encode s.desc (w • F.generator s.desc)) (F.encode s.desc (w • B))
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
        (poprfHybridHandle F ∅ (.inr (.deliverToClient (F.encode s.desc B)
          ⟨c.val, (w - c * t).val⟩)) s) () =
      PMF.pure ((.ack, { s with
        serverResp := none, clientPending := none,
        clientReady := some (H₂ x info
          (F.encode s.desc ((t⁻¹ * (H₁ s.desc x : ZMod (F.order s.desc))) •
            F.generator s.desc))) }), ()) := by
  intro t A B c
  have htB : t • B = A := by
    dsimp only [B, A]
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hb_nz : F.encode s.desc B ≠ F.encode s.desc 0 :=
    encode_smul_ne_zero F s.desc (mul_ne_zero (inv_ne_zero ht) (r * H₁ s.desc x).ne_zero)
  have htw_nz : F.encode s.desc (t • F.generator s.desc) ≠ F.encode s.desc 0 :=
    encode_smul_ne_zero F s.desc ht
  have hrec := dleqRecompute_honest F s.desc t w c B A htB
  have hallow : allowDeliverToClient F ∅ s.desc s.serverPK s.serverResp info (F.encode s.desc B)
      ⟨c.val, (w - c * t).val⟩ = true := by
    simp only [allowDeliverToClient, hpk, hresp, F.isElem_encode, bne_iff_ne.mpr hb_nz, ZMod.val_lt,
      Finset.notMem_empty, not_false_eq_true, decide_true, Option.isSome_some, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, A, B, c, t]
  have hunb : unblindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc B) =
      F.encode s.desc ((t⁻¹ * (H₁ s.desc x : ZMod (F.order s.desc))) • F.generator s.desc) := by
    rw [unblindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.val_mul]
    congr 2
    calc
      ((r⁻¹ : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) *
          (t⁻¹ * ((r : ZMod (F.order s.desc)) * (H₁ s.desc x : ZMod (F.order s.desc)))) =
        (((r⁻¹ : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) *
          (r : ZMod (F.order s.desc))) *
          (t⁻¹ * (H₁ s.desc x : ZMod (F.order s.desc))) := by ring
      _ = t⁻¹ * (H₁ s.desc x : ZMod (F.order s.desc)) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  dsimp only [t, A, B, c] at htw_nz hrec hallow hunb ⊢
  dsimp only [poprfHybridHandle]
  rw [hp]
  dsimp only
  simp only [hallow, ↓reduceIte]
  rw [hpk]
  dsimp only
  simp only [callPOPRFRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, fixedPOPRFRO, PMF.pure_bind, extractPOPRFScalar,
    tweakPKWord_encode, ZMod.natCast_zmod_val, beq_false_of_ne htw_nz, Bool.false_eq_true,
    ↓reduceIte, hrec.1, hrec.2, beq_self_eq_true, hunb, extractPOPRFDigest, Finset.notMem_empty]

/-- Honest direct `serverEval info x` step under `fixedPOPRFRO`: whenever `sk + H₃(d, info) ≠ 0`,
returns `some (.value (H₂ x info ((t⁻¹ * H₁(d, x)) • g)))` without modifying state. -/
theorem poprfHybridHandle_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (info x : List Bool) (s : POPRFProtoState F)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info ≠ 0) :
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
        (poprfHybridHandle F C (.inl (0, .serverEval info x)) s) () =
      PMF.pure ((some (.value (H₂ x info
        (F.encode s.desc
          ((((s.key : ZMod (F.order s.desc)) + H₃ s.desc info)⁻¹ *
            (H₁ s.desc x : ZMod (F.order s.desc))) • F.generator s.desc)))), s), ()) := by
  have ht_beq : (((s.key : ZMod (F.order s.desc)) + H₃ s.desc info) == 0) = false :=
    beq_false_of_ne ht
  simp only [poprfHybridHandle, ↓reduceIte, h0, callPOPRFRO, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, fixedPOPRFRO, PMF.pure_bind,
    extractPOPRFScalar, ZMod.natCast_zmod_val, ht_beq, Bool.false_eq_true, extractPOPRFGroupElem,
    F.smul_encode, Units.smul_def, smul_smul, extractPOPRFDigest]

/-- **Honest-run correctness of `poprfHybridHandle` under `C = ∅`:** against any deterministic
oracle `(H₁, H₃, H₂, H_chal)` where `t = sk + H₃(d, info) ≠ 0`, running the full honest sequence
from an idle honest state (with `serverPK = none` or `some (sk • g)` and
`s.usedLog.count info ≤ s.allowedLog.count info`) returns
`some (.value (H₂ x info (F.encode d ((t⁻¹ * H₁ d x) • g))))` with probability `1`. -/
theorem poprfHonestRun_eval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (info x : List Bool) (s : POPRFProtoState F)
    (hpk : s.serverPK = none ∨
      s.serverPK = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.usedLog.count info ≤ s.allowedLog.count info)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info ≠ 0) :
    (ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal) (poprfHonestRun F info x s) ()).map
        (fun ((out, _), _) => out) =
      PMF.pure (some (.value (H₂ x info
        (F.encode s.desc
          ((((s.key : ZMod (F.order s.desc)) + H₃ s.desc info)⁻¹ *
            (H₁ s.desc x : ZMod (F.order s.desc))) • F.generator s.desc))))) := by
  unfold poprfHonestRun
  rw [poprfHybridHandle_publishPK F (Finset.notMem_empty 0) s hpk]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [poprfHybridHandle_allow F (Finset.notMem_empty 0) info]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
  let s₁ : POPRFProtoState F := { s with
    serverPK := some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)),
    allowedLog := info :: s.allowedLog }
  rw [poprfHybridHandle_eval_none F H₁ H₃ H₂ Hchal (Finset.notMem_empty 1) info x s₁ hp]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun (r : (ZMod (F.order s.desc))ˣ) => ?_)).trans
    (PMF.bind_const _ _)
  let t : ZMod (F.order s.desc) := (s.key : ZMod (F.order s.desc)) + H₃ s.desc info
  let A : F.Carrier s.desc :=
    ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) • F.generator s.desc
  let B : F.Carrier s.desc :=
    (t⁻¹ * ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc))) •
      F.generator s.desc
  let s₂ : POPRFProtoState F := { s₁ with
    clientPending := some {
      info := info, input := x, blind := UnitScalar.ofUnit r, blindedMsg := F.encode s.desc A }
    clientReady := none }
  have hlt : s.usedLog.count info < (info :: s.allowedLog).count info :=
    List.count_cons_self (a := info) (l := s.allowedLog) ▸ Nat.lt_succ_of_le hu
  have hallowSrv :
      allowDeliverToServer F ∅ s₂.desc s₂.serverPK s₂.usedLog s₂.allowedLog s₂.serverResp
        (s₂.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
        info (F.encode s₂.desc A) = true := by
    simp only [s₂, s₁, A, allowDeliverToServer, Option.map_some, Option.isSome_some, hr, hlt,
      F.isElem_encode, bne_iff_ne.mpr (encode_smul_ne_zero F s.desc (r * H₁ s.desc x).ne_zero),
      Finset.notMem_empty, not_false_eq_true, decide_true, Option.isNone_none,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [poprfHybridHandle_readBlinded]
  simp only [Option.map_some, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.pure_bind]
  rw [poprfHybridHandle_deliverToServer_honest F H₁ H₃ H₂ Hchal ∅ info s₂
    ((r * H₁ s.desc x : (ZMod (F.order s.desc))ˣ) : ZMod (F.order s.desc)) hallowSrv ht]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun (w : ZMod (F.order s.desc)) => ?_)).trans
    (PMF.bind_const _ _)
  rw [poprfHybridHandle_readResponse]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  let c := Hchal s.desc (F.encode s.desc (t • F.generator s.desc))
    (F.encode s.desc B) (F.encode s.desc A)
    (F.encode s.desc (w • F.generator s.desc)) (F.encode s.desc (w • B))
  let s₃ : POPRFProtoState F := { s₂ with
    serverResp := some {
      info := info, evalElem := F.encode s.desc B,
      proof := { challenge := c.val, response := (w - c * t).val } },
    usedLog := info :: s₂.usedLog }
  have hdc := poprfHybridHandle_deliverToClient_honest F H₁ H₃ H₂ Hchal info x s₃ r w ht rfl rfl rfl
  dsimp only [s₃, s₂, s₁, t, A, B, c] at hdc ⊢
  rw [hdc]
  simp only [PMF.pure_bind, poprfHybridHandle_poll F (Finset.notMem_empty 1),
    ProbOracleComp.runWith_pure, PMF.pure_map, Option.map_some]

/-- **Honest-run agreement with `serverEval`:** under `C = ∅`, whenever `sk + H₃(d, info) ≠ 0`,
an honest oblivious evaluation of `(info, x)` returns the exact same output distribution as direct
server evaluation `serverEval info x`. -/
theorem poprfHonestRun_eq_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (info x : List Bool) (s : POPRFProtoState F)
    (hpk : s.serverPK = none ∨
      s.serverPK = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.usedLog.count info ≤ s.allowedLog.count info)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info ≠ 0) :
    (ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal) (poprfHonestRun F info x s) ()).map
        (fun ((out, _), _) => out) =
      (ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
        (poprfHybridHandle F ∅ (.inl (0, .serverEval info x)) s) ()).map
        (fun ((out, _), _) => out) := by
  rw [poprfHonestRun_eval F H₁ H₃ H₂ Hchal info x s hpk hp hr hu ht,
    poprfHybridHandle_serverEval F H₁ H₃ H₂ Hchal (Finset.notMem_empty 0) info x s ht,
    PMF.pure_map]

/-- **Zero-tweak abort safety (oblivious server evaluation):** when `sk + H₃(d, info) = 0`,
`deliverToServer info a` aborts cleanly without emitting a response or modifying state. -/
theorem poprfHybridHandle_zeroTweak_abort_server (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (C : Finset (Fin 2)) (info a : List Bool) (s : POPRFProtoState F)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info = 0) :
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
      (poprfHybridHandle F C (.inr (.deliverToServer info a)) s) () =
      PMF.pure ((.ack, s), ()) := by
  dsimp only [poprfHybridHandle]
  split_ifs
  · simp only [callPOPRFRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, fixedPOPRFRO, PMF.pure_bind, extractPOPRFScalar,
      ZMod.natCast_zmod_val, ht, beq_self_eq_true, ↓reduceIte]
  · simp only [ProbOracleComp.runWith_pure]

/-- **Zero-tweak abort safety (direct `serverEval`):** when `sk + H₃(d, info) = 0`,
`serverEval info x` aborts cleanly returning `none` without modifying state. -/
theorem poprfHybridHandle_zeroTweak_abort_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (C : Finset (Fin 2)) (info x : List Bool) (s : POPRFProtoState F)
    (ht : (s.key : ZMod (F.order s.desc)) + H₃ s.desc info = 0) :
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
      (poprfHybridHandle F C (.inl (0, .serverEval info x)) s) () =
      PMF.pure ((none, s), ()) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [poprfHybridHandle, h0, ↓reduceIte, ProbOracleComp.runWith_pure]
  · simp only [poprfHybridHandle, h0, ↓reduceIte, callPOPRFRO, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, fixedPOPRFRO, PMF.pure_bind,
      extractPOPRFScalar, ZMod.natCast_zmod_val, ht, beq_self_eq_true]

/-- **Invalid DLEQ proof rejection:** if a server response `(b, π)` delivered to an honest client
with pending session `sess` and committed key `pk` fails the `H_chal` challenge check,
`deliverToClient` rejects cleanly and leaves the client state unchanged. -/
theorem poprfHybridHandle_reject_invalid_proof (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → (ZMod (F.order d))ˣ)
    (H₃ : (d : F.Desc) → List Bool → ZMod (F.order d))
    (H₂ : List Bool → List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → List Bool → List Bool → List Bool → List Bool → List Bool →
      ZMod (F.order d))
    (C : Finset (Fin 2)) (b : List Bool) (π : DLEQProof) (s : POPRFProtoState F)
    {sess : POPRFClientSession} {pk : List Bool}
    (hp : s.clientPending = some sess) (hpk : s.serverPK = some pk)
    (hbad :
      let tweakedPK := tweakPKWord F s.desc pk (H₃ s.desc sess.info).val
      let t1 := dleqRecomputeT1 F s.desc tweakedPK π
      let t2 := dleqRecomputeT2 F s.desc b sess.blindedMsg π
      (Hchal s.desc tweakedPK b sess.blindedMsg t1 t2).val ≠ π.challenge) :
    ProbOracleComp.runWith (fixedPOPRFRO F H₁ H₃ H₂ Hchal)
      (poprfHybridHandle F C (.inr (.deliverToClient b π)) s) () =
      PMF.pure ((.ack, s), ()) := by
  dsimp only [poprfHybridHandle]
  rw [hp]
  dsimp only
  by_cases hallow : allowDeliverToClient F C s.desc s.serverPK s.serverResp sess.info b π = true
  · simp only [hallow, ↓reduceIte]
    rw [hpk]
    dsimp only
    simp only [callPOPRFRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      fixedPOPRFRO, PMF.pure_bind, extractPOPRFScalar]
    by_cases htw : (tweakPKWord F s.desc pk (H₃ s.desc sess.info).val == F.encode s.desc 0) = true
    · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure]
    · have hne : (some (POPRFROValue.scalar (Hchal s.desc
          (tweakPKWord F s.desc pk (H₃ s.desc sess.info).val) b sess.blindedMsg
          (dleqRecomputeT1 F s.desc (tweakPKWord F s.desc pk (H₃ s.desc sess.info).val) π)
          (dleqRecomputeT2 F s.desc b sess.blindedMsg π)).val) : Option POPRFROValue) ≠
          some (.scalar π.challenge) :=
        fun h => hbad (POPRFROValue.scalar.inj (Option.some.inj h))
      simp only [htw, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, fixedPOPRFRO, PMF.pure_bind, beq_false_of_ne hne,
        ProbOracleComp.runWith_pure]
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

/-- **Invalid/missing-challenge rejection (`cOpt ≠ some (.scalar π.challenge)`):** if every
reply in the support of `ro` on `hashChal` differs from `some (.scalar π.challenge)` (for
instance, an out-of-domain, stateful, or randomized foreign RO returning `none` or a wrong-variant
reply), `deliverToClient` rejects cleanly and leaves the state unchanged — even when
`π.challenge = 0` and regardless of whether `clientPending` or `serverPK` is populated. -/
theorem poprfHybridHandle_reject_none_challenge (F : DecodablePrimeOrderGroupFamily)
    {σ : Type*} (ro : (Fin 2 × POPRFROQuery F) → σ → PMF (Option POPRFROValue × σ))
    (st : σ) (C : Finset (Fin 2)) (b : List Bool) (π : DLEQProof) (s : POPRFProtoState F)
    (hnone : ∀ (st' : σ) (y b' a' t1 t2 : List Bool) (p : Option POPRFROValue × σ),
      p ∈ (ro (1, .hashChal s.desc y b' a' t1 t2) st').support →
        p.1 ≠ some (.scalar π.challenge)) :
    (ProbOracleComp.runWith ro (poprfHybridHandle F C (.inr (.deliverToClient b π)) s) st).map
        Prod.fst =
      PMF.pure (.ack, s) := by
  dsimp only [poprfHybridHandle]
  cases s.clientPending with
  | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | some sess =>
    dsimp only
    by_cases hallow : allowDeliverToClient F C s.desc s.serverPK s.serverResp sess.info b π = true
    · simp only [hallow, ↓reduceIte]
      cases s.serverPK with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some pk =>
        dsimp only
        simp only [callPOPRFRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.map_bind]
        refine (congrArg (PMF.bind _) (funext fun ⟨mOpt, st'⟩ => ?_)).trans (PMF.bind_const _ _)
        by_cases htw :
            (tweakPKWord F s.desc pk (extractPOPRFScalar mOpt) == F.encode s.desc 0) = true
        · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        · simp only [htw, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, PMF.map_bind]
          trans (ro (1, .hashChal s.desc
              (tweakPKWord F s.desc pk (extractPOPRFScalar mOpt)) b sess.blindedMsg
              (dleqRecomputeT1 F s.desc (tweakPKWord F s.desc pk (extractPOPRFScalar mOpt)) π)
              (dleqRecomputeT2 F s.desc b sess.blindedMsg π)) st').bind
            (fun _ => PMF.pure (.ack, s))
          · ext z
            simp only [PMF.bind_apply]
            refine tsum_congr fun ⟨cOpt, st''⟩ => ?_
            by_cases hmem :
                (cOpt, st'') ∈ (ro (1, .hashChal s.desc
                  (tweakPKWord F s.desc pk (extractPOPRFScalar mOpt)) b sess.blindedMsg
                  (dleqRecomputeT1 F s.desc (tweakPKWord F s.desc pk (extractPOPRFScalar mOpt)) π)
                  (dleqRecomputeT2 F s.desc b sess.blindedMsg π)) st').support
            · have hne := hnone st' _ _ _ _ _ _ hmem
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
                ProbOracleComp.runWith_pure, PMF.pure_map]
            · simp only [PMF.mem_support_iff, not_not] at hmem
              simp only [hmem, zero_mul]
          · exact PMF.bind_const _ _
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

/-! ### Protocol call budgets -/

/-- `poprfHybrid F gen` has polynomial call budget `pGen + Polynomial.C 3` when `gen` has
budget `pGen`. -/
theorem poprfHybrid_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (poprfHybrid F gen).PolyBounded (pGen + Polynomial.C 3) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_C]
  have hq (i : Fin 2) (q' : POPRFROQuery F) : OracleComp.IsQueryBounded (callPOPRFRO i q') 1 :=
    OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr (i, q'))
  refine ⟨((hgen κ).bind fun d =>
      (ProbComp.isQueryBounded_uniform (ZMod (F.order d))).bind_pure).mono (by omega),
    fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · by_cases hi : i = 0 <;> simp only [poprfHybrid, StateT.run, poprfHybridHandle, hi, ↓reduceIte]
    · split_ifs
      · exact .pure _ _
      · cases x <;> try exact .pure _ _
        refine ((hq 0 _).bind (m := 2) fun _ => ?_).mono (by omega)
        split_ifs
        · exact .pure _ 2
        · exact (hq 0 _).bind fun _ => (hq 0 _).bind_pure
    · split_ifs
      · exact .pure _ _
      · cases x <;> try exact .pure _ _
        cases s.clientPending with
        | some _ => exact .pure _ _
        | none =>
          exact ((hq 1 _).bind fun _ =>
            (Machine.isQueryBounded_sample
              (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc))ˣ)).bind_pure).mono
            (by omega)
  · cases netQ <;> dsimp only [poprfHybrid, StateT.run, poprfHybridHandle] <;>
      try exact .pure _ _
    · split_ifs <;> exact .pure _ _
    · split_ifs <;> exact .pure _ _
    · split_ifs
      · refine ((hq 0 _).bind (m := 2) fun _ => ?_).mono (by omega)
        split_ifs
        · exact .pure _ 2
        · exact (Machine.isQueryBounded_sample
            (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc)))).bind fun _ =>
            (hq 0 _).bind_pure
      · exact .pure _ _
    · cases s.clientPending with
      | none => exact .pure _ _
      | some sess =>
        dsimp only
        split
        · cases s.serverPK with
          | none => exact .pure _ _
          | some pk =>
            refine ((hq 1 _).bind (m := 2) fun _ => ?_).mono (by omega)
            split
            · exact .pure _ 2
            · refine (hq 1 _).bind (m := 1) fun _ => ?_
              split
              · exact (hq 1 _).bind_pure
              · exact .pure _ 1
        · exact .pure _ _

/-- `poprfReal F gen outBits` has polynomial call budget whenever `gen` does. -/
theorem poprfReal_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ} (outBits : ℕ → ℕ)
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (poprfReal F gen outBits).PolyBounded ((pGen + Polynomial.C 3 + 1) * (1 + 1) + 1) :=
  compose_polyBounded (poprfHybrid_polyBounded F hgen) (poprfRO_polyBounded F outBits)

end Cslib.Crypto.Protocols.UC.POPRF
