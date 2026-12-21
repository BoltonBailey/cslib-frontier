/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.Handshake.ECH.Games
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# TLS 1.3 ECH (RFC 9849) `accept_confirmation` Active-Downgrade Detection Reductions

This module proves concrete active-downgrade detection bounds for TLS 1.3 Encrypted Client Hello
(RFC 9849, Sections 6.1.4, 7.2, 10.1, and 10.9), stacking directly on `HPKE.BaseSecurity`,
`TLS13Core`'s RFC 8446 handshake transcript framing, `KeyDerivation`, and finite `PRF`, together
with strict-PPT and strict oracle-PPT (`OracleCodec.toWord`) efficiency certificates for every
explicit reduction.

## Cryptographic structure and model boundary

In RFC 9849 Section 7.2, `accept_confirmation` is computed from the secret 32-byte
`ClientHelloInner.random` (`r`) as

```
HKDF-Expand-Label(HKDF-Extract(0, r), "ech accept confirmation",
  H(ClientHelloInner(r) || zeroed(ServerHello)), 8)
```

Notice that `r` enters both `HKDF-Extract(0, r)` and the hashed `ClientHelloInner(r)` prefix.
Because of this key-in-transcript structure, we prove **two complementary standard-model
results** (with zero circular or unsatisfiable assumptions):

1. **Exact RFC 9849 `r`-embedded `ClientHelloInner` bounds** (`ech_downgrade_confirmPRF_adv_le`,
   `ech_rejectDowngrade_confirmPRF_adv_le`, and end-to-end HPKE-composed
   `ech_fullDowngrade_adv_le` / `ech_fullDowngrade_hpke_adv_le`): model the exact composite
   `r`-keyed confirmation function
   `S.confirmPRF r (inner, shPre) := S.expandConf (S.extract r) (S.transcriptHash r inner shPre)`
   directly as a finite PRF keyed by the secret `ClientHelloInner.random` (`r`), with zero
   decoupling assumptions. When the MitM also sees the HPKE-encrypted `ClientHelloOuter`
   (`echFullDowngradeExperiment`), `ech_fullDowngrade_adv_le` first uses Base-mode HPKE `IND-CCA2`
   (with zero Phase-1 queries) to replace the encrypted `ClientHelloInner` with an independent
   dummy `rDummy ←$ R`, and then applies the confirmation-PRF bound to yield the exact RFC 9849
   Section 10.9 residual guessing bound `(Fintype.card Tag)⁻¹` (`= 2⁻⁶⁴` for `FixedBytes 8`).
2. **Modular `CRHF + HKDF-Extract + HKDF-Expand` decomposition** (`ech_downgrade_modular_adv_le`,
   `ech_rejectDowngrade_modular_adv_le`, `ech_fullDowngrade_modular_adv_le`): under the explicit
   decoupled-transcript hypothesis `∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner`
   (isolating the extraction secret `r` from the hashed transcript bytes so `KeyDerivation` has
   trivial public side-information `aux = fun _ => ()`), combines the unconditional deterministic
   dichotomy (`ech_acceptConf_dichotomy`) with explicit transcript collision resistance
   (`echDowngradeToCRHF`), `HKDF-Extract` key derivation (`echDowngradeToExtractKDF`), and
   `HKDF-Expand` PRF (`echDowngradeToExpandPRF`) plus `(Fintype.card Tag)⁻¹`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfScheme.confirmPRF`: exact `r`-keyed
  confirmation function `(r, (inner, shPre)) ↦ expandConf (extract r) (transcriptHash ...)`.
* `Cslib.Crypto.Protocols.Handshake.ECH.echDowngradeToConfirmPRF`, `echRejectToConfirmPRF`:
  explicit confirmation-PRF reductions for tampered and rejected-ECH downgrade games.
* `Cslib.Crypto.Protocols.Handshake.ECH.echDowngradeToCRHF`, `echDowngradeToExtractKDF`,
  `echDowngradeToExpandPRF`, `echRejectToExtractKDF`, `echRejectToExpandPRF`: explicit modular
  CRHF, HKDF-Extract KDF, and HKDF-Expand PRF reductions.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHFullDowngradeMitm`, `echFullDowngradeExperiment`,
  `echFullDowngradeToHpkeAdv`, `echFullDowngradeToMitm`: end-to-end active MitM model observing
  both the HPKE-encrypted `ClientHelloOuter` and the honest backend `ServerHello`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfEncCtx`: fixed-parameter encoding and
  primitive-PPT context for certifying every downgrade reduction.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.ech_acceptConf_dichotomy`: unconditional deterministic
  dichotomy between framed transcript hash collision and fresh-digest confirmation forgery.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_downgrade_confirmPRF_adv_le`,
  `ech_downgrade_confirmPRF_adv_le_fixedBytes8`: active-downgrade bound for exact `r`-embedded
  `ClientHelloInner` with `2⁻⁶⁴` residual bound for `FixedBytes 8`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_rejectDowngrade_confirmPRF_adv_le`: zero-backend-query
  cleartext-fallback downgrade forgery bound.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_downgrade_modular_adv_le`,
  `ech_downgrade_modular_adv_le_fixedBytes8`, `ech_rejectDowngrade_modular_adv_le`: modular
  `CRHF + HKDF-Extract + HKDF-Expand + |Tag|⁻¹` bounds under decoupled transcripts.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_fullDowngrade_adv_le`,
  `ech_fullDowngrade_hpke_adv_le`, `ech_fullDowngrade_modular_adv_le`: end-to-end downgrade
  detection bounds composing Base-mode HPKE confidentiality with `accept_confirmation`.
* Strict-PPT and strict oracle-PPT (`OracleCodec.toWord`) efficiency certificates for all nine
  explicit reductions.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.ECH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.HPKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Shared probability helpers and deterministic `accept_confirmation` dichotomy -/

private theorem succProb_prfIdeal_reject {Inner SHPre Q Tag : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (M : ECHRejectMitm Inner SHPre Tag) (qFn : Inner → SHPre → Q) :
    Experiment.succProbability (PRF.idealExperiment ((do
      let (inner, shC) ← ProbOracleComp.sample M.forge
      let tagC ← ProbOracleComp.query (qFn inner shC.prefixBody)
      return decide (shC.tailTag = tagC)) : ProbOracleComp (fun _ : Q => Tag) Bool)) =
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  rw [Experiment.succProbability, PRF.eval_idealExperiment_eq_runWith_memoize]
  simpa only [runWith_norm, memoize, List.lookup, pmf_norm] using
    Game.succProbability_bind_uniformOfFintype_decide_eq (ProbComp.eval M.forge)
      (fun p => PMF.pure p.2.tailTag)

private theorem succProb_prfIdeal_downgrade {Inner SHPre Q Tag St : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (M : ECHDowngradeMitm Inner SHPre Tag St)
    (qFn : Inner → SHPre → Q) (stop : Inner → SHPre → ECHServerHello SHPre Tag → Bool)
    (hDistinct : ∀ inner shPreS shC, stop inner shPreS shC = false →
      qFn inner shC.prefixBody ≠ qFn inner shPreS) :
    Experiment.succProbability (PRF.idealExperiment ((do
      let (inner, shPreS, st) ← ProbOracleComp.sample M.phase1
      let tagS ← ProbOracleComp.query (qFn inner shPreS)
      let shC ← ProbOracleComp.sample (M.phase2 st ⟨shPreS, tagS⟩)
      if stop inner shPreS shC then
        return false
      else
        let tagC ← ProbOracleComp.query (qFn inner shC.prefixBody)
        return decide (shC.tailTag = tagC)) : ProbOracleComp (fun _ : Q => Tag) Bool)) ≤
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  rw [Experiment.succProbability, PRF.eval_idealExperiment_eq_runWith_memoize]
  refine (fun {g : Game} (hle : g true ≤ (Fintype.card Tag : ENNReal)⁻¹) =>
    (by ennreal_to_nnreal [Game.succProbability] using hle : Game.succProbability g ≤ _)) ?_
  simp only [runWith_norm, memoize, List.lookup, pmf_norm]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨inner, shPreS, st⟩ _ =>
    Probability.PMF.bind_apply_le_on_support _ fun tagS _ =>
      Probability.PMF.bind_apply_le_on_support _ fun shC _ => ?_
  cases hs : stop inner shPreS shC
  · have hne : (qFn inner shC.prefixBody == qFn inner shPreS) = false :=
      beq_eq_false_iff_ne.mpr (hDistinct inner shPreS shC hs)
    simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, memoize, List.lookup, hne, pmf_norm]
    exact le_of_eq (Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true shC.tailTag)
  · simp [runWith_norm]

/-- Exact RFC 9849 Section 10.9 cardinality identity: an 8-byte `accept_confirmation` tag
(`FixedBytes 8`) has inverse cardinality `2⁻⁶⁴`. -/
theorem card_fixedBytes8_inv :
    (Fintype.card (FixedBytes 8) : ℝ≥0)⁻¹ = ((2 : ℝ≥0) ^ 64)⁻¹ := by
  norm_num [FixedBytes, Byte]

/-- **Unconditional deterministic `accept_confirmation` dichotomy (RFC 9849 §§6.1.4, 7.2):**
if `shC ≠ S.backendConfirm r inner shPreS` still passes client `accept_confirmation` verification
under the same `(r, inner)`, then either `shC.prefixBody` and `shPreS` induce distinct RFC 8446
framed transcript byte strings that collide under `S.hash`, or they yield distinct transcript
digests `thC ≠ thS` and `shC.tailTag` forges `S.expandConf (S.extract r) thC`. -/
theorem ech_acceptConf_dichotomy {R Inner SHPre K D Tag : Type}
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r : R) (inner : Inner) (shPreS : SHPre)
    (shC : ECHServerHello SHPre Tag)
    (hne : shC ≠ S.backendConfirm r inner shPreS)
    (hver : shC.tailTag = S.expandConf (S.extract r) (S.transcriptHash r inner shC.prefixBody)) :
    (S.transcriptBytes r inner shC.prefixBody ≠ S.transcriptBytes r inner shPreS ∧
      S.transcriptHash r inner shC.prefixBody = S.transcriptHash r inner shPreS) ∨
    (S.transcriptHash r inner shC.prefixBody ≠ S.transcriptHash r inner shPreS ∧
      shC.tailTag = S.expandConf (S.extract r) (S.transcriptHash r inner shC.prefixBody)) := by
  by_cases hh : S.transcriptHash r inner shC.prefixBody = S.transcriptHash r inner shPreS
  · refine Or.inl ⟨fun hb => hne ?_, hh⟩
    rcases shC with ⟨pre, tag⟩
    cases S.transcriptBytes_injective_shPre r inner hb
    simpa [ECHAcceptConfScheme.backendConfirm] using hver
  · exact Or.inr ⟨hh, hver⟩

/-! ### 2. Exact RFC 9849 confirmation-PRF downgrade bounds (zero decoupling needed) -/

/-- Exact `ClientHelloInner.random`-keyed `accept_confirmation` function (RFC 9849 §7.2):
maps `(r, (inner, shPre))` to `S.expandConf (S.extract r) (S.transcriptHash r inner shPre)`. -/
@[expose] def ECHAcceptConfScheme.confirmPRF {R Inner SHPre K D Tag : Type}
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r : R) (x : Inner × SHPre) : Tag :=
  S.expandConf (S.extract r) (S.transcriptHash r x.1 x.2)

/-- **Explicit confirmation-PRF reduction for active-downgrade tampering:**
issues one query `(inner, shPreS)` to build the honest backend `ServerHello`, runs `M.phase2`, and
whenever `shC.prefixBody ≠ shPreS` issues a second distinct query `(inner, shC.prefixBody)` and
checks whether `shC.tailTag` matches. -/
@[expose] def echDowngradeToConfirmPRF {Inner SHPre Tag St : Type}
    [DecidableEq SHPre] [DecidableEq Tag]
    (M : ECHDowngradeMitm Inner SHPre Tag St) :
    ProbOracleComp (fun _ : Inner × SHPre => Tag) Bool := do
  let (inner, shPreS, st) ← ProbOracleComp.sample M.phase1
  let tagS ← ProbOracleComp.query (inner, shPreS)
  let shC ← ProbOracleComp.sample (M.phase2 st ⟨shPreS, tagS⟩)
  if shC.prefixBody == shPreS then
    return false
  else
    let tagC ← ProbOracleComp.query (inner, shC.prefixBody)
    return decide (shC.tailTag = tagC)

/-- **Explicit confirmation-PRF reduction for rejected-ECH downgrade forgery
(`echRejectDowngradeExperiment`):** runs `M.forge` without any backend confirmation and issues one
verification query `(inner, shC.prefixBody)`. -/
@[expose] def echRejectToConfirmPRF {Inner SHPre Tag : Type} [DecidableEq Tag]
    (M : ECHRejectMitm Inner SHPre Tag) :
    ProbOracleComp (fun _ : Inner × SHPre => Tag) Bool := do
  let (inner, shC) ← ProbOracleComp.sample M.forge
  let tagC ← ProbOracleComp.query (inner, shC.prefixBody)
  return decide (shC.tailTag = tagC)

/-- **Headline active-downgrade detection bound for exact RFC 9849 §7.2 `accept_confirmation`:**
with zero decoupling assumptions on `ClientHelloInner`, any active MitM's probability of delivering
a modified `ServerHello` accepted by the client is bounded by `PRF.advantage S.confirmPRF` plus
`(Fintype.card Tag)⁻¹`. -/
theorem ech_downgrade_confirmPRF_adv_le {R Inner SHPre K D Tag St : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (M : ECHDowngradeMitm Inner SHPre Tag St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M) + (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (PRF.realExperiment S.confirmPRF (echDowngradeToConfirmPRF M)) =
      ProbComp.eval (echDowngradeExperiment S M) := by
    simp only [PRF.realExperiment, echDowngradeToConfirmPRF, echDowngradeExperiment,
      ECHAcceptConfScheme.confirmPRF, ECHAcceptConfScheme.backendConfirm,
      ECHAcceptConfScheme.clientVerifyConf, runWith_norm, pmf_norm]
    peel_binds r p₁ shC
    rcases p₁ with ⟨inner, shPreS, st⟩
    rcases shC with ⟨pre, tag⟩
    dsimp only
    split_ifs with hpre
    · cases eq_of_beq hpre
      by_cases htag : tag = S.expandConf (S.extract r) (S.transcriptHash r inner shPreS) <;>
        simp [htag]
    · simp [show pre ≠ shPreS from by simpa using hpre, runWith_norm]
  game_trans [ProbComp.eval (PRF.realExperiment S.confirmPRF (echDowngradeToConfirmPRF M)),
    ProbComp.eval (PRF.idealExperiment (echDowngradeToConfirmPRF M))]
    using [hreal, le_rfl,
      show Experiment.succProbability (PRF.idealExperiment (echDowngradeToConfirmPRF M)) ≤ _ from
        succProb_prfIdeal_downgrade M Prod.mk (fun _ shPreS shC => shC.prefixBody == shPreS)
          (fun _ _ _ hs hEq => beq_eq_false_iff_ne.mp hs (congrArg Prod.snd hEq))]

/-- **RFC 9849 §10.9 specialization to 8-byte `accept_confirmation` (`Tag = FixedBytes 8`):**
gives the exact `2⁻⁶⁴` false-acceptance floor. -/
theorem ech_downgrade_confirmPRF_adv_le_fixedBytes8 {R Inner SHPre K D St : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre]
    (S : ECHAcceptConfScheme R Inner SHPre K D (FixedBytes 8))
    (M : ECHDowngradeMitm Inner SHPre (FixedBytes 8) St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M) + ((2 : ℝ≥0) ^ 64)⁻¹ := by
  simpa only [card_fixedBytes8_inv] using ech_downgrade_confirmPRF_adv_le S M

/-- **Rejected-ECH / cleartext-fallback downgrade forgery bound (exact RFC 9849 §7.2):**
without any honest backend confirmation, forging ECH acceptance succeeds with probability at most
`PRF.advantage S.confirmPRF (echRejectToConfirmPRF M) + (Fintype.card Tag)⁻¹`. -/
theorem ech_rejectDowngrade_confirmPRF_adv_le {R Inner SHPre K D Tag : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (M : ECHRejectMitm Inner SHPre Tag) :
    Experiment.succProbability (echRejectDowngradeExperiment S M) ≤
      PRF.advantage S.confirmPRF (echRejectToConfirmPRF M) + (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (PRF.realExperiment S.confirmPRF (echRejectToConfirmPRF M)) =
      ProbComp.eval (echRejectDowngradeExperiment S M) := by
    simp only [PRF.realExperiment, echRejectToConfirmPRF, echRejectDowngradeExperiment,
      ECHAcceptConfScheme.confirmPRF, ECHAcceptConfScheme.clientVerifyConf, runWith_norm, pmf_norm]
  game_trans [ProbComp.eval (PRF.realExperiment S.confirmPRF (echRejectToConfirmPRF M)),
    ProbComp.eval (PRF.idealExperiment (echRejectToConfirmPRF M))]
    using [hreal, le_rfl,
      le_of_eq (show Experiment.succProbability (PRF.idealExperiment (echRejectToConfirmPRF M)) = _
        from succProb_prfIdeal_reject M Prod.mk)]

/-! ### 3. Modular `CRHF + HKDF-Extract (KeyDerivation) + HKDF-Expand (PRF)` decomposition -/

/-- **Explicit transcript-collision reduction for active ECH downgrade:** runs one session of
`echDowngradeExperiment` and outputs the client and server RFC 8446 framed transcript byte strings
`(ClientHelloInner || zeroed(shC), ClientHelloInner || zeroed(shS))`. -/
@[expose] noncomputable def echDowngradeToCRHF {R Inner SHPre K D Tag St : Type}
    [Fintype R] [Nonempty R]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (M : ECHDowngradeMitm Inner SHPre Tag St) : ProbComp (List Byte × List Byte) := do
  let r ← $ᵗ R
  let (inner, shPreS, st) ← M.phase1
  let shS := S.backendConfirm r inner shPreS
  let shC ← M.phase2 st shS
  return (S.transcriptBytes r inner shC.prefixBody, S.transcriptBytes r inner shPreS)

/-- **Explicit `HKDF-Extract` key-derivation distinguisher (decoupled-transcript regime):**
given a candidate `prk : K` (either `S.extract r` or uniform `K`) and reference `r₀ : R`, runs `M`
using `S.expandConf prk` and tests whether `M` produces a fresh-digest confirmation forgery
`thC ≠ thS ∧ shC.tailTag = S.expandConf prk thC`. -/
@[expose] def echDowngradeToExtractKDF {R Inner SHPre K D Tag St : Type}
    [DecidableEq D] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHDowngradeMitm Inner SHPre Tag St) (prk : K) : Experiment := do
  let (inner, shPreS, st) ← M.phase1
  let thS := S.transcriptHash r₀ inner shPreS
  let shS : ECHServerHello SHPre Tag := ⟨shPreS, S.expandConf prk thS⟩
  let shC ← M.phase2 st shS
  let thC := S.transcriptHash r₀ inner shC.prefixBody
  return decide (thC ≠ thS ∧ shC.tailTag = S.expandConf prk thC)

/-- **Explicit `HKDF-Expand` PRF reduction for active ECH downgrade (decoupled-transcript regime):**
queries the `D → Tag` oracle at `thS`, runs `M.phase2`, and if `thC ≠ thS` queries the oracle at
`thC` and checks `shC.tailTag = tagC`. -/
@[expose] def echDowngradeToExpandPRF {R Inner SHPre K D Tag St : Type}
    [DecidableEq D] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHDowngradeMitm Inner SHPre Tag St) : ProbOracleComp (fun _ : D => Tag) Bool := do
  let (inner, shPreS, st) ← ProbOracleComp.sample M.phase1
  let thS := S.transcriptHash r₀ inner shPreS
  let tagS ← ProbOracleComp.query thS
  let shC ← ProbOracleComp.sample (M.phase2 st ⟨shPreS, tagS⟩)
  let thC := S.transcriptHash r₀ inner shC.prefixBody
  if thC == thS then
    return false
  else
    let tagC ← ProbOracleComp.query thC
    return decide (shC.tailTag = tagC)

/-- **Explicit `HKDF-Extract` key-derivation distinguisher for rejected-ECH downgrade forgery
(decoupled-transcript regime).** -/
@[expose] def echRejectToExtractKDF {R Inner SHPre K D Tag : Type} [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag) (prk : K) : Experiment := do
  let (inner, shC) ← M.forge
  return decide (shC.tailTag = S.expandConf prk (S.transcriptHash r₀ inner shC.prefixBody))

/-- **Explicit `HKDF-Expand` PRF reduction for rejected-ECH downgrade forgery (decoupled-transcript
regime):** runs `M.forge` and issues a single oracle query at
`S.transcriptHash r₀ inner shC.prefixBody`. -/
@[expose] def echRejectToExpandPRF {R Inner SHPre K D Tag : Type} [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag) : ProbOracleComp (fun _ : D => Tag) Bool := do
  let (inner, shC) ← ProbOracleComp.sample M.forge
  let tagC ← ProbOracleComp.query (S.transcriptHash r₀ inner shC.prefixBody)
  return decide (shC.tailTag = tagC)

/-- **CRHF dichotomy union step for decoupled transcripts:** any active downgrade either collides
under `S.hash` (`echDowngradeToCRHF`) or triggers the fresh-digest confirmation-forgery event of
`echDowngradeToExtractKDF` in the real `KeyDerivation` world. -/
theorem ech_downgrade_crhf_union_le {R Inner SHPre K D Tag St : Type}
    [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq SHPre] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (M : ECHDowngradeMitm Inner SHPre Tag St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      Experiment.succProbability (echTranscriptCollisionExperiment S (echDowngradeToCRHF S M)) +
        Game.succProbability
          (KeyDerivation.realOutput (PMF.uniformOfFintype R) (fun _ => ()) S.extract
            (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk))) := by
  let prefixRun : ProbComp (R × Inner × SHPre × ECHServerHello SHPre Tag) := do
    let r ← $ᵗ R
    let (inner, shPreS, st) ← M.phase1
    let shC ← M.phase2 st (S.backendConfirm r inner shPreS)
    return (r, inner, shPreS, shC)
  have hMain : ProbComp.eval (echDowngradeExperiment S M) =
      (ProbComp.eval prefixRun).bind fun ⟨r, inner, shPreS, shC⟩ =>
        PMF.pure (decide (shC ≠ S.backendConfirm r inner shPreS) &&
          S.clientVerifyConf r inner shC) := by
    simp only [echDowngradeExperiment, prefixRun, pmf_norm]
  have hCRHF : ProbComp.eval (echTranscriptCollisionExperiment S (echDowngradeToCRHF S M)) =
      (ProbComp.eval prefixRun).bind fun ⟨r, inner, shPreS, shC⟩ =>
        PMF.pure (decide (S.transcriptBytes r inner shC.prefixBody ≠
          S.transcriptBytes r inner shPreS ∧
          S.transcriptHash r inner shC.prefixBody = S.transcriptHash r inner shPreS)) := by
    simp only [echTranscriptCollisionExperiment, echDowngradeToCRHF, prefixRun,
      ECHAcceptConfScheme.transcriptHash, pmf_norm]
    rfl
  have hKDFReal : KeyDerivation.realOutput (PMF.uniformOfFintype R) (fun _ => ()) S.extract
        (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk)) =
      (ProbComp.eval prefixRun).bind fun ⟨r, inner, shPreS, shC⟩ =>
        PMF.pure (decide (S.transcriptHash r inner shC.prefixBody ≠
            S.transcriptHash r inner shPreS ∧
          shC.tailTag = S.expandConf (S.extract r) (S.transcriptHash r inner shC.prefixBody))) := by
    simp only [KeyDerivation.realOutput, echDowngradeToExtractKDF, prefixRun,
      ECHAcceptConfScheme.backendConfirm, ProbComp.eval_uniform, pmf_norm]
    peel_binds r
    simp only [ECHAcceptConfScheme.transcriptHash, ECHAcceptConfScheme.transcriptBytes,
      hDecoupled r r₀]
    rfl
  rw [Experiment.succProbability, Experiment.succProbability, hMain, hCRHF, hKDFReal]
  refine Game.succProbability_bind_pure_le_add _ fun ⟨r, inner, shPreS, shC⟩ _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, ECHAcceptConfScheme.clientVerifyConf] at h
  exact (ech_acceptConf_dichotomy S r inner shPreS shC h.1 h.2).imp decide_eq_true decide_eq_true

/-- **Modular active-downgrade bound decomposing `accept_confirmation` into transcript CRHF,
`HKDF-Extract` key derivation (`aux = ()`), `HKDF-Expand` PRF, and `(Fintype.card Tag)⁻¹`:**
holds whenever `S.encodeInner` is decoupled from the extraction secret `r` (`hDecoupled`). -/
theorem ech_downgrade_modular_adv_le {R Inner SHPre K D Tag St : Type}
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
    [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (M : ECHDowngradeMitm Inner SHPre Tag St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      Experiment.succProbability (echTranscriptCollisionExperiment S (echDowngradeToCRHF S M)) +
      KeyDerivation.advantage (PMF.uniformOfFintype R) (fun _ => ()) S.extract
        (PMF.uniformOfFintype K)
        (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk)) +
      PRF.advantage S.expandConf (echDowngradeToExpandPRF S r₀ M) +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have hKDFIdeal :
      KeyDerivation.idealOutput (PMF.uniformOfFintype R) (fun _ => ()) (PMF.uniformOfFintype K)
          (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk)) =
        ProbComp.eval (PRF.realExperiment S.expandConf (echDowngradeToExpandPRF S r₀ M)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, echDowngradeToExtractKDF,
      PRF.realExperiment, echDowngradeToExpandPRF, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    peel_binds prk p₁ shC
    rcases p₁ with ⟨inner, shPreS, st⟩
    dsimp only
    split_ifs <;> simp_all [runWith_norm]
  refine (ech_downgrade_crhf_union_le S r₀ hDecoupled M).trans ?_
  rw [add_assoc, add_assoc]
  gcongr
  unfold KeyDerivation.advantage
  game_trans [
    KeyDerivation.idealOutput (PMF.uniformOfFintype R) (fun _ => ()) (PMF.uniformOfFintype K)
      (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk)),
    ProbComp.eval (PRF.realExperiment S.expandConf (echDowngradeToExpandPRF S r₀ M)),
    ProbComp.eval (PRF.idealExperiment (echDowngradeToExpandPRF S r₀ M))]
    using [le_rfl, hKDFIdeal, le_rfl,
      show Experiment.succProbability (PRF.idealExperiment (echDowngradeToExpandPRF S r₀ M)) ≤ _
        from succProb_prfIdeal_downgrade M (S.transcriptHash r₀)
          (fun i s sh => S.transcriptHash r₀ i sh.prefixBody == S.transcriptHash r₀ i s)
          (fun _ _ _ hs => beq_eq_false_iff_ne.mp hs)]

/-- **Modular active-downgrade bound specialized to `Tag = FixedBytes 8` (`2⁻⁶⁴` floor).** -/
theorem ech_downgrade_modular_adv_le_fixedBytes8 {R Inner SHPre K D St : Type}
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
    [DecidableEq SHPre]
    (S : ECHAcceptConfScheme R Inner SHPre K D (FixedBytes 8)) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (M : ECHDowngradeMitm Inner SHPre (FixedBytes 8) St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      Experiment.succProbability (echTranscriptCollisionExperiment S (echDowngradeToCRHF S M)) +
      KeyDerivation.advantage (PMF.uniformOfFintype R) (fun _ => ()) S.extract
        (PMF.uniformOfFintype K)
        (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M prk)) +
      PRF.advantage S.expandConf (echDowngradeToExpandPRF S r₀ M) +
      ((2 : ℝ≥0) ^ 64)⁻¹ := by
  simpa only [card_fixedBytes8_inv] using ech_downgrade_modular_adv_le S r₀ hDecoupled M

/-- **Modular rejected-ECH / cleartext-fallback downgrade forgery bound (decoupled-transcript
regime):** decomposes forgery probability into `HKDF-Extract` KDF + `HKDF-Expand` PRF +
`(Fintype.card Tag)⁻¹`. -/
theorem ech_rejectDowngrade_modular_adv_le {R Inner SHPre K D Tag : Type}
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (M : ECHRejectMitm Inner SHPre Tag) :
    Experiment.succProbability (echRejectDowngradeExperiment S M) ≤
      KeyDerivation.advantage (PMF.uniformOfFintype R) (fun _ => ()) S.extract
        (PMF.uniformOfFintype K) (fun _ prk => ProbComp.eval (echRejectToExtractKDF S r₀ M prk)) +
      PRF.advantage S.expandConf (echRejectToExpandPRF S r₀ M) +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  have hKDFReal :
      KeyDerivation.realOutput (PMF.uniformOfFintype R) (fun _ => ()) S.extract
          (fun _ prk => ProbComp.eval (echRejectToExtractKDF S r₀ M prk)) =
        ProbComp.eval (echRejectDowngradeExperiment S M) := by
    simp only [KeyDerivation.realOutput, echRejectToExtractKDF, echRejectDowngradeExperiment,
      ECHAcceptConfScheme.clientVerifyConf, ECHAcceptConfScheme.transcriptHash,
      ECHAcceptConfScheme.transcriptBytes, ProbComp.eval_uniform, pmf_norm]
    peel_binds r
    simp only [hDecoupled r r₀]
    rfl
  have hKDFIdeal :
      KeyDerivation.idealOutput (PMF.uniformOfFintype R) (fun _ => ()) (PMF.uniformOfFintype K)
          (fun _ prk => ProbComp.eval (echRejectToExtractKDF S r₀ M prk)) =
        ProbComp.eval (PRF.realExperiment S.expandConf (echRejectToExpandPRF S r₀ M)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, echRejectToExtractKDF,
      PRF.realExperiment, echRejectToExpandPRF, ProbComp.eval_uniform, runWith_norm, pmf_norm]
  rw [Experiment.succProbability, ← hKDFReal]
  unfold KeyDerivation.advantage
  game_trans [
    KeyDerivation.idealOutput (PMF.uniformOfFintype R) (fun _ => ()) (PMF.uniformOfFintype K)
      (fun _ prk => ProbComp.eval (echRejectToExtractKDF S r₀ M prk)),
    ProbComp.eval (PRF.realExperiment S.expandConf (echRejectToExpandPRF S r₀ M)),
    ProbComp.eval (PRF.idealExperiment (echRejectToExpandPRF S r₀ M))]
    using [le_rfl, hKDFIdeal, le_rfl,
      le_of_eq (show Experiment.succProbability
          (PRF.idealExperiment (echRejectToExpandPRF S r₀ M)) = _ from
        succProb_prfIdeal_reject M (S.transcriptHash r₀))]

/-! ### 4. End-to-end HPKE + `accept_confirmation` active-downgrade composition -/

/-- Three-phase active MitM observing the HPKE-encrypted `ClientHelloOuter` carrying
`ClientHelloInner` (including secret `ClientHelloInner.random`) before choosing the backend
`ServerHello` prefix and forging a modified client `ServerHello`. -/
structure ECHFullDowngradeMitm (Inner SHPre Tag St₂ : Type) where
  /-- Phase 1: given server HPKE public key `pk`, choose `(inner, outerAAD, state₁)`. -/
  phase1 : List Bool → ProbComp (Inner × List Bool × List Bool)
  /-- Phase 2: given `(state₁, enc, ct)`, choose backend `ServerHello` prefix and `state₂`. -/
  phase2 : List Bool → List Bool → List Bool → ProbComp (SHPre × St₂)
  /-- Phase 3: given `(state₂, shS)`, deliver candidate `shC` to the client. -/
  phase3 : St₂ → ECHServerHello SHPre Tag → ProbComp (ECHServerHello SHPre Tag)

/-- **End-to-end ECH active-downgrade experiment composing Base-mode HPKE encryption of
`ClientHelloInner` with `accept_confirmation` verification (RFC 9849 §§6.1, 7.1–7.2):**
the MitM receives the HPKE ciphertext `(enc, ct)` encrypting `encodeInnerBits r inner` as well as
the honest backend `ServerHello` carrying `accept_confirmation`, and wins iff it delivers a
modified `shC ≠ shS` accepted by the client. -/
@[expose] noncomputable def echFullDowngradeExperiment {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool)
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) : Experiment := do
  let keys ← E.keyGen
  let r ← $ᵗ R
  let (inner, outerAAD, st₁) ← M.phase1 keys.1
  let encOut ← E.encaps keys.1
  let kn := ks encOut.2 echInfo
  let ct := aead.encrypt kn.1 (encodeInnerBits r inner) outerAAD kn.2
  let (shPreS, st₂) ← M.phase2 st₁ encOut.1 ct
  let shS := S.backendConfirm r inner shPreS
  let shC ← M.phase3 st₂ shS
  return decide (shC ≠ shS) && S.clientVerifyConf r inner shC

/-- **Explicit Base-mode HPKE `IND-CCA2` reduction (zero decryption queries)** replacing the
HPKE-encrypted `encodeInnerBits r inner` with an independent dummy `encodeInnerBits rDummy inner`.
Uses total `Decoder`s for `R` and `Inner` to pack `(r, inner, st₁)` into `HPKEBaseChoice.state`. -/
@[expose] noncomputable def echFullDowngradeToHpkeAdv {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (echInfo : List Bool)
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) : HPKEBaseCCAAdv where
  choose pk := do
    let r ← ProbOracleComp.sample ($ᵗ R)
    let rDummy ← ProbOracleComp.sample ($ᵗ R)
    let (inner, outerAAD, st₁) ← ProbOracleComp.sample (M.phase1 pk)
    let st := encProd encR (encProd encInner encBits) (r, (inner, st₁))
    return {
      msg₀ := encodeInnerBits r inner
      msg₁ := encodeInnerBits rDummy inner
      info := echInfo
      aad := outerAAD
      state := st
    }
  guess st enc ct := do
    let (r, (inner, st₁)) := (Decoder.pair decR (Decoder.pair decInner Decoder.bits)).decode st
    let (shPreS, st₂) ← ProbOracleComp.sample (M.phase2 st₁ enc ct)
    let shS := S.backendConfirm r inner shPreS
    let shC ← ProbOracleComp.sample (M.phase3 st₂ shS)
    return decide (shC ≠ shS) && S.clientVerifyConf r inner shC

/-- **Explicit reduction from the dummy-ciphertext hybrid to `echDowngradeExperiment`:**
absorbs HPKE key generation, dummy `ClientHelloInner` encryption under independent `rDummy ←$ R`,
and `M.phase1`–`M.phase2` into `phase1` of an `ECHDowngradeMitm`. -/
@[expose] noncomputable def echFullDowngradeToMitm {R Inner SHPre Tag St₂ : Type}
    [Fintype R] [Nonempty R]
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (encodeInnerBits : R → Inner → List Bool)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) : ECHDowngradeMitm Inner SHPre Tag St₂ where
  phase1 := do
    let keys ← E.keyGen
    let rDummy ← $ᵗ R
    let (inner, outerAAD, st₁) ← M.phase1 keys.1
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 echInfo
    let ct := aead.encrypt kn.1 (encodeInnerBits rDummy inner) outerAAD kn.2
    let (shPreS, st₂) ← M.phase2 st₁ encOut.1 ct
    return (inner, shPreS, st₂)
  phase2 := M.phase3

/-- `echFullDowngradeToHpkeAdv.choose` issues **zero** Phase-1 decryption oracle queries. -/
theorem isQueryBounded_echFullDowngradeToHpkeAdv_choose {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (echInfo : List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) (pk : List Bool) :
    ((echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M).choose
      pk).IsQueryBounded 0 := by
  dsimp only [echFullDowngradeToHpkeAdv]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

private theorem succProb_echFullDowngrade_le_add_hpke {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfo S encodeInnerBits M) ≤
      Experiment.succProbability
          (echDowngradeExperiment S
            (echFullDowngradeToMitm E ks aead echInfo encodeInnerBits M)) +
      Experiment.advantage
        (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid
          (echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M) false)
        (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid
          (echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M) true) := by
  game_trans
  refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
  · symm
    simp only [hpkeBaseIndCca2Experiment, echFullDowngradeToHpkeAdv, echFullDowngradeExperiment,
      echEqualLengthValid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    peel_binds keys r p₁
    rcases p₁ with ⟨inner, outerAAD, st₁⟩
    simp only [fun a => decide_eq_true (hLen r a inner), ↓reduceIte,
      (Decoder.pair decR (Decoder.pair decInner Decoder.bits)).decode_enc, runWith_norm, pmf_norm,
      PMF.bind_const]
  · symm
    simp only [hpkeBaseIndCca2Experiment, echFullDowngradeToHpkeAdv, echDowngradeExperiment,
      echFullDowngradeToMitm, echEqualLengthValid, ↓reduceIte, runWith_norm, pmf_norm]
    peel_binds keys r rDummy p₁
    rcases p₁ with ⟨inner, outerAAD, st₁⟩
    simp only [hLen r rDummy inner, decide_true, ↓reduceIte,
      (Decoder.pair decR (Decoder.pair decInner Decoder.bits)).decode_enc, runWith_norm, pmf_norm]

/-- **End-to-end active-downgrade detection bound (exact RFC 9849 §§6.1, 7.1–7.2):**
even when the active MitM sees the HPKE-encrypted `ClientHelloOuter` carrying `ClientHelloInner`
and `ClientHelloInner.random`, silent downgrade probability is bounded by Base-mode HPKE `IND-CCA2`
+ `PRF.advantage S.confirmPRF` + `(Fintype.card Tag)⁻¹`. -/
theorem ech_fullDowngrade_adv_le {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    let B := echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfo encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfo S encodeInnerBits M) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B false)
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B true) +
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M') +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  intro B M'
  refine ((succProb_echFullDowngrade_le_add_hpke E ks aead echInfo S encodeInnerBits hLen
    decR decInner M).trans (add_le_add (ech_downgrade_confirmPRF_adv_le S M') le_rfl)).trans_eq
    (by ring)

/-- **Fully expanded end-to-end active-downgrade bound stacking `HPKE.hpkeBase_indCca2_adv_le`
with `accept_confirmation`:** because `echFullDowngradeToHpkeAdv` makes zero Phase-1 queries, the
`2 * q₁ * γ` KEM encapsulation-guessing term vanishes identically, leaving KEM-CCA, KDF-PRF,
AEAD-CCA, confirmation-PRF, and `(Fintype.card Tag)⁻¹`. -/
theorem ech_fullDowngrade_hpke_adv_le {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    {ssLen knCap pad : ℕ}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    let B := echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfo encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfo S encodeInnerBits M) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (hpkeBaseKemRed ks aead echEqualLengthValid ssLen B) false)
          (kemIndCcaExperiment E sampleSS
            (hpkeBaseKemRed ks aead echEqualLengthValid ssLen B) true) +
      2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed E ks aead echEqualLengthValid knCap B) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed E ks aead echEqualLengthValid knCap B) true) +
      Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
            (hpkeBaseAeadRed E ks sampleKN aead pad B) false)
          (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
            (hpkeBaseAeadRed E ks sampleKN aead pad B) true) +
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M') +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  intro B M'
  have hHpke := hpkeBase_indCca2_adv_le (γ := 1) E hCorr sampleSS sampleKN ks aead
    echEqualLengthValid B
    (isQueryBounded_echFullDowngradeToHpkeAdv_choose echInfo S encodeInnerBits decR decInner M)
    (fun _ _ _ => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [NNReal.coe_one, ENNReal.ofReal_one] using PMF.coe_le_one _ true))
    hSSLen hKnCap hKnSupp hPtLen
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hHpke
  exact (ech_fullDowngrade_adv_le E ks aead echInfo S encodeInnerBits hLen decR decInner M).trans
    (add_le_add (add_le_add hHpke le_rfl) le_rfl)

/-- **End-to-end modular active-downgrade bound (decoupled-transcript regime):**
stacks HPKE `IND-CCA2` with transcript CRHF, `HKDF-Extract` KDF, `HKDF-Expand` PRF, and
`(Fintype.card Tag)⁻¹`. -/
theorem ech_fullDowngrade_modular_adv_le {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
    [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    let B := echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfo encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfo S encodeInnerBits M) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B false)
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B true) +
      Experiment.succProbability (echTranscriptCollisionExperiment S (echDowngradeToCRHF S M')) +
      KeyDerivation.advantage (PMF.uniformOfFintype R) (fun _ => ()) S.extract
        (PMF.uniformOfFintype K)
        (fun _ prk => ProbComp.eval (echDowngradeToExtractKDF S r₀ M' prk)) +
      PRF.advantage S.expandConf (echDowngradeToExpandPRF S r₀ M') +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  intro B M'
  refine ((succProb_echFullDowngrade_le_add_hpke E ks aead echInfo S encodeInnerBits hLen
    decR decInner M).trans
    (add_le_add (ech_downgrade_modular_adv_le S r₀ hDecoupled M') le_rfl)).trans_eq (by ring)

/-! ### 5. Strict-PPT and strict oracle-PPT certificates for all downgrade reductions -/

section Encodings

variable {Inner SHPre Tag St : Type}

/-- Polynomial-time encoding of `ECHServerHello`. -/
enc_structure encECHServerHello (encSHPre : SHPre ↪ List Bool) (encTag : Tag ↪ List Bool) :
    ECHServerHello SHPre Tag where
  prefixBody : encSHPre, tailTag : encTag

/-- Framed polynomial-time encoding of a downgrade MitM Phase-1 output `(inner, shPreS, st)`:
right-nested `encProd` framing `inner` (via `encInner`) and `shPreS` (via `encSHPre`), followed by
unframed trailing `st` (via `encSt`). -/
abbrev encECHPhase1Out (encInner : Inner ↪ List Bool) (encSHPre : SHPre ↪ List Bool)
    (encSt : St ↪ List Bool) : (Inner × SHPre × St) ↪ List Bool :=
  encProd encInner (encProd encSHPre encSt)

end Encodings

/-- Fixed-parameter encoding and primitive-PPT context for certifying every `accept_confirmation`
downgrade reduction. -/
structure ECHAcceptConfEncCtx {R Inner SHPre K D Tag : Type} [Fintype R] [Nonempty R]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) where
  /-- Encoding of `ClientHelloInner.random` secrets. -/
  encR : R ↪ List Bool
  /-- Encoding of `ClientHelloInner` metadata. -/
  encInner : Inner ↪ List Bool
  /-- Encoding of zeroed-tail `ServerHello` prefixes. -/
  encSHPre : SHPre ↪ List Bool
  /-- Encoding of `HKDF-Extract` pseudorandom keys. -/
  encK : K ↪ List Bool
  /-- Encoding of handshake transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of `accept_confirmation` tags. -/
  encTag : Tag ↪ List Bool
  /-- Strict-PPT uniform `ClientHelloInner.random` sampler. -/
  hUnifR : IsPPTOn encUnit encR (fun _ => ProbComp.uniform R)
  /-- Poly-time `HKDF-Extract`. -/
  hExtract : ComputableInPolyTime S.extract encR encK
  /-- Poly-time `HKDF-Expand-Label` for `accept_confirmation`. -/
  hExpandConf : ComputableInPolyTime (fun (k, d) => S.expandConf k d) (encProd encK encD) encTag
  /-- Poly-time RFC 8446 framed byte transcript construction. -/
  hTranscriptBytes : ComputableInPolyTime (fun (r, i, s) => S.transcriptBytes r i s)
    (encProd encR (encProd encInner encSHPre)) encByteList
  /-- Poly-time transcript hash `transcript_ech_conf`. -/
  hTranscriptHash : ComputableInPolyTime (fun (r, i, s) => S.transcriptHash r i s)
    (encProd encR (encProd encInner encSHPre)) encD

section DowngradeCerts

variable {R Inner SHPre K D Tag St St₂ : Type} [Fintype R] [Nonempty R]
  {S : ECHAcceptConfScheme R Inner SHPre K D Tag} (ctx : ECHAcceptConfEncCtx S)

/-- **Strict oracle-PPT certificate for `echDowngradeToConfirmPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_echDowngradeToConfirmPRF [DecidableEq SHPre] [DecidableEq Tag]
    {encSt : St ↪ List Bool} (M : ECHDowngradeMitm Inner SHPre Tag St)
    (hP1 : IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt) (fun _ => M.phase1))
    (hP2 : IsPPTOn (encProd encSt (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st, sh) => M.phase2 st sh))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (Inner × SHPre) fun _ => Tag)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd ctx.encInner ctx.encSHPre) (encProd opEncoding encBits))
    (decTag : List Bool → Tag) (hDecTag : ComputableInPolyTime decTag encBits ctx.encTag)
    (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decTag) (echDowngradeToConfirmPRF M)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecTag maxReply
  simp only [echDowngradeToConfirmPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, OracleCodec.toWord_pure,
    apply_ite (c.toWord (fun _ => maxReply) (fun _ => decTag))]
  realize_ppt

/-- **Strict oracle-PPT certificate for `echRejectToConfirmPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_echRejectToConfirmPRF [DecidableEq Tag]
    (M : ECHRejectMitm Inner SHPre Tag)
    (hForge : IsPPTOn encUnit
      (encProd ctx.encInner (encECHServerHello ctx.encSHPre ctx.encTag)) (fun _ => M.forge))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (Inner × SHPre) fun _ => Tag)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd ctx.encInner ctx.encSHPre) (encProd opEncoding encBits))
    (decTag : List Bool → Tag) (hDecTag : ComputableInPolyTime decTag encBits ctx.encTag)
    (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decTag) (echRejectToConfirmPRF M)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecTag maxReply
  simp only [echRejectToConfirmPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, OracleCodec.toWord_pure]
  realize_ppt

/-- **Strict-PPT certificate for `echDowngradeToCRHF`.** -/
theorem isPPTOn_echDowngradeToCRHF {encSt : St ↪ List Bool}
    (M : ECHDowngradeMitm Inner SHPre Tag St)
    (hP1 : IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt) (fun _ => M.phase1))
    (hP2 : IsPPTOn (encProd encSt (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st, sh) => M.phase2 st sh)) :
    IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => echDowngradeToCRHF S M) := by
  have := ctx.hUnifR
  have := ctx.hExtract
  have := ctx.hExpandConf
  have := ctx.hTranscriptBytes
  have := ctx.hTranscriptHash
  unfold echDowngradeToCRHF ECHAcceptConfScheme.backendConfirm
  realize_ppt

/-- **Strict-PPT certificate for `echDowngradeToExtractKDF`.** -/
theorem isPPTOn_echDowngradeToExtractKDF [DecidableEq D] [DecidableEq Tag]
    {encSt : St ↪ List Bool} (r₀ : R) (M : ECHDowngradeMitm Inner SHPre Tag St)
    (hP1 : IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt) (fun _ => M.phase1))
    (hP2 : IsPPTOn (encProd encSt (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st, sh) => M.phase2 st sh)) :
    IsPPTOn ctx.encK encBool (echDowngradeToExtractKDF S r₀ M) := by
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echDowngradeToExtractKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `echDowngradeToExpandPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_echDowngradeToExpandPRF [DecidableEq D] [DecidableEq Tag]
    {encSt : St ↪ List Bool} (r₀ : R) (M : ECHDowngradeMitm Inner SHPre Tag St)
    (hP1 : IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt) (fun _ => M.phase1))
    (hP2 : IsPPTOn (encProd encSt (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st, sh) => M.phase2 st sh))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op D fun _ => Tag)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encD (encProd opEncoding encBits))
    (decTag : List Bool → Tag) (hDecTag : ComputableInPolyTime decTag encBits ctx.encTag)
    (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decTag) (echDowngradeToExpandPRF S r₀ M)) := by
  have := ctx.hTranscriptHash
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecTag maxReply
  simp only [echDowngradeToExpandPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, OracleCodec.toWord_pure,
    apply_ite (c.toWord (fun _ => maxReply) (fun _ => decTag))]
  realize_ppt

/-- **Strict-PPT certificate for `echRejectToExtractKDF`.** -/
theorem isPPTOn_echRejectToExtractKDF [DecidableEq Tag] (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag)
    (hForge : IsPPTOn encUnit
      (encProd ctx.encInner (encECHServerHello ctx.encSHPre ctx.encTag)) (fun _ => M.forge)) :
    IsPPTOn ctx.encK encBool (echRejectToExtractKDF S r₀ M) := by
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echRejectToExtractKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `echRejectToExpandPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_echRejectToExpandPRF [DecidableEq Tag] (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag)
    (hForge : IsPPTOn encUnit
      (encProd ctx.encInner (encECHServerHello ctx.encSHPre ctx.encTag)) (fun _ => M.forge))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op D fun _ => Tag)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encD (encProd opEncoding encBits))
    (decTag : List Bool → Tag) (hDecTag : ComputableInPolyTime decTag encBits ctx.encTag)
    (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decTag) (echRejectToExpandPRF S r₀ M)) := by
  have := ctx.hTranscriptHash
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecTag maxReply
  simp only [echRejectToExpandPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, OracleCodec.toWord_pure]
  realize_ppt

/-- **Strict oracle-PPT certificate for `echFullDowngradeToHpkeAdv.choose`.** -/
theorem isOraclePPTOn_echFullDowngradeToHpkeAdv_choose [DecidableEq SHPre] [DecidableEq Tag]
    (echInfo : List Bool) (encodeInnerBits : R → Inner → List Bool)
    (hEncInnerBits : ComputableInPolyTime (fun (r, i) => encodeInnerBits r i)
      (encProd ctx.encR ctx.encInner) encBits)
    (decR : Decoder ctx.encR) (decInner : Decoder ctx.encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂)
    (hP1 : IsPPTOn encBits (encProd ctx.encInner (encProd encBits encBits)) M.phase1) :
    IsOraclePPTOn encBits encHPKEBaseChoice
      (echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M).choose := by
  have := ctx.hUnifR
  unfold echFullDowngradeToHpkeAdv
  realize_ppt

/-- **Strict oracle-PPT certificate for `echFullDowngradeToHpkeAdv.guess`.** -/
theorem isOraclePPTOn_echFullDowngradeToHpkeAdv_guess [DecidableEq SHPre] [DecidableEq Tag]
    {encSt₂ : St₂ ↪ List Bool}
    (echInfo : List Bool) (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder ctx.encR) (decInner : Decoder ctx.encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂)
    (hP2 : IsPPTOn encTripleBits
      (encProd ctx.encSHPre encSt₂) (fun (st₁, enc, ct) => M.phase2 st₁ enc ct))
    (hP3 : IsPPTOn (encProd encSt₂ (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st₂, sh) => M.phase3 st₂ sh)) :
    IsOraclePPTOn encTripleBits encBool
      (fun (st, enc, ct) =>
        (echFullDowngradeToHpkeAdv echInfo S encodeInnerBits decR decInner M).guess st enc ct) := by
  have := ctx.hExtract
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echFullDowngradeToHpkeAdv ECHAcceptConfScheme.backendConfirm
    ECHAcceptConfScheme.clientVerifyConf
  realize_ppt

/-- **Strict-PPT certificate for `echFullDowngradeToMitm.phase1`.** -/
theorem isPPTOn_echFullDowngradeToMitm_phase1 {encSt₂ : St₂ ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (encodeInnerBits : R → Inner → List Bool)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun (ss, info) => ks ss info)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hEncInnerBits : ComputableInPolyTime (fun (r, i) => encodeInnerBits r i)
      (encProd ctx.encR ctx.encInner) encBits)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂)
    (hP1 : IsPPTOn encBits (encProd ctx.encInner (encProd encBits encBits)) M.phase1)
    (hP2 : IsPPTOn encTripleBits
      (encProd ctx.encSHPre encSt₂) (fun (st₁, enc, ct) => M.phase2 st₁ enc ct)) :
    IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt₂)
      (fun _ => (echFullDowngradeToMitm E ks aead echInfo encodeInnerBits M).phase1) := by
  have := ctx.hUnifR
  unfold echFullDowngradeToMitm
  realize_ppt

end DowngradeCerts

end Cslib.Crypto.Protocols.Handshake.ECH
