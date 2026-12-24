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
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.Handshake.ECH.Games
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# TLS 1.3 ECH (RFC 9849) `accept_confirmation` Reductions and Word-Level Unforgeability

This module proves fixed-instance `accept_confirmation` active-downgrade reduction lemmas and
uniform `encUnary`-indexed asymptotic unforgeability for standalone one-query word-level
confirmation-tag games (after TLS 1.3 Encrypted Client Hello, RFC 9849, Sections 6.1.4, 7.2, 10.1,
and 10.9), stacking on `HPKE.BaseSecurity`, `TLS13Core`'s RFC 8446 handshake transcript framing,
`CollisionResistant`, `KeyDerivation`, `PseudorandomFunctionOver`, and finite `PRF`.

## Cryptographic structure and model boundaries

In RFC 9849 Section 7.2, `accept_confirmation` is computed from the secret 32-byte
`ClientHelloInner.random` (`r`) as

```
HKDF-Expand-Label(HKDF-Extract(0, r), "ech accept confirmation",
  H(ClientHelloInner(r) || zeroed(ServerHello)), 8)
```

Notice that `r` enters both `HKDF-Extract(0, r)` and the hashed `ClientHelloInner(r)` prefix.
Because of this key-in-transcript structure, we separate two regimes:

1. **Direct `r`-embedded confirmation-PRF regime (no decoupling needed):**
   * Fixed-instance intermediate lemmas (`ech_downgrade_confirmPRF_adv_le`,
     `ech_rejectDowngrade_confirmPRF_adv_le`, `ech_fullDowngrade_adv_le`,
     `ech_fullDowngrade_hpke_adv_le`): model the composite `r`-keyed confirmation function
     `S.confirmPRF r (inner, shPre) := S.expandConf (S.extract r) (S.transcriptHash r inner shPre)`
     as a finite PRF keyed by `r` (requiring `S.encodeInner r` injectivity in `inner` when
     treating `S.confirmPRF` as a general PRF). These are fixed-instance reduction lemmas
     (`Adv(A) ≤ ...`), not asymptotic security theorems.
   * Standalone word-level one-query confirmation-tag unforgeability for growing tag width
     (`echWordConfirmDowngradeGame`, `echWordConfirmDowngrade_indistinguishable`): indexes by the
     unary security parameter `encUnary`, proves uniform `IsOraclePPT` and `IsQueryBounded 2` for
     `echWordConfirmDowngradeToPRF`, and derives `Game.Indistinguishable` against all uniform
     strict-PPT `ECHWordDowngradeMitm` adversaries under `PseudorandomFunctionOver` and
     `Negligible (fun n => ((2 : ℝ≥0) ^ tagLen n)⁻¹)` (subject to the Section 6 model boundaries
     below).
2. **Modular `CRHF + HKDF-Extract + HKDF-Expand` decomposition (`*_of_decoupled`, falls short of
   RFC 9849 §7.2):**
   * Both the fixed-instance `*_of_decoupled` lemmas (`ech_downgrade_crhf_union_le_of_decoupled`,
     `ech_downgrade_modular_adv_le_of_decoupled`,
     `ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled`,
     `ech_rejectDowngrade_modular_adv_le_of_decoupled`,
     `ech_fullDowngrade_modular_adv_le_of_decoupled`) and the uniform keyed-hash word-level
     theorem (`echWordKeyedDowngrade_indistinguishable_of_decoupled`) require the hashed
     transcript to omit `ClientHelloInner.random` (`hDecoupled : ∀ r₁ r₂ inner,
     S.encodeInner r₁ inner = S.encodeInner r₂ inner`).
   * **RFC 9849 §7.2 gap (open, tracked in `#18408`):** `hDecoupled` is **false** for RFC 9849
     §7.2 `ClientHelloInner` whenever `|R| ≥ 2` (since `ClientHelloInner` embeds `r` verbatim). In
     `ech_fullDowngrade_modular_adv_le_of_decoupled`, `encodeInnerBits` must remain distinct from
     `S.encodeInner` for the HPKE ciphertext to convey `r`. A modular `CRHF + HKDF-Extract +
     HKDF-Expand` proof for RFC 9849 §7.2 (e.g., in the ROM or under a related-input KDF-PRF)
     remains explicitly open (`#18408`).
   * Furthermore, the fixed-instance unkeyed `S.hash : List Byte → D` into `[Finite D]` admits a
     constant zero-coin collision finder with probability `1`
     (`exists_const_collisionFinder_succProbability_eq_one`), so genuine CRHF security requires
     keyed `CollisionResistant H` (`echWordKeyedDowngrade_indistinguishable_of_decoupled`).

**Model boundaries for the fixed-instance games:**
* In `echFullDowngradeExperiment`, `outerAAD` is chosen by `M.phase1` before `E.encaps` (unlike
  RFC 9849 §6.1.1, which embeds `enc` into `ClientHelloOuterAAD`); `M` has zero trial-decryption
  oracle queries; and the backend always confirms honest untampered `(r, inner)`.
* `echRejectDowngradeExperiment` omits `(enc, ct)`.
* The downgrade games model only standalone `accept_confirmation` forgery (not `ech_required`,
  `retry_configs`, or TLS 1.3 `Finished`).
* Instantiating `ks` with `HPKESuiteParams.toWordKeySchedule` passes
  `bitsToBytesISO (echInfoOf keys.1)`, appending a `0x80` sentinel byte to byte-aligned
  `echHpkeInfo` (`#18314`).
* The fixed-instance `*_fixedInstance` helpers on singleton `encUnit` or finite `K` certify only
  fixed-instance finite-time fair-coin realizability (a collapsed constant step bound), NOT uniform
  polynomial runtime in a security parameter (tracked in `#18408` / `#5293`; uniform `encUnary`
  certificates for the standalone word-level games live in Section 6).

**Model boundaries for the Section 6 uniform word-level games:**
* Neither `echWordConfirmDowngradeGame` nor `echWordKeyedDowngradeGame` gives `M` the
  HPKE-encrypted `ClientHelloOuter` ciphertext `(enc, ct)` carrying `ClientHelloInner(r)`.
* `echWordConfirmDowngradeGame` enforces fixed lengths `inner.length = innerLen n`,
  `shPreS.length = shLen n`, and `shC.prefixBody.length = shLen n`, so length-changing
  `ServerHello` tampering (e.g., adding or stripping a TLS extension) is rejected as `false` by the
  game guard (and `shLen n = 0` makes the game trivially unwinnable).
* Neither game bridges to `Spec.lean`'s `computeAcceptConfirmation` or `TLS13Core`'s RFC 8446
  `frameHandshakeMessageBytes`: `echWordConfirmDowngradeGame` takes an abstract monolithic
  `confirmPRF` on `inner ++ shPre` (not reduced to HKDF/hash when instantiated with
  `r`-in-transcript), and `echWordKeyedDowngradeGame` hashes `encProd encBits encBits (inner,
  shPre)` under a public random key `hk` (omitting `r`, tracked in `#18408`).
* Both games cover only standalone one-query confirmation-tag unforgeability (no `ech_required`,
  `retry_configs`, `public_name` check, or TLS 1.3 `Finished`) and require super-logarithmically
  growing `tagLen n` via `hTagNeg`, which excludes RFC 9849 §7.2's fixed 8-byte (64-bit) tag.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfScheme.confirmPRF`: `r`-keyed confirmation
  function `(r, (inner, shPre)) ↦ expandConf (extract r) (transcriptHash ...)`.
* `Cslib.Crypto.Protocols.Handshake.ECH.echDowngradeToConfirmPRF`, `echRejectToConfirmPRF`:
  explicit fixed-instance confirmation-PRF reductions for tampered and rejected-ECH games.
* `Cslib.Crypto.Protocols.Handshake.ECH.echDowngradeToCRHF`, `echDowngradeToExtractKDF`,
  `echDowngradeToExpandPRF`, `echRejectToExtractKDF`, `echRejectToExpandPRF`: explicit
  fixed-instance modular CRHF, HKDF-Extract KDF, and HKDF-Expand PRF reductions.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHFullDowngradeMitm`, `echFullDowngradeExperiment`,
  `echFullDowngradeToHpkeAdv`, `echFullDowngradeToMitm`: scoped active MitM model observing an
  HPKE-encrypted `ClientHelloOuter` and an honest backend `ServerHello`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHAcceptConfEncCtx`: fixed-parameter encoding and
  primitive-PPT context for fixed-instance realizability helpers.
* `Cslib.Crypto.Protocols.Handshake.ECH.ECHWordDowngradeMitm`, `ECHWordDowngradeMitm.IsPPT`,
  `echWordConfirmDowngradeGame`, `echWordConfirmDowngradeToPRF`, `echWordKeyedDowngradeGame`,
  `echWordKeyedToCRHF`, `echWordKeyedToExtractKDF`, `echWordKeyedToExpandPRF`: uniform
  `encUnary`-indexed asymptotic word-level downgrade games and reductions.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.ech_acceptConf_dichotomy`: unconditional deterministic
  dichotomy between framed transcript hash collision and fresh-digest confirmation forgery.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_downgrade_confirmPRF_adv_le`,
  `ech_downgrade_confirmPRF_adv_le_fixedBytes8`, `ech_rejectDowngrade_confirmPRF_adv_le`:
  fixed-instance intermediate `accept_confirmation`-forgery reduction lemmas with `2⁻⁶⁴` floor for
  `FixedBytes 8`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_downgrade_crhf_union_le_of_decoupled`,
  `ech_downgrade_modular_adv_le_of_decoupled`,
  `ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled`,
  `ech_rejectDowngrade_modular_adv_le_of_decoupled`,
  `ech_fullDowngrade_modular_adv_le_of_decoupled`: fixed-instance decoupled-transcript modular
  reduction lemmas (not applicable to RFC 9849 §7.2 `r`-embedded `ClientHelloInner`).
* `Cslib.Crypto.Protocols.Handshake.ECH.exists_const_collisionFinder_succProbability_eq_one`:
  pigeonhole refutation showing every unkeyed `ECHAcceptConfScheme` with `[Finite D]` admits a
  constant zero-coin collision finder with probability `1`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_fullDowngrade_adv_le`,
  `ech_fullDowngrade_hpke_adv_le`: fixed-instance intermediate HPKE + `accept_confirmation`
  reduction lemmas.
* Explicit query-count bounds (`isQueryBounded_echDowngradeToConfirmPRF`,
  `isQueryBounded_echRejectToConfirmPRF`, `isQueryBounded_echDowngradeToExpandPRF`,
  `isQueryBounded_echRejectToExpandPRF`, `isQueryBounded_echFullDowngradeToHpkeAdv_choose`,
  `isQueryBounded_echFullDowngradeToHpkeAdv_guess`, `isQueryBounded_echWordConfirmDowngradeToPRF`,
  `isQueryBounded_echWordKeyedToExpandPRF`) and fixed-instance realizability helpers (`#18408` /
  `#5293`).
* `Cslib.Crypto.Protocols.Handshake.ECH.echWordConfirmDowngrade_indistinguishable`,
  `echWordKeyedDowngrade_indistinguishable_of_decoupled`: uniform `encUnary`-indexed asymptotic
  `Game.Indistinguishable` standalone word-level one-query confirmation-tag unforgeability theorems
  for growing tag width with uniform `IsPPT` / `IsOraclePPT` reduction witnesses (the decoupled
  transcript gap against RFC 9849 §7.2 is tracked in `#18408`).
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

/-! ### 2. Fixed-instance confirmation-PRF downgrade lemmas (zero decoupling needed) -/

/-- `ClientHelloInner.random`-keyed `accept_confirmation` function (after RFC 9849 §7.2):
maps `(r, (inner, shPre))` to `S.expandConf (S.extract r) (S.transcriptHash r inner shPre)`.
Note: treating `S.confirmPRF` as a general PRF requires `S.encodeInner r` not to collide across
distinct `inner` values (when two distinct `inner` values satisfy `S.encodeInner r inner₁ =
S.encodeInner r inner₂` for all `r`, they distinguish `confirmPRF` from random with advantage
`1 - (Fintype.card Tag)⁻¹`). -/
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

/-- `echDowngradeToConfirmPRF` issues at most **two** confirmation-PRF oracle queries. -/
theorem isQueryBounded_echDowngradeToConfirmPRF {Inner SHPre Tag St : Type}
    [DecidableEq SHPre] [DecidableEq Tag] (M : ECHDowngradeMitm Inner SHPre Tag St) :
    (echDowngradeToConfirmPRF M).IsQueryBounded 2 := by
  dsimp only [echDowngradeToConfirmPRF]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun ⟨inner, shPreS, st⟩ =>
    (ProbOracleComp.IsQueryBounded.query (inner, shPreS)).bind (m := 1) fun tagS =>
      (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun shC => ?_
  split_ifs
  · exact .pure _ 1
  · exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- `echRejectToConfirmPRF` issues at most **one** confirmation-PRF oracle query. -/
theorem isQueryBounded_echRejectToConfirmPRF {Inner SHPre Tag : Type} [DecidableEq Tag]
    (M : ECHRejectMitm Inner SHPre Tag) :
    (echRejectToConfirmPRF M).IsQueryBounded 1 := by
  dsimp only [echRejectToConfirmPRF]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- **Fixed-instance intermediate `accept_confirmation`-forgery reduction lemma** (a step of
RFC 9849 §§6.1.4, 7.2; falls short of an asymptotic security theorem and models only standalone
`accept_confirmation` verification, not `ech_required`, `retry_configs`, or TLS 1.3 `Finished`):
with zero decoupling assumptions on `ClientHelloInner`, any active MitM's probability of delivering
a modified `ServerHello` accepted by `clientVerifyConf` is bounded by `PRF.advantage S.confirmPRF`
plus `(Fintype.card Tag)⁻¹`. -/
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

/-- **Fixed-instance specialization of `ech_downgrade_confirmPRF_adv_le` to `Tag = FixedBytes 8`**
(RFC 9849 §10.9 `2⁻⁶⁴` false-acceptance floor; inherits the fixed-instance standalone-confirmation
scope of `ech_downgrade_confirmPRF_adv_le`). -/
theorem ech_downgrade_confirmPRF_adv_le_fixedBytes8 {R Inner SHPre K D St : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre]
    (S : ECHAcceptConfScheme R Inner SHPre K D (FixedBytes 8))
    (M : ECHDowngradeMitm Inner SHPre (FixedBytes 8) St) :
    Experiment.succProbability (echDowngradeExperiment S M) ≤
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M) + ((2 : ℝ≥0) ^ 64)⁻¹ := by
  simpa only [card_fixedBytes8_inv] using ech_downgrade_confirmPRF_adv_le S M

/-- **Fixed-instance intermediate rejected-ECH `accept_confirmation`-forgery reduction lemma**
(falls short of an asymptotic security theorem, omits `(enc, ct)`, and models only standalone
`accept_confirmation` verification): without any honest backend confirmation, forging an accepted
tag succeeds with probability at most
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

/-- `echDowngradeToExpandPRF` issues at most **two** `HKDF-Expand` PRF oracle queries. -/
theorem isQueryBounded_echDowngradeToExpandPRF {R Inner SHPre K D Tag St : Type}
    [DecidableEq D] [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHDowngradeMitm Inner SHPre Tag St) :
    (echDowngradeToExpandPRF S r₀ M).IsQueryBounded 2 := by
  dsimp only [echDowngradeToExpandPRF]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ => ?_
  split_ifs
  · exact .pure _ 1
  · exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- `echRejectToExpandPRF` issues at most **one** `HKDF-Expand` PRF oracle query. -/
theorem isQueryBounded_echRejectToExpandPRF {R Inner SHPre K D Tag : Type} [DecidableEq Tag]
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag) :
    (echRejectToExpandPRF S r₀ M).IsQueryBounded 1 := by
  dsimp only [echRejectToExpandPRF]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- **Unkeyed-CRHF pigeonhole refutation:** every fixed unkeyed `ECHAcceptConfScheme` hashing
arbitrary byte lists into a finite digest type `[Finite D]` admits a constant zero-coin finder
satisfying `IsPPTOn encUnit (encProd encByteList encByteList)` that finds a collision in
`echTranscriptCollisionExperiment` with exact probability `1`. Genuine CRHF security therefore
requires a keyed family (`CollisionResistant`, Section 6). -/
theorem exists_const_collisionFinder_succProbability_eq_one {R Inner SHPre K D Tag : Type}
    [Finite D] [DecidableEq D] (S : ECHAcceptConfScheme R Inner SHPre K D Tag) :
    ∃ x y : List Byte,
      IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => pure (x, y)) ∧
      Experiment.succProbability (echTranscriptCollisionExperiment S (pure (x, y))) = 1 := by
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => S.hash (List.replicate k (0 : Byte)))
  have hne : List.replicate i (0 : Byte) ≠ List.replicate j (0 : Byte) := fun h =>
    hij (by simpa only [List.length_replicate] using congrArg List.length h)
  refine ⟨List.replicate i 0, List.replicate j 0, by realize_ppt, ?_⟩
  simp [Experiment.succProbability, echTranscriptCollisionExperiment, Game.succProbability,
    hne, hEq]

/-- **Decoupled-transcript CRHF dichotomy union step (falls short of RFC 9849 §7.2):**
`hDecoupled` is **false** for RFC 9849 §7.2 `ClientHelloInner` (which embeds
`ClientHelloInner.random` verbatim whenever `|R| ≥ 2`); this intermediate step applies only to a
modified transcript omitting `r`, leaving a modular `CRHF + HKDF-Extract + HKDF-Expand` proof for
RFC 9849 §7.2 explicitly open (`#18408`). Any active downgrade either collides under `S.hash`
(`echDowngradeToCRHF`) or triggers the fresh-digest forgery event of `echDowngradeToExtractKDF`. -/
theorem ech_downgrade_crhf_union_le_of_decoupled {R Inner SHPre K D Tag St : Type}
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

/-- **Decoupled-transcript fixed-instance modular reduction lemma (falls short of RFC 9849
§7.2):** `hDecoupled` is **false** for RFC 9849 §7.2 `ClientHelloInner` (which embeds
`ClientHelloInner.random` verbatim whenever `|R| ≥ 2`), so this lemma applies only to a modified
transcript omitting `r` (leaving a modular `CRHF + HKDF-Extract + HKDF-Expand` proof for RFC 9849
§7.2 explicitly open under `#18408`) and is a fixed-instance concrete bound rather than an
asymptotic security theorem. Decomposes standalone `accept_confirmation` forgery into transcript
CRHF, `HKDF-Extract` key derivation (`aux = ()`), `HKDF-Expand` PRF, and `(Fintype.card Tag)⁻¹`.
-/
theorem ech_downgrade_modular_adv_le_of_decoupled {R Inner SHPre K D Tag St : Type}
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
  refine (ech_downgrade_crhf_union_le_of_decoupled S r₀ hDecoupled M).trans ?_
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

/-- **Decoupled-transcript `FixedBytes 8` modular reduction lemma (falls short of RFC 9849
§7.2):** `hDecoupled` is **false** for RFC 9849 §7.2 `ClientHelloInner` (which embeds
`ClientHelloInner.random` verbatim), so this lemma applies only to a modified transcript omitting
`r` (leaving a modular RFC 9849 §7.2 proof open under `#18408`); specializes
`ech_downgrade_modular_adv_le_of_decoupled` to `Tag = FixedBytes 8` (`2⁻⁶⁴` floor). -/
theorem ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled {R Inner SHPre K D St : Type}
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
  simpa only [card_fixedBytes8_inv] using
    ech_downgrade_modular_adv_le_of_decoupled S r₀ hDecoupled M

/-- **Decoupled-transcript rejected-ECH modular reduction lemma (falls short of RFC 9849 §7.2):**
`hDecoupled` is **false** for RFC 9849 §7.2 `ClientHelloInner` (which embeds
`ClientHelloInner.random` verbatim), so this fixed-instance lemma applies only to a modified
transcript omitting `r` (and omits `(enc, ct)`, `ech_required`, and TLS 1.3 `Finished`, leaving a
modular RFC 9849 §7.2 proof open under `#18408`). Decomposes standalone forgery probability into
`HKDF-Extract` KDF + `HKDF-Expand` PRF + `(Fintype.card Tag)⁻¹`. -/
theorem ech_rejectDowngrade_modular_adv_le_of_decoupled {R Inner SHPre K D Tag : Type}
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

/-! ### 4. Scoped HPKE + `accept_confirmation` active-downgrade composition -/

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

/-- **Scoped HPKE + `accept_confirmation` forgery experiment (after RFC 9849 §§6.1, 7.1–7.2):**
the MitM receives an HPKE ciphertext `(enc, ct)` encrypting `encodeInnerBits r inner` and an
honest backend `ServerHello` carrying `accept_confirmation`, and wins iff it delivers a modified
`shC ≠ shS` accepted by `S.clientVerifyConf r inner shC`.

Model boundaries: `outerAAD` is chosen by `M.phase1` before `E.encaps` (unlike RFC 9849 §6.1.1,
which embeds `enc` into `ClientHelloOuterAAD`); `M` has zero trial-decryption oracle queries; the
backend always confirms the untampered honest `(r, inner)` rather than decrypting a MitM-supplied
ciphertext; only standalone `accept_confirmation` forgery is modeled (not `ech_required`,
`retry_configs`, or TLS 1.3 `Finished`); and instantiating `ks` with
`HPKESuiteParams.toWordKeySchedule` appends a `0x80` sentinel via `bitsToBytesISO` (`#18314`). -/
@[expose] noncomputable def echFullDowngradeExperiment {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool)
    (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) : Experiment := do
  let keys ← E.keyGen
  let r ← $ᵗ R
  let (inner, outerAAD, st₁) ← M.phase1 keys.1
  let encOut ← E.encaps keys.1
  let kn := ks encOut.2 (echInfoOf keys.1)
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
    (echInfoOf : List Bool → List Bool)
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
      info := echInfoOf pk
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
    (echInfoOf : List Bool → List Bool) (encodeInnerBits : R → Inner → List Bool)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) : ECHDowngradeMitm Inner SHPre Tag St₂ where
  phase1 := do
    let keys ← E.keyGen
    let rDummy ← $ᵗ R
    let (inner, outerAAD, st₁) ← M.phase1 keys.1
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 (echInfoOf keys.1)
    let ct := aead.encrypt kn.1 (encodeInnerBits rDummy inner) outerAAD kn.2
    let (shPreS, st₂) ← M.phase2 st₁ encOut.1 ct
    return (inner, shPreS, st₂)
  phase2 := M.phase3

/-- `echFullDowngradeToHpkeAdv.choose` issues **zero** Phase-1 decryption oracle queries. -/
theorem isQueryBounded_echFullDowngradeToHpkeAdv_choose {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) (pk : List Bool) :
    ((echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M).choose
      pk).IsQueryBounded 0 := by
  dsimp only [echFullDowngradeToHpkeAdv]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

/-- `echFullDowngradeToHpkeAdv.guess` issues **zero** Phase-2 decryption oracle queries. -/
theorem isQueryBounded_echFullDowngradeToHpkeAdv_guess {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) (st enc ct : List Bool) :
    ((echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M).guess
      st enc ct).IsQueryBounded 0 := by
  dsimp only [echFullDowngradeToHpkeAdv]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

private theorem succProb_echFullDowngrade_le_add_hpke {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [DecidableEq SHPre] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfoOf S encodeInnerBits M) ≤
      Experiment.succProbability
          (echDowngradeExperiment S
            (echFullDowngradeToMitm E ks aead echInfoOf encodeInnerBits M)) +
      Experiment.advantage
        (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid
          (echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M) false)
        (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid
          (echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M) true) := by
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

/-- **Fixed-instance intermediate HPKE + `accept_confirmation` forgery reduction lemma**
(a step after RFC 9849 §§6.1, 7.1–7.2; falls short of an asymptotic security theorem and inherits
the model boundaries of `echFullDowngradeExperiment`, including `outerAAD` chosen before
`E.encaps`, zero trial-decryption queries, untampered backend inputs, standalone
`accept_confirmation` scope, and `#18314` when `ks = HPKESuiteParams.toWordKeySchedule`):
bounds `echFullDowngradeExperiment` success probability by Base-mode HPKE `IND-CCA2` +
`PRF.advantage S.confirmPRF` + `(Fintype.card Tag)⁻¹`. -/
theorem ech_fullDowngrade_adv_le {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [Fintype Inner] [DecidableEq Inner]
    [Fintype SHPre] [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    let B := echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfoOf encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfoOf S encodeInnerBits M) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B false)
          (hpkeBaseIndCca2Experiment E ks aead echEqualLengthValid B true) +
      PRF.advantage S.confirmPRF (echDowngradeToConfirmPRF M') +
      (Fintype.card Tag : ℝ≥0)⁻¹ := by
  intro B M'
  refine ((succProb_echFullDowngrade_le_add_hpke E ks aead echInfoOf S encodeInnerBits hLen
    decR decInner M).trans (add_le_add (ech_downgrade_confirmPRF_adv_le S M') le_rfl)).trans_eq
    (by ring)

/-- **Fixed-instance intermediate reduction lemma expanding `ech_fullDowngrade_adv_le` via
`HPKE.hpkeBase_indCca2_adv_le`** (inherits the fixed-instance scope and model boundaries of
`echFullDowngradeExperiment`): because `echFullDowngradeToHpkeAdv` makes zero Phase-1 queries, the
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
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag)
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
    let B := echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfoOf encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfoOf S encodeInnerBits M) ≤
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
    (isQueryBounded_echFullDowngradeToHpkeAdv_choose echInfoOf S encodeInnerBits decR decInner M)
    (fun _ _ _ => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [NNReal.coe_one, ENNReal.ofReal_one] using PMF.coe_le_one _ true))
    hSSLen hKnCap hKnSupp hPtLen
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hHpke
  exact (ech_fullDowngrade_adv_le E ks aead echInfoOf S encodeInnerBits hLen decR decInner M).trans
    (add_le_add (add_le_add hHpke le_rfl) le_rfl)

/-- **Decoupled-transcript fixed-instance HPKE + modular `accept_confirmation` reduction lemma
(falls short of RFC 9849 §7.2):** `hDecoupled` is **false** for RFC 9849 §7.2 `ClientHelloInner`
(which embeds `ClientHelloInner.random` verbatim), so this lemma applies only to a modified
transcript omitting `r` (leaving a modular RFC 9849 §7.2 proof open under `#18408`), and
`encodeInnerBits` must remain distinct from `S.encodeInner` for the HPKE ciphertext to convey `r`;
also inherits the model boundaries of `echFullDowngradeExperiment`. -/
theorem ech_fullDowngrade_modular_adv_le_of_decoupled {R Inner SHPre K D Tag St₂ : Type}
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D]
    [DecidableEq SHPre] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {encR : R ↪ List Bool} {encInner : Inner ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (S : ECHAcceptConfScheme R Inner SHPre K D Tag) (r₀ : R)
    (hDecoupled : ∀ r₁ r₂ inner, S.encodeInner r₁ inner = S.encodeInner r₂ inner)
    (encodeInnerBits : R → Inner → List Bool)
    (hLen : ∀ r₁ r₂ inner, (encodeInnerBits r₁ inner).length = (encodeInnerBits r₂ inner).length)
    (decR : Decoder encR) (decInner : Decoder encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂) :
    let B := echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M
    let M' := echFullDowngradeToMitm E ks aead echInfoOf encodeInnerBits M
    Experiment.succProbability
        (echFullDowngradeExperiment E ks aead echInfoOf S encodeInnerBits M) ≤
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
  refine ((succProb_echFullDowngrade_le_add_hpke E ks aead echInfoOf S encodeInnerBits hLen
    decR decInner M).trans
    (add_le_add (ech_downgrade_modular_adv_le_of_decoupled S r₀ hDecoupled M') le_rfl)).trans_eq
    (by ring)

/-! ### 5. Fixed-instance finite-time fair-coin realizability helpers -/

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

/-- Fixed-instance finite-time fair-coin realizability helper for `echDowngradeToConfirmPRF` via
`OracleCodec.toWord`: falls short of a uniform security-parameter PPT certificate because the
singleton domain `encUnit` collapses the step bound to a fixed constant for one frozen instance
(tracked in `#18408` / `#5293`; see `isOraclePPT_echWordConfirmDowngradeToPRF` for the uniform
`encUnary` certificate). -/
theorem isOraclePPTOn_echDowngradeToConfirmPRF_fixedInstance [DecidableEq SHPre] [DecidableEq Tag]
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

/-- Fixed-instance finite-time fair-coin realizability helper for `echRejectToConfirmPRF` via
`OracleCodec.toWord`: falls short of a uniform security-parameter PPT certificate because `encUnit`
collapses the step bound to a fixed constant for one frozen instance (tracked in `#18408` /
`#5293`). -/
theorem isOraclePPTOn_echRejectToConfirmPRF_fixedInstance [DecidableEq Tag]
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

/-- Fixed-instance finite-time fair-coin realizability helper for `echDowngradeToCRHF`: falls short
of a uniform security-parameter PPT certificate because `encUnit` collapses the step bound to a
fixed constant for one frozen instance (tracked in `#18408` / `#5293`; see
`isPPT_echWordKeyedToCRHF` for the uniform `encUnary` certificate over keyed `CollisionResistant`).
-/
theorem isPPTOn_echDowngradeToCRHF_fixedInstance {encSt : St ↪ List Bool}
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

/-- Fixed-instance finite-time fair-coin realizability helper for `echDowngradeToExtractKDF`: falls
short of a uniform security-parameter PPT certificate when `K` is finite (`[Fintype K]`), where
`IsPPTOn ctx.encK` collapses to a constant step bound (tracked in `#18408` / `#5293`; see
`isPPT_echWordKeyedToExtractKDF` for the uniform `encUnary` certificate). -/
theorem isPPTOn_echDowngradeToExtractKDF_fixedInstance [DecidableEq D] [DecidableEq Tag]
    {encSt : St ↪ List Bool} (r₀ : R) (M : ECHDowngradeMitm Inner SHPre Tag St)
    (hP1 : IsPPTOn encUnit (encECHPhase1Out ctx.encInner ctx.encSHPre encSt) (fun _ => M.phase1))
    (hP2 : IsPPTOn (encProd encSt (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st, sh) => M.phase2 st sh)) :
    IsPPTOn ctx.encK encBool (echDowngradeToExtractKDF S r₀ M) := by
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echDowngradeToExtractKDF
  realize_ppt

/-- Fixed-instance finite-time fair-coin realizability helper for `echDowngradeToExpandPRF` via
`OracleCodec.toWord`: falls short of a uniform security-parameter PPT certificate because `encUnit`
collapses the step bound to a fixed constant for one frozen instance (tracked in `#18408` / `#5293`;
see `isOraclePPT_echWordKeyedToExpandPRF` for the uniform `encUnary` certificate). -/
theorem isOraclePPTOn_echDowngradeToExpandPRF_fixedInstance [DecidableEq D] [DecidableEq Tag]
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

/-- Fixed-instance finite-time fair-coin realizability helper for `echRejectToExtractKDF`: falls
short of a uniform security-parameter PPT certificate when `K` is finite (`[Fintype K]`), where
`IsPPTOn ctx.encK` collapses to a constant step bound (tracked in `#18408` / `#5293`). -/
theorem isPPTOn_echRejectToExtractKDF_fixedInstance [DecidableEq Tag] (r₀ : R)
    (M : ECHRejectMitm Inner SHPre Tag)
    (hForge : IsPPTOn encUnit
      (encProd ctx.encInner (encECHServerHello ctx.encSHPre ctx.encTag)) (fun _ => M.forge)) :
    IsPPTOn ctx.encK encBool (echRejectToExtractKDF S r₀ M) := by
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echRejectToExtractKDF
  realize_ppt

/-- Fixed-instance finite-time fair-coin realizability helper for `echRejectToExpandPRF` via
`OracleCodec.toWord`: falls short of a uniform security-parameter PPT certificate because `encUnit`
collapses the step bound to a fixed constant for one frozen instance (tracked in `#18408` /
`#5293`). -/
theorem isOraclePPTOn_echRejectToExpandPRF_fixedInstance [DecidableEq Tag] (r₀ : R)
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

/-- Dynamic-input oracle-PPT helper for `echFullDowngradeToHpkeAdv.choose` (bounds runtime
polynomially in the bit-string public key `pk` while holding fixed scheme parameters constant). -/
theorem isOraclePPTOn_echFullDowngradeToHpkeAdv_choose [DecidableEq SHPre] [DecidableEq Tag]
    (echInfoOf : List Bool → List Bool)
    (hEchInfo : ComputableInPolyTime echInfoOf encBits encBits)
    (encodeInnerBits : R → Inner → List Bool)
    (hEncInnerBits : ComputableInPolyTime (fun (r, i) => encodeInnerBits r i)
      (encProd ctx.encR ctx.encInner) encBits)
    (decR : Decoder ctx.encR) (decInner : Decoder ctx.encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂)
    (hP1 : IsPPTOn encBits (encProd ctx.encInner (encProd encBits encBits)) M.phase1) :
    IsOraclePPTOn encBits encHPKEBaseChoice
      (echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M).choose := by
  have := ctx.hUnifR
  unfold echFullDowngradeToHpkeAdv
  realize_ppt

/-- Dynamic-input oracle-PPT helper for `echFullDowngradeToHpkeAdv.guess` (bounds runtime
polynomially in `(st, enc, ct)` while holding fixed scheme parameters constant). -/
theorem isOraclePPTOn_echFullDowngradeToHpkeAdv_guess [DecidableEq SHPre] [DecidableEq Tag]
    {encSt₂ : St₂ ↪ List Bool}
    (echInfoOf : List Bool → List Bool) (encodeInnerBits : R → Inner → List Bool)
    (decR : Decoder ctx.encR) (decInner : Decoder ctx.encInner)
    (M : ECHFullDowngradeMitm Inner SHPre Tag St₂)
    (hP2 : IsPPTOn encTripleBits
      (encProd ctx.encSHPre encSt₂) (fun (st₁, enc, ct) => M.phase2 st₁ enc ct))
    (hP3 : IsPPTOn (encProd encSt₂ (encECHServerHello ctx.encSHPre ctx.encTag))
      (encECHServerHello ctx.encSHPre ctx.encTag) (fun (st₂, sh) => M.phase3 st₂ sh)) :
    IsOraclePPTOn encTripleBits encBool
      (fun (st, enc, ct) =>
        (echFullDowngradeToHpkeAdv echInfoOf S encodeInnerBits decR decInner M).guess
          st enc ct) := by
  have := ctx.hExtract
  have := ctx.hExpandConf
  have := ctx.hTranscriptHash
  unfold echFullDowngradeToHpkeAdv ECHAcceptConfScheme.backendConfirm
    ECHAcceptConfScheme.clientVerifyConf
  realize_ppt

/-- Fixed-instance finite-time fair-coin realizability helper for `echFullDowngradeToMitm.phase1`:
falls short of a uniform security-parameter PPT certificate because `encUnit` collapses the step
bound to a fixed constant for one frozen instance (tracked in `#18408` / `#5293`). -/
theorem isPPTOn_echFullDowngradeToMitm_phase1_fixedInstance {encSt₂ : St₂ ↪ List Bool}
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool)
    (hEchInfo : ComputableInPolyTime echInfoOf encBits encBits)
    (encodeInnerBits : R → Inner → List Bool)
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
      (fun _ => (echFullDowngradeToMitm E ks aead echInfoOf encodeInnerBits M).phase1) := by
  have := ctx.hUnifR
  unfold echFullDowngradeToMitm
  realize_ppt

end DowngradeCerts

/-! ### 6. Standalone word-level one-query confirmation-tag unforgeability -/

/-- Uniform asymptotic active MitM adversary against word-level ECH `accept_confirmation`
downgrade detection, receiving the unary security parameter `1^n` and public parameter `pub`
(a keyed hash key `hk` in the keyed-CRHF game, or `[]` in the direct confirmation-PRF game). -/
structure ECHWordDowngradeMitm where
  /-- Phase 1: given `(1^n, pub)`, choose `(inner, shPreS, st)`. -/
  phase1 : ℕ → List Bool → ProbComp (List Bool × List Bool × List Bool)
  /-- Phase 2: given `(1^n, st, shS)`, deliver candidate `shC` to the client. -/
  phase2 : ℕ → List Bool → ECHServerHello (List Bool) (List Bool) →
    ProbComp (ECHServerHello (List Bool) (List Bool))

/-- Uniform strict-PPT admissibility for `ECHWordDowngradeMitm`: one machine per stage reading
the unary security parameter `encUnary` and complete encoded stage inputs across all `n`. -/
@[expose] def ECHWordDowngradeMitm.IsPPT (M : ECHWordDowngradeMitm) : Prop :=
  Probability.IsPPT (encECHPhase1Out encBits encBits encBits) M.phase1 ∧
  IsPPTOn (encProd encUnary (encProd encBits (encECHServerHello encBits encBits)))
    (encECHServerHello encBits encBits) (fun p => M.phase2 p.1 p.2.1 p.2.2)

private theorem succProb_wordPrfIdeal_twoQuery_le {S₁ : Type} (inLen tagLen : ℕ → ℕ)
    (step1 : ℕ → ProbComp (List Bool × List Bool × List Bool × S₁))
    (step2 : ℕ → List Bool → List Bool → List Bool → S₁ →
      ProbComp (ECHServerHello (List Bool) (List Bool)))
    (cond1 : ℕ → List Bool → List Bool → S₁ → Bool)
    (q1 : ℕ → List Bool → List Bool → S₁ → List Bool)
    (cond2 : ℕ → List Bool → List Bool → S₁ → ECHServerHello (List Bool) (List Bool) → Bool)
    (q2 : ℕ → List Bool → S₁ → ECHServerHello (List Bool) (List Bool) → List Bool)
    (hq1 : ∀ n inner shPreS st aux,
      (inner, shPreS, st, aux) ∈ (ProbComp.eval (step1 n)).support →
      cond1 n inner shPreS aux = true → (q1 n inner shPreS aux).length = inLen n)
    (hq2 : ∀ n inner shPreS st aux shC,
      (inner, shPreS, st, aux) ∈ (ProbComp.eval (step1 n)).support →
      cond1 n inner shPreS aux = true → cond2 n inner shPreS aux shC = true →
      (q2 n inner aux shC).length = inLen n ∧ q2 n inner aux shC ≠ q1 n inner shPreS aux)
    (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame inLen tagLen (fun m _ => do
      let (inner, shPreS, st, aux) ← ProbOracleComp.sample (step1 m)
      if cond1 m inner shPreS aux then
        let tagS ← List.take (tagLen m) <$> ProbOracleComp.query ((), q1 m inner shPreS aux)
        let shC ← ProbOracleComp.sample (step2 m st shPreS tagS aux)
        if cond2 m inner shPreS aux shC then
          let tagC ← List.take (tagLen m) <$> ProbOracleComp.query ((), q2 m inner aux shC)
          return decide (shC.tailTag = tagC)
        else
          return false
      else
        return false) n)) ≤
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  classical
  rw [prfIdealGame_eq_lazy]
  have hcard :
      (Fintype.card (BitString (tagLen n)) : ENNReal)⁻¹ = ((2 : ENNReal) ^ tagLen n)⁻¹ := by
    simp [BitString]
  have htake (b : BitString (tagLen n)) : List.take (tagLen n) (List.ofFn b) = List.ofFn b :=
    List.take_of_length_le (by simp)
  refine (fun {g : Game} (hle : g true ≤ ((2 : ENNReal) ^ tagLen n)⁻¹) =>
    (by ennreal_to_nnreal [Game.succProbability] using hle : Game.succProbability g ≤ _)) ?_
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, runWith_norm, pmf_norm,
    PMF.map_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨inner, shPreS, st, aux⟩ hmem => ?_
  cases hc1 : cond1 n inner shPreS aux
  · simp [runWith_norm]
  · have hl1 := hq1 n inner shPreS st aux hmem hc1
    simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      lazyRandomFunctionOracle, randomFunctionQuery, hl1, RandomOracle.answer,
      runWith_norm, pmf_norm, PMF.map_bind, Function.comp_def]
    refine Probability.PMF.bind_apply_le_on_support _ fun tagS _ =>
      Probability.PMF.bind_apply_le_on_support _ fun shC _ => ?_
    cases hc2 : cond2 n inner shPreS aux shC
    · simp [runWith_norm]
    · obtain ⟨hl2, hne⟩ := hq2 n inner shPreS st aux shC hmem hc1 hc2
      have hneB : BitString.ofList (inLen n) (q2 n inner aux shC) ≠
          BitString.ofList (inLen n) (q1 n inner shPreS aux) := fun heq =>
        hne ((BitString.ofFn_ofList hl2).symm.trans
          ((congrArg List.ofFn heq).trans (BitString.ofFn_ofList hl1)))
      simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hl2,
        RandomOracle.answer, Function.update_of_ne hneB, runWith_norm, pmf_norm, PMF.map_bind,
        htake]
      rw [← hcard]
      exact Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb => by
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at ha hb
        exact List.ofFn_injective (ha.symm.trans hb)

/-- **Standalone word-level one-query confirmation-tag unforgeability game (direct `r`-keyed
abstract PRF, after RFC 9849 §7.2):** draws `r ← {0, 1}^n`, runs `M.phase1 n []`, checks fixed
width validity `inner.length = innerLen n ∧ shPreS.length = shLen n`, issues one honest
confirmation tag `confirmPRF r (inner ++ shPreS)`, runs `M.phase2`, and accepts iff `M` delivers
a modified `shC ≠ shS` of fixed prefix length `shLen n` whose tail tag matches
`confirmPRF r (inner ++ shC.prefixBody)`.

Model boundaries: omits the HPKE-encrypted `ClientHelloOuter` ciphertext `(enc, ct)`, `Spec.lean`'s
`computeAcceptConfirmation` / RFC 8446 `frameHandshakeMessageBytes` framing (treating `confirmPRF`
as an abstract monolithic PRF on `inner ++ shPre`), and `ech_required` / `retry_configs` /
`public_name` / TLS 1.3 `Finished`; rejects length-changing `ServerHello` tampering via the fixed
`shLen n` guard (and is trivially unwinnable when `shLen n = 0`). -/
@[expose] noncomputable def echWordConfirmDowngradeGame (innerLen shLen : ℕ → ℕ)
    (confirmPRF : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) (n : ℕ) : Experiment := do
  let r ← BitString.sampleList n
  let (inner, shPreS, st) ← M.phase1 n []
  if inner.length = innerLen n ∧ shPreS.length = shLen n then
    let shS : ECHServerHello (List Bool) (List Bool) :=
      ⟨shPreS, confirmPRF r (inner ++ shPreS)⟩
    let shC ← M.phase2 n st shS
    return decide (shC.prefixBody.length = shLen n ∧ shC ≠ shS ∧
      shC.tailTag = confirmPRF r (inner ++ shC.prefixBody))
  else
    return false

/-- **Uniform `encUnary`-indexed confirmation-PRF reduction (`OracleDistinguisher`):**
makes at most `2` adaptive queries, deriving the reply cap dynamically from
`(confirmPRF (List.replicate n false) (inner ++ shPreS)).length` and aborting on empty replies so
that neither `innerLen` nor `shLen` needs to be computable in polynomial time. -/
@[expose] noncomputable def echWordConfirmDowngradeToPRF
    (confirmPRF : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) : OracleDistinguisher :=
  fun n _ => do
    let (inner, shPreS, st) ← ProbOracleComp.sample (M.phase1 n [])
    let q1 := inner ++ shPreS
    let cap := (confirmPRF (List.replicate n false) q1).length
    let tagS ← List.take cap <$> ProbOracleComp.query ((), q1)
    if tagS.isEmpty then
      return false
    else
      let shC ← ProbOracleComp.sample (M.phase2 n st ⟨shPreS, tagS⟩)
      if shC.prefixBody.length = shPreS.length ∧ shC.prefixBody ≠ shPreS then
        let tagC ← List.take cap <$> ProbOracleComp.query ((), inner ++ shC.prefixBody)
        return decide (shC.tailTag = tagC)
      else
        return false

/-- `echWordConfirmDowngradeToPRF` issues at most **two** PRF oracle queries at every `(n, aux)`.
-/
theorem isQueryBounded_echWordConfirmDowngradeToPRF
    (confirmPRF : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) (n : ℕ) (aux : List Bool) :
    (echWordConfirmDowngradeToPRF confirmPRF M n aux).IsQueryBounded 2 := by
  dsimp only [echWordConfirmDowngradeToPRF]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind (m := 1) fun _ => ?_
  split_ifs
  · exact .pure _ 1
  · refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ => ?_
    split_ifs
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind (m := 0) fun _ => .pure _ 0
    · exact .pure _ 1

/-- **Uniform strict oracle-PPT certificate for `echWordConfirmDowngradeToPRF`** across all
security parameters `n` (via `encUnary`), requiring only poly-time `confirmPRF` and `M.IsPPT`. -/
theorem isOraclePPT_echWordConfirmDowngradeToPRF
    {confirmPRF : List Bool → List Bool → List Bool} {M : ECHWordDowngradeMitm}
    (hConfirm : ComputableInPolyTime (fun p : List Bool × List Bool => confirmPRF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hM : M.IsPPT) :
    IsOraclePPT encBool (echWordConfirmDowngradeToPRF confirmPRF M) := by
  have := hM.1.on
  have := hM.2
  unfold echWordConfirmDowngradeToPRF
  realize_ppt

/-- Per-parameter concrete bound for `echWordConfirmDowngradeGame` via `prfRealGame` /
`prfIdealGame` plus `2^(-tagLen n)`. -/
theorem succProbability_echWordConfirmDowngrade_le {innerLen shLen tagLen : ℕ → ℕ}
    {confirmPRF : List Bool → List Bool → List Bool}
    (hLen : ∀ key query, query.length = innerLen key.length + shLen key.length →
      (confirmPRF key query).length = tagLen key.length)
    (M : ECHWordDowngradeMitm) (n : ℕ) :
    Experiment.succProbability (echWordConfirmDowngradeGame innerLen shLen confirmPRF M n) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => innerLen m + shLen m) confirmPRF
          (echWordConfirmDowngradeToPRF confirmPRF M) n))
        (ProbComp.eval (prfIdealGame (fun m => innerLen m + shLen m) tagLen
          (echWordConfirmDowngradeToPRF confirmPRF M) n)) +
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  by_cases hTag : tagLen n = 0
  · rw [Experiment.succProbability, hTag, pow_zero, inv_one]
    exact (Game.succProbability_le_one _).trans (le_add_of_nonneg_left zero_le)
  let inLen (m : ℕ) := innerLen m + shLen m
  let red := echWordConfirmDowngradeToPRF confirmPRF M
  have hOut (k q : List Bool) (hk : k.length = n) (hq : q.length = inLen n) :
      (confirmPRF k q).length = tagLen n := by
    simpa only [hk] using hLen k q (by simpa only [hk] using hq)
  have hne {l : List Bool} (hl : l.length = tagLen n) : l.isEmpty = false := by cases l <;> simp_all
  have hreal : Game.succProbability
        (ProbComp.eval (echWordConfirmDowngradeGame innerLen shLen confirmPRF M n)) ≤
      Game.succProbability (ProbComp.eval (prfRealGame inLen confirmPRF red n)) := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [prfRealGame, red, echWordConfirmDowngradeToPRF, echWordConfirmDowngradeGame,
      runWith_norm, pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun r hr => ?_
    have hrLen := BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList n ▸ hr)
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨inner, shPreS, st⟩ _ => ?_
    dsimp only
    by_cases h1 : inner.length = innerLen n ∧ shPreS.length = shLen n
    · have hq1 : (inner ++ shPreS).length = inLen n := by simp [inLen, h1.1, h1.2]
      have ht1 := hOut r (inner ++ shPreS) hrLen hq1
      simp only [ite_eq_left h1, prfOracle, hq1, ↓reduceIte, hOut _ _ List.length_replicate hq1,
        List.take_of_length_le ht1.le, hne ht1, Bool.false_eq_true, runWith_norm, pmf_norm]
      refine le_of_eq (congrArg (fun g : Game => g true) ?_)
      peel_binds shC
      rcases shC with ⟨pre, tag⟩
      split_ifs with h2
      · have hq2 : (inner ++ pre).length = inLen n := by simp [inLen, h1.1, h1.2, h2.1]
        simp [hq2, List.take_of_length_le (hOut r _ hrLen hq2).le, h1.2, h2.1, h2.2, runWith_norm]
      · simp only [runWith_norm]
        exact congrArg PMF.pure (decide_eq_false fun ⟨hl, hne', htag⟩ =>
          h2 ⟨hl.trans h1.2.symm, fun hp => hne' (by cases hp; simp [htag])⟩)
    · simp [h1]
  have hideal : Game.succProbability (ProbComp.eval (prfIdealGame inLen tagLen red n)) ≤
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
    refine (le_of_eq (congrArg Game.succProbability ?_)).trans
      (succProb_wordPrfIdeal_twoQuery_le (S₁ := Unit) inLen tagLen
        (fun m => (fun (i, s, st) => (i, s, st, ())) <$> M.phase1 m [])
        (fun m st s t _ => M.phase2 m st ⟨s, t⟩)
        (fun m i s _ => decide ((i ++ s).length = inLen m)) (fun _ i s _ => i ++ s)
        (fun _ _ s _ shC => decide (shC.prefixBody.length = s.length ∧ shC.prefixBody ≠ s))
        (fun _ i _ shC => i ++ shC.prefixBody) (fun _ _ _ _ _ _ h => of_decide_eq_true h)
        (fun _ i s _ _ shC _ h1 h2 => by
          simp only [decide_eq_true_eq, List.length_append] at h1 h2 ⊢
          exact ⟨by omega, fun heq => h2.2 (List.append_cancel_left heq)⟩) n)
    simp only [prfIdealGame, red, echWordConfirmDowngradeToPRF, decide_eq_true_eq, runWith_norm,
      pmf_norm]
    peel_binds table p₁
    rcases p₁ with ⟨inner, shPreS, st⟩
    by_cases hq1 : (inner ++ shPreS).length = inLen n
    · have htake (b : BitString (tagLen n)) := List.take_of_length_le (List.length_ofFn (f := b)).le
      simp only [randomFunctionOracle, hq1, ↓reduceIte, hOut _ _ List.length_replicate hq1, htake,
        hne List.length_ofFn, Bool.false_eq_true, runWith_norm, pmf_norm]
    · simp only [randomFunctionOracle, hq1, ↓reduceIte, List.take_nil, List.isEmpty_nil,
        runWith_norm]
  refine hreal.trans (le_trans ?_ (add_le_add le_rfl hideal))
  simpa only [Game.advantage_pure_false] using Game.advantage_triangle _ _ (PMF.pure false)

/-- **Standalone word-level one-query confirmation-tag unforgeability (abstract `r`-keyed
`confirmPRF`, growing tag width):** under `PseudorandomFunctionOver` for `confirmPRF` and
negligible guessing floor `2^(-tagLen n)`, every uniform strict-PPT `ECHWordDowngradeMitm`
succeeds with negligible probability in `echWordConfirmDowngradeGame`.

Model boundaries: standalone one-query confirmation-tag unforgeability only (omits `(enc, ct)`,
`Spec.lean`'s `computeAcceptConfirmation` / RFC 8446 framing, and `ech_required` / `retry_configs`
/ `public_name` / TLS 1.3 `Finished`); treats `confirmPRF` as an abstract monolithic PRF on
`inner ++ shPre`; restricts `ServerHello` prefixes to fixed length `shLen n` (rejecting
length-changing tampering, with `shLen n = 0` trivially unwinnable); and requires growing
`tagLen n` via `hTagNeg` (excluding RFC 9849 §7.2's fixed 8-byte / 64-bit tag). -/
theorem echWordConfirmDowngrade_indistinguishable {innerLen shLen tagLen : ℕ → ℕ}
    {confirmPRF : List Bool → List Bool → List Bool}
    (hPRF : PseudorandomFunctionOver (fun n => innerLen n + shLen n) tagLen confirmPRF)
    (hTagNeg : Negligible fun n => ((2 : ℝ≥0) ^ tagLen n)⁻¹) :
    Game.Indistinguishable
      (fun M n => ProbComp.eval (echWordConfirmDowngradeGame innerLen shLen confirmPRF M n))
      (fun _ _ => PMF.pure false)
      ECHWordDowngradeMitm.IsPPT := by
  refine Game.Indistinguishable.of_negligible_succProbability fun M hM => ?_
  have hPrfNeg := hPRF.secure (echWordConfirmDowngradeToPRF confirmPRF M)
    (isOraclePPT_echWordConfirmDowngradeToPRF hPRF.polyTime hM)
  negligible using fun n => succProbability_echWordConfirmDowngrade_le hPRF.length_eq M n

/-- **Standalone word-level one-query decoupled-transcript confirmation-tag game (falls short of
RFC 9849 §7.2, tracked in `#18408`):** draws a public hash key `hk ← {0, 1}^n` and secret
`r ← {0, 1}^n`, hashes `encProd encBits encBits (inner, shPre)` (omitting `r`, unlike RFC 9849
§7.2 `ClientHelloInner(r)`), derives `prk := extract r`, and computes tags via
`expandConf prk (H hk (encProd encBits encBits (inner, shPre)))`.

Model boundaries: standalone one-query confirmation-tag unforgeability only; omits `(enc, ct)`,
`Spec.lean`'s `computeAcceptConfirmation` / RFC 8446 `frameHandshakeMessageBytes` framing,
`ClientHelloInner.random` in the hashed transcript (`#18408`), and `ech_required` / `retry_configs`
/ `public_name` / TLS 1.3 `Finished`. -/
@[expose] noncomputable def echWordKeyedDowngradeGame
    (H : List Bool → List Bool → List Bool)
    (extract : List Bool → List Bool)
    (expandConf : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) (n : ℕ) : Experiment := do
  let hk ← BitString.sampleList n
  let r ← BitString.sampleList n
  let (inner, shPreS, st) ← M.phase1 n hk
  let shS : ECHServerHello (List Bool) (List Bool) :=
    ⟨shPreS, expandConf (extract r) (H hk (encProd encBits encBits (inner, shPreS)))⟩
  let shC ← M.phase2 n st shS
  return decide (shC ≠ shS ∧
    shC.tailTag = expandConf (extract r) (H hk (encProd encBits encBits (inner, shC.prefixBody))))

/-- **Uniform `encUnary`-indexed keyed-CRHF collision finder (`CollisionFinder`):**
given `(1^n, hk)`, samples a uniform `prk ← {0, 1}^n` (after the KDF hop), runs one session of
`echWordKeyedDowngradeGame` under `prk`, and outputs the two framed transcript words. -/
@[expose] noncomputable def echWordKeyedToCRHF
    (H : List Bool → List Bool → List Bool)
    (expandConf : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) : CollisionFinder :=
  fun n hk => do
    let prk ← BitString.sampleList n
    let (inner, shPreS, st) ← M.phase1 n hk
    let shS : ECHServerHello (List Bool) (List Bool) :=
      ⟨shPreS, expandConf prk (H hk (encProd encBits encBits (inner, shPreS)))⟩
    let shC ← M.phase2 n st shS
    return (encProd encBits encBits (inner, shC.prefixBody),
      encProd encBits encBits (inner, shPreS))

/-- **Uniform `encUnary`-indexed `HKDF-Extract` KDF distinguisher** for
`echWordKeyedDowngradeGame`: runs the full standalone confirmation-tag forgery check under the
supplied candidate key `prk`, replacing `extract r` with uniform `prk ← {0, 1}^n` before splitting
on keyed-hash collisions. -/
@[expose] noncomputable def echWordKeyedToExtractKDF
    (H : List Bool → List Bool → List Bool)
    (expandConf : List Bool → List Bool → List Bool)
    (M : ECHWordDowngradeMitm) : KeyDerivation.Distinguisher Unit (List Bool) :=
  fun n _ prk => do
    let hk ← BitString.sampleList n
    let (inner, shPreS, st) ← M.phase1 n hk
    let shS : ECHServerHello (List Bool) (List Bool) :=
      ⟨shPreS, expandConf prk (H hk (encProd encBits encBits (inner, shPreS)))⟩
    let shC ← M.phase2 n st shS
    return decide (shC ≠ shS ∧
      shC.tailTag = expandConf prk (H hk (encProd encBits encBits (inner, shC.prefixBody))))

/-- **Uniform `encUnary`-indexed `HKDF-Expand` PRF distinguisher (`OracleDistinguisher`)** for
`echWordKeyedDowngradeGame` (issues at most `2` queries, whose width is `digestLen n` under
`hHLen`). -/
@[expose] noncomputable def echWordKeyedToExpandPRF
    (H : List Bool → List Bool → List Bool) (tagLen : ℕ → ℕ)
    (M : ECHWordDowngradeMitm) : OracleDistinguisher :=
  fun n _ => do
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let (inner, shPreS, st) ← ProbOracleComp.sample (M.phase1 n hk)
    let thS := H hk (encProd encBits encBits (inner, shPreS))
    let tagS ← List.take (tagLen n) <$> ProbOracleComp.query ((), thS)
    let shC ← ProbOracleComp.sample (M.phase2 n st ⟨shPreS, tagS⟩)
    let thC := H hk (encProd encBits encBits (inner, shC.prefixBody))
    if thC == thS then
      return false
    else
      let tagC ← List.take (tagLen n) <$> ProbOracleComp.query ((), thC)
      return decide (shC.tailTag = tagC)

/-- `echWordKeyedToExpandPRF` issues at most **two** PRF oracle queries at every `(n, aux)`. -/
theorem isQueryBounded_echWordKeyedToExpandPRF (H : List Bool → List Bool → List Bool)
    (tagLen : ℕ → ℕ) (M : ECHWordDowngradeMitm) (n : ℕ) (aux : List Bool) :
    (echWordKeyedToExpandPRF H tagLen M n aux).IsQueryBounded 2 := by
  dsimp only [echWordKeyedToExpandPRF]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun _ =>
    (ProbOracleComp.IsQueryBounded.sample _).bind (m := 2) fun _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind (m := 1) fun _ =>
          (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ => ?_
  split_ifs
  · exact .pure _ 1
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind (m := 0) fun _ => .pure _ 0

/-- **Uniform strict-PPT certificate for `echWordKeyedToCRHF`** across all `n` (via `encUnary`).
-/
theorem isPPT_echWordKeyedToCRHF {H : List Bool → List Bool → List Bool}
    {expandConf : List Bool → List Bool → List Bool} {M : ECHWordDowngradeMitm}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expandConf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hM : M.IsPPT) :
    IsPPT (encProd encBits encBits) (echWordKeyedToCRHF H expandConf M) := by
  have := hM.1.on
  have := hM.2
  unfold echWordKeyedToCRHF
  realize_ppt

/-- **Uniform strict-PPT certificate for `echWordKeyedToExtractKDF`** across all `n` (via
`encUnary`). -/
theorem isPPT_echWordKeyedToExtractKDF {H : List Bool → List Bool → List Bool}
    {expandConf : List Bool → List Bool → List Bool} {M : ECHWordDowngradeMitm}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expandConf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hM : M.IsPPT) :
    KeyDerivation.Distinguisher.IsPPT encUnit encBits
      (echWordKeyedToExtractKDF H expandConf M) := by
  have := hM.1.on
  have := hM.2
  unfold KeyDerivation.Distinguisher.IsPPT echWordKeyedToExtractKDF
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `echWordKeyedToExpandPRF`** across all `n` (via
`encUnary`). -/
theorem isOraclePPT_echWordKeyedToExpandPRF {H : List Bool → List Bool → List Bool}
    {tagLen : ℕ → ℕ} {M : ECHWordDowngradeMitm}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hTagLen : ComputableInPolyTime tagLen encUnary encUnary)
    (hM : M.IsPPT) :
    IsOraclePPT encBool (echWordKeyedToExpandPRF H tagLen M) := by
  have := hM.1.on
  have := hM.2
  unfold echWordKeyedToExpandPRF
  realize_ppt

/-- **Per-parameter concrete bound for standalone decoupled-transcript keyed-hash
`echWordKeyedDowngradeGame` (falls short of RFC 9849 §7.2, tracked in `#18408`):** combines
`Game.advantage (KeyDerivation.realGame ...) (KeyDerivation.idealGame ...)`, `collisionGame`,
`prfRealGame`/`prfIdealGame`, and `2^(-tagLen n)` by ordering the KDF hop before the CRHF split. -/
theorem succProbability_echWordKeyedDowngrade_le_of_decoupled {digestLen tagLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool} {extract : List Bool → List Bool}
    {expandConf : List Bool → List Bool → List Bool}
    (hHLen : ∀ hk m, (H hk m).length = digestLen hk.length)
    (hExpLen : ∀ key q, q.length = digestLen key.length →
      (expandConf key q).length = tagLen key.length)
    (M : ECHWordDowngradeMitm) (n : ℕ) :
    Experiment.succProbability (echWordKeyedDowngradeGame H extract expandConf M n) ≤
      Game.advantage
        (KeyDerivation.realGame (fun m => ProbComp.eval (BitString.sampleList m)) (fun _ => ())
          extract (echWordKeyedToExtractKDF H expandConf M) n)
        (KeyDerivation.idealGame (fun m => ProbComp.eval (BitString.sampleList m)) (fun _ => ())
          (fun m => ProbComp.eval (BitString.sampleList m))
          (echWordKeyedToExtractKDF H expandConf M) n) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (echWordKeyedToCRHF H expandConf M) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame digestLen expandConf
          (echWordKeyedToExpandPRF H tagLen M) n))
        (ProbComp.eval (prfIdealGame digestLen tagLen
          (echWordKeyedToExpandPRF H tagLen M) n)) +
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  let th (hk i s : List Bool) := H hk (encProd encBits encBits (i, s))
  have hTri {g₁ g₂ : Game} : g₁.succProbability ≤ g₁.advantage g₂ + g₂.succProbability :=
    (Game.succProbability_le_add_of_advantage_le le_rfl).trans_eq (add_comm _ _)
  have hSampleLen {m : ℕ} {x} (hx : x ∈ (ProbComp.eval (BitString.sampleList m)).support) :=
    BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList m ▸ hx)
  rw [Experiment.succProbability, add_assoc, add_assoc]
  refine ((le_of_eq (congrArg Game.succProbability ?_)).trans hTri).trans
    (add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl (hTri.trans (add_le_add le_rfl ?_)))))
  · simp only [echWordKeyedDowngradeGame, KeyDerivation.realGame, KeyDerivation.realOutput,
      echWordKeyedToExtractKDF, pmf_norm]
    rw [PMF.bind_comm]
  · refine (fun {g g₁ g₂ : Game} (hle : g true ≤ g₁ true + g₂ true) =>
      (by ennreal_to_nnreal [Game.succProbability] using hle :
        g.succProbability ≤ g₁.succProbability + g₂.succProbability)) ?_
    simp only [KeyDerivation.idealGame, KeyDerivation.idealOutput, PMF.bind_const,
      echWordKeyedToExtractKDF, collisionGame, echWordKeyedToCRHF, prfRealGame,
      echWordKeyedToExpandPRF, runWith_norm, pmf_norm]
    conv_rhs => lhs; rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun prk hprk =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun hk hhk => ?_
    have hH' (m : List Bool) : (H hk m).length = digestLen n := by rw [hHLen, hSampleLen hhk]
    have hE' (m : List Bool) : (expandConf prk (H hk m)).length = tagLen n := by
      rw [hExpLen _ _ (by rw [hH', hSampleLen hprk]), hSampleLen hprk]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun ⟨i, s, st⟩ _ => ?_
    simp only [prfOracle, hH', ↓reduceIte, List.take_of_length_le (hE' _).le, runWith_norm,
      pmf_norm]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun shC _ => ?_
    by_cases hwin : shC ≠ ⟨s, expandConf prk (H hk (encProd encBits encBits (i, s)))⟩ ∧
        shC.tailTag = expandConf prk (H hk (encProd encBits encBits (i, shC.prefixBody)))
    · by_cases hh : H hk (encProd encBits encBits (i, shC.prefixBody)) =
          H hk (encProd encBits encBits (i, s))
      · refine le_add_of_le_of_nonneg (le_of_eq (congrArg (fun b => PMF.pure b true) ?_)) zero_le
        rw [decide_eq_true hwin, eq_comm, isCollision_eq_true_iff]
        refine ⟨rfl, rfl, fun heq => hwin.1 ?_, hh⟩
        rcases shC with ⟨pre, tag⟩
        cases (Prod.mk.inj ((encProd encBits encBits).injective heq)).2
        simpa only [ECHServerHello.mk.injEq, true_and] using hwin.2
      · refine le_add_of_nonneg_of_le zero_le (le_of_eq ?_)
        simp only [hwin.2, and_true, decide_eq_true hwin.1, beq_eq_false_iff_ne.mpr hh,
          Bool.false_eq_true, ↓reduceIte, hH', List.take_of_length_le (hE' _).le, decide_true,
          runWith_norm, pmf_norm]
    · simp only [decide_eq_false hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · let step1 (m : ℕ) :=
      BitString.sampleList m >>= fun hk => (fun p => (p.1, p.2.1, p.2.2, hk)) <$> M.phase1 m hk
    have hhkLen {m i s st hk} (h : (i, s, st, hk) ∈ (ProbComp.eval (step1 m)).support) :
        hk.length = m := by
      supp_cases h [step1]
      exact hSampleLen ‹_›
    refine (le_of_eq (congrArg Game.succProbability ?_)).trans
      (succProb_wordPrfIdeal_twoQuery_le (S₁ := List Bool) digestLen tagLen step1
        (fun m st s t _ => M.phase2 m st ⟨s, t⟩) (fun _ _ _ _ => true)
        (fun _ i s hk => th hk i s) (fun _ i s hk shC => !(th hk i shC.prefixBody == th hk i s))
        (fun _ i hk shC => th hk i shC.prefixBody) (fun _ _ _ _ _ h _ => by rw [hHLen, hhkLen h])
        (fun _ _ _ _ _ _ h _ h2 => ⟨by rw [hHLen, hhkLen h],
          by simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using h2⟩) n)
    simp only [prfIdealGame, echWordKeyedToExpandPRF, step1, th, ↓reduceIte, Bool.not_eq_true',
      runWith_norm, pmf_norm]
    peel_binds table hk p₁ shC
    cases h : (th hk p₁.1 shC.prefixBody == th hk p₁.1 p₁.2.1) <;> simp [runWith_norm]

/-- **Standalone word-level one-query decoupled-transcript confirmation-tag unforgeability (falls
short of RFC 9849 §7.2, tracked in `#18408`):** because `echWordKeyedDowngradeGame` omits `r` from
the hashed transcript, this theorem applies only to a modified decoupled transcript (leaving a
modular `CRHF + HKDF-Extract + HKDF-Expand` proof for RFC 9849 §7.2 `ClientHelloInner(r)`
explicitly open under `#18408`). Under keyed `CollisionResistant H`,
`KeyDerivation.SecureAgainstTarget` for `extract`, `PseudorandomFunctionOver digestLen tagLen
expandConf`, poly-time `H` of digest width `digestLen`, and `Negligible (2^(-tagLen n))`, every
uniform strict-PPT `ECHWordDowngradeMitm` succeeds with negligible probability.

Model boundaries: standalone one-query confirmation-tag unforgeability only; omits `(enc, ct)`,
`Spec.lean`'s `computeAcceptConfirmation` / RFC 8446 framing, `ClientHelloInner.random` in the
hashed transcript (`#18408`), and `ech_required` / `retry_configs` / `public_name` / TLS 1.3
`Finished`; and requires growing `tagLen n` via `hTagNeg` (excluding RFC 9849 §7.2's fixed 8-byte
/ 64-bit tag). -/
theorem echWordKeyedDowngrade_indistinguishable_of_decoupled {digestLen tagLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool} {extract : List Bool → List Bool}
    {expandConf : List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H)
    (hKDF : KeyDerivation.SecureAgainstTarget encUnit encBits
      (fun n => ProbComp.eval (BitString.sampleList n)) (fun _ => ()) extract
      (fun n => ProbComp.eval (BitString.sampleList n)))
    (hPRF : PseudorandomFunctionOver digestLen tagLen expandConf)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHLen : ∀ hk m, (H hk m).length = digestLen hk.length)
    (hTagNeg : Negligible fun n => ((2 : ℝ≥0) ^ tagLen n)⁻¹) :
    Game.Indistinguishable
      (fun M n => ProbComp.eval (echWordKeyedDowngradeGame H extract expandConf M n))
      (fun _ _ => PMF.pure false)
      ECHWordDowngradeMitm.IsPPT := by
  refine Game.Indistinguishable.of_negligible_succProbability fun M hM => ?_
  have hDigestLen : ComputableInPolyTime digestLen encUnary encUnary := by
    refine prfOutLen_polyTime_of_query hH (.const []) fun n => ?_
    simpa only [List.length_replicate] using hHLen (List.replicate n false) []
  have hTagLen : ComputableInPolyTime tagLen encUnary encUnary := hPRF.outLen_polyTime hDigestLen
  have hKDFNeg := hKDF (echWordKeyedToExtractKDF H expandConf M)
    (isPPT_echWordKeyedToExtractKDF hH hPRF.polyTime hM)
  have hCRNeg := hCR.negligible (echWordKeyedToCRHF H expandConf M)
    (isPPT_echWordKeyedToCRHF hH hPRF.polyTime hM)
  have hPrfNeg := hPRF.secure (echWordKeyedToExpandPRF H tagLen M)
    (isOraclePPT_echWordKeyedToExpandPRF hH hTagLen hM)
  negligible using fun n =>
    succProbability_echWordKeyedDowngrade_le_of_decoupled hHLen hPRF.length_eq M n

end Cslib.Crypto.Protocols.Handshake.ECH
