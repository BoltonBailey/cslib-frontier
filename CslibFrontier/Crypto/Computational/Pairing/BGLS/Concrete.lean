/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.Pairing.BGLS.Security
public import CslibFrontier.Crypto.Computational.Pairing.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, finite-control recovery, and rogue-key refutations for BGLS

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`, and
`CslibFrontier.Crypto.Computational.Pairing.ControlConcrete` with concrete bounds, finite-control
recovery, and attack refutations for Boneh–Gentry–Lynn–Shacham (BGLS) aggregate signatures
([BonehGentryLynnShacham2003]; [BonehShoup2023], Sections 15.5.1–15.5.2):

1. **Concrete generalized KOSK reductions (`bglsKoskConcreteError`):**
   packages the concrete KOSK-to-single-BLS reduction
   `succProbability_wordKoskGame_le_wordEufCmaGame` for any `IsOraclePPT` forger
   (`wordKoskToSingleForger_reduction_of_isOraclePPT`), connects it to `WithinCoCDHControl`
   (`succProbability_wordKoskGame_le_of_cocdhControlWithin`) with a single saved-coin budget and
   `ControlProfile` hoisted outside `∀ n`, and recovers asymptotic `WordKoskEUFCMA`.
2. **Concrete distinct-message reductions (`bglsDistinctConcreteError`):**
   connects `succProbability_wordDistinctGame_le_coCdh_raw` to `WithinCoCDHControl` with a single
   saved-coin budget and `ControlProfile` hoisted outside `∀ n`
   (`succProbability_wordDistinctGame_le_of_cocdhControlWithin`), and recovers asymptotic
   `WordDistinctEUFCMA`.
3. **Rogue-key and `0`-query baseline refutations (`wordUnrestrictedGame`, `wordRogueKeyForger`,
   `wordKoskZeroSigForger`, `wordDistinctZeroSigForger`):**
   proves that the `0`-query uniform strict oracle-PPT rogue-key forger wins unrestricted
   word-level BGLS (lacking `ms.Nodup` and KOSK) with exact probability `1` while succeeding in
   `wordDistinctGame` with exact probability `0`, and establishes `(order d)⁻¹` `0`-query lower
   bounds for `wordKoskGame` and `wordDistinctGame`.

Note on `#4088`, `#5285`, `#5293`, and `#5739`:
`succProbability_wordKoskGame_le_of_cocdhControlWithin` and
`succProbability_wordDistinctGame_le_of_cocdhControlWithin` are random-oracle-model,
deterministic-schedule, unregistered concrete-bound steps (matching
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`) using finite-control
`WithinCoCDHControl` bounds (`#5285`-safe) and yielding an existential per-forger
`ControlProfile` rather than an explicit resource map from an adversary control budget.

## Main definitions

* `Cslib.Crypto.BGLS.bglsKoskConcreteError`, `Cslib.Crypto.BGLS.bglsDistinctConcreteError`:
  concrete security loss formulas for generalized KOSK and distinct-message BGLS.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame`, `Cslib.Crypto.BGLS.wordRogueKeyForger`: word-level
  unrestricted BGLS aggregate game (without `ms.Nodup` or KOSK) and `0`-query rogue-key attack.
* `Cslib.Crypto.BGLS.wordKoskZeroSigForger`, `Cslib.Crypto.BGLS.wordDistinctZeroSigForger`:
  `0`-query dummy forgers outputting `(0 : G₀)`.

## Main results

* `Cslib.Crypto.BGLS.wordKoskToSingleForger_reduction_of_isOraclePPT`,
  `Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordKoskEufCma_of_cocdhControlWithin`: concrete generalized KOSK bounds and
  asymptotic recovery.
* `Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordDistinctEufCma_of_cocdhControlWithin`: concrete distinct-message BGLS
  bounds and asymptotic recovery.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame_rogueKeyForger_eq_pure_true`,
  `Cslib.Crypto.BGLS.wordDistinctGame_wordRogueKeyForger_eq_pure_false`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedGame_succWithin_of_lt_one`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedEUFCMA`,
  `Cslib.Crypto.BGLS.not_wordKoskGame_succWithin_of_inv_order`,
  `Cslib.Crypto.BGLS.not_wordDistinctGame_succWithin_of_inv_order`: concrete and asymptotic
  rogue-key and small-order refutations.

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1–15.5.2 (pp. 627–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.Probability.ControlTime Cslib.OracleComp Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.PairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete generalized KOSK BGLS bounds and co-CDH recovery -/

section ConcreteKOSK

/-- Concrete Coron co-CDH loss bound for generalized KOSK BGLS (composed through
`wordKoskToSingleForger` and `blsBankedCoCDHAdversary`), parameterized by the single-signer BLS
saved-coin budget `budget`, security parameter `n`, and co-CDH success probability `εCoCDH`. -/
@[expose] noncomputable def bglsKoskConcreteError (budget n : ℕ) (εCoCDH : ℝ) : ℝ :=
  5.44 * ((budget + 1 : ℕ) : ℝ) * (εCoCDH + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) +
    3 / 2 ^ n

/-- **Concrete `IsOraclePPT` KOSK-to-BLS reduction certificate:** unpacking a uniform strict
oracle-PPT word KOSK forger once outside `∀ n` produces the uniform `IsOraclePPT` reduced BLS
forger `wordKoskToSingleForger` together with the explicit `+ 2 / 2 ^ n` reduction inequality for
all `n`. -/
theorem wordKoskToSingleForger_reduction_of_isOraclePPT
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (hA : IsOraclePPT encWordKoskForgery A) :
    let replyLimit (m : ℕ) : ℕ := P.G₀.elemLenBound (description m)
    IsOraclePPT (encProd encBits encBits) (wordKoskToSingleForger P description replyLimit A) ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          (Game.succProbability (wordEufCmaGame
            ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
            (P.blsNativeROMScheme n (description n))
            (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 2 / 2 ^ n := by
  intro replyLimit
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate]
        using hdesc.polyBounded_length.exists_le)
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescPB
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordKoskForgery keyC keyD hA
  refine ⟨isOraclePPT_wordKoskToSingleForger P hdesc
      (P.G₀.computableInPolyTime_elemLenBound hdesc) hA,
    fun n => succProbability_wordKoskGame_le_wordEufCmaGame P description replyLimit A machine c e
      keyC keyD n (P.G₀.length_encode_le_elemLenBound (description n)) (hkey n)
      (fun pk hpk => hreplay n pk hpk (P.G₀.Carrier (description n)) _)⟩

/-- **Unregistered concrete bound for generalized KOSK BGLS from `WithinCoCDHControl`**
(random-oracle-model, deterministic-schedule, unregistered concrete-bound step tracking `#4088`,
`#5293`, and `#5739`): any concrete finite-control co-CDH bound `εCoCDH` yields, for each
`IsOraclePPT` KOSK forger `A`, an existential polynomial budget `(c, e, keyC, keyD)` and single
`ControlProfile` `B` (all independent of `n`, rather than an explicit resource map from `A`'s
budget) such that `wordKoskGame` succeeds with probability at most
`bglsKoskConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B)`. -/
theorem succProbability_wordKoskGame_le_of_cocdhControlWithin
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    {εCoCDH : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH)
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (hA : IsOraclePPT encWordKoskForgery A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          bglsKoskConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B) := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate]
        using hdesc.polyBounded_length.exists_le)
  obtain ⟨hSingle, hkosk⟩ := wordKoskToSingleForger_reduction_of_isOraclePPT P hdesc hA
  obtain ⟨k, Control, _, machine, c, e, keyC, keyD, hbls⟩ :=
    P.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh hdescPB hSingle
  obtain ⟨B, hB, hwB⟩ :=
    exists_withinControlProfile_of_isPPTOn (P.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun n => ?_⟩
  let budget := savedCoinBudget c e keyC keyD n
  let adv := P.blsBankedCoCDHAdversary machine c e keyC keyD
  have hε := NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  unfold bglsKoskConcreteError
  calc (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ)
      ≤ (5.44 * ((budget + 1 : ℕ) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n) + 2 / 2 ^ n :=
        (hkosk n).trans (add_le_add (hbls n) le_rfl)
    _ ≤ (5.44 * ((budget + 1 : ℕ) : ℝ) *
          ((εCoCDH n B : ℝ) + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n) +
          2 / 2 ^ n := by gcongr
    _ = _ := by ring

/-- Recover asymptotic `WordKoskEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile (random-oracle-model, deterministic-schedule,
unregistered step). -/
theorem wordKoskEufCma_of_cocdhControlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    WordKoskEUFCMA P description :=
  CoCDH.wordKoskEufCma_bgls P (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdesc

end ConcreteKOSK

/-! ### Concrete distinct-message BGLS bounds and co-CDH recovery -/

section ConcreteDistinct

/-- Concrete Coron co-CDH loss bound for distinct-message BGLS aggregate unforgeability,
parameterized by the saved-coin budget `budget`, security parameter `n`, and co-CDH success
probability `εCoCDH`. -/
@[expose] noncomputable def bglsDistinctConcreteError (budget n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n

/-- **Unregistered concrete bound for distinct-message BGLS from `WithinCoCDHControl`**
(random-oracle-model, deterministic-schedule, unregistered concrete-bound step tracking `#4088`,
`#5293`, and `#5739`): any concrete finite-control co-CDH bound `εCoCDH` yields, for each
`IsOraclePPT` distinct-message forger `A`, an existential polynomial budget `(c, e, keyC, keyD)`
and single `ControlProfile` `B` (all independent of `n`, rather than an explicit resource map from
`A`'s budget) such that `wordDistinctGame` succeeds with probability at most
`bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B)`. -/
theorem succProbability_wordDistinctGame_le_of_cocdhControlWithin
    (P : BiDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {εCoCDH : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordForgery}
    (hA : IsOraclePPT encWordForgery A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ,
        (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
          bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_keyLenBound_G₁ P.toPairingGroupFamily description
      hdescription
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordForgery keyC keyD hA
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun n => ?_⟩
  let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
  have hle := succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded
    hψEncoded A machine c e keyC keyD n (hkey n)
    (fun pk hpk => hreplay n pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsDistinctConcreteError
  gcongr

/-- Recover asymptotic `WordDistinctEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile (random-oracle-model, deterministic-schedule,
unregistered step). -/
theorem wordDistinctEufCma_of_cocdhControlWithin (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordDistinctEUFCMA P description :=
  CoCDH.wordDistinctEufCma_bgls P ψ hψ ψEncoded hψEncoded hψPoly
    (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdescription

end ConcreteDistinct

/-! ### Rogue-key refutations, `ms.Nodup` separation, and `0`-query baselines -/

section Refutations

/-- Native word-level unrestricted BGLS aggregate EUF-CMA game (without `ms.Nodup` or KOSK key
certification): accepts iff `AggregateSignature.asigFresh` holds, all public keys are canonical
`G₁` encodings, the signature is a canonical `G₀` encoding, and the aggregate pairing equation
holds on the shared lazy random oracle. -/
@[expose] noncomputable def wordUnrestrictedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool WordForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    forged.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
    (decide (forged.pks.length = hs.1.length) && P.isElem₀ (d, forged.sig) &&
      (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs.1 forged.pks).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0)))

/-- Explicit `0`-query word-level rogue-key forger: given challenge key word `pk`, outputs
`pks = [pk, -pk]`, duplicate message `ms = [[], []]`, and zero signature `0 : G₀`. -/
@[expose] def wordRogueKeyForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordForgery :=
  fun n pk =>
    let d := description n
    pure ⟨[pk, P.G₁.smul (d, P.G₀.order d - 1, pk)], [[], []], P.G₀.encode d 0⟩

/-- `wordRogueKeyForger` makes zero oracle queries on every input (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordRogueKeyForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordRogueKeyForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordRogueKeyForger` is uniform strict oracle PPT whenever `description` is computable in
polynomial time. -/
theorem isOraclePPT_wordRogueKeyForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordForgery (wordRogueKeyForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        let d := description x.1
        WordForgery.mk [x.2, P.G₁.smul (d, P.G₀.order d - 1, x.2)] [[], []] (P.G₀.encode d 0))
      (encProd encUnary encBits) encWordForgery := by
    have _ := P.G₀.computableInPolyTime_order.comp (hdesc.comp (.fst encUnary encBits))
    have _ := P.G₁.computableInPolyTime_smul
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- **Exact probability-one rogue-key attack in `wordUnrestrictedGame`:** `wordRogueKeyForger`
succeeds with exact probability `1` (`PMF.pure true`) and `0` queries. -/
theorem wordUnrestrictedGame_rogueKeyForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier (description n))] :
    wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n) =
      PMF.pure true := by
  let d := description n
  unfold wordUnrestrictedGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, hα⟩ := hkeys
  let α' : ZMod (P.G₀.order d) := α
  let pkElem : P.G₁.Carrier d := α' • P.G₁.generator d
  have hα' : P.G₁.encode d pkElem = pk := by
    simpa [pkElem, α', PrimeOrderGroupFamily.Companion.toFamily] using congrArg Prod.fst hα
  rw [← hα']
  have hneg : P.G₁.smul (d, P.G₀.order d - 1, P.G₁.encode d pkElem) = P.G₁.encode d (-pkElem) := by
    rw [P.G₁.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul]
  have he₁_pk : P.isElem₁ (d, P.G₁.encode d pkElem) = true := P.G₁Dec.isElem_encode d pkElem
  have he₁_neg : P.isElem₁ (d, P.G₁.encode d (-pkElem)) = true :=
    P.G₁Dec.isElem_encode d (-pkElem)
  have he₀_zero : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  have h₁ : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have h₂ : ∀ c : P.G₀.Carrier d,
      (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [([], c)] =
        PMF.pure (c, [([], c)]) :=
    fun c => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  dsimp only [d] at hneg he₁_pk he₁_neg he₀_zero h₁ h₂ ⊢
  simp only [wordRogueKeyForger, ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, interp_norm]
  rw [hneg]
  simp [h₁, h₂, he₁_pk, he₁_neg, he₀_zero, AggregateSignature.asigFresh,
    P.pairEncoded_encode, P.GT.add_encode, PMF.bind_const]

/-- **`ms.Nodup` rogue-key separation:** the exact same `0`-query `wordRogueKeyForger` succeeds
with exact probability `0` (`PMF.pure false`) in `wordDistinctGame` because `ms = [[], []]` is not
pairwise distinct. -/
theorem wordDistinctGame_wordRogueKeyForger_eq_pure_false (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier (description n))] :
    wordDistinctGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n) =
      PMF.pure false := by
  simp [wordDistinctGame, wordRogueKeyForger, ROMSignature.routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hashAll]

/-- Concrete rogue-key refutation for word-level `wordUnrestrictedGame` over any resource
predicate `Within` admitting `wordRogueKeyForger` (e.g. `Game.WithinAllQueries`) at some `(n, r)`
with `ε n r < 1`. -/
theorem not_wordUnrestrictedGame_succWithin_of_lt_one (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → List Bool → FunctionOracleComp Bool WordForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordRogueKeyForger P.toPairingGroupFamily description))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger m => wordUnrestrictedGame P m (description m) (forger m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (wordRogueKeyForger P.toPairingGroupFamily description) hw ?_
  rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
  simpa [Game.succProbability] using hε

/-- Asymptotic refutation of unrestricted plain BGLS aggregate EUF-CMA against uniform strict
oracle-PPT word forgers whenever `description` is computable in polynomial time. -/
theorem not_wordUnrestrictedEUFCMA (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    ¬ Game.Indistinguishable
      (fun (forger : ℕ → List Bool → FunctionOracleComp Bool WordForgery) n =>
        wordUnrestrictedGame P n (description n) (forger n))
      (fun _ _ => PMF.pure false) (IsOraclePPT encWordForgery) := by
  intro hind
  have hneg := Game.Indistinguishable.negligible_succProbability hind
    (wordRogueKeyForger P.toPairingGroupFamily description)
    (isOraclePPT_wordRogueKeyForger P.toPairingGroupFamily hdesc)
  have hconst : (fun n => Game.succProbability
      (wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n))) = fun _ => 1 := by
    funext n
    rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hconst ▸ hneg)

/-- Trivial `0`-query word KOSK forger outputting `([pk], [[]], [none], 0 : G₀)`. -/
@[expose] def wordKoskZeroSigForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery :=
  fun n pk => pure ⟨[pk], [[]], [none], P.G₀.encode (description n) 0⟩

/-- Trivial `0`-query word distinct-message forger outputting `([pk], [[]], 0 : G₀)`. -/
@[expose] def wordDistinctZeroSigForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordForgery :=
  fun n pk => pure ⟨[pk], [[]], P.G₀.encode (description n) 0⟩

/-- `wordKoskZeroSigForger` makes zero oracle queries (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordKoskZeroSigForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordKoskZeroSigForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordDistinctZeroSigForger` makes zero oracle queries (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordDistinctZeroSigForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordDistinctZeroSigForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordKoskZeroSigForger` is uniform strict oracle PPT whenever `description` is polynomial-time
computable. -/
theorem isOraclePPT_wordKoskZeroSigForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordKoskForgery (wordKoskZeroSigForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        WordKoskForgery.mk [x.2] [[]] [none] (P.G₀.encode (description x.1) 0))
      (encProd encUnary encBits) encWordKoskForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- `wordDistinctZeroSigForger` is uniform strict oracle PPT whenever `description` is
polynomial-time computable. -/
theorem isOraclePPT_wordDistinctZeroSigForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordForgery (wordDistinctZeroSigForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        WordForgery.mk [x.2] [[]] (P.G₀.encode (description x.1) 0))
      (encProd encUnary encBits) encWordForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

private theorem inv_le_succProbability_wordZeroSig_aux (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (acc : List Bool → List (P.G₀.Carrier d) → Bool)
    (hacc : ∀ u : P.G₁.Carrier d, acc (P.G₁.encode d u) [0] = true) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (do
        let (pk, _) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P d [[]])).run []
        return acc pk hs.1) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]
    exact P.G₀.card_carrier d
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ENNReal.coe_natCast]
  refine PMF.le_bind_apply_on_support _ fun k hk => ?_
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
  obtain ⟨α, -, rfl⟩ := hk
  have horacle : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  simp only [hashAll, List.mapM_cons, List.mapM_nil, interp_norm, StateT.run_bind,
    StateT.run_pure, horacle, pmf_norm, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
  simp [hacc, PMF.uniformOfFintype_apply, hcard]

/-- `wordKoskZeroSigForger` succeeds in `wordKoskGame` with probability at least `(order d)⁻¹`. -/
theorem inv_le_succProbability_wordKoskGame_zeroSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier (description n))] :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordKoskGame P n (description n)
        (wordKoskZeroSigForger P.toPairingGroupFamily description n)) := by
  let d := description n
  have he : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  simpa only [wordKoskGame, wordKoskZeroSigForger, routeWordProgram, ProbOracleComp.runWith_pure,
    interp_norm, pmf_norm] using
    inv_le_succProbability_wordZeroSig_aux P.toPairingGroupFamily n d
      (fun pk hs => wordKoskAdmissible P.toPairingGroupFamily d pk [pk] [[]] [none] [] &&
        (decide ([pk].length = hs.length) && P.isElem₀ (d, P.G₀.encode d 0) &&
          (P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) ==
            (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs [pk]).foldl
              (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))))
      fun u => by
        simp [wordKoskAdmissible, wordKoskCertified, he, P.pairEncoded_encode, P.GT.add_encode]

/-- `wordDistinctZeroSigForger` succeeds in `wordDistinctGame` with probability at least
`(order d)⁻¹`. -/
theorem inv_le_succProbability_wordDistinctGame_zeroSig (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier (description n))] :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordDistinctGame P n (description n)
        (wordDistinctZeroSigForger P.toPairingGroupFamily description n)) := by
  let d := description n
  have he₀ : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  simpa only [wordDistinctGame, wordDistinctZeroSigForger, routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm] using
    inv_le_succProbability_wordZeroSig_aux P.toPairingGroupFamily n d
      (fun pk hs => decide ([[]] : List (List Bool)).Nodup &&
        AggregateSignature.asigFresh pk [pk] [[]] [] &&
        [pk].all (fun pk' => P.isElem₁ (d, pk')) &&
        (decide ([pk].length = hs.length) && P.isElem₀ (d, P.G₀.encode d 0) &&
          (P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) ==
            (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs [pk]).foldl
              (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))))
      fun u => by
        have he₁ : P.isElem₁ (d, P.G₁.encode d u) = true := P.G₁Dec.isElem_encode d u
        simp [AggregateSignature.asigFresh, he₁, he₀, P.pairEncoded_encode, P.GT.add_encode]

/-- Concrete small-order refutation for `wordKoskGame`: any `Within` predicate admitting
`wordKoskZeroSigForger` at `(n, r)` fails `Game.SuccWithin` below `(order (description n))⁻¹`. -/
theorem not_wordKoskGame_succWithin_of_inv_order (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordKoskZeroSigForger P.toPairingGroupFamily description))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun forger m => wordKoskGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordKoskZeroSigForger P.toPairingGroupFamily description) hw
    (hε.trans_le (inv_le_succProbability_wordKoskGame_zeroSig P description n))

/-- Concrete small-order refutation for `wordDistinctGame`: any `Within` predicate admitting
`wordDistinctZeroSigForger` at `(n, r)` fails `Game.SuccWithin` below
`(order (description n))⁻¹`. -/
theorem not_wordDistinctGame_succWithin_of_inv_order (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → List Bool → FunctionOracleComp Bool WordForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordDistinctZeroSigForger P.toPairingGroupFamily description))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun forger m => wordDistinctGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordDistinctZeroSigForger P.toPairingGroupFamily description) hw
    (hε.trans_le (inv_le_succProbability_wordDistinctGame_zeroSig P description n))

end Refutations

end Cslib.Crypto.BGLS
