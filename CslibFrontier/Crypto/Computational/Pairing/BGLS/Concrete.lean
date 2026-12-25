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
# Fixed-clock reductions, finite-control steps, and rogue-key refutations for BGLS

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`, and
`CslibFrontier.Crypto.Computational.Pairing.ControlConcrete` with fixed-clock concrete reductions,
existential finite-control intermediate steps, asymptotic recovery, and parameter-aware attack
refutations for Boneh-Gentry-Lynn-Shacham (BGLS) aggregate signatures
([BonehGentryLynnShacham2003]; [BonehShoup2023], Sections 15.5.1-15.5.2):

1. **Full `asigFresh` KOSK BGLS (`bglsKoskConcreteError`):**
   packages the parameter-aware KOSK-to-single-BLS unique-fresh reduction
   `wordKoskToSingleForger_reduction_of_isOraclePPT` (no `ComputableInPolyTime description`),
   provides the zero-existential fixed-clock concrete reduction
   `succProbability_wordKoskGame_le_of_runOracle` for caller-supplied `(machine, clock, keyLen)`,
   gives the existential post-adversary `ControlProfile` intermediate step
   `exists_wordKoskGame_le_of_cocdhControlWithin` (hoisting the existential witnesses ahead of
   `εCoCDH`), and recovers asymptotic `WordKoskEUFCMA` from `WithinCoCDHControl`.
2. **Distinct-message BGLS (`bglsDistinctConcreteError`):**
   provides the zero-existential fixed-clock concrete reduction
   `succProbability_wordDistinctGame_le_of_runOracle` for caller-supplied `(machine, clock,
   keyLen)`, gives the existential post-adversary `ControlProfile` intermediate step
   `exists_wordDistinctGame_le_of_cocdhControlWithin`, and recovers asymptotic
   `WordDistinctEUFCMA` from `WithinCoCDHControl`.
3. **Parameter-aware rogue-key and `0`-query baseline refutations (`wordUnrestrictedGame`,
   `wordRogueKeyForger`, `wordKoskZeroSigForger`, `wordDistinctZeroSigForger`):**
   every word forger receives `(1ⁿ, d, pk)` via `WordInput` / `encWordInput`, so the `0`-query
   uniform strict oracle-PPT rogue-key forger wins `wordUnrestrictedGame` with exact probability `1`
   and loses `wordDistinctGame` with exact probability `0` for EVERY group-description schedule
   `description` (without requiring `ComputableInPolyTime description`), and `0`-query zero-sig
   forgers give `(order d)⁻¹` lower bounds for `wordKoskGame` and `wordDistinctGame`.

Note on `#4088`, `#5285`, `#5293`, and `#5739`:
`exists_wordKoskGame_le_of_cocdhControlWithin` and
`exists_wordDistinctGame_le_of_cocdhControlWithin` are intermediate existential steps only and fall
short of a concrete finite-`n` or `Game.SuccWithin` transfer: their polynomial budget
`(c, e, keyC, keyD)` and `ControlProfile` `B` are chosen existentially after the asymptotic
`IsOraclePPT` forger `A` with no bound from `A`'s tapes, control states, step profile, or query
counts (explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For
concrete fixed-`n` reductions without post-adversary existentials, use
`succProbability_wordKoskGame_le_of_runOracle` and
`succProbability_wordDistinctGame_le_of_runOracle`.

## Main definitions

* `Cslib.Crypto.BGLS.bglsKoskConcreteError`, `Cslib.Crypto.BGLS.bglsDistinctConcreteError`:
  concrete security loss formulas for full `asigFresh` KOSK and distinct-message BGLS.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame`, `Cslib.Crypto.BGLS.wordRogueKeyForger`: word-level
  unrestricted BGLS aggregate game (without `ms.Nodup` or KOSK) and `0`-query `d`-reading rogue-key
  attack.
* `Cslib.Crypto.BGLS.wordKoskZeroSigForger`, `Cslib.Crypto.BGLS.wordDistinctZeroSigForger`:
  `0`-query `d`-reading dummy forgers outputting `(0 : G₀)`.

## Main results

* `Cslib.Crypto.BGLS.wordKoskToSingleForger_reduction_of_isOraclePPT`,
  `Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_of_runOracle`,
  `Cslib.Crypto.BGLS.exists_wordKoskGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordKoskEufCma_of_cocdhControlWithin`: fixed-clock KOSK reduction,
  existential finite-control intermediate step, and asymptotic recovery.
* `Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_of_runOracle`,
  `Cslib.Crypto.BGLS.exists_wordDistinctGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordDistinctEufCma_of_cocdhControlWithin`: fixed-clock distinct-message BGLS
  reduction, existential finite-control intermediate step, and asymptotic recovery.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame_rogueKeyForger_eq_pure_true`,
  `Cslib.Crypto.BGLS.wordDistinctGame_wordRogueKeyForger_eq_pure_false`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedGame_succWithin_of_lt_one`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedEUFCMA`,
  `Cslib.Crypto.BGLS.not_wordKoskGame_succWithin_of_inv_order`,
  `Cslib.Crypto.BGLS.not_wordDistinctGame_succWithin_of_inv_order`: concrete and asymptotic
  rogue-key and small-order refutations (without `ComputableInPolyTime description`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1-15.5.2 (pp. 627-633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.Probability.ControlTime Cslib.OracleComp Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.PairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem runWith_routeWordProgram_of_runOracle {WordF : Type} {encW : WordF ↪ List Bool}
    (dec : Decoder encW) (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ) (d : P.G₀.Desc) (pk : List Bool)
    (hpk : (encProd P.G₀.encDesc encBits (d, pk)).length ≤ keyLen)
    (prog : FunctionOracleComp Bool WordF)
    (hrun : ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encW <$> prog) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encWordInput P.toPairingGroupFamily ⟨n, d, pk⟩)) s)
    (Store : Type)
    (handler : (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q))
    (s : Store) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith handler (routeWordProgram digestEnc prog) s =
      (BitString.uniformList (savedCoinBudget clock 0 keyLen 0 n)).bind fun coins =>
        (OracleComp.interpret handler
          (dec.decode <$>
            OracleComp.interpret (fun req => wordQuery digestEnc req.1 req.2)
              (savedRawWordReplay machine
                (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                clock 0 keyLen 0 (n, encProd P.G₀.encDesc encBits (d, pk), coins)))).run s :=
  runWith_routeWordProgram_of_runCoins dec P.toPairingGroupFamily machine clock 0 keyLen 0 n d pk
    (by simpa only [pow_zero, mul_one] using hpk) prog
    (fun S oracle st => by
      have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
      rw [hrun S oracle st,
        show encWordInput P.toPairingGroupFamily ⟨n, d, pk⟩ =
          encProd encUnary encBits (n, encProd P.G₀.encDesc encBits (d, pk)) from rfl,
        machine.runOracle_eq_bind_runCoins, hbud]
      refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
      have hcl : coins.length = clock := BitString.length_of_mem_support_uniformList hcoins
      simp only [pow_zero, mul_one, List.take_of_length_le hcl.le])
    (P.G₀.Carrier d) ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ Store handler s

/-! ### Fixed-clock and existential finite-control KOSK BGLS reductions -/

section ConcreteKOSK

/-- Concrete Coron co-CDH loss bound for full `asigFresh` KOSK BGLS (via
`bglsKoskBankedCoCDHAdversary`, no homomorphism `ψ`), parameterized by the saved-coin clock
`budget`, group order `order`, security parameter `n`, and co-CDH success probability `εCoCDH`. -/
@[expose] noncomputable def bglsKoskConcreteError (budget order n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) +
    1 / 2 ^ n + (budget : ℝ) / (order : ℝ)

/-- **Parameter-aware `IsOraclePPT` KOSK-to-BLS reduction certificate:** unpacking a uniform strict
oracle-PPT `(1ⁿ, d, pk)`-aware word KOSK forger once outside `∀ n` produces the uniform
`IsOraclePPTOn P.G₀.encDiscreteLogInput` reduced BLS forger `wordKoskToSingleForger` together with
the explicit unique-fresh / multi-fresh split inequality for all `n` (requiring only
`PolynomiallyBounded` description lengths, not `ComputableInPolyTime description`). -/
theorem wordKoskToSingleForger_reduction_of_isOraclePPT
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordKoskForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
        (fun inp => wordKoskToSingleForger P A inp.1 inp.2) ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          (Game.succProbability (wordEufCmaGame
            ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
            (P.blsNativeROMScheme n (description n))
            (fun pk => wordKoskToSingleForger P A n (description n, pk))) : ℝ) +
          (Game.succProbability (wordKoskMultiFreshGame P n (description n) (A n)) : ℝ) +
          2 / 2 ^ n := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordKoskForgery P.toPairingGroupFamily keyC keyD hA
  exact ⟨isOraclePPT_wordKoskToSingleForger P hA,
    fun n => succProbability_wordKoskGame_le_wordEufCmaGame P description A machine c e
      keyC keyD n (hkey n)
      (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)⟩

/-- **Concrete fixed-clock full-`asigFresh` KOSK BGLS reduction** (zero post-adversary
existentials, no homomorphism `ψ`): for any native word KOSK forger realized on `(d, pk)` words of
length at most `keyLen` by `machine.runOracle clock` at parameter `n`, bounds `wordKoskGame`
explicitly by `bglsKoskConcreteError clock (P.G₀.order (description n)) n` applied to the co-CDH
success probability of `bglsKoskBankedCoCDHAdversary P machine clock 0 keyLen 0`. -/
theorem succProbability_wordKoskGame_le_of_runOracle (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen)
    (A : WordKoskForger P.toPairingGroupFamily)
    (hA : ∀ pk : List Bool,
      (encProd P.G₀.encDesc encBits (description n, pk)).length ≤ keyLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle (encWordKoskForgery <$> A n (description n) pk) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock
              (encWordInput P.toPairingGroupFamily ⟨n, description n, pk⟩)) s) :
    (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
      bglsKoskConcreteError clock (P.G₀.order (description n)) n
        (Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
          (bglsKoskBankedCoCDHAdversary P machine clock 0 keyLen 0) n)) := by
  have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
  have hkey0 : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen * (n + 1) ^ 0 := fun u => by simpa only [pow_zero, mul_one] using hkey u
  have hle := succProbability_wordKoskGame_le_coCdh_raw P description A machine clock 0 keyLen 0 n
    hkey0 fun pk hpk Store handler s =>
      runWith_routeWordProgram_of_runOracle decWordKoskForgery P machine n clock keyLen
        (description n) pk (by simpa only [pow_zero, mul_one] using hpk) (A n (description n) pk)
        (hA pk (by simpa only [pow_zero, mul_one] using hpk)) Store handler s
  simpa only [bglsKoskConcreteError, hbud] using hle

/-- **Existential post-adversary `ControlProfile` intermediate step for `wordKoskGame`:** an
intermediate step only, falling short of a concrete finite-`n` or `Game.SuccWithin` transfer
(explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For every
polynomially bounded deterministic group schedule `description` and uniform strict oracle-PPT
`(1ⁿ, d, pk)`-aware word KOSK forger `A`, unpacking `A` produces post-adversary existential
witnesses `(c, e, keyC, keyD)` and a polynomially bounded `ControlProfile` `B` (depending on
`(P, description, A)`, independent of `εCoCDH` and hoisted ahead of `Game.SuccWithin`) such that
every `WithinCoCDHControl` bound `εCoCDH` bounds `wordKoskGame` at every `n` by
`bglsKoskConcreteError (savedCoinBudget c e keyC keyD n) (P.G₀.order (description n)) n
(εCoCDH n B)`. Because `(c, e, keyC, keyD)` and `B` are chosen existentially after `A`, this step
yields no concrete bound at any fixed `n` without a caller-supplied clock (compare
`succProbability_wordKoskGame_le_of_runOracle` and `wordKoskEufCma_of_cocdhControlWithin`). -/
theorem exists_wordKoskGame_le_of_cocdhControlWithin
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordKoskForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
          (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
            bglsKoskConcreteError (savedCoinBudget c e keyC keyD n)
              (P.G₀.order (description n)) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordKoskForgery P.toPairingGroupFamily keyC keyD hA
  obtain ⟨B, hB, hwB⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_bglsKoskBankedCoCDHAdversary P machine c e keyC
      keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun {εCoCDH} hCoCDH n => ?_⟩
  let adv := bglsKoskBankedCoCDHAdversary P machine c e keyC keyD
  have hle := succProbability_wordKoskGame_le_coCdh_raw P description A machine c e keyC keyD n
    (hkey n) (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsKoskConcreteError
  gcongr

-- Boundary witness for why `exists_wordKoskGame_le_of_cocdhControlWithin` falls short of a
-- concrete finite-`n` transfer: inflating an unconstrained existential constant `c := 2 ^ N₀`
-- forces `1 < bglsKoskConcreteError` for every `n ≤ N₀` and every `ε ≥ 0`.
private example (N₀ n qOrd : ℕ) (hn : n ≤ N₀) (ε : ℝ) (hε : 0 ≤ ε) :
    1 < bglsKoskConcreteError (savedCoinBudget (2 ^ N₀) 0 0 0 n) qOrd n ε := by
  have hbud : savedCoinBudget (2 ^ N₀) 0 0 0 n = 2 ^ N₀ := by simp [savedCoinBudget]
  have hpow : (2 ^ n : ℝ) ≤ 2 ^ N₀ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (1 : ℝ) ≤ (2 ^ N₀ : ℝ) / 2 ^ n := (one_le_div hpos).mpr hpow
  have h2 : (1 : ℝ) < 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by
    have hfac : (6 : ℝ) ≤ 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 6 ≤ 3 * (2 * (2 ^ N₀ + 2 ^ N₀ + 1)))
    have hnum : (2 ^ N₀ : ℝ) / 2 ^ n ≤ ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast (by omega : 2 ^ N₀ ≤ 2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀)
    nlinarith
  rw [hbud, bglsKoskConcreteError]
  have hnonneg : 0 ≤ (1 : ℝ) / 2 ^ n + ((2 ^ N₀ : ℕ) : ℝ) / (qOrd : ℝ) := by positivity
  have hmul : 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) ≤
      3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
        (ε + ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by gcongr; linarith
  linarith

/-- Recover asymptotic `WordKoskEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile (random-oracle-model, deterministic-schedule,
unregistered step; requires only `PolynomiallyBounded` description lengths). -/
theorem wordKoskEufCma_of_cocdhControlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordKoskEUFCMA P description :=
  CoCDH.wordKoskEufCma_bgls P (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg)
    hdescription

end ConcreteKOSK

/-! ### Fixed-clock and existential finite-control distinct-message BGLS reductions -/

section ConcreteDistinct

/-- Concrete Coron co-CDH loss bound for distinct-message BGLS aggregate unforgeability,
parameterized by the saved-coin clock `budget`, security parameter `n`, and co-CDH success
probability `εCoCDH`. -/
@[expose] noncomputable def bglsDistinctConcreteError (budget n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n

/-- **Concrete fixed-clock distinct-message BGLS reduction** (zero post-adversary existentials):
for any native word distinct-message forger realized on `(d, pk)` words of length at most `keyLen`
by `machine.runOracle clock` at parameter `n`, bounds `wordDistinctGame` explicitly by
`bglsDistinctConcreteError clock n` applied to the co-CDH success probability of
`bglsDistinctBankedCoCDHAdversary P ψEncoded machine clock 0 keyLen 0`. -/
theorem succProbability_wordDistinctGame_le_of_runOracle (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keyLen : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen)
    (A : WordAggForger P.toPairingGroupFamily)
    (hA : ∀ pk : List Bool,
      (encProd P.G₀.encDesc encBits (description n, pk)).length ≤ keyLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle (encWordForgery <$> A n (description n) pk) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock
              (encWordInput P.toPairingGroupFamily ⟨n, description n, pk⟩)) s) :
    (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
      bglsDistinctConcreteError clock n
        (Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
          (bglsDistinctBankedCoCDHAdversary P ψEncoded machine clock 0 keyLen 0) n)) := by
  have hbud : savedCoinBudget clock 0 keyLen 0 n = clock := by simp [savedCoinBudget]
  have hkey0 : ∀ u : P.G₁.Carrier (description n),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyLen * (n + 1) ^ 0 := fun u => by simpa only [pow_zero, mul_one] using hkey u
  have hle := succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded hψEncoded
    A machine clock 0 keyLen 0 n hkey0 fun pk hpk Store handler s =>
      runWith_routeWordProgram_of_runOracle decWordForgery P.toDecodablePairingGroupFamily machine
        n clock keyLen (description n) pk (by simpa only [pow_zero, mul_one] using hpk)
        (A n (description n) pk) (hA pk (by simpa only [pow_zero, mul_one] using hpk)) Store
        handler s
  simpa only [bglsDistinctConcreteError, hbud] using hle

/-- **Existential post-adversary `ControlProfile` intermediate step for `wordDistinctGame`:** an
intermediate step only, falling short of a concrete finite-`n` or `Game.SuccWithin` transfer
(explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`). For every
polynomially bounded deterministic group schedule `description` and uniform strict oracle-PPT
`(1ⁿ, d, pk)`-aware word distinct-message forger `A`, unpacking `A` produces post-adversary
existential witnesses `(c, e, keyC, keyD)` and a polynomially bounded `ControlProfile` `B`
(depending on `(P, ψEncoded, description, A)`, independent of `εCoCDH` and hoisted ahead of
`Game.SuccWithin`) such that every `WithinCoCDHControl` bound `εCoCDH` bounds `wordDistinctGame`
at every `n` by `bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B)`.
Because `(c, e, keyC, keyD)` and `B` are chosen existentially after `A`, this step yields no
concrete bound at any fixed `n` without a caller-supplied clock (compare
`succProbability_wordDistinctGame_le_of_runOracle` and
`wordDistinctEufCma_of_cocdhControlWithin`). -/
theorem exists_wordDistinctGame_le_of_cocdhControlWithin
    (P : BiDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : WordAggForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
          (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
            bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_descKeyLenBound_G₁
      P.toPairingGroupFamily description hdescription
  obtain ⟨k, Control, _, machine, c, e, hreplay⟩ :=
    exists_savedRawWordReplay_wordInput decWordForgery P.toPairingGroupFamily keyC keyD hA
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD)
  refine ⟨c, e, keyC, keyD, B, hB, fun {εCoCDH} hCoCDH n => ?_⟩
  let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
  have hle := succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded
    hψEncoded A machine c e keyC keyD n (hkey n)
    (fun pk hpk => hreplay n (description n) pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsDistinctConcreteError
  gcongr

-- Boundary witness for why `exists_wordDistinctGame_le_of_cocdhControlWithin` falls short of a
-- concrete finite-`n` transfer: inflating an unconstrained existential constant `c := 2 ^ N₀`
-- forces `1 < bglsDistinctConcreteError` for every `n ≤ N₀` and every `ε ≥ 0`.
private example (N₀ n : ℕ) (hn : n ≤ N₀) (ε : ℝ) (hε : 0 ≤ ε) :
    1 < bglsDistinctConcreteError (savedCoinBudget (2 ^ N₀) 0 0 0 n) n ε := by
  have hbud : savedCoinBudget (2 ^ N₀) 0 0 0 n = 2 ^ N₀ := by simp [savedCoinBudget]
  have hpow : (2 ^ n : ℝ) ≤ 2 ^ N₀ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (1 : ℝ) ≤ (2 ^ N₀ : ℝ) / 2 ^ n := (one_le_div hpos).mpr hpow
  have h2 : (1 : ℝ) < 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by
    have hfac : (6 : ℝ) ≤ 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 6 ≤ 3 * (2 * (2 ^ N₀ + 2 ^ N₀ + 1)))
    have hnum : (2 ^ N₀ : ℝ) / 2 ^ n ≤ ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n := by
      gcongr; exact_mod_cast (by omega : 2 ^ N₀ ≤ 2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀)
    nlinarith
  rw [hbud, bglsDistinctConcreteError]
  have hnonneg : 0 ≤ (1 : ℝ) / 2 ^ n := by positivity
  have hmul : 3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
      (((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) ≤
      3 * ((2 * (2 ^ N₀ + 2 ^ N₀ + 1) : ℕ) : ℝ) *
        (ε + ((2 ^ N₀ + 2 ^ N₀ + 2 ^ N₀ : ℕ) : ℝ) / 2 ^ n) := by gcongr; linarith
  linarith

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
certification): passes `(d, pk)` to `forger`, and accepts iff `AggregateSignature.asigFresh` holds,
all public keys are canonical `G₁` encodings, the signature is a canonical `G₀` encoding, and the
aggregate pairing equation holds on the shared lazy random oracle. -/
@[expose] noncomputable def wordUnrestrictedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : P.G₀.Desc → List Bool → FunctionOracleComp Bool WordForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger d pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    forged.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
    (decide (forged.pks.length = hs.1.length) && P.isElem₀ (d, forged.sig) &&
      (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs.1 forged.pks).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0)))

/-- Explicit `0`-query `d`-reading word-level rogue-key forger: given `(n, d, pk)`, outputs
`pks = [pk, -pk]`, duplicate message `ms = [[], []]`, and zero signature `0 : G₀`. -/
@[expose] def wordRogueKeyForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => pure ⟨[pk, P.G₁.smul (d, P.G₀.order d - 1, pk)], [[], []], P.G₀.encode d 0⟩

/-- `wordRogueKeyForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordRogueKeyForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordRogueKeyForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordRogueKeyForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordRogueKeyForger (P : PairingGroupFamily) :
    (wordRogueKeyForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        let d := x.groupParameters
        WordForgery.mk [x.signerPK, P.G₁.smul (d, P.G₀.order d - 1, x.signerPK)] [[], []]
          (P.G₀.encode d 0))
      (encWordInput P) encWordForgery := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := P.G₁.computableInPolyTime_smul
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- **Exact probability-one rogue-key attack in `wordUnrestrictedGame`:** `wordRogueKeyForger`
succeeds with exact probability `1` (`PMF.pure true`) and `0` queries for every group description
`d`. -/
theorem wordUnrestrictedGame_rogueKeyForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordUnrestrictedGame P n d (wordRogueKeyForger P.toPairingGroupFamily n) = PMF.pure true := by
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
  simp only [wordRogueKeyForger, ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, interp_norm]
  rw [hneg]
  simp [h₁, h₂, he₁_pk, he₁_neg, he₀_zero, AggregateSignature.asigFresh,
    P.pairEncoded_encode, P.GT.add_encode, PMF.bind_const]

/-- **`ms.Nodup` rogue-key separation:** the exact same `0`-query `wordRogueKeyForger` succeeds
with exact probability `0` (`PMF.pure false`) in `wordDistinctGame` because `ms = [[], []]` is not
pairwise distinct. -/
theorem wordDistinctGame_wordRogueKeyForger_eq_pure_false (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    wordDistinctGame P n d (wordRogueKeyForger P.toPairingGroupFamily n) = PMF.pure false := by
  simp [wordDistinctGame, wordRogueKeyForger, ROMSignature.routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hashAll]

/-- Concrete rogue-key refutation for word-level `wordUnrestrictedGame` over any resource
predicate `Within` admitting `wordRogueKeyForger` at some `(n, r)` with `ε n r < 1`. -/
theorem not_wordUnrestrictedGame_succWithin_of_lt_one (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → WordAggForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordRogueKeyForger P.toPairingGroupFamily))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger m => wordUnrestrictedGame P m (description m) (forger m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (wordRogueKeyForger P.toPairingGroupFamily) hw ?_
  rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
  simpa [Game.succProbability] using hε

/-- Asymptotic refutation of unrestricted plain BGLS aggregate EUF-CMA against uniform strict
oracle-PPT `(1ⁿ, d, pk)`-aware word forgers for EVERY group-description schedule `description`
(requiring no computability assumption on `description`). -/
theorem not_wordUnrestrictedEUFCMA (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] :
    ¬ Game.Indistinguishable
      (fun (forger : WordAggForger P.toPairingGroupFamily) n =>
        wordUnrestrictedGame P n (description n) (forger n))
      (fun _ _ => PMF.pure false) WordAggForger.IsOraclePPT := by
  intro hind
  have hneg := Game.Indistinguishable.negligible_succProbability hind
    (wordRogueKeyForger P.toPairingGroupFamily)
    (isOraclePPT_wordRogueKeyForger P.toPairingGroupFamily)
  have hconst : (fun n => Game.succProbability
      (wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily n))) = fun _ => 1 := by
    funext n
    rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hconst ▸ hneg)

/-- Trivial `0`-query `d`-reading word KOSK forger outputting `([pk], [[]], [none], 0 : G₀)`. -/
@[expose] def wordKoskZeroSigForger (P : PairingGroupFamily) : WordKoskForger P :=
  fun _ d pk => pure ⟨[pk], [[]], [none], P.G₀.encode d 0⟩

/-- Trivial `0`-query `d`-reading word distinct-message forger outputting `([pk], [[]], 0 : G₀)`. -/
@[expose] def wordDistinctZeroSigForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => pure ⟨[pk], [[]], P.G₀.encode d 0⟩

/-- `wordKoskZeroSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordKoskZeroSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordKoskZeroSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordDistinctZeroSigForger` makes zero oracle queries on every input `(n, d, pk)`. -/
theorem isQueryBounded_wordDistinctZeroSigForger (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : List Bool) : (wordDistinctZeroSigForger P n d pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `wordKoskZeroSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordKoskZeroSigForger (P : PairingGroupFamily) :
    (wordKoskZeroSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordKoskForgery.mk [x.signerPK] [[]] [none] (P.G₀.encode x.groupParameters 0))
      (encWordInput P) encWordKoskForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- `wordDistinctZeroSigForger` is uniform strict oracle PPT on `encWordInput P` (requiring no
computability assumption on any group-description schedule). -/
theorem isOraclePPT_wordDistinctZeroSigForger (P : PairingGroupFamily) :
    (wordDistinctZeroSigForger P).IsOraclePPT := by
  have hcomp : ComputableInPolyTime
      (fun x : WordInput P =>
        WordForgery.mk [x.signerPK] [[]] (P.G₀.encode x.groupParameters 0))
      (encWordInput P) encWordForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt :
        ComputableInPolyTime WordInput.groupParameters (encWordInput P) P.G₀.encDesc)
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
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordKoskGame P n d
        (wordKoskZeroSigForger P.toPairingGroupFamily n)) := by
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
        simp [wordKoskAdmissible, AggregateSignature.asigFresh, wordKoskCertified, he,
          P.pairEncoded_encode, P.GT.add_encode]

/-- `wordDistinctZeroSigForger` succeeds in `wordDistinctGame` with probability at least
`(order d)⁻¹`. -/
theorem inv_le_succProbability_wordDistinctGame_zeroSig (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier d)] :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordDistinctGame P n d
        (wordDistinctZeroSigForger P.toPairingGroupFamily n)) := by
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
    {Within : ℕ → Resource → WordKoskForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordKoskZeroSigForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun forger m => wordKoskGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordKoskZeroSigForger P.toPairingGroupFamily) hw
    (hε.trans_le (inv_le_succProbability_wordKoskGame_zeroSig P (description n) n))

/-- Concrete small-order refutation for `wordDistinctGame`: any `Within` predicate admitting
`wordDistinctZeroSigForger` at `(n, r)` fails `Game.SuccWithin` below
`(order (description n))⁻¹`. -/
theorem not_wordDistinctGame_succWithin_of_inv_order (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → WordAggForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordDistinctZeroSigForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun forger m => wordDistinctGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordDistinctZeroSigForger P.toPairingGroupFamily) hw
    (hε.trans_le (inv_le_succProbability_wordDistinctGame_zeroSig P (description n) n))

end Refutations

end Cslib.Crypto.BGLS
