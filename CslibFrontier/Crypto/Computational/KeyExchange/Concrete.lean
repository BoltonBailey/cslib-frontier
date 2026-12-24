/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order

/-!
# Concrete finite-control security for anonymous key exchange

This module lifts anonymous key-exchange security (`KeyExchange.AnonKESecure`,
`CslibFrontier/Crypto/Computational/KeyExchange/KeyGuessing.lean`; [BonehShoup2023], Section 10.1
and Section 10.4.2, pp. 400, 407–408) to concrete finite-control `Game.SuccWithin` bounds and
asymptotic recovery in two settings:

1. **General `ControlProfile` key guessing (`KeyExchange.WithinKeyGuessControl`):** specializes
   `ControlTime.WithinControlProfile` to arbitrary `KeyExchange.KeyGuesser` adversaries and
   recovers asymptotic `KeyExchange.AnonKESecure` (`KeyExchange.anonKESecure_of_controlWithin`) from
   an inhabited PPT guesser class and negligible concrete `Game.SuccWithin` error surfaces.
2. **Concrete polynomial `PolyControlBudget` reductions for Diffie–Hellman (`WithinCDHPolyTime`,
   `WithinDHKeyGuessPolyTime`):** A target adversary is realized by one uniform halting fair-coin
   machine with at most `tapes` work tapes and `Nat.card State ≤ states` control states, halting
   within `coeff * (|input| + 1) ^ degree` steps across all encoded inputs at security parameter
   `n`. Bounding `(tapes, states)` via `ComputesInControlTimeOn` avoids per-parameter unbounded
   finite-control lookup-table cheating (`#5285`, `#11120`), and bounding steps across all inputs
   eliminates unconstrained input-length cutoffs. Because `F.encCDHInput` and
   `encProd encUnary F.encDHTranscript` coincide on the underlying words, `F.dhToCDHAdversary` and
   `F.cdhToDHKeyGuesser` transfer `WithinCDHPolyTime` and `WithinDHKeyGuessPolyTime` with exact
   zero `PolyControlBudget` overhead, giving `2 / 2 ^ n` two-way concrete `Game.SuccWithin`
   reductions between `(F.dhKeyExchangeProb setup).anonKEGame` and `F.cdhGame setup`, and
   asymptotic recovery (`F.CDH setup` and `KeyExchange.AnonKESecure`).

## Main definitions

* `Cslib.Crypto.KeyExchange.WithinKeyGuessControl`: finite-control `ControlProfile` admissibility
  for arbitrary `KeyExchange.KeyGuesser`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHPolyTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDHKeyGuessPolyTime`: concrete `PolyControlBudget`
  halting step-profile and finite-control admissibility predicates for `F.CDHAdversary` and
  `KeyExchange.KeyGuesser`.

## Main results

* `Cslib.Crypto.KeyExchange.anonKESecure_of_controlWithin`: asymptotic `KeyExchange.AnonKESecure`
  recovery from `WithinKeyGuessControl` `Game.SuccWithin` bounds and an inhabited PPT guesser
  class.
* `Cslib.Crypto.PrimeOrderGroupFamily.withinCDHPolyTime_dhToCDHAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.withinDHKeyGuessPolyTime_cdhToDHKeyGuesser`: exact
  zero-overhead finite-control budget transfers in both directions.
* `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchangeProb_succWithin_of_cdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_succWithin_of_dhKeyExchangeProb`: `2 / 2 ^ n`
  concrete `Game.SuccWithin` reductions for fair-coin Diffie–Hellman.
* `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_succWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.anonKESecure_of_succWithin`: asymptotic security
  recovery from concrete `PolyControlBudget` `Game.SuccWithin` bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.1 (Attack Game 10.1, Definition 10.1, p. 400) and Section 10.4.2 (pp. 407–408).
-/

public section

namespace Cslib.Crypto.KeyExchange

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- A `KeyGuesser` runs within finite-control profile `B` (`B.tapes`, `B.states`, `B.profile`)
on `encProd encUnary encT (n, t)`. -/
@[expose] def WithinKeyGuessControl {T : Type} {K : T → Type} (encT : T ↪ List Bool)
    (encK : (t : T) → K t ↪ List Bool) (n : ℕ) (B : ControlProfile)
    (adversary : KeyGuesser T K) : Prop :=
  WithinControlProfile (encProd encUnary encT) encBits n B fun input =>
    encK input.2 <$> adversary input.1 input.2

/-- Recover asymptotic `KeyExchange.AnonKESecure` from an inhabited PPT key-guesser class,
polynomial-time key-encoding recognizability, and finite-control `WithinKeyGuessControl`
`Game.SuccWithin` bounds whose error surface is negligible for every polynomially bounded step
profile. -/
theorem anonKESecure_of_controlWithin {T : Type} {K : T → Type} [∀ t, DecidableEq (K t)]
    {protocol : KeyExchange T K} {encT : T ↪ List Bool} {encK : (t : T) → K t ↪ List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hex : ∃ adversary : KeyGuesser T K, adversary.IsPPT encT encK)
    (hrec : KeyEncodingRecognizable encT encK)
    (hconc : Game.SuccWithin protocol.anonKEGame (WithinKeyGuessControl encT encK) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    protocol.AnonKESecure encT encK := by
  refine ⟨hex, hrec, fun adversary hadv => ?_⟩
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hconc n B adversary (hw n)

end Cslib.Crypto.KeyExchange

namespace Cslib.Crypto.PrimeOrderGroupFamily

open KeyExchange Probability Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Encoding agreement and concrete finite-control predicates -/

private theorem encCDHInput_eq_encProd_encDHTranscript (x : F.CDHInput) :
    F.encCDHInput x =
      encProd encUnary F.encDHTranscript
        (x.secParam, (⟨x.groupParameters, x.leftPublic, x.rightPublic⟩ : F.DHTranscript)) := by
  simp [encCDHInput_apply, encDHTranscript_apply, encProd_apply]

private theorem encProd_encDHTranscript_eq_encCDHInput (p : ℕ × F.DHTranscript) :
    encProd encUnary F.encDHTranscript p =
      F.encCDHInput ⟨p.1, p.2.groupParameters, p.2.aliceShare, p.2.bobShare⟩ :=
  (F.encCDHInput_eq_encProd_encDHTranscript
    ⟨p.1, p.2.groupParameters, p.2.aliceShare, p.2.bobShare⟩).symm

/-- Polynomial `PolyControlBudget` step-profile and finite-control predicate for `CDHAdversary`:
one uniform halting fair-coin machine with `k ≤ r.tapes` work tapes and `Nat.card State ≤
r.states` states realizes `adversary` in at most `r.eval |x|` steps on every `CDHInput` with
`x.secParam = n`. -/
@[expose] def WithinCDHPolyTime (n : ℕ) (r : PolyControlBudget)
    (adversary : F.CDHAdversary) : Prop :=
  ∃ T : F.CDHInput → ℕ,
    (∀ x : F.CDHInput, x.secParam = n → T x ≤ r.eval (F.encCDHInput x).length) ∧
    ComputesInControlTimeOn F.encCDHInput encBits r.tapes r.states T fun x =>
      F.encode x.groupParameters <$>
        adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Polynomial `PolyControlBudget` step-profile and finite-control predicate for `KeyGuesser`: one
uniform halting fair-coin machine with `k ≤ r.tapes` work tapes and `Nat.card State ≤ r.states`
states realizes `adversary` in at most `r.eval |input|` steps on every `(n, transcript)` input. -/
@[expose] def WithinDHKeyGuessPolyTime (n : ℕ) (r : PolyControlBudget)
    (adversary : KeyGuesser F.DHTranscript F.DHKey) : Prop :=
  ∃ T : ℕ × F.DHTranscript → ℕ,
    (∀ input : ℕ × F.DHTranscript, input.1 = n →
      T input ≤ r.eval (encProd encUnary F.encDHTranscript input).length) ∧
    ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits r.tapes r.states T
      fun input => F.encDHKey input.2 <$> adversary input.1 input.2

variable {F}

/-- Enlarging `PolyControlBudget` componentwise preserves `WithinCDHPolyTime`. -/
theorem WithinCDHPolyTime.mono {n : ℕ} {r₁ r₂ : PolyControlBudget} {adversary : F.CDHAdversary}
    (h : F.WithinCDHPolyTime n r₁ adversary) (hle : r₁.Le r₂) :
    F.WithinCDHPolyTime n r₂ adversary := by
  obtain ⟨T, hbound, hctrl⟩ := h
  obtain ⟨ht, hs, hc, hd⟩ := hle
  refine ⟨T, fun x hx => (hbound x hx).trans ?_,
    hctrl.mono ht hs fun _ => le_rfl⟩
  have h1 : 1 ≤ (F.encCDHInput x).length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right h1 hd)

/-- Enlarging `PolyControlBudget` componentwise preserves `WithinDHKeyGuessPolyTime`. -/
theorem WithinDHKeyGuessPolyTime.mono {n : ℕ} {r₁ r₂ : PolyControlBudget}
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (h : F.WithinDHKeyGuessPolyTime n r₁ adversary) (hle : r₁.Le r₂) :
    F.WithinDHKeyGuessPolyTime n r₂ adversary := by
  obtain ⟨T, hbound, hctrl⟩ := h
  obtain ⟨ht, hs, hc, hd⟩ := hle
  refine ⟨T, fun input hin => (hbound input hin).trans ?_,
    hctrl.mono ht hs fun _ => le_rfl⟩
  have h1 : 1 ≤ (encProd encUnary F.encDHTranscript input).length + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right h1 hd)

/-- Zero finite-control states rejects every `CDHAdversary` under `WithinCDHPolyTime`. -/
theorem WithinCDHPolyTime.not_within_zero_states {n k c d : ℕ} {adversary : F.CDHAdversary} :
    ¬ F.WithinCDHPolyTime n ⟨k, 0, c, d⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Zero finite-control states rejects every `KeyGuesser` under `WithinDHKeyGuessPolyTime`. -/
theorem WithinDHKeyGuessPolyTime.not_within_zero_states {n k c d : ℕ}
    {adversary : KeyGuesser F.DHTranscript F.DHKey} :
    ¬ F.WithinDHKeyGuessPolyTime n ⟨k, 0, c, d⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

private theorem computesInControlTimeOn_dhToCDHAdversary
    {adversary : KeyGuesser F.DHTranscript F.DHKey} {T : ℕ × F.DHTranscript → ℕ}
    {tapes states : ℕ}
    (hT : ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits tapes states T
      fun input => F.encDHKey input.2 <$> adversary input.1 input.2) :
    ComputesInControlTimeOn F.encCDHInput encBits tapes states
      (fun x : F.CDHInput => T (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩))
      fun x => F.encode x.groupParameters <$>
        F.dhToCDHAdversary adversary x.secParam x.groupParameters x.leftPublic x.rightPublic := by
  obtain ⟨k, State, hfin, machine, hk, hcard, hm⟩ := hT
  refine ⟨k, State, hfin, machine, hk, hcard, fun x => ?_⟩
  have henckey :
      ⇑(F.encDHKey ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩) = F.encode x.groupParameters :=
    funext fun key => F.encDHKey_apply ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩ key
  rw [F.encCDHInput_eq_encProd_encDHTranscript x]
  simpa only [dhToCDHAdversary, ← henckey] using
    hm (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩)

private theorem computesInControlTimeOn_cdhToDHKeyGuesser {adversary : F.CDHAdversary}
    {T : F.CDHInput → ℕ} {tapes states : ℕ}
    (hT : ComputesInControlTimeOn F.encCDHInput encBits tapes states T fun x =>
      F.encode x.groupParameters <$>
        adversary x.secParam x.groupParameters x.leftPublic x.rightPublic) :
    ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits tapes states
      (fun input : ℕ × F.DHTranscript =>
        T ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩)
      fun input => F.encDHKey input.2 <$> F.cdhToDHKeyGuesser adversary input.1 input.2 := by
  obtain ⟨k, State, hfin, machine, hk, hcard, hm⟩ := hT
  refine ⟨k, State, hfin, machine, hk, hcard, fun input => ?_⟩
  have henckey : ⇑(F.encDHKey input.2) = F.encode input.2.groupParameters :=
    funext fun key => F.encDHKey_apply input.2 key
  rw [F.encProd_encDHTranscript_eq_encCDHInput input]
  simpa only [cdhToDHKeyGuesser, henckey] using
    hm ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩

/-- `dhToCDHAdversary` preserves `WithinCDHPolyTime` with the exact same `PolyControlBudget`. -/
theorem withinCDHPolyTime_dhToCDHAdversary {n : ℕ} {r : PolyControlBudget}
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (hw : F.WithinDHKeyGuessPolyTime n r adversary) :
    F.WithinCDHPolyTime n r (F.dhToCDHAdversary adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun x => T (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩),
    fun x hsec => ?_, computesInControlTimeOn_dhToCDHAdversary hcomp⟩
  rw [F.encCDHInput_eq_encProd_encDHTranscript x]
  exact hbound _ hsec

/-- `cdhToDHKeyGuesser` preserves `WithinDHKeyGuessPolyTime` with the exact same
`PolyControlBudget`. -/
theorem withinDHKeyGuessPolyTime_cdhToDHKeyGuesser {n : ℕ} {r : PolyControlBudget}
    {adversary : F.CDHAdversary} (hw : F.WithinCDHPolyTime n r adversary) :
    F.WithinDHKeyGuessPolyTime n r (F.cdhToDHKeyGuesser adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun input => T ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩,
    fun input hsec => ?_, computesInControlTimeOn_cdhToDHKeyGuesser hcomp⟩
  rw [F.encProd_encDHTranscript_eq_encCDHInput input]
  exact hbound _ hsec

/-- Every uniform `CDHAdversary.IsPPT` adversary satisfies `WithinCDHPolyTime` at a single
constant `PolyControlBudget` independent of `n`. -/
theorem CDHAdversary.IsPPT.exists_withinCDHPolyTime {adversary : F.CDHAdversary}
    (h : adversary.IsPPT) :
    ∃ r : PolyControlBudget, ∀ n, F.WithinCDHPolyTime n r adversary := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact ⟨⟨k, Nat.card State, c, d⟩, fun _ =>
    ⟨t₀, fun x _ => hle x, k, State, hfin, machine, le_rfl, le_rfl, hm⟩⟩

/-- Every uniform `KeyGuesser.IsPPT` adversary satisfies `WithinDHKeyGuessPolyTime` at a single
constant `PolyControlBudget` independent of `n`. -/
theorem KeyGuesser.IsPPT.exists_withinDHKeyGuessPolyTime
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (h : adversary.IsPPT F.encDHTranscript F.encDHKey) :
    ∃ r : PolyControlBudget, ∀ n, F.WithinDHKeyGuessPolyTime n r adversary := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact ⟨⟨k, Nat.card State, c, d⟩, fun _ =>
    ⟨t₀, fun x _ => hle x, k, State, hfin, machine, le_rfl, le_rfl, hm⟩⟩

/-! ### Concrete two-way `Game.SuccWithin` transfers and asymptotic recovery -/

variable (F)

/-- **Concrete Diffie–Hellman key-guessing security from CDH:** finite-control `PolyControlBudget`
CDH security yields finite-control key-guessing security with `2 / 2 ^ n` fair-coin sampling loss
for `F.dhKeyExchangeProb setup` ([BonehShoup2023], Section 10.4.2). -/
theorem dhKeyExchangeProb_succWithin_of_cdh (setup : ℕ → PMF F.Desc)
    {ε : ℕ → PolyControlBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) F.WithinCDHPolyTime ε) :
    Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame F.WithinDHKeyGuessPolyTime
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hcdh.of_reduction F.dhToCDHAdversary (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinCDHPolyTime_dhToCDHAdversary hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  exact Game.succProbability_le_add_of_advantage_le
    (F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup adversary n)

/-- **Converse concrete reduction:** finite-control `PolyControlBudget` key-guessing security for
`F.dhKeyExchangeProb setup` yields finite-control CDH security with `2 / 2 ^ n` fair-coin sampling
loss. -/
theorem cdh_succWithin_of_dhKeyExchangeProb (setup : ℕ → PMF F.Desc)
    {ε : ℕ → PolyControlBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame F.WithinDHKeyGuessPolyTime ε) :
    Game.SuccWithin (F.cdhGame setup) F.WithinCDHPolyTime
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hke.of_reduction F.cdhToDHKeyGuesser (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinDHKeyGuessPolyTime_cdhToDHKeyGuesser hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  refine Game.succProbability_le_add_of_advantage_le ?_
  rw [Game.advantage_comm]
  exact F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup (F.cdhToDHKeyGuesser adversary) n

/-- **Asymptotic CDH recovery:** `WithinCDHPolyTime` `Game.SuccWithin` security with negligible
error at every fixed finite-control `PolyControlBudget` implies asymptotic `F.CDH setup`. -/
theorem cdh_of_succWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → PolyControlBudget → ℝ≥0}
    (h : Game.SuccWithin (F.cdhGame setup) F.WithinCDHPolyTime ε)
    (hneg : ∀ b : PolyControlBudget, Negligible fun n => ε n b) :
    F.CDH setup := by
  intro adversary hadv
  obtain ⟨r, hr⟩ := CDHAdversary.IsPPT.exists_withinCDHPolyTime hadv
  exact negligible_of_le (hneg r) fun n => h n r adversary (hr n)

/-- **Asymptotic key-guessing recovery:** `WithinDHKeyGuessPolyTime` `Game.SuccWithin` security for
an arbitrary protocol `protocol : KeyExchange F.DHTranscript F.DHKey` with negligible error at every
fixed finite-control `PolyControlBudget` and polynomial-time key-encoding recognizability implies
`protocol.AnonKESecure`. -/
theorem anonKESecure_of_succWithin {F : PrimeOrderGroupFamily}
    {protocol : KeyExchange F.DHTranscript F.DHKey} {ε : ℕ → PolyControlBudget → ℝ≥0}
    (hrec : KeyExchange.KeyEncodingRecognizable F.encDHTranscript F.encDHKey)
    (h : Game.SuccWithin protocol.anonKEGame F.WithinDHKeyGuessPolyTime ε)
    (hneg : ∀ b : PolyControlBudget, Negligible fun n => ε n b) :
    protocol.AnonKESecure F.encDHTranscript F.encDHKey := by
  refine ⟨F.exists_ppt_dhKeyGuesser, hrec, ?_⟩
  intro adversary hadv
  obtain ⟨r, hr⟩ := KeyGuesser.IsPPT.exists_withinDHKeyGuessPolyTime hadv
  exact negligible_of_le (hneg r) fun n => h n r adversary (hr n)

end Cslib.Crypto.PrimeOrderGroupFamily
