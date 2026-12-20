/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Refutations for Word-Level LSAG

This module lifts the unregistered intermediate non-asymptotic word-level LSAG reductions of
`CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability` (`lsagEufCmaGame_succProb_le`
and `lsagLinkabilityGame_succProb_le`, tracked in `#4088`, `#5285`, `#5293`, `#640`) to uniform
`PrimeOrderGroupFamily.WithinDiscreteLogControl` bounds, asymptotic security recovery from
finite-control bounds, and explicit concrete and asymptotic counterexamples showing the necessity of
unbounded group order (for `DiscreteLog`-based security) and superlogarithmic challenge length.

## Scope and limitations

* **Inherited intermediate security model (tracked in `#5293`, `#640`):** `lsagEufCmaGame` and
  `lsagLinkabilityGame` inherit `Unforgeability.lean`'s fixed-setup-tag-base (`h ← lsagTagBaseGen`),
  honest-ring EUF-CMA (no `Corrupt` oracle), and witnessed-corruption `t`-linkability model rather
  than Liu–Wei–Wong's (ACISP 2004) full ad-hoc `Corrupt` model with per-ring `H₂(ring)`.
* **Existential `ControlProfile` and realization boundary (`#4088`, `#5285`):**
  `lsagEufCmaGame_succProb_le_of_controlWithin` and
  `lsagLinkabilityGame_succProb_le_of_controlWithin` existentially quantify a
  `WithinDiscreteLogControl` `ControlProfile` `B` (independent of `n`, depending on the fixed
  scheme/setup parameters and adversary program) and polynomial schedules
  `(Q_real, ringMaxReal, Q_adv, ringMax)` rather than explicit `(t, q, εDL)` adversary bounds. For
  explicit `MultiTapePTM` machine parameters `(machine, c, dm)`, call `lsagEufCmaGame_succProb_le`
  and `lsagLinkabilityGame_succProb_le` in `Unforgeability.lean`.
* **Refutation witnesses:** `lsagSmallOrderForge` / `lsagSmallOrderLinkAdv` (`1`-`Hash`-query) and
  `lsagZeroQueryChallengeForge` / `lsagZeroQueryChallengeLinkAdv` (`0`-query) attack singleton
  sub-rings drawn from `lsagKeysGen`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagConcreteError`: concrete error surface
  parameterized by `(n, ringSize, chalBits, Q_real, ringMaxReal, Q_adv, ringMax, εDL)`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSmallOrderForge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSmallOrderLinkAdv`: `1`-`Hash`-query small-order
  EUF-CMA and `t`-linkability adversaries via shared `PrimeOrderGroupFamily.findExpAux`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagZeroQueryChallengeForge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagZeroQueryChallengeLinkAdv`: `0`-query
  adversaries guessing a zero challenge string of length `chalBits n`.

## Main results

* `DecodablePrimeOrderGroupFamily.lsagEufCmaGame_succProb_le_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.lsagLinkabilityGame_succProb_le_of_controlWithin`:
  intermediate uniform `WithinDiscreteLogControl` transfer bounds across all `n` (with one
  `n`-independent `ControlProfile` `B` and polynomial schedules `(Q_real, ringMaxReal, Q_adv,
  ringMax)`).
* `DecodablePrimeOrderGroupFamily.lsagFixedBaseHonestRingEufCmaSecure_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.lsagFixedBaseWitnessedLinkableSecure_of_controlWithin`:
  asymptotic recovery of `LSAGFixedBaseHonestRingEufCmaSecure` and
  `LSAGFixedBaseWitnessedLinkableSecure` from `WithinDiscreteLogControl` bounds.
* `DecodablePrimeOrderGroupFamily.succProbability_lsagEufCmaGame_smallOrder_eq_one`,
  `DecodablePrimeOrderGroupFamily.succProbability_lsagLinkabilityGame_smallOrder_eq_one`,
  `DecodablePrimeOrderGroupFamily.not_lsagEufCma_succWithin_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagLinkability_succWithin_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseHonestRingEufCmaSecure_of_smallOrder`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseWitnessedLinkableSecure_of_smallOrder`:
  exact `q = 1` concrete and asymptotic breaks under constant-bounded group order `F.order d ≤ M`.
* `DecodablePrimeOrderGroupFamily.succProbability_lsagEufCmaGame_zeroQueryChallenge_eq`,
  `DecodablePrimeOrderGroupFamily.succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq`,
  `DecodablePrimeOrderGroupFamily.not_lsagEufCma_succWithin_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagLinkability_succWithin_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseHonestRingEufCmaSecure_of_zeroQueryChallenge`,
  `DecodablePrimeOrderGroupFamily.not_lsagFixedBaseWitnessedLinkableSecure_of_zeroQueryChallenge`:
  exact `0`-query `(2 ^ chalBits n)⁻¹` tightness and asymptotic breaks whenever `2 ^ (-chalBits n)`
  is not negligible.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open Cslib.Probability.ControlTime
open _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Concrete error surface and uniform `WithinDiscreteLogControl` bounds -/

/-- Shared concrete error bound for word-level LSAG unforgeability and `t`-linkability under
two-pass forking discrete-logarithm extraction. -/
@[expose] noncomputable def lsagConcreteError
    (n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ) (εDL : ℝ) : ℝ :=
  let Q_fork := Q_adv + Q_adv + 1
  ((1 + ringSize : ℕ) : ℝ) / 2 ^ n +
    (Q_real : ℝ) * (((ringMaxReal + 1 : ℕ) : ℝ) / 2 ^ n +
      ((ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal) : ℕ) : ℝ) / 2 ^ chalBits) +
    (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
      ((Q_fork : ℝ) / 2 ^ chalBits +
        √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
          (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)))

private theorem lsagConcreteError_mono_dl {n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ}
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax ε₁ ≤
      lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax ε₂ := by
  dsimp only [lsagConcreteError]
  gcongr

/-! ### Uniform `WithinDiscreteLogControl` bounds and asymptotic recovery -/

private theorem lsagProgram_query_bounds_of_isOraclePPTOn
    {Out : Type} {encOut : Out ↪ List Bool}
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (pubC pubD dc dd : ℕ)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd) :
    let Q_real : ℕ → ℕ := fun n =>
      hprog.query_bounds.choose *
        (pubC * (n + 1) ^ pubD + 1) ^ hprog.query_bounds.choose_spec.choose
    let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
    ∀ (n : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n) := by
  intro Q_real ringMaxReal n d hWord pkList hlen
  obtain ⟨h1, h2⟩ := hprog.query_bounds.choose_spec.choose_spec (n, ⟨d, hWord, pkList⟩)
  have hpow : hprog.query_bounds.choose * ((encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, pkList⟩)).length + 1) ^ hprog.query_bounds.choose_spec.choose ≤ Q_real n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨h1.mono hpow, h2.mono fun req hreq _ => ?_⟩
  exact (hreqLen req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left
    (by omega : req.2.length + 1 ≤ Q_real n + 1) dd))

private theorem lsagGame_succProb_le_of_controlWithin
    {Out : Type} {encOut : Out ↪ List Bool} (isLink : Bool)
    (game : (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) → ℕ → Game)
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (hgame : ∀ {k : ℕ} {Control : Type} [Finite Control]
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
      (c dm pubC pubD dc dd n : ℕ),
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encOut <$> program a) s =
          ProbOracleComp.runWith oracle
            (_root_.Turing.MultiTapePTM.runOracle machine
              (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
              (encProd encUnary (encWordLSAGPublicInput F) a)) s) →
      (∀ w : List Bool,
        (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd) →
      ∀ (Q_real ringMaxReal : ℕ → ℕ),
      (∀ d ∈ (setup n).support, ∀ hWord pkList,
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤
          pubC * (n + 1) ^ pubD →
        (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false →
            (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n)) →
      (∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) →
      (∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
            List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
            pubC * (n + 1) ^ pubD) →
      (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (dc * (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup
            (F.lsagGenericDLAdversary isLink ringSize chalBits
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              (fun n => dc * (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm +
                c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1)
              (fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
              machine c dm pubC pubD) n) : ℝ)) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ, (Game.succProbability (game program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) := by
  obtain ⟨pubC, pubD, -, hlenIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨t₀, ht₀, hcomp₀⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprog
  obtain ⟨c, dm, htle⟩ := ht₀.exists_le
  obtain ⟨_, k, Control, _, machine, hmach⟩ := hcomp₀.mono htle
  obtain ⟨dc, dd, hreqLen⟩ := length_decoderWordLSAGSignReq_ring_le
  let qc := hprog.query_bounds.choose
  let qd := hprog.query_bounds.choose_spec.choose
  let Q_real : ℕ → ℕ := fun n => qc * (pubC * (n + 1) ^ pubD + 1) ^ qd
  let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
  let Q_adv : ℕ → ℕ := fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm
  let ringMax : ℕ → ℕ := fun n => dc * (Q_adv n + 1) ^ dd
  let Q_fork : ℕ → ℕ := fun n => Q_adv n + Q_adv n + 1
  let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv Q_fork Q_adv
    machine c dm pubC pubD
  have hpoly (a b : ℕ) {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
      ComputableInPolyTime (fun n => a * (f n + 1) ^ b) encUnary encUnary := by fun_prop
  have hpub : ComputableInPolyTime (fun n => pubC * (n + 1) ^ pubD) encUnary encUnary :=
    hpoly pubC pubD (by fun_prop)
  have hQreal : ComputableInPolyTime Q_real encUnary encUnary := hpoly qc qd hpub
  have hrmReal : ComputableInPolyTime ringMaxReal encUnary encUnary := hpoly dc dd hQreal
  have hQadv : ComputableInPolyTime Q_adv encUnary encUnary := hpoly c dm hpub
  have hrm : ComputableInPolyTime ringMax encUnary encUnary := hpoly dc dd hQadv
  have hQfork : ComputableInPolyTime Q_fork encUnary encUnary := by
    dsimp only [Q_fork]
    fun_prop
  have hdl : IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => dlAdv x.1 x.2) :=
    F.isPPTOn_lsagGenericDLAdversary isLink hring hchal hQadv hrm hQadv hQfork hQadv
      machine c dm pubC pubD
  obtain ⟨B, hB, hwith⟩ := exists_withinControlProfile_of_isPPTOn hdl
  refine ⟨B, Q_real, ringMaxReal, Q_adv, ringMax, hB, hQreal, hrmReal, hQadv, hrm, fun n => ?_⟩
  have hred := hgame machine c dm pubC pubD dc dd n
    (fun a _ _ Store oracle s => (hmach a Store oracle s).1) hreqLen Q_real ringMaxReal
    (fun d _ hWord pkList hlen =>
      F.lsagProgram_query_bounds_of_isOraclePPTOn hprog pubC pubD dc dd hreqLen n d hWord pkList
        hlen)
    (hchal_ord n) (hlenIdeal n)
  exact hred.trans (lsagConcreteError_mono_dl (NNReal.coe_le_coe.mpr (hdlog n B dlAdv (hwith n))))

/-- Intermediate uniform `WithinDiscreteLogControl` EUF-CMA bound (fixed-tag-base, honest-ring
model tracked in `#5293`, `#640`; existential `ControlProfile` tracked in `#4088`, `#5285`): any
`Game.SuccWithin` bound `εDL` against `WithinDiscreteLogControl F` transfers across all `n` with an
`n`-independent `ControlProfile` `B` (depending on the fixed scheme/setup parameters and `program`)
and polynomial schedules `(Q_real, ringMaxReal, Q_adv, ringMax)` to `lsagEufCmaGame`. -/
theorem lsagEufCmaGame_succProb_le_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge program) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ, (Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) :=
  F.lsagGame_succProb_le_of_controlWithin false
    (fun p m => F.lsagEufCmaGame setup ringSize chalBits p m) hdlog hring hchal hchal_ord hdesc
    hprog fun machine c dm pubC pubD dc dd n hrun hreqLen Q_real ringMaxReal =>
      F.lsagEufCmaGame_succProb_le setup ringSize chalBits machine c dm pubC pubD dc dd n hrun
        hreqLen Q_real ringMaxReal

/-- Intermediate uniform `WithinDiscreteLogControl` `t`-linkability bound (fixed-tag-base,
witnessed-corruption model tracked in `#5293`, `#640`; existential `ControlProfile` tracked in
`#4088`, `#5285`): any `Game.SuccWithin` bound `εDL` against `WithinDiscreteLogControl F` transfers
across all `n` with an `n`-independent `ControlProfile` `B` (depending on the fixed scheme/setup
parameters and `program`) and polynomial schedules `(Q_real, ringMaxReal, Q_adv, ringMax)` to
`lsagLinkabilityGame`. -/
theorem lsagLinkabilityGame_succProb_le_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      program) :
    ∃ (B : ControlProfile) (Q_real ringMaxReal Q_adv ringMax : ℕ → ℕ),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ComputableInPolyTime Q_adv encUnary encUnary ∧
      ComputableInPolyTime ringMax encUnary encUnary ∧
      ∀ n : ℕ,
        (Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) : ℝ) ≤
        lsagConcreteError n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
          (Q_adv n) (ringMax n) (εDL n B : ℝ) :=
  F.lsagGame_succProb_le_of_controlWithin true
    (fun p m => F.lsagLinkabilityGame setup ringSize chalBits p m) hdlog hring hchal hchal_ord hdesc
    hprog fun machine c dm pubC pubD dc dd n hrun hreqLen Q_real ringMaxReal =>
      F.lsagLinkabilityGame_succProb_le setup ringSize chalBits machine c dm pubC pubD dc dd n hrun
        hreqLen Q_real ringMaxReal

/-- **Asymptotic EUF-CMA recovery from finite-control `WithinDiscreteLogControl` bounds**:
concrete `Game.SuccWithin` bounds `εDL` against `WithinDiscreteLogControl F` that are
negligible along every polynomially bounded `ControlProfile` yield
`LSAGFixedBaseHonestRingEufCmaSecure`. -/
theorem lsagFixedBaseHonestRingEufCmaSecure_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits :=
  PrimeOrderGroupFamily.DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure
    (F.toPrimeOrderGroupFamily.discreteLog_of_controlWithin hdlog hneg)
    hring hchal hchal_ord hchal_neg hdesc

/-- **Asymptotic `t`-linkability recovery from finite-control `WithinDiscreteLogControl` bounds**:
concrete `Game.SuccWithin` bounds `εDL` against `WithinDiscreteLogControl F` that are
negligible along every polynomially bounded `ControlProfile` yield
`LSAGFixedBaseWitnessedLinkableSecure`. -/
theorem lsagFixedBaseWitnessedLinkableSecure_of_controlWithin
    {setup : ℕ → PMF F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits :=
  PrimeOrderGroupFamily.DiscreteLog.lsagFixedBaseWitnessedLinkableSecure
    (F.toPrimeOrderGroupFamily.discreteLog_of_controlWithin hdlog hneg)
    hring hchal hchal_ord hchal_neg hdesc

/-! ### `1`-query small-order refutations (unbounded group-order necessity) -/

/-- Bounded-order `1`-`Hash`-query (`0`-`Sign`-query) EUF-CMA forger: searches exponents `≤ M`
for the first ring key `pk₀`, opens a commitment at nonce `0`, queries the random oracle once at
`(pk₀, I, [], 0_G, 0_G)`, and closes the `1`-key ring signature. -/
def lsagSmallOrderForge (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGForge := do
  let (n, pub) := input
  let pk₀ := pub.ringKeys.headD []
  let skWord := F.toPrimeOrderGroupFamily.findExpAux pub.desc pk₀ M
  let I := F.lsagKeyImage pub.desc pub.tagBase skWord
  let zeroPt := F.smul (pub.desc, 0, F.encode pub.desc (F.generator pub.desc))
  let c₀ ← List.take (chalBits n) <$>
    ProbOracleComp.query (true, lsagHashPointWord [pk₀] I [] zeroPt zeroPt)
  let q := F.order pub.desc
  let s₀ := ((q - (ofBits c₀ * ofBits skWord) % q) % q).bits
  return ⟨[pk₀], [], ⟨I, c₀, [s₀]⟩⟩

/-- Bounded-order `1`-`Hash`-query (`0`-corruptions, `0`-`Sign`-query) `t`-linkability adversary
returning `[fg]` from `lsagSmallOrderForge`. -/
def lsagSmallOrderLinkAdv (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGLinkOut :=
  (fun fg => ⟨[], [fg]⟩) <$> F.lsagSmallOrderForge chalBits M input

/-- `lsagSmallOrderForge` is uniform strict oracle-PPT whenever `chalBits` is polynomial-time
computable. -/
theorem isOraclePPTOn_lsagSmallOrderForge {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) (M : ℕ) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
      (F.lsagSmallOrderForge chalBits M) := by
  have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_findExpAux M
  have hpt : ComputableInPolyTime (fun a : ℕ × WordLSAGPublicInput F =>
      lsagHashPointWord [a.2.ringKeys.headD []]
        (F.lsagKeyImage a.2.desc a.2.tagBase
          (F.toPrimeOrderGroupFamily.findExpAux a.2.desc (a.2.ringKeys.headD []) M))
        [] (F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc)))
        (F.smul (a.2.desc, 0, F.encode a.2.desc (F.generator a.2.desc))))
      (encProd encUnary (encWordLSAGPublicInput F)) encBits := by
    unfold lsagHashPointWord
    fun_prop
  have hord : ComputableInPolyTime
      (fun p : (ℕ × WordLSAGPublicInput F) × List Bool => F.order p.1.2.desc)
      (encProd (encProd encUnary (encWordLSAGPublicInput F)) encBits) encNat :=
    F.computableInPolyTime_order.comp (by fun_prop)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × WordLSAGPublicInput F) × List Bool =>
        ((F.order p.1.2.desc - (ofBits p.2 * ofBits (F.toPrimeOrderGroupFamily.findExpAux
          p.1.2.desc (p.1.2.ringKeys.headD []) M)) % F.order p.1.2.desc) %
          F.order p.1.2.desc).bits)
      (encProd (encProd encUnary (encWordLSAGPublicInput F)) encBits) encBits :=
    F.computableInPolyTime_mod_order_bits (by fun_prop)
      (ComputableInPolyTime.binary_sub' hord
        (ComputableInPolyTime.binary_mod' (by fun_prop) hord))
  unfold lsagSmallOrderForge
  exact (IsOraclePPTOn.query_take true hpt
    (by fun_prop : ComputableInPolyTime (fun a : ℕ × WordLSAGPublicInput F => chalBits a.1)
      (encProd encUnary (encWordLSAGPublicInput F)) encUnary)).map_with
    (f := fun a c₀ => (⟨[a.2.ringKeys.headD []], [],
      ⟨F.lsagKeyImage a.2.desc a.2.tagBase
        (F.toPrimeOrderGroupFamily.findExpAux a.2.desc (a.2.ringKeys.headD []) M), c₀,
        [((F.order a.2.desc - (ofBits c₀ * ofBits (F.toPrimeOrderGroupFamily.findExpAux
          a.2.desc (a.2.ringKeys.headD []) M)) % F.order a.2.desc) %
          F.order a.2.desc).bits]⟩⟩ : WordLSAGForge))
    (by fun_prop)

/-- `lsagSmallOrderLinkAdv` is uniform strict oracle-PPT whenever `chalBits` is polynomial-time
computable. -/
theorem isOraclePPTOn_lsagSmallOrderLinkAdv {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) (M : ℕ) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      (F.lsagSmallOrderLinkAdv chalBits M) :=
  (F.isOraclePPTOn_lsagSmallOrderForge hchal M).map (by fun_prop)

/-- `lsagSmallOrderForge` makes at most `1` oracle query on every input. -/
theorem isQueryBounded_lsagSmallOrderForge (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) :
    (F.lsagSmallOrderForge chalBits M input).IsQueryBounded 1 :=
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

/-- `lsagSmallOrderLinkAdv` makes at most `1` oracle query on every input. -/
theorem isQueryBounded_lsagSmallOrderLinkAdv (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) :
    (F.lsagSmallOrderLinkAdv chalBits M input).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (F.isQueryBounded_lsagSmallOrderForge chalBits M input)

private theorem lsagTagBaseGen_support_elem {n : ℕ} {d : F.Desc} {hWord : List Bool}
    (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support) :
    ∃ h : F.Carrier d, hWord = F.encode d h := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  rcases hh with ⟨β, _, h⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact ⟨(β : ZMod (F.order d)) • F.generator d, by rw [h, F.smul_encode]⟩

private theorem lsagKeysGen_support_head {ringLen n : ℕ} (hring : 1 ≤ ringLen) {d : F.Desc}
    {keyPairs : List (List Bool × List Bool)}
    (hkp : keyPairs ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    ∃ (α : ZMod (F.order d)) (tl : List (List Bool × List Bool)),
      keyPairs =
        (F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) :: tl := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hring
  rw [lsagKeysGen, OracleComp.replicate_succ, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hkp
  rcases hkp with ⟨hd, hhd, htl⟩
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at htl
  rcases htl with ⟨tl, -, rfl⟩
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] at hhd
  simp only [PMF.mem_support_map_iff] at hhd
  rcases hhd with ⟨α, _, rfl⟩
  exact ⟨α, tl, rfl⟩

private theorem lsagSmallOrderForge_commit_eq {M : ℕ} {d : F.Desc} (hd : F.order d ≤ M)
    (h : F.Carrier d) (α : ZMod (F.order d)) (cWord : List Bool) :
    let pk₀ := F.encode d (α • F.generator d)
    let skWord := F.toPrimeOrderGroupFamily.findExpAux d pk₀ M
    let I := F.lsagKeyImage d (F.encode d h) skWord
    let zeroPt := F.smul (d, 0, F.encode d (F.generator d))
    let s₀ := ((F.order d - (ofBits cWord * ofBits skWord) % F.order d) % F.order d).bits
    I = F.encode d (α • h) ∧
      F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ cWord = (zeroPt, zeroPt) := by
  intro pk₀ skWord I zeroPt s₀
  have hsk : (ofBits skWord : ZMod (F.order d)) = α :=
    F.toPrimeOrderGroupFamily.ofBits_findExpAux_eq d α M
      (Nat.le_trans (Nat.le_of_lt (ZMod.val_lt α)) hd)
  have hzero : zeroPt = F.encode d (0 : F.Carrier d) := by
    simp only [zeroPt, F.smul_encode, Nat.cast_zero, zero_smul]
  have hI : I = F.encode d (α • h) := by simp only [I, lsagKeyImage, F.smul_encode, hsk]
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hs_mod : (ofBits s₀ : ZMod (F.order d)) = -(ofBits cWord * α) := by
    simp only [s₀, ofBits_bits, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul, hsk]
  refine ⟨hI, ?_⟩
  dsimp only [lsagStepCommitWord]
  rw [hzero, hI]
  simp only [pk₀, F.smul_encode, F.add_encode, hs_mod]
  congr 1 <;> apply congrArg (F.encode d) <;> simp only [neg_smul, ← mul_smul, neg_add_cancel]

private theorem lsagSmallOrderForge_run_accept {M n m : ℕ} {d : F.Desc} (hd : F.order d ≤ M)
    {hWord : List Bool} (h : F.Carrier d) (hh : hWord = F.encode d h)
    (keyPairs : List (List Bool × List Bool)) (α : ZMod (F.order d))
    (tl : List (List Bool × List Bool))
    (hkp : keyPairs = (F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) ::
      tl) :
    let pkList := keyPairs.map Prod.fst
    ((ProbOracleComp.runWith (F.lsagWordROHandler n d m hWord keyPairs)
      (F.lsagSmallOrderForge (fun _ => m) M (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagVerifyWord d m hWord res.1.ring res.1.msg res.1.sig) res.2.table).bind fun ver =>
        PMF.pure (ver.1, res.1, res.2)) =
      (PMF.uniformOfFintype (BitString m)).map fun c =>
        let pk₀ := F.encode d (α • F.generator d)
        let skWord := F.toPrimeOrderGroupFamily.findExpAux d pk₀ M
        let I := F.lsagKeyImage d hWord skWord
        let s₀ := ((F.order d - (ofBits (List.ofFn c) * ofBits skWord) % F.order d) %
          F.order d).bits
        (true, ⟨[pk₀], [], ⟨I, List.ofFn c, [s₀]⟩⟩,
          { table := [(lsagHashPointWord [pk₀] I []
              (F.smul (d, 0, F.encode d (F.generator d)))
              (F.smul (d, 0, F.encode d (F.generator d))), List.ofFn c)]
            signedPairs := []
            signedHonestKeys := [] }) := by
  subst hh hkp
  dsimp only [lsagSmallOrderForge]
  simp only [List.map_cons, List.headD_cons]
  set pk₀ := F.encode d (α • F.generator d)
  set skWord := F.toPrimeOrderGroupFamily.findExpAux d pk₀ M
  set I := F.lsagKeyImage d (F.encode d h) skWord
  set zeroPt := F.smul (d, 0, F.encode d (F.generator d))
  set pt := lsagHashPointWord [pk₀] I [] zeroPt zeroPt
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, lsagWordROHandler, lsagHashStep, List.lookup_nil,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    ← PMF.bind_pure_comp, Function.comp_def, Prod.map_apply, id_eq]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
  have htake : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  rw [htake]
  set s₀ := ((F.order d - (ofBits (List.ofFn c) * ofBits skWord) % F.order d) % F.order d).bits
  obtain ⟨hI, hstep⟩ := F.lsagSmallOrderForge_commit_eq hd h α (List.ofFn c)
  have hIelem : F.isElem (d, I) = true := by
    dsimp only [I, skWord, pk₀]
    rw [hI, F.isElem_encode]
  have hfmt : F.lsagVerifyFormat d m (F.encode d h) [pk₀] ⟨I, List.ofFn c, [s₀]⟩ = true := by
    have hsc : F.lsagIsScalarWord d s₀ = true := by simp [s₀, lsagIsScalarWord]
    simp [lsagVerifyFormat, pk₀, F.isElem_encode, hIelem, hsc]
  have hpt : lsagHashPointWord [pk₀] I []
      (F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ (List.ofFn c)).1
      (F.lsagStepCommitWord d (F.encode d h) I pk₀ s₀ (List.ofFn c)).2 = pt := by
    dsimp only [pt, zeroPt, I, pk₀, skWord, s₀]
    rw [hstep]
  have hlu : List.lookup pt [(pt, List.ofFn c)] = some (List.ofFn c) := by
    simp
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map, List.length_singleton,
    OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind]
  dsimp only [lsagVerifyStep, lsagHashStep]
  simp only [List.getD_cons_zero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hpt, hlu, OracleComp.iterate_zero,
    PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, htake, beq_self_eq_true]

private theorem lsagSmallOrderForge_support_accept {M n m : ℕ} {d : F.Desc} (hd : F.order d ≤ M)
    (h : F.Carrier d) (α : ZMod (F.order d)) (tl : List (List Bool × List Bool))
    {fg : WordLSAGForge} {st : LSAGOracleState} {ver1 : Bool}
    {tbl1 : List (List Bool × List Bool)}
    (hfg : (fg, st) ∈ (ProbOracleComp.runWith
      (F.lsagWordROHandler n d m (F.encode d h)
        ((F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) :: tl))
      (F.lsagSmallOrderForge (fun _ => m) M
        (n, ⟨d, F.encode d h,
          ((F.encode d (α • F.generator d), F.toPrimeOrderGroupFamily.encScalar d α) :: tl).map
            Prod.fst⟩)) {}).support)
    (hver : (ver1, tbl1) ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m (F.encode d h) fg.ring fg.msg fg.sig) st.table).support) :
    ver1 = true ∧ fg.ring = [F.encode d (α • F.generator d)] ∧
      st.signedPairs = [] ∧ st.signedHonestKeys = [] := by
  have hmem : (ver1, fg, st) ∈ ((ProbOracleComp.runWith
      (F.lsagWordROHandler n d m (F.encode d h) _) _ {}).bind fun r =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagVerifyWord d m (F.encode d h) r.1.ring r.1.msg r.1.sig)
        r.2.table).bind fun v => PMF.pure (v.1, r.1, r.2)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨(fg, st), hfg,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨(ver1, tbl1), hver,
        (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  rw [F.lsagSmallOrderForge_run_accept hd h rfl _ α tl rfl, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨_, -, hc⟩
  rcases Prod.mk.inj hc with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Exact `q = 1` small-order EUF-CMA break**: whenever `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`, `lsagSmallOrderForge chalBits M` succeeds with exact
probability `1`. -/
theorem succProbability_lsagEufCmaGame_smallOrder_eq_one (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {M n : ℕ} (hring : 1 ≤ ringSize n)
    (hord : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability
      (F.lsagEufCmaGame setup ringSize chalBits (F.lsagSmallOrderForge chalBits M) n) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ((PMF.map_id _).symm.trans
    (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_))
  dsimp only [lsagEufCmaGame] at hb
  supp_cases hb with ⟨d, hd, hWord, hh, kp, hkp, res, hres, ver, hver, rfl⟩
  obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
  obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
  obtain ⟨hver1, hring1, hsp, _⟩ :=
    F.lsagSmallOrderForge_support_accept (hord d hd) h α tl hres hver
  simp [lsagEufCmaAccept, hver1, hring1, hsp]

/-- **Exact `q = 1` small-order `t`-linkability break**: whenever `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`, `lsagSmallOrderLinkAdv chalBits M` succeeds with exact
probability `1`. -/
theorem succProbability_lsagLinkabilityGame_smallOrder_eq_one (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {M n : ℕ} (hring : 1 ≤ ringSize n)
    (hord : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability
      (F.lsagLinkabilityGame setup ringSize chalBits (F.lsagSmallOrderLinkAdv chalBits M) n) =
      1 := by
  refine Game.succProbability_eq_one_iff.mpr ((PMF.map_id _).symm.trans
    (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_))
  dsimp only [lsagLinkabilityGame, lsagSmallOrderLinkAdv] at hb
  supp_cases hb with ⟨d, hd, hWord, hh, kp, hkp, res, hres, ver, hver, rfl⟩
  obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
  obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨⟨fg, st'⟩, hfg, hresEq⟩
  rcases Prod.mk.inj hresEq with ⟨hres1, hres2⟩
  dsimp only [Prod.map, id_eq] at hres1 hres2
  rw [← hres1, ← hres2] at hver
  simp only [List.mapM_cons, List.mapM_nil, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hver
  rcases hver with ⟨⟨ver1, tbl1⟩, hv1, rfl⟩
  obtain ⟨hver1, hring1, _, hshk⟩ :=
    F.lsagSmallOrderForge_support_accept (hord d hd) h α tl hfg hv1
  simp [← hres1, ← hres2, lsagLinkabilityAccept, lsagValidCorruptPairs, lsagAllUnlinked,
    hver1, hring1, hshk]

/-- **Concrete EUF-CMA small-order refutation**: no `Game.SuccWithin` bound `ε n r < 1` can hold
against any resource class admitting `lsagSmallOrderForge chalBits M` when `1 ≤ ringSize n` and
`∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagEufCma_succWithin_of_smallOrder {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {M n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagSmallOrderForge chalBits M))
    (hring : 1 ≤ ringSize n) (hord : ∀ d ∈ (setup n).support, F.order d ≤ M)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun prog m => F.lsagEufCmaGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagSmallOrderForge chalBits M) hwithin
    (by rwa [F.succProbability_lsagEufCmaGame_smallOrder_eq_one setup ringSize chalBits hring hord])

/-- **Concrete `t`-linkability small-order refutation**: no `Game.SuccWithin` bound `ε n r < 1`
can hold against any resource class admitting `lsagSmallOrderLinkAdv chalBits M` when
`1 ≤ ringSize n` and `∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagLinkability_succWithin_of_smallOrder {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {M n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagSmallOrderLinkAdv chalBits M))
    (hring : 1 ≤ ringSize n) (hord : ∀ d ∈ (setup n).support, F.order d ≤ M)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun prog m => F.lsagLinkabilityGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagSmallOrderLinkAdv chalBits M) hwithin
    (by
      rwa [F.succProbability_lsagLinkabilityGame_smallOrder_eq_one setup ringSize chalBits
        hring hord])

/-- **Asymptotic EUF-CMA necessity of growing group order**: `lsagSmallOrderForge` refutes
`LSAGFixedBaseHonestRingEufCmaSecure` (without assuming `DiscreteLog`) whenever `chalBits` is
polynomial-time computable and infinitely often `1 ≤ ringSize n` with constant-bounded group order
`∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagFixedBaseHonestRingEufCmaSecure_of_smallOrder
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      1 ≤ ringSize n ∧ ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ¬ F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsec _ (F.isOraclePPTOn_lsagSmallOrderForge hchal M))
  exact hfreq.mono fun n ⟨hring, hord⟩ =>
    (F.succProbability_lsagEufCmaGame_smallOrder_eq_one setup ringSize chalBits hring hord).ge

/-- **Asymptotic `t`-linkability necessity of growing group order**: `lsagSmallOrderLinkAdv`
refutes `LSAGFixedBaseWitnessedLinkableSecure` (without assuming `DiscreteLog`) whenever `chalBits`
is polynomial-time computable and infinitely often `1 ≤ ringSize n` with constant-bounded group
order `∀ d ∈ (setup n).support, F.order d ≤ M`. -/
theorem not_lsagFixedBaseWitnessedLinkableSecure_of_smallOrder
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      1 ≤ ringSize n ∧ ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ¬ F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsec _ (F.isOraclePPTOn_lsagSmallOrderLinkAdv hchal M))
  exact hfreq.mono fun n ⟨hring, hord⟩ =>
    (F.succProbability_lsagLinkabilityGame_smallOrder_eq_one setup ringSize chalBits hring hord).ge

/-! ### `0`-query challenge-guessing refutations (`hchal_neg` necessity) -/

/-- Zero-query challenge-guessing EUF-CMA forger: guesses `c₀ = 0^m`, `s₀ = []` (`0`), and
`I = pk₀` on the singleton ring `[pk₀]`, succeeding with exact probability `2 ^ (-chalBits n)`. -/
@[expose] def lsagZeroQueryChallengeForge (chalBits : ℕ → ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGForge :=
  let (n, pub) := input
  let pk₀ := pub.ringKeys.headD []
  return ⟨[pk₀], [], ⟨pk₀, List.replicate (chalBits n) false, [[]]⟩⟩

/-- Zero-query challenge-guessing `t`-linkability adversary returning `[fg]` from
`lsagZeroQueryChallengeForge`. -/
@[expose] def lsagZeroQueryChallengeLinkAdv (chalBits : ℕ → ℕ)
    (input : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool WordLSAGLinkOut :=
  (fun fg => ⟨[], [fg]⟩) <$> F.lsagZeroQueryChallengeForge chalBits input

/-- `lsagZeroQueryChallengeForge` is uniform strict oracle-PPT whenever `chalBits` is
polynomial-time computable. -/
theorem isOraclePPTOn_lsagZeroQueryChallengeForge {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge
      (F.lsagZeroQueryChallengeForge chalBits) := by
  have _ := (ComputableInPolyTime.bitsReplicate false).comp
    (hchal.comp (ComputableInPolyTime.fst encUnary (encWordLSAGPublicInput F)))
  unfold lsagZeroQueryChallengeForge
  exact (by fun_prop : ComputableInPolyTime
    (fun input : ℕ × WordLSAGPublicInput F => (⟨[input.2.ringKeys.headD []], [],
      ⟨input.2.ringKeys.headD [], List.replicate (chalBits input.1) false, [[]]⟩⟩ :
      WordLSAGForge)) _ _).isOraclePPTOn

/-- `lsagZeroQueryChallengeLinkAdv` is uniform strict oracle-PPT whenever `chalBits` is
polynomial-time computable. -/
theorem isOraclePPTOn_lsagZeroQueryChallengeLinkAdv {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut
      (F.lsagZeroQueryChallengeLinkAdv chalBits) :=
  (F.isOraclePPTOn_lsagZeroQueryChallengeForge hchal).map (by fun_prop)

private theorem lsagZeroQueryChallenge_verify_prob {m : ℕ} {d : F.Desc}
    {hWord pk₀ : List Bool} (hh : F.isElem (d, hWord) = true) (hpk : F.isElem (d, pk₀) = true) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord [pk₀] []
        ⟨pk₀, List.replicate m false, [[]]⟩) []).map Prod.fst) true =
      ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsc : F.lsagIsScalarWord d [] = true := by
    simp [lsagIsScalarWord, ofBits]
  have hfmt : F.lsagVerifyFormat d m hWord [pk₀] ⟨pk₀, List.replicate m false, [[]]⟩ = true := by
    simp [lsagVerifyFormat, hh, hpk, hsc]
  have heq : ∀ c : BitString m,
      (List.take m (List.ofFn c) == List.replicate m false) = decide (c = fun _ => false) := by
    intro c
    have htake : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
    rw [htake, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro hc
      funext i
      simpa using congrArg (fun l : List Bool => l[(i : ℕ)]?) hc
    · rintro rfl
      ext i b
      simp
  have hdist :
      PMF.map Prod.fst (PMF.map (Prod.map (fun final => final.2 == List.replicate m false) id)
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (F.lsagVerifyStep d m hWord [pk₀] [] ⟨pk₀, List.replicate m false, [[]]⟩
            (0, List.replicate m false) >>=
            OracleComp.iterate 0
              (F.lsagVerifyStep d m hWord [pk₀] [] ⟨pk₀, List.replicate m false, [[]]⟩))
          [])) =
        (PMF.uniformOfFintype (BitString m)).map fun c => decide (c = fun _ => false) := by
    dsimp only [lsagVerifyStep]
    simp only [List.getD_cons_zero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, lsagHashStep, List.lookup_nil,
      OracleComp.iterate_zero, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
    simp only [PMF.pure_bind, Prod.map_apply, id_eq, heq]
  have hsum : ((PMF.uniformOfFintype (BitString m)).map fun c =>
      decide (c = fun _ => false)) true = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Cslib.Probability.PMF.map_decide_eq_apply_true]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [lsagVerifyWord, ite_eq_left hfmt, ProbOracleComp.runWith_map, List.length_singleton,
    OracleComp.iterate_succ_bind, hdist]
  exact hsum

private theorem lsagZeroQueryChallenge_bind_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {n : ℕ} (hring : 1 ≤ ringSize n)
    (body : F.Desc → List Bool → List (List Bool × List Bool) → Game)
    (hbody : ∀ (d : F.Desc) (h : F.Carrier d) (α : ZMod (F.order d))
      (tl : List (List Bool × List Bool)),
      let pk₀ := F.encode d (α • F.generator d)
      body d (F.encode d h) ((pk₀, F.toPrimeOrderGroupFamily.encScalar d α) :: tl) =
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
          (F.lsagVerifyWord d (chalBits n) (F.encode d h) [pk₀] []
            ⟨pk₀, List.replicate (chalBits n) false, [[]]⟩) []).map Prod.fst) :
    Game.succProbability ((setup n).bind fun d =>
      (ProbComp.eval (F.lsagTagBaseGen n d)).bind fun hWord =>
      (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind fun kp =>
        body d hWord kp) = (1 / 2 ^ chalBits n : ℝ≥0) := by
  refine Game.succProbability_bind_eq_of_support _ fun d _ =>
    Game.succProbability_bind_eq_of_support _ fun hWord hh =>
      Game.succProbability_bind_eq_of_support _ fun kp hkp => ?_
  obtain ⟨h, rfl⟩ := F.lsagTagBaseGen_support_elem hh
  obtain ⟨α, tl, rfl⟩ := F.lsagKeysGen_support_head hring hkp
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  rw [hbody d h α tl, F.lsagZeroQueryChallenge_verify_prob (m := chalBits n)
    (F.isElem_encode d h) (F.isElem_encode d (α • F.generator d))]
  simp [ENNReal.coe_inv]

/-- **Exact `0`-query EUF-CMA challenge-guessing probability**: whenever `1 ≤ ringSize n`,
`lsagZeroQueryChallengeForge chalBits` wins `lsagEufCmaGame` with probability
`(1 / 2 ^ chalBits n : ℝ≥0)` (`= 1` when `chalBits n = 0`). -/
theorem succProbability_lsagEufCmaGame_zeroQueryChallenge_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {n : ℕ} (hring : 1 ≤ ringSize n) :
    Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeForge chalBits) n) = (1 / 2 ^ chalBits n : ℝ≥0) := by
  refine F.lsagZeroQueryChallenge_bind_eq setup ringSize chalBits hring _ fun d h α tl => ?_
  dsimp only [lsagZeroQueryChallengeForge]
  simp only [List.map_cons, List.headD_cons, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun ver => congrArg PMF.pure (by simp [lsagEufCmaAccept]))

/-- **Exact `0`-query `t`-linkability challenge-guessing probability**: whenever `1 ≤ ringSize n`,
`lsagZeroQueryChallengeLinkAdv chalBits` wins `lsagLinkabilityGame` with probability
`(1 / 2 ^ chalBits n : ℝ≥0)` (`= 1` when `chalBits n = 0`). -/
theorem succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) {n : ℕ} (hring : 1 ≤ ringSize n) :
    Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits
      (F.lsagZeroQueryChallengeLinkAdv chalBits) n) = (1 / 2 ^ chalBits n : ℝ≥0) := by
  refine F.lsagZeroQueryChallenge_bind_eq setup ringSize chalBits hring _ fun d h α tl => ?_
  dsimp only [lsagZeroQueryChallengeLinkAdv, lsagZeroQueryChallengeForge]
  simp only [List.map_cons, List.headD_cons, map_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, List.mapM_cons, List.mapM_nil, ← PMF.bind_pure_comp,
    Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun ver => congrArg PMF.pure
    (by simp [lsagLinkabilityAccept, lsagValidCorruptPairs, lsagAllUnlinked]))

/-- **Concrete EUF-CMA challenge-guessing refutation**: no `Game.SuccWithin` bound
`ε n r < 1 / 2 ^ chalBits n` can hold against any resource class admitting the `0`-query forger
`lsagZeroQueryChallengeForge chalBits` when `1 ≤ ringSize n`. -/
theorem not_lsagEufCma_succWithin_of_zeroQueryChallenge {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagZeroQueryChallengeForge chalBits))
    (hring : 1 ≤ ringSize n) (hlt : ε n r < (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ Game.SuccWithin (fun prog m => F.lsagEufCmaGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagZeroQueryChallengeForge chalBits) hwithin
    (by rwa [F.succProbability_lsagEufCmaGame_zeroQueryChallenge_eq setup ringSize chalBits hring])

/-- **Concrete `t`-linkability challenge-guessing refutation**: no `Game.SuccWithin` bound
`ε n r < 1 / 2 ^ chalBits n` can hold against any resource class admitting the `0`-query
adversary `lsagZeroQueryChallengeLinkAdv chalBits` when `1 ≤ ringSize n`. -/
theorem not_lsagLinkability_succWithin_of_zeroQueryChallenge {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {Within : ℕ → Resource →
      (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.lsagZeroQueryChallengeLinkAdv chalBits))
    (hring : 1 ≤ ringSize n) (hlt : ε n r < (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ Game.SuccWithin (fun prog m => F.lsagLinkabilityGame setup ringSize chalBits prog m)
        Within ε :=
  Game.SuccWithin.not_of_lt n r (F.lsagZeroQueryChallengeLinkAdv chalBits) hwithin
    (by
      rwa [F.succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq setup ringSize chalBits
        hring])

/-- **Asymptotic EUF-CMA necessity of super-logarithmic `chalBits`**: whenever `chalBits` is
polynomial-time computable, `1 ≤ ringSize n` eventually, and `(1 / 2 ^ chalBits n : ℝ≥0)` is not
negligible, `LSAGFixedBaseHonestRingEufCmaSecure` fails even against `0`-query adversaries. -/
theorem not_lsagFixedBaseHonestRingEufCmaSecure_of_zeroQueryChallenge
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hring : ∀ᶠ n in Filter.atTop, 1 ≤ ringSize n)
    (hnotneg : ¬ Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := fun hsec =>
  hnotneg (negligible_of_eventually_le
    (hsec _ (F.isOraclePPTOn_lsagZeroQueryChallengeForge hchal))
    (hring.mono fun _ hn =>
      (F.succProbability_lsagEufCmaGame_zeroQueryChallenge_eq setup ringSize chalBits hn).ge))

/-- **Asymptotic `t`-linkability necessity of super-logarithmic `chalBits`**: whenever `chalBits` is
polynomial-time computable, `1 ≤ ringSize n` eventually, and `(1 / 2 ^ chalBits n : ℝ≥0)` is not
negligible, `LSAGFixedBaseWitnessedLinkableSecure` fails even against `0`-query adversaries. -/
theorem not_lsagFixedBaseWitnessedLinkableSecure_of_zeroQueryChallenge
    (setup : ℕ → PMF F.Desc) {ringSize chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hring : ∀ᶠ n in Filter.atTop, 1 ≤ ringSize n)
    (hnotneg : ¬ Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0)) :
    ¬ F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := fun hsec =>
  hnotneg (negligible_of_eventually_le
    (hsec _ (F.isOraclePPTOn_lsagZeroQueryChallengeLinkAdv hchal))
    (hring.mono fun _ hn =>
      (F.succProbability_lsagLinkabilityGame_zeroQueryChallenge_eq setup ringSize chalBits hn).ge))

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
