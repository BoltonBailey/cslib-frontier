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
# Concrete Fixed-Machine Security Bounds and Refutations for Word-Level LSAG

This module lifts the unregistered intermediate non-asymptotic word-level LSAG reductions of
`CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability` (`lsagEufCmaGame_succProb_le`
and `lsagLinkabilityGame_succProb_le`, tracked in `#4088`, `#5285`, `#5293`, `#640`) to
fixed-machine `Game.SuccWithin` concrete security bounds under `WithinDiscreteLogControl` (with
explicit step, query, and ring-size schedules and `< 1` parameter-regime criteria), asymptotic
security recovery on growing-order group families, and explicit concrete and asymptotic refutations
showing the necessity of growing group order (for asymptotic `DiscreteLog`-based security) and
superlogarithmic challenge length.

## Scope and limitations

* **Inherited intermediate security model (tracked in `#5293`, `#640`):** `lsagEufCmaGame` and
  `lsagLinkabilityGame` inherit `Unforgeability.lean`'s fixed-setup-tag-base (`h ← lsagTagBaseGen`),
  honest-ring EUF-CMA (no `Corrupt` oracle), and witnessed-corruption `t`-linkability model rather
  than Liu-Wei-Wong's (ACISP 2004) full ad-hoc `Corrupt` model with per-ring `H₂(ring)`.
* **Fixed-machine finite-control concrete bounds (`#4088`, `#5285`):**
  `LSAGWithinMachineBudget` fixes one finite-control `MultiTapePTM` `machine` and explicit
  polynomial step/input-length constants `(c, dm, pubC, pubD)` outside `Game.SuccWithin`, and
  exposes explicit query and signing-ring budgets `(Q_real, ringMaxReal)` as the resource argument
  of `Game.SuccWithin` alongside explicit reduction schedules
  `Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm` and `ringMax n = Q_adv n + 1` (via
  `length_decoderWordLSAGSignReq_ring_le_self`, no post-adversary `∃` over query or step schedules).
  `exists_withinDiscreteLogControl_lsagGenericDLAdversary` certifies a single polynomially bounded
  `ControlProfile` `B` depending only on `(F, isLink, ringSize, chalBits, machine, c, dm, pubC,
  pubD)` (hoisted outside `setup`, `εDL`, `n`, `budget`, and `program`), while computing `(B.tapes,
  B.states, B.profile)` explicitly as a closed formula of `(k, |Control|, c, dm)` remains tracked
  under `#5285`.
* **Growing-order families vs. fixed-order curves:**
  Both asymptotic recovery (`lsagFixedBaseHonestRingEufCmaSecure_of_controlWithin`,
  `lsagFixedBaseWitnessedLinkableSecure_of_controlWithin`) and the hoisted existential-profile
  reductions (`exists_lsagEufCma_succWithin_of_machine`,
  `exists_lsagLinkability_succWithin_of_machine`) are meaningful only on growing-order group
  families (such as `schnorrDecodableGroups`, where `setup` ranges over unbounded group orders
  inside `∃ B`). On any fixed-order curve (`F.Desc = Unit`, including `ristretto255`, `P-256`,
  and `P-384`), asymptotic security fails, and an existential `B : ControlProfile` constrained only
  by `PolynomiallyBounded B.profile` cannot exclude brute-force discrete-log profiles of cost
  exceeding `F.order ()` (which force `εDL n B ≥ 1` and `lsagConcreteError ≥ 4 * √2 > 1`).
  Non-vacuous concrete security on fixed-order curves requires supplying an explicit quantitative
  `ControlProfile` `B` (with bounds strictly below `F.order ()`, tracked under `#5285`) directly to
  the zero-existential transfers `lsagEufCma_succWithin_of_withinDiscreteLogControl` and
  `lsagLinkability_succWithin_of_withinDiscreteLogControl`, or a bounded-width concrete model.
* **Refutation witnesses:** `lsagSmallOrderForge` / `lsagSmallOrderLinkAdv` (`1`-`Hash`-query) and
  `lsagZeroQueryChallengeForge` / `lsagZeroQueryChallengeLinkAdv` (`0`-query) attack singleton
  sub-rings drawn from `lsagKeysGen`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagConcreteError`: concrete error surface
  parameterized by `(n, ringSize, chalBits, Q_real, ringMaxReal, Q_adv, ringMax, εDL)`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGWithinMachineBudget`: fixed-machine concrete
  admissibility predicate parameterized by `(n, (Q_real, ringMaxReal))`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSmallOrderForge`,
  `lsagSmallOrderLinkAdv`: `1`-`Hash`-query small-order
  EUF-CMA and `t`-linkability adversaries via shared `PrimeOrderGroupFamily.findExpAux`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagZeroQueryChallengeForge`,
  `lsagZeroQueryChallengeLinkAdv`: `0`-query
  adversaries guessing a zero challenge string of length `chalBits n`.

## Main results

* `DecodablePrimeOrderGroupFamily.lsagConcreteError_nonneg`,
  `DecodablePrimeOrderGroupFamily.lsagConcreteError_lt_one`: nonnegativity and explicit `< 1`
  concrete parameter-regime criterion without square roots in hypotheses.
* `DecodablePrimeOrderGroupFamily.length_decoderWordLSAGSignReq_ring_le_self`: explicit linear
  bound `(decoderWordLSAGSignReq.decode w).ring.length ≤ w.length`.
* `DecodablePrimeOrderGroupFamily.exists_withinDiscreteLogControl_lsagGenericDLAdversary`:
  finite-control `WithinDiscreteLogControl` certificate for `lsagGenericDLAdversary` with explicit
  `(Q_adv, ringMax)` schedules.
* `DecodablePrimeOrderGroupFamily.lsagEufCma_succWithin_of_withinDiscreteLogControl`,
  `DecodablePrimeOrderGroupFamily.lsagLinkability_succWithin_of_withinDiscreteLogControl`:
  zero-existential fixed-machine `Game.SuccWithin` reductions for an explicit `ControlProfile` `B`.
* `DecodablePrimeOrderGroupFamily.exists_lsagEufCma_succWithin_of_machine`,
  `DecodablePrimeOrderGroupFamily.exists_lsagLinkability_succWithin_of_machine`:
  hoisted growing-family `Game.SuccWithin` reductions under `WithinDiscreteLogControl` with `∃ B`
  hoisted before `∀ setup`, `∀ εDL`, `n`, `budget`, and `program`.
* `DecodablePrimeOrderGroupFamily.lsagFixedBaseHonestRingEufCmaSecure_of_controlWithin`,
  `DecodablePrimeOrderGroupFamily.lsagFixedBaseWitnessedLinkableSecure_of_controlWithin`:
  asymptotic recovery of `LSAGFixedBaseHonestRingEufCmaSecure` and
  `LSAGFixedBaseWitnessedLinkableSecure` from `WithinDiscreteLogControl` bounds on growing-order
  group families.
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

/-- `lsagConcreteError` is always nonnegative. -/
theorem lsagConcreteError_nonneg (n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ)
    (εDL : ℝ) :
    0 ≤ lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax εDL := by
  dsimp only [lsagConcreteError]
  positivity

/-- Elementary `< 1` regime criterion for `lsagConcreteError` without square roots in the
hypotheses: splits the `2 ^ (-n)` statistical slack (`< 1 / 4`), the `2 ^ (-chalBits)` hash-query
slack (`≤ 1 / 4`), and the forking square-root term (`≤ 1 / 2`). -/
theorem lsagConcreteError_lt_one {n ringSize chalBits Q_real ringMaxReal Q_adv ringMax : ℕ}
    {εDL : ℝ}
    (hn : 4 * (1 + ringSize + Q_real * (ringMaxReal + 1)) < 2 ^ n)
    (hchal : 4 * (Q_real * (ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal)) +
        dyadicSize Q_adv * dyadicSize (Q_adv + Q_adv + 1) * (Q_adv + Q_adv + 1)) ≤ 2 ^ chalBits)
    (hfork : 4 * ((dyadicSize Q_adv * dyadicSize (Q_adv + Q_adv + 1) : ℕ) : ℝ) ^ 2 *
        (((Q_adv + Q_adv + 1 : ℕ) : ℝ) * (dyadicSize ringSize : ℝ) *
          (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)) ≤ 1) :
    lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax εDL < 1 := by
  set Q_fork := Q_adv + Q_adv + 1
  set K : ℕ := dyadicSize Q_adv * dyadicSize Q_fork
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.mul_pos (dyadicSize_pos Q_adv) (dyadicSize_pos Q_fork)
  have h1 : (((1 + ringSize + Q_real * (ringMaxReal + 1) : ℕ) : ℝ) / 2 ^ n) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hnat : ((4 * (1 + ringSize + Q_real * (ringMaxReal + 1)) : ℕ) : ℝ) <
        ((2 ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr hn
    push_cast at hnat ⊢
    linarith
  have h2 : (((Q_real * (ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal)) +
      K * Q_fork : ℕ) : ℝ) / 2 ^ chalBits) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : ((4 * (Q_real * (ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal)) +
        K * Q_fork) : ℕ) : ℝ) ≤ ((2 ^ chalBits : ℕ) : ℝ) := Nat.cast_le.mpr hchal
    push_cast at hnat ⊢
    linarith
  have h3 : (K : ℝ) * √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
      (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)) ≤ 1 / 2 := by
    have hsq : √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
        (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)) ≤ 1 / (2 * (K : ℝ)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      linarith
    calc (K : ℝ) * √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
            (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))
        ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) := mul_le_mul_of_nonneg_left hsq hKpos.le
      _ = 1 / 2 := by field_simp [hKpos.ne']
  have hsplit : lsagConcreteError n ringSize chalBits Q_real ringMaxReal Q_adv ringMax εDL =
      (((1 + ringSize + Q_real * (ringMaxReal + 1) : ℕ) : ℝ) / 2 ^ n) +
      (((Q_real * (ringMaxReal * (Q_real * max 1 ringMaxReal + ringMaxReal)) +
        K * Q_fork : ℕ) : ℝ) / 2 ^ chalBits) +
      (K : ℝ) * √((Q_fork : ℝ) * (dyadicSize ringSize : ℝ) *
        (εDL + ((1 + ringSize + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)) := by
    dsimp only [lsagConcreteError, Q_fork, K]
    push_cast
    ring
  rw [hsplit]
  linarith

/-! ### Fixed-machine concrete `WithinDiscreteLogControl` bounds and asymptotic recovery -/

/-- Every decoded LSAG signing request has ring length at most the raw query word length. -/
theorem length_decoderWordLSAGSignReq_ring_le_self (w : List Bool) :
    (decoderWordLSAGSignReq.decode w).ring.length ≤ w.length := by
  have hframes : ∀ u : List Bool, (frames u).length ≤ u.length := fun u => by
    induction u using frames.induct with
    | case1 => simp
    | case2 u hu ih =>
      rw [frames_of_ne_nil hu, List.length_cons]
      have hlt := length_dropDelimited_lt hu
      omega
  change ((frames (Cslib.Encoding.undelimit w)).map id).length ≤ w.length
  rw [List.length_map]
  exact (hframes _).trans (Cslib.Encoding.length_undelimit_le w)

/-- Concrete fixed-machine admissibility for an LSAG oracle adversary at security parameter `n`
and explicit `(Q_real, ringMaxReal)` query/signing-ring budget: `program` agrees with
`machine.runOracle (c * (len + 1) ^ dm)` on all parameter-`n` inputs of encoded length at most
`pubC * (n + 1) ^ pubD`, makes at most `budget.1` external oracle queries, and issues `Sign`
queries of ring length at most `budget.2`. -/
@[expose] def LSAGWithinMachineBudget {Out : Type} (encOut : Out ↪ List Bool)
    (setup : ℕ → PMF F.Desc) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (n : ℕ) (budget : ℕ × ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) : Prop :=
  (∀ a : ℕ × WordLSAGPublicInput F,
    a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
    ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        ProbOracleComp.runWith oracle
          (_root_.Turing.MultiTapePTM.runOracle machine
            (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
            (encProd encUnary (encWordLSAGPublicInput F) a)) s) ∧
  (∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
    (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, hWord, pkList⟩)).length ≤
      pubC * (n + 1) ^ pubD →
    (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded budget.1 ∧
    (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ budget.2))

/-- **Schedule-uniform finite-control certificate for `lsagGenericDLAdversary`**: for any fixed
finite-control oracle machine `machine` and explicit constants `(c, dm, pubC, pubD)` over unary
polynomial-time `(ringSize, chalBits)`, one fixed polynomially bounded `ControlProfile` `B`
certifies `WithinDiscreteLogControl n B` across all `n` for the explicit two-pass discrete-log
extractor with `Q_adv m = c * (pubC * (m + 1) ^ pubD + 1) ^ dm` and `ringMax m = Q_adv m + 1`. -/
theorem exists_withinDiscreteLogControl_lsagGenericDLAdversary
    (isLink : Bool) {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) :
    let Q_adv : ℕ → ℕ := fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm
    let ringMax : ℕ → ℕ := fun m => Q_adv m + 1
    let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD
    ∃ B : ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv := by
  intro Q_adv ringMax dlAdv
  have hQadv : ComputableInPolyTime Q_adv encUnary encUnary := by
    dsimp only [Q_adv]
    fun_prop
  have hrm : ComputableInPolyTime ringMax encUnary encUnary := by
    dsimp only [ringMax]
    fun_prop
  have hQfork : ComputableInPolyTime (fun m => Q_adv m + Q_adv m + 1) encUnary encUnary := by
    fun_prop
  exact exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_lsagGenericDLAdversary isLink hring hchal hQadv hrm hQadv hQfork hQadv
      machine c dm pubC pubD)

private theorem lsagGame_succWithin_of_withinDiscreteLogControl
    {Out : Type} {encOut : Out ↪ List Bool} (isLink : Bool)
    (game : (ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out) → ℕ → Game)
    {setup : ℕ → PMF F.Desc} {ringSize chalBits : ℕ → ℕ}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) {B : ControlProfile} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hB : ∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B
      (F.lsagGenericDLAdversary isLink ringSize chalBits
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
          c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        machine c dm pubC pubD))
    (hord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD)
    (hgame : ∀ (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
      (n : ℕ) (Q_real ringMaxReal : ℕ → ℕ),
      (∀ a : ℕ × WordLSAGPublicInput F,
        a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
        ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encOut <$> program a) s =
          ProbOracleComp.runWith oracle
            (_root_.Turing.MultiTapePTM.runOracle machine
              (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
              (encProd encUnary (encWordLSAGPublicInput F) a)) s) →
      (∀ w : List Bool, (decoderWordLSAGSignReq.decode w).ring.length ≤ 1 * (w.length + 1) ^ 1) →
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
          (1 * (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1) ^ 1)
          (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup
            (F.lsagGenericDLAdversary isLink ringSize chalBits
              (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
              (fun m => 1 * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ 1)
              (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
              (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
                c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
              (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
              machine c dm pubC pubD) n) : ℝ)) :
    Game.SuccWithin game
      (F.LSAGWithinMachineBudget encOut setup machine c dm pubC pubD)
      (fun n budget => Real.toNNReal
        (lsagConcreteError n (ringSize n) (chalBits n) budget.1 budget.2
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1)
          (εDL n B : ℝ))) := by
  intro n budget program ⟨hrun, hqb⟩
  have hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ 1 * (w.length + 1) ^ 1 := fun w => by
    have h := length_decoderWordLSAGSignReq_ring_le_self w
    simp only [one_mul, pow_one]
    omega
  have hred := hgame program n (fun _ => budget.1) (fun _ => budget.2) hrun hreqLen hqb
    (hord n) (hlenIdeal n)
  simp only [one_mul, pow_one] at hred
  refine (Real.le_toNNReal_iff_coe_le (lsagConcreteError_nonneg ..)).mpr ?_
  exact hred.trans (lsagConcreteError_mono_dl (NNReal.coe_le_coe.mpr (hdlog n B _ (hB n))))

/-- **Fixed-machine concrete `Game.SuccWithin` EUF-CMA reduction** (intermediate fixed-tag-base,
honest-ring model tracked in `#5293`, `#640`): given an explicit `ControlProfile` `B` certifying
`WithinDiscreteLogControl` for the explicit two-pass extractor `dlAdv` of `machine` and any
`Game.SuccWithin` discrete-log bound `εDL`, every adversary in `LSAGWithinMachineBudget` at
`(n, (Q_real, ringMaxReal))` has EUF-CMA success probability bounded by `lsagConcreteError` at
explicit schedules `Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm` and `ringMax n = Q_adv n + 1`
(zero existentials; applicable at fixed `n` whenever an explicit `B` with quantitative bounds
strictly below `F.order d` is supplied). -/
theorem lsagEufCma_succWithin_of_withinDiscreteLogControl
    {setup : ℕ → PMF F.Desc} {ringSize chalBits : ℕ → ℕ}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) {B : ControlProfile} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hB : ∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B
      (F.lsagGenericDLAdversary false ringSize chalBits
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
          c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        machine c dm pubC pubD))
    (hord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    Game.SuccWithin
      (fun program m => F.lsagEufCmaGame setup ringSize chalBits program m)
      (F.LSAGWithinMachineBudget encWordLSAGForge setup machine c dm pubC pubD)
      (fun n budget => Real.toNNReal
        (lsagConcreteError n (ringSize n) (chalBits n) budget.1 budget.2
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1)
          (εDL n B : ℝ))) :=
  F.lsagGame_succWithin_of_withinDiscreteLogControl false
    (fun program m => F.lsagEufCmaGame setup ringSize chalBits program m)
    machine c dm pubC pubD hdlog hB hord hlenIdeal
    fun _ n Q_real ringMaxReal hrun hreqLen hqb hordN hlenN =>
      F.lsagEufCmaGame_succProb_le setup ringSize chalBits machine c dm pubC pubD 1 1 n hrun
        hreqLen Q_real ringMaxReal hqb hordN hlenN

/-- **Fixed-machine concrete `Game.SuccWithin` `t`-linkability reduction** (intermediate
fixed-tag-base, witnessed-corruption model tracked in `#5293`, `#640`): given an explicit
`ControlProfile` `B` certifying `WithinDiscreteLogControl` for the explicit two-pass extractor
`dlAdv` of `machine` and any `Game.SuccWithin` discrete-log bound `εDL`, every adversary in
`LSAGWithinMachineBudget` at `(n, (Q_real, ringMaxReal))` has linkability success probability
bounded by `lsagConcreteError` at explicit schedules
`Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm` and `ringMax n = Q_adv n + 1` (zero existentials;
applicable at fixed `n` whenever an explicit `B` with quantitative bounds strictly below
`F.order d` is supplied). -/
theorem lsagLinkability_succWithin_of_withinDiscreteLogControl
    {setup : ℕ → PMF F.Desc} {ringSize chalBits : ℕ → ℕ}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) {B : ControlProfile} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup)
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hB : ∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B
      (F.lsagGenericDLAdversary true ringSize chalBits
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
          c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
        (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
        machine c dm pubC pubD))
    (hord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    Game.SuccWithin
      (fun program m => F.lsagLinkabilityGame setup ringSize chalBits program m)
      (F.LSAGWithinMachineBudget encWordLSAGLinkOut setup machine c dm pubC pubD)
      (fun n budget => Real.toNNReal
        (lsagConcreteError n (ringSize n) (chalBits n) budget.1 budget.2
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (c * (pubC * (n + 1) ^ pubD + 1) ^ dm + 1)
          (εDL n B : ℝ))) :=
  F.lsagGame_succWithin_of_withinDiscreteLogControl true
    (fun program m => F.lsagLinkabilityGame setup ringSize chalBits program m)
    machine c dm pubC pubD hdlog hB hord hlenIdeal
    fun _ n Q_real ringMaxReal hrun hreqLen hqb hordN hlenN =>
      F.lsagLinkabilityGame_succProb_le setup ringSize chalBits machine c dm pubC pubD 1 1 n hrun
        hreqLen Q_real ringMaxReal hqb hordN hlenN

/-- **Hoisted growing-family finite-control `Game.SuccWithin` EUF-CMA reduction** (intermediate
fixed-tag-base, honest-ring model tracked in `#5293`, `#640`; existential reduction profile
tracked in `#5285`): for any fixed finite-control machine `machine` and explicit `(c, dm, pubC,
pubD)` over unary polynomial-time `(ringSize, chalBits)`, one fixed polynomially bounded
`ControlProfile` `B` (independent of `setup`, `εDL`, `n`, `budget`, and `program`) certifies
`WithinDiscreteLogControl` for the explicit extractor `dlAdv` and transfers every
`WithinDiscreteLogControl` bound `εDL` to `Game.SuccWithin` over `LSAGWithinMachineBudget` with
explicit schedules `Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm` and `ringMax n = Q_adv n + 1`.

Intended for growing-order group families (such as `schnorrDecodableGroups`, where `setup` ranges
over unbounded group orders inside `∃ B`); on fixed-order curves (`F.Desc = Unit`), an unquantified
`PolynomiallyBounded B.profile` does not rule out brute-force profiles exceeding `F.order ()`, so
fixed-curve security requires supplying an explicit small `B` directly to
`lsagEufCma_succWithin_of_withinDiscreteLogControl`. -/
theorem exists_lsagEufCma_succWithin_of_machine
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) :
    let Q_adv : ℕ → ℕ := fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm
    let ringMax : ℕ → ℕ := fun m => Q_adv m + 1
    let dlAdv := F.lsagGenericDLAdversary false ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD
    ∃ B : ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ (setup : ℕ → PMF F.Desc) {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup)
          (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL →
        (∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) →
        (∀ n, ∀ d ∈ (setup n).support,
          ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
            (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
              pubC * (n + 1) ^ pubD) →
        Game.SuccWithin
          (fun program m => F.lsagEufCmaGame setup ringSize chalBits program m)
          (F.LSAGWithinMachineBudget encWordLSAGForge setup machine c dm pubC pubD)
          (fun n budget => Real.toNNReal
            (lsagConcreteError n (ringSize n) (chalBits n) budget.1 budget.2
              (Q_adv n) (ringMax n) (εDL n B : ℝ))) := by
  obtain ⟨B, hBpoly, hB⟩ :=
    F.exists_withinDiscreteLogControl_lsagGenericDLAdversary false hring hchal machine c dm pubC
      pubD
  exact ⟨B, hBpoly, hB, fun _ _ hdlog hord hlenIdeal =>
    F.lsagEufCma_succWithin_of_withinDiscreteLogControl machine c dm pubC pubD hdlog hB hord
      hlenIdeal⟩

/-- **Hoisted growing-family finite-control `Game.SuccWithin` `t`-linkability reduction**
(intermediate fixed-tag-base, witnessed-corruption model tracked in `#5293`, `#640`; existential
reduction profile tracked in `#5285`): for any fixed finite-control machine `machine` and explicit
`(c, dm, pubC, pubD)` over unary polynomial-time `(ringSize, chalBits)`, one fixed polynomially
bounded `ControlProfile` `B` (independent of `setup`, `εDL`, `n`, `budget`, and `program`)
certifies `WithinDiscreteLogControl` for the explicit extractor `dlAdv` and transfers every
`WithinDiscreteLogControl` bound `εDL` to `Game.SuccWithin` over `LSAGWithinMachineBudget` with
explicit schedules `Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm` and `ringMax n = Q_adv n + 1`.

Intended for growing-order group families (such as `schnorrDecodableGroups`, where `setup` ranges
over unbounded group orders inside `∃ B`); on fixed-order curves (`F.Desc = Unit`), an unquantified
`PolynomiallyBounded B.profile` does not rule out brute-force profiles exceeding `F.order ()`, so
fixed-curve security requires supplying an explicit small `B` directly to
`lsagLinkability_succWithin_of_withinDiscreteLogControl`. -/
theorem exists_lsagLinkability_succWithin_of_machine
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) :
    let Q_adv : ℕ → ℕ := fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm
    let ringMax : ℕ → ℕ := fun m => Q_adv m + 1
    let dlAdv := F.lsagGenericDLAdversary true ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD
    ∃ B : ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ (setup : ℕ → PMF F.Desc) {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup)
          (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL →
        (∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) →
        (∀ n, ∀ d ∈ (setup n).support,
          ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
            (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
              pubC * (n + 1) ^ pubD) →
        Game.SuccWithin
          (fun program m => F.lsagLinkabilityGame setup ringSize chalBits program m)
          (F.LSAGWithinMachineBudget encWordLSAGLinkOut setup machine c dm pubC pubD)
          (fun n budget => Real.toNNReal
            (lsagConcreteError n (ringSize n) (chalBits n) budget.1 budget.2
              (Q_adv n) (ringMax n) (εDL n B : ℝ))) := by
  obtain ⟨B, hBpoly, hB⟩ :=
    F.exists_withinDiscreteLogControl_lsagGenericDLAdversary true hring hchal machine c dm pubC
      pubD
  exact ⟨B, hBpoly, hB, fun _ _ hdlog hord hlenIdeal =>
    F.lsagLinkability_succWithin_of_withinDiscreteLogControl machine c dm pubC pubD hdlog hB hord
      hlenIdeal⟩

/-- **Asymptotic EUF-CMA recovery from finite-control `WithinDiscreteLogControl` bounds**:
concrete `Game.SuccWithin` bounds `εDL` against `WithinDiscreteLogControl F` that are negligible
along every polynomially bounded `ControlProfile` yield `LSAGFixedBaseHonestRingEufCmaSecure`.
Requires a growing-order group family so `hchal_ord` and `hchal_neg` are jointly satisfiable. -/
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
concrete `Game.SuccWithin` bounds `εDL` against `WithinDiscreteLogControl F` that are negligible
along every polynomially bounded `ControlProfile` yield `LSAGFixedBaseWitnessedLinkableSecure`.
Requires a growing-order group family so `hchal_ord` and `hchal_neg` are jointly satisfiable. -/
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

/-- Every oracle query issued by `lsagSmallOrderForge` is a `Hash` (`true`) query. -/
theorem queriesSatisfy_lsagSmallOrderForge (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) {P : Bool × List Bool → Prop}
    (hP : ∀ q, q.1 = true → P q) :
    (F.lsagSmallOrderForge chalBits M input).QueriesSatisfy P := by
  unfold lsagSmallOrderForge
  exact ((OracleComp.queriesSatisfy_map_iff _ _).mpr
    (ProbOracleComp.QueriesSatisfy.query (hP _ rfl))).bind fun _ => .pure _

/-- Every oracle query issued by `lsagSmallOrderLinkAdv` is a `Hash` (`true`) query. -/
theorem queriesSatisfy_lsagSmallOrderLinkAdv (chalBits : ℕ → ℕ) (M : ℕ)
    (input : ℕ × WordLSAGPublicInput F) {P : Bool × List Bool → Prop}
    (hP : ∀ q, q.1 = true → P q) :
    (F.lsagSmallOrderLinkAdv chalBits M input).QueriesSatisfy P :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (F.queriesSatisfy_lsagSmallOrderForge chalBits M input hP)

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
    have hsc : F.toPrimeOrderGroupFamily.isScalarWord d s₀ = true := by
      simp [s₀, PrimeOrderGroupFamily.isScalarWord]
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
  have hsc : F.toPrimeOrderGroupFamily.isScalarWord d [] = true :=
    F.toPrimeOrderGroupFamily.isScalarWord_nil d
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

-- Non-vacuity witness for `LSAGWithinMachineBudget`: the `1`-query input-reading adversary
-- `lsagSmallOrderForge` (reading `desc`, `tagBase`, `ringKeys`, and `n`) inhabits
-- `LSAGWithinMachineBudget` uniformly across every `setup`, `pubC`, `pubD`, and `n` at `(1, 0)`.
private example {chalBits : ℕ → ℕ} (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (M : ℕ) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm : ℕ),
      ∀ (setup : ℕ → PMF F.Desc) (pubC pubD n : ℕ),
        F.LSAGWithinMachineBudget encWordLSAGForge setup machine c dm pubC pubD n (1, 0)
          (F.lsagSmallOrderForge chalBits M) := by
  obtain ⟨t, ht, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    (F.isOraclePPTOn_lsagSmallOrderForge hchal M)
  obtain ⟨c, dm, htle⟩ := ht.exists_le
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp.mono htle
  exact ⟨k, Control, hfin, machine, c, dm, fun setup pubC pubD n =>
    ⟨fun a _ _ Store oracle s => (hmach a Store oracle s).1, fun d _ hWord pkList _ =>
      ⟨F.isQueryBounded_lsagSmallOrderForge chalBits M _,
        F.queriesSatisfy_lsagSmallOrderForge chalBits M _ (by simp)⟩⟩⟩

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
