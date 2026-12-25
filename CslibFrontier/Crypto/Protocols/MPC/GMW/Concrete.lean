/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH
public import CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT

import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Security Bounds, Finite-Control DDH Transfers, and Separations for GMW

Packages all four modules under `CslibFrontier.Crypto.Protocols.MPC.GMW` into fixed-circuit,
static semi-honest concrete `Game.IndistinguishableWithin` step bounds, finite-control DDH
transfers without caller-supplied reduction premises, asymptotic recovery corollaries, and sharp
parameter/assumption separations toward `#1212` and `#5293`:

## Scope and gaps

* **Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator steps toward `#1212` and
  `#5293`:** All positive privacy theorems in Sections 1-4 are static semi-honest step bounds on
  bespoke `composeOuterIdealGame` / `composeOuterRealGame` (Sections 1-3) and `gmwSetupIdealGame` /
  `gmwSetupRealGame` (Section 4) for a fixed circuit `C`, fixed static coalition `I`, and
  deterministic input family `x`, rather than uniform circuit-family
  `ProtocolFamily.SemiHonestWithin` or `ProtocolFamily.SemiHonestSecure` against a stateful
  randomized PPT `Environment` (both objectives remain open). Every coalition simulator
  (`gmwOT12Sim`, `gmwOT12RandomizedSim`, `gmwGroupOTSim`, `gmwGroupOTRandomizedSim`, `gmwDDHOTSim`,
  `gmwDDHOTRandomizedSim`, `gmwRabinOTSim`, `gmwRabinOTRandomizedSim`, `gmwDDHOTProbSim`, and
  `gmwDDHOTProbRandomizedSim`) is an explicit `noncomputable` `ProbComp` simulator with no
  `IsPPTOn` or `ControlTime.WithinControlProfile` efficiency certificate.
* **Hoisted `(setup, εDDH)`-independent overheads with opaque `of_finite` dependence on
  `(F, m, n, k, C, I, x)`:** In `gmwDDHOTProb_compose_of_ddhControlWithin`,
  `gmwDDHOTProb_of_ddhControlWithin`, and `gmwDDHOTProbRandomized_of_ddhControlWithin`, the
  reduction glue constants `(kGlue, sGlue, c, dGlue)` are quantified ahead of `setup`, `εDDH`, and
  `hDDH` (as well as `(nSec, B, D)` and challenged round `j`), matching
  `exists_withinControlProfile_roundEnvToDDHDistinguisher`. In the GMW instantiations they still
  depend opaquely on `(F, m, n, k, C, I, x)` (and `coins`) without a `poly(m, n, |C|)` bound,
  because the imported coin-sampling and step witnesses (`isPPTOn_gmwOT12SampleCoins`,
  `isPPTOn_gmwOT12RandomizedSampleCoins`, `otBoolStepsPolyTime_gmwOT12`, and
  `otBoolStepsPolyTime_gmwOT12Randomized` in `GMW.ProbDDH`) rely on
  `ComputableInPolyTime.of_finite` and `otBoolStepsPolyTime_of_finite` over finite per-instance
  domains. Replacing `of_finite` with uniform circuit-family PPT witnesses and certifying the
  simulators remain open under `#1212` and `#5293`.

## Summary of sections

1. **OT-hybrid and group-OT GMW (`GMW.OTBridge`):**
   * `gmwOT12_indistinguishableWithin`, `gmwOT12Randomized_indistinguishableWithin`,
     `gmwGroupOT_indistinguishableWithin`, `gmwGroupOTRandomized_indistinguishableWithin`:
     exact `0`-error concrete `Game.IndistinguishableWithin` privacy against arbitrary resources and
     distinguisher classes (for `g ≠ 0` in the group-OT protocols, and `I ≠ Finset.univ` in the
     randomized protocols).
   * `evalWith_bitOTOfGroupOT_zero`: evaluation of `bitOTOfGroupOT (0 : G)` on arbitrary input,
     shared between the `g = 0` break and the OT1N composed-break.
   * `advantage_bitOTOfGroupOT_zero_eq_one`, `not_bitOTOfGroupOT_zero_indistinguishableWithin`:
     exact `1`-advantage break when the group element degenerates to `g = 0`, showing sharpness of
     the `g ≠ 0` hypothesis in `bitOTOfGroupOT` / `gmwGroupOTProtocol`.
2. **Fixed-group deterministic-coin DDH-GMW (`GMW.FixedDDH`):**
   * `gmwDDHOT_emptyReceiver_indistinguishableWithin` and
     `gmwDDHOTRandomized_emptyReceiver_indistinguishableWithin`: exact `0`-error concrete
     `Game.IndistinguishableWithin` bounds whenever the coalition contains no OT receiver round
     (`receiverOracleRounds I _ = ∅`). Non-empty receiver rounds in `FixedDDH` reduce across
     `fixedDDHOTHybridDistinguisher` to non-fair-coin `ddhAdvantage` and would require caller
     control maps; we instead carry out the full finite-control computational transfer on the
     uniform fair-coin `PrimeOrderGroupFamily` instantiation below.
3. **Statistical GMW over Rabin OT (`GMW.RabinOT`):**
   * `gmwRabinOT_indistinguishableWithin` and `gmwRabinOTRandomized_indistinguishableWithin`:
     `k`-indexed concrete `Game.IndistinguishableWithin` bounds with error
     `(gmwOT12Schedule ...).oracleRounds * Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))` against
     unrestricted `ProbComp` distinguishers (matching `negligible_semiHonestAdvantage_gmwRabinOT`
     and `negligible_semiHonestAdvantage_gmwRabinOTRandomized`; internal `RabinOT.ToOT` sub-steps
     remain module-private).
4. **Finite-control fair-coin DDH-GMW (`GMW.ProbDDH`):**
   * `WithinGMWControl`: finite work-tape, control-state, and polynomial step-schedule admissibility
     on `DDHOTComposedGuessInput` distinguishers.
   * `exists_withinControlProfile_roundEnvToDDHDistinguisher`: uniform finite-control transfer
     across all `j ∈ receiverOracleRounds I sc₀`, deriving fixed adversary-independent overheads
     `(kGlue, sGlue, c, d)` into `PrimeOrderGroupFamily.WithinDDHControl` via the optionless
     sampler `ddhOTProbRoundGuessSampler` (`ControlTime.samplePrepareControlProfile`).
   * `gmwDDHOTProb_compose_of_ddhControlWithin`, `gmwDDHOTProb_of_ddhControlWithin`, and
     `gmwDDHOTProbRandomized_of_ddhControlWithin`: static semi-honest fixed-circuit finite-control
     DDH transfer steps toward `#1212` and `#5293` (with `(kGlue, sGlue, c, dGlue)` hoisted ahead
     of `(setup, εDDH, hDDH)`, `of_finite`-backed per-instance overheads, and uncertified
     `ProbComp` simulators).
   * `gmwDDHOTProb_negligible_of_controlWithin`,
      `gmwDDHOTProbRandomized_negligible_of_controlWithin`:
     fixed-circuit static semi-honest asymptotic recovery steps toward `#1212` and `#5293` for
     uniform strict-PPT distinguishers from the finite-control DDH hypothesis.
   * `gmwDDHOTProb_sender_indistinguishableWithin`, `gmwDDHOTProb_empty_indistinguishableWithin`:
     unconditional statistical (`(senderOracleRounds I _).card * (2 / 2 ^ nSec)`) and `0`-error
     concrete bounds when `receiverOracleRounds = ∅` or `I = ∅`.
   * `not_ddhControlWithin_pure`: concrete constant-group `WithinDDHControl` separation showing
     that any finite-control DDH error bound below `(F.order d : ℝ≥0)⁻¹` fails on `PMF.pure d`
     (hence DDH security genuinely requires a non-constant prime-order group family).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. OT-Hybrid and Group-OT GMW (`OTBridge`) -/

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwOT12Sim` is `noncomputable`
with no `IsPPTOn` certificate): exact `0`-error concrete privacy of deterministic
`gmwOT12Protocol` in `otWorld Bool` against arbitrary resources and distinguisher classes. -/
theorem gmwOT12_indistinguishableWithin {Resource : Type*}
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C))
          (gmwOT12Schedule m n k C) i) × ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C))
        (fun _ => I) (fun _ => gmwOT12Sim m n k C I) x)
      (composeOuterRealGame (fun _ => gmwOT12Protocol m n k C) (fun _ => otWorld Bool)
        (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ =>
  ((perfectSemiHonestPrivate_gmwOT12 m n k C).semiHonestAdvantage_eq_zero I (x ℓ) (D ℓ)).le

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwOT12RandomizedSim` is
`noncomputable` with no `IsPPTOn` certificate): exact `0`-error concrete privacy of randomized
`gmwOT12RandomizedProtocol` in `otWorld Bool` for every proper static coalition
`I ≠ Finset.univ`. -/
theorem gmwOT12Randomized_indistinguishableWithin {Resource : Type*}
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
            (fun j => BitString coins ×
              GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
          (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality m coins n k C)
        (fun _ => I) (fun _ => gmwOT12RandomizedSim m coins n k C I) x)
      (composeOuterRealGame (fun _ => gmwOT12RandomizedProtocol m coins n k C)
        (fun _ => otWorld Bool) (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ => by
  change semiHonestAdvantage (gmwOT12RandomizedProtocol m coins n k C) (otWorld Bool)
    (randomizedCircuitFunctionality m coins n k C) I (gmwOT12RandomizedSim m coins n k C I)
    (x ℓ) (D ℓ) ≤ 0
  rw [semiHonestAdvantage, ProbComp.eval_bind,
    perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C I hI (x ℓ), Game.advantage_self]

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwGroupOTSim` is
`noncomputable` with no `IsPPTOn` certificate): exact `0`-error concrete privacy of deterministic
`gmwGroupOTProtocol g` in `otWorld G` whenever `g ≠ 0`. -/
theorem gmwGroupOT_indistinguishableWithin {Resource : Type*}
    {G : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
          (gmwGroupOTSchedule G m n k C) i) × ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C))
        (fun _ => I) (fun _ => gmwGroupOTSim g m n k C I) x)
      (composeOuterRealGame (fun _ => gmwGroupOTProtocol g m n k C) (fun _ => otWorld G)
        (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ =>
  ((perfectSemiHonestPrivate_gmwGroupOT hg m n k C).semiHonestAdvantage_eq_zero I (x ℓ) (D ℓ)).le

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwGroupOTRandomizedSim` is
`noncomputable` with no `IsPPTOn` certificate): exact `0`-error concrete privacy of randomized
`gmwGroupOTRandomizedProtocol g` in `otWorld G` whenever `g ≠ 0` and `I ≠ Finset.univ`. -/
theorem gmwGroupOTRandomized_indistinguishableWithin {Resource : Type*}
    {G : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
              (fun j => BitString coins ×
                GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
            (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (gmwGroupOTSchedule G m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality m coins n k C)
        (fun _ => I) (fun _ => gmwGroupOTRandomizedSim g m coins n k C I) x)
      (composeOuterRealGame (fun _ => gmwGroupOTRandomizedProtocol g m coins n k C)
        (fun _ => otWorld G) (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ => by
  change semiHonestAdvantage (gmwGroupOTRandomizedProtocol g m coins n k C) (otWorld G)
    (randomizedCircuitFunctionality m coins n k C) I
    (gmwGroupOTRandomizedSim g m coins n k C I) (x ℓ) (D ℓ) ≤ 0
  rw [semiHonestAdvantage, ProbComp.eval_bind,
    perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg m coins n k C I hI (x ℓ),
    Game.advantage_self]

/-- Zero-choice input `((false, false), false)` used to separate `bitOTOfGroupOT (0 : G)`. -/
@[expose] def bitOTZeroGenInput : (i : Fin 2) → OTIn Bool i :=
  Fin.cases (false, false) (fun _ => false)

/-- Output-inspecting distinguisher returning party `1`'s bit OT answer. -/
@[expose] def bitOTZeroGenDist (G : Type) (I : Finset (Fin 2)) :
    ((i : I) → PartyView (OTIn Bool) (fun _ => Unit) (seqBatchOTSchedule 1 G) i) ×
      ((i : Fin 2) → OTOut Bool i) → ProbComp Bool :=
  fun res => pure (res.2 1)

/-- Evaluation of `bitOTOfGroupOT (0 : G)` on arbitrary input `q` in `otWorld G`: the views carry
the zero group element at every receiver slot and the boolean output is always `true`. -/
theorem evalWith_bitOTOfGroupOT_zero {G : Type} [Zero G] [DecidableEq G]
    (q : (i : Fin 2) → OTIn Bool i) :
    (bitOTOfGroupOT (0 : G)).evalWith (otWorld G) q =
      PMF.pure (fun i => ⟨q i, (), seqOTReceived 1 i (fun _ =>
        Fin.cases (motive := OTOut G) () (fun _ => (0 : G)) i)⟩,
        Fin.cases (motive := OTOut Bool) () (fun _ => true)) := by
  have hb : ∀ b : Bool, bitToGroup (0 : G) b = 0 := fun b => by cases b <;> rfl
  rw [Protocol.evalWith_eq, bitOTOfGroupOT, mappedOT, ProbComp.eval_pi_pure, PMF.pure_bind,
    evalWith_seqOTSteps, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [PartyView.mk.injEq, true_and]
    congr 1
    funext j
    fin_cases j
    fin_cases i
    · rfl
    · let b : Bool := q 1
      change (if b then bitToGroup (0 : G) (q 0).2 else bitToGroup (0 : G) (q 0).1) = 0
      cases b <;> simp [hb]
  · dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · let b : Bool := q 1
      change groupToBit (0 : G)
        (if b then bitToGroup (0 : G) (q 0).2 else bitToGroup (0 : G) (q 0).1) = true
      cases b <;> simp [hb, groupToBit]

/-- **Exact `1`-advantage `g = 0` break on `bitOTOfGroupOT`:** when the generator is `0 : G`,
`bitOTOfGroupOT 0` always outputs `true` for party `1`, giving advantage `1` on
`bitOTZeroGenInput` against every simulator `S`. -/
theorem advantage_bitOTOfGroupOT_zero_eq_one {G : Type} [Zero G] [DecidableEq G]
    (I : Finset (Fin 2))
    (S : CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) I) :
    semiHonestAdvantage (bitOTOfGroupOT (0 : G)) (otWorld G) (otWorld Bool ()) I S
      bitOTZeroGenInput (bitOTZeroGenDist G I) = 1 := by
  have hev := evalWith_bitOTOfGroupOT_zero (G := G) bitOTZeroGenInput
  have hid : ((idealJoint (otWorld Bool ()) I S bitOTZeroGenInput) >>=
      bitOTZeroGenDist G I).eval = PMF.pure false := by
    rw [ProbComp.eval_bind]
    simp only [idealJoint, otWorld, otFunctionality, Functionality.ofDeterministic,
      bitOTZeroGenDist, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    change ((S (I.restrict bitOTZeroGenInput) (I.restrict (otOutputs bitOTZeroGenInput))).eval.bind
      fun _ => PMF.pure (otOutputs bitOTZeroGenInput 1)) = PMF.pure false
    rw [PMF.bind_const]
    congr 1
  have hrl : (((bitOTOfGroupOT (0 : G)).realJoint (otWorld G) I bitOTZeroGenInput).bind fun r =>
      ProbComp.eval (bitOTZeroGenDist G I r)) = PMF.pure true := by
    rw [Protocol.realJoint, hev, PMF.pure_map, PMF.pure_bind]
    simp only [bitOTZeroGenDist]
    rfl
  rw [semiHonestAdvantage, hid, hrl, Game.advantage]
  simp [Game.succProbability]

/-- **Sharpness of `g ≠ 0` in `OTBridge`:** for `g = 0`, no simulator sequence `S` can achieve
`Game.IndistinguishableWithin` with error `< 1` at any admissible `(n, r)`. -/
theorem not_bitOTOfGroupOT_zero_indistinguishableWithin {Resource : Type*}
    {G : Type} [Zero G] [DecidableEq G] (I : Finset (Fin 2))
    (S : ℕ → CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit)
      (OTOut Bool) I)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (OTIn Bool) (fun _ => Unit) (seqBatchOTSchedule 1 G) i) ×
          ((i : Fin 2) → OTOut Bool i) → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource) (hw : Within n r (fun _ => bitOTZeroGenDist G I))
    {ε : ℕ → Resource → ℝ≥0} (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => otWorld Bool ()) (fun _ => I) S
          (fun _ => bitOTZeroGenInput))
        (composeOuterRealGame (fun _ => bitOTOfGroupOT (0 : G)) (fun _ => otWorld G)
          (fun _ => I) (fun _ => bitOTZeroGenInput))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (fun _ => bitOTZeroGenDist G I) hw
    (hlt.trans_eq (advantage_bitOTOfGroupOT_zero_eq_one I (S n)).symm)

/-! ### 2. Fixed-Group Deterministic-Coin DDH-GMW (`FixedDDH`) -/

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwDDHOTSim` is `noncomputable`
with no `IsPPTOn` certificate): exact `0`-error concrete privacy of deterministic `gmwDDHOTProtocol`
in `noOracleWorld` whenever `g ≠ 0` and the static coalition contains no OT receiver round
(`receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅`). -/
theorem gmwDDHOT_emptyReceiver_indistinguishableWithin {Resource : Type*}
    {G : Type} [AddCommGroup G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hrecv : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => DDHOTCoins q)
            (Schedule.ComposedCoins (fun _ _ => Unit)
              (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
            (gmwGroupOTSchedule G m n k C))
          (Schedule.compose (fun _ => ddhOTSchedule G) (gmwGroupOTSchedule G m n k C)) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C))
        (fun _ => I) (fun _ => gmwDDHOTSim g q m n k C I) x)
      (composeOuterRealGame (fun _ => gmwDDHOTProtocol g q m n k C)
        (fun _ => noOracleWorld) (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ => by
  have hpriv : (idealJoint (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
      (gmwGroupOTSim g m n k C I) (x ℓ)).eval =
      (gmwGroupOTProtocol g m n k C).realJoint (otWorld G) I (x ℓ) :=
    perfectSemiHonestPrivate_gmwGroupOT hg m n k C I (x ℓ)
  have hrecv' : receiverOracleRounds I (gmwGroupOTSchedule G m n k C) = ∅ := by
    rw [gmwGroupOTSchedule, receiverOracleRounds_compose_one]
    exact hrecv
  change semiHonestAdvantage ((gmwGroupOTProtocol g m n k C).compose fun _ => ddhOTProtocol g q)
    noOracleWorld (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
    (composeSim (gmwGroupOTProtocol g m n k C) (gmwGroupOTSim g m n k C I)
      fun _ => ddhOTSimAll g q)
    (x ℓ) (D ℓ) ≤ 0
  rw [semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty g q
    (gmwGroupOTProtocol g m n k C) (Functionality.ofDeterministic (circuitFunctionality m n k C))
    (gmwGroupOTSim g m n k C) I (x ℓ) hpriv hrecv' (D ℓ)]

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwDDHOTRandomizedSim` is
`noncomputable` with no `IsPPTOn` certificate): exact `0`-error concrete privacy of randomized
`gmwDDHOTRandomizedProtocol` in `noOracleWorld` whenever `g ≠ 0`, `I ≠ Finset.univ`, and the static
coalition contains no OT receiver round. -/
theorem gmwDDHOTRandomized_emptyReceiver_indistinguishableWithin {Resource : Type*}
    {G : Type} [AddCommGroup G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (hrecv : receiverOracleRounds I
      (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) = ∅)
    (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((ℓ : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => DDHOTCoins q)
            (Schedule.ComposedCoins (fun _ _ => Unit)
              (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
                (fun j => BitString coins ×
                  GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
              (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
            (gmwGroupOTSchedule G m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (Schedule.compose (fun _ => ddhOTSchedule G)
            (gmwGroupOTSchedule G m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality m coins n k C)
        (fun _ => I) (fun _ => gmwDDHOTRandomizedSim g q m coins n k C I) x)
      (composeOuterRealGame (fun _ => gmwDDHOTRandomizedProtocol g q m coins n k C)
        (fun _ => noOracleWorld) (fun _ => I) x)
      Within (fun _ _ => 0) := fun ℓ _ D _ => by
  have hpriv : (idealJoint (randomizedCircuitFunctionality m coins n k C) I
      (gmwGroupOTRandomizedSim g m coins n k C I) (x ℓ)).eval =
      (gmwGroupOTRandomizedProtocol g m coins n k C).realJoint (otWorld G) I (x ℓ) :=
    perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg m coins n k C I hI (x ℓ)
  have hrecv' : receiverOracleRounds I
      (gmwGroupOTSchedule G m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) = ∅ := by
    rw [gmwGroupOTSchedule, receiverOracleRounds_compose_one]
    exact hrecv
  change semiHonestAdvantage
    ((gmwGroupOTRandomizedProtocol g m coins n k C).compose fun _ => ddhOTProtocol g q)
    noOracleWorld (randomizedCircuitFunctionality m coins n k C) I
    (composeSim (gmwGroupOTRandomizedProtocol g m coins n k C)
      (gmwGroupOTRandomizedSim g m coins n k C I) fun _ => ddhOTSimAll g q)
    (x ℓ) (D ℓ) ≤ 0
  rw [semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty g q
    (gmwGroupOTRandomizedProtocol g m coins n k C)
    (randomizedCircuitFunctionality m coins n k C) (gmwGroupOTRandomizedSim g m coins n k C)
    I (x ℓ) hpriv hrecv' (D ℓ)]

/-! ### 3. Fixed-Circuit Statistical GMW over Rabin OT (`RabinOT`) -/

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest
statistical step toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwRabinOTSim`
is `noncomputable` with no `IsPPTOn` certificate): concrete `Game.IndistinguishableWithin` bound for
deterministic Rabin-OT GMW (`gmwRabinOTProtocol`) parameterized by repetition parameter `k`,
achieving error
`(gmwOT12Schedule m n out C).oracleRounds * Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))`
against arbitrary resource predicates and unbounded distinguishers. -/
theorem gmwRabinOT_indistinguishableWithin {Resource : Type*}
    (m n out : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * out))
    (I : Finset (Fin m)) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _ (gmwOT12Schedule m n out C))
          (gmwRabinOTSchedule m n out k C) i) × ((i : Fin m) → BitString out) →
          ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n out C))
        (fun _ => I) (fun k => gmwRabinOTSim m n out k C I) x)
      (composeOuterRealGame (fun k => gmwRabinOTProtocol m n out k C)
        (fun _ => rabinOTWorld) (fun _ => I) x)
      Within (fun k _ =>
        ((gmwOT12Schedule m n out C).oracleRounds : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))) := fun k _ D _ => by
  change semiHonestAdvantage (gmwRabinOTProtocol m n out k C) rabinOTWorld
    (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
    (gmwRabinOTSim m n out k C I) (x k) (D k) ≤ _
  rw [← NNReal.coe_le_coe, NNReal.coe_mul,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6)), NNReal.coe_natCast]
  exact semiHonestAdvantage_gmwRabinOT_le m n out k C I (x k) (D k)

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest
statistical step toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`;
`gmwRabinOTRandomizedSim` is `noncomputable` with no `IsPPTOn` certificate): concrete
`Game.IndistinguishableWithin` bound for randomized Rabin-OT GMW (`gmwRabinOTRandomizedProtocol`)
parameterized by `k` for every proper static coalition `I ≠ Finset.univ`. -/
theorem gmwRabinOTRandomized_indistinguishableWithin {Resource : Type*}
    (m coins n out : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * out))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : ℕ → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
            (gmwOT12Schedule m (n + coins) out (C.comp (xorPreludeCircuit m n coins))))
          (gmwRabinOTSchedule m (n + coins) out k
            (C.comp (xorPreludeCircuit m n coins))) i) ×
          ((i : Fin m) → BitString out) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality m coins n out C)
        (fun _ => I) (fun k => gmwRabinOTRandomizedSim m coins n out k C I) x)
      (composeOuterRealGame (fun k => gmwRabinOTRandomizedProtocol m coins n out k C)
        (fun _ => rabinOTWorld) (fun _ => I) x)
      Within (fun k _ =>
        ((gmwOT12Schedule m (n + coins) out
          (C.comp (xorPreludeCircuit m n coins))).oracleRounds : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))) := fun k _ D _ => by
  change semiHonestAdvantage (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld
    (randomizedCircuitFunctionality m coins n out C) I
    (gmwRabinOTRandomizedSim m coins n out k C I) (x k) (D k) ≤ _
  rw [← NNReal.coe_le_coe, NNReal.coe_mul,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6)), NNReal.coe_natCast]
  exact semiHonestAdvantage_gmwRabinOTRandomized_le m coins n out k C I hI (x k) (D k)

/-! ### 4. Finite-Control Concrete Fair-Coin DDH-GMW (`ProbDDH`) -/

/-- Setup-averaged real distinguishing game for `nSec`- and descriptor-parameterized protocols. -/
@[expose] noncomputable def gmwSetupRealGame {Desc : Type} {m : ℕ}
    {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}
    {In Coins Out : Desc → Fin m → Type}
    (setup : ℕ → PMF Desc)
    (P : (nSec : ℕ) → (d : Desc) → Protocol m (spec d) (sc d) (In d) (Coins d) (Out d))
    (W : (d : Desc) → MultiOracleWorld (spec d)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → (d : Desc) → (i : Fin m) → In d i)
    (D : (nSec : ℕ) → (d : Desc) →
      ((i : I) → PartyView (In d) (Coins d) (sc d) i.val) × ((i : Fin m) → Out d i) →
        ProbComp Bool)
    (nSec : ℕ) : Game :=
  (setup nSec).bind fun d => ((P nSec d).realJoint (W d) I (x nSec d)).bind fun r =>
    ProbComp.eval (D nSec d r)

/-- Setup-averaged ideal distinguishing game for `nSec`- and descriptor-parameterized simulators. -/
@[expose] noncomputable def gmwSetupIdealGame {Desc : Type} {m : ℕ}
    {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}
    {In Coins Out : Desc → Fin m → Type}
    (setup : ℕ → PMF Desc) (I : Finset (Fin m))
    (S : (nSec : ℕ) → (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    (f : (d : Desc) → Functionality m (In d) (Out d))
    (x : (nSec : ℕ) → (d : Desc) → (i : Fin m) → In d i)
    (D : (nSec : ℕ) → (d : Desc) →
      ((i : I) → PartyView (In d) (Coins d) (sc d) i.val) × ((i : Fin m) → Out d i) →
        ProbComp Bool)
    (nSec : ℕ) : Game :=
  (setup nSec).bind fun d => (idealJoint (f d) I (S nSec d) (x nSec d)).eval.bind fun r =>
    ProbComp.eval (D nSec d r)

/-- Finite-control admissibility predicate for distinguishers on fair-coin `ddhOTProbProtocol`
compositions over any fixed `otSpec Bool` schedule `sc₀`. -/
abbrev WithinGMWControl (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (I : Finset (Fin m)) (n : ℕ) (B : ControlTime.ControlProfile)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
        ((i : Fin m) → Out i) → ProbComp Bool) : Prop :=
  ControlTime.WithinControlProfile
    (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
      (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ => encOut)
      (fun d => Schedule.OuterMessageEncodings.compose
        (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I)
    encBool n B fun y => D y.secParam y.desc (y.views, y.outputs)

private theorem samplePrepareSteps_mono {c₁ c₂ d₁ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (t : ℕ → ℕ) (m : ℕ) :
    ControlTime.samplePrepareSteps c₁ d₁ t m ≤ ControlTime.samplePrepareSteps c₂ d₂ t m := by
  dsimp only [ControlTime.samplePrepareSteps, ControlTime.seqTime, ControlTime.prepareSteps]
  have h1 : ControlTime.gluePoly c₁ d₁ m ≤ ControlTime.gluePoly c₂ d₂ m :=
    ControlTime.gluePoly_mono hc hd le_rfl
  have h2 : 2 * ControlTime.gluePoly c₁ d₁ m ≤ 2 * ControlTime.gluePoly c₂ d₂ m := by omega
  have h3 : ControlTime.gluePoly c₁ d₁ (2 * ControlTime.gluePoly c₁ d₁ m) ≤
      ControlTime.gluePoly c₂ d₂ (2 * ControlTime.gluePoly c₂ d₂ m) :=
    ControlTime.gluePoly_mono hc hd h2
  have h4 := ControlTime.stepEnvelope_mono t h3
  omega

private theorem samplePrepareControlProfile_mono {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {k₁ k₂ s₁ s₂ c₁ c₂ d₁ d₂ : ℕ}
    (hk : k₁ ≤ k₂) (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    {n : ℕ} {B : ControlTime.ControlProfile} {prog : α → ProbComp β}
    (h : ControlTime.WithinControlProfile input output n
      (ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁ B) prog) :
    ControlTime.WithinControlProfile input output n
      (ControlTime.samplePrepareControlProfile k₂ s₂ c₂ d₂ B) prog :=
  ComputesInControlTimeOn.mono h (by dsimp only [ControlTime.samplePrepareControlProfile]; omega)
    (by dsimp only [ControlTime.samplePrepareControlProfile]; omega) fun x => by
    dsimp only [ControlTime.samplePrepareControlProfile]
    exact samplePrepareSteps_mono hc hd B.profile (input x).length

/-- **Uniform finite-control bridge from `WithinGMWControl` to `WithinDDHControl`:** for any fixed
`otSpec Bool`-hybrid protocol `Q` with PPT coin samplers and polytime steps and any polytime input
family `x`, there exist fixed adversary- and `n`-independent overheads `(kGlue, sGlue, c, d)` such
that every `WithinGMWControl` distinguisher `D` maps across `F.roundEnvToDDHDistinguisher` into
`F.WithinDDHControl` at `ControlTime.samplePrepareControlProfile kGlue sGlue c d B` simultaneously
for every challenged round `j ∈ receiverOracleRounds I sc₀`. -/
theorem exists_withinControlProfile_roundEnvToDDHDistinguisher
    (F : PrimeOrderGroupFamily) {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {In Coins₀ Out : Fin m → Type} (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) fun _ : Unit => Q.sampleCoins i)
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i))
      encOut encMsg Q.steps)
    (I : Finset (Fin m)) {x : (nSec : ℕ) → F.Desc → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile)
        (D : (nSec : ℕ) → (d : F.Desc) →
          ((i : I) → PartyView In
            (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
              (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
              (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
            (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
            ((i : Fin m) → Out i) → ProbComp Bool),
        WithinGMWControl F encIn encCoins₀ encOut encMsg I n B D →
        ∀ j ∈ receiverOracleRounds I sc₀,
          F.WithinDDHControl n (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
                I x D j)) := by
  classical
  let roundSpec := fun u : {j : ℕ // j ∈ receiverOracleRounds I sc₀} =>
    ControlTime.exists_withinControlProfile_samplePrepare (output := encBool)
      (isPPTOn_ddhOTProbRoundGuessSampler F Q encIn encCoins₀ encOut encMsg
        hcoins hsteps I hx u.val u.property)
      (ComputableInPolyTime.snd F.encDDHInput
        (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
          (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ => encOut)
          (fun d => Schedule.OuterMessageEncodings.compose
            (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I))
  let S := (receiverOracleRounds I sc₀).attach
  let kOf := fun u => Classical.choose (roundSpec u)
  let sOf := fun u => Classical.choose (Classical.choose_spec (roundSpec u))
  let cOf := fun u => Classical.choose (Classical.choose_spec (Classical.choose_spec (roundSpec u)))
  let dOf := fun u =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (roundSpec u))))
  refine ⟨S.sup kOf, S.sup sOf, max 1 (S.sup cOf), max 1 (S.sup dOf),
    le_max_left 1 _, le_max_left 1 _, fun n B D hD j hj => ?_⟩
  let u : {j : ℕ // j ∈ receiverOracleRounds I sc₀} := ⟨j, hj⟩
  have hu : u ∈ S := Finset.mem_attach _ u
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (roundSpec u))))
  have hround := (hspec.2.2 n B (fun y => D y.secParam y.desc (y.views, y.outputs)) hD).congr
    fun a => (ProbComp.eval_bind _ _).trans
      (eval_roundEnvToDDHDistinguisher_eq_bind_ddhOTProbRoundGuessSampler F Q I x D j hj a).symm
  exact samplePrepareControlProfile_mono (Finset.le_sup hu) (Finset.le_sup hu)
    (le_trans (Finset.le_sup hu) (le_max_right 1 _))
    (le_trans (Finset.le_sup hu) (le_max_right 1 _)) hround

/-- Fixed-protocol, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (falling short of `ProtocolFamily.SemiHonestWithin`, which remains open):
for any fixed `otSpec Bool` protocol `Q`, static coalition `I`, and deterministic
`ComputableInPolyTime` input family `x`, there exist `(setup, εDDH)`-independent reduction constants
`(kGlue, sGlue, c, dGlue)` (depending opaquely on `(F, Q, encIn, encCoins₀, encOut, encMsg, I, x)`)
transferring any `F.WithinDDHControl` DDH bound `εDDH` to concrete `Game.IndistinguishableWithin`
privacy on `gmwSetupIdealGame` / `gmwSetupRealGame` against `WithinGMWControl` distinguishers for
`(Q.compose bitOTOfGroupOT).compose ddhOTProb`, with uncertified simulator `composeSim`. -/
theorem gmwDDHOTProb_compose_of_ddhControlWithin
    {F : PrimeOrderGroupFamily}
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) fun _ : Unit => Q.sampleCoins i)
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i))
      encOut encMsg Q.steps)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) →
      CoalitionSimulator (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)
        In (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) Out I)
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    (hP : ∀ nSec d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint (otWorld (F.Carrier d)) I
        (x nSec d)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εDDH →
        Game.IndistinguishableWithin
          (gmwSetupIdealGame setup I
            (fun nSec d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
              (fun _ => F.ddhOTProbSimAll nSec d))
            (fun _ => f) x)
          (gmwSetupRealGame setup
            (fun nSec d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
              fun _ => F.ddhOTProbProtocol nSec d)
            (fun _ => noOracleWorld) I x)
          (WithinGMWControl F encIn encCoins₀ encOut encMsg I)
          (fun nSec B =>
            ((receiverOracleRounds I sc₀).card : ℝ≥0) *
              εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
            (((senderOracleRounds I sc₀).card * 2 +
                (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) /
              2 ^ nSec) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    exists_withinControlProfile_roundEnvToDDHDistinguisher F Q encIn encCoins₀ encOut encMsg
      hcoins hsteps I hx
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun {setup} {εDDH} hDDH nSec B D hD => ?_⟩
  change setupSemiHonestAdvantage (setup nSec)
    (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
      fun _ => F.ddhOTProbProtocol nSec d)
    (fun _ => noOracleWorld) (fun _ => f) I
    (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
      (fun _ => F.ddhOTProbSimAll nSec d))
    (x nSec) (D nSec) ≤ _
  have hle := advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d)) f I S₁ x (hP nSec) D
  have hsum : (∑ j ∈ receiverOracleRounds I sc₀,
      Game.advantage
        (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
          (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
            I x D j)) nSec)
        (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
          (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
            I x D j)) nSec)) ≤
      ((receiverOracleRounds I sc₀).card : ℝ≥0) *
        εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) := by
    calc ∑ j ∈ receiverOracleRounds I sc₀, _
      _ ≤ ∑ _j ∈ receiverOracleRounds I sc₀,
          εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) :=
        Finset.sum_le_sum fun j hj => hDDH nSec _ _ (hmap nSec B D hD j hj)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hle.trans (le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_)
  push_cast
  ring_nf
  rfl

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (falling short of `ProtocolFamily.SemiHonestWithin`, which remains open):
for fixed `(F, m, n, k, C, I, x)`, yields `(setup, εDDH)`-independent reduction constants
`(kGlue, sGlue, c, dGlue)` transferring any `F.WithinDDHControl` DDH bound `εDDH` to concrete
`Game.IndistinguishableWithin` privacy on `gmwSetupIdealGame` / `gmwSetupRealGame` for deterministic
plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`), with uncertified `noncomputable` simulator
`gmwDDHOTProbSim` and opaque per-`(F, m, n, k, C, I, x)` overheads backed by
`ComputableInPolyTime.of_finite` and `otBoolStepsPolyTime_of_finite` (not `poly(m, n, |C|)`). -/
theorem gmwDDHOTProb_of_ddhControlWithin
    {F : PrimeOrderGroupFamily}
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εDDH →
        Game.IndistinguishableWithin
          (gmwSetupIdealGame setup I (fun nSec d => gmwDDHOTProbSim F nSec d m n k C I)
            (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C)) x)
          (gmwSetupRealGame setup (fun nSec d => gmwDDHOTProbProtocol F nSec d m n k C)
            (fun _ => noOracleWorld) I x)
          (WithinGMWControl F (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C)
            (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C) I)
          (fun nSec B =>
            ((receiverOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) *
              εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
            (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 +
                (receiverOracleRounds I (gmwOT12Schedule m n k C)).card * 14 : ℕ) : ℝ≥0) /
              2 ^ nSec) :=
  gmwDDHOTProb_compose_of_ddhControlWithin (gmwOT12Protocol m n k C)
    (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C) (fun _ => encBitString k)
    (gmwOT12MessageEncodings m n k C) (isPPTOn_gmwOT12SampleCoins m n k C)
    (otBoolStepsPolyTime_gmwOT12 m n k C) (.ofDeterministic (circuitFunctionality m n k C)) I
    (fun d => gmwGroupOTSim (F.generator d) m n k C I) hx
    (fun nSec d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I
      (x nSec d))

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (falling short of `ProtocolFamily.SemiHonestWithin`, which remains open):
for fixed `(F, m, coins, n, k, C, I, x)` and proper static coalition `I ≠ Finset.univ`, yields
`(setup, εDDH)`-independent reduction constants `(kGlue, sGlue, c, dGlue)` transferring any
`F.WithinDDHControl` DDH bound `εDDH` to concrete `Game.IndistinguishableWithin` privacy on
`gmwSetupIdealGame` / `gmwSetupRealGame` for randomized plain-model fair-coin DDH-GMW
(`gmwDDHOTProbRandomizedProtocol`), with uncertified `noncomputable` simulator
`gmwDDHOTProbRandomizedSim` and opaque per-`(F, m, coins, n, k, C, I, x)` overheads backed by
`ComputableInPolyTime.of_finite` and `otBoolStepsPolyTime_of_finite`
(not `poly(m, coins, n, |C|)`). -/
theorem gmwDDHOTProbRandomized_of_ddhControlWithin
    {F : PrimeOrderGroupFamily}
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n)) :
    let sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εDDH →
        Game.IndistinguishableWithin
          (gmwSetupIdealGame setup I
            (fun nSec d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I)
            (fun _ => randomizedCircuitFunctionality m coins n k C) x)
          (gmwSetupRealGame setup
            (fun nSec d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
            (fun _ => noOracleWorld) I x)
          (WithinGMWControl F (fun _ => encBitString n) (gmwOT12RandomizedCoinsEnc m coins n k C)
            (fun _ => encBitString k)
            (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) I)
          (fun nSec B =>
            ((receiverOracleRounds I sc₀).card : ℝ≥0) *
              εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
            (((senderOracleRounds I sc₀).card * 2 +
                (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) /
              2 ^ nSec) :=
  gmwDDHOTProb_compose_of_ddhControlWithin (gmwOT12RandomizedProtocol m coins n k C)
    (fun _ => encBitString n) (gmwOT12RandomizedCoinsEnc m coins n k C)
    (fun _ => encBitString k)
    (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
    (isPPTOn_gmwOT12RandomizedSampleCoins m coins n k C)
    (otBoolStepsPolyTime_gmwOT12Randomized m coins n k C)
    (randomizedCircuitFunctionality m coins n k C) I
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) hx
    (fun nSec d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d))

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest
asymptotic step toward `#1212` and `#5293` (falling short of `ProtocolFamily.SemiHonestSecure`,
which remains open): recovers `Negligible` setup-averaged semi-honest advantage for deterministic
plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`, uncertified `noncomputable` simulator
`gmwDDHOTProbSim`, `of_finite`-backed per-`(F, m, n, k, C, I, x)` reduction overheads) against
uniform strict-PPT distinguishers from finite-control `WithinDDHControl` DDH bounds negligible on
every polynomially bounded `ControlProfile`. -/
theorem gmwDDHOTProb_negligible_of_controlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
          (gmwGroupOTSchedule (F.Carrier d) m n k C))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m n k C)) i) ×
        ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins (sc₀ := gmwOT12Schedule m n k C) (gmwOT12CoinsEnc m n k C))
        (fun _ _ => encBitString k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (gmwOT12Schedule m n k C) (gmwOT12MessageEncodings m n k C)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hind⟩ :=
    gmwDDHOTProb_of_ddhControlWithin m n k C I hx
  obtain ⟨b, hb, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hD
  have hDDH' : Negligible fun nSec =>
      ((receiverOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) *
        εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue b) :=
    (hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hb)).const_mul _
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
      (fun d => gmwDDHOTProbProtocol F nSec d m n k C) (fun _ => noOracleWorld)
      (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
      (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      ((receiverOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) *
        εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue b) +
      (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 +
          (receiverOracleRounds I (gmwOT12Schedule m n k C)).card * 14 : ℕ) : ℝ≥0) /
        2 ^ nSec := fun nSec =>
    hind hDDH nSec b D (hw nSec)
  negligible using hle

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest
asymptotic step toward `#1212` and `#5293` (falling short of `ProtocolFamily.SemiHonestSecure`,
which remains open): for proper static coalition `I ≠ Finset.univ`, recovers `Negligible`
setup-averaged semi-honest advantage for randomized plain-model fair-coin DDH-GMW
(`gmwDDHOTProbRandomizedProtocol`, uncertified `noncomputable` simulator
`gmwDDHOTProbRandomizedSim`, `of_finite`-backed per-`(F, m, coins, n, k, C, I, x)` reduction
overheads) against uniform strict-PPT distinguishers from finite-control `WithinDDHControl` DDH
bounds negligible on every polynomially bounded `ControlProfile`. -/
theorem gmwDDHOTProbRandomized_negligible_of_controlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
              (fun j => BitString coins ×
                GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
            (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k
            (C.comp (xorPreludeCircuit m n coins))))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k
            (C.comp (xorPreludeCircuit m n coins)))) i) ×
        ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins
          (sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
          (gmwOT12RandomizedCoinsEnc m coins n k C))
        (fun _ _ => encBitString k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
          (gmwOT12MessageEncodings m (n + coins) k
            (C.comp (xorPreludeCircuit m n coins)))) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) := by
  let sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hind⟩ :=
    gmwDDHOTProbRandomized_of_ddhControlWithin m coins n k C hI hx
  obtain ⟨b, hb, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hD
  have hDDH' : Negligible fun nSec =>
      ((receiverOracleRounds I sc₀).card : ℝ≥0) *
        εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue b) :=
    (hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hb)).const_mul _
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
      (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
      (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
      (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      ((receiverOracleRounds I sc₀).card : ℝ≥0) *
        εDDH nSec (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue b) +
      (((senderOracleRounds I sc₀).card * 2 +
          (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) /
        2 ^ nSec := fun nSec =>
    hind hDDH nSec b D (hw nSec)
  negligible using hle

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest
statistical step toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`;
`gmwDDHOTProbSim` is `noncomputable` with no `IsPPTOn` certificate): unconditional concrete bound
without DDH when static coalition `I` contains no OT receiver round
(`receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅`), bounding every distinguisher (regardless
of resources) by `(senderOracleRounds I _).card * (2 / 2 ^ nSec)`. -/
theorem gmwDDHOTProb_sender_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hrecv : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((nSec : ℕ) → (d : F.Desc) →
        ((i : I) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit)
              (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
            (gmwGroupOTSchedule (F.Carrier d) m n k C))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (gmwGroupOTSchedule (F.Carrier d) m n k C)) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup I (fun nSec d => gmwDDHOTProbSim F nSec d m n k C I)
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C)) x)
      (gmwSetupRealGame setup (fun nSec d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) I x)
      Within (fun nSec _ =>
        ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec)) :=
  fun nSec _ D _ => by
  change setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
    (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
    (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤ _
  exact advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec m n k C I hrecv
    (x nSec) (D nSec)

/-- Fixed-circuit, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step
toward `#1212` and `#5293` (not `ProtocolFamily.SemiHonestWithin`; `gmwDDHOTProbSim` is
`noncomputable` with no `IsPPTOn` certificate): unconditional `0`-error empty-coalition (`∅`)
concrete privacy for deterministic plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`) against
arbitrary resources and distinguishers. -/
theorem gmwDDHOTProb_empty_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n)
    (Within : ℕ → Resource →
      ((nSec : ℕ) → (d : F.Desc) →
        ((i : (∅ : Finset (Fin m))) → PartyView (fun _ => BitString n)
          (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit)
              (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
            (gmwGroupOTSchedule (F.Carrier d) m n k C))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (gmwGroupOTSchedule (F.Carrier d) m n k C)) i) ×
          ((i : Fin m) → BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup ∅ (fun nSec d => gmwDDHOTProbSim F nSec d m n k C ∅)
        (fun _ => Functionality.ofDeterministic (circuitFunctionality m n k C)) x)
      (gmwSetupRealGame setup (fun nSec d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) ∅ x)
      Within (fun _ _ => 0) := fun nSec _ D _ => by
  change setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
    (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) ∅
    (fun d => gmwDDHOTProbSim F nSec d m n k C ∅) (x nSec) (D nSec) ≤ 0
  exact (advantage_gmwDDHOTProb_empty F (setup nSec) nSec m n k C (x nSec) (D nSec)).le

/-- **Constant-group separation on `WithinDDHControl`:** for every `PrimeOrderGroupFamily` `F` and
fixed group descriptor `d : F.Desc`, `ddhSmallFactorDistinguisher` with `factor _ _ := F.order d`
runs within some polynomially bounded `ControlProfile` `b` and achieves advantage at least
`(F.order d : ℝ≥0)⁻¹` against `setup := fun _ => PMF.pure d`, refuting any `WithinDDHControl` DDH
bound whose error drops below `(F.order d : ℝ≥0)⁻¹`. -/
theorem not_ddhControlWithin_pure (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hlt : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      ∃ n, ε n b < (F.order d : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (F.ddhRealGame fun _ => PMF.pure d)
        (F.ddhRandomGame fun _ => PMF.pure d) F.WithinDDHControl ε := by
  let D : F.DDHDistinguisher :=
    F.toCyclicGroupFamily.ddhSmallFactorDistinguisher fun _ _ => F.order d
  have hppt : D.IsPPT :=
    (F.isPPT_toCyclicGroupFamily_iff D).mp
      (CyclicGroupFamily.isPPT_ddhSmallFactorDistinguisher F.toCyclicGroupFamily
        (fun _ _ => F.order d) (ComputableInPolyTime.const (F.order d)))
  obtain ⟨b, hb, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hppt
  obtain ⟨n, hn⟩ := hlt b hb
  refine Game.IndistinguishableWithin.not_of_lt n b D (hw n) (hn.trans_le ?_)
  exact CyclicGroupFamily.inv_le_advantage_ddhSmallFactorDistinguisher F.toCyclicGroupFamily
    (fun _ => PMF.pure d) (fun _ _ => F.order d) n (F.order d) fun d' hd' => by
      have h0 : (d' : F.Desc) ∈ (PMF.pure d).support := hd'
      rw [_root_.PMF.support_pure] at h0
      cases h0
      exact ⟨F.prime_order d, dvd_refl _, le_rfl⟩

end Cslib.Crypto.Protocols.MPC
