/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators

/-!
# Concrete security and reduction step helpers for DDH oblivious transfer

This module packages `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`,
`CslibFrontier/Crypto/Protocols/MPC/DDHOT/Family.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/DDHOT/Simulators.lean` into `n`-indexed concrete
`Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` bounds:

* `ddhOTProtocol`: unconditional `0`-error sender privacy (`ddhOT_sender_indistinguishableWithin`),
  a conditional receiver reduction step (`ddhOT_receiver_indistinguishableWithin_of_reduction`), and
  an explicit `n`-indexed malicious-receiver separation below `1 - (Fintype.card (G n) : ℝ)⁻¹`
  against `ddhOTUncheckedProtocol` (`ddhOTUnchecked_malicious_not_indistinguishableWithin`).
* `ddhOTProbFamily`: all four static coalitions `I ∈ {∅, {0}, {1}, Finset.univ}`:
  * `∅` and `Finset.univ`: unconditional `0`-error `ProtocolFamily.SemiHonestWithin` reusing
    `idealJoint_ddhOTProb_empty` and `idealJoint_ddhOTProb_univ`;
  * `{0}` (corrupted sender): unconditional `2 / 2 ^ n` statistical security
    (`ddhOTProbFamily_sender_indistinguishableWithin`, `ddhOTProbFamily_sender_semiHonestWithin`);
  * `{1}` (corrupted receiver): conditional reduction transfer steps across
    `ddhOTReceiverToDDHDistinguisher` with additive statistical error `14 / 2 ^ n`.

The receiver reduction lemmas (`…_of_reduction`) are conditional step helpers carrying caller
hypotheses on constructed reductions (`#5293`, `#6045`); any computational instantiation of their
`Within` predicates must bound encoded machine description size (`#5285`).

## Main results

* `Cslib.Crypto.Protocols.MPC.ddhOT_sender_indistinguishableWithin`: `0`-error sender privacy of
  `ddhOTProtocol` against arbitrary distinguishers.
* `Cslib.Crypto.Protocols.MPC.ddhOT_receiver_indistinguishableWithin_of_reduction`: conditional DDH
  reduction step for `ddhOTProtocol` against a corrupted receiver.
* `Cslib.Crypto.Protocols.MPC.ddhOTUnchecked_malicious_not_indistinguishableWithin`: concrete
  malicious-receiver separation below `1 - (Fintype.card (G n) : ℝ)⁻¹` for
  `ddhOTUncheckedProtocol`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_empty_semiHonestWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_sender_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_sender_semiHonestWithin`:
  unconditional `Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` bounds for
  `ddhOTProbFamily` at `∅` and `{0}`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_univ_semiHonestWithin`: unconditional
  `ProtocolFamily.SemiHonestWithin` bound for `ddhOTProbFamily` at `Finset.univ`.
* `PrimeOrderGroupFamily.ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction`,
  `PrimeOrderGroupFamily.ddhOTProbFamily_receiver_semiHonestWithin_of_reduction`: conditional
  receiver reduction step helpers (`εDDH + 14 / 2 ^ n`) for `ddhOTProbFamily`.
-/

public section

open scoped NNReal

/-! ### `ddhOTProtocol` concrete security steps and malicious-receiver separation -/

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto _root_.Cslib.Crypto.Protocols.MPC.Composition

/-- **Unconditional `0`-error sender privacy** of `ddhOTProtocol`: for any `n`-indexed
prime-order group sequence `(G k, g k, q k)` and inputs `x k`, every distinguisher against `{0}`
(regardless of resources) has `0` distinguishing advantage in `composeOuterRealGame` vs.
`composeOuterIdealGame`. -/
theorem ddhOT_sender_indistinguishableWithin {Resource : Type*}
    (G : ℕ → Type) [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (G k)]
    (g : ∀ k, G k) (q : ℕ → ℕ) [∀ k, NeZero (q k)] [∀ k, Module (ZMod (q k)) (G k)]
    (x : ∀ k, (i : Fin 2) → OTIn (G k) i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (G k)) (DDHOTCoins (q k)) (ddhOTSchedule (G k)) i) ×
        ((i : Fin 2) → OTOut (G k) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => otFunctionality (G k)) (fun _ => {0})
        (fun k => ddhOTSenderSim (g k) (q k)) x)
      (composeOuterRealGame (fun k => ddhOTProtocol (g k) (q k)) (fun _ => noOracleWorld)
        (fun _ => {0}) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  (semiHonestAdvantage_ddhOT_sender (g n) (q n) (x n) (D n)).le

/-- Conditional reduction step helper for `ddhOTProtocol` against a corrupted receiver (`{1}`),
**not** a standalone computational security theorem (`#5293`, `#6045`): transfers a caller-supplied
`WithinDDH`-bounded `ddhAdvantage` bound `εDDH` onto `ddhOTProtocol` with `0` statistical loss
through `ddhOTReduction`, assuming `hMap` (`WithinOT` maps into `WithinDDH` on the constructed
reduction). Computational instantiations of `WithinOT` / `WithinDDH` must bound encoded description
size (`#5285`). -/
theorem ddhOT_receiver_indistinguishableWithin_of_reduction {OTRes DDHRes : Type*}
    (G : ℕ → Type) [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (G k)]
    (g : ∀ k, G k) (q : ℕ → ℕ) [∀ k, NeZero (q k)] [∀ k, Module (ZMod (q k)) (G k)]
    (hgen : ∀ k (y : G k), ∃ r : ZMod (q k), r • g k = y)
    (x : ∀ k, (i : Fin 2) → OTIn (G k) i)
    (WithinOT : ℕ → OTRes →
      ((k : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (G k)) (DDHOTCoins (q k)) (ddhOTSchedule (G k)) i) ×
        ((i : Fin 2) → OTOut (G k) i) → ProbComp Bool) → Prop)
    (WithinDDH : ℕ → DDHRes → (∀ k, G k → G k → G k → ProbComp Bool) → Prop)
    (mapRes : ℕ → OTRes → DDHRes) (εDDH : ℕ → DDHRes → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (ddhRealExperiment (q k) (g k) (A k)))
      (fun A k => ProbComp.eval (ddhRandomExperiment (q k) (g k) (A k)))
      WithinDDH εDDH)
    (hMap : ∀ n r D, WithinOT n r D →
      WithinDDH n (mapRes n r) fun k => ddhOTReduction (g k) (q k) (x k) (D k)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => otFunctionality (G k)) (fun _ => {1})
        (fun k => ddhOTReceiverSim (g k) (q k)) x)
      (composeOuterRealGame (fun k => ddhOTProtocol (g k) (q k)) (fun _ => noOracleWorld)
        (fun _ => {1}) x)
      WithinOT (fun n r => εDDH n (mapRes n r)) := by
  intro n r D hD
  change semiHonestAdvantage (ddhOTProtocol (g n) (q n)) noOracleWorld (otFunctionality (G n)) {1}
    (ddhOTReceiverSim (g n) (q n)) (x n) (D n) ≤ εDDH n (mapRes n r)
  rw [semiHonestAdvantage_ddhOT_receiver_eq (g n) (q n) (hgen n) (x n) (D n)]
  exact hDDH n (mapRes n r) (fun k => ddhOTReduction (g k) (q k) (x k) (D k)) (hMap n r D hD)

/-- **Concrete malicious-receiver separation** for `ddhOTUncheckedProtocol`: for any `n`-indexed
simulator sequence `S`, no `Game.IndistinguishableWithin` bound can hold with error strictly below
`1 - (Fintype.card (G n) : ℝ)⁻¹` at an admissible `(n, r)`. -/
theorem ddhOTUnchecked_malicious_not_indistinguishableWithin {Resource : Type*}
    (G : ℕ → Type) [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (G k)] [∀ k, Fintype (G k)]
    (g : ∀ k, G k) (q : ℕ → ℕ) [∀ k, NeZero (q k)] [∀ k, Module (ZMod (q k)) (G k)]
    (b₀ b₁ : ∀ k, ZMod (q k))
    (S : ∀ k, ProbComp (Bool × (G k → ProbComp (G k × G k))))
    (Within : ℕ → Resource → Unit → Prop) (n : ℕ) (r : Resource) (hw : Within n r ())
    {ε : ℕ → Resource → ℝ≥0} (hlt : (ε n r : ℝ) < 1 - (Fintype.card (G n) : ℝ)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun _ k => ProbComp.eval (ddhOTUncheckedRealGame (g k) (q k) (b₀ k) (b₁ k)))
      (fun _ k => ProbComp.eval (ddhOTUncheckedIdealGame (S k)))
      Within ε := by
  intro hind
  have hle :
      (Game.advantage (ProbComp.eval (ddhOTUncheckedRealGame (g n) (q n) (b₀ n) (b₁ n)))
        (ProbComp.eval (ddhOTUncheckedIdealGame (S n))) : ℝ) ≤ ε n r :=
    NNReal.coe_le_coe.mpr (hind n r () hw)
  have hge := ddhOTUnchecked_malicious_receiver_advantage (g n) (q n) (b₀ n) (b₁ n) (S n)
  exact not_le_of_gt hlt (hge.trans hle)

end Cslib.Crypto.Protocols.MPC

/-! ### Fair-coin `ddhOTProbFamily` concrete security bounds across all static coalitions -/

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Protocols.MPC

variable (F : PrimeOrderGroupFamily)

/-- **Unconditional `0`-error empty-coalition (`∅`) concrete security** of `F.ddhOTProbFamily`
against any environment resource predicate `Within`, reusing `idealJoint_ddhOTProb_empty`. -/
theorem ddhOTProbFamily_empty_semiHonestWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily setup ∅ → Prop) :
    F.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup ∅ F.ddhOTEncoding Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect
    (SimulatorFamily.isPPT_empty F.ddhOTEncoding) Within F.idealJoint_ddhOTProb_empty

/-- **Unconditional concrete statistical sender security** for `F.ddhOTProbFamily`: against a
corrupted sender (`{0}`), every environment (regardless of resources) has advantage at most
`2 / 2 ^ n` between the real game and `F.ddhOTSenderSimProb`. -/
theorem ddhOTProbFamily_sender_indistinguishableWithin {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily setup {0} → Prop) :
    Game.IndistinguishableWithin
      (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {0})
      (F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {0}
        F.ddhOTSenderSimProb)
      Within (fun n _ => 2 / 2 ^ n) :=
  fun n _ Z _ => F.advantage_ddhOTProbSenderGame_le setup Z n

/-- **Concrete `ProtocolFamily.SemiHonestWithin` form of unconditional statistical sender privacy**
for `F.ddhOTProbFamily` at error `2 / 2 ^ n`. -/
theorem ddhOTProbFamily_sender_semiHonestWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily setup {0} → Prop) :
    F.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup {0} F.ddhOTEncoding Within
      (fun n _ => 2 / 2 ^ n) :=
  ⟨F.ddhOTSenderSimProb, F.isPPT_ddhOTSenderSimProb,
    F.ddhOTProbFamily_sender_indistinguishableWithin setup Within⟩

/-- Conditional reduction step helper for `F.ddhOTProbFamily` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied DDH
`Game.IndistinguishableWithin` bound `(WithinDDH, εDDH)` across the constructed reduction
`F.ddhOTReceiverToDDHDistinguisher` assuming `hMap`, with additive statistical error `14 / 2 ^ n`.
Computational instantiations of `WithinOT` / `WithinDDH` must enforce encoded description-size
bounds (`#5285`); for finite-control bounds, `WithinDDH` should be invariant off
`(setup n).support`, where `F.ddhOTReceiverToDDHDistinguisher` falls back to its totalized stage-1
extension. -/
theorem ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction {OTRes DDHRes : Type*}
    (setup : ℕ → PMF F.Desc)
    {WithinOT : ℕ → OTRes → Environment F.ddhOTProbFamily setup {1} → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → OTRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinDDH n (mapRes n r) (F.ddhOTReceiverToDDHDistinguisher setup Z)) :
    Game.IndistinguishableWithin
      (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {1})
      (F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {1}
        F.ddhOTReceiverSimProb)
      WithinOT (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) := by
  simpa only [one_mul] using
    Game.IndistinguishableWithin.of_reduction hDDH (F.ddhOTReceiverToDDHDistinguisher setup) mapRes
      (fun _ _ => 1) (fun n _ => 14 / 2 ^ n) hMap
      fun n _ Z _ => by
        simpa only [one_mul] using F.advantage_ddhOTProbReceiverGame_le setup Z n

/-- Conditional `ProtocolFamily.SemiHonestWithin` reduction step helper for `F.ddhOTProbFamily`
against a corrupted receiver (`{1}`), **not** a cited standalone security theorem (`#5293`,
`#6045`): pairs `F.isPPT_ddhOTReceiverSimProb` with
`ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction`. Computational instantiations of
`WithinOT` / `WithinDDH` must enforce encoded description-size bounds (`#5285`); for finite-control
bounds, `WithinDDH` should be invariant off `(setup n).support`. -/
theorem ddhOTProbFamily_receiver_semiHonestWithin_of_reduction {OTRes DDHRes : Type*}
    (setup : ℕ → PMF F.Desc)
    {WithinOT : ℕ → OTRes → Environment F.ddhOTProbFamily setup {1} → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → OTRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinDDH n (mapRes n r) (F.ddhOTReceiverToDDHDistinguisher setup Z)) :
    F.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup {1} F.ddhOTEncoding WithinOT
      (fun n r => εDDH n (mapRes n r) + 14 / 2 ^ n) :=
  ⟨F.ddhOTReceiverSimProb, F.isPPT_ddhOTReceiverSimProb,
    F.ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction setup mapRes hDDH hMap⟩

/-- **Unconditional `0`-error full-coalition (`Finset.univ`) concrete security** of
`F.ddhOTProbFamily` against any environment resource predicate `Within`, reusing
`F.isPPT_ddhOTFullSimProb` and `F.idealJoint_ddhOTProb_univ`. -/
theorem ddhOTProbFamily_univ_semiHonestWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → Environment F.ddhOTProbFamily setup Finset.univ → Prop) :
    F.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup Finset.univ F.ddhOTEncoding Within
      (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect
    F.isPPT_ddhOTFullSimProb Within F.idealJoint_ddhOTProb_univ

end Cslib.Crypto.PrimeOrderGroupFamily
