/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.DealClient
public import CslibFrontier.Crypto.Protocols.OT.Tetrahedral
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Semi-Honest Correlated-Source OT Bounds and Sharpness

Resource-indexed concrete `Game.IndistinguishableWithin` security games, impossibility results,
explicit `1`-ROT tightness via `Cslib.Crypto.Protocols.OT.Tetrahedral`, and an explicit leaky
`2`-ROT protocol (`deal211LeakTwoROTProto`) separating real from simulated views by advantage
`1 / 2` over correlated randomness (`Cslib.Crypto.Protocols.OT.CorrelatedBound.Protocol` and
`Cslib.Crypto.Protocols.OT.CorrelatedBound.DealClient`).

## Main definitions

* `Cslib.Crypto.Protocols.OT.corrSemiHonestRealGame`,
  `Cslib.Crypto.Protocols.OT.corrSemiHonestIdealGame`: concrete real-vs-ideal coalition
  distinguishing games for correlated-setup protocols.
* `Cslib.Crypto.Protocols.OT.eqViewDistinguisher`: point-equality view distinguisher.
* `Cslib.Crypto.Protocols.OT.deal211ROTSc`, `Cslib.Crypto.Protocols.OT.Deal211ROTCoins`,
  `Cslib.Crypto.Protocols.OT.deal211ROTProto`, `Cslib.Crypto.Protocols.OT.deal211ROTSim`:
  1-round 0-coin `1`-ROT protocol and setup simulator over `deal211` wrapping
  `Tetrahedral.aliceTable` and `Tetrahedral.bobTable`.
* `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTSc`,
  `Cslib.Crypto.Protocols.OT.Deal211LeakTwoROTCoins`,
  `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTProto`,
  `Cslib.Crypto.Protocols.OT.leakTwoROTDistinguisher`: `2`-ROT protocol over `deal211` realizing
  `idealROT 2` outputs while leaking Alice's slot-1 bits, together with its distinguisher.

## Main results

* `Cslib.Crypto.Protocols.OT.advantage_corrSemiHonest_eq_zero_of_perfect`,
  `Cslib.Crypto.Protocols.OT.corrSemiHonest_indistinguishableWithin_of_perfect`: zero-advantage and
  concrete-indistinguishability bridges for `MPC.PerfectSemiHonestPrivateProperWithSetup`.
* `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_mutualInfo_lt`,
  `Cslib.Crypto.Protocols.OT.not_corrChosenOT_zeroIndistinguishable_of_mutualInfo_lt`,
  `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_deal211_two_le`,
  `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_deal211Batch_lt`: zero-error
  concrete impossibility when `mutualInfo source < k`.
* `Cslib.Crypto.Protocols.OT.perfectSemiHonestPrivate_deal211ROTProto`,
  `Cslib.Crypto.Protocols.OT.deal211ROTProto_indistinguishableWithin`: `k = 1` tightness over
  `dealSource deal211`.
* `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTProto_correct`,
  `Cslib.Crypto.Protocols.OT.advantage_deal211LeakTwoROT_eq_half`,
  `Cslib.Crypto.Protocols.OT.not_deal211LeakTwoROT_indistinguishableWithin_lt`: exact `idealROT 2`
  output correctness and advantage-`1 / 2` separation against every setup simulator.

## Implementation notes

* Concrete security games wrap `MPC.Protocol` with setup into `Game.IndistinguishableWithin`, using
  the classical point-equality distinguisher `eqViewDistinguisher` to convert zero-error concrete
  indistinguishability on `{0}` and `{1}` back to exact `PMF` equality for
  `rot_le_mutualInfo` / `chosenOT_le_mutualInfo`.
* `deal211ROTProto` wraps the deterministic `Tetrahedral` lookup tables with zero private coins;
  `deal211ROTSim` samples uniformly from the size-6 `Fin 24` output fibers so exact privacy follows
  directly from `Tetrahedral.alice_privacy` and `Tetrahedral.bob_privacy`.
* `deal211LeakTwoROTProto` runs `Tetrahedral` on slot 0 and leaks Alice's slot-1 pair to Bob;
  `leakTwoROTDistinguisher` obtains advantage `1 / 2` against every setup simulator via the
  unselected-bit reparameterization `idealROT_eq_reparam`.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### Concrete correlated-setup semi-honest security games -/

section SemiHonestGames

variable {X In Coins Out : ℕ → Fin 2 → Type} {sc : ℕ → Schedule 2 noOracleSpec}

/-- Real-world distinguishing game for a correlated-setup two-party protocol `proto n` against
static coalition `I n` on functionality inputs `x n` and distinguisher `D n`. -/
@[expose] noncomputable def corrSemiHonestRealGame
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ) : Game :=
  ((setup n (x n)).bind ((proto n).realJoint noOracleWorld (I n))).bind fun v =>
    ProbComp.eval (D n v)

/-- Ideal-world distinguishing game for functionality `f n` and setup simulator `S n (I n)` against
coalition `I n` on functionality inputs `x n` and distinguisher `D n`. -/
@[expose] noncomputable def corrSemiHonestIdealGame
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (do
    let v ← idealJoint (f n) (I n) (S n (I n)) (x n)
    D n v)

/-- Perfect proper-coalition privacy with a setup at `n` gives zero distinguishing advantage
between `corrSemiHonestRealGame` and `corrSemiHonestIdealGame` for every distinguisher. -/
theorem advantage_corrSemiHonest_eq_zero_of_perfect
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ)
    (hI : I n ≠ Finset.univ)
    (hPriv : PerfectSemiHonestPrivateProperWithSetup (proto n) noOracleWorld (setup n)
      (f n) (S n)) :
    Game.advantage (corrSemiHonestRealGame proto setup I x D n)
      (corrSemiHonestIdealGame f S I x D n) = 0 := by
  simp only [corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind,
    ← hPriv (I n) hI (x n)]
  exact Game.advantage_self _

/-- Perfect proper-coalition privacy with a setup yields a zero-error `Game.IndistinguishableWithin`
guarantee uniformly over any adversary resource predicate `Within`. -/
theorem corrSemiHonest_indistinguishableWithin_of_perfect {Resource : Type*}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (hPriv : ∀ n, PerfectSemiHonestPrivateProperWithSetup (proto n) noOracleWorld (setup n)
      (f n) (S n))
    (x : ∀ n (i : Fin 2), X n i)
    (Within : ℕ → Resource → (∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame proto setup I x)
      (corrSemiHonestIdealGame f S I x)
      Within (fun _ _ => 0) :=
  fun n _ D _ => (advantage_corrSemiHonest_eq_zero_of_perfect
    proto setup f S I x D n (hI n) (hPriv n)).le

end SemiHonestGames

/-! ### Impossibility of zero-error concrete OT when `mutualInfo < k` -/

section MutualInfoThreshold

/-- Point-equality distinguisher returning `decide (v = v₀)` (using classical equality). -/
@[expose] noncomputable def eqViewDistinguisher {α : Type} (v₀ : α) : α → ProbComp Bool :=
  open Classical in fun v => pure (decide (v = v₀))

private theorem eq_empty_of_eq_singleton_zero
    {X In Coins Out : Fin 2 → Type} {sc : Schedule 2 noOracleSpec}
    (proto : Protocol 2 noOracleSpec sc In Coins Out)
    (setup : ((i : Fin 2) → X i) → PMF ((i : Fin 2) → In i))
    (f : Functionality 2 X Out)
    (S : (I : Finset (Fin 2)) → SetupSimulator sc X In Coins Out I)
    (x : (i : Fin 2) → X i)
    (heq0 : ProbComp.eval (idealJoint f {0} (S {0}) x) =
      (setup x).bind (proto.realJoint noOracleWorld {0})) :
    ProbComp.eval (idealJoint f ∅ (S ∅) x) = (setup x).bind (proto.realJoint noOracleWorld ∅) := by
  let emptyV : (i : (∅ : Finset (Fin 2))) → PartyView In Coins sc i.val := fun ⟨_, hi⟩ => nomatch hi
  have hsub (v : (i : (∅ : Finset (Fin 2))) → PartyView In Coins sc i.val) : v = emptyV :=
    funext fun ⟨_, hi⟩ => nomatch hi
  have h := congrArg (PMF.map (Prod.map (fun _ => emptyV) id)) heq0
  simp only [eval_idealJoint, Protocol.realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.map_apply, id_eq] at h
  simp only [eval_idealJoint]
  refine (congrArg _ (funext fun y => ?_)).trans (h.trans (congrArg _ (funext fun _ =>
    congrArg (PMF.map · _) (funext fun _ => Prod.ext (hsub _).symm rfl))))
  rw [show (fun v => (v, y)) = Function.const _ (emptyV, y) from
      funext fun v => Prod.ext (hsub v) rfl, PMF.map_const]
  exact (PMF.map_const _ (emptyV, y)).symm

private theorem eq_of_singletonGames_zero_eqView {X In Coins Out : Fin 2 → Type}
    {sc : Schedule 2 noOracleSpec} {Resource : Type*}
    (proto : Protocol 2 noOracleSpec sc In Coins Out)
    (setup : ((i : Fin 2) → X i) → PMF ((i : Fin 2) → In i))
    (f : Functionality 2 X Out)
    (S : (I : Finset (Fin 2)) → SetupSimulator sc X In Coins Out I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView In Coins sc i.val) × ((i : Fin 2) → Out i)) →
        ProbComp Bool) → Prop)
    (hWithin : ∀ I, I = {0} ∨ I = {1} → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀)
    (I : Finset (Fin 2)) (hI : I ≠ Finset.univ) (x : (i : Fin 2) → X i)
    (hAll : ∀ I, I = {0} ∨ I = {1} → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ => setup) (fun _ => I) (fun _ => x))
      (corrSemiHonestIdealGame (fun _ => f) (fun _ => S) (fun _ => I) (fun _ => x))
      (Within I) (fun _ _ => 0)) :
    ProbComp.eval (idealJoint f I (S I) x) = (setup x).bind (proto.realJoint noOracleWorld I) := by
  have hsing (J : Finset (Fin 2)) (hJ : J = {0} ∨ J = {1}) :
      ProbComp.eval (idealJoint f J (S J) x) =
        (setup x).bind (proto.realJoint noOracleWorld J) := by
    classical
    ext v₀
    obtain ⟨r, hr⟩ := hWithin J hJ v₀
    have h0 := congrArg (· true) (Game.advantage_eq_zero_iff.mp
      (nonpos_iff_eq_zero.mp (hAll J hJ 0 r _ hr)))
    simp only [corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind,
      eqViewDistinguisher, ProbComp.eval_pure,
      @bind_pure_decide_eq_apply_true' _ (Classical.decEq _)] at h0
    exact h0.symm
  have hI_cases : I = ∅ ∨ I = {0} ∨ I = {1} := by
    revert I hI
    decide
  rcases hI_cases with rfl | rfl | rfl
  · exact eq_empty_of_eq_singleton_zero proto setup f S x (hsing {0} (Or.inl rfl))
  · exact hsing {0} (Or.inl rfl)
  · exact hsing {1} (Or.inr rfl)

/-- Concrete zero-error game impossibility for `k`-ROT over correlated source `source` when
`mutualInfo source < k`: under any resource class `Within` admitting the classical point-equality
view distinguisher `eqViewDistinguisher` on `{0}` and `{1}`, real and ideal `k`-ROT games cannot
both be zero-error indistinguishable for both singleton coalitions. -/
theorem not_corrROT_zeroIndistinguishable_of_mutualInfo_lt
    {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins
      (fun _ => Fin k → Bool × Bool))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases A (fun _ => B)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView (Fin.cases A (fun _ => B)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I = {0} ∨ I = {1} → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀)
    (hlt : mutualInfo source < k) :
    ¬ ∀ I, I = {0} ∨ I = {1} → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource source) (fun _ => I)
        (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) := fun hAll =>
  not_le_of_gt hlt (rot_le_mutualInfo proto source S fun I hI x =>
    Subsingleton.elim x (fun _ => ()) ▸ eq_of_singletonGames_zero_eqView proto
      (fun _ => dealSource source) (rotFunctionality k) S Within hWithin I hI (fun _ => ()) hAll)

/-- Concrete zero-error game impossibility for chosen-input `k`-OT (`batchOTFunctionality k Bool`)
over correlated source `source` when `mutualInfo source < k` (for resource predicates admitting the
classical point-equality distinguisher `eqViewDistinguisher` on `{0}` and `{1}`). -/
theorem not_corrChosenOT_zeroIndistinguishable_of_mutualInfo_lt
    {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i)
      Coins ((batchOTSpec k Bool).Answer ()))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc ((batchOTSpec k Bool).Query ())
        (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i)
        Coins ((batchOTSpec k Bool).Answer ()) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView
        (fun j => (batchOTSpec k Bool).Query () j × Fin.cases A (fun _ => B) j) Coins sc i.val) ×
        ((i : Fin 2) → (batchOTSpec k Bool).Answer () i)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I = {0} ∨ I = {1} → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀)
    (hlt : mutualInfo source < k) :
    ¬ ∀ (I : Finset (Fin 2)), I = {0} ∨ I = {1} →
      ∀ (x : (i : Fin 2) → (batchOTSpec k Bool).Query () i),
        Game.IndistinguishableWithin
          (corrSemiHonestRealGame (fun _ => proto) (fun _ => dealSourceWithInput source)
            (fun _ => I) (fun _ => x))
          (corrSemiHonestIdealGame (fun _ => batchOTFunctionality k Bool) (fun _ => S)
            (fun _ => I) (fun _ => x))
          (Within I) (fun _ _ => 0) := by
  intro hAll
  refine (not_le_of_gt hlt) (chosenOT_le_mutualInfo proto source S fun I hI x => ?_)
  exact eq_of_singletonGames_zero_eqView proto (dealSourceWithInput source)
    (batchOTFunctionality k Bool) S Within hWithin I hI x fun J hJ => hAll J hJ x

/-- Specialization to `deal211`: no protocol can realize `k ≥ 2` random OTs with zero concrete
`Game.IndistinguishableWithin` error over `deal211` (under any `Within` admitting the classical
point-equality distinguisher `eqViewDistinguisher` on `{0}` and `{1}`). -/
theorem not_corrROT_zeroIndistinguishable_of_deal211_two_le
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ} (hk : 2 ≤ k)
    (proto : Protocol 2 noOracleSpec sc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins
      (fun _ => Fin k → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I = {0} ∨ I = {1} → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀) :
    ¬ ∀ I, I = {0} ∨ I = {1} → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource deal211) (fun _ => I)
        (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_mutualInfo_lt proto deal211 S Within hWithin (by
    rw [mutualInfo_deal211]
    exact_mod_cast hk)

/-- Specialization to `deal211Batch m`: no protocol can realize `k > m` random OTs with zero
concrete `Game.IndistinguishableWithin` error over `m` copies of `deal211` (under any `Within`
admitting the classical point-equality distinguisher `eqViewDistinguisher` on `{0}` and `{1}`). -/
theorem not_corrROT_zeroIndistinguishable_of_deal211Batch_lt
    {m k : ℕ} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    (hmk : m < k)
    (proto : Protocol 2 noOracleSpec sc
      (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins
      (fun _ => Fin k → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit)
        (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) →
        PartyView (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I = {0} ∨ I = {1} → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀) :
    ¬ ∀ I, I = {0} ∨ I = {1} → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource (deal211Batch m))
        (fun _ => I) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_mutualInfo_lt proto (deal211Batch m) S Within hWithin (by
    rw [mutualInfo_deal211Batch]
    exact_mod_cast hmk)

end MutualInfoThreshold

/-! ### Explicit `k = 1` tightness protocol over `deal211` via `Tetrahedral` -/

section Deal211ROTTightness

/-- 1-round plain-channel schedule for `deal211ROTProto` using `Tetrahedral` announcements. -/
abbrev deal211ROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 3)]

/-- Private coins for `deal211ROTProto`: both parties are deterministic given the dealt cards. -/
abbrev Deal211ROTCoins (_ : Fin 2) : Type :=
  Unit

/-- Explicit 1-round 0-coin protocol realizing `rotFunctionality 1` over `dealSource deal211` via
`Tetrahedral.aliceTable` and `Tetrahedral.bobTable`. -/
@[expose] def deal211ROTProto :
    Protocol 2 noOracleSpec deal211ROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) where
  sampleCoins _ := pure ()
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, _⟩ => (Tetrahedral.aliceTable a.1 a.2).1)
      (.done fun i => match i with
        | ⟨0, _⟩ => fun ⟨⟨a, _⟩, _⟩ _ => (Tetrahedral.aliceTable a.1 a.2).2
        | ⟨1, _⟩ => fun ⟨⟨b, _⟩, r0⟩ _ => Tetrahedral.bobTable (r0 rfl) b)

private theorem deal211_eq_map_shuffle :
    deal211 = (PMF.uniformOfFintype (Fin 24)).map
      fun k => ((Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1), Tetrahedral.shuffle k 2) := by
  let perm (k : Fin 24) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (Tetrahedral.shuffle k)
      (Finite.injective_iff_bijective.mp (Tetrahedral.shuffle_injective k))
  have hbij : Function.Bijective perm :=
    (Fintype.bijective_iff_injective_and_card perm).mpr
      ⟨fun _ _ h => Tetrahedral.shuffle_index_injective (congrArg DFunLike.coe h),
        by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [deal211]
  symm
  relabel_uniform (Equiv.ofBijective perm hbij)

private def defaultAliceRecv : deal211ROTSc.Received 0 :=
  (fun h => absurd h (by decide), ())

private theorem eq_defaultAliceRecv (r : deal211ROTSc.Received 0) : r = defaultAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl

/-- Unified setup simulator for `deal211ROTProto`: samples uniformly from the matching `Fin 24`
`Tetrahedral` shuffle fiber for `{0}` and `{1}`, and returns an empty tuple for `∅`. -/
@[expose] noncomputable def deal211ROTSim :
    (I : Finset (Fin 2)) →
      SetupSimulator deal211ROTSc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) I :=
  fun I _ yI =>
    if h0 : I = {0} then do
      let s := (h0 ▸ yI) ⟨0, Finset.mem_singleton_self 0⟩ 0
      let hex := (by decide :
        ∀ s : Bool × Bool, ∃ k : Fin 24, Tetrahedral.senderOutput k = s) s
      let k ← @ProbComp.uniform {k : Fin 24 // Tetrahedral.senderOutput k = s} inferInstance
        ⟨⟨_, hex.choose_spec⟩⟩
      return h0.symm ▸ singletonView
        ⟨(Tetrahedral.shuffle k.val 0, Tetrahedral.shuffle k.val 1), (),
          (fun h => False.elim (Nat.zero_ne_one (congrArg Fin.val h)), ())⟩
    else if h1 : I = {1} then do
      let r := (h1 ▸ yI) ⟨1, Finset.mem_singleton_self 1⟩ 0
      let hex := (by decide :
        ∀ r : Bool × Bool, ∃ k : Fin 24, Tetrahedral.receiverOutput k = r) r
      let k ← @ProbComp.uniform {k : Fin 24 // Tetrahedral.receiverOutput k = r} inferInstance
        ⟨⟨_, hex.choose_spec⟩⟩
      return h1.symm ▸ singletonView
        ⟨Tetrahedral.shuffle k.val 2, (), (fun _ => Tetrahedral.message k.val, ())⟩
    else
      pure fun ⟨⟨i, hi⟩, _⟩ => match i, hi with
        | 0, _ => ⟨(0, 0), (),
            (fun h => False.elim (Nat.zero_ne_one (congrArg Fin.val h)), ())⟩
        | 1, _ => ⟨(0 : Fin 4), (), (fun _ => 0, ())⟩
        | _ + 2, hi => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hi)

private def shuffleViews (k : Fin 24) :
    (i : Fin 2) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i
  | ⟨0, _⟩ => ⟨(Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1), (), defaultAliceRecv⟩
  | ⟨1, _⟩ => ⟨Tetrahedral.shuffle k 2, (), (fun _ => Tetrahedral.message k, ())⟩

private def shuffleOut (k : Fin 24) : (i : Fin 2) → Fin 1 → Bool × Bool :=
  pairVec (fun _ => Tetrahedral.senderOutput k) (fun _ => Tetrahedral.receiverOutput k)

private theorem card_senderOutput_eq :
    ∀ s : Bool × Bool,
      (Finset.univ.filter fun k : Fin 24 => Tetrahedral.senderOutput k = s).card = 6 := by
  decide

private theorem card_receiverOutput_eq :
    ∀ r : Bool × Bool,
      (Finset.univ.filter fun k : Fin 24 => Tetrahedral.receiverOutput k = r).card = 6 := by
  decide

private theorem realCorrelated_deal211_eq {sc : Schedule 2 noOracleSpec} {Coins Out : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins Out) :
    realCorrelated proto deal211 = (PMF.uniformOfFintype (Fin 24)).bind fun k =>
      proto.evalWith noOracleWorld
        (Fin.cases (motive := Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
          (cast (rfl : (Fin 4 × Fin 4) = Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) 0)
            (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1))
          fun j => cast (rfl : Fin 4 = Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) j.succ)
            (Tetrahedral.shuffle k 2)) := by
  dsimp only [realCorrelated]
  rw [deal211_eq_map_shuffle, PMF.bind_map]
  congr 1 with k : 1

private theorem realCorrelated_deal211ROTProto :
    realCorrelated deal211ROTProto deal211 =
      (PMF.uniformOfFintype (Fin 24)).map fun k => (shuffleViews k, shuffleOut k) := by
  rw [realCorrelated_deal211_eq, ← PMF.bind_pure_comp]
  congr 1 with k : 1
  simp only [Protocol.evalWith_eq, deal211ROTProto, ProbComp.eval_pi_pure, PMF.pure_bind,
    Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, Function.comp_def]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> rfl

open Classical in
private theorem idealJoint_deal211ROTSim_singleton {View : Type} [DecidableEq View]
    (i₀ : Fin 2) (key : (Bool × Bool) → Fin 24 → Prop)
    [∀ b, DecidablePred (key b)]
    (hcard : ∀ b, (Finset.univ.filter fun k : Fin 24 => key b k).card = 6)
    (hsim : ∀ y : (i : Fin 2) → Fin 1 → Bool × Bool,
      have : Nonempty {k : Fin 24 // key (y i₀ 0) k} :=
        let ⟨k, hk⟩ := Finset.card_pos.mp ((hcard (y i₀ 0)).symm ▸ (by decide : 0 < 6))
        ⟨⟨k, (Finset.mem_filter.mp hk).2⟩⟩
      ProbComp.eval (deal211ROTSim {i₀} (fun _ => ()) (({i₀} : Finset (Fin 2)).restrict y)) =
        (PMF.uniformOfFintype {k : Fin 24 // key (y i₀ 0) k}).map fun k =>
          ({i₀} : Finset (Fin 2)).restrict (shuffleViews k.val))
    (view : Fin 24 → View)
    (hview : ∀ k k₀ : Fin 24,
      ({i₀} : Finset (Fin 2)).restrict (shuffleViews k) =
        ({i₀} : Finset (Fin 2)).restrict (shuffleViews k₀) ↔ view k = view k₀)
    (hpriv : ∀ (k₀ : Fin 24) (s : Bool × Bool) (c : Bool),
      2 * (Finset.univ.filter fun k : Fin 24 =>
          view k = view k₀ ∧ Tetrahedral.senderOutput k = s ∧
            Tetrahedral.receiverOutput k = (c, otSelect s c)).card =
        (Finset.univ.filter fun k : Fin 24 =>
          key (if i₀ = 0 then s else (c, otSelect s c)) k ∧ view k = view k₀).card) :
    ProbComp.eval (idealJoint (rotFunctionality 1) {i₀} (deal211ROTSim {i₀}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({i₀} : Finset (Fin 2)).restrict id) := by
  have (b : Bool × Bool) : Nonempty {k : Fin 24 // key b k} :=
    let ⟨k, hk⟩ := Finset.card_pos.mp ((hcard b).symm ▸ (by decide : 0 < 6))
    ⟨⟨k, (Finset.mem_filter.mp hk).2⟩⟩
  rw [eval_idealJoint, eval_rotFunctionality, realCorrelated_deal211ROTProto, PMF.map_comp]
  simp_rw [hsim]
  ext ⟨v, out⟩
  have hideal : idealROT 1 out =
      if out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) then (8 : ℝ≥0∞)⁻¹ else 0 := by
    rw [idealROT_eq_map 1]
    split_ifs with hy
    · rw [PMF.map_apply_eq_of_unique _ (a₀ := (out 0, fun _ => (out 1 0).1))]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        norm_num
      · exact funext fun i => funext fun j =>
          match j, Fin.eq_zero j with | _, rfl => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => hy.symm
      · exact fun ⟨sb, ch⟩ _ heq => Prod.ext (congrFun heq 0) (funext fun j =>
          match j, Fin.eq_zero j with
          | _, rfl => congrArg Prod.fst (congrFun (congrFun heq 1) 0))
    · exact PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ heq => hy (heq ▸ rfl)
  rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_fin, Nat.cast_ofNat, div_eq_mul_inv, mul_comm,
    PMF.bind_map_apply_eq_of_unique (idealROT 1) rfl fun _ _ _ _ h =>
      ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩,
    PMF.uniformOfFintype_map_apply,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (key (out i₀ 0))
      (fun k => ({i₀} : Finset (Fin 2)).restrict (shuffleViews k) = v)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, hcard _,
    Nat.cast_ofNat, div_eq_mul_inv, mul_comm _ (6 : ℝ≥0∞)⁻¹, hideal]
  split_ifs with hout
  · simp only [Prod.mk.injEq, Function.comp_def, Prod.map_apply, id_eq]
    have hEq : 2 * (Finset.univ.filter fun k : Fin 24 =>
          ({i₀} : Finset (Fin 2)).restrict (shuffleViews k) = v ∧ shuffleOut k = out).card =
        (Finset.univ.filter fun k : Fin 24 =>
          key (out i₀ 0) k ∧ ({i₀} : Finset (Fin 2)).restrict (shuffleViews k) = v).card := by
      by_cases hex : ∃ k₀ : Fin 24, ({i₀} : Finset (Fin 2)).restrict (shuffleViews k₀) = v
      · obtain ⟨k₀, rfl⟩ := hex
        simp only [hview _ k₀, show ∀ k, shuffleOut k = out ↔
            Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 from
          fun k => ⟨fun h => ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 1) 0⟩,
            fun ⟨hs, hr⟩ => funext fun i => funext fun j =>
              match j, Fin.eq_zero j with | _, rfl => match i with | ⟨0, _⟩ => hs | ⟨1, _⟩ => hr⟩]
        rcases (show i₀ = 0 ∨ i₀ = 1 from by fin_cases i₀ <;> simp) with rfl | rfl <;>
          rw [hout] <;> exact hpriv k₀ (out 0 0) (out 1 0).1
      · simp [Finset.filter_eq_empty_iff.mpr fun k _ (h : _ ∧ _) => hex ⟨k, h.1⟩,
          Finset.filter_eq_empty_iff.mpr fun k _ (h : _ ∧ _) => hex ⟨k, h.2⟩]
    rw [← hEq, Nat.cast_mul, Nat.cast_ofNat]
    ennreal_to_real
    ring
  · rw [zero_mul, Finset.filter_eq_empty_iff.mpr fun k _ hk => hout (by
      have hso := (Prod.mk.inj hk).2
      rw [← congrFun (congrFun hso 1) 0, ← congrFun (congrFun hso 0) 0]
      exact Prod.ext rfl (Tetrahedral.correctness k)), Finset.card_empty, Nat.cast_zero, mul_zero]

open Classical in
private theorem idealJoint_deal211ROTSim_zero :
    ProbComp.eval (idealJoint (rotFunctionality 1) {0} (deal211ROTSim {0}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({0} : Finset (Fin 2)).restrict id) :=
  idealJoint_deal211ROTSim_singleton 0 (fun s k => Tetrahedral.senderOutput k = s)
    card_senderOutput_eq (fun y => by
      dsimp only [deal211ROTSim]
      simp only [↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      simp_rw [restrict_singleton]
      rfl)
    (fun k => (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1))
    (fun k k₀ => ⟨fun hv => congrArg (fun f => (f ⟨0, Finset.mem_singleton_self 0⟩).input) hv,
      fun h => funext fun ⟨i, hi⟩ => match i, Finset.mem_singleton.mp hi with
        | _, rfl => PartyView.ext h rfl rfl⟩)
    (by decide)

open Classical in
private theorem idealJoint_deal211ROTSim_one :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} (deal211ROTSim {1}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({1} : Finset (Fin 2)).restrict id) :=
  idealJoint_deal211ROTSim_singleton 1 (fun r k => Tetrahedral.receiverOutput k = r)
    card_receiverOutput_eq (fun y => by
      have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      dsimp only [deal211ROTSim]
      simp only [h10, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      simp_rw [restrict_singleton]
      rfl)
    (fun k => (Tetrahedral.shuffle k 2, Tetrahedral.message k))
    (fun k k₀ => ⟨fun hv => Prod.ext
        (congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).input) hv)
        (congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl) hv),
      fun h => funext fun ⟨i, hi⟩ => match i, Finset.mem_singleton.mp hi with
        | _, rfl => PartyView.ext (Prod.mk.inj h).1 rfl
            (Prod.ext (Round.received_message_ext fun _ => (Prod.mk.inj h).2) rfl)⟩)
    (by decide)

/-- `deal211ROTProto` realizes `rotFunctionality 1` with `PerfectSemiHonestPrivateProperWithSetup`
over `dealSource deal211`. -/
theorem perfectSemiHonestPrivate_deal211ROTProto :
    PerfectSemiHonestPrivateProperWithSetup deal211ROTProto noOracleWorld
      (fun _ => dealSource deal211) (rotFunctionality 1) deal211ROTSim := by
  intro I hI x
  obtain rfl : x = fun _ => () := Subsingleton.elim _ _
  have hI_cases : I = ∅ ∨ I = {0} ∨ I = {1} := by
    revert I hI
    decide
  have h0 := idealJoint_deal211ROTSim_zero.trans (dealSource_bind_realJoint _ _ {0}).symm
  rcases hI_cases with rfl | rfl | rfl
  · exact eq_empty_of_eq_singleton_zero _ (fun _ => dealSource deal211) _ _ (fun _ => ()) h0
  · exact h0
  · exact idealJoint_deal211ROTSim_one.trans (dealSource_bind_realJoint _ _ {1}).symm

/-- Concrete `k = 1` tightness on `deal211`: `deal211ROTProto` achieves zero concrete
`Game.IndistinguishableWithin` distinguishing advantage over `dealSource deal211` for any resource
predicate `Within`. -/
theorem deal211ROTProto_indistinguishableWithin {Resource : Type*}
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (Within : ℕ → Resource → (∀ n, (((i : I n) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins deal211ROTSc i.val) ×
      ((i : Fin 2) → Fin 1 → Bool × Bool)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211)
        I (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 1) (fun _ => deal211ROTSim)
        I (fun _ _ => ()))
      Within (fun _ _ => 0) :=
  corrSemiHonest_indistinguishableWithin_of_perfect
    (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211) (fun _ => rotFunctionality 1)
    (fun _ => deal211ROTSim) I hI (fun _ => perfectSemiHonestPrivate_deal211ROTProto)
    (fun _ _ => ()) Within

end Deal211ROTTightness

/-! ### Explicit `k = 2` concrete distinguishing attack on `deal211` -/

section Deal211LeakTwoROT

/-- 2-round schedule for the leaky `2`-ROT attempt over `deal211`: round 1 runs `Tetrahedral`
tables on slot 0 and round 2 sends Alice's slot-1 bit-pair directly to Bob. -/
abbrev deal211LeakTwoROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 3), .message 0 1 (Bool × Bool)]

/-- Private coins for `deal211LeakTwoROTProto`: Alice flips slot-1 pair `Bool × Bool` and Bob
flips slot-1 choice bit `Bool`. -/
abbrev Deal211LeakTwoROTCoins (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => Bool × Bool
  | ⟨1, _⟩ => Bool

/-- Explicit `2`-ROT protocol over `deal211` realizing exact `idealROT 2` output distribution
(slot 0 via `Tetrahedral`, slot 1 via fresh coins) while leaking Alice's slot-1 bit-pair. -/
@[expose] noncomputable def deal211LeakTwoROTProto :
    Protocol 2 noOracleSpec deal211LeakTwoROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins (fun _ => Fin 2 → Bool × Bool) where
  sampleCoins := pairVec (ProbComp.uniform (Bool × Bool)) (ProbComp.uniform Bool)
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, _⟩ => (Tetrahedral.aliceTable a.1 a.2).1)
      (.message (sender := 0) (receiver := 1) (fun ⟨⟨_, c1⟩, _⟩ => c1)
        (.done fun i => match i with
          | ⟨0, _⟩ => fun ⟨⟨⟨a, c1⟩, _⟩, _⟩ j => match j with
            | ⟨0, _⟩ => (Tetrahedral.aliceTable a.1 a.2).2
            | ⟨1, _⟩ => c1
          | ⟨1, _⟩ => fun ⟨⟨⟨b, ch1⟩, r0⟩, r1⟩ j => match j with
            | ⟨0, _⟩ => Tetrahedral.bobTable (r0 rfl) b
            | ⟨1, _⟩ => (ch1, otSelect (r1 rfl) ch1)))

private def defaultLeakAliceRecv : deal211LeakTwoROTSc.Received 0 :=
  (fun h => absurd h (by decide), (fun h => absurd h (by decide), ()))

private theorem eq_defaultLeakAliceRecv (r : deal211LeakTwoROTSc.Received 0) :
    r = defaultLeakAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide))
    (Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl)

private def mkLeakAliceView (a : Fin 4 × Fin 4) (c1 : Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 0 :=
  ⟨a, c1, defaultLeakAliceRecv⟩

private def mkLeakBobView (b : Fin 4) (ch1 : Bool) (m0 : Fin 3) (c1 : Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 1 :=
  ⟨b, ch1, (fun _ => m0, (fun _ => c1, ()))⟩

private def leakTwoROTOut (k : Fin 24) (c1 : Bool × Bool) (ch1 : Bool) :
    (i : Fin 2) → Fin 2 → Bool × Bool :=
  pairVec
    (fun j => match j with
      | ⟨0, _⟩ => Tetrahedral.senderOutput k
      | ⟨1, _⟩ => c1)
    (fun j => match j with
      | ⟨0, _⟩ => Tetrahedral.receiverOutput k
      | ⟨1, _⟩ => (ch1, otSelect c1 ch1))

private theorem realCorrelated_deal211LeakTwoROTProto_eq :
    realCorrelated deal211LeakTwoROTProto deal211 =
      (PMF.uniformOfFintype (Fin 24)).bind fun k =>
        (PMF.uniformOfFintype ((Bool × Bool) × Bool)).map fun p =>
          (pairVec
              (mkLeakAliceView (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1) p.1)
              (mkLeakBobView (Tetrahedral.shuffle k 2) p.2 (Tetrahedral.message k) p.1),
            leakTwoROTOut k p.1 p.2) := by
  rw [realCorrelated_deal211_eq]
  congr 1 with k : 1
  rw [Protocol.evalWith_eq, ← uniformOfFintype_prod (α := Bool × Bool) (β := Bool)]
  simp only [deal211LeakTwoROTProto, pairVec, OracleComp.pi_succ, OracleComp.pi_zero,
    Fin.succ_zero_eq_one, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done, PMF.bind_bind,
    PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
  congr 1 with c1 : 1
  rw [← PMF.bind_pure_comp]
  congr 1 with ch1 : 1
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultLeakAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> fin_cases j <;> rfl

/-- `deal211LeakTwoROTProto` realizes the exact `idealROT 2` output distribution over `deal211`. -/
theorem deal211LeakTwoROTProto_correct :
    (realCorrelated deal211LeakTwoROTProto deal211).map Prod.snd = idealROT 2 := by
  let eSlot : ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool) ≃
      (Fin 2 → Bool × Bool) × (Fin 2 → Bool) :=
    { toFun := fun ((s0, c0), (s1, c1)) => (![s0, s1], ![c0, c1])
      invFun := fun (s, c) => ((s 0, c 0), (s 1, c 1))
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by fin_cases j <;> rfl)
        (funext fun j => by fin_cases j <;> rfl) }
  have hSlot0 : (PMF.uniformOfFintype (Fin 24)).map
      (fun k => (Tetrahedral.senderOutput k, (Tetrahedral.receiverOutput k).1)) =
      PMF.uniformOfFintype ((Bool × Bool) × Bool) := by
    ext ⟨s, c⟩
    rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
      PMF.uniformOfFintype_apply,
      show (Finset.univ.filter fun k : Fin 24 =>
        (Tetrahedral.senderOutput k, (Tetrahedral.receiverOutput k).1) = (s, c)).card = 3 by
        simpa only [Prod.mk.injEq] using Tetrahedral.uniform_output s c]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    ennreal_to_real
    norm_num
  let mkOut (p : ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) :
      (i : Fin 2) → Fin 2 → Bool × Bool :=
    Fin.cases (eSlot p).1 (fun _ j => ((eSlot p).2 j, otSelect ((eSlot p).1 j) ((eSlot p).2 j)))
  rw [realCorrelated_deal211LeakTwoROTProto_eq, PMF.map_bind, idealROT_eq_map 2]
  simp only [PMF.map_comp, Function.comp_def,
    show ∀ k (p : (Bool × Bool) × Bool), leakTwoROTOut k p.1 p.2 =
        mkOut ((Tetrahedral.senderOutput k, (Tetrahedral.receiverOutput k).1), p) from
      fun k p => funext fun i => funext fun j => by
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact Prod.ext rfl (Tetrahedral.correctness k)]
  rw [show (fun a => (PMF.uniformOfFintype ((Bool × Bool) × Bool)).map
        fun x => mkOut ((Tetrahedral.senderOutput a, (Tetrahedral.receiverOutput a).1), x)) =
      (fun p0 => (PMF.uniformOfFintype ((Bool × Bool) × Bool)).map fun x => mkOut (p0, x)) ∘
        (fun k => (Tetrahedral.senderOutput k, (Tetrahedral.receiverOutput k).1)) from rfl,
    ← PMF.bind_map, hSlot0]
  symm
  relabel_uniform eSlot

/-- Explicit distinguisher against corrupt Bob (`{1}`) testing whether his leaked slot-1 bit-pair
agrees with Alice's unselected slot-1 bit `otSelect (out 0 1) (!(out 1 1).1)`. -/
@[expose] def leakTwoROTDistinguisher :
    (((i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins deal211LeakTwoROTSc i.val) ×
      ((i : Fin 2) → Fin 2 → Bool × Bool)) → ProbComp Bool :=
  fun (v₁, out) =>
    let (_, r1, _) := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received
    pure (decide (otSelect (r1 rfl) (!(out 1 1).1) = otSelect (out 0 1) (!(out 1 1).1)))

private theorem eval_corrSemiHonestRealGame_deal211LeakTwoROT :
    corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 = PMF.pure true := by
  rw [corrSemiHonestRealGame, dealSource_bind_realJoint, realCorrelated_deal211LeakTwoROTProto_eq]
  simp only [pmf_norm, leakTwoROTDistinguisher, leakTwoROTOut, pairVec, mkLeakBobView,
    Finset.restrict, Prod.map_apply, id_eq, decide_true, ProbComp.eval_pure, PMF.bind_const]

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 =
      PMF.uniformOfFintype Bool := by
  rw [corrSemiHonestIdealGame, ProbComp.eval_bind, eval_idealJoint, eval_rotFunctionality,
    idealROT_eq_reparam 2]
  simp only [pmf_norm]
  refine (congrArg _ (funext fun rb => ?_)).trans (PMF.bind_const _ _)
  have hres (ub : Fin 2 → Bool) : ({1} : Finset (Fin 2)).restrict
      (Fin.cases (motive := fun _ => Fin 2 → Bool × Bool)
        (fun j => if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j)) (fun _ => rb)) =
      fun _ => rb :=
    funext fun ⟨i, hi⟩ => match i, Finset.mem_singleton.mp hi with | _, rfl => rfl
  simp_rw [hres]
  rw [PMF.bind_comm]
  refine (congrArg _ (funext fun v₁ => ?_)).trans (PMF.bind_const _ _)
  let b₀ := otSelect ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl) (!(rb 1).1)
  change (PMF.uniformOfFintype (Fin 2 → Bool)).bind (fun ub => PMF.pure (decide (b₀ =
    otSelect (if (rb 1).1 then (ub 1, (rb 1).2) else ((rb 1).2, ub 1)) (!(rb 1).1)))) = _
  rw [show (fun ub : Fin 2 → Bool => PMF.pure (decide (b₀ =
        otSelect (if (rb 1).1 then (ub 1, (rb 1).2) else ((rb 1).2, ub 1)) (!(rb 1).1)))) =
      PMF.pure ∘ (fun b => decide (b₀ = b)) ∘ (· 1) from
    funext fun ub => by cases (rb 1).1 <;> rfl,
    PMF.bind_pure_comp, ← PMF.map_comp, uniformOfFintype_pi_map_eval (1 : Fin 2)]
  ext b
  cases b₀ <;> cases b <;> simp [PMF.map_apply, PMF.uniformOfFintype_apply]

/-- Against every setup simulator `S`, `leakTwoROTDistinguisher` distinguishes
`deal211LeakTwoROTProto` from ideal `2`-ROT with exact advantage `1 / 2`. -/
theorem advantage_deal211LeakTwoROT_eq_half
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    Game.advantage
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0)
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0) = 1 / 2 := by
  rw [← NNReal.coe_inj, eval_corrSemiHonestRealGame_deal211LeakTwoROT,
    eval_corrSemiHonestIdealGame_deal211LeakTwoROT S, Game.coe_advantage_pure_true_left,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  ennreal_to_real
  norm_num

/-- Concrete `Game.IndistinguishableWithin` refutation for `deal211LeakTwoROTProto`: under any
resource predicate `Within` admitting `leakTwoROTDistinguisher` at `(0, r)`, no simulator `S` can
achieve `Game.IndistinguishableWithin` advantage strictly below `1 / 2`. -/
theorem not_deal211LeakTwoROT_indistinguishableWithin_lt {Resource : Type*}
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I)
    (Within : ℕ → Resource → (ℕ → (((i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins deal211LeakTwoROTSc i.val) ×
      ((i : Fin 2) → Fin 2 → Bool × Bool)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (r : Resource)
    (hD : Within 0 r fun _ => leakTwoROTDistinguisher) (hlt : ε 0 r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()))
      Within ε := by
  intro h
  exact (not_le_of_gt hlt)
    ((advantage_deal211LeakTwoROT_eq_half S).symm.trans_le (h 0 r _ hD))

end Deal211LeakTwoROT

end Cslib.Crypto.Protocols.OT
