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
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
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
  have heq : corrSemiHonestRealGame proto setup I x D n =
      corrSemiHonestIdealGame f S I x D n := by
    simp only [corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind]
    rw [← hPriv (I n) hI (x n)]
  rw [heq]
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
      Within (fun _ _ => 0) := by
  intro n _ D _
  exact le_of_eq (advantage_corrSemiHonest_eq_zero_of_perfect
    proto setup f S I x D n (hI n) (hPriv n))

end SemiHonestGames

/-! ### Impossibility of zero-error concrete OT when `mutualInfo < k` -/

section MutualInfoThreshold

/-- Point-equality distinguisher returning `decide (v = v₀)` (using classical equality). -/
@[expose] noncomputable def eqViewDistinguisher {α : Type} (v₀ : α) : α → ProbComp Bool :=
  open Classical in fun v => pure (decide (v = v₀))

private theorem pmf_eq_of_advantage_eqViewDistinguisher_zero {α : Type}
    (p q : PMF α)
    (hzero : ∀ v₀ : α, Game.advantage
      (p.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v))
      (q.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v)) = 0) :
    p = q := by
  classical
  ext v₀
  have hev : ∀ (r : PMF α), (r.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v)) true =
      r v₀ := fun r => by
    simp only [eqViewDistinguisher, ProbComp.eval_pure]
    exact bind_pure_decide_eq_apply_true' r v₀
  simpa only [hev] using congrArg (· true) (Game.advantage_eq_zero_iff.mp (hzero v₀))

private theorem eq_of_indistinguishable_zero_eqView {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec} {Resource : Type*}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (Within : ℕ → Resource → (∀ n, (((i : I) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) → Prop)
    (hWithin : ∀ v₀, ∃ r D, D 0 = eqViewDistinguisher v₀ ∧ Within 0 r D)
    (hGame : Game.IndistinguishableWithin
      (corrSemiHonestRealGame proto setup (fun _ => I) x)
      (corrSemiHonestIdealGame f S (fun _ => I) x) Within (fun _ _ => 0)) :
    ProbComp.eval (idealJoint (f 0) I (S 0 I) (x 0)) =
      (setup 0 (x 0)).bind ((proto 0).realJoint noOracleWorld I) := by
  symm
  refine pmf_eq_of_advantage_eqViewDistinguisher_zero _ _ fun v₀ => ?_
  obtain ⟨r, D, hD0, hr⟩ := hWithin v₀
  have h0 := hGame 0 r D hr
  rw [nonpos_iff_eq_zero, corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind,
    hD0] at h0
  exact h0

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
  let drop : (((i : ({0} : Finset (Fin 2))) → PartyView In Coins sc i.val) ×
      ((i : Fin 2) → Out i)) →
      (((i : (∅ : Finset (Fin 2))) → PartyView In Coins sc i.val) × ((i : Fin 2) → Out i)) :=
    Prod.map (fun _ ⟨i, hi⟩ => False.elim (Finset.notMem_empty i hi)) id
  have hmap := congrArg (PMF.map drop) heq0
  have hid : (ProbComp.eval (idealJoint f {0} (S {0}) x)).map drop =
      ProbComp.eval (idealJoint f ∅ (S ∅) x) := by
    simp only [eval_idealJoint, PMF.map_bind, PMF.map_comp]
    congr 1 with y : 1
    have h1 : drop ∘ (fun v => (v, y)) =
        Function.const _ (fun ⟨i, hi⟩ => False.elim (Finset.notMem_empty i hi), y) := rfl
    have h2 : (fun v : (i : (∅ : Finset (Fin 2))) → PartyView In Coins sc i.val => (v, y)) =
        Function.const _ (fun ⟨i, hi⟩ => False.elim (Finset.notMem_empty i hi), y) :=
      funext fun _ => Prod.ext (funext fun ⟨i, hi⟩ => False.elim (Finset.notMem_empty i hi)) rfl
    rw [h1, h2, PMF.map_const, PMF.map_const]
  have hreal : ((setup x).bind (proto.realJoint noOracleWorld {0})).map drop =
      (setup x).bind (proto.realJoint noOracleWorld ∅) := by
    simp only [Protocol.realJoint, PMF.map_bind, PMF.map_comp]
    congr 1 with inp : 1
    refine congrArg (fun fn => PMF.map fn _) (funext fun r => ?_)
    exact Prod.ext (funext fun ⟨i, hi⟩ => False.elim (Finset.notMem_empty i hi)) rfl
  exact hid.symm.trans (hmap.trans hreal)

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
  have hsing : ∀ J, J = {0} ∨ J = {1} →
      ProbComp.eval (idealJoint f J (S J) x) =
        (setup x).bind (proto.realJoint noOracleWorld J) := by
    intro J hJ
    exact eq_of_indistinguishable_zero_eqView (fun _ => proto) (fun _ => setup) (fun _ => f)
      (fun _ => S) J (fun _ => x) (Within J)
      (fun v₀ => by
        obtain ⟨r, hr⟩ := hWithin J hJ v₀
        exact ⟨r, fun _ => eqViewDistinguisher v₀, rfl, hr⟩)
      (hAll J hJ)
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · exact absurd (Finset.eq_univ_iff_forall.mpr fun j => by fin_cases j <;> assumption) hI
  · obtain rfl : I = {0} := by
      ext j
      fin_cases j <;> simp [h0, h1]
    exact hsing {0} (Or.inl rfl)
  · obtain rfl : I = {1} := by
      ext j
      fin_cases j <;> simp [h0, h1]
    exact hsing {1} (Or.inr rfl)
  · obtain rfl : I = ∅ := by
      ext j
      fin_cases j <;> simp [h0, h1]
    exact eq_empty_of_eq_singleton_zero proto setup f S x (hsing {0} (Or.inl rfl))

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
      (Within I) (fun _ _ => 0) := by
  intro hAll
  refine (not_le_of_gt hlt) (rot_le_mutualInfo proto source S fun I hI x => ?_)
  have hx : x = fun _ => () := funext fun _ => rfl
  subst hx
  exact eq_of_singletonGames_zero_eqView proto (fun _ => dealSource source) (rotFunctionality k)
    S Within hWithin I hI (fun _ => ()) hAll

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
  have hinj : Function.Injective perm :=
    fun _ _ h => Tetrahedral.shuffle_index_injective (congrArg (fun e : Equiv.Perm (Fin 4) => ⇑e) h)
  have hsurj : Function.Surjective perm := by
    intro e
    obtain ⟨k, hk⟩ := Tetrahedral.shuffle_complete e e.injective
    exact ⟨k, Equiv.ext (congrFun hk)⟩
  rw [deal211]
  symm
  relabel_uniform (Equiv.ofBijective perm ⟨hinj, hsurj⟩)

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
  dsimp only [Function.comp_def]
  have hpi : ProbComp.eval (OracleComp.pi deal211ROTProto.sampleCoins) = PMF.pure (fun _ => ()) :=
    ProbComp.eval_pi_pure (fun _ => ())
  rw [Protocol.evalWith_eq, hpi, PMF.pure_bind]
  dsimp only [deal211ROTProto, Protocol.steps]
  rw [Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> rfl

private theorem idealROT_apply (k : ℕ) (y : (i : Fin 2) → Fin k → Bool × Bool) :
    idealROT k y =
      if ∀ j : Fin k, y 1 j = ((y 1 j).1, otSelect (y 0 j) (y 1 j).1)
      then ((8 ^ k : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [idealROT_eq_map]
  split_ifs with hy
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := (y 0, fun j => (y 1 j).1))]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      rw [← mul_pow]
      norm_num
    · funext i
      fin_cases i
      · rfl
      · funext j
        exact (hy j).symm
    · intro sc _ heq
      exact Prod.ext (congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 0) heq)
        (funext fun j => congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => (f 1 j).1) heq)
  · refine PMF.map_apply_eq_zero_of_forall_ne _ fun sc _ heq => hy fun j => ?_
    have h0 : sc.1 j = y 0 j := congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 0 j) heq
    have h1 : (sc.2 j, otSelect (sc.1 j) (sc.2 j)) = y 1 j :=
      congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 1 j) heq
    rw [← h1, h0]

private theorem fin24_fiber_nonempty {P : Fin 24 → Prop} [DecidablePred P]
    (hcard : (Finset.univ.filter P).card = 6) : Nonempty {k : Fin 24 // P k} := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter P).card)
  exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩⟩

private theorem shuffleOut_eq_iff (k : Fin 24) (out : (i : Fin 2) → Fin 1 → Bool × Bool) :
    shuffleOut k = out ↔
      Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 0 0) h,
      congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 1 0) h⟩
  · rintro ⟨hs, hr⟩
    funext i
    fin_cases i
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact hs
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact hr

private theorem receiverOutput_eq_of_sender_choice (k : Fin 24) {s r : Bool × Bool}
    (hr : r = (r.1, otSelect s r.1))
    (hs : Tetrahedral.senderOutput k = s) (hc : (Tetrahedral.receiverOutput k).1 = r.1) :
    Tetrahedral.receiverOutput k = r :=
  Prod.ext hc ((Tetrahedral.correctness k).trans (by
    rw [hs, hc]
    exact congrArg Prod.snd hr.symm))

private theorem idealROT_one_fiber_sim_eq_real {α : Type} [DecidableEq α]
    (V : Fin 24 → α) (key : ((i : Fin 2) → Fin 1 → Bool × Bool) → Fin 24 → Prop)
    [∀ y, DecidablePred (key y)] [∀ y, Nonempty {k : Fin 24 // key y k}]
    (hcard : ∀ y, (Finset.univ.filter fun k : Fin 24 => key y k).card = 6)
    (hpriv : ∀ v out, out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) →
      2 * (Finset.univ.filter fun k : Fin 24 => V k = v ∧ shuffleOut k = out).card =
        (Finset.univ.filter fun k : Fin 24 => key out k ∧ V k = v).card) :
    (idealROT 1).bind (fun y =>
      ((PMF.uniformOfFintype {k : Fin 24 // key y k}).map fun k => V k.val).map (·, y)) =
    (PMF.uniformOfFintype (Fin 24)).map fun k => (V k, shuffleOut k) := by
  classical
  ext ⟨v, out⟩
  rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_fin, Nat.cast_ofNat, div_eq_mul_inv, mul_comm,
    PMF.bind_map_apply_eq_of_unique (idealROT 1) rfl fun _ _ _ _ h =>
      ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩,
    PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, hcard out, Nat.cast_ofNat, div_eq_mul_inv, mul_comm _ (6 : ℝ≥0∞)⁻¹,
    idealROT_apply 1]
  split_ifs with hout
  · -- Supported ideal outputs: rewrite subtype filter card and match `1 / (8 * 6) * 2 = 1 / 24`.
    have hsub : (Finset.univ.filter fun k : {k : Fin 24 // key out k} => V k.val = v).card =
        (Finset.univ.filter fun k : Fin 24 => key out k ∧ V k = v).card :=
      Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k.property, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun k hk => let ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
          ⟨⟨k, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩, rfl⟩)
    have hprod : (Finset.univ.filter fun k : Fin 24 => (V k, shuffleOut k) = (v, out)) =
        Finset.univ.filter fun k : Fin 24 => V k = v ∧ shuffleOut k = out := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    rw [hsub, hprod, ← hpriv v out (hout 0), Nat.cast_mul, Nat.cast_ofNat, pow_one,
      Nat.cast_ofNat]
    ennreal_to_real
    ring
  · -- Unsupported outputs have probability 0 on both sides by `Tetrahedral.correctness`.
    rw [zero_mul]
    have hempty : (Finset.univ.filter fun k : Fin 24 => (V k, shuffleOut k) = (v, out)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      have hso := (congrArg Prod.snd hk).symm
      dsimp only at hso
      apply hout
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      rw [hso]
      exact Prod.ext rfl (Tetrahedral.correctness k)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private theorem fin24_privacy_of_view {View : Type} [DecidableEq View]
    (view : Fin 24 → View) (P Q : Fin 24 → Prop) [DecidablePred P] [DecidablePred Q]
    (hview : ∀ k₀, P k₀ → ∀ k, P k ↔ view k = view k₀)
    (hpriv : ∀ v₀, 2 * (Finset.univ.filter fun k : Fin 24 => view k = v₀ ∧ Q k).card =
      (Finset.univ.filter fun k : Fin 24 => view k = v₀).card) :
    2 * (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k).card =
      (Finset.univ.filter fun k : Fin 24 => P k).card := by
  by_cases hex : ∃ k₀ : Fin 24, P k₀
  · obtain ⟨k₀, hk0⟩ := hex
    have h1 : (Finset.univ.filter fun k : Fin 24 => P k) =
        Finset.univ.filter fun k : Fin 24 => view k = view k₀ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hview k₀ hk0 k]
    have h2 : (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k) =
        Finset.univ.filter fun k : Fin 24 => view k = view k₀ ∧ Q k := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hview k₀ hk0 k]
    rw [h1, h2]
    exact hpriv (view k₀)
  · have h1 : (Finset.univ.filter fun k : Fin 24 => P k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ h => hex ⟨k, h⟩
    have h2 : (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ⟨h, _⟩ => hex ⟨k, h⟩
    rw [h1, h2, Finset.card_empty]

open Classical in
private theorem idealJoint_deal211ROTSim_singleton
    (I : Finset (Fin 2)) (key : ((i : Fin 2) → Fin 1 → Bool × Bool) → Fin 24 → Prop)
    [∀ y, DecidablePred (key y)] [∀ y, Nonempty {k : Fin 24 // key y k}]
    (hcard : ∀ y, (Finset.univ.filter fun k : Fin 24 => key y k).card = 6)
    (hsim : (fun y : (i : Fin 2) → Fin 1 → Bool × Bool =>
        ((ProbComp.eval (deal211ROTSim I (fun _ => ()) (I.restrict y))).map (·, y))) =
      fun y : (i : Fin 2) → Fin 1 → Bool × Bool =>
        ((PMF.uniformOfFintype {k : Fin 24 // key y k}).map
          fun k => I.restrict (shuffleViews k.val)).map (·, y))
    (hpriv : ∀ (v : (i : I) → PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins deal211ROTSc i.val) (out : (i : Fin 2) → Fin 1 → Bool × Bool),
      out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) →
      2 * (Finset.univ.filter fun k : Fin 24 =>
          I.restrict (shuffleViews k) = v ∧ shuffleOut k = out).card =
        (Finset.univ.filter fun k : Fin 24 =>
          key out k ∧ I.restrict (shuffleViews k) = v).card) :
    ProbComp.eval (idealJoint (rotFunctionality 1) I (deal211ROTSim I) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map (Prod.map I.restrict id) := by
  rw [eval_idealJoint, eval_rotFunctionality, realCorrelated_deal211ROTProto, PMF.map_comp, hsim]
  exact idealROT_one_fiber_sim_eq_real (fun k => I.restrict (shuffleViews k)) key hcard hpriv

private theorem deal211ROTSim_singleton_map {i₀ : Fin 2}
    {key : Fin 24 → Prop} [DecidablePred key] [Nonempty {k : Fin 24 // key k}]
    (y : (i : Fin 2) → Fin 1 → Bool × Bool)
    (v : {k : Fin 24 // key k} →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i₀)
    (hv : ∀ k, v k = shuffleViews k.val i₀) :
    ((PMF.uniformOfFintype {k : Fin 24 // key k}).bind fun k =>
        PMF.pure (singletonView (v k))).map (·, y) =
      ((PMF.uniformOfFintype {k : Fin 24 // key k}).map
        fun k => ({i₀} : Finset (Fin 2)).restrict (shuffleViews k.val)).map (·, y) := by
  simp_rw [restrict_singleton, hv]
  rfl

open Classical in
private theorem idealJoint_deal211ROTSim_zero_filter
    (v₀ : (i : ({0} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (out : (i : Fin 2) → Fin 1 → Bool × Bool)
    (hout : out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1)) :
    (Finset.univ.filter fun k : Fin 24 =>
      ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀ ∧ shuffleOut k = out) =
    Finset.univ.filter fun k : Fin 24 =>
      (Tetrahedral.senderOutput k = out 0 0 ∧
        ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀) ∧
      (Tetrahedral.receiverOutput k).1 = (out 1 0).1 := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shuffleOut_eq_iff]
  exact ⟨fun ⟨hv, hs, hr⟩ => ⟨⟨hs, hv⟩, congrArg Prod.fst hr⟩,
    fun ⟨⟨hs, hv⟩, hc⟩ => ⟨hv, hs, receiverOutput_eq_of_sender_choice k hout hs hc⟩⟩

private theorem idealJoint_deal211ROTSim_zero_agree
    (v₀ : (i : ({0} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (k₀ : Fin 24) (hk0v : ({0} : Finset (Fin 2)).restrict (shuffleViews k₀) = v₀) (k : Fin 24) :
    ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀ ↔
      Tetrahedral.aliceView k = Tetrahedral.aliceView k₀ := by
  constructor
  · intro hv
    have hin :=
      congrArg (fun f => (f ⟨0, Finset.mem_singleton_self 0⟩).input) (hv.trans hk0v.symm)
    dsimp only [Finset.restrict, shuffleViews] at hin
    exact congrArg (fun a : Fin 4 × Fin 4 =>
      Tetrahedral.AliceView.mk a (Tetrahedral.aliceTable a.1 a.2).1
        (Tetrahedral.aliceTable a.1 a.2).2) hin
  · intro ha
    rw [← hk0v]
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact congrArg (fun a : Fin 4 × Fin 4 =>
      (⟨a, (), defaultAliceRecv⟩ :
        PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc 0))
      (congrArg Tetrahedral.AliceView.hand ha)

open Classical in
private theorem idealJoint_deal211ROTSim_zero :
    ProbComp.eval (idealJoint (rotFunctionality 1) {0} (deal211ROTSim {0}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({0} : Finset (Fin 2)).restrict id) := by
  have : ∀ s : Bool × Bool, Nonempty {k : Fin 24 // Tetrahedral.senderOutput k = s} :=
    fun s => fin24_fiber_nonempty (card_senderOutput_eq s)
  refine idealJoint_deal211ROTSim_singleton {0} (fun y k => Tetrahedral.senderOutput k = y 0 0)
    (fun y => card_senderOutput_eq (y 0 0))
    (funext fun y => by
      dsimp only [deal211ROTSim]
      simp only [↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      exact deal211ROTSim_singleton_map y _ fun _ => rfl)
    (fun v₀ out hout => ?_)
  rw [idealJoint_deal211ROTSim_zero_filter v₀ out hout]
  refine fin24_privacy_of_view Tetrahedral.aliceView
    (fun k => Tetrahedral.senderOutput k = out 0 0 ∧
      ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀)
    (fun k => (Tetrahedral.receiverOutput k).1 = (out 1 0).1)
    (fun k₀ ⟨hk0s, hk0v⟩ k => by
      rw [idealJoint_deal211ROTSim_zero_agree v₀ k₀ hk0v k]
      exact ⟨And.right, fun ha => ⟨(congrArg Tetrahedral.AliceView.outputs ha).trans hk0s, ha⟩⟩)
    (fun _ => Tetrahedral.alice_privacy _ (out 1 0).1)

open Classical in
private theorem idealJoint_deal211ROTSim_one_filter
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (out : (i : Fin 2) → Fin 1 → Bool × Bool)
    (hout : out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1)) :
    (Finset.univ.filter fun k : Fin 24 =>
      ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁ ∧ shuffleOut k = out) =
    Finset.univ.filter fun k : Fin 24 =>
      (Tetrahedral.receiverOutput k = out 1 0 ∧
        ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁) ∧
      otSelect (Tetrahedral.senderOutput k) (!(Tetrahedral.receiverOutput k).1) =
        otSelect (out 0 0) (!(out 1 0).1) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shuffleOut_eq_iff]
  constructor
  · rintro ⟨hv, hs, hr⟩
    exact ⟨⟨hr, hv⟩, by rw [hs, hr]⟩
  · rintro ⟨⟨hr, hv⟩, hunsel⟩
    refine ⟨hv, pair_eq_of_otSelect_eq (out 1 0).1 ?_ (by simpa only [hr] using hunsel), hr⟩
    have hc := Tetrahedral.correctness k
    rw [hr] at hc
    rw [← hc, hout]

private theorem idealJoint_deal211ROTSim_one_agree
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (k₀ : Fin 24) (hk0v : ({1} : Finset (Fin 2)).restrict (shuffleViews k₀) = v₁) (k : Fin 24) :
    ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁ ↔
      Tetrahedral.bobView k = Tetrahedral.bobView k₀ := by
  constructor
  · intro hv
    have hv' := hv.trans hk0v.symm
    have hin := congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).input) hv'
    have hmsg := congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl) hv'
    dsimp only [Finset.restrict, shuffleViews] at hin hmsg
    simp only [Tetrahedral.bobView, Tetrahedral.receiverOutput, hin, hmsg]
  · intro hb
    rw [← hk0v]
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact PartyView.ext (congrArg Tetrahedral.BobView.card hb) rfl
      (Prod.ext (Round.received_message_ext fun _ =>
        congrArg Tetrahedral.BobView.announcement hb) rfl)

open Classical in
private theorem idealJoint_deal211ROTSim_one :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} (deal211ROTSim {1}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({1} : Finset (Fin 2)).restrict id) := by
  have : ∀ r : Bool × Bool, Nonempty {k : Fin 24 // Tetrahedral.receiverOutput k = r} :=
    fun r => fin24_fiber_nonempty (card_receiverOutput_eq r)
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  refine idealJoint_deal211ROTSim_singleton {1} (fun y k => Tetrahedral.receiverOutput k = y 1 0)
    (fun y => card_receiverOutput_eq (y 1 0))
    (funext fun y => by
      dsimp only [deal211ROTSim]
      simp only [h10, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      exact deal211ROTSim_singleton_map y _ fun _ => rfl)
    (fun v₁ out hout => ?_)
  rw [idealJoint_deal211ROTSim_one_filter v₁ out hout]
  refine fin24_privacy_of_view Tetrahedral.bobView
    (fun k => Tetrahedral.receiverOutput k = out 1 0 ∧
      ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁)
    (fun k => otSelect (Tetrahedral.senderOutput k) (!(Tetrahedral.receiverOutput k).1) =
      otSelect (out 0 0) (!(out 1 0).1))
    (fun k₀ ⟨hk0r, hk0v⟩ k => by
      rw [idealJoint_deal211ROTSim_one_agree v₁ k₀ hk0v k]
      refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
      have hin : Tetrahedral.shuffle k 2 = Tetrahedral.shuffle k₀ 2 :=
        congrArg Tetrahedral.BobView.card hb
      have hmsg : Tetrahedral.message k = Tetrahedral.message k₀ :=
        congrArg Tetrahedral.BobView.announcement hb
      simpa only [Tetrahedral.receiverOutput, hin, hmsg] using hk0r)
    (fun _ => Tetrahedral.bob_privacy _ _)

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
  have h0 := idealJoint_deal211ROTSim_zero.trans
    (dealSource_bind_realJoint deal211ROTProto deal211 {0}).symm
  rcases hI_cases with rfl | rfl | rfl
  · exact eq_empty_of_eq_singleton_zero deal211ROTProto (fun _ => dealSource deal211)
      (rotFunctionality 1) deal211ROTSim (fun _ => ()) h0
  · exact h0
  · exact idealJoint_deal211ROTSim_one.trans
      (dealSource_bind_realJoint deal211ROTProto deal211 {1}).symm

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

private instance instFintypeLeakTwoCoins (i : Fin 2) : Fintype (Deal211LeakTwoROTCoins i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

private instance instNonemptyLeakTwoCoins (i : Fin 2) : Nonempty (Deal211LeakTwoROTCoins i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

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

private def leakTwoROTOut (k : Fin 24) (coins : ∀ i : Fin 2, Deal211LeakTwoROTCoins i) :
    (i : Fin 2) → Fin 2 → Bool × Bool :=
  pairVec
    (fun j => match j with
      | ⟨0, _⟩ => Tetrahedral.senderOutput k
      | ⟨1, _⟩ => coins 0)
    (fun j => match j with
      | ⟨0, _⟩ => Tetrahedral.receiverOutput k
      | ⟨1, _⟩ => (coins 1, otSelect (coins 0) (coins 1)))

private theorem realCorrelated_deal211LeakTwoROTProto_eq :
    realCorrelated deal211LeakTwoROTProto deal211 =
      (PMF.uniformOfFintype (Fin 24)).bind fun k =>
        (PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).map fun coins =>
          (pairVec
              (mkLeakAliceView (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1) (coins 0))
              (mkLeakBobView (Tetrahedral.shuffle k 2) (coins 1) (Tetrahedral.message k) (coins 0)),
            leakTwoROTOut k coins) := by
  rw [realCorrelated_deal211_eq]
  congr 1 with k : 1
  have hpi : ProbComp.eval (OracleComp.pi deal211LeakTwoROTProto.sampleCoins) =
      PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i) := by
    rw [ProbComp.eval_pi]
    rw [← pi_uniformOfFintype (ι := Fin 2) (α := Deal211LeakTwoROTCoins)]
    congr 1 with i : 1
    fin_cases i <;> simp [deal211LeakTwoROTProto, pairVec]
  rw [Protocol.evalWith_eq, hpi, ← PMF.bind_pure_comp]
  congr 1 with coins : 1
  dsimp only [Function.comp_def, deal211LeakTwoROTProto, Protocol.steps]
  rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map,
    PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultLeakAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> fin_cases j <;> rfl

private theorem deal211LeakTwoROTProto_coin_marginal (k : Fin 24)
    (out : (i : Fin 2) → Fin 2 → Bool × Bool) :
    ((PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).map (leakTwoROTOut k)) out =
    if Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
        out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1) then (8 : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with h
  · rcases h with ⟨hs, hr, hout1⟩
    let c₀ : ∀ i : Fin 2, Deal211LeakTwoROTCoins i := fun i => match i with
      | ⟨0, _⟩ => out 0 1
      | ⟨1, _⟩ => (out 1 1).1
    rw [map_apply_eq_of_unique _ (a₀ := c₀) (by
        funext i j
        fin_cases i <;> fin_cases j <;> dsimp only [leakTwoROTOut, pairVec, c₀]
        · exact hs
        · rfl
        · exact hr
        · exact hout1.symm)
      fun c _ heq => by
        funext i
        fin_cases i
        · exact congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 1) heq
        · exact congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => (f 1 1).1) heq]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Fin.prod_univ_two,
      Deal211LeakTwoROTCoins, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · refine map_apply_eq_zero_of_forall_ne _ fun c _ heq => h ?_
    have h0 : c 0 = out 0 1 := congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 1) heq
    have h1 : (c 1, otSelect (c 0) (c 1)) = out 1 1 :=
      congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 1 1) heq
    refine ⟨congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 0) heq,
      congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 1 0) heq, ?_⟩
    rw [← h1, ← h0]

/-- `deal211LeakTwoROTProto` realizes the exact `idealROT 2` output distribution over `deal211`. -/
theorem deal211LeakTwoROTProto_correct :
    (realCorrelated deal211LeakTwoROTProto deal211).map Prod.snd = idealROT 2 := by
  classical
  rw [realCorrelated_deal211LeakTwoROTProto_eq, PMF.map_bind]
  simp_rw [PMF.map_comp]
  ext out
  rw [idealROT_apply 2, PMF.bind_apply, tsum_fintype]
  dsimp only [Function.comp_def]
  simp_rw [deal211LeakTwoROTProto_coin_marginal, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Nat.cast_ofNat]
  split_ifs with hout
  · -- Supported `idealROT 2` outputs: 3 matching shuffles contribute `3 / (24 * 8) = 1 / 64`.
    have hout0 := hout 0
    have hout1 := hout 1
    have hsum : (∑ k : Fin 24, ((24 : ℝ≥0∞)⁻¹ *
        if Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
            out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1) then (8 : ℝ≥0∞)⁻¹ else 0)) =
        ∑ _ ∈ Finset.univ.filter (fun k : Fin 24 =>
            Tetrahedral.senderOutput k = out 0 0 ∧ (Tetrahedral.receiverOutput k).1 = (out 1 0).1),
          (24 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hs, hr, _⟩ => ⟨hs, congrArg Prod.fst hr⟩,
          fun ⟨hs, hc⟩ => ⟨hs, receiverOutput_eq_of_sender_choice k hout0 hs hc, hout1⟩⟩)
        fun _ _ => rfl
    rw [hsum, Finset.sum_const, Tetrahedral.uniform_output (out 0 0) (out 1 0).1, nsmul_eq_mul]
    ennreal_to_real
    norm_num
  · -- Inconsistent outputs get zero weight from every shuffle.
    refine Finset.sum_eq_zero fun k _ => by
      by_cases hk : Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
          out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1)
      · exfalso
        obtain ⟨hs, hr, hout1⟩ := hk
        apply hout
        intro j
        fin_cases j
        · have hc := Tetrahedral.correctness k
          rw [hs, hr] at hc
          exact Prod.ext rfl hc
        · exact hout1
      · simp [hk]

/-- Extract Bob's leaked round-2 slot-1 bit-pair from his singleton coalition view. -/
private def leakBobSlot1Msg
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins deal211LeakTwoROTSc i.val) : Bool × Bool :=
  let (_, r1, _) := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received
  r1 rfl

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
  simp only [pmf_norm]
  calc _ = (PMF.uniformOfFintype (Fin 24)).bind fun _ =>
        (PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).bind fun _ =>
          PMF.pure true := by
        congr 1 with k : 1
        congr 1 with coins : 1
        simp [leakTwoROTDistinguisher, leakTwoROTOut, pairVec, mkLeakBobView]
    _ = PMF.pure true := by simp [PMF.bind_const]

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT_drop
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind (fun rb =>
      (ProbComp.eval (S 0 {1} (fun _ => ())
        (({1} : Finset (Fin 2)).restrict
          (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)))).bind
            fun v₁ =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).map fun ub =>
          decide (otSelect (leakBobSlot1Msg v₁) (!(rb 1).1) = ub 1)) =
      PMF.uniformOfFintype Bool := by
  calc _ = (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind (fun rb =>
        (ProbComp.eval (S 0 {1} (fun _ => ())
          (({1} : Finset (Fin 2)).restrict
            (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)))).bind
              fun _ => PMF.uniformOfFintype Bool) := by
        congr 1 with rb : 1
        congr 1 with v₁ : 1
        let target := otSelect (leakBobSlot1Msg v₁) (!(rb 1).1)
        calc (PMF.uniformOfFintype (Fin 2 → Bool)).map (fun ub => decide (target = ub 1))
            = ((PMF.uniformOfFintype (Fin 2 → Bool)).map (fun ub => ub 1)).map
                (fun b => decide (target = b)) := by
                rw [PMF.map_comp]
                rfl
          _ = (PMF.uniformOfFintype Bool).map (fun b => decide (target = b)) := by
                rw [uniformOfFintype_pi_map_eval (1 : Fin 2)]
          _ = PMF.uniformOfFintype Bool := by
                ext b
                cases target <;> cases b <;> simp [PMF.map_apply, PMF.uniformOfFintype_apply]
    _ = PMF.uniformOfFintype Bool := by simp [PMF.bind_const]

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 =
      PMF.uniformOfFintype Bool := by
  rw [corrSemiHonestIdealGame, ProbComp.eval_bind, eval_idealJoint, eval_rotFunctionality,
    idealROT_eq_reparam 2, PMF.bind_bind]
  simp only [pmf_norm]
  rw [← eval_corrSemiHonestIdealGame_deal211LeakTwoROT_drop S]
  congr 1 with rb : 1
  have hres (ub : Fin 2 → Bool) :
      ({1} : Finset (Fin 2)).restrict
        (Fin.cases (motive := fun _ => Fin 2 → Bool × Bool)
          (fun j => if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j))
          (fun _ => rb)) =
      ({1} : Finset (Fin 2)).restrict
        (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb) := by
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  simp only [hres]
  pmf_swap with v₁ ub
  dsimp only [leakTwoROTDistinguisher, leakBobSlot1Msg, ProbComp.eval_pure, Function.comp_def]
  change PMF.pure (decide (otSelect (leakBobSlot1Msg v₁) (!(rb 1).1) =
    otSelect (if (rb 1).1 then (ub 1, (rb 1).2) else ((rb 1).2, ub 1)) (!(rb 1).1))) =
    PMF.pure (decide (otSelect (leakBobSlot1Msg v₁) (!(rb 1).1) = ub 1))
  congr 2
  cases (rb 1).1 <;> rfl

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
  simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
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
