/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Commitment.Concrete
import CslibFrontier.Crypto.Computational.Commitment.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.PedersenCommitment.PublicOperations
import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Concrete
import CslibFrontier.Crypto.Protocols.Commitment.World
import Mathlib.Tactic.NormNum.Prime

/-!
# Commitment scheme, public-operations, phased-world, and ideal-permutation tests

Consolidated concrete `decide` checks, separation witnesses, phased-world execution traces,
and ideal-permutation commitment boundary refutations.
-/

set_option linter.privateModule false

/-! ## CommitmentPublicOperations -/

section CommitmentPublicOperationsSection

namespace CslibFrontierTests.Crypto.CommitmentPublicOperations

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM

/-- A concrete valid Schnorr group description used by the evaluation checks. -/
def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Public bytes `h = 8`, message `4` and opening `5` verify commitment `3`. -/
example : schnorrGroups.encodePedersenVerify
    ((d23, Nat.bits 8), Nat.bits 4, Nat.bits 3, Nat.bits 5) = true := by decide

/-- A different commitment is rejected with exactly the same public input and opening. -/
example : schnorrGroups.encodePedersenVerify
    ((d23, Nat.bits 8), Nat.bits 4, Nat.bits 4, Nat.bits 5) = false := by decide

/-- Noncanonical message words are rejected even if they represent the same exponent. -/
example : schnorrGroups.encodePedersenVerify
    ((d23, Nat.bits 8), Nat.bits 4 ++ [false], Nat.bits 3, Nat.bits 5) = false := by decide

/-- The public-operations evaluator computes both commitment and opening for supplied coins. -/
example : schnorrGroups.pedersenPublicOperations.commit
    ⟨d23, (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23⟩
    (Nat.bits 4) (Nat.bits 5) =
      (Nat.bits 3, Nat.bits 5) := by decide


end CslibFrontierTests.Crypto.CommitmentPublicOperations

end CommitmentPublicOperationsSection

/-! ## CommitmentScheme -/

section CommitmentSchemeSection

namespace CslibFrontierTests.Crypto.CommitmentScheme

open Cslib Cslib.Crypto Cslib.Crypto.Commitment

/-- Commit to a bit with an empty commitment; the opening is the bit. -/
def openScheme : Scheme Unit Bool Unit Bool where
  keyGen := pure ()
  commit _ m := pure ((), m)
  verify _ m _ o := m == o
  nontrivial_msg := ⟨false, true, by decide⟩

example : openScheme.Correct := by
  intro _ _ m c o hco
  simp only [openScheme, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hco
  simp [openScheme, hco.2]

/-- Every key of `openScheme` is perfectly hiding: the commitment is always `()`. -/
theorem openScheme_perfectlyHidingAt (k : Unit) : openScheme.PerfectlyHidingAt k := fun _ _ => by
  simp [Scheme.commitment, openScheme]

/-- Every adversary, with any saved-state type, has hiding advantage `0` against `openScheme`. -/
example {σ : Type} (A : TwoStage Unit (MessagePair Bool) Unit Bool σ) :
    Experiment.advantage (openScheme.hidingExperiment A false)
      (openScheme.hidingExperiment A true) = 0 := by
  refine le_antisymm ((openScheme.advantage_hidingExperiment_le (fun _ => false)
    (fun k _ => openScheme_perfectlyHidingAt k) A).trans ?_) zero_le
  simp [Experiment.succProbability, Game.succProbability, openScheme]

/-- Opening the empty commitment to both bits breaks binding with probability `1`. -/
example :
    Experiment.succProbability
      (openScheme.bindingExperiment fun _ => pure ⟨(), false, false, true, true⟩) = 1 := by
  simp [Scheme.bindingExperiment, Scheme.isBindingCollision, openScheme,
    Experiment.succProbability, Game.succProbability]

/-- Boundary witness: empty and singleton message types cannot instantiate `Commitment.Scheme`. -/
example :
    ¬ Nonempty (Scheme Unit Empty Unit Unit) ∧ ¬ Nonempty (Scheme Unit Unit Unit Unit) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S⟩
    obtain ⟨m₀, _, _⟩ := S.nontrivial_msg
    exact m₀.elim
  · rintro ⟨S⟩
    obtain ⟨m₀, m₁, hne⟩ := S.nontrivial_msg
    exact hne (Subsingleton.elim m₀ m₁)

end CslibFrontierTests.Crypto.CommitmentScheme

end CommitmentSchemeSection

/-! ## CommitmentWorld -/

section CommitmentWorldSection

namespace Cslib.Tests.CommitmentWorld

open Crypto.Protocols.Commitment.Phased

abbrev Program := ProbOracleComp (senderSpec ⊕ₒ receiverSpec)

def send (cmd : Command) : Program Unit :=
  ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (Sum.inl cmd)

def poll : Program Observation :=
  ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (Sum.inr ())

def honest (b : Bool) : Program (Observation × Observation) := do
  send (.commit b)
  let received ← poll
  send .open
  return (received, ← poll)

example (b : Bool) : world.eval (honest b) = PMF.pure (.receipt, .opened b) := by
  simp [honest, send, poll, Interactive.World.eval, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, handler, OracleComp.sumHandler,
    advance, observe]

-- Opening too early does not consume the session. A later commitment can still open.
example : world.eval (do
    send .open
    let early ← poll
    send (.commit true)
    send .open
    return (early, ← poll)) = PMF.pure (.idle, .opened true) := by
  simp [send, poll, Interactive.World.eval, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, handler, OracleComp.sumHandler,
    advance, observe]

-- A second commitment cannot replace the first bit; abort cannot retract the released value.
example : world.eval (do
    send (.commit false)
    send (.commit true)
    let received ← poll
    send .open
    send .abort
    send (.commit true)
    return (received, ← poll)) = PMF.pure (.receipt, .opened false) := by
  simp [send, poll, Interactive.World.eval, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, handler, OracleComp.sumHandler,
    advance, observe]

-- Abort before commitment and abort after commitment both prevent a subsequent opening.
example (b : Bool) : world.eval (do
    send (.commit b)
    send .abort
    send (.commit (!b))
    send .open
    poll) = PMF.pure .aborted := by
  simp [send, poll, Interactive.World.eval, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, handler, OracleComp.sumHandler,
    advance, observe]

example : world.eval (do
    send .abort
    send (.commit true)
    send .open
    poll) = PMF.pure .aborted := by
  simp [send, poll, Interactive.World.eval, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, handler, OracleComp.sumHandler,
    advance, observe]

-- Opening deliberately changes observations, so the pre-opening restriction is essential.
example : observe (.opened true) ≠ observe (.opened false) := by decide

end Cslib.Tests.CommitmentWorld

end CommitmentWorldSection

/-! ## ConcreteIdealPerm -/

section ConcreteIdealPermSection

namespace CslibFrontierTests.Crypto.ConcreteIdealPerm

open Cslib.Crypto
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped NNReal

/-- Finite `Bool × Bool` permutation commitment spec with invertible tail. -/
private def pairPermSpec : PermCommitmentSpec Bool Bool Bool Bool (Bool × Bool) where
  stateEquiv := Equiv.refl (Bool × Bool)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

/-- Finite `Bool × Unit` permutation commitment spec with subsingleton tail. -/
private def subsingletonPermSpec : PermCommitmentSpec Bool Unit Bool Unit (Bool × Unit) where
  stateEquiv := Equiv.refl (Bool × Unit)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

/-- Finite `Bool × Bool` spec with subsingleton opening and non-subsingleton tail. -/
private def unitOpeningPermSpec : PermCommitmentSpec Bool Unit Bool Bool (Bool × Bool) where
  stateEquiv := Equiv.refl (Bool × Bool)
  encode := fun m _ => (m, false)
  encode_inj := fun _ _ _ _ => rfl

private theorem pairPermSpec_targetPreimage_bound_clamping :
    targetPreimageBound 2 4 4 0 0 = (2 / 3 : ℝ≥0) ∧
      targetPreimageBound 2 4 4 2 1 = 1 := by
  refine ⟨?_, ?_⟩
  · apply NNReal.coe_injective
    unfold targetPreimageBound
    push_cast
    norm_num
  · apply NNReal.coe_injective
    unfold targetPreimageBound
    push_cast
    norm_num

private theorem subsingletonPermSpec_zeroOpening_refutes :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld subsingletonPermSpec false A)
        (fun A _ => permComHidingWorld subsingletonPermSpec true A)
        HidingWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hbound := h 0 1 (hidingZeroOpeningAttack subsingletonPermSpec false ())
    (hidingWithinQueries_hidingZeroOpeningAttack subsingletonPermSpec false () 0)
  dsimp only at hbound
  rw [advantage_hidingZeroOpeningAttack_of_subsingleton_tail subsingletonPermSpec () (by decide)]
    at hbound
  exact absurd hbound (by norm_num)

private theorem unitOpeningPermSpec_zeroOpening_exact_and_ge :
    Game.advantage (permComHidingWorld unitOpeningPermSpec false
        (hidingZeroOpeningAttack unitOpeningPermSpec false ()))
      (permComHidingWorld unitOpeningPermSpec true
        (hidingZeroOpeningAttack unitOpeningPermSpec false ())) = (2 / 3 : ℝ≥0) ∧
      (1 / 2 : ℝ≥0) ≤ Game.advantage (permComHidingWorld unitOpeningPermSpec false
          (hidingZeroOpeningAttack unitOpeningPermSpec false ()))
        (permComHidingWorld unitOpeningPermSpec true
          (hidingZeroOpeningAttack unitOpeningPermSpec false ())) := by
  refine ⟨?_, ?_⟩
  · have h := advantage_hidingZeroOpeningAttack unitOpeningPermSpec (m₀ := false) (m₁ := true)
      () (by decide)
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    have h2 : Fintype.card Bool = 2 := by decide
    rw [h, h4, h2]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) zero_le)]
    push_cast
    norm_num
  · have hge := hidingZeroOpeningAttack_advantage_ge unitOpeningPermSpec (m₀ := false) (m₁ := true)
      () (by decide)
    have h2 : Fintype.card Bool = 2 := by decide
    rw [h2] at hge
    rw [← NNReal.coe_le_coe] at hge ⊢
    norm_num [NNReal.coe_sub] at hge ⊢
    exact hge

private theorem subsingletonPermSpec_zeroTail_exact :
    HidingWithinQueries 0 1 (hidingZeroTailAttack subsingletonPermSpec false ()) ∧
      ¬ HidingWithinQueries 0 0 (hidingZeroTailAttack subsingletonPermSpec false ()) ∧
      Game.advantage
        (permComHidingWorld subsingletonPermSpec false
          (hidingZeroTailAttack subsingletonPermSpec false ()))
        (permComHidingWorld subsingletonPermSpec true
          (hidingZeroTailAttack subsingletonPermSpec false ())) = 1 := by
  refine ⟨hidingWithinQueries_hidingZeroTailAttack subsingletonPermSpec false () 0, ?_, ?_⟩
  · intro h0
    have hq := h0 false
    rw [hidingZeroTailAttack, Cslib.ProbOracleComp.IsQueryBounded,
      Cslib.ProbOracleComp.query] at hq
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ _) _ at hq
    rw [IsCostBounded.liftBind_iff] at hq
    simp at hq
  · exact advantage_hidingZeroTailAttack subsingletonPermSpec () fun _ _ h => by cases h

private theorem subsingletonPermSpec_exhaustOpening_exact :
    HidingWithinQueries 0 1 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) ∧
      ¬ HidingWithinQueries 0 0 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) ∧
      Game.advantage
        (permComHidingWorld subsingletonPermSpec false
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()]))
        (permComHidingWorld subsingletonPermSpec true
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()])) = 1 := by
  have hadv : Game.advantage
      (permComHidingWorld subsingletonPermSpec false
        (hidingExhaustOpeningAttack subsingletonPermSpec false [()]))
      (permComHidingWorld subsingletonPermSpec true
        (hidingExhaustOpeningAttack subsingletonPermSpec false [()])) = 1 :=
    advantage_hidingExhaustOpeningAttack subsingletonPermSpec [()]
      (fun r => by
        cases r
        simp)
      (fun _ _ h => by cases h)
  refine ⟨hidingWithinQueries_hidingExhaustOpeningAttack subsingletonPermSpec false [()] 0,
    ?_, hadv⟩
  · intro h0
    have hbound := permComHiding_indistinguishableWithin subsingletonPermSpec false true
      0 0 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) h0
    dsimp only at hbound
    rw [hadv] at hbound
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hbound
    exact not_lt_of_ge hbound zero_lt_one

private theorem pairPermSpec_targetPreimage_zero_and_attacks :
    TargetPreimageWithinQueries 0 (0, 0)
        (pure (false, false) :
          Cslib.ProbOracleComp (PermOracleSpec (Bool × Bool)) (Bool × Bool)) ∧
      Game.succProbability
          (permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false
            (pure (false, false))) = (1 / 2 : ℝ≥0) ∧
      Game.succProbability
          (permComTargetPreimageGame pairPermSpec.stateEquiv
            (Finset.univ.filter fun x : Bool × Bool => x.1 = false) false
            (targetPreimageInverseAttack pairPermSpec.stateEquiv false false)) = (1 / 2 : ℝ≥0) ∧
      ¬ Game.SuccWithin
          (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
          TargetPreimageWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ TargetPreimageWithinQueries 0 (1, 0)
          (targetPreimageInverseAttack pairPermSpec.stateEquiv false false) := by
  refine ⟨⟨IsCostBounded.pure _ 0, IsCostBounded.pure _ 0⟩, ?_, ?_, ?_, ?_⟩
  · have h := succProbability_targetPreimage_pure pairPermSpec.stateEquiv
      (Finset.mem_univ ((false, false) : Bool × Bool)) false
    have h4 : (Fintype.card (Bool × Bool) : ℝ≥0) = 4 := by
      norm_num [Fintype.card_prod, Fintype.card_bool]
    have h2 : (Fintype.card Bool : ℝ≥0) = 2 := by
      norm_num [Fintype.card_bool]
    rw [h, h4, h2]
    norm_num
  · have h := succProbability_targetPreimageInverseAttack pairPermSpec.stateEquiv
      (Finset.univ.filter fun x : Bool × Bool => x.1 = false) false false
    have hv : (Finset.univ.filter fun x : Bool × Bool => x.1 = false).card = 2 := by decide
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    rw [h, hv, h4]
    norm_num
  · intro h
    have hbound := h 0 (0, 1) (targetPreimageInverseAttack pairPermSpec.stateEquiv false false)
      (targetPreimageWithinQueries_inverseAttack pairPermSpec.stateEquiv false false 0)
    dsimp only at hbound
    rw [succProbability_targetPreimageInverseAttack pairPermSpec.stateEquiv Finset.univ false false,
      Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hbound
    exact absurd hbound (by norm_num)
  · intro ⟨_, hinv⟩
    rw [targetPreimageInverseAttack, Cslib.ProbOracleComp.query] at hinv
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ Pure.pure) _ at hinv
    rw [IsCostBounded.liftBind_iff] at hinv
    simp [permInvCost] at hinv

private theorem pairPermSpec_exhaustForward_refutes :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
        TargetPreimageWithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      TargetPreimageWithinQueries 0 (4, 0)
          (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false)
            [(false, false), (false, true), (true, false), (true, true)]) ∧
      ¬ TargetPreimageWithinQueries 0 (0, 0)
          (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false)
            [(false, false), (false, true), (true, false), (true, true)]) := by
  let xs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hbound := h 0 (4, 0)
      (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false) xs)
      (targetPreimageWithinQueries_exhaustForwardAttack pairPermSpec.stateEquiv false
        (false, false) xs 0)
    dsimp only at hbound
    have hsucc := succProbability_targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv
      false (false, false) xs (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [xs])
    rw [hsucc] at hbound
    exact absurd hbound (by norm_num)
  · exact targetPreimageWithinQueries_exhaustForwardAttack pairPermSpec.stateEquiv false
      (false, false) xs 0
  · intro h0
    have hbound := permComTargetPreimage_succWithin pairPermSpec.stateEquiv Finset.univ false
      0 (0, 0) (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false) xs)
      h0
    have hsucc := succProbability_targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv
      false (false, false) xs (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [xs])
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    have h2 : Fintype.card Bool = 2 := by decide
    have huniv : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    dsimp only at hbound
    rw [hsucc, h2, huniv, h4, pairPermSpec_targetPreimage_bound_clamping.1] at hbound
    exact absurd hbound (by exact_mod_cast (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3)))

/-- Exponential-width ideal-permutation family with `|Opening n| = |Tail n| = 2 ^ n` and
`|State n| = 2 * 2 ^ n * 2 ^ n`, witnessing eventually-bounded (`∀ᶠ n`) query schedules. -/
private def expPermSpec (n : ℕ) :
    PermCommitmentSpec Bool (Fin (2 ^ n)) (Bool × Fin (2 ^ n)) (Fin (2 ^ n))
      ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)) where
  stateEquiv := Equiv.refl _
  encode := fun m r => ((m, r), ⟨0, Nat.one_le_two_pow⟩)
  encode_inj := fun _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2

private theorem expPermSpec_eventually_queryBounded_witness :
    let AdmissibleHiding
        (A : ∀ n, Bool × Fin (2 ^ n) →
          Cslib.ProbOracleComp (PermOracleSpec ((Bool × Fin (2 ^ n)) × Fin (2 ^ n))) Bool) :
        Prop :=
      ∀ᶠ n in Filter.atTop, HidingFamilyWithinQueries n 0 A
    let AdmissiblePreimage
        (A : ∀ n,
          Cslib.ProbOracleComp (PermOracleSpec ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)))
            ((Bool × Fin (2 ^ n)) × Fin (2 ^ n))) : Prop :=
      ∀ᶠ n in Filter.atTop, TargetPreimageFamilyWithinQueries n (0, 0) A
    let Valid (n : ℕ) : Finset ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)) :=
      {((false, ⟨0, Nat.one_le_two_pow⟩), ⟨0, Nat.one_le_two_pow⟩)}
    let cStar (n : ℕ) : Bool × Fin (2 ^ n) := (false, ⟨0, Nat.one_le_two_pow⟩)
    let hidingAdv : ∀ n, Bool × Fin (2 ^ n) →
        Cslib.ProbOracleComp (PermOracleSpec ((Bool × Fin (2 ^ n)) × Fin (2 ^ n))) Bool
      | 0 => hidingZeroOpeningAttack (expPermSpec 0) false ⟨0, by decide⟩
      | _ + 1 => fun _ => pure false
    let preimageAdv : ∀ n,
        Cslib.ProbOracleComp (PermOracleSpec ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)))
          ((Bool × Fin (2 ^ n)) × Fin (2 ^ n))
      | 0 => targetPreimageInverseAttack (expPermSpec 0).stateEquiv ⟨0, by decide⟩ (cStar 0)
      | _ + 1 => pure ((false, ⟨0, Nat.one_le_two_pow⟩), ⟨0, Nat.one_le_two_pow⟩)
    Game.Indistinguishable
        (fun A n => permComHidingWorld (expPermSpec n) false (A n))
        (fun A n => permComHidingWorld (expPermSpec n) true (A n)) AdmissibleHiding ∧
      AdmissibleHiding hidingAdv ∧ ¬ HidingFamilyWithinQueries 0 0 hidingAdv ∧
      Game.Indistinguishable
        (fun A n => permComTargetPreimageGame (expPermSpec n).stateEquiv (Valid n) (cStar n) (A n))
        (fun _ _ => PMF.pure false) AdmissiblePreimage ∧
      AdmissiblePreimage preimageAdv ∧
      ¬ TargetPreimageFamilyWithinQueries 0 (0, 0) preimageAdv := by
  intro AdmissibleHiding AdmissiblePreimage Valid cStar hidingAdv preimageAdv
  have hneg_pow : Negligible fun n => (Fintype.card (Fin (2 ^ n)) : ℝ≥0)⁻¹ :=
    negligible_of_le (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)) fun n => by
      simp [Fintype.card_fin, one_div, inv_pow]
  have htail_div :
      Negligible fun n =>
        (Fintype.card (Fin (2 ^ n)) : ℝ≥0) /
          (Fintype.card ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)) : ℝ≥0) := by
    refine negligible_of_le hneg_pow fun n => ?_
    have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h2pos, mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2)
      (zero_le : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n)
  have hvalid_div :
      Negligible fun n =>
        ((Valid n).card : ℝ≥0) /
          (Fintype.card ((Bool × Fin (2 ^ n)) × Fin (2 ^ n)) : ℝ≥0) :=
    negligible_of_le htail_div fun n => div_le_div_of_nonneg_right
      (by exact_mod_cast (show 1 ≤ Fintype.card (Fin (2 ^ n)) by simp [Nat.one_le_two_pow])) zero_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact permComHiding_indistinguishable_of_queryBounded expPermSpec (fun _ => false)
      (fun _ => true) (fun A hA => ⟨fun _ => 0, .const 0, hA⟩) hneg_pow hneg_pow
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact fun _ => IsCostBounded.pure _ 0
  · intro h0
    have hq : Cslib.ProbOracleComp.IsQueryBounded
        (hidingZeroOpeningAttack (expPermSpec 0) false ⟨0, by decide⟩ (false, ⟨0, by decide⟩)) 0 :=
      h0 (false, ⟨0, by decide⟩)
    rw [hidingZeroOpeningAttack, Cslib.ProbOracleComp.IsQueryBounded,
      Cslib.ProbOracleComp.query] at hq
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ _) _ at hq
    rw [IsCostBounded.liftBind_iff] at hq
    simp at hq
  · exact permComTargetPreimage_indistinguishable_pure_false_of_queryBounded
      (fun n => (expPermSpec n).stateEquiv) Valid cStar
      (fun A hA => ⟨fun _ => (0, 0), ⟨.const 0, .const 0⟩, hA⟩) htail_div hvalid_div
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨IsCostBounded.pure _ 0, IsCostBounded.pure _ 0⟩
  · intro ⟨_, hinv⟩
    have hinv' : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost _))
        (targetPreimageInverseAttack (expPermSpec 0).stateEquiv ⟨0, by decide⟩ (cStar 0)) 0 := hinv
    rw [targetPreimageInverseAttack, Cslib.ProbOracleComp.query] at hinv'
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ Pure.pure) _ at hinv'
    rw [IsCostBounded.liftBind_iff] at hinv'
    simp [permInvCost] at hinv'

end CslibFrontierTests.Crypto.ConcreteIdealPerm

end ConcreteIdealPermSection

/-! ## NaorCommitmentNonvacuity -/

section NaorCommitmentNonvacuitySection

namespace CslibFrontierTests.Crypto.NaorCommitmentNonvacuity

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Probability
open scoped NNReal

example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (naorBindingExperiment (fun _ => []) 0 m (A m)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () (fun m _ => pure (List.replicate m false, List.replicate m true)) trivial
  have h1 : Game.succProbability (ProbComp.eval (naorBindingExperiment (fun _ => []) 0 1
      (fun _ => pure (List.replicate 1 false, List.replicate 1 true)))) = 1 := by
    simp [Game.succProbability, naorBindingExperiment, BitString.listXor]
  rw [h1] at hle
  exact absurd hle (by norm_num)

example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (naorBindingParallelExperiment (fun _ => []) 0 m 2 (A m)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  let jointAdv : ∀ m : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool) :=
    fun m _ => pure (fun _ => (List.replicate m false, List.replicate m true))
  have hle := h 1 () jointAdv trivial
  have h1 : Game.succProbability (ProbComp.eval
      (naorBindingParallelExperiment (fun _ => []) 0 1 2 (jointAdv 1))) = 1 := by
    simp [Game.succProbability, naorBindingParallelExperiment, OracleComp.replicateFin,
      OracleComp.pi, BitString.sampleList, naorCommit, BitString.listXor, jointAdv]
  rw [h1] at hle
  exact absurd hle (by norm_num)

private def constFalseGenerator (_ : List Bool) : List Bool := [false]

private def constNaorReceiver : CommitmentReceiver where
  choose _ _ := pure (([true], (false, true)), [])
  guess _ _ c := pure (c.headD false)

example :
    ¬ Game.IndistinguishableWithin
      (naorHidingGame constFalseGenerator (fun _ => []) false)
      (naorHidingGame constFalseGenerator (fun _ => []) true)
      (fun (_ : ℕ) (_ : Unit) (_ : CommitmentReceiver) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () constNaorReceiver trivial
  have hadv : Game.advantage
      (naorHidingGame constFalseGenerator (fun _ => []) false constNaorReceiver 1)
      (naorHidingGame constFalseGenerator (fun _ => []) true constNaorReceiver 1) = 1 := by
    simp [naorHidingGame, commitmentHidingGame, constNaorReceiver, naorCommit,
      constFalseGenerator, BitString.listXor, Game.advantage, Game.succProbability]
  rw [hadv] at hle
  exact absurd hle (by norm_num)

end CslibFrontierTests.Crypto.NaorCommitmentNonvacuity

end NaorCommitmentNonvacuitySection
