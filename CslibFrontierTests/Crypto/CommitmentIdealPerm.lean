/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
import Mathlib.Tactic.Ring

/-!
# Concrete finite ideal-permutation commitment tests

Exercises `Cslib.Crypto.Protocols.Commitment.IdealPerm` through an ordinary module import on a
finite `Fin 16 × Fin 8` state (`128` states, `16` valid inputs, `8`-element opening and tail
spaces), verifying both `permComHiding_advantage_le` and
`permComTargetPreimage_succProbability_le` with concrete adaptive bidirectional adversaries and
strictly nontrivial bounds (`< 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CommitmentIdealPerm

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.OracleComp Cslib.Probability RandomPermutation
open scoped ENNReal NNReal

private abbrev ToyDigest := Fin 16
private abbrev ToyTail := Fin 8
private abbrev ToyOpening := Fin 8
private abbrev ToyMsg := Bool
private abbrev ToyState := ToyDigest × ToyTail

private def toySpec : PermCommitmentSpec ToyMsg ToyOpening ToyDigest ToyTail ToyState where
  stateEquiv := Equiv.refl _
  encode m r := (if m then 1 else 0, r)
  encode_inj _ _ _ h := (Prod.mk.inj h).2

private noncomputable def toyValidStates : Finset ToyState :=
  Finset.univ.filter fun x => x.1 = 0 ∨ x.1 = 1

private theorem card_toyValidStates : toyValidStates.card = 16 := by decide

private noncomputable def toyProbeDistinguisher :
    ToyDigest → ProbOracleComp (PermOracleSpec ToyState) Bool := fun c => do
  let r ← ProbOracleComp.sample (ProbComp.uniform ToyOpening)
  let out ← ProbOracleComp.query (PermQuery.forward (1, r))
  return decide (out.1 = c)

private lemma toyProbeDistinguisher_isQueryBounded (c : ToyDigest) :
    ProbOracleComp.IsQueryBounded (toyProbeDistinguisher c) 1 := by
  unfold toyProbeDistinguisher
  change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (0 + (1 + 0))
  refine (ProbOracleComp.isCostBounded_sample (cost := fun _ => 1) _).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
  exact IsCostBounded.pure _ 0

-- 1-query static hiding bound: 2 * 1 * (8⁻¹ + 8⁻¹) = 1 / 2 < 1.
example (m₀ m₁ : ToyMsg) :
    Game.advantage (permComHidingWorld toySpec m₀ toyProbeDistinguisher)
        (permComHidingWorld toySpec m₁ toyProbeDistinguisher) ≤ (2 : ℝ≥0)⁻¹ := by
  have h := permComHiding_advantage_le toySpec m₀ m₁ toyProbeDistinguisher
    toyProbeDistinguisher_isQueryBounded
  refine h.trans_eq ?_
  norm_num [Fintype.card_fin]

private noncomputable def toyProbePreimageFinder (cStar : ToyDigest) :
    ProbOracleComp (PermOracleSpec ToyState) ToyState := do
  let z ← ProbOracleComp.sample (ProbComp.uniform ToyTail)
  let x ← ProbOracleComp.query (PermQuery.inverse (cStar, z))
  let _y ← ProbOracleComp.query (PermQuery.forward x)
  return x

-- 1-forward + 1-inverse target-preimage bound: ((1 + 1) * 8 + 1 * 16) / (128 - 3) = 32 / 125 < 1.
example (cStar : ToyDigest) :
    (Game.succProbability (permComTargetPreimageGame (Equiv.refl ToyState)
      toyValidStates cStar (toyProbePreimageFinder cStar)) : ℝ≥0∞) ≤
      (32 : ℝ≥0∞) * (125 : ℝ≥0∞)⁻¹ := by
  have hfwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost ToyState))
      (toyProbePreimageFinder cStar) 1 := by
    unfold toyProbePreimageFinder
    change IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost ToyState)) _ (0 + (0 + (1 + 0)))
    refine (ProbOracleComp.isCostBounded_sample (cost := permFwdCost ToyState) _).bind fun _ => ?_
    refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permFwdCost ToyState))
      (Sum.inr (PermQuery.inverse _))).bind fun _ => ?_
    refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permFwdCost ToyState))
      (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
    exact IsCostBounded.pure _ 0
  have hinv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost ToyState))
      (toyProbePreimageFinder cStar) 1 := by
    unfold toyProbePreimageFinder
    change IsCostBounded (Sum.elim (fun _ => 0) (permInvCost ToyState)) _ (0 + (1 + (0 + 0)))
    refine (ProbOracleComp.isCostBounded_sample (cost := permInvCost ToyState) _).bind fun _ => ?_
    refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permInvCost ToyState))
      (Sum.inr (PermQuery.inverse _))).bind fun _ => ?_
    refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permInvCost ToyState))
      (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
    exact IsCostBounded.pure _ 0
  have h := permComTargetPreimage_succProbability_le (Equiv.refl ToyState)
    toyValidStates cStar (toyProbePreimageFinder cStar) hfwd hinv
  have hcardS : Fintype.card ToyState = 128 := by simp [ToyState, ToyDigest, ToyTail]
  have hcardT : Fintype.card ToyTail = 8 := by simp [ToyTail]
  rw [hcardS, hcardT, card_toyValidStates] at h
  norm_num at h ⊢
  exact h

end CslibFrontierTests.Crypto.CommitmentIdealPerm
