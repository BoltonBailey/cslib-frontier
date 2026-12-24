/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.HousingMarket.EndowmentManipulation
import CslibFrontier.Algorithms.Lean.StableMatching.Adachi
import CslibFrontier.Algorithms.Lean.StableMatching.Core
import CslibFrontier.Algorithms.Lean.StableMatching.Incentives
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Complete
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Incentives
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Lattice
import CslibFrontier.Algorithms.Lean.StableMatching.Lattice
import CslibFrontier.Algorithms.Lean.StableMatching.ManyToOne
import CslibFrontier.Algorithms.Lean.StableMatching.Polytope
import Mathlib.Data.Fin.VecNotation

/-!
# Stable matching: checked instances, extensions, incomplete lists, and incentives

Kernel-checked (`decide`, no `native_decide`) boundary and counterexample witnesses across:
- Complete-list deferred acceptance, proposal-bound tightness, lattice (`propJoin`/`propMeet`),
  and Roth's strategic-manipulation witnesses
- Adachi's fixed-point operator, fractional stable matching polytope, many-to-one Rural Hospitals
  tightness, Stable Roommates nonexistence, and TTC pre-trade manipulation
- Incomplete-list markets: duplicate preference entries, non-IR core violation, truncation
  manipulation, Gale–Sotomayor comparative statics, Rural Hospitals, and empty lists
-/

namespace CslibFrontierTests.StableMatching

section CompleteLists

open Cslib.Algorithms.Lean.StableMatching

private abbrev pref (v : Fin 3 → Fin 3) (h : Function.Injective v := by decide) :
    Equiv.Perm (Fin 3) :=
  permOfInjective v h

private def empty : Instance 0 := ⟨Fin.elim0, Fin.elim0⟩
private def single : Instance 1 := ⟨fun _ => 1, fun _ => 1⟩

private abbrev roth : Instance 3 := MatchingMechanism.rothInstance
private abbrev μa : Matching 3 := MatchingMechanism.rothProposerOptimal
private abbrev μb : Matching 3 := MatchingMechanism.rothReceiverOptimal

private def latin : Instance 3 where
  propPref := ![pref ![0, 1, 2], pref ![1, 2, 0], pref ![2, 0, 1]]
  recvPref := ![pref ![1, 2, 0], pref ![2, 0, 1], pref ![0, 1, 2]]

private def tight : Instance 3 where
  propPref := ![pref ![0, 1, 2], pref ![0, 1, 2], pref ![1, 0, 2]]
  recvPref := ![pref ![2, 0, 1], pref ![0, 1, 2], pref ![0, 1, 2]]

-- Boundaries (`n = 0`, `n = 1`), Roth's market, `latin` join/meet, `3^2 - 3 + 1 = 7` tight bound.
example :
    empty.IsStable empty.deferredAcceptance ∧ empty.proposals = 0 ∧
    single.deferredAcceptance = 1 ∧ single.proposals = 1 ^ 2 - 1 + 1 ∧
    roth.deferredAcceptance = μa ∧ roth.receiverDeferredAcceptance = μb ∧
    roth.IsStable μa ∧ roth.IsStable μb ∧
    (∀ μ : Matching 3, roth.IsStable μ → μ = μa ∨ μ = μb) ∧
    ¬ roth.IsStable 1 ∧ roth.IsBlockingPair 1 1 0 ∧
    Fintype.card roth.Stable = 2 ∧ roth.proposals = 5 ∧
    Fintype.card latin.Stable = 3 ∧
    latin.propJoin (μ := pref ![1, 2, 0]) (ν := pref ![2, 0, 1]) (by decide) (by decide) =
      pref ![1, 2, 0] ∧
    latin.propMeet (μ := pref ![1, 2, 0]) (ν := pref ![2, 0, 1]) (by decide) (by decide) =
      pref ![2, 0, 1] ∧
    tight.proposals = 3 ^ 2 - 3 + 1 := by
  decide

example : (⊥ : roth.Stable) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have h' := congrArg Subtype.val h
  rw [Instance.Stable.coe_top, Instance.Stable.coe_bot] at h'
  revert h'; decide

-- Roth incentives: receiver `0` gains under proposer-DA, proposer `1` gains under receiver-DA,
-- and proposer `1` cannot gain under proposer-DA.
example : ¬ (MatchingMechanism.deferredAcceptance (n := 3)).IsReceiverStrategyProof := by
  intro h; have := h roth 0 (pref ![2, 0, 1]); revert this; decide

example : ¬ (MatchingMechanism.receiverDeferredAcceptance (n := 3)).IsProposerStrategyProof := by
  intro h; have := h roth 1 (pref ![0, 1, 2]); revert this; decide

example : ∀ π : Equiv.Perm (Fin 3),
    roth.propRank 1 (roth.deferredAcceptance 1) ≤
      roth.propRank 1 ((roth.updatePropPref 1 π).deferredAcceptance 1) := by
  decide

end CompleteLists

section Extensions

open Cslib.Algorithms.Lean.StableMatching Cslib.Algorithms.Lean.HousingMarket

private abbrev embedRoth (μ : Matching 3) : roth.PreMatching :=
  Cslib.Algorithms.Lean.StableMatching.Instance.PreMatching.ofMatching roth μ

-- Adachi fixed points (`adachiMap` fixes `μa`, `μb`, moves `1`, and has `gfp ≠ lfp`).
example : roth.adachiMap (embedRoth μa) = embedRoth μa ∧
    roth.adachiMap (embedRoth μb) = embedRoth μb ∧
    roth.adachiMap (embedRoth 1) ≠ embedRoth 1 := by
  decide

example : roth.adachiMap.gfp ≠ roth.adachiMap.lfp := by
  rw [roth.adachiMap_gfp, roth.adachiMap_lfp]
  intro h
  exact (by decide : roth.deferredAcceptance ≠ roth.receiverDeferredAcceptance)
    (Cslib.Algorithms.Lean.StableMatching.Instance.PreMatching.ofMatching_injective h)

-- Fractional stable matching polytope: non-integral midpoint is in polytope but not extreme,
-- whereas uniform `1/2` matrix on `alignedTwo` is blocked at `(0, 0)`.
private noncomputable def rothMidpoint : Fin 3 → Fin 3 → ℝ :=
  (1 / 2 : ℝ) • matchingMatrix μa + (1 / 2 : ℝ) • matchingMatrix μb

example : rothMidpoint ∈ roth.stablePolytope ∧
    rothMidpoint ∉ roth.stablePolytope.extremePoints ℝ ∧
    matchingMatrix μa ∈ roth.stablePolytope.extremePoints ℝ ∧
    matchingMatrix μb ∈ roth.stablePolytope.extremePoints ℝ := by
  have hstab_a : roth.IsStable μa := by decide
  have hstab_b : roth.IsStable μb := by decide
  have hmid_mem : rothMidpoint ∈ roth.stablePolytope :=
    roth.convex_stablePolytope
      ((roth.matchingMatrix_mem_stablePolytope_iff μa).2 hstab_a)
      ((roth.matchingMatrix_mem_stablePolytope_iff μb).2 hstab_b)
      (by norm_num) (by norm_num) (by norm_num)
  have hmid_entry : rothMidpoint 1 0 = 1 / 2 := by
    have ha1 : μa 1 = 0 := by decide
    have hb1 : μb 1 = 2 := by decide
    simp [rothMidpoint, matchingMatrix, ha1, hb1]
  refine ⟨hmid_mem, ?_, (roth.extremePoints_stablePolytope).symm ▸ ⟨μa, hstab_a, rfl⟩,
    (roth.extremePoints_stablePolytope).symm ▸ ⟨μb, hstab_b, rfl⟩⟩
  rw [roth.extremePoints_stablePolytope]
  rintro ⟨μ, -, hμ_eq⟩
  have hval := congrFun (congrFun hμ_eq 1) 0
  rw [hmid_entry] at hval
  simp only [matchingMatrix] at hval
  split_ifs at hval <;> norm_num at hval

private def alignedTwo : Cslib.Algorithms.Lean.StableMatching.Instance 2 where
  propPref := ![permOfInjective ![0, 1], permOfInjective ![0, 1]]
  recvPref := ![permOfInjective ![0, 1], permOfInjective ![0, 1]]

example : (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∉ alignedTwo.stablePolytope := by
  rintro ⟨-, -, -, hstab⟩
  have h00 := hstab 0 0
  have hp0 : alignedTwo.propBetterMass (fun _ _ => (1 / 2 : ℝ)) 0 0 = 0 := by
    refine Finset.sum_eq_zero fun r' hr' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    have hr0 : alignedTwo.propRank 0 0 = 0 := by decide
    rw [hr0] at hr'; exact False.elim (Nat.not_lt_zero _ hr')
  have hr0 : alignedTwo.recvBetterMass (fun _ _ => (1 / 2 : ℝ)) 0 0 = 0 := by
    refine Finset.sum_eq_zero fun p' hp' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    have hp00 : alignedTwo.recvRank 0 0 = 0 := by decide
    rw [hp00] at hp'; exact False.elim (Nat.not_lt_zero _ hp')
  rw [hp0, hr0] at h00
  norm_num at h00

-- Many-to-one Hospitals–Residents: full hospitals change sets (`card < quota` tight),
-- while under-subscribed hospital `2` always receives `{3}`.
private def ruralMarket : ManyToOneInstance 4 3 where
  resPref := ![[0], [0, 1], [1, 0], [1, 2]]
  hospPref := ![[2, 0, 1], [1, 2, 3], [3, 0, 1, 2]]
  quota := ![2, 1, 2]

private def ruralResOptimal : ManyToOneMatching 4 3 where
  hospital := ![some 0, some 0, some 1, some 2]

private def ruralHospOptimal : ManyToOneMatching 4 3 where
  hospital := ![some 0, some 1, some 0, some 2]

example :
    ruralMarket.IsStable ruralResOptimal ∧
    ruralMarket.IsStable ruralHospOptimal ∧
    ruralResOptimal.residents 0 = {0, 1} ∧
    ruralHospOptimal.residents 0 = {0, 2} ∧
    ruralResOptimal.residents 0 ≠ ruralHospOptimal.residents 0 := by
  decide

example (M : ManyToOneMatching 4 3) (hM : ruralMarket.IsStable M) :
    M.residents 2 = {3} := by
  have hres : ruralMarket.IsStable ruralResOptimal := by decide
  have hlt : (ruralResOptimal.residents 2).card < ruralMarket.quota 2 := by decide
  have hset : ruralResOptimal.residents 2 = {3} := by decide
  exact (ruralMarket.residents_eq_of_card_lt_quota hres hM hlt).symm.trans hset

-- Gale–Shapley 4-agent Stable Roommates nonexistence and TTC weak pre-trade manipulation.
private def roommatesRank : Fin 4 → Fin 4 → Nat
  | 0 => ![3, 0, 1, 2]
  | 1 => ![1, 3, 0, 2]
  | 2 => ![0, 1, 3, 2]
  | 3 => ![0, 1, 2, 3]

example :
    (¬ ∃ μ : Equiv.Perm (Fin 4),
      (∀ i : Fin 4, μ i ≠ i ∧ μ (μ i) = i) ∧
      ∀ i j : Fin 4, i ≠ j →
        ¬ (roommatesRank i j < roommatesRank i (μ i) ∧
           roommatesRank j i < roommatesRank j (μ j))) ∧
    (∀ i : Fin 3, weakPreTradeInstance.ttc i = (![1, 0, 2] : Fin 3 → Fin 3) i) ∧
    (∀ i : Fin 3,
      weakPreTradeInstance.preTradeTTC (Equiv.swap 0 2) i = (![1, 2, 0] : Fin 3 → Fin 3) i) := by
  decide

end Extensions

section IncompleteAndIncentives

open Cslib.Algorithms.Lean.StableMatching

-- Non-IR matching is outside the core.
example :
    let I : IncompleteInstance 1 1 := ⟨fun _ => [0], fun _ => []⟩
    let μ : PartialMatching 1 1 := PartialMatching.ofInjOn (fun _ => some 0) (fun p q _ _ _ =>
      Subsingleton.elim p q)
    ¬ I.InCore μ := by
  intro I μ hcore
  exact List.not_mem_nil ((I.isStable_iff_inCore μ).2 hcore |>.1 0 0 rfl).2

-- Duplicate preference list (`[0, 0, 1]`), unequal-sided lattice `⊥ ≠ ⊤`, truncation witness,
-- Gale–Sotomayor comparative statics, incomplete-list Rural Hospitals, non-IR pair, empty lists.
private def unequalMarket : IncompleteInstance 3 2 where
  propPref | 0 => [0, 0, 1] | 1 => [1, 0] | 2 => []
  recvPref | 0 => [1, 0] | 1 => [0, 1]

private def baseMarket : IncompleteInstance 2 2 where
  propPref | 0 => [0, 1] | 1 => [0, 1]
  recvPref | 0 => [0, 1] | 1 => [0, 1]

private def enlargedMarket : IncompleteInstance 2 3 where
  propPref | 0 => [2, 0, 1] | 1 => [0, 1]
  recvPref | 0 => [0, 1] | 1 => [0, 1] | 2 => [0]

private def twoStable : IncompleteInstance 3 2 where
  propPref := ![[0, 1], [1, 0], [0]]
  recvPref := ![[1, 0, 2], [0, 1]]

private def rural : IncompleteInstance 2 2 where
  propPref := ![[0], [0]]
  recvPref := ![[0, 1], [0, 1]]

private def lonely : IncompleteInstance 2 1 where
  propPref := ![[], []]
  recvPref := ![[]]

example :
    unequalMarket.deferredAcceptance 0 = some 0 ∧
    unequalMarket.deferredAcceptance 2 = none ∧
    unequalMarket.receiverDeferredAcceptance 0 = some 1 ∧
    (let I := PartialMatchingMechanism.truncationWitness 2 2 (by omega) (by omega)
     I.deferredAcceptance.symm 0 = some 0 ∧
     (I.updateRecvPref 0 [1]).deferredAcceptance.symm 0 = some 1 ∧
     I.recvRank 0 (some 1) < I.recvRank 0 (some 0)) ∧
    enlargedMarket.deferredAcceptance 0 = some 2 ∧
    enlargedMarket.deferredAcceptance 1 = some 0 ∧
    baseMarket.deferredAcceptance 0 = some 0 ∧
    baseMarket.deferredAcceptance 1 = some 1 ∧
    enlargedMarket.deferredAcceptance.symm 1 = none ∧
    (fun p => twoStable.deferredAcceptance p) = ![some 0, some 1, none] ∧
    (fun p => twoStable.receiverDeferredAcceptance p) = ![some 1, some 0, none] ∧
    twoStable.IsIndividuallyRational ⊥ ∧ twoStable.IsBlockingPair ⊥ 0 0 ∧ ¬ twoStable.IsStable ⊥ ∧
    (fun p => rural.deferredAcceptance p) = ![some 0, none] ∧
    ¬ rural.IsIndividuallyRational (PartialMatching.ofInjOn ![some 0, some 1] (by decide)) ∧
    (fun p => lonely.deferredAcceptance p) = (fun _ => none) ∧
    (fun p => MatchingMechanism.rothInstance.toIncompleteInstance.deferredAcceptance p) =
      fun p => some (MatchingMechanism.rothInstance.deferredAcceptance p) := by
  decide

example :
    let bot : unequalMarket.Stable := ⊥
    let top : unequalMarket.Stable := ⊤
    bot ≠ top := by
  intro bot top h
  have h0 : bot.val 0 = top.val 0 := congrArg (fun x => x.val 0) h
  revert h0; decide

example (ν : PartialMatching 2 1) (hν : lonely.IsStable ν) : ν = ⊥ := by
  refine PEquiv.ext fun p => ?_
  cases hp : ν p with
  | none => rfl
  | some r =>
    have h : ∀ (p : Fin 2) (r : Fin 1), r ∉ lonely.propPref p := by decide
    exact absurd (hν.1 p r hp).1 (h p r)

end IncompleteAndIncentives

/-! ### Executable polynomial-time regression checks (`n = 4`, `n = 20`) -/

section PerfRegression

open Cslib.Algorithms.Lean.StableMatching

private def conflictMarket (n : ℕ) : Instance n :=
  ⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _⟩

private def checkConflict (n : ℕ) : Bool × ℕ :=
  let I := conflictMarket n
  let μ := I.deferredAcceptance
  let ν := I.receiverDeferredAcceptance
  ((List.finRange n).all (fun p => μ p == p && ν p == p), I.proposals)

/-- info: ((true, 10), true, 210) -/
#guard_msgs in
#eval (checkConflict 4, checkConflict 20)

end PerfRegression

end CslibFrontierTests.StableMatching
