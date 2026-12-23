/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice

/-!
# Tests and non-vacuity witnesses for `HopcroftPaulValiant`

Verifies:
1. Concrete parameter evaluations and boundary cases for `hpvPebbleBudget`, `hpvBlockWidth`,
   `hpvHorizon`, `hpvParameters`, and `hpvAllowance`.
2. A concrete 4-node Descending NAND-DAG `ComputableInSpaceWithOutput` witness instantiating
   `blackPebblable_descending_hpvPebbleBudget`,
   `computableInSpace_eval_descending_of_hopcroftPaulValiant`, and
   `computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log`.
3. Concrete `MultiTapeTM`, `hpvEvaluator_correct`, `hpvDriver_space_le_div_log`, and
   `DTIME ⊆ DSPACE(t / (log₂ t + 1))` client witnesses (including `ULift.{1}`).
-/

namespace Cslib.Complexity.HopcroftPaulValiantTests

open Cslib.Pebbling _root_.Turing _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM.BlockComputation

/-! ### 1. Concrete parameter evaluations and boundary witnesses -/

example : hpvPebbleBudget 0 10 = 0 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 2 0 = 0 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 2 1 = 0 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 2 2 = 2 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 2 1024 = 1024 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 1 (2 ^ 20) = 629145 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 1 (2 ^ 20) < 2 ^ 20 := by rw [hpvPebbleBudget_eq]; decide

example : hpvPebbleBudget 1 (2 ^ 20) ≤ 1 * (2 * 1 + 10) * (2 ^ 20) / (2 ^ 20).log2 :=
  hpvPebbleBudget_le_div_log2 1 (2 ^ 20)

example :
    hpvPebbleBudget 1 (2 ^ 20) ≤
      2 * 1 * (2 * 1 + 10) * (2 ^ 20 / ((2 ^ 20).log2 + 1)) + 1 * (2 * 1 + 10) :=
  hpvPebbleBudget_le_mul_div 1 (2 ^ 20)

example : hpvBlockWidth 0 = 1 := by simp [hpvBlockWidth_eq]

example : hpvHorizon 0 = 0 := by simp [hpvHorizon_eq, hpvBlockWidth_eq]

example : hpvBlockWidth 1 = 1 ∧ hpvHorizon 1 = 1 := by
  simp [hpvBlockWidth_eq, hpvHorizon_eq]

example : hpvParameters.blockWidth 1024 = 128 := by
  rw [hpvParameters_blockWidth, hpvBlockWidth_eq]
  decide

example : hpvParameters.horizon 1024 = 8 := by
  rw [hpvParameters_horizon, hpvHorizon_eq, hpvBlockWidth_eq]
  decide

example : 1024 ≤ hpvParameters.horizon 1024 * hpvParameters.blockWidth 1024 := by
  rw [hpvParameters_horizon, hpvParameters_blockWidth, hpvHorizon_eq, hpvBlockWidth_eq]
  decide

example : hpvAllowance 2 1 16 4 3 = 53 := by
  simp [hpvAllowance_eq, hpvPebbleBudget_eq]

/-! ### 2. Concrete 4-node Descending NAND-DAG `ComputableInSpaceWithOutput` witness -/

def nandChild (_ : Bool) (i : ℕ) (a : Fin 2) : ℕ :=
  if a = 0 then i - 1 else i - 2

theorem nandChild_lt (p : Bool) (i : ℕ) (hi : 0 < i) (a : Fin 2) :
    nandChild p i a < i := by
  fin_cases a <;> simp [nandChild] <;> omega

def nandGate (_ : Bool) (_ : ℕ) (args : Fin 2 → List Bool) : List Bool :=
  [!((args 0).getD 0 false && (args 1).getD 0 false)]

def nandVal (p : Bool) : ℕ → List Bool
  | 0 => [p]
  | i + 1 => nandGate p (i + 1) fun a => nandVal p (nandChild p (i + 1) a)
termination_by i => i
decreasing_by
  have hlt := nandChild_lt p (i + 1) (by omega) a
  omega

example :
    (Descending.graph (nandChild true)).Adj (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 4) := by
  rw [Descending.graph_adj]
  exact ⟨by decide, ⟨1, by decide⟩, rfl⟩

example : nandVal true 3 = [true] := by
  simp [nandVal, nandGate, nandChild]

example : nandVal false 3 = [false] := by
  simp [nandVal, nandGate, nandChild]

example : BlackPebblable (Descending.graph (nandChild true)) (hpvPebbleBudget 2 4)
    (⟨3, by decide⟩ : Fin 4) :=
  blackPebblable_descending_hpvPebbleBudget (by decide) (by decide) (nandChild_lt true) _

abbrev GateInput := Bool × ℕ × (Fin 2 → List Bool)

noncomputable def encGateInput : GateInput ↪ List Bool :=
  encProd encBool (encProd encNat (encPi encBits))

theorem gateInput_arg_inSpace (a : Fin 2) :
    ComputableInSpaceWithOutput (fun q : GateInput => (q.2.2 a).getD 0 false) encGateInput encBool
      (fun q => (encGateInput q).length) := by
  have hpi : ComputableInSpaceWithOutput (fun q : GateInput => q.2.2 a) encGateInput encBits
      (fun q => (encGateInput q).length) := by
    refine ComputableInSpaceWithOutput.budget_comp
      (ComputableInSpaceWithOutput.of_inO (ComputableInOWithOutput.pi_apply encBits a))
      (ComputableInSpaceWithOutput.snd'
        (ComputableInSpaceWithOutput.snd encBool (encProd encNat (encPi encBits))))
      ⟨1, fun q => ?_⟩
    have hle := (length_le_encProd_right encNat (encPi encBits) q.2).trans
      (length_le_encProd_right encBool (encProd encNat (encPi encBits)) q)
    dsimp only [encGateInput]
    omega
  refine ComputableInSpaceWithOutput.budget_comp (ComputableInSpaceWithOutput.bitsGetD false)
    (ComputableInSpaceWithOutput.budget_prod hpi (ComputableInSpaceWithOutput.budget_const 0))
      ⟨2, fun q => ?_⟩
  have hlen : (q.2.2 a).length ≤ (encGateInput q).length :=
    (length_le_encPi encBits q.2.2 a).trans
      ((length_le_encProd_right encNat (encPi encBits) q.2).trans
        (length_le_encProd_right encBool (encProd encNat (encPi encBits)) q))
  change ((encProd encBits encNat) (q.2.2 a, 0)).length ≤ 2 * ((encGateInput q).length + 1)
  rw [length_encProd, show (encNat 0).length = 0 from rfl]
  change 2 * (q.2.2 a).length + 1 + 0 ≤ 2 * ((encGateInput q).length + 1)
  omega

theorem nandVal_length (p : Bool) (i : ℕ) (hi : i < 4) : (nandVal p i).length ≤ 1 := by
  rcases i with _ | _ | _ | _ | i
  · simp [nandVal]
  · simp [nandVal, nandGate]
  · simp [nandVal, nandGate]
  · simp [nandVal, nandGate]
  · omega

theorem nandChild_inSpace (a : Fin 2) :
    ComputableInSpaceWithOutput (fun q : Bool × ℕ => nandChild q.1 q.2 a)
      (encProd encBool encNat) encNat
      (fun q => (encProd encBool encNat q).length + 0) := by
  fin_cases a
  · exact ComputableInSpaceWithOutput.budget_natPred
      (ComputableInSpaceWithOutput.snd encBool encNat)
  · exact ComputableInSpaceWithOutput.budget_natSub (ComputableInSpaceWithOutput.snd encBool encNat)
      (ComputableInSpaceWithOutput.budget_const 2)

theorem nandGate_inSpace :
    ComputableInSpaceWithOutput (fun q : GateInput => nandGate q.1 q.2.1 q.2.2) encGateInput encBits
      (fun q => (encGateInput q).length + 0) := by
  refine ComputableInSpaceWithOutput.budget_comp
    (f := fun q : GateInput => !((q.2.2 0).getD 0 false && (q.2.2 1).getD 0 false))
    (g := fun b : Bool => [b]) (ComputableInSpaceWithOutput.of_finite (fun b : Bool => [b]))
    (ComputableInSpaceWithOutput.budget_boolNot
      (ComputableInSpaceWithOutput.budget_boolAnd (gateInput_arg_inSpace 0)
        (gateInput_arg_inSpace 1)))
    ⟨1, fun q => ?_⟩
  have hb : (encBool (!((q.2.2 0).getD 0 false && (q.2.2 1).getD 0 false))).length = 1 := by
    cases !((q.2.2 0).getD 0 false && (q.2.2 1).getD 0 false) <;> decide
  dsimp only
  omega

example :
    ComputableInSpaceWithOutput (fun p : Bool => nandVal p 3) encBool encBits
      (fun p => (encBool p).length + 4 ^ 2 +
        hpvPebbleBudget 2 4 * (1 + Nat.log2 4 + 1) + 0 + 1) :=
  computableInSpace_eval_descending_of_hopcroftPaulValiant (α := Bool) (encP := encBool) (d := 2)
    (by decide) (fun _ => 4) (fun _ => 3) (fun _ => by decide) (fun _ => by decide)
    nandChild nandChild_lt nandGate (fun p => [p]) nandVal (fun _ => by simp [nandVal])
    (fun _ i _ _ => by cases i with | zero => omega | succ j => simp [nandVal])
    (fun _ => 1) (fun _ => 0) nandVal_length
    (ComputableInSpaceWithOutput.budget_const 4) (ComputableInSpaceWithOutput.budget_const 3)
    nandChild_inSpace (ComputableInSpaceWithOutput.of_finite (fun p : Bool => [p])) nandGate_inSpace

example :
    ComputableInSpaceWithOutput (fun p : Bool => nandVal p 3) encBool encBits
      (fun p => (encBool p).length + 4 ^ 2 +
        4 / (Nat.log2 4 + 1) * (1 + Nat.log2 4 + 1) + 1 + Nat.log2 4 + 0 + 1) :=
  computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log
    (α := Bool) (encP := encBool) (d := 2)
    (by decide) (fun _ => 4) (fun _ => 3) (fun _ => by decide) (fun _ => by decide)
    nandChild nandChild_lt nandGate (fun p => [p]) nandVal (fun _ => by simp [nandVal])
    (fun _ i _ _ => by cases i with | zero => omega | succ j => simp [nandVal])
    (fun _ => 1) (fun _ => 0) nandVal_length
    (ComputableInSpaceWithOutput.budget_const 4) (ComputableInSpaceWithOutput.budget_const 3)
    nandChild_inSpace (ComputableInSpaceWithOutput.of_finite (fun p : Bool => [p])) nandGate_inSpace

/-! ### 3. Concrete TM evaluator, driver bound, and `DTIME ⊆ DSPACE(t / log₂ t)` witnesses -/

noncomputable def firstBitTM : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ inp _ =>
    { state := none
      output := some (inp.getD false)
      inputTape := 0
      workTapes := Fin.elim0 }

def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := (Fin.eq_zero x).symm

example : ∃ K, (hpvEvaluator firstBitTM unitEquivFinOne).Correct firstBitTM (hpvAllowance 0 K) :=
  hpvEvaluator_correct firstBitTM unitEquivFinOne

example :
    ∃ C, ∀ N x, N ≤ x →
      Driver.space 2 (hpvAllowance 2 1) hpvParameters N (3 * x + 5) ≤
        C * (x / (x.log2 + 1)) + C :=
  hpvDriver_space_le_div_log 2 1 3 5

/-- Parity predicate on bitstrings, used as a concrete linear-time witness for
`DTIME_subset_DSPACE_div_log_via_pebbling`. -/
public def oddOnes (word : List Bool) : Bool :=
  word.foldl (fun b x => b ^^ x) false

theorem oddOnes_mem_DTIME : {word : List Bool | oddOnes word = true} ∈ DTIME encBits id :=
  setOf_mem_DTIME_of_computableInO
    (ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false)
    (fun _ => le_rfl)

/-- Parity lies in `DSPACE(n / (log₂ n + 1))` by the pure-pebbling Hopcroft–Paul–Valiant
simulation. -/
public theorem oddOnes_mem_DSPACE_div_log :
    {word : List Bool | oddOnes word = true} ∈ DSPACE encBits fun n => n / (n.log2 + 1) :=
  DTIME_subset_DSPACE_div_log_via_pebbling encBits id (fun _ => le_rfl) oddOnes_mem_DTIME

example : [true, false, true, true] ∈ {word : List Bool | oddOnes word = true} := by
  simp [oddOnes]

example : [true, true] ∉ {word : List Bool | oddOnes word = true} := by
  simp [oddOnes]

def liftedEncoding : ULift.{1} (List Bool) ↪ List Bool :=
  ⟨ULift.down, ULift.down_injective⟩

example :
    {word : ULift.{1} (List Bool) | oddOnes word.down = true} ∈
      DSPACE liftedEncoding fun n => n / (n.log2 + 1) :=
  DTIME_subset_DSPACE_div_log_via_pebbling liftedEncoding id (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO
      (ComputableInOWithOutput.of_equiv
        (ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false)
        Equiv.ulift)
      (fun _ => le_rfl))

end Cslib.Complexity.HopcroftPaulValiantTests
