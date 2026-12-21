/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Support
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Foundations.Data.Finset.BiUnionFinTwo
import Mathlib.Tactic.FinCases

/-!
# Carry chains and their zero cofactors

A carry chain takes the initial carry followed by generate/propagate pairs `(a, b)`, in
increasing significance. Each pair acts on the previous carry `z` by `a || (b && z)`.

[OpenGoat2026CarryChain, §§0–3, 5] records the single-output size (L-meta-107371) and
0xbaylo's two-output construction (L-meta-98342, open-goat/pequalnp-proofs #96877). Here native
circuits have typed wires and may use constants. Inputs and output wiring are free, and every
gate costs one. The two-output construction needs only conjunction and disjunction.

## Main definitions

* `Cslib.Circuits.Boolean.carryChain`: evaluate an `m`-stage carry chain on an initial carry and
  `m` generate/propagate pairs.
* `Cslib.Circuits.Boolean.carryChainAndZero`: pair the final carry with its carry-in-zero cofactor.

## Main results

* `Cslib.Circuits.Boolean.carryChain_le_size` and
  `Cslib.Circuits.Boolean.exists_circuit_carryChain`: the final carry alone takes exactly two
  gates per stage, with the lower bound for any basis of fan-in at most two.
* `Cslib.Circuits.Boolean.exists_circuit_carryChainAndZero`: the final carry and its cofactor at
  initial carry zero share a monotone circuit of size `3 * m - 1` for `0 < m`. The cofactor's
  output has no wire path from the initial carry.

## References

* [OpenGoat, *Exact circuit size 3m - 1 for the alternating AND/OR chain with its zero cofactor,
  and a lower bound proof*, Version 2, 1 December 2026][OpenGoat2026CarryChain]
-/

public section

open Cslib.ForMathlib.Finset (biUnion_univ_fin_two)

namespace Cslib.Circuits.Boolean

/-- Evaluate a carry chain. Input zero is its initial carry, and each successive pair consists
of a generate bit and a propagate bit. -/
@[expose] def carryChain : (m : ℕ) → BitString (2 * m + 1) → Bool
  | 0, x => x 0
  | m + 1, x =>
      x (Fin.natAdd (2 * m + 1) (0 : Fin 2)) ||
        (x (Fin.natAdd (2 * m + 1) (1 : Fin 2)) && carryChain m (x ∘ Fin.castAdd 2))

/-- A zero-stage carry chain returns the initial carry. -/
@[simp] theorem carryChain_zero (x : BitString (2 * 0 + 1)) : carryChain 0 x = x 0 := rfl

/-- Appending a generate/propagate pair applies its carry transfer to the preceding chain. -/
theorem carryChain_succ (m : ℕ) (x : BitString (2 * (m + 1) + 1)) :
    carryChain (m + 1) x =
      (x (Fin.natAdd (2 * m + 1) (0 : Fin 2)) ||
        (x (Fin.natAdd (2 * m + 1) (1 : Fin 2)) && carryChain m (x ∘ Fin.castAdd 2))) := rfl

/-- The final carry together with its cofactor obtained by setting the initial carry to zero. -/
@[expose] def carryChainAndZero (m : ℕ) (x : BitString (2 * m + 1)) : BitString 2 :=
  ![carryChain m x, carryChain m (Function.update x 0 false)]

private theorem carryChain_succ_append (m : ℕ) (x : BitString (2 * m + 1)) (ab : BitString 2) :
    carryChain (m + 1) (Fin.append (m := 2 * m + 1) (n := 2) x ab) =
      (ab 0 || (ab 1 && carryChain m x)) := by
  rw [carryChain_succ, Fin.append_right, Fin.append_right, Fin.append_comp_castAdd]

private theorem carryChain_zero_cofactor_succ (m : ℕ) (x : BitString (2 * (m + 1) + 1)) :
    carryChain (m + 1) (Function.update x 0 false) =
      (x (Fin.natAdd (2 * m + 1) (0 : Fin 2)) ||
        (x (Fin.natAdd (2 * m + 1) (1 : Fin 2)) &&
          carryChain m (Function.update (x ∘ Fin.castAdd 2) 0 false))) := by
  have hprefix : (Function.update x 0 false) ∘ Fin.castAdd 2 =
      Function.update (x ∘ Fin.castAdd 2) 0 false := by
    funext i
    by_cases hi : i = 0
    · subst i
      have hzero : Fin.castAdd 2 (0 : Fin (2 * m + 1)) = 0 := Fin.ext rfl
      simp [Function.comp_apply, hzero]
    · have hne : Fin.castAdd 2 i ≠ 0 := by
        intro h
        exact hi (Fin.ext (congrArg (fun j : Fin (2 * m + 1 + 2) => j.val) h))
      simp [Function.comp_apply, Function.update_of_ne, hi, hne]
  rw [carryChain_succ, hprefix, Function.update_of_ne, Function.update_of_ne]
  all_goals
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one] at he
    lia

private theorem carryChain_all_true (m : ℕ) : carryChain m (fun _ => true) = true := by
  cases m <;> rfl

/-- Each input of the carry chain can change the final carry. -/
theorem essentialAt_carryChain (m : ℕ) (i : Fin (2 * m + 1)) :
    EssentialAt (carryChain m) i := by
  induction m with
  | zero =>
    have hi : i = 0 := Fin.eq_zero (i : Fin 1)
    subst i
    refine ⟨fun _ => false, fun _ => true, fun k hk => ?_, by decide⟩
    exact (hk (Fin.eq_zero (k : Fin 1))).elim
  | succ m ih =>
    induction i using (Fin.addCases (m := 2 * m + 1) (n := 2)) with
    | left i =>
      obtain ⟨x, y, hagree, hchange⟩ := ih i
      let pass : BitString 2 := ![false, true]
      refine ⟨Fin.append (m := 2 * m + 1) x pass, Fin.append (m := 2 * m + 1) y pass, ?_, ?_⟩
      · intro k hk
        induction k using (Fin.addCases (m := 2 * m + 1) (n := 2)) with
        | left k =>
          simpa only [Fin.append_left] using hagree k (fun e => hk (congrArg (Fin.castAdd 2) e))
        | right k => simp only [Fin.append_right]
      · simpa only [carryChain_succ_append, pass, Matrix.cons_val_zero, Matrix.cons_val_one,
          Bool.true_and, Bool.false_or] using hchange
    | right i =>
      let x : BitString (2 * m + 1) := fun _ => true
      let ab : BitString 2 := fun _ => false
      refine ⟨Fin.append (m := 2 * m + 1) x ab,
        Fin.append (m := 2 * m + 1) x (Function.update ab i true), ?_, ?_⟩
      · intro k hk
        induction k using (Fin.addCases (m := 2 * m + 1) (n := 2)) with
        | left k => simp only [Fin.append_left]
        | right k =>
          simp only [Fin.append_right,
            Function.update_of_ne (fun e => hk (congrArg (Fin.natAdd (2 * m + 1)) e))]
      · rw [carryChain_succ_append, carryChain_succ_append, carryChain_all_true]
        fin_cases i <;> decide

/-- Every circuit of fan-in at most two computing the final carry uses at least two gates
per stage, regardless of its signature. -/
theorem carryChain_le_size {σ : Signature} {I : Interpretation σ Bool} {m : ℕ}
    (c : Circuit σ (2 * m + 1) 1) (hfan : c.FanInAtMost 2)
    (hc : c.Computes I (fun x => ![carryChain m x])) : 2 * m ≤ c.size := by
  have h := c.essential_le_size (selected := Finset.univ) hc (fun i _ => ?_) hfan
  · simpa only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub, one_mul, Nat.add_comm 1,
      Nat.add_le_add_iff_right] using h
  · obtain ⟨x, y, hxy, hne⟩ := essentialAt_carryChain m i
    exact ⟨x, y, hxy, fun he => hne (congrFun he 0)⟩

private def carryStep : Circuit Monotone.signature 3 1 :=
  (Circuit.oneGate Monotone.Op.or ![1, 0]).comp
    ((Circuit.oneGate Monotone.Op.and ![2, 0]).append (Circuit.wiring _ ![1]))

private theorem eval_carryStep (x : BitString 3) :
    carryStep.eval Monotone.interpretation x 0 = (x 1 || (x 2 && x 0)) := rfl

private def singleCarryCircuit : (m : ℕ) → Circuit Monotone.signature (2 * m + 1) 1
  | 0 => Circuit.id _ 1
  | m + 1 => carryStep.comp ((singleCarryCircuit m).parallel (Circuit.id _ 2))

private theorem eval_singleCarryCircuit (m : ℕ) (x : BitString (2 * m + 1)) :
    (singleCarryCircuit m).eval Monotone.interpretation x 0 = carryChain m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [singleCarryCircuit, Circuit.eval_comp, eval_carryStep, Circuit.eval_parallel,
      carryChain_succ]
    change (Fin.append _ _ (Fin.natAdd 1 (0 : Fin 2)) ||
        (Fin.append _ _ (Fin.natAdd 1 (1 : Fin 2)) &&
          Fin.append _ _ (Fin.castAdd 2 (0 : Fin 1)))) = _
    rw [Fin.append_left, Fin.append_right, Fin.append_right, ih]
    rfl

private theorem size_singleCarryCircuit (m : ℕ) : (singleCarryCircuit m).size = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [singleCarryCircuit, Circuit.size_comp, Circuit.size_parallel, ih]
    rfl

/-- A chain of length `m` has a monotone circuit with exactly `2 * m` gates. -/
theorem exists_circuit_carryChain (m : ℕ) :
    ∃ c : Circuit Monotone.signature (2 * m + 1) 1,
      c.Computes Monotone.interpretation (fun x => ![carryChain m x]) ∧ c.size = 2 * m := by
  refine ⟨singleCarryCircuit m, ?_, size_singleCarryCircuit m⟩
  intro x
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact eval_singleCarryCircuit m x

private def initialCarryState : Circuit Monotone.signature 3 2 :=
  (Circuit.wiring _ ![1]).append (Circuit.oneGate Monotone.Op.and ![2, 0])

private def carryStateStep : Circuit Monotone.signature 4 2 :=
  (carryStep.comp (Circuit.wiring _ ![0, 2, 3])).append (Circuit.oneGate Monotone.Op.and ![3, 1])

private def finishCarryState : Circuit Monotone.signature 2 2 :=
  (Circuit.oneGate Monotone.Op.or ![0, 1]).append (Circuit.wiring _ ![0])

/-- After `m + 1` stages, retain the zero cofactor and the initial carry propagated through
all the propagate bits. Their disjunction is the actual carry. -/
private def carryState : (m : ℕ) → Circuit Monotone.signature (2 * (m + 1) + 1) 2
  | 0 => initialCarryState
  | m + 1 => carryStateStep.comp ((carryState m).parallel (Circuit.id _ 2))

private theorem eval_carryStateStep (x : BitString 4) :
    carryStateStep.eval Monotone.interpretation x = ![x 2 || (x 3 && x 0), x 3 && x 1] := by
  funext i
  fin_cases i <;> rfl

private theorem eval_carryState (m : ℕ) (x : BitString (2 * (m + 1) + 1)) :
    let state := (carryState m).eval Monotone.interpretation x
    state 0 = carryChain (m + 1) (Function.update x 0 false) ∧
      (state 0 || state 1) = carryChain (m + 1) x := by
  induction m with
  | zero =>
    change x 1 = carryChain 1 (Function.update x 0 false) ∧
      (x 1 || (x 2 && x 0)) = carryChain 1 x
    simp [carryChain]
  | succ m ih =>
    rw [carryState, Circuit.eval_comp, eval_carryStateStep, Circuit.eval_parallel,
      carryChain_zero_cofactor_succ, carryChain_succ (m + 1) x]
    let earlier := x ∘ Fin.castAdd 2
    let a := x (Fin.natAdd (2 * (m + 1) + 1) (0 : Fin 2))
    let b := x (Fin.natAdd (2 * (m + 1) + 1) (1 : Fin 2))
    let state := (carryState m).eval Monotone.interpretation earlier
    change (a || (b && state 0)) =
      (a || (b && carryChain (m + 1) (Function.update earlier 0 false))) ∧
      ((a || (b && state 0)) || (b && state 1)) = (a || (b && carryChain (m + 1) earlier))
    obtain ⟨hz, hf⟩ := ih earlier
    change state 0 = _ at hz
    change (state 0 || state 1) = _ at hf
    exact ⟨by rw [hz], by rw [← hf, Bool.and_or_distrib_left, Bool.or_assoc]⟩

private theorem size_carryState (m : ℕ) : (carryState m).size = 3 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [carryState, Circuit.size_comp, Circuit.size_parallel, ih]
    change 3 * m + 1 + 0 + 3 = 3 * (m + 1) + 1
    lia

private theorem eval_carryStateStep_support {n : ℕ} (x : Fin 4 → Finset (Fin n)) :
    carryStateStep.eval (supportInterpretation Monotone.signature n) x 0 =
      x 2 ∪ (x 3 ∪ x 0) := by
  change (Finset.univ.biUnion ![x 2, Finset.univ.biUnion ![x 3, x 0]]) = _
  simp only [biUnion_univ_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem notMem_eval_carryState_support {n : ℕ} (m : ℕ)
    (x : Fin (2 * (m + 1) + 1) → Finset (Fin n)) (i : Fin n)
    (hx : ∀ k ≠ 0, i ∉ x k) :
    i ∉ (carryState m).eval (supportInterpretation Monotone.signature n) x 0 := by
  induction m with
  | zero => exact hx 1 (by decide)
  | succ m ih =>
    rw [carryState, Circuit.eval_comp, eval_carryStateStep_support, Circuit.eval_parallel]
    let j := 2 * (m + 1) + 1
    change i ∉ x (Fin.natAdd j (0 : Fin 2)) ∪
      (x (Fin.natAdd j (1 : Fin 2)) ∪
        (carryState m).eval (supportInterpretation Monotone.signature n) (x ∘ Fin.castAdd 2) 0)
    simp only [Finset.mem_union, not_or]
    refine ⟨hx _ ?_, hx _ ?_, ih _ (fun k hk => hx _ ?_)⟩
    · intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_zero] at hval
      dsimp [j] at hval
      lia
    · intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_one, Fin.val_zero] at hval
      lia
    · exact fun h => hk (Fin.ext (congrArg (fun z : Fin (j + 2) => z.val) h))

/-- The actual carry and its zero cofactor have a shared monotone circuit with exactly `3 * m - 1`
gates for every positive chain length, as in OpenGoat L-meta-98342. The cofactor output has no
path from input zero. -/
theorem exists_circuit_carryChainAndZero (m : ℕ) (hm : 0 < m) :
    ∃ c : Circuit Monotone.signature (2 * m + 1) 2,
      c.Computes Monotone.interpretation (carryChainAndZero m) ∧ c.size = 3 * m - 1 ∧
        0 ∉ c.outputSupport 1 := by
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ m =>
    refine ⟨finishCarryState.comp (carryState m), ?_, ?_, ?_⟩
    · intro x
      rw [Circuit.eval_comp]
      obtain ⟨hz, hf⟩ := eval_carryState m x
      funext i
      fin_cases i
      · exact hf
      · exact hz
    · rw [Circuit.size_comp, size_carryState]
      change 3 * m + 1 + 1 = 3 * (m + 1) - 1
      lia
    · change 0 ∉ (finishCarryState.comp (carryState m)).eval (supportInterpretation _ _)
        (fun k => {k}) 1
      rw [Circuit.eval_comp]
      exact notMem_eval_carryState_support m _ 0 (fun _ hk =>
        fun h => hk (Finset.mem_singleton.mp h).symm)

end Cslib.Circuits.Boolean
