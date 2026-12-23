/-
Copyright (c) 2026 Christian Reitwiessner, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Matthew Doty
-/

module
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import Mathlib.Computability.Ackermann

/-! Computable functions as multi-tape machines: instances beyond primitive recursion, a run of
the finite-label stack program, and the converse direction of the characterization. -/

open Turing Turing.MultiTapeTM Turing.PartrecToTM2

/-- The diagonal of the Ackermann function is not primitive recursive, but it is computed by a
total multi-tape machine. -/
example : ¬Primrec (fun n => ack n n) ∧ IsComputable (fun n => ack n n)
    ((Encodable.encode' ℕ).trans encNat) ((Encodable.encode' ℕ).trans encNat) :=
  ⟨not_primrec_ack_self, (computable₂_ack.comp Computable.id Computable.id).isComputable⟩

/-- The finite-label program of the successor code halts on `[3]` with `[4]` on the main stack. -/
example : halt [4] ∈ TM2.Cfg.mapLabel Subtype.val <$>
    StateTransition.eval (TM2.step (finProgram .succ)) (finInit .succ [3]) := by
  rw [eval_finProgram]
  exact Part.mem_map halt (by simp [ToPartrec.Code.eval])

/-- A native transducer certificate for the binary successor gives Mathlib computability. -/
example : Computable Nat.succ :=
  isComputable_iff_computable.1 computableInTimeAndSpace_succ.isComputable

/-- A concrete Ackermann-defined set is natively recursively enumerable via `isRE_iff_rePred.mpr`,
and the odd naturals `{n : ℕ | Odd n}`—recognized directly by a native binary `MultiTapeTM` built
from a parity transducer and `partialize`—yield `REPred` via `isRE_iff_rePred.mp`. -/
example :
    (2 ∈ {n : ℕ | ack n n = 7} ∧ 0 ∉ {n : ℕ | ack n n = 7}) ∧
    IsRE {n : ℕ | ack n n = 7} ((Encodable.encode' ℕ).trans encNat) ∧
    (3 ∈ {n : ℕ | Odd n} ∧ 2 ∉ {n : ℕ | Odd n} ∧ 0 ∉ {n : ℕ | Odd n}) ∧
    REPred (fun n : ℕ => n ∈ {n : ℕ | Odd n}) := by
  refine ⟨⟨by simp, by simp [ack_zero]⟩,
    isRE_iff_rePred.mpr
      (Primrec.eq.decide.to_comp.comp (computable₂_ack.comp .id .id)
        (Computable.const 7)).computablePred.to_re,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  let evenTest : Transducer Bool (Option Bool) :=
    { q₀ := none
      step
        | none, b => (some b, [])
        | some a, _ => (some a, [])
      final
        | some true => [false]
        | _ => [true]
      length_step_le := fun q _ => by cases q <;> simp
      length_final_le := fun q => by rcases q with _ | _ | _ <;> simp }
  have hrun_some (b : Bool) (l : List Bool) : evenTest.run (some b) l = [!b] := by
    induction l with
    | nil => cases b <;> rfl
    | cons _ _ ih => simpa [evenTest] using ih
  have hodd : IsRE {n : ℕ | Odd n} ((Encodable.encode' ℕ).trans encNat) := by
    refine ⟨0, _, inferInstance, evenTest.toTM.partialize, fun n => ?_⟩
    have hrun : evenTest.run evenTest.q₀ n.bits = encPartial (if Odd n then some [] else none) := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [evenTest]
        · rw [Nat.bit0_bits m hm.ne']
          have heven : ¬Odd (2 * m) := Nat.not_odd_iff_even.mpr (even_two_mul m)
          simp [evenTest, hrun_some, heven]
      · rw [Nat.bit1_bits]
        simp [evenTest, hrun_some]
    have hcomp : evenTest.toTM.Computes (((Encodable.encode' ℕ).trans encNat) n)
        (encPartial (if Odd n then some [] else none)) := by
      simpa [Encodable.encode', hrun] using (evenTest.computesInTimeAndSpace_toTM n.bits).1
    simpa using hcomp.halts_partialize.symm
  exact isRE_iff_rePred.mp hodd
