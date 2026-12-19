/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Forwarding costs for a shared setup

A call either invokes the private handler or passes through to the setup. Only a
nonempty setup needs a forwarding allowance. The two branches share this allowance.
After child replacement, the dummy simulator already has a positive budget.
Thus authenticated replacement can match the overhead of `GEmulatesWithin.compose`.
The bound counts calls per activation and does not charge for local computation.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Ambient

open Classical in
/-- The worst of the private and forwarding branches, indexed by the setup request type. -/
@[expose] def forwardBound (Q : Type) (b : ℕ) : ℕ :=
  if Nonempty Q then max b 1 else b

/-- The cost of attaching an adversary of budget `a` to a simulator of budget `b`. -/
@[expose] def simBound (Q : Type) (b a : ℕ) : ℕ :=
  a * (forwardBound Q b + 1) + forwardBound Q b

variable {Q : Type} {b : ℕ}

/-- No setup query can occur. -/
@[simp] theorem forwardBound_empty (Q : Type) [IsEmpty Q] (b : ℕ) :
    forwardBound Q b = b := by
  simp [forwardBound]

/-- A live setup needs a single call on the forwarding branch. -/
@[simp] theorem forwardBound_live (Q : Type) [Nonempty Q] (b : ℕ) :
    forwardBound Q b = max b 1 := by simp [forwardBound]

/-- The private branch always has its original budget. -/
theorem le_forwardBound (Q : Type) (b : ℕ) : b ≤ forwardBound Q b := by
  unfold forwardBound
  split <;> simp

/-- A request on the forwarded port witnesses the one-call allowance. -/
theorem one_le_forwardBound (q : Q) (b : ℕ) : 1 ≤ forwardBound Q b := by
  have : Nonempty Q := ⟨q⟩
  rw [forwardBound_live]
  exact le_max_right _ _

/-- Once the simulator can make a call, forwarding needs no additional allowance. -/
theorem forwardBound_pos (Q : Type) (hb : 1 ≤ b) : forwardBound Q b = b := by
  simp [forwardBound, max_eq_left hb]

/-- One extra call always pays for forwarding, even at zero private budget. -/
theorem forwardBound_le_succ (Q : Type) (b : ℕ) : forwardBound Q b ≤ b + 1 := by
  unfold forwardBound
  split
  · exact max_le (Nat.le_succ _) (Nat.le_add_left _ _)
  · exact Nat.le_succ _

/-- Lift any upper bound on the two branches through adversary attachment. -/
theorem simBound_le_of_le {t : ℕ} (a : ℕ) (h : forwardBound Q b ≤ t) :
    simBound Q b a ≤ a * (t + 1) + t :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) h

/-- The pointwise cost stays within the original `gCompSim_isBounded_at` envelope. -/
theorem simBound_le (Q : Type) (b a : ℕ) :
    simBound Q b a ≤ a * (b + 2) + (b + 1) :=
  simBound_le_of_le a (forwardBound_le_succ Q b)

/-- Exposing only the setup branch preserves every positive private call budget. -/
theorem passRight_bound {J K : Type} {I : J → Type} {E : K → Type} {B : Q → Type}
    {D : Machine (I ⊕ₒ B) E} (hD : D.IsBounded b) :
    (passRight D).IsBounded (forwardBound Q b) := by
  refine ⟨hD.1.mono (le_forwardBound Q b), ?_⟩
  rintro (e | q) s
  · exact (hD.2 e s).mono (le_forwardBound Q b)
  · exact (ProbOracleComp.isQueryBounded_run_lift_query (Sum.inr q) s).mono
      (one_le_forwardBound q b)

/-- The setup branch of the attached simulator forwards without activating its private
network. This also covers zero private budget at the empty setup. -/
theorem gCompSim_bound {n : ℕ} {N R U V X Y : Type} {B : Q → Type}
    {D : GlobalAdversary n N R U V B} {A : GlobalAdversary n X Y N R B}
    {k a : ℕ} {C : Finset (Fin n)}
    (hD : (D k C).IsBounded b) (hA : (A k C).IsBounded a) :
    (gCompSim D A k C).IsBounded (simBound Q b a) :=
  hA.comp (passRight_bound hD)

end Cslib.Crypto.Protocols.UC.Ambient
