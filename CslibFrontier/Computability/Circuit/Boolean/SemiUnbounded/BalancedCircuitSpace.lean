/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib

/-!
# Workspace bounds for the balanced circuit's indices

The exact number of gates and the output gate ID can be computed within the
same asymptotic workspace budget as the surface count and round count.
The result composes with read-only access to the original input.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {enc : α ↪ List Bool} {budget S R : α → ℕ}

/-- The gate count is computed within the supplied workspace for the two binary dimensions. -/
theorem balancedGateCount_inSpace
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget) :
    ComputableInSpace (fun x => balancedGateCount (S x) (R x)) enc encNat budget := by
  have h2 := budget_natMul hS hS
  have h4 := budget_natMul h2 h2
  have h5 := budget_natMul h4 hS
  have h6 := budget_natMul h4 h2
  have hr := budget_natSucc hR
  have hstart : ComputableInSpace (fun _ : α => 1 + 1) enc encNat budget := budget_const _
  unfold balancedGateCount
  apply budget_natSucc
  apply budget_natAdd _ hS
  apply budget_natAdd _ (budget_natMul hR h5)
  apply budget_natAdd _ (budget_natMul hR h5)
  apply budget_natAdd _ (budget_natMul hR h6)
  apply budget_natAdd _ (budget_natMul hR h4)
  apply budget_natAdd _ (budget_natMul hr h4)
  exact budget_natAdd hstart (budget_natMul hr h2)

/-- The circuit's output gate occupies its final index. -/
theorem balancedOutputGate_val (S R : ℕ) :
    (balancedOutputGate S R).val = balancedGateCount S R - 1 := by
  rfl

/-- The output ID is computed within the same workspace as the gate count. -/
theorem balancedOutputGate_inSpace
    (hS : ComputableInSpace S enc encNat budget)
    (hR : ComputableInSpace R enc encNat budget) :
    ComputableInSpace (fun x => (balancedOutputGate (S x) (R x)).val) enc encNat budget := by
  simpa only [balancedOutputGate_val] using budget_natPred (balancedGateCount_inSpace hS hR)

end Cslib.Circuits.Boolean
