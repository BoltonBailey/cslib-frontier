/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurfaceSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Native logspace parameters of the AuxPDA circuit compiler

The circuit dimensions are the number of bounded surfaces and the number of balancing rounds.
They can be obtained directly from the read-only input using the logarithmic space window and
polynomial clock used by the LogCFL circuit-family construction.
-/

public section

namespace Cslib.Circuits.Boolean.AuxPDACompiler

open _root_.Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The round count uses the binary width of a positive tree-size bound. -/
theorem compiledRounds_inSpace {α : Type} {enc : α ↪ List Bool} {t budget : α → ℕ}
    (ht : ComputableInSpace t enc encNat budget) :
    ComputableInSpace (fun x => compiledRounds (t x)) enc encNat budget := by
  have hsize := budget_natAdd (budget_natMul (budget_const 4) ht) (budget_const 3)
  have hrounds := budget_natMul (budget_const 6) (budget_comp_linear natSize hsize)
  refine hrounds.of_enc_eq fun x => congrArg encNat ?_
  unfold compiledRounds roundsForSize
  rw [Nat.log2_eq_size_sub_one, Nat.sub_add_cancel (Nat.size_pos.mpr (by omega))]

/-- Compute the circuit dimensions from the encoded input for the compiler's logarithmic window
and polynomial clock, within logarithmic workspace. -/
theorem compiledDimensions_inSpace {α : Type} (enc : α ↪ List Bool)
    (stackSize stateCount tapes spaceFactor timeFactor timeDegree : ℕ) :
    ComputableInSpace
      (fun x =>
        let n := (enc x).length
        (compiledSurfaceCount stackSize stateCount tapes n (spaceFactor * (Nat.log2 n + 1)),
          compiledRounds (timeFactor * (n + 1) ^ timeDegree)))
      enc (encPair encNat encNat) (fun x => Nat.log2 (enc x).length + 1) := by
  have hn := inputLength_inSpace enc
  have hwidth := budget_comp_linear natSize hn
  have hlog := budget_natSucc (budget_natPred hwidth)
  have hspace : ComputableInSpace (fun x => spaceFactor * (Nat.log2 (enc x).length + 1))
      enc encNat (fun x => Nat.log2 (enc x).length + 1) :=
    (budget_natMul (budget_const spaceFactor) hlog).of_enc_eq
      fun x => congrArg encNat (by rw [Nat.log2_eq_size_sub_one])
  have hRadius : (fun x => spaceFactor * (Nat.log2 (enc x).length + 1)) ≼
      (fun x => Nat.log2 (enc x).length + 1) := .of_le_linear spaceFactor 0 fun _ => by simp
  have htime := budget_natMul (budget_const timeFactor)
    (budget_natPow (budget_natSucc hn) timeDegree)
  exact budget_prod (AuxPDA.boundedSurfaceCard_inSpace stackSize (stateCount + 1) tapes hn
    hspace hRadius) (compiledRounds_inSpace htime)

end Cslib.Circuits.Boolean.AuxPDACompiler
