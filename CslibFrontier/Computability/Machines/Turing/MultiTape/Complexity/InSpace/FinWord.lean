/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Foundations.Data.BitString.List.FinWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Space bounds for fixed-width finite-index decoding

The decoder checks the binary width and the decoded value. A caller that supplies a fixed
default in range can compute the defaulted value from the same optional decoding certificate.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

open Cslib.BitString

/-- Decode a fixed-width finite index within the budget for its bits and count.
Malformed widths and out-of-range values yield an absent result. -/
theorem decodeFinWord_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} (hcount : ComputableInSpace count enc encNat budget)
    (hbits : ComputableInSpace bits enc encBits budget) :
    ComputableInSpace (fun x => (decodeFinWord (N := count x) (bits x)).map Fin.val)
      enc (encOption encNat) budget := by
  have hvalue : ComputableInSpace (fun x => Cslib.BitString.binaryValue (bits x))
      enc encNat budget :=
    (budget_ofBits (budget_comp_linear bitsReverse hbits)).of_enc_eq fun x =>
      congrArg encNat (by rw [ofBits_eq_lsbValue, lsbValue_eq_binaryValue_reverse,
        List.reverse_reverse])
  have hlength := (inputLength encBits).mono_le fun w => Nat.log2_le_self (encBits w).length
  have hwidth := budget_natEq (budget_comp_linear hlength hbits)
    (budget_comp_linear natSize hcount)
  refine (budget_ite hwidth (budget_ite (budget_natLt hvalue hcount)
    (budget_optionSome hvalue) (budget_const none)) (budget_const none)).of_enc_eq fun x =>
      congrArg (encOption encNat) ?_
  by_cases hw : (bits x).length = (count x).size
  · by_cases hv : Cslib.BitString.binaryValue (bits x) < count x <;>
      simp [decodeFinWord, hw, hv]
  · simp [decodeFinWord, hw]

/-- Use a fixed in-range default with an existing finite-word decoder certificate. -/
theorem decodeFinWord_getD_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} {fallback : ℕ} (hFallback : ∀ x, fallback < count x)
    (hDecode : ComputableInSpace (fun x => (decodeFinWord (N := count x) (bits x)).map Fin.val)
      enc (encOption encNat) budget) :
    ComputableInSpace (fun x =>
      ((decodeFinWord (N := count x) (bits x)).getD ⟨fallback, hFallback x⟩).val)
      enc encNat budget :=
  (budget_optionGetD fallback hDecode).of_enc_eq fun x => congrArg encNat
    (Option.getD_map Fin.val ⟨fallback, hFallback x⟩ (decodeFinWord (bits x))).symm

end Turing.MultiTapeTM.ComputableInSpace
