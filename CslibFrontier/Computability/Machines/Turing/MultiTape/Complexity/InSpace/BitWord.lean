/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordMachines

/-!
# Bit words within a fixed workspace budget

Budget-preserving `fun_prop` rules for words of bits held in registers: prepending a bit, a test of
every bit, the binary counter `Cslib.BitString.increment`, the word that repeats a bit to a width
given in unary, the value of a word and a unary number in binary (bit-word concatenation
`budget_bitsAppend` is re-exported from `InSpace.FunPropFinite`). Each costs space linear in its
arguments, which the caller's certificates already pay for, so a body of
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith` or
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWith` that steps a counter or compares stored
words is
composed by `space` without a hand-written certificate. Stored words are compared by
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_decideEq`.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_bitsCons`: prepending a bit to a bit word.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_bitsAll`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_bitsIncrement`: a test of every bit, such
  as the
  overflow test, and the successor of a binary counter.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_bitsReplicate`: the word that repeats a
  bit, such
  as the words of zeros and of ones.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_ofBits`: the value of a word.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_unaryToNat`: a unary number in binary.
-/

namespace Turing.MultiTapeTM

public section

namespace ComputableInSpaceWithOutput

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- Prepending a bit to a bit word, within the budget. -/
@[fun_prop]
theorem budget_bitsCons {b : α → Bool} {l : α → List Bool}
    (hb : ComputableInSpaceWithOutput b encIn encBool Bs)
      (hl : ComputableInSpaceWithOutput l encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => b x :: l x) encIn encBits Bs :=
  budget_bitsAppend (hb.of_enc_eq fun _ => rfl) hl

/-- Whether every bit of a word satisfies `p`, within the budget. With `p := id` this is the
overflow test of a binary counter. -/
@[fun_prop]
theorem budget_bitsAll (p : Bool → Bool) {l : α → List Bool}
    (hl : ComputableInSpaceWithOutput l encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).all p) encIn encBool Bs :=
  budget_comp_linear (((ComputableInLogSpace.bitsAll p).inSpace_of_length_log
    ⟨1, fun _ => by simp⟩).mono_le fun _ => Nat.log2_le_self _) hl

/-- The successor of a binary counter, least significant bit first, within the budget. -/
@[fun_prop]
theorem budget_bitsIncrement {l : α → List Bool}
    (hl : ComputableInSpaceWithOutput l encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => Cslib.BitString.increment (l x)) encIn encBits Bs :=
  budget_comp_linear (of_inO ComputableInDegree.increment.inO_one) hl

/-- The word that repeats a fixed bit, of a width given in unary, within the budget. -/
@[fun_prop]
theorem budget_bitsReplicate (b : Bool) {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encUnary Bs) :
    ComputableInSpaceWithOutput (fun x => List.replicate (n x) b) encIn encBits Bs :=
  budget_comp_linear (of_inO (ComputableInDegree.of_transducer (encIn := encUnary)
    (encMid := encBits) (f := fun n : ℕ => List.replicate n b)
    (Internal.WordMachines.mapT fun _ => b) fun n => by
      rw [show (Internal.WordMachines.mapT fun _ => b).q₀ = () from rfl,
        Internal.WordMachines.mapT_run, encUnary_apply, List.map_replicate]
      rfl).inO_one) hn

/-- The value of a word, least significant bit first, within the budget. -/
@[fun_prop]
theorem budget_ofBits {l : α → List Bool} (hl : ComputableInSpaceWithOutput l encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => ofBits (l x)) encIn encNat Bs :=
  budget_comp_linear (of_inO ComputableInOWithOutput.bitsToNat) hl

/-- A number given in unary, in binary, within the budget. -/
@[fun_prop]
theorem budget_unaryToNat {n : α → ℕ} (hn : ComputableInSpaceWithOutput n encIn encUnary Bs) :
    ComputableInSpaceWithOutput n encIn encNat Bs :=
  budget_comp_linear (g := fun m : ℕ => m)
    ((of_inO ComputableInOWithOutput.unaryToNat).mono_le fun m => by
      rw [encUnary_apply, List.length_replicate]) hn

end ComputableInSpaceWithOutput

end

end Turing.MultiTapeTM
