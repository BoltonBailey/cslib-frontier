/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option

/-!
# Codes of finite control states

The control of a machine is a state `q : Option State`, with `none` once the machine has halted.
Its code `Turing.stateCode q` is its position in the fixed enumeration
`Fintype.equivFin (Option State)`, so the codes are exactly the numbers below
`Fintype.card (Option State)`, and the halting tag has a code of its own. `Turing.stateOfCode`
inverts the code on that range; a client decoding arbitrary numbers chooses its own value outside
it.

## Main definitions

* `Turing.stateCode`: the code of a control state.
* `Turing.stateOfCode`: the control state with a code in range.

## Main results

* `Turing.stateCode_lt`: codes are below `Fintype.card (Option State)`.
* `Turing.stateOfCode_stateCode`, `Turing.stateCode_stateOfCode`: the two maps are inverse.
-/

@[expose] public section

namespace Turing

variable {State : Type*} [Fintype State]

/-- The code of a control state: its position in a fixed enumeration of `Option State`, with a
distinct code for the halting tag `none`. -/
noncomputable def stateCode (q : Option State) : ℕ :=
  (Fintype.equivFin (Option State) q).val

/-- The control state with a code in range: the inverse of `stateCode`. -/
noncomputable def stateOfCode (m : ℕ) (h : m < Fintype.card (Option State)) : Option State :=
  (Fintype.equivFin (Option State)).symm ⟨m, h⟩

/-- The code of a control state is below the number of control states. -/
theorem stateCode_lt (q : Option State) : stateCode q < Fintype.card (Option State) :=
  (Fintype.equivFin (Option State) q).isLt

/-- Distinct control states have distinct codes. -/
theorem stateCode_injective : Function.Injective (stateCode (State := State)) :=
  fun _ _ h => (Fintype.equivFin (Option State)).injective (Fin.ext h)

/-- Decoding the code of a control state gives the state. -/
@[simp] theorem stateOfCode_stateCode (q : Option State) :
    stateOfCode (stateCode q) (stateCode_lt q) = q :=
  (Fintype.equivFin (Option State)).symm_apply_apply q

/-- The code of the control state with a code in range is that code. -/
@[simp] theorem stateCode_stateOfCode (m : ℕ) (h : m < Fintype.card (Option State)) :
    stateCode (stateOfCode m h) = m := by
  simp [stateCode, stateOfCode]

end Turing
