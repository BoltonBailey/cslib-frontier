/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Fixed finite families in linear native space

A fixed finite family whose entries are each computed in linear encoded-input space can be
assembled within the same asymptotic space bound. The native tuple constructor retains the
input and sums component bounds; the fixed number of components is absorbed into its constant.
Neither the entries nor their encodings need to be finite or uniformly bounded.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.pi_linear`: assemble a fixed finite family in
  linear
  encoded-input space.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.pi_apply`: project one coordinate of a fixed
  finite
  family in linear encoded-input space.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Assemble a fixed finite family from native linear-space component certificates.
The hidden constant may depend on the fixed index type, never on runtime values. -/
theorem pi_linear {α Index Value : Type} [Fintype Index]
    {input : α ↪ List Bool} {enc : Value ↪ List Bool} {values : α → Index → Value}
    (hvalues : ∀ i, ComputableInSpaceWithOutput (fun a => values a i) input enc
      (fun a => (input a).length)) :
    ComputableInSpaceWithOutput values input (encPi enc) (fun a => (input a).length) := by
  classical
  choose T hT using fun i => (hvalues i).exists_inO
  refine (of_inO (ComputableInOWithOutput.pi hT)).weaken ?_
  exact ⟨Fintype.card Index + 1, fun a => by simp [Nat.add_mul, Nat.mul_add]; omega⟩

/-- Project one coordinate of a fixed finite family in linear encoded-input space. -/
@[fun_prop]
theorem pi_apply {Index Value : Type} [Fintype Index] (enc : Value ↪ List Bool) (i : Index) :
    ComputableInSpaceWithOutput (fun f : Index → Value => f i) (encPi enc) enc
      (fun f => (encPi enc f).length) :=
  of_inO (ComputableInOWithOutput.pi_apply enc i)

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
