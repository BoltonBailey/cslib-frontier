/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords

/-!
# Fixed and free boundary cells in a linker diagram

An exterior specification records a fixed bit or a free choice at each input and output.
The pin function supplies the fixed literals. The site embedding places the free choices
and the terminal bits in distinct slots for assignment by a verifier diagram.

## Main definitions

* `ExteriorSpec.pin` combines the input and output pins, with inputs taking precedence.
* `ExteriorSpec.sites` embeds terminal bits and free boundary cells in the diagram.
* `ExteriorSpec.InputPinned`, `ExteriorSpec.OutputPinned`: agreement of an assignment with the
  input pins, and with the output pins away from given cells.

## Main results

* `ExteriorSpec.pin_sites` shows that every placed site is unpinned.
* `ExteriorSpec.pin_output` recovers the prescribed output away from the input cells.
* `ExteriorSpec.pin_of_not_mem` leaves slots outside both images unpinned.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open LinkerWords

/-- The boundary cells of a verifier with `a` inputs and `o` outputs. Each cell is either a
free exterior site (`none`) or pinned to a fixed literal (`some b`). -/
structure ExteriorSpec (a o : ℕ) where
  /-- The treatment of each input boundary cell. -/
  input : Fin a → Option Bool
  /-- The treatment of each output boundary cell. -/
  output : Fin o → Option Bool

namespace ExteriorSpec

variable {a o p n : ℕ} (spec : ExteriorSpec a o)

/-- The free input cells. -/
abbrev FreeInput := {i : Fin a // spec.input i = none}

/-- The free output cells. -/
abbrev FreeOutput := {j : Fin o // spec.output j = none}

/-- An input assignment agrees with every pinned input cell of the spec. -/
abbrev InputPinned (x : BitString a) : Prop :=
  ∀ i, (spec.input i).getD (x i) = x i

/-- An output assignment agrees with every pinned output cell of the spec outside the range of
`pins`. The cells `pins` are left unchecked: in a verifier diagram they are the linked stream
outputs, whose pins never reach a word. -/
abbrev OutputPinned {k : ℕ} (pins : Fin k → Fin o) (out : BitString o) : Prop :=
  ∀ j, (∀ i, pins i ≠ j) → (spec.output j).getD (out j) = out j

/-- The cell-level pins of a spec placed at the given input and output cells. -/
noncomputable def pin (inCell : Fin a → Slot p n) (outCell : Fin o → Slot p n) :
    Slot p n → Option Bool :=
  Function.extend inCell spec.input (Function.extend outCell spec.output fun _ => none)

theorem pin_input {inCell : Fin a → Slot p n} (outCell : Fin o → Slot p n)
    (hin : Function.Injective inCell) (i : Fin a) :
    spec.pin inCell outCell (inCell i) = spec.input i :=
  hin.extend_apply _ _ i

theorem pin_output {inCell : Fin a → Slot p n} {outCell : Fin o → Slot p n}
    (hout : Function.Injective outCell) (j : Fin o) (hdisj : ∀ i, inCell i ≠ outCell j) :
    spec.pin inCell outCell (outCell j) = spec.output j := by
  rw [pin, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hdisj i hi]
  exact hout.extend_apply _ _ j

theorem pin_of_not_mem {inCell : Fin a → Slot p n} {outCell : Fin o → Slot p n} (s : Slot p n)
    (hin : s ∉ Set.range inCell) (hout : s ∉ Set.range outCell) :
    spec.pin inCell outCell s = none := by
  rw [pin, Function.extend_apply' _ _ _ hin, Function.extend_apply' _ _ _ hout]

/-- The exterior sites: `m` terminal cells followed by the free input and output cells. -/
abbrev Site (m : ℕ) := Fin m ⊕ spec.FreeInput ⊕ spec.FreeOutput

/-- Place the exterior sites at pairwise distinct cells. -/
def sites {m : ℕ} (terminal : Fin m ↪ Slot p n) (inCell : Fin a ↪ Slot p n)
    (outCell : Fin o ↪ Slot p n) (hti : ∀ w i, terminal w ≠ inCell i)
    (hto : ∀ w j, terminal w ≠ outCell j) (hio : ∀ i j, inCell i ≠ outCell j) :
    spec.Site m ↪ Slot p n where
  toFun := Sum.elim terminal (Sum.elim (fun i => inCell i.val) (fun j => outCell j.val))
  inj' := by
    apply terminal.injective.sumElim
    · exact (inCell.injective.comp Subtype.val_injective).sumElim
        (outCell.injective.comp Subtype.val_injective) fun i j => hio i.val j.val
    · rintro w (i | j)
      · exact hti w i.val
      · exact hto w j.val

section Sites

variable {m : ℕ} (terminal : Fin m ↪ Slot p n) (inCell : Fin a ↪ Slot p n)
  (outCell : Fin o ↪ Slot p n) (hti : ∀ w i, terminal w ≠ inCell i)
  (hto : ∀ w j, terminal w ≠ outCell j) (hio : ∀ i j, inCell i ≠ outCell j)

@[simp] theorem sites_terminal (w : Fin m) :
    spec.sites terminal inCell outCell hti hto hio (.inl w) = terminal w := by
  unfold sites
  rfl

@[simp] theorem sites_input (i : spec.FreeInput) :
    spec.sites terminal inCell outCell hti hto hio (.inr (.inl i)) = inCell i.val := by
  unfold sites
  rfl

@[simp] theorem sites_output (j : spec.FreeOutput) :
    spec.sites terminal inCell outCell hti hto hio (.inr (.inr j)) = outCell j.val := by
  unfold sites
  rfl

/-- Every slot selected for an exterior assignment is unpinned. -/
@[simp] theorem pin_sites (s : spec.Site m) :
    spec.pin inCell outCell (spec.sites terminal inCell outCell hti hto hio s) = none := by
  rcases s with w | i | j
  · rw [sites_terminal]
    exact spec.pin_of_not_mem _ (fun ⟨i, e⟩ => hti w i e.symm) (fun ⟨j, e⟩ => hto w j e.symm)
  · rw [sites_input, spec.pin_input _ inCell.injective]
    exact i.property
  · rw [sites_output, spec.pin_output outCell.injective _ (fun i => hio i j.val)]
    exact j.property

end Sites

end ExteriorSpec

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

end
