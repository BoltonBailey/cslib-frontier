/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants

/-!
# Truth-table hardness and completeness definitions

Defines polynomial-time `k`-truth-table, bounded truth-table, and unrestricted truth-table
hardness and completeness relative to complexity classes.

## Main definitions

* `Cslib.Complexity.PolyTimeKTruthTableHard`, `Cslib.Complexity.PolyTimeKTruthTableComplete`:
  hardness and completeness under polynomial-time `k`-truth-table reductions.
* `Cslib.Complexity.PolyTimeBTTHard`:
  hardness under polynomial-time bounded truth-table reductions.
* `Cslib.Complexity.PolyTimeTruthTableHard`, `Cslib.Complexity.PolyTimeTruthTableComplete`:
  hardness and completeness under polynomial-time truth-table reductions.
-/

public section

namespace Cslib.Complexity

/-- `B` is hard for `C` under polynomial-time `k`-truth-table reductions. -/
@[expose] def PolyTimeKTruthTableHard (k : ℕ) (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeKTruthTableReducible k enc encB) @C B

/-- `B` is complete for `C` under polynomial-time `k`-truth-table reductions. -/
@[expose] def PolyTimeKTruthTableComplete (k : ℕ) (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc => PolyTimeKTruthTableReducible k enc encB) @C encB B

/-- `B` is hard for `C` under polynomial-time bounded truth-table reductions. -/
@[expose] def PolyTimeBTTHard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeBTTReducible enc encB) @C B

/-- `B` is hard for `C` under polynomial-time truth-table reductions. -/
@[expose] def PolyTimeTruthTableHard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeTruthTableReducible enc encB) @C B

/-- `B` is complete for `C` under polynomial-time truth-table reductions. -/
@[expose] def PolyTimeTruthTableComplete (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc => PolyTimeTruthTableReducible enc encB) @C encB B

end Cslib.Complexity
