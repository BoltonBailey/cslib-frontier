/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagCache
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup

/-!
# Reading entries of a circuit DAG family node

A `DagNode.pi` appends the codes of a family on shared inputs. Given prefix sums, binary
search finds the member containing a requested gate, output or argument slot. A lookup
then needs only that member's code. The gate prefix determines the relocation in all three
cases, even when output or argument counts were used for the search.

## Main definitions

* `DagCodeFamily.lookup` uses `Cslib.Algorithms.Lean.locateBlock` to select a member.
* `DagCodeFamily.gateAt`, `outAt` and `argAt` read one entry without building the whole code.

## Main results

* `gateAt_eq`, `outAt_eq` and `argAt_eq` identify the results with indexing the appended
  code, including out-of-range positions and families with empty members.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Algorithms.Lean

namespace DagCodeFamily

open Circuit

/-- Read position `i` from `k` blocks. The callback receives the block and the local index. -/
@[expose] def lookup {α : Type*} (pref : ℕ → ℕ) (k i : ℕ) (read : ℕ → ℕ → Option α) :
    Option α :=
  if i < pref k then
    let j := locateBlock pref k i
    read j (i - pref j)
  else none

private theorem lookup_eq {α : Type*} {pref : ℕ → ℕ} {k i : ℕ} {read : ℕ → ℕ → Option α}
    {entry : Option α} (h₀ : pref 0 = 0)
    (spec : (∀ j, j < k → pref j ≤ i → i < pref (j + 1) → entry = read j (i - pref j)) ∧
      (pref k ≤ i → entry = none)) :
    lookup pref k i read = entry := by
  unfold lookup
  split_ifs with hi
  · obtain ⟨hj, hl, hr⟩ := locateBlock_spec hi (by omega)
    exact (spec.1 _ hj hl hr).symm
  · exact (spec.2 (le_of_not_gt hi)).symm

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] (fam : F) (n k i : ℕ)

/-- Gate `i` in the family code, with argument wires in the combined numbering. -/
@[expose] def gateAt : Option (Op × List ℕ) :=
  lookup (memberSizeSum fam) k i fun j offset =>
    (member fam j).1[offset]?.map fun x => (x.1, x.2.map (shiftCodeWire n (memberSizeSum fam j)))

/-- The wire of output `i` in the family code. -/
@[expose] def outAt : Option ℕ :=
  lookup (memberOutputSum fam) k i fun j offset =>
    (member fam j).2[offset]?.map (shiftCodeWire n (memberSizeSum fam j))

/-- The gate number and local argument number of slot `i` in the family code. -/
@[expose] def argAt : Option (ℕ × ℕ) :=
  lookup (memberAritySum fam) k i fun j offset =>
    (argSlots (member fam j).1)[offset]?.map (Prod.map (· + memberSizeSum fam j) _root_.id)

local notation "codes" => (List.map (member fam) (List.range k))

private theorem gatePrefix : IsCodePrefix codes Prod.fst (memberSizeSum fam) := by
  rw [funext (DagCodeFamilySums.memberSizeSum_eq fam)]
  exact isCodePrefix_range (member fam) k Prod.fst

/-- Gate descent agrees with indexing the explicit family code. -/
theorem gateAt_eq : gateAt fam n k i = (appendCodes n codes).1[i]? := by
  unfold gateAt
  apply lookup_eq (gatePrefix fam k).zero
  simpa using getElem?_appendCodes_fst n (gatePrefix fam k) i

/-- Output descent agrees with indexing the explicit family code. -/
theorem outAt_eq : outAt fam n k i = (appendCodes n codes).2[i]? := by
  have hp : IsCodePrefix codes Prod.snd (memberOutputSum fam) := by
    rw [funext (DagCodeFamilySums.memberOutputSum_eq fam)]
    exact isCodePrefix_range (member fam) k Prod.snd
  unfold outAt
  apply lookup_eq hp.zero
  simpa using getElem?_appendCodes_snd n (gatePrefix fam k) hp i

/-- Argument descent shifts the gate index while preserving the argument number. -/
theorem argAt_eq : argAt fam k i = (argSlots (appendCodes n codes).1)[i]? := by
  have hp : IsCodePrefix codes (fun c => argSlots c.1) (memberAritySum fam) := by
    rw [funext (DagCodeFamilySums.memberAritySum_eq fam)]
    simpa only [length_argSlots] using! isCodePrefix_range (member fam) k (fun c => argSlots c.1)
  unfold argAt
  apply lookup_eq hp.zero
  simpa using getElem?_argSlots_appendCodes n (gatePrefix fam k) hp i

end DagCodeFamily

end Cslib.Circuits.Boolean
