/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSortForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArenaForms
import Mathlib.Tactic.FinCases

/-!
# Register columns for ordered motif assembly

The ordered scan constructs the sorted arc table, caches the keys and scatters
the original ordinals. The descriptor pass then reads that ordering and the
widths from memory.

## Main results

* `graphAdmissionBank` derives the initial register columns for both descriptor
  assembly and admission, including the payload and shape pointers.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression ShrinkVertexStep

variable {α : Type*} {A : Subsemiring (α → ℕ)}

/-- The registers for both arc scans, the sort, scatter and descriptor pass
depend on the lane count but require no expression for its logarithm. -/
private theorem pieceBank (k j : ℕ) (mem : α → ℕ → ℕ)
    {T : α → Tables} {n r base wb : α → ℕ}
    (hg : GraphData (A := A) T) (hn : Word A n) (lanes : Word A fun x => 2 ^ r x)
    (hb : Word A base) (hw : Word A wb) :
    Columns A fun x => (NativePieceTable.initial k (T x) (n x) j (r x)
      (base x) (wb x) (mem x)).regs := by
  have span : Word A fun x => 2 ^ shrinkBits j (r x) := by
    simp only [shrinkBits, pow_add]
    exact (Word.literal _).mul ((Word.literal _).mul ((Word.literal _).mul lanes))
  have src : Word A fun x => arcCount (n x) j (r x) :=
    (hn.mul (Word.literal _)).mul span
  have dst : Word A fun x => bundleCount (n x) j (r x) :=
    ((hn.mul (Word.literal _)).mul (Word.literal _)).mul lanes
  have pair := (Word.literal 2).mul src
  have table := (hb.add pair).add dst
  have cache := table.add pair
  have order := cache.add src
  have scan := arcBank j mem hg.colors hg.offsets hg.targets hg.shifts lanes
    (Word.literal 0) src hb
  have keys := arcBank j mem hg.colors hg.offsets hg.targets hg.shifts lanes
    (Word.literal 0) src cache
  dsimp only [NativePieceTable.initial, NativeOrdered.initial, Data.banks]
  refine Columns.append (Columns.append (Columns.append (sortBank k src dst hb scan) keys) ?_) ?_
  · intro i
    fin_cases i <;> first
      | exact Word.literal _
      | exact table
      | exact cache
      | exact src
      | exact order
  · intro i
    fin_cases i <;> first
      | exact Word.literal _
      | exact hw
      | exact dst
      | exact order
      | exact order.add src

/-- Compose the descriptor pass with the admission registers at the addresses
allocated by the shrinking arena. Memory contents may vary freely. -/
theorem graphAdmissionBank {K : Type} (S : ShrinkGrid K) (k j out : ℕ)
    (mem : α → ℕ → ℕ) {T : α → Tables} {n r base wb guesses shapes : α → ℕ}
    (hg : GraphData (A := A) T) (hn : Word A n) (lanes : Word A fun x => 2 ^ r x)
    (hb : Word A base) (hw : Word A wb) (hguess : Word A guesses) (hshape : Word A shapes) :
    Columns A fun x =>
      let a := arena (n x) j (r x) out (base x)
      let layout : NativePayloadLevel.Tables :=
        ⟨a.desc, guesses x, shapes x, a.desc + a.motifs * 4⟩
      ((NativePieceTable.initial k (T x) (n x) j (r x) (base x) (wb x) (mem x)).banks
        (NativeGraphAdmission.regs S a.motifs layout)).regs := by
  have a := arenaData j out (r := r) (n := n) (hn.mul lanes) hb
  have count : Word A _ := a.motifs
  have desc : Word A _ := a.desc
  have widths := desc.add (count.mul (Word.literal 4))
  refine Columns.append (pieceBank k j mem hg hn lanes hb hw) ?_
  intro i
  by_cases inside : i.val - 38 < 11
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte]
    generalize (⟨i.val - 38, inside⟩ : Fin 11) = col
    fin_cases col <;> first
      | exact Word.literal _
      | exact count
      | exact desc
      | exact widths
      | exact hguess
      | exact hshape
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte]
    exact Word.literal _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
