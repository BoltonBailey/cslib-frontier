/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification
public import CslibFrontier.Computability.PRAM.Block
import CslibFrontier.Computability.PRAM.OrReduction
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# OR of an arbitrary block of flags

## Main results

`blockOr_spec` gives the OR of the original flags in the first scratch word.
The source can be empty or overlap scratch since the copy reads a single snapshot.
With `2 ^ e` scratch words and processors, `Program.run` records at most `5 + 8 * e`
steps and `12 * 2 ^ e` work under either write rule. These counters measure
execution of the supplied program and exclude code generation and storage.
-/

public section

namespace Cslib.PRAM

open Cslib.WordRAM (Fits)

variable {n M w P exponent : ℕ}

private def copyCode (source : Block n M) (i : Fin (2 ^ exponent)) : Expr :=
  if h : i.val < n then .readAt (source.cell ⟨i.val, h⟩) else .literal 0

/-- Copy the source into scratch and reduce it in place. The copy pads a shorter source
with zeroes and truncates a longer one. Each stage runs at most its first `P` lanes. -/
def blockOr (source : Block n M) (scratch : Block (2 ^ exponent) M) : Program P :=
  .seq (.stage (scratch.write (copyCode source))) (orReduce exponent scratch)

private def copyValue (source : Block n M) (memory : Memory M w) (i : Fin (2 ^ exponent)) : ℕ :=
  if h : i.val < n then (memory (source.cell ⟨i.val, h⟩)).val else 0

private theorem copyCode_eval (source : Block n M) (memory : Memory M w)
    (reads : ∀ j, Fits w (source.cell j).val) (i : Fin (2 ^ exponent)) :
    Evaluates memory (copyCode source i) (copyValue source memory i) 2 1 := by
  unfold copyCode copyValue
  split
  · exact Evaluates.readAt _ _ (reads _)
  · exact (Evaluates.literal memory (WordRAM.fits_zero w)).mono (by decide) le_rfl

/-- The first scratch word is a bit. It is one exactly when a source bit was
one and zero exactly when all source bits were zero. Only scratch may change.
An empty source requires no address, even when its base exceeds the word range. -/
theorem blockOr_spec (source : Block n M) (scratch : Block (2 ^ exponent) M)
    (lanes : 2 ^ exponent ≤ P) (size : n ≤ 2 ^ exponent)
    (memory : Memory M w) (reads : ∀ i, Fits w (source.cell i).val)
    (width : scratch.base + 2 ^ exponent ≤ 2 ^ w)
    (bits : ∀ i, (memory (source.cell i)).val ≤ 1) (rule : WriteRule) :
    let root := scratch.cell ⟨0, Nat.two_pow_pos _⟩
    (blockOr source scratch : Program P).FramedSpec rule memory (Set.range scratch.cell)
      ⟨5 + 8 * exponent, 12 * 2 ^ exponent, M + 2 * 2 ^ exponent⟩
      (fun m => (m root).val ≤ 1 ∧
        ((m root).val = 1 ↔ ∃ i, (memory (source.cell i)).val = 1) ∧
        ((m root).val = 0 ↔ ∀ i, (memory (source.cell i)).val = 0)) := by
  dsimp only
  have copy := scratch.write_spec lanes (fun i => (scratch.cell_bounds i).2.trans_le width)
    (copyCode_eval source memory reads) rule
  unfold blockOr
  refine (copy.seqWithin Set.Subset.rfl (q := orReduce exponent scratch)
    (lq := ⟨8 * exponent, 7 * (2 ^ exponent - 1) + exponent, M + 3 * (2 ^ exponent / 2)⟩)
    ?_).mono Set.Subset.rfl ?_ (fun {_} ok => ok)
  · intro mid stored
    have padded (i : Fin (2 ^ exponent)) : (mid (scratch.cell i)).val ≤ 1 := by
      rw [stored]
      unfold copyValue
      split
      · exact bits _
      · exact Nat.zero_le _
    refine (orReduce_spec scratch mid ((Nat.div_le_self _ 2).trans lanes)
      (fun _ => width) padded rule).map ?_
    rintro m ⟨bit, reduced⟩
    have hit : (m (scratch.cell ⟨0, Nat.two_pow_pos _⟩)).val = 1 ↔
        ∃ i, (memory (source.cell i)).val = 1 := by
      rw [reduced]
      constructor
      · rintro ⟨i, h⟩
        rw [stored] at h
        unfold copyValue at h
        split at h
        · exact ⟨_, h⟩
        · contradiction
      · rintro ⟨i, h⟩
        exact ⟨i.castLE size, by simpa [stored, copyValue, i.isLt] using h⟩
    refine ⟨bit, hit, ?_⟩
    have zero : ∀ i, (memory (source.cell i)).val = 0 ↔ (memory (source.cell i)).val ≠ 1 :=
      fun i => by have := bits i; omega
    simp only [zero, ← not_exists, ← hit]
    omega
  · have : exponent < 2 ^ exponent := Nat.lt_two_pow_self
    simp [Usage.le_iff]
    omega

end Cslib.PRAM
