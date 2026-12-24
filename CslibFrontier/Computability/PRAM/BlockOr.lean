/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec
public import CslibFrontier.Computability.PRAM.Block
import CslibFrontier.Computability.PRAM.OrReduction
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# OR of computed or stored flags

## Main results

`reduceFlags_spec` evaluates one bit expression per lane, pads with zeroes
and reduces the flags in place. Its bound includes the per-lane evaluations.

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

/-- Evaluate one flag per lane in one snapshot, padding any unused lanes
with zeroes. Flags past the end of scratch are ignored. -/
def reduceFlags (scratch : Block (2 ^ exponent) M) (code : Fin n → Expr) : Program P :=
  let padded (i : Fin (2 ^ exponent)) := if h : i.val < n then code ⟨i.val, h⟩ else .literal 0
  (Program.stage (scratch.write padded)).seq (orReduce exponent scratch)

/-- One parallel store of the expressions followed by the in-place OR.
Each padding lane needs just a literal zero. -/
@[expose] def reduceFlagsLimit (M e steps registers : ℕ) : Usage :=
  let time := max steps 1
  let emit : Usage :=
    ⟨time + 3, 1 + 2 ^ e * (time + 2), M + 2 ^ e * (max registers 1 + 1)⟩
  emit.thenDo ⟨8 * e, 7 * (2 ^ e - 1) + e, M + 3 * (2 ^ e / 2)⟩

/-- The first scratch word is the OR of the supplied bits. Only scratch
changes. All expressions read the original memory, even on overlap. -/
theorem reduceFlags_spec (scratch : Block (2 ^ exponent) M)
    (lanes : 2 ^ exponent ≤ P) (size : n ≤ 2 ^ exponent) (memory : Memory M w)
    (width : scratch.base + 2 ^ exponent ≤ 2 ^ w)
    {code : Fin n → Expr} {value : Fin n → ℕ} {steps registers : ℕ}
    (eval : ∀ i, Evaluates memory (code i) (value i) steps registers)
    (bits : ∀ i, value i ≤ 1) (rule : WriteRule) :
    let root := scratch.cell ⟨0, Nat.two_pow_pos _⟩
    (reduceFlags scratch code : Program P).FramedSpec rule memory (Set.range scratch.cell)
      (reduceFlagsLimit M exponent steps registers)
      (fun m => (m root).val ≤ 1 ∧ ((m root).val = 1 ↔ ∃ i, value i = 1) ∧
        ((m root).val = 0 ↔ ∀ i, value i = 0)) := by
  let flag (i : Fin (2 ^ exponent)) := if h : i.val < n then value ⟨i.val, h⟩ else 0
  unfold reduceFlags
  refine (scratch.write_spec lanes (fun i => (scratch.cell_bounds i).2.trans_le width)
    (value := flag) (steps := max steps 1) (registers := max registers 1) ?_ rule).seqWithin
      Set.Subset.rfl ?_
  · intro i
    unfold flag
    split
    · exact (eval _).mono (le_max_left ..) (le_max_left ..)
    · exact (Evaluates.literal memory (WordRAM.fits_zero w)).mono
        (le_max_right ..) (le_max_right ..)
  · intro mid stored
    have padded (i : Fin (2 ^ exponent)) : (mid (scratch.cell i)).val ≤ 1 := by
      rw [stored]
      unfold flag
      split
      · exact bits _
      · exact Nat.zero_le _
    refine (orReduce_spec scratch mid ((Nat.div_le_self _ _).trans lanes)
      (fun _ => width) padded rule).map ?_
    rintro m ⟨bit, reduced⟩
    have hit : (m (scratch.cell ⟨0, Nat.two_pow_pos _⟩)).val = 1 ↔ ∃ i, value i = 1 := by
      rw [reduced]
      constructor
      · rintro ⟨i, h⟩
        rw [stored] at h
        unfold flag at h
        split at h
        · exact ⟨_, h⟩
        · contradiction
      · rintro ⟨i, h⟩
        exact ⟨i.castLE size, by simpa [stored, flag, i.isLt] using h⟩
    refine ⟨bit, hit, ?_⟩
    have zero (i) : value i = 0 ↔ value i ≠ 1 := by
      have := bits i
      omega
    simp only [zero, ← not_exists, ← hit]
    omega

/-- Copy the source into scratch and reduce it in place. The copy pads a shorter source
with zeroes and truncates a longer one. Each stage runs at most its first `P` lanes. -/
def blockOr (source : Block n M) (scratch : Block (2 ^ exponent) M) : Program P :=
  reduceFlags scratch fun i => .readAt (source.cell i)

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
  refine (reduceFlags_spec scratch lanes size memory width
    (fun i => Evaluates.readAt memory (source.cell i) (reads i)) bits rule).mono
    Set.Subset.rfl ?_ (fun {_} ok => ok)
  have : exponent < 2 ^ exponent := Nat.lt_two_pow_self
  simp [Usage.le_iff, reduceFlagsLimit]
  omega

end Cslib.PRAM
