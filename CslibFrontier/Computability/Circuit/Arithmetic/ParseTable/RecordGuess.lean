/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Installing a rectangle of six-word parse records

The packed writer places one word at each consecutive address. A processor's certificate
has `k` records of six words each, in the field order used by the parse-record verifier.
The flat array and the rectangle carry the same data, including malformed records.
Installation preserves the rest of memory.

## Main definitions

* `RawCertificate` indexes words by processor, record and field.
* `certificateEquiv` reindexes consecutive words as a rectangle.
* `installCertificate` installs that rectangle at a given base address.

## Main results

* `installCertificate_read` computes a field at its row-major address.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM.GuessFrame

/-- One literal bit string per processor, record and record field. -/
abbrev RawCertificate (p k w : ℕ) := Fin p → Fin k → Fin 6 → BitString w

/-- The rectangle and the flat packer's word array carry precisely the same raw certificates. -/
def certificateEquiv (p k w : ℕ) : (Fin (p * k * 6) → BitString w) ≃ RawCertificate p k w :=
  BitString.blocksEquiv.trans BitString.blocksEquiv

/-- The packed physical memory of a particular rectangular bit certificate. -/
@[expose] def installCertificate {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (z : RawCertificate p k w) : ℕ → ℕ :=
  PackedWords.install mem base ((certificateEquiv p k w).symm z)

/-- Read one of the six fields as the natural number represented by its bits. -/
theorem installCertificate_read {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ) (z : RawCertificate p k w)
    (i : Fin p) (j : Fin k) (f : Fin 6) :
    installCertificate mem base z (base + i.val * (6 * k) + 6 * j.val + f.val) =
      (BitString.equivFin w (z i j f)).val := by
  have offset : base + i.val * (6 * k) + 6 * j.val + f.val =
      base + (finProdFinEquiv (finProdFinEquiv (i, j), f)).val := by
    simp only [finProdFinEquiv_apply_val]
    ring
  rw [offset, installCertificate, PackedWords.install_read]
  change (BitString.equivFin w (certificateEquiv p k w ((certificateEquiv p k w).symm z)
    i j f)).val = _
  rw [Equiv.apply_symm_apply]

/-- The packed certificate writer preserves every caller cell outside its certificate interval. -/
theorem installCertificate_outside {p k w : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (z : RawCertificate p k w) {a : ℕ} (h : a < base ∨ base + p * k * 6 ≤ a) :
    installCertificate mem base z a = mem a :=
  PackedWords.install_outside _ _ _ h

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
