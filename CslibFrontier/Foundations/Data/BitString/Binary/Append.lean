/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Little-endian value of concatenated bit strings

The first word supplies the low bits and the second supplies the high bits.
-/

public section

namespace Cslib.BitString

/-- Appending a high word shifts it past the low word in little-endian numbering. -/
theorem val_equivFin_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    (equivFin _ (Fin.append u v)).val =
      (equivFin _ u).val + 2 ^ a * (equivFin _ v).val := by
  rw [← lsbValue_ofFn, List.ofFn_fin_append, lsbValue_append,
    List.length_ofFn, lsbValue_ofFn, lsbValue_ofFn]

end Cslib.BitString
