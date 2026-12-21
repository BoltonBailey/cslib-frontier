/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Little-endian arithmetic on words over `ZMod 2`

The index of a sum is the bitwise XOR of the indices. The zero word has index zero.
-/

public section

namespace Cslib.BitString

/-- Adding field-valued words takes the bitwise XOR of their little-endian indices. -/
theorem val_zmodEquivFin_add {k : ℕ} (t u : Fin k → ZMod 2) :
    (zmodEquivFin k (t + u)).val =
      (zmodEquivFin k t).val ^^^ (zmodEquivFin k u).val := by
  have h : (fun i => bitEquiv ((t + u) i)) = (fun i => bitEquiv (t i)) + fun i => bitEquiv (u i) :=
    funext fun i => bitEquiv.map_add _ _
  exact (congrArg (fun z => (equivFin k z).val) h).trans (val_equivFin_add _ _)

/-- The zero word has index zero, including at width zero. -/
theorem val_zmodEquivFin_zero (k : ℕ) : (zmodEquivFin k 0).val = 0 :=
  val_equivFin_false k

end Cslib.BitString
