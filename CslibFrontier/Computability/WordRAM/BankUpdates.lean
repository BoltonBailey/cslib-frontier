/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Updating a register in a pair of banks

## Main results

* `banks_set_update` writes into a register vector without supplying a memory.
* `banks_set_left` and `banks_set_right` move a register write into its own bank.
-/

public section

namespace Cslib.WordRAM.Data

/-- A write to the first bank leaves the appended registers alone. -/
theorem banks_set_left {r s : ℕ} (x : Data r) (b : Fin s → ℕ) (i : Fin r) (o : ℕ) :
    (x.banks b).set (Fin.castAdd s i) o = (x.set i o).banks b := by
  refine Data.ext (funext <| Fin.addCases (fun j => ?_) (fun j => ?_)) rfl
  · by_cases he : j = i
    · subst j
      simp [Data.banks]
    · simp [Data.banks, he, (Fin.castAdd_injective r s).ne he]
  · simp [Data.banks, (Fin.castAdd_ne_natAdd i j).symm]

/-- A write to an appended register leaves the caller and its memory alone. -/
theorem banks_set_update {r s : ℕ} (x : Data r) (b : Fin s → ℕ) (i : Fin s) (o : ℕ) :
    (x.banks b).set (Fin.natAdd r i) o = x.banks (Function.update b i o) := by
  refine Data.ext (funext <| Fin.addCases (fun j => ?_) (fun j => ?_)) rfl
  · simp [Data.banks, Fin.castAdd_ne_natAdd]
  · by_cases he : j = i
    · subst j
      simp [Data.banks]
    · simp [Data.banks, he, (Fin.natAdd_injective s r).ne he]

/-- Specialize the vector update to a second machine state. -/
theorem banks_set_right {r s : ℕ} (x : Data r) (b : Data s) (i : Fin s) (o : ℕ) :
    (x.banks b.regs).set (Fin.natAdd r i) o = x.banks (b.set i o).regs :=
  banks_set_update x b.regs i o

end Cslib.WordRAM.Data
