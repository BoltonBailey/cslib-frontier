/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.CoherentRouting

/-!
# Placing a coherently routed query

The public query may occupy any subset of a device's wires, in any order. Treat the other
device wires and the external reference as one retained register when applying the
routing identity. This identifies the public action with the device's placed XOR gate.

## Main results

* `place_with_reference` identifies the reindexed matrix for an arbitrary gate.
* `placedPrepareMatrix_isometry` verifies scratch initialization on the chosen layout.
* `routed_density_place` transfers the query identity to the whole device and its reference.
-/

@[expose] public noncomputable section

namespace Cslib.Quantum.CoherentRouting

open Cslib.Quantum Matrix
open scoped Kronecker

variable {a b m p : ℕ} {κ : Type*}

/-- Wires outside the public query, together with the external reference. -/
abbrev Retained {k : ℕ} (e : Fin k ↪ Fin m) (κ : Type*) :=
  ({j // ¬∃ i, e i = j} → Bool) × κ

/-- Read the query at the specified wires and retain the rest of the joint state. -/
def publicSplit {k : ℕ} (e : Fin k ↪ Fin m) (κ : Type*) :
    BitString m × κ ≃ BitString k × Retained e κ :=
  (Equiv.prodCongr (splitEquiv e) (Equiv.refl κ)).trans (Equiv.prodAssoc _ _ _)

/-- Read scratch from the first wires and the query from its placement in the original
device wires. The unused original wires and the external reference remain together. -/
def routedSplit (e : Fin (a + b) ↪ Fin m) (p : ℕ) (κ : Type*) :
    BitString ((p + b) + m) × κ ≃ Workspace p a b × Retained e κ :=
  (Equiv.prodCongr (Fin.appendEquiv (p + b) m).symm (Equiv.refl κ)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (publicSplit e κ)).trans (Equiv.prodAssoc _ _ _).symm))

variable [DecidableEq κ]

/-- Move the unselected wires into the reference before applying an arbitrary gate.
This is the same matrix as placing the gate on the selected wires of the device. -/
theorem place_with_reference {k : ℕ} (e : Fin k ↪ Fin m) (U : Gate k) :
    ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Retained e κ) _ ℂ)).submatrix
      (publicSplit e κ) (publicSplit e κ) =
      (place e U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [submatrix_apply, publicSplit, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply,
    place_apply, Prod.mk.injEq,
    funext_iff, Subtype.forall]
  split_ifs <;> simp_all

/-- Scratch initialization for a device with embedded query wires. -/
def placedPrepareMatrix (e : Fin (a + b) ↪ Fin m) (p : ℕ) (κ : Type*) [DecidableEq κ] :
    Matrix (BitString ((p + b) + m) × κ) (BitString m × κ) ℂ :=
  (prepareMatrix p a b (Retained e κ)).submatrix (routedSplit e p κ) (publicSplit e κ)

variable [Fintype κ]

/-- Placed initialization preserves density matrices of the original device and reference. -/
theorem placedPrepareMatrix_isometry (e : Fin (a + b) ↪ Fin m) (p : ℕ) :
    (placedPrepareMatrix e p κ)ᴴ * placedPrepareMatrix e p κ = 1 := by
  rw [placedPrepareMatrix, conjTranspose_submatrix, submatrix_mul_equiv,
    prepareMatrix_isometry, submatrix_one_equiv]

/-- If a product of routing stages performs one public query and restores scratch, then it
implements the corresponding native placed gate on any joint density matrix. This includes
density operators entangled with the unselected device wires and the external reference. -/
theorem routed_density_place (e : Fin (a + b) ↪ Fin m) (f : BitString a → BitString b)
    (U : Matrix (Workspace p a b × Retained e κ) (Workspace p a b × Retained e κ) ℂ)
    (h : U * prepareMatrix p a b (Retained e κ) =
      prepareMatrix p a b (Retained e κ) * queryMatrix f)
    (ρ : Matrix (BitString m × κ) (BitString m × κ) ℂ) :
    densityConj (U.submatrix (routedSplit e p κ) (routedSplit e p κ))
        (densityConj (placedPrepareMatrix e p κ) ρ) =
      densityConj (placedPrepareMatrix e p κ)
        (densityConj ((place e (xorGate f) : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) ρ) := by
  have h' := congrArg (fun A => A.submatrix (routedSplit e p κ) (publicSplit e κ)) h
  rw [← submatrix_mul_equiv _ _ _ (routedSplit e p κ) (publicSplit e κ),
    ← submatrix_mul_equiv _ _ _ (publicSplit e κ) (publicSplit e κ),
    queryMatrix, place_with_reference] at h'
  rw [← densityConj_mul, placedPrepareMatrix, h', densityConj_mul]

end Cslib.Quantum.CoherentRouting
