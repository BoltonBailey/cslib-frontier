/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.IID

/-!
# Block decomposition of independent draws

Splitting `k * m` independent draws from `μ` into `k` consecutive blocks of length `m` via
`Cslib.BitString.block` gives `k` independent draws of `Cslib.Probability.PMF.iid μ m`
(`Cslib.Probability.PMF.iid_map_block`).

## Main results

* `Cslib.Probability.PMF.iid_map_block`: cutting `iid μ (k * m)` into `k` blocks of length `m`
  produces `iid (iid μ m) k`.
-/

public section

namespace Cslib.Probability.PMF

variable {α : Type*}

/-- Splitting `k * m` independent draws from `μ` into `k` blocks of size `m` gives `k`
independent draws of `iid μ m`. -/
theorem iid_map_block (μ : PMF α) (k m : ℕ) :
    (iid μ (k * m)).map (BitString.block (α := α) (m := k) (k := m)) =
      iid (iid μ m) k := by
  ext B
  change ((iid μ (k * m)).map (BitString.blocksEquiv (α := α) (m := k) (k := m))) B = _
  rw [map_equiv_apply, iid_apply, iid_apply]
  have hprod :
      ∏ p : Fin (k * m), μ ((BitString.blocksEquiv (α := α) (m := k) (k := m)).symm B p) =
        ∏ jl : Fin k × Fin m, μ (B jl.1 jl.2) :=
    Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [iid_apply]

end Cslib.Probability.PMF
