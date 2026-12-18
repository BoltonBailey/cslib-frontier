/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch

/-!
# Enumerating private jobs by vertices and addresses

`privateWeight_univ` and `privateWeight_ofFn` factor the weight of a job list over the
vertices or addresses that produced it. Equal job strings still contribute independent
factors. Neither enumeration needs the controller bound on the number of jobs.
-/

public section

namespace Turing.SignedReplay.PrivateBatch

/-- Private choices for different occurrences are independent, even for repeated jobs. -/
private theorem privateWeight_eq_prod_singleton (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (jobs : List (List Bool)) :
    privateWeight n d jobs = (jobs.map fun j => privateWeight n d [j]).prod := by
  simp [privateWeight]

/-- One private job per vertex contributes the product of the singleton counts. -/
theorem privateWeight_univ {V : Type*} [Fintype V] (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : V → List Bool) :
    privateWeight n d (Finset.univ.toList.map job) = ∏ v, privateWeight n d [job v] := by
  rw [privateWeight_eq_prod_singleton, List.map_map, Finset.prod_map_toList]
  rfl

/-- In address order the product is indexed by the addresses themselves. -/
theorem privateWeight_ofFn {k : ℕ} (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : Fin k → List Bool) :
    privateWeight n d (List.ofFn job) = ∏ i, privateWeight n d [job i] := by
  rw [privateWeight_eq_prod_singleton, List.map_ofFn, List.prod_ofFn]
  rfl

end Turing.SignedReplay.PrivateBatch
