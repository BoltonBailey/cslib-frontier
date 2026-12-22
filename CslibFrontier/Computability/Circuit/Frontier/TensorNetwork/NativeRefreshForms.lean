/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWorkspace

/-!
# Arithmetic closure of the refresh output addresses

The restored widths and routes occupy consecutive tapes, followed
by the next graph. All three starting addresses can be computed from
the start of the incoming routes and the number of regions.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

/-- For fixed port, restored degree and edge count, the restored tapes and
first free address depend only on the region count and incoming route address.
Neither the suffix length nor the node count has to be available separately. -/
theorem refreshOutputs {α : Type*} {A : Subsemiring (α → ℕ)}
    (p d edges : ℕ) {n suffix routes : α → ℕ} (widths raw : α → ℕ)
    (regions : (fun x => n x * 2 ^ suffix x) ∈ A) (start : routes ∈ A) :
    let work x := workspace (widths x) (routes x) (n x) p (suffix x) d edges (raw x)
    (fun x => (work x).arrays.widths.width) ∈ A ∧
    (fun x => (work x).arrays.routes.route) ∈ A ∧
    (fun x => (work x).arrays.routes.route + n x * 2 ^ p * d * 2 ^ suffix x) ∈ A := by
  intro work
  have literal (k : ℕ) : (fun _ : α => k) ∈ A := natCast_mem A k
  have scaled (k : ℕ) : (fun x => n x * 2 ^ p * k * 2 ^ suffix x) ∈ A := by
    have eq : (fun x => n x * 2 ^ p * k * 2 ^ suffix x) =
        fun x => n x * 2 ^ suffix x * (2 ^ p * k) := by
      funext x
      ac_rfl
    rw [eq]
    exact A.mul_mem regions (literal _)
  have old : (fun x => n x * 2 ^ p * 2 ^ (p + suffix x)) ∈ A := by
    simpa only [pow_add, Nat.mul_assoc] using scaled (2 ^ p)
  have fresh := scaled d
  have templates := A.add_mem (A.add_mem (A.add_mem start old)
    (literal (2 ^ p * d))) (literal (2 ^ p * d))
  have headers := A.add_mem (A.add_mem templates regions) regions
  have w := A.add_mem (A.add_mem headers (A.mul_mem (literal 2) regions))
    (A.mul_mem regions (literal (2 ^ p * edges)))
  have r := A.add_mem w fresh
  exact ⟨w, r, A.add_mem r fresh⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
