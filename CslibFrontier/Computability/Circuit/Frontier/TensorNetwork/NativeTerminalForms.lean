/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArenaForms

/-!
# Arithmetic closure through the last shrinking arena

The public schedule fixes the terminal degree and the address coefficients.
For a varying family of inputs, `finalArenaData` only needs the initial base,
node count and volume in suffix lanes. The suffix length and its power of
two need not themselves be available in the chosen subsemiring.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open TerminalArena

/-- The pre-refresh node count and all terminal arena fields belong to the
same subsemiring as the initial dimensions and address. -/
theorem finalArenaData {α : Type*} {A : Subsemiring (α → ℕ)}
    (port j : ℕ) (js : List ℕ) {n suffix base : α → ℕ}
    (nodes : n ∈ A) (volume : (fun x => n x * 2 ^ suffix x) ∈ A) (start : base ∈ A) :
    (fun x => beforeRefresh (j :: js) (n x)) ∈ A ∧
      ArenaData (A := A) (fun x => finalArena port (suffix x) js (n x) j (base x)) := by
  let p := plan port js j
  have literal (k : ℕ) : (fun _ : α => k) ∈ A := natCast_mem A k
  constructor
  · simp_rw [beforeRefresh, beforeRefresh_scale js]
    exact A.mul_mem nodes (literal _)
  · have addr : (fun x => p.base (n x) (suffix x) (base x)) ∈ A :=
      A.add_mem (A.add_mem (A.add_mem start (A.mul_mem volume (literal p.volume)))
        (A.mul_mem nodes (literal p.perNode))) (literal p.fixed)
    have scaled : (fun x => n x * p.nodes * 2 ^ (port + suffix x)) ∈ A := by
      have eq : (fun x => n x * p.nodes * 2 ^ (port + suffix x)) =
          (fun x => n x * 2 ^ suffix x * (p.nodes * 2 ^ port)) := by
        funext x
        rw [pow_add]
        ac_rfl
      rw [eq]
      exact A.mul_mem volume (literal _)
    simp_rw [finalArena_eq]
    exact arenaData _ _ scaled addr

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
