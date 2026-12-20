/-
Copyright (c) 2026 Anthropic, PBC, Christian Reitwiessner, Uladzislau Artsemyeu.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Christian Reitwiessner, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycling the fibers of a map

Every map on a finite type has a permutation whose cycles are exactly its fibers.
Since a map invariant under a permutation is constant on its cycles
(`Equiv.Perm.apply_eq_of_sameCycle`), the invariant maps of this permutation are the maps
that factor through the fibers. The permanent grid construction uses this for Boolean labels
and the exact-cover ports use it for real values.

The construction is extracted from the grid-sum proof [AnthropicVPVNP2026],
Proposition prop:grid, formalized in `CslibFrontier/Foundations/Data/Matrix/Permanent/Grid.lean`.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.exists_perm_fibers`: a permutation whose cycles are the fibers
  of a map.
-/

open Finset Equiv Equiv.Perm

namespace Cslib.ForMathlib.Equiv.Perm

/-- A permutation whose cycles are exactly the fibers of a map. -/
public theorem exists_perm_fibers {N V : Type*} [Finite N] (v : N → V) :
    ∃ σ : Perm N, ∀ n m, σ.SameCycle n m ↔ v n = v m := by
  classical
  have := Fintype.ofFinite N
  choose f hf using fun y : V =>
    (Finset.exists_cycleOn (univ : Finset {n // v n = y})).imp fun f hf => hf.1
  let σ : Perm N := Equiv.ofFiberEquiv f
  have h1 (y : V) (x : {n // v n = y}) : σ x.val = (f y x).val := by
    rcases x with ⟨x, rfl⟩
    rfl
  have hv (n : N) : v (σ n) = v n := ofFiberEquiv_map f n
  refine ⟨σ, fun n m => ⟨fun h => ?_, fun hnm => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [ih, pow_succ', mul_apply, hv]
  obtain ⟨i, -, hi⟩ := (hf (v m)).exists_pow_eq (mem_univ ⟨n, hnm⟩) (mem_univ ⟨m, rfl⟩)
  have h2 (i : ℕ) : ((f (v m) ^ i) ⟨n, hnm⟩).val = (σ ^ i) n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply, ← h1, ih, pow_succ', mul_apply]
  exact ⟨i, by rw [zpow_natCast, ← h2, hi]⟩

end Cslib.ForMathlib.Equiv.Perm
