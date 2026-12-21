/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Computable Spans over `ZMod p` and Pivot-Based `finrank` Certification

This module provides two lightweight tools for certifying the dimension (`Module.finrank`) of
concrete subspaces of `Fin m → K`:

1. **Computable deduplicated spans over `ZMod p`** (`Cslib.LinearAlgebra.spanList`): enumerates
   the exact elements of `Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))` without
   duplicates (`mem_spanList_iff`, `spanList_nodup`), allowing `Module.finrank` to be certified
   from `(spanList vs).length = p ^ k` (`finrank_span_eq_of_spanList_length`).
2. **Upper-triangular linear-independence criteria**
   (`Cslib.LinearAlgebra.linearIndependent_of_upperTriangular`,
   `Cslib.LinearAlgebra.linearIndependent_of_pivot`, `Cslib.LinearAlgebra.finrank_eq_of_pivot`):
   a linearly ordered family admitting triangular dual linear functionals with nonzero diagonal
   (`φ i (v i) ≠ 0` and `φ i (v j) = 0` for `i < j`) over a ring without zero divisors is
   linearly independent; specializing to coordinate projections yields the pivot criterion for
   `b : Fin k → (Fin m → K)` and certifies `finrank K U = k`.
-/

public section

namespace Cslib.LinearAlgebra

open scoped BigOperators

/-- Computable deduplicated span list of vectors in `Fin m → ZMod p`. -/
@[expose] def spanList {p m : ℕ} [NeZero p] : List (Fin m → ZMod p) → List (Fin m → ZMod p)
  | [] => [0]
  | v :: vs =>
      let prev := spanList vs
      (prev.flatMap fun u => (List.finRange p).map fun c => u + (c.val : ZMod p) • v).dedup

/-- Membership in `spanList vs` agrees with membership in the `ZMod p`-span of `vs`. -/
theorem mem_spanList_iff {p m : ℕ} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (x : Fin m → ZMod p) :
    x ∈ spanList vs ↔ x ∈ Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
  induction vs generalizing x with
  | nil => simp [spanList]
  | cons v vs ih =>
      simp only [spanList, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and, List.toFinset_cons, Finset.coe_insert, Submodule.mem_span_insert]
      exact ⟨fun ⟨u, hu, c, h⟩ => ⟨(c.val : ZMod p), u, (ih u).1 hu, by rw [← h, add_comm]⟩,
        fun ⟨a, y, hy, h⟩ => ⟨y, (ih y).2 hy, ⟨a.val, ZMod.val_lt a⟩, by
          simp only [ZMod.natCast_zmod_val, h, add_comm]⟩⟩

/-- `spanList vs` contains no duplicate elements. -/
theorem spanList_nodup {p m : ℕ} [NeZero p] (vs : List (Fin m → ZMod p)) :
    (spanList vs).Nodup := by
  cases vs <;> simp [spanList, List.nodup_dedup]

/-- Certifies `Module.finrank` of the `ZMod p`-span of `vs` from `(spanList vs).length = p ^ k`. -/
theorem finrank_span_eq_of_spanList_length {p m k : ℕ} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (hlen : (spanList vs).length = p ^ k) :
    Module.finrank (ZMod p)
      ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))) = k := by
  classical
  have hcard : Fintype.card ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))) =
      (spanList vs).length := by
    rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup (spanList_nodup vs)]
    exact congrArg Finset.card (Finset.ext fun _ => by simp [mem_spanList_iff])
  have hc := Module.card_eq_pow_finrank (K := ZMod p)
    (V := ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))))
  rw [ZMod.card, hcard, hlen] at hc
  exact Nat.pow_right_injective (Nat.Prime.one_lt Fact.out) hc.symm

/-- Upper-triangular dual-functional criterion for linear independence over a ring without zero
divisors: if a linearly ordered family `v : ι → M` admits linear functionals `φ : ι → M →ₗ[R] R`
with `φ i (v i) ≠ 0` on the diagonal and `φ i (v j) = 0` whenever `i < j`, then `v` is
`R`-linearly independent. -/
theorem linearIndependent_of_upperTriangular {R M ι : Type*}
    [Ring R] [NoZeroDivisors R] [AddCommGroup M] [Module R M] [LinearOrder ι]
    (v : ι → M) (φ : ι → M →ₗ[R] R)
    (hdiag : ∀ i, φ i (v i) ≠ 0)
    (hupper : ∀ ⦃i j : ι⦄, i < j → φ i (v j) = 0) :
    LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.2 fun s c hc i hi => by_contra fun hci => ?_
  have hS : (s.filter fun j => c j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩
  set i₀ := (s.filter fun j => c j ≠ 0).min' hS
  have hi₀ := Finset.mem_filter.1 (Finset.min'_mem _ hS)
  have hzero : ∑ j ∈ s, c j * φ i₀ (v j) = 0 := by
    simpa [map_sum, smul_eq_mul] using congrArg (φ i₀) hc
  rw [Finset.sum_eq_single i₀ (fun j hj hne => (lt_or_gt_of_ne hne).elim
      (fun hlt => mul_eq_zero_of_left (by_contra fun hcj =>
        not_lt_of_ge (Finset.min'_le _ j (Finset.mem_filter.2 ⟨hj, hcj⟩)) hlt) _)
      (fun hgt => mul_eq_zero_of_right _ (hupper hgt)))
    (fun h => absurd hi₀.1 h)] at hzero
  exact (mul_eq_zero.1 hzero).elim hi₀.2 (hdiag i₀)

/-- Upper-triangular pivot criterion for linear independence in `Fin m → K` over any division ring
`K`: if `b r (j r) ≠ 0` for each `r` and `b s (j r) = 0` whenever `r < s`, then `b` is linearly
independent. -/
theorem linearIndependent_of_pivot {K : Type*} [DivisionRing K] {m k : ℕ}
    (b : Fin k → (Fin m → K)) (j : Fin k → Fin m)
    (hdiag : ∀ r, b r (j r) ≠ 0) (htri : ∀ r s, r < s → b s (j r) = 0) :
    LinearIndependent K b :=
  linearIndependent_of_upperTriangular b
    (fun r => LinearMap.proj (R := K) (φ := fun _ : Fin m => K) (j r))
    hdiag (fun r s hrs => htri r s hrs)

/-- Certifies `Module.finrank K ↥U = k` for a submodule `U ≤ (Fin m → K)` spanned by a family
`b : Fin k → (Fin m → K)` satisfying the upper-triangular pivot criterion. -/
theorem finrank_eq_of_pivot {K : Type*} [DivisionRing K] {m k : ℕ}
    {b : Fin k → (Fin m → K)} {U : Submodule K (Fin m → K)}
    (hsub : ∀ i, b i ∈ U) (hU : U ≤ Submodule.span K (Set.range b))
    (j : Fin k → Fin m) (hdiag : ∀ r, b r (j r) ≠ 0) (htri : ∀ r s, r < s → b s (j r) = 0) :
    Module.finrank K ↥U = k := by
  have hsp : Submodule.span K (Set.range b) = U :=
    le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)) hU
  rw [← hsp, finrank_span_eq_card (linearIndependent_of_pivot b j hdiag htri), Fintype.card_fin]

/-- Any submodule `V` of `Fin m → K` containing a full submodule `U = ⊤` has `finrank K ↥V = m`. -/
theorem finrank_eq_of_top_le {K : Type*} [DivisionRing K] {m : ℕ}
    {U V : Submodule K (Fin m → K)} (hUV : U = ⊤) (hle : U ≤ V) :
    Module.finrank K ↥V = m := by
  have htop : V = ⊤ := top_unique (hUV ▸ hle)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

end Cslib.LinearAlgebra
