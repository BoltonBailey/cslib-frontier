/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.ExactlyOne
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# The `0/1` permanent as an exactly-one instance

The permanent of an `n × n` matrix with entries in `{0, 1}` counts the permutations supported by its
nonzero entries. The permanent instance `CSP.permanentInstance n r` of the matrix with entries
`r i j` has one Boolean variable `i * n + j` for each nonzero entry, and an exactly-one constraint
for each row and for each column on the variables of its nonzero entries. Its exactly-one
partition function is the permanent (`CSP.partitionFunction_permanentInstance`): the sets of
variables meeting every row and every column exactly once are the supports of the permutations.

Every variable occurs once in its row and once in its column (`CSP.count_vars_permanentInstance`),
and a row or column with `d` nonzero entries gives a constraint on `d` variables.

## Main definitions

* `Cslib.Logic.PL.CSP.permanentInstance`: the permanent instance of a `0/1` matrix.

## Main results

* `Cslib.Logic.PL.CSP.partitionFunction_permanentInstance`: its exactly-one partition function is
  the permanent.
* `Cslib.Logic.PL.CSP.mem_vars_permanentInstance`,
  `Cslib.Logic.PL.CSP.count_vars_permanentInstance`: its variables are the nonzero entries, and
  each occurs at most twice.
-/

public section

namespace Cslib.Logic.PL.CSP

/-- The permanent instance of the `n × n` matrix with entries `r i j` in `{0, 1}`: a variable
`i * n + j` for every nonzero entry, and an exactly-one constraint for every row and every column
on the variables of its nonzero entries. -/
@[expose] def permanentInstance (n : ℕ) (r : ℕ → ℕ → Bool) : CSP Unit ℕ :=
  (List.range n).map (fun i => ⟨(), ((List.range n).filter (r i)).map fun j => i * n + j⟩) ++
    (List.range n).map fun j => ⟨(), ((List.range n).filter fun i => r i j).map fun i => i * n + j⟩

variable {n : ℕ} {r : ℕ → ℕ → Bool}

/-- The variables of the permanent instance are the positions `i * n + j` of the nonzero
entries. -/
theorem mem_vars_permanentInstance {x : ℕ} :
    x ∈ (permanentInstance n r).vars ↔ ∃ i < n, ∃ j < n, r i j = true ∧ i * n + j = x := by
  simp only [permanentInstance, vars, List.flatMap_append, List.flatMap_map, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨fun h => h.elim (fun ⟨i, hi, j, ⟨hj, hr⟩, hx⟩ => ⟨i, hi, j, hj, hr, hx⟩)
      (fun ⟨j, hj, i, ⟨hi, hr⟩, hx⟩ => ⟨i, hi, j, hj, hr, hx⟩),
    fun ⟨i, hi, j, hj, hr, hx⟩ => .inl ⟨i, hi, j, ⟨hj, hr⟩, hx⟩⟩

private theorem nodup_flatMap_filter_range {n : ℕ} {p : ℕ → ℕ → Bool} {f : ℕ → ℕ → ℕ}
    (hf : ∀ a₁ < n, ∀ b₁ < n, ∀ a₂ < n, ∀ b₂ < n, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ((List.range n).flatMap fun a => ((List.range n).filter (p a)).map (f a)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a ha => (List.nodup_map_iff_inj_on
      (List.nodup_range.filter _)).mpr fun b₁ hb₁ b₂ hb₂ h => by grind,
    List.nodup_range.pairwise_of_forall_ne fun a₁ ha₁ a₂ ha₂ hne x hx₁ hx₂ => by
      simp only [List.mem_map, List.mem_filter, List.mem_range] at ha₁ ha₂ hx₁ hx₂
      grind⟩

/-- Every variable occurs at most twice: once in its row and once in its column. -/
theorem count_vars_permanentInstance (n : ℕ) (r : ℕ → ℕ → Bool) (x : ℕ) :
    (permanentInstance n r).vars.count x ≤ 2 := by
  simp only [permanentInstance, vars, List.flatMap_append, List.flatMap_map, List.count_append]
  exact Nat.add_le_add
    (List.nodup_iff_count_le_one.mp (nodup_flatMap_filter_range (n := n) (p := r)
      fun _ _ _ hb₁ _ _ _ hb₂ h => Nat.mul_add_inj_right hb₁ hb₂ h) x)
    (List.nodup_iff_count_le_one.mp (nodup_flatMap_filter_range (n := n) (p := fun j i => r i j)
      fun _ ha₁ _ _ _ ha₂ _ _ h => (Nat.mul_add_inj_right ha₁ ha₂ h).symm) x)

/-- The exactly-one conditions of the permanent instance on a set `S` of `true` variables: every
row and every column has exactly one nonzero entry whose variable is in `S`. -/
private theorem forall_mem_permanentInstance_iff {S : Finset ℕ} :
    (∀ c ∈ permanentInstance n r, (c.scope.filter fun v => v ∈ S).length = 1) ↔
      (∀ i < n, ∃! j, j < n ∧ i * n + j ∈ S ∧ r i j = true) ∧
        ∀ j < n, ∃! i, i < n ∧ i * n + j ∈ S ∧ r i j = true := by
  simp only [permanentInstance, List.forall_mem_append, List.forall_mem_map, List.mem_range,
    List.filter_map, List.length_map, List.filter_filter, List.length_filter_range_eq_one_iff,
    Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

/-- The permutation of an exact cover `S` of the rows and columns: column `j` goes to the row of
its entry in `S`. -/
private noncomputable def coverPerm {S : Finset ℕ}
    (hrow : ∀ i < n, ∃! j, j < n ∧ i * n + j ∈ S ∧ r i j = true)
    (hcol : ∀ j < n, ∃! i, i < n ∧ i * n + j ∈ S ∧ r i j = true) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun j => ⟨(hcol j j.isLt).exists.choose, (hcol j j.isLt).exists.choose_spec.1⟩)
    (Finite.injective_iff_bijective.mp fun j j' h => by
      have hj := (hcol j j.isLt).exists.choose_spec
      have hj' := (hcol j' j'.isLt).exists.choose_spec
      rw [← Fin.mk.inj h] at hj'
      exact Fin.ext ((hrow _ hj.1).unique ⟨j.isLt, hj.2⟩ ⟨j'.isLt, hj'.2⟩))

/-- **The exactly-one partition function of the permanent instance is the permanent** of the
`n × n` matrix with entries `r i j` in `{0, 1}`. -/
theorem partitionFunction_permanentInstance (n : ℕ) (r : ℕ → ℕ → Bool) :
    (permanentInstance n r).partitionFunction exactlyOneWeight =
      (Matrix.of fun i j : Fin n => if r i j then 1 else 0 :
        Matrix (Fin n) (Fin n) ℕ).permanent := by
  classical
  simp only [partitionFunction_exactlyOne, Matrix.permanent, Matrix.of_apply, Finset.prod_boole,
    Finset.mem_univ, true_implies, Finset.sum_boole, Nat.cast_id, forall_mem_permanentInstance_iff]
  let supp (σ : Equiv.Perm (Fin n)) : Finset ℕ := Finset.univ.image fun k => (σ k : ℕ) * n + k
  have hsupp (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hj : j < n) :
      i * n + j ∈ supp σ ↔ (σ ⟨j, hj⟩ : ℕ) = i := by
    simp only [supp, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => (Nat.mul_add_inj_right k.isLt hj hk).elim
        fun h1 h2 => (show k = ⟨j, hj⟩ from Fin.ext h2) ▸ h1,
      fun h => ⟨⟨j, hj⟩, h ▸ rfl⟩⟩
  refine Eq.symm <| Finset.card_bij (fun σ _ => supp σ) (fun σ hσ => ?_)
    (fun σ₁ _ σ₂ _ h => Equiv.ext fun k => Fin.ext
      ((hsupp σ₂ k.isLt).mp (h ▸ (hsupp σ₁ k.isLt).mpr rfl)).symm) (fun S hS => ?_)
  · have hσ : ∀ k, r (σ k) k = true := by simpa using hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr <| Finset.image_subset_iff.mpr fun k _ =>
        List.mem_toFinset.mpr
          (mem_vars_permanentInstance.mpr ⟨σ k, (σ k).isLt, k, k.isLt, hσ k, rfl⟩),
      fun i hi => ⟨σ.symm ⟨i, hi⟩, ⟨(σ.symm ⟨i, hi⟩).isLt,
        (hsupp σ (σ.symm ⟨i, hi⟩).isLt).mpr (by simp), by simpa using hσ (σ.symm ⟨i, hi⟩)⟩,
        fun j ⟨hj, hjS, _⟩ => congrArg Fin.val (σ.symm_apply_eq.mpr
          (Fin.ext ((hsupp σ hj).mp hjS)).symm).symm⟩,
      fun j hj => ⟨σ ⟨j, hj⟩, ⟨(σ ⟨j, hj⟩).isLt, (hsupp σ hj).mpr rfl, hσ _⟩,
        fun i ⟨_, hiS, _⟩ => ((hsupp σ hj).mp hiS).symm⟩⟩
  · obtain ⟨hSX, hrow, hcol⟩ := Finset.mem_filter.mp hS
    exact ⟨coverPerm hrow hcol,
      by simpa [coverPerm] using fun (k : Fin n) => (hcol k k.isLt).exists.choose_spec.2.2,
      Finset.ext fun x => ⟨fun hx => (Finset.mem_image.mp hx).elim fun k ⟨_, hk⟩ =>
          hk ▸ (hcol k k.isLt).exists.choose_spec.2.1,
        fun hx => (mem_vars_permanentInstance.mp (List.mem_toFinset.mp
            (Finset.mem_powerset.mp hSX hx))).elim fun i ⟨hi, j, hj, hr, h⟩ =>
          h ▸ (hsupp _ hj).mpr ((hcol j hj).unique ⟨(coverPerm hrow hcol ⟨j, hj⟩).isLt,
            (hcol j hj).exists.choose_spec.2⟩ ⟨hi, h ▸ hx, hr⟩)⟩⟩

end Cslib.Logic.PL.CSP
