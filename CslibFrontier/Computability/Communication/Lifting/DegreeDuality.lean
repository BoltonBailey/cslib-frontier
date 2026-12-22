/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Degree duality for Boolean search relations

An original proof of the duality step in the rank argument. Separate the constant one
from the range of the partition equations, recording an output for each forbidden answer.
Expand the resulting functional on the products of `x j - 1` over complementary sets.
The resulting kernel `∏ j, (z j + x j - 1)` vanishes off the diagonal, even in
characteristic two. This gives the agreement of the global and local polynomials.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

variable {ι I F : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Field F]
    {d : ℕ} {r : (ι → Bool) → I → Prop}

private def bit (b : Bool) : F := if b then 1 else 0

private noncomputable def column (r : (ι → Bool) → I → Prop) (i : I) :
    ((ι → Bool) → F) →ₗ[F] (((ι → Bool) → F) × (I → (ι → Bool) → F)) :=
  open Classical in
  { toFun := fun f => (f, fun j z => if j = i ∧ ¬ r z i then f z else 0)
    map_add' := by
      intro f g
      refine Prod.ext rfl ?_
      funext j z
      simp only [Pi.add_apply]
      by_cases h : j = i ∧ ¬r z i <;> simp [h]
    map_smul' := by
      intro a f
      refine Prod.ext rfl ?_
      funext j z
      simp only [Pi.smul_apply, RingHom.id_apply]
      by_cases h : j = i ∧ ¬r z i <;> simp [h] }

private def truncate (d : ℕ) (c : Finset ι → F) (S : Finset ι) : F :=
  if S.card < d then c S else 0

private noncomputable def equations (r : (ι → Bool) → I → Prop) (d : ℕ) :
    (I → Finset ι → F) →ₗ[F] (((ι → Bool) → F) × (I → (ι → Bool) → F)) where
  toFun c := ∑ i, column r i (evalMultilinear (truncate d (c i)))
  map_add' c c' := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_add]
    congr 1
    funext z
    simp only [Pi.add_apply, evalMultilinear, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    simp only [truncate, Pi.add_apply]
    split_ifs <;> simp [add_mul]
  map_smul' a c := by
    simp only [RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    congr 1
    funext z
    simp only [Pi.smul_apply, evalMultilinear, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [truncate, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_assoc]

omit [DecidableEq ι] in
private theorem separator_notMem
    (h : ¬ ∃ e : I → Finset ι → F, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1) :
    (1, 0) ∉ LinearMap.range (equations (F := F) r d) := by
  classical
  rintro ⟨c, hc⟩
  change (∑ i, column r i (evalMultilinear (truncate d (c i)))) = (1, 0) at hc
  apply h
  refine ⟨fun i => truncate d (c i), fun i S hS => ?_, ?_, ?_⟩
  · simp [truncate, Nat.not_lt_of_le hS]
  · intro z i hi
    have hs := congrArg (fun a => a.2 i z) hc
    simp only [Prod.snd_sum, column, LinearMap.coe_mk, AddHom.coe_mk] at hs
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single_of_mem i (mem_univ _)] at hs
    · simpa [hi] using hs
    · intro j _ hj
      simp [Ne.symm hj]
  · intro z
    have hs := congrArg (fun a => a.1 z) hc
    simpa [Prod.fst_sum, Finset.sum_apply, column] using hs

private def complementProduct (S : Finset ι) (x : ι → Bool) : F :=
  ∏ i ∈ Sᶜ, (bit (x i) - 1)

private def kernel (z x : ι → Bool) : F :=
  ∏ i, (bit (z i) + (bit (x i) - 1))

private theorem eval_dual (φ : Module.Dual F ((ι → Bool) → F)) (z : ι → Bool) :
    evalMultilinear (fun S => φ (complementProduct S)) z = φ (kernel z) := by
  have eq : (kernel z : (ι → Bool) → F) =
      ∑ S : Finset ι, (∏ i ∈ S, (bit (z i) : F)) • (complementProduct S : (ι → Bool) → F) := by
    funext x
    simp only [kernel, Fintype.prod_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      complementProduct]
  rw [eq, map_sum]
  simp only [evalMultilinear, map_smul, smul_eq_mul, bit, mul_comm]

private theorem complementProduct_mem (i : I) (S : Finset ι)
    (hS : Fintype.card ι < S.card + d) :
    column r i (complementProduct S : (ι → Bool) → F) ∈
      LinearMap.range (equations (F := F) r d) := by
  classical
  let e : I → Finset ι → F := fun j T =>
    if j = i ∧ T ⊆ Sᶜ then (-1) ^ (Sᶜ \ T).card else 0
  refine ⟨e, ?_⟩
  change (∑ j, column r j (evalMultilinear (truncate d (e j)))) = _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · congr 1
    funext x
    unfold evalMultilinear complementProduct
    rw [← sum_subset (subset_univ Sᶜ.powerset)]
    · simp only [sub_eq_add_neg, Finset.prod_add]
      refine sum_congr rfl fun T hT => ?_
      have hs := mem_powerset.mp hT
      have hlt : T.card < d := by
        have hc := card_le_card hs
        rw [card_compl] at hc
        have := card_le_univ S
        omega
      simp [truncate, hlt, e, hs, bit, mul_comm]
    · intro T _ hT
      have ht := mt mem_powerset.mpr hT
      simp [truncate, e, ht]
  · intro j _ hj
    have hzero : evalMultilinear (truncate d (e j)) = 0 := by
      funext z
      simp [evalMultilinear, truncate, e, hj]
    rw [hzero, map_zero]

omit [DecidableEq ι] [Fintype I] in
private theorem column_kernel (z : ι → Bool) (i : I) (hi : r z i) :
    column r i (kernel z : (ι → Bool) → F) = (kernel z, 0) := by
  classical
  refine Prod.ext rfl ?_
  funext j x
  simp only [column, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split
  · rename_i h
    have hx : z ≠ x := fun he => h.2 (he ▸ hi)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    apply prod_eq_zero (mem_univ k)
    cases hz : z k <;> cases hw : x k <;> simp_all [bit]
  · rfl

omit [DecidableEq ι] in
/-- If there is no partition of unity by multilinear polynomials of degree strictly below
`d` supported on their respective answer sets, then a polynomial with nonzero full
coefficient agrees on each such set with one missing at least `d` variables per monomial.
The answer sets may overlap and need not cover the cube. -/
theorem exists_degree_gap_of_no_partition
    (h : ¬ ∃ e : I → Finset ι → F, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1) :
    ∃ (c : Finset ι → F) (e : I → Finset ι → F), c univ ≠ 0 ∧
      (∀ i S, Fintype.card ι < S.card + d → e i S = 0) ∧
      ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z := by
  classical
  obtain ⟨φ, hφ, hvan⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (separator_notMem h) inferInstance
  let ψ := φ.comp (LinearMap.inl F ((ι → Bool) → F) (I → (ι → Bool) → F))
  refine ⟨fun S => ψ (complementProduct S),
    fun i S => (φ.comp (column r i)) (complementProduct S), ?_, ?_, ?_⟩
  · have h1 : (complementProduct (univ : Finset ι) : (ι → Bool) → F) = 1 := by
      funext x
      simp [complementProduct]
    change ψ (complementProduct univ) ≠ 0
    rw [h1]
    exact hφ
  · intro i S hS
    have hm := Submodule.mem_map_of_mem (f := φ) (complementProduct_mem (r := r) i S hS)
    rw [hvan, Submodule.mem_bot] at hm
    exact hm
  · intro z i hi
    rw [eval_dual, eval_dual]
    exact congrArg φ (column_kernel z i hi).symm

end Cslib.Communication.Lifting
