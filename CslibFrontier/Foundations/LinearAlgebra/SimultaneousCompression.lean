/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous compression of sums of subspaces

A family of linear maps presents one subspace per vertex. We want to compress every domain
to the same smaller space, while preserving the sums on as many hyperedges as possible.
The same compression at a vertex must serve every edge through it.

## Main results

* `Cslib.exists_compression_preserving_edge_sums` bounds the number of lost edge sums
  by twice the number of edges divided by the field size minus one.

This is an original finite counting argument motivated by binary linear covering codes.
The two strata in the kernel count correspond to tuples of full and partial support.
-/

open Finset

namespace Cslib

variable {K X U V I J E : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private theorem sum_fiber_mul_le {A Y : Type*} [AddCommGroup A] [Fintype A] [DecidableEq V]
    (s : Finset Y) (f : Y → A →+ V) (m : ℕ) (h : ∀ y ∈ s, m ≤ Nat.card (f y).range) :
    (∑ y ∈ s, #{a | f y a = 0}) * m ≤ s.card * Fintype.card A := by
  rw [sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => Fintype.card A) fun y hy => ?_) (by simp)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Nat.mul_le_mul_left _ (h y hy)).trans_eq (AddSubgroup.card_ker_mul_card_range (f y))

-- Multiplying by the target size normalizes the kernel count even for nonsquare maps.
-- A proper image loses at least one dimension, multiplying this count by at least |K|.
private theorem kernel_charge {Y : Type*} [AddCommGroup Y] [Module K Y] [Fintype Y]
    [Finite K] [DecidableEq V] (T : Y →ₗ[K] V) (W : Submodule K V) [Finite W]
    (h : T.range ≤ W) (p : Prop) [Decidable p] (hp : p → T.range ≠ W) :
    (1 + if p then Nat.card K - 1 else 0) * Nat.card Y ≤ #{y | T y = 0} * Nat.card W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← AddSubgroup.card_ker_mul_card_range T.toAddMonoidHom, mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  have : Finite T.range := Finite.Set.finite_range T
  have hq : 0 < Nat.card K := Nat.card_pos
  change _ * Nat.card T.range ≤ _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := T.range),
    Module.natCard_eq_pow_finrank (K := K) (V := W)]
  split_ifs with hb
  · rw [show 1 + (Nat.card K - 1) = Nat.card K by omega, ← Nat.pow_succ']
    exact Nat.pow_le_pow_right hq (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h (hp hb)))
  · simpa using Nat.pow_le_pow_right hq (Submodule.finrank_mono h)

variable [Fintype J]

private def edgeSum (L : J → U →ₗ[K] V) : (J → U) →ₗ[K] V where
  toFun y := ∑ j, L j (y j)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

private def evalSum (M : I → U →ₗ[K] V) (e : J ↪ I) (x : J → X) :
    (I → X →ₗ[K] U) →+ V where
  toFun A := ∑ j, M (e j) (A (e j) (x j))
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]

private theorem mem_evalSum (M : I → U →ₗ[K] V) (e : J ↪ I) (x : J → X) (y : J → U)
    (hy : ∀ j, x j = 0 → y j = 0) :
    ∑ j, M (e j) (y j) ∈ (evalSum M e x).range := by
  classical
  have (j : J) : ∃ A : X →ₗ[K] U, A (x j) = y j :=
    if h : x j = 0 then ⟨0, (hy j h).symm⟩
    else let ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K h; ⟨f.smulRight (y j), by simp [hf]⟩
  choose A hA using this
  exact ⟨Function.extend e A 0, by simp [evalSum, e.injective.extend_apply, hA]⟩

private theorem count_edge [Fintype (J → X)]
    [Fintype (I → X →ₗ[K] U)] [DecidableEq V] (M : I → U →ₗ[K] V) (e : J ↪ I)
    (hsize : Nat.card (Set.range fun y : J → U => ∑ j, M (e j) (y j)) ≤ Nat.card (J → X))
    (hbig : ∀ j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (e j)).range) :
    (∑ x : J → X, #{A | evalSum M e x A = 0}) *
        Nat.card (Set.range fun y : J → U => ∑ j, M (e j) (y j)) ≤
      3 * Fintype.card (I → X →ₗ[K] U) * Nat.card (J → X) := by
  classical
  let p (x : J → X) := ∃ j, x j = 0
  let s := (univ : Finset (J → X)).erase 0
  let f := evalSum M e (X := X)
  have hpart : ∑ x ∈ s with p x, #{A | f x A = 0} ≤ Fintype.card (I → X →ₗ[K] U) := by
    rcases (s.filter p).eq_empty_or_nonempty with he | h
    · simp [he]
    refine Nat.le_of_mul_le_mul_right ?_ h.card_pos
    rw [mul_comm (Fintype.card _)]
    refine sum_fiber_mul_le _ f _ fun x hx => ?_
    have : Finite (f x).range := Finite.Set.finite_range (f x)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (mem_erase.mp (mem_filter.mp hx).1).1
    refine ((card_le_card (filter_subset_filter p (subset_univ s))).trans_eq
      (by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card])).trans
      ((hbig j).trans (Nat.card_le_card_of_injective _
        (Set.inclusion_injective (s := ((M (e j)).range : Set V)) fun _ ⟨u, hu⟩ =>
          hu ▸ (by
            simpa [apply_ite] using mem_evalSum M e x (fun l => if l = j then u else 0)
              fun l hl => by simp [show l ≠ j from fun he => hj (he ▸ hl)]))))
  let m := Nat.card (Set.range fun y : J → U => ∑ j, M (e j) (y j))
  let n := Fintype.card (I → X →ₗ[K] U)
  have hfull : (∑ x ∈ s with ¬ p x, #{A | f x A = 0}) * m ≤ n * Nat.card (J → X) := by
    rw [mul_comm n, Nat.card_eq_fintype_card]
    refine (sum_fiber_mul_le _ f m fun x hx => ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    have : Finite (f x).range := Finite.Set.finite_range (f x)
    exact Nat.card_le_card_of_injective _
      (Set.inclusion_injective (s := Set.range fun y : J → U => ∑ j, M (e j) (y j))
        fun _ ⟨y, hy⟩ =>
          hy ▸ mem_evalSum M e x y fun j hj => ((mem_filter.mp hx).2 ⟨j, hj⟩).elim)
  change (∑ x, #{A | f x A = 0}) * m ≤ 3 * n * Nat.card (J → X)
  rw [← add_sum_erase _ _ (mem_univ 0), ← sum_filter_add_sum_filter_not s p, add_mul, add_mul,
    mul_assoc]
  exact (Nat.add_le_add (Nat.mul_le_mul (card_le_univ _) hsize)
    (Nat.add_le_add (Nat.mul_le_mul hpart hsize) hfull)).trans_eq (by dsimp [n]; omega)

private theorem compress_finite
    [Finite K] [Finite I] [Finite E] [Finite U] [Finite X]
    (M : I → U →ₗ[K] V) (edge : E → J ↪ I)
    (hsize : ∀ e, Nat.card (Set.range fun y : J → U => ∑ j, M (edge e j) (y j)) ≤
      Nat.card (J → X))
    (hbig : ∀ e j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (edge e j)).range) :
    ∃ A : I → X →ₗ[K] U, Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))} * (Nat.card K - 1) ≤
        2 * Nat.card E := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite X
  have : Finite (X →ₗ[K] U) := Finite.of_injective (fun g : X →ₗ[K] U => (g : X → U))
    fun _ _ h => LinearMap.ext (congrFun h)
  let := Fintype.ofFinite (I → X →ₗ[K] U)
  let bad (A : I → X →ₗ[K] U) (e : E) :=
    Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))
  let cost (A : I → X →ₗ[K] U) (e : E) := if bad A e then Nat.card K - 1 else 0
  have he (e : E) : ∑ A, cost A e ≤ ∑ _ : I → X →ₗ[K] U, (2 : ℕ) := by
    have hc : ∑ A, (1 + cost A e) ≤ 3 * Fintype.card (I → X →ₗ[K] U) :=
      Nat.le_of_mul_le_mul_right (by
        have h := count_edge M (edge e) (hsize e) (hbig e)
        simp only [Finset.card_filter] at h
        rw [sum_comm, sum_mul] at h
        rw [sum_mul]
        refine (sum_le_sum fun A _ => ?_).trans h
        let T := edgeSum fun j => (M (edge e j)).comp (A (edge e j))
        let L := edgeSum fun j => M (edge e j)
        have : Finite L.range := Finite.Set.finite_range L
        simpa only [Finset.card_filter] using! kernel_charge T L.range
          (fun _ ⟨x, hx⟩ => hx ▸ ⟨fun j => A (edge e j) (x j), rfl⟩)
          (bad A e) fun hb h => hb (congrArg SetLike.coe h)) (Nat.card_pos (α := J → X))
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hc ⊢
    omega
  have h := sum_le_sum (s := univ) fun e _ => he e
  rw [sum_comm, sum_comm (f := fun (_ : E) (_ : I → X →ₗ[K] U) => (2 : ℕ))] at h
  obtain ⟨A, _, hA⟩ := exists_le_of_sum_le univ_nonempty h
  simp only [cost, ← sum_filter, sum_const, smul_eq_mul, card_univ] at hA
  exact ⟨A, by simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm 2] using hA⟩

/-- Compress a family of subspaces presented by `M i` using one linear map `A i` per vertex.
Each edge is an embedding of the same position type `J`. Assume its original sum has size at most
that of `J → X` and each incident vertex image is at least as large as the set of tuples
with a zero coordinate. Then at most a `2 / (|K| - 1)` fraction of edges lose part of their sum.
There are no restrictions on intersections between edges. -/
public theorem exists_compression_preserving_edge_sums
    [Finite K] [Finite E] [Finite U] [Finite X]
    (M : I → U →ₗ[K] V) (edge : E → J ↪ I)
    (hsize : ∀ e, Nat.card (Set.range fun y : J → U => ∑ j, M (edge e j) (y j)) ≤
      Nat.card (J → X))
    (hbig : ∀ e j, Nat.card {x : J → X // ∃ l, x l = 0} ≤ Nat.card (M (edge e j)).range) :
    ∃ A : I → X →ₗ[K] U, Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, M (edge e j) (A (edge e j) (x j))) ≠
      Set.range (fun y : J → U => ∑ j, M (edge e j) (y j))} * (Nat.card K - 1) ≤
        2 * Nat.card E := by
  classical
  let S := Set.range (fun p : E × J => edge p.1 p.2)
  let inc (e : E) : J ↪ S :=
    ⟨fun j => ⟨edge e j, (e, j), rfl⟩, fun _ _ h => (edge e).injective (congrArg Subtype.val h)⟩
  obtain ⟨A, hA⟩ := compress_finite (fun i : S => M i.val) inc hsize hbig
  have hf (e : E) (j : J) : Function.extend (Subtype.val : S → I) A 0 (edge e j) = A (inc e j) :=
    Subtype.val_injective.extend_apply A 0 (inc e j)
  refine ⟨Function.extend (Subtype.val : S → I) A 0, ?_⟩
  simp only [hf]
  exact hA

end Cslib
