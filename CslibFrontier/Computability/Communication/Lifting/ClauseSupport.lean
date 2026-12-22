/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Restricting a family of Boolean subcubes

Each label specifies a pattern on a set of coordinates. With at most `2 ^ c` labels we can
fix all but `c * 2 ^ c` coordinates so that every surviving pattern is supported entirely
on the free coordinates. Choose a largest subfamily with support of size at most `c`
times its cardinality. Every remaining pattern then fixes more than `c` coordinates
outside this support, so a union bound eliminates them simultaneously.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

/-- For at most `2 ^ c` patterns, fixing the coordinates outside a small set `T` as in `w`
eliminates every pattern whose support is not contained in `T`. -/
theorem exists_small_support {ι I : Type*} [Finite ι] {c : ℕ} (L : Finset I)
    (hL : L.card ≤ 2 ^ c) (S : I → Finset ι) (z : I → ι → Bool) :
    ∃ (T : Finset ι) (w : ι → Bool), T.card ≤ c * 2 ^ c ∧
      ∀ i ∈ L, (∀ j ∈ S i, j ∉ T → w j = z i j) → S i ⊆ T := by
  classical
  let := Fintype.ofFinite ι
  let D := L.powerset.filter fun u => #(u.biUnion S) ≤ c * #u
  obtain ⟨U, hU, hmax⟩ := D.exists_max_image Finset.card ⟨∅, by simp [D]⟩
  obtain ⟨hsub, hcard⟩ := mem_filter.mp hU
  have hUL := mem_powerset.mp hsub
  let T := U.biUnion S
  have hbig (i : I) (hi : i ∈ L \ U) : c < #(S i \ T) := by
    obtain ⟨hiL, hiU⟩ := mem_sdiff.mp hi
    by_contra! h
    have hiD : insert i U ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hiL hUL), ?_⟩
      rw [biUnion_insert, ← card_sdiff_add_card, card_insert_of_notMem hiU, Nat.mul_succ,
        Nat.add_comm (c * #U)]
      exact Nat.add_le_add h hcard
    have := hmax _ hiD
    rw [card_insert_of_notMem hiU] at this
    omega
  let bad (i : I) : Finset (ι → Bool) := {w : ι → Bool | ∀ j ∈ S i \ T, w j = z i j}
  have hlt : #((L \ U).biUnion bad) < #(univ : Finset (ι → Bool)) := by
    rcases (L \ U).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [he, biUnion_empty, card_empty]
      exact card_pos.mpr univ_nonempty
    have hc := (hbig i hi).trans_le (card_le_univ _)
    let n := Fintype.card ι
    calc
      _ ≤ #(L \ U) * 2 ^ (n - (c + 1)) := by
        apply card_biUnion_le_card_mul
        intro k hk
        dsimp only [bad]
        rw [Cslib.ForMathlib.Fintype.card_filter_forall_mem_eq, Fintype.card_bool, card_compl]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hbig k hk) n)
      _ ≤ 2 ^ c * 2 ^ (n - (c + 1)) :=
        Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hL)
      _ = 2 ^ (c + (n - (c + 1))) := (pow_add _ _ _).symm
      _ < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
      _ = _ := by rw [card_univ, Fintype.card_fun, Fintype.card_bool]
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨T, w, hcard.trans (Nat.mul_le_mul_left _ ((card_le_card hUL).trans hL)), ?_⟩
  intro i hi hagree
  have hiU : i ∈ U := by
    by_contra hn
    apply hw
    refine mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, hn⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact fun j hj => hagree j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  exact fun j hj => mem_biUnion.mpr ⟨i, hiU, hj⟩

end Cslib.Communication.Lifting
