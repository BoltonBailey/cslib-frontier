/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.LindstromGesselViennot
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange

/-!
# Second Jacobi–Trudi Identity and Binomial Minor Total Nonnegativity

Proves the characteristic-free **Second (Nägelsbach–Kostka / Dual) Jacobi–Trudi Identity**
(`schurPoly_eq_det_esymm`) and **Gessel–Viennot binomial minor total nonnegativity**
(`det_choose_nonneg`) on a north/northeast diagonal lattice grid via the all-`CommRing`
Lindström–Gessel–Viennot lemma.

## Main results

* `Cslib.Combinatorics.LGV.schurPoly_eq_det_esymm`: `s_λ = det [e_{λ'_i + j - i}]` over any
  commutative ring `R`.
* `Cslib.Combinatorics.LGV.det_choose_nonneg`: `0 ≤ det [(a_i).choose (b_j)]` over `ℤ` for all
  strictly increasing `a, b`.

## References

* C. G. J. Jacobi (1841), N. Trudi (1864), I. Gessel and G. Viennot (1985); see
  [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Ch. 7][Stanley1999].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators
open YoungTableaux

universe u

/-! ### 1. Grid indexing, finite-order helpers, and diagonal lattice paths -/

private def gridIdx (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) : Fin (W * (H + 1)) :=
  ⟨x.val + W * y.val, by
    have hx := x.isLt
    have hy := y.isLt
    have hmul : W * y.val + W ≤ W * (H + 1) := by
      have : W * y.val + W = W * (y.val + 1) := (Nat.mul_succ W y.val).symm
      rw [this]
      exact Nat.mul_le_mul_left W hy
    omega⟩

@[local simp, local grind =]
private theorem gridIdx_div (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) :
    (gridIdx W H x y).val / W = y.val := by
  have hW : 0 < W := Nat.pos_of_ne_zero fun h0 => by
    have := x.isLt
    omega
  simp only [gridIdx, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt x.isLt, zero_add]

@[local simp]
private theorem gridIdx_mod (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) :
    (gridIdx W H x y).val % W = x.val := by
  simp only [gridIdx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private theorem gridIdx_congr {W H : ℕ} {x₁ x₂ : Fin W} {y₁ y₂ : Fin (H + 1)}
    (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) :
    gridIdx W H x₁ y₁ = gridIdx W H x₂ y₂ := by
  cases Fin.ext hx
  cases Fin.ext hy
  rfl

private theorem eq_gridIdx_of_div_mod {W H : ℕ} {v : Fin (W * (H + 1))}
    {x : Fin W} {y : Fin (H + 1)} (hdiv : v.val / W = y.val) (hmod : v.val % W = x.val) :
    v = gridIdx W H x y := by
  apply Fin.ext
  change v.val = x.val + W * y.val
  have hdm := Nat.div_add_mod v.val W
  rw [hdiv, hmod] at hdm
  omega

private theorem nonIntersecting_disjoint_of_lt {N k : ℕ} {a b : Fin k → Fin N}
    {P : Fin k → List (Fin N)} (hP : P ∈ nonIntersectingPathTuples N a b)
    {i j : Fin k} (hij : i < j) {p q : List (Fin N)} (hp : P j = p) (hq : P i = q) :
    ∀ v : Fin N, v ∈ p → v ∉ q := fun v hv hq' =>
  (Finset.mem_filter.mp hP).2 j i hij.ne' v (hp.symm ▸ hv) (hq.symm ▸ hq')

private def diagStep (W H : ℕ) (u v : Fin (W * (H + 1))) : Prop :=
  v.val / W = u.val / W + 1 ∧ (v.val % W = u.val % W ∨ v.val % W = u.val % W + 1)

private instance (W H : ℕ) : DecidableRel (diagStep W H) := fun _ _ => by
  unfold diagStep
  infer_instance

private def diagWeight {A : Type u} [CommRing A] (W H : ℕ) (stepWt : Fin H → A)
    (u v : Fin (W * (H + 1))) : A :=
  if v.val / W = u.val / W + 1 then
    if v.val % W = u.val % W then 1
    else if v.val % W = u.val % W + 1 then
      if hu : u.val / W < H then stepWt ⟨u.val / W, hu⟩ else 0
    else 0
  else 0

private theorem diagWeight_eq_zero_of_not_step {A : Type u} [CommRing A] (W H : ℕ)
    (stepWt : Fin H → A) (u v : Fin (W * (H + 1))) (h : ¬ diagStep W H u v) :
    diagWeight W H stepWt u v = 0 := by
  unfold diagWeight
  split_ifs with h1 h2 h3
  · exact absurd ⟨h1, Or.inl h2⟩ h
  · exact absurd ⟨h1, Or.inr h3⟩ h
  · rfl
  · rfl
  · rfl

private theorem diagStep_lt {W H : ℕ} (hW : 0 < W) {u v : Fin (W * (H + 1))}
    (h : diagStep W H u v) : u < v := by
  have hu := Nat.div_add_mod u.val W
  have hv := Nat.div_add_mod v.val W
  have hum : u.val % W < W := Nat.mod_lt _ hW
  have hmul : W * (u.val / W + 1) = W * (v.val / W) := congrArg (W * ·) h.1.symm
  rw [Nat.mul_add, Nat.mul_one] at hmul
  change u.val < v.val
  omega

private theorem card_filter_Ico_succ {H : ℕ} (S : Finset (Fin H)) {y₀ y : ℕ}
    (hlo : y₀ ≤ y) (hyH : y < H) :
    (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y + 1).card =
      (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y).card +
        if (⟨y, hyH⟩ : Fin H) ∈ S then 1 else 0 := by
  let j : Fin H := ⟨y, hyH⟩
  by_cases hj : j ∈ S
  · have hset : (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y + 1) =
        insert j (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, j]
      refine ⟨fun ⟨hk, ha, hb⟩ => ?_, ?_⟩
      · by_cases hky : k.val = y
        · exact Or.inl hky
        · exact Or.inr ⟨hk, ha, by omega⟩
      · rintro (hky | ⟨hk, ha, hb⟩)
        · have hkj : k = j := Fin.ext hky
          subst hkj
          exact ⟨hj, hlo, Nat.lt_succ_self y⟩
        · exact ⟨hk, ha, by omega⟩
    have hnot : j ∉ S.filter (fun k : Fin H => y₀ ≤ k.val ∧ k.val < y) := by simp [j]
    rw [hset, Finset.card_insert_of_notMem hnot, ite_eq_left hj]
  · have hset : (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y + 1) =
        S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < y := by
      ext k
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hk, ha, hb⟩ => ⟨hk, ha, ?_⟩, fun ⟨hk, ha, hb⟩ => ⟨hk, ha, by omega⟩⟩
      have hne : k.val ≠ y := fun h => hj ((Fin.ext h : k = j) ▸ hk)
      omega
    rw [hset, ite_eq_right hj, add_zero]

private theorem card_filter_Ico_cons {H : ℕ} (S : Finset (Fin H)) {y₀ upper : ℕ}
    (hy₀H : y₀ < H) (hup : y₀ < upper) :
    (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper).card =
      (if (⟨y₀, hy₀H⟩ : Fin H) ∈ S then 1 else 0) +
        ((S.erase ⟨y₀, hy₀H⟩).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper).card := by
  let j₀ : Fin H := ⟨y₀, hy₀H⟩
  by_cases hj : j₀ ∈ S
  · have hset : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper) =
        insert j₀ ((S.erase j₀).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hjS, h1, h2⟩ => ?_, ?_⟩
      · by_cases hje : j = j₀
        · exact Or.inl hje
        · have hvn : j.val ≠ y₀ := fun h => hje (Fin.ext h)
          exact Or.inr ⟨⟨hje, hjS⟩, by omega, h2⟩
      · rintro (rfl | ⟨⟨_, hjS⟩, h1, h2⟩)
        · exact ⟨hj, le_rfl, hup⟩
        · exact ⟨hjS, by omega, h2⟩
    have hnot : j₀ ∉ (S.erase j₀).filter (fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnot, ite_eq_left hj, Nat.add_comm]
  · have hset : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper) =
        (S.erase j₀).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hjS, h1, h2⟩ => ?_, fun ⟨⟨_, hjS⟩, h1, h2⟩ => ⟨hjS, by omega, h2⟩⟩
      have hne : j ≠ j₀ := fun h => hj (h ▸ hjS)
      have hvn : j.val ≠ y₀ := fun h => hne (Fin.ext h)
      exact ⟨⟨hne, hjS⟩, by omega, h2⟩
    rw [hset, ite_eq_right hj, zero_add]

/-! ### 2. Canonical diagonal paths `diagPathOfSet` and subset bijection -/

private def diagPathOfSet {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) (y₀ y₁ : ℕ) (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) :
    List (Fin (W * (H + 1))) :=
  (List.finRange (y₁ - y₀ + 1)).map fun t =>
    let y := y₀ + t.val
    let x := x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card
    have hx : x < W := by
      have := Finset.card_filter_le S (fun j : Fin H => y₀ ≤ j.val ∧ j.val < y)
      omega
    gridIdx W H ⟨x, hx⟩ ⟨y, by have := t.isLt; omega⟩

private theorem diagPathOfSet_head? {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) :
    (diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁).head? =
      some (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩) := by
  simp only [diagPathOfSet, List.finRange_succ, List.map_cons, List.head?_cons]
  congr 1
  exact gridIdx_congr (by simp) rfl

private theorem diagPathOfSet_getLast? {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H)
    (hS : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁) :
    (diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁).getLast? =
      some (gridIdx W H ⟨x₀ + S.card, hbound⟩ ⟨y₁, by omega⟩) := by
  rw [diagPathOfSet, List.getLast?_map]
  have hlast : (List.finRange (y₁ - y₀ + 1)).getLast? = some ⟨y₁ - y₀, by omega⟩ := by
    rw [List.getLast?_eq_getElem?]
    simp
  rw [hlast]
  simp only [Option.map_some]
  congr 1
  have hsub : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀ + (y₁ - y₀)) = S :=
    Finset.filter_true_of_mem fun j hj => by
      have := hS j hj
      omega
  exact gridIdx_congr (by dsimp only; rw [hsub]) (by dsimp only; omega)

private theorem mem_diagPathOfSet_iff {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H)
    (v : Fin (W * (H + 1))) :
    v ∈ diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁ ↔
      y₀ ≤ v.val / W ∧ v.val / W ≤ y₁ ∧
      v.val % W = x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < v.val / W).card := by
  simp only [diagPathOfSet, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [gridIdx_div, gridIdx_mod]
    have := t.isLt
    exact ⟨by omega, by omega, trivial⟩
  · rintro ⟨h1, h2, hmod⟩
    refine ⟨⟨v.val / W - y₀, by omega⟩, (eq_gridIdx_of_div_mod ?_ ?_).symm⟩
    · dsimp only
      omega
    · dsimp only
      rw [show y₀ + (v.val / W - y₀) = v.val / W by omega]
      exact hmod

private theorem diagPathOfSet_cons {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) {y₀ y₁ : ℕ} (hy : y₀ < y₁) (hy₁ : y₁ ≤ H)
    {x₀' : ℕ} {S' : Finset (Fin H)} (hbound' : x₀' + S'.card < W)
    (hx₀' : x₀' = x₀ + if (⟨y₀, lt_of_lt_of_le hy hy₁⟩ : Fin H) ∈ S then 1 else 0)
    (hS' : S' = S.erase ⟨y₀, lt_of_lt_of_le hy hy₁⟩) :
    diagPathOfSet x₀ S hbound y₀ y₁ hy.le hy₁ =
      gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩ ::
        diagPathOfSet x₀' S' hbound' (y₀ + 1) y₁ hy hy₁ := by
  unfold diagPathOfSet
  have hlen : y₁ - y₀ + 1 = (y₁ - (y₀ + 1) + 1) + 1 := by omega
  have hcast : List.finRange (y₁ - y₀ + 1) =
      (List.finRange ((y₁ - (y₀ + 1) + 1) + 1)).map (Fin.cast hlen.symm) := by
    apply List.ext_getElem <;> simp [hlen]
  rw [hcast, List.map_map, List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  · exact gridIdx_congr (by simp) rfl
  · refine List.map_congr_left fun t _ => gridIdx_congr ?_ ?_
    · dsimp only [Function.comp_apply, Fin.val_cast, Fin.val_succ]
      rw [card_filter_Ico_cons S (lt_of_lt_of_le hy hy₁) (by omega),
        show y₀ + (t.val + 1) = y₀ + 1 + t.val by omega, hx₀', hS']
      omega
    · change y₀ + (t.val + 1) = y₀ + 1 + t.val
      omega

private theorem diagPathOfSet_isChain_and_weight {A : Type u} [CommRing A] {W H : ℕ}
    (stepWt : Fin H → A) (x₀ : ℕ) (S : Finset (Fin H)) (hbound : x₀ + S.card < W)
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) (hS_sub : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁) :
    (diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁).IsChain (diagStep W H) ∧
      dagPathWeight (diagWeight W H stepWt) (diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁) =
        ∏ j ∈ S, stepWt j := by
  obtain ⟨d, rfl⟩ : ∃ d, y₁ = y₀ + d := ⟨y₁ - y₀, (Nat.add_sub_cancel' hy).symm⟩
  induction d generalizing y₀ x₀ S with
  | zero =>
    obtain rfl : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := hS_sub j hj
      omega
    have hp : diagPathOfSet x₀ (∅ : Finset (Fin H)) hbound y₀ (y₀ + 0) hy hy₁ =
        [gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩] := by
      simp [diagPathOfSet, List.finRange_succ]
    rw [hp]
    exact ⟨List.IsChain.singleton _, by simp [dagPathWeight]⟩
  | succ d ih =>
    have hy₀H : y₀ < H := by omega
    let j₀ : Fin H := ⟨y₀, hy₀H⟩
    let S' : Finset (Fin H) := S.erase j₀
    let x₀' : ℕ := x₀ + if j₀ ∈ S then 1 else 0
    have hS'_card : x₀' + S'.card = x₀ + S.card := by
      dsimp only [x₀', S']
      by_cases hj : j₀ ∈ S
      · rw [ite_eq_left hj, Finset.card_erase_of_mem hj]
        have := Finset.card_pos.mpr ⟨j₀, hj⟩
        omega
      · rw [ite_eq_right hj, Finset.erase_eq_of_notMem hj]
        omega
    have hbound' : x₀' + S'.card < W := hS'_card.symm ▸ hbound
    have hS' : ∀ j ∈ S', y₀ + 1 ≤ j.val ∧ j.val < y₀ + 1 + d := fun j hj => by
      have hne : j.val ≠ y₀ := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have := hS_sub j (Finset.mem_erase.mp hj).2
      omega
    have hih := ih (y₀ := y₀ + 1) x₀' S' hbound' (Nat.le_add_right _ _) (by omega) hS'
    have hcast : diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + (d + 1)) (by omega) hy₁ =
        diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + 1 + d) (Nat.le_add_right _ _) (by omega) := by
      have : ∀ {b₁ b₂ : ℕ} (h1 : y₀ + 1 ≤ b₁) (h2 : b₁ ≤ H) (h3 : y₀ + 1 ≤ b₂) (h4 : b₂ ≤ H),
          b₁ = b₂ → diagPathOfSet x₀' S' hbound' (y₀ + 1) b₁ h1 h2 =
            diagPathOfSet x₀' S' hbound' (y₀ + 1) b₂ h3 h4 := by
        intro _ _ _ _ _ _ hb
        subst hb
        rfl
      exact this _ _ _ _ (by omega)
    rw [diagPathOfSet_cons x₀ S hbound (show y₀ < y₀ + (d + 1) by omega) hy₁ hbound' rfl rfl, hcast]
    have hhead := diagPathOfSet_head? x₀' S' hbound' (Nat.le_add_right (y₀ + 1) d) (by omega)
    cases htc : diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + 1 + d) (Nat.le_add_right _ _)
        (by omega) with
    | nil =>
      rw [htc] at hhead
      simp at hhead
    | cons v rest =>
      rw [htc] at hhead hih
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hstep : diagStep W H (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩)
          (gridIdx W H ⟨x₀', by omega⟩ ⟨y₀ + 1, by omega⟩) := by
        refine ⟨by grind, ?_⟩
        dsimp only [x₀']
        by_cases hj : j₀ ∈ S
        · right
          simp [hj]
        · left
          simp [hj]
      have hwt : diagWeight W H stepWt (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩)
          (gridIdx W H ⟨x₀', by omega⟩ ⟨y₀ + 1, by omega⟩) =
          if j₀ ∈ S then stepWt j₀ else 1 := by
        unfold diagWeight
        simp only [gridIdx_div, gridIdx_mod, x₀']
        by_cases hj : j₀ ∈ S
        · simp only [hj, ↓reduceIte, hy₀H, ↓reduceDIte]
          have hne : ¬ (x₀ + 1 = x₀) := by omega
          simp only [hne, ↓reduceIte]
          rfl
        · simp [hj]
      refine ⟨List.isChain_cons_cons.mpr ⟨hstep, hih.1⟩, ?_⟩
      rw [dagPathWeight, hwt, hih.2]
      by_cases hj : j₀ ∈ S
      · simp only [hj, ↓reduceIte, S']
        exact Finset.mul_prod_erase S stepWt hj
      · simp only [hj, ↓reduceIte, one_mul, S', Finset.erase_eq_of_notMem hj]

private theorem diag_chain_path_eq {W H : ℕ} (hW : 0 < W) {x₀ x₁ : Fin W}
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) {p : List (Fin (W * (H + 1)))}
    (hp : p ∈ dagPaths (W * (H + 1)) (gridIdx W H x₀ ⟨y₀, by omega⟩)
      (gridIdx W H x₁ ⟨y₁, by omega⟩))
    (hch : p.IsChain (diagStep W H)) :
    ∃ (S : Finset (Fin H)) (hsum : x₀.val + S.card = x₁.val),
      (∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁) ∧
      p = diagPathOfSet x₀.val S (hsum.symm ▸ x₁.isLt) y₀ y₁ hy hy₁ := by
  have hgen : ∀ (q : List (Fin (W * (H + 1)))) (a : Fin W) (y : ℕ) (hy_le : y ≤ y₁),
      q.IsChain (diagStep W H) →
      q.head? = some (gridIdx W H a ⟨y, by omega⟩) →
      q.getLast? = some (gridIdx W H x₁ ⟨y₁, by omega⟩) →
      ∃ (S : Finset (Fin H)) (hsum : a.val + S.card = x₁.val),
        (∀ j ∈ S, y ≤ j.val ∧ j.val < y₁) ∧
        q = diagPathOfSet a.val S (hsum.symm ▸ x₁.isLt) y y₁ hy_le hy₁ := by
    intro q
    induction q with
    | nil =>
      intro _ _ _ _ hh _
      simp at hh
    | cons u rest ih =>
      intro a y hy_le hch_q hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        have hyy : y = y₁ := by
          have := congrArg (fun v : Fin (W * (H + 1)) => v.val / W) hl
          simpa using this
        have hax : a.val = x₁.val := by
          have := congrArg (fun v : Fin (W * (H + 1)) => v.val % W) hl
          simpa using this
        subst hyy
        refine ⟨∅, by simp [hax], fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
        simp [diagPathOfSet, List.finRange_succ]
      | cons v rest' =>
        have ⟨⟨hvy_eq, hvx_eq⟩, hch_rest⟩ := List.isChain_cons_cons.mp hch_q
        simp only [gridIdx_div, gridIdx_mod] at hvy_eq hvx_eq
        have hpw : (v :: rest').Pairwise fun x z => x.val / W < z.val / W :=
          List.IsChain.pairwise (hch_rest.imp fun _ _ h => by have := h.1; omega)
        have hlast_mem : gridIdx W H x₁ ⟨y₁, by omega⟩ ∈ v :: rest' :=
          List.mem_of_getLast? (by simpa using hl)
        have hv_y_le : y + 1 ≤ y₁ := by
          rcases List.mem_cons.mp hlast_mem with heq | hmem
          · have := congrArg (fun z : Fin (W * (H + 1)) => z.val / W) heq
            simp only [gridIdx_div] at this
            omega
          · have hlt := (List.pairwise_cons.mp hpw).1 _ hmem
            simp only [gridIdx_div] at hlt
            omega
        let j₀ : Fin H := ⟨y, by omega⟩
        rcases hvx_eq with hsame | hinc
        · have hv_is : v = gridIdx W H a ⟨y + 1, by omega⟩ :=
            eq_gridIdx_of_div_mod hvy_eq hsame
          obtain ⟨S, hsum, hSsub, hq'⟩ := ih a (y + 1) hv_y_le hch_rest (by simp [hv_is])
            (by simpa using hl)
          have hj₀_not : j₀ ∉ S := fun h => by
            have := hSsub j₀ h
            dsimp [j₀] at this
            omega
          refine ⟨S, hsum, fun j hj => by have := hSsub j hj; omega, ?_⟩
          rw [hq']
          exact (diagPathOfSet_cons a.val S (hsum.symm ▸ x₁.isLt) (by omega) hy₁
            (hsum.symm ▸ x₁.isLt) (by simp [j₀, hj₀_not])
            (Finset.erase_eq_of_notMem hj₀_not).symm).symm
        · have ha1 : a.val + 1 < W := hinc ▸ Nat.mod_lt _ hW
          have hv_is : v = gridIdx W H ⟨a.val + 1, ha1⟩ ⟨y + 1, by omega⟩ :=
            eq_gridIdx_of_div_mod hvy_eq hinc
          obtain ⟨S', hsum', hS'sub, hq'⟩ := ih ⟨a.val + 1, ha1⟩ (y + 1) hv_y_le hch_rest
            (by simp [hv_is]) (by simpa using hl)
          dsimp only at hsum'
          have hj₀_not : j₀ ∉ S' := fun h => by
            have := hS'sub j₀ h
            dsimp [j₀] at this
            omega
          let S : Finset (Fin H) := insert j₀ S'
          have hsum : a.val + S.card = x₁.val := by
            rw [Finset.card_insert_of_notMem hj₀_not]
            omega
          refine ⟨S, hsum, fun j hj => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj'
            · dsimp [j₀]
              omega
            · have := hS'sub j hj'
              omega
          · rw [hq']
            exact (diagPathOfSet_cons a.val S (hsum.symm ▸ x₁.isLt) (by omega) hy₁
              (hsum'.symm ▸ x₁.isLt) (by simp [S, j₀])
              (Finset.erase_insert hj₀_not).symm).symm
  obtain ⟨_, hhead, hlast⟩ := mem_dagPaths_iff.mp hp
  exact hgen p x₀ y₀ hy hch hhead hlast

private theorem diagPathOfSet_injective_set {W H : ℕ} {x₀ : ℕ}
    {S₁ S₂ : Finset (Fin H)} {hb₁ : x₀ + S₁.card < W} {hb₂ : x₀ + S₂.card < W}
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H)
    (hS₁ : ∀ j ∈ S₁, y₀ ≤ j.val ∧ j.val < y₁)
    (hS₂ : ∀ j ∈ S₂, y₀ ≤ j.val ∧ j.val < y₁)
    (heq : diagPathOfSet x₀ S₁ hb₁ y₀ y₁ hy hy₁ = diagPathOfSet x₀ S₂ hb₂ y₀ y₁ hy hy₁) :
    S₁ = S₂ := by
  have hpref : ∀ y : ℕ, y₀ ≤ y → y ≤ y₁ →
      (S₁.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card =
      (S₂.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card := by
    intro y hy_lo hy_hi
    let k := x₀ + (S₁.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card
    have hkW : k < W := by
      have := Finset.card_filter_le S₁ (fun j : Fin H => y₀ ≤ j.val ∧ j.val < y)
      omega
    have hv1 : gridIdx W H ⟨k, hkW⟩ ⟨y, by omega⟩ ∈ diagPathOfSet x₀ S₁ hb₁ y₀ y₁ hy hy₁ := by
      rw [mem_diagPathOfSet_iff]
      exact ⟨by grind, by grind, by simp [k]⟩
    rw [heq, mem_diagPathOfSet_iff] at hv1
    have hkeq := hv1.2.2
    simp only [gridIdx_div, gridIdx_mod, k] at hkeq
    omega
  ext j
  by_cases hj : y₀ ≤ j.val ∧ j.val < y₁
  · have h1 := hpref j.val hj.1 hj.2.le
    have h2 := hpref (j.val + 1) (by omega) hj.2
    rw [card_filter_Ico_succ S₁ hj.1 j.isLt, card_filter_Ico_succ S₂ hj.1 j.isLt, h1] at h2
    simp only [Fin.eta] at h2
    by_cases h1m : j ∈ S₁ <;> by_cases h2m : j ∈ S₂
    · exact iff_of_true h1m h2m
    · simp only [h1m, h2m, ↓reduceIte] at h2
      omega
    · simp only [h1m, h2m, ↓reduceIte] at h2
      omega
    · exact iff_of_false h1m h2m
  · exact ⟨fun h => absurd (hS₁ j h) hj, fun h => absurd (hS₂ j h) hj⟩

private theorem dagPathWeightSum_diag {A : Type u} [CommRing A] {W H : ℕ} (hW : 0 < W)
    (stepWt : Fin H → A) (x₀ x₁ : Fin W) (y₀ y₁ : ℕ) (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) :
    dagPathWeightSum (diagWeight W H stepWt)
      (gridIdx W H x₀ ⟨y₀, by omega⟩) (gridIdx W H x₁ ⟨y₁, by omega⟩) =
      if x₀.val ≤ x₁.val then
        ∑ S ∈ (Finset.univ.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₁).powersetCard
            (x₁.val - x₀.val), ∏ j ∈ S, stepWt j
      else 0 := by
  rw [dagPathWeightSum_eq_sum_isChain (diagStep W H) (diagWeight_eq_zero_of_not_step W H stepWt)]
  by_cases hle : x₀.val ≤ x₁.val
  · simp only [hle, ↓reduceIte]
    refine (Finset.sum_bij
      (fun S hS => diagPathOfSet x₀.val S
        (by have := (Finset.mem_powersetCard.mp hS).2; have := x₁.isLt; omega) y₀ y₁ hy hy₁)
      ?_ ?_ ?_ ?_).symm
    · intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hSsub : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁ := fun j hj =>
        (Finset.mem_filter.mp (hsub hj)).2
      have hb : x₀.val + S.card < W := by
        have := x₁.isLt
        omega
      have ⟨hch, _⟩ := diagPathOfSet_isChain_and_weight stepWt x₀.val S hb hy hy₁ hSsub
      refine Finset.mem_filter.mpr ⟨mem_dagPaths_iff.mpr
        ⟨List.IsChain.pairwise (hch.imp fun _ _ h => diagStep_lt hW h),
          diagPathOfSet_head? x₀.val S hb hy hy₁, ?_⟩, hch⟩
      rw [diagPathOfSet_getLast? x₀.val S hb hy hy₁ hSsub]
      exact congrArg some (gridIdx_congr (by dsimp; omega) rfl)
    · intro S₁ hS₁ S₂ hS₂ heq
      exact diagPathOfSet_injective_set hy hy₁
        (fun j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₁).1 hj)).2)
        (fun j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₂).1 hj)).2) heq
    · intro p hp
      obtain ⟨hpd, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨S, hsum, hSsub, rfl⟩ := diag_chain_path_eq hW hy hy₁ hpd hpc
      exact ⟨S, Finset.mem_powersetCard.mpr
        ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSsub j hj⟩, by omega⟩, rfl⟩
    · intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hb : x₀.val + S.card < W := by
        have := x₁.isLt
        omega
      exact (diagPathOfSet_isChain_and_weight stepWt x₀.val S hb hy hy₁
        fun j hj => (Finset.mem_filter.mp (hsub hj)).2).2.symm
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hpd, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨S, hsum, _, _⟩ := diag_chain_path_eq hW hy hy₁ hpd hpc
    omega

private theorem diag_disjoint_level_bound {W H : ℕ}
    {x_p x_q : ℕ} {S_p S_q : Finset (Fin H)}
    {hbp : x_p + S_p.card < W} {hbq : x_q + S_q.card < W}
    {y₁p y₁q : ℕ} (hyp : y₁p ≤ H) (hyq : y₁q ≤ H)
    (hstart : x_p < x_q)
    (hdisj : ∀ v : Fin (W * (H + 1)),
      v ∈ diagPathOfSet x_p S_p hbp 0 y₁p (Nat.zero_le _) hyp →
      v ∉ diagPathOfSet x_q S_q hbq 0 y₁q (Nat.zero_le _) hyq) :
    ∀ y : ℕ, y ≤ min y₁p y₁q →
      x_p + (S_p.filter fun j : Fin H => j.val < y).card <
      x_q + (S_q.filter fun j : Fin H => j.val < y).card := by
  intro y
  induction y with
  | zero =>
    intro _
    simpa using hstart
  | succ y ih =>
    intro hy_min
    have hyH : y < H := by omega
    have hprev := ih (by omega)
    have hp_step := card_filter_Ico_succ S_p (Nat.zero_le y) hyH
    have hq_step := card_filter_Ico_succ S_q (Nat.zero_le y) hyH
    simp only [Nat.zero_le, true_and] at hp_step hq_step
    by_contra hnot
    have heq : x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card =
        x_q + (S_q.filter fun j : Fin H => j.val < y + 1).card := by
      split_ifs at hp_step hq_step <;> omega
    have hltW : x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card < W := by
      have := Finset.card_filter_le S_p (fun j : Fin H => j.val < y + 1)
      omega
    let v := gridIdx W H ⟨x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card, hltW⟩
      ⟨y + 1, by omega⟩
    have hvp : v ∈ diagPathOfSet x_p S_p hbp 0 y₁p (Nat.zero_le _) hyp := by
      rw [mem_diagPathOfSet_iff]
      simp only [v, gridIdx_div, gridIdx_mod, Nat.zero_le, true_and]
      exact ⟨by omega, trivial⟩
    have hvq : v ∈ diagPathOfSet x_q S_q hbq 0 y₁q (Nat.zero_le _) hyq := by
      rw [mem_diagPathOfSet_iff]
      simp only [v, gridIdx_div, gridIdx_mod, Nat.zero_le, true_and]
      exact ⟨by omega, heq⟩
    exact hdisj v hvp hvq

/-! ### 3. Column-set SSYT bijection and Second Jacobi–Trudi Identity -/

private def colFun {m n : ℕ} {lam : YoungDiagram} (T : FinSSYT lam n) (j : Fin m)
    (r : Fin (lam.colLen j.val)) : Fin n :=
  T.val ⟨(r.val, j.val), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩

private theorem colFun_strictMono {m n : ℕ} {lam : YoungDiagram} (T : FinSSYT lam n) (j : Fin m) :
    StrictMono (colFun T j) := fun _ _ hlt =>
  ((mem_finSSYTFinset_iff T.val).mp T.prop).2 _ _ hlt rfl

private theorem card_colSet {m n : ℕ} {lam : YoungDiagram} (T : FinSSYT lam n) (j : Fin m) :
    (Finset.univ.image (colFun T j)).card = lam.colLen j.val :=
  (Finset.card_image_of_injective _ (colFun_strictMono T j).injective).trans (Finset.card_fin _)

private def diagSrc (W n m : ℕ) (hmW : m ≤ W) (i : Fin m) : Fin (W * (n + 1)) :=
  gridIdx W n ⟨m - 1 - i.val, by have := i.isLt; omega⟩ ⟨0, Nat.succ_pos n⟩

private def diagSnk (W n m : ℕ) (lam : YoungDiagram)
    (hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W) (j : Fin m) :
    Fin (W * (n + 1)) :=
  gridIdx W n ⟨lam.colLen j.val + (m - 1 - j.val),
    Nat.add_comm (m - 1 - j.val) _ ▸ hbound j⟩ ⟨n, Nat.lt_succ_self n⟩

private def diagSSYTPath {W n m : ℕ} {lam : YoungDiagram}
    (hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W)
    (T : FinSSYT lam n) (j : Fin m) : List (Fin (W * (n + 1))) :=
  diagPathOfSet (m - 1 - j.val) (Finset.univ.image (colFun T j))
    ((card_colSet T j).symm ▸ hbound j) 0 n (Nat.zero_le n) le_rfl

private theorem youngBox_col_lt {m : ℕ} {lam : YoungDiagram} (hm : lam.rowLen 0 ≤ m)
    (cell : YoungBox lam) : cell.val.2 < m :=
  lt_of_lt_of_le (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp cell.prop)
    (lam.rowLen_anti 0 cell.val.1 (Nat.zero_le _))) hm

private theorem diag_ssyt_path_mem {W n m : ℕ} (hW : 0 < W) (hmW : m ≤ W) (lam : YoungDiagram)
    (hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W) (T : FinSSYT lam n) :
    diagSSYTPath hbound T ∈
      (nonIntersectingPathTuples (W * (n + 1)) (diagSrc W n m hmW)
        (diagSnk W n m lam hbound)).filter
        (fun Q => ∀ r : Fin m, (Q r).IsChain (diagStep W n)) := by
  have hrow := ((mem_finSSYTFinset_iff T.val).mp T.prop).1
  have hdisj_lt : ∀ j₁ j₂ : Fin m, j₁ < j₂ → ∀ v,
      v ∈ diagSSYTPath hbound T j₁ → v ∉ diagSSYTPath hbound T j₂ := by
    intro j₁ j₂ hlt v hv1 hv2
    have hm1 := (mem_diagPathOfSet_iff _ _ _ (Nat.zero_le n) le_rfl v).mp hv1
    have hm2 := (mem_diagPathOfSet_iff _ _ _ (Nat.zero_le n) le_rfl v).mp hv2
    have hlam'_le : lam.colLen j₂.val ≤ lam.colLen j₁.val := lam.colLen_anti _ _ hlt.le
    have hfilt : ∀ j : Fin m,
        ((Finset.univ.image (colFun T j)).filter fun a : Fin n => a.val < v.val / W).card =
        (Finset.univ.filter
          fun r : Fin (lam.colLen j.val) => (colFun T j r).val < v.val / W).card := fun j => by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (colFun_strictMono T j).injective]
    have hcard_le :
        ((Finset.univ.image (colFun T j₂)).filter
            fun a : Fin n => 0 ≤ a.val ∧ a.val < v.val / W).card ≤
        ((Finset.univ.image (colFun T j₁)).filter
            fun a : Fin n => 0 ≤ a.val ∧ a.val < v.val / W).card := by
      simp only [Nat.zero_le, true_and, hfilt]
      exact Finset.card_le_card_of_injOn
        (fun r => (⟨r.val, r.isLt.trans_le hlam'_le⟩ : Fin (lam.colLen j₁.val)))
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt
            (show colFun T j₁ ⟨r.val, r.isLt.trans_le hlam'_le⟩ ≤ colFun T j₂ r from
              hrow _ _ rfl hlt.le)
            (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    have hstart : m - 1 - j₂.val < m - 1 - j₁.val := by
      have : j₁.val < j₂.val := hlt
      have := j₂.isLt
      omega
    omega
  have hSsub : ∀ (j : Fin m), ∀ a ∈ Finset.univ.image (colFun T j), 0 ≤ a.val ∧ a.val < n :=
    fun _ a _ => ⟨Nat.zero_le _, a.isLt⟩
  have hch : ∀ j : Fin m, (diagSSYTPath hbound T j).IsChain (diagStep W n) := fun j =>
    (diagPathOfSet_isChain_and_weight (fun _ : Fin n => (1 : ℤ)) _ _ _
      (Nat.zero_le n) le_rfl (hSsub j)).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
    fun j₁ j₂ hne v hv1 hv2 => (lt_or_gt_of_ne hne).elim (fun h => hdisj_lt j₁ j₂ h v hv1 hv2)
      (fun h => hdisj_lt j₂ j₁ h v hv2 hv1)⟩, hch⟩
  refine mem_dagPaths_iff.mpr ⟨List.IsChain.pairwise ((hch j).imp fun _ _ h => diagStep_lt hW h),
    diagPathOfSet_head? _ _ _ (Nat.zero_le n) le_rfl, ?_⟩
  rw [diagSSYTPath, diagPathOfSet_getLast? _ _ _ (Nat.zero_le n) le_rfl (hSsub j)]
  exact congrArg some (gridIdx_congr (by simp [card_colSet, Nat.add_comm]) rfl)

private theorem diag_ssyt_of_path {W n m : ℕ} (hW : 0 < W) (hmW : m ≤ W) (lam : YoungDiagram)
    (hm : lam.rowLen 0 ≤ m) (hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W)
    {P : Fin m → List (Fin (W * (n + 1)))}
    (hP : P ∈ (nonIntersectingPathTuples (W * (n + 1)) (diagSrc W n m hmW)
        (diagSnk W n m lam hbound)).filter
      (fun Q => ∀ r : Fin m, (Q r).IsChain (diagStep W n))) :
    ∃ T : FinSSYT lam n, ∀ j : Fin m, diagSSYTPath hbound T j = P j := by
  obtain ⟨hPni, hPch⟩ := Finset.mem_filter.mp hP
  have hPpi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hPni).1
  have hex_set : ∀ j : Fin m, ∃ (S : Finset (Fin n)) (hcard : S.card = lam.colLen j.val),
      P j = diagPathOfSet (m - 1 - j.val) S (hcard.symm ▸ hbound j)
        0 n (Nat.zero_le n) le_rfl := fun j => by
    obtain ⟨S, hsum, _, hPj_eq⟩ := diag_chain_path_eq hW (Nat.zero_le n) le_rfl (hPpi j) (hPch j)
    exact ⟨S, by dsimp only [diagSrc, diagSnk] at hsum; omega, hPj_eq⟩
  choose S hScard hPeq using hex_set
  let colEmb (j : Fin m) : Fin (lam.colLen j.val) ↪o Fin n := (S j).orderEmbOfFin (hScard j)
  let Tfn : YoungBox lam → Fin n := fun cell =>
    colEmb ⟨cell.val.2, youngBox_col_lt hm cell⟩
      ⟨cell.val.1, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩
  have hadj_col : ∀ (j : Fin m) (hj : j.val + 1 < m) (r : Fin (lam.colLen (j.val + 1))),
      colEmb j ⟨r.val, r.isLt.trans_le (lam.colLen_anti _ _ (Nat.le_succ j.val))⟩ ≤
        colEmb ⟨j.val + 1, hj⟩ r := by
    intro j hj r
    let j' : Fin m := ⟨j.val + 1, hj⟩
    have hjj' : j < j' := Nat.lt_succ_self j.val
    have hr_lt_j : r.val < lam.colLen j.val := r.isLt.trans_le (lam.colLen_anti _ _ hjj'.le)
    have hstart : m - 1 - j'.val < m - 1 - j.val := by
      dsimp [j']
      omega
    by_contra hgt
    have hlt_v : colEmb j' r < colEmb j ⟨r.val, hr_lt_j⟩ := lt_of_not_ge hgt
    let y := (colEmb j ⟨r.val, hr_lt_j⟩).val
    have hlev := diag_disjoint_level_bound le_rfl le_rfl hstart
      (nonIntersecting_disjoint_of_lt hPni hjj' (hPeq j') (hPeq j)) y
      (by simp only [min_self]; exact (colEmb j ⟨r.val, hr_lt_j⟩).isLt.le)
    have hcard_j : ((S j).filter fun a : Fin n => a.val < y).card = r.val :=
      Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin (S j) (hScard j) ⟨r.val, hr_lt_j⟩
    have hssub : (S j').filter (fun a : Fin n => a.val < (colEmb j' r).val) ⊂
        (S j').filter fun a : Fin n => a.val < y := by
      refine (Finset.ssubset_iff_of_subset fun a ha => ?_).mpr
        ⟨colEmb j' r, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, hlt_v⟩, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ha).1, lt_trans (Finset.mem_filter.mp ha).2 hlt_v⟩
    have hcard_r : ((S j').filter fun a : Fin n => a.val < (colEmb j' r).val).card = r.val :=
      Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin (S j') (hScard j') r
    have hlt_card : r.val < ((S j').filter fun a : Fin n => a.val < y).card :=
      hcard_r ▸ Finset.card_lt_card hssub
    dsimp only [j'] at hlev hlt_card
    omega
  have hcol_mono : ∀ (x : Fin m) {yv : ℕ} (_hxy : x.val ≤ yv) (hyv : yv < m) (r : ℕ)
      (hx : r < lam.colLen x.val) (hy : r < lam.colLen yv),
      colEmb x ⟨r, hx⟩ ≤ colEmb ⟨yv, hyv⟩ ⟨r, hy⟩ := by
    intro x yv hxy
    induction yv, hxy using Nat.le_induction with
    | base =>
      intro _ _ _ _
      exact le_rfl
    | succ k _ ih =>
      intro hyv r hx hy
      have hk : k < m := Nat.lt_of_succ_lt hyv
      have hmid : r < lam.colLen k := hy.trans_le (lam.colLen_anti _ _ (Nat.le_succ k))
      exact (ih hk r hx hmid).trans (hadj_col ⟨k, hk⟩ hyv ⟨r, hy⟩)
  have hTmem : Tfn ∈ finSSYTFinset lam n := by
    rw [mem_finSSYTFinset_iff]
    refine ⟨fun a b hr hc => ?_, ?_⟩
    · have hstep := hcol_mono ⟨a.val.2, youngBox_col_lt hm a⟩ hc (youngBox_col_lt hm b) a.val.1
        (YoungDiagram.mem_iff_lt_colLen.mp a.prop) (hr ▸ YoungDiagram.mem_iff_lt_colLen.mp b.prop)
      simpa only [Tfn, hr] using hstep
    · rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hr hc
      dsimp only at hr hc ⊢
      subst hc
      exact (colEmb _).lt_iff_lt.mpr hr
  refine ⟨⟨Tfn, hTmem⟩, fun j => ?_⟩
  have hcol_eq : Finset.univ.image (colFun ⟨Tfn, hTmem⟩ j) = S j := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (S j).range_orderEmbOfFin (hScard j)
  rw [hPeq j]
  simp only [diagSSYTPath, hcol_eq]

private theorem diag_det_eq_sum {R : Type u} [CommRing R] {W n m : ℕ} (hW : 0 < W) (hmW : m ≤ W)
    (lam : YoungDiagram) (hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W) :
    Matrix.det (Matrix.of fun i j : Fin m =>
        if i.val ≤ lam.colLen i.val + j.val then
          MvPolynomial.esymm (Fin n) R (lam.colLen i.val + j.val - i.val)
        else 0) =
      ∑ P ∈ (nonIntersectingPathTuples (W * (n + 1)) (diagSrc W n m hmW)
          (diagSnk W n m lam hbound)).filter
        (fun Q => ∀ r : Fin m, (Q r).IsChain (diagStep W n)),
        ∏ r : Fin m, dagPathWeight
          (diagWeight W n (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) (P r) := by
  let stepWt : Fin n → MvPolynomial (Fin n) R := MvPolynomial.X
  have hmat : Matrix.of (fun i j : Fin m =>
        dagPathWeightSum (diagWeight W n stepWt) (diagSrc W n m hmW i)
          (diagSnk W n m lam hbound j)) =
      (Matrix.of fun i j : Fin m =>
        if i.val ≤ lam.colLen i.val + j.val then
          MvPolynomial.esymm (Fin n) R (lam.colLen i.val + j.val - i.val)
        else 0).transpose := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, diagSrc, diagSnk]
    rw [dagPathWeightSum_diag hW stepWt _ _ 0 n (Nat.zero_le n) le_rfl,
      Finset.filter_true_of_mem fun k _ => ⟨Nat.zero_le _, k.isLt⟩]
    have hi := i.isLt
    have hj := j.isLt
    have hiff : m - 1 - i.val ≤ lam.colLen j.val + (m - 1 - j.val) ↔
        j.val ≤ lam.colLen j.val + i.val := by omega
    by_cases hcond : j.val ≤ lam.colLen j.val + i.val
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      exact congrArg (MvPolynomial.esymm (Fin n) R) (by dsimp only; omega)
    · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
  rw [← Matrix.det_transpose, ← hmat]
  refine det_dagPathWeightSum_eq_sum_nonIntersecting_isChain (diagWeight W n stepWt)
    (diagStep W n) (diagWeight_eq_zero_of_not_step W n stepWt)
    (diagSrc W n m hmW) (diagSnk W n m lam hbound) ?_
  intro σ i j hij hσji P hP hall
  have hpi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).1 i
  have hpj := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).1 j
  obtain ⟨Si, hsum_i, _, hPi_eq⟩ := diag_chain_path_eq hW (Nat.zero_le n) le_rfl hpi (hall i)
  obtain ⟨Sj, hsum_j, _, hPj_eq⟩ := diag_chain_path_eq hW (Nat.zero_le n) le_rfl hpj (hall j)
  have hstart : m - 1 - j.val < m - 1 - i.val := by
    have : i.val < j.val := hij
    have := j.isLt
    omega
  have hend := diag_disjoint_level_bound le_rfl le_rfl hstart
    (nonIntersecting_disjoint_of_lt hP hij hPj_eq hPi_eq) n (by simp)
  rw [Finset.filter_true_of_mem fun k _ => k.isLt,
    Finset.filter_true_of_mem fun k _ => k.isLt] at hend
  have hlam'_mono : lam.colLen (σ i).val ≤ lam.colLen (σ j).val := lam.colLen_anti _ _ hσji.le
  have hσ_val : (σ j).val < (σ i).val := hσji
  have hσi_lt : (σ i).val < m := (σ i).isLt
  dsimp only [diagSrc, diagSnk] at hsum_i hsum_j
  omega

/-- **Second (Nägelsbach–Kostka / Dual) Jacobi–Trudi Identity** over every `[CommRing R]`, stated on
`YoungDiagram` and Mathlib's `MvPolynomial.esymm`. -/
theorem schurPoly_eq_det_esymm (R : Type u) [CommRing R] (n m : ℕ)
    (lam : YoungDiagram) (hm : lam.rowLen 0 ≤ m) :
    schurPoly R n lam =
      Matrix.det (Matrix.of fun i j : Fin m =>
        if i.val ≤ lam.colLen i.val + j.val then
          MvPolynomial.esymm (Fin n) R (lam.colLen i.val + j.val - i.val)
        else 0) := by
  let W : ℕ := lam.colLen 0 + m + 1
  have hW : 0 < W := by omega
  have hbound : ∀ j : Fin m, m - 1 - j.val + lam.colLen j.val < W := fun j => by
    have := j.isLt
    have := lam.colLen_anti 0 j.val (Nat.zero_le _)
    omega
  rw [diag_det_eq_sum hW (by omega) lam hbound, schurPoly_eq_sum_finSSYT]
  refine Finset.sum_bij (fun T _ => diagSSYTPath hbound T)
    (fun T _ => diag_ssyt_path_mem hW (by omega) lam hbound T) ?_
    (fun P hP => by
      obtain ⟨T, hT⟩ := diag_ssyt_of_path hW (by omega) lam hm hbound hP
      exact ⟨T, Finset.mem_univ _, funext hT⟩) ?_
  · intro T₁ _ T₂ _ heq
    apply Subtype.ext
    funext cell
    let j : Fin m := ⟨cell.val.2, youngBox_col_lt hm cell⟩
    have hset_eq := diagPathOfSet_injective_set (Nat.zero_le n) le_rfl
      (fun a _ => ⟨Nat.zero_le _, a.isLt⟩) (fun a _ => ⟨Nat.zero_le _, a.isLt⟩) (congrFun heq j)
    have h1 := Finset.orderEmbOfFin_unique (card_colSet T₂ j)
      (fun r => hset_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)) (colFun_strictMono T₁ j)
    have h2 := Finset.orderEmbOfFin_unique (card_colSet T₂ j)
      (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)) (colFun_strictMono T₂ j)
    exact congrFun (h1.trans h2.symm) ⟨cell.val.1, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩
  · intro T _
    have hprod_box :
        (∏ cell : YoungBox lam, (MvPolynomial.X (T.val cell) : MvPolynomial (Fin n) R)) =
        ∏ j : Fin m, ∏ r : Fin (lam.colLen j.val), MvPolynomial.X (colFun T j r) := by
      rw [← Finset.prod_sigma (s := Finset.univ) (t := fun _ => Finset.univ)
        (f := fun p : Σ j : Fin m, Fin (lam.colLen j.val) =>
          (MvPolynomial.X (colFun T p.1 p.2) : MvPolynomial (Fin n) R))]
      refine (Finset.prod_bij
        (fun (p : Σ j : Fin m, Fin (lam.colLen j.val)) _ =>
          (⟨(p.2.val, p.1.val), YoungDiagram.mem_iff_lt_colLen.mpr p.2.isLt⟩ : YoungBox lam))
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h => by
          obtain rfl : j₁ = j₂ := Fin.ext (congrArg (fun x : YoungBox lam => x.val.2) h)
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun x : YoungBox lam => x.val.1) h))))
        (fun cell _ => ⟨⟨⟨cell.val.2, youngBox_col_lt hm cell⟩,
          ⟨cell.val.1, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hprod_box]
    refine Finset.prod_congr rfl fun j _ => ?_
    have ⟨_, hwt⟩ := diagPathOfSet_isChain_and_weight
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)
      (W := W) (m - 1 - j.val) (Finset.univ.image (colFun T j))
      ((card_colSet T j).symm ▸ hbound j) (Nat.zero_le n) le_rfl
      (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)
    rw [diagSSYTPath, hwt, Finset.prod_image fun _ _ _ _ h => (colFun_strictMono T j).injective h]

/-! ### 4. Gessel–Viennot binomial minor total nonnegativity -/

private theorem dagPathWeight_nonneg {N : ℕ} {w : Fin N → Fin N → ℤ}
    (hw : ∀ u v, 0 ≤ w u v) (p : List (Fin N)) : 0 ≤ dagPathWeight w p := by
  induction p with
  | nil => simp [dagPathWeight]
  | cons u rest ih =>
    cases rest with
    | nil => simp [dagPathWeight]
    | cons v rest' => exact mul_nonneg (hw u v) ih

/-- **Gessel–Viennot binomial minor total nonnegativity** for all strictly increasing `a, b`. -/
theorem det_choose_nonneg {k : ℕ} {a b : Fin k → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ Matrix.det (Matrix.of fun i j : Fin k => ((a i).choose (b j) : ℤ)) := by
  let B : ℕ := Finset.univ.sup b + 1
  let H : ℕ := Finset.univ.sup a + 1
  let W : ℕ := B + 1
  have hW : 0 < W := by omega
  have hb_le : ∀ j : Fin k, b j ≤ B := fun j =>
    (Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_succ _)
  have ha_le : ∀ i : Fin k, a i ≤ H := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  let stepWt : Fin H → ℤ := fun _ => 1
  let src : Fin k → Fin (W * (H + 1)) := fun j =>
    gridIdx W H ⟨B - b j, by have := hb_le j; omega⟩ ⟨0, Nat.succ_pos H⟩
  let snk : Fin k → Fin (W * (H + 1)) := fun i =>
    gridIdx W H ⟨B, by omega⟩ ⟨a i, by have := ha_le i; omega⟩
  have hmat : Matrix.of (fun j i : Fin k =>
      dagPathWeightSum (diagWeight W H stepWt) (src j) (snk i)) =
      (Matrix.of fun i j : Fin k => ((a i).choose (b j) : ℤ)).transpose := by
    apply Matrix.ext
    intro j i
    simp only [Matrix.of_apply, Matrix.transpose_apply, src, snk]
    rw [dagPathWeightSum_diag hW stepWt _ _ 0 (a i) (Nat.zero_le _) (ha_le i)]
    dsimp only
    rw [ite_eq_left (Nat.sub_le B (b j)), Nat.sub_sub_self (hb_le j)]
    simp only [stepWt, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_powersetCard, Nat.zero_le, true_and, Fin.card_filter_val_lt_of_le (ha_le i)]
  rw [← Matrix.det_transpose, ← hmat,
    det_dagPathWeightSum_eq_sum_nonIntersecting_isChain (diagWeight W H stepWt) (diagStep W H)
      (diagWeight_eq_zero_of_not_step W H stepWt) src snk (by
        intro σ j₁ j₂ hjlt hσ21 P hP hall
        have hp1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).1 j₁
        have hp2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).1 j₂
        obtain ⟨S₁, hsum₁, _, hP1_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le _) (ha_le (σ j₁)) hp1 (hall j₁)
        obtain ⟨S₂, hsum₂, hS₂_sub, hP2_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le _) (ha_le (σ j₂)) hp2 (hall j₂)
        have hstart : B - b j₂ < B - b j₁ := by
          have : b j₁ < b j₂ := hb hjlt
          have := hb_le j₂
          omega
        have halt : a (σ j₂) < a (σ j₁) := ha hσ21
        have hend := diag_disjoint_level_bound (ha_le (σ j₂)) (ha_le (σ j₁))
          hstart (nonIntersecting_disjoint_of_lt hP hjlt hP2_eq hP1_eq) (a (σ j₂)) (by omega)
        have hf2 : (S₂.filter fun t : Fin H => t.val < a (σ j₂)) = S₂ :=
          Finset.filter_true_of_mem fun t ht => (hS₂_sub t ht).2
        have hf1 : (S₁.filter fun t : Fin H => t.val < a (σ j₂)).card ≤ S₁.card :=
          Finset.card_filter_le _ _
        rw [hf2] at hend
        dsimp only at hsum₁ hsum₂
        omega)]
  refine Finset.sum_nonneg fun P _ => Finset.prod_nonneg fun i _ =>
    dagPathWeight_nonneg (fun u v => by unfold diagWeight; split_ifs <;> simp [stepWt]) (P i)

end Cslib.Combinatorics.LGV
